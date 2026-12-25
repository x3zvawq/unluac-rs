//! 这个文件实现 Lua 5.1 chunk 的实际解析逻辑。
//!
//! 实现直接对照官方 `lundump.c` 的布局规则，目的是让 parser 在源头上
//! 保真，而不是在更后面的层次再去猜原始结构。

use crate::decompile::DecompileDialect;
use crate::parser::error::ParseError;
use crate::parser::family::puc_lua::{
    DecodedInstructionFields, LUA_SIGNATURE, PucLuaInstructionCodec, RawInstructionWord,
    build_raw_string, collect_counted, decode_instruction_word, decode_puc_lua_instructions,
    read_instruction_words, read_layout_lua_integer, read_sized_u32,
};
use crate::parser::limits::check_proto_depth;
use crate::parser::options::ParseOptions;
use crate::parser::raw::{
    ChunkHeader, ChunkLayout, Dialect, DialectConstPoolExtra, DialectDebugExtra,
    DialectHeaderExtra, DialectInstrExtra, DialectProtoExtra, DialectUpvalueExtra, Endianness,
    Origin, ProtoFrameInfo, ProtoLineRange, ProtoSignature, PucLuaChunkLayout, RawChunk,
    RawConstPool, RawConstPoolCommon, RawDebugInfo, RawDebugInfoCommon, RawInstr, RawInstrOpcode,
    RawInstrOperands, RawLiteralConst, RawLocalVar, RawProto, RawProtoCommon, RawString,
    RawUpvalueInfo, RawUpvalueInfoCommon, Span,
};
use crate::parser::reader::BinaryReader;

use super::raw::{
    Lua51ExtraWordPolicy, Lua51InstrExtra, Lua51Opcode, Lua51OperandKind, Lua51Operands,
    Lua51ProtoExtra,
};

const LUA51_VERSION: u8 = 0x51;
const LUA51_FORMAT: u8 = 0;
const LUA51_HEADER_SIZE: usize = 12;
const LUA_TNIL: u8 = 0;
const LUA_TBOOLEAN: u8 = 1;
const LUA_TNUMBER: u8 = 3;
const LUA_TSTRING: u8 = 4;
/// OpenWrt LNUM 补丁把 header 末字节改写为 `sizeof(lua_Integer)`；官方 5.1 只会写 0 或 1。
const LNUM_INT32: u8 = 4;
/// OpenWrt LNUM 补丁新增的整数常量 tag，仅在 LNUM header 下有效。
const LNUM_TINT: u8 = 9;
/// TP-Link Archer 固件的 opcode 编号，逐项对应其 GPL 源码 `lopcodes.h` 中 `OpCode` 的声明顺序。
/// 只有编号不同，操作数布局与语义均与官方 5.1 一致。
const ARCHER_OPCODES: [Lua51Opcode; 38] = {
    use Lua51Opcode::*;
    [
        GetTable, GetGlobal, SetGlobal, SetUpVal, SetTable, NewTable, Self_, LoadNil, LoadK,
        LoadBool, GetUpVal, Lt, Le, Eq, Div, Mul, Sub, Add, Mod, Pow, Unm, Not, Len, Concat, Jmp,
        Test, TestSet, Move, ForLoop, ForPrep, TForLoop, SetList, Close, Closure, Call, Return,
        TailCall, VarArg,
    ]
};
const VARARG_HASARG: u8 = 1;
const VARARG_ISVARARG: u8 = 2;
const VARARG_NEEDSARG: u8 = 4;

pub(crate) struct Lua51Parser {
    options: ParseOptions,
}

impl Lua51Parser {
    pub(crate) const fn new(options: ParseOptions) -> Self {
        Self { options }
    }

    pub(crate) fn parse(&self, bytes: &[u8]) -> Result<RawChunk, ParseError> {
        let mut reader = BinaryReader::new(bytes);
        let header = self.parse_header(&mut reader)?;
        let layout = header
            .puc_lua_layout()
            .expect("lua51 parser must produce a PUC-Lua header layout");
        let main = self.parse_proto(&mut reader, layout, None, None, 1)?;

        Ok(RawChunk {
            header,
            main,
            origin: Origin {
                span: Span {
                    offset: 0,
                    size: bytes.len(),
                },
                raw_word: None,
            },
        })
    }

    fn parse_header(&self, reader: &mut BinaryReader<'_>) -> Result<ChunkHeader, ParseError> {
        let start = reader.offset();
        let signature = reader.read_array::<4>()?;
        if signature != *LUA_SIGNATURE {
            return Err(ParseError::InvalidSignature { offset: start });
        }

        let version = reader.read_u8()?;
        if version != LUA51_VERSION {
            return Err(ParseError::UnsupportedVersion { found: version });
        }

        let format = reader.read_u8()?;
        if format != LUA51_FORMAT && !self.options.mode.is_permissive() {
            return Err(ParseError::UnsupportedHeaderFormat { found: format });
        }

        let endianness = match reader.read_u8()? {
            0 => Endianness::Big,
            1 => Endianness::Little,
            value => {
                if !self.options.mode.is_permissive() {
                    return Err(ParseError::UnsupportedValue {
                        field: "endianness",
                        value: u64::from(value),
                    });
                }
                Endianness::Little
            }
        };
        let integer_size = reader.read_u8()?;
        let size_t_size = reader.read_u8()?;
        let instruction_size = reader.read_u8()?;
        let number_size = reader.read_u8()?;
        let (integral_number, lua_integer_size) = match reader.read_u8()? {
            LNUM_INT32 => (false, Some(LNUM_INT32)),
            value @ (0 | 1) => (value != 0, None),
            // LNUM 的其他整数宽度与 complex 标志（2、8、0x80 位）布局不同，按官方布局会静默读错数值，
            // 不属于 Permissive 可容忍的差异。
            value => {
                return Err(ParseError::UnsupportedValue {
                    field: "number kind",
                    value: u64::from(value),
                });
            }
        };

        if instruction_size != 4 {
            return Err(ParseError::UnsupportedSize {
                field: "instruction_size",
                value: instruction_size,
            });
        }

        Ok(ChunkHeader {
            dialect: Dialect::PucLua,
            version: DecompileDialect::Lua51,
            layout: ChunkLayout::PucLua(PucLuaChunkLayout {
                format,
                endianness,
                integer_size,
                lua_integer_size,
                size_t_size,
                instruction_size,
                number_size,
                integral_number,
            }),
            extra: DialectHeaderExtra::Lua51,
            origin: Origin {
                span: Span {
                    offset: start,
                    size: LUA51_HEADER_SIZE,
                },
                raw_word: None,
            },
        })
    }

    fn parse_proto(
        &self,
        reader: &mut BinaryReader<'_>,
        layout: &PucLuaChunkLayout,
        parent_source: Option<&RawString>,
        parent_order: Option<OpcodeOrder>,
        depth: usize,
    ) -> Result<RawProto, ParseError> {
        check_proto_depth(depth)?;
        let start = reader.offset();
        let source = self
            .parse_string(reader, layout)?
            .or_else(|| parent_source.cloned());
        let defined_start = read_sized_u32(reader, layout, "linedefined")?;
        let defined_end = read_sized_u32(reader, layout, "lastlinedefined")?;
        let upvalue_count = reader.read_u8()?;
        let num_params = reader.read_u8()?;
        let raw_is_vararg = reader.read_u8()?;
        let max_stack_size = reader.read_u8()?;

        let instruction_count = read_sized_u32(reader, layout, "instruction count")?;
        let words = read_instruction_words(reader, layout, instruction_count, "instruction_size")?;
        let raw_instruction_words = words.len();
        // 编号重排只见于 LNUM 固件；官方 header 始终按标准编号解码。
        let is_lnum = layout.lua_integer_size.is_some();
        let order = if is_lnum {
            select_opcode_order(&words)
        } else {
            OpcodeOrder::Standard
        };
        let instructions = match order {
            OpcodeOrder::Standard => {
                decode_puc_lua_instructions::<Lua51InstructionCodec<false>>(&words)?
            }
            OpcodeOrder::Archer => {
                decode_puc_lua_instructions::<Lua51InstructionCodec<true>>(&words)?
            }
        };
        drop(words);
        if is_lnum {
            check_lnum_code(&instructions)?;
        }
        if parent_order.is_some_and(|parent| parent != order) {
            return Err(ParseError::MixedOpcodeOrder { offset: start });
        }
        let constants = self.parse_constants(reader, layout)?;
        let children = self.parse_children(reader, layout, source.as_ref(), order, depth)?;
        let debug_info = self.parse_debug_info(reader, layout, raw_instruction_words)?;

        Ok(RawProto {
            common: RawProtoCommon {
                source,
                line_range: ProtoLineRange {
                    defined_start,
                    defined_end,
                },
                signature: ProtoSignature {
                    num_params,
                    is_vararg: raw_is_vararg & VARARG_ISVARARG != 0,
                    has_vararg_param_reg: raw_is_vararg & VARARG_HASARG != 0,
                    named_vararg_table: false,
                    legacy_arg_slot: raw_is_vararg & VARARG_HASARG != 0,
                    legacy_arg_table: raw_is_vararg & VARARG_NEEDSARG != 0,
                },
                frame: ProtoFrameInfo { max_stack_size },
                instructions,
                constants,
                upvalues: RawUpvalueInfo {
                    common: RawUpvalueInfoCommon {
                        count: upvalue_count,
                        descriptors: Vec::new(),
                    },
                    extra: DialectUpvalueExtra::Lua51,
                },
                debug_info,
                children: children.into_iter().map(std::sync::Arc::new).collect(),
            },
            extra: DialectProtoExtra::Lua51(Lua51ProtoExtra { raw_is_vararg }),
            origin: Origin {
                span: Span {
                    offset: start,
                    size: reader.offset() - start,
                },
                raw_word: None,
            },
        })
    }

    fn parse_constants(
        &self,
        reader: &mut BinaryReader<'_>,
        layout: &PucLuaChunkLayout,
    ) -> Result<RawConstPool, ParseError> {
        let constant_count = read_sized_u32(reader, layout, "constant count")?;
        let literals = collect_counted(reader, constant_count, 1, |reader| {
            let offset = reader.offset();
            let tag = reader.read_u8()?;
            Ok(match tag {
                LUA_TNIL => RawLiteralConst::Nil,
                LUA_TBOOLEAN => RawLiteralConst::Boolean(reader.read_u8()? != 0),
                LUA_TNUMBER => {
                    if layout.integral_number {
                        // Lua 5.1 header 将 lua_Number 宽度与 sizeof(int) 分开声明；
                        // integral-number 常量必须按 number_size 读取，而不是 integer_size。
                        RawLiteralConst::Integer(reader.read_i64_sized(
                            layout.number_size,
                            layout.endianness,
                            "lua_Number",
                        )?)
                    } else {
                        RawLiteralConst::Number(
                            reader.read_f64_sized(layout.number_size, layout.endianness)?,
                        )
                    }
                }
                // LNUM 的整数与同值浮点可观察地不同（整数乘法不产生 -0），不能折叠为 Number。
                LNUM_TINT if layout.lua_integer_size.is_some() => RawLiteralConst::Integer(
                    read_layout_lua_integer(reader, layout, "LNUM integer", "lua51")?,
                ),
                LUA_TSTRING => {
                    let value =
                        self.parse_string(reader, layout)?
                            .ok_or(ParseError::UnsupportedValue {
                                field: "string constant length",
                                value: 0,
                            })?;
                    RawLiteralConst::String(value)
                }
                _ => return Err(ParseError::InvalidConstantTag { offset, tag }),
            })
        })?;

        Ok(RawConstPool {
            common: RawConstPoolCommon {
                literals: literals.into(),
            },
            extra: DialectConstPoolExtra::Lua51,
        })
    }

    fn parse_children(
        &self,
        reader: &mut BinaryReader<'_>,
        layout: &PucLuaChunkLayout,
        parent_source: Option<&RawString>,
        order: OpcodeOrder,
        depth: usize,
    ) -> Result<Vec<RawProto>, ParseError> {
        let child_count = read_sized_u32(reader, layout, "child proto count")?;
        collect_counted(reader, child_count, 1, |reader| {
            self.parse_proto(reader, layout, parent_source, Some(order), depth + 1)
        })
    }

    fn parse_debug_info(
        &self,
        reader: &mut BinaryReader<'_>,
        layout: &PucLuaChunkLayout,
        raw_instruction_words: usize,
    ) -> Result<RawDebugInfo, ParseError> {
        let line_count = read_sized_u32(reader, layout, "line info count")?;
        let line_info =
            collect_counted(reader, line_count, layout.integer_size.into(), |reader| {
                read_sized_u32(reader, layout, "line info")
            })?;

        let local_count = read_sized_u32(reader, layout, "local var count")?;
        let local_vars = collect_counted(reader, local_count, 1, |reader| {
            let name = self
                .parse_string(reader, layout)?
                .ok_or(ParseError::UnsupportedValue {
                    field: "local var name length",
                    value: 0,
                })?;
            let start_pc = read_sized_u32(reader, layout, "local var startpc")?;
            let end_pc = read_sized_u32(reader, layout, "local var endpc")?;
            Ok(RawLocalVar {
                name,
                start_pc,
                end_pc,
            })
        })?;

        let upvalue_name_count = read_sized_u32(reader, layout, "upvalue name count")?;
        let upvalue_names = collect_counted(reader, upvalue_name_count, 1, |reader| {
            self.parse_string(reader, layout)
        })?;

        if !self.options.mode.is_permissive()
            && !line_info.is_empty()
            && line_info.len() != raw_instruction_words
        {
            return Err(ParseError::UnsupportedValue {
                field: "line info length",
                value: line_info.len() as u64,
            });
        }

        Ok(RawDebugInfo {
            common: RawDebugInfoCommon {
                line_info,
                local_vars,
                upvalue_names,
            },
            extra: DialectDebugExtra::Lua51,
        })
    }

    fn parse_string(
        &self,
        reader: &mut BinaryReader<'_>,
        layout: &PucLuaChunkLayout,
    ) -> Result<Option<RawString>, ParseError> {
        let size = reader.read_u64_sized(layout.size_t_size, layout.endianness, "size_t")?;
        if size == 0 {
            return Ok(None);
        }

        let byte_count = usize::try_from(size).map_err(|_| ParseError::IntegerOverflow {
            field: "string size",
            value: size,
        })?;
        let offset = reader.offset();
        let payload = reader.read_exact(byte_count)?;
        let bytes = match payload.split_last() {
            Some((&0, bytes_without_nul)) => bytes_without_nul,
            _ if self.options.mode.is_permissive() => payload,
            _ => return Err(ParseError::UnterminatedString { offset }),
        };
        Ok(Some(build_raw_string(
            self.options,
            offset,
            bytes,
            byte_count,
        )?))
    }
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
enum OpcodeOrder {
    Standard,
    Archer,
}

/// 5.1 函数总以 RETURN 结束，它在两种已知编号中取值不同（30 / 35），且对方编号中的同值都不能结束函数，
/// 因此末个字最多符合其中一种。这里只做选择，是否真的符合由 [`check_lnum_code`] 判断。
fn select_opcode_order(words: &[RawInstructionWord]) -> OpcodeOrder {
    let is_archer_return = words.last().is_some_and(|last| {
        let opcode = decode_instruction_word(last.word).opcode;
        ARCHER_OPCODES.get(usize::from(opcode)) == Some(&Lua51Opcode::Return)
    });
    if is_archer_return {
        OpcodeOrder::Archer
    } else {
        OpcodeOrder::Standard
    }
}

/// 官方 `luaG_checkcode` 要求函数以 RETURN 结束，且未使用的 B/C 操作数为 0。
/// LNUM 固件可能同时重排 opcode，而 header 不会标明；用这两条加载条件拒绝与编号不符的代码，
/// 避免静默误读。检查解码后的指令而非末个原始字，因为后者可能只是 SETLIST 的数据字。
fn check_lnum_code(instructions: &[RawInstr]) -> Result<(), ParseError> {
    if instructions.is_empty() {
        return Err(ParseError::UnsupportedValue {
            field: "instruction count",
            value: 0,
        });
    }
    for (index, instruction) in instructions.iter().enumerate() {
        let (RawInstrOpcode::Lua51(opcode), DialectInstrExtra::Lua51(extra), Some(word)) = (
            instruction.opcode,
            &instruction.extra,
            instruction.origin.raw_word,
        ) else {
            unreachable!("lua51 codec must produce Lua 5.1 instructions with raw words");
        };
        let fields = decode_instruction_word(word as u32);
        let unused_operands_are_zero = match opcode.operand_kind() {
            Lua51OperandKind::A => fields.b == 0 && fields.c == 0,
            Lua51OperandKind::AB => fields.c == 0,
            // TEST 的 B 在官方 opmode 表中标为已使用，只有 TFORLOOP 要求为 0。
            Lua51OperandKind::AC => opcode != Lua51Opcode::TForLoop || fields.b == 0,
            Lua51OperandKind::ABC | Lua51OperandKind::ABx | Lua51OperandKind::AsBx => true,
        };
        let is_last = index + 1 == instructions.len();
        if !unused_operands_are_zero || (is_last && opcode != Lua51Opcode::Return) {
            return Err(ParseError::UnknownOpcodeOrder {
                pc: extra.pc as usize,
                opcode: fields.opcode,
            });
        }
    }
    Ok(())
}

struct Lua51InstructionCodec<const ARCHER: bool>;

impl<const ARCHER: bool> PucLuaInstructionCodec for Lua51InstructionCodec<ARCHER> {
    type Opcode = Lua51Opcode;
    type Fields = DecodedInstructionFields;
    type ExtraWordPolicy = Lua51ExtraWordPolicy;
    type Operands = Lua51Operands;

    fn decode_fields(word: u32) -> Self::Fields {
        decode_instruction_word(word)
    }

    fn opcode_byte(fields: Self::Fields) -> u8 {
        match ARCHER_OPCODES.get(usize::from(fields.opcode)) {
            Some(&opcode) if ARCHER => opcode as u8,
            _ => fields.opcode,
        }
    }

    fn decode_operands(opcode: Self::Opcode, fields: Self::Fields) -> Self::Operands {
        opcode.decode_operands(fields)
    }

    fn extra_word_policy(opcode: Self::Opcode) -> Self::ExtraWordPolicy {
        opcode.extra_word_policy()
    }

    fn should_read_extra_word(policy: Self::ExtraWordPolicy, fields: Self::Fields) -> bool {
        matches!(policy, Lua51ExtraWordPolicy::SetListWordIfCZero) && fields.c == 0
    }

    fn opcode_label(opcode: Self::Opcode) -> &'static str {
        opcode.label()
    }

    fn extra_arg_opcode() -> Self::Opcode {
        unreachable!("lua51 SETLIST helper word is raw data, not an EXTRAARG opcode")
    }

    fn extra_arg_ax(fields: Self::Fields) -> u32 {
        fields.ax
    }

    fn read_extra_word(
        words: &[RawInstructionWord],
        pc: usize,
        _opcode: Self::Opcode,
    ) -> Result<u32, ParseError> {
        let Some(extra_word) = words.get(pc + 1).copied() else {
            return Err(ParseError::MissingSetListWord { pc });
        };
        Ok(extra_word.word)
    }

    fn wrap_opcode(opcode: Self::Opcode) -> RawInstrOpcode {
        RawInstrOpcode::Lua51(opcode)
    }

    fn wrap_operands(operands: Self::Operands) -> RawInstrOperands {
        RawInstrOperands::Lua51(operands)
    }

    fn wrap_extra(pc: u32, word_len: u8, setlist_extra_arg: Option<u32>) -> DialectInstrExtra {
        DialectInstrExtra::Lua51(Lua51InstrExtra {
            pc,
            word_len,
            setlist_extra_arg,
        })
    }
}
