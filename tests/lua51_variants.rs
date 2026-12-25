//! OpenWrt 系 Lua 5.1 变体的解析合同：同一源码的变体 chunk 必须得到与官方 5.1 相同的反编译结果，
//! 无法确认的格式必须显式报错。fixture 的生成方式见 `lua51_variants/README.md`。

use unluac::decompile::{
    DecompileDialect, DecompileError, DecompileOptions, decompile, generate_proto_source,
};
use unluac::parser::{
    DialectInstrExtra, Lua51Opcode, ParseError, ParseMode, ParseOptions, RawInstrOpcode,
    parse_chunk_with_dialect,
};

const STOCK: &[u8] = include_bytes!("lua51_variants/stock.luac");
const STOCK_STRIPPED: &[u8] = include_bytes!("lua51_variants/stock_stripped.luac");
const OPENWRT: &[u8] = include_bytes!("lua51_variants/openwrt.luac");
const OPENWRT_STRIPPED: &[u8] = include_bytes!("lua51_variants/openwrt_stripped.luac");
const ARCHER: &[u8] = include_bytes!("lua51_variants/tplink_archer.luac");
const ARCHER_STRIPPED: &[u8] = include_bytes!("lua51_variants/tplink_archer_stripped.luac");

const LNUM_HEADER: &[u8] = b"\x1bLua\x51\x00\x01\x04\x04\x04\x08\x04";
const HEADER_NUMBER_SIZE: usize = 10;
const HEADER_NUMBER_KIND: usize = 11;

fn source(chunk: &[u8]) -> String {
    let result = decompile(chunk, DecompileOptions::default()).expect("chunk should decompile");
    result.state.generated.expect("generated source").source
}

fn parse_error(chunk: &[u8]) -> ParseError {
    match decompile(chunk, DecompileOptions::default()) {
        Err(DecompileError::Parse(error)) => error,
        Err(error) => panic!("expected a parse error, got {error}"),
        Ok(_) => panic!("expected a parse error, got source"),
    }
}

/// 手工拼出 stripped LNUM 函数，用于编译器不会产出或体积过大的指令序列。
fn proto(code: &[u32], constants: &[Vec<u8>], children: &[Vec<u8>]) -> Vec<u8> {
    let mut out = vec![0; 12]; // source、linedefined、lastlinedefined
    out.extend([0, 0, 2, 4]); // nups、numparams、is_vararg、maxstacksize
    out.extend((code.len() as u32).to_le_bytes());
    out.extend(code.iter().flat_map(|word| word.to_le_bytes()));
    out.extend((constants.len() as u32).to_le_bytes());
    out.extend(constants.concat());
    out.extend((children.len() as u32).to_le_bytes());
    out.extend(children.concat());
    out.extend([0; 12]); // lineinfo、locvars、upvalue names
    out
}

fn int(value: i32) -> Vec<u8> {
    [&[9][..], &value.to_le_bytes()].concat()
}

fn float(value: f64) -> Vec<u8> {
    [&[3][..], &value.to_le_bytes()].concat()
}

/// `return K0`
fn return_constant(constant: Vec<u8>) -> Vec<u8> {
    let code = [abx(1, 0, 0), abc(30, 0, 2, 0), abc(30, 0, 1, 0)];
    lnum_chunk(&proto(&code, &[constant], &[]))
}

fn lnum_chunk(main: &[u8]) -> Vec<u8> {
    [LNUM_HEADER, main].concat()
}

const fn abc(opcode: u32, a: u32, b: u32, c: u32) -> u32 {
    opcode | a << 6 | c << 14 | b << 23
}

const fn abx(opcode: u32, a: u32, bx: u32) -> u32 {
    opcode | a << 6 | bx << 14
}

#[test]
fn openwrt_chunks_match_stock_output() {
    assert_eq!(source(OPENWRT), source(STOCK));
    assert_eq!(source(OPENWRT_STRIPPED), source(STOCK_STRIPPED));
    let source = source(OPENWRT);
    assert!(
        source.contains("{ 0, 7, -5, 2147483647, -2147483647, 4294967296, 0.5 }"),
        "source:\n{source}"
    );
}

#[test]
fn openwrt_integers_and_floats_stay_distinct() {
    // LNUM 中 `0 * -1` 是整数 0，`0.0 * -1` 是 -0.0，再作除数时结果符号相反。
    for (constant, expected) in [
        (int(0), "return 0"),
        (float(0.0), "return 0.0"),
        (int(i32::MAX), "return 2147483647"),
        // `-2147483648` 会先把 2147483648 读成浮点，再取负。
        (int(i32::MIN), "return (-2147483647 - 1)"),
        (float(f64::from(i32::MAX)), "return 2147483647.0"),
        (float(f64::from(i32::MIN)), "return -2147483648.0"),
        (float(-5.0), "return -5.0"),
        // 超出 int32 的字面量本来就读成浮点，无需 `.0`。
        (float(4294967296.0), "return 4294967296"),
    ] {
        let source = source(&return_constant(constant));
        assert!(
            source.lines().any(|line| line == expected),
            "source:\n{source}"
        );
    }
    let mut stock = return_constant(float(0.0));
    stock[HEADER_NUMBER_KIND] = 0;
    assert!(source(&stock).lines().any(|line| line == "return 0"));
}

#[test]
fn openwrt_integers_survive_single_precision_numbers() {
    let mut chunk = return_constant(int(16_777_217));
    chunk[HEADER_NUMBER_SIZE] = 4;
    assert!(source(&chunk).contains("return 16777217"));
}

#[test]
fn openwrt_single_precision_floats_stay_floats() {
    // f32 的 2147483648 最短写作 2147483600，不带 `.0` 就会被读成整数。
    let constant = [&[3][..], &2_147_483_648_f32.to_le_bytes()].concat();
    let mut chunk = return_constant(constant);
    chunk[HEADER_NUMBER_SIZE] = 4;
    let source = source(&chunk);
    assert!(source.contains("return 2147483600.0"), "source:\n{source}");
}

#[test]
fn openwrt_float_loop_step_is_not_omitted() {
    // LOADK R0..R2; FORPREP R0; FORLOOP R0; RETURN
    let code = [
        abx(1, 0, 0),
        abx(1, 1, 0),
        abx(1, 2, 1),
        abx(32, 0, 131_071),
        abx(31, 0, 131_070),
        abc(30, 0, 1, 0),
    ];
    for (step, expected) in [(int(1), "= 0, 0 do"), (float(1.0), "= 0, 0, 1.0 do")] {
        let source = source(&lnum_chunk(&proto(&code, &[int(0), step], &[])));
        assert!(source.contains(expected), "source:\n{source}");
    }
}

#[test]
fn openwrt_floats_stay_distinct_in_single_function_output() {
    // `return function() return 0.0 end`
    let child = return_constant(float(0.0)).split_off(LNUM_HEADER.len());
    let code = [abx(36, 0, 0), abc(30, 0, 2, 0), abc(30, 0, 1, 0)];
    let chunk = lnum_chunk(&proto(&code, &[], &[child]));
    let options = DecompileOptions::default();
    let result = decompile(&chunk, options.clone()).expect("chunk should decompile");
    let source = generate_proto_source(&result, 1, &options.generate, "utf-8")
        .expect("proto should generate")
        .expect("proto should exist");
    assert!(source.contains("return 0.0"), "source:\n{source}");
}

#[test]
fn truncated_integer_constant_is_an_eof_error() {
    // 其后还有一个常量，使后续读取的错误与整数自身的错误可区分。
    let code = [abc(30, 0, 1, 0)];
    let chunk = lnum_chunk(&proto(&code, &[int(7), int(8)], &[]));
    let tag = chunk.len() - 16 - 2 * int(7).len();
    assert_eq!(chunk[tag..tag + 5], int(7));
    for kept in 1..4 {
        let error = parse_error(&chunk[..tag + 1 + kept]);
        assert!(
            matches!(
                error,
                ParseError::UnexpectedEof { offset, requested: 4, remaining }
                    if offset == tag + 1 && remaining == kept
            ),
            "{error}"
        );
    }
}

#[test]
fn other_lnum_number_kinds_are_refused() {
    for number_kind in [2, 8, 0x84] {
        let mut chunk = OPENWRT.to_vec();
        chunk[HEADER_NUMBER_KIND] = number_kind;
        assert!(matches!(
            parse_error(&chunk),
            ParseError::UnsupportedValue { value, .. } if value == u64::from(number_kind)
        ));
        let modes = [ParseMode::Strict, ParseMode::Permissive];
        for mode in modes {
            let options = ParseOptions {
                mode,
                ..ParseOptions::default()
            };
            assert!(matches!(
                parse_chunk_with_dialect(DecompileDialect::Lua51, &chunk, options),
                Err(ParseError::UnsupportedValue { value, .. }) if value == u64::from(number_kind)
            ));
        }
    }
}

#[test]
fn integer_tag_stays_invalid_under_a_stock_header() {
    for number_kind in [0, 1] {
        let mut chunk = OPENWRT.to_vec();
        chunk[HEADER_NUMBER_KIND] = number_kind;
        assert!(matches!(
            parse_error(&chunk),
            ParseError::InvalidConstantTag { tag: 9, .. }
        ));
    }
}

#[test]
fn operand_that_lua_marks_as_used_may_be_nonzero() {
    // 官方 opmode 表把 TEST 的 B 标为已使用，加载时不要求为 0。
    let code = [abc(26, 0, 1, 0), abx(22, 0, 131_071), abc(30, 0, 1, 0)];
    source(&lnum_chunk(&proto(&code, &[], &[])));
}

#[test]
fn unknown_opcode_order_is_refused() {
    for (code, bad_pc, bad_opcode) in [
        // 末条为 VARARG：在任何已知编号中都不是 RETURN。
        (&[abc(37, 0, 1, 0)][..], 0, 37),
        // 末个原始字是 SETLIST 的数据字，只是数值碰巧等于 RETURN。
        (&[abc(34, 0, 0, 0), 30], 0, 34),
        // 末条是 RETURN，但 RETURN 与 MOVE 的 C、CLOSE 的 B/C 和 TFORLOOP 的 B 都必须为 0。
        (&[abc(30, 0, 1, 1)], 0, 30),
        (&[abc(0, 0, 0, 1), abc(30, 0, 1, 0)], 0, 0),
        (&[abc(35, 0, 0, 1), abc(30, 0, 1, 0)], 0, 35),
        (&[abc(35, 0, 2, 0), abc(30, 0, 1, 0)], 0, 35),
        (&[abc(33, 0, 1, 1), abc(30, 0, 1, 0)], 0, 33),
        // Archer 编号中同样的四种情况。
        (&[abc(31, 0, 0, 0), 35], 0, 31),
        (&[abc(35, 0, 1, 1)], 0, 35),
        (&[abc(32, 0, 2, 0), abc(35, 0, 1, 0)], 0, 32),
        (&[abc(30, 0, 1, 1), abc(35, 0, 1, 0)], 0, 30),
    ] {
        let error = parse_error(&lnum_chunk(&proto(code, &[], &[])));
        assert!(
            matches!(
                error,
                ParseError::UnknownOpcodeOrder { pc, opcode } if (pc, opcode) == (bad_pc, bad_opcode)
            ),
            "{error}"
        );
    }
    let empty = proto(&[], &[], &[]);
    assert!(matches!(
        parse_error(&lnum_chunk(&empty)),
        ParseError::UnsupportedValue { .. }
    ));
}

#[test]
fn archer_chunks_match_stock_output() {
    assert_ne!(ARCHER, OPENWRT);
    assert_eq!(source(ARCHER), source(STOCK));
    assert_eq!(source(ARCHER_STRIPPED), source(STOCK_STRIPPED));
}

#[test]
fn archer_setlist_data_word_is_not_renumbered() {
    // NEWTABLE R0; LOADK R1 K0; SETLIST R0 1 0; 数据字 1（作为 opcode 会被重排）; RETURN R0; RETURN
    let code = [
        abc(5, 0, 1, 0),
        abx(8, 1, 0),
        abc(31, 0, 1, 0),
        1,
        abc(35, 0, 2, 0),
        abc(35, 0, 1, 0),
    ];
    let chunk = lnum_chunk(&proto(&code, &[int(7)], &[]));
    let raw = parse_chunk_with_dialect(DecompileDialect::Lua51, &chunk, ParseOptions::default())
        .expect("chunk should parse");
    let DialectInstrExtra::Lua51(setlist) = raw.main.common.instructions[2].extra else {
        panic!("expected a Lua 5.1 instruction");
    };
    assert_eq!((setlist.word_len, setlist.setlist_extra_arg), (2, Some(1)));
    assert!(
        source(&chunk).contains("return { 7 }"),
        "source:\n{}",
        source(&chunk)
    );
}

#[test]
fn functions_with_different_opcode_orders_are_refused() {
    for (parent, child) in [(30, 35), (35, 30)] {
        let child = proto(&[abc(child, 0, 1, 0)], &[], &[]);
        let main = proto(&[abc(parent, 0, 1, 0)], &[], &[child]);
        let error = parse_error(&lnum_chunk(&main));
        assert!(
            matches!(error, ParseError::MixedOpcodeOrder { .. }),
            "{error}"
        );
    }
}

#[test]
fn archer_order_is_not_considered_under_a_stock_header() {
    // 官方 header 下 35 就是 CLOSE，即使出现在末条也按标准编号解码。
    let mut chunk = lnum_chunk(&proto(&[abc(35, 0, 1, 0)], &[], &[]));
    chunk[HEADER_NUMBER_KIND] = 0;
    let raw = parse_chunk_with_dialect(DecompileDialect::Lua51, &chunk, ParseOptions::default())
        .expect("chunk should parse");
    assert_eq!(
        raw.main.common.instructions[0].opcode,
        RawInstrOpcode::Lua51(Lua51Opcode::Close)
    );
}
