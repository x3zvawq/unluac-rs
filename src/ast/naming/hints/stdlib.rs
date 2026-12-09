//! 根据小型标准库签名表为实参与返回值提供命名提示。只消费直接调用及当前 AST 的显式写入，
//! 不追踪库别名，不把标准库拼写当作函数身份或运行语义证明。

use std::collections::BTreeSet;

use crate::ast::visit::{AstVisitor, visit_block};
use crate::ast::{
    AstCallExpr, AstCallKind, AstExpr, AstFunctionExpr, AstFunctionName, AstGlobalBindingTarget,
    AstLValue, AstModule, AstNameRef, AstStmt, AstTableField, AstTableKey, ProtoId,
};

use super::expressions::lowercase_leading_word;
use super::{
    FunctionHints, NameSource, final_binding_from_name_ref, register_binding_hint,
    register_param_hint,
};
use crate::ast::naming::support::normalize_identifier;

struct Signature {
    root: &'static str,
    member: &'static str,
    required: usize,
    params: &'static [&'static str],
}

impl Signature {
    const fn new(
        root: &'static str,
        member: &'static str,
        required: usize,
        params: &'static [&'static str],
    ) -> Self {
        Self {
            root,
            member,
            required,
            params,
        }
    }
}

// 参数位置来自 Lua reference manual 的 Standard Libraries；名称展开缩写以便阅读。
// https://www.lua.org/manual/5.4/manual.html#6
// 这里只列各受支持方言共有的稳定形状。可选尾参数用 required 表示，中间可选参数
// 必须拆成不相交的 arity 条目，不能把 table.insert(list, value) 的 value 命名为 position。
const SIGNATURES: &[Signature] = &[
    Signature::new("os", "date", 0, &["format", "time"]),
    Signature::new("os", "difftime", 2, &["end_time", "start_time"]),
    Signature::new("string", "sub", 2, &["text", "start_index", "end_index"]),
    Signature::new("string", "byte", 1, &["text", "start_index", "end_index"]),
    Signature::new(
        "string",
        "find",
        2,
        &["text", "pattern", "start_index", "plain"],
    ),
    Signature::new("string", "match", 2, &["text", "pattern", "start_index"]),
    Signature::new(
        "string",
        "gsub",
        3,
        &["text", "pattern", "replacement", "limit"],
    ),
    Signature::new(
        "table",
        "concat",
        1,
        &["list", "separator", "start_index", "end_index"],
    ),
    Signature::new("table", "insert", 2, &["list", "value"]),
    Signature::new("table", "insert", 3, &["list", "position", "value"]),
    Signature::new("table", "remove", 1, &["list", "position"]),
    Signature::new("table", "sort", 1, &["list", "compare"]),
    Signature::new("math", "random", 1, &["upper"]),
    Signature::new("math", "random", 2, &["lower", "upper"]),
    Signature::new("tonumber", "", 1, &["value", "base"]),
    Signature::new("rawget", "", 2, &["tbl", "key"]),
    Signature::new("rawset", "", 3, &["tbl", "key", "value"]),
    Signature::new("pairs", "", 1, &["tbl"]),
    Signature::new("ipairs", "", 1, &["list"]),
];

pub(super) fn collect_library_writes(module: &AstModule) -> LibraryWrites {
    let mut writes = LibraryWrites::default();
    visit_block(&module.body, &mut writes);
    writes
}

pub(super) fn collect_hints(
    module: &AstModule,
    writes: &LibraryWrites,
    hints: &mut [FunctionHints],
) {
    let mut collector = SignatureHints {
        hints,
        writes,
        functions: vec![module.entry_function],
    };
    visit_block(&module.body, &mut collector);
}

/// 标准库调用的返回值槽位匹配结果。
pub(super) enum StdlibReturnMatch {
    /// 命中标准库并存在该槽位的角色名或形状提示。
    Matched(String, NameSource),
    /// 命中标准库，但当前接收槽位超出其明确返回角色（应回退为 `result`，不再拿函数名当变量名）。
    MatchedNoSlot,
    /// 非标准库调用，或对应库在模块中被显式覆写。
    NotStdlib,
}

/// 为未在模块中被覆写的标准库调用返回指定接收槽位的角色名或形状提示。
///
/// 仅对函数名本身是动词/操作/多返协议的 API 指定角色名；像 `math.min`、`math.max`、
/// `os.date`、`debug.traceback` 这类本身已是清晰名词的调用留给通用调用名规则保留语义。
pub(super) fn return_hint(
    call: &AstCallExpr,
    slot_index: usize,
    writes: &LibraryWrites,
) -> StdlibReturnMatch {
    let Some((root, member)) = direct_call_path(&call.callee) else {
        return StdlibReturnMatch::NotStdlib;
    };
    if writes.contains(root) {
        return StdlibReturnMatch::NotStdlib;
    }

    if root == "setmetatable" && member.is_empty() {
        return setmetatable_return_hint(call, slot_index);
    }
    if root == "select" && member.is_empty() {
        if matches!(call.args.first(), Some(AstExpr::String(s)) if s.as_utf8() == Some("#")) {
            return if slot_index == 0 {
                StdlibReturnMatch::Matched("count".to_owned(), NameSource::NumberShape)
            } else {
                StdlibReturnMatch::MatchedNoSlot
            };
        }
        return StdlibReturnMatch::NotStdlib;
    }

    let slots: &[(&'static str, NameSource)] = match (root, member) {
        ("pcall" | "xpcall", "") => &[
            ("ok", NameSource::LibrarySignature),
            ("result", NameSource::LibrarySignature),
        ],
        ("tonumber", "") => &[("num", NameSource::NumberShape)],
        ("tostring", "") => &[("str", NameSource::StringShape)],
        ("type" | "typeof", "") => &[("kind", NameSource::LibrarySignature)],
        ("getmetatable", "") => &[("mt", NameSource::LibrarySignature)],
        ("next", "") => &[
            ("key", NameSource::LibrarySignature),
            ("value", NameSource::LibrarySignature),
        ],
        ("load" | "loadstring" | "loadfile", "") => &[
            ("chunk", NameSource::LibrarySignature),
            ("err", NameSource::LibrarySignature),
        ],
        (
            "math",
            "floor" | "ceil" | "abs" | "fmod" | "modf" | "random" | "sqrt" | "exp" | "log"
            | "log10" | "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "atan2" | "deg"
            | "rad" | "pow" | "clamp" | "round" | "sign" | "noise",
        ) => &[("num", NameSource::NumberShape)],
        ("string", "len") => &[("length", NameSource::NumberShape)],
        (
            "string",
            "sub" | "format" | "rep" | "lower" | "upper" | "reverse" | "char" | "dump" | "pack",
        ) => &[("str", NameSource::StringShape)],
        ("string", "gsub") => &[
            ("str", NameSource::StringShape),
            ("count", NameSource::NumberShape),
        ],
        ("string", "find") => &[
            ("start_index", NameSource::LibrarySignature),
            ("end_index", NameSource::LibrarySignature),
        ],
        ("string", "byte") => &[("byte", NameSource::NumberShape)],
        ("string", "split") => &[("parts", NameSource::TableShape)],
        ("table", "concat") => &[("str", NameSource::StringShape)],
        ("table", "pack" | "create" | "clone") => &[("tbl", NameSource::TableShape)],
        ("table", "find") => &[("index", NameSource::NumberShape)],
        ("table", "remove") => &[("item", NameSource::CallResult)],
        ("os", "time" | "clock") => &[("time", NameSource::LibrarySignature)],
        ("os", "difftime") => &[("delta", NameSource::NumberShape)],
        ("os", "getenv") => &[("env", NameSource::LibrarySignature)],
        ("io", "open" | "popen" | "tmpfile") => &[
            ("file", NameSource::LibrarySignature),
            ("err", NameSource::LibrarySignature),
        ],
        ("debug", "getinfo") => &[("info", NameSource::LibrarySignature)],
        ("debug", "getmetatable") => &[("mt", NameSource::LibrarySignature)],
        ("debug", "getlocal" | "getupvalue") => &[
            ("name", NameSource::LibrarySignature),
            ("value", NameSource::LibrarySignature),
        ],
        ("coroutine", "create" | "running") => &[("co", NameSource::LibrarySignature)],
        ("coroutine", "wrap") => &[("fn", NameSource::FunctionShape)],
        ("coroutine", "resume") => &[
            ("ok", NameSource::LibrarySignature),
            ("result", NameSource::LibrarySignature),
        ],
        ("utf8", "len") => &[("length", NameSource::NumberShape)],
        ("utf8", "char") => &[("str", NameSource::StringShape)],
        ("utf8", "codepoint") => &[("code", NameSource::NumberShape)],
        _ => return StdlibReturnMatch::NotStdlib,
    };

    match slots.get(slot_index) {
        Some((name, source)) => StdlibReturnMatch::Matched((*name).to_owned(), *source),
        None => StdlibReturnMatch::MatchedNoSlot,
    }
}

pub(super) fn is_ipairs_iterator(iterator: &[AstExpr], writes: &LibraryWrites) -> bool {
    let [AstExpr::Call(call)] = iterator else {
        return false;
    };
    matches!(direct_call_path(&call.callee), Some(("ipairs", ""))) && !writes.contains("ipairs")
}

fn setmetatable_return_hint(call: &AstCallExpr, slot_index: usize) -> StdlibReturnMatch {
    if slot_index != 0 {
        return StdlibReturnMatch::MatchedNoSlot;
    }
    if let [AstExpr::TableConstructor(table), metatable] = call.args.as_slice() {
        // 1) `setmetatable({ ... }, { __index = Class })`：显式原型继承。
        if let AstExpr::TableConstructor(mt_table) = metatable
            && let Some(class_expr) = find_index_prototype(mt_table)
            && let Some(name) = class_instance_name(class_expr, false)
        {
            return StdlibReturnMatch::Matched(name, NameSource::CallResult);
        }
        // 2) `setmetatable({}, Class)`：空表配大写类名作为元表构造实例，避开 `mt`/`*Meta` 等元表名。
        if table.fields.is_empty()
            && let Some(name) = class_instance_name(metatable, true)
        {
            return StdlibReturnMatch::Matched(name, NameSource::CallResult);
        }
    }
    // `setmetatable(t, mt)` 始终返回原表 `t`。
    StdlibReturnMatch::Matched("tbl".to_owned(), NameSource::TableShape)
}

fn find_index_prototype(mt_table: &crate::ast::AstTableConstructor) -> Option<&AstExpr> {
    mt_table.fields.iter().find_map(|field| {
        let AstTableField::Record(record) = field else {
            return None;
        };
        let is_index = match &record.key {
            AstTableKey::Name(name) => name == "__index",
            AstTableKey::Expr(AstExpr::String(name)) => name.as_utf8() == Some("__index"),
            _ => false,
        };
        is_index.then_some(&record.value)
    })
}

fn class_instance_name(expr: &AstExpr, require_pascal_case: bool) -> Option<String> {
    let leaf = match expr {
        AstExpr::Var(AstNameRef::Global(global)) => global.text.as_str(),
        AstExpr::FieldAccess(access) => access.field.as_str(),
        _ => return None,
    };
    if is_metatable_like_name(leaf) {
        return None;
    }
    if require_pascal_case && !leaf.starts_with(|c: char| c.is_ascii_uppercase()) {
        return None;
    }
    let normalized = normalize_identifier(leaf)?;
    Some(lowercase_leading_word(&normalized))
}

fn is_metatable_like_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "mt" | "meta" | "metatable" | "self" | "_g" | "_env"
    ) {
        return true;
    }
    name.ends_with("Meta")
        || name.ends_with("Metatable")
        || name.ends_with("MT")
        || lower.ends_with("_mt")
        || lower.ends_with("_meta")
        || lower.ends_with("_metatable")
}

// 只做一次模块级写入收集。命名无需证明调用顺序；出现显式替换就放弃该库提示，
// 包括子函数里的写入。别名写入、宿主注入等动态行为不在这份只读语法事实的能力内。
#[derive(Default)]
pub(super) struct LibraryWrites(BTreeSet<String>);

impl LibraryWrites {
    pub(super) fn contains(&self, root: &str) -> bool {
        self.0.contains(root)
    }

    #[cfg(test)]
    pub(super) fn with_overridden(names: &[&str]) -> Self {
        Self(names.iter().map(|name| (*name).to_owned()).collect())
    }

    fn record(&mut self, name: &AstNameRef) {
        if let AstNameRef::Global(global) = name {
            self.0.insert(global.text.clone());
        }
    }
}

impl AstVisitor for LibraryWrites {
    fn visit_lvalue(&mut self, target: &AstLValue) {
        match target {
            AstLValue::Name(name) => self.record(name),
            AstLValue::FieldAccess(access) => {
                if let Some(name) = direct_global(&access.base) {
                    self.record(name);
                }
            }
            AstLValue::IndexAccess(access) => {
                if let Some(name) = direct_global(&access.base) {
                    self.record(name);
                }
            }
        }
    }

    fn visit_stmt(&mut self, stmt: &AstStmt) {
        match stmt {
            AstStmt::FunctionDecl(decl) => {
                let (AstFunctionName::Plain(path) | AstFunctionName::Method(path, _)) =
                    &decl.target;
                self.record(&path.root);
            }
            AstStmt::GlobalDecl(decl) if !decl.values.is_empty() => {
                for binding in &decl.bindings {
                    if let AstGlobalBindingTarget::Name(name) = &binding.target {
                        self.0.insert(name.text.clone());
                    }
                }
            }
            _ => {}
        }
    }
}

fn direct_global(expr: &AstExpr) -> Option<&AstNameRef> {
    match expr {
        AstExpr::Var(name @ AstNameRef::Global(_)) => Some(name),
        _ => None,
    }
}

struct SignatureHints<'a> {
    hints: &'a mut [FunctionHints],
    writes: &'a LibraryWrites,
    functions: Vec<ProtoId>,
}

impl SignatureHints<'_> {
    fn call(&mut self, call: &AstCallExpr) {
        if matches!(
            call.args.last(),
            Some(AstExpr::Call(_) | AstExpr::MethodCall(_) | AstExpr::VarArg)
        ) {
            // 开放尾包宽度未知，不能据 AST operand 数判断重载。
            return;
        }
        let Some((root, member)) = direct_call_path(&call.callee) else {
            return;
        };
        if self.writes.0.contains(root) {
            return;
        }
        let Some(signature) = SIGNATURES.iter().find(|signature| {
            signature.root == root
                && signature.member == member
                && (signature.required..=signature.params.len()).contains(&call.args.len())
        }) else {
            return;
        };
        let function = *self
            .functions
            .last()
            .expect("entry function is always present");
        for (arg, name) in call.args.iter().zip(signature.params) {
            let AstExpr::Var(binding) = arg else {
                continue;
            };
            if let AstNameRef::Param(param) = binding {
                register_param_hint(
                    function,
                    *param,
                    name,
                    NameSource::LibrarySignature,
                    self.hints,
                );
            } else if let Some(binding) = final_binding_from_name_ref(binding) {
                register_binding_hint(
                    function,
                    binding,
                    (*name).to_owned(),
                    NameSource::LibrarySignature,
                    self.hints,
                );
            }
        }
    }
}

impl AstVisitor for SignatureHints<'_> {
    fn visit_expr(&mut self, expr: &AstExpr) {
        if let AstExpr::Call(call) = expr {
            self.call(call);
        }
    }

    fn visit_call(&mut self, call: &AstCallKind) {
        if let AstCallKind::Call(call) = call {
            self.call(call);
        }
    }

    fn visit_function_expr(&mut self, function: &AstFunctionExpr) -> bool {
        self.functions.push(function.function);
        true
    }

    fn leave_function_expr(&mut self, _function: &AstFunctionExpr) {
        self.functions.pop();
    }
}

fn direct_call_path(callee: &AstExpr) -> Option<(&str, &str)> {
    let (root, member) = match callee {
        AstExpr::Var(AstNameRef::Global(name)) => return Some((&name.text, "")),
        AstExpr::FieldAccess(access) => (&access.base, access.field.as_str()),
        AstExpr::IndexAccess(access) => {
            let AstExpr::String(member) = &access.index else {
                return None;
            };
            (&access.base, member.as_utf8()?)
        }
        _ => return None,
    };
    let AstExpr::Var(AstNameRef::Global(root)) = root else {
        return None;
    };
    Some((&root.text, member))
}
