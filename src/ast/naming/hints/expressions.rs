//! 从最终表达式提取形状和调用候选名；这些只是阅读提示，不作为类型或改写证明。

use super::stdlib::{self, LibraryWrites, StdlibReturnMatch};
use crate::ast::naming::{NameSource, support::normalize_identifier};
use crate::ast::{AstBinaryOpKind, AstExpr, AstLValue, AstNameRef, AstTableField, AstUnaryOpKind};

/// 仅真正开放的尾调用/vararg 可以为后续多个 binding 提供初始化提示，并返回目标槽在尾表达式中的 0-based 偏移。
pub(super) fn initializer_with_slot(values: &[AstExpr], index: usize) -> Option<(&AstExpr, usize)> {
    if let Some(expr) = values.get(index) {
        return Some((expr, 0));
    }
    let last_index = values.len().checked_sub(1)?;
    let last = &values[last_index];
    matches!(
        last,
        AstExpr::Call(_) | AstExpr::MethodCall(_) | AstExpr::VarArg
    )
    .then_some((last, index - last_index))
}

pub(super) fn field_name(target: &AstLValue) -> Option<&str> {
    match target {
        AstLValue::FieldAccess(access) => Some(&access.field),
        AstLValue::IndexAccess(access) => match &access.index {
            AstExpr::String(key) => key.as_utf8(),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn candidate_from_expr(
    expr: &AstExpr,
    result_slot: usize,
    writes: &LibraryWrites,
) -> Option<(String, NameSource)> {
    let (name, source) = match expr {
        AstExpr::Boolean(_) => ("ok".to_owned(), NameSource::BoolShape),
        AstExpr::LogicalAnd(_) | AstExpr::LogicalOr(_) => {
            // and/or 返回操作数，只有值域已证明为 boolean 时才给布尔名字。
            return expr
                .is_boolean_valued()
                .then(|| ("ok".to_owned(), NameSource::BoolShape));
        }
        AstExpr::FieldAccess(access) => {
            (normalize_identifier(&access.field)?, NameSource::FieldName)
        }
        AstExpr::IndexAccess(access) => {
            let name = if let AstExpr::String(key) = &access.index {
                normalize_identifier(key.as_utf8()?)?
            } else {
                index_base_name(&access.base)?
            };
            (name, NameSource::FieldName)
        }
        AstExpr::TableConstructor(table) => (
            if !table.fields.is_empty()
                && table
                    .fields
                    .iter()
                    .all(|field| matches!(field, AstTableField::Array(_)))
            {
                "arr"
            } else {
                "tbl"
            }
            .to_owned(),
            NameSource::TableShape,
        ),
        AstExpr::FunctionExpr(_) => ("fn".to_owned(), NameSource::FunctionShape),
        AstExpr::Call(call) => {
            if result_slot == 0
                && matches!(&call.callee, AstExpr::Var(AstNameRef::Global(global)) if global.text == "require")
                && let [AstExpr::String(path)] = call.args.as_slice()
                && let Some(path) = path.as_utf8()
                && let Some(leaf) = path.rsplit(['.', '/', '\\']).find(|part| !part.is_empty())
                && let Some(name) = normalize_identifier(leaf)
            {
                return Some((name, NameSource::ModulePath));
            }
            match stdlib::return_hint(call, result_slot, writes) {
                StdlibReturnMatch::Matched(name, source) => return Some((name, source)),
                StdlibReturnMatch::MatchedNoSlot => {
                    return Some(("result".to_owned(), NameSource::ResultShape));
                }
                StdlibReturnMatch::NotStdlib => {}
            }
            call_result_name(&call.callee)
                .map(|name| (name, NameSource::CallResult))
                .unwrap_or_else(|| ("result".to_owned(), NameSource::ResultShape))
        }
        AstExpr::MethodCall(call) => method_result_name(&call.receiver, &call.method)
            .map(|name| (name, NameSource::CallResult))
            .unwrap_or_else(|| ("result".to_owned(), NameSource::ResultShape)),
        AstExpr::SingleValue(inner) => return candidate_from_expr(inner, result_slot, writes),
        AstExpr::VarArg => ("value".to_owned(), NameSource::ResultShape),
        AstExpr::Integer(_) | AstExpr::Number(_) | AstExpr::Int64(_) | AstExpr::UInt64(_) => {
            ("num".to_owned(), NameSource::NumberShape)
        }
        AstExpr::String(_) => ("str".to_owned(), NameSource::StringShape),
        AstExpr::Unary(unary) => match unary.op {
            AstUnaryOpKind::Length => ("length".to_owned(), NameSource::NumberShape),
            AstUnaryOpKind::Neg | AstUnaryOpKind::BitNot => {
                ("num".to_owned(), NameSource::NumberShape)
            }
            AstUnaryOpKind::Not => ("ok".to_owned(), NameSource::BoolShape),
        },
        AstExpr::Binary(binary) => match binary.op {
            AstBinaryOpKind::Concat => ("str".to_owned(), NameSource::StringShape),
            AstBinaryOpKind::Eq
            | AstBinaryOpKind::Lt
            | AstBinaryOpKind::Le
            | AstBinaryOpKind::Gt
            | AstBinaryOpKind::Ge => ("ok".to_owned(), NameSource::BoolShape),
            _ => ("num".to_owned(), NameSource::NumberShape),
        },
        AstExpr::Var(AstNameRef::Global(global)) => {
            (normalize_identifier(&global.text)?, NameSource::FieldName)
        }
        _ => return None,
    };
    Some((name, source))
}

fn call_result_name(callee: &AstExpr) -> Option<String> {
    match callee {
        AstExpr::FieldAccess(access) => result_from_verb(&access.field)
            .or_else(|| predicate_result_name(&access.field))
            .or_else(|| constructor_receiver_name(&access.base, &access.field))
            .or_else(|| {
                normalize_identifier(&access.field).map(|name| lowercase_leading_word(&name))
            }),
        AstExpr::Var(AstNameRef::Global(global)) => {
            result_from_verb(&global.text).or_else(|| predicate_result_name(&global.text))
        }
        _ => None,
    }
}

fn method_result_name(receiver: &AstExpr, method: &str) -> Option<String> {
    result_from_verb(method)
        .or_else(|| predicate_result_name(method))
        .or_else(|| constructor_receiver_name(receiver, method))
}

/// `Player.new()` / `Vector3.New()` / `UI.Dialog:Create()` 一类构造器调用以接收者类名命名，
/// 避免把返回值直接叫成 `new` 或 `result`。
fn constructor_receiver_name(receiver: &AstExpr, method: &str) -> Option<String> {
    if !matches!(method, "new" | "New" | "NEW" | "create" | "Create" | "CREATE") {
        return None;
    }
    let leaf = match receiver {
        AstExpr::Var(AstNameRef::Global(global)) => global.text.as_str(),
        AstExpr::FieldAccess(access) => access.field.as_str(),
        _ => return None,
    };
    if matches!(leaf, "self" | "_G" | "_ENV") {
        return None;
    }
    let normalized = normalize_identifier(leaf)?;
    Some(lowercase_leading_word(&normalized))
}

/// `IsOpen` / `isOpen` / `is_open` / `HasBuff` / `CanTake` / `ShouldRetry` 等谓词调用返回布尔判断，
/// 保留完整谓词名称；复用与动词前缀一致的词边界判定以避免误伤 `Island` / `Issue`。
fn predicate_result_name(name: &str) -> Option<String> {
    for prefix in ["is", "has", "can", "should"] {
        let Some(rest) = strip_verb_prefix(name, prefix) else {
            continue;
        };
        if rest.is_empty() || rest.starts_with(|c: char| c.is_ascii_digit()) {
            return None;
        }
        let candidate = if name.as_bytes().get(prefix.len()) == Some(&b'_') {
            format!("{prefix}_{}", lowercase_leading_word(rest))
        } else {
            lowercase_leading_word(name)
        };
        return normalize_identifier(&candidate);
    }
    None
}

// 只裁掉明确的词边界（lowercase / PascalCase / SCREAMING_SNAKE_CASE）；
// `getaway`、`Getaway`、`Builder`、`GETS` 等不能被误拆。标准库 `getenv` 是明确的例外。
fn result_from_verb(name: &str) -> Option<String> {
    if name == "getenv" {
        return Some("env".to_owned());
    }
    for prefix in [
        "get", "find", "load", "create", "fetch", "read", "make", "build", "parse", "new",
        "calc", "compute", "resolve", "lookup", "query", "clone", "copy", "format",
    ] {
        let Some(rest) = strip_verb_prefix(name, prefix) else {
            continue;
        };
        if rest.is_empty() || rest.starts_with(|c: char| c.is_ascii_digit()) {
            return None;
        }
        let candidate = lowercase_leading_word(rest);
        return normalize_identifier(&candidate);
    }
    None
}

fn strip_verb_prefix<'a>(name: &'a str, prefix: &str) -> Option<&'a str> {
    if name.len() <= prefix.len() || !name.is_char_boundary(prefix.len()) {
        return None;
    }
    let (head, tail) = name.split_at(prefix.len());
    let head_bytes = head.as_bytes();
    let prefix_bytes = prefix.as_bytes();
    let is_lower = head == prefix;
    let is_pascal = head_bytes[0].is_ascii_uppercase()
        && head_bytes[0].to_ascii_lowercase() == prefix_bytes[0]
        && head[1..] == prefix[1..];
    let is_upper = head_bytes
        .iter()
        .zip(prefix_bytes)
        .all(|(h, p)| h.is_ascii_uppercase() && h.to_ascii_lowercase() == *p);

    if is_lower || is_pascal {
        if let Some(rest) = tail.strip_prefix('_') {
            return Some(rest);
        }
        if tail.starts_with(|c: char| c.is_ascii_uppercase()) {
            return Some(tail);
        }
    } else if is_upper && let Some(rest) = tail.strip_prefix('_') {
        return Some(rest);
    }
    None
}

/// 将动词后缀规范为自然的小驼峰/小写标识符：
/// - `Player` → `player`，`Buff` → `buff`
/// - `ID` / `NPC` / `NPC_INFO` → `id` / `npc` / `npc_info`
/// - `NPCName` / `HTTPClient` → `npcName` / `httpClient`
pub(super) fn lowercase_leading_word(rest: &str) -> String {
    if !rest.bytes().any(|b| b.is_ascii_lowercase()) {
        return rest.to_ascii_lowercase();
    }
    let upper_run = rest
        .bytes()
        .take_while(|b| b.is_ascii_uppercase())
        .count();
    if upper_run == 0 {
        return rest.to_owned();
    }
    let lower_count = if upper_run == 1 {
        1
    } else if rest.as_bytes().get(upper_run).is_some_and(|b| b.is_ascii_lowercase()) {
        upper_run - 1
    } else {
        upper_run
    };
    let mut out = String::with_capacity(rest.len());
    out.push_str(&rest[..lower_count].to_ascii_lowercase());
    out.push_str(&rest[lower_count..]);
    out
}

fn index_base_name(base: &AstExpr) -> Option<String> {
    match base {
        AstExpr::FieldAccess(access) => Some(singularize(&access.field)),
        AstExpr::IndexAccess(access) => index_base_name(&access.base),
        AstExpr::Var(AstNameRef::Global(global)) => normalize_identifier(&global.text),
        AstExpr::Var(_) => Some("item".to_owned()),
        _ => None,
    }
}

fn singularize(field: &str) -> String {
    let singular = if let Some(stem) = field.strip_suffix("ies") {
        format!("{stem}y")
    } else if let Some(stem) = field.strip_suffix("ches") {
        format!("{stem}ch")
    } else if let Some(stem) = field.strip_suffix("shes") {
        format!("{stem}sh")
    } else if let Some(stem) = field.strip_suffix("sses") {
        format!("{stem}ss")
    } else if let Some(stem) = field.strip_suffix("xes") {
        format!("{stem}x")
    } else {
        field
            .strip_suffix('s')
            .filter(|stem| !stem.is_empty())
            .unwrap_or(field)
            .to_owned()
    };
    normalize_identifier(&singular).unwrap_or_else(|| "item".to_owned())
}

#[cfg(test)]
mod tests {
    use super::super::stdlib::{self, LibraryWrites, StdlibReturnMatch};
    use super::{
        call_result_name, candidate_from_expr, initializer_with_slot, method_result_name,
        predicate_result_name, result_from_verb,
    };
    use crate::LuaString;
    use crate::ast::naming::NameSource;
    use crate::ast::{
        AstBinaryExpr, AstBinaryOpKind, AstCallExpr, AstExpr, AstFieldAccess, AstGlobalName,
        AstNameRef, AstRecordField, AstTableConstructor, AstTableField, AstTableKey,
    };

    fn global(name: &str) -> AstExpr {
        AstExpr::Var(AstNameRef::Global(AstGlobalName {
            text: name.to_owned(),
        }))
    }

    fn field(base: AstExpr, name: &str) -> AstExpr {
        AstExpr::FieldAccess(Box::new(AstFieldAccess {
            base,
            field: name.to_owned(),
        }))
    }

    fn call(callee: AstExpr, args: Vec<AstExpr>) -> AstCallExpr {
        AstCallExpr { callee, args }
    }

    #[test]
    fn names_predicates_across_case_styles_and_call_forms() {
        for (input, expected) in [
            ("IsOpen", Some("isOpen")),
            ("IsRewardTaken", Some("isRewardTaken")),
            ("IsUIReady", Some("isUIReady")),
            ("isOpen", Some("isOpen")),
            ("is_open", Some("is_open")),
            ("Is_Open", Some("is_open")),
            ("IS_OPEN", Some("is_open")),
            ("IS_NPC_ALIVE", Some("is_npc_alive")),
            ("HasBuff", Some("hasBuff")),
            ("has_buff", Some("has_buff")),
            ("CanTake", Some("canTake")),
            ("can_attack", Some("can_attack")),
            ("ShouldRetry", Some("shouldRetry")),
            ("should_retry", Some("should_retry")),
        ] {
            assert_eq!(
                predicate_result_name(input).as_deref(),
                expected,
                "input={input:?}"
            );
        }
        for input in [
            "Island", "Issue", "getX", "Is", "Has_", "Can", "Should", "Is_1", "is1",
        ] {
            assert_eq!(predicate_result_name(input), None, "input={input:?}");
        }
        assert_eq!(
            call_result_name(&global("IsPlayerAlive")).as_deref(),
            Some("isPlayerAlive")
        );
        assert_eq!(
            call_result_name(&field(global("Utils"), "has_permission")).as_deref(),
            Some("has_permission")
        );
    }

    #[test]
    fn names_receiver_constructors_and_preserves_field_access_case() {
        let writes = LibraryWrites::default();
        assert_eq!(
            call_result_name(&field(global("Player"), "new")).as_deref(),
            Some("player")
        );
        assert_eq!(
            call_result_name(&field(global("Vector3"), "New")).as_deref(),
            Some("vector3")
        );
        assert_eq!(
            call_result_name(&field(field(global("UI"), "Dialog"), "create")).as_deref(),
            Some("dialog")
        );
        assert_eq!(
            method_result_name(&global("Player"), "new").as_deref(),
            Some("player")
        );
        assert_eq!(
            method_result_name(&field(global("UI"), "Dialog"), "Create").as_deref(),
            Some("dialog")
        );
        // `self:new()` / `_G.new()` 不能把接收者名字变成遮蔽用的局部名。
        assert_eq!(method_result_name(&global("self"), "new"), None);
        assert_eq!(
            call_result_name(&field(global("DOTween"), "Sequence")).as_deref(),
            Some("sequence")
        );
        // 字段读取保持原始大小写，避免把类别名/大写常量别名改写掉。
        assert_eq!(
            candidate_from_expr(&field(global("Config"), "MAX_HP"), 0, &writes),
            Some(("MAX_HP".to_owned(), NameSource::FieldName))
        );
        assert_eq!(
            candidate_from_expr(&field(global("Game"), "UIManager"), 0, &writes),
            Some(("UIManager".to_owned(), NameSource::FieldName))
        );
        // 普通减法保持中性 `num`，不臆测为 `delta`。
        let sub = AstExpr::Binary(Box::new(AstBinaryExpr {
            op: AstBinaryOpKind::Sub,
            lhs: global("total"),
            rhs: global("cost"),
        }));
        assert_eq!(
            candidate_from_expr(&sub, 0, &writes),
            Some(("num".to_owned(), NameSource::NumberShape))
        );
    }

    #[test]
    fn names_known_library_results_by_role_slot_and_override_guard() {
        let writes = LibraryWrites::default();
        for (callee, slot, expected_name, expected_source) in [
            (
                field(global("math"), "floor"),
                0,
                "num",
                NameSource::NumberShape,
            ),
            (
                field(global("string"), "len"),
                0,
                "length",
                NameSource::NumberShape,
            ),
            (
                field(global("string"), "format"),
                0,
                "str",
                NameSource::StringShape,
            ),
            (
                field(global("string"), "gsub"),
                0,
                "str",
                NameSource::StringShape,
            ),
            (
                field(global("string"), "gsub"),
                1,
                "count",
                NameSource::NumberShape,
            ),
            (
                field(global("table"), "concat"),
                0,
                "str",
                NameSource::StringShape,
            ),
            (
                field(global("table"), "create"),
                0,
                "tbl",
                NameSource::TableShape,
            ),
            (
                field(global("debug"), "getinfo"),
                0,
                "info",
                NameSource::LibrarySignature,
            ),
            (
                field(global("os"), "time"),
                0,
                "time",
                NameSource::LibrarySignature,
            ),
            (
                field(global("os"), "difftime"),
                0,
                "delta",
                NameSource::NumberShape,
            ),
            (
                field(global("io"), "open"),
                0,
                "file",
                NameSource::LibrarySignature,
            ),
            (
                field(global("io"), "open"),
                1,
                "err",
                NameSource::LibrarySignature,
            ),
            (
                field(global("coroutine"), "create"),
                0,
                "co",
                NameSource::LibrarySignature,
            ),
            (
                field(global("coroutine"), "resume"),
                0,
                "ok",
                NameSource::LibrarySignature,
            ),
            (global("tonumber"), 0, "num", NameSource::NumberShape),
            (global("tostring"), 0, "str", NameSource::StringShape),
            (global("getmetatable"), 0, "mt", NameSource::LibrarySignature),
            (global("next"), 0, "key", NameSource::LibrarySignature),
            (global("next"), 1, "value", NameSource::LibrarySignature),
        ] {
            let expr = AstExpr::Call(Box::new(call(callee, Vec::new())));
            assert_eq!(
                candidate_from_expr(&expr, slot, &writes),
                Some((expected_name.to_owned(), expected_source)),
                "slot={slot}"
            );
        }

        // `select("#", ...)` 明确计数；普通 `select(2, ...)` 不臆测。
        let select_count = AstExpr::Call(Box::new(call(
            global("select"),
            vec![AstExpr::String(LuaString::from_bytes(b"#".to_vec()))],
        )));
        assert_eq!(
            candidate_from_expr(&select_count, 0, &writes),
            Some(("count".to_owned(), NameSource::NumberShape))
        );
        let select_nth = AstExpr::Call(Box::new(call(global("select"), vec![AstExpr::Integer(2)])));
        assert_eq!(
            candidate_from_expr(&select_nth, 0, &writes),
            Some(("result".to_owned(), NameSource::ResultShape))
        );

        // 本身已是清晰名词的标准库调用保留原语义名，不降格为通用 `num`/`str`。
        for (root, member, expected) in [
            ("math", "min", "min"),
            ("math", "max", "max"),
            ("os", "date", "date"),
            ("debug", "traceback", "traceback"),
        ] {
            let expr = AstExpr::Call(Box::new(call(field(global(root), member), Vec::new())));
            assert_eq!(
                candidate_from_expr(&expr, 0, &writes),
                Some((expected.to_owned(), NameSource::CallResult)),
                "{root}.{member}"
            );
        }

        // 超出单返回标准库槽位的接收变量回退 `result`，不再拿函数名当变量名。
        let format_call = AstExpr::Call(Box::new(call(
            field(global("string"), "format"),
            Vec::new(),
        )));
        assert_eq!(
            candidate_from_expr(&format_call, 1, &writes),
            Some(("result".to_owned(), NameSource::ResultShape))
        );

        // 模块显式覆写标准库后不再套用标准库返回角色。
        let overridden = LibraryWrites::with_overridden(&["string", "tonumber"]);
        assert!(matches!(
            stdlib::return_hint(
                &call(field(global("string"), "len"), Vec::new()),
                0,
                &overridden
            ),
            StdlibReturnMatch::NotStdlib
        ));
        assert!(matches!(
            stdlib::return_hint(&call(global("tonumber"), Vec::new()), 0, &overridden),
            StdlibReturnMatch::NotStdlib
        ));
    }

    #[test]
    fn names_setmetatable_instances_safely() {
        let writes = LibraryWrites::default();
        let empty = || {
            AstExpr::TableConstructor(Box::new(AstTableConstructor {
                fields: Vec::new(),
                is_puc_batched: false,
            }))
        };
        let non_empty = || {
            AstExpr::TableConstructor(Box::new(AstTableConstructor {
                fields: vec![AstTableField::Record(AstRecordField {
                    key: AstTableKey::Name("x".to_owned()),
                    value: global("y"),
                })],
                is_puc_batched: false,
            }))
        };

        // 1) `setmetatable({}, Class)` 按大写类名命名。
        let class_call = AstExpr::Call(Box::new(call(
            global("setmetatable"),
            vec![empty(), global("AccumPayPopupHelper")],
        )));
        assert_eq!(
            candidate_from_expr(&class_call, 0, &writes),
            Some(("accumPayPopupHelper".to_owned(), NameSource::CallResult))
        );

        // 2) `setmetatable({ x = y }, { __index = Widget })` 识别原型继承类名。
        let proto_mt = AstExpr::TableConstructor(Box::new(AstTableConstructor {
            fields: vec![AstTableField::Record(AstRecordField {
                key: AstTableKey::Name("__index".to_owned()),
                value: global("Widget"),
            })],
            is_puc_batched: false,
        }));
        let proto_call = AstExpr::Call(Box::new(call(
            global("setmetatable"),
            vec![non_empty(), proto_mt],
        )));
        assert_eq!(
            candidate_from_expr(&proto_call, 0, &writes),
            Some(("widget".to_owned(), NameSource::CallResult))
        );

        // 3) 元表样式名（`M.mt` / `WeakMT`）或非空表直传元表回退到 `tbl`，不把实例误叫成元表名。
        for args in [
            vec![empty(), field(global("M"), "mt")],
            vec![empty(), global("WeakMT")],
            vec![non_empty(), global("WeakTable")],
        ] {
            let expr = AstExpr::Call(Box::new(call(global("setmetatable"), args)));
            assert_eq!(
                candidate_from_expr(&expr, 0, &writes),
                Some(("tbl".to_owned(), NameSource::TableShape))
            );
        }
    }

    #[test]
    fn tracks_trailing_call_slot_offset() {
        let values = vec![
            AstExpr::Integer(1),
            AstExpr::Call(Box::new(call(global("pcall"), Vec::new()))),
        ];
        assert_eq!(initializer_with_slot(&values, 0).map(|(_, s)| s), Some(0));
        assert_eq!(initializer_with_slot(&values, 1).map(|(_, s)| s), Some(0));
        assert_eq!(initializer_with_slot(&values, 2).map(|(_, s)| s), Some(1));
        assert_eq!(initializer_with_slot(&values, 3).map(|(_, s)| s), Some(2));
    }

    #[test]
    fn extracts_noun_from_camel_pascal_and_screaming_snake_verbs() {
        for (input, expected) in [
            ("getenv", Some("env")),
            ("getPlayer", Some("player")),
            ("get_player", Some("player")),
            ("GetPlayer", Some("player")),
            ("GetBuff", Some("buff")),
            ("Get_Player", Some("player")),
            ("GET_PLAYER", Some("player")),
            ("GET_NPC_INFO", Some("npc_info")),
            ("FindFirstChild", Some("firstChild")),
            ("CreateItem", Some("item")),
            ("LoadConfig", Some("config")),
            ("CalcDamage", Some("damage")),
            ("compute_hash", Some("hash")),
            ("resolvePath", Some("path")),
            ("lookupUser", Some("user")),
            ("cloneNode", Some("node")),
            ("formatTime", Some("time")),
            ("GetID", Some("id")),
            ("GetNPC", Some("npc")),
            ("GetNPCName", Some("npcName")),
            ("GetHTTPClient", Some("httpClient")),
            ("GetUI2Layer", Some("ui2Layer")),
            ("GetX", Some("x")),
        ] {
            assert_eq!(
                result_from_verb(input).as_deref(),
                expected,
                "input={input:?}"
            );
        }
    }

    #[test]
    fn rejects_false_word_boundaries_and_non_getter_verbs() {
        for input in [
            "get",
            "Get",
            "Get_",
            "Get_1",
            "getaway",
            "Getaway",
            "Builder",
            "Newbie",
            "Readonly",
            "calculate",
            "GETS",
            "IsPlayer",
            "HasBuff",
            "SetPlayer",
        ] {
            assert_eq!(result_from_verb(input), None, "input={input:?}");
        }
    }
}
