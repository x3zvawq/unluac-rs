//! 短路布尔条件折叠器（`a and b`、`a or b`、`not a`）。
//!
//! 在进入分支/循环规约前，将相连的纯条件测试块归约为单个 `CondExpr`，
//! 避免将复合逻辑条件误判为多入口不可规约控制流。

use std::collections::BTreeSet;

use crate::analysis::ssa::instr_reads_with_open;
use crate::analysis::{BlockId, Cfg, ProtoAnalysis, UseSite};
use crate::decompile::DecompileDialect;
use crate::parser::RawLiteralConst;
use crate::transformer::{
    BranchPredicate, BranchSubject, CallInstr, CallKind, GetTableKind, LowInstr, LoweredProto, Reg,
    ResultPack, ValuePack,
};

use super::super::common::MAX_INLINE_EXPR_DEPTH;
use super::super::value_facts::{
    debug_local_active_after_instr, debug_local_starts_after_instr, self_update_call_values,
};
use super::region::CondExpr;

/// 折叠结果：复合条件树 + 最终真假出口 + 已被吸收的后续条件块。
#[derive(Debug, Clone)]
pub(super) struct FoldedCondition {
    pub cond: CondExpr,
    pub then_target: BlockId,
    pub else_target: BlockId,
    pub consumed_blocks: BTreeSet<BlockId>,
}

/// 判断一个后续条件块是否可以安全吸收进复合 `and`/`or` 条件表达式。
///
/// 要求：
/// 1. 块以 `Branch` 结束；
/// 2. 块内前导指令全部为求值表达式（无外部写入：无 `SetTable`/`SetUpvalue`/`Close`/`Tbc`/
///    无结果 `Call`），且定值仅在本块内使用（不泄漏给分支外，防止短路后外部读取未定义值）。
pub(crate) fn is_pure_condition_continuation(
    proto: &LoweredProto,
    analysis: &ProtoAnalysis,
    block: BlockId,
) -> bool {
    let range = analysis.cfg.blocks[block.index()].instrs;
    let Some(last) = range.last() else {
        return false;
    };
    if !matches!(proto.instrs[last.index()], LowInstr::Branch(_)) {
        return false;
    }
    if !analysis.ssa.block_phis[block.index()].is_empty() {
        return false;
    }
    for iref in range.iter() {
        if iref == last {
            break;
        }
        let instr = &proto.instrs[iref.index()];
        let allowed_expr_step = matches!(
            instr,
            LowInstr::Move(_)
                | LowInstr::LoadNil(_)
                | LowInstr::LoadBool(_)
                | LowInstr::LoadConst(_)
                | LowInstr::LoadInteger(_)
                | LowInstr::LoadNumber(_)
                | LowInstr::UnaryOp(_)
                | LowInstr::BinaryOp(_)
                | LowInstr::Concat(_)
                | LowInstr::GetUpvalue(_)
                | LowInstr::GetTable(_)
                | LowInstr::NewTable(_)
                | LowInstr::Call(_)
                | LowInstr::VarArg(_)
                | LowInstr::Closure(_)
        );
        if !allowed_expr_step {
            return false;
        }
        // 如果是无结果或多结果调用/变参，属于独立语句（无法无损内联进 Lua 短路布尔表达式）。
        match instr {
            LowInstr::Call(call) => match call.results {
                crate::transformer::ResultPack::Ignore => return false,
                crate::transformer::ResultPack::Fixed(range) if range.len != 1 => return false,
                _ => {}
            },
            LowInstr::VarArg(va) => match va.results {
                crate::transformer::ResultPack::Ignore => return false,
                crate::transformer::ResultPack::Fixed(range) if range.len != 1 => return false,
                _ => {}
            },
            _ => {}
        }
        let defs = &analysis.ssa.instr_defs[iref.index()];
        if defs.len() > 1 && !matches!(instr, LowInstr::LoadNil(_)) {
            return false;
        }
        // 所有定值必须仅在本块内单次消费（既不泄漏到块外，也不物化为独立语句、不丢弃副作用）。
        // 特例：`SELF` 协议的接收者槽在同块内被 `GetTable(Method)` 和 `Call(Method)` 各读一次，本质仅是一次接收者求值！
        for &(reg, val) in defs {
            if analysis.ssa.pinned_values.contains(&val) {
                return false;
            }
            let uses = &analysis.ssa.uses[val.index()];
            let is_method_self_pair = uses.len() == 2
                && uses.iter().any(|u| {
                    matches!(
                        *u,
                        UseSite::Instr { block: ub, instr: ui }
                            if ub == block
                                && matches!(
                                    &proto.instrs[ui.index()],
                                    LowInstr::GetTable(gt)
                                        if gt.kind == crate::transformer::GetTableKind::Method
                                            && gt.base == crate::transformer::AccessBase::Reg(reg)
                                )
                    )
                })
                && uses.iter().any(|u| {
                    matches!(
                        *u,
                        UseSite::Instr { block: ub, instr: ui }
                            if ub == block
                                && matches!(
                                    &proto.instrs[ui.index()],
                                    LowInstr::Call(c) if c.kind == crate::transformer::CallKind::Method
                                )
                    )
                });
            // 无用副作用指令（0-use）或多用物化值（>=2 uses 且非 method self pair）会产出独立语句，禁止吞进短路右臂
            if uses.len() != 1 && !is_method_self_pair {
                return false;
            }
            let used_outside = uses.iter().any(|u| match *u {
                UseSite::Instr { block: ub, .. } => ub != block,
                UseSite::Phi { .. } => true,
            });
            if used_outside {
                return false;
            }
        }
    }
    true
}

/// 待消费值与其它求值交换次序时的约束。
#[derive(Clone, Copy, PartialEq, Eq)]
enum PendingKind {
    /// 字面量，或未被闭包按引用捕获的外部局部：不受其它求值的副作用影响。
    Invariant,
    /// 作为开放末位实参的 `...`：内容不可变，由 Lift 单独摘出。
    OpenVararg,
    /// 只读取 upvalue 或被捕获的局部，本身没有副作用。
    VariableRead,
    Effect,
}

/// 条件块内已求值、尚待消费的值。
struct PendingValue {
    reg: Reg,
    /// 表达式嵌套深度的上界。
    depth: usize,
    kind: PendingKind,
}

impl PendingValue {
    fn is_invariant(&self) -> bool {
        self.kind == PendingKind::Invariant
    }

    /// 能否越过随后求值的 `above` 被提前消费。
    fn can_cross(&self, above: &PendingValue) -> bool {
        above.is_invariant()
            || (above.kind == PendingKind::OpenVararg && self.kind != PendingKind::Effect)
    }
}

/// 方法调用能否写成 `obj:name()`；否则接收者要读两次，必须先落地为局部。
///
/// 本层不区分目标方言，按关键字最多的方言判断。
fn has_method_syntax(proto: &LoweredProto, call: &CallInstr) -> bool {
    call.method_name
        .and_then(|hint| match proto.constants.get(hint.const_ref.index())? {
            RawLiteralConst::String(name) => std::str::from_utf8(&name.bytes).ok(),
            _ => None,
        })
        .is_some_and(|name| DecompileDialect::Lua55.is_identifier_name(name))
}

/// 把调用操作数由读取序（callee、实参）调整为 Lift 能直接还原的求值序。
fn order_call_operands(call: &CallInstr, operands: &mut [usize], stack: &[PendingValue]) {
    let top = stack.len().wrapping_sub(1);
    match (call.kind, &mut *operands) {
        // Luau `NAMECALL` 在实参之后才搬运接收者并查找方法；仅当两侧互不影响时才等价于 `o:m(args)`。
        (CallKind::Method, [callee, receiver, args @ ..])
            if *callee == top
                && *receiver + 1 == top
                && (args.iter().all(|&pos| {
                    matches!(
                        stack[pos].kind,
                        PendingKind::Invariant | PendingKind::OpenVararg
                    )
                }) || (stack[*receiver].is_invariant()
                    && match (call.args, &*args) {
                        // 末位开放包由 Lift 最先摘出；余下实参从左到右弹出，只有首个可带副作用。
                        (ValuePack::Open(_), [_, middle @ .., _]) => {
                            middle.iter().all(|&pos| stack[pos].is_invariant())
                        }
                        _ => true,
                    })) =>
        {
            operands[..2].reverse();
            operands.rotate_left(2);
        }
        // 其余方言先求接收者再查找方法。
        (CallKind::Method, [callee, receiver, ..]) => std::mem::swap(callee, receiver),
        // Luau `FASTCALL` 在实参之后才取 callee。
        (CallKind::FastCall(_), [callee, _, ..]) if *callee == top => operands.rotate_left(1),
        _ => {}
    }
}

/// 判断条件块的前缀能否整体写成一个表达式，从而放进 `and`/`or` 右臂。
///
/// 右臂没有语句位置：任何必须落地为语句的值都会丢失，连同它的副作用。`is_pure_condition_continuation`
/// 只保证每个值在块内用一次，不保证能按原求值顺序内联，例如 `local b = c(); if d(b)` 先求 `c()` 再读 `d`。
/// 这里按 Lift 的顺序消费栈推演一遍：
/// 1. 值不写入具名源码局部，不在有值待消费时改写本块从外部读入的寄存器，也不是自更新调用的写回（三者都需要赋值语句）；
/// 2. 每条指令的操作数恰为栈顶若干项且次序一致（即前缀是一棵按程序序求值的表达式树）；
///    唯一操作数可越过上方不受副作用影响的值，如 Luau `o:m(1)` 在实参之后才搬运接收者；
/// 3. 嵌套深度不超过 Lift 的内联上限。
fn prefix_inlines_in_order(proto: &LoweredProto, analysis: &ProtoAnalysis, block: BlockId) -> bool {
    let mut stack: Vec<PendingValue> = Vec::new();
    let mut outer_reads: BTreeSet<Reg> = BTreeSet::new();
    let mut reads = Vec::new();
    for iref in analysis.cfg.blocks[block.index()].instrs.iter() {
        let instr = &proto.instrs[iref.index()];
        instr_reads_with_open(
            iref,
            instr,
            &analysis.dataflow.open_pack_by_consumer,
            &mut reads,
        );
        let mut operands = Vec::with_capacity(reads.len());
        for &reg in &reads {
            match stack.iter().rposition(|v| v.reg == reg) {
                Some(pos) => operands.push(pos),
                None => {
                    outer_reads.insert(reg);
                }
            }
        }
        match instr {
            // 捕获需要实体变量；裸表读取没有对应的源码表达式。
            LowInstr::Closure(_) if !operands.is_empty() => return false,
            LowInstr::GetTable(gt) if gt.kind == GetTableKind::Raw => return false,
            // `SELF` 只窥视接收者，真正的消费者是随后的方法调用。
            LowInstr::GetTable(gt) if gt.kind == GetTableKind::Method => operands.clear(),
            LowInstr::Call(call) => {
                if call.kind == CallKind::Method && !has_method_syntax(proto, call) {
                    return false;
                }
                order_call_operands(call, &mut operands, &stack);
            }
            LowInstr::Move(_) if self_update_call_values(proto, &analysis.ssa, iref).is_some() => {
                return false;
            }
            // `a > b` 编码为 `b < a`，Lift 会按求值序还原比较方向。
            LowInstr::Branch(br)
                if matches!(
                    br.cond.subject,
                    BranchSubject::Compare {
                        predicate: BranchPredicate::Lt | BranchPredicate::Le,
                        ..
                    }
                ) =>
            {
                operands.sort_unstable();
            }
            _ => {}
        }
        if let [pos] = operands[..]
            && stack[pos + 1..]
                .iter()
                .all(|above| stack[pos].can_cross(above))
        {
            let value = stack.remove(pos);
            stack.push(value);
            operands[0] = stack.len() - 1;
        }
        let base = stack.len() - operands.len().min(stack.len());
        if !operands.iter().copied().eq(base..stack.len()) {
            return false;
        }
        let moves_invariant = matches!(instr, LowInstr::Move(_))
            && stack[base..].iter().all(PendingValue::is_invariant);
        let depth = stack.drain(base..).map(|v| v.depth).max().unwrap_or(0)
            + match instr {
                LowInstr::Concat(concat) => concat.src.len,
                // 末位实参可能再包一层单值括号。
                LowInstr::Call(_) => 2,
                _ => 1,
            };
        let kind = match instr {
            LowInstr::LoadNil(_)
            | LowInstr::LoadBool(_)
            | LowInstr::LoadConst(_)
            | LowInstr::LoadInteger(_)
            | LowInstr::LoadNumber(_) => PendingKind::Invariant,
            LowInstr::VarArg(va) if matches!(va.results, ResultPack::Open(_)) => {
                PendingKind::OpenVararg
            }
            LowInstr::Move(mv) if moves_invariant => {
                if analysis
                    .ssa
                    .ref_captured_slots
                    .iter()
                    .any(|s| s.reg == mv.src)
                {
                    PendingKind::VariableRead
                } else {
                    PendingKind::Invariant
                }
            }
            LowInstr::GetUpvalue(_) => PendingKind::VariableRead,
            _ => PendingKind::Effect,
        };
        for &(reg, _) in &analysis.ssa.instr_defs[iref.index()] {
            if depth > MAX_INLINE_EXPR_DEPTH
                || (!stack.is_empty() && outer_reads.contains(&reg))
                || debug_local_active_after_instr(proto, analysis, iref, reg)
                || debug_local_starts_after_instr(proto, analysis, iref, reg)
            {
                return false;
            }
            stack.push(PendingValue { reg, depth, kind });
        }
    }
    stack.is_empty()
}

/// 从 `header`（必须以 `Branch` 结束）出发，贪心折叠所有合法的短路 `and` / `or` 链。
///
/// `allowed`: 若指定，只吸收属于该集合内的后续条件块（防止跨出当前循环边界）。
pub(super) fn fold_condition(
    proto: &LoweredProto,
    analysis: &ProtoAnalysis,
    header: BlockId,
    allowed: Option<&BTreeSet<BlockId>>,
) -> Option<FoldedCondition> {
    let cfg = &analysis.cfg;
    let (then_e, else_e) = cfg.branch_edges(header)?;
    let LowInstr::Branch(br) = cfg.terminator(proto, header)? else {
        return None;
    };

    let mut cond = CondExpr::Atom {
        block: header,
        cond: br.cond,
    };
    let mut then_target = cfg.edges[then_e.index()].to;
    let mut else_target = cfg.edges[else_e.index()].to;
    let mut consumed = BTreeSet::new();
    consumed.insert(header);

    // 限制迭代次数避免极端图退化。
    for _ in 0..64 {
        let mut progressed = false;

        // 1) 尝试扩展 `then_target`（左侧为真时继续测试：`cond and rhs` 或 `not(cond) or rhs`）
        if then_target != else_target
            && !consumed.contains(&then_target)
            && can_absorb_next(proto, analysis, cfg, then_target, &consumed, allowed)
            && let Some(rhs) = fold_step(proto, cfg, then_target)
        {
            if rhs.else_target == else_target {
                // A ? (B ? T : F) : F  ==>  (A and B) ? T : F
                consumed.insert(then_target);
                cond = CondExpr::And(Box::new(cond), Box::new(rhs.cond));
                then_target = rhs.then_target;
                progressed = true;
            } else if rhs.then_target == else_target {
                // A ? (B ? F : T) : F  ==>  (A and not B) ? T : F
                consumed.insert(then_target);
                cond = CondExpr::And(Box::new(cond), Box::new(rhs.cond.negate()));
                then_target = rhs.else_target;
                progressed = true;
            }
        }

        // 2) 尝试扩展 `else_target`（左侧为假时继续测试：`cond or rhs`）
        if !progressed
            && then_target != else_target
            && !consumed.contains(&else_target)
            && can_absorb_next(proto, analysis, cfg, else_target, &consumed, allowed)
            && let Some(rhs) = fold_step(proto, cfg, else_target)
        {
            if rhs.then_target == then_target {
                // A ? T : (B ? T : F)  ==>  (A or B) ? T : F
                consumed.insert(else_target);
                cond = CondExpr::Or(Box::new(cond), Box::new(rhs.cond));
                else_target = rhs.else_target;
                progressed = true;
            } else if rhs.else_target == then_target {
                // A ? T : (B ? F : T)  ==>  (A or not B) ? T : F
                consumed.insert(else_target);
                cond = CondExpr::Or(Box::new(cond), Box::new(rhs.cond.negate()));
                else_target = rhs.then_target;
                progressed = true;
            }
        }

        // 3) 尝试递归折叠子链：(a and b) or (c and d) 场景中，else_target 自身是一个子 `and` 链
        if !progressed
            && then_target != else_target
            && !consumed.contains(&else_target)
            && can_absorb_next(proto, analysis, cfg, else_target, &consumed, allowed)
            && let Some(sub) = fold_subchain(proto, analysis, else_target, &consumed, allowed)
        {
            if sub.then_target == then_target {
                consumed.extend(sub.consumed_blocks);
                cond = CondExpr::Or(Box::new(cond), Box::new(sub.cond));
                else_target = sub.else_target;
                progressed = true;
            } else if sub.else_target == then_target {
                consumed.extend(sub.consumed_blocks);
                cond = CondExpr::Or(Box::new(cond), Box::new(sub.cond.negate()));
                else_target = sub.then_target;
                progressed = true;
            }
        }

        if !progressed
            && then_target != else_target
            && !consumed.contains(&then_target)
            && can_absorb_next(proto, analysis, cfg, then_target, &consumed, allowed)
            && let Some(sub) = fold_subchain(proto, analysis, then_target, &consumed, allowed)
        {
            if sub.else_target == else_target {
                consumed.extend(sub.consumed_blocks);
                cond = CondExpr::And(Box::new(cond), Box::new(sub.cond));
                then_target = sub.then_target;
                progressed = true;
            } else if sub.then_target == else_target {
                consumed.extend(sub.consumed_blocks);
                cond = CondExpr::And(Box::new(cond), Box::new(sub.cond.negate()));
                then_target = sub.else_target;
                progressed = true;
            }
        }

        if !progressed {
            break;
        }
    }

    consumed.remove(&header);
    Some(FoldedCondition {
        cond,
        then_target,
        else_target,
        consumed_blocks: consumed,
    })
}

struct SingleCond {
    cond: CondExpr,
    then_target: BlockId,
    else_target: BlockId,
}

fn fold_step(proto: &LoweredProto, cfg: &Cfg, block: BlockId) -> Option<SingleCond> {
    let (then_e, else_e) = cfg.branch_edges(block)?;
    let LowInstr::Branch(br) = cfg.terminator(proto, block)? else {
        return None;
    };
    Some(SingleCond {
        cond: CondExpr::Atom {
            block,
            cond: br.cond,
        },
        then_target: cfg.edges[then_e.index()].to,
        else_target: cfg.edges[else_e.index()].to,
    })
}

fn can_absorb_next(
    proto: &LoweredProto,
    analysis: &ProtoAnalysis,
    cfg: &Cfg,
    block: BlockId,
    already_consumed: &BTreeSet<BlockId>,
    allowed: Option<&BTreeSet<BlockId>>,
) -> bool {
    if block == cfg.entry_block || block == cfg.exit_block {
        return false;
    }
    if let Some(allow) = allowed
        && !allow.contains(&block)
    {
        return false;
    }
    if analysis.graph.loop_by_header(block).is_some() {
        return false;
    }
    if !is_pure_condition_continuation(proto, analysis, block)
        || !prefix_inlines_in_order(proto, analysis, block)
    {
        return false;
    }
    // 所有可达前驱都必须来自已吸收的条件子图（或者该块为纯单指令条件允许小节点安全复制）。
    let all_from_consumed = cfg
        .reachable_preds(block)
        .all(|e| already_consumed.contains(&e.from));
    if all_from_consumed {
        return true;
    }
    // 仅当该块极小（<= 2 条指令，纯测试）才允许在复杂组合条件中虚拟复制。
    cfg.blocks[block.index()].instrs.len <= 2
}

/// 折叠子条件链（用于 `(a and b) or (c and d)` 等嵌套短路）。
fn fold_subchain(
    proto: &LoweredProto,
    analysis: &ProtoAnalysis,
    start: BlockId,
    outer_consumed: &BTreeSet<BlockId>,
    allowed: Option<&BTreeSet<BlockId>>,
) -> Option<FoldedCondition> {
    let cfg = &analysis.cfg;
    let first = fold_step(proto, cfg, start)?;
    let mut cond = first.cond;
    let mut then_target = first.then_target;
    let else_target = first.else_target;
    let mut local_consumed = BTreeSet::new();
    local_consumed.insert(start);

    for _ in 0..16 {
        let mut combined = outer_consumed.clone();
        combined.extend(local_consumed.iter().copied());
        if then_target != else_target
            && !combined.contains(&then_target)
            && can_absorb_next(proto, analysis, cfg, then_target, &combined, allowed)
            && let Some(rhs) = fold_step(proto, cfg, then_target)
        {
            if rhs.else_target == else_target {
                local_consumed.insert(then_target);
                cond = CondExpr::And(Box::new(cond), Box::new(rhs.cond));
                then_target = rhs.then_target;
                continue;
            }
            if rhs.then_target == else_target {
                local_consumed.insert(then_target);
                cond = CondExpr::And(Box::new(cond), Box::new(rhs.cond.negate()));
                then_target = rhs.else_target;
                continue;
            }
        }
        break;
    }

    (local_consumed.len() > 1).then_some(FoldedCondition {
        cond,
        then_target,
        else_target,
        consumed_blocks: local_consumed,
    })
}
