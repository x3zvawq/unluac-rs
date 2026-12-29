//! 决定一个定值是否必须落地为局部赋值的共享事实：源码 `DebugLocal` 作用域与自更新调用。
//! 条件折叠据此判断前缀能否内联，AST Lift 据此物化，两处必须一致。

use crate::analysis::ProtoAnalysis;
use crate::analysis::ssa::{SlotKey, SsaDef, SsaForm, ValueId};
use crate::transformer::{AccessBase, CallKind, InstrRef, LowInstr, LoweredProto, Reg};

/// 指令写入 `reg` 之后，该寄存器是否正处于某个源码局部的作用域内。
pub(super) fn debug_local_active_after_instr(
    proto: &LoweredProto,
    analysis: &ProtoAnalysis,
    instr: InstrRef,
    reg: Reg,
) -> bool {
    let Some(next_pc) = after_instr_pc(proto, analysis, instr) else {
        return false;
    };
    proto
        .debug_locals
        .iter()
        .any(|l| l.is_source() && l.reg == reg && l.start_pc <= next_pc && next_pc < l.end_pc)
}

/// 是否有源码局部恰好以这条指令写入 `reg` 的值作为声明起点。
pub(super) fn debug_local_starts_after_instr(
    proto: &LoweredProto,
    analysis: &ProtoAnalysis,
    instr: InstrRef,
    reg: Reg,
) -> bool {
    let Some(next_pc) = after_instr_pc(proto, analysis, instr) else {
        return false;
    };
    // Luau 编译多变量无初值声明 `local a, b, c` 时会发出多条连续 `LOADNIL`，但把三者的
    // `debug_local.start_pc` 统一记在最后一条 `LOADNIL` 之后；向前跨过同块连续 `LoadNil`
    // 统一匹配，防止重编译时每轮逐个剥离产生 1-per-round 收敛漂移！
    let mut max_next_pc = next_pc;
    if matches!(proto.instrs[instr.index()], LowInstr::LoadNil(_))
        && let Some(block) = analysis.cfg.block_of_instr[instr.index()]
    {
        let range = analysis.cfg.blocks[block.index()].instrs;
        let mut cursor = instr.index() + 1;
        while cursor < range.end() && matches!(proto.instrs[cursor], LowInstr::LoadNil(_)) {
            if let Some(pc) = after_instr_pc(proto, analysis, InstrRef(cursor)) {
                max_next_pc = max_next_pc.max(pc);
            }
            cursor += 1;
        }
    }
    let is_call = matches!(proto.instrs[instr.index()], LowInstr::Call(_));
    proto.debug_locals.iter().any(|l| {
        l.is_source()
            && l.reg == reg
            && l.start_pc >= next_pc
            && l.start_pc <= max_next_pc
            && (l.start_pc < l.end_pc
                || (is_call && l.start_pc == next_pc && l.start_pc == l.end_pc))
    })
}

/// 计算指令 `instr` 执行完毕后下一条字节码的精确 PC。
///
/// Lua 5.4 / Lua 5.5 的 `NEWTABLE` 等双字指令后紧跟 `EXTRAARG`（占 2 个 PC），
/// 若仅取 `max_pc + 1` 会落在 `EXTRAARG` 槽上而错过 `DebugLocal.start_pc`；
/// 取同块下一条 LIR 指令的首 PC（若更大）即可精准对齐所有方言的 `start_pc`！
pub(super) fn after_instr_pc(
    proto: &LoweredProto,
    analysis: &ProtoAnalysis,
    instr: InstrRef,
) -> Option<u32> {
    let pc_map = proto.lowering_map.pc_map();
    let max_pc = pc_map
        .get(instr.index())
        .and_then(|pcs| pcs.iter().max().copied())?;
    let mut next_pc = max_pc.saturating_add(1);
    if let Some(block) = analysis
        .cfg
        .block_of_instr
        .get(instr.index())
        .copied()
        .flatten()
    {
        let range = analysis.cfg.blocks[block.index()].instrs;
        let next_idx = instr.index() + 1;
        if next_idx < range.start.index() + range.len
            && let Some(&next_min) = pc_map.get(next_idx).and_then(|pcs| pcs.iter().min())
            && next_min > next_pc
        {
            next_pc = next_min;
        }
    }
    Some(next_pc)
}

/// 获取 SSA 值对应的物理槽位 `(Reg, epoch)`。
pub(super) fn ssa_value_slot(ssa: &SsaForm, val: ValueId) -> Option<SlotKey> {
    match ssa.defs.get(val.index())? {
        SsaDef::Param { reg, .. } | SsaDef::VarArgParam { reg } | SsaDef::Undef { reg } => {
            Some(SlotKey {
                reg: *reg,
                epoch: 0,
            })
        }
        SsaDef::Instr { slot, .. } | SsaDef::Phi { slot, .. } => Some(*slot),
    }
}

/// 识别经调用帧临时槽写回同寄存器的自更新调用（`f = f(x)` / `o = o:next()`）。
///
/// `write_back` 为写回指令；命中时返回 `(更新前的值, 更新后的值)`，两者属于同一可变局部，必须落地为赋值语句。
pub(super) fn self_update_call_values(
    proto: &LoweredProto,
    ssa: &SsaForm,
    write_back: InstrRef,
) -> Option<(ValueId, ValueId)> {
    let LowInstr::Move(mv) = &proto.instrs[write_back.index()] else {
        return None;
    };
    let [(dst_reg, def_val)] = ssa.instr_defs[write_back.index()][..] else {
        return None;
    };
    let SsaDef::Instr {
        instr: call_iref, ..
    } = ssa.def_of(ssa.instr_use_value(write_back, mv.src)?)
    else {
        return None;
    };
    let LowInstr::Call(call) = &proto.instrs[call_iref.index()] else {
        return None;
    };
    if ssa.instr_defs[call_iref.index()].len() != 1 {
        return None;
    }
    // callee（普通调用）或 receiver（方法调用）须直接来自同寄存器 `dst_reg`
    let is_method = call.kind == CallKind::Method;
    let source_reg = if is_method {
        Reg(call.callee.index() + 1)
    } else {
        call.callee
    };
    let SsaDef::Instr { instr: source, .. } =
        ssa.def_of(ssa.instr_use_value(call_iref, source_reg)?)
    else {
        return None;
    };
    let reads_dst = match &proto.instrs[source.index()] {
        LowInstr::Move(m2) => m2.src == dst_reg,
        LowInstr::GetTable(gt) => is_method && gt.base == AccessBase::Reg(dst_reg),
        _ => false,
    };
    if !reads_dst {
        return None;
    }
    let use_val = ssa.instr_use_value(source, dst_reg)?;
    if matches!(
        ssa.def_of(use_val),
        SsaDef::Param { .. } | SsaDef::VarArgParam { .. } | SsaDef::Undef { .. }
    ) || ssa_value_slot(ssa, def_val) != ssa_value_slot(ssa, use_val)
        || ssa.tbc_values.contains(&use_val)
        || ssa.tbc_values.contains(&def_val)
    {
        return None;
    }
    Some((use_val, def_val))
}
