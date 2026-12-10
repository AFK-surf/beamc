//! Lower process-stack runtime calls onto the ordinary call encoder. This
//! reuses its local branch fixups and return-address safepoint bookkeeping.

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::{NativeThunk, X86_GROW_FRAME};
use crate::mach::{MachOp, RtSym, NO_SAFEPOINT};

use super::{enc_err, patch_u32, FuncCode, FuncFixup, RelocKind, Relocation};
use crate::CompileError;

pub(in crate::encode) const OUTLINE_FLAG_COLD: u8 = 1;
pub(in crate::encode) const OUTLINE_FLAG_TAIL: u8 = 2;
pub(in crate::encode) const OUTLINE_FLAG_IN_LOOP: u8 = 4;
/// Suppress Pass B (`call`/`bl`) outlining while preserving Pass A (`jmp`/`b`) pure tail sharing.
pub(in crate::encode) const OUTLINE_FLAG_NO_CALL_OUTLINE: u8 = 8;

/// Maximum transitive call-graph hops from loop/recursive functions whose hot regions are
/// protected from Pass B call-outlining.
pub(in crate::encode) const HOT_PROTECT_HOPS: usize = 4;

pub(super) mod cold_copies;
pub(super) mod setup;
pub(super) mod switch_stubs;
pub(super) mod x64_outline;
pub(super) mod x64_setup;
pub(super) mod x86_relax;
pub(super) mod a64_outline;
pub(super) mod a64_pairs;
pub(super) mod a64_setup;
pub(super) mod a64_relax;

fn thunk_call(sym: NativeThunk, safepoint: u32) -> MachOp {
    MachOp::CallFunc {
        func: sym.func_id(),
        safepoint,
    }
}

pub(super) fn runtime_call(sym: RtSym, safepoint: u32) -> MachOp {
    thunk_call(NativeThunk::from_rt(sym), safepoint)
}

pub(super) fn x86_grow_stack(frame: u32) -> [MachOp; 2] {
    [
        MachOp::MovRI { dst: X86_GROW_FRAME, imm: u64::from(frame) },
        thunk_call(NativeThunk::GrowStack, NO_SAFEPOINT),
    ]
}

/// Identify hot-section ops inside a backedge loop or self-recursive function so outliners avoid
/// call-outlining hot loops. Returns `(in_loop_per_op, has_hot_loop)`.
pub(in crate::encode) fn compute_loop_ops(
    ops: &[MachOp],
    jump_tables: &[crate::mach::JumpTable],
    num_labels: u32,
    cold_start: usize,
    fi: usize,
) -> (Vec<bool>, bool) {
    let n = ops.len();
    let hot_end = cold_start.min(n);
    let mut self_rec = false;
    let mut label_idx = alloc::vec![u32::MAX; num_labels as usize];
    let mut i = 0;
    while i < hot_end {
        match ops[i] {
            MachOp::Label(l) => {
                if (l as usize) < label_idx.len() {
                    label_idx[l as usize] = i as u32;
                }
            }
            MachOp::CallFunc { func, .. } | MachOp::TailJmpFunc { func } => {
                if func as usize == fi {
                    self_rec = true;
                }
            }
            _ => {}
        }
        i += 1;
    }
    let mut in_loop = alloc::vec![false; n];
    if self_rec {
        i = 0;
        while i < hot_end {
            in_loop[i] = true;
            i += 1;
        }
        return (in_loop, true);
    }
    let mut has_hot_loop = false;
    let mut diff = alloc::vec![0i32; n + 1];
    i = 0;
    while i < hot_end {
        let target = match ops[i] {
            MachOp::Jmp { label } | MachOp::Jcc { label, .. } => label,
            _ => {
                i += 1;
                continue;
            }
        };
        if (target as usize) < label_idx.len() {
            let lpos = label_idx[target as usize] as usize;
            if lpos <= i {
                has_hot_loop = true;
                diff[lpos] += 1;
                diff[i + 1] -= 1;
            }
        }
        i += 1;
    }
    // Include hot backedges dispatched through Dense / BSearch / Value jump tables.
    let mut ti = 0;
    while ti < jump_tables.len() {
        let table = &jump_tables[ti];
        let d_idx = table.dispatch as usize;
        if d_idx < label_idx.len() {
            let dpos = label_idx[d_idx];
            if dpos != u32::MAX {
                let dpos_u = dpos as usize;
                let mut ei = 0;
                while ei < table.targets.len() {
                    let t_idx = table.targets[ei] as usize;
                    if t_idx < label_idx.len() {
                        let tpos = label_idx[t_idx];
                        if tpos != u32::MAX && (tpos as usize) <= dpos_u {
                            has_hot_loop = true;
                            diff[tpos as usize] += 1;
                            diff[dpos_u + 1] -= 1;
                        }
                    }
                    ei += 1;
                }
            }
        }
        ti += 1;
    }
    let mut depth = 0i32;
    i = 0;
    while i < hot_end {
        depth += diff[i];
        in_loop[i] = depth > 0;
        i += 1;
    }
    (in_loop, has_hot_loop)
}

// Give each dispatch a local, signed, table-relative displacement. The text
// can move as a unit without either object or dynamic relocations.
pub(super) fn patch_jump_tables(
    text: &mut [u8],
    offsets: &[u32],
    tables: &[crate::mach::JumpTable],
    labels: &[u32],
    is_a64: bool,
) -> Result<(), CompileError> {
    if offsets.len() != tables.len() {
        return Err(enc_err("jump table is missing its dispatch label"));
    }
    for (&base, table) in offsets.iter().zip(tables) {
        match table.kind {
            crate::mach::SwitchTableKind::Dense => {
                patch_jump_table(text, base, &table.targets, labels)?;
            }
            _ if is_a64 => {
                switch_stubs::patch_a64_table(text, base, table, labels)?;
            }
            _ => {
                switch_stubs::patch_x64_table(text, base, table, labels)?;
            }
        }
    }
    Ok(())
}

fn patch_jump_table(text: &mut [u8], base: u32, targets: &[u32], labels: &[u32]) -> Result<(), CompileError> {
    for (i, &label) in targets.iter().enumerate() {
        let target = labels.get(label as usize).copied().unwrap_or(u32::MAX);
        if target == u32::MAX {
            return Err(enc_err("jump table has an undefined target"));
        }
        let delta = i32::try_from(i64::from(target) - i64::from(base))
            .map_err(|_| enc_err("jump table target is out of range"))?;
        patch_u32(text, base as usize + 4 * i, delta as u32);
    }
    Ok(())
}

pub(super) fn collect_fixups(
    fixups: Vec<FuncFixup>,
    raw_hot_end: usize,
    local: &mut Vec<FuncFixup>,
    relocs: &mut Vec<Relocation>,
    kind: RelocKind,
    addend: i64,
) -> u32 {
    let mut hot_count = 0u32;
    for (idx, fixup) in fixups.into_iter().enumerate() {
        if let Some(symbol) = NativeThunk::func_symbol(fixup.func) {
            relocs.push(Relocation {
                offset: fixup.pos,
                symbol: String::from(symbol),
                kind,
                addend,
            });
        } else {
            if idx < raw_hot_end {
                hot_count += 1;
            }
            local.push(fixup);
        }
    }
    hot_count
}

/// Iterative Tarjan SCC over the static call graph (`FuncCode::func_fixups`) to mark every
/// function belonging to a direct or mutual recursion cycle (`self-loop` or `|SCC| >= 2`).
fn find_recursive_funcs(codes: &[FuncCode]) -> Vec<bool> {
    let n = codes.len();
    let mut is_rec = vec![false; n];
    let mut index = vec![0u32; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    // Explicit DFS frame stack: (node, next_edge_idx)
    let mut dfs_stack: Vec<(usize, usize)> = Vec::new();
    let mut next_index: u32 = 1;

    let mut root = 0;
    while root < n {
        if index[root] != 0 {
            root += 1;
            continue;
        }
        index[root] = next_index;
        lowlink[root] = next_index;
        next_index += 1;
        tarjan_stack.push(root);
        on_stack[root] = true;
        dfs_stack.push((root, 0));

        while !dfs_stack.is_empty() {
            let top = dfs_stack.len() - 1;
            let (v, ei) = dfs_stack[top];
            let fixups = &codes[v].func_fixups;
            if ei < fixups.len() {
                dfs_stack[top].1 = ei + 1;
                let w = fixups[ei].func as usize;
                if w >= n {
                    continue;
                }
                if w == v {
                    is_rec[v] = true;
                    continue;
                }
                if index[w] == 0 {
                    index[w] = next_index;
                    lowlink[w] = next_index;
                    next_index += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    dfs_stack.push((w, 0));
                } else if on_stack[w] && index[w] < lowlink[v] {
                    lowlink[v] = index[w];
                }
            } else {
                // Pop DFS frame manually (Aeneas-clean: no Vec::pop).
                let new_len = dfs_stack.len() - 1;
                dfs_stack.resize(new_len, (0, 0));
                if !dfs_stack.is_empty() {
                    let parent = dfs_stack[dfs_stack.len() - 1].0;
                    if lowlink[v] < lowlink[parent] {
                        lowlink[parent] = lowlink[v];
                    }
                }
                if lowlink[v] == index[v] {
                    // Find start of this SCC on `tarjan_stack`.
                    let mut start = tarjan_stack.len();
                    while start > 0 {
                        start -= 1;
                        let w = tarjan_stack[start];
                        on_stack[w] = false;
                        if w == v {
                            break;
                        }
                    }
                    let scc_len = tarjan_stack.len() - start;
                    if scc_len >= 2 {
                        let mut k = start;
                        while k < tarjan_stack.len() {
                            is_rec[tarjan_stack[k]] = true;
                            k += 1;
                        }
                    }
                    tarjan_stack.resize(start, 0);
                }
            }
        }
        root += 1;
    }
    is_rec
}

/// Collect functions whose hot regions must be protected from Pass B (`call`/`bl`) outlining:
/// 1. any function in a direct or mutual recursion SCC, and
/// 2. any callee reachable within `HOT_PROTECT_HOPS` (4) hops along hot-region call edges
///    (`func_fixups[..outline.hot_fixup_count]`) from a recursive or loop-bearing function.
pub(in crate::encode) fn collect_hot_protected_funcs(codes: &[FuncCode]) -> Vec<bool> {
    let mut protect_hot = find_recursive_funcs(codes);
    let mut visited = vec![false; codes.len()];
    let mut frontier: Vec<usize> = Vec::new();
    let mut fi = 0;
    while fi < codes.len() {
        let mut hot_loop = protect_hot[fi] || codes[fi].outline.has_hot_loop;
        if !hot_loop {
            let runs = &codes[fi].outline.runs;
            let mut ri = 0;
            while ri < runs.len() {
                let flags = runs[ri].flags;
                if (flags & OUTLINE_FLAG_COLD) == 0 && (flags & OUTLINE_FLAG_IN_LOOP) != 0 {
                    hot_loop = true;
                    break;
                }
                ri += 1;
            }
        }
        if hot_loop {
            visited[fi] = true;
            frontier.push(fi);
        }
        fi += 1;
    }
    let mut hop = 0;
    while hop < HOT_PROTECT_HOPS && !frontier.is_empty() {
        let mut next_frontier: Vec<usize> = Vec::new();
        let mut idx = 0;
        while idx < frontier.len() {
            let caller = frontier[idx];
            let fixups = &codes[caller].func_fixups;
            let hot_limit = (codes[caller].outline.hot_fixup_count as usize).min(fixups.len());
            let mut ei = 0;
            while ei < hot_limit {
                let callee = fixups[ei].func as usize;
                if callee < protect_hot.len() {
                    protect_hot[callee] = true;
                    if !visited[callee] {
                        visited[callee] = true;
                        next_frontier.push(callee);
                    }
                }
                ei += 1;
            }
            idx += 1;
        }
        frontier = next_frontier;
        hop += 1;
    }
    protect_hot
}

/// Kind of the shared-stub symbol `symbol` for `verify`: `0` none, `1` x86-64 frame copy,
/// `2` cold setup, `3` switch helper, `4` AArch64 frame-move pool body, `5` x86-64 bare
/// `Yield`/`GcAlloc` tail (a frame copy without moves).
pub(in crate::encode) fn stub_kind(symbol: &str) -> u8 {
    if let Some(key) = symbol.strip_prefix(cold_copies::PREFIX) {
        let k = key.as_bytes();
        let bare = (k.len() == 2 && k[1] == b'y') || (k.len() == 10 && k[1] == b'g');
        if k.first() == Some(&b's') && bare { 5 } else { 1 }
    } else if symbol.starts_with(setup::PREFIX) {
        2
    } else if symbol.starts_with(switch_stubs::PREFIX) {
        3
    } else if symbol.starts_with(super::aarch64::cold_pool::PREFIX) {
        4
    } else {
        0
    }
}

/// The body assembly places for the x86-64 shared stub `symbol` (for `verify`).
pub(in crate::encode) fn expected_x64_stub(
    e: &mut super::x86_64::X86Emitter,
    relocs: &mut Vec<Relocation>,
    symbol: &str,
    addend: i64,
    prims: &super::PrimTable,
) -> bool {
    match stub_kind(symbol) {
        1 | 5 => cold_copies::expected_stub(e, relocs, symbol),
        2 => x64_setup::expected_stub(e, relocs, symbol, addend, prims),
        3 => switch_stubs::expected_x64_helper(e, symbol),
        _ => false,
    }
}

/// The body assembly places for the AArch64 shared stub `symbol` (for `verify`).
pub(in crate::encode) fn expected_a64_stub(
    e: &mut super::aarch64::A64Emitter,
    relocs: &mut Vec<Relocation>,
    symbol: &str,
    addend: i64,
    prims: &super::PrimTable,
) -> bool {
    match stub_kind(symbol) {
        2 => a64_setup::expected_stub(e, relocs, symbol, addend, prims),
        3 => switch_stubs::expected_a64_helper(e, symbol),
        4 => super::aarch64::cold_pool::expected_body(&mut e.buf, symbol),
        _ => false,
    }
}

/// `find_cold_start` of AArch64 ops (for `verify`).
pub(in crate::encode) fn a64_cold_start(ops: &[crate::mach::MachOp]) -> usize {
    crate::mach::find_cold_start(ops, crate::mach::A64_REGS.rets[0], false)
}
