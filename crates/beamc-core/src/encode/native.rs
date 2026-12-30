//! Lower process-stack runtime calls onto the ordinary call encoder. This
//! reuses its local branch fixups and return-address safepoint bookkeeping.

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::NativeThunk;
use crate::mach::MachOp;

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
mod outline;
pub(super) mod x64_ext;
pub(super) mod x64_outline;
pub(super) mod x64_setup;
pub(super) mod x86_relax;
pub(super) mod a64_outline;
pub(super) mod a64_pairs;
pub(super) mod flow;
pub(super) mod a64_setup;
pub(super) mod a64_relax;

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

struct FuncCodeGraph<'a>(&'a [FuncCode]);

impl crate::opt::callgraph::CallGraph for FuncCodeGraph<'_> {
    fn node_count(&self) -> usize {
        self.0.len()
    }
    fn edge_count(&self, node: usize) -> usize {
        self.0[node].func_fixups.len()
    }
    fn edge_target(&self, node: usize, edge: usize) -> usize {
        self.0[node].func_fixups[edge].func as usize
    }
}

/// Iterative Tarjan SCC over the static call graph (`FuncCode::func_fixups`) to mark every
/// function belonging to a direct or mutual recursion cycle (`self-loop` or `|SCC| >= 2`).
fn find_recursive_funcs(codes: &[FuncCode]) -> Vec<bool> {
    let rec = crate::opt::callgraph::recursive_nodes(&FuncCodeGraph(codes));
    let n = codes.len();
    let mut is_rec = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        is_rec.push(rec.contains(i));
        i += 1;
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

#[cfg(test)]
mod tests {
    use super::{collect_hot_protected_funcs, find_recursive_funcs, FuncCode, FuncFixup};
    use crate::encode::{FuncLayout, FuncMeta, OutlineInfo};
    use alloc::string::String;
    use alloc::vec;
    use alloc::vec::Vec;

    fn dummy_func(callees: &[u32], hot_fixup_count: u32, has_hot_loop: bool) -> FuncCode {
        FuncCode {
            text: Vec::new(),
            relocs: Vec::new(),
            func_fixups: callees
                .iter()
                .enumerate()
                .map(|(i, &func)| FuncFixup { pos: i as u32, func })
                .collect(),
            prim_fixups: Vec::new(),
            sym_fixups: Vec::new(),
            layout: FuncLayout { start: 0, len: 0, safepoint_pcs: Vec::new() },
            meta: FuncMeta {
                symbol: String::new(),
                stack_maps: Vec::new(),
                pcln: Vec::new(),
                missing_safepoint: false,
            },
            align: 1,
            outline: OutlineInfo {
                runs: Vec::new(),
                patches: Vec::new(),
                has_hot_loop,
                hot_fixup_count,
            },
            steps: Vec::new(),
        }
    }

    #[test]
    fn find_recursive_funcs_and_four_hop_hot_protection() {
        // 0 <-> 1: mutual recursion SCC (with duplicate edge + OOB target)
        // 1 -> 2 (hot) -> 3 (hot) -> 4 (hot) -> 5 (hot, 4th hop) -> 6 (5th hop, not protected)
        // 7 -> 7 (self-loop with OOB)
        // 8 -> 0 (acyclic caller into SCC, not recursive and not protected)
        let codes = vec![
            dummy_func(&[1, 1, 99, u32::MAX], 4, false),
            dummy_func(&[0, 2], 2, false),
            dummy_func(&[3], 1, false),
            dummy_func(&[4], 1, false),
            dummy_func(&[5], 1, false),
            dummy_func(&[6], 1, false),
            dummy_func(&[], 0, false),
            dummy_func(&[7, 42], 2, false),
            dummy_func(&[0], 1, false),
        ];
        assert_eq!(
            find_recursive_funcs(&codes),
            vec![true, true, false, false, false, false, false, true, false]
        );
        assert_eq!(
            collect_hot_protected_funcs(&codes),
            vec![true, true, true, true, true, true, false, true, false]
        );
    }
}
