//! Expand out-of-range local AArch64 conditional branches before patching.

use alloc::vec::Vec;

use crate::encode::aarch64::{b, OpsState, RelocReq};
use crate::encode::{enc_err, read_u32, PrimFixup, Relocation};
use crate::CompileError;

pub(crate) const SHORT_REACH: u32 = 1 << 20;
const INSN_BYTES: u32 = 4;

fn displaced(pc: u32, expanded: &[u32]) -> u32 {
    if pc == u32::MAX {
        return pc;
    }
    pc + expanded.partition_point(|&pos| pos < pc) as u32 * INSN_BYTES
}

fn invert_short(word: u32) -> Result<u32, CompileError> {
    let inverted = if word & 0xFF00_0010 == 0x5400_0000 && word & 0xF < 14 {
        word ^ 1 // B.cond
    } else if word & 0x7E00_0000 == 0x3400_0000 {
        word ^ (1 << 24) // CBZ / CBNZ
    } else {
        return Err(enc_err("aarch64: invalid conditional branch fixup"));
    };
    Ok((inverted & 0xFF00_001F) | (2 << 5))
}

pub(crate) fn relax(
    text: &mut Vec<u8>,
    st: &mut OpsState,
    table_offsets: &mut [u32],
    relocs: &mut [Relocation],
    prim_fixups: &mut [PrimFixup],
    long_kind: u8,
) -> Result<(), CompileError> {
    let mut expanded = Vec::new();
    let mut pending = Vec::new();
    loop {
        for ((&pos, &label), &kind) in st.fix_pos.iter().zip(&st.fix_label).zip(&st.fix_kind) {
            if kind != long_kind && expanded.binary_search(&pos).is_err() {
                let target = st.labels.get(label as usize).copied().unwrap_or(u32::MAX);
                if target != u32::MAX {
                    let delta = i64::from(displaced(target, &expanded))
                        - i64::from(displaced(pos, &expanded));
                    let reach = i64::from(SHORT_REACH);
                    if !(-reach..reach).contains(&delta) {
                        pending.push(pos);
                    }
                }
            }
        }
        if pending.is_empty() {
            break;
        }
        let len = text.len() as u64 + INSN_BYTES as u64 * (expanded.len() + pending.len()) as u64;
        if len >= u64::from(u32::MAX) {
            return Err(enc_err("aarch64: relaxed function is too large"));
        }
        // Insertions between a branch and its target can only increase its
        // absolute displacement. Each pass adds at least one new position.
        expanded.append(&mut pending);
        expanded.sort_unstable();
    }
    if expanded.is_empty() {
        return Ok(());
    }

    let mut output = Vec::with_capacity(text.len() + INSN_BYTES as usize * expanded.len());
    let mut cursor = 0;
    for &pos in &expanded {
        let pos = pos as usize;
        let inverted = invert_short(read_u32(text, pos))?;
        output.extend_from_slice(&text[cursor..pos]);
        output.extend_from_slice(&inverted.to_le_bytes());
        output.extend_from_slice(&b(0).to_le_bytes());
        cursor = pos + INSN_BYTES as usize;
    }
    output.extend_from_slice(&text[cursor..]);
    *text = output;

    // The original fixup loop patches the new B and all other local branches.
    for (pos, kind) in st.fix_pos.iter_mut().zip(&mut st.fix_kind) {
        let old = *pos;
        *pos = displaced(old, &expanded);
        if expanded.binary_search(&old).is_ok() {
            *pos += INSN_BYTES;
            *kind = long_kind;
        }
    }
    for pc in st.labels.iter_mut().chain(&mut st.sp_pcs).chain(table_offsets) {
        *pc = displaced(*pc, &expanded);
    }
    for fixup in &mut st.func_fixups {
        fixup.pos = displaced(fixup.pos, &expanded);
    }
    for fixup in prim_fixups {
        fixup.pos = displaced(fixup.pos, &expanded);
    }
    for req in &mut st.relocs {
        let pos = match req {
            RelocReq::RtCall { pos, .. }
            | RelocReq::GrowStack { pos }
            | RelocReq::SymPage { pos, .. }
            | RelocReq::SymLo12 { pos, .. } => pos,
        };
        *pos = displaced(*pos, &expanded);
    }
    for relocation in relocs {
        relocation.offset = displaced(relocation.offset, &expanded);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::aarch64::{b_cond, RET};
    use crate::encode::{patch_u32, FuncFixup, RelocKind};
    use crate::mach::Cond;
    use alloc::vec;

    #[test]
    fn grows_to_fixed_point_and_moves_function_offsets() {
        // The second branch is exactly out of range. Expanding it pushes the
        // target of the first branch out of range on the next pass.
        let mut text = vec![0; SHORT_REACH as usize + 8];
        patch_u32(&mut text, 0, b_cond(Cond::Eq, 0));
        patch_u32(&mut text, 4, b_cond(Cond::Ult, 0));
        patch_u32(&mut text, (SHORT_REACH - 4) as usize, RET);
        let mut st = OpsState {
            labels: vec![0, SHORT_REACH - 4, SHORT_REACH + 4],
            fix_pos: vec![0, 4, 12],
            fix_label: vec![1, 2, 0],
            fix_kind: vec![1, 1, 0],
            sp_pcs: vec![4, 16, u32::MAX],
            relocs: vec![RelocReq::GrowStack { pos: 8 }],
            func_fixups: vec![FuncFixup { pos: 12, func: 1 }],
            bad: false,
        };
        let mut tables = [SHORT_REACH];
        let mut relocs = [Relocation {
            offset: 8,
            symbol: "callee".into(),
            kind: RelocKind::AArch64Call26,
            addend: 0,
        }];
        let mut prims = [PrimFixup { pos: 16, local: 0 }];
        relax(&mut text, &mut st, &mut tables, &mut relocs, &mut prims, 0)
            .expect("relax both branches");

        assert_eq!(read_u32(&text, 0), b_cond(Cond::Ne, 2));
        assert_eq!(read_u32(&text, 4), b(0));
        assert_eq!(read_u32(&text, 8), b_cond(Cond::Uge, 2));
        assert_eq!(read_u32(&text, 12), b(0));
        assert_eq!(read_u32(&text, SHORT_REACH as usize + 4), RET);
        assert_eq!(text.len(), SHORT_REACH as usize + 16);
        assert_eq!(st.fix_pos, [4, 12, 20]);
        assert_eq!(st.fix_kind, [0, 0, 0]);
        assert_eq!(st.labels, [0, SHORT_REACH + 4, SHORT_REACH + 12]);
        assert_eq!(st.sp_pcs, [8, 24, u32::MAX]);
        assert!(matches!(st.relocs[0], RelocReq::GrowStack { pos: 16 }));
        assert_eq!(st.func_fixups[0].pos, 20);
        assert_eq!(relocs[0].offset, 16);
        assert_eq!(prims[0].pos, 24);
        assert_eq!(tables, [SHORT_REACH + 8]);
    }

    #[test]
    fn preserves_register_and_width_when_inverting_compare_and_branch() {
        assert_eq!(invert_short(0xB400_0003).unwrap(), 0xB500_0043);
        assert_eq!(invert_short(0x3500_0007).unwrap(), 0x3400_0047);
    }
}
