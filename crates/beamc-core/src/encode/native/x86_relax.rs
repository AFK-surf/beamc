//! Shorten function-local x86 branches after emission, before resolving PCs.

use alloc::vec;
use alloc::vec::Vec;

use crate::encode::{enc_err, patch_u32};
use crate::CompileError;

struct Branch {
    start: u32,
    end: u32,
    target: u32,
    target_index: usize,
    short_opcode: u8,
    short: bool,
    keep_near: bool,
}

impl Branch {
    fn saving(&self) -> u32 {
        self.end - self.start - 2
    }
}

pub(in crate::encode) struct Positions {
    branches: Vec<Branch>,
    /// Bytes removed by the first `i` branches.
    removed: Vec<u32>,
}

impl Positions {
    pub(in crate::encode) fn remap(&self, pc: u32) -> u32 {
        if pc == u32::MAX {
            return pc;
        }
        let index = self.branches.partition_point(|branch| branch.end <= pc);
        pc - self.removed[index]
    }

    pub(in crate::encode) fn outline_patches(&self) -> Vec<crate::encode::OutlinePatch> {
        let mut out = Vec::with_capacity(self.branches.len());
        let mut i = 0;
        while i < self.branches.len() {
            let b = &self.branches[i];
            let new_end = self.remap(b.end);
            let width: u8 = if b.short { 1 } else { 4 };
            out.push(crate::encode::OutlinePatch {
                disp_pos: new_end - u32::from(width),
                base_pc: new_end,
                target: self.remap(b.target),
                width,
            });
            i += 1;
        }
        out
    }
}

fn read_branch(text: &[u8], pos: u32, target: u32) -> Result<Branch, CompileError> {
    let opcode = pos.checked_sub(1).and_then(|index| text.get(index as usize));
    let (prefix, short_opcode) = match opcode {
        Some(0xE9) => (1, 0xEB),
        Some(op @ 0x80..=0x8F)
            if pos >= 2 && text[(pos - 2) as usize] == 0x0F => (2, op - 0x10),
        _ => return Err(enc_err("x86-64: invalid local branch opcode")),
    };
    Ok(Branch {
        start: pos - prefix,
        end: pos + 4,
        target,
        target_index: 0,
        short_opcode,
        short: false,
        keep_near: false,
    })
}

fn keep_tight_loops_near(branches: &mut [Branch]) {
    for index in 0..branches.len() {
        let backedge = &branches[index];
        let head = backedge.target;
        let end = backedge.end;
        if backedge.short_opcode == 0xEB
            || head >= backedge.start
            || end - head - backedge.saving() > 128
        {
            continue;
        }
        // In tight loops with conditional exits, keep those exits and
        // the backedge wide. Shortening changes the layout of the hot
        // instructions even when the loop entry stays fixed.
        let first = branches[..index].partition_point(|branch| branch.start < head);
        let mut keep_backedge = false;
        for branch in &mut branches[first..index] {
            if branch.short_opcode != 0xEB && branch.target >= end {
                branch.keep_near = true;
                keep_backedge = true;
            }
        }
        branches[index].keep_near = keep_backedge;
    }
}

fn plan(branches: &mut [Branch], last_table: u32) -> Vec<u32> {
    for i in 0..branches.len() {
        let target = branches[i].target;
        branches[i].target_index = branches.partition_point(|branch| branch.end <= target);
    }
    let mut removed = vec![0; branches.len() + 1];
    loop {
        for (i, branch) in branches.iter().enumerate() {
            removed[i + 1] = removed[i] + if branch.short { branch.saving() } else { 0 };
        }
        let mut changed = false;
        for (i, branch) in branches.iter_mut().enumerate() {
            // Before the last inline table, four-byte savings keep every table
            // aligned. A three-byte JMP saving could change that alignment.
            let saving = branch.saving();
            if branch.short || branch.keep_near || (saving == 3 && branch.start < last_table) {
                continue;
            }
            let start = branch.start - removed[i];
            let ends_before_target = branch.target_index > i;
            let target = branch.target - removed[branch.target_index]
                - if ends_before_target { saving } else { 0 };
            let disp = i64::from(target) - i64::from(start) - 2;
            if i8::try_from(disp).is_ok() {
                branch.short = true;
                changed = true;
            }
        }
        if !changed {
            return removed;
        }
    }
}

fn rewrite(text: &mut Vec<u8>, positions: &Positions) -> Result<(), CompileError> {
    let mut read = 0;
    let mut write = 0;
    for branch in &positions.branches {
        if !branch.short {
            continue;
        }
        let start = branch.start as usize;
        if read != write {
            text.copy_within(read..start, write);
        }
        write += start - read;
        read = branch.end as usize;
        text[write] = branch.short_opcode;
        let target = positions.remap(branch.target);
        let disp = i64::from(target) - write as i64 - 2;
        let disp = i8::try_from(disp).map_err(|_| enc_err("x86-64: short branch out of range"))?;
        text[write + 1] = disp as u8;
        write += 2;
    }
    if read != write {
        text.copy_within(read.., write);
        text.resize(write + text.len() - read, 0);
    }
    for (i, branch) in positions.branches.iter().enumerate() {
        if !branch.short {
            let end = branch.end - positions.removed[i];
            let target = positions.remap(branch.target);
            patch_u32(text, (end - 4) as usize, target.wrapping_sub(end));
        }
    }
    Ok(())
}

/// Resolve local branches and return the old-to-new mapping for the function.
/// Each fixup position points at the first byte of its original rel32 operand.
pub(in crate::encode) fn relax(
    text: &mut Vec<u8>,
    fix_pos: &[u32],
    fix_label: &[u32],
    labels: &[u32],
    last_table: Option<u32>,
) -> Result<Positions, CompileError> {
    let mut branches = Vec::with_capacity(fix_pos.len());
    for (&pos, &label) in fix_pos.iter().zip(fix_label) {
        let target = labels.get(label as usize).copied().unwrap_or(u32::MAX);
        if target == u32::MAX {
            return Err(enc_err("x86-64: undefined or out-of-range label"));
        }
        branches.push(read_branch(text, pos, target)?);
    }
    keep_tight_loops_near(&mut branches);
    let removed = plan(&mut branches, last_table.unwrap_or(0));
    let positions = Positions { branches, removed };
    rewrite(text, &positions)?;
    Ok(positions)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_short_displacement_boundaries() {
        for (target, short) in [(133, true), (134, false)] {
            let mut text = vec![0x90; 135];
            text[..6].copy_from_slice(&[0x0F, 0x84, 0, 0, 0, 0]);
            let positions = relax(&mut text, &[2], &[0], &[target], None).expect("valid Jcc");
            if short {
                assert_eq!(&text[..2], &[0x74, 0x7F]);
                assert_eq!(positions.remap(target), target - 4);
            } else {
                assert_eq!(&text[..6], &[0x0F, 0x84, 0x80, 0, 0, 0]);
            }
        }

        for (start, short) in [(126, true), (127, false)] {
            let mut text = vec![0x90; start + 5];
            text[start..].copy_from_slice(&[0xE9, 0, 0, 0, 0]);
            relax(&mut text, &[(start + 1) as u32], &[0], &[0], None).expect("valid JMP");
            if short {
                assert_eq!(&text[start..], &[0xEB, 0x80]);
            } else {
                assert_eq!(&text[start..], &[0xE9, 0x7C, 0xFF, 0xFF, 0xFF]);
            }
        }
    }

    #[test]
    fn shortening_one_branch_brings_another_into_range() {
        let mut text = vec![0x90; 136];
        text[..11].copy_from_slice(&[0x0F, 0x85, 0, 0, 0, 0, 0xE9, 0, 0, 0, 0]);
        let positions = relax(&mut text, &[2, 7], &[0, 1], &[135, 11], None).expect("local branches");
        assert_eq!(&text[..4], &[0x75, 126, 0xEB, 0]);
        assert_eq!(positions.remap(6), 2);
        assert_eq!(positions.remap(11), 4);
        assert_eq!(positions.remap(135), 128);
        assert_eq!(positions.remap(u32::MAX), u32::MAX);
    }

    #[test]
    fn keeps_tight_loop_exit_and_backedge_near() {
        let mut text = vec![0x90; 40];
        text[..6].copy_from_slice(&[0x0F, 0x84, 0, 0, 0, 0]);
        text[10..16].copy_from_slice(&[0x0F, 0x84, 0, 0, 0, 0]);
        text[24..30].copy_from_slice(&[0x0F, 0x82, 0, 0, 0, 0]);
        let positions = relax(&mut text, &[2, 12, 26], &[1, 1, 0], &[8, 34], None)
            .expect("local loop");
        assert_eq!(&text[..2], &[0x74, 28]);
        assert_eq!(&text[6..12], &[0x0F, 0x84, 18, 0, 0, 0]);
        assert_eq!(&text[20..26], &[0x0F, 0x82, 0xEA, 0xFF, 0xFF, 0xFF]);
        assert_eq!(positions.remap(34), 30);
    }

    #[test]
    fn shortens_tight_backedge_without_conditional_exit() {
        let mut text = vec![0x90; 26];
        text[20..].copy_from_slice(&[0x0F, 0x82, 0, 0, 0, 0]);
        relax(&mut text, &[22], &[0], &[4], None).expect("local loop");
        assert_eq!(&text[20..], &[0x72, 0xEE]);
    }

    #[test]
    fn preserves_table_alignment_and_adjacent_speculation_barriers() {
        let mut text = vec![0x90; 30];
        text[..6].copy_from_slice(&[0x0F, 0x85, 0, 0, 0, 0]);
        text[6..13].copy_from_slice(&[0xE9, 0, 0, 0, 0, 0x0F, 0x0B]);
        text[16..20].copy_from_slice(&[1, 2, 3, 4]);
        text[20..27].copy_from_slice(&[0xE9, 0, 0, 0, 0, 0x0F, 0x0B]);
        let positions = relax(&mut text, &[2, 7, 21], &[0, 0, 1], &[13, 27], Some(16))
            .expect("aligned inline table");
        assert_eq!(&text[..9], &[0x75, 7, 0xE9, 2, 0, 0, 0, 0x0F, 0x0B]);
        assert_eq!(positions.remap(16), 12);
        assert_eq!(&text[12..16], &[1, 2, 3, 4]);
        assert_eq!(&text[16..20], &[0xEB, 2, 0x0F, 0x0B]);
    }
}
