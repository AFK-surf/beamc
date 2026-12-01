//! Size and layout shared by stack and heap match-context slices and skips.

use super::hot_path::boxed_word_offset;
use super::*;
use crate::abi::{IMMED2_SHIFT, TAG_ATOM, TAG_IMMED2_MASK};
use crate::abi_names::term_layout::{SUB_BIN_OFFSET, SUB_BIN_ORIG, SUB_BIN_SIZE, SUB_BIN_WORDS};
use crate::ssa::BsKind;

// beamrt::binary::sub_of copies byte-aligned results of this size.
pub(super) const COPY_BITS: u64 = 64 * 8;

#[derive(Clone, Copy)]
pub(super) enum Size {
    Bits(u64),
    Rest(u32),
    Variable(u32),
}

impl Size {
    pub(super) fn of(s: &Sel, op: &PrimOp, args: &[ValId]) -> Option<Self> {
        let (kind, unit) = match op {
            PrimOp::BsGet { kind, unit, .. } | PrimOp::BsSkip { kind, unit, .. } => (*kind, *unit),
            _ => return None,
        };
        let bits = bs_const_bits(&s.plan.consts, op, args);
        if bits != u64::MAX {
            return Some(Self::Bits(bits));
        }
        if !bs_var_size_ok(op, args) {
            return None;
        }
        let size = s.plan.consts[args[1].0 as usize];
        if kind == BsKind::Binary
            && size.is_some_and(|value| {
                value & TAG_IMMED2_MASK == TAG_ATOM
                    && s.prog
                        .atom_table
                        .get((value >> IMMED2_SHIFT) as usize)
                        .is_some_and(|name| name == "all")
            })
        {
            Some(Self::Rest(unit))
        } else {
            Some(Self::Variable(unit))
        }
    }

    pub(super) fn always_copies(self) -> bool {
        matches!(self, Self::Bits(bits) if bits <= COPY_BITS && bits.is_multiple_of(8))
    }
}

pub(super) fn direct_origin(s: &mut Sel, origin: u8, tmp: u8, slow: u32) {
    let direct = new_label(s);
    emit(
        s,
        MachOp::Load {
            dst: tmp,
            base: origin,
            off: boxed_word_offset(0),
        },
    );
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::And,
            dst: tmp,
            imm: HDR_SUBTAG_MASK as i32,
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: tmp,
            imm: HDR_HEAP_BIN as i32,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Eq,
            label: direct,
        },
    );
    emit(
        s,
        MachOp::CmpRI {
            a: tmp,
            imm: HDR_REFC_BIN as i32,
        },
    );
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ne,
            label: slow,
        },
    );
    emit(s, MachOp::Label(direct));
}

pub(super) fn store_word(s: &mut Sel, src: u8, index: usize) {
    emit(
        s,
        MachOp::Store {
            src,
            base: s.ri.heap,
            off: (index * 8) as i32,
        },
    );
}

pub(super) fn write_size(s: &mut Sel, src: u8) {
    store_word(s, src, SUB_BIN_SIZE);
}

pub(super) fn write_origin(s: &mut Sel, origin: u8) {
    store_word(s, origin, SUB_BIN_ORIG);
}

pub(super) fn write_offset(s: &mut Sel, offset: u8) {
    store_word(s, offset, SUB_BIN_OFFSET);
}

pub(super) fn write_header(s: &mut Sel, tmp: u8) {
    emit_const_bits(s, tmp, make_header(HDR_SUB_BIN, (SUB_BIN_WORDS - 1) as u64));
    store_word(s, tmp, 0);
}
