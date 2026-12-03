//! Fixed-width integer and UTF-8 reads shared by stack and heap match contexts.

use super::*;
use crate::abi::{SMALL_SHIFT, TAG_SMALL};
use crate::ssa::{BsKind, BS_FLAG_LITTLE, BS_FLAG_NATIVE, BS_FLAG_SIGNED};

#[derive(Clone, Copy)]
pub(super) struct SmallRange {
    pub(super) min: i64,
    pub(super) max: i64,
}

fn integer_get(ins: &SsaInstr, value: ValId) -> Option<(&PrimOp, &[ValId], u32)> {
    match ins {
        SsaInstr::Prim { dsts, op: op @ PrimOp::BsGet { kind: BsKind::Integer, flags, .. }, args, .. }
            if dsts.as_slice() == [value] && args.len() == 2 =>
        {
            Some((op, args, *flags))
        }
        _ => None,
    }
}

fn integer_range(bits: u64, flags: u32) -> Option<SmallRange> {
    // Every successful fixed-width read in this range is a small integer,
    // including an unaligned read serviced by the runtime.
    if bits > 63 - u64::from(SMALL_SHIFT) {
        return None;
    }
    if bits == 0 || flags & BS_FLAG_SIGNED == 0 {
        Some(SmallRange { min: 0, max: (1i64 << bits) - 1 })
    } else {
        let half = 1i64 << (bits - 1);
        Some(SmallRange { min: -half, max: half - 1 })
    }
}

/// Successful integer reads dominate their uses even when the instruction
/// has a failure edge. Follow only unambiguous ordinary edges across blocks.
pub(super) fn small_before(s: &Sel, mut value: ValId) -> Option<SmallRange> {
    let mut block = s.cur_b;
    let mut end = s.cur_k;
    for _ in 0..4 {
        let bb = &s.f.blocks[block];
        if let Some((op, args, flags)) = bb.instrs[..end].iter().rev()
            .find_map(|ins| integer_get(ins, value))
        {
            return integer_range(bs_const_bits(&s.plan.consts, op, args), flags);
        }
        let (pred, edge_args) = super::branch_fusion::single_incoming(s, block)?;
        if let Some(index) = bb.params.iter().position(|&param| param == value) {
            value = *edge_args.get(index)?;
        }
        block = pred;
        end = s.f.blocks[block].instrs.len();
    }
    None
}

/// Check both halves of the raw producer/consumer contract from the exact
/// SSA. No safepoint can observe the temporary untagged value and no edge
/// or other instruction can consume it as a Term.
pub(super) fn raw_switch(s: &Sel, value: ValId) -> Option<SmallRange> {
    let bb = &s.f.blocks[s.cur_b];
    let SsaTerm::Switch { val, kind: SwitchKind::Exact, cases, default_args, .. } = &bb.term else {
        return None;
    };
    if *val != value || vtype(s, value) != ValType::Term || default_args.contains(&value)
        || cases.iter().any(|case| case.args.contains(&value))
    {
        return None;
    }
    let last = bb.instrs.iter().rposition(|i| !matches!(i, SsaInstr::Line { .. }))?;
    let (op, args, flags) = integer_get(&bb.instrs[last], value)?;
    let bits = bs_const_bits(&s.plan.consts, op, args);
    if s.webs.of(args[0]) != BS_WEB_NONE || !matches!(bits, 8 | 16 | 32) {
        return None;
    }
    let mut uses = Vec::new();
    for (block, body) in s.f.blocks.iter().enumerate() {
        if block != s.cur_b {
            term_uses(&body.term, &mut uses);
        }
        for ins in &body.instrs {
            instr_uses(ins, &mut uses);
        }
    }
    if uses.contains(&value) {
        return None;
    }
    integer_range(bits, flags)
}

fn preserves_heap_match(ins: &SsaInstr) -> bool {
    matches!(ins, SsaInstr::Line { .. } | SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. } | SsaInstr::ConstNil { .. } | SsaInstr::ConstFloatBits { .. })
}

/// On the sole true edge of a heap ensure, no intervening instruction may
/// call out or mutate the context through an alias.
pub(super) fn heap_ensured(s: &Sel, context: ValId, bits: u64) -> bool {
    let Some((block, args)) = super::branch_fusion::single_incoming(s, s.cur_b) else {
        return false;
    };
    let pred = &s.f.blocks[block];
    let SsaTerm::Branch { cond, then_bb, .. } = pred.term else {
        return false;
    };
    if then_bb.0 as usize != s.cur_b || vtype(s, cond) != ValType::Bool {
        return false;
    }
    let body = &s.f.blocks[s.cur_b];
    let input = match body.params.iter().position(|&param| param == context) {
        Some(index) => args[index],
        None => context,
    };
    if s.webs.of(input) != BS_WEB_NONE || !body.instrs[..s.cur_k].iter().all(preserves_heap_match) {
        return false;
    }
    let ins = pred.instrs.iter().rev().find(|ins| !preserves_heap_match(ins));
    match ins {
        Some(SsaInstr::Prim { dsts, op: PrimOp::BsEnsureAtLeast { bits: minimum, .. }
            | PrimOp::BsEnsureExactly { bits: minimum }, args, fail: None }) =>
        {
            dsts.as_slice() == [cond] && args.as_slice() == [input] && *minimum >= bits
        }
        _ => false,
    }
}

#[derive(Clone, Copy)]
pub(super) struct Read {
    pub(super) bits: u8,
    ascii: bool,
    little: bool,
    signed: bool,
}

impl Read {
    pub(super) fn for_get(kind: BsKind, bits: u64, flags: u32) -> Option<Self> {
        match kind {
            BsKind::Utf8 => Some(Self {
                bits: 8,
                ascii: true,
                little: false,
                signed: false,
            }),
            BsKind::Integer if matches!(bits, 8 | 16 | 32 | 64) => Some(Self {
                bits: bits as u8,
                ascii: false,
                little: flags & (BS_FLAG_LITTLE | BS_FLAG_NATIVE) != 0,
                signed: flags & BS_FLAG_SIGNED != 0,
            }),
            _ => None,
        }
    }

    pub(super) fn is_utf8(self) -> bool {
        self.ascii
    }

    pub(super) fn needs_value_check(self) -> bool {
        self.ascii || self.bits == 64
    }

    pub(super) fn load(self, s: &mut Sel, dst: u8, base: u8, index: u8) {
        emit(
            s,
            MachOp::LoadIdx {
                dst,
                base,
                index,
                size: self.bits / 8,
            },
        );
        if !self.little && self.bits > 8 {
            emit(
                s,
                MachOp::Bswap {
                    dst,
                    wide: self.bits == 64,
                },
            );
            if self.bits == 16 {
                emit(
                    s,
                    MachOp::Shift {
                        op: ShiftOp::Shr,
                        dst,
                        amt: 16,
                    },
                );
            }
        }
        if self.signed && self.bits < 64 {
            let shift = 64 - self.bits;
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Shl,
                    dst,
                    amt: shift,
                },
            );
            emit(
                s,
                MachOp::Shift {
                    op: ShiftOp::Sar,
                    dst,
                    amt: shift,
                },
            );
        }
    }

    /// Reject a multi-byte UTF-8 prefix or an integer that needs a bignum.
    /// The context has not been advanced, so the existing matcher can retry.
    pub(super) fn check_value(self, s: &mut Sel, value: u8, tmp: u8, slow: u32) {
        if self.ascii {
            emit(
                s,
                MachOp::CmpRI {
                    a: value,
                    imm: 0x80,
                },
            );
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Uge,
                    label: slow,
                },
            );
        } else if self.bits == 64 {
            emit(
                s,
                MachOp::MovRR {
                    dst: tmp,
                    src: value,
                },
            );
            if self.signed {
                emit(
                    s,
                    MachOp::Shift {
                        op: ShiftOp::Shl,
                        dst: tmp,
                        amt: SMALL_SHIFT as u8,
                    },
                );
                emit(
                    s,
                    MachOp::Shift {
                        op: ShiftOp::Sar,
                        dst: tmp,
                        amt: SMALL_SHIFT as u8,
                    },
                );
                emit(s, MachOp::CmpRR { a: tmp, b: value });
            } else {
                emit(
                    s,
                    MachOp::Shift {
                        op: ShiftOp::Shr,
                        dst: tmp,
                        amt: 64 - SMALL_SHIFT as u8 - 1,
                    },
                );
                emit(s, MachOp::CmpRI { a: tmp, imm: 0 });
            }
            emit(
                s,
                MachOp::Jcc {
                    cond: Cond::Ne,
                    label: slow,
                },
            );
        }
    }
}

pub(super) fn tag_small(s: &mut Sel, dst: u8) {
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Shl,
            dst,
            amt: SMALL_SHIFT as u8,
        },
    );
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::Or,
            dst,
            imm: TAG_SMALL as i32,
        },
    );
}

/// Position/index in the stack web is the absolute bit offset into its backing store.
/// An aligned fixed-width read can use the base cached and maintained by GC.
pub(super) fn stack(
    s: &mut Sel,
    read: Read,
    ctx: ValId,
    dst: ValId,
    raw: bool,
    exhausted: u32,
    slow: u32,
) -> Result<(), CompileError> {
    let (value, tmp, sp) = (s.ri.s0, s.ri.s1, s.ri.sp);
    let ms = ms_off(s, ctx);
    let pos = bs_off_reg(s, ctx, tmp);
    let bits = read.bits as i32;
    if !bs_bits_ensured(s, ctx, bits as u64) {
        emit(
            s,
            MachOp::Load {
                dst: value,
                base: sp,
                off: ms + MS_END,
            },
        );
        emit(s, MachOp::CmpRR { a: value, b: pos });
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Ult,
                label: exhausted,
            },
        );
        emit(
            s,
            MachOp::AluRR {
                op: AluOp::Sub,
                dst: value,
                src: pos,
            },
        );
        emit(
            s,
            MachOp::CmpRI {
                a: value,
                imm: bits,
            },
        );
        emit(
            s,
            MachOp::Jcc {
                cond: Cond::Ult,
                label: exhausted,
            },
        );
    }
    emit(
        s,
        MachOp::MovRR {
            dst: value,
            src: pos,
        },
    );
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::And,
            dst: value,
            imm: 7,
        },
    );
    emit(s, MachOp::CmpRI { a: value, imm: 0 });
    emit(
        s,
        MachOp::Jcc {
            cond: Cond::Ne,
            label: slow,
        },
    );

    emit(
        s,
        MachOp::MovRR {
            dst: value,
            src: pos,
        },
    );
    emit(
        s,
        MachOp::Shift {
            op: ShiftOp::Shr,
            dst: value,
            amt: 3,
        },
    );
    if !read.needs_value_check() {
        advance_stack(s, ctx, pos, bits);
    }
    emit(
        s,
        MachOp::Load {
            dst: tmp,
            base: sp,
            off: ms + MS_BASE,
        },
    );
    read.load(s, value, tmp, value);
    if read.needs_value_check() {
        read.check_value(s, value, tmp, slow);
        let pos = bs_off_reg(s, ctx, tmp);
        advance_stack(s, ctx, pos, bits);
    }
    if !raw {
        tag_small(s, value);
    }
    put(s, dst, value)
}

fn advance_stack(s: &mut Sel, ctx: ValId, pos: u8, bits: i32) {
    emit(
        s,
        MachOp::AluRI {
            op: AluOp::Add,
            dst: pos,
            imm: bits,
        },
    );
    if pos == s.ri.s1 {
        bs_off_set(s, ctx, pos);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn success_range_includes_signed_extremes_and_rejects_bignum_width() {
        let unsigned = integer_range(59, 0).expect("unsigned 59-bit segment");
        assert_eq!((unsigned.min, unsigned.max), (0, (1 << 59) - 1));
        let signed = integer_range(16, BS_FLAG_SIGNED).expect("signed 16-bit segment");
        assert_eq!((signed.min, signed.max), (-32_768, 32_767));
        let empty = integer_range(0, BS_FLAG_SIGNED).expect("empty signed segment");
        assert_eq!((empty.min, empty.max), (0, 0));
        assert!(integer_range(60, 0).is_none());
        assert!(integer_range(u64::MAX, 0).is_none());
    }
}
