//! Fixed-width integer and UTF-8 reads shared by stack and heap match contexts.

use super::*;
use crate::abi::{SMALL_SHIFT, TAG_SMALL};
use crate::ssa::{BsKind, BS_FLAG_LITTLE, BS_FLAG_NATIVE, BS_FLAG_SIGNED};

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
