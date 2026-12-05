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
pub(super) fn raw_switch(s: &mut Sel, value: ValId) -> Option<SmallRange> {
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
    if !has_one_use(s, value) {
        return None;
    }
    integer_range(bits, flags)
}

fn has_one_use(s: &mut Sel, value: ValId) -> bool {
    if s.use_counts.is_empty() {
        s.use_counts = value_use_counts(s.f);
    }
    s.use_counts[value.0 as usize] == 1
}

fn value_use_counts(f: &SsaFunction) -> Vec<u8> {
    #[cfg(test)]
    tests::USE_ANALYSES.with(|count| count.set(count.get() + 1));

    let mut counts = alloc::vec![0u8; f.val_types.len()];
    let mut uses = Vec::new();
    // Count syntactic uses even in unreachable blocks. The switch operand
    // contributes one, so any other use must keep the tagged representation.
    for body in &f.blocks {
        term_uses(&body.term, &mut uses);
        for ins in &body.instrs {
            instr_uses(ins, &mut uses);
        }
        for value in &uses {
            let count = &mut counts[value.0 as usize];
            *count = (*count + 1).min(2);
        }
        uses.resize(0, ValId(0));
    }
    counts
}

#[path = "match_facts.rs"]
mod facts;

pub(super) fn heap_fact(s: &Sel, context: ValId, minimum: Option<u64>) -> bool {
    facts::verify(s, context, minimum)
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

    /// Like `for_get`, also accepting non-power-of-two byte-multiple widths
    /// (`24 | 40 | 48 | 56`) when the caller provides 3 distinct registers
    /// (`dst`, `base`, `index`) to compose bounded sub-loads without over-reading.
    pub(super) fn for_heap_get(kind: BsKind, bits: u64, flags: u32) -> Option<Self> {
        if let Some(read) = Self::for_get(kind, bits, flags) {
            return Some(read);
        }
        match kind {
            BsKind::Integer if matches!(bits, 24 | 40 | 48 | 56) => Some(Self {
                bits: bits as u8,
                ascii: false,
                little: flags & (BS_FLAG_LITTLE | BS_FLAG_NATIVE) != 0,
                signed: flags & BS_FLAG_SIGNED != 0,
            }),
            _ => None,
        }
    }

    pub(super) fn is_pow2_bytes(self) -> bool {
        (self.bits / 8).is_power_of_two()
    }

    pub(super) fn is_utf8(self) -> bool {
        self.ascii
    }

    pub(super) fn needs_value_check(self) -> bool {
        self.ascii || self.bits == 64
    }

    pub(super) fn load(self, s: &mut Sel, dst: u8, base: u8, index: u8) {
        self.load_with_remaining(s, dst, base, index, None);
    }

    pub(super) fn load_with_remaining(
        self,
        s: &mut Sel,
        dst: u8,
        base: u8,
        index: u8,
        remaining: Option<u8>,
    ) {
        let total_bytes = self.bits / 8;
        if total_bytes.is_power_of_two() {
            emit(
                s,
                MachOp::LoadIdx {
                    dst,
                    base,
                    index,
                    size: total_bytes,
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
        } else if let Some(rem_reg) = remaining {
            // Fast path when a wider power-of-two load stays within the binary bounds
            // (e.g., 8-byte load for 40/48/56-bit reads, 4-byte load for 24-bit reads).
            // Only the final < wide_bytes tail of the buffer takes the cold bounded path.
            let wide_bytes = if total_bytes < 4 { 4u8 } else { 8u8 };
            let wide_bits = i32::from(wide_bytes) * 8;
            let bounded = new_label(s);
            let loaded = new_label(s);
            emit(s, MachOp::CmpRI { a: rem_reg, imm: wide_bits });
            emit(s, MachOp::Jcc { cond: Cond::Ult, label: bounded });
            emit(s, MachOp::LoadIdx { dst, base, index, size: wide_bytes });
            if !self.little {
                emit(s, MachOp::Bswap { dst, wide: wide_bytes == 8 });
                emit(s, MachOp::Shift { op: ShiftOp::Shr, dst, amt: (wide_bits as u8) - self.bits });
            } else {
                let shift = 64 - self.bits;
                emit(s, MachOp::Shift { op: ShiftOp::Shl, dst, amt: shift });
                emit(s, MachOp::Shift { op: ShiftOp::Shr, dst, amt: shift });
            }
            emit(s, MachOp::Label(loaded));
            let was_cold = s.in_cold;
            s.in_cold = true;
            emit(s, MachOp::Label(bounded));
            self.load_bounded_multi(s, dst, base, index, total_bytes);
            emit(s, MachOp::Jmp { label: loaded });
            s.in_cold = was_cold;
        } else {
            self.load_bounded_multi(s, dst, base, index, total_bytes);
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

    fn load_bounded_multi(self, s: &mut Sel, dst: u8, base: u8, index: u8, total_bytes: u8) {
        // Compose bounded 4/2/1-byte loads for 3/5/6/7-byte integers (24/40/48/56 bits)
        // without reading past the slice end. Caller guarantees `dst`, `base`, `index`
        // are distinct and `base`/`index` are dead after this call.
        emit(s, MachOp::AluRR { op: AluOp::Add, dst: base, src: index });
        let mut rem = total_bytes;
        let mut off: u64 = 0;
        let mut shift: u8 = 0;
        while rem > 0 {
            let size = if rem >= 4 { 4 } else if rem >= 2 { 2 } else { 1 };
            let target = if off == 0 { dst } else { index };
            emit(s, MachOp::MovRI { dst: index, imm: off });
            emit(s, MachOp::LoadIdx { dst: target, base, index, size });
            if !self.little && size > 1 {
                emit(s, MachOp::Bswap { dst: target, wide: false });
                if size == 2 {
                    emit(s, MachOp::Shift { op: ShiftOp::Shr, dst: target, amt: 16 });
                }
            }
            if off != 0 {
                if self.little {
                    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst: index, amt: shift });
                } else {
                    emit(s, MachOp::Shift { op: ShiftOp::Shl, dst, amt: size * 8 });
                }
                emit(s, MachOp::AluRR { op: AluOp::Or, dst, src: index });
            }
            off += u64::from(size);
            shift += size * 8;
            rem -= size;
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
    extern crate std;

    use super::*;
    use crate::lower_rt::lower_function;
    use crate::ssa::{CallConv, SsaBlock};
    use alloc::vec;
    use core::cell::Cell;
    use std::thread_local; // Per-test accounting for whole-function scans.

    thread_local! {
        pub(super) static USE_ANALYSES: Cell<usize> = const { Cell::new(0) };
    }

    #[test]
    fn selects_raw_switches_in_a_large_match_function() {
        const READS: u32 = 768;
        const KEY: i32 = 200;
        let context = ValId(0);
        let width = ValId(1);
        let exit = BlockId(READS + 1);
        let mut blocks = vec![SsaBlock {
            id: BlockId(0),
            params: vec![context],
            instrs: vec![SsaInstr::ConstSmall { dst: width, val: 8 }],
            term: SsaTerm::Jump { target: BlockId(1), args: vec![] },
        }];
        for id in 1..=READS {
            let value = ValId(id + 1);
            blocks.push(SsaBlock {
                id: BlockId(id),
                params: vec![],
                instrs: vec![SsaInstr::Prim {
                    dsts: vec![value],
                    op: PrimOp::BsGet { kind: BsKind::Integer, unit: 1, flags: 0 },
                    args: vec![context, width],
                    fail: None,
                }],
                term: SsaTerm::Switch {
                    val: value,
                    kind: SwitchKind::Exact,
                    cases: vec![SwitchCase {
                        key: SwitchKey::Small(i64::from(KEY)),
                        target: exit,
                        args: vec![],
                    }],
                    default: BlockId(id + 1),
                    default_args: vec![],
                },
            });
        }
        // The final read escapes to a successor and requires a tagged value.
        let last = &mut blocks[READS as usize];
        let SsaTerm::Switch { default, .. } = &mut last.term else {
            panic!("last read must feed a switch");
        };
        *default = BlockId(exit.0 + 1);
        blocks.push(SsaBlock {
            id: exit,
            params: vec![],
            instrs: vec![],
            term: SsaTerm::Return(vec![width]),
        });
        blocks.push(SsaBlock {
            id: BlockId(exit.0 + 1),
            params: vec![],
            instrs: vec![],
            term: SsaTerm::Return(vec![ValId(READS + 1)]),
        });
        let function = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; READS as usize + 2],
            blocks,
        };
        let program = LowProgram {
            atom_table: vec!["fixture".into()],
            functions: vec![lower_function(&function).expect("valid match function")],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        USE_ANALYSES.with(|count| count.set(0));
        let selected = select_function(&program, 0, Target::LinuxX86_64, &[], &[false], false)
            .expect("select and validate match function");
        USE_ANALYSES.with(|count| assert_eq!(count.get(), 1));
        let compares = |key| {
            selected.ops.iter().filter(|op| matches!(op, MachOp::CmpRI { imm, .. } if *imm == key)).count()
        };
        assert_eq!(compares(KEY), READS as usize - 1);
        assert_eq!(compares((KEY << SMALL_SHIFT) | TAG_SMALL as i32), 1);
    }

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

    #[test]
    fn inlines_non_pow2_byte_multiple_heap_integer_reads() {
        for &(bits, flags) in &[
            (24i64, 0u32),
            (24, BS_FLAG_LITTLE),
            (24, BS_FLAG_SIGNED),
            (40, 0),
            (48, BS_FLAG_LITTLE | BS_FLAG_SIGNED),
            (56, 0),
            (56, BS_FLAG_LITTLE),
            (56, BS_FLAG_SIGNED),
        ] {
            let ctx = ValId(0);
            let width = ValId(1);
            let dst = ValId(2);
            let function = SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 0,
                arity: 1,
                conv: CallConv::Boxed,
                param_types: vec![ValType::Term],
                ret_types: vec![ValType::Term],
                val_types: vec![ValType::Term; 3],
                blocks: vec![SsaBlock {
                    id: BlockId(0),
                    params: vec![ctx],
                    instrs: vec![
                        SsaInstr::ConstSmall { dst: width, val: bits },
                        SsaInstr::Prim {
                            dsts: vec![dst],
                            op: PrimOp::BsGet { kind: BsKind::Integer, unit: 1, flags },
                            args: vec![ctx, width],
                            fail: None,
                        },
                    ],
                    term: SsaTerm::Return(vec![dst]),
                }],
            };
            let program = LowProgram {
                atom_table: vec!["fixture".into()],
                functions: vec![lower_function(&function).expect("lower multi-byte bs_get")],
                exports: vec![],
                literals: vec![],
                on_load: vec![],
                records: vec![],
            };
            let wide_size = if bits < 32 { 4 } else { 8 };
            for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
                let selected = select_function(&program, 0, target, &[], &[false], false)
                    .expect("select multi-byte bs_get");
                let has_wide = selected
                    .ops
                    .iter()
                    .any(|op| matches!(op, MachOp::LoadIdx { size, .. } if *size == wide_size));
                assert!(has_wide, "expected wide {wide_size}B load for {bits}-bit read on {target:?}");
                let has_bounded_byte = selected
                    .ops
                    .iter()
                    .any(|op| matches!(op, MachOp::LoadIdx { size, .. } if *size == 1 || *size == 2));
                assert!(
                    has_bounded_byte,
                    "expected bounded tail sub-loads for {bits}-bit read on {target:?}"
                );
                if flags & BS_FLAG_SIGNED != 0 {
                    let shift = (64 - bits) as u8;
                    let has_sar = selected
                        .ops
                        .iter()
                        .any(|op| matches!(op, MachOp::Shift { op: ShiftOp::Sar, amt, .. } if *amt == shift));
                    assert!(has_sar, "expected sign-extension Sar {shift} for signed {bits}-bit read");
                }
            }
        }
    }
}
