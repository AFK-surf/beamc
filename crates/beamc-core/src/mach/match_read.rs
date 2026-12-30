//! Fixed-width integer and UTF-8 reads shared by stack and heap match contexts.

use super::*;
use crate::abi::{SMALL_SHIFT, TAG_SMALL};
use crate::ssa::{BsKind, BS_FLAG_LITTLE, BS_FLAG_NATIVE, BS_FLAG_SIGNED};

#[derive(Clone, Copy)]
pub(super) struct SmallRange {
    pub(super) min: i64,
    pub(super) max: i64,
}

fn integer_get(consts: &[Option<u64>], ins: &SsaInstr, value: ValId) -> Option<(ValId, u64, u32)> {
    match ins {
        SsaInstr::Prim { dsts, op: op @ PrimOp::BsGet { kind: BsKind::Integer, flags, .. }, args, .. }
            if dsts.len() == 1 && dsts[0] == value && args.len() == 2 =>
        {
            Some((args[0], bs_const_bits(consts, op, args), *flags))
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
pub(super) fn small_before(s: &Sel, value: ValId) -> Option<SmallRange> {
    small_before_in(
        &s.f.blocks, &s.plan.consts, &s.plan.last_pred, &s.plan.npred, s.cur_b, s.cur_k, value,
    )
}

fn small_before_in(
    blocks: &[SsaBlock],
    consts: &[Option<u64>],
    predecessor: &[usize],
    predecessor_count: &[u32],
    mut block: usize,
    mut end: usize,
    mut value: ValId,
) -> Option<SmallRange> {
    let mut checked = 0;
    let mut result = None;
    while checked < 4 {
        let get = preceding_block_integer_get(consts, blocks, block, end, value);
        if let Some((_, bits, flags)) = get {
            result = integer_range(bits, flags);
            break;
        }
        let Some((pred, arg)) = super::branch_fusion::single_incoming(blocks, predecessor, predecessor_count, block, value) else {
            break;
        };
        value = arg;
        block = pred;
        end = block_instr_count(blocks, block);
        checked += 1;
    }
    result
}

fn block_instr_count(blocks: &[SsaBlock], block: usize) -> usize {
    blocks[block].instrs.len()
}

fn preceding_block_integer_get(
    consts: &[Option<u64>],
    blocks: &[SsaBlock],
    block: usize,
    mut end: usize,
    value: ValId,
) -> Option<(ValId, u64, u32)> {
    let instrs = &blocks[block].instrs;
    let mut result = None;
    while end > 0 {
        end -= 1;
        result = integer_get(consts, &instrs[end], value);
        if result.is_some() {
            break;
        }
    }
    result
}

/// Check both halves of the raw producer/consumer contract from the exact
/// SSA. No safepoint can observe the temporary untagged value and no edge
/// or other instruction can consume it as a Term.
pub(super) fn raw_switch(s: &mut Sel, value: ValId) -> Option<SmallRange> {
    let Some((bits, flags)) = raw_switch_candidate(s, value) else {
        return None;
    };
    if !has_one_use(s, value) {
        return None;
    }
    integer_range(bits, flags)
}

fn raw_switch_candidate(s: &Sel, value: ValId) -> Option<(u64, u32)> {
    let bb = &s.f.blocks[s.cur_b];
    let SsaTerm::Switch { val, kind: SwitchKind::Exact, cases, default_args, .. } = &bb.term else {
        return None;
    };
    if *val != value {
        return None;
    }
    if vtype(s, value) != ValType::Term {
        return None;
    }
    if default_args.contains(&value) {
        return None;
    }
    if case_uses_value(cases, value) {
        return None;
    }
    let end = trim_trailing_lines(&bb.instrs);
    if end == 0 {
        return None;
    }
    let Some((context, bits, flags)) = integer_get(&s.plan.consts, &bb.instrs[end - 1], value) else {
        return None;
    };
    if s.webs.of(context) != BS_WEB_NONE || !matches!(bits, 8 | 16 | 32) {
        return None;
    }
    Some((bits, flags))
}

fn trim_trailing_lines(instrs: &[SsaInstr]) -> usize {
    let mut end = instrs.len();
    while end > 0 && matches!(&instrs[end - 1], SsaInstr::Line { .. }) {
        end -= 1;
    }
    end
}

fn case_uses_value(cases: &[SwitchCase], value: ValId) -> bool {
    let mut i = 0;
    while i < cases.len() {
        if cases[i].args.contains(&value) {
            break;
        }
        i += 1;
    }
    i < cases.len()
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
    let mut block_index = 0;
    while block_index < f.blocks.len() {
        let body = &f.blocks[block_index];
        block_index += 1;
        term_uses(&body.term, &mut uses);
        let mut instr_index = 0;
        while instr_index < body.instrs.len() {
            let ins = &body.instrs[instr_index];
            instr_index += 1;
            instr_uses(ins, &mut uses);
        }
        let mut use_index = 0;
        while use_index < uses.len() {
            let value = uses[use_index];
            use_index += 1;
            let count = &mut counts[value.0 as usize];
            *count = (*count + 1).min(2);
        }
        uses.resize(0, ValId(0));
    }
    counts
}

#[path = "match_facts.rs"]
pub(super) mod facts;

pub(super) fn heap_fact(s: &Sel, context: ValId, minimum: Option<u64>) -> bool {
    facts::verify(s, context, minimum)
}

pub(super) fn remember_heap_context(s: &mut Sel, context: ValId, ensured: bool) -> bool {
    if s.heap_context == Some(context) {
        return true;
    }
    let known = known_heap_context(s, context, ensured);
    if known {
        s.heap_context = Some(context);
    }
    known
}

fn known_heap_context(s: &Sel, context: ValId, ensured: bool) -> bool {
    if ensured {
        return true;
    }
    heap_fact(s, context, None)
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
            self.load_power_of_two(s, dst, base, index, total_bytes);
        } else if let Some(rem_reg) = remaining {
            // Fast path when a wider power-of-two load stays within the binary bounds
            // (e.g., 8-byte load for 40/48/56-bit reads, 4-byte load for 24-bit reads).
            // Only the final < wide_bytes tail of the buffer takes the cold bounded path.
            let wide_bytes = if total_bytes < 4 { 4u8 } else { 8u8 };
            let wide_bits = wide_bytes as i32 * 8;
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

    fn load_power_of_two(self, s: &mut Sel, dst: u8, base: u8, index: u8, size: u8) {
        let ops = if s.in_cold { &mut s.cold } else { &mut s.ops };
        ops.push(MachOp::LoadIdx { dst, base, index, size });
        emit_read_byte_swap(ops, dst, size, self.little);
    }

    fn load_bounded_multi(self, s: &mut Sel, dst: u8, base: u8, index: u8, total_bytes: u8) {
        let ops = if s.in_cold { &mut s.cold } else { &mut s.ops };
        emit_bounded_integer_load(ops, dst, base, index, total_bytes, self.little);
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

fn check_stack_read_bounds(s: &mut Sel, ctx: ValId, ms: i32, pos: u8, bits: i32, exhausted: u32) {
    let (value, sp) = (s.ri.s0, s.ri.sp);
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
    check_stack_read_bounds(s, ctx, ms, pos, bits, exhausted);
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
    let check_value = read.needs_value_check();
    advance_unchecked_read(s, check_value, ctx, pos, bits);
    emit(
        s,
        MachOp::Load {
            dst: tmp,
            base: sp,
            off: ms + MS_BASE,
        },
    );
    read.load(s, value, tmp, value);
    finish_checked_read(s, read, check_value, ctx, slow);

    tag_read(s, value, raw);
    put(s, dst, value)
}

pub(super) fn tag_read(s: &mut Sel, value: u8, raw: bool) {
    if !raw {
        tag_small(s, value);
    }
}

pub(super) fn bounded_chunk_size(remaining: u8) -> u8 {
    if remaining >= 4 {
        4
    } else if remaining >= 2 {
        2
    } else {
        1
    }
}

fn emit_bounded_integer_load(
    ops: &mut Vec<MachOp>,
    dst: u8,
    base: u8,
    index: u8,
    total_bytes: u8,
    little: bool,
) {
    // Compose bounded 4/2/1-byte loads without reading past the slice end.
    // The caller supplies distinct registers. Only dst is live afterward.
    ops.push(MachOp::AluRR { op: AluOp::Add, dst: base, src: index });
    if total_bytes == 0 {
        return;
    }

    let first = bounded_chunk_size(total_bytes);
    ops.push(MachOp::MovRI { dst: index, imm: 0 });
    ops.push(MachOp::LoadIdx { dst, base, index, size: first });
    emit_read_byte_swap(ops, dst, first, little);

    let mut remaining = total_bytes - first;
    let mut offset = u64::from(first);
    let mut shift = first * 8;
    while remaining > 0 {
        let size = bounded_chunk_size(remaining);
        ops.push(MachOp::MovRI { dst: index, imm: offset });
        ops.push(MachOp::LoadIdx { dst: index, base, index, size });
        emit_read_byte_swap(ops, index, size, little);
        let (shift_dst, amount) = if little { (index, shift) } else { (dst, size * 8) };
        ops.push(MachOp::Shift { op: ShiftOp::Shl, dst: shift_dst, amt: amount });
        ops.push(MachOp::AluRR { op: AluOp::Or, dst, src: index });
        offset += u64::from(size);
        shift += size * 8;
        remaining -= size;
    }
}

fn emit_read_byte_swap(ops: &mut Vec<MachOp>, dst: u8, size: u8, little: bool) {
    if !little && size > 1 {
        ops.push(MachOp::Bswap { dst, wide: size == 8 });
        if size == 2 {
            ops.push(MachOp::Shift { op: ShiftOp::Shr, dst, amt: 16 });
        }
    }
}

fn advance_unchecked_read(s: &mut Sel, check_value: bool, ctx: ValId, pos: u8, bits: i32) {
    if !check_value {
        advance_stack(s, ctx, pos, bits);
    }
}

fn finish_checked_read(s: &mut Sel, read: Read, check_value: bool, ctx: ValId, slow: u32) {
    if check_value {
        let (value, tmp) = (s.ri.s0, s.ri.s1);
        read.check_value(s, value, tmp, slow);
        let pos = bs_off_reg(s, ctx, tmp);
        advance_stack(s, ctx, pos, read.bits as i32);
    }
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
    // An offset already in its assigned register needs no write-back.
    bs_off_set(s, ctx, pos);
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
