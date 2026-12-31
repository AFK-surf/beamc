//! Fuse pure comprehensions that read and append exactly one byte per iteration.
//!
//! Only a guarded, short heap binary and an empty accumulator enter the fused
//! path. Validate the loop for all 256 byte inputs, then emit a bounded scalar
//! expansion. The original function keeps its safepoints and exception paths.

use super::hot_path::{boxed_word_offset, call_scratch, check_heap};
use super::inline_bif::{emit_short_heap_bin_header, emit_short_heap_bin_payload};
use super::*;
use crate::abi_names::term_layout::HEAP_BIN_DATA;
use crate::ssa::{BsKind, IntBitOp};

const MAX_BYTES: u8 = 8;
const MAX_RUNS: usize = 5;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Unknown,
    Small(i64),
    Int(i64),
    True,
    False,
    Context,
    Accumulator,
    Appended(u8),
}

#[derive(Clone, Copy)]
struct Loop {
    header: BlockId,
    first: BlockId,
    exit: BlockId,
    context: ValId,
    accumulator: ValId,
    entry_cost: u32,
    loop_cost: u32,
}

#[derive(Clone, Copy)]
struct Run {
    last: u8,
    delta: u8,
}

fn find_loop(f: &SsaFunction) -> Option<Loop> {
    if f.blocks.len() < 4
        || f.param_types.len() != 2 || f.ret_types.len() != 1
        || f.param_types[0] != ValType::Term || f.param_types[1] != ValType::Term
        || f.ret_types[0] != ValType::Term
    {
        return None;
    }
    let entry = &f.blocks[0];
    let SsaTerm::Jump { target, args } = &entry.term else { return None };
    if target.0 == 0 || *args != entry.params {
        return None;
    }
    let entry_cost = entry_cost(entry)?;
    let shape = loop_header(f.blocks.get(target.0 as usize)?, *target, entry_cost)?;
    let exit = f.blocks.get(shape.exit.0 as usize)?;
    if loop_exit(exit, shape.accumulator) { Some(shape) } else { None }
}

fn loop_header(h: &SsaBlock, header: BlockId, entry_cost: u32) -> Option<Loop> {
    if h.params.len() != 2 || h.instrs.len() != 3 {
        return None;
    }
    let input = h.params[0];
    let accumulator = h.params[1];
    let SsaInstr::RedsCheck { cost: loop_cost } = h.instrs[0] else { return None };
    let SsaInstr::Prim { dsts: context, op: PrimOp::BsStartMatch, args: source, fail: Some(_) }
        = &h.instrs[1]
    else { return None };
    let SsaInstr::Prim { dsts: test, op: PrimOp::BsEnsureAtLeast { bits: 8, unit: 1 },
                         args: tested, fail: None } = &h.instrs[2]
    else { return None };
    if context.len() != 1 {
        return None;
    }
    let context = context[0];
    let SsaTerm::Branch { cond, then_bb, then_args, else_bb, else_args } = &h.term
    else { return None };
    if !single_value(source, input) || !single_value(tested, context) || !single_value(test, *cond)
        || !then_args.is_empty() || !else_args.is_empty() || loop_cost == 0
    {
        return None;
    }
    Some(Loop {
        header,
        first: *then_bb,
        exit: *else_bb,
        context,
        accumulator,
        entry_cost,
        loop_cost,
    })
}

fn loop_exit(exit: &SsaBlock, accumulator: ValId) -> bool {
    let SsaTerm::Return(result) = &exit.term else { return false };
    exit.params.is_empty() && exit.instrs.is_empty() && single_value(result, accumulator)
}

fn single_value(values: &[ValId], value: ValId) -> bool {
    values.len() == 1 && values[0] == value
}

fn entry_cost(entry: &SsaBlock) -> Option<u32> {
    let mut cost = None;
    let mut i = 0;
    while i < entry.instrs.len() {
        match &entry.instrs[i] {
            SsaInstr::RedsCheck { cost: reds } if cost.is_none() => cost = Some(*reds),
            SsaInstr::ConstSmall { .. } | SsaInstr::ConstAtom { .. } | SsaInstr::Line { .. } => {}
            _ => return None,
        }
        i += 1;
    }
    cost
}

struct Evaluation {
    values: Vec<Value>,
    input: u8,
    context: ValId,
    read: bool,
    wrote: bool,
}

impl Evaluation {
    fn get(&self, id: ValId) -> Value {
        self.values[id.0 as usize]
    }

    fn set(&mut self, id: ValId, v: Value) {
        self.values[id.0 as usize] = v;
    }

    fn int(&self, id: ValId) -> Option<i64> {
        match self.get(id) {
            Value::Small(n) | Value::Int(n) => Some(n),
            _ => None,
        }
    }

    fn compare(&self, op: CmpOp, lhs: ValId, rhs: ValId) -> Option<Value> {
        let a = self.int(lhs)?;
        let b = self.int(rhs)?;
        let value = match op {
            CmpOp::Eq | CmpOp::EqExact => if a == b { Value::True } else { Value::False },
            CmpOp::Ne | CmpOp::NeExact => if a != b { Value::True } else { Value::False },
            CmpOp::Lt => if a < b { Value::True } else { Value::False },
            CmpOp::Ge => if a >= b { Value::True } else { Value::False },
        };
        Some(value)
    }

    fn primitive(&mut self, op: &PrimOp, args: &[ValId]) -> Option<Value> {
        if args.len() == 2 {
            return self.primitive_two(op, args[0], args[1]);
        }
        let PrimOp::BsCreateBin { unit: 8, segments } = op else { return None };
        if args.len() != 4 || !is_byte_append(segments)
            || self.get(args[0]) != Value::Accumulator || self.get(args[3]) != Value::Small(8)
            || !self.read || self.wrote
        {
            return None;
        }
        let Value::Small(value) = self.get(args[2]) else { return None };
        self.wrote = true;
        Some(Value::Appended(value as u8))
    }

    fn primitive_two(&mut self, op: &PrimOp, lhs: ValId, rhs: ValId) -> Option<Value> {
        match op {
            PrimOp::BsGet { kind: BsKind::Integer, unit: 1, flags: 0 }
                if lhs == self.context && !self.read && self.get(rhs) == Value::Small(8) =>
            {
                self.read = true;
                Some(Value::Small(self.input as i64))
            }
            PrimOp::Cmp(cmp) => self.compare(*cmp, lhs, rhs),
            PrimOp::IntBitOp(IntBitOp::Band) => Some(Value::Int(self.int(lhs)? & self.int(rhs)?)),
            PrimOp::IntBitOp(IntBitOp::Bor) => Some(Value::Int(self.int(lhs)? | self.int(rhs)?)),
            PrimOp::IntBitOp(IntBitOp::Bxor) => Some(Value::Int(self.int(lhs)? ^ self.int(rhs)?)),
            _ => None,
        }
    }

    fn instruction(&mut self, ins: &SsaInstr) -> Option<()> {
        if self.wrote && !matches!(ins, SsaInstr::Line { .. }) {
            return None;
        }
        let (dst, value) = match ins {
            SsaInstr::ConstSmall { dst, val } => {
                encode_small(*val)?;
                (*dst, Value::Small(*val))
            }
            SsaInstr::ConstAtom { .. } | SsaInstr::Line { .. } | SsaInstr::HeapCheck { .. } => {
                return Some(());
            }
            SsaInstr::UnboxI64 { dst, src, .. } => {
                let Value::Small(n) = self.get(*src) else { return None };
                (*dst, Value::Int(n))
            }
            SsaInstr::BoxI64 { dst, src } => {
                let n = self.int(*src)?;
                encode_small(n)?;
                (*dst, Value::Small(n))
            }
            SsaInstr::Add { dst, lhs, rhs, overflow: None } => {
                (*dst, Value::Int(self.int(*lhs)?.checked_add(self.int(*rhs)?)?))
            }
            SsaInstr::Sub { dst, lhs, rhs, overflow: None } => {
                (*dst, Value::Int(self.int(*lhs)?.checked_sub(self.int(*rhs)?)?))
            }
            SsaInstr::CmpLt { dst, lhs, rhs } => (*dst, self.compare(CmpOp::Lt, *lhs, *rhs)?),
            SsaInstr::CmpEq { dst, lhs, rhs } => (*dst, self.compare(CmpOp::Eq, *lhs, *rhs)?),
            SsaInstr::Prim { dsts, op, args, fail: None } => {
                if dsts.len() != 1 {
                    return None;
                }
                (dsts[0], self.primitive(op, args)?)
            }
            _ => return None,
        };
        self.set(dst, value);
        Some(())
    }

    fn bind(&mut self, block: &SsaBlock, args: &[ValId]) -> Option<()> {
        if block.params.len() != args.len() {
            return None;
        }
        let mut incoming = Vec::with_capacity(args.len());
        let mut i = 0;
        while i < args.len() {
            incoming.push(self.get(args[i]));
            i += 1;
        }
        i = 0;
        while i < args.len() {
            self.set(block.params[i], incoming[i]);
            i += 1;
        }
        Some(())
    }
}

fn is_byte_append(segments: &[crate::ssa::BsSegment]) -> bool {
    if segments.len() != 2 {
        return false;
    }
    let seed = &segments[0];
    let byte = &segments[1];
    seed.kind == BsKind::PrivateAppend && byte.kind == BsKind::Integer
        && seed.unit == 1 && byte.unit == 1
        && seed.flags == 0 && byte.flags == 0
        && seed.bytes.is_empty() && byte.bytes.is_empty()
}

fn run_instructions(eval: &mut Evaluation, instrs: &[SsaInstr]) -> Option<()> {
    let mut i = 0;
    while i < instrs.len() {
        eval.instruction(&instrs[i])?;
        i += 1;
    }
    Some(())
}

fn step(eval: &mut Evaluation, f: &SsaFunction, block: BlockId) -> Option<(BlockId, Option<u8>)> {
    let block = f.blocks.get(block.0 as usize)?;
    run_instructions(eval, &block.instrs)?;
    let (target, args) = next_edge(eval, &block.term)?;
    if eval.wrote {
        if args.len() != 2 {
            return None;
        }
        let Value::Appended(byte) = eval.get(args[1]) else { return None };
        if eval.get(args[0]) != Value::Context {
            return None;
        }
        return Some((target, Some(byte)));
    }
    eval.bind(f.blocks.get(target.0 as usize)?, &args)?;
    Some((target, None))
}

fn next_edge(eval: &Evaluation, term: &SsaTerm) -> Option<(BlockId, Vec<ValId>)> {
    match term {
        SsaTerm::Jump { target, args } => Some((*target, args.clone())),
        SsaTerm::Branch { cond, then_bb, then_args, else_bb, else_args } if !eval.wrote => {
            if eval.get(*cond) == Value::True {
                return Some((*then_bb, then_args.clone()));
            }
            if eval.get(*cond) == Value::False {
                return Some((*else_bb, else_args.clone()));
            }
            None
        }
        _ => None,
    }
}

fn mapped_byte(f: &SsaFunction, shape: Loop, input: u8) -> Option<u8> {
    let mut values = Vec::new();
    values.resize(f.val_types.len(), Value::Unknown);
    let mut eval = Evaluation {
        values,
        input,
        context: shape.context,
        read: false,
        wrote: false,
    };
    initialize_values(&mut eval, &f.blocks[0].instrs)?;
    eval.set(shape.context, Value::Context);
    eval.set(shape.accumulator, Value::Accumulator);
    evaluate_body(&mut eval, f, shape)
}

fn initialize_values(eval: &mut Evaluation, instrs: &[SsaInstr]) -> Option<()> {
    let mut i = 0;
    let mut valid = true;
    while valid && i < instrs.len() {
        if let SsaInstr::ConstSmall { dst, val } = &instrs[i] {
            valid = encode_small(*val).is_some();
            eval.set(*dst, Value::Small(*val));
        }
        i += 1;
    }
    if valid { Some(()) } else { None }
}

fn evaluate_body(eval: &mut Evaluation, f: &SsaFunction, shape: Loop) -> Option<u8> {
    let mut block = shape.first;
    let mut result = None;
    let mut steps = 0;
    while steps < f.blocks.len() && block != shape.header && block.0 != 0 {
        match step(eval, f, block) {
            Some((next, written)) => {
                block = next;
                result = written;
                steps = if written.is_some() { f.blocks.len() } else { steps + 1 };
            }
            None => steps = f.blocks.len(),
        }
    }
    if block == shape.header { result } else { None }
}

fn runs(f: &SsaFunction, shape: Loop) -> Option<Vec<Run>> {
    let mut result: Vec<Run> = Vec::new();
    let mut i = 0u16;
    while i < 256 {
        let input = i as u8;
        let delta = mapped_byte(f, shape, input)?.wrapping_sub(input);
        let len = result.len();
        if len > 0 && result[len - 1].delta == delta {
            result[len - 1].last = input;
        } else {
            result.push(Run { last: input, delta });
        }
        if result.len() > MAX_RUNS {
            return None;
        }
        i += 1;
    }
    Some(result)
}

struct Registers {
    source: u8,
    bits: u8,
    packed: u8,
    byte: u8,
}

fn scratch(s: &Sel, input: u8, seed: u8) -> Result<Registers, CompileError> {
    let source = call_scratch(s, &[], &[input, seed])?;
    let bits = call_scratch(s, &[], &[input, seed, source])?;
    let packed = call_scratch(s, &[], &[input, seed, source, bits])?;
    let byte = call_scratch(s, &[], &[input, seed, source, bits, packed])?;
    Ok(Registers { source, bits, packed, byte })
}

fn heap_binary(s: &mut Sel, value: u8, tmp: u8, fallback: u32) {
    tag_check(s, value, tmp, crate::abi::TAG_PRIMARY_MASK as i32, TAG_PRIMARY_BOXED as i32, fallback);
    emit(s, MachOp::Load { dst: tmp, base: value, off: boxed_word_offset(0) });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: tmp, imm: HDR_SUBTAG_MASK as i32 });
    emit(s, MachOp::CmpRI { a: tmp, imm: HDR_HEAP_BIN as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: fallback });
}

fn emit_map(out: &mut MachEmission, byte: u8, mapping: &[Run]) {
    let done = take_label(&mut out.next_label);
    let mut i = 0;
    while i + 1 < mapping.len() {
        let next = take_label(&mut out.next_label);
        emit_mach_op(out, MachOp::CmpRI { a: byte, imm: i32::from(mapping[i].last) });
        emit_mach_op(out, MachOp::Jcc { cond: Cond::Ugt, label: next });
        emit_delta(out, byte, mapping[i].delta);
        emit_mach_op(out, MachOp::Jmp { label: done });
        emit_mach_op(out, MachOp::Label(next));
        i += 1;
    }
    emit_delta(out, byte, mapping[i].delta);
    emit_mach_op(out, MachOp::Label(done));
}

fn emit_delta(out: &mut MachEmission, byte: u8, delta: u8) {
    if delta != 0 {
        emit_mach_op(out, MachOp::AluRI { op: AluOp::Add, dst: byte, imm: i32::from(delta) });
        emit_mach_op(out, MachOp::AluRI { op: AluOp::And, dst: byte, imm: 255 });
    }
}

fn charge(s: &mut Sel, cost: u32) {
    emit(s, MachOp::AluRI { op: AluOp::Sub, dst: s.ri.reds, imm: cost as i32 });
}

fn ret(s: &mut Sel, result: u8) {
    emit(s, MachOp::MovRR { dst: s.ri.rets[0], src: result });
    emit(s, MachOp::Ret);
}

pub(super) fn select(s: &mut Sel) {
    let Some(shape) = find_loop(s.f) else { return };
    let input = s.ri.args[0];
    let seed = s.ri.args[1];
    let Ok(regs) = scratch(s, input, seed) else { return };
    let Registers { source, bits, packed, byte } = regs;
    let Some(mapping) = runs(s.f, shape) else { return };
    let budget = u64::from(shape.entry_cost) + (u64::from(MAX_BYTES) + 1) * u64::from(shape.loop_cost);
    if budget > 4095 {
        return;
    }

    let tmp = s.ri.s0;
    let fallback = new_label(s);
    let empty = new_label(s);
    let done = new_label(s);
    emit(s, MachOp::MovRR { dst: source, src: input });
    heap_binary(s, source, tmp, fallback);
    emit(s, MachOp::Load { dst: bits, base: source, off: boxed_word_offset(HEAP_BIN_DATA - 1) });
    emit(s, MachOp::CmpRI { a: bits, imm: i32::from(MAX_BYTES) * 8 });
    emit(s, MachOp::Jcc { cond: Cond::Ugt, label: fallback });
    emit(s, MachOp::MovRR { dst: tmp, src: bits });
    emit(s, MachOp::AluRI { op: AluOp::And, dst: tmp, imm: 7 });
    emit(s, MachOp::CmpRI { a: tmp, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: fallback });
    emit(s, MachOp::MovRR { dst: packed, src: seed });
    heap_binary(s, packed, tmp, fallback);
    emit(s, MachOp::Load { dst: tmp, base: packed, off: boxed_word_offset(HEAP_BIN_DATA - 1) });
    emit(s, MachOp::CmpRI { a: tmp, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Ne, label: fallback });

    // Budget every header check, including the terminal check. A low budget
    // takes the original path before touching HEAP or REDS. The expansion then
    // needs no safepoint while holding raw bytes.
    emit(s, MachOp::CmpRI { a: s.ri.reds, imm: budget as i32 });
    emit(s, MachOp::Jcc { cond: Cond::Le, label: fallback });
    emit(s, MachOp::CmpRI { a: bits, imm: 0 });
    emit(s, MachOp::Jcc { cond: Cond::Eq, label: empty });
    check_heap(s, tmp, byte, 3, fallback);

    emit(s, MachOp::Load { dst: source, base: source, off: boxed_word_offset(HEAP_BIN_DATA) });
    emit(s, MachOp::MovRI { dst: packed, imm: 0 });
    charge(s, shape.entry_cost);
    let regs = Registers { source, bits, packed, byte };
    let mut out = take_emission(s);
    emit_bytes(&mut out, &regs, &mapping, s.ri.reds, shape.loop_cost, done);
    restore_emission(s, out);
    charge(s, shape.loop_cost);

    emit(s, MachOp::Label(done));
    emit_short_heap_bin_header(s, tmp);
    emit(s, MachOp::Store { src: bits, base: s.ri.heap, off: 8 });
    emit_short_heap_bin_payload(s, tmp, packed);
    ret(s, tmp);

    emit(s, MachOp::Label(empty));
    charge(s, shape.entry_cost + shape.loop_cost);
    ret(s, packed);

    emit(s, MachOp::Label(fallback));
}

fn emit_bytes(out: &mut MachEmission, regs: &Registers, mapping: &[Run], reds: u8, cost: u32, done: u32) {
    let mut i = 0;
    while i < MAX_BYTES {
        emit_byte(out, regs, mapping, reds, cost, done, i);
        i += 1;
    }
}

fn emit_byte(out: &mut MachEmission, regs: &Registers, mapping: &[Run], reds: u8, cost: u32, done: u32, i: u8) {
    emit_mach_op(out, MachOp::AluRI { op: AluOp::Sub, dst: reds, imm: cost as i32 });
    if i != 0 {
        emit_mach_op(out, MachOp::CmpRI { a: regs.bits, imm: i32::from(i) * 8 });
        emit_mach_op(out, MachOp::Jcc { cond: Cond::Eq, label: done });
    }
    let byte = regs.byte;
    emit_mach_op(out, MachOp::MovRR { dst: byte, src: regs.source });
    emit_mach_op(out, MachOp::AluRI { op: AluOp::And, dst: byte, imm: 255 });
    emit_map(out, byte, mapping);
    if i != 0 {
        emit_mach_op(out, MachOp::Shift { op: ShiftOp::Shl, dst: byte, amt: i * 8 });
    }
    emit_mach_op(out, MachOp::AluRR { op: AluOp::Or, dst: regs.packed, src: byte });
    if i + 1 < MAX_BYTES {
        emit_mach_op(out, MachOp::Shift { op: ShiftOp::Shr, dst: regs.source, amt: 8 });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn v(id: u32) -> ValId {
        ValId(id)
    }

    fn block(id: u32, params: Vec<ValId>, instrs: Vec<SsaInstr>, term: SsaTerm) -> SsaBlock {
        SsaBlock { id: BlockId(id), params, instrs, term }
    }

    fn prim(dst: u32, op: PrimOp, args: Vec<ValId>, fail: Option<BlockId>) -> SsaInstr {
        SsaInstr::Prim { dsts: vec![v(dst)], op, args, fail }
    }

    fn byte_loop(delta: i64) -> SsaFunction {
        SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: crate::ssa::CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![
                ValType::Term, ValType::Term, ValType::Term, ValType::Term,
                ValType::Term, ValType::Term, ValType::Bool, ValType::Term,
                ValType::I64, ValType::I64, ValType::I64, ValType::Term, ValType::Term,
                ValType::Term,
            ],
            blocks: vec![
                block(0, vec![v(0), v(1)], vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::ConstSmall { dst: v(4), val: 8 },
                    SsaInstr::ConstSmall { dst: v(13), val: delta },
                ], SsaTerm::Jump { target: BlockId(1), args: vec![v(0), v(1)] }),
                block(1, vec![v(2), v(3)], vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    prim(5, PrimOp::BsStartMatch, vec![v(2)], Some(BlockId(4))),
                    prim(6, PrimOp::BsEnsureAtLeast { bits: 8, unit: 1 }, vec![v(5)], None),
                ], SsaTerm::Branch {
                    cond: v(6), then_bb: BlockId(2), then_args: vec![],
                    else_bb: BlockId(3), else_args: vec![],
                }),
                block(2, vec![], vec![
                    prim(7, PrimOp::BsGet { kind: BsKind::Integer, unit: 1, flags: 0 },
                        vec![v(5), v(4)], None),
                    SsaInstr::UnboxI64 { dst: v(8), src: v(7), fail: BlockId(4) },
                    SsaInstr::UnboxI64 { dst: v(9), src: v(13), fail: BlockId(4) },
                    SsaInstr::Add { dst: v(10), lhs: v(8), rhs: v(9), overflow: None },
                    SsaInstr::HeapCheck { words: 2 },
                    SsaInstr::BoxI64 { dst: v(11), src: v(10) },
                    prim(12, PrimOp::BsCreateBin {
                        unit: 8,
                        segments: vec![
                            crate::ssa::BsSegment {
                                kind: BsKind::PrivateAppend, unit: 1, flags: 0, bytes: vec![],
                            },
                            crate::ssa::BsSegment {
                                kind: BsKind::Integer, unit: 1, flags: 0, bytes: vec![],
                            },
                        ],
                    }, vec![v(3), v(4), v(11), v(4)], None),
                ], SsaTerm::Jump { target: BlockId(1), args: vec![v(5), v(12)] }),
                block(3, vec![], vec![], SsaTerm::Return(vec![v(3)])),
                block(4, vec![], vec![], SsaTerm::Unreachable),
            ],
        }
    }

    #[test]
    fn short_binary_proves_every_input_byte_and_truncates_like_bs_create() {
        for delta in [-257, -1, 0, 256, 511] {
            let f = byte_loop(delta);
            let shape = find_loop(&f).unwrap();
            let map = runs(&f, shape).unwrap();
            assert_eq!(map.len(), 1);
            for input in [0, 1, 0x80, 0xff] {
                assert_eq!(mapped_byte(&f, shape, input), Some((i64::from(input) + delta) as u8));
            }
            assert_eq!(map[0].delta, delta as u8);
        }
    }

    #[test]
    fn short_binary_keeps_original_path_for_effects_and_nonempty_result_escapes() {
        let mut f = byte_loop(1);
        f.blocks[2].instrs.insert(1, SsaInstr::RedsCheck { cost: 1 });
        assert!(runs(&f, find_loop(&f).unwrap()).is_none());

        let mut f = byte_loop(1);
        f.blocks[2].term = SsaTerm::Return(vec![v(12)]);
        assert!(runs(&f, find_loop(&f).unwrap()).is_none());

        let mut f = byte_loop((1i64 << 59) - 1);
        assert!(runs(&f, find_loop(&f).unwrap()).is_none());
        f.blocks[3].term = SsaTerm::Return(vec![v(2)]);
        assert!(find_loop(&f).is_none());
    }
}
