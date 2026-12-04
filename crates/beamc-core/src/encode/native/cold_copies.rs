//! Share x86-64 cold frame copies and runtime call setup.
//! A copy-only call fits in the stack slack. A fused runtime call supplies
//! the original caller's return PC to the runtime thunk.

use alloc::string::String;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::NativeThunk;
use crate::mach::{AluOp, MachOp, RtSym, FPR_BASE, X86_REGS};
use crate::CompileError;

use super::super::{enc_err, patch_u32, x86_64::X86Emitter, PrimFixup, RelocKind, Relocation};

// This name is local to FuncCode. Resolving it here lets cached fragments
// carry their copy sequence through the existing relocation representation.
const PREFIX: &str = "$beamc.x86.cold_copy.v3.";
const CALL_BYTES: usize = 8;
const MIN_INLINE_BYTES: usize = 9;
const HEX: &[u8; 16] = b"0123456789abcdef";
const _: () = assert!(X86_REGS.stack_slack as usize >= CALL_BYTES);

#[derive(Clone, Copy)]
enum Tail {
    Return,
    Yield,
    GcAlloc(u32),
    Raise(u64),
    RaiseImm(u64, u32),
    RaiseReg(u64, u8),
    RaiseTuple(u64, u8),
    RaiseTuple2(u64, u8, u8),
    BifDirect(u32),
}

impl Tail {
    fn match_call(ops: &[MachOp]) -> (Self, Option<(usize, u32)>) {
        let arg0 = X86_REGS.args[0];
        let arg1 = X86_REGS.args[1];
        match ops {
            [MachOp::MovRR { dst, src }, MachOp::CallRt { sym: RtSym::Yield, safepoint }, ..]
                if *dst == arg0 && *src == X86_REGS.ctx =>
            {
                (Self::Yield, Some((2, *safepoint)))
            }
            [
                MachOp::MovRR { dst, src },
                MachOp::MovRI { dst: words, imm },
                MachOp::CallRt { sym: RtSym::GcAlloc, safepoint },
                ..
            ] if *dst == arg0 && *src == X86_REGS.ctx && *words == arg1 => {
                match u32::try_from(*imm) {
                    Ok(words) => (Self::GcAlloc(words), Some((3, *safepoint))),
                    Err(_) => (Self::Return, None),
                }
            }
            _ => (Self::Return, None),
        }
    }

    fn write_key(self, symbol: &mut String) {
        match self {
            Self::Return => symbol.push('r'),
            Self::Yield => symbol.push('y'),
            Self::GcAlloc(words) => {
                symbol.push('g');
                push_hex(symbol, u64::from(words), 8);
            }
            Self::Raise(class) => {
                symbol.push('e');
                push_hex(symbol, class, 16);
            }
            Self::RaiseImm(class, reason) => {
                symbol.push('I');
                push_hex(symbol, class, 16);
                push_hex(symbol, u64::from(reason), 4);
            }
            Self::RaiseReg(class, reg) => {
                symbol.push('R');
                push_hex(symbol, class, 16);
                push_hex(symbol, u64::from(reg), 2);
            }
            Self::RaiseTuple(class, arity) => {
                symbol.push('T');
                push_hex(symbol, class, 16);
                push_hex(symbol, u64::from(arity), 2);
            }
            Self::RaiseTuple2(class, r1, r2) => {
                symbol.push('2');
                push_hex(symbol, class, 16);
                push_hex(symbol, u64::from(r1), 2);
                push_hex(symbol, u64::from(r2), 2);
            }
            Self::BifDirect(key) => {
                symbol.push('d');
                push_hex(symbol, u64::from(key), 8);
            }
        }
    }

    fn read_key(key: &[u8]) -> Option<(Self, &[u8])> {
        let (&tag, rest) = key.split_first()?;
        match tag {
            b'r' => Some((Self::Return, rest)),
            b'y' => Some((Self::Yield, rest)),
            b'g' if rest.len() >= 8 =>
                Some((Self::GcAlloc(parse_hex(&rest[..8])? as u32), &rest[8..])),
            b'e' if rest.len() >= 16 => Some((Self::Raise(parse_hex(&rest[..16])?), &rest[16..])),
            b'I' if rest.len() >= 20 => {
                let class = parse_hex(&rest[..16])?;
                let reason = parse_hex(&rest[16..20])? as u32;
                Some((Self::RaiseImm(class, reason), &rest[20..]))
            }
            b'R' if rest.len() >= 18 => {
                let class = parse_hex(&rest[..16])?;
                let reg = parse_hex(&rest[16..18])? as u8;
                if reg >= FPR_BASE || reg == X86_REGS.args[2] {
                    return None;
                }
                Some((Self::RaiseReg(class, reg), &rest[18..]))
            }
            b'T' if rest.len() >= 18 => {
                let class = parse_hex(&rest[..16])?;
                let arity = parse_hex(&rest[16..18])? as u8;
                if !(1..=15).contains(&arity) {
                    return None;
                }
                Some((Self::RaiseTuple(class, arity), &rest[18..]))
            }
            b'2' if rest.len() >= 20 => {
                let class = parse_hex(&rest[..16])?;
                let r1 = parse_hex(&rest[16..18])? as u8;
                let r2 = parse_hex(&rest[18..20])? as u8;
                if r1 >= FPR_BASE
                    || r2 >= FPR_BASE
                    || r1 == X86_REGS.heap
                    || r2 == X86_REGS.heap
                    || r1 == X86_REGS.sp
                    || r2 == X86_REGS.sp
                {
                    return None;
                }
                Some((Self::RaiseTuple2(class, r1, r2), &rest[20..]))
            }
            b'd' if rest.len() >= 8 =>
                Some((Self::BifDirect(parse_hex(&rest[..8])? as u32), &rest[8..])),
            _ => None,
        }
    }

    fn emit(self, e: &mut X86Emitter, relocs: &mut Vec<Relocation>) -> Result<(), CompileError> {
        let (thunk, arg, needs_ctx) = match self {
            Self::Return => {
                e.ret();
                e.ud2();
                return Ok(());
            }
            Self::Yield => (NativeThunk::Yield, None, true),
            Self::GcAlloc(words) => (NativeThunk::GcAlloc, Some(u64::from(words)), true),
            Self::Raise(class) => (NativeThunk::Raise, Some(class), true),
            Self::RaiseImm(class, reason) => {
                e.mov_ri(X86_REGS.args[2], u64::from(reason));
                (NativeThunk::Raise, Some(class), true)
            }
            Self::RaiseReg(class, reg) => {
                // Move reason before clobbering args[0] (rdi) with ctx.
                e.mov_rr(X86_REGS.args[2], reg);
                (NativeThunk::Raise, Some(class), true)
            }
            Self::RaiseTuple(class, arity) => {
                e.op_mem(true, &[0xC7], 0, X86_REGS.heap, 0);
                e.buf.extend_from_slice(&(i32::from(arity) << 6).to_le_bytes());
                e.lea(X86_REGS.args[2], X86_REGS.heap, 2);
                e.alu_ri(AluOp::Add, X86_REGS.heap, i32::from(arity + 1) * 8);
                (NativeThunk::Raise, Some(class), true)
            }
            Self::RaiseTuple2(class, r1, r2) => {
                e.store(r1, X86_REGS.heap, 8);
                e.store(r2, X86_REGS.heap, 16);
                e.op_mem(true, &[0xC7], 0, X86_REGS.heap, 0);
                e.buf.extend_from_slice(&(2i32 << 6).to_le_bytes());
                e.lea(X86_REGS.args[2], X86_REGS.heap, 2);
                e.alu_ri(AluOp::Add, X86_REGS.heap, 24);
                (NativeThunk::Raise, Some(class), true)
            }
            Self::BifDirect(key) => (NativeThunk::CallBifDirect, Some(u64::from(key)), false),
        };
        if needs_ctx {
            e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
        }
        if let Some(arg) = arg {
            e.mov_ri(X86_REGS.args[1], arg);
        }
        let symbol = NativeThunk::func_symbol(thunk.func_id())
            .ok_or_else(|| enc_err("invalid frame-copy runtime tail"))?;
        relocs.push(Relocation {
            offset: e.jmp32() as u32,
            symbol: String::from(symbol),
            kind: RelocKind::X86PcRel32,
            addend: -4,
        });
        e.ud2();
        Ok(())
    }
}

pub(in crate::encode) struct Sites<'a> {
    frame: u32,
    in_cold: bool,
    cold_start: usize,
    min_nonentry_label: u32,
    label_pos: Vec<usize>,
    pub(in crate::encode) saved: usize,
    relocs: &'a mut Vec<Relocation>,
}

impl<'a> Sites<'a> {
    pub(in crate::encode) fn new(frame: u32, relocs: &'a mut Vec<Relocation>) -> Self {
        Self {
            frame,
            in_cold: false,
            cold_start: usize::MAX,
            min_nonentry_label: u32::MAX,
            label_pos: Vec::new(),
            saved: 0,
            relocs,
        }
    }

    pub(in crate::encode) fn emit(
        &mut self,
        e: &mut X86Emitter,
        sp_pcs: &mut [u32],
        ops: &[MachOp],
        i: usize,
    ) -> usize {
        if i == 0 {
            self.label_pos.clear();
            for (idx, op) in ops.iter().enumerate() {
                if let MachOp::Label(l) = *op {
                    let lu = l as usize;
                    if lu >= self.label_pos.len() {
                        self.label_pos.resize(lu + 1, usize::MAX);
                    }
                    self.label_pos[lu] = idx;
                }
            }
        }
        if !self.in_cold {
            if i == 0 {
                self.cold_start = crate::mach::find_cold_start(ops, X86_REGS.rets[0], true);
            }
            if matches!(ops[i], MachOp::GrowStack { .. }) || i >= self.cold_start {
                self.in_cold = true;
            } else if let MachOp::Label(label) = ops[i] {
                if label != 0 {
                    self.min_nonentry_label = self.min_nonentry_label.min(label);
                }
            }
        }
        if self.in_cold {
            let copied = self.emit_copies(e, sp_pcs, ops, i);
            if copied != 0 {
                return copied;
            }
        }
        let setup = self.emit_setup(e, sp_pcs, &ops[i..]);
        if setup != 0 {
            return setup;
        }
        super::x64_setup::emit_mem_pair(e, ops, i, &self.label_pos)
    }

    pub(in crate::encode) fn emit_cold_setup(
        &mut self, e: &mut X86Emitter, prim_fixups: &mut Vec<PrimFixup>,
        pcs: &mut [u32], ops: &[MachOp],
    ) -> usize {
        super::x64_setup::emit(e, self.relocs, prim_fixups, pcs, ops, self.in_cold)
    }

    fn emit_setup(&mut self, e: &mut X86Emitter, sp_pcs: &mut [u32], ops: &[MachOp]) -> usize {
        if let [
            MachOp::MovRI { dst, imm },
            MachOp::CallFunc { func, safepoint },
            ..,
        ] = ops
        {
            if *dst == X86_REGS.args[1] && *func == NativeThunk::CallBifDirect.func_id() {
                if let Ok(key) = u32::try_from(*imm) {
                    let mut symbol = String::with_capacity(PREFIX.len() + 18);
                    symbol.push_str(PREFIX);
                    symbol.push('s');
                    Tail::BifDirect(key).write_key(&mut symbol);
                    self.emit_site_call(e, symbol);
                    if let Some(pc) = sp_pcs.get_mut(*safepoint as usize) {
                        *pc = e.buf.len() as u32;
                    }
                    return 2;
                }
            }
        }
        // Cold 2-element raise-tuple: `[Store(r1, heap, 8), Store(r2, heap, 16), <RaiseTuple(2)>]`
        if let [
            MachOp::Store { src: sa, base: ba, off: oa },
            MachOp::Store { src: sb, base: bb, off: ob },
            MachOp::MovRI { dst: hreg, imm: 0x80 },
            MachOp::Store { src: sreg, base: sbase, off: 0 },
            MachOp::Lea { dst: tup, base: lbase, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: hdst, imm: 24 },
            rest @ ..,
        ] = ops
        {
            let pair = if *ba == X86_REGS.heap && *bb == X86_REGS.heap {
                if *oa == 8 && *ob == 16 {
                    Some((*sa, *sb))
                } else if *oa == 16 && *ob == 8 {
                    Some((*sb, *sa))
                } else {
                    None
                }
            } else {
                None
            };
            if let Some((r1, r2)) = pair {
                if r1 < FPR_BASE
                    && r2 < FPR_BASE
                    && r1 != X86_REGS.heap
                    && r2 != X86_REGS.heap
                    && r1 != X86_REGS.sp
                    && r2 != X86_REGS.sp
                    && (*hreg == X86_REGS.s0 || *hreg == X86_REGS.s1)
                    && hreg == sreg
                    && *sbase == X86_REGS.heap
                    && *lbase == X86_REGS.heap
                    && *hdst == X86_REGS.heap
                    && matches!(*tup, 0 | 1 | 2 | 6 | 7 | 8 | 9 | 10 | 11)
                {
                    let (after_move, extra) = if *tup == X86_REGS.args[2] {
                        (rest, 0)
                    } else if let [MachOp::MovRR { dst: rdst, src: rsrc }, tail @ ..] = rest {
                        if *rdst == X86_REGS.args[2] && rsrc == tup {
                            (tail, 1)
                        } else {
                            (&[][..], 0)
                        }
                    } else {
                        (&[][..], 0)
                    };
                    if let [
                        MachOp::MovRR { dst: cdst, src: csrc },
                        MachOp::MovRI { dst: kdst, imm: class },
                        MachOp::CallRt { sym: RtSym::Raise, safepoint },
                        MachOp::Jmp { label: propagate },
                        ..,
                    ] = after_move
                    {
                        if *cdst == X86_REGS.args[0]
                            && *csrc == X86_REGS.ctx
                            && *kdst == X86_REGS.args[1]
                            && (self.in_cold || self.min_nonentry_label < *propagate)
                        {
                            let mut symbol = String::with_capacity(PREFIX.len() + 22);
                            symbol.push_str(PREFIX);
                            symbol.push('s');
                            Tail::RaiseTuple2(*class, r1, r2).write_key(&mut symbol);
                            self.emit_site_call(e, symbol);
                            if let Some(pc) = sp_pcs.get_mut(*safepoint as usize) {
                                *pc = e.buf.len() as u32;
                            }
                            return 9 + extra;
                        }
                    }
                }
            }
        }
        if let [
            MachOp::MovRI { dst: hreg, imm: hdr },
            MachOp::Store { src: sreg, base: sbase, off: 0 },
            MachOp::Lea { dst: tup, base: lbase, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: hdst, imm: bytes },
            rest @ ..,
        ] = ops
        {
            if (*hreg == X86_REGS.s0 || *hreg == X86_REGS.s1)
                && hreg == sreg
                && *sbase == X86_REGS.heap
                && *lbase == X86_REGS.heap
                && *hdst == X86_REGS.heap
                && (*hdr & 0x3F) == 0
                && (1..=15).contains(&(*hdr >> 6))
                && *bytes == (((*hdr >> 6) + 1) * 8) as i32
                && matches!(*tup, 0 | 1 | 2 | 6 | 7 | 8 | 9 | 10 | 11)
            {
                let arity = (*hdr >> 6) as u8;
                let (after_move, extra) = if *tup == X86_REGS.args[2] {
                    (rest, 0)
                } else if let [MachOp::MovRR { dst: rdst, src: rsrc }, tail @ ..] = rest {
                    if *rdst == X86_REGS.args[2] && rsrc == tup {
                        (tail, 1)
                    } else {
                        (&[][..], 0)
                    }
                } else {
                    (&[][..], 0)
                };
                if let [
                    MachOp::MovRR { dst: cdst, src: csrc },
                    MachOp::MovRI { dst: kdst, imm: class },
                    MachOp::CallRt { sym: RtSym::Raise, safepoint },
                    MachOp::Jmp { label: propagate },
                    ..,
                ] = after_move
                {
                    if *cdst == X86_REGS.args[0]
                        && *csrc == X86_REGS.ctx
                        && *kdst == X86_REGS.args[1]
                        && (self.in_cold || self.min_nonentry_label < *propagate)
                    {
                        let mut symbol = String::with_capacity(PREFIX.len() + 20);
                        symbol.push_str(PREFIX);
                        symbol.push('s');
                        Tail::RaiseTuple(*class, arity).write_key(&mut symbol);
                        self.emit_site_call(e, symbol);
                        if let Some(pc) = sp_pcs.get_mut(*safepoint as usize) {
                            *pc = e.buf.len() as u32;
                        }
                        return 7 + extra;
                    }
                }
            }
        }
        // Cold constant-reason raise via caller-saved reg:
        // `[MovRI(r, reason), MovRR(args[2], r), MovRR(args[0], ctx), MovRI(args[1], class), CallRt(Raise), Jmp(p)]`
        if let [
            MachOp::MovRI { dst: r, imm: reason },
            MachOp::MovRR { dst: rdst, src: rsrc },
            MachOp::MovRR { dst: cdst, src: csrc },
            MachOp::MovRI { dst: kdst, imm: class },
            MachOp::CallRt { sym: RtSym::Raise, safepoint },
            MachOp::Jmp { label: propagate },
            ..,
        ] = ops
        {
            if r == rsrc
                && matches!(*r, 0 | 1 | 2 | 6 | 7 | 8 | 9 | 10 | 11)
                && *rdst == X86_REGS.args[2]
                && *reason <= 0xFFFF
                && *cdst == X86_REGS.args[0]
                && *csrc == X86_REGS.ctx
                && *kdst == X86_REGS.args[1]
                && (self.in_cold || self.min_nonentry_label < *propagate)
            {
                let mut symbol = String::with_capacity(PREFIX.len() + 22);
                symbol.push_str(PREFIX);
                symbol.push('s');
                Tail::RaiseImm(*class, *reason as u32).write_key(&mut symbol);
                self.emit_site_call(e, symbol);
                if let Some(pc) = sp_pcs.get_mut(*safepoint as usize) {
                    *pc = e.buf.len() as u32;
                }
                return 5;
            }
        }
        if let [
            MachOp::MovRR { dst: rdst, src: rsrc },
            MachOp::MovRR { dst: cdst, src: csrc },
            MachOp::MovRI { dst: kdst, imm: class },
            MachOp::CallRt { sym: RtSym::Raise, safepoint },
            MachOp::Jmp { label: propagate },
            ..,
        ] = ops
        {
            if *rdst == X86_REGS.args[2]
                && *rsrc < FPR_BASE
                && *rsrc != X86_REGS.args[2]
                && *cdst == X86_REGS.args[0]
                && *csrc == X86_REGS.ctx
                && *kdst == X86_REGS.args[1]
                && (self.in_cold || self.min_nonentry_label < *propagate)
            {
                let mut symbol = String::with_capacity(PREFIX.len() + 20);
                symbol.push_str(PREFIX);
                symbol.push('s');
                Tail::RaiseReg(*class, *rsrc).write_key(&mut symbol);
                self.emit_site_call(e, symbol);
                if let Some(pc) = sp_pcs.get_mut(*safepoint as usize) {
                    *pc = e.buf.len() as u32;
                }
                return 4;
            }
        }
        if !matches!(ops[0], MachOp::MovRR { dst, src }
            if dst == X86_REGS.args[0] && src == X86_REGS.ctx)
        {
            return 0;
        }
        let (tail, width, safepoint) = match Tail::match_call(ops) {
            (tail, Some((width, safepoint))) if self.in_cold => (tail, width, safepoint),
            _ => {
                let [
                    _,
                    MachOp::MovRI { dst: class_reg, imm: class },
                    rest @ ..,
                ] = ops else { return 0 };
                if *class_reg != X86_REGS.args[1] {
                    return 0;
                }
                let (reason, rest) = match rest {
                    [MachOp::MovRI { dst, imm }, rest @ ..] if *dst == X86_REGS.args[2] =>
                        (Some(*imm), rest),
                    _ => (None, rest),
                };
                let [
                    MachOp::CallRt { sym: RtSym::Raise, safepoint },
                    MachOp::Jmp { label: propagate },
                    ..
                ] = rest else { return 0 };
                // SSA blocks precede the propagation label in the selector's
                // label numbering. Keep an entry-block raise inline.
                if !self.in_cold && self.min_nonentry_label >= *propagate {
                    return 0;
                }
                if let Some(reason) = reason {
                    if reason <= 0xFFFF {
                        (Tail::RaiseImm(*class, reason as u32), 4, *safepoint)
                    } else {
                        e.mov_ri(X86_REGS.args[2], reason);
                        (Tail::Raise(*class), 4, *safepoint)
                    }
                } else {
                    (Tail::Raise(*class), 3, *safepoint)
                }
            }
        };
        let mut symbol = String::with_capacity(PREFIX.len() + 18);
        symbol.push_str(PREFIX);
        symbol.push('s');
        tail.write_key(&mut symbol);
        self.emit_site_call(e, symbol);
        if let Some(pc) = sp_pcs.get_mut(safepoint as usize) {
            *pc = e.buf.len() as u32;
        }
        width
    }

    fn emit_copies(
        &mut self,
        e: &mut X86Emitter,
        sp_pcs: &mut [u32],
        ops: &[MachOp],
        i: usize,
    ) -> usize {
        let Some((load, _, _)) = frame_copy(&ops[i], self.frame) else { return 0 };
        let mut end = i;
        let mut bytes = 0;
        while let Some((move_load, reg, offset)) =
            ops.get(end).and_then(|op| frame_copy(op, self.frame))
        {
            if move_load != load {
                break;
            }
            bytes += copy_size(reg, offset);
            end += 1;
        }
        // If the save leads immediately to the existing runtime call, the
        // shared body can set up its arguments and tail-jump to that thunk.
        // Only the single fused call pushes a continuation in that case.
        let (tail, call) = if load {
            (Tail::Return, None)
        } else {
            Tail::match_call(&ops[end..])
        };
        if call.is_none() && (end - i < 2 || bytes < MIN_INLINE_BYTES) {
            return 0;
        }
        let mut symbol = String::with_capacity(PREFIX.len() + 10 + 6 * (end - i));
        symbol.push_str(PREFIX);
        symbol.push(if load { 'l' } else { 's' });
        tail.write_key(&mut symbol);
        // Reverse the key so equal suffixes sort together at assembly.
        for op in ops[i..end].iter().rev() {
            if let Some((_, reg, offset)) = frame_copy(op, self.frame) {
                push_hex(&mut symbol, u64::from(reg), 2);
                push_hex(&mut symbol, u64::from(offset), 4);
            }
        }
        let start = e.buf.len();
        self.emit_site_call(e, symbol);
        if call.is_some() {
            // The caller retains the original rel32 call. A 64-bit
            // register move is 3 bytes and the u32 GC immediate in RSI
            // is 5 bytes; both setup instructions moved into the thunk.
            self.saved += bytes + if matches!(tail, Tail::GcAlloc(_)) { 8 } else { 3 };
        } else {
            self.saved += bytes - (e.buf.len() - start);
        }
        if let Some((width, safepoint)) = call {
            if let Some(pc) = sp_pcs.get_mut(safepoint as usize) {
                *pc = e.buf.len() as u32;
            }
            end += width;
        }
        end - i
    }

    fn emit_site_call(&mut self, e: &mut X86Emitter, symbol: String) {
        self.relocs.push(Relocation {
            offset: e.call32() as u32,
            symbol,
            kind: RelocKind::X86PcRel32,
            addend: -4,
        });
    }
}

fn frame_copy(op: &MachOp, frame: u32) -> Option<(bool, u8, u16)> {
    let (load, reg, base, offset) = match *op {
        MachOp::Load { dst, base, off } => (true, dst, base, off),
        MachOp::Store { src, base, off } => (false, src, base, off),
        _ => return None,
    };
    let offset = u16::try_from(offset).ok()?;
    if base != X86_REGS.sp || !valid_reg(reg) || u32::from(offset) + 8 > frame {
        return None;
    }
    Some((load, reg, offset))
}

fn valid_reg(reg: u8) -> bool {
    (reg < 16 && reg != X86_REGS.sp) || (FPR_BASE..FPR_BASE + 16).contains(&reg)
}

fn copy_size(reg: u8, offset: u16) -> usize {
    let instruction = if reg < FPR_BASE { 4 } else if reg < FPR_BASE + 8 { 5 } else { 6 };
    let displacement = if offset == 0 { 0 } else if offset < 128 { 1 } else { 4 };
    instruction + displacement
}

fn push_hex(symbol: &mut String, value: u64, digits: usize) {
    let mut place = digits;
    while place > 0 {
        place -= 1;
        symbol.push(HEX[((value >> (4 * place)) & 15) as usize] as char);
    }
}

fn parse_hex(bytes: &[u8]) -> Option<u64> {
    let mut n = 0u64;
    for &byte in bytes {
        let digit = match byte {
            b'0'..=b'9' => byte - b'0',
            b'a'..=b'f' => byte - b'a' + 10,
            _ => return None,
        };
        n = (n << 4) | u64::from(digit);
    }
    Some(n)
}

fn emit_copy_body(
    e: &mut X86Emitter,
    key: &[u8],
    load: bool,
    tail: Tail,
    entries: &mut Vec<usize>,
    relocs: &mut Vec<Relocation>,
) -> Result<(), CompileError> {
    let (chunks, remainder) = key.as_chunks::<6>();
    let fused_call = !load && !matches!(tail, Tail::Return);
    if (!fused_call && chunks.len() < 2) || !remainder.is_empty() {
        return Err(enc_err("invalid frame-copy thunk size"));
    }
    let sp = X86_REGS.sp;
    entries.clear();
    for copy in chunks.iter().rev() {
        let reg = parse_hex(&copy[..2])
            .and_then(|bits| u8::try_from(bits).ok())
            .filter(|&reg| valid_reg(reg))
            .ok_or_else(|| enc_err("invalid frame-copy thunk register"))?;
        let offset = parse_hex(&copy[2..]).and_then(|bits| u16::try_from(bits).ok())
            .ok_or_else(|| enc_err("invalid frame-copy thunk offset"))?;
        // CALL has pushed the continuation. Frame locations start above it,
        // and RET restores the original SP before the next operation.
        let offset = i32::from(offset) + CALL_BYTES as i32;
        entries.push(e.buf.len());
        match (load, reg >= FPR_BASE) {
            (true, false) => e.load(reg, sp, offset),
            (false, false) => e.store(reg, sp, offset),
            (true, true) => e.movsd_load(reg, sp, offset),
            (false, true) => e.movsd_store(reg, sp, offset),
        }
    }
    entries.push(e.buf.len());
    tail.emit(e, relocs)
}

pub(in crate::encode) fn resolve(
    e: &mut X86Emitter,
    relocs: &mut Vec<Relocation>,
) -> Result<(), CompileError> {
    let mut calls = Vec::new();
    let mut invalid = false;
    relocs.retain_mut(|reloc| {
        if !reloc.symbol.starts_with(PREFIX) {
            return true;
        }
        invalid |= reloc.kind != RelocKind::X86PcRel32 || reloc.addend != -4;
        calls.push((core::mem::take(&mut reloc.symbol), reloc.offset));
        false
    });
    if invalid {
        return Err(enc_err("invalid frame-copy thunk relocation"));
    }
    let body_end = e.buf.len();
    // Emit longer keys before their prefixes. A shorter copy sequence can
    // enter the already emitted template at the start of its exact suffix.
    // The namespace is identical at every site. Only the operand sequence
    // determines placement, since equal keys share the same entry address.
    calls.sort_unstable_by(|a, b| b.0[PREFIX.len()..].cmp(&a.0[PREFIX.len()..]));
    let mut prior = None;
    let mut body = "";
    let mut entries = Vec::new();
    let mut dest = 0;
    for (symbol, offset) in &calls {
        let pos = *offset as usize;
        if pos == 0 || pos.saturating_add(4) > body_end || e.buf[pos - 1] != 0xe8 {
            return Err(enc_err("invalid frame-copy thunk call site"));
        }
        if prior != Some(symbol) {
            let key = &symbol[PREFIX.len()..];
            let load = match key.as_bytes().first() {
                Some(b'l') => true,
                Some(b's') => false,
                _ => return Err(enc_err("invalid frame-copy direction")),
            };
            let (tail, moves) = Tail::read_key(&key.as_bytes()[1..])
                .ok_or_else(|| enc_err("invalid frame-copy tail"))?;
            let move_bytes = moves.len();
            if body.starts_with(key) && move_bytes.is_multiple_of(6)
                && (move_bytes >= 12 || (!load && !matches!(tail, Tail::Return)))
            {
                dest = entries[entries.len() - 1 - move_bytes / 6];
            } else {
                dest = e.buf.len();
                emit_copy_body(e, moves, load, tail, &mut entries, relocs)?;
                body = key;
            }
            prior = Some(symbol);
        }
        let delta = i32::try_from(dest as i64 - pos as i64 - 4)
            .map_err(|_| enc_err("frame-copy thunk is out of range"))?;
        patch_u32(&mut e.buf, pos, delta as u32);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const CTX_ARG: MachOp = MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx };

    fn call_target(text: &[u8], return_pc: u32) -> usize {
        let return_pc = return_pc as usize;
        assert_eq!(text[return_pc - 5], 0xe8);
        let delta = i32::from_le_bytes(text[return_pc - 4..return_pc].try_into().unwrap());
        (return_pc as isize + delta as isize) as usize
    }

    #[test]
    fn cold_setup_shares_tails_with_frame_copies() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 4];
        let mut sites = Sites::new(16, &mut relocs);
        let gc = MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 };
        let yield_site = [CTX_ARG, MachOp::CallRt { sym: RtSym::Yield, safepoint: 3 }];
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &yield_site, 0), 0);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &[MachOp::GrowStack { frame: 16 }], 0), 0);
        let copies = [
            MachOp::Store { src: 0, base: X86_REGS.sp, off: 8 },
            MachOp::Store { src: FPR_BASE, base: X86_REGS.sp, off: 0 },
            CTX_ARG,
            MachOp::MovRI { dst: X86_REGS.args[1], imm: 7 },
            gc,
        ];
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &copies, 0), 5);
        for (words, safepoint) in [(7, 1), (8, 2)] {
            let ops = [
                CTX_ARG,
                MachOp::MovRI { dst: X86_REGS.args[1], imm: words },
                MachOp::CallRt { sym: RtSym::GcAlloc, safepoint },
            ];
            assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 0), 3);
        }
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &yield_site, 0), 2);
        assert_eq!(pcs, [5, 10, 15, 20]);
        resolve(&mut emitter, &mut relocs).unwrap();
        let text = &emitter.buf;
        let targets = pcs.map(|pc| call_target(text, pc));
        let mut prefix = X86Emitter::new();
        prefix.store(0, X86_REGS.sp, 16);
        prefix.movsd_store(FPR_BASE, X86_REGS.sp, 8);
        assert_eq!(&text[targets[0]..targets[1]], prefix.buf);
        for (slot, words) in [(1, 7), (2, 8)] {
            let mut setup = X86Emitter::new();
            setup.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
            setup.mov_ri(X86_REGS.args[1], words);
            assert_eq!(&text[targets[slot]..targets[slot] + setup.buf.len()], setup.buf);
            let symbol = NativeThunk::func_symbol(NativeThunk::GcAlloc.func_id()).unwrap();
            assert!(relocs.iter().any(|r| r.symbol == symbol
                && r.offset as usize == targets[slot] + setup.buf.len() + 1));
        }
        let symbol = NativeThunk::func_symbol(NativeThunk::Yield.func_id()).unwrap();
        assert!(relocs.iter().any(|r| r.symbol == symbol
            && r.offset as usize == targets[3] + 4));
        assert_eq!(relocs.len(), 3);
    }

    #[test]
    fn cold_raise_keeps_entry_inline_and_reason_at_the_call_site() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let mut sites = Sites::new(0, &mut relocs);
        let class = 0x1234_5678_9abc_def0;
        let reason = 0xfedc_ba98_7654_3210;
        let setup = [
            CTX_ARG,
            MachOp::MovRI { dst: X86_REGS.args[1], imm: class },
            MachOp::MovRI { dst: X86_REGS.args[2], imm: reason },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 0 },
            MachOp::Jmp { label: 4 },
        ];
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &[MachOp::Label(0)], 0), 0);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &[MachOp::Label(7)], 0), 0);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &setup, 0), 0);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &[MachOp::Label(3)], 0), 0);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &setup, 0), 4);
        assert_eq!(pcs, [15, u32::MAX]);
        let mut expected = X86Emitter::new();
        expected.mov_ri(X86_REGS.args[2], reason);
        assert_eq!(emitter.buf[..10], expected.buf);
        resolve(&mut emitter, &mut relocs).unwrap();
        let target = call_target(&emitter.buf, pcs[0]);
        let mut setup = X86Emitter::new();
        setup.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
        setup.mov_ri(X86_REGS.args[1], class);
        assert_eq!(&emitter.buf[target..target + setup.buf.len()], setup.buf);
        assert_eq!(emitter.buf[target + setup.buf.len()], 0xe9);
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, NativeThunk::func_symbol(NativeThunk::Raise.func_id()).unwrap());
    }

    #[test]
    fn leaf_function_without_grow_stack_enters_cold_region() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 1];
        let mut sites = Sites::new(16, &mut relocs);
        let ops = [
            MachOp::FrameEnter { frame: 16 },
            MachOp::Label(0),
            MachOp::Store { src: 0, base: X86_REGS.sp, off: 0 },
            MachOp::Store { src: 1, base: X86_REGS.sp, off: 8 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            // Out-of-line cold stub (no GrowStack in this leaf function):
            MachOp::Label(5),
            MachOp::Store { src: 0, base: X86_REGS.sp, off: 8 },
            MachOp::Store { src: FPR_BASE, base: X86_REGS.sp, off: 0 },
            CTX_ARG,
            MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
            MachOp::Jmp { label: 0 },
        ];
        assert_eq!(crate::mach::find_cold_start(&ops, X86_REGS.rets[0], true), 6);
        // Hot stores at index 2 must NOT be outlined.
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 0), 0);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 2), 0);
        assert!(!sites.in_cold);
        // Cold label at index 6 flips in_cold; cold saves + Yield at index 7 are fused.
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 6), 0);
        assert!(sites.in_cold);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 7), 4);
        assert_eq!(pcs[0], 5);
    }

    #[test]
    fn hot_bif_div_does_not_trigger_cold_region() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let mut sites = Sites::new(16, &mut relocs);
        let ops = [
            MachOp::FrameEnter { frame: 16 },
            MachOp::Label(0),
            MachOp::Jmp { label: 1 },
            // Hot block containing generic Term `div` (RtSym::BifDiv) after an unconditional Jmp:
            MachOp::Label(1),
            MachOp::Store { src: 0, base: X86_REGS.sp, off: 8 },
            MachOp::Store { src: FPR_BASE, base: X86_REGS.sp, off: 0 },
            CTX_ARG,
            MachOp::CallRt { sym: RtSym::BifDiv, safepoint: 0 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            // Real out-of-line cold Yield stub:
            MachOp::Label(5),
            MachOp::Store { src: 0, base: X86_REGS.sp, off: 8 },
            MachOp::Store { src: FPR_BASE, base: X86_REGS.sp, off: 0 },
            CTX_ARG,
            MachOp::CallRt { sym: RtSym::Yield, safepoint: 1 },
            MachOp::Jmp { label: 0 },
        ];
        // Must NOT enter cold at Label(1) (idx 3); must enter at Label(5) (idx 10).
        assert_eq!(crate::mach::find_cold_start(&ops, X86_REGS.rets[0], true), 10);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 0), 0);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 3), 0);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 4), 0);
        assert!(!sites.in_cold);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 10), 0);
        assert!(sites.in_cold);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 11), 4);
    }

    #[test]
    fn single_save_before_yield_shares_suffix_with_two_save_stub() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let mut sites = Sites::new(16, &mut relocs);
        let ops = [
            MachOp::GrowStack { frame: 16 },
            MachOp::Store { src: 0, base: X86_REGS.sp, off: 0 },
            MachOp::Store { src: 3, base: X86_REGS.sp, off: 8 },
            CTX_ARG,
            MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
            MachOp::Store { src: 3, base: X86_REGS.sp, off: 8 },
            CTX_ARG,
            MachOp::CallRt { sym: RtSym::Yield, safepoint: 1 },
        ];
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 0), 0);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 1), 4);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 5), 3);
        assert_eq!(pcs, [5, 10]);
        resolve(&mut emitter, &mut relocs).unwrap();
        let two_save = call_target(&emitter.buf, pcs[0]);
        let one_save = call_target(&emitter.buf, pcs[1]);
        assert!(one_save > two_save);
        assert_eq!(relocs.len(), 1);
    }

    #[test]
    fn direct_bif_sites_share_key_stub_without_ctx_move() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let mut sites = Sites::new(16, &mut relocs);
        for safepoint in 0..2 {
            let ops = [
                MachOp::MovRI { dst: X86_REGS.args[1], imm: 0x0001_0007 },
                MachOp::CallFunc { func: NativeThunk::CallBifDirect.func_id(), safepoint },
            ];
            assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 0), 2);
        }
        assert_eq!(pcs, [5, 10]);
        resolve(&mut emitter, &mut relocs).unwrap();
        assert_eq!(call_target(&emitter.buf, pcs[0]), call_target(&emitter.buf, pcs[1]));
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, "beamrt_call_bif_direct");
    }

    #[test]
    fn raise_reg_shares_stub_and_moves_reason_before_ctx() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let mut sites = Sites::new(16, &mut relocs);
        sites.in_cold = true;
        for safepoint in 0..2 {
            let ops = [
                MachOp::MovRR { dst: X86_REGS.args[2], src: X86_REGS.args[0] },
                MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
                MachOp::MovRI { dst: X86_REGS.args[1], imm: 2 },
                MachOp::CallRt { sym: RtSym::Raise, safepoint },
                MachOp::Jmp { label: 9 },
            ];
            assert_eq!(sites.emit(&mut emitter, &mut pcs, &ops, 0), 4);
        }
        assert_eq!(pcs, [5, 10]);
        resolve(&mut emitter, &mut relocs).unwrap();
        let stub = call_target(&emitter.buf, pcs[0]);
        assert_eq!(stub, call_target(&emitter.buf, pcs[1]));
        // `mov %rdi, %rdx` (48 89 fa) must precede `mov %r15, %rdi` (4c 89 ff).
        assert_eq!(&emitter.buf[stub..stub + 6], &[0x48, 0x89, 0xfa, 0x4c, 0x89, 0xff]);
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, "beamrt_raise_thunk");
    }

    #[test]
    fn raise_tuple_finalizes_header_heap_and_raises_in_one_shared_stub() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let mut sites = Sites::new(16, &mut relocs);
        sites.in_cold = true;
        let site_a = [
            MachOp::MovRI { dst: X86_REGS.s0, imm: 0x80 },
            MachOp::Store { src: X86_REGS.s0, base: X86_REGS.heap, off: 0 },
            MachOp::Lea { dst: X86_REGS.rets[0], base: X86_REGS.heap, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: X86_REGS.heap, imm: 24 },
            MachOp::MovRR { dst: X86_REGS.args[2], src: X86_REGS.rets[0] },
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::MovRI { dst: X86_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 0 },
            MachOp::Jmp { label: 9 },
        ];
        let site_b = [
            MachOp::MovRI { dst: X86_REGS.s0, imm: 0x80 },
            MachOp::Store { src: X86_REGS.s0, base: X86_REGS.heap, off: 0 },
            MachOp::Lea { dst: X86_REGS.args[2], base: X86_REGS.heap, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: X86_REGS.heap, imm: 24 },
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::MovRI { dst: X86_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 1 },
            MachOp::Jmp { label: 9 },
        ];
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &site_a, 0), 8);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &site_b, 0), 7);
        assert_eq!(pcs, [5, 10]);
        resolve(&mut emitter, &mut relocs).unwrap();
        let stub = call_target(&emitter.buf, pcs[0]);
        assert_eq!(stub, call_target(&emitter.buf, pcs[1]));
        // Stub starts with `movq $0x80, 0(%r13)` (49 c7 45 00 80 00 00 00)
        assert_eq!(&emitter.buf[stub..stub + 8], &[0x49, 0xc7, 0x45, 0x00, 0x80, 0x00, 0x00, 0x00]);
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, "beamrt_raise_thunk");
    }

    #[test]
    fn raise_imm_and_raise_tuple2_share_stubs() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 3];
        let mut sites = Sites::new(16, &mut relocs);
        sites.in_cold = true;
        let imm_via_reg = [
            MachOp::MovRI { dst: X86_REGS.rets[0], imm: 0x20b },
            MachOp::MovRR { dst: X86_REGS.args[2], src: X86_REGS.rets[0] },
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::MovRI { dst: X86_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 0 },
            MachOp::Jmp { label: 9 },
        ];
        let imm_direct = [
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::MovRI { dst: X86_REGS.args[1], imm: 2 },
            MachOp::MovRI { dst: X86_REGS.args[2], imm: 0x20b },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 1 },
            MachOp::Jmp { label: 9 },
        ];
        let tup2 = [
            MachOp::Store { src: 1, base: X86_REGS.heap, off: 8 },
            MachOp::Store { src: 0, base: X86_REGS.heap, off: 16 },
            MachOp::MovRI { dst: X86_REGS.s0, imm: 0x80 },
            MachOp::Store { src: X86_REGS.s0, base: X86_REGS.heap, off: 0 },
            MachOp::Lea { dst: X86_REGS.rets[0], base: X86_REGS.heap, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: X86_REGS.heap, imm: 24 },
            MachOp::MovRR { dst: X86_REGS.args[2], src: X86_REGS.rets[0] },
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::MovRI { dst: X86_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 2 },
            MachOp::Jmp { label: 9 },
        ];
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &imm_via_reg, 0), 5);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &imm_direct, 0), 4);
        assert_eq!(sites.emit(&mut emitter, &mut pcs, &tup2, 0), 10);
        assert_eq!(pcs, [5, 10, 15]);
        resolve(&mut emitter, &mut relocs).unwrap();
        assert_eq!(call_target(&emitter.buf, pcs[0]), call_target(&emitter.buf, pcs[1]));
        assert_ne!(call_target(&emitter.buf, pcs[0]), call_target(&emitter.buf, pcs[2]));
        assert_eq!(relocs.len(), 2);
        assert!(relocs.iter().all(|r| r.symbol == "beamrt_raise_thunk"));
    }
}
