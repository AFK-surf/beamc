//! Share x86-64 frame-copy sequences in the out-of-line part of the function.
//! These calls return before any safepoint and fit in the frame's stack slack.

use alloc::string::String;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::NativeThunk;
use crate::mach::{MachOp, RtSym, FPR_BASE, X86_REGS};
use crate::CompileError;

use super::super::{enc_err, patch_u32, x86_64::X86Emitter, RelocKind, Relocation};

// This name is local to FuncCode. Resolving it here lets cached fragments
// carry their copy sequence through the existing relocation representation.
const PREFIX: &str = "$beamc.x86.cold_copy.v3.";
const CALL_BYTES: usize = 8;
const MIN_INLINE_BYTES: usize = 10;
const HEX: &[u8; 16] = b"0123456789abcdef";
const _: () = assert!(X86_REGS.stack_slack as usize >= CALL_BYTES);

#[derive(Clone, Copy)]
enum Tail {
    Return,
    Yield,
    GcAlloc(u32),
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
                push_hex(symbol, (words >> 16) as u16, 4);
                push_hex(symbol, words as u16, 4);
            }
        }
    }

    fn read_key(key: &[u8]) -> Option<(Self, &[u8])> {
        let (&tag, rest) = key.split_first()?;
        match tag {
            b'r' => Some((Self::Return, rest)),
            b'y' => Some((Self::Yield, rest)),
            b'g' if rest.len() >= 8 => {
                let hi = u32::from(parse_hex(&rest[..4])?);
                let lo = u32::from(parse_hex(&rest[4..8])?);
                Some((Self::GcAlloc((hi << 16) | lo), &rest[8..]))
            }
            _ => None,
        }
    }

    fn emit(self, e: &mut X86Emitter, relocs: &mut Vec<Relocation>) -> Result<(), CompileError> {
        let thunk = match self {
            Self::Return => {
                e.ret();
                e.ud2();
                return Ok(());
            }
            Self::Yield => NativeThunk::Yield,
            Self::GcAlloc(_) => NativeThunk::GcAlloc,
        };
        e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
        if let Self::GcAlloc(words) = self {
            e.mov_ri(X86_REGS.args[1], u64::from(words));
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
    pub(in crate::encode) saved: usize,
    relocs: &'a mut Vec<Relocation>,
}

impl<'a> Sites<'a> {
    pub(in crate::encode) fn new(frame: u32, relocs: &'a mut Vec<Relocation>) -> Self {
        Self { frame, in_cold: false, saved: 0, relocs }
    }

    pub(in crate::encode) fn emit(
        &mut self,
        e: &mut X86Emitter,
        sp_pcs: &mut [u32],
        ops: &[MachOp],
        i: usize,
    ) -> usize {
        if !self.in_cold {
            // The selector starts its out-of-line area with the grow-stack
            // entry. That entry itself contains no stack-copy sequence.
            self.in_cold = matches!(ops[i], MachOp::GrowStack { .. });
            return 0;
        }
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
        if end - i < 2 || bytes < MIN_INLINE_BYTES {
            return 0;
        }
        // If the save leads immediately to the existing runtime call, the
        // shared body can set up its arguments and tail-jump to that thunk.
        // Only the single fused call pushes a continuation in that case.
        let (tail, call) = if load {
            (Tail::Return, None)
        } else {
            Tail::match_call(&ops[end..])
        };
        let mut symbol = String::with_capacity(PREFIX.len() + 10 + 6 * (end - i));
        symbol.push_str(PREFIX);
        symbol.push(if load { 'l' } else { 's' });
        tail.write_key(&mut symbol);
        // Reverse the key so equal suffixes sort together at assembly.
        for op in ops[i..end].iter().rev() {
            if let Some((_, reg, offset)) = frame_copy(op, self.frame) {
                push_hex(&mut symbol, u16::from(reg), 2);
                push_hex(&mut symbol, offset, 4);
            }
        }
        let start = e.buf.len();
        self.relocs.push(Relocation {
            offset: e.call32() as u32,
            symbol,
            kind: RelocKind::X86PcRel32,
            addend: -4,
        });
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

fn push_hex(symbol: &mut String, value: u16, digits: usize) {
    let mut place = digits;
    while place > 0 {
        place -= 1;
        symbol.push(HEX[((value >> (4 * place)) & 15) as usize] as char);
    }
}

fn parse_hex(bytes: &[u8]) -> Option<u16> {
    let mut n = 0u16;
    for &byte in bytes {
        let digit = match byte {
            b'0'..=b'9' => byte - b'0',
            b'a'..=b'f' => byte - b'a' + 10,
            _ => return None,
        };
        n = (n << 4) | u16::from(digit);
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
    if chunks.len() < 2 || !remainder.is_empty() {
        return Err(enc_err("invalid frame-copy thunk size"));
    }
    let sp = X86_REGS.sp;
    entries.clear();
    for copy in chunks.iter().rev() {
        let reg = parse_hex(&copy[..2])
            .and_then(|bits| u8::try_from(bits).ok())
            .filter(|&reg| valid_reg(reg))
            .ok_or_else(|| enc_err("invalid frame-copy thunk register"))?;
        let offset = parse_hex(&copy[2..])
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
            if body.starts_with(key) && move_bytes >= 12 && move_bytes.is_multiple_of(6) {
                dest = entries[entries.len() - move_bytes / 6];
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
