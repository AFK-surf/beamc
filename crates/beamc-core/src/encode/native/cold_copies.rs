//! Share x86-64 cold frame copies and suffix-shared `Yield`/`GcAlloc` tails.
//! A copy-only call fits in the stack slack. A fused runtime call supplies
//! the original caller's return PC to the runtime thunk.

use alloc::string::String;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::NativeThunk;
use crate::mach::{MachOp, RtSym, FPR_BASE, X86_REGS};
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
        }
    }

    fn read_key(key: &[u8]) -> Option<(Self, &[u8])> {
        let (&tag, rest) = key.split_first()?;
        match tag {
            b'r' => Some((Self::Return, rest)),
            b'y' => Some((Self::Yield, rest)),
            b'g' if rest.len() >= 8 => {
                Some((Self::GcAlloc(parse_hex(&rest[..8])? as u32), &rest[8..]))
            }
            _ => None,
        }
    }

    fn emit(self, e: &mut X86Emitter, relocs: &mut Vec<Relocation>) -> Result<(), CompileError> {
        let (thunk, arg) = match self {
            Self::Return => {
                e.ret();
                e.ud2();
                return Ok(());
            }
            Self::Yield => (NativeThunk::Yield, None),
            Self::GcAlloc(words) => (NativeThunk::GcAlloc, Some(u64::from(words))),
        };
        e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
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
            relocs,
        }
    }

    pub(in crate::encode) fn emit(
        &mut self,
        e: &mut X86Emitter,
        prim_fixups: &mut Vec<PrimFixup>,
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
            // Share bare cold `Yield` / `GcAlloc` tails with frame-copy stubs.
            if let (tail, Some((width, safepoint))) = Tail::match_call(&ops[i..]) {
                let mut symbol = String::with_capacity(PREFIX.len() + 12);
                symbol.push_str(PREFIX);
                symbol.push('s');
                tail.write_key(&mut symbol);
                self.emit_site_call(e, symbol);
                if let Some(pc) = sp_pcs.get_mut(safepoint as usize) {
                    *pc = e.buf.len() as u32;
                }
                return width;
            }
        }
        let setup = super::x64_setup::emit(
            e,
            self.relocs,
            prim_fixups,
            sp_pcs,
            &ops[i..],
            self.in_cold,
            self.min_nonentry_label,
        );
        if setup != 0 {
            return setup;
        }
        super::x64_setup::emit_mem_pair(e, ops, i, &self.label_pos)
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
        self.emit_site_call(e, symbol);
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
        let offset = parse_hex(&copy[2..])
            .and_then(|bits| u16::try_from(bits).ok())
            .ok_or_else(|| enc_err("invalid frame-copy thunk offset"))?;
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
            if body.starts_with(key)
                && move_bytes.is_multiple_of(6)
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
        let mut prims = Vec::new();
        let mut pcs = [u32::MAX; 4];
        let mut sites = Sites::new(16, &mut relocs);
        let gc = MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 0 };
        let yield_site = [CTX_ARG, MachOp::CallRt { sym: RtSym::Yield, safepoint: 3 }];
        // First GrowStack flips `in_cold` (and is outlined via x64_setup).
        assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &[MachOp::GrowStack { frame: 16 }], 0), 1);
        let copies = [
            MachOp::Store { src: 0, base: X86_REGS.sp, off: 8 },
            MachOp::Store { src: FPR_BASE, base: X86_REGS.sp, off: 0 },
            CTX_ARG,
            MachOp::MovRI { dst: X86_REGS.args[1], imm: 7 },
            gc,
        ];
        assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &copies, 0), 5);
        for (words, safepoint) in [(7, 1), (8, 2)] {
            let ops = [
                CTX_ARG,
                MachOp::MovRI { dst: X86_REGS.args[1], imm: words },
                MachOp::CallRt { sym: RtSym::GcAlloc, safepoint },
            ];
            assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &ops, 0), 3);
        }
        assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &yield_site, 0), 2);
        assert_eq!(pcs, [10, 15, 20, 25]);
        resolve(&mut emitter, &mut relocs).unwrap();
        let text = &emitter.buf;
        let targets = pcs.map(|pc| call_target(text, pc));
        let mut prefix = X86Emitter::new();
        prefix.store(0, X86_REGS.sp, 16);
        prefix.movsd_store(FPR_BASE, X86_REGS.sp, 8);
        assert_eq!(&text[targets[0]..targets[1]], prefix.buf);
        // 3 cold_copy tails + 1 pending GrowStack setup reloc
        assert_eq!(relocs.len(), 4);
    }

    #[test]
    fn leaf_function_and_hot_bif_div_cold_boundaries() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut prims = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let mut sites = Sites::new(16, &mut relocs);
        let ops = [
            MachOp::FrameEnter { frame: 16 },
            MachOp::Label(0),
            MachOp::Jmp { label: 1 },
            MachOp::Label(1),
            MachOp::Store { src: 0, base: X86_REGS.sp, off: 8 },
            MachOp::Store { src: FPR_BASE, base: X86_REGS.sp, off: 0 },
            CTX_ARG,
            MachOp::CallRt { sym: RtSym::BifDiv, safepoint: 0 },
            MachOp::FrameExit { frame: 16 },
            MachOp::Ret,
            MachOp::Label(5),
            MachOp::Store { src: 0, base: X86_REGS.sp, off: 8 },
            MachOp::Store { src: FPR_BASE, base: X86_REGS.sp, off: 0 },
            CTX_ARG,
            MachOp::CallRt { sym: RtSym::Yield, safepoint: 1 },
            MachOp::Jmp { label: 0 },
        ];
        assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &ops, 0), 0);
        assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &ops, 4), 0);
        assert!(!sites.in_cold);
        assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &ops, 10), 0);
        assert!(sites.in_cold);
        assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &ops, 11), 4);
    }

    #[test]
    fn single_save_before_yield_shares_suffix_with_two_save_stub() {
        let mut emitter = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut prims = Vec::new();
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
        assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &ops, 0), 1);
        assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &ops, 1), 4);
        assert_eq!(sites.emit(&mut emitter, &mut prims, &mut pcs, &ops, 5), 3);
        resolve(&mut emitter, &mut relocs).unwrap();
        assert!(call_target(&emitter.buf, pcs[1]) > call_target(&emitter.buf, pcs[0]));
        assert_eq!(relocs.len(), 2);
    }
}
