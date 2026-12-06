//! Pure Rust Linux x86-64 (System V AMD64) machine code encoder.
//!
//! Encodes `MachOp` into raw bytes (REX, ModR/M, SIB, disp8/disp32, imm8/imm32/imm64,
//! `call rel32`, `jmp rel32`, `jcc rel32`), resolves local labels and direct calls between
//! compiled functions, emits `R_X86_64_PLT32` relocations for runtime helpers, and generates
//! C-ABI entry wrappers (`beamc_cabi__*`) that set up the pinned registers.

// The Aeneas-extractable subset is written on purpose with explicit `while` loops, `match`
// instead of `Option` combinators, comparisons instead of `Range::contains`, and `Vec::resize`.
#![allow(
    clippy::slow_vector_initialization,
    clippy::manual_range_contains,
    clippy::manual_map,
    clippy::manual_filter,
    clippy::manual_is_multiple_of,
    clippy::manual_div_ceil,
    clippy::match_like_matches_macro,
    clippy::collapsible_match,
    clippy::implicit_saturating_add,
    clippy::needless_range_loop,
    clippy::too_many_arguments
)]

use crate::abi::{CTX_OFF_X_EXTRA, CTX_OFF_X_REGS, CTX_X_MAX_ARGS, CTX_X_REG_COUNT};
use crate::encode::{
    CTX_OFF_HEAP_TOP, CTX_OFF_REDS_LEFT, CTX_OFF_SAVED_PC, CTX_OFF_SAVED_SP, CTX_OFF_SCHED_OS_SP,
    X86_ARGS,
    enc_err, finish_program, patch_u32, put_u32, put_u64, sym_ref_name,
    CompiledProgram, FuncCode, FuncFixup, FuncLayout, RelocKind, Relocation,
};
use crate::mach::{
    rt_sym_name, AluOp, Cond, FloatBin, MachOp, PhysMachFunction, PhysMachProgram, RtSym, ShiftOp,
    SymRef, FPR_BASE, X86_RETS,
};
use crate::{CompileError, Target};
use alloc::string::String;
use alloc::vec::Vec;

pub const RAX: u8 = 0;
pub const RCX: u8 = 1;
pub const RDX: u8 = 2;
pub const RBX: u8 = 3;
pub const RSP: u8 = 4;
pub const RBP: u8 = 5;
pub const RSI: u8 = 6;
pub const RDI: u8 = 7;
pub const R8: u8 = 8;
pub const R9: u8 = 9;
pub const R10: u8 = 10;
pub const R11: u8 = 11;
pub const R12: u8 = 12;
pub const R13: u8 = 13;
pub const R14: u8 = 14;
pub const R15: u8 = 15;

/// FP scratch registers (`xmm14`, `xmm15`; never allocated). Selection numbers FP registers
/// `FPR_BASE + n`; the encoders below only use the low 4 bits (REX.R/B + ModR/M), so both
/// numberings encode the same register. Expansions only clobber `xmm15`.
pub const XMM_FS0: u8 = 14;
pub const XMM_FS1: u8 = 15;

fn is_x(r: u8) -> bool {
    r >= FPR_BASE
}

pub fn cond_code(c: Cond) -> u8 {
    match c {
        Cond::Ovf | Cond::MulOvf => 0x0,
        Cond::NoOvf => 0x1,
        Cond::Ult => 0x2,
        Cond::Uge => 0x3,
        Cond::Eq => 0x4,
        Cond::Ne => 0x5,
        Cond::Ule => 0x6,
        Cond::Ugt => 0x7,
        Cond::Lt => 0xC,
        Cond::Ge => 0xD,
        Cond::Le => 0xE,
        Cond::Gt => 0xF,
        Cond::Unord => 0xA,
        Cond::Ord => 0xB,
    }
}

/// Raw x86-64 instruction emitter (usable standalone for encoding tests).
pub struct X86Emitter {
    pub buf: Vec<u8>,
}

fn fits_i8(v: i64) -> bool {
    v >= -128 && v <= 127
}

impl X86Emitter {
    pub fn new() -> Self {
        X86Emitter { buf: Vec::new() }
    }

    fn b(&mut self, x: u8) {
        self.buf.push(x);
    }

    fn rex(&mut self, w: bool, r: u8, x: u8, base: u8, force: bool) {
        let v = 0x40
            | (if w { 8 } else { 0 })
            | (((r >> 3) & 1) << 2)
            | (((x >> 3) & 1) << 1)
            | ((base >> 3) & 1);
        if v != 0x40 || force {
            self.b(v);
        }
    }

    fn opcode(&mut self, op: &[u8]) {
        let mut i = 0;
        while i < op.len() {
            self.b(op[i]);
            i += 1;
        }
    }

    /// `op reg, rm` with a register-direct ModR/M.
    pub fn op_rr(&mut self, w: bool, op: &[u8], reg: u8, rm: u8, force_rex: bool) {
        self.rex(w, reg, 0, rm, force_rex);
        self.opcode(op);
        self.b(0xC0 | ((reg & 7) << 3) | (rm & 7));
    }

    /// `op reg, [base + disp]`.
    pub fn op_mem(&mut self, w: bool, op: &[u8], reg: u8, base: u8, disp: i32) {
        self.rex(w, reg, 0, base, false);
        self.opcode(op);
        let r = (reg & 7) << 3;
        let bl = base & 7;
        let d = disp as i64;
        if d == 0 && bl != 5 {
            self.b(r | bl);
            if bl == 4 {
                self.b(0x24);
            }
        } else if fits_i8(d) {
            self.b(0x40 | r | bl);
            if bl == 4 {
                self.b(0x24);
            }
            self.b(disp as u8);
        } else {
            self.b(0x80 | r | bl);
            if bl == 4 {
                self.b(0x24);
            }
            put_u32(&mut self.buf, disp as u32);
        }
    }

    pub fn mov_rr(&mut self, dst: u8, src: u8) {
        self.op_rr(true, &[0x89], src, dst, false);
    }

    pub fn mov_ri(&mut self, dst: u8, imm: u64) {
        if imm <= 0xFFFF_FFFF {
            self.rex(false, 0, 0, dst, false);
            self.b(0xB8 + (dst & 7));
            put_u32(&mut self.buf, imm as u32);
        } else if (imm as i64) >= -(1i64 << 31) && (imm as i64) < (1i64 << 31) {
            self.op_rr(true, &[0xC7], 0, dst, false);
            put_u32(&mut self.buf, imm as u32);
        } else {
            self.rex(true, 0, 0, dst, false);
            self.b(0xB8 + (dst & 7));
            put_u64(&mut self.buf, imm);
        }
    }

    pub fn load(&mut self, dst: u8, base: u8, disp: i32) {
        self.op_mem(true, &[0x8B], dst, base, disp);
    }

    pub fn store(&mut self, src: u8, base: u8, disp: i32) {
        self.op_mem(true, &[0x89], src, base, disp);
    }

    pub fn lea(&mut self, dst: u8, base: u8, disp: i32) {
        self.op_mem(true, &[0x8D], dst, base, disp);
    }

    pub fn alu_rr(&mut self, op: AluOp, dst: u8, src: u8) {
        match op {
            AluOp::Add => self.op_rr(true, &[0x01], src, dst, false),
            AluOp::Sub => self.op_rr(true, &[0x29], src, dst, false),
            AluOp::And => self.op_rr(true, &[0x21], src, dst, false),
            AluOp::Or => self.op_rr(true, &[0x09], src, dst, false),
            AluOp::Xor => self.op_rr(true, &[0x31], src, dst, false),
            AluOp::Mul => self.op_rr(true, &[0x0F, 0xAF], dst, src, false),
        }
    }

    fn alu_digit_ri(&mut self, digit: u8, dst: u8, imm: i32) {
        if fits_i8(imm as i64) {
            self.op_rr(true, &[0x83], digit, dst, false);
            self.b(imm as u8);
        } else if dst == RAX {
            // Short accumulator encoding: `REX.W + (digit*8 + 5) + imm32` (6B vs 7B).
            self.b(0x48);
            self.b((digit << 3) | 5);
            put_u32(&mut self.buf, imm as u32);
        } else {
            self.op_rr(true, &[0x81], digit, dst, false);
            put_u32(&mut self.buf, imm as u32);
        }
    }

    pub fn alu_ri(&mut self, op: AluOp, dst: u8, imm: i32) {
        if op == AluOp::And && imm >= 0 {
            // `and r32, imm` (imm >= 0) zero-extends to 64 bits and sets identical
            // ZF/PF/SF=0/CF=0/OF=0 without REX.W (3B vs 4B for imm8, 5B/6B vs 7B for imm32).
            if imm <= 127 {
                self.op_rr(false, &[0x83], 4, dst, false);
                self.b(imm as u8);
            } else if dst == RAX {
                self.b(0x25);
                put_u32(&mut self.buf, imm as u32);
            } else {
                self.op_rr(false, &[0x81], 4, dst, false);
                put_u32(&mut self.buf, imm as u32);
            }
            return;
        }
        let digit = match op {
            AluOp::Add => 0,
            AluOp::Or => 1,
            AluOp::And => 4,
            AluOp::Sub => 5,
            AluOp::Xor => 6,
            AluOp::Mul => 0xFF,
        };
        if digit == 0xFF {
            // Not produced by the selector; encode as `imul dst, dst, imm32`.
            self.op_rr(true, &[0x69], dst, dst, false);
            put_u32(&mut self.buf, imm as u32);
        } else {
            self.alu_digit_ri(digit, dst, imm);
        }
    }

    /// Zero-extending `size`-byte load `dst = [base + index]` (SIB addressing).
    pub fn load_idx(&mut self, dst: u8, base: u8, index: u8, size: u8) {
        self.rex(size == 8, dst, index, base, false);
        match size {
            1 => self.opcode(&[0x0F, 0xB6]),
            2 => self.opcode(&[0x0F, 0xB7]),
            _ => self.b(0x8B),
        }
        let r = (dst & 7) << 3;
        let sib = ((index & 7) << 3) | (base & 7);
        if (base & 7) == 5 {
            // rbp / r13 base: mod=01 with a zero disp8.
            self.b(0x44 | r);
            self.b(sib);
            self.b(0);
        } else {
            self.b(0x04 | r);
            self.b(sib);
        }
    }

    /// `bswap r32` (`wide == false`, zero-extends) / `bswap r64`.
    pub fn bswap(&mut self, dst: u8, wide: bool) {
        self.rex(wide, 0, 0, dst, false);
        self.opcode(&[0x0F, 0xC8 + (dst & 7)]);
    }

    /// SSE instruction `prefix [REX] 0F op /r` with a register-direct ModR/M (`reg` and `rm`
    /// are hardware numbers of an XMM or a general-purpose register, as the opcode requires).
    fn sse_rr(&mut self, prefix: u8, w: bool, op: u8, reg: u8, rm: u8) {
        self.b(prefix);
        self.rex(w, reg, 0, rm, false);
        self.b(0x0F);
        self.b(op);
        self.b(0xC0 | ((reg & 7) << 3) | (rm & 7));
    }

    /// `movq xmm, r64`.
    pub fn movq_x_r(&mut self, x: u8, r: u8) {
        self.sse_rr(0x66, true, 0x6E, x, r);
    }

    /// `movq r64, xmm`.
    pub fn movq_r_x(&mut self, r: u8, x: u8) {
        self.sse_rr(0x66, true, 0x7E, x, r);
    }

    /// `addsd` / `subsd` / `mulsd` / `divsd xmm_d, xmm_s`.
    pub fn float_sd(&mut self, op: FloatBin, xd: u8, xs: u8) {
        let code = match op {
            FloatBin::Add => 0x58,
            FloatBin::Mul => 0x59,
            FloatBin::Sub => 0x5C,
            FloatBin::Div => 0x5E,
        };
        self.sse_rr(0xF2, false, code, xd, xs);
    }

    /// `sqrtsd xmm_d, xmm_s`.
    pub fn sqrtsd(&mut self, xd: u8, xs: u8) {
        self.sse_rr(0xF2, false, 0x51, xd, xs);
    }

    /// `cvtsi2sd xmm, r64`.
    pub fn cvtsi2sd(&mut self, x: u8, r: u8) {
        self.sse_rr(0xF2, true, 0x2A, x, r);
    }

    /// `ucomisd xmm_a, xmm_b` (CF = `a < b`, ZF = `a == b` for ordered operands).
    pub fn ucomisd(&mut self, xa: u8, xb: u8) {
        self.sse_rr(0x66, false, 0x2E, xa, xb);
    }

    /// `cvttsd2si r64, xmm` (truncating double -> signed 64-bit integer).
    pub fn cvttsd2si(&mut self, r: u8, x: u8) {
        self.sse_rr(0xF2, true, 0x2C, r, x);
    }

    /// `movaps xmm_d, xmm_s` (full register copy, eliminated at rename).
    pub fn movaps(&mut self, xd: u8, xs: u8) {
        self.rex(false, xd, 0, xs, false);
        self.b(0x0F);
        self.b(0x28);
        self.b(0xC0 | ((xd & 7) << 3) | (xs & 7));
    }

    /// `movsd xmm, [base + disp]` (zeroes the upper lane).
    pub fn movsd_load(&mut self, x: u8, base: u8, disp: i32) {
        self.b(0xF2);
        self.op_mem(false, &[0x0F, 0x10], x, base, disp);
    }

    /// `movsd [base + disp], xmm`.
    pub fn movsd_store(&mut self, x: u8, base: u8, disp: i32) {
        self.b(0xF2);
        self.op_mem(false, &[0x0F, 0x11], x, base, disp);
    }

    /// `xorpd xmm_d, xmm_s`.
    pub fn xorpd(&mut self, xd: u8, xs: u8) {
        self.sse_rr(0x66, false, 0x57, xd, xs);
    }

    /// `pcmpeqd xmm, xmm` (all ones).
    pub fn pcmpeqd(&mut self, xd: u8, xs: u8) {
        self.sse_rr(0x66, false, 0x76, xd, xs);
    }

    /// `psllq xmm, imm8`.
    pub fn psllq_ri(&mut self, x: u8, amt: u8) {
        self.sse_rr(0x66, false, 0x73, 6, x);
        self.b(amt);
    }

    /// Register move in any class combination (`mov` / `movaps` / `movq`).
    pub fn mov_any(&mut self, dst: u8, src: u8) {
        if is_x(dst) && is_x(src) {
            self.movaps(dst, src);
        } else if is_x(dst) {
            self.movq_x_r(dst, src);
        } else if is_x(src) {
            self.movq_r_x(dst, src);
        } else {
            self.mov_rr(dst, src);
        }
    }

    /// `dst = lhs op rhs` in two-address SSE2 (see `MachOp::FloatBin`).
    pub fn float_bin(&mut self, op: FloatBin, dst: u8, lhs: u8, rhs: u8) {
        let commutes = op == FloatBin::Add || op == FloatBin::Mul;
        if dst == lhs {
            self.float_sd(op, dst, rhs);
        } else if dst == rhs && commutes {
            self.float_sd(op, dst, lhs);
        } else if dst != rhs {
            self.movaps(dst, lhs);
            self.float_sd(op, dst, rhs);
        } else {
            // `dst == rhs != lhs`, non-commutative (the selector avoids it): via `xmm15`
            // (`rhs == dst` is an allocated register or `fs0`, never `xmm15`).
            self.movaps(XMM_FS1, lhs);
            self.float_sd(op, XMM_FS1, rhs);
            self.movaps(dst, XMM_FS1);
        }
    }

    /// `xorps xmm_d, xmm_s` (breaks the false dependency of `cvtsi2sd` / `sqrtsd`).
    pub fn xorps(&mut self, xd: u8, xs: u8) {
        self.rex(false, xd, 0, xs, false);
        self.b(0x0F);
        self.b(0x57);
        self.b(0xC0 | ((xd & 7) << 3) | (xs & 7));
    }

    /// `ror r64, imm8`.
    pub fn ror_ri(&mut self, dst: u8, amt: u8) {
        self.op_rr(true, &[0xC1], 1, dst, false);
        self.b(amt & 63);
    }

    pub fn shift(&mut self, op: ShiftOp, dst: u8, amt: u8) {
        let digit = match op {
            ShiftOp::Shl => 4,
            ShiftOp::Shr => 5,
            ShiftOp::Sar => 7,
        };
        self.op_rr(true, &[0xC1], digit, dst, false);
        self.b(amt & 63);
    }

    /// Flags = `a - b`.
    pub fn cmp_rr(&mut self, a: u8, b: u8) {
        self.op_rr(true, &[0x39], b, a, false);
    }

    pub fn cmp_ri(&mut self, a: u8, imm: i32) {
        if imm == 0 {
            // `test r64, r64` (3B vs 4B `cmp r64, 0`) sets identical ZF/SF/PF and clears CF/OF.
            self.op_rr(true, &[0x85], a, a, false);
        } else {
            self.alu_digit_ri(7, a, imm);
        }
    }

    pub fn setcc(&mut self, c: Cond, dst: u8) {
        self.op_rr(
            false,
            &[0x0F, 0x90 + cond_code(c)],
            0,
            dst,
            dst >= 4 && dst < 8,
        );
        self.op_rr(true, &[0x0F, 0xB6], dst, dst, false);
    }

    pub fn push_reg(&mut self, r: u8) {
        self.rex(false, 0, 0, r, false);
        self.b(0x50 + (r & 7));
    }

    pub fn pop_reg(&mut self, r: u8) {
        self.rex(false, 0, 0, r, false);
        self.b(0x58 + (r & 7));
    }

    pub fn cqo(&mut self) {
        self.b(0x48);
        self.b(0x99);
    }

    pub fn idiv(&mut self, r: u8) {
        self.op_rr(true, &[0xF7], 7, r, false);
    }

    pub fn ret(&mut self) {
        self.b(0xC3);
    }

    pub fn ud2(&mut self) {
        self.b(0x0F);
        self.b(0x0B);
    }

    /// `jmp rel32`; returns the offset of the rel32 field.
    pub fn jmp32(&mut self) -> usize {
        self.b(0xE9);
        let p = self.buf.len();
        put_u32(&mut self.buf, 0);
        p
    }

    pub fn jcc32(&mut self, c: Cond) -> usize {
        self.b(0x0F);
        self.b(0x80 + cond_code(c));
        let p = self.buf.len();
        put_u32(&mut self.buf, 0);
        p
    }

    pub fn call32(&mut self) -> usize {
        self.b(0xE8);
        let p = self.buf.len();
        put_u32(&mut self.buf, 0);
        p
    }

    /// `lea dst, [rip + rel32]`; returns the offset of the rel32 field.
    pub fn lea_rip(&mut self, dst: u8) -> usize {
        self.rex(true, dst, 0, 0, false);
        self.b(0x8D);
        self.b(((dst & 7) << 3) | 5);
        let p = self.buf.len();
        put_u32(&mut self.buf, 0);
        p
    }
}

impl Default for X86Emitter {
    fn default() -> Self {
        Self::new()
    }
}

struct Prog {
    e: X86Emitter,
    relocs: Vec<Relocation>,
    func_fixups: Vec<FuncFixup>,
    /// `lea rip`-relative references to x-entries / `beamc_xret` (rel32 position, target).
    sym_fixups: Vec<(u32, SymRef)>,
    prim_fixups: Vec<super::PrimFixup>,
}

/// A relocation requested by `emit_ops`, named by `encode_function` (symbol names are
/// strings, which stay out of the verified per-op emitter).
pub enum RelocReq {
    /// `call rel32` to the runtime entry `sym` (`X86PcRel32`, addend -4).
    RtCall { pos: u32, sym: RtSym },
    /// `call rel32` to `beamrt_grow_stack` (`X86PcRel32`, addend -4).
    GrowStack { pos: u32 },
    /// `lea rip`-relative reference to a literal symbol (`X86Pc32`, addend -4).
    SymLit { pos: u32, sym: SymRef },
}

/// What `emit_ops` produces besides the code bytes.
pub struct OpsOut {
    /// Return-address offsets indexed by safepoint index (`u32::MAX` = not emitted).
    pub safepoint_pcs: Vec<u32>,
    pub relocs: Vec<RelocReq>,
    pub func_fixups: Vec<FuncFixup>,
    /// `lea rip`-relative references to x-entries / `beamc_xret` (rel32 position, target).
    pub sym_fixups: Vec<(u32, SymRef)>,
    /// An undefined label.
    pub bad: bool,
}

/// Label, fixup and safepoint bookkeeping of `emit_ops` while it walks the ops.
pub struct OpsState {
    pub labels: Vec<u32>,
    pub fix_pos: Vec<u32>,
    pub fix_label: Vec<u32>,
    pub sp_pcs: Vec<u32>,
    pub relocs: Vec<RelocReq>,
    pub func_fixups: Vec<FuncFixup>,
    pub sym_fixups: Vec<(u32, SymRef)>,
    pub saved_csr_mask: u8,
    pub bad: bool,
}

/// Emit `FrameExit` (SP restore + ascending CSR pops) for both inline epilogues and shared stubs.
pub(in crate::encode) fn emit_frame_exit(e: &mut X86Emitter, frame: u32, mask: u8) {
    if frame != 0 {
        let rem = frame.saturating_sub(mask.count_ones() * 8);
        if rem != 0 {
            e.alu_ri(AluOp::Add, RSP, rem as i32);
        }
        let csrs = crate::mach::X86_CSR;
        let mut k = 0;
        while k < csrs.len() {
            if (mask & (1u8 << k)) != 0 {
                e.pop_reg(csrs[k]);
            }
            k += 1;
        }
    }
}

/// Emit `ops[i]` (`i < ops.len()`); returns how many ops it consumed (1, or 2 for fused `[And, CmpRI]` tag checks).
pub fn emit_op(
    e: &mut X86Emitter,
    st: &mut OpsState,
    ops: &[MachOp],
    i: usize,
    prim_base: u32,
) -> usize {
    match &ops[i] {
        MachOp::Label(l) => {
            let here = e.buf.len() as u32;
            let li = *l as usize;
            if li < st.labels.len() {
                st.labels[li] = here;
            } else {
                st.bad = true;
            }
        }
        MachOp::MovRR { dst, src } => e.mov_any(*dst, *src),
        MachOp::MovRI { dst, imm } => e.mov_ri(*dst, *imm),
        MachOp::Load { dst, base, off } => {
            if is_x(*dst) {
                e.movsd_load(*dst, *base, *off);
            } else {
                e.load(*dst, *base, *off);
            }
        }
        MachOp::Store { src, base, off } => {
            if is_x(*src) {
                e.movsd_store(*src, *base, *off);
            } else {
                e.store(*src, *base, *off);
            }
        }
        MachOp::Lea { dst, base, off } => e.lea(*dst, *base, *off),
        MachOp::AluRR { op, dst, src } => e.alu_rr(*op, *dst, *src),
        MachOp::AluRI { op, dst, imm } => {
            e.alu_ri(*op, *dst, *imm);
            if *op == AluOp::And && *imm >= 0 && *imm <= 127 && i + 1 < ops.len() {
                if let MachOp::CmpRI { a, imm: cimm } = ops[i + 1] {
                    if a == *dst && cimm >= 0 && cimm <= 127 {
                        // `*dst` is guaranteed in 0..=127, so 32-bit `test`/`cmp` sets
                        // identical ZF/SF/PF/CF/OF without REX.W (2B/3B vs 3B/4B for r0..r7).
                        if cimm == 0 {
                            e.op_rr(false, &[0x85], a, a, false);
                        } else {
                            e.op_rr(false, &[0x83], 7, a, false);
                            e.b(cimm as u8);
                        }
                        return 2;
                    }
                }
            }
        }
        MachOp::MulOvf { dst, src } => e.alu_rr(AluOp::Mul, *dst, *src),
        MachOp::Shift { op, dst, amt } => e.shift(*op, *dst, *amt),
        MachOp::CmpRR { a, b } => e.cmp_rr(*a, *b),
        MachOp::CmpRI { a, imm } => e.cmp_ri(*a, *imm),
        MachOp::SetCC { cond, dst } => e.setcc(*cond, *dst),
        MachOp::Jmp { label } => {
            let pos = e.jmp32();
            st.fix_pos.push(pos as u32);
            st.fix_label.push(*label);
        }
        MachOp::Jcc { cond, label } => {
            let pos = e.jcc32(*cond);
            st.fix_pos.push(pos as u32);
            st.fix_label.push(*label);
        }
        MachOp::DivRem { rem } => {
            e.push_reg(RAX);
            e.push_reg(RDX);
            e.mov_rr(RAX, R10);
            e.cqo();
            e.idiv(R11);
            e.mov_rr(R10, if *rem { RDX } else { RAX });
            e.pop_reg(RDX);
            e.pop_reg(RAX);
        }
        MachOp::CallFunc { func, safepoint } => {
            let pos = e.call32();
            st.func_fixups.push(FuncFixup {
                pos: pos as u32,
                func: *func,
            });
            if (*safepoint as usize) < st.sp_pcs.len() {
                st.sp_pcs[*safepoint as usize] = e.buf.len() as u32;
            }
        }
        MachOp::CallRt { sym, safepoint } => {
            e.store(R13, R15, CTX_OFF_HEAP_TOP);
            e.store(R14, R15, CTX_OFF_REDS_LEFT);
            e.store(RSP, R15, CTX_OFF_SAVED_SP);
            let lea_pos = e.lea_rip(R11);
            e.store(R11, R15, CTX_OFF_SAVED_PC);
            e.load(RSP, R15, CTX_OFF_SCHED_OS_SP);
            let call_pos = e.call32();
            st.relocs.push(RelocReq::RtCall {
                pos: call_pos as u32,
                sym: *sym,
            });
            let after = e.buf.len() as u32;
            patch_u32(
                &mut e.buf,
                lea_pos,
                after.wrapping_sub(lea_pos as u32 + 4),
            );
            if (*safepoint as usize) < st.sp_pcs.len() {
                st.sp_pcs[*safepoint as usize] = after;
            }
            e.load(RSP, R15, CTX_OFF_SAVED_SP);
            e.load(R13, R15, CTX_OFF_HEAP_TOP);
            e.load(R14, R15, CTX_OFF_REDS_LEFT);
        }
        MachOp::TailJmpFunc { func } => {
            let pos = e.jmp32();
            st.func_fixups.push(FuncFixup {
                pos: pos as u32,
                func: *func,
            });
        }
        MachOp::GrowStack { frame } => {
            e.store(RSP, R15, CTX_OFF_SAVED_SP);
            e.load(RSP, R15, CTX_OFF_SCHED_OS_SP);
            let mut a = 0;
            while a < X86_ARGS.len() {
                e.push_reg(X86_ARGS[a]);
                a += 1;
            }
            e.alu_ri(AluOp::Sub, RSP, 8);
            e.mov_rr(RDI, R15);
            e.mov_ri(RSI, *frame as u64);
            let call_pos = e.call32();
            st.relocs.push(RelocReq::GrowStack {
                pos: call_pos as u32,
            });
            e.alu_ri(AluOp::Add, RSP, 8);
            a = X86_ARGS.len();
            while a > 0 {
                a -= 1;
                e.pop_reg(X86_ARGS[a]);
            }
            e.load(RSP, R15, CTX_OFF_SAVED_SP);
        }
        MachOp::FrameEnter { frame } => {
            if *frame != 0 {
                let mask = st.saved_csr_mask;
                let csrs = crate::mach::X86_CSR;
                // Push in descending CSR index order so ascending slot k lands at
                // `[rsp + frame - 8 * (N - k)]`, matching `beamrt::gc::csr_save_slot_offset`.
                let mut k = csrs.len();
                while k > 0 {
                    k -= 1;
                    if (mask & (1u8 << k)) != 0 {
                        e.push_reg(csrs[k]);
                    }
                }
                let rem = frame.saturating_sub(mask.count_ones() * 8);
                if rem != 0 {
                    e.alu_ri(AluOp::Sub, RSP, rem as i32);
                }
            }
        }
        MachOp::FrameExit { frame } => {
            emit_frame_exit(e, *frame, st.saved_csr_mask);
        }
        MachOp::Ret => e.ret(),
        MachOp::Trap => e.ud2(),
        MachOp::LeaSym { dst, sym } => {
            let pos = e.lea_rip(*dst);
            match sym {
                SymRef::Literal(_) => st.relocs.push(RelocReq::SymLit {
                    pos: pos as u32,
                    sym: *sym,
                }),
                _ => st.sym_fixups.push((pos as u32, *sym)),
            }
        }
        MachOp::PrimDesc { dst, local } => e.mov_ri(*dst, (prim_base + *local) as u64),
        MachOp::CallInd { reg, safepoint } => {
            e.op_rr(false, &[0xFF], 2, *reg, false);
            if (*safepoint as usize) < st.sp_pcs.len() {
                st.sp_pcs[*safepoint as usize] = e.buf.len() as u32;
            }
        }
        MachOp::TailJmpInd { reg } => e.op_rr(false, &[0xFF], 4, *reg, false),
        MachOp::LoadIdx {
            dst,
            base,
            index,
            size,
        } => e.load_idx(*dst, *base, *index, *size),
        MachOp::Bswap { dst, wide } => e.bswap(*dst, *wide),
        MachOp::RorRI { dst, amt } => e.ror_ri(*dst, *amt),
        MachOp::FloatBin { op, dst, lhs, rhs } => e.float_bin(*op, *dst, *lhs, *rhs),
        MachOp::FloatSqrt { dst, src } => {
            // `sqrtsd` merges into `dst`'s upper lane: square-root in place after a copy.
            if dst != src {
                e.movaps(*dst, *src);
            }
            e.sqrtsd(*dst, *dst);
        }
        MachOp::FloatNeg { dst, src } => {
            e.pcmpeqd(XMM_FS1, XMM_FS1);
            e.psllq_ri(XMM_FS1, 63);
            if dst != src {
                e.movaps(*dst, *src);
            }
            e.xorpd(*dst, XMM_FS1);
        }
        MachOp::IntToFloat { dst, src } => {
            e.xorps(*dst, *dst);
            e.cvtsi2sd(*dst, *src);
        }
        MachOp::FloatToInt { dst, src } => e.cvttsd2si(*dst, *src),
        MachOp::FloatCmp { a, b } => e.ucomisd(*a, *b),
    }
    1
}

/// Emit the machine ops of one function: per-op instruction selection (`emit_op`), label
/// binding and the final branch-displacement patching (`patch_u32`). Strings and errors are
/// left to `encode_function`, so this is the extractable "ops to bytes" core of the backend.
pub fn emit_ops(
    e: &mut X86Emitter,
    ops: &[MachOp],
    num_labels: u32,
    num_safepoints: usize,
    prim_base: u32,
) -> OpsOut {
    let mut st = OpsState {
        labels: Vec::new(),
        fix_pos: Vec::new(),
        fix_label: Vec::new(),
        sp_pcs: Vec::new(),
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        sym_fixups: Vec::new(),
        saved_csr_mask: 0,
        bad: false,
    };
    st.labels.resize(num_labels as usize, u32::MAX);
    st.sp_pcs.resize(num_safepoints, u32::MAX);
    let mut i = 0;
    while i < ops.len() {
        let used = emit_op(e, &mut st, ops, i, prim_base);
        i += used;
    }
    let mut k = 0;
    while k < st.fix_pos.len() {
        let t = st.labels[st.fix_label[k] as usize];
        if t == u32::MAX {
            st.bad = true;
        } else {
            let pos = st.fix_pos[k];
            patch_u32(&mut e.buf, pos as usize, t.wrapping_sub(pos + 4));
        }
        k += 1;
    }
    OpsOut {
        safepoint_pcs: st.sp_pcs,
        relocs: st.relocs,
        func_fixups: st.func_fixups,
        sym_fixups: st.sym_fixups,
        bad: st.bad,
    }
}

pub(in crate::encode) fn emit_primitive_id(
    e: &mut X86Emitter, fixups: &mut Vec<super::PrimFixup>, dst: u8, local: u32,
) {
    e.mov_ri(dst, 0);
    fixups.push(super::PrimFixup { pos: e.buf.len() as u32 - 4, local });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CallOutlineClass {
    /// Not eligible for call-outlining.
    Forbidden,
    /// Pure non-`rsp` instruction (zero `rsp` dependence, zero extra stack usage).
    Pure,
    /// Single-op `[rsp + off]` `Load`/`Store` with `dst`/`src != RSP` whose displacement
    /// sits at the trailing `w` bytes (`0` for `[rsp+0]` disp0->disp8, `1` for `disp8`, `4` for `disp32`).
    RspShift(u8),
}

/// Exhaustive classifier for call-outlining eligibility across every `MachOp` variant.
///
/// Guarantees:
/// - No `_ =>` wildcard: adding a new `MachOp` forces an explicit audit.
/// - Every GPR operand is checked `!= RSP` (only `Load`/`Store` with `base == RSP` and
///   `dst`/`src != RSP` and a safely `+8`-shiftable offset is admitted as `RspShift`).
/// - `DivRem` (which expands with two `push`es, 24 B peak stack depth) is excluded so
///   every call-outlined stub has a strict 8 B peak stack depth (return address only).
fn classify_call_outline_op(op: &MachOp) -> CallOutlineClass {
    match *op {
        MachOp::Label(_)
        | MachOp::Jmp { .. }
        | MachOp::Jcc { .. }
        | MachOp::Ret
        | MachOp::TailJmpFunc { .. }
        | MachOp::TailJmpInd { .. }
        | MachOp::FrameEnter { .. }
        | MachOp::FrameExit { .. }
        | MachOp::GrowStack { .. }
        | MachOp::CallFunc { .. }
        | MachOp::CallInd { .. }
        | MachOp::CallRt { .. }
        | MachOp::Trap
        | MachOp::LeaSym { .. }
        | MachOp::PrimDesc { .. }
        | MachOp::DivRem { .. } => CallOutlineClass::Forbidden,

        MachOp::Load { dst, base, off } => {
            if dst == RSP {
                CallOutlineClass::Forbidden
            } else if base != RSP {
                CallOutlineClass::Pure
            } else if off == 0 {
                CallOutlineClass::RspShift(0)
            } else if off >= 1 && off <= 119 {
                CallOutlineClass::RspShift(1)
            } else if off >= 128 && off <= i32::MAX - 8 {
                CallOutlineClass::RspShift(4)
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::Store { src, base, off } => {
            if src == RSP {
                CallOutlineClass::Forbidden
            } else if base != RSP {
                CallOutlineClass::Pure
            } else if off == 0 {
                CallOutlineClass::RspShift(0)
            } else if off >= 1 && off <= 119 {
                CallOutlineClass::RspShift(1)
            } else if off >= 128 && off <= i32::MAX - 8 {
                CallOutlineClass::RspShift(4)
            } else {
                CallOutlineClass::Forbidden
            }
        }

        MachOp::MovRR { dst, src } => {
            if dst != RSP && src != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::MovRI { dst, .. } => {
            if dst != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::Lea { dst, base, .. } => {
            if dst != RSP && base != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::LoadIdx {
            dst, base, index, ..
        } => {
            if dst != RSP && base != RSP && index != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::AluRR { dst, src, .. } => {
            if dst != RSP && src != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::AluRI { dst, .. } => {
            if dst != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::MulOvf { dst, src } => {
            if dst != RSP && src != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::Shift { dst, .. } => {
            if dst != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::CmpRR { a, b } => {
            if a != RSP && b != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::CmpRI { a, .. } => {
            if a != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::SetCC { dst, .. } => {
            if dst != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::Bswap { dst, .. } => {
            if dst != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::RorRI { dst, .. } => {
            if dst != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::IntToFloat { src, .. } => {
            if src != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }
        MachOp::FloatToInt { dst, .. } => {
            if dst != RSP {
                CallOutlineClass::Pure
            } else {
                CallOutlineClass::Forbidden
            }
        }

        MachOp::FloatBin { .. }
        | MachOp::FloatSqrt { .. }
        | MachOp::FloatNeg { .. }
        | MachOp::FloatCmp { .. } => CallOutlineClass::Pure,
    }
}

fn encode_function(
    p: &mut Prog,
    prog: &PhysMachProgram,
    fi: usize,
    f: &PhysMachFunction,
) -> Result<(FuncLayout, super::OutlineInfo), CompileError> {
    while p.e.buf.len() % 16 != 0 {
        p.e.buf.push(0xCC);
    }
    let start = p.e.buf.len() as u32;
    let mut st = OpsState {
        labels: alloc::vec![u32::MAX; f.num_labels as usize],
        fix_pos: Vec::new(),
        fix_label: Vec::new(),
        sp_pcs: alloc::vec![u32::MAX; f.safepoints.len()],
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        sym_fixups: Vec::new(),
        saved_csr_mask: f.saved_csr_mask,
        bad: false,
    };
    let first_reloc = p.relocs.len();
    let first_prim = p.prim_fixups.len();
    let mut sw_relocs = Vec::new();
    let cold_start = crate::mach::find_cold_start(&f.ops, RAX, true);
    let (in_loop, has_hot_loop) =
        super::native::compute_loop_ops(&f.ops, &f.jump_tables, f.num_labels, cold_start, fi);
    // (start_pre, insn_ends_pre, call_end_count, flags, rsp_disps_pre: Vec<(u32, u8)>)
    type RawOutlineRun = (u32, Vec<u32>, u16, u8, Vec<(u32, u8)>);
    let mut raw_runs: Vec<RawOutlineRun> = Vec::new();
    let mut cur_run: Option<RawOutlineRun> = None;
    let mut raw_hot_fixups: Option<usize> = None;
    let mut max_table_end_pre: u32 = 0;
    let mut table_offsets = Vec::with_capacity(f.jump_tables.len());
    {
        use super::native::x64_outline::{FLAG_COLD, FLAG_IN_LOOP, FLAG_TAIL};
        let mut copies =
            super::native::cold_copies::Sites::new(f.frame_size, f.saved_csr_mask, &mut p.relocs);
        let ops = &f.ops;
        let tables = &f.jump_tables;
        let mut i = 0;
        while i < ops.len() {
            if raw_hot_fixups.is_none() && i >= cold_start {
                raw_hot_fixups = Some(st.func_fixups.len());
            }
            let b0 = p.e.buf.len() as u32;
            let r0 = copies.reloc_count();
            let sw0 = sw_relocs.len();
            let sr0 = st.relocs.len();
            let ff0 = st.func_fixups.len();
            let sf0 = st.sym_fixups.len();
            let pf0 = p.prim_fixups.len();
            let fp0 = st.fix_pos.len();

            let mut consumed =
                copies.emit(&mut p.e, &mut p.prim_fixups, &mut st.sp_pcs, ops, i, &f.prims);
            if consumed == 0 {
                if let MachOp::PrimDesc { dst, local } = ops[i] {
                    emit_primitive_id(&mut p.e, &mut p.prim_fixups, dst, local);
                    consumed = 1;
                }
            }
            if consumed == 0 {
                match ops[i] {
                    MachOp::Label(label)
                        if tables
                            .get(table_offsets.len())
                            .is_some_and(|table| table.dispatch == label) =>
                    {
                        emit_op(&mut p.e, &mut st, ops, i, 0);
                        consumed = 1;
                        let Some(MachOp::TailJmpInd { reg }) = ops.get(i + 1) else {
                            return Err(enc_err("jump table is missing its indirect dispatch"));
                        };
                        let table = &tables[table_offsets.len()];
                        table_offsets.push(emit_switch_table(
                            &mut p.e,
                            &mut sw_relocs,
                            *reg,
                            table,
                        ));
                        max_table_end_pre = p.e.buf.len() as u32;
                        consumed += 1;
                        if matches!(ops.get(i + 2), Some(MachOp::Trap)) {
                            consumed += 1;
                        }
                    }
                    MachOp::CallRt { sym, safepoint } => {
                        let lowered = [super::native::runtime_call(sym, safepoint)];
                        emit_op(&mut p.e, &mut st, &lowered, 0, 0);
                        consumed = 1;
                    }
                    MachOp::GrowStack { frame } => {
                        let expanded = super::native::x86_grow_stack(frame);
                        let mut j = 0;
                        while j < expanded.len() {
                            j += emit_op(&mut p.e, &mut st, &expanded, j, 0);
                        }
                        consumed = 1;
                    }
                    _ => {
                        consumed = emit_op(&mut p.e, &mut st, ops, i, 0);
                    }
                }
            }

            let b1 = p.e.buf.len() as u32;
            let clean = b1 > b0
                && copies.reloc_count() == r0
                && sw_relocs.len() == sw0
                && st.relocs.len() == sr0
                && st.func_fixups.len() == ff0
                && st.sym_fixups.len() == sf0
                && p.prim_fixups.len() == pf0
                && st.fix_pos.len() == fp0;

            if clean {
                let mut all_pure = true;
                let mut step_rsp: Option<(u32, u8)> = None;
                if consumed == 1 {
                    match classify_call_outline_op(&ops[i]) {
                        CallOutlineClass::Pure => {}
                        CallOutlineClass::RspShift(w) => {
                            step_rsp = Some((b1 - u32::from(w), w));
                        }
                        CallOutlineClass::Forbidden => {
                            all_pure = false;
                        }
                    }
                } else {
                    let mut k = i;
                    while k < i + consumed {
                        if classify_call_outline_op(&ops[k]) != CallOutlineClass::Pure {
                            all_pure = false;
                            break;
                        }
                        k += 1;
                    }
                }
                let step_flags = (if i >= cold_start { FLAG_COLD } else { 0 })
                    | (if in_loop[i] { FLAG_IN_LOOP } else { 0 });
                if all_pure {
                    let can_extend = match &cur_run {
                        Some((rs, ends, call_cnt, flags, _)) => {
                            *flags == step_flags
                                && (*call_cnt as usize) == ends.len()
                                && ends.last().copied() == Some(b0)
                                && b1 - *rs <= u32::from(u16::MAX)
                        }
                        None => false,
                    };
                    if can_extend {
                        if let Some((_, ends, call_cnt, _, rsps)) = &mut cur_run {
                            ends.push(b1);
                            *call_cnt += 1;
                            if let Some(rd) = step_rsp {
                                rsps.push(rd);
                            }
                        }
                    } else {
                        if let Some(prev) = cur_run.take() {
                            raw_runs.push(prev);
                        }
                        if b1 - b0 <= u32::from(u16::MAX) {
                            let mut rsps = Vec::new();
                            if let Some(rd) = step_rsp {
                                rsps.push(rd);
                            }
                            cur_run = Some((b0, alloc::vec![b1], 1, step_flags, rsps));
                        }
                    }
                } else if consumed == 1 && matches!(ops[i], MachOp::FrameExit { .. }) {
                    let can_extend = match &cur_run {
                        Some((rs, ends, _, _, _)) => {
                            ends.last().copied() == Some(b0) && b1 - *rs <= u32::from(u16::MAX)
                        }
                        None => false,
                    };
                    if can_extend {
                        if let Some((_, ends, _, _, _)) = &mut cur_run {
                            ends.push(b1);
                        }
                    } else {
                        if let Some(prev) = cur_run.take() {
                            raw_runs.push(prev);
                        }
                        if b1 - b0 <= u32::from(u16::MAX) {
                            cur_run = Some((b0, alloc::vec![b1], 0, step_flags, Vec::new()));
                        }
                    }
                } else if consumed == 1 && matches!(ops[i], MachOp::Ret) {
                    let can_extend = match &cur_run {
                        Some((rs, ends, _, _, _)) => {
                            ends.last().copied() == Some(b0) && b1 - *rs <= u32::from(u16::MAX)
                        }
                        None => false,
                    };
                    if can_extend {
                        if let Some(mut prev) = cur_run.take() {
                            prev.1.push(b1);
                            prev.3 |= FLAG_TAIL;
                            raw_runs.push(prev);
                        }
                    } else if let Some(prev) = cur_run.take() {
                        raw_runs.push(prev);
                    }
                } else if let Some(prev) = cur_run.take() {
                    raw_runs.push(prev);
                }
            } else if let Some(prev) = cur_run.take() {
                raw_runs.push(prev);
            }

            i += consumed;
        }
        if let Some(prev) = cur_run.take() {
            raw_runs.push(prev);
        }
    }
    p.relocs.extend(sw_relocs);
    if st.bad {
        return Err(enc_err("x86-64: undefined or out-of-range label"));
    }
    let positions = super::native::x86_relax::relax(
        &mut p.e.buf, &st.fix_pos, &st.fix_label, &st.labels, table_offsets.last().copied(),
    )?;
    for pc in st.labels.iter_mut().chain(&mut st.sp_pcs).chain(&mut table_offsets) {
        *pc = positions.remap(*pc);
    }
    let min_outline_pc = if max_table_end_pre != 0 {
        positions.remap(max_table_end_pre)
    } else {
        0
    };
    for fixup in &mut st.func_fixups {
        fixup.pos = positions.remap(fixup.pos);
    }
    for (pos, _) in &mut st.sym_fixups {
        *pos = positions.remap(*pos);
    }
    for fixup in &mut p.prim_fixups[first_prim..] {
        fixup.pos = positions.remap(fixup.pos);
    }
    for reloc in &mut p.relocs[first_reloc..] {
        reloc.offset = positions.remap(reloc.offset);
    }
    super::native::patch_jump_tables(&mut p.e.buf, &table_offsets, &f.jump_tables, &st.labels, false)?;
    let mut outline_patches = positions.outline_patches();
    let mut ti = 0;
    while ti < f.jump_tables.len() {
        let base = table_offsets[ti];
        let table = &f.jump_tables[ti];
        match table.kind {
            crate::mach::SwitchTableKind::Dense => {
                let mut k = 0;
                while k < table.targets.len() {
                    let tgt = st.labels[table.targets[k] as usize];
                    outline_patches.push(super::OutlinePatch {
                        disp_pos: base + 4 * (k as u32),
                        base_pc: base,
                        target: tgt,
                        width: 4,
                    });
                    k += 1;
                }
            }
            crate::mach::SwitchTableKind::BSearch { .. } => {
                let n = table.keys.len();
                let def_pc = st.labels[table.targets[n] as usize];
                outline_patches.push(super::OutlinePatch {
                    disp_pos: base + 4,
                    base_pc: base + 4,
                    target: def_pc,
                    width: 4,
                });
                let entries_base = base + 8;
                let mut k = 0;
                while k < n {
                    let entry_pc = entries_base + 8 * (k as u32);
                    let tgt = st.labels[table.targets[k] as usize];
                    outline_patches.push(super::OutlinePatch {
                        disp_pos: entry_pc + 4,
                        base_pc: entry_pc,
                        target: tgt,
                        width: 4,
                    });
                    k += 1;
                }
            }
            crate::mach::SwitchTableKind::Value { .. } => {
                let hit_pc = st.labels[table.targets[0] as usize];
                let def_pc = st.labels[table.targets[1] as usize];
                outline_patches.push(super::OutlinePatch {
                    disp_pos: base + 2,
                    base_pc: base + 6,
                    target: def_pc,
                    width: 4,
                });
                outline_patches.push(super::OutlinePatch {
                    disp_pos: base + 7,
                    base_pc: base + 11,
                    target: hit_pc,
                    width: 4,
                });
            }
        }
        ti += 1;
    }
    let mut outline_runs = Vec::new();
    let mut ri = 0;
    while ri < raw_runs.len() {
        let (rs, ref ends, call_cnt, flags, ref rsps) = raw_runs[ri];
        let new_start = positions.remap(rs);
        if new_start >= min_outline_pc && !ends.is_empty() {
            let new_end = positions.remap(ends[ends.len() - 1]);
            let total_bytes = new_end - new_start;
            let is_tail = (flags & super::native::x64_outline::FLAG_TAIL) != 0;
            let min_bytes = if is_tail { 6 } else { 7 };
            if total_bytes >= min_bytes && total_bytes <= u32::from(u16::MAX) {
                let mut rel_ends = Vec::with_capacity(ends.len());
                let mut k = 0;
                while k < ends.len() {
                    rel_ends.push((positions.remap(ends[k]) - new_start) as u16);
                    k += 1;
                }
                let mut rel_rsps = Vec::with_capacity(rsps.len());
                k = 0;
                while k < rsps.len() {
                    let (pos, w) = rsps[k];
                    rel_rsps.push(((positions.remap(pos) - new_start) as u16, w));
                    k += 1;
                }
                outline_runs.push(super::OutlineRun {
                    start: new_start,
                    insn_ends: rel_ends,
                    call_end_count: call_cnt,
                    flags,
                    rsp_disps: rel_rsps,
                });
            }
        }
        ri += 1;
    }
    let raw_hot_end = raw_hot_fixups.unwrap_or(st.func_fixups.len());
    let hot_fixup_count = super::native::collect_fixups(
        st.func_fixups,
        raw_hot_end,
        &mut p.func_fixups,
        &mut p.relocs,
        RelocKind::X86PcRel32,
        -4,
    );
    let outline = if outline_runs.is_empty() {
        super::OutlineInfo {
            runs: Vec::new(),
            patches: Vec::new(),
            has_hot_loop,
            hot_fixup_count,
        }
    } else {
        super::OutlineInfo {
            runs: outline_runs,
            patches: outline_patches,
            has_hot_loop,
            hot_fixup_count,
        }
    };
    for req in st.relocs {
        let (offset, symbol, kind) = match req {
            RelocReq::RtCall { pos, sym } => {
                (pos, String::from(rt_sym_name(sym)), RelocKind::X86PcRel32)
            }
            RelocReq::GrowStack { pos } => (
                pos,
                String::from(crate::abi::SYM_GROW_STACK),
                RelocKind::X86PcRel32,
            ),
            RelocReq::SymLit { pos, sym } => (pos, sym_ref_name(prog, sym), RelocKind::X86Pc32),
        };
        p.relocs.push(Relocation {
            offset: positions.remap(offset),
            symbol,
            kind,
            addend: -4,
        });
    }
    p.sym_fixups.extend(st.sym_fixups);
    Ok((
        FuncLayout {
            start,
            len: p.e.buf.len() as u32 - start,
            safepoint_pcs: st.sp_pcs,
        },
        outline,
    ))
}

fn emit_switch_table(
    e: &mut X86Emitter,
    relocs: &mut Vec<Relocation>,
    base: u8,
    table: &crate::mach::JumpTable,
) -> u32 {
    match table.kind {
        crate::mach::SwitchTableKind::Dense => emit_jump_table(e, base, table.targets.len()),
        _ => super::native::switch_stubs::emit_x64_site(e, relocs, table),
    }
}

fn emit_jump_table(e: &mut X86Emitter, base: u8, size: usize) -> u32 {
    let index = crate::mach::reg_info(Target::LinuxX86_64).s0;
    let lea = e.lea_rip(base);
    // movsxd index, [base + 4*index]
    e.rex(true, index, index, base, false);
    e.b(0x63);
    e.b(((index & 7) << 3) | 4);
    e.b(0x80 | ((index & 7) << 3) | (base & 7));
    e.alu_rr(AluOp::Add, base, index);
    e.op_rr(false, &[0xFF], 4, base, false);
    e.ud2();
    let start = e.buf.len().next_multiple_of(4);
    e.buf.resize(start + 4 * size, 0);
    patch_u32(&mut e.buf, lea, (start - (lea + 4)) as u32);
    start as u32
}

/// `uint64_t beamc_cabi__m__f__a(ProcessCtx *ctx, uint64_t a0, ...)`: saves callee-saved
/// registers, installs the pinned registers from `ctx`, calls the BEAM function, stores the
/// extra return values to `ctx->x_regs[1..]` and the pinned state back into `ctx`.
fn encode_wrapper(p: &mut Prog, fi: usize, f: &PhysMachFunction) -> (u32, u32) {
    while p.e.buf.len() % 16 != 0 {
        p.e.buf.push(0xCC);
    }
    let start = p.e.buf.len() as u32;
    let saved = [RBX, RBP, R12, R13, R14, R15];
    let mut i = 0;
    while i < saved.len() {
        p.e.push_reg(saved[i]);
        i += 1;
    }
    p.e.alu_ri(AluOp::Sub, RSP, 8);
    p.e.mov_rr(R15, RDI);
    p.e.load(R14, R15, CTX_OFF_REDS_LEFT);
    p.e.load(R13, R15, CTX_OFF_HEAP_TOP);
    let c_args = [RSI, RDX, RCX, R8, R9];
    i = 0;
    while i < f.nparams as usize {
        p.e.mov_rr(X86_ARGS[i], c_args[i]);
        i += 1;
    }
    let pos = p.e.call32();
    p.func_fixups.push(FuncFixup {
        pos: pos as u32,
        func: fi as u32,
    });
    i = 1;
    while i < f.nrets as usize {
        p.e.store(X86_RETS[i], R15, CTX_OFF_X_REGS + 8 * (i as i32));
        i += 1;
    }
    p.e.store(R14, R15, CTX_OFF_REDS_LEFT);
    p.e.store(R13, R15, CTX_OFF_HEAP_TOP);
    p.e.alu_ri(AluOp::Add, RSP, 8);
    i = saved.len();
    while i > 0 {
        i -= 1;
        p.e.pop_reg(saved[i]);
    }
    p.e.ret();
    (start, p.e.buf.len() as u32 - start)
}

/// x-entry: load the BEAM-ABI arguments from `ctx.x_regs` and jump to the function.
fn encode_xentry(p: &mut Prog, fi: usize, f: &PhysMachFunction) -> (u32, u32) {
    let start = p.e.buf.len() as u32;
    let n = f.nparams as usize;
    let nreg = X86_ARGS.len();
    let mut i = 0;
    while i < n && i < nreg {
        p.e.load(X86_ARGS[i], R15, CTX_OFF_X_REGS + 8 * (i as i32));
        i += 1;
    }
    // x[i] -> internal parameter slot x[i - nreg] (ascending, so every source is read before
    // it is overwritten); x[16..] live in `ctx.x_extra` (F2), addressed through R11.
    while i < n {
        if i < CTX_X_REG_COUNT {
            p.e.load(R10, R15, CTX_OFF_X_REGS + 8 * (i as i32));
        } else {
            p.e.load(R11, R15, CTX_OFF_X_EXTRA);
            p.e.load(R10, R11, 8 * ((i - CTX_X_REG_COUNT) as i32));
        }
        let j = i - nreg;
        if j < CTX_X_REG_COUNT {
            p.e.store(R10, R15, CTX_OFF_X_REGS + 8 * (j as i32));
        } else {
            p.e.load(R11, R15, CTX_OFF_X_EXTRA);
            p.e.store(R10, R11, 8 * ((j - CTX_X_REG_COUNT) as i32));
        }
        i += 1;
    }
    let pos = p.e.jmp32();
    p.func_fixups.push(FuncFixup {
        pos: pos as u32,
        func: fi as u32,
    });
    (start, p.e.buf.len() as u32 - start)
}

/// `beamc_xret`: BEAM-ABI return of `ctx.x_regs[0]`.
fn encode_xret(p: &mut Prog) -> (u32, u32) {
    while p.e.buf.len() % 16 != 0 {
        p.e.buf.push(0xCC);
    }
    let start = p.e.buf.len() as u32;
    p.e.load(RAX, R15, CTX_OFF_X_REGS);
    p.e.ret();
    (start, p.e.buf.len() as u32 - start)
}

pub fn encode(prog: &PhysMachProgram) -> Result<CompiledProgram, CompileError> {
    let ctx = crate::encode::encode_context(prog)?;
    let target = Target::LinuxX86_64;
    let mut codes = Vec::with_capacity(prog.functions.len());
    let mut i = 0;
    while i < prog.functions.len() {
        codes.push(crate::encode::encode_function_code(prog, &ctx, i, target)?);
        i += 1;
    }
    super::assemble_program(prog, ctx, target, codes)
}

/// One function on its own (see `crate::encode::FuncCode`).
pub fn encode_function_code(
    prog: &PhysMachProgram,
    fi: usize,
) -> Result<FuncCode, CompileError> {
    let mut p = Prog {
        e: X86Emitter::new(),
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        sym_fixups: Vec::new(),
        prim_fixups: Vec::new(),
    };
    let (layout, outline) = encode_function(&mut p, prog, fi, &prog.functions[fi])?;
    let align = super::function_alignment(&prog.functions[fi], fi, Target::LinuxX86_64, 1) as u8;
    Ok(FuncCode {
        text: p.e.buf,
        relocs: p.relocs,
        func_fixups: p.func_fixups,
        prim_fixups: p.prim_fixups,
        sym_fixups: p.sym_fixups,
        layout,
        meta: crate::encode::empty_meta(),
        align,
        outline,
    })
}

/// Lay out the functions' code, then emit wrappers, x-entries, `beamc_xret` and the tables.
pub(super) fn assemble_code(
    prog: &PhysMachProgram,
    codes: Vec<FuncCode>,
    prims: super::PrimTable,
) -> Result<CompiledProgram, CompileError> {
    assemble_code_with_entries(prog, codes, prims, true, None)
}

pub(super) fn assemble_code_with_entries(
    prog: &PhysMachProgram,
    mut codes: Vec<FuncCode>,
    prims: super::PrimTable,
    emit_cabi_wrappers: bool,
    needed_xentries: Option<&[bool]>,
) -> Result<CompiledProgram, CompileError> {
    let outline_pool = super::native::x64_outline::outline_program(&mut codes)?;
    let text_order = super::compute_text_order(&codes, prog);
    let a = super::assemble_functions_ordered(codes, [0xCC, 0xCC, 0xCC, 0xCC], &text_order);
    let layouts = a.layouts;
    let metas = a.metas;
    let mut e = X86Emitter::new();
    e.buf = a.text;
    let mut p = Prog {
        e,
        relocs: a.relocs,
        func_fixups: a.func_fixups,
        sym_fixups: a.sym_fixups,
        prim_fixups: Vec::new(),
    };
    let mut i;
    let exp = super::export_index(prog.functions.len(), &prog.exports);
    let mut wrappers = Vec::new();
    i = 0;
    while emit_cabi_wrappers && i < prog.functions.len() {
        let f = &prog.functions[i];
        if exp[i] != u32::MAX && f.nparams <= 5 && f.nrets <= 6 {
            let (s, l) = encode_wrapper(&mut p, i, f);
            wrappers.push((i, s, l));
        }
        i += 1;
    }
    let mut xentries = Vec::new();
    let mut xpos: Vec<u32> = Vec::new();
    xpos.resize(prog.functions.len(), u32::MAX);
    i = 0;
    while i < prog.functions.len() {
        let f = &prog.functions[i];
        if (f.nparams as usize) < CTX_X_MAX_ARGS
            && needed_xentries.is_none_or(|needed| needed[i])
        {
            let (s, l) = encode_xentry(&mut p, i, f);
            xpos[i] = s;
            xentries.push((i, s, l));
        }
        i += 1;
    }
    let xret = encode_xret(&mut p);
    super::native::cold_copies::resolve(&mut p.e, &mut p.relocs)?;
    super::native::x64_setup::resolve(&mut p.e, &mut p.relocs, &prims)?;
    super::native::switch_stubs::resolve_x64(&mut p.e, &mut p.relocs)?;
    super::native::x64_outline::emit_pool(&mut p.e, &layouts, outline_pool)?;
    let mut bad = false;
    i = 0;
    while i < p.func_fixups.len() {
        let fx = p.func_fixups[i];
        if (fx.func as usize) < layouts.len() {
            let t = layouts[fx.func as usize].start;
            patch_u32(&mut p.e.buf, fx.pos as usize, t.wrapping_sub(fx.pos + 4));
        } else {
            bad = true;
        }
        i += 1;
    }
    i = 0;
    while i < p.sym_fixups.len() {
        let (pos, r) = p.sym_fixups[i];
        let t = match r {
            SymRef::XEntry(f) => {
                if (f as usize) < xpos.len() {
                    xpos[f as usize]
                } else {
                    u32::MAX
                }
            }
            SymRef::XRet => xret.0,
            SymRef::Literal(_) => u32::MAX,
        };
        if t == u32::MAX {
            bad = true;
        } else {
            patch_u32(&mut p.e.buf, pos as usize, t.wrapping_sub(pos + 4));
        }
        i += 1;
    }
    if bad {
        return Err(enc_err(
            "x86-64: call to unknown function or missing x-entry",
        ));
    }
    finish_program(
        prog,
        prims,
        Target::LinuxX86_64,
        p.e.buf,
        p.relocs,
        &layouts,
        &wrappers,
        &xentries,
        xret,
        metas,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::{PhysMachFunction, PhysMachProgram, RegAllocSource};
    use crate::ssa::FuncId;
    use crate::witness::FuncRegAllocWitness;

    #[test]
    fn cmp_ri_zero_and_rax_short_encoding() {
        let mut e = X86Emitter::new();
        e.cmp_ri(RAX, 0);
        assert_eq!(e.buf, [0x48, 0x85, 0xC0], "cmp rax, 0 -> 3B test rax, rax");
        e.buf.clear();
        e.cmp_ri(RAX, 0x1234_5678);
        assert_eq!(
            e.buf,
            [0x48, 0x3D, 0x78, 0x56, 0x34, 0x12],
            "cmp rax, imm32 -> 6B short form"
        );
        e.buf.clear();
        e.cmp_ri(1, 0x1234_5678);
        assert_eq!(
            e.buf,
            [0x48, 0x81, 0xF9, 0x78, 0x56, 0x34, 0x12],
            "cmp rcx, imm32 -> 7B ModRM form"
        );
        e.buf.clear();
        e.alu_ri(AluOp::And, 2, 0x3F);
        assert_eq!(e.buf, [0x83, 0xE2, 0x3F], "and rdx, 0x3F -> 3B and edx, 0x3F");
        e.buf.clear();
        e.alu_ri(AluOp::And, RAX, 0x1234_5678);
        assert_eq!(
            e.buf,
            [0x25, 0x78, 0x56, 0x34, 0x12],
            "and rax, +imm32 -> 5B and eax, imm32"
        );
        // Verify 2-op [And(0..=127), CmpRI(0..=127)] tag-check pair emits 6B instead of 8B.
        let mut st = OpsState {
            labels: Vec::new(),
            fix_pos: Vec::new(),
            fix_label: Vec::new(),
            sp_pcs: Vec::new(),
            relocs: Vec::new(),
            func_fixups: Vec::new(),
            sym_fixups: Vec::new(),
            saved_csr_mask: 0,
            bad: false,
        };
        let ops = [
            MachOp::AluRI { op: AluOp::And, dst: 2, imm: 0x3F },
            MachOp::CmpRI { a: 2, imm: 0x0B },
        ];
        e.buf.clear();
        let consumed = emit_op(&mut e, &mut st, &ops, 0, 0);
        assert_eq!(consumed, 2);
        assert_eq!(e.buf, [0x83, 0xE2, 0x3F, 0x83, 0xFA, 0x0B]);
    }

    #[test]
    fn call_outliner_rejects_rsp_value_operands_cmprr_and_divrem() {
        // Verify classifier rejects RSP-valued Store, CmpRR with RSP, and DivRem,
        // while admitting `[rsp + 16]` load with non-RSP dst.
        let store_rsp = MachOp::Store {
            src: RSP,
            base: RDI,
            off: 0,
        };
        let cmp_rsp = MachOp::CmpRR { a: RSP, b: RAX };
        let div_rem = MachOp::DivRem { rem: false };
        let ok_rsp_load = MachOp::Load {
            dst: RAX,
            base: RSP,
            off: 16,
        };
        assert_eq!(classify_call_outline_op(&store_rsp), CallOutlineClass::Forbidden);
        assert_eq!(classify_call_outline_op(&cmp_rsp), CallOutlineClass::Forbidden);
        assert_eq!(classify_call_outline_op(&div_rem), CallOutlineClass::Forbidden);
        assert_eq!(
            classify_call_outline_op(&ok_rsp_load),
            CallOutlineClass::RspShift(1)
        );

        // End-to-end encode + outline: 4 functions with identical non-tail snippets
        // containing `Store { src: RSP, base: RDI, off: 0 }`, `CmpRR { a: RSP, b: RAX }`,
        // and `DivRem { rem: false }` must NOT be call-outlined into any `call rel32` stub.
        let make_fn = |id: u32| PhysMachFunction {
            id: FuncId(id),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            nparams: 1,
            nrets: 1,
            frame_size: 32,
            saved_csr_mask: 0,
            num_labels: 0,
            ops: alloc::vec![
                MachOp::Store {
                    src: RSP,
                    base: RDI,
                    off: 0,
                },
                MachOp::CmpRR { a: RSP, b: RAX },
                MachOp::DivRem { rem: false },
                MachOp::Store {
                    src: RSP,
                    base: RDI,
                    off: 8,
                },
                MachOp::CmpRR { a: RAX, b: RSP },
                MachOp::Ret,
            ],
            jump_tables: Vec::new(),
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness {
                func: FuncId(id),
                frame_size: 32,
                assignments: Vec::new(),
            },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        };

        let prog = PhysMachProgram {
            atom_table: alloc::vec![String::from("m"), String::from("f")],
            functions: alloc::vec![make_fn(0), make_fn(1), make_fn(2), make_fn(3)],
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        let mut codes: Vec<super::super::FuncCode> = (0..prog.functions.len())
            .map(|fi| encode_function_code(&prog, fi).expect("encode"))
            .collect();
        // None of the forbidden ops may appear in any call-eligible run.
        for c in &codes {
            for r in &c.outline.runs {
                assert_eq!(r.call_end_count, 0, "forbidden RSP/DivRem op entered call run");
            }
        }
        let pool = super::super::native::x64_outline::outline_program(&mut codes).expect("outline");
        assert!(
            !pool.has_call_stub(),
            "forbidden RSP/DivRem ops must never produce a call stub"
        );
    }

    #[test]
    fn jump_table_backedge_marks_hot_loop_and_protects_one_hop_callee() {
        use crate::mach::{AluOp, JumpTable, MachSafepoint};

        // Function 0: tight hot loop formed SOLELY by a Dense JumpTable backedge (label 1 -> label 0),
        // calling leaf function 1 on every iteration (no Jmp/Jcc backedges, no >=7B outlineable runs).
        let caller = PhysMachFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            nparams: 1,
            nrets: 1,
            frame_size: 32,
            saved_csr_mask: 0,
            num_labels: 3,
            ops: alloc::vec![
                MachOp::Label(0),
                MachOp::CallFunc { func: 1, safepoint: 0 },
                MachOp::Label(1),
                MachOp::TailJmpInd { reg: RAX },
                MachOp::Label(2),
                MachOp::Ret,
            ],
            jump_tables: alloc::vec![JumpTable::dense(1, alloc::vec![0, 2])],
            safepoints: alloc::vec![MachSafepoint {
                roots: Vec::new(),
                line: 1,
            }],
            regalloc: FuncRegAllocWitness {
                func: FuncId(0),
                frame_size: 32,
                assignments: Vec::new(),
            },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        };

        // Leaf functions 1..=4 share an identical 18-byte hot sequence (3 x 6B AluRI).
        // Only function 1 is a 1-hop hot callee of caller 0; functions 2, 3, 4 are unprotected.
        let make_leaf = |id: u32| PhysMachFunction {
            id: FuncId(id),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            nparams: 1,
            nrets: 1,
            frame_size: 0,
            saved_csr_mask: 0,
            num_labels: 0,
            ops: alloc::vec![
                MachOp::AluRI {
                    op: AluOp::Add,
                    dst: RAX,
                    imm: 0x112233,
                },
                MachOp::AluRI {
                    op: AluOp::Add,
                    dst: RCX,
                    imm: 0x445566,
                },
                MachOp::AluRI {
                    op: AluOp::Add,
                    dst: RDX,
                    imm: 0x778899,
                },
                MachOp::MovRI {
                    dst: RAX,
                    imm: u64::from(id),
                },
                MachOp::Ret,
            ],
            jump_tables: Vec::new(),
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness {
                func: FuncId(id),
                frame_size: 0,
                assignments: Vec::new(),
            },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        };

        let prog = PhysMachProgram {
            atom_table: alloc::vec![String::from("m"), String::from("f")],
            functions: alloc::vec![
                caller,
                make_leaf(1),
                make_leaf(2),
                make_leaf(3),
                make_leaf(4),
            ],
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        let mut codes: Vec<super::super::FuncCode> = (0..prog.functions.len())
            .map(|fi| encode_function_code(&prog, fi).expect("encode"))
            .collect();
        assert!(
            codes[0].outline.has_hot_loop,
            "JumpTable backedge must set OutlineInfo::has_hot_loop"
        );
        let leaf1_orig = codes[1].text.clone();
        let leaf2_orig_len = codes[2].text.len();

        let pool = super::super::native::x64_outline::outline_program(&mut codes).expect("outline");
        assert!(pool.has_call_stub(), "unprotected leaves 2..=4 should outline");
        assert_eq!(
            codes[1].text, leaf1_orig,
            "1-hop hot callee of JumpTable-loop caller must not have hot body outlined"
        );
        assert!(
            codes[2].text.len() < leaf2_orig_len,
            "unprotected leaf 2 should shrink via call-outlining"
        );
    }
}
