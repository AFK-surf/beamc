//! Pure Rust AArch64 (Linux AAPCS64 & macOS Darwin AAPCS64) machine code encoder.
//!
//! Fixed 32-bit instruction words: `movz/movk/movn`, `add/adds/sub/subs` (immediate, shifted and
//! extended register), logical immediates (`and/orr/eor` bitmask encoding), `madd/msub/smulh/sdiv`,
//! `ubfm/sbfm` shifts, `csinc` (cset), `b/bl/b.cond/ret/brk`, `ldr/str` (unsigned offset, unscaled,
//! register offset), `stp/ldp`, `adr/adrp`. `x18` (Darwin platform register), `x29` and `x30`
//! are never allocated; `x16` is the encoder's private scratch register.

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
    enc_err, finish_program, sym_ref_name, CompiledProgram, FuncCode,
    FuncFixup, FuncLayout, RelocKind, Relocation,
};
use crate::mach::{
    rt_sym_name, AluOp, Cond, FloatBin, MachOp, PhysMachFunction, PhysMachProgram, RtSym, ShiftOp,
    SymRef, A64_ARGS, FPR_BASE,
};
use crate::{CompileError, Target};
use alloc::string::String;
use alloc::vec::Vec;

pub const XZR: u8 = 31;
pub const SP: u8 = 31;
pub const IP0: u8 = 16;
pub const S0: u8 = 17;
pub const S1: u8 = 15;
pub const CTX: u8 = 28;
pub const REDS: u8 = 27;
pub const HEAP: u8 = 26;
pub const LR: u8 = 30;
pub const FP: u8 = 29;
/// FP scratch registers (`d30`, `d31`; caller-saved, never allocated). Selection numbers FP
/// registers `FPR_BASE + n`; the instruction constructors keep the low 5 bits.
pub const D_FS0: u8 = 30;
pub const D_FS1: u8 = 31;

pub fn cond_code(c: Cond) -> u32 {
    match c {
        Cond::Eq => 0,
        Cond::Ne | Cond::MulOvf => 1,
        Cond::Uge => 2,
        Cond::Ult => 3,
        Cond::Ovf => 6,
        Cond::NoOvf => 7,
        Cond::Ugt => 8,
        Cond::Ule => 9,
        Cond::Ge => 10,
        Cond::Lt => 11,
        Cond::Gt => 12,
        Cond::Le => 13,
        Cond::Unord => 6,
        Cond::Ord => 7,
    }
}

fn r(x: u8) -> u32 {
    (x as u32) & 31
}

// --- Instruction word constructors (public for bit-level encoding tests). ---

pub fn movz(d: u8, imm16: u32, hw: u32) -> u32 {
    0xD280_0000 | (hw << 21) | ((imm16 & 0xFFFF) << 5) | r(d)
}
pub fn movn(d: u8, imm16: u32, hw: u32) -> u32 {
    0x9280_0000 | (hw << 21) | ((imm16 & 0xFFFF) << 5) | r(d)
}
pub fn movk(d: u8, imm16: u32, hw: u32) -> u32 {
    0xF280_0000 | (hw << 21) | ((imm16 & 0xFFFF) << 5) | r(d)
}
/// `add/adds/sub/subs Xd|SP, Xn|SP, #imm12{, lsl #12}`.
pub fn addsub_imm(sub: bool, flags: bool, d: u8, n: u8, imm12: u32, lsl12: bool) -> u32 {
    let base = match (sub, flags) {
        (false, false) => 0x9100_0000,
        (false, true) => 0xB100_0000,
        (true, false) => 0xD100_0000,
        (true, true) => 0xF100_0000,
    };
    base | (if lsl12 { 1 << 22 } else { 0 }) | ((imm12 & 0xFFF) << 10) | (r(n) << 5) | r(d)
}
/// Shifted-register form; `shift`: 0 = LSL, 1 = LSR, 2 = ASR.
pub fn addsub_reg(sub: bool, flags: bool, d: u8, n: u8, m: u8, shift: u32, amount: u32) -> u32 {
    let base = match (sub, flags) {
        (false, false) => 0x8B00_0000,
        (false, true) => 0xAB00_0000,
        (true, false) => 0xCB00_0000,
        (true, true) => 0xEB00_0000,
    };
    base | (shift << 22) | (r(m) << 16) | ((amount & 63) << 10) | (r(n) << 5) | r(d)
}
/// `add Xd|SP, Xn|SP, Xm, uxtx` (extended-register form, usable with SP).
pub fn add_ext(d: u8, n: u8, m: u8) -> u32 {
    0x8B20_6000 | (r(m) << 16) | (r(n) << 5) | r(d)
}
/// `opc`: 0 = AND, 1 = ORR, 2 = EOR, 3 = ANDS.
pub fn logic_reg(opc: u32, d: u8, n: u8, m: u8) -> u32 {
    0x8A00_0000 | (opc << 29) | (r(m) << 16) | (r(n) << 5) | r(d)
}
pub fn logic_imm_enc(opc: u32, d: u8, n: u8, bitmask: u32) -> u32 {
    0x9200_0000 | (opc << 29) | (bitmask << 10) | (r(n) << 5) | r(d)
}
pub fn madd(d: u8, n: u8, m: u8, a: u8) -> u32 {
    0x9B00_0000 | (r(m) << 16) | (r(a) << 10) | (r(n) << 5) | r(d)
}
pub fn msub(d: u8, n: u8, m: u8, a: u8) -> u32 {
    0x9B00_8000 | (r(m) << 16) | (r(a) << 10) | (r(n) << 5) | r(d)
}
pub fn smulh(d: u8, n: u8, m: u8) -> u32 {
    0x9B40_7C00 | (r(m) << 16) | (r(n) << 5) | r(d)
}
pub fn sdiv(d: u8, n: u8, m: u8) -> u32 {
    0x9AC0_0C00 | (r(m) << 16) | (r(n) << 5) | r(d)
}
pub fn ubfm(d: u8, n: u8, immr: u32, imms: u32) -> u32 {
    0xD340_0000 | ((immr & 63) << 16) | ((imms & 63) << 10) | (r(n) << 5) | r(d)
}
pub fn sbfm(d: u8, n: u8, immr: u32, imms: u32) -> u32 {
    0x9340_0000 | ((immr & 63) << 16) | ((imms & 63) << 10) | (r(n) << 5) | r(d)
}
/// `fmov Dd, Xn`.
pub fn fmov_d_x(d: u8, n: u8) -> u32 {
    0x9E67_0000 | (r(n) << 5) | r(d)
}
/// `fmov Xd, Dn`.
pub fn fmov_x_d(d: u8, n: u8) -> u32 {
    0x9E66_0000 | (r(n) << 5) | r(d)
}
/// `fmov Dd, Dn`.
pub fn fmov_d_d(d: u8, n: u8) -> u32 {
    0x1E60_4000 | (r(n) << 5) | r(d)
}
/// `fneg Dd, Dn`.
pub fn fneg(d: u8, n: u8) -> u32 {
    0x1E61_4000 | (r(n) << 5) | r(d)
}
/// `ldr Dt, [Xn, #off]` (`off` a multiple of 8 below 32768).
pub fn ldr_d_uimm(t: u8, n: u8, off: u32) -> u32 {
    0xFD40_0000 | (((off / 8) & 0xFFF) << 10) | (r(n) << 5) | r(t)
}
/// `str Dt, [Xn, #off]`.
pub fn str_d_uimm(t: u8, n: u8, off: u32) -> u32 {
    0xFD00_0000 | (((off / 8) & 0xFFF) << 10) | (r(n) << 5) | r(t)
}
/// `ldur Dt, [Xn, #simm9]`.
pub fn ldur_d(t: u8, n: u8, off: i32) -> u32 {
    0xFC40_0000 | (((off as u32) & 0x1FF) << 12) | (r(n) << 5) | r(t)
}
/// `stur Dt, [Xn, #simm9]`.
pub fn stur_d(t: u8, n: u8, off: i32) -> u32 {
    0xFC00_0000 | (((off as u32) & 0x1FF) << 12) | (r(n) << 5) | r(t)
}
/// `ldr Dt, [Xn, Xm]`.
pub fn ldr_d_reg(t: u8, n: u8, m: u8) -> u32 {
    0xFC60_6800 | (r(m) << 16) | (r(n) << 5) | r(t)
}
/// `str Dt, [Xn, Xm]`.
pub fn str_d_reg(t: u8, n: u8, m: u8) -> u32 {
    0xFC20_6800 | (r(m) << 16) | (r(n) << 5) | r(t)
}
/// `fadd` / `fsub` / `fmul` / `fdiv Dd, Dn, Dm`.
pub fn fp_dp2(op: FloatBin, d: u8, n: u8, m: u8) -> u32 {
    let opcode = match op {
        FloatBin::Mul => 0,
        FloatBin::Div => 1,
        FloatBin::Add => 2,
        FloatBin::Sub => 3,
    };
    0x1E60_0800 | (r(m) << 16) | (opcode << 12) | (r(n) << 5) | r(d)
}
/// `fsqrt Dd, Dn`.
pub fn fsqrt(d: u8, n: u8) -> u32 {
    0x1E61_C000 | (r(n) << 5) | r(d)
}
/// `fcmp Dn, Dm` (`a < b` clears C: `LO`; `a >= b` sets it: `HS`).
pub fn fcmp(n: u8, m: u8) -> u32 {
    0x1E60_2000 | (r(m) << 16) | (r(n) << 5)
}
/// `fcvtzs Xd, Dn` (truncating double -> signed 64-bit integer).
pub fn fcvtzs(d: u8, n: u8) -> u32 {
    0x9E78_0000 | (r(n) << 5) | r(d)
}
/// `scvtf Dd, Xn`.
pub fn scvtf(d: u8, n: u8) -> u32 {
    0x9E62_0000 | (r(n) << 5) | r(d)
}
/// `cset Xd, cond` = `csinc Xd, xzr, xzr, !cond`.
pub fn cset(d: u8, c: Cond) -> u32 {
    0x9A9F_07E0 | ((cond_code(c) ^ 1) << 12) | r(d)
}
pub fn b(off_words: i32) -> u32 {
    0x1400_0000 | ((off_words as u32) & 0x03FF_FFFF)
}
pub fn bl(off_words: i32) -> u32 {
    0x9400_0000 | ((off_words as u32) & 0x03FF_FFFF)
}
pub fn b_cond(c: Cond, off_words: i32) -> u32 {
    0x5400_0000 | (((off_words as u32) & 0x7FFFF) << 5) | cond_code(c)
}
pub const RET: u32 = 0xD65F_03C0;
pub const BRK0: u32 = 0xD420_0000;
pub const NOP: u32 = 0xD503_201F;
pub fn ldr_uimm(t: u8, n: u8, off: u32) -> u32 {
    0xF940_0000 | (((off / 8) & 0xFFF) << 10) | (r(n) << 5) | r(t)
}
pub fn str_uimm(t: u8, n: u8, off: u32) -> u32 {
    0xF900_0000 | (((off / 8) & 0xFFF) << 10) | (r(n) << 5) | r(t)
}
pub fn ldur(t: u8, n: u8, off: i32) -> u32 {
    0xF840_0000 | (((off as u32) & 0x1FF) << 12) | (r(n) << 5) | r(t)
}
pub fn stur(t: u8, n: u8, off: i32) -> u32 {
    0xF800_0000 | (((off as u32) & 0x1FF) << 12) | (r(n) << 5) | r(t)
}
pub fn ldr_reg(t: u8, n: u8, m: u8) -> u32 {
    0xF860_6800 | (r(m) << 16) | (r(n) << 5) | r(t)
}
/// Zero-extending register-offset loads `ldrb/ldrh/ldr w/ldr x t, [n, m]` by access size.
pub fn ldr_reg_sized(t: u8, n: u8, m: u8, size: u8) -> u32 {
    let base = match size {
        1 => 0x3860_6800,
        2 => 0x7860_6800,
        4 => 0xB860_6800,
        _ => 0xF860_6800,
    };
    base | (r(m) << 16) | (r(n) << 5) | r(t)
}
/// `rev wd, wn` (`wide == false`, upper half cleared) / `rev xd, xn`.
pub fn rev(d: u8, n: u8, wide: bool) -> u32 {
    (if wide { 0xDAC0_0C00 } else { 0x5AC0_0800 }) | (r(n) << 5) | r(d)
}
/// `ror xd, xn, #amt` (`extr xd, xn, xn, #amt`).
pub fn ror_imm(d: u8, n: u8, amt: u8) -> u32 {
    0x93C0_0000 | (r(n) << 16) | (((amt as u32) & 63) << 10) | (r(n) << 5) | r(d)
}
pub fn str_reg(t: u8, n: u8, m: u8) -> u32 {
    0xF820_6800 | (r(m) << 16) | (r(n) << 5) | r(t)
}
/// `stp t1, t2, [n, #off]!` (pre-index).
pub fn stp_pre(t1: u8, t2: u8, n: u8, off: i32) -> u32 {
    0xA980_0000 | ((((off / 8) as u32) & 0x7F) << 15) | (r(t2) << 10) | (r(n) << 5) | r(t1)
}
/// `stp t1, t2, [n, #off]` (signed offset).
pub fn stp_off(t1: u8, t2: u8, n: u8, off: i32) -> u32 {
    0xA900_0000 | ((((off / 8) as u32) & 0x7F) << 15) | (r(t2) << 10) | (r(n) << 5) | r(t1)
}
/// `ldp t1, t2, [n], #off` (post-index).
pub fn ldp_post(t1: u8, t2: u8, n: u8, off: i32) -> u32 {
    0xA8C0_0000 | ((((off / 8) as u32) & 0x7F) << 15) | (r(t2) << 10) | (r(n) << 5) | r(t1)
}
/// `ldp t1, t2, [n, #off]` (signed offset).
pub fn ldp_off(t1: u8, t2: u8, n: u8, off: i32) -> u32 {
    0xA940_0000 | ((((off / 8) as u32) & 0x7F) << 15) | (r(t2) << 10) | (r(n) << 5) | r(t1)
}
pub fn adr(d: u8, off: i32) -> u32 {
    let imm = off as u32;
    0x1000_0000 | ((imm & 3) << 29) | (((imm >> 2) & 0x7FFFF) << 5) | r(d)
}
pub fn adrp(d: u8, pages: i32) -> u32 {
    let imm = pages as u32;
    0x9000_0000 | ((imm & 3) << 29) | (((imm >> 2) & 0x7FFFF) << 5) | r(d)
}
/// `mov Xd, Xm` (`orr Xd, xzr, Xm`).
pub fn mov_reg(d: u8, m: u8) -> u32 {
    logic_reg(1, d, XZR, m)
}

fn is_mask(y: u64) -> bool {
    y != 0 && (y.wrapping_add(1) & y) == 0
}

fn is_shifted_mask(x: u64) -> bool {
    x != 0 && is_mask((x.wrapping_sub(1)) | x)
}

fn ctz(x: u64) -> u32 {
    let mut n = 0;
    let mut v = x;
    while n < 64 && (v & 1) == 0 {
        v >>= 1;
        n += 1;
    }
    n
}

fn cto(x: u64) -> u32 {
    let mut n = 0;
    let mut v = x;
    while n < 64 && (v & 1) == 1 {
        v >>= 1;
        n += 1;
    }
    n
}

fn clo(x: u64) -> u32 {
    let mut n = 0;
    let mut v = x;
    while n < 64 && (v >> 63) == 1 {
        v <<= 1;
        n += 1;
    }
    n
}

/// Arm `DecodeBitMasks(N, imms, immr)` for a 64-bit logical immediate `N:immr:imms` (13 bits):
/// the replicated, rotated run of ones it denotes, or `None` for a reserved encoding.
/// Straight-line (no loops), so that its Lean model is checked bit by bit against the Arm
/// pseudocode.
pub fn decode_bitmask(bm: u32) -> Option<u64> {
    let n = (bm >> 12) & 1;
    let immr = (bm >> 6) & 63;
    let imms = bm & 63;
    let l = (n << 6) | (!imms & 63);
    let esize: u32 = if l >= 64 {
        64
    } else if l >= 32 {
        32
    } else if l >= 16 {
        16
    } else if l >= 8 {
        8
    } else if l >= 4 {
        4
    } else if l >= 2 {
        2
    } else {
        0
    };
    if esize == 0 {
        return None;
    }
    let levels = esize - 1;
    let s = imms & levels;
    let r = immr & levels;
    if s == levels {
        return None;
    }
    // `Ones(s + 1)` rotated right by `r` within an `esize`-bit element.
    let welem: u64 = u64::MAX >> (63 - s);
    let emask: u64 = u64::MAX >> (64 - esize);
    let elem: u64 = ((welem >> r) | welem.wrapping_shl(esize - r)) & emask;
    // Replicate the element over 64 bits.
    let mut v = elem;
    if esize <= 32 {
        v |= v << esize;
    }
    if esize <= 16 {
        v |= v << (2 * esize);
    }
    if esize <= 8 {
        v |= v << (4 * esize);
    }
    if esize <= 4 {
        v |= v << (8 * esize);
    }
    if esize <= 2 {
        v |= v << (16 * esize);
    }
    Some(v)
}

/// Encode a 64-bit logical immediate as `N:immr:imms` (13 bits), if representable.
///
/// The candidate found by the search is validated with `decode_bitmask` before it is returned
/// (translation validation: a `Some(bm)` always decodes back to `imm`); the search arithmetic
/// wraps instead of panicking, so the function is total.
pub fn encode_bitmask(imm: u64) -> Option<u32> {
    if imm == 0 || imm == u64::MAX {
        return None;
    }
    let mut size: u32 = 64;
    let mut searching = true;
    while searching && size > 2 {
        let half = size / 2;
        let mask = 1u64.wrapping_shl(half).wrapping_sub(1);
        if (imm & mask) != (imm.wrapping_shr(half) & mask) {
            searching = false;
        } else {
            size = half;
        }
    }
    let mask: u64 = if size == 64 {
        u64::MAX
    } else {
        1u64.wrapping_shl(size).wrapping_sub(1)
    };
    let mut elt = imm & mask;
    let i: u32;
    let ones: u32;
    if is_shifted_mask(elt) {
        i = ctz(elt);
        ones = cto(elt.wrapping_shr(i));
    } else {
        elt |= !mask;
        if !is_shifted_mask(!elt) {
            return None;
        }
        let lead = clo(elt);
        i = 64u32.wrapping_sub(lead);
        ones = lead.wrapping_add(cto(elt)).wrapping_sub(64u32.wrapping_sub(size));
    }
    let immr = size.wrapping_sub(i) & size.wrapping_sub(1);
    let mut nimms: u32 = (!size.wrapping_sub(1)) << 1;
    nimms |= ones.wrapping_sub(1);
    let n = ((nimms >> 6) & 1) ^ 1;
    let bm = (n << 12) | (immr << 6) | (nimms & 0x3F);
    let valid = bm < 0x2000
        && match decode_bitmask(bm) {
            Some(v) => v == imm,
            None => false,
        };
    if valid {
        Some(bm)
    } else {
        None
    }
}

/// Index of the highest 16-bit halfword of `imm` that differs from `v` (0 if there is none).
fn last_hw_not(imm: u64, v: u64) -> u32 {
    let mut hw: u32 = 3;
    while hw > 0 && ((imm >> (16 * hw)) & 0xFFFF) == v {
        hw -= 1;
    }
    hw
}

/// Raw AArch64 instruction emitter.
pub struct A64Emitter {
    pub buf: Vec<u8>,
}

impl A64Emitter {
    pub fn new() -> Self {
        A64Emitter { buf: Vec::new() }
    }

    pub fn pos(&self) -> u32 {
        self.buf.len() as u32
    }

    pub fn w(&mut self, word: u32) {
        let mut i = 0;
        while i < 4 {
            self.buf.push(((word >> (8 * i)) & 0xFF) as u8);
            i += 1;
        }
    }

    pub fn read(&self, pos: u32) -> u32 {
        crate::encode::read_u32(&self.buf, pos as usize)
    }

    pub fn patch(&mut self, pos: u32, word: u32) {
        crate::encode::patch_u32(&mut self.buf, pos as usize, word);
    }

    pub fn mov_imm(&mut self, d: u8, imm: u64) {
        let mut zero_hw = 0;
        let mut ones_hw = 0;
        let mut h = 0;
        while h < 4 {
            let part = (imm >> (16 * h)) & 0xFFFF;
            if part == 0 {
                zero_hw += 1;
            }
            if part == 0xFFFF {
                ones_hw += 1;
            }
            h += 1;
        }
        if zero_hw >= 3 {
            // movz of the single (or no) non-zero halfword.
            let chosen = last_hw_not(imm, 0);
            self.w(movz(d, ((imm >> (16 * chosen)) & 0xFFFF) as u32, chosen));
        } else if ones_hw >= 3 {
            let chosen = last_hw_not(imm, 0xFFFF);
            self.w(movn(d, ((!imm >> (16 * chosen)) & 0xFFFF) as u32, chosen));
        } else if let Some(bm) = encode_bitmask(imm) {
            self.w(logic_imm_enc(1, d, XZR, bm));
        } else {
            let inverted = ones_hw > zero_hw;
            let skip: u64 = if inverted { 0xFFFF } else { 0 };
            let mut first = true;
            let mut hw = 0;
            while hw < 4 {
                let part = (imm >> (16 * hw)) & 0xFFFF;
                if part != skip {
                    if first {
                        if inverted {
                            self.w(movn(d, (!part & 0xFFFF) as u32, hw as u32));
                        } else {
                            self.w(movz(d, part as u32, hw as u32));
                        }
                        first = false;
                    } else {
                        self.w(movk(d, part as u32, hw as u32));
                    }
                }
                hw += 1;
            }
        }
    }

    /// 64-bit load into `t` (a GPR, or an FP register `FPR_BASE + n` as `ldr Dn`).
    pub fn load(&mut self, t: u8, n: u8, off: i32) {
        if t >= FPR_BASE {
            if off >= 0 && off % 8 == 0 && off / 8 < 4096 {
                self.w(ldr_d_uimm(t, n, off as u32));
            } else if off >= -256 && off <= 255 {
                self.w(ldur_d(t, n, off));
            } else {
                self.mov_imm(IP0, off as i64 as u64);
                self.w(ldr_d_reg(t, n, IP0));
            }
        } else if off >= 0 && off % 8 == 0 && off / 8 < 4096 {
            self.w(ldr_uimm(t, n, off as u32));
        } else if off >= -256 && off <= 255 {
            self.w(ldur(t, n, off));
        } else {
            self.mov_imm(IP0, off as i64 as u64);
            self.w(ldr_reg(t, n, IP0));
        }
    }

    /// 64-bit store of `t` (a GPR, or an FP register `FPR_BASE + n` as `str Dn`).
    pub fn store(&mut self, t: u8, n: u8, off: i32) {
        if t >= FPR_BASE {
            if off >= 0 && off % 8 == 0 && off / 8 < 4096 {
                self.w(str_d_uimm(t, n, off as u32));
            } else if off >= -256 && off <= 255 {
                self.w(stur_d(t, n, off));
            } else {
                self.mov_imm(IP0, off as i64 as u64);
                self.w(str_d_reg(t, n, IP0));
            }
        } else if off >= 0 && off % 8 == 0 && off / 8 < 4096 {
            self.w(str_uimm(t, n, off as u32));
        } else if off >= -256 && off <= 255 {
            self.w(stur(t, n, off));
        } else {
            self.mov_imm(IP0, off as i64 as u64);
            self.w(str_reg(t, n, IP0));
        }
    }

    /// `d = n + off` without touching flags; `n` may be SP.
    pub fn lea(&mut self, d: u8, n: u8, off: i32) {
        if off >= 0 && off < 4096 {
            self.w(addsub_imm(false, false, d, n, off as u32, false));
        } else if off < 0 && off > -4096 {
            self.w(addsub_imm(true, false, d, n, (-off) as u32, false));
        } else if off > 0 && off < (1 << 24) {
            self.w(addsub_imm(false, false, d, n, (off as u32) >> 12, true));
            if (off & 0xFFF) != 0 {
                self.w(addsub_imm(false, false, d, d, (off as u32) & 0xFFF, false));
            }
        } else if off < 0 && off > -(1 << 24) {
            let m = (-off) as u32;
            self.w(addsub_imm(true, false, d, n, m >> 12, true));
            if (m & 0xFFF) != 0 {
                self.w(addsub_imm(true, false, d, d, m & 0xFFF, false));
            }
        } else {
            self.mov_imm(IP0, off as i64 as u64);
            self.w(add_ext(d, n, IP0));
        }
    }

    /// `sp = sp - frame` / `sp = sp + frame`.
    pub fn sp_adjust(&mut self, sub: bool, frame: u32) {
        if frame >= 4096 {
            self.w(addsub_imm(sub, false, SP, SP, frame >> 12, true));
        }
        if (frame & 0xFFF) != 0 || frame == 0 {
            self.w(addsub_imm(sub, false, SP, SP, frame & 0xFFF, false));
        }
    }

    pub fn alu_rr(&mut self, op: AluOp, d: u8, m: u8) {
        self.alu_rr3(op, d, d, m);
    }

    /// Three-address `d = n op m` (`adds`/`subs` set the flags exactly as the two-address
    /// form `d = d op m` would when `n` holds `d`'s old value).
    pub fn alu_rr3(&mut self, op: AluOp, d: u8, n: u8, m: u8) {
        match op {
            AluOp::Add => self.w(addsub_reg(false, true, d, n, m, 0, 0)),
            AluOp::Sub => self.w(addsub_reg(true, true, d, n, m, 0, 0)),
            AluOp::And => self.w(logic_reg(0, d, n, m)),
            AluOp::Or => self.w(logic_reg(1, d, n, m)),
            AluOp::Xor => self.w(logic_reg(2, d, n, m)),
            AluOp::Mul => self.w(madd(d, n, m, XZR)),
        }
    }

    pub fn alu_ri(&mut self, op: AluOp, d: u8, imm: i32) {
        self.alu_ri3(op, d, d, imm);
    }

    /// Three-address `d = n op imm` (see `alu_rr3`); `d` and `n` are never SP here.
    pub fn alu_ri3(&mut self, op: AluOp, d: u8, n: u8, imm: i32) {
        match op {
            AluOp::Add | AluOp::Sub => {
                let sub = match op {
                    AluOp::Sub => true,
                    _ => false,
                };
                if imm >= 0 && imm < 4096 {
                    self.w(addsub_imm(sub, true, d, n, imm as u32, false));
                } else if imm < 0 && imm > -4096 {
                    self.w(addsub_imm(!sub, true, d, n, (-imm) as u32, false));
                } else {
                    self.mov_imm(IP0, imm as i64 as u64);
                    self.w(addsub_reg(sub, true, d, n, IP0, 0, 0));
                }
            }
            AluOp::And | AluOp::Or | AluOp::Xor => {
                let opc = match op {
                    AluOp::And => 0,
                    AluOp::Or => 1,
                    _ => 2,
                };
                let v = imm as i64 as u64;
                match encode_bitmask(v) {
                    Some(bm) => self.w(logic_imm_enc(opc, d, n, bm)),
                    None => {
                        self.mov_imm(IP0, v);
                        self.w(logic_reg(opc, d, n, IP0));
                    }
                }
            }
            AluOp::Mul => {
                self.mov_imm(IP0, imm as i64 as u64);
                self.w(madd(d, n, IP0, XZR));
            }
        }
    }

    pub fn cmp_ri(&mut self, a: u8, imm: i32) {
        if imm >= 0 && imm < 4096 {
            self.w(addsub_imm(true, true, XZR, a, imm as u32, false));
        } else if imm < 0 && imm > -4096 {
            self.w(addsub_imm(false, true, XZR, a, (-imm) as u32, false));
        } else {
            self.mov_imm(IP0, imm as i64 as u64);
            self.w(addsub_reg(true, true, XZR, a, IP0, 0, 0));
        }
    }

    pub fn shift(&mut self, op: ShiftOp, d: u8, amt: u8) {
        self.shift3(op, d, d, amt);
    }

    /// Three-address `d = n shift amt` (`lsl`/`lsr`/`asr` immediate).
    pub fn shift3(&mut self, op: ShiftOp, d: u8, n: u8, amt: u8) {
        let s = (amt as u32) & 63;
        match op {
            ShiftOp::Shl => self.w(ubfm(d, n, (64 - s) & 63, 63 - s)),
            ShiftOp::Shr => self.w(ubfm(d, n, s, 63)),
            ShiftOp::Sar => self.w(sbfm(d, n, s, 63)),
        }
    }

    /// AArch64 is three-address: `MovRR { d, a }` immediately followed by a two-address ALU /
    /// shift op on `d` (`d = d op x`) is one instruction `d = a op x`. Returns whether `next`
    /// was fused (and emitted). Not fused: SP/XZR operands (register 31 means XZR in `mov`
    /// but SP in `add #imm`), the encoder scratch `x16` (large immediates are built in it) and
    /// sources that read the overwritten `d`.
    /// Only adjacent ops fuse, so never across a `Label`; flags are those of the unfused pair.
    pub fn fuse_mov(&mut self, d: u8, a: u8, next: &MachOp) -> bool {
        if d >= 31 || a >= 31 || d == IP0 || a == IP0 {
            return false;
        }
        match next {
            MachOp::AluRR { op, dst, src } => {
                if *dst == d && (*src != d || a == d) && *src < 31 {
                    self.alu_rr3(*op, d, a, *src);
                    true
                } else {
                    false
                }
            }
            MachOp::AluRI { op, dst, imm } => {
                if *dst == d {
                    self.alu_ri3(*op, d, a, *imm);
                    true
                } else {
                    false
                }
            }
            MachOp::Shift { op, dst, amt } => {
                if *dst == d {
                    self.shift3(*op, d, a, *amt);
                    true
                } else {
                    false
                }
            }
            _ => false,
        }
    }
}

impl Default for A64Emitter {
    fn default() -> Self {
        Self::new()
    }
}

struct Prog {
    e: A64Emitter,
    relocs: Vec<Relocation>,
    func_fixups: Vec<FuncFixup>,
    prim_fixups: Vec<super::PrimFixup>,
}

/// `blr Xn`
pub fn blr(n: u8) -> u32 {
    0xD63F_0000 | (r(n) << 5)
}

/// `br Xn`
pub fn br(n: u8) -> u32 {
    0xD61F_0000 | (r(n) << 5)
}

pub(in crate::encode) const FIX_B26: u8 = 0;
pub(in crate::encode) const FIX_B19: u8 = 1;

/// A relocation requested by `emit_ops`, named by `encode_function` (symbol names are
/// strings, which stay out of the verified per-op emitter).
pub enum RelocReq {
    /// `bl` to the runtime entry `sym` (`AArch64Call26`).
    RtCall { pos: u32, sym: RtSym },
    /// `bl` to `beamrt_grow_stack` (`AArch64Call26`).
    GrowStack { pos: u32 },
    /// `adrp` of `sym` (`AArch64AdrpPage21`).
    SymPage { pos: u32, sym: SymRef },
    /// `add` of the low 12 bits of `sym` (`AArch64AddLo12`).
    SymLo12 { pos: u32, sym: SymRef },
}

/// What `emit_ops` produces besides the code bytes.
pub struct OpsOut {
    /// Return-address offsets indexed by safepoint index (`u32::MAX` = not emitted).
    pub safepoint_pcs: Vec<u32>,
    pub relocs: Vec<RelocReq>,
    pub func_fixups: Vec<FuncFixup>,
    /// An undefined or out-of-range label.
    pub bad: bool,
}

/// Label, fixup and safepoint bookkeeping of `emit_ops` while it walks the ops.
pub struct OpsState {
    pub labels: Vec<u32>,
    pub fix_pos: Vec<u32>,
    pub fix_label: Vec<u32>,
    pub fix_kind: Vec<u8>,
    pub sp_pcs: Vec<u32>,
    pub relocs: Vec<RelocReq>,
    pub func_fixups: Vec<FuncFixup>,
    pub saved_csr_mask: u8,
    pub bad: bool,
}

/// Emit `FrameExit` (paired CSR/LR loads + SP restore) for both inline epilogues and shared stubs.
pub(in crate::encode) fn emit_frame_exit(e: &mut A64Emitter, frame: u32, mask: u8) {
    if frame != 0 {
        if mask == 0 {
            e.load(LR, SP, (frame as i32) - 8);
        } else {
            let all_csrs = crate::mach::A64_CSR;
            let mut csrs = [0u8; 7];
            let mut n = 0usize;
            let mut ci = 0;
            while ci < all_csrs.len() {
                if (mask & (1u8 << ci)) != 0 {
                    csrs[n] = all_csrs[ci];
                    n += 1;
                }
                ci += 1;
            }
            let base = (frame as i32) - 8 * (n as i32 + 1);
            let mut k = 0usize;
            while k + 1 < n {
                let off = base + (k as i32) * 8;
                if off >= 0 && off <= 504 {
                    e.w(ldp_off(csrs[k], csrs[k + 1], SP, off));
                } else {
                    e.load(csrs[k], SP, off);
                    e.load(csrs[k + 1], SP, off + 8);
                }
                k += 2;
            }
            if k < n {
                let off = (frame as i32) - 16;
                if off >= 0 && off <= 504 {
                    e.w(ldp_off(csrs[k], LR, SP, off));
                } else {
                    e.load(csrs[k], SP, off);
                    e.load(LR, SP, off + 8);
                }
            } else {
                e.load(LR, SP, (frame as i32) - 8);
            }
        }
        e.sp_adjust(false, frame);
    }
}

/// Emit `ops[i]` (`i < ops.len()`); returns how many ops it consumed (2 when a register move
/// is fused into the following op, else 1).
pub fn emit_op(
    e: &mut A64Emitter,
    st: &mut OpsState,
    ops: &[MachOp],
    i: usize,
    prim_base: u32,
) -> usize {
    let mut used = 1;
    match &ops[i] {
        MachOp::Label(l) => {
            let here = e.pos();
            let li = *l as usize;
            if li < st.labels.len() {
                st.labels[li] = here;
            } else {
                st.bad = true;
            }
        }
        MachOp::MovRR { dst, src } => {
            if *dst >= FPR_BASE || *src >= FPR_BASE {
                if *dst >= FPR_BASE && *src >= FPR_BASE {
                    e.w(fmov_d_d(*dst, *src));
                } else if *dst >= FPR_BASE {
                    e.w(fmov_d_x(*dst, *src));
                } else {
                    e.w(fmov_x_d(*dst, *src));
                }
            } else {
                let fused = i + 1 < ops.len() && e.fuse_mov(*dst, *src, &ops[i + 1]);
                if fused {
                    used = 2;
                } else {
                    e.w(mov_reg(*dst, *src));
                }
            }
        }
        MachOp::MovRI { dst, imm } => e.mov_imm(*dst, *imm),
        MachOp::Load { dst, base, off } => e.load(*dst, *base, *off),
        MachOp::Store { src, base, off } => e.store(*src, *base, *off),
        MachOp::Lea { dst, base, off } => e.lea(*dst, *base, *off),
        MachOp::AluRR { op, dst, src } => e.alu_rr(*op, *dst, *src),
        MachOp::AluRI { op, dst, imm } => e.alu_ri(*op, *dst, *imm),
        MachOp::MulOvf { dst, src } => {
            e.w(smulh(IP0, *dst, *src));
            e.w(madd(*dst, *dst, *src, XZR));
            // Overflow iff the high half is not the sign extension of the low half.
            e.w(addsub_reg(true, true, XZR, IP0, *dst, 2, 63));
        }
        MachOp::Shift { op, dst, amt } => e.shift(*op, *dst, *amt),
        MachOp::CmpRR { a, b: bb } => e.w(addsub_reg(true, true, XZR, *a, *bb, 0, 0)),
        MachOp::CmpRI { a, imm } => e.cmp_ri(*a, *imm),
        MachOp::SetCC { cond, dst } => e.w(cset(*dst, *cond)),
        MachOp::Jmp { label } => {
            st.fix_pos.push(e.pos());
            st.fix_label.push(*label);
            st.fix_kind.push(FIX_B26);
            e.w(b(0));
        }
        MachOp::Jcc { cond, label } => {
            st.fix_pos.push(e.pos());
            st.fix_label.push(*label);
            st.fix_kind.push(FIX_B19);
            e.w(b_cond(*cond, 0));
        }
        MachOp::DivRem { rem } => {
            e.w(sdiv(IP0, S0, S1));
            if *rem {
                e.w(msub(S0, IP0, S1, S0));
            } else {
                e.w(mov_reg(S0, IP0));
            }
        }
        MachOp::CallFunc { func, safepoint } => {
            st.func_fixups.push(FuncFixup {
                pos: e.pos(),
                func: *func,
            });
            e.w(bl(0));
            if (*safepoint as usize) < st.sp_pcs.len() {
                st.sp_pcs[*safepoint as usize] = e.pos();
            }
        }
        MachOp::CallRt { sym, safepoint } => {
            e.store(HEAP, CTX, CTX_OFF_HEAP_TOP);
            e.store(REDS, CTX, CTX_OFF_REDS_LEFT);
            e.w(addsub_imm(false, false, IP0, SP, 0, false));
            e.store(IP0, CTX, CTX_OFF_SAVED_SP);
            let adr_pos = e.pos();
            e.w(adr(IP0, 0));
            e.store(IP0, CTX, CTX_OFF_SAVED_PC);
            e.load(IP0, CTX, CTX_OFF_SCHED_OS_SP);
            e.w(addsub_imm(false, false, SP, IP0, 0, false));
            let call_pos = e.pos();
            e.w(bl(0));
            st.relocs.push(RelocReq::RtCall {
                pos: call_pos,
                sym: *sym,
            });
            let after = e.pos();
            e.patch(adr_pos, adr(IP0, (after - adr_pos) as i32));
            if (*safepoint as usize) < st.sp_pcs.len() {
                st.sp_pcs[*safepoint as usize] = after;
            }
            e.load(IP0, CTX, CTX_OFF_SAVED_SP);
            e.w(addsub_imm(false, false, SP, IP0, 0, false));
            e.load(HEAP, CTX, CTX_OFF_HEAP_TOP);
            e.load(REDS, CTX, CTX_OFF_REDS_LEFT);
        }
        MachOp::TailJmpFunc { func } => {
            st.func_fixups.push(FuncFixup {
                pos: e.pos(),
                func: *func,
            });
            e.w(b(0));
        }
        MachOp::GrowStack { frame } => {
            e.w(addsub_imm(false, false, IP0, SP, 0, false));
            e.store(IP0, CTX, CTX_OFF_SAVED_SP);
            e.load(IP0, CTX, CTX_OFF_SCHED_OS_SP);
            e.w(addsub_imm(false, false, SP, IP0, 0, false));
            e.w(stp_pre(0, 1, SP, -80));
            e.w(stp_off(2, 3, SP, 16));
            e.w(stp_off(4, 5, SP, 32));
            e.w(stp_off(6, 7, SP, 48));
            e.w(str_uimm(LR, SP, 64));
            e.w(mov_reg(0, CTX));
            e.mov_imm(1, *frame as u64);
            let call_pos = e.pos();
            e.w(bl(0));
            st.relocs.push(RelocReq::GrowStack { pos: call_pos });
            e.w(ldr_uimm(LR, SP, 64));
            e.w(ldp_off(6, 7, SP, 48));
            e.w(ldp_off(4, 5, SP, 32));
            e.w(ldp_off(2, 3, SP, 16));
            e.w(ldp_post(0, 1, SP, 80));
            e.load(IP0, CTX, CTX_OFF_SAVED_SP);
            e.w(addsub_imm(false, false, SP, IP0, 0, false));
        }
        MachOp::FrameEnter { frame } => {
            if *frame != 0 {
                e.sp_adjust(true, *frame);
                let mask = st.saved_csr_mask;
                if mask == 0 {
                    e.store(LR, SP, (*frame as i32) - 8);
                } else {
                    let all_csrs = crate::mach::A64_CSR;
                    let mut csrs = [0u8; 7];
                    let mut n = 0usize;
                    let mut ci = 0;
                    while ci < all_csrs.len() {
                        if (mask & (1u8 << ci)) != 0 {
                            csrs[n] = all_csrs[ci];
                            n += 1;
                        }
                        ci += 1;
                    }
                    // Ascending slot k lives at `[sp + frame - 8 * (n + 1 - k)]`; LR at `frame - 8`.
                    let base = (*frame as i32) - 8 * (n as i32 + 1);
                    let mut k = 0usize;
                    while k + 1 < n {
                        let off = base + (k as i32) * 8;
                        if off >= 0 && off <= 504 {
                            e.w(stp_off(csrs[k], csrs[k + 1], SP, off));
                        } else {
                            e.store(csrs[k], SP, off);
                            e.store(csrs[k + 1], SP, off + 8);
                        }
                        k += 2;
                    }
                    if k < n {
                        let off = (*frame as i32) - 16;
                        if off >= 0 && off <= 504 {
                            e.w(stp_off(csrs[k], LR, SP, off));
                        } else {
                            e.store(csrs[k], SP, off);
                            e.store(LR, SP, off + 8);
                        }
                    } else {
                        e.store(LR, SP, (*frame as i32) - 8);
                    }
                }
            }
        }
        MachOp::FrameExit { frame } => {
            emit_frame_exit(e, *frame, st.saved_csr_mask);
        }
        MachOp::Ret => e.w(RET),
        MachOp::Trap => e.w(BRK0),
        MachOp::LeaSym { dst, sym } => {
            let pos = e.pos();
            st.relocs.push(RelocReq::SymPage { pos, sym: *sym });
            e.w(adrp(*dst, 0));
            st.relocs.push(RelocReq::SymLo12 {
                pos: pos + 4,
                sym: *sym,
            });
            e.w(addsub_imm(false, false, *dst, *dst, 0, false));
        }
        MachOp::PrimDesc { dst, local } => e.mov_imm(*dst, (prim_base + *local) as u64),
        MachOp::CallInd { reg, safepoint } => {
            e.w(blr(*reg));
            if (*safepoint as usize) < st.sp_pcs.len() {
                st.sp_pcs[*safepoint as usize] = e.pos();
            }
        }
        MachOp::TailJmpInd { reg } => e.w(br(*reg)),
        MachOp::LoadIdx {
            dst,
            base,
            index,
            size,
        } => e.w(ldr_reg_sized(*dst, *base, *index, *size)),
        MachOp::Bswap { dst, wide } => e.w(rev(*dst, *dst, *wide)),
        MachOp::RorRI { dst, amt } => e.w(ror_imm(*dst, *dst, *amt)),
        MachOp::FloatBin { op, dst, lhs, rhs } => e.w(fp_dp2(*op, *dst, *lhs, *rhs)),
        MachOp::FloatSqrt { dst, src } => e.w(fsqrt(*dst, *src)),
        MachOp::FloatNeg { dst, src } => e.w(fneg(*dst, *src)),
        MachOp::IntToFloat { dst, src } => e.w(scvtf(*dst, *src)),
        MachOp::FloatToInt { dst, src } => e.w(fcvtzs(*dst, *src)),
        MachOp::FloatCmp { a, b } => e.w(fcmp(*a, *b)),
    }
    used
}

/// Emit the machine ops of one function: per-op instruction selection (`emit_op`), label
/// binding and the final branch-displacement patching (`patch_u32`). Strings and errors are
/// left to `encode_function`, so this is the extractable "ops to bytes" core of the backend.
pub fn emit_ops(
    e: &mut A64Emitter,
    ops: &[MachOp],
    num_labels: u32,
    num_safepoints: usize,
    prim_base: u32,
) -> OpsOut {
    let mut st = OpsState {
        labels: Vec::new(),
        fix_pos: Vec::new(),
        fix_label: Vec::new(),
        fix_kind: Vec::new(),
        sp_pcs: Vec::new(),
        relocs: Vec::new(),
        func_fixups: Vec::new(),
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
            let delta = ((t as i64) - (pos as i64)) / 4;
            let word = e.read(pos);
            if st.fix_kind[k] == FIX_B26 {
                if delta < -(1 << 25) || delta >= (1 << 25) {
                    st.bad = true;
                }
                e.patch(pos, (word & 0xFC00_0000) | ((delta as u32) & 0x03FF_FFFF));
            } else {
                if delta < -(1 << 18) || delta >= (1 << 18) {
                    st.bad = true;
                }
                e.patch(
                    pos,
                    (word & 0xFF00_001F) | (((delta as u32) & 0x7FFFF) << 5),
                );
            }
        }
        k += 1;
    }
    OpsOut {
        safepoint_pcs: st.sp_pcs,
        relocs: st.relocs,
        func_fixups: st.func_fixups,
        bad: st.bad,
    }
}

pub(in crate::encode) fn emit_primitive_id(
    e: &mut A64Emitter,
    fixups: &mut Vec<super::PrimFixup>,
    dst: u8,
    local: u32,
    wide: bool,
) {
    fixups.push(super::PrimFixup { pos: e.pos(), local });
    e.w(movz(dst, 0, 0));
    if wide {
        e.w(movk(dst, 0, 1));
    }
}

/// Exhaustively classify whether `op` is pure and safe for AArch64 machine-code outlining.
/// Rejects any op that reads/writes `LR (x30)` or writes `SP (x31)`, while allowing `SP` as the
/// base register of `Load`/`Store`/`Lea` because AArch64 `bl rel26` does not modify `SP`.
fn classify_a64_outline_op(op: &MachOp) -> bool {
    match *op {
        MachOp::Label(_)
        | MachOp::Jmp { .. }
        | MachOp::Jcc { .. }
        | MachOp::CallFunc { .. }
        | MachOp::CallRt { .. }
        | MachOp::TailJmpFunc { .. }
        | MachOp::GrowStack { .. }
        | MachOp::FrameEnter { .. }
        | MachOp::FrameExit { .. }
        | MachOp::Ret
        | MachOp::Trap
        | MachOp::LeaSym { .. }
        | MachOp::PrimDesc { .. }
        | MachOp::CallInd { .. }
        | MachOp::TailJmpInd { .. }
        | MachOp::DivRem { .. } => false,

        MachOp::Load { dst, base, .. } => dst != SP && dst != LR && base != LR,
        MachOp::Store { src, base, .. } => src != SP && src != LR && base != LR,
        MachOp::Lea { dst, base, .. } => dst != SP && dst != LR && base != LR,

        MachOp::MovRR { dst, src } => dst != SP && dst != LR && src != SP && src != LR,
        MachOp::MovRI { dst, .. } => dst != SP && dst != LR,
        MachOp::LoadIdx { dst, base, index, .. } => {
            dst != SP && dst != LR && base != SP && base != LR && index != SP && index != LR
        }
        MachOp::AluRR { dst, src, .. } => dst != SP && dst != LR && src != SP && src != LR,
        MachOp::AluRI { dst, .. } => dst != SP && dst != LR,
        MachOp::MulOvf { dst, src } => dst != SP && dst != LR && src != SP && src != LR,
        MachOp::Shift { dst, .. } => dst != SP && dst != LR,
        MachOp::CmpRR { a, b } => a != SP && a != LR && b != SP && b != LR,
        MachOp::CmpRI { a, .. } => a != SP && a != LR,
        MachOp::SetCC { dst, .. } => dst != SP && dst != LR,
        MachOp::Bswap { dst, .. } => dst != SP && dst != LR,
        MachOp::RorRI { dst, .. } => dst != SP && dst != LR,
        MachOp::IntToFloat { src, .. } => src != SP && src != LR,
        MachOp::FloatToInt { dst, .. } => dst != SP && dst != LR,

        MachOp::FloatBin { .. }
        | MachOp::FloatSqrt { .. }
        | MachOp::FloatNeg { .. }
        | MachOp::FloatCmp { .. } => true,
    }
}

/// Monotone dataflow over `ops` computing `lr_live[i]`: true whenever `LR (x30)` may hold the
/// caller's unsaved return address at op `i` (before `FrameEnter`, inside `GrowStack`, or after
/// `FrameExit`). Pass B (`bl rel26`) is only allowed where `f.frame_size > 0 && !lr_live[i]`.
fn compute_lr_live(ops: &[MachOp], num_labels: u32) -> Vec<bool> {
    let n = ops.len();
    let mut lr_live = alloc::vec![false; n];
    if n == 0 {
        return lr_live;
    }
    let mut label_idx = alloc::vec![u32::MAX; num_labels as usize];
    let mut i = 0;
    while i < n {
        if let MachOp::Label(l) = ops[i] {
            if (l as usize) < label_idx.len() {
                label_idx[l as usize] = i as u32;
            }
        }
        i += 1;
    }
    lr_live[0] = true;
    let mut changed = true;
    while changed {
        changed = false;
        i = 0;
        while i < n {
            let live_after = match ops[i] {
                MachOp::FrameEnter { frame } if frame > 0 => false,
                MachOp::FrameExit { .. } => true,
                _ => lr_live[i],
            };
            if live_after {
                match ops[i] {
                    MachOp::Jmp { label } | MachOp::Jcc { label, .. } => {
                        if (label as usize) < label_idx.len() {
                            let tgt = label_idx[label as usize];
                            if tgt != u32::MAX && !lr_live[tgt as usize] {
                                lr_live[tgt as usize] = true;
                                changed = true;
                            }
                        }
                    }
                    _ => {}
                }
                let falls_through = !matches!(
                    ops[i],
                    MachOp::Ret
                        | MachOp::Jmp { .. }
                        | MachOp::TailJmpFunc { .. }
                        | MachOp::TailJmpInd { .. }
                        | MachOp::Trap
                );
                if falls_through && i + 1 < n && !lr_live[i + 1] {
                    lr_live[i + 1] = true;
                    changed = true;
                }
            }
            i += 1;
        }
    }
    lr_live
}

fn encode_function(
    p: &mut Prog,
    prog: &PhysMachProgram,
    fi: usize,
    f: &PhysMachFunction,
    outline: bool,
    wide_prim_ids: bool,
    plain: bool,
) -> Result<(FuncLayout, super::OutlineInfo, Vec<super::verify::Step>), CompileError> {
    while p.e.buf.len() % 16 != 0 {
        p.e.w(BRK0);
    }
    let start = p.e.pos();
    let mut st = OpsState {
        labels: alloc::vec![u32::MAX; f.num_labels as usize],
        fix_pos: Vec::new(),
        fix_label: Vec::new(),
        fix_kind: Vec::new(),
        sp_pcs: alloc::vec![u32::MAX; f.safepoints.len()],
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        saved_csr_mask: f.saved_csr_mask,
        bad: false,
    };
    use super::native::a64_outline::{FLAG_COLD, FLAG_IN_LOOP, FLAG_TAIL};
    use super::native::a64_setup;
    let mut copies = cold_moves::Sites::new(f.frame_size, outline);
    let cold_start = crate::mach::find_cold_start(&f.ops, crate::mach::A64_REGS.rets[0], false);
    let (in_loop, has_hot_loop) =
        super::native::compute_loop_ops(&f.ops, &f.jump_tables, f.num_labels, cold_start, fi);
    let lr_live = if f.frame_size > 0 && f.jump_tables.is_empty() {
        compute_lr_live(&f.ops, f.num_labels)
    } else {
        Vec::new()
    };
    let track_outline = f.jump_tables.is_empty() && !plain;
    // (start_pc, insn_ends_pc, call_end_count, flags)
    type RawOutlineRun = (u32, Vec<u32>, u16, u8);
    let mut raw_runs: Vec<RawOutlineRun> = Vec::new();
    let mut cur_run: Option<RawOutlineRun> = None;
    let mut raw_hot_fixups: Option<usize> = None;
    let mut cold = false;
    let mut tbz_fixups = Vec::new();
    let mut sw_relocs = Vec::new();
    let ops = &f.ops;
    let tables = &f.jump_tables;
    let flow = super::native::flow::Flow::new(ops, f.num_labels, tables);
    let mut table_offsets = Vec::with_capacity(tables.len());
    let mut steps: Vec<super::verify::Step> = Vec::new();
    let mut i = 0;
    while i < ops.len() {
        if !cold && i >= cold_start {
            cold = true;
            if raw_hot_fixups.is_none() {
                raw_hot_fixups = Some(st.func_fixups.len());
            }
        }
        let b0 = p.e.pos();
        let r0 = p.relocs.len();
        let sw0 = sw_relocs.len();
        let sr0 = st.relocs.len();
        let ff0 = st.func_fixups.len();
        let pf0 = p.prim_fixups.len();
        let fp0 = st.fix_pos.len();
        let tbz0 = tbz_fixups.len();

        let mut kind = super::verify::STEP_GROW;
        let mut consumed = if plain {
            // Plain: a primitive descriptor and a stack growth (per-op `emit_op`, its call to
            // `beamrt_grow_stack` a relocation) are steps of their own; everything else
            // falls to the per-op path below.
            if let MachOp::PrimDesc { dst, local } = ops[i] {
                kind = super::verify::STEP_PRIM;
                emit_primitive_id(&mut p.e, &mut p.prim_fixups, dst, local, wide_prim_ids);
                1
            } else if let MachOp::GrowStack { .. } = ops[i] {
                kind = super::verify::STEP_GROW_CALL;
                if !cold {
                    cold = true;
                    if raw_hot_fixups.is_none() {
                        raw_hot_fixups = Some(st.func_fixups.len());
                    }
                }
                emit_op(&mut p.e, &mut st, ops, i, 0)
            } else {
                0
            }
        } else if let MachOp::GrowStack { frame } = ops[i] {
            // The growth site marks the start of the outlined cold blocks.
            if !cold {
                cold = true;
                if raw_hot_fixups.is_none() {
                    raw_hot_fixups = Some(st.func_fixups.len());
                }
            }
            copies.emit(&mut p.e, &mut p.relocs, ops, i);
            a64_setup::emit_grow_stack(&mut p.e, &mut p.relocs, frame);
            1
        } else if let Some((local, nargs, safepoint, c)) = a64_setup::prim_site(&ops[i..]) {
            kind = super::verify::STEP_A64_PRIM_SITE;
            if let Some(opcode) = f
                .prims
                .get(local as usize)
                .and_then(super::payload_free_prim_opcode)
                .filter(|_| nargs <= u64::from(u16::MAX))
            {
                a64_setup::emit_prim_opcode(
                    &mut p.e,
                    &mut p.relocs,
                    &mut st.sp_pcs,
                    opcode as u16,
                    nargs as u16,
                    safepoint,
                );
            } else {
                emit_primitive_id(&mut p.e, &mut p.prim_fixups, A64_ARGS[1], local, wide_prim_ids);
                a64_setup::emit_prim(&mut p.e, &mut p.relocs, &mut st.sp_pcs, nargs, safepoint);
            }
            c
        } else if let MachOp::PrimDesc { dst, local } = ops[i] {
            kind = super::verify::STEP_PRIM;
            emit_primitive_id(&mut p.e, &mut p.prim_fixups, dst, local, wide_prim_ids);
            1
        } else {
            kind = super::verify::STEP_A64_SETUP;
            let mut setup = 0;
            if cold && i + 3 == ops.len() {
                setup = a64_setup::emit_propagate(&mut p.e, &mut p.relocs, &ops[i..], f.saved_csr_mask);
            }
            if setup == 0 {
                setup = a64_setup::emit(
                    &mut p.e,
                    &mut p.relocs,
                    &mut st.sp_pcs,
                    &ops[i..],
                    f.saved_csr_mask,
                );
            }
            if setup == 0 {
                kind = super::verify::STEP_SITES;
                copies.emit(&mut p.e, &mut p.relocs, ops, i)
            } else {
                setup
            }
        };
        if consumed == 0 && !plain {
            kind = super::verify::STEP_A64_PAIR;
            consumed = super::native::a64_pairs::emit_pair(
                &mut p.e,
                &mut st,
                &mut tbz_fixups,
                ops,
                i,
                &flow,
                i >= cold_start,
            );
        }
        if consumed == 0 {
            kind = super::verify::STEP_OP;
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
                    table_offsets.push(emit_switch_table(&mut p.e, &mut sw_relocs, *reg, table));
                    consumed += 1;
                    if matches!(ops.get(i + 2), Some(MachOp::Trap)) {
                        consumed += 1;
                    }
                    kind = super::verify::STEP_TABLE;
                }
                MachOp::CallRt { sym, safepoint } => {
                    let lowered = [super::thunk_calls::runtime_call(sym, safepoint)];
                    emit_op(&mut p.e, &mut st, &lowered, 0, 0);
                    consumed = 1;
                    kind = super::verify::STEP_RT;
                }
                _ => {
                    // Plain: one op per step (no `MovRR` fusion into the next op).
                    consumed = if plain {
                        emit_op(&mut p.e, &mut st, &ops[i..i + 1], 0, 0)
                    } else {
                        emit_op(&mut p.e, &mut st, ops, i, 0)
                    };
                }
            }
        }
        let mut step = super::verify::Step::new(i, consumed, kind, b0 - start);
        step.aux = u8::from(outline) | (u8::from(wide_prim_ids) << 1);
        steps.push(step);

        if track_outline {
            let b1 = p.e.pos();
            let clean = b1 > b0
                && p.relocs.len() == r0
                && sw_relocs.len() == sw0
                && st.relocs.len() == sr0
                && st.func_fixups.len() == ff0
                && p.prim_fixups.len() == pf0
                && st.fix_pos.len() == fp0
                && tbz_fixups.len() == tbz0;

            if clean {
                let mut all_pure = true;
                let mut can_call = f.frame_size > 0;
                let mut k = i;
                while k < i + consumed {
                    if !classify_a64_outline_op(&ops[k]) {
                        all_pure = false;
                        break;
                    }
                    if can_call && lr_live[k] {
                        can_call = false;
                    }
                    k += 1;
                }
                let step_flags = (if cold || i >= cold_start { FLAG_COLD } else { 0 })
                    | (if in_loop[i] { FLAG_IN_LOOP } else { 0 });
                if all_pure {
                    if can_call {
                        let can_extend = match &cur_run {
                            Some((rs, ends, call_cnt, flags)) => {
                                *flags == step_flags
                                    && (*call_cnt as usize) == ends.len()
                                    && ends.last().copied() == Some(b0)
                                    && b1 - *rs <= u32::from(u16::MAX)
                            }
                            None => false,
                        };
                        if can_extend {
                            if let Some((_, ends, call_cnt, _)) = &mut cur_run {
                                ends.push(b1);
                                *call_cnt += 1;
                            }
                        } else {
                            if let Some(prev) = cur_run.take() {
                                raw_runs.push(prev);
                            }
                            if b1 - b0 <= u32::from(u16::MAX) {
                                cur_run = Some((b0, alloc::vec![b1], 1, step_flags));
                            }
                        }
                    } else {
                        let can_extend = match &cur_run {
                            Some((rs, ends, _, flags)) => {
                                *flags == step_flags
                                    && ends.last().copied() == Some(b0)
                                    && b1 - *rs <= u32::from(u16::MAX)
                            }
                            None => false,
                        };
                        if can_extend {
                            if let Some((_, ends, _, _)) = &mut cur_run {
                                ends.push(b1);
                            }
                        } else {
                            if let Some(prev) = cur_run.take() {
                                raw_runs.push(prev);
                            }
                            if b1 - b0 <= u32::from(u16::MAX) {
                                cur_run = Some((b0, alloc::vec![b1], 0, step_flags));
                            }
                        }
                    }
                } else if consumed == 1 && matches!(ops[i], MachOp::FrameExit { .. }) {
                    let can_extend = match &cur_run {
                        Some((rs, ends, _, _)) => {
                            ends.last().copied() == Some(b0) && b1 - *rs <= u32::from(u16::MAX)
                        }
                        None => false,
                    };
                    if can_extend {
                        if let Some((_, ends, _, _)) = &mut cur_run {
                            ends.push(b1);
                        }
                    } else {
                        if let Some(prev) = cur_run.take() {
                            raw_runs.push(prev);
                        }
                        if b1 - b0 <= u32::from(u16::MAX) {
                            cur_run = Some((b0, alloc::vec![b1], 0, step_flags));
                        }
                    }
                } else if consumed == 1 && matches!(ops[i], MachOp::Ret) {
                    let can_extend = match &cur_run {
                        Some((rs, ends, _, _)) => {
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
        }

        i += consumed;
    }
    if let Some(prev) = cur_run.take() {
        raw_runs.push(prev);
    }
    p.relocs.extend(sw_relocs);
    let mut no_relax_expand = true;
    if !st.bad
        && (!tbz_fixups.is_empty()
            || p.e.buf.len() >= super::native::a64_relax::SHORT_REACH as usize)
    {
        no_relax_expand = super::native::a64_relax::relax_with_tbz(
            &mut p.e.buf,
            &mut st,
            &tbz_fixups,
            &mut table_offsets,
            &mut p.relocs,
            &mut p.prim_fixups,
            FIX_B26,
        )?;
    }
    if st.bad {
        return Err(enc_err("aarch64: undefined or out-of-range label"));
    }
    for ((&pos, &label), &kind) in st.fix_pos.iter().zip(&st.fix_label).zip(&st.fix_kind) {
        let target = st.labels.get(label as usize).copied().unwrap_or(u32::MAX);
        if target == u32::MAX {
            return Err(enc_err("aarch64: undefined or out-of-range label"));
        }
        let delta = (i64::from(target) - i64::from(pos)) / 4;
        let word = p.e.read(pos);
        let patched = if kind == FIX_B26 {
            if !(-(1 << 25)..(1 << 25)).contains(&delta) {
                return Err(enc_err("aarch64: undefined or out-of-range label"));
            }
            (word & 0xFC00_0000) | (delta as u32 & 0x03FF_FFFF)
        } else {
            if !(-(1 << 18)..(1 << 18)).contains(&delta) {
                return Err(enc_err("aarch64: undefined or out-of-range label"));
            }
            (word & 0xFF00_001F) | ((delta as u32 & 0x7FFFF) << 5)
        };
        p.e.patch(pos, patched);
    }
    super::native::patch_jump_tables(&mut p.e.buf, &table_offsets, &f.jump_tables, &st.labels, true)?;
    let raw_hot_end = raw_hot_fixups.unwrap_or(st.func_fixups.len());
    let hot_fixup_count = super::native::collect_fixups(
        st.func_fixups,
        raw_hot_end,
        &mut p.func_fixups,
        &mut p.relocs,
        RelocKind::AArch64Call26,
        0,
    );
    let outline_info = if track_outline && no_relax_expand {
        let mut patches = Vec::with_capacity(st.fix_pos.len() + tbz_fixups.len());
        let mut k = 0;
        while k < st.fix_pos.len() {
            let pos = st.fix_pos[k];
            let target = st.labels[st.fix_label[k] as usize];
            let width = if st.fix_kind[k] == FIX_B26 { 26 } else { 19 };
            patches.push(super::OutlinePatch {
                disp_pos: pos,
                base_pc: pos,
                target,
                width,
            });
            k += 1;
        }
        k = 0;
        while k < tbz_fixups.len() {
            let (pos, label) = tbz_fixups[k];
            let target = st.labels[label as usize];
            patches.push(super::OutlinePatch {
                disp_pos: pos,
                base_pc: pos,
                target,
                width: 14,
            });
            k += 1;
        }
        let mut runs = Vec::with_capacity(raw_runs.len());
        for (rs, ends, call_cnt, flags) in raw_runs {
            if ends.is_empty() {
                continue;
            }
            let mut rel_ends = Vec::with_capacity(ends.len());
            for e in ends {
                rel_ends.push((e - rs) as u16);
            }
            runs.push(super::OutlineRun {
                start: rs,
                insn_ends: rel_ends,
                call_end_count: call_cnt,
                flags,
                rsp_disps: Vec::new(),
            });
        }
        super::OutlineInfo {
            runs,
            patches,
            has_hot_loop,
            hot_fixup_count,
        }
    } else {
        super::OutlineInfo {
            runs: Vec::new(),
            patches: Vec::new(),
            has_hot_loop,
            hot_fixup_count,
        }
    };
    for req in st.relocs {
        let (offset, symbol, kind) = match req {
            RelocReq::RtCall { pos, sym } => {
                (pos, String::from(rt_sym_name(sym)), RelocKind::AArch64Call26)
            }
            RelocReq::GrowStack { pos } => (
                pos,
                String::from(crate::abi::SYM_GROW_STACK),
                RelocKind::AArch64Call26,
            ),
            RelocReq::SymPage { pos, sym } => {
                (pos, sym_ref_name(prog, sym), RelocKind::AArch64AdrpPage21)
            }
            RelocReq::SymLo12 { pos, sym } => {
                (pos, sym_ref_name(prog, sym), RelocKind::AArch64AddLo12)
            }
        };
        p.relocs.push(Relocation {
            offset,
            symbol,
            kind,
            addend: 0,
        });
    }
    Ok((
        FuncLayout {
            start,
            len: p.e.pos() - start,
            safepoint_pcs: st.sp_pcs,
        },
        outline_info,
        steps,
    ))
}

pub(in crate::encode) fn emit_switch_table(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    base: u8,
    table: &crate::mach::JumpTable,
) -> u32 {
    match table.kind {
        crate::mach::SwitchTableKind::Dense => emit_jump_table(e, base, table.targets.len()),
        _ => super::native::switch_stubs::emit_a64_site(e, relocs, table),
    }
}

fn emit_jump_table(e: &mut A64Emitter, base: u8, size: usize) -> u32 {
    let index = crate::mach::reg_info(Target::LinuxAArch64).s0;
    let adr_pos = e.pos();
    e.w(adr(base, 0));
    // ldrsw index, [base, index, lsl #2]
    e.w(0xB8A0_7800 | (r(index) << 16) | (r(base) << 5) | r(index));
    e.alu_rr(AluOp::Add, base, index);
    e.w(br(base));
    e.w(BRK0);
    let start = e.pos();
    e.patch(adr_pos, adr(base, (start - adr_pos) as i32));
    e.buf.resize(start as usize + 4 * size, 0);
    start
}

/// Bytes and function-call fields of an entry stub (`kind`: 0 C-ABI wrapper, 1 x-entry,
/// 2 `beamc_xret`) emitted on its own (for the verifier).
pub(in crate::encode) fn expected_entry(fi: usize, f: &PhysMachFunction, kind: u8) -> (Vec<u8>, Vec<FuncFixup>) {
    let mut p = Prog {
        e: A64Emitter::new(),
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        prim_fixups: Vec::new(),
    };
    if kind == 0 {
        encode_wrapper(&mut p, fi, f);
    } else if kind == 1 {
        encode_xentry(&mut p, fi, f);
    } else {
        encode_xret(&mut p);
    }
    (p.e.buf, p.func_fixups)
}

/// C-ABI entry wrapper (see `x86_64::encode_wrapper`); saves x19–x30, installs x26/x27/x28.
fn encode_wrapper(p: &mut Prog, fi: usize, f: &PhysMachFunction) -> (u32, u32) {
    while p.e.buf.len() % 16 != 0 {
        p.e.w(BRK0);
    }
    let start = p.e.pos();
    p.e.w(stp_pre(FP, LR, SP, -96));
    p.e.w(addsub_imm(false, false, FP, SP, 0, false));
    p.e.w(stp_off(19, 20, SP, 16));
    p.e.w(stp_off(21, 22, SP, 32));
    p.e.w(stp_off(23, 24, SP, 48));
    p.e.w(stp_off(25, 26, SP, 64));
    p.e.w(stp_off(27, 28, SP, 80));
    p.e.w(mov_reg(CTX, 0));
    p.e.w(ldr_uimm(REDS, CTX, CTX_OFF_REDS_LEFT as u32));
    p.e.w(ldr_uimm(HEAP, CTX, CTX_OFF_HEAP_TOP as u32));
    let mut i = 0;
    while i < f.nparams as usize {
        p.e.w(mov_reg(i as u8, (i + 1) as u8));
        i += 1;
    }
    p.func_fixups.push(FuncFixup {
        pos: p.e.pos(),
        func: fi as u32,
    });
    p.e.w(bl(0));
    i = 1;
    while i < f.nrets as usize {
        p.e.store(i as u8, CTX, CTX_OFF_X_REGS + 8 * (i as i32));
        i += 1;
    }
    p.e.w(str_uimm(REDS, CTX, CTX_OFF_REDS_LEFT as u32));
    p.e.w(str_uimm(HEAP, CTX, CTX_OFF_HEAP_TOP as u32));
    p.e.w(ldp_off(19, 20, SP, 16));
    p.e.w(ldp_off(21, 22, SP, 32));
    p.e.w(ldp_off(23, 24, SP, 48));
    p.e.w(ldp_off(25, 26, SP, 64));
    p.e.w(ldp_off(27, 28, SP, 80));
    p.e.w(ldp_post(FP, LR, SP, 96));
    p.e.w(RET);
    (start, p.e.pos() - start)
}

/// x-entry: load the BEAM-ABI arguments from `ctx.x_regs` and branch to the function.
fn encode_xentry(p: &mut Prog, fi: usize, f: &PhysMachFunction) -> (u32, u32) {
    let start = p.e.pos();
    let n = f.nparams as usize;
    let nreg = A64_ARGS.len();
    let mut i = 0;
    while i < n && i < nreg {
        p.e.load(A64_ARGS[i], CTX, CTX_OFF_X_REGS + 8 * (i as i32));
        i += 1;
    }
    // x[i] -> internal parameter slot x[i - nreg] (ascending, so every source is read before
    // it is overwritten); x[16..] live in `ctx.x_extra` (F2), addressed through S1.
    while i < n {
        if i < CTX_X_REG_COUNT {
            p.e.load(S0, CTX, CTX_OFF_X_REGS + 8 * (i as i32));
        } else {
            p.e.load(S1, CTX, CTX_OFF_X_EXTRA);
            p.e.load(S0, S1, 8 * ((i - CTX_X_REG_COUNT) as i32));
        }
        let j = i - nreg;
        if j < CTX_X_REG_COUNT {
            p.e.store(S0, CTX, CTX_OFF_X_REGS + 8 * (j as i32));
        } else {
            p.e.load(S1, CTX, CTX_OFF_X_EXTRA);
            p.e.store(S0, S1, 8 * ((j - CTX_X_REG_COUNT) as i32));
        }
        i += 1;
    }
    p.func_fixups.push(FuncFixup {
        pos: p.e.pos(),
        func: fi as u32,
    });
    p.e.w(b(0));
    (start, p.e.pos() - start)
}

/// `beamc_xret`: BEAM-ABI return of `ctx.x_regs[0]`.
fn encode_xret(p: &mut Prog) -> (u32, u32) {
    while p.e.buf.len() % 16 != 0 {
        p.e.w(BRK0);
    }
    let start = p.e.pos();
    p.e.load(0, CTX, CTX_OFF_X_REGS);
    p.e.w(RET);
    (start, p.e.pos() - start)
}

pub fn encode(prog: &PhysMachProgram, target: Target) -> Result<CompiledProgram, CompileError> {
    match encode_witness(prog, target) {
        Ok((out, _)) => Ok(out),
        Err(e) => Err(e),
    }
}

/// `encode` plus the untrusted witness for `verify::verify_encoded`.
pub fn encode_witness(
    prog: &PhysMachProgram,
    target: Target,
) -> Result<(CompiledProgram, super::EncodeWitness), CompileError> {
    encode_witness_with(prog, target, false)
}

/// `encode_witness`, plain (`EncodeCtx::plain`) when `plain`.
pub fn encode_witness_with(
    prog: &PhysMachProgram,
    target: Target,
    plain: bool,
) -> Result<(CompiledProgram, super::EncodeWitness), CompileError> {
    let ctx = if plain {
        crate::encode::encode_context_plain(prog)?
    } else {
        crate::encode::encode_context(prog)?
    };
    let mut codes = Vec::with_capacity(prog.functions.len());
    let mut i = 0;
    while i < prog.functions.len() {
        codes.push(crate::encode::encode_function_code(prog, &ctx, i, target)?);
        i += 1;
    }
    ctx.prims.patch(target, &mut codes)?;
    assemble_code_witness(prog, target, codes, ctx.prims, true, None)
}

/// One function on its own (see `crate::encode::FuncCode`).
pub fn encode_function_code(
    prog: &PhysMachProgram,
    fi: usize,
    wide_prim_ids: bool,
) -> Result<FuncCode, CompileError> {
    encode_function_code_with(prog, fi, wide_prim_ids, false)
}

/// `encode_function_code`, plain (`EncodeCtx::plain`, no cold pool) when `plain`.
pub fn encode_function_code_with(
    prog: &PhysMachProgram,
    fi: usize,
    wide_prim_ids: bool,
    plain: bool,
) -> Result<FuncCode, CompileError> {
    if plain {
        return encode_body(prog, fi, wide_prim_ids, false, true);
    }
    let code = encode_body(prog, fi, wide_prim_ids, true, false)?;
    if cold_pool::needs_inline(&code) {
        encode_body(prog, fi, wide_prim_ids, false, false)
    } else {
        Ok(code)
    }
}

fn encode_body(
    prog: &PhysMachProgram,
    fi: usize,
    wide_prim_ids: bool,
    outline: bool,
    plain: bool,
) -> Result<FuncCode, CompileError> {
    let mut p = Prog {
        e: A64Emitter::new(),
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        prim_fixups: Vec::new(),
    };
    let (layout, outline_info, steps) =
        encode_function(&mut p, prog, fi, &prog.functions[fi], outline, wide_prim_ids, plain)?;
    let align = super::function_alignment(&prog.functions[fi], fi, Target::LinuxAArch64, 4) as u8;
    Ok(FuncCode {
        text: p.e.buf,
        relocs: p.relocs,
        func_fixups: p.func_fixups,
        prim_fixups: p.prim_fixups,
        sym_fixups: Vec::new(),
        layout,
        meta: crate::encode::empty_meta(),
        align,
        outline: outline_info,
        steps,
    })
}

/// Lay out the functions' code, then emit wrappers, x-entries, `beamc_xret` and the tables.
pub(super) fn assemble_code(
    prog: &PhysMachProgram,
    target: Target,
    codes: Vec<FuncCode>,
    prims: super::PrimTable,
) -> Result<CompiledProgram, CompileError> {
    assemble_code_with_entries(prog, target, codes, prims, true, None)
}

/// Verify that every `FuncFixup` targeting an outlined stub in `stub_range` reaches its target
/// directly within `max_reach` bytes after `branch_islands::resolve` (so no veneer clobbering
/// `IP0`/`S0` is ever executed across an outlined slice boundary).
fn all_outlined_direct(
    islands: &branch_islands::BranchIslands,
    fixups: &[FuncFixup],
    layouts: &[FuncLayout],
    stub_range: Option<(u32, u32)>,
    max_reach: u64,
) -> bool {
    let Some((first, end)) = stub_range else {
        return true;
    };
    let reach = max_reach as i64;
    let mut i = 0;
    while i < fixups.len() {
        let fx = fixups[i];
        if fx.func >= first && fx.func < end {
            let pos = islands.shifted(fx.pos);
            let target = islands.shifted(layouts[fx.func as usize].start);
            let delta = i64::from(target) - i64::from(pos);
            if delta < -reach || delta >= reach {
                return false;
            }
        }
        i += 1;
    }
    true
}

pub(super) fn assemble_code_with_entries(
    prog: &PhysMachProgram,
    target: Target,
    codes: Vec<FuncCode>,
    prims: super::PrimTable,
    emit_cabi_wrappers: bool,
    needed_xentries: Option<&[bool]>,
) -> Result<CompiledProgram, CompileError> {
    match assemble_code_witness(prog, target, codes, prims, emit_cabi_wrappers, needed_xentries) {
        Ok((out, _)) => Ok(out),
        Err(e) => Err(e),
    }
}

/// Assemble and return the untrusted encoding witness for `verify`.
pub(super) fn assemble_code_witness(
    prog: &PhysMachProgram,
    target: Target,
    codes: Vec<FuncCode>,
    prims: super::PrimTable,
    emit_cabi_wrappers: bool,
    needed_xentries: Option<&[bool]>,
) -> Result<(CompiledProgram, super::EncodeWitness), CompileError> {
    let witness_prims = prims.clone();
    let (out, steps) = assemble_code_with_reach(
        prog,
        target,
        codes,
        prims,
        emit_cabi_wrappers,
        needed_xentries,
        branch_islands::BRANCH_REACH,
    )?;
    Ok((out, super::EncodeWitness { steps, prims: witness_prims }))
}

fn assemble_code_with_reach(
    prog: &PhysMachProgram,
    target: Target,
    codes: Vec<FuncCode>,
    prims: super::PrimTable,
    emit_cabi_wrappers: bool,
    needed_xentries: Option<&[bool]>,
    max_outline_reach: u64,
) -> Result<(CompiledProgram, Vec<Vec<super::verify::Step>>), CompileError> {
    let mut raw_text_bytes: u64 = 0;
    let mut i = 0;
    while i < codes.len() {
        raw_text_bytes = raw_text_bytes.saturating_add(codes[i].text.len() as u64);
        i += 1;
    }
    // Skip outlining (and any backup clone) when raw `.text` already exceeds `MAX_OUTLINE_TEXT_BYTES`.
    // Only keep an un-outlined backup when outlining is active and raw `.text` is within 32 MiB of
    // `max_outline_reach` so we can fall back cleanly if stubs push any outlined branch past reach.
    let enable_outline = raw_text_bytes <= super::native::a64_outline::MAX_OUTLINE_TEXT_BYTES as u64;
    let backup = if enable_outline
        && raw_text_bytes >= max_outline_reach.saturating_sub(32 * 1024 * 1024)
    {
        Some(codes.clone())
    } else {
        None
    };
    match assemble_code_inner(
        prog,
        target,
        codes,
        prims,
        emit_cabi_wrappers,
        needed_xentries,
        enable_outline,
        max_outline_reach,
    )? {
        Ok(compiled) => Ok(compiled),
        Err(prims) => {
            let Some(orig_codes) = backup else {
                return Err(enc_err(
                    "aarch64 outliner: outlined stub exceeded direct branch reach",
                ));
            };
            match assemble_code_inner(
                prog,
                target,
                orig_codes,
                prims,
                emit_cabi_wrappers,
                needed_xentries,
                false,
                max_outline_reach,
            )? {
                Ok(compiled) => Ok(compiled),
                Err(_) => Err(enc_err(
                    "aarch64 outliner: fallback assembly unexpectedly rejected",
                )),
            }
        }
    }
}

/// An assembled program and its per-function encoding steps.
type Assembled = (CompiledProgram, Vec<Vec<super::verify::Step>>);

fn assemble_code_inner(
    prog: &PhysMachProgram,
    target: Target,
    mut codes: Vec<FuncCode>,
    prims: super::PrimTable,
    emit_cabi_wrappers: bool,
    needed_xentries: Option<&[bool]>,
    enable_outline: bool,
    max_outline_reach: u64,
) -> Result<Result<Assembled, super::PrimTable>, CompileError> {
    let b = BRK0.to_le_bytes();
    let outlined = if enable_outline {
        super::native::a64_outline::outline_program(&mut codes)?
    } else {
        super::native::a64_outline::OutlinedPool::default()
    };
    let mut steps = Vec::with_capacity(codes.len());
    for code in &mut codes {
        steps.push(core::mem::take(&mut code.steps));
    }
    let text_order = super::compute_text_order(&codes, prog);
    let cold_calls = cold_pool::append(&mut codes, &text_order)?;
    let a = super::assemble_functions_ordered(codes, b, &text_order);
    let mut layouts = a.layouts;
    let mut metas = a.metas;
    let mut e = A64Emitter::new();
    e.buf = a.text;
    let mut p = Prog {
        e,
        relocs: a.relocs,
        func_fixups: a.func_fixups,
        prim_fixups: Vec::new(),
    };
    super::native::a64_setup::resolve(&mut p.e, &mut p.relocs, &mut p.func_fixups, &mut layouts, &prims)?;
    super::native::switch_stubs::resolve_a64(&mut p.e, &mut p.relocs, &mut p.func_fixups, &mut layouts)?;
    let outlined_range =
        super::native::a64_outline::emit_pool(&mut p.e, &mut p.func_fixups, &mut layouts, outlined);
    let mut i;
    let exp = super::export_index(prog.functions.len(), &prog.exports);
    let mut wrappers = Vec::new();
    i = 0;
    while emit_cabi_wrappers && i < prog.functions.len() {
        let f = &prog.functions[i];
        if exp[i] != u32::MAX && f.nparams <= 7 && f.nrets <= 8 {
            let (s, l) = encode_wrapper(&mut p, i, f);
            wrappers.push((i, s, l));
        }
        i += 1;
    }
    let mut xentries = Vec::new();
    i = 0;
    while i < prog.functions.len() {
        let f = &prog.functions[i];
        if (f.nparams as usize) < CTX_X_MAX_ARGS
            && needed_xentries.is_none_or(|needed| needed[i])
        {
            let (s, l) = encode_xentry(&mut p, i, f);
            xentries.push((i, s, l));
        }
        i += 1;
    }
    let mut xret = encode_xret(&mut p);
    let islands = branch_islands::resolve(
        &mut p.e,
        &p.func_fixups,
        &layouts,
        &wrappers,
        &xentries,
        xret.0,
    )?;
    if enable_outline
        && !all_outlined_direct(
            &islands,
            &p.func_fixups,
            &layouts,
            outlined_range,
            max_outline_reach,
        )
    {
        return Ok(Err(prims));
    }
    if !islands.is_empty() {
        for (layout, meta) in layouts.iter_mut().zip(&mut metas) {
            let new_start = islands.shifted(layout.start);
            let bias = new_start - layout.start;
            layout.start = new_start;
            // Return PCs belong to the originating function, even when a
            // safepoint lands exactly at its end.
            for pc in &mut layout.safepoint_pcs {
                if *pc != u32::MAX {
                    *pc += bias;
                }
            }
            for sm in &mut meta.stack_maps {
                sm.pc_offset += bias;
            }
            for entry in &mut meta.pcln {
                entry.pc_offset += bias;
            }
        }
        for reloc in &mut p.relocs {
            reloc.offset = islands.shifted(reloc.offset);
        }
        for (_, start, _) in &mut wrappers {
            *start = islands.shifted(*start);
        }
        for (_, start, _) in &mut xentries {
            *start = islands.shifted(*start);
        }
        xret.0 = islands.shifted(xret.0);
    }
    cold_pool::patch(&mut p.e, &islands, cold_calls)?;
    Ok(Ok((
        finish_program(
            prog,
            prims,
            target,
            p.e.buf,
            p.relocs,
            &layouts[..prog.functions.len()],
            &wrappers,
            &xentries,
            xret,
            metas,
        )?,
        steps,
    )))
}

pub(in crate::encode) mod branch_islands;
pub(in crate::encode) mod cold_moves;
pub(in crate::encode) mod cold_pool;

#[cfg(test)]
mod outline_tests {
    use super::*;

    #[test]
    fn compute_lr_live_protects_prologue_grow_stack_and_epilogue_only() {
        // 0: CmpRI (before FrameEnter) -> lr_live = true
        // 1: Jcc -> label 0 (lgrow)    -> lr_live = true
        // 2: Label 1 (lgrow_back)      -> lr_live = true
        // 3: FrameEnter { frame: 32 }  -> lr_live = true (after: false)
        // 4: MovRI (inside frame)      -> lr_live = false
        // 5: Jcc -> label 2 (l_err)    -> lr_live = false
        // 6: FrameExit { frame: 32 }   -> lr_live = false (after: true)
        // 7: Ret                       -> lr_live = true
        // 8: Label 0 (lgrow)           -> lr_live = true
        // 9: GrowStack { frame: 32 }   -> lr_live = true
        // 10: Jmp -> label 1           -> lr_live = true
        // 11: Label 2 (l_err)          -> lr_live = false
        // 12: MovRI (cold inside frame)-> lr_live = false
        // 13: FrameExit { frame: 32 }  -> lr_live = false (after: true)
        // 14: Ret                      -> lr_live = true
        let ops = [
            MachOp::CmpRI { a: 0, imm: 0 },
            MachOp::Jcc { cond: Cond::Ult, label: 0 },
            MachOp::Label(1),
            MachOp::FrameEnter { frame: 32 },
            MachOp::MovRI { dst: 0, imm: 1 },
            MachOp::Jcc { cond: Cond::Eq, label: 2 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
            MachOp::Label(0),
            MachOp::GrowStack { frame: 32 },
            MachOp::Jmp { label: 1 },
            MachOp::Label(2),
            MachOp::MovRI { dst: 0, imm: 2 },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
        ];
        let live = compute_lr_live(&ops, 3);
        assert_eq!(
            live,
            alloc::vec![
                true, true, true, true,   // 0..4: prologue + FrameEnter
                false, false, false, true, // 4..8: body + FrameExit + Ret
                true, true, true,          // 8..11: lgrow cold block
                false, false, false, true, // 11..15: l_err cold block + FrameExit + Ret
            ]
        );
    }

    #[test]
    fn jump_table_caller_preserves_has_hot_loop_and_protects_hot_callee() {
        use crate::mach::{JumpTable, RegAllocSource, SwitchTableKind};
        use crate::ssa::FuncId;
        use crate::witness::FuncRegAllocWitness;

        // Function 0 has a JumpTable backedge to label 0 and calls function 1 in the hot region.
        let caller = PhysMachFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            nparams: 1,
            nrets: 1,
            frame_size: 16,
            saved_csr_mask: 0,
            num_labels: 2,
            ops: alloc::vec![
                MachOp::FrameEnter { frame: 16 },
                MachOp::Label(0),
                MachOp::CallFunc {
                    func: 1,
                    safepoint: crate::mach::NO_SAFEPOINT,
                },
                MachOp::Label(1),
                MachOp::TailJmpInd { reg: 0 },
                MachOp::Trap,
            ],
            jump_tables: alloc::vec![JumpTable {
                dispatch: 1,
                targets: alloc::vec![0],
                keys: Vec::new(),
                values: Vec::new(),
                kind: SwitchTableKind::Dense,
            }],
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness {
                func: FuncId(0),
                frame_size: 16,
                assignments: Vec::new(),
            },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        };

        // Framed functions 1..=4 share an identical 16-byte hot sequence inside FrameEnter..FrameExit.
        // Function 1 is a 1-hop hot callee of JumpTable-loop caller 0; functions 2..=4 are unprotected.
        let make_framed = |id: u32| PhysMachFunction {
            id: FuncId(id),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            nparams: 1,
            nrets: 1,
            frame_size: 16,
            saved_csr_mask: 0,
            num_labels: 0,
            ops: alloc::vec![
                MachOp::FrameEnter { frame: 16 },
                MachOp::AluRI { op: AluOp::Add, dst: 0, imm: 17 },
                MachOp::AluRI { op: AluOp::Add, dst: 1, imm: 23 },
                MachOp::AluRI { op: AluOp::Add, dst: 2, imm: 31 },
                MachOp::AluRI { op: AluOp::Add, dst: 3, imm: 41 },
                MachOp::MovRI { dst: 0, imm: u64::from(id) },
                MachOp::FrameExit { frame: 16 },
                MachOp::Ret,
            ],
            jump_tables: Vec::new(),
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness {
                func: FuncId(id),
                frame_size: 16,
                assignments: Vec::new(),
            },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        };

        let prog = PhysMachProgram {
            atom_table: alloc::vec![String::from("m"), String::from("f")],
            functions: alloc::vec![
                caller,
                make_framed(1),
                make_framed(2),
                make_framed(3),
                make_framed(4),
            ],
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        let mut codes: Vec<super::super::FuncCode> = (0..prog.functions.len())
            .map(|fi| encode_function_code(&prog, fi, false).expect("encode"))
            .collect();
        assert!(
            codes[0].outline.has_hot_loop,
            "JumpTable caller must preserve has_hot_loop even when skipped for outlining"
        );
        assert!(codes[0].outline.runs.is_empty());
        assert_eq!(
            codes[0].outline.hot_fixup_count, 1,
            "JumpTable caller must record exact hot_fixup_count even when runs is empty"
        );
        let f1_orig = codes[1].text.clone();
        let f2_orig_len = codes[2].text.len();

        let pool =
            super::super::native::a64_outline::outline_program(&mut codes).expect("outline");
        assert!(pool.has_call_stub(), "unprotected functions 2..=4 should outline");
        // Hot body prefix before the 8-byte `FrameExit + Ret` tail must stay intact (no Pass B `bl`),
        // while Pass A pure tail sharing (`b(0)`) still runs on the protected 1-hop callee.
        let body_len = f1_orig.len() - 8;
        assert_eq!(
            &codes[1].text[..body_len],
            &f1_orig[..body_len],
            "1-hop hot callee of JumpTable-loop caller must not have hot body call-outlined"
        );
        assert_eq!(
            super::super::read_u32(&codes[1].text, body_len),
            b(0),
            "1-hop hot callee should still share pure FrameExit+Ret tail via Pass A `b`"
        );
        assert!(
            codes[2].text.len() < codes[1].text.len() && codes[2].text.len() < f2_orig_len,
            "unprotected function 2 should shrink further via Pass B call-outlining"
        );
    }

    #[test]
    fn falls_back_when_outlined_stub_exceeds_direct_reach() {
        use crate::mach::RegAllocSource;
        use crate::ssa::FuncId;
        use crate::witness::FuncRegAllocWitness;

        let make_framed = |id: u32| PhysMachFunction {
            id: FuncId(id),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            nparams: 1,
            nrets: 1,
            frame_size: 16,
            saved_csr_mask: 0,
            num_labels: 0,
            ops: alloc::vec![
                MachOp::FrameEnter { frame: 16 },
                MachOp::AluRI { op: AluOp::Add, dst: 0, imm: 17 },
                MachOp::AluRI { op: AluOp::Add, dst: 1, imm: 23 },
                MachOp::AluRI { op: AluOp::Add, dst: 2, imm: 31 },
                MachOp::AluRI { op: AluOp::Add, dst: 3, imm: 41 },
                MachOp::MovRI { dst: 0, imm: u64::from(id) },
                MachOp::FrameExit { frame: 16 },
                MachOp::Ret,
            ],
            jump_tables: Vec::new(),
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness {
                func: FuncId(id),
                frame_size: 16,
                assignments: Vec::new(),
            },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        };

        let prog = PhysMachProgram {
            atom_table: alloc::vec![String::from("m"), String::from("f")],
            functions: alloc::vec![make_framed(0), make_framed(1), make_framed(2), make_framed(3)],
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        let codes: Vec<super::super::FuncCode> = (0..prog.functions.len())
            .map(|fi| encode_function_code(&prog, fi, false).expect("encode"))
            .collect();
        // With full reach, outlining shrinks `.text`.
        let outlined_prog = assemble_code_with_reach(
            &prog,
            Target::LinuxAArch64,
            codes.clone(),
            super::super::PrimTable::build(&prog.functions).expect("prims"),
            false,
            None,
            branch_islands::BRANCH_REACH,
        )
        .expect("assemble outlined")
        .0;

        // With a tight direct-reach budget (32 B < stub offset), closed-loop verification must
        // reject the outlined layout and fall back to the exact un-outlined bytes.
        let fallback_prog = assemble_code_with_reach(
            &prog,
            Target::LinuxAArch64,
            codes.clone(),
            super::super::PrimTable::build(&prog.functions).expect("prims"),
            false,
            None,
            32,
        )
        .expect("assemble fallback")
        .0;

        let unoutlined_prog = match assemble_code_inner(
            &prog,
            Target::LinuxAArch64,
            codes,
            super::super::PrimTable::build(&prog.functions).expect("prims"),
            false,
            None,
            false,
            branch_islands::BRANCH_REACH,
        )
        .expect("assemble unoutlined")
        {
            Ok(prog) => prog.0,
            Err(_) => panic!("unoutlined must succeed"),
        };

        assert!(outlined_prog.text.len() < unoutlined_prog.text.len());
        assert_eq!(fallback_prog.text, unoutlined_prog.text);
    }
}
