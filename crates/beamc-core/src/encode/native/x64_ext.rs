//! Extended x86-64 instruction helpers used by native stubs and memory-operand fusion.
//!
//! Kept in `encode::native` so `encode::x86_64` (the Aeneas-extracted `encode` slice)
//! remains untouched.

use crate::encode::put_u32;
use crate::encode::x86_64::{cond_code, X86Emitter, RAX, RSP};
use crate::mach::{AluOp, Cond};

impl X86Emitter {
    fn rex_ext(&mut self, w: bool, r: u8, x: u8, base: u8) {
        let v = 0x40
            | (if w { 8 } else { 0 })
            | (((r >> 3) & 1) << 2)
            | (((x >> 3) & 1) << 1)
            | ((base >> 3) & 1);
        if v != 0x40 {
            self.buf.push(v);
        }
    }

    /// `op reg, [base + index * scale]` (SIB addressing, zero displacement).
    fn op_sib(&mut self, w: bool, op: &[u8], reg: u8, base: u8, index: u8, scale: u8) {
        debug_assert!(index != RSP, "RSP cannot be used as a SIB index register");
        let scale_bits = match scale {
            1 => 0u8,
            2 => 1,
            4 => 2,
            8 => 3,
            _ => panic!("invalid x86-64 SIB scale: {scale}"),
        };
        self.rex_ext(w, reg, index, base);
        self.buf.extend_from_slice(op);
        let r = (reg & 7) << 3;
        let sib = (scale_bits << 6) | ((index & 7) << 3) | (base & 7);
        if (base & 7) == 5 {
            self.buf.push(0x44 | r);
            self.buf.push(sib);
            self.buf.push(0);
        } else {
            self.buf.push(0x04 | r);
            self.buf.push(sib);
        }
    }

    /// `mov r32, r32` (zero-extends into the 64-bit destination).
    pub(super) fn mov_rr32(&mut self, dst: u8, src: u8) {
        self.op_rr(false, &[0x89], src, dst, false);
    }

    /// `mov r32, dword ptr [base + disp]` (zero-extends into the 64-bit destination).
    pub(super) fn load32(&mut self, dst: u8, base: u8, disp: i32) {
        self.op_mem(false, &[0x8B], dst, base, disp);
    }

    /// `movsxd r64, dword ptr [base + disp]`.
    pub(super) fn load_sxd32(&mut self, dst: u8, base: u8, disp: i32) {
        self.op_mem(true, &[0x63], dst, base, disp);
    }

    /// `mov qword ptr [base + disp], sign_extend(imm32)`.
    pub(super) fn store_mi32(&mut self, base: u8, disp: i32, imm: i32) {
        self.op_mem(true, &[0xC7], 0, base, disp);
        put_u32(&mut self.buf, imm as u32);
    }

    /// `sub r32, r32`.
    pub(super) fn sub_rr32(&mut self, dst: u8, src: u8) {
        self.op_rr(false, &[0x29], src, dst, false);
    }

    /// `shr r32, 1`.
    pub(super) fn shr1_32(&mut self, dst: u8) {
        self.op_rr(false, &[0xD1], 5, dst, false);
    }

    /// `cmp r32, imm8/imm32`.
    pub(super) fn cmp_ri32(&mut self, dst: u8, imm: i32) {
        if (-128..=127).contains(&imm) {
            self.op_rr(false, &[0x83], 7, dst, false);
            self.buf.push(imm as u8);
        } else {
            self.op_rr(false, &[0x81], 7, dst, false);
            put_u32(&mut self.buf, imm as u32);
        }
    }

    /// `cmp dword ptr [base + disp], src32`.
    pub(super) fn cmp_mem_r32(&mut self, base: u8, disp: i32, src: u8) {
        self.op_mem(false, &[0x39], src, base, disp);
    }

    /// `cmp dword ptr [base + index * scale], src32`.
    pub(super) fn cmp_sib_r32(&mut self, base: u8, index: u8, scale: u8, src: u8) {
        self.op_sib(false, &[0x39], src, base, index, scale);
    }

    /// `lea dst, [base + index * scale]`.
    pub(super) fn lea_sib(&mut self, dst: u8, base: u8, index: u8, scale: u8) {
        self.op_sib(true, &[0x8D], dst, base, index, scale);
    }

    /// `cmp qword ptr [base + disp], imm8/imm32`.
    pub(super) fn cmp_mi(&mut self, base: u8, disp: i32, imm: i32) {
        if (-128..=127).contains(&imm) {
            self.op_mem(true, &[0x83], 7, base, disp);
            self.buf.push(imm as u8);
        } else {
            self.op_mem(true, &[0x81], 7, base, disp);
            put_u32(&mut self.buf, imm as u32);
        }
    }

    /// `cmp qword ptr [base + disp], src64`.
    pub(super) fn cmp_mr(&mut self, base: u8, disp: i32, src: u8) {
        self.op_mem(true, &[0x39], src, base, disp);
    }

    /// `cmp dst64, qword ptr [base + disp]`.
    pub(super) fn cmp_rm(&mut self, dst: u8, base: u8, disp: i32) {
        self.op_mem(true, &[0x3B], dst, base, disp);
    }

    /// `alu dst64, qword ptr [base + disp]`.
    pub(super) fn alu_rm(&mut self, op: AluOp, dst: u8, base: u8, disp: i32) {
        let opcode: &[u8] = match op {
            AluOp::Add => &[0x03],
            AluOp::Sub => &[0x2B],
            AluOp::And => &[0x23],
            AluOp::Or => &[0x0B],
            AluOp::Xor => &[0x33],
            AluOp::Mul => &[0x0F, 0xAF],
        };
        self.op_mem(true, opcode, dst, base, disp);
    }

    /// `test r8, imm8` on the low byte of `reg`.
    pub(super) fn test_ri8(&mut self, reg: u8, imm: u8) {
        if reg == RAX {
            self.buf.push(0xA8);
        } else {
            self.op_rr(false, &[0xF6], 0, reg, (4..8).contains(&reg));
        }
        self.buf.push(imm);
    }

    /// `test byte ptr [base + disp], imm8`.
    pub(super) fn test_mi8(&mut self, base: u8, disp: i32, imm: u8) {
        self.op_mem(false, &[0xF6], 0, base, disp);
        self.buf.push(imm);
    }

    /// `jmp r64`.
    pub(super) fn jmp_reg(&mut self, target: u8) {
        self.op_rr(false, &[0xFF], 4, target, false);
    }

    /// `jmp rel8`; returns the offset of the rel8 displacement byte.
    pub(super) fn jmp8(&mut self) -> usize {
        self.buf.push(0xEB);
        let p = self.buf.len();
        self.buf.push(0);
        p
    }

    /// `jcc rel8`; returns the offset of the rel8 displacement byte.
    pub(super) fn jcc8(&mut self, c: Cond) -> usize {
        self.buf.push(0x70 + cond_code(c));
        let p = self.buf.len();
        self.buf.push(0);
        p
    }

    /// Patch a `jmp8` / `jcc8` displacement byte to reach `target_pos`.
    pub(super) fn patch_rel8(&mut self, patch_pos: usize, target_pos: usize) {
        let delta = target_pos as isize - (patch_pos as isize + 1);
        let rel = i8::try_from(delta).expect("x86-64 rel8 branch target out of range");
        self.buf[patch_pos] = rel as u8;
    }

    /// `stc` (set carry flag).
    pub(super) fn stc(&mut self) {
        self.buf.push(0xF9);
    }

    /// `clc` (clear carry flag).
    pub(super) fn clc(&mut self) {
        self.buf.push(0xF8);
    }

    /// `int3` (trap / alignment padding).
    pub(super) fn int3(&mut self) {
        self.buf.push(0xCC);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::x86_64::{RBP, RBX, RCX, RDI, RDX, RSI, R8, R10, R11, R15};

    #[test]
    fn test_ri8_encodings_cover_all_reg_classes() {
        let cases: &[(u8, u8, &[u8])] = &[
            (RAX, 0x0F, &[0xA8, 0x0F]),
            (RCX, 0x0F, &[0xF6, 0xC1, 0x0F]),
            (RBX, 0x3F, &[0xF6, 0xC3, 0x3F]),
            (RSP, 0x03, &[0x40, 0xF6, 0xC4, 0x03]),
            (RBP, 0x03, &[0x40, 0xF6, 0xC5, 0x03]),
            (RSI, 0x03, &[0x40, 0xF6, 0xC6, 0x03]),
            (RDI, 0x03, &[0x40, 0xF6, 0xC7, 0x03]),
            (R8, 0x07, &[0x41, 0xF6, 0xC0, 0x07]),
            (R15, 0x7F, &[0x41, 0xF6, 0xC7, 0x7F]),
        ];
        for &(reg, imm, expected) in cases {
            let mut e = X86Emitter::new();
            e.test_ri8(reg, imm);
            assert_eq!(e.buf, expected, "test_ri8(reg={reg}, imm={imm:#x})");
        }
    }

    #[test]
    fn sib_and_helper_instructions_match_expected_encodings() {
        let mut e = X86Emitter::new();
        e.cmp_sib_r32(RCX, RDX, 8, R11);
        assert_eq!(e.buf, &[0x44, 0x39, 0x1C, 0xD1]);

        e.buf.clear();
        e.lea_sib(RCX, RCX, RDX, 8);
        assert_eq!(e.buf, &[0x48, 0x8D, 0x0C, 0xD1]);

        e.buf.clear();
        e.lea_sib(RDX, RDX, RDX, 2);
        assert_eq!(e.buf, &[0x48, 0x8D, 0x14, 0x52]);

        e.buf.clear();
        e.cmp_sib_r32(RCX, RDX, 4, R11);
        assert_eq!(e.buf, &[0x44, 0x39, 0x1C, 0x91]);

        e.buf.clear();
        e.lea_sib(RCX, RCX, RDX, 4);
        assert_eq!(e.buf, &[0x48, 0x8D, 0x0C, 0x91]);

        e.buf.clear();
        e.jmp_reg(R10);
        assert_eq!(e.buf, &[0x41, 0xFF, 0xE2]);
    }
}
