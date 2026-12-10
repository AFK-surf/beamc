#!/usr/bin/env python3
"""
Pipeline A: Differential Fuzzing of Lean x86-64 & AArch64 ISA Specifications
against real Linux x86-64 hardware and QEMU AArch64 (`qemu-aarch64`).

Executes the EXACT same raw machine-code byte sequences and initial architectural
states through:
  1. Lean native runners (`lake exe x86_diff_runner` / `lake exe a64_diff_runner`)
     backed by proven-sound `x86StepExec` / `a64StepExec` / `a64NativeStepExec`.
  2. Real x86-64 CPU (`x86_harness`) / QEMU AArch64 (`qemu-aarch64 a64_harness`).

Compares every bit of GPRs, FP regs, defined condition flags, and 256-byte scratch
memory, reporting exact coverage by instruction category and any mismatches.
"""

import argparse
import collections
import concurrent.futures
import json
import os
import random
import struct
import subprocess
import sys
import time
from pathlib import Path

SCRATCH_SIZE = 256

INT64_EXTREMES = [
    0,
    1,
    2,
    3,
    7,
    8,
    15,
    16,
    31,
    32,
    63,
    64,
    127,
    128,
    255,
    256,
    0x7FFF,
    0x8000,
    0xFFFF,
    0x7FFF_FFFF,
    0x8000_0000,
    0xFFFF_FFFF,
    (1 << 52) - 1,
    1 << 52,
    (1 << 52) + 1,
    (1 << 53) - 1,
    1 << 53,
    (1 << 53) + 1,
    (1 << 53) + 2,
    (1 << 53) + 3,
    (1 << 59) - 1,
    (1 << 64) - (1 << 59),
    (1 << 62),
    (1 << 64) - (1 << 62),
    0x7FFF_FFFF_FFFF_FFFF,  # INT64_MAX
    0x7FFF_FFFF_FFFF_FFFE,
    0x8000_0000_0000_0000,  # INT64_MIN
    0x8000_0000_0000_0001,
    0xFFFF_FFFF_FFFF_FFFF,  # -1 / UINT64_MAX
    0xFFFF_FFFF_FFFF_FFFE,  # -2
    0xFFFF_FFFF_FFFF_FFFD,  # -3
    0xFFFF_FFFF_FFFF_FF80,  # -128
    0xFFFF_FFFF_8000_0000,  # INT32_MIN sign-extended
    0x5555_5555_5555_5555,
    0xAAAA_AAAA_AAAA_AAAA,
    0x0000_0001_0000_0000,  # 2^32
    0x0000_0000_FFFF_FFFF,
    0xFFFF_FFFF_0000_0000,
]

# Finite IEEE-754 binary64 bit patterns including rounding boundaries, subnormals, ±0.0
F64_FINITE_EXTREMES = [
    0x0000_0000_0000_0000,  # +0.0
    0x8000_0000_0000_0000,  # -0.0
    0x3FF0_0000_0000_0000,  # +1.0
    0xBFF0_0000_0000_0000,  # -1.0
    0x4000_0000_0000_0000,  # +2.0
    0xC000_0000_0000_0000,  # -2.0
    0x3FE0_0000_0000_0000,  # +0.5 (odd negative exp -1!)
    0xBFE0_0000_0000_0000,  # -0.5
    0x3FD0_0000_0000_0000,  # +0.25 (even negative exp -2)
    0x3FC0_0000_0000_0000,  # +0.125 (odd negative exp -3!)
    0x3FE8_0000_0000_0000,  # +0.75
    0x3FF8_0000_0000_0000,  # +1.5
    0x4004_0000_0000_0000,  # +2.5
    0x4008_0000_0000_0000,  # +3.0
    0x4010_0000_0000_0000,  # +4.0
    0x3FB9_9999_9999_999A,  # +0.1
    0x0000_0000_0000_0001,  # smallest +subnormal (2^-1074)
    0x8000_0000_0000_0001,  # smallest -subnormal
    0x0000_0000_0000_0002,  # 2^-1073 (odd subnormal!)
    0x0000_0000_0000_0003,
    0x000F_FFFF_FFFF_FFFF,  # largest +subnormal
    0x800F_FFFF_FFFF_FFFF,  # largest -subnormal
    0x000F_FFFF_FFFF_FFFE,
    0x0010_0000_0000_0000,  # smallest +normal (2^-1022)
    0x8010_0000_0000_0000,  # smallest -normal
    0x0010_0000_0000_0001,
    0x0020_0000_0000_0000,  # 2^-1021 (odd normal!)
    0x7FEF_FFFF_FFFF_FFFF,  # largest finite +double
    0xFFEF_FFFF_FFFF_FFFF,  # largest finite -double
    0x7FEF_FFFF_FFFF_FFFE,
    0x4330_0000_0000_0000,  # 2^52
    0x432F_FFFF_FFFF_FFFF,  # 2^52 - 0.5
    0x4330_0000_0000_0001,  # 2^52 + 1
    0x4340_0000_0000_0000,  # 2^53
    0x433F_FFFF_FFFF_FFFF,  # 2^53 - 1
    0x4340_0000_0000_0001,  # 2^53 + 2
    0x43DF_FFFF_FFFF_FFFF,  # largest double < 2^63 (2^63 - 1024)
    0xC3E0_0000_0000_0000,  # -2^63 (exact INT64_MIN)
    0xC3DF_FFFF_FFFF_FFFF,  # -(2^63 - 1024)
    0x43E0_0000_0000_0000,  # +2^63 (out of truncInRange)
    0xC3E0_0000_0000_0001,  # -2^63 - 2048 (out of truncInRange)
    0x3FDF_FFFF_FFFF_FFFF,  # 0.5 - 2^-54
    0x3FE0_0000_0000_0001,  # 0.5 + 2^-53
    0x3FF0_0000_0000_0001,  # 1.0 + 2^-52
    0x41D0_0000_0000_0000,  # 2^30
    0x2000_0000_0000_0000,  # small positive
    0x6000_0000_0000_0000,  # large positive
]

F64_NONFINITE = [
    0x7FF0_0000_0000_0000,  # +Inf
    0xFFF0_0000_0000_0000,  # -Inf
    0x7FF8_0000_0000_0000,  # canonical +qNaN
    0xFFF8_0000_0000_0000,  # -qNaN
    0x7FF8_0000_0000_0001,  # payload qNaN
    0x7FF0_0000_0000_0001,  # +sNaN
    0xFFF0_0000_0000_0001,  # -sNaN
    0x7FF4_0000_0000_0001,  # sNaN with payload
]

F64_ALL_EXTREMES = F64_FINITE_EXTREMES + F64_NONFINITE

F64_POS_FINITE = [x for x in F64_FINITE_EXTREMES if (x >> 63) == 0] + [0x8000_0000_0000_0000]
F64_NONZERO_FINITE = [x for x in F64_FINITE_EXTREMES if (x & 0x7FFF_FFFF_FFFF_FFFF) != 0]
F64_TRUNC_IN_RANGE = [
    x for x in F64_FINITE_EXTREMES
    if x not in (0x7FEF_FFFF_FFFF_FFFF, 0xFFEF_FFFF_FFFF_FFFF, 0x7FEF_FFFF_FFFF_FFFE,
                 0x43E0_0000_0000_0000, 0xC3E0_0000_0000_0001, 0x6000_0000_0000_0000)
]


def is_nan_f64(bits: int) -> bool:
    return ((bits >> 52) & 0x7FF) == 0x7FF and (bits & ((1 << 52) - 1)) != 0


def rand_u64(rng: random.Random) -> int:
    if rng.random() < 0.72:
        return rng.choice(INT64_EXTREMES)
    return rng.getrandbits(64)


def rand_f64(rng: random.Random, pool=None) -> int:
    if pool is not None:
        if rng.random() < 0.85:
            return rng.choice(pool)
        # Random finite double with controlled exponent
        if pool is F64_POS_FINITE:
            sign = 0
            exp = rng.randint(0, 2046)
            frac = rng.getrandbits(52)
            return (sign << 63) | (exp << 52) | frac
        if pool is F64_TRUNC_IN_RANGE:
            sign = rng.randint(0, 1)
            exp = rng.randint(0, 1023 + 62)
            frac = rng.getrandbits(52)
            return (sign << 63) | (exp << 52) | frac
        if pool is F64_NONZERO_FINITE:
            sign = rng.randint(0, 1)
            exp = rng.randint(1, 2046)
            frac = rng.getrandbits(52)
            return (sign << 63) | (exp << 52) | frac
    if rng.random() < 0.80:
        return rng.choice(F64_FINITE_EXTREMES)
    sign = rng.randint(0, 1)
    exp = rng.randint(0, 2046)
    frac = rng.getrandbits(52)
    return (sign << 63) | (exp << 52) | frac


def rand_scratch(rng: random.Random) -> bytes:
    words = [rand_u64(rng) for _ in range(SCRATCH_SIZE // 8)]
    return b"".join(struct.pack("<Q", w) for w in words)


# =============================================================================
# x86-64 Instruction Encoders (covering EVERY ExecX86 constructor)
# =============================================================================

def x86_rex(w: int, r: int, x: int, b: int, force: bool = False) -> bytes:
    v = 0x40 | ((w & 1) << 3) | (((r >> 3) & 1) << 2) | (((x >> 3) & 1) << 1) | ((b >> 3) & 1)
    if v != 0x40 or force:
        return bytes([v])
    return b""


def x86_modrm_rr(reg: int, rm: int) -> bytes:
    return bytes([0xC0 | ((reg & 7) << 3) | (rm & 7)])


def x86_modrm_mem(reg: int, base: int, disp: int) -> bytes:
    b3 = base & 7
    r3 = reg & 7
    sib = bytes([0x24]) if b3 == 4 else b""
    if disp == 0 and b3 != 5:
        return bytes([(r3 << 3) | b3]) + sib
    elif -128 <= disp <= 127:
        return bytes([0x40 | (r3 << 3) | b3]) + sib + struct.pack("<b", disp)
    else:
        return bytes([0x80 | (r3 << 3) | b3]) + sib + struct.pack("<i", disp)


X86_MODELED_CCS = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15]
X86_INT_CCS = [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15]


def gen_x86_case(idx: int, rng: random.Random, scratch_base: int, emitted_slices: list):
    """Return (case_dict) for x86-64 differential fuzzing."""
    gprs = [rand_u64(rng) for _ in range(16)]
    xmms = [rand_f64(rng) for _ in range(16)]
    # Random valid initial RFLAGS (CF=0x1, PF=0x4, ZF=0x40, SF=0x80, OF=0x800)
    flags = 0
    for bit in (0x001, 0x004, 0x040, 0x080, 0x800):
        if rng.randint(0, 1):
            flags |= bit
    scratch = rand_scratch(rng)
    meta = {
        "kind": "",
        "imul_flags": False,
        "allow_nan_xmms": set(),
        "call_stack_slot": None,
        "expect_stuck": False,
    }

    # First 5 targeted adversarial / regression cases
    if idx == 0:
        # Known bug #1 regression: 4a 8b 04 23 (REX.X=1, SIB index=4 -> R12, not no-index)
        gprs[3] = scratch_base
        gprs[12] = 8
        sc = bytearray(SCRATCH_SIZE)
        sc[0:8] = struct.pack("<Q", 11)
        sc[8:16] = struct.pack("<Q", 22)
        scratch = bytes(sc)
        code = bytes.fromhex("4a8b0423")
        meta["kind"] = "adv_rex_x_sib"
        # The model decodes REX.X SIB index 4 as R12 (SDM vol. 2A 2.2.1.2) and loads the same
        # word as the hardware; it was stuck here only before that fix.
        return code, gprs, xmms, flags, scratch, meta
    if idx == 1:
        # Adversarial: mod=00, SIB base=5 (48 8b 04 25) -> NOT [rbp], requires disp32!
        gprs[5] = scratch_base
        code = bytes.fromhex("488b0425")
        meta["kind"] = "adv_sib_mod00_base5"
        meta["expect_stuck"] = True
        return code, gprs, xmms, flags, scratch, meta
    if idx == 2:
        # Adversarial: sqrtsd on 0.5 (odd negative exponent)
        xmms[0] = 0x3FE0_0000_0000_0000
        code = bytes.fromhex("f20f51c0")
        meta["kind"] = "adv_sqrt_half"
        return code, gprs, xmms, flags, scratch, meta
    if idx == 3:
        # Adversarial: imulRI (0x69) with reg=0 (overlaps aluDigit .Add)
        gprs[0] = 7
        code = bytes.fromhex("4869c003000000")
        meta["kind"] = "adv_imul_ri_reg0"
        meta["imul_flags"] = True
        return code, gprs, xmms, flags, scratch, meta
    if idx == 4:
        # Adversarial: imulRI (0x69) with reg=7 (overlaps cmpRI /7)
        gprs[0] = 7
        gprs[7] = 99
        code = bytes.fromhex("4869f803000000")
        meta["kind"] = "adv_imul_ri_reg7"
        return code, gprs, xmms, flags, scratch, meta
    if idx == 5:
        # Regression #4a: shr $7, %rax; seto %al -> OF is undefined for shift > 1, Lean must be STUCK!
        gprs[0] = 0x8000_0000_0000_0000
        flags = 0
        code = bytes.fromhex("48c1e8070f90c0")
        meta["kind"] = "adv_shift_gt1_seto"
        meta["expect_stuck"] = True
        return code, gprs, xmms, flags, scratch, meta
    if idx == 6:
        # Regression #4b: imul %rbx, %rax; setl %al -> SF is undefined after imul, Lean must be STUCK!
        gprs[0] = 0xFFFF_FFFF_FFFF_FFFF
        gprs[3] = 1
        flags = 0
        code = bytes.fromhex("480fafc30f9cc0")
        meta["kind"] = "adv_imul_setl"
        meta["expect_stuck"] = True
        return code, gprs, xmms, flags, scratch, meta
    if idx == 7:
        # Adversarial: cvttsd2si on +2^63 (out of F64.truncInRange) -> Lean must be STUCK!
        xmms[0] = 0x43E0_0000_0000_0000
        code = bytes.fromhex("f2480f2cc0")
        meta["kind"] = "adv_cvttsd2si_oor"
        meta["expect_stuck"] = True
        return code, gprs, xmms, flags, scratch, meta
    if idx in (8, 9):
        # Regression (testRR, the CmpRI r0 0 setup-site encoding): test rax, rax; sete cl; setl dl
        # with rax = 0 (ZF=1, SF=0) and rax = 1 << 63 (ZF=0, SF=1); TEST clears OF, so `setl`
        # (SF != OF) reads SF (`sets` has no rule in the model)
        gprs[0] = 0 if idx == 8 else 0x8000_0000_0000_0000
        code = bytes.fromhex("4885c00f94c10f9cc2")
        meta["kind"] = "reg_test_rax_setcc"
        return code, gprs, xmms, flags, scratch, meta

    # 40% real beamc-core emit_ops slices (sequential cursor to hit all 10 categories evenly!)
    if emitted_slices and (idx % 5 in (0, 1)):
        sl_idx = ((idx // 5) * 2 + (idx % 5)) % len(emitted_slices)
        sl_kind, sl_hex, base_reg, mem_off = emitted_slices[sl_idx]
        code = bytes.fromhex(sl_hex)
        meta["kind"] = f"emit_{sl_kind}"
        if base_reg >= 0:
            slot = rng.randrange(0, SCRATCH_SIZE - 8, 8)
            gprs[base_reg] = (scratch_base + slot - mem_off) & 0xFFFF_FFFF_FFFF_FFFF
        if sl_kind == "float_bin":
            # Ensure finite operands and nonzero divisor for enabled path
            for i in range(16):
                xmms[i] = rand_f64(rng, F64_NONZERO_FINITE)
        elif sl_kind == "float_sqrt_cmp":
            for i in range(16):
                xmms[i] = rand_f64(rng, F64_POS_FINITE)
        elif sl_kind == "float_conv":
            for i in range(16):
                xmms[i] = rand_f64(rng, F64_TRUNC_IN_RANGE)
                if 0x7FFF_FFFF_FFFF_FC00 <= gprs[i] <= 0x7FFF_FFFF_FFFF_FFFF:
                    gprs[i] = 0x7FFF_FFFF_FFFF_FC00  # max int64 that rounds < 2^63
        return code, gprs, xmms, flags, scratch, meta

    # 60% direct comprehensive ISA generator covering every ExecX86 constructor
    cat = rng.randrange(20)
    code = bytearray()

    if cat == 0:
        # movRR + movzx8
        meta["kind"] = "isa_mov_movzx"
        for _ in range(rng.randint(1, 3)):
            d, r = rng.randrange(16), rng.randrange(16)
            if rng.randint(0, 1) == 0:
                code += x86_rex(1, r, 0, d) + bytes([0x89]) + x86_modrm_rr(r, d)
            else:
                code += x86_rex(1, d, 0, r) + bytes([0x0F, 0xB6]) + x86_modrm_rr(d, r)
    elif cat == 1:
        # movRI (all 3 encodings: u32 zero-ext, i32 sign-ext C7 /0, movabs imm64)
        meta["kind"] = "isa_mov_ri"
        d = rng.randrange(16)
        form = rng.randrange(3)
        if form == 0:
            imm32 = rng.choice([0, 1, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF, rng.getrandbits(32)])
            code += x86_rex(0, 0, 0, d) + bytes([0xB8 | (d & 7)]) + struct.pack("<I", imm32)
        elif form == 1:
            imm32 = rng.choice([0, 1, -1, -128, 127, -2147483648, 2147483647, rng.randint(-2**31, 2**31 - 1)])
            code += x86_rex(1, 0, 0, d) + bytes([0xC7]) + x86_modrm_rr(0, d) + struct.pack("<i", imm32)
        else:
            imm64 = rand_u64(rng)
            code += x86_rex(1, 0, 0, d) + bytes([0xB8 | (d & 7)]) + struct.pack("<Q", imm64)
    elif cat == 2:
        # aluRR (Add/Sub/And/Or/Xor)
        meta["kind"] = "isa_alu_rr"
        op = rng.choice([0x01, 0x29, 0x21, 0x09, 0x31])
        d, r = rng.randrange(16), rng.randrange(16)
        code += x86_rex(1, r, 0, d) + bytes([op]) + x86_modrm_rr(r, d)
    elif cat == 3:
        # imulRR (0F AF) + imulRI (69)
        meta["kind"] = "isa_imul"
        meta["imul_flags"] = True
        d, r = rng.randrange(16), rng.randrange(16)
        if rng.randint(0, 1) == 0:
            code += x86_rex(1, d, 0, r) + bytes([0x0F, 0xAF]) + x86_modrm_rr(d, r)
        else:
            imm32 = rng.choice([0, 1, -1, 2, -2, 3, -2147483648, 2147483647, rng.randint(-2**31, 2**31 - 1)])
            code += x86_rex(1, d, 0, r) + bytes([0x69]) + x86_modrm_rr(d, r) + struct.pack("<i", imm32)
    elif cat == 4:
        # aluRI (0x83 imm8 and 0x81 imm32)
        meta["kind"] = "isa_alu_ri"
        dig = rng.choice([0, 1, 4, 5, 6])
        d = rng.randrange(16)
        if rng.randint(0, 1) == 0:
            imm8 = rng.choice([0, 1, -1, 127, -128, rng.randint(-128, 127)])
            code += x86_rex(1, 0, 0, d) + bytes([0x83]) + x86_modrm_rr(dig, d) + struct.pack("<b", imm8)
        else:
            imm32 = rng.choice([0, 1, -1, 128, -129, 2147483647, -2147483648, rng.randint(-2**31, 2**31 - 1)])
            code += x86_rex(1, 0, 0, d) + bytes([0x81]) + x86_modrm_rr(dig, d) + struct.pack("<i", imm32)
    elif cat == 5:
        # shift (Shl=4, Shr=5, Sar=7, including amt=0, 1, 2..63, >=64)
        meta["kind"] = "isa_shift"
        dig = rng.choice([4, 5, 7])
        d = rng.randrange(16)
        amt = rng.choice([0, 1, 1, 1, 2, 3, 7, 15, 31, 32, 62, 63, 64, 65, 127, 255])
        code += x86_rex(1, 0, 0, d) + bytes([0xC1]) + x86_modrm_rr(dig, d) + bytes([amt])
    elif cat == 6:
        # cmpRR / testRR / cmpRI + setCC (including forced REX for regs 4..7)
        meta["kind"] = "isa_cmp_setcc"
        a, b = rng.randrange(16), rng.randrange(16)
        if rng.randint(0, 1) == 0:
            code += x86_rex(1, b, 0, a) + bytes([0x39]) + x86_modrm_rr(b, a)
        elif rng.randint(0, 2) == 0:
            # testRR (0x85 /r): `test rax, rax` is the CmpRI r0 0 setup-site encoding
            code += x86_rex(1, b, 0, a) + bytes([0x85]) + x86_modrm_rr(b, a)
        elif rng.randint(0, 1) == 0:
            imm8 = rng.randint(-128, 127)
            code += x86_rex(1, 0, 0, a) + bytes([0x83]) + x86_modrm_rr(7, a) + struct.pack("<b", imm8)
        else:
            imm32 = rng.randint(-2**31, 2**31 - 1)
            code += x86_rex(1, 0, 0, a) + bytes([0x81]) + x86_modrm_rr(7, a) + struct.pack("<i", imm32)
        cc = rng.choice(X86_INT_CCS)
        d = rng.randrange(16)
        force_rex = (4 <= d < 8)
        code += x86_rex(0, 0, 0, d, force=force_rex) + bytes([0x0F, 0x90 + cc]) + x86_modrm_rr(0, d)
    elif cat == 7:
        # load64 / store64 / lea64 with all 16 base regs (especially RSP=4, RBP=5, R12=12, R13=13)
        meta["kind"] = "isa_mem64"
        base = rng.choice([0, 3, 4, 5, 12, 13, rng.randrange(16)])
        disp = rng.choice([0, 8, -8, 120, -128, 128, -256, 4096, -4096])
        slot = rng.randrange(0, SCRATCH_SIZE - 8, 8)
        gprs[base] = (scratch_base + slot - disp) & 0xFFFF_FFFF_FFFF_FFFF
        r = (base + rng.randint(1, 15)) % 16
        d = (base + rng.randint(1, 15)) % 16
        # store64, load64, lea64
        code += x86_rex(1, r, 0, base) + bytes([0x89]) + x86_modrm_mem(r, base, disp)
        code += x86_rex(1, d, 0, base) + bytes([0x8B]) + x86_modrm_mem(d, base, disp)
        d2 = (base + rng.randint(1, 15)) % 16
        code += x86_rex(1, d2, 0, base) + bytes([0x8D]) + x86_modrm_mem(d2, base, disp)
    elif cat == 8:
        # loadSD / storeSD
        meta["kind"] = "isa_mem_sd"
        base = rng.choice([0, 4, 5, 12, 13, rng.randrange(16)])
        disp = rng.choice([0, 8, -8, 127, -128, 512, -512])
        slot = rng.randrange(0, SCRATCH_SIZE - 8, 8)
        gprs[base] = (scratch_base + slot - disp) & 0xFFFF_FFFF_FFFF_FFFF
        fx = rng.randrange(16)
        fy = rng.randrange(16)
        code += bytes([0xF2]) + x86_rex(0, fx, 0, base) + bytes([0x0F, 0x11]) + x86_modrm_mem(fx, base, disp)
        code += bytes([0xF2]) + x86_rex(0, fy, 0, base) + bytes([0x0F, 0x10]) + x86_modrm_mem(fy, base, disp)
    elif cat in (9, 10):
        # floatSD (addsd=58, subsd=5C, mulsd=59, divsd=5E) on finite extreme values
        meta["kind"] = "isa_float_bin"
        op2 = rng.choice([0x58, 0x5C, 0x59, 0x5E])
        d, r = rng.randrange(16), rng.randrange(16)
        xmms[d] = rand_f64(rng, F64_FINITE_EXTREMES)
        xmms[r] = rand_f64(rng, F64_NONZERO_FINITE if op2 == 0x5E else F64_FINITE_EXTREMES)
        if op2 == 0x5E and d == r and (xmms[r] & 0x7FFF_FFFF_FFFF_FFFF) == 0:
            xmms[r] = 0x3FF0_0000_0000_0000
        code += bytes([0xF2]) + x86_rex(0, d, 0, r) + bytes([0x0F, op2]) + x86_modrm_rr(d, r)
    elif cat == 11:
        # subSDNonfiniteSelf (subsd xmm, xmm on ±Inf / qNaN / sNaN)
        meta["kind"] = "isa_subsd_nonfinite"
        d = rng.randrange(16)
        xmms[d] = rng.choice(F64_NONFINITE)
        meta["allow_nan_xmms"].add(d)
        code += bytes([0xF2]) + x86_rex(0, d, 0, d) + bytes([0x0F, 0x5C]) + x86_modrm_rr(d, d)
    elif cat == 12:
        # sqrtSD on positive finite & ±0.0 & subnormals & odd negative exponents
        meta["kind"] = "isa_sqrtsd"
        d, r = rng.randrange(16), rng.randrange(16)
        xmms[r] = rand_f64(rng, F64_POS_FINITE)
        code += bytes([0xF2]) + x86_rex(0, d, 0, r) + bytes([0x0F, 0x51]) + x86_modrm_rr(d, r)
    elif cat == 13:
        # ucomisd (all combinations including ±0.0, ±Inf, qNaN, sNaN, subnormals) + setCC/jcc
        meta["kind"] = "isa_ucomisd"
        a, b = rng.randrange(16), rng.randrange(16)
        xmms[a] = rand_f64(rng, F64_ALL_EXTREMES)
        xmms[b] = rand_f64(rng, F64_ALL_EXTREMES)
        code += bytes([0x66]) + x86_rex(0, a, 0, b) + bytes([0x0F, 0x2E]) + x86_modrm_rr(a, b)
        cc = rng.choice(X86_MODELED_CCS)
        d = rng.randrange(16)
        code += x86_rex(0, 0, 0, d, force=(4 <= d < 8)) + bytes([0x0F, 0x90 + cc]) + x86_modrm_rr(0, d)
    elif cat == 14:
        # cvtsi2sd + cvttsd2si (distinct f1 != f2 so cvtsi2sd(INT64_MAX)->2^63 doesn't clobber f2)
        meta["kind"] = "isa_float_conv"
        g1, g2 = rng.randrange(16), rng.randrange(16)
        f1 = rng.randrange(16)
        f2 = (f1 + rng.randint(1, 15)) % 16
        xmms[f2] = rand_f64(rng, F64_TRUNC_IN_RANGE)
        code += bytes([0xF2]) + x86_rex(1, f1, 0, g1) + bytes([0x0F, 0x2A]) + x86_modrm_rr(f1, g1)
        code += bytes([0xF2]) + x86_rex(1, g2, 0, f2) + bytes([0x0F, 0x2C]) + x86_modrm_rr(g2, f2)
    elif cat == 15:
        # xorpsSelf + movaps + movqFG + movqGF
        meta["kind"] = "isa_fp_moves"
        f1, f2 = rng.randrange(16), rng.randrange(16)
        g1, g2 = rng.randrange(16), rng.randrange(16)
        code += x86_rex(0, f1, 0, f1) + bytes([0x0F, 0x57]) + x86_modrm_rr(f1, f1)
        code += bytes([0x66]) + x86_rex(1, f1, 0, g1) + bytes([0x0F, 0x6E]) + x86_modrm_rr(f1, g1)
        code += x86_rex(0, f2, 0, f1) + bytes([0x0F, 0x28]) + x86_modrm_rr(f2, f1)
        code += bytes([0x66]) + x86_rex(1, f2, 0, g2) + bytes([0x0F, 0x7E]) + x86_modrm_rr(f2, g2)
    elif cat == 16:
        # jmp + jcc (all 14 modeled CCs, forward branch over an add)
        meta["kind"] = "isa_jcc"
        cc = rng.choice(X86_MODELED_CCS)
        d = rng.randrange(16)
        body = x86_rex(1, 0, 0, d) + bytes([0x83]) + x86_modrm_rr(0, d) + bytes([1])
        code += bytes([0x0F, 0x80 | cc]) + struct.pack("<i", len(body)) + body
    elif cat == 17:
        # call + ret (local helper subroutine using RSP inside scratch!)
        meta["kind"] = "isa_call_ret"
        slot = rng.randrange(16, SCRATCH_SIZE - 16, 8)
        gprs[4] = scratch_base + slot  # RSP
        meta["call_stack_slot"] = slot - 8
        d = rng.choice([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
        # call helper; jmp end; helper: add d, 7; ret; end:
        helper = x86_rex(1, 0, 0, d) + bytes([0x83]) + x86_modrm_rr(0, d) + bytes([7, 0xC3])
        jmp_end = bytes([0xE9]) + struct.pack("<i", len(helper))
        call_helper = bytes([0xE8]) + struct.pack("<i", len(jmp_end))
        code += call_helper + jmp_end + helper
    else:
        # Multi-instruction random straight-line sequence (3-7 instructions)
        meta["kind"] = "isa_multi"
        for _ in range(rng.randint(3, 7)):
            sub = rng.randrange(6)
            if sub == 0:
                op = rng.choice([0x01, 0x29, 0x21, 0x09, 0x31])
                d, r = rng.randrange(16), rng.randrange(16)
                code += x86_rex(1, r, 0, d) + bytes([op]) + x86_modrm_rr(r, d)
            elif sub == 1:
                dig = rng.choice([0, 1, 4, 5, 6])
                d = rng.randrange(16)
                code += x86_rex(1, 0, 0, d) + bytes([0x83]) + x86_modrm_rr(dig, d) + struct.pack("<b", rng.randint(-128, 127))
            elif sub == 2:
                d, r = rng.randrange(16), rng.randrange(16)
                code += x86_rex(1, r, 0, d) + bytes([0x89]) + x86_modrm_rr(r, d)
            elif sub == 3:
                d = rng.randrange(16)
                code += x86_rex(1, 0, 0, d) + bytes([0xC1]) + x86_modrm_rr(rng.choice([4, 5, 7]), d) + bytes([rng.choice([0, 1])])
            elif sub == 4:
                d, r = rng.randrange(16), rng.randrange(16)
                code += x86_rex(1, d, 0, r) + bytes([0x0F, 0xB6]) + x86_modrm_rr(d, r)
            else:
                a, b = rng.randrange(16), rng.randrange(16)
                code += x86_rex(1, b, 0, a) + bytes([0x39]) + x86_modrm_rr(b, a)

    return bytes(code), gprs, xmms, flags, scratch, meta


# =============================================================================
# AArch64 Instruction Encoders (covering EVERY ExecA64 + A64NativeStep ctor)
# =============================================================================

# Valid 13-bit N:immr:imms bitmask encodings across all element sizes (2,4,8,16,32,64)
def build_valid_a64_bitmasks():
    valid = []
    for n_bit, imms_prefix, width in [
        (1, 0x00, 64),
        (0, 0x00, 32),
        (0, 0x20, 16),
        (0, 0x30, 8),
        (0, 0x38, 4),
        (0, 0x3C, 2),
    ]:
        for s in range(width - 1):
            for r in range(width):
                imms = imms_prefix | s
                bm = (n_bit << 12) | (r << 6) | imms
                valid.append(bm)
    return valid


A64_VALID_BITMASKS = build_valid_a64_bitmasks()


def w32(w: int) -> bytes:
    return struct.pack("<I", w & 0xFFFF_FFFF)


# Native runs on macOS: Darwin reserves x18 (it may be cleared at a context switch), so the
# harness keeps its context pointer in x17 for every case.
A64_SAVE17 = False


def gen_a64_case(idx: int, rng: random.Random, scratch_base: int, ctx_addr: int, emitted_slices: list):
    """Return (save_reg, code, xs, sp, ds, nzcv, scratch, meta) for AArch64 fuzzing."""
    save_reg = 17 if (idx % 23 == 0 or A64_SAVE17) else 18
    xs = [rand_u64(rng) for _ in range(31)]
    xs[save_reg] = ctx_addr
    sp = scratch_base + 128
    ds = [rand_f64(rng) for _ in range(32)]
    nzcv = (rng.randrange(16)) << 28
    scratch = rand_scratch(rng)
    meta = {
        "kind": "",
        "allow_nan_ds": set(),
        "expect_stuck": False,
    }

    def pick_gpr(allow_31: bool = False) -> int:
        while True:
            r = rng.randrange(32 if allow_31 else 31)
            if r != save_reg:
                return r

    # Adversarial edge cases first
    if idx == 0:
        # fsqrt d0, d0 on 0.5 (odd negative exponent!)
        ds[0] = 0x3FE0_0000_0000_0000
        meta["kind"] = "adv_fsqrt_half"
        return save_reg, w32(0x1E61C000), xs, sp, ds, nzcv, scratch, meta
    if idx == 1:
        # smulh on INT64_MIN * INT64_MIN
        xs[1] = 0x8000_0000_0000_0000
        xs[2] = 0x8000_0000_0000_0000
        meta["kind"] = "adv_smulh_min"
        return save_reg, w32(0x9B407C00 | (2 << 16) | (1 << 5) | 0), xs, sp, ds, nzcv, scratch, meta
    if idx == 2:
        # Adversarial: fcvtzs on +2^63 (out of F64.truncInRange) -> Lean must be STUCK!
        ds[0] = 0x43E0_0000_0000_0000
        meta["kind"] = "adv_fcvtzs_oor"
        meta["expect_stuck"] = True
        return save_reg, w32(0x9E780000), xs, sp, ds, nzcv, scratch, meta
    if idx in (3, 4):
        # Regression (tbz / tbnz bit numbers 31, 32, 63 with b5 set and clear): each
        # `t(b)z x5, #bit, +8; add xK, xK, #1; nop`, x5 = 1 << 31 | 1 << 63 (idx 3) or ~that (idx 4)
        xs[5] = (1 << 31) | (1 << 63)
        if idx == 4:
            xs[5] ^= 0xFFFF_FFFF_FFFF_FFFF
        code = bytearray()
        for k, (bit, nz) in enumerate([(31, 0), (32, 1), (63, 0), (63, 1)]):
            code += w32(0x36000000 | ((bit >> 5) << 31) | (nz << 24) | ((bit & 31) << 19)
                        | (2 << 5) | 5)
            code += w32(0x91000400 | ((6 + k) << 5) | (6 + k))
            code += w32(0xD503201F)
        meta["kind"] = "reg_tbz_bits"
        return save_reg, bytes(code), xs, sp, ds, nzcv, scratch, meta
    if idx in (5, 6):
        # Regression (cbz / cbnz on x = 1 << 63, and on XZR): `c(b)z xT, +8; add xK, xK, #1; nop`
        xs[5] = 1 << 63
        code = bytearray()
        for k, (rt, nz) in enumerate([(5, 0), (5, 1), (31, 0), (31, 1)]):
            code += w32(0xB4000000 | (nz << 24) | (2 << 5) | rt)
            code += w32(0x91000400 | ((6 + k) << 5) | (6 + k))
            code += w32(0xD503201F)
        meta["kind"] = "reg_cbz_edges"
        return save_reg, bytes(code), xs, sp, ds, nzcv, scratch, meta

    # 40% real beamc-core emit_ops slices (including fuse_mov and branch_island!)
    if emitted_slices and (idx % 5 in (0, 1)):
        save_reg = 18  # emit-a64 avoids x18
        xs[18] = ctx_addr
        sl_idx = ((idx // 5) * 2 + (idx % 5)) % len(emitted_slices)
        sl_kind, sl_hex, base_reg, mem_off = emitted_slices[sl_idx]
        code = bytes.fromhex(sl_hex)
        meta["kind"] = f"emit_{sl_kind}"
        if base_reg == 31:
            slot = rng.randrange(0, SCRATCH_SIZE - 8, 8)
            sp = (scratch_base + slot - mem_off) & 0xFFFF_FFFF_FFFF_FFFF
        elif base_reg >= 0:
            slot = rng.randrange(0, SCRATCH_SIZE - 8, 8)
            xs[base_reg] = (scratch_base + slot - mem_off) & 0xFFFF_FFFF_FFFF_FFFF
        if sl_kind == "float_bin":
            for i in range(32):
                ds[i] = rand_f64(rng, F64_NONZERO_FINITE)
        elif sl_kind == "float_sqrt_cmp":
            for i in range(32):
                ds[i] = rand_f64(rng, F64_POS_FINITE)
        elif sl_kind == "float_conv":
            for i in range(32):
                ds[i] = rand_f64(rng, F64_TRUNC_IN_RANGE)
            for i in range(31):
                if i != save_reg and 0x7FFF_FFFF_FFFF_FC00 <= xs[i] <= 0x7FFF_FFFF_FFFF_FFFF:
                    xs[i] = 0x7FFF_FFFF_FFFF_FC00
        return save_reg, code, xs, sp, ds, nzcv, scratch, meta

    # 60% direct comprehensive AArch64 ISA generator covering every ExecA64 constructor
    cat = rng.randrange(21)
    code = bytearray()

    if cat == 0:
        # movWide: movz (2), movn (0), movk (3)
        meta["kind"] = "isa_mov_wide"
        for _ in range(rng.randint(1, 4)):
            opc = rng.choice([0, 2, 3])
            rd = pick_gpr(allow_31=True)
            imm16 = rng.choice([0, 1, 0xFFFF, rng.getrandbits(16)])
            hw = rng.randrange(4)
            code += w32(0x92800000 | (opc << 29) | (hw << 21) | (imm16 << 5) | rd)
    elif cat == 1:
        # addSubImm (including SP as rn/rd when flags=0, XZR as rd when flags=1)
        meta["kind"] = "isa_add_sub_imm"
        sub = rng.randint(0, 1)
        flags = rng.randint(0, 1)
        lsl = rng.randint(0, 1)
        rd = pick_gpr(allow_31=True)
        rn = pick_gpr(allow_31=True)
        imm12 = rng.choice([0, 1, 8, 16, 4095, rng.randrange(4096)])
        code += w32(0x91000000 | (sub << 30) | (flags << 29) | (lsl << 22) | (imm12 << 10) | (rn << 5) | rd)
    elif cat == 2:
        # addSubReg (sh=0 LSL, 1 LSR, 2 ASR)
        meta["kind"] = "isa_add_sub_reg"
        sub = rng.randint(0, 1)
        flags = rng.randint(0, 1)
        sh = rng.randrange(3)
        amt = rng.choice([0, 1, 7, 31, 63, rng.randrange(64)])
        rd = pick_gpr(allow_31=True)
        rn = pick_gpr(allow_31=True)
        rm = pick_gpr(allow_31=True)
        code += w32(0x8B000000 | (sub << 30) | (flags << 29) | (sh << 22) | (rm << 16) | (amt << 10) | (rn << 5) | rd)
    elif cat == 3:
        # addExt (add Xd|SP, Xn|SP, Xm, uxtx)
        meta["kind"] = "isa_add_ext"
        rd = pick_gpr(allow_31=True)
        rn = pick_gpr(allow_31=True)
        rm = pick_gpr(allow_31=True)
        code += w32(0x8B206000 | (rm << 16) | (rn << 5) | rd)
    elif cat == 4:
        # logicReg (and/orr/eor/ands, sh=0..3 including ROR!)
        meta["kind"] = "isa_logic_reg"
        opc = rng.randrange(4)
        sh = rng.randrange(4)
        amt = rng.choice([0, 1, 16, 32, 63, rng.randrange(64)])
        rd = pick_gpr(allow_31=True)
        rn = pick_gpr(allow_31=True)
        rm = pick_gpr(allow_31=True)
        code += w32(0x8A000000 | (opc << 29) | (sh << 22) | (rm << 16) | (amt << 10) | (rn << 5) | rd)
    elif cat == 5:
        # logicImm (all valid 13-bit bitmasks, SP vs XZR for rd=31!)
        meta["kind"] = "isa_logic_imm"
        opc = rng.randrange(4)
        rd = pick_gpr(allow_31=True)
        rn = pick_gpr(allow_31=True)
        bm = rng.choice(A64_VALID_BITMASKS)
        code += w32(0x92000000 | (opc << 29) | (bm << 10) | (rn << 5) | rd)
    elif cat == 6:
        # mulAdd (madd/msub) + smulh
        meta["kind"] = "isa_mul_smulh"
        rd = pick_gpr(allow_31=True)
        rn = pick_gpr(allow_31=True)
        rm = pick_gpr(allow_31=True)
        ra = pick_gpr(allow_31=True)
        if rng.randint(0, 1) == 0:
            sub = rng.randint(0, 1)
            code += w32(0x9B000000 | (rm << 16) | (sub << 15) | (ra << 10) | (rn << 5) | rd)
        else:
            code += w32(0x9B407C00 | (rm << 16) | (rn << 5) | rd)
    elif cat == 7:
        # csinc (all 16 condition codes!)
        meta["kind"] = "isa_csinc"
        rd = pick_gpr(allow_31=True)
        rn = pick_gpr(allow_31=True)
        rm = pick_gpr(allow_31=True)
        cond = rng.randrange(16)
        code += w32(0x9A800400 | (rm << 16) | (cond << 12) | (rn << 5) | rd)
    elif cat == 8:
        # ldStImm / ldStUnscaled / ldStReg (GPR)
        meta["kind"] = "isa_mem_gpr"
        rn = 31 if rng.randrange(4) == 0 else pick_gpr()
        rt1 = pick_gpr()
        while rt1 == rn:
            rt1 = pick_gpr()
        rt2 = pick_gpr()
        while rt2 == rn:
            rt2 = pick_gpr()
        mode = rng.randrange(3)
        slot = rng.randrange(0, SCRATCH_SIZE - 8, 8)
        if mode == 0:
            imm12 = rng.choice([0, 1, 2, 15, 100, 4095])
            off = imm12 * 8
            if rn == 31: sp = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            code += w32(0xF9000000 | (imm12 << 10) | (rn << 5) | rt1)  # str
            code += w32(0xF9400000 | (imm12 << 10) | (rn << 5) | rt2)  # ldr
        elif mode == 1:
            simm9 = rng.choice([0, 8, -8, 120, -128, 248, -256])
            if rn == 31: sp = (scratch_base + slot - simm9) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - simm9) & 0xFFFF_FFFF_FFFF_FFFF
            u9 = simm9 & 0x1FF
            code += w32(0xF8000000 | (u9 << 12) | (rn << 5) | rt1)  # stur
            code += w32(0xF8400000 | (u9 << 12) | (rn << 5) | rt2)  # ldur
        else:
            rm = pick_gpr()
            while rm == rn or rm == rt1 or rm == rt2:
                rm = pick_gpr()
            off = rng.choice([0, 8, -8, 40000, -40000])
            xs[rm] = off & 0xFFFF_FFFF_FFFF_FFFF
            if rn == 31: sp = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            code += w32(0xF8206800 | (rm << 16) | (rn << 5) | rt1)  # str reg
            code += w32(0xF8606800 | (rm << 16) | (rn << 5) | rt2)  # ldr reg
    elif cat == 9:
        # ldStImmD / ldStUnscaledD / ldStRegD (FPR)
        meta["kind"] = "isa_mem_fpr"
        rn = 31 if rng.randrange(4) == 0 else pick_gpr()
        dt1, dt2 = rng.randrange(32), rng.randrange(32)
        mode = rng.randrange(3)
        slot = rng.randrange(0, SCRATCH_SIZE - 8, 8)
        if mode == 0:
            imm12 = rng.choice([0, 1, 16, 4095])
            off = imm12 * 8
            if rn == 31: sp = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            code += w32(0xFD000000 | (imm12 << 10) | (rn << 5) | dt1)
            code += w32(0xFD400000 | (imm12 << 10) | (rn << 5) | dt2)
        elif mode == 1:
            simm9 = rng.choice([0, 8, -8, 248, -256])
            if rn == 31: sp = (scratch_base + slot - simm9) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - simm9) & 0xFFFF_FFFF_FFFF_FFFF
            u9 = simm9 & 0x1FF
            code += w32(0xFC000000 | (u9 << 12) | (rn << 5) | dt1)
            code += w32(0xFC400000 | (u9 << 12) | (rn << 5) | dt2)
        else:
            rm = pick_gpr()
            while rm == rn:
                rm = pick_gpr()
            off = rng.choice([0, 8, -8, 40000, -40000])
            xs[rm] = off & 0xFFFF_FFFF_FFFF_FFFF
            if rn == 31: sp = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            code += w32(0xFC206800 | (rm << 16) | (rn << 5) | dt1)
            code += w32(0xFC606800 | (rm << 16) | (rn << 5) | dt2)
    elif cat in (10, 11):
        # fpBin (fmul=0, fdiv=1, fadd=2, fsub=3) on finite extreme doubles
        meta["kind"] = "isa_fp_bin"
        opc = rng.randrange(4)
        rd, rn, rm = rng.randrange(32), rng.randrange(32), rng.randrange(32)
        ds[rn] = rand_f64(rng, F64_FINITE_EXTREMES)
        ds[rm] = rand_f64(rng, F64_NONZERO_FINITE if opc == 1 else F64_FINITE_EXTREMES)
        if opc == 1 and rn == rm and (ds[rm] & 0x7FFF_FFFF_FFFF_FFFF) == 0:
            ds[rm] = 0x3FF0_0000_0000_0000
        code += w32(0x1E600800 | (rm << 16) | (opc << 12) | (rn << 5) | rd)
    elif cat == 12:
        # fsubNonfiniteSelf
        meta["kind"] = "isa_fsub_nonfinite"
        rd, rn = rng.randrange(32), rng.randrange(32)
        ds[rn] = rng.choice(F64_NONFINITE)
        meta["allow_nan_ds"].add(rd)
        code += w32(0x1E600800 | (rn << 16) | (3 << 12) | (rn << 5) | rd)
    elif cat == 13:
        # fsqrt on positive finite & ±0.0 & subnormals & odd negative exponents
        meta["kind"] = "isa_fsqrt"
        rd, rn = rng.randrange(32), rng.randrange(32)
        ds[rn] = rand_f64(rng, F64_POS_FINITE)
        code += w32(0x1E61C000 | (rn << 5) | rd)
    elif cat == 14:
        # fcmp (all values including ±0.0, ±Inf, qNaN, sNaN) + csinc
        meta["kind"] = "isa_fcmp"
        rn, rm = rng.randrange(32), rng.randrange(32)
        ds[rn] = rand_f64(rng, F64_ALL_EXTREMES)
        ds[rm] = rand_f64(rng, F64_ALL_EXTREMES)
        code += w32(0x1E602000 | (rm << 16) | (rn << 5))
        rd = pick_gpr()
        cond = rng.randrange(16)
        code += w32(0x9A9F07E0 | (cond << 12) | rd)  # cset
    elif cat == 15:
        # scvtf + fcvtzs + fmovDD + fmovDX + fmovXD (distinct d1 != d2)
        meta["kind"] = "isa_fp_conv_mov"
        g1, g2 = pick_gpr(allow_31=True), pick_gpr(allow_31=True)
        d1 = rng.randrange(32)
        d2 = (d1 + rng.randint(1, 31)) % 32
        d3 = rng.randrange(32)
        ds[d2] = rand_f64(rng, F64_TRUNC_IN_RANGE)
        code += w32(0x9E620000 | (g1 << 5) | d1)  # scvtf
        code += w32(0x9E780000 | (d2 << 5) | g2)  # fcvtzs
        code += w32(0x1E604000 | (d1 << 5) | d3)  # fmovDD
        g3 = pick_gpr()
        code += w32(0x9E660000 | (d3 << 5) | g3)  # fmovXD
        code += w32(0x9E670000 | (g3 << 5) | d1)  # fmovDX
    elif cat == 16:
        # bitfieldLsl / bitfieldRight (ubfm lsl, ubfm lsr, sbfm asr)
        meta["kind"] = "isa_bitfield"
        rd = pick_gpr(allow_31=True)
        rn = pick_gpr(allow_31=True)
        n = rng.choice([0, 1, 2, 7, 15, 31, 32, 62, 63])
        form = rng.randrange(3)
        if form == 0:  # LSL #n: ubfm rd, rn, (-n mod 64), (63-n)
            immr = (-n) & 63
            imms = 63 - n
            code += w32(0xD3400000 | (immr << 16) | (imms << 10) | (rn << 5) | rd)
        elif form == 1:  # LSR #n: ubfm rd, rn, n, 63
            code += w32(0xD3400000 | (n << 16) | (63 << 10) | (rn << 5) | rd)
        else:  # ASR #n: sbfm rd, rn, n, 63
            code += w32(0x93400000 | (n << 16) | (63 << 10) | (rn << 5) | rd)
    elif cat == 17:
        # bcond (all 16 conds) / cbz / cbnz / tbz / tbnz + nop + b
        meta["kind"] = "isa_bcond"
        cond = rng.randrange(16)
        rd = pick_gpr()
        form = rng.randrange(4)
        nz = cond & 1
        # Rt may be 31 (XZR) for cbz / tbz
        rt = pick_gpr(allow_31=True)
        if form == 1 and rt < 31 and rng.randint(0, 1) == 0:
            xs[rt] = 0
        if form == 3:
            # Backward branch (negative imm19 / imm14, sign bit set):
            #  0: b +12 (to 12)      4: add rd, rd, #1 (backward target)
            #  8: b +12 (to end 20)  12: cbz/cbnz/tbz/tbnz rt, -8 (to 4)   16: nop
            meta["kind"] = "isa_cbz_back" if rng.randint(0, 1) == 0 else "isa_tbz_back"
            code += w32(0x14000003)
            code += w32(0x91000400 | (rd << 5) | rd)
            code += w32(0x14000003)
            if meta["kind"] == "isa_cbz_back":
                code += w32(0xB4000000 | (nz << 24) | (((-2) & 0x7FFFF) << 5) | rt)
            else:
                bit = rng.randrange(64)
                code += w32(0x36000000 | ((bit >> 5) << 31) | (nz << 24) | ((bit & 31) << 19)
                            | (((-2) & 0x3FFF) << 5) | rt)
            code += w32(0xD503201F)
        else:
            # <branch> +8; add rd, rd, #1; nop
            if form == 0:
                code += w32(0x54000000 | (2 << 5) | cond)
            elif form == 1:
                # cbz / cbnz Xt (64-bit, as a64_pairs emits); Xt = 0 half the time
                meta["kind"] = "isa_cbz"
                code += w32(0xB4000000 | (nz << 24) | (2 << 5) | rt)
            else:
                # tbz / tbnz Rt, #bit (bit 0..63, b5:b40)
                meta["kind"] = "isa_tbz"
                bit = rng.randrange(64)
                code += w32(0x36000000 | ((bit >> 5) << 31) | (nz << 24) | ((bit & 31) << 19)
                            | (2 << 5) | rt)
            code += w32(0x91000400 | (rd << 5) | rd)
            code += w32(0xD503201F)
    elif cat == 18:
        # branchLink (bl) + ret
        meta["kind"] = "isa_bl_ret"
        rd = pick_gpr()
        while rd == 30:
            rd = pick_gpr()
        # 0: bl +8 (to helper at 8)
        # 4: b +12 (to end at 16)
        # 8: add rd, rd, #7
        # 12: ret
        code += w32(0x94000002)
        code += w32(0x14000003)
        code += w32(0x91001C00 | (rd << 5) | rd)
        code += w32(0xD65F03C0)
    else:
        # Multi-instruction random sequence
        meta["kind"] = "isa_multi"
        for _ in range(rng.randint(3, 6)):
            sub = rng.randrange(5)
            rd = pick_gpr(allow_31=True)
            rn = pick_gpr(allow_31=True)
            rm = pick_gpr(allow_31=True)
            if sub == 0:
                code += w32(0x8B000000 | (rng.randint(0, 1) << 30) | (rng.randint(0, 1) << 29)
                            | (rng.randrange(3) << 22) | (rm << 16) | (rng.randrange(64) << 10) | (rn << 5) | rd)
            elif sub == 1:
                code += w32(0x8A000000 | (rng.randrange(4) << 29) | (rng.randrange(4) << 22)
                            | (rm << 16) | (rng.randrange(64) << 10) | (rn << 5) | rd)
            elif sub == 2:
                bm = rng.choice(A64_VALID_BITMASKS)
                code += w32(0x92000000 | (rng.randrange(4) << 29) | (bm << 10) | (rn << 5) | rd)
            elif sub == 3:
                code += w32(0x9B000000 | (rm << 16) | (rng.randint(0, 1) << 15) | (pick_gpr(allow_31=True) << 10) | (rn << 5) | rd)
            else:
                code += w32(0x9A800400 | (rm << 16) | (rng.randrange(16) << 12) | (rn << 5) | rd)

    return save_reg, bytes(code), xs, sp, ds, nzcv, scratch, meta


def run_batch(cmd: list, lines: list, workers: int) -> list:
    if workers <= 1 or len(lines) < 64:
        out = subprocess.check_output(cmd, input="".join(lines), text=True)
        return out.splitlines()
    chunk_size = (len(lines) + workers - 1) // workers
    chunks = [lines[i:i + chunk_size] for i in range(0, len(lines), chunk_size)]
    results = [None] * len(chunks)
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = {
            ex.submit(subprocess.check_output, cmd, input="".join(c), text=True): idx
            for idx, c in enumerate(chunks)
        }
        for f in concurrent.futures.as_completed(futs):
            results[futs[f]] = f.result().splitlines()
    flat = []
    for r in results:
        flat.extend(r)
    return flat


def fuzz_x86(count: int, seed: int, workers: int, x86_harness: Path, x86_lean: Path, helper: Path):
    t0 = time.time()
    base_parts = subprocess.check_output([str(x86_harness), "--print-base"], text=True).strip().split()
    scratch_base = int(base_parts[1], 16)
    code_base = int(base_parts[2], 16)

    # Generate real beamc-core emit_ops slices
    slice_count = max(200, count // 2)
    slice_out = subprocess.check_output([str(helper), "emit-x86", str(slice_count), str(seed)], text=True)
    emitted_slices = []
    for line in slice_out.splitlines():
        p = line.split()
        if len(p) == 5 and p[0] == "SLICE":
            emitted_slices.append((p[1], p[2], int(p[3]), int(p[4])))

    rng = random.Random(seed)
    lines = []
    metas = []
    codes = []
    cat_counts = collections.Counter()

    for idx in range(count):
        code, gprs, xmms, flags, scratch, meta = gen_x86_case(idx, rng, scratch_base, emitted_slices)
        cat_counts[meta["kind"]] += 1
        metas.append(meta)
        codes.append(code.hex())
        line = (
            f"{idx} {code.hex()} "
            + " ".join(f"{x:016x}" for x in gprs)
            + " "
            + " ".join(f"{x:016x}" for x in xmms)
            + f" {flags:04x} {scratch.hex()}\n"
        )
        lines.append(line)

    hw_lines = run_batch([str(x86_harness)], lines, workers)
    lean_lines = run_batch([str(x86_lean), f"{scratch_base:016x}"], lines, workers)

    assert len(hw_lines) == count and len(lean_lines) == count, (
        f"line count mismatch: hw={len(hw_lines)} lean={len(lean_lines)} expected={count}"
    )

    matched = 0
    expected_stuck_ok = 0
    unexpected_stuck = 0
    mismatch_total = 0
    mismatches = []

    for idx in range(count):
        meta = metas[idx]
        hp = hw_lines[idx].split()
        lp = lean_lines[idx].split()

        if meta["expect_stuck"]:
            if lp[0] == "STUCK":
                expected_stuck_ok += 1
            else:
                mismatch_total += 1
                if len(mismatches) < 25:
                    mismatches.append({
                        "id": idx, "kind": meta["kind"], "code": codes[idx],
                        "reason": "expected_lean_stuck_but_accepted",
                        "lean": lean_lines[idx][:200], "hw": hw_lines[idx][:200],
                    })
            continue

        if lp[0] != "OK" or hp[0] != "OK":
            mismatch_total += 1
            if lp[0] == "STUCK":
                unexpected_stuck += 1
                if len(mismatches) < 25:
                    mismatches.append({
                        "id": idx, "kind": meta["kind"], "code": codes[idx],
                        "reason": f"lean_stuck_hw_{hp[0]}",
                    })
            else:
                if len(mismatches) < 25:
                    mismatches.append({
                        "id": idx, "kind": meta["kind"], "code": codes[idx],
                        "reason": f"status_mismatch lean={lp[0]} hw={hp[0]}",
                    })
            continue

        hw_code_base = int(hp[2], 16)
        hw_gprs = [int(x, 16) for x in hp[3:19]]
        hw_xmms = [int(x, 16) for x in hp[19:35]]
        hw_flags = int(hp[35], 16)
        hw_scratch = bytes.fromhex(hp[36])

        ln_gprs = [int(x, 16) for x in lp[3:19]]
        ln_xmms = [int(x, 16) for x in lp[19:35]]
        ln_flags = int(lp[35], 16)
        # Exact defined-flags bitmask exported directly from Lean's X86Flags
        fmask = int(lp[36], 16)
        ln_scratch = bytes.fromhex(lp[37])

        diffs = []
        for r in range(16):
            if hw_gprs[r] != ln_gprs[r]:
                diffs.append(f"GPR[{r}]: hw={hw_gprs[r]:016x} lean={ln_gprs[r]:016x}")
        for r in range(16):
            if hw_xmms[r] != ln_xmms[r]:
                if r in meta["allow_nan_xmms"] and is_nan_f64(hw_xmms[r]) and is_nan_f64(ln_xmms[r]):
                    continue
                diffs.append(f"XMM[{r}]: hw={hw_xmms[r]:016x} lean={ln_xmms[r]:016x}")

        if (hw_flags & fmask) != (ln_flags & fmask):
            diffs.append(f"RFLAGS(mask={fmask:04x}): hw={hw_flags & fmask:04x} lean={ln_flags & fmask:04x}")

        # Scratch memory comparison (normalizing return address pushed by call+ret)
        if hw_scratch != ln_scratch:
            if meta["call_stack_slot"] is not None:
                s = meta["call_stack_slot"]
                hw_ret = struct.unpack_from("<Q", hw_scratch, s)[0]
                ln_ret = struct.unpack_from("<Q", ln_scratch, s)[0]
                adj = bytearray(ln_scratch)
                struct.pack_into("<Q", adj, s, (ln_ret + hw_code_base) & 0xFFFF_FFFF_FFFF_FFFF)
                if hw_scratch != bytes(adj):
                    diffs.append(f"SCRATCH(call_slot={s}): hw_ret={hw_ret:x} ln_ret+base={(ln_ret+hw_code_base):x}")
            else:
                diffs.append("SCRATCH mismatch")

        if diffs:
            mismatch_total += 1
            if len(mismatches) < 25:
                mismatches.append({
                    "id": idx, "kind": meta["kind"], "code": codes[idx],
                    "diffs": diffs[:6],
                })
        else:
            matched += 1

    elapsed = time.time() - t0
    return {
        "isa": "x86-64",
        "total": count,
        "matched": matched,
        "expected_stuck_ok": expected_stuck_ok,
        "unexpected_stuck": unexpected_stuck,
        "mismatch_count": mismatch_total,
        "mismatches": mismatches,
        "categories": dict(sorted(cat_counts.items())),
        "elapsed_sec": round(elapsed, 2),
        "scratch_base": f"{scratch_base:016x}",
        "code_base": f"{code_base:016x}",
    }


def fuzz_a64(count: int, seed: int, workers: int, a64_harness: Path, a64_lean: Path, helper: Path,
             native: bool = False):
    t0 = time.time()
    # QEMU by default; `native` runs the harness directly on AArch64 hardware
    run = [] if native else ["qemu-aarch64"]
    global A64_SAVE17
    A64_SAVE17 = native and sys.platform == "darwin"
    base_parts = subprocess.check_output(
        run + [str(a64_harness), "--print-base"], text=True
    ).strip().split()
    scratch_base = int(base_parts[1], 16)
    code_base = int(base_parts[2], 16)
    ctx_addr = int(base_parts[3], 16)

    slice_count = max(200, count // 2)
    slice_out = subprocess.check_output([str(helper), "emit-a64", str(slice_count), str(seed)], text=True)
    emitted_slices = []
    for line in slice_out.splitlines():
        p = line.split()
        if len(p) == 5 and p[0] == "SLICE":
            emitted_slices.append((p[1], p[2], int(p[3]), int(p[4])))

    rng = random.Random(seed)
    lines = []
    metas = []
    codes = []
    cat_counts = collections.Counter()

    for idx in range(count):
        save_reg, code, xs, sp, ds, nzcv, scratch, meta = gen_a64_case(
            idx, rng, scratch_base, ctx_addr, emitted_slices
        )
        cat_counts[meta["kind"]] += 1
        metas.append(meta)
        codes.append(code.hex())
        line = (
            f"{idx} {save_reg} {code.hex()} "
            + " ".join(f"{x:016x}" for x in xs)
            + f" {sp:016x} "
            + " ".join(f"{x:016x}" for x in ds)
            + f" {nzcv:08x} {scratch.hex()}\n"
        )
        lines.append(line)

    hw_lines = run_batch(run + [str(a64_harness)], lines, workers)
    # Pass code_base so branch islands (`adr x16, #0`) and `bl`/`ret` match bit-for-bit!
    lean_lines = run_batch(
        [str(a64_lean), f"{scratch_base:016x}", f"{code_base:016x}"], lines, workers
    )

    assert len(hw_lines) == count and len(lean_lines) == count, (
        f"line count mismatch: hw={len(hw_lines)} lean={len(lean_lines)} expected={count}"
    )

    matched = 0
    expected_stuck_ok = 0
    unexpected_stuck = 0
    mismatch_total = 0
    mismatches = []
    mismatch_kinds = collections.Counter()

    for idx in range(count):
        meta = metas[idx]
        hp = hw_lines[idx].split()
        lp = lean_lines[idx].split()

        if meta.get("expect_stuck"):
            if lp[0] == "STUCK":
                expected_stuck_ok += 1
            else:
                mismatch_total += 1
                mismatch_kinds[(meta["kind"], "expected_stuck")] += 1
                if len(mismatches) < 25:
                    mismatches.append({
                        "id": idx, "kind": meta["kind"], "code": codes[idx],
                        "reason": "expected_lean_stuck_but_accepted",
                    })
            continue

        if lp[0] != "OK" or hp[0] != "OK":
            mismatch_total += 1
            if lp[0] == "STUCK":
                unexpected_stuck += 1
            reason = f"status_mismatch lean={lp[0]} hw={hp[0]}"
            # Hardware SP alignment check (SP-based access with SP % 16 != 0 faults with SIGBUS):
            # not modelled (TCB-ISA); QEMU user mode does not enforce it.
            if lp[0] == "OK" and hp[0] == "FAULT" and int(lines[idx].split()[34], 16) % 16 != 0:
                reason = "hw_fault_sp_misaligned"
            mismatch_kinds[(meta["kind"], reason)] += 1
            if len(mismatches) < 25 and reason != "hw_fault_sp_misaligned":
                mismatches.append({
                    "id": idx, "kind": meta["kind"], "code": codes[idx],
                    "reason": reason,
                })
            continue

        hw_xs = [int(x, 16) for x in hp[3:34]]
        hw_sp = int(hp[34], 16)
        hw_ds = [int(x, 16) for x in hp[35:67]]
        hw_nzcv = int(hp[67], 16)
        hw_scratch = bytes.fromhex(hp[68])

        ln_xs = [int(x, 16) for x in lp[3:34]]
        ln_sp = int(lp[34], 16)
        ln_ds = [int(x, 16) for x in lp[35:67]]
        ln_nzcv = int(lp[67], 16)
        ln_scratch = bytes.fromhex(lp[68])

        diffs = []
        for r in range(31):
            if hw_xs[r] != ln_xs[r]:
                diffs.append(f"X[{r}]: hw={hw_xs[r]:016x} lean={ln_xs[r]:016x}")
        if hw_sp != ln_sp:
            diffs.append(f"SP: hw={hw_sp:016x} lean={ln_sp:016x}")
        for r in range(32):
            if hw_ds[r] != ln_ds[r]:
                if r in meta["allow_nan_ds"] and is_nan_f64(hw_ds[r]) and is_nan_f64(ln_ds[r]):
                    continue
                diffs.append(f"D[{r}]: hw={hw_ds[r]:016x} lean={ln_ds[r]:016x}")
        if hw_nzcv != ln_nzcv:
            diffs.append(f"NZCV: hw={hw_nzcv:08x} lean={ln_nzcv:08x}")
        if hw_scratch != ln_scratch:
            diffs.append("SCRATCH mismatch")

        if diffs:
            mismatch_total += 1
            mismatch_kinds[(meta["kind"], "state_diff")] += 1
            if len(mismatches) < 25:
                mismatches.append({
                    "id": idx, "kind": meta["kind"], "code": codes[idx],
                    "diffs": diffs[:6],
                })
        else:
            matched += 1

    elapsed = time.time() - t0
    return {
        "isa": "aarch64",
        "total": count,
        "matched": matched,
        "expected_stuck_ok": expected_stuck_ok,
        "unexpected_stuck": unexpected_stuck,
        "mismatch_count": mismatch_total,
        "mismatches": mismatches,
        "mismatch_kinds": {f"{k} {r}": v for (k, r), v in sorted(mismatch_kinds.items())},
        "categories": dict(sorted(cat_counts.items())),
        "elapsed_sec": round(elapsed, 2),
        "scratch_base": f"{scratch_base:016x}",
        "code_base": f"{code_base:016x}",
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--isa", choices=["x86", "a64", "both"], default="both")
    ap.add_argument("--count", type=int, default=50000)
    ap.add_argument("--seed", type=int, default=20261201)
    ap.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 4))
    ap.add_argument("--build-dir", type=Path, required=True)
    ap.add_argument("--lean-bin-dir", type=Path, required=True)
    ap.add_argument("--json-out", type=Path, default=None)
    ap.add_argument("--a64-native", action="store_true",
                    help="run a64_harness directly (AArch64 hardware) instead of under qemu-aarch64")
    args = ap.parse_args()

    x86_harness = args.build_dir / "x86_harness"
    a64_harness = args.build_dir / "a64_harness"
    helper = args.build_dir / "helper-target" / "release" / "beamc-fuzz-helper"
    x86_lean = args.lean_bin_dir / "x86_diff_runner"
    a64_lean = args.lean_bin_dir / "a64_diff_runner"

    reports = []
    if args.isa in ("x86", "both"):
        rep = fuzz_x86(args.count, args.seed, args.workers, x86_harness, x86_lean, helper)
        reports.append(rep)
        print(
            f"[x86-64] total={rep['total']} matched={rep['matched']} "
            f"expected_stuck={rep['expected_stuck_ok']} mismatches={rep['mismatch_count']} "
            f"({rep['elapsed_sec']}s)"
        )
        for m in rep["mismatches"][:10]:
            print("  MISMATCH:", json.dumps(m))

    if args.isa in ("a64", "both"):
        rep = fuzz_a64(args.count, args.seed + 1, args.workers, a64_harness, a64_lean, helper,
                       args.a64_native)
        reports.append(rep)
        print(
            f"[aarch64] total={rep['total']} matched={rep['matched']} "
            f"mismatches={rep['mismatch_count']} ({rep['elapsed_sec']}s)"
        )
        for m in rep["mismatches"][:10]:
            print("  MISMATCH:", json.dumps(m))

    if args.json_out:
        args.json_out.write_text(json.dumps(reports, indent=2))

    total_mismatches = sum(r["mismatch_count"] for r in reports)
    sys.exit(1 if total_mismatches > 0 else 0)


if __name__ == "__main__":
    main()
