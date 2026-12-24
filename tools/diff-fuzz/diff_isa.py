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

The two sides of the x86-64 run may be on different machines: `--x86-record FILE` runs only the
CPU side (needs no Lean) and `--x86-replay FILE` compares a recorded run with the Lean runner.

Every constructor of `ExecX86` / `ExecA64` (read from the Lean source) has to be run by matched cases:
each case is marked with the rules it runs, and a mark is checked against the case's bytes. The `emit_*` and
`*_multi` cases are not marked, but for the load of a branch island (`A64NativeStep.islandLoad`, in no `Exec*`).

exit: 0 every case compared or excused below, every rule covered; 3 a mismatch; 2 not measured (a rule
without a case, nothing matched, too many reruns); anything else: the run failed.
Excused, on AArch64 hardware only, and listed by kind: a case marked as accessing memory through SP, with SP
not a multiple of 16, that ends in SIGBUS (`sp_align_faults`). Neither the model (TCB-ISA) nor QEMU has that
check; such a case that does not fault is a mismatch.
On macOS a difference that looks like an x18 the kernel zeroed (x18 reads 0, or a memory fault) is run again,
alone (`DARWIN_RERUNS`): only one that is there every time counts, and the first differences of the others are
in the report (`reruns`).
Not compared: the register that holds the harness's context (AArch64 x17 / x18), flags the model leaves
undefined, the upper halves of the vector registers, and the relocation-aware machines (x86LTSR / a64LTSR).
"""

import argparse
import collections
import concurrent.futures
import hashlib
import json
import os
import random
import re
import signal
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
# x86-64 Instruction Encoders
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


def x86_modrm_idx(reg: int, base: int, index: int, disp: int, ss: int = 0) -> bytes:
    """[base + 2**ss * index + disp]; `index` is not RSP (that SIB means no index)."""
    sib = bytes([(ss << 6) | ((index & 7) << 3) | (base & 7)])
    r3 = (reg & 7) << 3
    if disp == 0 and base & 7 != 5:
        return bytes([r3 | 4]) + sib
    if -128 <= disp <= 127:
        return bytes([0x40 | r3 | 4]) + sib + struct.pack("<b", disp)
    return bytes([0x80 | r3 | 4]) + sib + struct.pack("<i", disp)


def s64(v: int) -> int:
    v &= 0xFFFF_FFFF_FFFF_FFFF
    return v - (1 << 64) if v >> 63 else v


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
        "code_regs": set(),  # registers that end up holding a code address (the model's code is at 0)
        "cf_undefined": False,  # IDIV leaves CF undefined; the runner's mask always has it
        "rules": [], "branch": None,
    }

    def use(*rules):
        meta["rules"] += rules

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

    # 60% direct ISA generator: every ExecX86 constructor (`rules_of`, asked for in `main`)
    cat = rng.randrange(27)
    code = bytearray()

    if cat == 0:
        # movRR + movzx8
        meta["kind"] = "isa_mov_movzx"
        for _ in range(rng.randint(1, 3)):
            d, r = rng.randrange(16), rng.randrange(16)
            if rng.randint(0, 1) == 0:
                use("movRR")
                code += x86_rex(1, r, 0, d) + bytes([0x89]) + x86_modrm_rr(r, d)
            else:
                use("movzx8")
                code += x86_rex(1, d, 0, r) + bytes([0x0F, 0xB6]) + x86_modrm_rr(d, r)
    elif cat == 1:
        # movRI (all 3 encodings: u32 zero-ext, i32 sign-ext C7 /0, movabs imm64)
        meta["kind"] = "isa_mov_ri"
        use("movRI")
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
        use("aluRR")
        op = rng.choice([0x01, 0x29, 0x21, 0x09, 0x31])
        d, r = rng.randrange(16), rng.randrange(16)
        code += x86_rex(1, r, 0, d) + bytes([op]) + x86_modrm_rr(r, d)
    elif cat == 3:
        # imulRR (0F AF) + imulRI (69)
        meta["kind"] = "isa_imul"
        meta["imul_flags"] = True
        d, r = rng.randrange(16), rng.randrange(16)
        if rng.randint(0, 1) == 0:
            use("aluRR", "aluRR op=mul")
            code += x86_rex(1, d, 0, r) + bytes([0x0F, 0xAF]) + x86_modrm_rr(d, r)
        else:
            use("imulRI")
            imm32 = rng.choice([0, 1, -1, 2, -2, 3, -2147483648, 2147483647, rng.randint(-2**31, 2**31 - 1)])
            code += x86_rex(1, d, 0, r) + bytes([0x69]) + x86_modrm_rr(d, r) + struct.pack("<i", imm32)
    elif cat == 4:
        # aluRI (0x83 imm8 and 0x81 imm32)
        meta["kind"] = "isa_alu_ri"
        use("aluRI")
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
        use("shift")
        dig = rng.choice([4, 5, 7])
        d = rng.randrange(16)
        amt = rng.choice([0, 1, 1, 1, 2, 3, 7, 15, 31, 32, 62, 63, 64, 65, 127, 255])
        code += x86_rex(1, 0, 0, d) + bytes([0xC1]) + x86_modrm_rr(dig, d) + bytes([amt])
    elif cat == 6:
        # cmpRR / testRR / cmpRI + setCC (including forced REX for regs 4..7)
        meta["kind"] = "isa_cmp_setcc"
        a, b = rng.randrange(16), rng.randrange(16)
        if rng.randint(0, 1) == 0:
            use("cmpRR")
            code += x86_rex(1, b, 0, a) + bytes([0x39]) + x86_modrm_rr(b, a)
        elif rng.randint(0, 2) == 0:
            # testRR (0x85 /r): `test rax, rax` is the CmpRI r0 0 setup-site encoding
            use("testRR")
            code += x86_rex(1, b, 0, a) + bytes([0x85]) + x86_modrm_rr(b, a)
        elif rng.randint(0, 1) == 0:
            use("cmpRI")
            imm8 = rng.randint(-128, 127)
            code += x86_rex(1, 0, 0, a) + bytes([0x83]) + x86_modrm_rr(7, a) + struct.pack("<b", imm8)
        else:
            use("cmpRI")
            imm32 = rng.randint(-2**31, 2**31 - 1)
            code += x86_rex(1, 0, 0, a) + bytes([0x81]) + x86_modrm_rr(7, a) + struct.pack("<i", imm32)
        use("setCC")
        cc = rng.choice(X86_INT_CCS)
        d = rng.randrange(16)
        force_rex = (4 <= d < 8)
        code += x86_rex(0, 0, 0, d, force=force_rex) + bytes([0x0F, 0x90 + cc]) + x86_modrm_rr(0, d)
    elif cat == 7:
        # load64 / store64 / lea64 with all 16 base regs (especially RSP=4, RBP=5, R12=12, R13=13)
        meta["kind"] = "isa_mem64"
        use("store64", "load64", "lea64")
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
        use("storeSD", "loadSD")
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
        use("floatSD")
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
        use("subSDNonfiniteSelf")
        d = rng.randrange(16)
        xmms[d] = rng.choice(F64_NONFINITE)
        meta["allow_nan_xmms"].add(d)
        code += bytes([0xF2]) + x86_rex(0, d, 0, d) + bytes([0x0F, 0x5C]) + x86_modrm_rr(d, d)
    elif cat == 12:
        # sqrtSD on positive finite & ±0.0 & subnormals & odd negative exponents
        meta["kind"] = "isa_sqrtsd"
        use("sqrtSD")
        d, r = rng.randrange(16), rng.randrange(16)
        xmms[r] = rand_f64(rng, F64_POS_FINITE)
        code += bytes([0xF2]) + x86_rex(0, d, 0, r) + bytes([0x0F, 0x51]) + x86_modrm_rr(d, r)
    elif cat == 13:
        # ucomisd (all combinations including ±0.0, ±Inf, qNaN, sNaN, subnormals) + setCC/jcc
        meta["kind"] = "isa_ucomisd"
        use("ucomisd", "setCC")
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
        use("cvtsi2sd", "cvttsd2si")
        g1, g2 = rng.randrange(16), rng.randrange(16)
        f1 = rng.randrange(16)
        f2 = (f1 + rng.randint(1, 15)) % 16
        xmms[f2] = rand_f64(rng, F64_TRUNC_IN_RANGE)
        code += bytes([0xF2]) + x86_rex(1, f1, 0, g1) + bytes([0x0F, 0x2A]) + x86_modrm_rr(f1, g1)
        code += bytes([0xF2]) + x86_rex(1, g2, 0, f2) + bytes([0x0F, 0x2C]) + x86_modrm_rr(g2, f2)
    elif cat == 15:
        # xorpsSelf + movaps + movqFG + movqGF
        meta["kind"] = "isa_fp_moves"
        use("xorpsSelf", "movqFG", "movaps", "movqGF")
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
        meta["branch"] = (d, 1, "jccNot", "jccTaken")
    elif cat == 17:
        # call + ret (local helper subroutine using RSP inside scratch!)
        meta["kind"] = "isa_call_ret"
        use("call", "jmp", "aluRI", "ret")
        slot = rng.randrange(16, SCRATCH_SIZE - 16, 8)
        gprs[4] = scratch_base + slot  # RSP
        meta["call_stack_slot"] = slot - 8
        d = rng.choice([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15])
        # call helper; jmp end; helper: add d, 7; ret; end:
        helper = x86_rex(1, 0, 0, d) + bytes([0x83]) + x86_modrm_rr(0, d) + bytes([7, 0xC3])
        jmp_end = bytes([0xE9]) + struct.pack("<i", len(helper))
        call_helper = bytes([0xE8]) + struct.pack("<i", len(jmp_end))
        code += call_helper + jmp_end + helper
    elif cat == 20:
        # loadIdx64 / loadIdx32 / movzxIdx8 / movzxIdx16: [base + index + disp], scale 1;
        # movsxdIdx4: scale 4, half of them the form of emit_jump_table (the index is the destination)
        meta["kind"] = "isa_mem_idx"
        base = rng.choice([4, 5, 12, 13, rng.randrange(16)])
        index = rng.choice([i for i in range(16) if i not in (4, base)])
        disp = rng.choice([0, 8, -8, 1, 127, -128, 128, 4096, -4096])
        gprs[index] = rng.choice([0, 1, 8, -8, 4096, rand_u64(rng)]) & 0xFFFF_FFFF_FFFF_FFFF
        slot = rng.randrange(0, SCRATCH_SIZE - 8)
        d = rng.randrange(16)
        rule, w, op, ss = rng.choice([("loadIdx64", 1, b"\x8B", 0), ("loadIdx32", 0, b"\x8B", 0),
                                      ("movzxIdx8", 0, b"\x0F\xB6", 0), ("movzxIdx16", 0, b"\x0F\xB7", 0),
                                      ("movsxdIdx4", 1, b"\x63", 2)])
        if rule == "movsxdIdx4" and rng.randint(0, 1):
            d, disp = index, 0
        gprs[base] = (scratch_base + slot - disp - (gprs[index] << ss)) & 0xFFFF_FFFF_FFFF_FFFF
        use(rule)
        code += x86_rex(w, d, index, base) + op + x86_modrm_idx(d, base, index, disp, ss)
    elif cat == 21:
        # ror (C1 /1) and bswap (0F C8+r, both widths)
        meta["kind"] = "isa_ror_bswap"
        d = rng.randrange(16)
        if rng.randint(0, 1) == 0:
            use("ror")
            amt = rng.choice([0, 1, 1, 2, 31, 32, 63, 64, 65, rng.randrange(256)])
            code += x86_rex(1, 0, 0, d) + bytes([0xC1]) + x86_modrm_rr(1, d) + bytes([amt])
        else:
            w = rng.randint(0, 1)
            use("bswap", "bswap w=1" if w else "bswap w=0")
            code += x86_rex(w, 0, 0, d) + bytes([0x0F, 0xC8 | (d & 7)])
    elif cat == 22:
        # push / pop, RSP itself included, RSP inside scratch
        meta["kind"] = "isa_push_pop"
        gprs[4] = scratch_base + rng.randrange(16, SCRATCH_SIZE - 16, 8)
        r1, r2 = rng.choice([4, rng.randrange(16)]), rng.choice([4, rng.randrange(16)])
        form = rng.randrange(3)
        if form != 1:
            use("push")
            code += x86_rex(0, 0, 0, r1) + bytes([0x50 | (r1 & 7)])
        if form != 0:
            use("pop")
            code += x86_rex(0, 0, 0, r2) + bytes([0x58 | (r2 & 7)])
    elif cat == 23:
        # cqo + idiv, or idiv of a full 128-bit dividend; a zero divisor and an overflow raise #DE,
        # which has no step in the model
        meta["kind"] = "isa_idiv"
        meta["cf_undefined"] = True
        use("idiv")
        r = rng.choice([i for i in range(16) if i not in (0, 2)])
        div = s64(rng.choice([1, -1, 2, -2, 3, 7, 10, -10, 1 << 31, s64(rand_u64(rng)), s64(rand_u64(rng)) >> 40])) or 5
        if rng.randint(0, 1) == 0:
            use("cqo")
            if s64(gprs[0]) == -2**63 and div == -1:
                div = -3
            code += bytes([0x48, 0x99])
        else:
            quo = s64(rng.choice([0, 1, -1, 2**63 - 1, -2**63, rand_u64(rng)]))
            rem = rng.choice([0, abs(div) - 1, rng.randrange(abs(div))])
            if quo * div < 0 or (quo == 0 and rng.randint(0, 1)):
                rem = -rem
            dividend = quo * div + rem
            gprs[0] = dividend & 0xFFFF_FFFF_FFFF_FFFF
            gprs[2] = (dividend >> 64) & 0xFFFF_FFFF_FFFF_FFFF
        gprs[r] = div & 0xFFFF_FFFF_FFFF_FFFF
        code += x86_rex(1, 0, 0, r) + bytes([0xF7]) + x86_modrm_rr(7, r)
    elif cat == 24:
        # leaRip, alone or as the target of jmpReg / callReg
        meta["kind"] = "isa_rip_indirect"
        t = rng.choice([i for i in range(16) if i != 4])
        d = rng.choice([i for i in range(16) if i not in (4, t)])
        meta["code_regs"].add(t)
        use("leaRip")

        def lea(disp):
            return x86_rex(1, t, 0, 0) + bytes([0x8D, ((t & 7) << 3) | 5]) + struct.pack("<i", disp)
        add = x86_rex(1, 0, 0, d) + bytes([0x83]) + x86_modrm_rr(0, d)
        form = rng.randrange(3)
        if form == 0:
            code += lea(rng.choice([0, 1, -1, 2**31 - 1, -2**31, rng.randint(-2**31, 2**31 - 1)]))
        elif form == 1:
            use("jmpReg")
            jump = x86_rex(0, 0, 0, t) + bytes([0xFF]) + x86_modrm_rr(4, t)
            code += lea(len(jump) + 4) + jump + add + bytes([1])
        else:
            use("callReg", "ret")
            gprs[4] = scratch_base + rng.randrange(16, SCRATCH_SIZE - 16, 8)
            meta["call_stack_slot"] = gprs[4] - scratch_base - 8
            helper = add + bytes([7, 0xC3])
            jmp_end = bytes([0xE9]) + struct.pack("<i", len(helper))
            call = x86_rex(0, 0, 0, t) + bytes([0xFF]) + x86_modrm_rr(2, t)
            code += lea(len(call) + len(jmp_end)) + call + jmp_end + helper
    elif cat == 25:
        # pcmpeqd / psllq / xorpd (their low lane, which is all the model keeps)
        meta["kind"] = "isa_fp_bits"
        d, r = rng.randrange(16), rng.randrange(16)
        form = rng.randrange(3)
        if form == 0:
            use("pcmpeqd")
            if rng.randint(0, 1) == 0:  # one half equal
                xmms[r] = xmms[d] ^ (rng.getrandbits(32) << rng.choice([0, 32]))
            code += b"\x66" + x86_rex(0, d, 0, r) + b"\x0F\x76" + x86_modrm_rr(d, r)
        elif form == 1:
            use("psllq")
            amt = rng.choice([0, 1, 52, 63, 64, 65, 255, rng.randrange(256)])
            code += b"\x66" + x86_rex(0, 0, 0, r) + b"\x0F\x73" + x86_modrm_rr(6, r) + bytes([amt])
        else:
            use("xorpd")
            code += b"\x66" + x86_rex(0, d, 0, r) + b"\x0F\x57" + x86_modrm_rr(d, r)
    elif cat == 26:
        # jcc rel8 / jmp rel8 (what x86_relax emits) over an add
        meta["kind"] = "isa_jump8"
        d = rng.randrange(16)
        body = x86_rex(1, 0, 0, d) + bytes([0x83]) + x86_modrm_rr(0, d) + bytes([1])
        if rng.randrange(4) == 0:
            use("jmp8")
            code += bytes([0xEB, len(body)]) + body
        else:
            code += bytes([0x70 | rng.choice(X86_MODELED_CCS), len(body)]) + body
            meta["branch"] = (d, 1, "jcc8Not", "jcc8Taken")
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
# AArch64 Instruction Encoders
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
        "sp_access": False,  # an instruction of the case accesses memory through SP
        "rules": [], "branch": None,
    }

    def use(*rules):
        meta["rules"] += rules

    def pick_slot(off: int, base: int, sizes=8) -> int:
        """A scratch slot for an access at `base + off`. Through SP, mostly one that leaves SP a multiple
        of 16: the CPU faults on the others (`sp_align_faults`), so nothing is compared there."""
        slot = rng.randrange(0, SCRATCH_SIZE - 8, sizes)
        if base == 31:
            meta["sp_access"] = True
            if rng.randrange(32):
                slot = rng.randrange(off % 16, SCRATCH_SIZE - 8, 16)
        return slot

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
        if sl_kind == "branch_island":
            use("A64NativeStep.islandLoad")
        if base_reg == 31:
            slot = pick_slot(mem_off, 31)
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

    # 60% direct ISA generator: every ExecA64 constructor (`rules_of`, asked for in `main`)
    cat = rng.randrange(27)
    code = bytearray()

    if cat == 0:
        # movWide: movz (2), movn (0), movk (3)
        meta["kind"] = "isa_mov_wide"
        use("movWide")
        for _ in range(rng.randint(1, 4)):
            opc = rng.choice([0, 2, 3])
            rd = pick_gpr(allow_31=True)
            imm16 = rng.choice([0, 1, 0xFFFF, rng.getrandbits(16)])
            hw = rng.randrange(4)
            code += w32(0x92800000 | (opc << 29) | (hw << 21) | (imm16 << 5) | rd)
    elif cat == 1:
        # addSubImm (including SP as rn/rd when flags=0, XZR as rd when flags=1)
        meta["kind"] = "isa_add_sub_imm"
        use("addSubImm")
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
        use("addSubReg")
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
        use("addExt")
        rd = pick_gpr(allow_31=True)
        rn = pick_gpr(allow_31=True)
        rm = pick_gpr(allow_31=True)
        code += w32(0x8B206000 | (rm << 16) | (rn << 5) | rd)
    elif cat == 4:
        # logicReg (and/orr/eor/ands, sh=0..3 including ROR!)
        meta["kind"] = "isa_logic_reg"
        use("logicReg")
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
        use("logicImm")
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
            use("mulAdd")
            sub = rng.randint(0, 1)
            code += w32(0x9B000000 | (rm << 16) | (sub << 15) | (ra << 10) | (rn << 5) | rd)
        else:
            use("smulh")
            code += w32(0x9B407C00 | (rm << 16) | (rn << 5) | rd)
    elif cat == 7:
        # csinc (all 16 condition codes!)
        meta["kind"] = "isa_csinc"
        use("csinc")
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
        if mode == 0:
            imm12 = rng.choice([0, 1, 2, 15, 100, 4095])
            off = imm12 * 8
            slot = pick_slot(off, rn)
            use("ldStImm")
            if rn == 31: sp = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            code += w32(0xF9000000 | (imm12 << 10) | (rn << 5) | rt1)  # str
            code += w32(0xF9400000 | (imm12 << 10) | (rn << 5) | rt2)  # ldr
        elif mode == 1:
            simm9 = rng.choice([0, 8, -8, 120, -128, 248, -256])
            slot = pick_slot(simm9, rn)
            if rn == 31: sp = (scratch_base + slot - simm9) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - simm9) & 0xFFFF_FFFF_FFFF_FFFF
            u9 = simm9 & 0x1FF
            use("ldStUnscaled")
            code += w32(0xF8000000 | (u9 << 12) | (rn << 5) | rt1)  # stur
            code += w32(0xF8400000 | (u9 << 12) | (rn << 5) | rt2)  # ldur
        else:
            rm = pick_gpr()
            while rm == rn or rm == rt1 or rm == rt2:
                rm = pick_gpr()
            off = rng.choice([0, 8, -8, 40000, -40000])
            xs[rm] = off & 0xFFFF_FFFF_FFFF_FFFF
            slot = pick_slot(off, rn)
            use("ldStReg")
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
        if mode == 0:
            imm12 = rng.choice([0, 1, 16, 4095])
            off = imm12 * 8
            slot = pick_slot(off, rn)
            use("ldStImmD")
            if rn == 31: sp = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            code += w32(0xFD000000 | (imm12 << 10) | (rn << 5) | dt1)
            code += w32(0xFD400000 | (imm12 << 10) | (rn << 5) | dt2)
        elif mode == 1:
            simm9 = rng.choice([0, 8, -8, 248, -256])
            slot = pick_slot(simm9, rn)
            if rn == 31: sp = (scratch_base + slot - simm9) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - simm9) & 0xFFFF_FFFF_FFFF_FFFF
            u9 = simm9 & 0x1FF
            use("ldStUnscaledD")
            code += w32(0xFC000000 | (u9 << 12) | (rn << 5) | dt1)
            code += w32(0xFC400000 | (u9 << 12) | (rn << 5) | dt2)
        else:
            rm = pick_gpr()
            while rm == rn:
                rm = pick_gpr()
            off = rng.choice([0, 8, -8, 40000, -40000])
            xs[rm] = off & 0xFFFF_FFFF_FFFF_FFFF
            slot = pick_slot(off, rn)
            use("ldStRegD")
            if rn == 31: sp = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            else: xs[rn] = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
            code += w32(0xFC206800 | (rm << 16) | (rn << 5) | dt1)
            code += w32(0xFC606800 | (rm << 16) | (rn << 5) | dt2)
    elif cat in (10, 11):
        # fpBin (fmul=0, fdiv=1, fadd=2, fsub=3) on finite extreme doubles
        meta["kind"] = "isa_fp_bin"
        use("fpBin")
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
        use("fsubNonfiniteSelf")
        rd, rn = rng.randrange(32), rng.randrange(32)
        ds[rn] = rng.choice(F64_NONFINITE)
        meta["allow_nan_ds"].add(rd)
        code += w32(0x1E600800 | (rn << 16) | (3 << 12) | (rn << 5) | rd)
    elif cat == 13:
        # fsqrt on positive finite & ±0.0 & subnormals & odd negative exponents
        meta["kind"] = "isa_fsqrt"
        use("fsqrt")
        rd, rn = rng.randrange(32), rng.randrange(32)
        ds[rn] = rand_f64(rng, F64_POS_FINITE)
        code += w32(0x1E61C000 | (rn << 5) | rd)
    elif cat == 14:
        # fcmp (all values including ±0.0, ±Inf, qNaN, sNaN) + csinc
        meta["kind"] = "isa_fcmp"
        use("fcmp", "csinc")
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
        use("scvtf", "fcvtzs", "fmovDD", "fmovXD", "fmovDX")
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
        use("bitfieldLsl" if form == 0 else "bitfieldRight")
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
            use("branch")
            meta["branch"] = (rd, 1, "cbzTaken", "cbzNot") if meta["kind"] == "isa_cbz_back" else \
                (rd, 1, "tbzTaken", "tbzNot")
            if meta["kind"] == "isa_cbz_back":
                code += w32(0xB4000000 | (nz << 24) | (((-2) & 0x7FFFF) << 5) | rt)
            else:
                bit = rng.randrange(64)
                code += w32(0x36000000 | ((bit >> 5) << 31) | (nz << 24) | ((bit & 31) << 19)
                            | (((-2) & 0x3FFF) << 5) | rt)
            code += w32(0xD503201F)
        else:
            # <branch> +8; add rd, rd, #1; nop
            use("nop")
            if form == 0:
                meta["branch"] = (rd, 1, "bcondNot", "bcondTaken")
                code += w32(0x54000000 | (2 << 5) | cond)
            elif form == 1:
                # cbz / cbnz Xt (64-bit, as a64_pairs emits); Xt = 0 half the time
                meta["kind"] = "isa_cbz"
                meta["branch"] = (rd, 1, "cbzNot", "cbzTaken")
                code += w32(0xB4000000 | (nz << 24) | (2 << 5) | rt)
            else:
                # tbz / tbnz Rt, #bit (bit 0..63, b5:b40)
                meta["kind"] = "isa_tbz"
                meta["branch"] = (rd, 1, "tbzNot", "tbzTaken")
                bit = rng.randrange(64)
                code += w32(0x36000000 | ((bit >> 5) << 31) | (nz << 24) | ((bit & 31) << 19)
                            | (2 << 5) | rt)
            code += w32(0x91000400 | (rd << 5) | rd)
            code += w32(0xD503201F)
    elif cat == 18:
        # branchLink (bl) + ret
        meta["kind"] = "isa_bl_ret"
        use("branchLink", "branch", "addSubImm", "ret")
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
    elif cat == 21:
        # ldrRegNarrow: ldrb / ldrh / ldr Wt, [Xn|SP, Xm]
        meta["kind"] = "isa_ldr_narrow"
        use("ldrRegNarrow")
        size = rng.randrange(3)
        rn = 31 if rng.randrange(4) == 0 else pick_gpr()
        rm = pick_gpr()
        while rm == rn:
            rm = pick_gpr()
        off = rng.choice([0, 1, 8, -8, 40000, -40001])
        slot = pick_slot(off, rn, 1)
        xs[rm] = off & 0xFFFF_FFFF_FFFF_FFFF
        if rn == 31: sp = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
        else: xs[rn] = (scratch_base + slot - off) & 0xFFFF_FFFF_FFFF_FFFF
        code += w32(0x38606800 | (size << 30) | (rm << 16) | (rn << 5) | pick_gpr(allow_31=True))
    elif cat == 22:
        # rev (both widths), extr Xd, Xn, Xn (ror), fneg (NaNs included)
        meta["kind"] = "isa_rev_ror_fneg"
        form = rng.randrange(4)
        rd, rn = pick_gpr(allow_31=True), pick_gpr(allow_31=True)
        if form == 0:
            use("rev", "rev wide=1")
            code += w32(0xDAC00C00 | (rn << 5) | rd)
        elif form == 1:
            use("rev", "rev wide=0")
            code += w32(0x5AC00800 | (rn << 5) | rd)
        elif form == 2:
            use("extrRor")
            lsb = rng.choice([0, 1, 31, 32, 63, rng.randrange(64)])
            code += w32(0x93C00000 | (rn << 16) | (lsb << 10) | (rn << 5) | rd)
        else:
            use("fneg")
            fd, fn = rng.randrange(32), rng.randrange(32)
            ds[fn] = rand_f64(rng, F64_ALL_EXTREMES)
            code += w32(0x1E614000 | (fn << 5) | fd)
    elif cat == 23:
        # sdiv, zero divisors and MIN / -1 included
        meta["kind"] = "isa_sdiv"
        use("sdiv")
        rd, rn, rm = pick_gpr(allow_31=True), pick_gpr(allow_31=True), pick_gpr(allow_31=True)
        if rm < 31 and rng.randint(0, 1) == 0:
            xs[rm] = rng.choice([0, 1, -1, 2, -2, 3, 10, -10]) & 0xFFFF_FFFF_FFFF_FFFF
        if rn < 31 and rng.randrange(4) == 0:
            xs[rn] = rng.choice([1 << 63, (1 << 63) - 1, 0, 0xFFFF_FFFF_FFFF_FFFF])
        code += w32(0x9AC00C00 | (rm << 16) | (rn << 5) | rd)
    elif cat == 24:
        # adr / adrp (the runner has the code at the CPU's address)
        meta["kind"] = "isa_adr"
        page = rng.randint(0, 1)
        use("adr", "adr page=1" if page else "adr page=0")
        imm = rng.choice([0, 1, -1, (1 << 20) - 1, -(1 << 20), rng.randint(-(1 << 20), (1 << 20) - 1)]) & 0x1FFFFF
        code += w32(0x10000000 | (page << 31) | ((imm & 3) << 29) | ((imm >> 2) << 5) | pick_gpr(allow_31=True))
    elif cat == 25:
        # blr / br to an adr'd address; `blr x30` reads its target before it writes the link
        meta["kind"] = "isa_blr_br"
        t = rng.choice([30, pick_gpr()])
        rd = pick_gpr()
        while rd in (30, t):
            rd = pick_gpr()
        if rng.randint(0, 1) == 0:
            # 0: adr t, 12   4: blr t   8: b +12 (to 20)   12: add rd, rd, #7   16: ret
            use("adr", "blr", "branch", "ret")
            code += w32(0x10000060 | t) + w32(0xD63F0000 | (t << 5)) + w32(0x14000003)
            code += w32(0x91001C00 | (rd << 5) | rd) + w32(0xD65F03C0)
        else:
            # 0: adr t, 12   4: br t   8: add rd, rd, #1   12: nop
            use("adr", "br", "nop")
            code += w32(0x10000060 | t) + w32(0xD61F0000 | (t << 5)) + w32(0x91000400 | (rd << 5) | rd)
            code += w32(0xD503201F)
    elif cat == 26:
        # stp, then ldp: offset form on any base, pre- and post-index on SP (what the model has)
        meta["kind"] = "isa_pair"
        use("pair")
        rn = 31 if rng.randint(0, 1) == 0 else pick_gpr()
        rts = [i for i in range(31) if i not in (rn, save_reg)] + [31]
        cur = None
        for load in (0, 1):
            mode = rng.choice([1, 2, 3]) if rn == 31 else 2  # post-index, offset, pre-index
            slot = rng.randrange(0, SCRATCH_SIZE - 15, 16 if rn == 31 else 8)
            if cur is None:
                imm = rng.choice([0, 16, -16, 240, -256] + ([] if rn == 31 else [8, -8, 248, -248]))
                cur = slot if mode == 1 else slot - imm
                start = (scratch_base + cur) & 0xFFFF_FFFF_FFFF_FFFF
                if rn == 31: sp = start
                else: xs[rn] = start
            else:
                if mode == 1 and not 0 <= cur <= SCRATCH_SIZE - 16:
                    mode = 2
                imm = rng.choice([0, 16, -512, 496]) if mode == 1 else slot - cur
            use(f"pair load={load} mode={mode}")
            a, b = rng.sample(rts, 2)
            code += w32(0xA8000000 | (mode << 23) | (load << 22) | (((imm // 8) & 0x7F) << 15) | (b << 10) | (rn << 5) | a)
            if mode != 2:
                cur += imm
        meta["sp_access"] = rn == 31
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


# =============================================================================
# What was compared
# =============================================================================

ISA_RULES = {  # inductive: its file under proofs/BeamcProofs/Sim/MachToIsa, and the forms of a rule asked for one by one
    "ExecX86": ("X86Isa.lean", ["aluRR op=mul", "bswap w=0", "bswap w=1"]),
    "ExecA64": ("A64Isa.lean", ["A64NativeStep.islandLoad", "rev wide=0", "rev wide=1", "adr page=0", "adr page=1"]
                + [f"pair load={load} mode={mode}" for load in (0, 1) for mode in (1, 2, 3)]),
}
# Coverage is asked of a run of this many cases, this many matched cases a rule.
COVER_CASES, COVER_MIN = 5000, 10

REX = rb"[\x40-\x4F]?"
X86_SIGNATURES = {  # rule: its bytes (an optional REX, then the opcode; `R` is a register-form ModRM)
    "movRR": rb"\x89R", "ucomisd": rb"\x66~\x0F\x2ER", "subSDNonfiniteSelf": rb"\xF2~\x0F\x5CR",
    "floatSD": rb"\xF2~\x0F[\x58\x59\x5C\x5E]R", "sqrtSD": rb"\xF2~\x0F\x51R", "pcmpeqd": rb"\x66~\x0F\x76R",
    "psllq": rb"\x66~\x0F\x73[\xF0-\xF7]", "xorpd": rb"\x66~\x0F\x57R", "xorpsSelf": rb"^~\x0F\x57R",
    "cvtsi2sd": rb"\xF2~\x0F\x2AR", "cvttsd2si": rb"\xF2~\x0F\x2CR", "movaps": rb"\x0F\x28R",
    "movqFG": rb"\x66~\x0F\x6ER", "movqGF": rb"\x66~\x0F\x7ER", "movRI": rb"~([\xB8-\xBF]|\xC7[\xC0-\xC7])",
    "aluRR": rb"~([\x01\x29\x21\x09\x31]|\x0F\xAF)R", "aluRR op=mul": rb"~\x0F\xAFR", "aluRI": rb"~[\x81\x83][\xC0-\xCF\xE0-\xF7]", "imulRI": rb"~\x69R",
    "cmpRR": rb"~\x39R", "testRR": rb"~\x85R", "cmpRI": rb"~[\x81\x83][\xF8-\xFF]", "setCC": rb"~\x0F[\x90-\x9F]R",
    "movzx8": rb"~\x0F\xB6R", "loadIdx64": rb"[\x48-\x4F]\x8B[^\xC0-\xFF]", "loadIdx32": rb"^[\x40-\x47]?\x8B[^\xC0-\xFF]",
    "movzxIdx8": rb"^[\x40-\x47]?\x0F\xB6[^\xC0-\xFF]", "movzxIdx16": rb"^[\x40-\x47]?\x0F\xB7[^\xC0-\xFF]",
    "movsxdIdx4": rb"^[\x48-\x4F]\x63[^\xC0-\xFF]",
    "load64": rb"~\x8B[^\xC0-\xFF]", "store64": rb"~\x89[^\xC0-\xFF]", "loadSD": rb"\xF2~\x0F\x10[^\xC0-\xFF]",
    "storeSD": rb"\xF2~\x0F\x11[^\xC0-\xFF]", "lea64": rb"~\x8D[^\xC0-\xFF]", "shift": rb"~\xC1[\xE0-\xEF\xF8-\xFF]",
    "ror": rb"~\xC1[\xC8-\xCF]", "bswap": rb"~\x0F[\xC8-\xCF]", "bswap w=0": rb"^\x41?\x0F[\xC8-\xCF]",
    "bswap w=1": rb"^[\x48\x49]\x0F[\xC8-\xCF]", "push": rb"^\x41?[\x50-\x57]", "pop": rb"\x41?[\x58-\x5F]$",
    "cqo": rb"^\x48\x99", "idiv": rb"[\x48\x49]\xF7[\xF8-\xFF]$",
    "leaRip": rb"^[\x48\x4C]\x8D[\x05\x0D\x15\x1D\x25\x2D\x35\x3D]", "jmpReg": rb"\xFF[\xE0-\xE7]",
    "callReg": rb"\xFF[\xD0-\xD7]", "call": rb"^\xE8", "ret": rb"\xC3$", "jmp": rb"\xE9", "jmp8": rb"^\xEB",
    "jcc8Taken": rb"^[\x70-\x7F]", "jcc8Not": rb"^[\x70-\x7F]", "jccTaken": rb"^\x0F[\x80-\x8F]", "jccNot": rb"^\x0F[\x80-\x8F]",
}
X86_SIGNATURES = {k: re.compile(v.replace(b"~", REX).replace(b"R", rb"[\xC0-\xFF]"), re.S) for k, v in X86_SIGNATURES.items()}
A64_SIGNATURES = {  # rule: (mask, bits) of its instruction words
    "A64NativeStep.islandLoad": [(0xFFFFFFFF, 0xB9801211)],  # ldrsw x17, [x16, #16] (A64BranchIsland.lean)
    "movWide": [(0x9F800000, 0x92800000)], "addSubImm": [(0x9F000000, 0x91000000)], "addSubReg": [(0x9F200000, 0x8B000000)],
    "addExt": [(0xFFE0FC00, 0x8B206000)], "logicReg": [(0x9F200000, 0x8A000000)], "logicImm": [(0x9F800000, 0x92000000)],
    "mulAdd": [(0xFFE00000, 0x9B000000)], "smulh": [(0xFFE0FC00, 0x9B407C00)], "csinc": [(0xFFE00C00, 0x9A800400)],
    "ldStImm": [(0xFF800000, 0xF9000000)], "ldStUnscaled": [(0xFFA00C00, 0xF8000000)], "ldStReg": [(0xFFA0FC00, 0xF8206800)],
    "ldrRegNarrow": [(0xFFE0FC00, 0x38606800 | size << 30) for size in (0, 1, 2)],
    "ldStImmD": [(0xFF800000, 0xFD000000)], "ldStUnscaledD": [(0xFFA00C00, 0xFC000000)], "ldStRegD": [(0xFFA0FC00, 0xFC206800)],
    "fcmp": [(0xFFE0FC1F, 0x1E602000)], "fsubNonfiniteSelf": [(0xFFE0FC00, 0x1E603800)], "fpBin": [(0xFFE0CC00, 0x1E600800)],
    "fneg": [(0xFFFFFC00, 0x1E614000)], "fsqrt": [(0xFFFFFC00, 0x1E61C000)], "scvtf": [(0xFFFFFC00, 0x9E620000)],
    "fcvtzs": [(0xFFFFFC00, 0x9E780000)], "fmovDD": [(0xFFFFFC00, 0x1E604000)], "fmovDX": [(0xFFFFFC00, 0x9E670000)],
    "fmovXD": [(0xFFFFFC00, 0x9E660000)], "bitfieldLsl": [(0xFFC00000, 0xD3400000)], "bitfieldRight": [(0xBFC0FC00, 0x9340FC00)],
    "rev": [(0xFFFFFC00, 0xDAC00C00), (0xFFFFFC00, 0x5AC00800)], "rev wide=1": [(0xFFFFFC00, 0xDAC00C00)],
    "rev wide=0": [(0xFFFFFC00, 0x5AC00800)], "extrRor": [(0xFFE00000, 0x93C00000)], "sdiv": [(0xFFE0FC00, 0x9AC00C00)],
    "adr": [(0x1F000000, 0x10000000)], "adr page=0": [(0x9F000000, 0x10000000)], "adr page=1": [(0x9F000000, 0x90000000)],
    "br": [(0xFFFFFC1F, 0xD61F0000)], "blr": [(0xFFFFFC1F, 0xD63F0000)], "branch": [(0xFC000000, 0x14000000)],
    "branchLink": [(0xFC000000, 0x94000000)], "ret": [(0xFFFFFFFF, 0xD65F03C0)], "nop": [(0xFFFFFFFF, 0xD503201F)],
    "bcondTaken": [(0xFF000010, 0x54000000)], "bcondNot": [(0xFF000010, 0x54000000)],
    "cbzTaken": [(0xFE000000, 0xB4000000)], "cbzNot": [(0xFE000000, 0xB4000000)],
    "tbzTaken": [(0x7E000000, 0x36000000)], "tbzNot": [(0x7E000000, 0x36000000)], "pair": [(0xFE000000, 0xA8000000)],
    **{f"pair load={load} mode={mode}": [(0xFFC00000, 0xA8000000 | mode << 23 | load << 22)]
       for load in (0, 1) for mode in (1, 2, 3)},
}


def is_encoded(inductive: str, rule: str, code: bytes) -> bool:
    """Does the case hold an instruction with the bytes of `rule`: a check of the generator's marks"""
    if inductive == "ExecX86":
        return X86_SIGNATURES[rule].search(code) is not None
    return any(w & mask == bits for (w,) in struct.iter_unpack("<I", code) for mask, bits in A64_SIGNATURES[rule])


def rules_of(inductive: str) -> list:
    """The constructors of the model's inductive, read from its source: a rule added there without a case
    here fails the run."""
    path = Path(__file__).resolve().parents[2] / "proofs/BeamcProofs/Sim/MachToIsa" / ISA_RULES[inductive][0]
    body = path.read_text(encoding="utf-8").split(f"\ninductive {inductive} ", 1)[1]
    body = re.split(r"\n(?=\S)", body, maxsplit=1)[0]
    rules = re.findall(r"^  \| (\w+)", body, re.M)
    assert len(rules) > 40, f"{path}: only {len(rules)} constructors of {inductive} found"
    return rules + ISA_RULES[inductive][1]


class Tally:
    """The outcomes of a run, and how many matched cases ran each rule of the model."""

    def __init__(self, inductive: str, metas: list, lines: list, codes: list, reg0: int):
        self.inductive, self.metas, self.lines, self.codes, self.reg0 = inductive, metas, lines, codes, reg0
        self.outcomes = collections.Counter()
        self.unexpected_stuck = 0
        self.mismatches, self.mismatch_kinds = [], collections.Counter()
        self.sp_align_kinds = collections.Counter()
        self.rerun_matched = []  # what differed the first time (macOS)
        self.rules = collections.Counter({rule: 0 for rule in rules_of(inductive)})
        self.matched_ids = []

    def add(self, idx, hw_line, lean_line, outcome, reason, entry):
        meta = self.metas[idx]
        self.outcomes[outcome] += 1
        if outcome == "mismatch":
            self.unexpected_stuck += lean_line.startswith("STUCK") and not meta["expect_stuck"]
            self.mismatch_kinds[(meta["kind"], reason)] += 1
            if len(self.mismatches) < 25:
                self.mismatches.append(entry)
        elif outcome == "sp_align_fault":
            self.sp_align_kinds[meta["kind"]] += 1
        elif outcome == "matched":
            self.matched_ids.append(idx)
            ran = set(meta["rules"])
            if meta["branch"]:  # which way it went shows in a register one path adds to
                reg, delta, added, not_added = meta["branch"]
                before = int(self.lines[idx].split()[self.reg0 + reg], 16)
                after = int(hw_line.split()[3 + reg], 16)
                ran.add(added if (after - before) & 0xFFFF_FFFF_FFFF_FFFF == delta else not_added)
            code = bytes.fromhex(self.codes[idx])
            for rule in ran:
                assert is_encoded(self.inductive, rule, code), f"case {idx} ({meta['kind']}): no {rule} in {self.codes[idx]}"
                self.rules[rule] += 1

    def report(self) -> dict:
        return {
            "matched": self.outcomes["matched"],
            "expected_stuck_ok": self.outcomes["expected_stuck"],
            "unexpected_stuck": self.unexpected_stuck,
            "mismatch_count": self.outcomes["mismatch"],
            "mismatches": self.mismatches,
            "mismatch_kinds": {f"{k} {r}": v for (k, r), v in sorted(self.mismatch_kinds.items())},
            "sp_align_faults": self.outcomes["sp_align_fault"],
            "sp_align_kinds": dict(sorted(self.sp_align_kinds.items())),
            "rerun_matched": len(self.rerun_matched),
            "reruns": self.rerun_matched,
            "rules": dict(sorted(self.rules.items())),
        }


def controls(tally: Tally, compare, hw_lines: list, lean_lines: list, reg_col: int, sp_misaligned=None):
    """In every run: a wrong answer has to be a mismatch. The comparison is given a register off by one
    bit, a stuck model, and, on AArch64 hardware, the faults that are not the SP alignment check."""
    if len(hw_lines) < COVER_CASES:
        return
    def refused(what, idx, hw_line, lean_line):
        assert compare(idx, hw_line, lean_line)[0] == "mismatch", f"control: {what} passes (case {idx})"
    idx = next((i for i in tally.matched_ids if hw_lines[i].startswith("OK") and not tally.metas[i].get("code_regs")), None)
    assert idx is not None, "controls: no matched case to give a wrong answer to"
    wrong = lean_lines[idx].split()
    wrong[reg_col] = f"{int(wrong[reg_col], 16) ^ 1:016x}"
    refused("a register off by one bit", idx, hw_lines[idx], " ".join(wrong))
    refused("a stuck model", idx, hw_lines[idx], f"STUCK {idx}")
    refused("a fault of the CPU", idx, f"FAULT {idx} {int(signal.SIGILL)}", lean_lines[idx])
    if sp_misaligned:
        off = next((i for i in range(len(hw_lines)) if sp_misaligned(i) and hw_lines[i].startswith("FAULT")), None)
        assert off is not None, "controls: no case faults on a misaligned SP"
        refused("an illegal instruction at a misaligned SP", off, f"FAULT {off} {int(signal.SIGILL)}", lean_lines[off])
        refused("SIGBUS at an aligned SP", idx, f"FAULT {idx} {int(signal.SIGBUS)}", lean_lines[idx])


def cpu_name() -> str:
    if sys.platform == "darwin":
        return subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    info = Path("/proc/cpuinfo").read_text() if Path("/proc/cpuinfo").exists() else ""
    return next((l.split(":", 1)[1].strip() for l in info.splitlines() if l.startswith("model name")), "unknown")


def fuzz_x86(count: int, seed: int, workers: int, x86_harness: Path, x86_lean: Path, helper: Path,
             record: Path = None, replay: Path = None):
    t0 = time.time()
    recorded = json.loads(replay.read_text()) if replay else None
    if recorded:
        count, seed = recorded["count"], recorded["seed"]
        base_parts = recorded["base"]
        cpu = recorded["cpu"]
    else:
        base_parts = subprocess.check_output([str(x86_harness), "--print-base"], text=True).strip().split()
        cpu = cpu_name()
    scratch_base = int(base_parts[1], 16)
    code_base = int(base_parts[2], 16)

    # Generate real beamc-core emit_ops slices
    slice_count = max(200, count // 2)
    slice_out = subprocess.check_output([str(helper), "emit-x86", str(slice_count), str(seed)], text=True)
    assert not recorded or recorded["slices"] == slice_out, "the recorded run is of another encoder's bytes"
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

    # the cases themselves: a replay by a changed generator must not compare other cases
    cases = hashlib.sha256("".join(lines).encode()).hexdigest()
    if recorded:
        assert recorded["cases_sha256"] == cases, "the recorded run is of other cases (the generator changed)"
        hw_lines = recorded["hw_lines"]
    else:
        hw_lines = run_batch([str(x86_harness)], lines, workers)
    if record:
        assert len(hw_lines) == count, f"line count mismatch: hw={len(hw_lines)} expected={count}"
        record.write_text(json.dumps({"count": count, "seed": seed, "cpu": cpu, "base": base_parts, "slices": slice_out,
                                      "cases_sha256": cases, "hw_lines": hw_lines}))
        return None
    lean_lines = run_batch([str(x86_lean), f"{scratch_base:016x}"], lines, workers)

    assert len(hw_lines) == count and len(lean_lines) == count, (
        f"line count mismatch: hw={len(hw_lines)} lean={len(lean_lines)} expected={count}"
    )

    def compare(idx: int, hw_line: str, lean_line: str):
        """("matched" | "expected_stuck", None, None) or ("mismatch", reason, entry)"""
        meta = metas[idx]
        hp = hw_line.split()
        lp = lean_line.split()
        case = {"id": idx, "kind": meta["kind"], "code": codes[idx]}

        if meta["expect_stuck"]:
            if lp[0] == "STUCK":
                return "expected_stuck", None, None
            return "mismatch", "expected_stuck", {**case, "reason": "expected_lean_stuck_but_accepted"}

        if lp[0] != "OK" or hp[0] != "OK":
            reason = f"status_mismatch lean={lp[0]} hw={hp[0]}"
            return "mismatch", reason, {**case, "reason": reason, "hw": hw_line[:80]}

        hw_code_base = int(hp[2], 16)
        hw_gprs = [int(x, 16) for x in hp[3:19]]
        hw_xmms = [int(x, 16) for x in hp[19:35]]
        hw_flags = int(hp[35], 16)
        hw_scratch = bytes.fromhex(hp[36])

        ln_gprs = [int(x, 16) for x in lp[3:19]]
        ln_xmms = [int(x, 16) for x in lp[19:35]]
        ln_flags = int(lp[35], 16)
        # The defined flags, from Lean's X86Flags; CF is in it always
        fmask = int(lp[36], 16) & (~1 if meta["cf_undefined"] else ~0)
        ln_scratch = bytes.fromhex(lp[37])

        # The model runs the code at address 0: a code address differs by the CPU's code base
        for r in meta["code_regs"]:
            ln_gprs[r] = (ln_gprs[r] + hw_code_base) & 0xFFFF_FFFF_FFFF_FFFF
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
        slot = meta["call_stack_slot"]
        if slot is not None:  # the return address the call pushed
            adj = bytearray(ln_scratch)
            ret = struct.unpack_from("<Q", ln_scratch, slot)[0]
            struct.pack_into("<Q", adj, slot, (ret + hw_code_base) & 0xFFFF_FFFF_FFFF_FFFF)
            ln_scratch = bytes(adj)
        if hw_scratch != ln_scratch:
            diffs.append("SCRATCH mismatch")
        if diffs:
            return "mismatch", "state_diff", {**case, "diffs": diffs[:6]}
        return "matched", None, None

    tally = Tally("ExecX86", metas, lines, codes, reg0=2)
    for idx in range(count):
        tally.add(idx, hw_lines[idx], lean_lines[idx], *compare(idx, hw_lines[idx], lean_lines[idx]))
    controls(tally, compare, hw_lines, lean_lines, reg_col=3)

    elapsed = time.time() - t0
    return {
        "isa": "x86-64",
        "cpu": cpu,
        "seed": seed,
        "total": count,
        **tally.report(),
        "categories": dict(sorted(cat_counts.items())),
        "elapsed_sec": round(elapsed, 2),
        "scratch_base": f"{scratch_base:016x}",
        "code_base": f"{code_base:016x}",
    }


# A case that differs on macOS is run again this many times (see `fuzz_a64`).
DARWIN_RERUNS = 5
# More than this share of a run matched only by that: not a measurement.
RERUN_MAX = 0.005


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

    def sp_misaligned(idx: int) -> bool:
        return native and metas[idx]["sp_access"] and int(lines[idx].split()[34], 16) % 16 != 0

    def compare(idx: int, hw_line: str, lean_line: str):
        """As in `fuzz_x86`, and "sp_align_fault" """
        meta = metas[idx]
        hp = hw_line.split()
        lp = lean_line.split()
        case = {"id": idx, "kind": meta["kind"], "code": codes[idx]}

        if meta.get("expect_stuck"):
            if lp[0] == "STUCK":
                return "expected_stuck", None, None
            return "mismatch", "expected_stuck", {**case, "reason": "expected_lean_stuck_but_accepted"}

        if lp[0] != "OK" or hp[0] != "OK":
            # Hardware SP alignment check: an access through an SP that is not a multiple of 16 is a
            # SIGBUS. Not modelled (TCB-ISA); QEMU user mode does not do it.
            if sp_misaligned(idx) and lp[0] == "OK" and hp[0] == "FAULT" and int(hp[2]) == signal.SIGBUS:
                return "sp_align_fault", None, None
            reason = f"status_mismatch lean={lp[0]} hw={hp[0]}"
            return "mismatch", reason, {**case, "reason": reason, "hw": hw_line[:80]}

        if sp_misaligned(idx):
            return "mismatch", "no_sp_align_fault", {**case, "reason": "no_sp_align_fault"}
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
            return "mismatch", "state_diff", {**case, "diffs": diffs[:6]}
        return "matched", None, None

    def lost_x18(idx: int, hw_line: str, entry: dict) -> bool:
        """Does the difference look like an x18 the kernel zeroed: it reads 0, or a memory fault"""
        hp = hw_line.split()
        if hp[0] == "FAULT":
            return lean_lines[idx].startswith("OK") and int(hp[2]) in (signal.SIGSEGV, signal.SIGBUS)
        return any(d.startswith("X[18]: hw=0000000000000000 ") for d in entry.get("diffs", []))

    tally = Tally("ExecA64", metas, lines, codes, reg0=3)
    for idx in range(count):
        hw_line = hw_lines[idx]
        result = compare(idx, hw_line, lean_lines[idx])
        if result[0] == "mismatch" and native and sys.platform == "darwin" and lost_x18(idx, hw_line, result[2]):
            # macOS reserves x18 and may zero it when it switches the thread out (x18 holds the
            # harness's own context in the `emit_*` cases). The case is a fixed input: it is run again,
            # alone, and only a difference that is there every time is one of the model.
            for _ in range(DARWIN_RERUNS):
                again = run_batch(run + [str(a64_harness)], [lines[idx]], 1)[0]
                if compare(idx, again, lean_lines[idx])[0] == "matched":
                    tally.rerun_matched.append(result[2])
                    hw_line, result = again, ("matched", None, None)
                    break
        tally.add(idx, hw_line, lean_lines[idx], *result)
    controls(tally, compare, hw_lines, lean_lines, reg_col=3, sp_misaligned=sp_misaligned if native else None)

    elapsed = time.time() - t0
    return {
        "isa": "aarch64",
        "cpu": cpu_name() if native else "qemu-aarch64",
        "seed": seed,
        "total": count,
        **tally.report(),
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
    ap.add_argument("--x86-record", type=Path, metavar="FILE",
                    help="with --isa x86: run only the CPU side and write it to FILE")
    ap.add_argument("--x86-replay", type=Path, metavar="FILE",
                    help="with --isa x86: compare the CPU run in FILE (its count and seed) with the Lean runner")
    args = ap.parse_args()
    if (args.x86_record or args.x86_replay) and (args.isa != "x86" or (args.x86_record and args.x86_replay)):
        ap.error("--x86-record / --x86-replay: one of them, with --isa x86")

    x86_harness = args.build_dir / "x86_harness"
    a64_harness = args.build_dir / "a64_harness"
    helper = args.build_dir / "helper-target" / "release" / "beamc-fuzz-helper"
    x86_lean = args.lean_bin_dir / "x86_diff_runner"
    a64_lean = args.lean_bin_dir / "a64_diff_runner"

    reports = []
    if args.isa in ("x86", "both"):
        rep = fuzz_x86(args.count, args.seed, args.workers, x86_harness, x86_lean, helper,
                       args.x86_record, args.x86_replay)
        if rep is None:
            print(f"[x86-64] CPU side of {args.count} cases, seed {args.seed}, recorded in {args.x86_record}")
            return
        reports.append(rep)
        print(
            f"[x86-64] seed={rep['seed']} total={rep['total']} matched={rep['matched']} "
            f"expected_stuck={rep['expected_stuck_ok']} mismatches={rep['mismatch_count']} "
            f"({rep['elapsed_sec']}s) on {rep['cpu']}"
        )
        for m in rep["mismatches"][:10]:
            print("  MISMATCH:", json.dumps(m))

    if args.isa in ("a64", "both"):
        rep = fuzz_a64(args.count, args.seed + 1, args.workers, a64_harness, a64_lean, helper,
                       args.a64_native)
        reports.append(rep)
        print(
            f"[aarch64] seed={rep['seed']} total={rep['total']} matched={rep['matched']} "
            f"expected_stuck={rep['expected_stuck_ok']} sp_align_faults={rep['sp_align_faults']} "
            f"rerun_matched={rep['rerun_matched']} "
            f"mismatches={rep['mismatch_count']} ({rep['elapsed_sec']}s) on {rep['cpu']}"
        )
        for m in rep["mismatches"][:10]:
            print("  MISMATCH:", json.dumps(m))

    if args.json_out:
        args.json_out.write_text(json.dumps(reports, indent=2))

    unmeasured = []
    for r in reports:
        done = r["matched"] + r["expected_stuck_ok"] + r["mismatch_count"] + r["sp_align_faults"]
        assert done == r["total"], f"{r['isa']}: {done} cases accounted for of {r['total']}"
        if not r["matched"]:
            unmeasured.append(f"{r['isa']}: no case matched")
        if r["rerun_matched"] > r["total"] * RERUN_MAX:
            unmeasured.append(f"{r['isa']}: {r['rerun_matched']} cases matched only when run again")
        rare = {rule: n for rule, n in r["rules"].items() if n < COVER_MIN}
        if r["total"] < COVER_CASES:
            print(f"[{r['isa']}] coverage is not asked of {r['total']} cases")
        elif rare:
            unmeasured.append(f"{r['isa']}: rules with fewer than {COVER_MIN} matched cases: {rare}")
        else:
            least = min(r["rules"], key=r["rules"].get)
            print(f"[{r['isa']}] every rule of the model compared: {len(r['rules'])}, the least {least} in {r['rules'][least]} cases")
    for what in unmeasured:
        print("NOT MEASURED:", what)
    if any(r["mismatch_count"] for r in reports):
        sys.exit(3)
    sys.exit(2 if unmeasured else 0)


if __name__ == "__main__":
    main()
