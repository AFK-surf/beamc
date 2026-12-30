use beamc_core::beam::{self, etf, BeamArg, BeamModule};
use beamc_core::encode::{aarch64, x86_64};
use beamc_core::mach::{AluOp, Cond, FloatBin, MachOp, ShiftOp, FPR_BASE};
use std::env;
use std::fs;
use std::io::{self, BufRead, Write};

mod f0_trace;
#[cfg(feature = "stages")]
mod mutants;
#[cfg(feature = "stages")]
mod stage_trace;

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed ^ 0x9E37_79B9_7F4A_7C15)
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn pick(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xF) as usize] as char);
    }
    s
}

fn hex_encode_tok(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        "-".to_string()
    } else {
        hex_encode(bytes)
    }
}

const IMM64_EDGE: &[u64] = &[
    0,
    1,
    2,
    0x7F,
    0x80,
    0xFFFF,
    0x1_0000,
    0x7FFF_FFFF,
    0x8000_0000,
    0xFFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FFFE,
    0xFFFF_FFFF_8000_0000,
    0xFFFF_FFFF_7FFF_FFFF,
    0x8000_0000_0000_0000,
    0x7FFF_FFFF_FFFF_FFFF,
    0x00FF_00FF_00FF_00FF,
    0x5555_5555_5555_5555,
    0xAAAA_AAAA_AAAA_AAAA,
    0x0000_FFFF_0000_0000,
    0xFFFF_0000_FFFF_FFFF,
    0x1234_5678_9ABC_DEF0,
];

const IMM32_EDGE: &[i32] = &[
    0,
    1,
    -1,
    2,
    -2,
    7,
    -7,
    127,
    -128,
    128,
    -129,
    255,
    -256,
    256,
    4095,
    -4095,
    4096,
    -4096,
    8192,
    32760,
    32768,
    65536,
    -65536,
    i32::MAX,
    i32::MIN,
];

const ALU_OPS_ALL: &[AluOp] = &[
    AluOp::Add,
    AluOp::Sub,
    AluOp::And,
    AluOp::Or,
    AluOp::Xor,
    AluOp::Mul,
];
const ALU_OPS_IMM: &[AluOp] = &[AluOp::Add, AluOp::Sub, AluOp::And, AluOp::Or, AluOp::Xor];
const SHIFT_OPS: &[ShiftOp] = &[ShiftOp::Shl, ShiftOp::Shr, ShiftOp::Sar];
const FLOAT_OPS: &[FloatBin] = &[FloatBin::Add, FloatBin::Sub, FloatBin::Mul, FloatBin::Div];
const INT_CONDS: &[Cond] = &[
    Cond::Eq,
    Cond::Ne,
    Cond::Lt,
    Cond::Le,
    Cond::Gt,
    Cond::Ge,
    Cond::Ult,
    Cond::Ule,
    Cond::Ugt,
    Cond::Uge,
    Cond::Ovf,
    Cond::NoOvf,
];
const FP_CONDS: &[Cond] = &[Cond::Unord, Cond::Ord, Cond::Ult, Cond::Uge];

fn rand_imm64(rng: &mut Rng) -> u64 {
    if rng.pick(2) == 0 {
        IMM64_EDGE[rng.pick(IMM64_EDGE.len())]
    } else {
        rng.next_u64()
    }
}

fn rand_imm32(rng: &mut Rng) -> i32 {
    if rng.pick(2) == 0 {
        IMM32_EDGE[rng.pick(IMM32_EDGE.len())]
    } else {
        rng.next_u64() as i32
    }
}

fn rand_mem_off(rng: &mut Rng) -> i32 {
    const OFFS: &[i32] = &[
        0, 8, -8, 16, -16, 24, -24, 64, -64, 120, -120, 127, -128, 128, -129, 248, -256, 256,
        -264, 512, -512, 4096, -4096, 32760, 32768, -40000, 40000,
    ];
    OFFS[rng.pick(OFFS.len())]
}

/// Emit a real `beamc-core` `emit_ops` slice for x86-64.
fn emit_x86_slices(count: usize, seed: u64) {
    let mut rng = Rng::new(seed);
    let mut out = io::BufWriter::new(io::stdout().lock());
    for idx in 0..count {
        let mut ops: Vec<MachOp> = Vec::new();
        let mut num_labels = 0u32;
        let mut base_reg: i32 = -1;
        let mut mem_off: i32 = 0;
        let kind;
        let category = idx % 10;

        match category {
            0 => {
                // ALU RR / RI + Cmp + SetCC + Jcc
                kind = "alu_cmp_jcc";
                let r1 = rng.pick(16) as u8;
                let r2 = rng.pick(16) as u8;
                let r3 = rng.pick(16) as u8;
                ops.push(MachOp::AluRR {
                    op: ALU_OPS_ALL[rng.pick(ALU_OPS_ALL.len())],
                    dst: r1,
                    src: r2,
                });
                ops.push(MachOp::AluRI {
                    op: ALU_OPS_IMM[rng.pick(ALU_OPS_IMM.len())],
                    dst: r2,
                    imm: rand_imm32(&mut rng),
                });
                if rng.pick(2) == 0 {
                    ops.push(MachOp::CmpRR { a: r1, b: r2 });
                } else {
                    ops.push(MachOp::CmpRI {
                        a: r1,
                        imm: rand_imm32(&mut rng),
                    });
                }
                let cond = INT_CONDS[rng.pick(INT_CONDS.len())];
                ops.push(MachOp::SetCC { cond, dst: r3 });
                let lbl = num_labels;
                num_labels += 1;
                ops.push(MachOp::Jcc { cond, label: lbl });
                ops.push(MachOp::AluRI {
                    op: AluOp::Xor,
                    dst: r3,
                    imm: 0x55,
                });
                ops.push(MachOp::Label(lbl));
            }
            1 => {
                // MulOvf + Jcc MulOvf / SetCC MulOvf
                kind = "mul_ovf";
                let d = rng.pick(16) as u8;
                let s = rng.pick(16) as u8;
                let dst_flag = rng.pick(16) as u8;
                ops.push(MachOp::MulOvf { dst: d, src: s });
                let lbl = num_labels;
                num_labels += 1;
                if rng.pick(2) == 0 {
                    ops.push(MachOp::SetCC {
                        cond: Cond::MulOvf,
                        dst: dst_flag,
                    });
                } else {
                    ops.push(MachOp::Jcc {
                        cond: Cond::MulOvf,
                        label: lbl,
                    });
                    ops.push(MachOp::MovRI {
                        dst: dst_flag,
                        imm: 0x1234,
                    });
                    ops.push(MachOp::Label(lbl));
                }
            }
            2 => {
                // Shifts + MovRI + MovRR
                kind = "shift_mov";
                let d = rng.pick(16) as u8;
                let s = rng.pick(16) as u8;
                const AMTS: &[u8] = &[0, 1, 2, 7, 8, 15, 31, 32, 62, 63, 64, 65];
                ops.push(MachOp::MovRI {
                    dst: d,
                    imm: rand_imm64(&mut rng),
                });
                ops.push(MachOp::Shift {
                    op: SHIFT_OPS[rng.pick(SHIFT_OPS.len())],
                    dst: d,
                    amt: AMTS[rng.pick(AMTS.len())],
                });
                ops.push(MachOp::MovRR { dst: s, src: d });
            }
            3 => {
                // Memory Load / Store / Lea (GPR) with all base regs including RSP(4)/RBP(5)/R12(12)/R13(13)
                kind = "mem_gpr";
                let special_bases: &[u8] = &[0, 3, 4, 5, 6, 7, 12, 13, 15];
                let b = if rng.pick(2) == 0 {
                    special_bases[rng.pick(special_bases.len())]
                } else {
                    rng.pick(16) as u8
                };
                let mut d = rng.pick(16) as u8;
                if d == b {
                    d = (b + 1) % 16;
                }
                let off = rand_mem_off(&mut rng);
                base_reg = b as i32;
                mem_off = off;
                ops.push(MachOp::Store {
                    src: d,
                    base: b,
                    off,
                });
                let dst2 = (d + 2) % 16;
                ops.push(MachOp::Load {
                    dst: if dst2 == b { (b + 3) % 16 } else { dst2 },
                    base: b,
                    off,
                });
                ops.push(MachOp::Lea {
                    dst: (b + 5) % 16,
                    base: b,
                    off,
                });
            }
            4 => {
                // Memory Load / Store (FPR)
                kind = "mem_fpr";
                let b = rng.pick(16) as u8;
                let f1_idx = rng.pick(16) as u8;
                let f2_idx = (f1_idx + 1 + (rng.pick(15) as u8)) % 16;
                let f1 = FPR_BASE + f1_idx;
                let f2 = FPR_BASE + f2_idx;
                let off = rand_mem_off(&mut rng);
                base_reg = b as i32;
                mem_off = off;
                ops.push(MachOp::Store {
                    src: f1,
                    base: b,
                    off,
                });
                ops.push(MachOp::Load {
                    dst: f2,
                    base: b,
                    off,
                });
            }
            5 => {
                // FloatBin (respecting x86 two-address invariant: dst != rhs unless Add/Mul or dst == lhs)
                kind = "float_bin";
                let op = FLOAT_OPS[rng.pick(FLOAT_OPS.len())];
                let lhs = FPR_BASE + (rng.pick(14) as u8);
                let rhs = FPR_BASE + (rng.pick(14) as u8);
                let mut dst = FPR_BASE + (rng.pick(14) as u8);
                if matches!(op, FloatBin::Sub | FloatBin::Div) && dst == rhs && dst != lhs {
                    dst = lhs;
                }
                ops.push(MachOp::FloatBin { op, dst, lhs, rhs });
            }
            6 => {
                // FloatSqrt + FloatCmp + Jcc/SetCC
                kind = "float_sqrt_cmp";
                let f1 = FPR_BASE + (rng.pick(14) as u8);
                let f2 = FPR_BASE + (rng.pick(14) as u8);
                let g = rng.pick(16) as u8;
                ops.push(MachOp::FloatSqrt { dst: f1, src: f2 });
                ops.push(MachOp::FloatCmp { a: f1, b: f2 });
                let cond = FP_CONDS[rng.pick(FP_CONDS.len())];
                ops.push(MachOp::SetCC { cond, dst: g });
            }
            7 => {
                // IntToFloat + FloatToInt + GPR<->FPR MovRR
                kind = "float_conv";
                let g1 = rng.pick(16) as u8;
                let g2 = rng.pick(16) as u8;
                let f1_idx = rng.pick(16) as u8;
                let f2_idx = (f1_idx + 1 + (rng.pick(15) as u8)) % 16;
                let f1 = FPR_BASE + f1_idx;
                let f2 = FPR_BASE + f2_idx;
                ops.push(MachOp::IntToFloat { dst: f1, src: g1 });
                ops.push(MachOp::MovRR { dst: f2, src: f1 });
                ops.push(MachOp::MovRR { dst: g2, src: f2 });
                ops.push(MachOp::MovRR { dst: f2, src: g1 });
                if rng.pick(2) == 0 {
                    ops.push(MachOp::FloatToInt { dst: g2, src: f1 });
                }
            }
            8 => {
                // Jmp + multi-block straight control flow
                kind = "jmp_cfg";
                let d = rng.pick(16) as u8;
                let s = rng.pick(16) as u8;
                let l0 = 0u32;
                let l1 = 1u32;
                num_labels = 2;
                ops.push(MachOp::AluRR {
                    op: AluOp::Add,
                    dst: d,
                    src: s,
                });
                ops.push(MachOp::Jmp { label: l1 });
                ops.push(MachOp::Label(l0));
                ops.push(MachOp::AluRI {
                    op: AluOp::Sub,
                    dst: d,
                    imm: 1,
                });
                ops.push(MachOp::Label(l1));
                ops.push(MachOp::AluRI {
                    op: AluOp::Xor,
                    dst: d,
                    imm: 7,
                });
            }
            _ => {
                // Mixed multi-op sequence (4-8 ops)
                kind = "mixed";
                let len = 4 + rng.pick(5);
                for _ in 0..len {
                    match rng.pick(5) {
                        0 => ops.push(MachOp::AluRR {
                            op: ALU_OPS_ALL[rng.pick(ALU_OPS_ALL.len())],
                            dst: rng.pick(16) as u8,
                            src: rng.pick(16) as u8,
                        }),
                        1 => ops.push(MachOp::AluRI {
                            op: ALU_OPS_IMM[rng.pick(ALU_OPS_IMM.len())],
                            dst: rng.pick(16) as u8,
                            imm: rand_imm32(&mut rng),
                        }),
                        2 => ops.push(MachOp::MovRI {
                            dst: rng.pick(16) as u8,
                            imm: rand_imm64(&mut rng),
                        }),
                        3 => ops.push(MachOp::Shift {
                            op: SHIFT_OPS[rng.pick(SHIFT_OPS.len())],
                            dst: rng.pick(16) as u8,
                            amt: (rng.pick(64)) as u8,
                        }),
                        _ => ops.push(MachOp::MovRR {
                            dst: rng.pick(16) as u8,
                            src: rng.pick(16) as u8,
                        }),
                    }
                }
            }
        }

        let mut em = x86_64::X86Emitter::new();
        let res = x86_64::emit_ops(&mut em, &ops, num_labels, 0, 0);
        if !res.bad && !em.buf.is_empty() {
            writeln!(
                out,
                "SLICE {} {} {} {}",
                kind,
                hex_encode(&em.buf),
                base_reg,
                mem_off
            )
            .unwrap();
        }
    }
}

/// Pick an AArch64 GPR avoiding IP0 (16) and save_reg (18).
fn pick_a64_gpr(rng: &mut Rng) -> u8 {
    loop {
        let r = rng.pick(31) as u8;
        if r != 16 && r != 18 {
            return r;
        }
    }
}

/// Emit real `beamc-core` `emit_ops` slices for AArch64 (including `fuse_mov` and branch islands).
fn emit_a64_slices(count: usize, seed: u64) {
    let mut rng = Rng::new(seed);
    let mut out = io::BufWriter::new(io::stdout().lock());
    for idx in 0..count {
        let mut ops: Vec<MachOp> = Vec::new();
        let mut num_labels = 0u32;
        let mut base_reg: i32 = -1;
        let mut mem_off: i32 = 0;
        let kind;
        let category = idx % 11;

        if category == 10 {
            // AArch64 branch-island veneer:
            //   [0x00] b +8         (skip over nothing -> enters veneer, or enters directly)
            //   Wait: test both forward and backward branch-island veneers!
            //   Forward veneer at offset 0:
            //     adr x16, #0           (0x10000010)
            //     ldrsw x17, [x16, #16] (0xB9801211)
            //     add x16, x16, x17     (0x8B110210)
            //     br x16                (0xD61F0200)
            //     .word disp            (jumps past filler nops to target block!)
            kind = "branch_island";
            let mut buf: Vec<u8> = Vec::new();
            let push_w = |b: &mut Vec<u8>, w: u32| b.extend_from_slice(&w.to_le_bytes());
            if rng.pick(2) == 0 {
                // Forward veneer jumping over k NOPs to an `add x0, x1, x2`
                let nops = 1 + rng.pick(8);
                let disp = (20 + 4 * nops) as i32;
                push_w(&mut buf, 0x1000_0010); // adr x16, #0
                push_w(&mut buf, 0xB980_1211); // ldrsw x17, [x16, #16]
                push_w(&mut buf, 0x8B11_0210); // add x16, x16, x17
                push_w(&mut buf, 0xD61F_0200); // br x16
                push_w(&mut buf, disp as u32);
                for _ in 0..nops {
                    push_w(&mut buf, 0xD503_201F); // nop
                }
                push_w(&mut buf, 0x8B02_0020); // add x0, x1, x2
            } else {
                // Backward veneer:
                //   0x00: b +12 (to veneer at 0x0C)
                //   0x04: add x0, x1, x2 (target of backward veneer!)
                //   0x08: b +24 (to end at 0x20)
                //   0x0C: veneer with disp = -8 (0x0C - 8 = 0x04)
                //   0x20: end
                push_w(&mut buf, 0x1400_0003); // b +12
                push_w(&mut buf, 0x8B02_0020); // add x0, x1, x2
                push_w(&mut buf, 0x1400_0006); // b +24
                push_w(&mut buf, 0x1000_0010); // adr x16, #0
                push_w(&mut buf, 0xB980_1211); // ldrsw x17, [x16, #16]
                push_w(&mut buf, 0x8B11_0210); // add x16, x16, x17
                push_w(&mut buf, 0xD61F_0200); // br x16
                push_w(&mut buf, (-8i32) as u32);
            }
            writeln!(out, "SLICE {} {} -1 0", kind, hex_encode(&buf)).unwrap();
            continue;
        }

        match category {
            0 => {
                // `fuse_mov`: MovRR d, a followed immediately by AluRR / AluRI / Shift
                kind = "fuse_mov";
                let d = pick_a64_gpr(&mut rng);
                let a = pick_a64_gpr(&mut rng);
                let s = pick_a64_gpr(&mut rng);
                ops.push(MachOp::MovRR { dst: d, src: a });
                match rng.pick(3) {
                    0 => ops.push(MachOp::AluRR {
                        op: ALU_OPS_ALL[rng.pick(ALU_OPS_ALL.len())],
                        dst: d,
                        src: s,
                    }),
                    1 => ops.push(MachOp::AluRI {
                        op: ALU_OPS_IMM[rng.pick(ALU_OPS_IMM.len())],
                        dst: d,
                        imm: rand_imm32(&mut rng),
                    }),
                    _ => ops.push(MachOp::Shift {
                        op: SHIFT_OPS[rng.pick(SHIFT_OPS.len())],
                        dst: d,
                        amt: (rng.pick(64)) as u8,
                    }),
                }
            }
            1 => {
                // ALU RR / RI + Cmp + SetCC + Jcc
                kind = "alu_cmp_jcc";
                let r1 = pick_a64_gpr(&mut rng);
                let r2 = pick_a64_gpr(&mut rng);
                let r3 = pick_a64_gpr(&mut rng);
                ops.push(MachOp::AluRR {
                    op: ALU_OPS_ALL[rng.pick(ALU_OPS_ALL.len())],
                    dst: r1,
                    src: r2,
                });
                ops.push(MachOp::AluRI {
                    op: ALU_OPS_IMM[rng.pick(ALU_OPS_IMM.len())],
                    dst: r2,
                    imm: rand_imm32(&mut rng),
                });
                if rng.pick(2) == 0 {
                    ops.push(MachOp::CmpRR { a: r1, b: r2 });
                } else {
                    ops.push(MachOp::CmpRI {
                        a: r1,
                        imm: rand_imm32(&mut rng),
                    });
                }
                let cond = INT_CONDS[rng.pick(INT_CONDS.len())];
                ops.push(MachOp::SetCC { cond, dst: r3 });
                let lbl = num_labels;
                num_labels += 1;
                ops.push(MachOp::Jcc { cond, label: lbl });
                ops.push(MachOp::AluRI {
                    op: AluOp::Xor,
                    dst: r3,
                    imm: 0x55,
                });
                ops.push(MachOp::Label(lbl));
            }
            2 => {
                // MulOvf (smulh + cmp asr #63) + SetCC / Jcc
                kind = "mul_ovf";
                let d = pick_a64_gpr(&mut rng);
                let s = pick_a64_gpr(&mut rng);
                let df = pick_a64_gpr(&mut rng);
                ops.push(MachOp::MulOvf { dst: d, src: s });
                let lbl = num_labels;
                num_labels += 1;
                if rng.pick(2) == 0 {
                    ops.push(MachOp::SetCC {
                        cond: Cond::MulOvf,
                        dst: df,
                    });
                } else {
                    ops.push(MachOp::Jcc {
                        cond: Cond::MulOvf,
                        label: lbl,
                    });
                    ops.push(MachOp::MovRI {
                        dst: df,
                        imm: 0x1234,
                    });
                    ops.push(MachOp::Label(lbl));
                }
            }
            3 => {
                // MovRI (hits movz, movn, orr #bitmask, movz/movn+movk*) + Shift
                kind = "mov_imm_shift";
                let d = pick_a64_gpr(&mut rng);
                const AMTS: &[u8] = &[0, 1, 2, 7, 16, 31, 32, 62, 63];
                ops.push(MachOp::MovRI {
                    dst: d,
                    imm: rand_imm64(&mut rng),
                });
                ops.push(MachOp::Shift {
                    op: SHIFT_OPS[rng.pick(SHIFT_OPS.len())],
                    dst: d,
                    amt: AMTS[rng.pick(AMTS.len())],
                });
            }
            4 => {
                // Memory Load / Store / Lea (GPR) with scaled, unscaled, and large offsets (using x16)
                kind = "mem_gpr";
                let b = if rng.pick(5) == 0 {
                    31 // SP as base!
                } else {
                    pick_a64_gpr(&mut rng)
                };
                let mut d = pick_a64_gpr(&mut rng);
                if d == b {
                    d = (b + 1) % 15;
                }
                let mut d2 = pick_a64_gpr(&mut rng);
                if d2 == b {
                    d2 = (b + 2) % 15;
                }
                let off = rand_mem_off(&mut rng);
                base_reg = b as i32;
                mem_off = off;
                ops.push(MachOp::Store {
                    src: d,
                    base: b,
                    off,
                });
                ops.push(MachOp::Load {
                    dst: d2,
                    base: b,
                    off,
                });
                let mut d3 = pick_a64_gpr(&mut rng);
                if d3 == b {
                    d3 = (b + 3) % 15;
                }
                ops.push(MachOp::Lea {
                    dst: d3,
                    base: b,
                    off,
                });
            }
            5 => {
                // Memory Load / Store (FPR)
                kind = "mem_fpr";
                let b = if rng.pick(5) == 0 {
                    31
                } else {
                    pick_a64_gpr(&mut rng)
                };
                let f1_idx = rng.pick(32) as u8;
                let f2_idx = (f1_idx + 1 + (rng.pick(31) as u8)) % 32;
                let f1 = FPR_BASE + f1_idx;
                let f2 = FPR_BASE + f2_idx;
                let off = rand_mem_off(&mut rng);
                base_reg = b as i32;
                mem_off = off;
                ops.push(MachOp::Store {
                    src: f1,
                    base: b,
                    off,
                });
                ops.push(MachOp::Load {
                    dst: f2,
                    base: b,
                    off,
                });
            }
            6 => {
                // FloatBin
                kind = "float_bin";
                let op = FLOAT_OPS[rng.pick(FLOAT_OPS.len())];
                let dst = FPR_BASE + (rng.pick(32) as u8);
                let lhs = FPR_BASE + (rng.pick(32) as u8);
                let rhs = FPR_BASE + (rng.pick(32) as u8);
                ops.push(MachOp::FloatBin { op, dst, lhs, rhs });
            }
            7 => {
                // FloatSqrt + FloatCmp + SetCC
                kind = "float_sqrt_cmp";
                let f1_idx = rng.pick(32) as u8;
                let f2_idx = (f1_idx + 1 + (rng.pick(31) as u8)) % 32;
                let f1 = FPR_BASE + f1_idx;
                let f2 = FPR_BASE + f2_idx;
                let g = pick_a64_gpr(&mut rng);
                ops.push(MachOp::FloatSqrt { dst: f1, src: f2 });
                ops.push(MachOp::FloatCmp { a: f1, b: f2 });
                let cond = FP_CONDS[rng.pick(FP_CONDS.len())];
                ops.push(MachOp::SetCC { cond, dst: g });
            }
            8 => {
                // IntToFloat + FloatToInt + GPR<->FPR MovRR
                kind = "float_conv";
                let g1 = pick_a64_gpr(&mut rng);
                let g2 = pick_a64_gpr(&mut rng);
                let f1_idx = rng.pick(32) as u8;
                let f2_idx = (f1_idx + 1 + (rng.pick(31) as u8)) % 32;
                let f1 = FPR_BASE + f1_idx;
                let f2 = FPR_BASE + f2_idx;
                ops.push(MachOp::IntToFloat { dst: f1, src: g1 });
                ops.push(MachOp::MovRR { dst: f2, src: f1 });
                ops.push(MachOp::MovRR { dst: g2, src: f2 });
                ops.push(MachOp::MovRR { dst: f2, src: g1 });
                if rng.pick(2) == 0 {
                    ops.push(MachOp::FloatToInt { dst: g2, src: f1 });
                }
            }
            _ => {
                // Mixed multi-op + Jmp
                kind = "mixed";
                let d = pick_a64_gpr(&mut rng);
                let s = pick_a64_gpr(&mut rng);
                let l0 = 0u32;
                let l1 = 1u32;
                num_labels = 2;
                ops.push(MachOp::MovRR { dst: d, src: s });
                ops.push(MachOp::AluRI {
                    op: ALU_OPS_IMM[rng.pick(ALU_OPS_IMM.len())],
                    dst: d,
                    imm: rand_imm32(&mut rng),
                });
                ops.push(MachOp::Jmp { label: l1 });
                ops.push(MachOp::Label(l0));
                ops.push(MachOp::AluRI {
                    op: AluOp::Sub,
                    dst: d,
                    imm: 1,
                });
                ops.push(MachOp::Label(l1));
                ops.push(MachOp::AluRR {
                    op: ALU_OPS_ALL[rng.pick(ALU_OPS_ALL.len())],
                    dst: d,
                    src: s,
                });
            }
        }

        let mut em = aarch64::A64Emitter::new();
        let res = aarch64::emit_ops(&mut em, &ops, num_labels, 0, 0);
        if !res.bad && !em.buf.is_empty() {
            writeln!(
                out,
                "SLICE {} {} {} {}",
                kind,
                hex_encode(&em.buf),
                base_reg,
                mem_off
            )
            .unwrap();
        }
    }
}

fn push_arg(toks: &mut Vec<String>, a: &BeamArg) {
    match a {
        BeamArg::LiteralInt(n) => {
            toks.push("LI".into());
            toks.push(n.to_string());
        }
        BeamArg::BigInt(bs) => {
            toks.push("BI".into());
            toks.push(hex_encode_tok(bs));
        }
        BeamArg::Atom(i) => {
            toks.push("AT".into());
            toks.push(i.to_string());
        }
        BeamArg::XReg(r) => {
            toks.push("XR".into());
            toks.push(r.to_string());
        }
        BeamArg::YReg(r) => {
            toks.push("YR".into());
            toks.push(r.to_string());
        }
        BeamArg::FReg(r) => {
            toks.push("FR".into());
            toks.push(r.to_string());
        }
        BeamArg::Label(l) => {
            toks.push("LB".into());
            toks.push(l.to_string());
        }
        BeamArg::LiteralRef(i) => {
            toks.push("LR".into());
            toks.push(i.to_string());
        }
        BeamArg::FloatBits(b) => {
            toks.push("FB".into());
            toks.push(b.to_string());
        }
        BeamArg::List(xs) => {
            toks.push("LS".into());
            toks.push(xs.len().to_string());
            for x in xs {
                push_arg(toks, x);
            }
        }
        BeamArg::AllocList(xs) => {
            toks.push("AL".into());
            toks.push(xs.len().to_string());
            for (k, v) in xs {
                toks.push(k.to_string());
                toks.push(v.to_string());
            }
        }
        BeamArg::TypedReg { reg: r, is_y, type_idx: ty } => {
            toks.push("TR".into());
            toks.push(r.to_string());
            toks.push(if *is_y { "1" } else { "0" }.into());
            toks.push(ty.to_string());
        }
        BeamArg::Unsigned(u) => {
            toks.push("UN".into());
            toks.push(u.to_string());
        }
        BeamArg::Nil => {
            toks.push("NL".into());
        }
        BeamArg::Char(c) => {
            toks.push("CH".into());
            toks.push(c.to_string());
        }
    }
}

fn push_etf_node(toks: &mut Vec<String>, n: &etf::EtfNode) {
    match n {
        etf::EtfNode::Int(v) => {
            toks.push("I".into());
            toks.push(v.to_string());
        }
        etf::EtfNode::BigInt { negative: neg, magnitude_le: bs } => {
            toks.push("B".into());
            toks.push(if *neg { "1" } else { "0" }.into());
            toks.push(hex_encode_tok(bs));
        }
        etf::EtfNode::Atom(s) => {
            toks.push("A".into());
            toks.push(hex_encode_tok(s.as_bytes()));
        }
        etf::EtfNode::Nil => {
            toks.push("N".into());
        }
        etf::EtfNode::FloatBits(bits) => {
            toks.push("F".into());
            toks.push(bits.to_string());
        }
        etf::EtfNode::Tuple(fs) => {
            toks.push("T".into());
            toks.push(fs.len().to_string());
            for f in fs {
                toks.push(f.to_string());
            }
        }
        etf::EtfNode::Cons { head: h, tail: t } => {
            toks.push("C".into());
            toks.push(h.to_string());
            toks.push(t.to_string());
        }
        etf::EtfNode::Binary { bytes: bs, bit_size: bits } => {
            toks.push("Y".into());
            toks.push(hex_encode_tok(bs));
            toks.push(bits.to_string());
        }
        etf::EtfNode::Map { keys: ks, values: vs } => {
            toks.push("M".into());
            toks.push(ks.len().to_string());
            for k in ks {
                toks.push(k.to_string());
            }
            for v in vs {
                toks.push(v.to_string());
            }
        }
        etf::EtfNode::Export { module: m, function: f, arity: a } => {
            toks.push("E".into());
            toks.push(m.to_string());
            toks.push(f.to_string());
            toks.push(a.to_string());
        }
        etf::EtfNode::NativeRecord { flags, module: m, name, keys: fs, values: vs } => {
            toks.push("R".into());
            toks.push(flags.to_string());
            toks.push(m.to_string());
            toks.push(name.to_string());
            toks.push(fs.len().to_string());
            for f in fs {
                toks.push(f.to_string());
            }
            for v in vs {
                toks.push(v.to_string());
            }
        }
    }
}

fn serialize_module(id: &str, entry_fun: &str, m: &BeamModule) -> String {
    let mut toks: Vec<String> = Vec::new();
    toks.push("MOD".into());
    toks.push(id.into());
    toks.push(hex_encode_tok(entry_fun.as_bytes()));
    toks.push(hex_encode_tok(m.name.as_bytes()));
    // atoms
    toks.push(m.atoms.len().to_string());
    for a in &m.atoms {
        toks.push(hex_encode_tok(a.as_bytes()));
    }
    // exports
    toks.push(m.exports.len().to_string());
    for e in &m.exports {
        toks.push(e.fun_atom.to_string());
        toks.push(e.arity.to_string());
        toks.push(e.label.to_string());
    }
    // imports
    toks.push(m.imports.len().to_string());
    for i in &m.imports {
        toks.push(i.mod_atom.to_string());
        toks.push(i.fun_atom.to_string());
        toks.push(i.arity.to_string());
    }
    // funs
    toks.push(m.funs.len().to_string());
    for f in &m.funs {
        toks.push(f.fun_atom.to_string());
        toks.push(f.arity.to_string());
        toks.push(f.label.to_string());
        toks.push(f.index.to_string());
        toks.push(f.num_free.to_string());
        toks.push(f.old_uniq.to_string());
    }
    // decoded literals via real beamc_core::beam::etf::decode_etf
    toks.push(m.literals.len().to_string());
    for lit in &m.literals {
        match etf::decode_etf(lit) {
            Ok(term) => {
                toks.push("1".into());
                toks.push(term.root.to_string());
                toks.push(term.nodes.len().to_string());
                for node in &term.nodes {
                    push_etf_node(&mut toks, node);
                }
            }
            Err(_) => {
                toks.push("0".into());
            }
        }
    }
    // records
    toks.push(m.records.len().to_string());
    for r in &m.records {
        toks.push(r.name_atom.to_string());
        toks.push(if r.exported { "1" } else { "0" }.into());
        toks.push(r.field_atoms.len().to_string());
        for fa in &r.field_atoms {
            toks.push(fa.to_string());
        }
        for fd in &r.field_defaults {
            match fd {
                Some(arg) => {
                    toks.push("1".into());
                    push_arg(&mut toks, arg);
                }
                None => toks.push("0".into()),
            }
        }
    }
    // strings
    toks.push(hex_encode_tok(&m.strings));
    // code
    toks.push(m.code.len().to_string());
    for ins in &m.code {
        toks.push(ins.opcode.to_string());
        toks.push(ins.args.len().to_string());
        for arg in &ins.args {
            push_arg(&mut toks, arg);
        }
    }
    toks.join(" ")
}

fn decode_beam_stdin() {
    let stdin = io::stdin();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() < 3 {
            continue;
        }
        let id = parts[0];
        let path = parts[1];
        let entry_fun = parts[2];
        match fs::read(path) {
            Err(e) => {
                writeln!(out, "DECODE_ERR {} io:{}", id, e).unwrap();
            }
            Ok(bytes) => match beam::decode_module(&bytes) {
                Err(e) => {
                    writeln!(out, "DECODE_ERR {} {}:{}", id, e.stage, e.message).unwrap();
                }
                Ok(m) => {
                    writeln!(out, "{}", serialize_module(id, entry_fun, &m)).unwrap();
                }
            },
        }
    }
}

/// `orch-trace [--cut] <module.beam>...`: the certified build of these modules as one program (with `--cut`, the one
/// with CUT-SWITCH, on the oracle's certificates, which `CERTS` prints), once as it is and
/// once with each change to what the ends hand back: `CASE <change>`, then one `<FIELD> <Debug>`
/// line per part of the run (`beamc_core::orch_trace::OrchTrace`).
fn orch_trace(args: &[String]) {
    use beamc_core::orch_trace::{trace_certified, Change, CHANGES};
    let cut = args.first().is_some_and(|a| a == "--cut");
    let paths = &args[usize::from(cut)..];
    let raws: Vec<Vec<u8>> = paths.iter().map(|p| fs::read(p).unwrap_or_else(|e| panic!("{p}: {e}"))).collect();
    let refs: Vec<&[u8]> = raws.iter().map(Vec::as_slice).collect();
    let certs = cut.then(|| cut_certs(&refs));
    for change in CHANGES {
        // only the cut route takes a program with a local fun row
        if change == Change::FunRow && !cut {
            continue;
        }
        let t = trace_certified(&refs, certs.as_deref(), change);
        println!("CASE {change:?}");
        println!("CERTS {certs:?}");
        println!("RECORDED {:?}", t.recorded);
        println!("EXTRA {:?}", t.extra);
        println!("MACH {:?}", t.mach);
        println!("ENCODED {:?}", t.encoded);
        println!("VALIDATED {:?}", t.validated);
        println!("REFLECTED {:?}", t.reflected);
        println!("RESULT {:?}", t.result);
        // a program refused before the encoder has nothing to change
        if t.encoded.is_none() {
            break;
        }
    }
}

#[cfg(feature = "stages")]
fn cut_certs(raws: &[&[u8]]) -> Vec<beamc_core::certfmt::Cert> {
    let (low, mach) = beamc_core::certified_selection(raws, beamc_core::Target::LinuxX86_64, &Default::default()).expect("selection");
    beamc_oracle::cut_cert::cut_certs_any(&low, &mach).0
}

#[cfg(not(feature = "stages"))]
fn cut_certs(_: &[&[u8]]) -> Vec<beamc_core::certfmt::Cert> {
    panic!("orch-trace --cut needs the feature `stages`")
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: beamc-fuzz-helper <emit-x86|emit-a64> <count> <seed> | decode-beam | f0-trace [path] | orch-trace [--cut] <module.beam>... | stage-trace [--cut] <module.beam>... (feature `stages`)");
        std::process::exit(2);
    }
    match args[1].as_str() {
        "emit-x86" => {
            let count: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1000);
            let seed: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1);
            emit_x86_slices(count, seed);
        }
        "emit-a64" => {
            let count: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1000);
            let seed: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1);
            emit_a64_slices(count, seed);
        }
        "decode-beam" => decode_beam_stdin(),
        "f0-trace" => {
            f0_trace::f0_trace(args.get(2).map_or("tests/fixtures/f0/f0.beam", String::as_str))
        }
        // one case per program and change, for scripts/orch-diff.py
        "orch-trace" => orch_trace(&args[2..]),
        // every extracted stage of one program, for scripts/stage-diff.py
        #[cfg(feature = "stages")]
        "stage-trace" => stage_trace::stage_trace(&args[2..]),
        #[cfg(feature = "stages")]
        "stage-cover" => stage_trace::stage_cover(&args[2..]),
        #[cfg(all(feature = "stages", coverage_run))]
        "stage-fuzz" => stage_trace::stage_fuzz(&args[2..]),
        other => {
            eprintln!("unknown subcommand: {}", other);
            std::process::exit(2);
        }
    }
}
