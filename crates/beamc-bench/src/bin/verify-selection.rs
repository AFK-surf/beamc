//! Selection-checker corpus runner: compiles the given `.beam` files as one closed-world
//! program for the three native targets, runs instruction selection and the single-pass F0
//! checker (`mach_verify::linear`) per function, and reports coverage, mismatches, mutation
//! detection and cost.
//!
//! usage: verify-selection [--linear] [--mutate N] [--threads T] <file.beam>...
//!
//! `--linear` is accepted for compatibility; the linear checker is the only mode (the symbolic
//! validator `verify_selection` is retired). `DUMP_NAME=mod:fun/arity[,..]` selects functions
//! to dump by name.
//!
//! `ALL_REASONS=1` prints, instead of the statistics, one line per function and target with
//! every uncovered reason class (not just the first one the checker stops at), deduplicated:
//! `mod:fun/arity  index  module_info  reasons  coarse  target  verdict` (tab-separated; classes within a column separated by `;`, `-`
//! when empty). `reasons` splits coarse classes where the template cost differs (`Prim` by op
//! family, `ConstLiteral` by literal kind, apply vs fun, static remote calls vs dynamic
//! `apply`, catch edges); `coarse` uses the checker's own names. Verdicts are the checker's,
//! unchanged.

#![allow(clippy::all)] // corpus tool; formatting-oriented code

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::mach::{self, MachOp, PhysMachFunction};
use beamc_core::Target;
use std::collections::BTreeMap;
use std::time::Instant;

static SEL_NS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

const TARGETS: [Target; 3] = [
    Target::LinuxX86_64,
    Target::LinuxAArch64,
    Target::MacOSAArch64,
];

fn tname(t: Target) -> &'static str {
    match t {
        Target::LinuxX86_64 => "x86_64-linux",
        Target::LinuxAArch64 => "aarch64-linux",
        Target::MacOSAArch64 => "aarch64-macos",
    }
}

/// Deterministic mutation of one function: change one op, operand or jump target.
fn mutate(f: &PhysMachFunction, seed: u64) -> Option<(PhysMachFunction, &'static str, usize)> {
    let n = f.ops.len();
    if n == 0 {
        return None;
    }
    let mut x = seed
        .wrapping_mul(0x9E3779B97F4A7C15)
        .wrapping_add(0x632BE59BD9B4E019);
    x ^= x >> 29;
    let i = (x as usize) % n;
    let kind = (x >> 40) % 6;
    let mut g = f.clone();
    let what: &'static str;
    match (&mut g.ops[i], kind) {
        (MachOp::MovRR { src, .. }, 0) => {
            *src = if *src == 0 { 1 } else { 0 };
            what = "movrr.src";
        }
        (MachOp::MovRI { imm, .. }, _) => {
            *imm ^= 0x10;
            what = "movri.imm";
        }
        (MachOp::Load { off, .. }, _) => {
            *off += 8;
            what = "load.off";
        }
        (MachOp::Store { off, .. }, _) => {
            *off += 8;
            what = "store.off";
        }
        (MachOp::AluRI { imm, .. }, _) => {
            *imm ^= 1;
            what = "aluri.imm";
        }
        (MachOp::AluRR { src, .. }, _) => {
            *src = if *src == 0 { 1 } else { 0 };
            what = "alurr.src";
        }
        (MachOp::CmpRI { imm, .. }, _) => {
            *imm ^= 1;
            what = "cmpri.imm";
        }
        (MachOp::Jcc { cond, .. }, 1) => {
            *cond = mach::negate_cond(*cond);
            what = "jcc.cond";
        }
        (MachOp::Jcc { label, .. }, _) | (MachOp::Jmp { label }, _) => {
            if f.num_labels < 2 {
                return None;
            }
            *label = (*label + 1 + (x as u32 >> 3) % (f.num_labels - 1)) % f.num_labels;
            what = "jump.target";
        }
        (MachOp::CallFunc { safepoint, .. }, _) | (MachOp::CallRt { safepoint, .. }, _) => {
            if f.safepoints.len() < 2 || *safepoint == mach::NO_SAFEPOINT {
                return None;
            }
            *safepoint = (*safepoint + 1) % f.safepoints.len() as u32;
            what = "safepoint.index";
        }
        _ => {
            // Drop the op.
            let op = g.ops.remove(i);
            if matches!(op, MachOp::Label(_)) {
                return None;
            }
            what = "op.delete";
        }
    }
    if g == *f {
        return None;
    }
    Some((g, what, i))
}

/// `--linear` mutations: the classic ones, plus adjacent-op swaps and register-operand
/// changes (the moves the linear checker executes abstractly).
fn mutate_linear(f: &PhysMachFunction, seed: u64, t: Target) -> Option<(PhysMachFunction, &'static str, usize)> {
    let n = f.ops.len();
    if n < 2 {
        return mutate(f, seed);
    }
    let mut x = seed.wrapping_mul(0xD6E8FEB86659FD93).wrapping_add(0x9E3779B97F4A7C15);
    x ^= x >> 31;
    let i = (x as usize) % n;
    let mut g = f.clone();
    let what: &'static str;
    match (x >> 52) % 5 {
        4 => {
            // Spill an unsaved callee-saved register to slot 0 around the first runtime
            // call and reload it (a stale caller root after a collection).
            if f.frame_size == 0 || f.saved_csr_mask != 0 {
                return mutate(f, seed);
            }
            let Some(call) = f.ops.iter().position(|op| matches!(op, MachOp::CallRt { .. } | MachOp::CallFunc { .. })) else {
                return mutate(f, seed);
            };
            let csr = mach::csr_regs(t)[0];
            let sp = mach::reg_info(t).sp;
            g.ops.insert(call + 1, MachOp::Load { dst: csr, base: sp, off: 0 });
            g.ops.insert(call, MachOp::Store { src: csr, base: sp, off: 0 });
            let _ = i;
            what = "csr.spill";
            return Some((g, what, call));
        }
        0 => {
            if i + 1 >= n
                || matches!(g.ops[i], MachOp::Label(_))
                || matches!(g.ops[i + 1], MachOp::Label(_))
            {
                return None;
            }
            g.ops.swap(i, i + 1);
            what = "swap.adjacent";
        }
        1 => {
            let flip = |r: &mut u8| *r = if *r == 0 { 1 } else if *r == 1 { 2 } else { 0 };
            match &mut g.ops[i] {
                MachOp::MovRI { dst, .. } | MachOp::Load { dst, .. } => {
                    flip(dst);
                    what = "reg.dst";
                }
                MachOp::MovRR { dst, .. } => {
                    flip(dst);
                    what = "reg.dst";
                }
                MachOp::Store { src, .. } => {
                    flip(src);
                    what = "store.src";
                }
                MachOp::TailJmpInd { reg } | MachOp::CmpRI { a: reg, .. } => {
                    flip(reg);
                    what = "reg.use";
                }
                MachOp::CallFunc { func, .. } => {
                    *func = func.wrapping_sub(1);
                    what = "callfunc.func";
                }
                MachOp::FrameExit { frame } | MachOp::FrameEnter { frame } => {
                    *frame += 16;
                    what = "frame.size";
                }
                _ => return mutate(f, seed),
            }
        }
        _ => return mutate(f, seed),
    }
    if g == *f {
        return None;
    }
    Some((g, what, i))
}

fn main() {
    let mut files = Vec::new();
    let mut mutate_n = 0u64;
    let mut threads = 4usize;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        if a == "--linear" {
            // The only mode now; accepted for compatibility.
        } else if a == "--mutate" {
            mutate_n = args.next().unwrap().parse().unwrap();
        } else if a == "--threads" {
            threads = args.next().unwrap().parse().unwrap();
        } else {
            files.push(a);
        }
    }
    let mut modules = Vec::new();
    for p in &files {
        let raw = std::fs::read(p).unwrap();
        modules.push(decode_module(&raw).expect("decode"));
    }
    let beam = BeamProgram { modules };
    let ssa = beamc_core::ssa::lift_program(&beam).expect("lift");
    let witness = beamc_oracle::analyze_program_for(&beam, &ssa, Target::LinuxX86_64);
    // `CERTIFIED=1`: the certified build's front half (`compile_program_with` in mode
    // `CERTIFIED_BUILD`): the optimizer does not run, only its read-only IR check.
    let opt = if std::env::var("CERTIFIED").as_deref() == Ok("1") {
        beamc_core::opt::wf::check_program(&ssa).expect("wf");
        ssa.clone()
    } else {
        beamc_core::opt::optimize_program(&ssa, &witness).expect("opt")
    };
    for target in TARGETS {
        let regalloc: Vec<_> = if target == Target::LinuxX86_64 {
            witness.regalloc.clone()
        } else {
            opt.functions
                .iter()
                .map(|f| beamc_oracle::regalloc::allocate_function(f, target).0)
                .collect()
        };
        let low = beamc_core::lower_rt::lower_program(&opt, target).expect("lower");
        let nothrow = mach::compute_nothrow(&low);
        let compact = mach::compute_compact_cold(&low);
        let mctx = mach::compute_match_ctx_params_with_external(&low, &[]);
        let nf = low.functions.len();
        // Selection and verification, per function, on `threads` workers.
        let selected: Vec<PhysMachFunction> = {
            let chunks: Vec<Vec<usize>> = (0..threads)
                .map(|t| (t..nf).step_by(threads).collect())
                .collect();
            let mut out: Vec<Option<PhysMachFunction>> = (0..nf).map(|_| None).collect();
            std::thread::scope(|s| {
                let hs: Vec<_> = chunks
                    .iter()
                    .map(|c| {
                        let low = &low;
                        let regalloc = &regalloc;
                        let nothrow = &nothrow;
                        let compact = &compact;
                        let mctx = &mctx;
                        s.spawn(move || {
                            c.iter()
                                .map(|&i| {
                                    let t0 = Instant::now();
                                    let f = mach::select_function_with_match_ctx(
                                        low, i, target, regalloc, nothrow, compact[i], mctx[i],
                                    )
                                    .expect("select");
                                    SEL_NS.fetch_add(
                                        t0.elapsed().as_nanos() as u64,
                                        std::sync::atomic::Ordering::Relaxed,
                                    );
                                    (i, f)
                                })
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect();
                for h in hs {
                    for (i, f) in h.join().unwrap() {
                        out[i] = Some(f);
                    }
                }
            });
            out.into_iter().map(|x| x.unwrap()).collect()
        };
        let sel_cpu = SEL_NS.swap(0, std::sync::atomic::Ordering::Relaxed) as f64 / 1e9;
        if std::env::var("PRIM_HIST").is_ok() && target == Target::LinuxX86_64 {
            let mut h: BTreeMap<String, (u32, u32)> = BTreeMap::new();
            for lf in &low.functions {
                let mut seen = std::collections::BTreeSet::new();
                for b in &lf.ssa.blocks {
                    for ins in &b.instrs {
                        if let beamc_core::ssa::SsaInstr::Prim { op, .. } = ins {
                            let k = format!("{:?}", op)
                                .split(|c: char| c == '(' || c == ' ' || c == '{')
                                .next()
                                .unwrap()
                                .to_string();
                            let k = if k == "TypeTest" || k == "Cmp" || k == "Bif" {
                                format!("{:?}", op).chars().take(40).collect()
                            } else {
                                k
                            };
                            let e = h.entry(k.clone()).or_default();
                            e.0 += 1;
                            if seen.insert(k) {
                                e.1 += 1;
                            }
                        }
                    }
                }
            }
            let mut v: Vec<_> = h.into_iter().collect();
            v.sort_by(|a, b| b.1 .1.cmp(&a.1 .1));
            for (k, (n, f)) in v.iter().take(45) {
                println!("PRIM {:>6} fns {:>6} {}", f, n, k);
            }
        }
        if std::env::var("LOOP_SCAN").is_ok() {
            // Cycles in the op graph that avoid every SSA block label (inline loops).
            let mut with_loop = 0;
            let mut samples: Vec<u32> = Vec::new();
            let mut sigs: BTreeMap<String, (u32, usize, usize, usize)> = BTreeMap::new();
            for (fi, f) in selected.iter().enumerate() {
                let nb = low.functions[fi].ssa.blocks.len() as u32;
                let n = f.ops.len();
                let mut lab = vec![usize::MAX; f.num_labels as usize];
                for (i, op) in f.ops.iter().enumerate() {
                    if let MachOp::Label(l) = op {
                        lab[*l as usize] = i;
                    }
                }
                let succ = |i: usize| -> Vec<usize> {
                    let mut v = Vec::new();
                    let push = |v: &mut Vec<usize>, t: usize| {
                        if t < n {
                            if let MachOp::Label(l) = f.ops[t] {
                                if l < nb {
                                    return;
                                }
                            }
                            v.push(t);
                        }
                    };
                    match &f.ops[i] {
                        MachOp::Jmp { label } => push(&mut v, lab[*label as usize]),
                        MachOp::Jcc { label, .. } => {
                            push(&mut v, i + 1);
                            push(&mut v, lab[*label as usize]);
                        }
                        MachOp::Ret
                        | MachOp::TailJmpFunc { .. }
                        | MachOp::TailJmpInd { .. }
                        | MachOp::Trap => {}
                        _ => push(&mut v, i + 1),
                    }
                    v
                };
                // iterative DFS colouring
                let mut color = vec![0u8; n];
                let mut found = None;
                for root in 0..n {
                    if color[root] != 0 || found.is_some() {
                        continue;
                    }
                    let mut st = vec![(root, 0usize)];
                    color[root] = 1;
                    while let Some(&(u, ci)) = st.last() {
                        let ss = succ(u);
                        if ci < ss.len() {
                            st.last_mut().unwrap().1 += 1;
                            let w = ss[ci];
                            if color[w] == 1 {
                                found = Some((w, u));
                                break;
                            }
                            if color[w] == 0 {
                                color[w] = 1;
                                st.push((w, 0));
                            }
                        } else {
                            color[u] = 2;
                            st.pop();
                        }
                    }
                }
                if let Some((h, t)) = found {
                    with_loop += 1;
                    let sig: String = (h..=t.min(h + 40))
                        .map(|j| {
                            format!("{:?}", selected[fi].ops[j])
                                .split(|c: char| c == ' ' || c == '(' || c == '{')
                                .next()
                                .unwrap()
                                .to_string()
                        })
                        .collect::<Vec<_>>()
                        .join(",");
                    let e = sigs.entry(sig).or_insert((0u32, fi, h, t));
                    e.0 += 1;
                }
            }
            println!(
                "LOOPS {}: functions with an inline loop = {}",
                tname(target),
                with_loop
            );
            for (sig, (n, fi, h, t)) in &sigs {
                println!("  x{} fn {} ops {}..{} : {}", n, fi, h, t, sig);
                let _ = &mut samples;
            }
        }
        let mut dump_list: Option<String> = std::env::var("DUMP_FN").ok();
        if let Ok(names) = std::env::var("DUMP_NAME") {
            let mut idx = Vec::new();
            for want in names.split(',') {
                for (i, lf) in low.functions.iter().enumerate() {
                    let f = &lf.ssa;
                    let name = format!(
                        "{}:{}/{}",
                        low.atom_table[f.mod_atom as usize], low.atom_table[f.fun_atom as usize], f.arity
                    );
                    if name == want {
                        idx.push(i.to_string());
                    }
                }
            }
            dump_list = Some(idx.join(","));
        }
        if std::env::var("ALL_REASONS").as_deref() == Ok("1") {
            all_reasons(&low, target, &selected, &mctx);
            continue;
        }
        run_linear(&low, target, &selected, &mctx, sel_cpu, threads, mutate_n, dump_list.as_deref());
    }
}

fn fn_name(low: &beamc_core::lower_rt::LowProgram, i: usize) -> String {
    let f = &low.functions[i].ssa;
    format!(
        "{}:{}/{}",
        low.atom_table[f.mod_atom as usize], low.atom_table[f.fun_atom as usize], f.arity
    )
}

/// `v` is defined by a `ConstAtom` (a remote call with a static module and function).
fn is_const_atom(f: &beamc_core::ssa::SsaFunction, v: beamc_core::ssa::ValId) -> bool {
    f.blocks.iter().any(|b| {
        b.instrs
            .iter()
            .any(|i| matches!(i, beamc_core::ssa::SsaInstr::ConstAtom { dst, .. } if *dst == v))
    })
}

/// `.static` (constant module and function atoms: a remote call to a known MFA) or
/// `.dynamic` (`apply` of runtime values).
fn apply_kind(f: &beamc_core::ssa::SsaFunction, m: beamc_core::ssa::ValId, fu: beamc_core::ssa::ValId) -> &'static str {
    if is_const_atom(f, m) && is_const_atom(f, fu) {
        ".static"
    } else {
        ".dynamic"
    }
}

/// Fine reason class of an instruction outside the F0 table.
fn instr_class(
    low: &beamc_core::lower_rt::LowProgram,
    f: &beamc_core::ssa::SsaFunction,
    ins: &beamc_core::ssa::SsaInstr,
) -> String {
    use beamc_core::ssa::{LitNode, PrimOp, SsaInstr as I};
    let catch = |e: &Option<beamc_core::ssa::BlockId>| if e.is_some() { ".catch" } else { "" };
    match ins {
        I::ConstLiteral { lit, .. } => {
            let k = match low.literals.get(*lit as usize) {
                Some(LitNode::Small(_)) => "Small",
                Some(LitNode::BigInt { .. }) => "BigInt",
                Some(LitNode::Atom(_)) => "Atom",
                Some(LitNode::Nil) => "Nil",
                Some(LitNode::FloatBits(_)) => "Float",
                Some(LitNode::Tuple(_)) => "Tuple",
                Some(LitNode::Cons { .. }) => "Cons",
                Some(LitNode::Binary { .. }) => "Binary",
                Some(LitNode::Map { .. }) => "Map",
                Some(LitNode::ExternalFun { .. }) => "ExternalFun",
                Some(_) => "Other",
                None => "OutOfRange",
            };
            format!("ConstLiteral.{}", k)
        }
        I::Prim { op, .. } => {
            let fam = match op {
                PrimOp::TypeTest(t) => format!("TypeTest.{:?}", t),
                PrimOp::Cmp(c) => format!("Cmp.{:?}", c),
                PrimOp::Bif { bif, .. } => format!("Bif.{:?}", bif),
                PrimOp::FloatFromTerm
                | PrimOp::FloatUnbox
                | PrimOp::FloatBox
                | PrimOp::FloatArith(_)
                | PrimOp::FloatArithUnchecked(_)
                | PrimOp::FloatCmp(_)
                | PrimOp::FloatTrunc { .. } => "Float".into(),
                PrimOp::GetException
                | PrimOp::CatchValue
                | PrimOp::BuildStacktrace
                | PrimOp::RawRaise
                | PrimOp::ReRaise
                | PrimOp::Raise { .. } => "Exception".into(),
                PrimOp::CheckTimeout
                | PrimOp::RecvNext
                | PrimOp::RecvTimeout
                | PrimOp::RecvMarkerReserve
                | PrimOp::RecvMarkerBind
                | PrimOp::RecvMarkerUse
                | PrimOp::RecvMarkerClear => "Recv".into(),
                PrimOp::BsInitWritable | PrimOp::BsCreateBin { .. } => "BsBuild".into(),
                PrimOp::BsStartMatch
                | PrimOp::BsGetPosition
                | PrimOp::BsSetPosition
                | PrimOp::BsGetTail
                | PrimOp::BsTestTail { .. }
                | PrimOp::BsTestUnit { .. }
                | PrimOp::BsEnsureAtLeast { .. }
                | PrimOp::BsEnsureExactly { .. }
                | PrimOp::BsMatchString { .. }
                | PrimOp::BsEqual { .. }
                | PrimOp::BsGet { .. }
                | PrimOp::BsSkip { .. } => "BsMatch".into(),
                PrimOp::IsNativeRecord(_)
                | PrimOp::IsRecordAccessible(_)
                | PrimOp::UpdateRecord { .. }
                | PrimOp::PutRecord { .. }
                | PrimOp::GetRecordElements { .. }
                | PrimOp::GetRecordField { .. } => "NativeRecord".into(),
                _ => format!("{:?}", op)
                    .split(|c: char| c == '(' || c == ' ' || c == '{')
                    .next()
                    .unwrap()
                    .to_string(),
            };
            format!("Prim.{}", fam)
        }
        I::CallApply { mod_val, fun_val, exc, .. } => {
            format!("CallApply{}{}", apply_kind(f, *mod_val, *fun_val), catch(exc))
        }
        I::CallFun { exc, .. } => format!("CallFun{}", catch(exc)),
        I::CallDirect { exc, .. } => format!("CallDirect{}", catch(exc)),
        I::CallBif { exc, .. } => format!("CallBif{}", catch(exc)),
        I::Add { .. } => "Add".into(),
        I::Sub { .. } => "Sub".into(),
        I::Mul { .. } => "Mul".into(),
        I::IntDiv { .. } | I::IntRem { .. } => "IntDiv/Rem".into(),
        I::CmpEq { .. } => "CmpEq".into(),
        I::CmpLt { .. } => "CmpLt".into(),
        I::BoxI64 { .. } => "BoxI64".into(),
        I::UnboxI64 { .. } => "UnboxI64".into(),
        I::ConsHead { .. } | I::ConsTail { .. } => "ConsHead/Tail".into(),
        I::RecvPeek { .. } => "RecvPeek".into(),
        I::RecvWait { .. } => "RecvWait".into(),
        I::RecvRemove => "RecvRemove".into(),
        _ => beamc_core::mach_verify::linear::matcher::instr_name(ins).into(),
    }
}

/// Fine reason class of a terminator outside the F0 table.
fn term_class(low: &beamc_core::lower_rt::LowProgram, f: &beamc_core::ssa::SsaFunction, t: &beamc_core::ssa::SsaTerm) -> String {
    use beamc_core::mach_verify::linear::matcher::{direct_key, inline_bif, term_name};
    use beamc_core::mach_verify::linear::table::f0_builtin;
    use beamc_core::ssa::SsaTerm as T;
    let atoms = &low.atom_table;
    match t {
        T::TailCallApply { mod_val, fun_val, .. } => {
            format!("TailCallApply{}", apply_kind(f, *mod_val, *fun_val))
        }
        T::TailCallFun { .. } => "TailCallFun".into(),
        T::TailCallDirect { callee, args } => {
            let ci = callee.0 as usize;
            if ci >= low.functions.len() {
                return "TailCallDirect.callee-out-of-range".into();
            }
            let cf = &low.functions[ci].ssa;
            let ty = |v: &beamc_core::ssa::ValId| f.val_types[v.0 as usize];
            if cf.conv != beamc_core::ssa::CallConv::Boxed {
                "TailCallDirect.unboxed-callee".into()
            } else if args.len() != cf.param_types.len() {
                "TailCallDirect.arity".into()
            } else if cf.ret_types != f.ret_types {
                format!("TailCallDirect.ret{:?}/{:?}", cf.ret_types, f.ret_types)
            } else if args.iter().zip(cf.param_types.iter()).any(|(v, p)| ty(v) != *p) {
                "TailCallDirect.param-type".into()
            } else if args.iter().any(|v| ty(v) != beamc_core::ssa::ValType::Term && ty(v) != beamc_core::ssa::ValType::I64) {
                "TailCallDirect.arg-type".into()
            } else {
                format!("TailCallDirect.n{}", args.len())
            }
        }
        T::Switch { kind, .. } => format!("Switch.{:?}", kind),
        T::TailCallBif { mod_atom, fun_atom, args } => {
            let (m, fu) = (*mod_atom as usize, *fun_atom as usize);
            if m >= atoms.len() || fu >= atoms.len() || !f0_builtin(&atoms[m], &atoms[fu], args.len()) {
                "TailCallBif.not-F0-builtin".into()
            } else if args.iter().any(|v| f.val_types[v.0 as usize] != beamc_core::ssa::ValType::Term) {
                "TailCallBif.non-Term-arg".into()
            } else if direct_key(atoms, *mod_atom, *fun_atom, args.len()).is_some()
                && inline_bif(atoms, *mod_atom, *fun_atom, args.len())
            {
                "TailCallBif.inline".into()
            } else {
                "TailCallBif.unpackable".into()
            }
        }
        _ => term_name(t).into(),
    }
}

/// `ALL_REASONS=1`: every uncovered reason class of every function (see the module docs).
/// Mirrors the coverage checks of `linear_check` (match-context parameters,
/// `uncovered_reason`, binary match webs) but does not stop at the first one.
fn all_reasons(low: &beamc_core::lower_rt::LowProgram, target: Target, selected: &[PhysMachFunction], mctx: &[u64]) {
    use beamc_core::mach_verify::linear::matcher::{classify_instr, classify_term, const_words, fused_ok, instr_name, term_name};
    use beamc_core::mach_verify::linear::{linear_check_cert, LinearVerdict};
    use beamc_core::ssa::ValType;
    use std::collections::BTreeSet;
    use std::fmt::Write;
    let ri = mach::reg_info(target);
    let mut out = String::new();
    for i in 0..low.functions.len() {
        let f = &low.functions[i].ssa;
        let mut fine: BTreeSet<String> = BTreeSet::new();
        let mut coarse: BTreeSet<String> = BTreeSet::new();
        let mut add = |c: &str, x: String| {
            coarse.insert(c.to_string());
            fine.insert(x);
        };
        if mctx[i] != 0 {
            add("match-context parameters", "MatchCtxParams".into());
        }
        if f.blocks.is_empty() {
            add("no blocks", "NoBlocks".into());
        }
        if f.ret_types.len() != 1 || f.ret_types[0] != ValType::Term {
            add("non-Term or multi-value return type", "RetType".into());
        }
        if !f.blocks.is_empty() && f.blocks[0].params.len() > ri.args.len() {
            add("parameters beyond the argument registers", "ParamsBeyondArgRegs".into());
        }
        let words = const_words(f);
        let mut fused_bools: BTreeSet<u32> = BTreeSet::new();
        for (bi, b) in f.blocks.iter().enumerate() {
            let fused = fused_ok(f, &words, bi);
            if fused {
                fused_bools.extend(beamc_core::mach_verify::cert::fused_compare(b).map(|(c, _, _)| c.0));
            }
            for ins in &b.instrs[..b.instrs.len() - fused as usize] {
                if classify_instr(f, ins).is_none() {
                    add(instr_name(ins), instr_class(low, f, ins));
                }
            }
            if !fused && classify_term(f, &low.atom_table, &low.functions, mctx, &b.term).is_none() {
                add(term_name(&b.term), term_class(low, f, &b.term));
            }
        }
        for (v, t) in f.val_types.iter().enumerate() {
            if *t != ValType::Term && *t != ValType::I64 && !fused_bools.contains(&(v as u32)) {
                add("value type outside Term/I64", format!("ValType.{:?}", t));
            }
        }
        let lv = beamc_core::lower_rt::compute_liveness(f);
        if beamc_core::lower_rt::bs_webs_lv(f, &lv).count != 0 {
            add("binary match webs", "BinaryMatchWebs".into());
        }
        let mut cert = None;
        let verdict = match linear_check_cert(low, i, target, &selected[i], mctx, &mut cert) {
            LinearVerdict::Accepted(_) => "accepted".to_string(),
            LinearVerdict::Uncovered(why) => format!("uncovered:{}", why),
            LinearVerdict::Mismatch { why, .. } => format!("mismatch:{}", why),
        };
        // The certified build's verdict: `check_func_cert` on the walk's certificate.
        let cert_verdict = match &cert {
            None => "-".to_string(),
            Some(c) => match beamc_core::mach_verify::cert::check_func_cert(low, i, target, &selected[i], c) {
                Ok(()) => "cert-ok".to_string(),
                Err(e) => format!("cert:{}@{}", beamc_core::mach_verify::cert::why_text(e.why), e.row),
            },
        };
        let fun = &low.atom_table[f.fun_atom as usize];
        let join = |s: &BTreeSet<String>| {
            if s.is_empty() {
                "-".to_string()
            } else {
                s.iter().cloned().collect::<Vec<_>>().join(";")
            }
        };
        let tables: Vec<String> =
            selected[i].jump_tables.iter().map(|t| format!("{:?}", t.kind).split(' ').next().unwrap_or("").trim_end_matches('{').to_string()).collect();
        let _ = writeln!(
            out,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            fn_name(low, i),
            i,
            (fun == "module_info") as u8,
            join(&fine),
            join(&coarse),
            tname(target),
            verdict,
            if tables.is_empty() { "-".to_string() } else { tables.join(";") },
            selected[i].ops.len(),
            cert_verdict
        );
    }
    print!("{}", out);
}

/// `--linear`: acceptance, cost and mutation detection of the single-pass F0 checker.
fn run_linear(
    low: &beamc_core::lower_rt::LowProgram,
    target: Target,
    selected: &[PhysMachFunction],
    mctx: &[u64],
    sel_cpu: f64,
    threads: usize,
    mutate_n: u64,
    dump: Option<&str>,
) {
    use beamc_core::mach_verify::linear::{form_label, linear_check, render_table, LinearVerdict};
    if std::env::var("PRINT_TABLE").is_ok() && target == Target::LinuxX86_64 {
        print!("{}", render_table());
    }
    let nf = low.functions.len();
    if let Some(dl) = dump.filter(|d| !d.is_empty()) {
        let want_t = std::env::var("DUMP_TGT").unwrap_or_else(|_| "x86_64-linux".into());
        if tname(target) == want_t {
            for d in dl.split(',') {
                let i: usize = d.parse().unwrap();
                println!("### DUMP fn {} {} target {}", i, fn_name(low, i), tname(target));
                println!("{:#?}", low.functions[i].ssa.blocks);
                println!("types {:?}", low.functions[i].ssa.val_types);
                println!(
                    "frame {} csr_mask {:#x} safepoints {:?}",
                    selected[i].frame_size, selected[i].saved_csr_mask, selected[i].safepoints
                );
                for (j, op) in selected[i].ops.iter().enumerate() {
                    println!("  {} {:?}", j, op);
                }
                println!("linear: {:?}", linear_check(low, i, target, &selected[i], mctx));
                let mut cert = None;
                let _ = beamc_core::mach_verify::linear::linear_check_cert(low, i, target, &selected[i], mctx, &mut cert);
                if let Some(c) = &cert {
                    for (r, row) in c.rows.iter().enumerate() {
                        println!("  row {} op_at {} rank {} loc {:?}", r, row.op_at as i64, row.rank, row.loc);
                    }
                    println!(
                        "cert: {:?}",
                        beamc_core::mach_verify::cert::check_func_cert(low, i, target, &selected[i], c)
                    );
                }
            }
        }
    }
    let t0 = Instant::now();
    let results: Vec<(usize, LinearVerdict, f64)> = {
        let chunks: Vec<Vec<usize>> = (0..threads).map(|t| (t..nf).step_by(threads).collect()).collect();
        let mut out = Vec::new();
        std::thread::scope(|s| {
            let hs: Vec<_> = chunks
                .iter()
                .map(|c| {
                    s.spawn(move || {
                        c.iter()
                            .map(|&i| {
                                let t = Instant::now();
                                let v = beamc_core::mach_verify::linear::linear_check_certified(low, i, target, &selected[i], mctx);
                                (i, v, t.elapsed().as_secs_f64())
                            })
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            for h in hs {
                out.extend(h.join().unwrap());
            }
        });
        out
    };
    let wall = t0.elapsed().as_secs_f64();
    let mut cpu = 0.0;
    let mut accepted = Vec::new();
    let mut in_table = 0u32;
    let mut unc: BTreeMap<&str, u32> = BTreeMap::new();
    let mut mis: BTreeMap<&str, (u32, String)> = BTreeMap::new();
    let mut uses = [0u64; 12];
    let mut absent = [0u64; 2];
    let mut ops_acc = 0u64;
    let mut ops_all = 0u64;
    // Modules: (functions, accepted)
    let mut mods: BTreeMap<u32, (u32, u32, u32)> = BTreeMap::new();
    for (i, v, dt) in &results {
        cpu += dt;
        ops_all += selected[*i].ops.len() as u64;
        let m = mods.entry(low.functions[*i].ssa.mod_atom).or_default();
        m.0 += 1;
        match v {
            LinearVerdict::Accepted(st) => {
                accepted.push(*i);
                in_table += 1;
                m.1 += 1;
                m.2 += 1;
                ops_acc += selected[*i].ops.len() as u64;
                for k in 0..12 {
                    uses[k] += st.uses[k] as u64;
                }
                absent[0] += st.absent[0] as u64;
                absent[1] += st.absent[1] as u64;
            }
            LinearVerdict::Uncovered(why) => *unc.entry(why).or_default() += 1,
            LinearVerdict::Mismatch { why, pc, block, instr } => {
                in_table += 1;
                m.2 += 1;
                let e = mis.entry(why).or_insert((0, String::new()));
                e.0 += 1;
                if e.1.is_empty() {
                    e.1 = format!("fn {} {} block {} instr {} op {}", i, fn_name(low, *i), block, instr, pc);
                }
            }
        }
    }
    let f0_mods = mods.values().filter(|m| m.2 == m.0).count();
    let f0_mods_acc = mods.values().filter(|m| m.1 == m.0).count();
    println!(
        "== linear {} functions={} accepted={} ({:.2}%) in_table={} accepted_of_in_table={:.2}% mismatch={} uncovered={} ops_accepted={}/{}",
        tname(target),
        nf,
        accepted.len(),
        100.0 * accepted.len() as f64 / nf as f64,
        in_table,
        100.0 * accepted.len() as f64 / (in_table.max(1)) as f64,
        in_table - accepted.len() as u32,
        nf as u32 - in_table,
        ops_acc,
        ops_all
    );
    println!(
        "   modules={} all-in-table(F0)={} fully-accepted={}",
        mods.len(),
        f0_mods,
        f0_mods_acc
    );
    println!(
        "   cost: select cpu {:.3}s, linear wall {:.3}s cpu {:.4}s ({:.2}% of select cpu)",
        sel_cpu,
        wall,
        cpu,
        100.0 * cpu / sel_cpu
    );
    print!("   template uses:");
    for k in 0..12 {
        print!(" {}={}", form_label(k), uses[k]);
    }
    println!(" | absent groups: stack_probe={} entry_reds={}", absent[0], absent[1]);
    let mut u: Vec<_> = unc.into_iter().collect();
    u.sort_by(|a, b| b.1.cmp(&a.1));
    print!("   uncovered:");
    for (k, n) in u.iter().take(25) {
        print!(" [{}]={}", k, n);
    }
    println!();
    for (k, (n, ex)) in &mis {
        println!("   MISMATCH x{}: {} | e.g. {}", n, k, ex);
    }
    // Accepted functions other than `module_info/0,1`, by shape (terminators of the SSA).
    {
        use beamc_core::ssa::{SsaInstr, SsaTerm};
        let mut classes: BTreeMap<String, (u32, Vec<String>)> = BTreeMap::new();
        let mut others = 0u32;
        for &i in &accepted {
            let f = &low.functions[i].ssa;
            if low.atom_table[f.fun_atom as usize] == "module_info" {
                continue;
            }
            others += 1;
            let mut consts = std::collections::BTreeSet::new();
            for b in &f.blocks {
                for ins in &b.instrs {
                    if let SsaInstr::ConstSmall { dst, .. } | SsaInstr::ConstAtom { dst, .. } | SsaInstr::ConstNil { dst } = ins {
                        consts.insert(dst.0);
                    }
                }
            }
            let mut kinds = std::collections::BTreeSet::new();
            for b in &f.blocks {
                kinds.insert(match &b.term {
                    SsaTerm::Return(vs) => if consts.contains(&vs[0].0) { "return-const".to_string() } else { "return-param".to_string() },
                    SsaTerm::Raise { .. } => "raise".to_string(),
                    SsaTerm::TailCallBif { mod_atom, fun_atom, args } => format!(
                        "tail {}:{}/{}",
                        low.atom_table[*mod_atom as usize], low.atom_table[*fun_atom as usize], args.len()
                    ),
                    SsaTerm::Jump { .. } => continue,
                    other => format!("{:?}", other).chars().take(20).collect(),
                });
            }
            let k = kinds.into_iter().collect::<Vec<_>>().join(" + ");
            let e = classes.entry(k).or_insert((0, Vec::new()));
            e.0 += 1;
            if e.1.len() < 3 {
                e.1.push(fn_name(low, i));
            }
        }
        println!("   accepted non-module_info functions: {}", others);
        for (k, (n, ex)) in &classes {
            println!("     class [{}] x{} e.g. {}", k, n, ex.join(", "));
        }
    }
    if std::env::var("SHOW_ACCEPTED_FNS").is_ok() {
        for i in &accepted {
            println!("   ACCEPTED-FN {} {}", i, fn_name(low, *i));
        }
    }
    if mutate_n > 0 && !accepted.is_empty() {
        let mut tried = 0u64;
        let mut caught = 0u64;
        let mut kinds: BTreeMap<&str, (u64, u64)> = BTreeMap::new();
        let mut seed = 1u64;
        while tried < mutate_n && seed < mutate_n * 20 {
            let fi = accepted[(seed as usize * 7919) % accepted.len()];
            seed += 1;
            if let Some((g, what, at)) = mutate_linear(&selected[fi], seed, target) {
                tried += 1;
                let e = kinds.entry(what).or_insert((0, 0));
                e.0 += 1;
                let v = beamc_core::mach_verify::linear::linear_check_certified(low, fi, target, &g, mctx);
                if v.accepted() {
                    if std::env::var("SHOW_ACCEPTED").is_ok() {
                        let w: usize = std::env::var("MUT_CTX").ok().and_then(|x| x.parse().ok()).unwrap_or(4);
                        let lo = at.saturating_sub(w);
                        let hi = (at + w).min(selected[fi].ops.len());
                        println!(
                            "     ACCEPTED {} fn={} {} op={} orig={:?} mut={:?}",
                            what,
                            fi,
                            fn_name(low, fi),
                            at,
                            selected[fi].ops.get(at),
                            g.ops.get(at)
                        );
                        for j in lo..hi {
                            println!("        {} {:?}", j, selected[fi].ops[j]);
                        }
                    }
                } else {
                    caught += 1;
                    e.1 += 1;
                }
            }
        }
        println!("   mutations: {} tried, {} rejected, {} accepted", tried, caught, tried - caught);
        for (k, (t, c)) in &kinds {
            println!("     {}: {}/{} rejected", k, c, t);
        }
    }
}
