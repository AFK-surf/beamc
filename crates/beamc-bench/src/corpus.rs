//! Real-corpus compilation audit: runs `.beam` files through the full merged `beamc` pipeline
//! (V1 decode → V2 lift → `beamc-oracle` → V3 optimize → V4 `lower_rt` → V5/V6
//! `select_and_validate` → V7 encode → ELF64 / Mach-O object) for all three targets and records
//! per-stage pass/fail, timings, register-allocation provenance and BIF / `PrimOp` usage.
//!
//! This file is shared verbatim with `crates/beamc-driver/tests/corpus_tests.rs` (included with
//! `#[path]`), so it depends only on `beamc-core`, `beamc-oracle`, `beamc-driver` and `std`.

#![allow(dead_code)]

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::panic::{self, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::mach::RegAllocSource;
use beamc_core::ssa::{PrimOp, SsaInstr, SsaProgram, SsaTerm};
use beamc_core::Target;

/// The three supported targets, in report order.
pub const TARGETS: [Target; 3] = [
    Target::LinuxX86_64,
    Target::LinuxAArch64,
    Target::MacOSAArch64,
];

pub fn target_label(t: Target) -> &'static str {
    match t {
        Target::LinuxX86_64 => "linux-x86_64",
        Target::LinuxAArch64 => "linux-aarch64",
        Target::MacOSAArch64 => "macos-aarch64",
    }
}

/// Pipeline stages in execution order. A unit that fails at stage `s` passed every earlier one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Stage {
    /// V1 `beam::decode_module`.
    Decode,
    /// V2 `ssa::lift_program` (includes `verify_function`).
    Lift,
    /// `beamc_oracle::analyze_program_for` (untrusted planner + IRC register allocator).
    Oracle,
    /// V3 `opt::optimize_program_with_stats` with the oracle witness.
    Optimize,
    /// V4 `lower_rt::lower_program`.
    Lower,
    /// V5/V6 `mach::select_and_validate` (instruction selection + regalloc validation).
    Select,
    /// V7 `encode::encode_program`.
    Encode,
    /// `beamc_driver::write_object` + structural re-parse (ELF64 / Mach-O).
    Object,
}

pub const STAGES: [Stage; 8] = [
    Stage::Decode,
    Stage::Lift,
    Stage::Oracle,
    Stage::Optimize,
    Stage::Lower,
    Stage::Select,
    Stage::Encode,
    Stage::Object,
];

impl Stage {
    pub fn label(self) -> &'static str {
        match self {
            Stage::Decode => "V1 decode",
            Stage::Lift => "V2 lift",
            Stage::Oracle => "oracle",
            Stage::Optimize => "V3 optimize",
            Stage::Lower => "V4 lower_rt",
            Stage::Select => "V5/V6 select+regalloc",
            Stage::Encode => "V7 encode",
            Stage::Object => "ELF/Mach-O object",
        }
    }
    pub fn key(self) -> &'static str {
        match self {
            Stage::Decode => "decode",
            Stage::Lift => "lift",
            Stage::Oracle => "oracle",
            Stage::Optimize => "optimize",
            Stage::Lower => "lower_rt",
            Stage::Select => "select",
            Stage::Encode => "encode",
            Stage::Object => "object",
        }
    }
}

/// Why a unit stopped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Failure {
    pub stage: Stage,
    pub target: Option<Target>,
    /// `CompileError::stage` (or `panic` / `io`).
    pub kind: String,
    pub message: String,
}

/// Register allocation provenance counts (per function) for one target.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RegallocCounts {
    pub witness: u32,
    pub baseline: u32,
    pub rejected: u32,
}

/// Result of compiling one unit (one module, or a closed-world group of modules).
#[derive(Debug, Clone, Default)]
pub struct UnitReport {
    pub name: String,
    pub files: Vec<PathBuf>,
    pub bytes_in: u64,
    pub failure: Option<Failure>,
    /// Nanoseconds spent per stage (summed over targets for per-target stages).
    pub stage_ns: BTreeMap<Stage, u128>,
    pub total_ns: u128,
    pub functions: u32,
    pub opt_fell_back: bool,
    pub regalloc: BTreeMap<&'static str, RegallocCounts>,
    pub text_bytes: BTreeMap<&'static str, u64>,
    pub object_bytes: BTreeMap<&'static str, u64>,
    /// `module:function/arity` of every `CallBif` / `TailCallBif` in the lifted program.
    pub bifs: BTreeSet<String>,
    /// `module:function/arity` of every `CallApply` / `TailCallApply` with constant atoms
    /// (calls leaving the closed world).
    pub external_calls: BTreeSet<String>,
    /// Lifted `PrimOp` variants with occurrence counts.
    pub prims: BTreeMap<String, u32>,
    /// `PrimOp` variants that selection routes through the runtime `beamrt_prim` dispatcher.
    pub runtime_prims: BTreeMap<String, u32>,
    /// Symbols referenced by the object but not defined in it (runtime helpers).
    pub undefined_symbols: BTreeSet<String>,
    /// Lifted instructions whose `ctx.x_regs` operand list exceeds `CTX_X_REG_COUNT`
    /// (kind → count); these cannot be selected under the frozen 16-slot `ProcessCtx` ABI.
    pub oversized: BTreeMap<String, u32>,
    /// Why `mach::validate_regalloc` rejected oracle witnesses (linux-x86_64), message → count.
    pub regalloc_rejects: BTreeMap<String, u32>,
}

impl UnitReport {
    pub fn passed(&self) -> bool {
        self.failure.is_none()
    }
    /// Whether the unit got past `stage`.
    pub fn passed_stage(&self, stage: Stage) -> bool {
        match &self.failure {
            None => true,
            Some(f) => f.stage > stage,
        }
    }
}

thread_local! {
    static LAST_PANIC: RefCell<Option<String>> = const { RefCell::new(None) };
}

static HOOK_LOCK: Mutex<usize> = Mutex::new(0);

/// Installs a panic hook that records `message at file:line` for `compile_unit` (and stays
/// quiet), keeping the previous hook for other threads' panics outside `compile_unit`.
fn install_quiet_hook() {
    let mut n = HOOK_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    if *n == 0 {
        let prev = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            let msg = if let Some(s) = info.payload().downcast_ref::<&str>() {
                (*s).to_owned()
            } else if let Some(s) = info.payload().downcast_ref::<String>() {
                s.clone()
            } else {
                "non-string panic payload".to_owned()
            };
            let loc = info
                .location()
                .map(|l| format!("{}:{}", l.file(), l.line()))
                .unwrap_or_default();
            let captured = LAST_PANIC.with(|c| {
                let mut c = c.borrow_mut();
                if c.is_some() {
                    *c = Some(format!("{msg} at {loc}"));
                    true
                } else {
                    false
                }
            });
            if !captured {
                prev(info);
            }
        }));
    }
    *n += 1;
}

/// Runs `f`, turning a panic into `Err(message at file:line)`.
fn guarded<R>(f: impl FnOnce() -> R) -> Result<R, String> {
    LAST_PANIC.with(|c| *c.borrow_mut() = Some(String::new()));
    let r = panic::catch_unwind(AssertUnwindSafe(f));
    let msg = LAST_PANIC
        .with(|c| c.borrow_mut().take())
        .unwrap_or_default();
    r.map_err(|_| msg)
}

fn mfa(prog: &SsaProgram, m: u32, f: u32, a: usize) -> String {
    let name = |i: u32| {
        prog.atom_table
            .get(i as usize)
            .cloned()
            .unwrap_or_else(|| format!("#{i}"))
    };
    format!("{}:{}/{}", name(m), name(f), a)
}

/// Variant name of a `PrimOp` (`TypeTest(Integer)` → `TypeTest`, `BsGet { .. }` → `BsGet`).
pub fn prim_name(op: &PrimOp) -> String {
    let s = format!("{op:?}");
    s.split(['(', ' ', '{']).next().unwrap_or("").to_owned()
}

/// BIF calls, external `apply` targets and `PrimOp` usage of a lifted program.
pub fn collect_calls(prog: &SsaProgram, r: &mut UnitReport) {
    for f in &prog.functions {
        // Constant atoms defined in this function (for `CallApply` module/function operands).
        let mut atoms: BTreeMap<u32, u32> = BTreeMap::new();
        for b in &f.blocks {
            for i in &b.instrs {
                if let SsaInstr::ConstAtom { dst, atom_id } = i {
                    atoms.insert(dst.0, *atom_id);
                }
            }
        }
        let apply = |r: &mut UnitReport, m: u32, fv: u32, a: usize| {
            if let (Some(&ma), Some(&fa)) = (atoms.get(&m), atoms.get(&fv)) {
                r.external_calls.insert(mfa(prog, ma, fa, a));
            }
        };
        let xmax = beamc_core::abi::CTX_X_REG_COUNT;
        let big = |r: &mut UnitReport, kind: &str, n: usize| {
            if n > xmax {
                *r.oversized.entry(kind.to_owned()).or_default() += 1;
            }
        };
        for b in &f.blocks {
            for i in &b.instrs {
                match i {
                    SsaInstr::CallBif { args, .. } => big(r, "CallBif", args.len()),
                    SsaInstr::CallApply { args, .. } => big(r, "CallApply", args.len()),
                    SsaInstr::CallFun { args, .. } => big(r, "CallFun", args.len()),
                    SsaInstr::MakeFun { callee, free, .. } => {
                        big(r, "MakeFun(free)", free.len());
                        let total = prog
                            .functions
                            .get(callee.0 as usize)
                            .map_or(0, |c| c.param_types.len());
                        big(r, "MakeFun(callee arity)", total);
                    }
                    SsaInstr::Prim { op, args, .. } => {
                        big(r, &format!("Prim::{}", prim_name(op)), args.len())
                    }
                    _ => {}
                }
            }
            match &b.term {
                SsaTerm::TailCallBif { args, .. } => big(r, "TailCallBif", args.len()),
                SsaTerm::TailCallApply { args, .. } => big(r, "TailCallApply", args.len()),
                SsaTerm::TailCallFun { args, .. } => big(r, "TailCallFun", args.len()),
                _ => {}
            }
        }
        for b in &f.blocks {
            for i in &b.instrs {
                match i {
                    SsaInstr::CallBif {
                        mod_atom,
                        fun_atom,
                        args,
                        ..
                    } => {
                        r.bifs.insert(mfa(prog, *mod_atom, *fun_atom, args.len()));
                    }
                    SsaInstr::CallApply {
                        mod_val,
                        fun_val,
                        args,
                        ..
                    } => apply(r, mod_val.0, fun_val.0, args.len()),
                    SsaInstr::Prim { op, .. } => {
                        *r.prims.entry(prim_name(op)).or_default() += 1;
                    }
                    _ => {}
                }
            }
            match &b.term {
                SsaTerm::TailCallBif {
                    mod_atom,
                    fun_atom,
                    args,
                } => {
                    r.bifs.insert(mfa(prog, *mod_atom, *fun_atom, args.len()));
                }
                SsaTerm::TailCallApply {
                    mod_val,
                    fun_val,
                    args,
                } => apply(r, mod_val.0, fun_val.0, args.len()),
                _ => {}
            }
        }
    }
}

/// Structural check of an emitted object: ELF64 magic / class / machine, or a full Mach-O parse.
pub fn check_object(target: Target, obj: &[u8]) -> Result<(), String> {
    match target {
        Target::LinuxX86_64 | Target::LinuxAArch64 => {
            if obj.len() < 64 || &obj[..4] != b"\x7fELF" || obj[4] != 2 || obj[5] != 1 {
                return Err("not a little-endian ELF64 object".into());
            }
            let machine = u16::from_le_bytes([obj[18], obj[19]]);
            let want = if target == Target::LinuxX86_64 {
                62
            } else {
                183
            };
            if machine != want {
                return Err(format!("ELF e_machine {machine}, expected {want}"));
            }
            if u16::from_le_bytes([obj[16], obj[17]]) != 1 {
                return Err("ELF e_type is not ET_REL".into());
            }
            beamc_driver::obj_elf::read_section(obj, ".text")
                .ok_or_else(|| "ELF object has no .text".to_owned())?;
            Ok(())
        }
        Target::MacOSAArch64 => beamc_driver::obj_macho::parse_macho(obj).map(|_| ()),
    }
}

fn fail(r: &mut UnitReport, stage: Stage, target: Option<Target>, kind: &str, msg: String) {
    r.failure = Some(Failure {
        stage,
        target,
        kind: kind.to_owned(),
        message: msg,
    });
}

fn timed<R>(r: &mut UnitReport, stage: Stage, f: impl FnOnce() -> R) -> Result<R, String> {
    let t0 = Instant::now();
    let out = guarded(f);
    *r.stage_ns.entry(stage).or_default() += t0.elapsed().as_nanos();
    out
}

/// Compiles one closed-world unit (all `raws` together) for every target.
pub fn compile_unit(name: &str, files: &[PathBuf], raws: &[Vec<u8>]) -> UnitReport {
    let t_start = Instant::now();
    let mut r = UnitReport {
        name: name.to_owned(),
        files: files.to_vec(),
        bytes_in: raws.iter().map(|b| b.len() as u64).sum(),
        ..Default::default()
    };
    compile_unit_into(&mut r, raws);
    r.total_ns = t_start.elapsed().as_nanos();
    r
}

macro_rules! stage {
    ($r:expr, $stage:expr, $target:expr, $e:expr) => {
        match timed($r, $stage, || $e) {
            Err(p) => {
                fail($r, $stage, $target, "panic", p);
                return;
            }
            Ok(Err(e)) => {
                let e: beamc_core::CompileError = e;
                fail($r, $stage, $target, e.stage, e.message);
                return;
            }
            Ok(Ok(v)) => v,
        }
    };
}

fn compile_unit_into(r: &mut UnitReport, raws: &[Vec<u8>]) {
    let mut modules = Vec::with_capacity(raws.len());
    for raw in raws {
        modules.push(stage!(r, Stage::Decode, None, decode_module(raw)));
    }
    let beam = BeamProgram { modules };
    let ssa = stage!(r, Stage::Lift, None, beamc_core::ssa::lift_program(&beam));
    r.functions = ssa.functions.len() as u32;
    collect_calls(&ssa, r);
    let witness = stage!(
        r,
        Stage::Oracle,
        None,
        Ok::<_, beamc_core::CompileError>(beamc_oracle::analyze_program_for(
            &beam,
            &ssa,
            Target::LinuxX86_64
        ))
    );
    let (opt, stats) = stage!(
        r,
        Stage::Optimize,
        None,
        beamc_core::opt::optimize_program_with_stats(&ssa, &witness)
    );
    r.opt_fell_back = stats.fell_back;
    for target in TARGETS {
        let tl = target_label(target);
        // `analyze_program_for` is deterministic and its optimizer run is target-independent,
        // so the other targets' witnesses are the IRC allocation of the same optimized program.
        let regalloc = if target == Target::LinuxX86_64 {
            witness.regalloc.clone()
        } else {
            stage!(
                r,
                Stage::Oracle,
                Some(target),
                Ok::<_, beamc_core::CompileError>(
                    opt.functions
                        .iter()
                        .map(|f| beamc_oracle::regalloc::allocate_function(f, target).0)
                        .collect::<Vec<_>>()
                )
            )
        };
        let low = stage!(
            r,
            Stage::Lower,
            Some(target),
            beamc_core::lower_rt::lower_program(&opt, target)
        );
        let mach = stage!(
            r,
            Stage::Select,
            Some(target),
            beamc_core::mach::select_and_validate(&low, target, &regalloc)
        );
        let mut rc = RegallocCounts::default();
        for f in &mach.functions {
            match f.regalloc_source {
                RegAllocSource::Witness => rc.witness += 1,
                RegAllocSource::Baseline => rc.baseline += 1,
                RegAllocSource::BaselineAfterRejectedWitness => rc.rejected += 1,
            }
            if target == Target::LinuxX86_64 {
                for p in &f.prims {
                    *r.runtime_prims.entry(prim_name(p)).or_default() += 1;
                }
                if f.regalloc_source == RegAllocSource::BaselineAfterRejectedWitness {
                    let why = reject_reason(&low, f.id, &regalloc, target);
                    *r.regalloc_rejects.entry(why).or_default() += 1;
                }
            }
        }
        r.regalloc.insert(tl, rc);
        let compiled = stage!(
            r,
            Stage::Encode,
            Some(target),
            beamc_core::encode::encode_program(&mach, target)
        );
        r.text_bytes.insert(tl, compiled.text.len() as u64);
        if target == Target::LinuxX86_64 {
            let defined: BTreeSet<&str> =
                compiled.symbols.iter().map(|s| s.name.as_str()).collect();
            for rel in compiled.relocs.iter().chain(&compiled.relro_relocs) {
                if !defined.contains(rel.symbol.as_str()) {
                    r.undefined_symbols.insert(rel.symbol.clone());
                }
            }
        }
        let obj = stage!(
            r,
            Stage::Object,
            Some(target),
            beamc_driver::write_object(&compiled)
                .and_then(|o| check_object(target, &o).map(|_| o))
                .map_err(|e| beamc_core::CompileError::new("object", e))
        );
        r.object_bytes.insert(tl, obj.len() as u64);
    }
}

/// Re-runs the regalloc validator on a rejected oracle witness to recover its error message.
fn reject_reason(
    low: &beamc_core::lower_rt::LowProgram,
    id: beamc_core::ssa::FuncId,
    regalloc: &[beamc_core::witness::FuncRegAllocWitness],
    target: Target,
) -> String {
    let Some(lf) = low.functions.iter().find(|lf| lf.ssa.id == id) else {
        return "function not found".into();
    };
    let Some(w) = regalloc.iter().find(|w| w.func == id) else {
        return "no witness".into();
    };
    let lv = beamc_core::lower_rt::compute_liveness(&lf.ssa);
    match beamc_core::mach::validate_regalloc(&lf.ssa, &lv, target, w) {
        Ok(_) => "accepted on re-validation".into(),
        Err(e) => e.message,
    }
}

/// All `.beam` files under `dir` (recursive, sorted).
pub fn find_beams(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "beam") {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

/// A unit to compile: a display name plus its `.beam` files.
#[derive(Debug, Clone)]
pub struct Unit {
    pub name: String,
    pub files: Vec<PathBuf>,
}

impl Unit {
    pub fn single(p: &Path) -> Unit {
        Unit {
            name: p
                .file_stem()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default(),
            files: vec![p.to_path_buf()],
        }
    }
}

/// Compiles `units` on `threads` worker threads; results are in input order.
pub fn run_units(units: &[Unit], threads: usize, progress: bool) -> Vec<UnitReport> {
    install_quiet_hook();
    let next = AtomicUsize::new(0);
    let done = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<UnitReport>>> = units.iter().map(|_| Mutex::new(None)).collect();
    std::thread::scope(|s| {
        for _ in 0..threads.max(1) {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= units.len() {
                    break;
                }
                let u = &units[i];
                let raws: Result<Vec<Vec<u8>>, String> = u
                    .files
                    .iter()
                    .map(|p| std::fs::read(p).map_err(|e| format!("{}: {e}", p.display())))
                    .collect();
                let rep = match raws {
                    Ok(raws) => compile_unit(&u.name, &u.files, &raws),
                    Err(e) => UnitReport {
                        name: u.name.clone(),
                        files: u.files.clone(),
                        failure: Some(Failure {
                            stage: Stage::Decode,
                            target: None,
                            kind: "io".into(),
                            message: e,
                        }),
                        ..Default::default()
                    },
                };
                *slots[i].lock().unwrap() = Some(rep);
                let n = done.fetch_add(1, Ordering::Relaxed) + 1;
                if progress && (n.is_multiple_of(100) || n == units.len()) {
                    eprintln!("corpus: {n}/{} units", units.len());
                }
            });
        }
    });
    slots
        .into_iter()
        .map(|m| m.into_inner().unwrap().expect("unit result"))
        .collect()
}

// ---------------------------------------------------------------------------------------------
// Aggregation and rendering.
// ---------------------------------------------------------------------------------------------

/// Replaces digit runs by `N` so failures that differ only in ids/counts group together.
pub fn normalize_message(m: &str) -> String {
    let mut out = String::with_capacity(m.len());
    let mut in_digits = false;
    for c in m.chars() {
        if c.is_ascii_digit() {
            if !in_digits {
                out.push('N');
            }
            in_digits = true;
        } else {
            in_digits = false;
            out.push(c);
        }
    }
    out
}

/// One group of failures sharing stage, error kind and normalized message.
#[derive(Debug, Clone)]
pub struct FailureGroup {
    pub stage: Stage,
    pub kind: String,
    pub message: String,
    pub targets: BTreeSet<&'static str>,
    pub units: Vec<String>,
}

pub fn group_failures(reports: &[UnitReport]) -> Vec<FailureGroup> {
    let mut groups: BTreeMap<(Stage, String, String), FailureGroup> = BTreeMap::new();
    for r in reports {
        if let Some(f) = &r.failure {
            let msg = normalize_message(&f.message);
            let g = groups
                .entry((f.stage, f.kind.clone(), msg.clone()))
                .or_insert_with(|| FailureGroup {
                    stage: f.stage,
                    kind: f.kind.clone(),
                    message: msg,
                    targets: BTreeSet::new(),
                    units: Vec::new(),
                });
            if let Some(t) = f.target {
                g.targets.insert(target_label(t));
            }
            g.units.push(r.name.clone());
        }
    }
    let mut v: Vec<FailureGroup> = groups.into_values().collect();
    v.sort_by(|a, b| {
        b.units
            .len()
            .cmp(&a.units.len())
            .then(a.stage.cmp(&b.stage))
    });
    v
}

/// Whole-corpus totals.
#[derive(Debug, Clone, Default)]
pub struct Summary {
    pub units: usize,
    pub passed_stage: BTreeMap<Stage, usize>,
    pub stage_ns: BTreeMap<Stage, u128>,
    pub total_ns: u128,
    pub wall_ns: u128,
    pub threads: usize,
    pub bytes_in: u64,
    pub functions: u64,
    pub opt_fell_back: usize,
    pub regalloc: BTreeMap<&'static str, RegallocCounts>,
    pub text_bytes: BTreeMap<&'static str, u64>,
    pub object_bytes: BTreeMap<&'static str, u64>,
    /// Oversized operand-list kind → (instructions, units).
    pub oversized: BTreeMap<String, (u32, usize)>,
    /// Regalloc witness rejection message → (functions, units).
    pub regalloc_rejects: BTreeMap<String, (u32, usize)>,
}

pub fn summarize(reports: &[UnitReport], wall_ns: u128, threads: usize) -> Summary {
    let mut s = Summary {
        units: reports.len(),
        wall_ns,
        threads,
        ..Default::default()
    };
    for st in STAGES {
        s.passed_stage
            .insert(st, reports.iter().filter(|r| r.passed_stage(st)).count());
    }
    for r in reports {
        for (k, v) in &r.stage_ns {
            *s.stage_ns.entry(*k).or_default() += v;
        }
        s.total_ns += r.total_ns;
        s.bytes_in += r.bytes_in;
        s.functions += r.functions as u64;
        s.opt_fell_back += r.opt_fell_back as usize;
        for (t, c) in &r.regalloc {
            let e = s.regalloc.entry(t).or_default();
            e.witness += c.witness;
            e.baseline += c.baseline;
            e.rejected += c.rejected;
        }
        for (t, b) in &r.text_bytes {
            *s.text_bytes.entry(t).or_default() += b;
        }
        for (t, b) in &r.object_bytes {
            *s.object_bytes.entry(t).or_default() += b;
        }
        for (k, n) in &r.oversized {
            let e = s.oversized.entry(k.clone()).or_default();
            e.0 += n;
            e.1 += 1;
        }
        for (k, n) in &r.regalloc_rejects {
            let e = s.regalloc_rejects.entry(normalize_message(k)).or_default();
            e.0 += n;
            e.1 += 1;
        }
    }
    s
}

pub fn pct(n: usize, d: usize) -> String {
    if d == 0 {
        "n/a".into()
    } else {
        format!("{:.1}%", n as f64 * 100.0 / d as f64)
    }
}

fn json_str(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn json_set<'a>(it: impl IntoIterator<Item = &'a String>) -> String {
    let v: Vec<String> = it.into_iter().map(|s| json_str(s)).collect();
    format!("[{}]", v.join(","))
}

/// Machine-readable report: one object per unit plus the summary.
pub fn render_json(corpus: &str, reports: &[UnitReport], s: &Summary) -> String {
    let mut units = Vec::new();
    for r in reports {
        let fail = match &r.failure {
            None => "null".to_owned(),
            Some(f) => format!(
                "{{\"stage\":{},\"target\":{},\"kind\":{},\"message\":{}}}",
                json_str(f.stage.key()),
                f.target
                    .map(|t| json_str(target_label(t)))
                    .unwrap_or_else(|| "null".into()),
                json_str(&f.kind),
                json_str(&f.message)
            ),
        };
        let ra: Vec<String> = r
            .regalloc
            .iter()
            .map(|(t, c)| {
                format!(
                    "{}:{{\"witness\":{},\"baseline\":{},\"rejected\":{}}}",
                    json_str(t),
                    c.witness,
                    c.baseline,
                    c.rejected
                )
            })
            .collect();
        let stage_ns: Vec<String> = r
            .stage_ns
            .iter()
            .map(|(k, v)| format!("{}:{v}", json_str(k.key())))
            .collect();
        let text: Vec<String> = r
            .text_bytes
            .iter()
            .map(|(k, v)| format!("{}:{v}", json_str(k)))
            .collect();
        units.push(format!(
            "{{\"name\":{},\"files\":{},\"bytes_in\":{},\"functions\":{},\"total_ns\":{},\"stage_ns\":{{{}}},\"failure\":{},\"opt_fell_back\":{},\"regalloc\":{{{}}},\"text_bytes\":{{{}}},\"bifs\":{},\"external_calls\":{}}}",
            json_str(&r.name),
            json_set(&r.files.iter().map(|p| p.display().to_string()).collect::<Vec<_>>()),
            r.bytes_in,
            r.functions,
            r.total_ns,
            stage_ns.join(","),
            fail,
            r.opt_fell_back,
            ra.join(","),
            text.join(","),
            json_set(&r.bifs),
            r.external_calls.len()
        ));
    }
    let passed: Vec<String> = s
        .passed_stage
        .iter()
        .map(|(k, v)| format!("{}:{v}", json_str(k.key())))
        .collect();
    format!(
        "{{\"corpus\":{},\"units\":{},\"threads\":{},\"wall_ns\":{},\"cpu_ns\":{},\"passed_stage\":{{{}}},\"reports\":[\n{}\n]}}\n",
        json_str(corpus),
        s.units,
        s.threads,
        s.wall_ns,
        s.total_ns,
        passed.join(","),
        units.join(",\n")
    )
}

fn ms(ns: u128) -> String {
    format!("{:.1} ms", ns as f64 / 1e6)
}

/// Human-readable report of one corpus run (stage funnel, timing, regalloc, failure groups).
pub fn render_markdown(corpus: &str, reports: &[UnitReport], s: &Summary) -> String {
    let mut md = String::new();
    let _ = writeln!(md, "## Corpus `{corpus}`: {} units\n", s.units);
    let _ = writeln!(md, "| stage | passed | % of units |");
    let _ = writeln!(md, "|---|---|---|");
    for st in STAGES {
        let n = s.passed_stage[&st];
        let _ = writeln!(md, "| {} | {n} | {} |", st.label(), pct(n, s.units));
    }
    let full = s.passed_stage[&Stage::Object];
    let _ = writeln!(
        md,
        "\nFull pipeline (all 3 targets, objects re-parsed): **{full}/{} ({})**.\n",
        s.units,
        pct(full, s.units)
    );
    let _ = writeln!(
        md,
        "Input {:.1} MB, {} lifted functions; V3 optimizer fell back to its input on {} units.\n",
        s.bytes_in as f64 / 1e6,
        s.functions,
        s.opt_fell_back
    );
    let _ = writeln!(md, "| time | value |");
    let _ = writeln!(md, "|---|---|");
    let _ = writeln!(
        md,
        "| wall clock ({} threads) | {} |",
        s.threads,
        ms(s.wall_ns)
    );
    let _ = writeln!(md, "| CPU (sum over units) | {} |", ms(s.total_ns));
    if s.units > 0 {
        let _ = writeln!(
            md,
            "| CPU per unit (mean) | {} |",
            ms(s.total_ns / s.units as u128)
        );
    }
    for st in STAGES {
        let ns = s.stage_ns.get(&st).copied().unwrap_or(0);
        let _ = writeln!(
            md,
            "| {} | {} ({}) |",
            st.label(),
            ms(ns),
            if s.total_ns > 0 {
                format!("{:.1}%", ns as f64 * 100.0 / s.total_ns as f64)
            } else {
                "n/a".into()
            }
        );
    }
    let _ = writeln!(
        md,
        "\n| target | IRC witness accepted | baseline (no witness) | baseline after rejected witness | .text | object |"
    );
    let _ = writeln!(md, "|---|---|---|---|---|---|");
    for t in TARGETS {
        let tl = target_label(t);
        let c = s.regalloc.get(tl).copied().unwrap_or_default();
        let tot = (c.witness + c.baseline + c.rejected) as usize;
        let _ = writeln!(
            md,
            "| {tl} | {} ({}) | {} ({}) | {} ({}) | {:.2} MB | {:.2} MB |",
            c.witness,
            pct(c.witness as usize, tot),
            c.baseline,
            pct(c.baseline as usize, tot),
            c.rejected,
            pct(c.rejected as usize, tot),
            s.text_bytes.get(tl).copied().unwrap_or(0) as f64 / 1e6,
            s.object_bytes.get(tl).copied().unwrap_or(0) as f64 / 1e6
        );
    }
    if !s.regalloc_rejects.is_empty() {
        let _ = writeln!(
            md,
            "\nRejected IRC witnesses by `mach::validate_regalloc` reason (linux-x86_64):\n"
        );
        let _ = writeln!(md, "| reason | functions | units |");
        let _ = writeln!(md, "|---|---|---|");
        for (k, (n, u)) in &s.regalloc_rejects {
            let _ = writeln!(md, "| `{k}` | {n} | {u} |");
        }
    }
    if !s.oversized.is_empty() {
        let _ = writeln!(
            md,
            "\nLifted instructions with more than `CTX_X_REG_COUNT` = {} `x_regs` operands:\n",
            beamc_core::abi::CTX_X_REG_COUNT
        );
        let _ = writeln!(md, "| instruction | count | units |");
        let _ = writeln!(md, "|---|---|---|");
        for (k, (n, u)) in &s.oversized {
            let _ = writeln!(md, "| `{k}` | {n} | {u} |");
        }
    }
    let groups = group_failures(reports);
    if !groups.is_empty() {
        let _ = writeln!(md, "\n### Failures ({} groups)\n", groups.len());
        let _ = writeln!(
            md,
            "| # | stage | kind | message | targets | units | examples |"
        );
        let _ = writeln!(md, "|---|---|---|---|---|---|---|");
        for (i, g) in groups.iter().enumerate() {
            let ex: Vec<&str> = g.units.iter().take(4).map(String::as_str).collect();
            let _ = writeln!(
                md,
                "| {} | {} | `{}` | `{}` | {} | {} | {} |",
                i + 1,
                g.stage.label(),
                g.kind,
                g.message.replace('|', "\\|").replace('\n', " "),
                if g.targets.is_empty() {
                    "all".to_owned()
                } else {
                    g.targets.iter().copied().collect::<Vec<_>>().join(", ")
                },
                g.units.len(),
                ex.join(", ")
            );
        }
    }
    md
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_and_groups_failures() {
        assert_eq!(normalize_message("label 12 of fn 3"), "label N of fn N");
        let mk = |n: &str, st: Stage, m: &str| UnitReport {
            name: n.into(),
            failure: Some(Failure {
                stage: st,
                target: Some(Target::LinuxAArch64),
                kind: "mach".into(),
                message: m.into(),
            }),
            ..Default::default()
        };
        let reps = vec![
            mk("a", Stage::Select, "bad 1"),
            mk("b", Stage::Select, "bad 22"),
            mk("c", Stage::Lift, "x"),
            UnitReport {
                name: "ok".into(),
                ..Default::default()
            },
        ];
        let g = group_failures(&reps);
        assert_eq!(g.len(), 2);
        assert_eq!(g[0].units, vec!["a", "b"]);
        assert_eq!(g[0].message, "bad N");
        let s = summarize(&reps, 1, 1);
        assert_eq!(s.passed_stage[&Stage::Decode], 4);
        assert_eq!(s.passed_stage[&Stage::Lift], 3);
        assert_eq!(s.passed_stage[&Stage::Select], 1);
        assert_eq!(s.passed_stage[&Stage::Object], 1);
        let md = render_markdown("t", &reps, &s);
        assert!(md.contains("| V2 lift | 3 | 75.0% |"), "{md}");
        assert!(
            md.contains(
                "| 1 | V5/V6 select+regalloc | `mach` | `bad N` | linux-aarch64 | 2 | a, b |"
            ),
            "{md}"
        );
        let js = render_json("t", &reps, &s);
        assert!(
            js.contains("\"passed_stage\":{\"decode\":4,\"lift\":3"),
            "{js}"
        );
        assert!(js.contains("\"failure\":{\"stage\":\"select\",\"target\":\"linux-aarch64\""));
    }

    #[test]
    fn guarded_reports_panic_location() {
        install_quiet_hook();
        let e = guarded(|| panic!("boom")).unwrap_err();
        assert!(e.starts_with("boom at "), "{e}");
        assert!(e.contains("corpus.rs:"), "{e}");
        assert_eq!(guarded(|| 7).unwrap(), 7);
    }

    #[test]
    fn object_checker_rejects_garbage() {
        assert!(check_object(Target::LinuxX86_64, b"nope").is_err());
        assert!(check_object(Target::MacOSAArch64, &[0u8; 64]).is_err());
    }
}
