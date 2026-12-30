//! Corpus gate for the fused steps whose soundness rests on a liveness side condition: an
//! AArch64 pair (`a64_pairs`) or an x86-64 memory-operand / peephole step (`x64_setup`
//! `emit_mem_pair`) that drops or changes a flags write, or drops the write of a scratch
//! register. The encoder takes each only when its bounded all-paths check
//! (`encode::native::flow`) says the value is dead; this recomputes full Mach-level liveness (a
//! fixpoint over the whole function, jump-table targets included) on every such step the encoder
//! emitted and requires zero steps whose value is live. It shares no code with `flow.rs`: its
//! own successor relation, its own read / write tables (conservative: an op it does not know
//! reads everything and writes nothing), and its own reading of which fusion drops what.
//!
//! The same scan also runs the dense-dispatch gate on the selected code (`dense_index_writes`):
//! every dense jump-table dispatch defines its index register `s0` from the key in the
//! straight-line code before the dispatch label.
//!
//! Corpus: the repository's `.beam` fixtures (`corpus()`). The gate runs in `verify_switch_tests`
//! on the Mach programs of the builds it already makes (`check` per module and target, `gate`
//! per target); with `SCAN_DIRS` (`:`-separated), its ignored `fused_liveness_scan_dirs` scans
//! more, e.g. the OTP 29 `lib` tree for the full run.

#![allow(dead_code)]

use beamc_core::encode::verify::{Step, STEP_A64_PAIR, STEP_SITES};
use beamc_core::mach::{
    reg_info, AluOp, Cond, MachOp, PhysMachFunction, PhysMachProgram, RegInfo, ShiftOp, SwitchTableKind,
};
use beamc_core::Target;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};

/// The targets the gate covers.
pub const TARGETS: [Target; 2] = [Target::LinuxX86_64, Target::LinuxAArch64];

/// The repository fixtures the gate covers: `tests/fixtures` and `crates/beamc-driver/tests`,
/// one per module name (sorted by path).
pub fn corpus() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    scan_corpus(vec![root.join("tests/fixtures"), root.join("crates/beamc-driver/tests")])
}

/// `corpus()` plus the `SCAN_DIRS` trees.
pub fn corpus_with_scan_dirs() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut dirs = vec![root.join("tests/fixtures"), root.join("crates/beamc-driver/tests")];
    if let Ok(extra) = std::env::var("SCAN_DIRS") {
        dirs.extend(extra.split(':').filter(|s| !s.is_empty()).map(PathBuf::from));
    }
    scan_corpus(dirs)
}

fn scan_corpus(mut dirs: Vec<PathBuf>) -> Vec<PathBuf> {
    let mut files = Vec::new();
    while let Some(d) = dirs.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == "beam") {
                files.push(p);
            }
        }
    }
    files.sort();
    let mut seen = std::collections::BTreeSet::new();
    files.retain(|p| seen.insert(p.file_name().map(|n| n.to_os_string())));
    files
}

/// The value a liveness query is about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Val {
    Flags,
    Reg(u8),
}

/// `op` reads `v` (before any write of it by `op`).
fn reads(op: &MachOp, v: Val, ri: &RegInfo) -> bool {
    let r = match v {
        Val::Flags => return matches!(op, MachOp::Jcc { .. } | MachOp::SetCC { .. }),
        Val::Reg(r) => r,
    };
    let any = |rs: &[u8]| rs.contains(&r);
    match op {
        MachOp::Label(_) | MachOp::Jmp { .. } | MachOp::Jcc { .. } | MachOp::Trap => false,
        MachOp::MovRI { .. } | MachOp::LeaSym { .. } | MachOp::PrimDesc { .. } | MachOp::SetCC { .. } => false,
        MachOp::MovRR { src, .. } => *src == r,
        MachOp::Load { base, .. } | MachOp::Lea { base, .. } => *base == r,
        MachOp::Store { src, base, .. } => *src == r || *base == r,
        MachOp::AluRR { dst, src, .. } | MachOp::MulOvf { dst, src } => *dst == r || *src == r,
        MachOp::AluRI { dst, .. } | MachOp::Shift { dst, .. } => *dst == r,
        MachOp::CmpRR { a, b } => *a == r || *b == r,
        MachOp::CmpRI { a, .. } => *a == r,
        MachOp::LoadIdx { base, index, .. } => *base == r || *index == r,
        MachOp::Bswap { dst, .. } | MachOp::RorRI { dst, .. } => *dst == r,
        MachOp::FloatBin { lhs, rhs, .. } => *lhs == r || *rhs == r,
        MachOp::FloatCmp { a, b } => *a == r || *b == r,
        MachOp::FloatSqrt { src, .. }
        | MachOp::FloatNeg { src, .. }
        | MachOp::IntToFloat { src, .. }
        | MachOp::FloatToInt { src, .. } => *src == r,
        // Frame entry / exit and the stack-growth check move the stack pointer (the check also
        // reads the process context).
        MachOp::FrameEnter { .. } | MachOp::FrameExit { .. } => r == ri.sp,
        MachOp::GrowStack { .. } => r == ri.sp || r == ri.ctx,
        // Calls and tail calls read the argument registers; a return reads the return registers.
        MachOp::CallFunc { .. } | MachOp::CallRt { .. } | MachOp::TailJmpFunc { .. } => any(ri.args),
        MachOp::CallInd { reg, .. } => *reg == r || any(ri.args),
        // A table dispatch also reads `s0` (dense index) or `s1` (search key), which its operand
        // does not name; an indirect tail call reads its target and the arguments.
        MachOp::TailJmpInd { .. } => true,
        MachOp::Ret => any(ri.rets),
        _ => true,
    }
}

/// `op` writes `v` without depending on its old value (a call clobbers the flags and the
/// caller-saved registers, which include both scratch registers on both targets).
fn writes(op: &MachOp, v: Val, x86: bool, ri: &RegInfo) -> bool {
    match v {
        Val::Flags => match op {
            MachOp::CmpRR { .. } | MachOp::CmpRI { .. } | MachOp::FloatCmp { .. } | MachOp::MulOvf { .. } => true,
            MachOp::AluRR { op, .. } | MachOp::AluRI { op, .. } => x86 || matches!(op, AluOp::Add | AluOp::Sub),
            MachOp::Shift { amt, .. } => x86 && (amt & 63) != 0,
            MachOp::CallFunc { .. } | MachOp::CallRt { .. } | MachOp::CallInd { .. } => true,
            _ => false,
        },
        Val::Reg(r) => {
            let scratch = r == ri.s0 || r == ri.s1;
            match op {
                MachOp::MovRI { dst, .. }
                | MachOp::LeaSym { dst, .. }
                | MachOp::PrimDesc { dst, .. }
                | MachOp::SetCC { dst, .. }
                | MachOp::MovRR { dst, .. }
                | MachOp::Load { dst, .. }
                | MachOp::Lea { dst, .. }
                | MachOp::FloatToInt { dst, .. } => *dst == r,
                // A zero-extending indexed load writes all of `dst` (x86 `movzx` / `mov r32` /
                // `mov r64`, AArch64 `ldrb` / `ldrh` / `ldr`); `dst` is not among its inputs
                // unless it is `base` or `index`, which `reads` sees first.
                MachOp::LoadIdx { dst, .. } => *dst == r,
                MachOp::CallFunc { .. } | MachOp::CallRt { .. } | MachOp::CallInd { .. } => scratch,
                _ => false,
            }
        }
    }
}

struct Cfg {
    label_pos: Vec<usize>,
    /// `(dispatch op index, target labels)` of each jump table.
    dispatch: Vec<(usize, Vec<u32>)>,
    /// A table whose dispatch is not a bound label followed by a `TailJmpInd`: nothing is known.
    poisoned: bool,
}

impl Cfg {
    fn of(f: &PhysMachFunction) -> Cfg {
        let mut label_pos = vec![usize::MAX; f.num_labels as usize + 1];
        for (i, op) in f.ops.iter().enumerate() {
            if let MachOp::Label(l) = op {
                if (*l as usize) >= label_pos.len() {
                    label_pos.resize(*l as usize + 1, usize::MAX);
                }
                label_pos[*l as usize] = i;
            }
        }
        let mut poisoned = false;
        let mut dispatch = Vec::new();
        for t in &f.jump_tables {
            let p = label_pos.get(t.dispatch as usize).copied().unwrap_or(usize::MAX);
            if p == usize::MAX || !matches!(f.ops.get(p + 1), Some(MachOp::TailJmpInd { .. })) {
                poisoned = true;
            } else {
                dispatch.push((p + 1, t.targets.clone()));
            }
        }
        Cfg { label_pos, dispatch, poisoned }
    }

    /// Successors of op `i`; `None` if one is unknown (an unbound label, a fall-through past the
    /// last op, or a poisoned function): treated as live.
    fn succs(&self, f: &PhysMachFunction, i: usize) -> Option<Vec<usize>> {
        if self.poisoned {
            return None;
        }
        let n = f.ops.len();
        let lab = |l: u32| self.label_pos.get(l as usize).copied().filter(|&p| p != usize::MAX);
        let next = || (i + 1 < n).then_some(i + 1);
        Some(match &f.ops[i] {
            MachOp::Jmp { label } => vec![lab(*label)?],
            MachOp::Jcc { label, .. } => vec![lab(*label)?, next()?],
            MachOp::TailJmpInd { .. } => {
                // A table dispatch goes to its targets; any other indirect jump is a tail call.
                let mut v = Vec::new();
                for (at, targets) in &self.dispatch {
                    if *at == i {
                        for l in targets {
                            v.push(lab(*l)?);
                        }
                    }
                }
                v
            }
            MachOp::Ret | MachOp::Trap | MachOp::TailJmpFunc { .. } => vec![],
            _ => vec![next()?],
        })
    }

    /// `live[i]`: `v` on entry to op `i` may be read on some path before being written.
    fn liveness(&self, f: &PhysMachFunction, v: Val, x86: bool, ri: &RegInfo) -> Vec<bool> {
        let n = f.ops.len();
        let mut live = vec![false; n];
        let mut changed = true;
        while changed {
            changed = false;
            for i in (0..n).rev() {
                let op = &f.ops[i];
                let l = reads(op, v, ri)
                    || (!writes(op, v, x86, ri) && self.succs(f, i).is_none_or(|s| s.iter().any(|&k| live[k])));
                if l && !live[i] {
                    live[i] = true;
                    changed = true;
                }
            }
        }
        live
    }
}

/// Where a liveness side condition of a fused step is checked.
#[derive(Clone, Copy, Debug)]
enum At {
    /// Dead on entry to op `k`.
    From(usize),
    /// Dead after op `k` (on entry to each of its successors).
    After(usize),
}

/// The side conditions of a fused step: the values it may change or drop.
#[derive(Default, Debug)]
struct Needs {
    flags: Option<At>,
    reg: Option<(u8, At)>,
}

/// AArch64: a pair with a compare drops or changes its flags (`cbz` / `tbz`, `ands`, `subs`); a
/// `tbz` / `tbnz` (three or more ops ending in a `Jcc`) also drops the tested scratch register.
fn a64_needs(ops: &[MachOp], a: usize, n: usize) -> Needs {
    let s = &ops[a..a + n];
    let last = a + n - 1;
    let mut need = Needs::default();
    if let Some(MachOp::CmpRI { a: r, .. }) = s.iter().find(|op| matches!(op, MachOp::CmpRI { .. })) {
        need.flags = Some(At::After(last));
        if n >= 3 && matches!(s[n - 1], MachOp::Jcc { .. }) {
            need.reg = Some((*r, At::After(last)));
        }
    }
    need
}

/// x86-64: the `emit_mem_pair` rules, read from the op shapes of the step (`STEP_SITES`, one or
/// two ops). A rule that folds a scratch register away drops its write (dead from the op after
/// the step); `testb` / `lea` / `xor` / `dec` / `inc` change or leave out a flags write.
fn x86_needs(ops: &[MachOp], a: usize, n: usize) -> Needs {
    let mut need = Needs::default();
    let after = a + n;
    match (n, &ops[a..a + n]) {
        (2, [MachOp::MovRI { dst, .. }, MachOp::Store { src, .. }]) if dst == src => need.reg = Some((*dst, At::From(after))),
        (2, [MachOp::Load { dst, .. }, MachOp::CmpRI { a: r, .. }]) if dst == r => need.reg = Some((*dst, At::From(after))),
        (2, [MachOp::Load { dst, .. }, MachOp::CmpRR { a: x, b: y }]) if dst == x || dst == y => {
            need.reg = Some((*dst, At::From(after)))
        }
        (2, [MachOp::Load { dst, .. }, MachOp::AluRR { src, .. }]) if dst == src => need.reg = Some((*dst, At::From(after))),
        (2, [MachOp::MovRR { dst, .. }, MachOp::AluRI { op: AluOp::And, dst: d2, .. }])
            if dst == d2 && matches!(ops.get(after), Some(MachOp::Jcc { cond: Cond::Eq | Cond::Ne, .. })) =>
        {
            need.reg = Some((*dst, At::From(after)));
            need.flags = Some(At::After(after));
        }
        (2, [MachOp::MovRR { dst, .. }, MachOp::AluRI { op: AluOp::Add | AluOp::Sub, dst: d2, .. }]) if dst == d2 => {
            need.flags = Some(At::From(after))
        }
        (2, [MachOp::Load { dst, .. }, MachOp::AluRI { op: AluOp::And, dst: d2, .. }]) if dst == d2 => {
            need.reg = Some((*dst, At::From(after)))
        }
        (2, [MachOp::MovRR { dst, .. }, MachOp::Load { dst: d2, base, .. }]) if dst == d2 && dst == base => {}
        (2, [MachOp::MovRR { dst, .. }, MachOp::CmpRI { a: r, .. }]) if dst == r => need.reg = Some((*dst, At::From(after))),
        (2, [MachOp::MovRR { dst, .. }, MachOp::CmpRR { a: x, b: y }]) if dst == x || dst == y => {
            need.reg = Some((*dst, At::From(after)))
        }
        (2, [MachOp::MovRR { dst, .. }, MachOp::Store { src, .. }]) if dst == src => need.reg = Some((*dst, At::From(after))),
        (2, [MachOp::Load { dst, .. }, MachOp::MovRR { src, .. }]) if dst == src => need.reg = Some((*dst, At::From(after))),
        (2, [MachOp::MovRR { dst, .. }, MachOp::AluRR { src, .. }]) if dst == src => need.reg = Some((*dst, At::From(after))),
        (1, [MachOp::MovRI { imm: 0, .. }]) => need.flags = Some(At::From(after)),
        (1, [MachOp::AluRI { op: AluOp::Add | AluOp::Sub, imm: 1, .. }]) => {
            // `dec` / `inc` keep CF: a following `Jcc` that does not read CF may read the rest.
            need.flags = Some(match ops.get(after) {
                Some(MachOp::Jcc { cond: Cond::Eq | Cond::Ne | Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge, .. }) => {
                    At::After(after)
                }
                _ => At::From(after),
            })
        }
        _ => {}
    }
    need
}

/// `v` may be live at `at`.
fn live_at(cfg: &Cfg, f: &PhysMachFunction, live: &[bool], at: At) -> bool {
    match at {
        At::From(k) => k >= live.len() || live[k],
        At::After(k) => cfg.succs(f, k).is_none_or(|s| s.iter().any(|&j| live[j])),
    }
}

/// The checked steps of `f` with their side conditions.
fn checked(f: &PhysMachFunction, steps: &[Step], x86: bool) -> Vec<(usize, usize, Needs)> {
    steps
        .iter()
        .filter(|s| s.kind == if x86 { STEP_SITES } else { STEP_A64_PAIR })
        .map(|s| (s.first as usize, s.count as usize))
        .map(|(a, n)| (a, n, if x86 { x86_needs(&f.ops, a, n) } else { a64_needs(&f.ops, a, n) }))
        .filter(|(_, _, need)| need.flags.is_some() || need.reg.is_some())
        .collect()
}

/// The steps of function `fi` of `prog` with that function replaced by `f`.
fn encode_steps(prog: &PhysMachProgram, fi: usize, f: &PhysMachFunction, target: Target) -> Vec<Step> {
    let mut p = prog.clone();
    p.functions[fi] = f.clone();
    let (_, mut w) = beamc_core::encode::encode_program_witness(&p, target).expect("encode");
    std::mem::take(&mut w.steps[fi])
}

/// `op` writes register `reg` (the dense-dispatch gate's own table).
fn writes_reg(op: &MachOp, reg: u8) -> bool {
    match op {
        MachOp::MovRR { dst, .. }
        | MachOp::MovRI { dst, .. }
        | MachOp::Load { dst, .. }
        | MachOp::Lea { dst, .. }
        | MachOp::AluRR { dst, .. }
        | MachOp::AluRI { dst, .. }
        | MachOp::Shift { dst, .. }
        | MachOp::LoadIdx { dst, .. }
        | MachOp::SetCC { dst, .. }
        | MachOp::LeaSym { dst, .. }
        | MachOp::PrimDesc { dst, .. } => *dst == reg,
        _ => false,
    }
}

/// Dense-dispatch gate: every dense jump-table dispatch (`Label(dispatch); TailJmpInd`) defines
/// its index register `s0` from the key in the straight-line code before the dispatch label.
///
/// A dense dispatch is encoded as a load from `table[s0]`, so the selector's copy of the key into
/// `s0` must survive the Mach peepholes. They once took `s0` for dead at the `TailJmpInd` and
/// folded the copy into the bounds check, leaving a stale index (pgo's PostgreSQL authentication
/// decoder took the catch-all clause). This inspects the selected code directly; it does not
/// call the liveness checks it guards. Counts the dense dispatches into `dense` and pushes each
/// without an index write onto `bad`.
fn dense_index_writes(file: &Path, mach: &PhysMachProgram, s0: u8, dense: &mut usize, bad: &mut Vec<String>) {
    for (fi, f) in mach.functions.iter().enumerate() {
        for table in &f.jump_tables {
            if !matches!(table.kind, SwitchTableKind::Dense) {
                continue;
            }
            let Some(p) = f.ops.iter().position(|op| *op == MachOp::Label(table.dispatch)) else {
                continue;
            };
            *dense += 1;
            // Walk back over the straight-line code to the write that defines the index:
            // `emit_table_index` copies the key into `s0` (`MovRR`; the peepholes may turn the
            // copy into a reload or an immediate), then only subtracts the first key and shifts
            // out the tag in place; a bounds check in between compares `s0` itself.
            let mut k = p;
            let mut written = false;
            while k > 0 {
                k -= 1;
                let op = &f.ops[k];
                match op {
                    MachOp::AluRI { op: AluOp::Sub, dst, .. } | MachOp::Shift { op: ShiftOp::Shr, dst, .. }
                        if *dst == s0 =>
                    {
                        continue
                    }
                    MachOp::MovRR { dst, src } if *dst == s0 && *src != s0 => {
                        written = true;
                        break;
                    }
                    MachOp::Load { dst, .. } | MachOp::MovRI { dst, .. } if *dst == s0 => {
                        written = true;
                        break;
                    }
                    // The bounds check between the copy and the dispatch tests the index.
                    MachOp::CmpRI { a, .. } | MachOp::CmpRR { a, .. } if *a != s0 => break,
                    _ => {}
                }
                if writes_reg(op, s0)
                    || matches!(
                        op,
                        MachOp::Label(_)
                            | MachOp::Jmp { .. }
                            | MachOp::Ret
                            | MachOp::TailJmpInd { .. }
                            | MachOp::TailJmpFunc { .. }
                    )
                {
                    break;
                }
            }
            if !written {
                let window = &f.ops[p.saturating_sub(4)..(p + 2).min(f.ops.len())];
                bad.push(format!("{} fn {fi}: {window:?}", file.display()));
            }
        }
    }
}

/// What the scan found, for one module or (`add`) a run of them.
#[derive(Default)]
pub struct Tally {
    pub modules: usize,
    pub flag_steps: usize,
    pub reg_steps: usize,
    pub bad: Vec<String>,
    /// Dense dispatches seen, and those without an index write (`dense_index_writes`).
    pub dense: usize,
    pub dense_bad: Vec<String>,
}

impl Tally {
    /// Adds the tally of the next module (corpus order).
    pub fn add(&mut self, o: &Tally) {
        self.modules += o.modules;
        self.flag_steps += o.flag_steps;
        self.reg_steps += o.reg_steps;
        self.bad.extend(o.bad.iter().cloned());
        self.dense += o.dense;
        self.dense_bad.extend(o.dense_bad.iter().cloned());
    }
}

/// The planted-reader checks of one target, each run once (on the first step a build reaches,
/// whichever thread it runs on).
#[derive(Default)]
pub struct Planted {
    pub reg: AtomicBool,
    pub flags: AtomicBool,
}

/// Scans the selected program `mach` of `file` on `target` (a build of that module alone).
pub fn check(file: &Path, target: Target, mach: &PhysMachProgram, planted: &Planted) -> Tally {
    let x86 = target == Target::LinuxX86_64;
    let ri = reg_info(target);
    let mut t = Tally::default();
    dense_index_writes(file, mach, ri.s0, &mut t.dense, &mut t.dense_bad);
    let Ok((_, w)) = beamc_core::encode::encode_program_witness(mach, target) else { return t };
    t.modules += 1;
    for (fi, f) in mach.functions.iter().enumerate() {
        let cfg = Cfg::of(f);
        let steps = checked(f, &w.steps[fi], x86);
        if steps.is_empty() {
            continue;
        }
        let flags_live = cfg.liveness(f, Val::Flags, x86, &ri);
        let mut reg_live: Vec<(u8, Vec<bool>)> = Vec::new();
        for (a, n, need) in steps {
            let mut why = Vec::new();
            if let Some(at) = need.flags {
                t.flag_steps += 1;
                if live_at(&cfg, f, &flags_live, at) {
                    why.push("flags live".to_string());
                }
                // Once: a flags reader (of every flag, CF included) planted right after the
                // step stops it.
                let label = f.ops.iter().find_map(|op| if let MachOp::Label(l) = op { Some(*l) } else { None });
                if let Some(label) = label {
                    if planted.flags.compare_exchange(false, true, Ordering::Relaxed, Ordering::Relaxed).is_ok() {
                        let mut g = f.clone();
                        g.ops.insert(a + n, MachOp::Jcc { cond: Cond::Ult, label });
                        let still = checked(&g, &encode_steps(mach, fi, &g, target), x86)
                            .iter()
                            .any(|(b, _, nd)| *b == a && nd.flags.is_some());
                        assert!(!still, "{}: fused although the flags are read after", file.display());
                    }
                }
            }
            if let Some((r, at)) = need.reg {
                t.reg_steps += 1;
                if r != ri.s0 && r != ri.s1 {
                    why.push(format!("dropped register {r} is not a scratch register"));
                } else {
                    if !reg_live.iter().any(|(q, _)| *q == r) {
                        reg_live.push((r, cfg.liveness(f, Val::Reg(r), x86, &ri)));
                    }
                    let live = &reg_live.iter().find(|(q, _)| *q == r).expect("computed").1;
                    if live_at(&cfg, f, live, at) {
                        why.push(format!("register {r} live"));
                    }
                }
                // Once: a read of the dropped register planted right after the step stops it.
                if planted.reg.compare_exchange(false, true, Ordering::Relaxed, Ordering::Relaxed).is_ok() {
                    let mut g = f.clone();
                    g.ops.insert(a + n, MachOp::Store { src: r, base: ri.sp, off: 0 });
                    let still = checked(&g, &encode_steps(mach, fi, &g, target), x86)
                        .iter()
                        .any(|(b, _, nd)| *b == a && nd.reg.is_some());
                    assert!(!still, "{}: fused although the dropped register is read after", file.display());
                }
            }
            if !why.is_empty() {
                t.bad.push(format!("{} fn {fi} ops {a}..{}: {}: {:?}", file.display(), a + n, why.join(", "), &f.ops[a..a + n]));
            }
        }
    }
    t
}

/// The gate of `target` over the tallies of its modules (corpus order).
pub fn gate(target: Target, tallies: &[&Tally], planted: &Planted) {
    let mut t = Tally::default();
    for x in tallies {
        t.add(x);
    }
    eprintln!(
        "{target:?}: modules {}, checked steps: flags {}, scratch register {}; violations {}",
        t.modules,
        t.flag_steps,
        t.reg_steps,
        t.bad.len()
    );
    for b in t.bad.iter().take(40) {
        eprintln!("{b}");
    }
    eprintln!("{target:?}: {} dense dispatches, {} without an index write", t.dense, t.dense_bad.len());
    assert!(t.modules > 0 && t.flag_steps > 0 && t.reg_steps > 0, "empty corpus");
    assert!(
        planted.reg.load(Ordering::Relaxed) && planted.flags.load(Ordering::Relaxed),
        "no step for a planted reader"
    );
    assert!(t.bad.is_empty(), "{} fused steps with a live value", t.bad.len());
    assert!(t.dense > 0, "{target:?}: the corpus has no dense dispatch");
    assert!(t.dense_bad.is_empty(), "{target:?}: dense dispatches read a stale s0:\n{}", t.dense_bad.join("\n"));
}
