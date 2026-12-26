//! `selection-mutants`: mutation-escape count of the selection checker (`linear_check`).
//!
//! ```text
//! cargo run --release -p beamc-bench --bin selection-mutants -- \
//!     [--target linux-x86_64|linux-aarch64|macos-aarch64]... [--escapes FILE.tsv]
//!     [--rejected-equivalent] FILE.beam...
//! ```
//!
//! The `.beam` files are one closed-world program, built as the certified build builds it
//! (`beamc_bench::headline::census`: certified `lower_rt`, selection with the production ends'
//! extra externals). For every function `linear_check` accepts, every op of its final Mach is
//! mutated in every way listed in `mutants` (deleted, one operand changed, a jump retargeted,
//! swapped with the next op), one mutation per mutant, and each mutant is checked again. A
//! mutant the checker still accepts is an escape, unless `equivalent` proves it has the same
//! behaviour as the original by one of two rules: a `Trap` right after an unconditional
//! transfer deleted, or a mutated register move / symbol address (`LeaSym`) / load / store whose straight-line segment,
//! run symbolically in both, ends with the same stores and the same registers (at `Ret`, the
//! ones the caller can see), or, failing that, whose whole function, run symbolically on every
//! path (`same_paths`: moves, `LeaSym`, loads, stores, ALU, branches, frame, the runtime calls and jumps
//! `run_paths` lists), ends every path with the same visible registers, memory and trace. A load's value is the address it reads (an unchanged base register
//! and the offset) and the number of stores before it in the segment. Escapes and equivalent mutants are both listed (`--escapes`), with
//! their context. The number that must be 0 is `escapes`.
//!
//! `undecided` counts apart the accepted mutants of a function that `same_paths` cannot run in its original form (an op
//! or a runtime call it has no model of, a loop, ..). Nothing is known of such a mutant, neither that it is an escape nor
//! that it is none, so the number is reported beside `escapes`, never as 0, with the reasons (`undecided_by_reason`).
//! Where the original is run and the mutant cannot be, or differs, the mutant is an escape.
//!
//! `--rejected-equivalent` also asks `equivalent` about every mutant the checker rejects, a control
//! on `equivalent` itself: the checker rejecting a mutant that is proved equivalent is possible (it
//! demands more than equal behaviour), so each one is listed (`--escapes`) and has to be explained.
//!
//! OTP's accepted functions repeat a few shapes (`module_info/0,1` and small wrappers):
//! `distinct_bodies` counts accepted functions up to immediates and callee ids.
//!
//! Also, for every function (accepted or not) with a dense jump table, the write of the table
//! index (`s0`) last before the dispatch label is deleted (the 2026-12-11 peephole P0, fixed in
//! b5b5c861) and the checker's verdict on that mutant is reported.
//!
//! stdout: one JSON object per target.

use beamc_bench::headline::selected_program;
use beamc_core::abi::{GcLocKind, GcRootKind, CTX_OFF_X_EXTRA, CTX_OFF_X_REGS};
use beamc_core::abi_names::direct_bif;
use beamc_core::abi_names::native_thunk::native_thunk_symbol;
use beamc_core::lower_rt::LowProgram;
use beamc_core::mach::{self, negate_cond, MachOp, PhysMachFunction, SwitchTableKind, SymRef};
use beamc_core::mach_verify::linear::{linear_check, LinearVerdict};
use beamc_core::Target;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::Write as _;

fn parse_target(s: &str) -> Target {
    match s {
        "linux-x86_64" => Target::LinuxX86_64,
        "linux-aarch64" => Target::LinuxAArch64,
        "macos-aarch64" => Target::MacOSAArch64,
        _ => fail(format!("unknown target {s}")),
    }
}

fn label(t: Target) -> &'static str {
    match t {
        Target::LinuxX86_64 => "linux-x86_64",
        Target::LinuxAArch64 => "linux-aarch64",
        Target::MacOSAArch64 => "macos-aarch64",
    }
}

fn fail(msg: String) -> ! {
    eprintln!("selection-mutants: {msg}");
    std::process::exit(2)
}

fn op_name(op: &MachOp) -> String {
    let s = format!("{op:?}");
    s.split([' ', '(', '{']).next().unwrap_or("").to_string()
}

/// Another allocatable register than `r` (the next one in the allocation order; an
/// unallocatable register becomes the first allocatable one).
fn other_reg(r: u8, alloc: &[u8]) -> u8 {
    match alloc.iter().position(|&a| a == r) {
        Some(k) => alloc[(k + 1) % alloc.len()],
        None => alloc[0],
    }
}

/// Every single-mutation mutant of op `j`: `(kind, mutant)`.
fn mutants(f: &PhysMachFunction, j: usize, t: Target) -> Vec<(String, PhysMachFunction)> {
    let ri = mach::reg_info(t);
    let alloc = ri.alloc;
    let op = &f.ops[j];
    let name = op_name(op);
    let mut out = Vec::new();
    if !matches!(op, MachOp::Label(_)) {
        let mut g = f.clone();
        g.ops.remove(j);
        out.push((format!("delete.{name}"), g));
    }
    let mut field = |what: &str, m: &dyn Fn(&mut MachOp)| {
        let mut g = f.clone();
        m(&mut g.ops[j]);
        if g.ops[j] != f.ops[j] {
            out.push((format!("{name}.{what}"), g));
        }
    };
    let nl = f.num_labels;
    match op {
        MachOp::MovRR { .. } => {
            field("src", &|o| if let MachOp::MovRR { src, .. } = o { *src = other_reg(*src, alloc) });
            field("dst", &|o| if let MachOp::MovRR { dst, .. } = o { *dst = other_reg(*dst, alloc) });
        }
        MachOp::MovRI { .. } => {
            field("imm", &|o| if let MachOp::MovRI { imm, .. } = o { *imm ^= 0x10 });
            field("dst", &|o| if let MachOp::MovRI { dst, .. } = o { *dst = other_reg(*dst, alloc) });
        }
        MachOp::Load { .. } => {
            field("off", &|o| if let MachOp::Load { off, .. } = o { *off += 8 });
            field("dst", &|o| if let MachOp::Load { dst, .. } = o { *dst = other_reg(*dst, alloc) });
            field("base", &|o| if let MachOp::Load { base, .. } = o { *base = other_reg(*base, alloc) });
        }
        MachOp::Store { .. } => {
            field("off", &|o| if let MachOp::Store { off, .. } = o { *off += 8 });
            field("src", &|o| if let MachOp::Store { src, .. } = o { *src = other_reg(*src, alloc) });
            field("base", &|o| if let MachOp::Store { base, .. } = o { *base = other_reg(*base, alloc) });
        }
        MachOp::Lea { .. } => {
            field("off", &|o| if let MachOp::Lea { off, .. } = o { *off += 16 });
            field("dst", &|o| if let MachOp::Lea { dst, .. } = o { *dst = other_reg(*dst, alloc) });
        }
        MachOp::AluRR { .. } => {
            field("src", &|o| if let MachOp::AluRR { src, .. } = o { *src = other_reg(*src, alloc) });
            field("dst", &|o| if let MachOp::AluRR { dst, .. } = o { *dst = other_reg(*dst, alloc) });
        }
        MachOp::AluRI { .. } => {
            field("imm", &|o| if let MachOp::AluRI { imm, .. } = o { *imm ^= 1 });
            field("dst", &|o| if let MachOp::AluRI { dst, .. } = o { *dst = other_reg(*dst, alloc) });
        }
        MachOp::Shift { .. } => {
            field("amt", &|o| if let MachOp::Shift { amt, .. } = o { *amt ^= 1 });
            field("dst", &|o| if let MachOp::Shift { dst, .. } = o { *dst = other_reg(*dst, alloc) });
        }
        MachOp::CmpRR { .. } => {
            field("a", &|o| if let MachOp::CmpRR { a, .. } = o { *a = other_reg(*a, alloc) });
            field("b", &|o| if let MachOp::CmpRR { b, .. } = o { *b = other_reg(*b, alloc) });
        }
        MachOp::CmpRI { .. } => {
            field("imm", &|o| if let MachOp::CmpRI { imm, .. } = o { *imm ^= 1 });
            field("a", &|o| if let MachOp::CmpRI { a, .. } = o { *a = other_reg(*a, alloc) });
        }
        MachOp::SetCC { .. } => {
            field("cond", &|o| if let MachOp::SetCC { cond, .. } = o { *cond = negate_cond(*cond) });
        }
        MachOp::Jmp { .. } => {
            if nl > 1 {
                field("label", &|o| if let MachOp::Jmp { label } = o { *label = (*label + 1) % nl });
            }
        }
        MachOp::Jcc { .. } => {
            field("cond", &|o| if let MachOp::Jcc { cond, .. } = o { *cond = negate_cond(*cond) });
            if nl > 1 {
                field("label", &|o| if let MachOp::Jcc { label, .. } = o { *label = (*label + 1) % nl });
            }
        }
        MachOp::CallFunc { .. } => {
            field("func", &|o| if let MachOp::CallFunc { func, .. } = o { *func ^= 1 });
            if f.safepoints.len() > 1 {
                let n = f.safepoints.len() as u32;
                field("safepoint", &|o| if let MachOp::CallFunc { safepoint, .. } = o {
                    if *safepoint < n { *safepoint = (*safepoint + 1) % n }
                });
            }
        }
        MachOp::CallRt { .. } => {
            if f.safepoints.len() > 1 {
                let n = f.safepoints.len() as u32;
                field("safepoint", &|o| if let MachOp::CallRt { safepoint, .. } = o {
                    if *safepoint < n { *safepoint = (*safepoint + 1) % n }
                });
            }
        }
        MachOp::TailJmpFunc { .. } => {
            field("func", &|o| if let MachOp::TailJmpFunc { func } = o { *func ^= 1 });
        }
        MachOp::FrameEnter { .. } => {
            field("frame", &|o| if let MachOp::FrameEnter { frame } = o { *frame += 16 });
        }
        MachOp::FrameExit { .. } => {
            field("frame", &|o| if let MachOp::FrameExit { frame } = o { *frame += 16 });
        }
        MachOp::GrowStack { .. } => {
            field("frame", &|o| if let MachOp::GrowStack { frame } = o { *frame += 16 });
        }
        MachOp::TailJmpInd { .. } => {
            field("reg", &|o| if let MachOp::TailJmpInd { reg } = o { *reg = other_reg(*reg, alloc) });
        }
        MachOp::CallInd { .. } => {
            field("reg", &|o| if let MachOp::CallInd { reg, .. } = o { *reg = other_reg(*reg, alloc) });
        }
        _ => {}
    }
    if j + 1 < f.ops.len()
        && !matches!(f.ops[j], MachOp::Label(_))
        && !matches!(f.ops[j + 1], MachOp::Label(_))
        && f.ops[j] != f.ops[j + 1]
    {
        let mut g = f.clone();
        g.ops.swap(j, j + 1);
        out.push((format!("swap.{}.{}", name, op_name(&f.ops[j + 1])), g));
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Sym {
    /// The register's value at the start of the segment.
    Init(u8),
    Imm(u64),
    /// What `Load` read: the base register's value at the start of the segment, the offset, and
    /// how many stores of the segment came before it (a load sees the same value only at the
    /// same address after the same stores).
    Load(u8, i32, u32),
    /// What `LeaSym` wrote: the symbol's address (a link-time constant).
    Addr(mach::SymRef),
}

type Stores = Vec<(Sym, i32, Sym)>;

/// Symbolic run of the register moves, `LeaSym`, loads and stores from `start` to the first other op
/// (or a load whose base is not a start value): the final registers (written ones only), the
/// stores in order, whether a load ran, and where it stopped.
fn run_moves(ops: &[MachOp], start: usize) -> (BTreeMap<u8, Sym>, Stores, bool, usize) {
    let mut loaded = false;
    let mut regs: BTreeMap<u8, Sym> = BTreeMap::new();
    let mut stores = Vec::new();
    let get = |regs: &BTreeMap<u8, Sym>, r: u8| *regs.get(&r).unwrap_or(&Sym::Init(r));
    let mut k = start;
    while k < ops.len() {
        match ops[k] {
            MachOp::MovRR { dst, src } => {
                let v = get(&regs, src);
                regs.insert(dst, v);
            }
            MachOp::MovRI { dst, imm } => {
                regs.insert(dst, Sym::Imm(imm));
            }
            // `dst = &sym`: writes `dst` only (x86-64 `lea rip`, AArch64 `adrp` + `add` into
            // `dst`; no flags, no memory).
            MachOp::LeaSym { dst, sym } => {
                regs.insert(dst, Sym::Addr(sym));
            }
            MachOp::Store { src, base, off } => stores.push((get(&regs, base), off, get(&regs, src))),
            MachOp::Load { dst, base, off } => match get(&regs, base) {
                Sym::Init(b) => {
                    regs.insert(dst, Sym::Load(b, off, stores.len() as u32));
                    loaded = true;
                }
                _ => break,
            },
            _ => break,
        }
        k += 1;
    }
    (regs, stores, loaded, k)
}

fn is_move(op: &MachOp) -> bool {
    matches!(
        op,
        MachOp::MovRR { .. } | MachOp::MovRI { .. } | MachOp::LeaSym { .. } | MachOp::Store { .. } | MachOp::Load { .. }
    )
}

/// The addresses loaded in `ops[start..end]`, those off the stack pointer or the context left out: any
/// other base may be a bad pointer, so a load `g` adds can fault even when nothing reads its value.
fn loaded_addresses(ops: &[MachOp], start: usize, end: usize, ri: &mach::RegInfo) -> BTreeSet<(Sym, i32)> {
    let mut out = BTreeSet::new();
    for k in start..end {
        if let MachOp::Load { base, off, .. } = ops[k] {
            let (regs, ..) = run_moves(&ops[..k], start);
            let b = *regs.get(&base).unwrap_or(&Sym::Init(base));
            if b != Sym::Init(ri.sp) && b != Sym::Init(ri.ctx) {
                out.insert((b, off));
            }
        }
    }
    out
}

/// The same memory effect: the same stores in the same order, or, when every store goes to the
/// same base at offsets at least 8 apart, the same set of stores. That relies on `Store` writing
/// 8 bytes (no wider): a wider store would need the gap rechecked. Reordered stores are only
/// the same when the segment has no load (a load between them would see another memory).
fn same_stores(a: &[(Sym, i32, Sym)], b: &[(Sym, i32, Sym)]) -> bool {
    if a == b {
        return true;
    }
    let disjoint = |v: &[(Sym, i32, Sym)]| {
        v.iter().all(|x| x.0 == v[0].0)
            && v.iter().enumerate().all(|(i, x)| v[i + 1..].iter().all(|y| (x.1 - y.1).abs() >= 8))
    };
    let (mut x, mut y) = (a.to_vec(), b.to_vec());
    x.sort();
    y.sort();
    x == y && !a.is_empty() && disjoint(a)
}

/// Whether original `f` and mutant `g` (equal before op `j`) have the same effect: run the
/// register moves and stores of the straight-line segment holding `j` symbolically in both; the
/// rest of the ops must be identical, the stores the same, and the registers equal. When the
/// segment ends in `Ret`, only registers the caller can see are compared (the `nrets` return
/// registers and every register that is not caller-saved).
fn same_segment(f: &PhysMachFunction, g: &PhysMachFunction, j: usize, ri: &mach::RegInfo) -> bool {
    let mut s = j;
    while s > 0 && is_move(&f.ops[s - 1]) {
        s -= 1;
    }
    let (ra, sa, la, ea) = run_moves(&f.ops, s);
    let (rb, sb, lb, eb) = run_moves(&g.ops, s);
    let stores_same = if la || lb { sa == sb } else { same_stores(&sa, &sb) };
    if ea <= j || f.ops[ea..] != g.ops[eb..] || !stores_same {
        return false;
    }
    if !loaded_addresses(&g.ops, s, eb, ri).is_subset(&loaded_addresses(&f.ops, s, ea, ri)) {
        return false;
    }
    let at_ret = matches!(f.ops.get(ea), Some(MachOp::Ret));
    let visible = |r: u8| {
        let returned = ri.rets.iter().take(f.nrets as usize).any(|&x| x == r);
        let caller_saved = ri.args.contains(&r) || ri.rets.contains(&r) || r == ri.s0 || r == ri.s1;
        !at_ret || returned || !caller_saved
    };
    let get = |m: &BTreeMap<u8, Sym>, r: u8| *m.get(&r).unwrap_or(&Sym::Init(r));
    ra.keys().chain(rb.keys()).all(|&r| !visible(r) || get(&ra, r) == get(&rb, r))
}

/// Mutation kinds of register moves, symbol addresses, loads and stores (the only ones
/// `same_segment` can decide).
fn g_is_moves(kind: &str) -> bool {
    const OPS: [&str; 5] = ["MovRR", "MovRI", "LeaSym", "Store", "Load"];
    OPS.iter().any(|m| kind.starts_with(&format!("{m}.")) || kind == format!("delete.{m}"))
        || (kind.starts_with("swap.") && kind[5..].split('.').all(|m| OPS.contains(&m)))
}

/// Hash-consed symbolic values shared by the two runs of `same_paths`.
#[derive(Default)]
struct Interner {
    ids: BTreeMap<(String, Vec<u32>), u32>,
    imms: BTreeMap<u32, u64>,
    /// The nodes computed from terms alone (`mark_if_terms`).
    terms: BTreeSet<u32>,
}

impl Interner {
    fn node(&mut self, tag: String, kids: Vec<u32>) -> u32 {
        let n = self.ids.len() as u32;
        *self.ids.entry((tag, kids)).or_insert(n)
    }

    /// The leaf node of immediate `imm` (`MovRI`), remembered so that `imm_of` reads it back.
    fn imm(&mut self, imm: u64) -> u32 {
        let v = self.node(format!("imm{imm}"), vec![]);
        self.imms.insert(v, imm);
        v
    }

    /// The immediate node `v` stands for, if it is one.
    fn imm_of(&self, v: u32) -> Option<u64> {
        self.imms.get(&v).copied()
    }

    /// Records that `v` is computed from terms alone when every one of `from` is (immediates left
    /// out, at least one term). The terms: a parameter in a register, a literal's address, a word of
    /// `ctx.x`, of the `x_extra` buffer or of a heap object, and any of them after a runtime call
    /// moved it. Everything else is left out, so `sp`, `ctx`, `x_extra`, an outer frame's `sp`, a
    /// frame word the function did not write, a call's result, and what is computed from one.
    fn mark_if_terms(&mut self, v: u32, from: &[u32]) {
        let ok = |n: &u32| self.terms.contains(n) || self.imms.contains_key(n);
        if from.iter().all(ok) && from.iter().any(|n| self.terms.contains(n)) {
            self.terms.insert(v);
        }
    }
}

/// What a path of a function ends with: its branch decisions, the terminating op, the values the
/// next code can see (registers, all memory written) and its trace (every branch condition and
/// every runtime call's inputs, in order); then the addresses it loaded that may be bad.
type PathEnd = ((MachOp, Vec<(u8, u32)>, Vec<((u32, i32), u32)>, Vec<u32>), BTreeSet<(u32, i32)>);

/// What one path of `run_paths` knows at a point.
#[derive(Clone)]
struct PathState {
    pc: usize,
    /// The ops run so far.
    steps: usize,
    regs: BTreeMap<u8, u32>,
    mem: BTreeMap<(u32, i32), u32>,
    flags: Option<u32>,
    trace: Vec<u32>,
    calls: u32,
    dec: Vec<bool>,
    /// The addresses loaded through a base that is not known to be good (`loaded_addresses`).
    loaded: BTreeSet<(u32, i32)>,
}

/// AArch64's link register (`x30`).
const A64_LR: u8 = 30;

/// The bytes at the top of `f`'s frames that hold what `FrameExit` restores: the saved callee-saved
/// registers and, on AArch64, the return address.
fn save_area(f: &PhysMachFunction, t: Target) -> u32 {
    let lr = match t {
        Target::LinuxX86_64 => 0,
        Target::LinuxAArch64 | Target::MacOSAArch64 => 1,
    };
    8 * (f.saved_csr_mask.count_ones() + lr)
}

impl PathState {
    fn get(&self, it: &mut Interner, r: u8) -> u32 {
        match self.regs.get(&r) {
            Some(v) => *v,
            None => it.node(format!("init{r}"), vec![]),
        }
    }

    /// A call (`tag`) into the runtime at `safepoint`: it reads the registers `reads`, the pinned ones and,
    /// for a collection, the safepoint's roots (callee-saved registers and frame words, nothing
    /// else of an entered frame), and any word written through another base or with no frame entered
    /// (`framed`: the current one is). What it leaves:
    ///
    /// * `sp` and `ctx` as they were; `reds` and `heap` a value of the call;
    /// * a callee-saved register what it held, moved if the collection moved it;
    /// * every other register, FP ones included, a value of the call alone, one per register: nothing says it still
    ///   holds what it did, so it never equals a slot or a register that held the same value;
    /// * a root word what it held, moved: two roots of one kind that held one value still do. Any
    ///   other word keeps its bits, which after a collection need not be the moved value, so it
    ///   is equal to nothing but the same word.
    fn runtime_call(
        &mut self,
        it: &mut Interner,
        f: &PhysMachFunction,
        t: Target,
        (tag, safepoint): (&str, u32),
        reads: &[u8],
        framed: bool,
    ) -> Result<(), String> {
        let ri = &mach::reg_info(t);
        let csr = mach::csr_regs(t);
        let roots = &f.safepoints.get(safepoint as usize).ok_or("no safepoint")?.roots;
        // the frame words the collector reads and updates: offset -> (root kind, word of the root)
        let mut root_words: BTreeMap<i32, (GcRootKind, i32)> = BTreeMap::new();
        let mut ins: Vec<u32> = [ri.sp, ri.ctx, ri.reds, ri.heap].iter().chain(reads).map(|&r| self.get(it, r)).collect();
        for root in roots {
            let at = i32::from(root.reg_or_slot);
            match root.loc_kind {
                GcLocKind::StackSlot => {
                    // a match base is a web of four words (`mach.rs` `web_base + 32 * web`)
                    let words = if root.root_kind == GcRootKind::BinaryMatchBase { 4 } else { 1 };
                    for w in 0..words {
                        root_words.insert(at + 8 * w, (root.root_kind, w));
                    }
                }
                GcLocKind::PhysReg => {
                    let r = *csr.get(at as usize).ok_or("root register outside the callee-saved ones")?;
                    ins.push(self.get(it, r));
                }
                // the caller's registers, saved by `FrameEnter`: a store there is not modelled
                // (`run_paths` stops at one), so those words are the same in both runs
                GcLocKind::SavedCsrMask => {}
            }
        }
        let sp = self.get(it, ri.sp);
        for (&(b, o), &v) in &self.mem {
            if !framed || b != sp || root_words.contains_key(&o) {
                ins.push(it.node(format!("slot{o}"), vec![b, v]));
            }
        }
        let c = it.node(format!("{tag}{safepoint}"), ins);
        self.trace.push(c);
        self.calls += 1;
        let n = self.calls;
        for r in (0..mach::REG_LIMIT).filter(|&r| r != ri.sp && r != ri.ctx) {
            let old = csr.contains(&r).then(|| self.get(it, r));
            let v = it.node(format!("reg{r}@{n}"), [c].into_iter().chain(old).collect());
            it.mark_if_terms(v, old.as_slice());
            self.regs.insert(r, v);
        }
        for (&(b, o), v) in &mut self.mem {
            let old = *v;
            *v = match root_words.get(&o) {
                Some((kind, w)) if b == sp => it.node(format!("{kind:?}{w}@{n}"), vec![c, old]),
                _ => it.node(format!("word{o}@{n}"), vec![c, b, old]),
            };
            it.mark_if_terms(*v, &[old]);
        }
        self.flags = None;
        Ok(())
    }

    /// `GrowStack { frame }`, before the frame is entered: `beamrt_grow_stack(ctx, frame)` between a save and a restore of
    /// every argument register. It lowers the stack limit and moves nothing, so `sp`, `ctx`, the argument registers and
    /// the callee-saved ones are what they were; every other register is a value of the call. Its inputs: all of those,
    /// and the pinned ones. A word written before it is not modelled.
    fn grow_stack(&mut self, it: &mut Interner, t: Target, frame: u32, framed: bool) -> Result<(), String> {
        if framed || !self.mem.is_empty() {
            return Err("GrowStack in a frame or after a store".into());
        }
        let ri = &mach::reg_info(t);
        let kept: BTreeSet<u8> = [ri.sp, ri.ctx].iter().chain(ri.args).chain(mach::csr_regs(t)).copied().collect();
        let ins = kept.iter().chain(&[ri.reds, ri.heap]).map(|&r| self.get(it, r)).collect();
        let c = it.node(format!("grow{frame}"), ins);
        self.trace.push(c);
        self.calls += 1;
        for r in (0..mach::REG_LIMIT).filter(|r| !kept.contains(r)) {
            let v = it.node(format!("reg{r}@{}", self.calls), vec![c]);
            self.regs.insert(r, v);
        }
        self.flags = None;
        Ok(())
    }
}

/// Every path of `f` from its entry, run symbolically. An error (the reason) when an op outside the modelled set is
/// met, a load or store may alias another slot, or the function has a loop or too many paths. The modelled set: moves,
/// `LeaSym`, loads, stores, ALU and compares, labels, jumps, frame enter / exit; the `Yield`, `Raise`, `MakeFun` and
/// `ApplyFun` runtime calls, `GrowStack` at the entry, the `CallBifDirect` thunk call with an immediate key, the
/// `ApplyMfaPacked` one; the terminators `Ret`, `TailJmpFunc`, `Trap` and, in a function without jump tables, `TailJmpInd`.
fn run_paths(f: &PhysMachFunction, t: Target, params: &[u32], it: &mut Interner) -> Result<BTreeMap<Vec<bool>, PathEnd>, String> {
    use beamc_core::mach::{AluOp, RtSym};
    let ri = &mach::reg_info(t);
    let csr = mach::csr_regs(t);
    // Which ALU ops write the flags: on x86-64 add/sub/and/or/xor do (imul leaves them
    // undefined); on AArch64 only add/sub (`adds`/`subs`), and/orr/eor/madd leave them.
    let alu_flags = |op: AluOp| -> Option<bool> {
        // Every target named: a new one is a compile error here, not a silent AArch64 model.
        let x86 = match t {
            Target::LinuxX86_64 => true,
            Target::LinuxAArch64 | Target::MacOSAArch64 => false,
        };
        match (x86, op) {
            (_, AluOp::Add | AluOp::Sub) => Some(true),
            (true, AluOp::Mul) => None,
            (true, AluOp::And | AluOp::Or | AluOp::Xor) => Some(true),
            (false, AluOp::And | AluOp::Or | AluOp::Xor | AluOp::Mul) => Some(false),
        }
    };
    let mut labels = BTreeMap::new();
    for (k, op) in f.ops.iter().enumerate() {
        if let MachOp::Label(l) = op {
            labels.insert(*l, k);
        }
    }
    type St = PathState;
    // The pointers read from `ctx.x_extra`, and the stack pointer inside each entered frame with the
    // one outside and the frame's size.
    let mut x_extra: BTreeSet<u32> = BTreeSet::new();
    let mut frames: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
    let mut out = BTreeMap::new();
    let mut work = vec![St { pc: 0, steps: 0, regs: BTreeMap::new(), mem: BTreeMap::new(), flags: None, trace: vec![], calls: 0, dec: vec![], loaded: BTreeSet::new() }];
    for &r in ri.args.iter().take(f.nparams as usize) {
        let v = it.node(format!("init{r}"), vec![]);
        it.terms.insert(v);
    }
    // The bound on the paths grows with the function, so that a wide `Switch` (one path per clause)
    // is run whole.
    let max_paths = f.ops.len().max(64);
    let pinned = [ri.sp, ri.ctx, ri.reds, ri.heap];
    while let Some(mut st) = work.pop() {
        if out.len() > max_paths {
            return Err("too many paths".into());
        }
        loop {
            // A path that runs more ops than there are has met one twice: a loop.
            if st.steps == f.ops.len() {
                return Err("a loop".into());
            }
            st.steps += 1;
            let get = |it: &mut Interner, st: &St, r: u8| -> u32 { st.get(it, r) };
            let op = f.ops.get(st.pc).ok_or("ran off the end")?.clone();
            let framed = frames.contains_key(&get(it, &st, ri.sp));
            match op {
                MachOp::Label(_) => {}
                MachOp::MovRR { dst, src } => {
                    let v = get(it, &st, src);
                    st.regs.insert(dst, v);
                }
                MachOp::MovRI { dst, imm } => {
                    let v = it.imm(imm);
                    st.regs.insert(dst, v);
                }
                // Writes `dst` only: no flags, no memory.
                MachOp::LeaSym { dst, sym } => {
                    let v = it.node(format!("sym{sym:?}"), vec![]);
                    if matches!(sym, SymRef::Literal(_)) {
                        it.terms.insert(v);
                    }
                    st.regs.insert(dst, v);
                }
                MachOp::Load { dst, base, off } | MachOp::Store { src: dst, base, off } => {
                    let b = get(it, &st, base);
                    // The current frame, the process context, its x_extra buffer and the heap with
                    // the literal area are four memories (R-RT-SEPARATED: the buffer is the lowest
                    // words of the stack reservation, under the stack guard). Any other pair of
                    // bases, and an overlap inside one: aliasing is not modelled.
                    //
                    // A load is in the heap when its base is computed from terms alone
                    // (`Interner::mark_if_terms`): the original's loads are of live objects, and a
                    // load only the mutant makes is refused by `loaded`. A store is never taken to
                    // be in the heap: with a word already written it stops the run; as the first one
                    // it is recorded, and a later load or store stops the run unless it has the same
                    // base, or is a load and the two bases are in different memories.
                    let (sp, ctx) = (get(it, &st, ri.sp), get(it, &st, ri.ctx));
                    let region = |n: u32| match n {
                        n if n == sp => Some(0),
                        n if n == ctx => Some(1),
                        n if x_extra.contains(&n) => Some(2),
                        n if matches!(op, MachOp::Load { .. }) && it.terms.contains(&n) => Some(3),
                        _ => None,
                    };
                    let apart = |kb: u32| matches!((region(kb), region(b)), (Some(x), Some(y)) if x != y);
                    if st.mem.keys().any(|&(kb, ko)| if kb == b { ko != off && (ko - off).abs() < 8 } else { !apart(kb) }) {
                        return Err("possible alias".into());
                    }
                    // A store into the frame but outside its content would change what `FrameExit`
                    // restores, the return address or a caller's frame: not modelled.
                    if let (MachOp::Store { .. }, true, Some(&(_, size))) = (&op, b == sp, frames.get(&sp)) {
                        if off < 0 || off + 8 > size as i32 - save_area(f, t) as i32 {
                            return Err("store outside the frame's content".into());
                        }
                    }
                    if matches!(op, MachOp::Load { .. }) {
                        if !matches!(region(b), Some(0..=2)) {
                            st.loaded.insert((b, off));
                        }
                        let v = match st.mem.get(&(b, off)) {
                            Some(v) => *v,
                            None => {
                                let v = it.node(format!("mem{off}@{}", st.calls), vec![b]);
                                if b == ctx && off == CTX_OFF_X_EXTRA {
                                    x_extra.insert(v);
                                }
                                let x_reg = b == ctx && (CTX_OFF_X_REGS..CTX_OFF_X_EXTRA).contains(&off);
                                if x_reg || x_extra.contains(&b) || it.terms.contains(&b) {
                                    it.terms.insert(v);
                                }
                                v
                            }
                        };
                        st.regs.insert(dst, v);
                    } else {
                        let v = get(it, &st, dst);
                        st.mem.insert((b, off), v);
                    }
                }
                MachOp::Lea { dst, base, off } => {
                    let b = get(it, &st, base);
                    let v = it.node(format!("lea{off}"), vec![b]);
                    it.mark_if_terms(v, &[b]);
                    st.regs.insert(dst, v);
                }
                MachOp::AluRR { op, dst, src } => {
                    let (a, b) = (get(it, &st, dst), get(it, &st, src));
                    let v = it.node(format!("{op:?}"), vec![a, b]);
                    it.mark_if_terms(v, &[a, b]);
                    st.regs.insert(dst, v);
                    match alu_flags(op) {
                        Some(true) => st.flags = Some(v),
                        Some(false) => {}
                        None => st.flags = None,
                    }
                }
                MachOp::AluRI { op, dst, imm } => {
                    let a = get(it, &st, dst);
                    let v = it.node(format!("{op:?}{imm}"), vec![a]);
                    it.mark_if_terms(v, &[a]);
                    st.regs.insert(dst, v);
                    match alu_flags(op) {
                        Some(true) => st.flags = Some(v),
                        Some(false) => {}
                        None => st.flags = None,
                    }
                }
                MachOp::CmpRR { a, b } => {
                    let (x, y) = (get(it, &st, a), get(it, &st, b));
                    st.flags = Some(it.node("cmp".into(), vec![x, y]));
                }
                MachOp::CmpRI { a, imm } => {
                    let x = get(it, &st, a);
                    st.flags = Some(it.node(format!("cmp{imm}"), vec![x]));
                }
                MachOp::SetCC { cond, dst } => {
                    let fl = st.flags.ok_or("no flags")?;
                    let v = it.node(format!("set{cond:?}"), vec![fl]);
                    st.regs.insert(dst, v);
                }
                MachOp::FrameEnter { frame } | MachOp::FrameExit { frame } => {
                    let sp = get(it, &st, ri.sp);
                    let v = match (&op, frames.get(&sp)) {
                        (MachOp::FrameEnter { .. }, _) => {
                            let v = it.node(format!("enter{frame}"), vec![sp]);
                            frames.insert(v, (sp, frame));
                            v
                        }
                        // The frame is left: the stack pointer is what it was, and the frame's
                        // words are below it, where nothing reads them again (none is in the save
                        // area, which `FrameExit` does read: a store there stops the run). (The callee-saved
                        // registers `FrameExit` restores keep their inner values here: two runs
                        // that differ there are called different, never the reverse.)
                        (_, Some(&(outer, size))) if size == frame => {
                            st.mem.retain(|&(b, o), _| !(b == sp && o >= 0 && o + 8 <= size as i32));
                            outer
                        }
                        _ => it.node(format!("exit{frame}"), vec![sp]),
                    };
                    st.regs.insert(ri.sp, v);
                    // x86-64 adjusts rsp with sub/add, which write the flags: not modelled.
                    st.flags = None;
                }
                MachOp::Jmp { label } => {
                    st.pc = *labels.get(&label).ok_or("no label")?;
                    continue;
                }
                MachOp::Jcc { cond, label } => {
                    let fl = st.flags.ok_or("no flags")?;
                    let c = it.node(format!("jcc{cond:?}"), vec![fl]);
                    st.trace.push(c);
                    let mut taken = st.clone();
                    taken.pc = *labels.get(&label).ok_or("no label")?;
                    taken.dec.push(true);
                    work.push(taken);
                    st.dec.push(false);
                }
                MachOp::CallRt { sym: RtSym::Yield, safepoint } => {
                    st.runtime_call(it, f, t, ("yield", safepoint), &ri.args[..1], framed)?;
                }
                // `Raise(ctx, class, reason)`.
                MachOp::CallRt { sym: RtSym::Raise, safepoint } => {
                    st.runtime_call(it, f, t, ("raise", safepoint), &ri.args[..3], framed)?;
                }
                // `MakeFun(ctx, entry, arity - nfree, nfree)`. The captured terms are the ctx x slots: words written
                // through another base than `sp`, all of which `runtime_call` takes as inputs.
                // The context is implicit here and in `ApplyFun` (`mach::rt_uses_implicit_ctx`): `A(0)` is an input the
                // call does not have, which can only make two paths differ.
                MachOp::CallRt { sym: RtSym::MakeFun, safepoint } => {
                    st.runtime_call(it, f, t, ("makefun", safepoint), &ri.args[..4], framed)?;
                }
                // `ApplyFun(ctx, fun, nargs)`, the arguments in the ctx x slots likewise. Its result is the entry
                // to jump to, or 0.
                MachOp::CallRt { sym: RtSym::ApplyFun, safepoint } => {
                    st.runtime_call(it, f, t, ("applyfun", safepoint), &ri.args[..3], framed)?;
                }
                MachOp::GrowStack { frame } => st.grow_stack(it, t, frame, framed)?,
                // `ApplyMfaPacked`: the packed name in `A(1)`, the arguments in the ctx x slots, the context as for
                // `CallBifDirect`. Its result is as `ApplyFun`'s.
                MachOp::CallFunc { func, safepoint }
                    if native_thunk_symbol(func) == Some("beamrt_apply_mfa_packed_thunk") =>
                {
                    let from = usize::from(t == Target::LinuxX86_64);
                    st.runtime_call(it, f, t, ("mfapacked", safepoint), &ri.args[from..2], framed)?;
                }
                // `CallBifDirect` (`beamrt_call_bif_direct`): reads `A(1)`, the direct key, and
                // `A(2 + i)` for the arity its registry row gives (`direct_bif::split_key`,
                // `MFAS`) and the context (implicit on x86-64, `A(0)` on AArch64, as the matcher's
                // `Sync::BifDirect` asks).
                MachOp::CallFunc { func, safepoint }
                    if native_thunk_symbol(func) == Some("beamrt_call_bif_direct") =>
                {
                    let key = get(it, &st, ri.args[1]);
                    let w = it.imm_of(key).ok_or("CallBifDirect without an immediate key")?;
                    let (_, id) = direct_bif::split_key(u32::try_from(w).map_err(|_| "key above u32")?);
                    let arity = direct_bif::MFAS.get(id).ok_or("key outside the registry")?.2 as usize;
                    let mut reads = ri.args.get(1..2 + arity).ok_or("more arguments than registers")?.to_vec();
                    if t != Target::LinuxX86_64 {
                        reads.push(ri.args[0]);
                    }
                    st.runtime_call(it, f, t, ("bifdirect", safepoint), &reads, framed)?;
                }
                // A jump table's dispatch reads `s0` too and goes on at a label of the function: not modelled.
                MachOp::TailJmpInd { .. } if !f.jump_tables.is_empty() => return Err("TailJmpInd with a jump table".into()),
                MachOp::Ret | MachOp::TailJmpFunc { .. } | MachOp::TailJmpInd { .. } | MachOp::Trap => {
                    // At `Trap` every register counts (what reads it is not modelled).
                    let mut seen: Vec<u8> = Vec::new();
                    match op {
                        MachOp::Ret => seen.extend(ri.rets.iter().take(f.nrets as usize)),
                        // The callee reads its own parameters (all argument registers when its
                        // parameter count is not known).
                        MachOp::TailJmpFunc { func } => {
                            let n = params.get(func as usize).map_or(ri.args.len(), |&n| n as usize);
                            seen.extend(ri.args.iter().take(n));
                        }
                        // The target is an x-entry: it takes its arguments from the ctx x slots (`mem`).
                        MachOp::TailJmpInd { reg } => seen.push(reg),
                        _ => seen.extend(0..mach::REG_LIMIT),
                    }
                    // The return address: in a register on AArch64 (on x86-64 a word above `sp`).
                    if t != Target::LinuxX86_64 {
                        seen.push(A64_LR);
                    }
                    seen.extend(csr.iter());
                    seen.extend(pinned.iter());
                    seen.sort();
                    seen.dedup();
                    let regs = seen.iter().map(|&r| (r, get(it, &st, r))).collect();
                    let mem = st.mem.iter().map(|(k, v)| (*k, *v)).collect();
                    out.insert(st.dec.clone(), ((op, regs, mem, st.trace.clone()), st.loaded.clone()));
                    break;
                }
                MachOp::CallRt { sym, .. } => return Err(format!("no model of CallRt {sym:?}")),
                other => return Err(format!("no model of {}", op_name(&other))),
            }
            st.pc += 1;
        }
    }
    Ok(out)
}

/// Whether `f` and `g` do the same on every path: each runs symbolically from its entry over the
/// whole function (`run_paths`), the two give the same paths, and each path ends with the same
/// op, the same values in the registers the next code can read (at `Ret` the `nrets` returns, at
/// `TailJmpFunc` the callee's argument registers, at `TailJmpInd` the target, then the callee-saved and pinned ones; at `Trap`
/// all), the same memory
/// and the same trace of branch conditions and runtime-call inputs, and `g` loads no address that may
/// be bad and that `f` does not load.
fn same_paths(f: &PhysMachFunction, g: &PhysMachFunction, t: Target, params: &[u32]) -> bool {
    let mut it = Interner::default();
    match (run_paths(f, t, params, &mut it), run_paths(g, t, params, &mut it)) {
        (Ok(a), Ok(b)) => {
            let differs = || {
                if a.keys().ne(b.keys()) {
                    return Some("paths");
                }
                a.values().zip(b.values()).find_map(|((x, xl), (y, yl))| {
                    [(x.0 != y.0, "end op"), (x.1 != y.1, "registers"), (x.2 != y.2, "memory"), (x.3 != y.3, "trace"), (!yl.is_subset(xl), "loads")]
                        .into_iter()
                        .find_map(|(d, why)| d.then_some(why))
                })
            };
            let why = differs();
            if let (Some(why), Some(_)) = (why, std::env::var_os("SF_PATHS_WHY")) {
                eprintln!("paths: differ in {why}");
            }
            why.is_none()
        }
        (a, b) => {
            if std::env::var_os("SF_PATHS_WHY").is_some() {
                eprintln!("paths: {:?} / {:?}", a.err(), b.err());
            }
            false
        }
    }
}

/// `Some(rule)` when the mutant provably behaves as the original (see the module comment).
/// `params[i]`: the parameter count of function `i` of the program (`TailJmpFunc` callees).
fn equivalent(f: &PhysMachFunction, g: &PhysMachFunction, j: usize, kind: &str, t: Target, params: &[u32]) -> Option<&'static str> {
    let ri = mach::reg_info(t);
    let ops = &f.ops;
    if kind == "delete.Trap"
        && j > 0
        && matches!(
            ops[j - 1],
            MachOp::Ret | MachOp::Jmp { .. } | MachOp::TailJmpInd { .. } | MachOp::TailJmpFunc { .. } | MachOp::Trap
        )
    {
        return Some("unreachable trap deleted");
    }
    if g_is_moves(kind) && same_segment(f, g, j, &ri) {
        return Some("same effect (straight-line moves run symbolically)");
    }
    if g_is_moves(kind) && same_paths(f, g, t, params) {
        return Some("same effect on every path (whole function run symbolically)");
    }
    None
}

/// Why nothing is known of an accepted mutant that `equivalent` does not prove the same: `same_paths` was asked about it (the
/// kind) and cannot run the original. `None`: it is an escape.
fn undecided(f: &PhysMachFunction, kind: &str, t: Target, params: &[u32]) -> Option<String> {
    if g_is_moves(kind) { run_paths(f, t, params, &mut Interner::default()).err() } else { None }
}

fn verdict_class(v: &LinearVerdict) -> String {
    match v {
        LinearVerdict::Accepted(_) => "accepted".into(),
        LinearVerdict::Uncovered(w) => format!("uncovered:{w}"),
        LinearVerdict::Mismatch { why, .. } => format!("mismatch:{why}"),
    }
}

fn writes_reg(op: &MachOp, r: u8) -> bool {
    match op {
        MachOp::MovRR { dst, .. }
        | MachOp::MovRI { dst, .. }
        | MachOp::Load { dst, .. }
        | MachOp::Lea { dst, .. }
        | MachOp::AluRR { dst, .. }
        | MachOp::AluRI { dst, .. }
        | MachOp::Shift { dst, .. }
        | MachOp::SetCC { dst, .. }
        | MachOp::LoadIdx { dst, .. } => *dst == r,
        _ => false,
    }
}

fn fname(low: &LowProgram, i: usize) -> String {
    let f = &low.functions[i].ssa;
    format!(
        "{}:{}/{}",
        low.atom_table[f.mod_atom as usize], low.atom_table[f.fun_atom as usize], f.arity
    )
}

fn esc(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn main() {
    let mut files = Vec::new();
    let mut targets = Vec::new();
    let mut escapes_path: Option<String> = None;
    let mut ask_rejected = false;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--target" => targets.push(parse_target(&args.next().unwrap_or_default())),
            "--escapes" => escapes_path = args.next(),
            "--rejected-equivalent" => ask_rejected = true,
            _ => files.push(a),
        }
    }
    if files.is_empty() {
        fail("no .beam files given".into());
    }
    if targets.is_empty() {
        targets = vec![Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64];
    }
    let raw: Vec<Vec<u8>> = files
        .iter()
        .map(|p| std::fs::read(p).unwrap_or_else(|e| fail(format!("read {p}: {e}"))))
        .collect();
    let raws: Vec<&[u8]> = raw.iter().map(|r| r.as_slice()).collect();
    let mut esc_out = escapes_path.map(|p| {
        let mut w = std::io::BufWriter::new(
            std::fs::File::create(&p).unwrap_or_else(|e| fail(format!("create {p}: {e}"))),
        );
        let _ = writeln!(w, "target\tverdict\tkind\tfunction\top\toriginal\tmutant\tcontext");
        w
    });
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4).min(16);
    for target in targets {
        let t0 = std::time::Instant::now();
        let sel = selected_program(&raws, target, |beam, ssa| {
            beamc_oracle::analyze_program_for(beam, ssa, target)
        })
        .unwrap_or_else(|e| fail(format!("{}: front end or selection rejects the program ({}): {}", label(target), e.stage, e.message)));
        let (low, mprog, mctx) = (&sel.low, &sel.mach, &sel.match_ctx);
        // `TailJmpFunc { func }` names a function by its index (its `FuncId`).
        let params: Vec<u32> = mprog.functions.iter().map(|m| m.nparams).collect();
        assert!(mprog.functions.iter().enumerate().all(|(i, m)| m.id.0 as usize == i), "function ids are their indices");
        let n = low.functions.len();
        let accepted: Vec<usize> = (0..n)
            .filter(|&i| linear_check(low, i, target, &mprog.functions[i], mctx).accepted())
            .collect();
        // Exhaustive single-op mutants of every accepted function, on `threads` workers.
        // (kind, accepted, equivalence rule, why it is undecided, detail of an accepted mutant)
        type Row = (String, bool, Option<&'static str>, Option<String>, Option<String>);
        let rows: Vec<Row> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..threads)
                .map(|w| {
                    let accepted = &accepted;
                    let params = &params;
                    s.spawn(move || {
                        let mut rows: Vec<Row> = Vec::new();
                        for &fi in accepted.iter().skip(w).step_by(threads) {
                            let f = &mprog.functions[fi];
                            for j in 0..f.ops.len() {
                                for (kind, g) in mutants(f, j, target) {
                                    let v = linear_check(low, fi, target, &g, mctx);
                                    let escaped = v.accepted();
                                    let rule = if escaped || ask_rejected { equivalent(f, &g, j, &kind, target, params) } else { None };
                                    let unknown = if escaped && rule.is_none() { undecided(f, &kind, target, params) } else { None };
                                    let detail = (escaped || rule.is_some()).then(|| {
                                        let lo = j.saturating_sub(3);
                                        let hi = (j + 4).min(f.ops.len());
                                        let ctx: Vec<String> =
                                            (lo..hi).map(|k| format!("{k}:{:?}", f.ops[k])).collect();
                                        format!(
                                            "{}\t{}\t{}\t{:?}\t{:?}\t{}",
                                            kind,
                                            fname(low, fi),
                                            j,
                                            f.ops[j],
                                            g.ops.get(j),
                                            ctx.join(" | ")
                                        )
                                    });
                                    rows.push((kind, escaped, rule, unknown, detail));
                                }
                            }
                        }
                        rows
                    })
                })
                .collect();
            hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        // kind -> (mutants, equivalent, escapes, undecided)
        let mut kinds: BTreeMap<String, (u64, u64, u64, u64)> = BTreeMap::new();
        let mut reasons: BTreeMap<String, u64> = BTreeMap::new();
        let mut rules: BTreeMap<&str, u64> = BTreeMap::new();
        let (mut escapes, mut equiv, mut rejected_equiv, mut unknown_n) = (0u64, 0u64, 0u64, 0u64);
        for (kind, accepted_m, rule, unknown, detail) in &rows {
            let e = kinds.entry(kind.clone()).or_default();
            e.0 += 1;
            if *accepted_m {
                match (rule, unknown) {
                    (Some(r), _) => {
                        e.1 += 1;
                        equiv += 1;
                        *rules.entry(r).or_default() += 1;
                    }
                    (None, Some(why)) => {
                        e.3 += 1;
                        unknown_n += 1;
                        *reasons.entry(why.clone()).or_default() += 1;
                    }
                    (None, None) => {
                        e.2 += 1;
                        escapes += 1;
                    }
                }
                if let (Some(w), Some(d)) = (esc_out.as_mut(), detail) {
                    let verdict = match (rule, unknown) {
                        (Some(r), _) => r.to_string(),
                        (None, Some(why)) => format!("UNDECIDED: {why}"),
                        (None, None) => "ESCAPE".into(),
                    };
                    let _ = writeln!(w, "{}\t{verdict}\t{d}", label(target));
                }
            } else if let Some(r) = rule {
                rejected_equiv += 1;
                if let (Some(w), Some(d)) = (esc_out.as_mut(), detail) {
                    let _ = writeln!(w, "{}\trejected, {r}\t{d}", label(target));
                }
            }
        }
        // Ops of accepted functions with no operand mutation (only delete / swap): the coverage
        // gap of `mutants`, by op name.
        let mut no_operand: BTreeMap<String, u64> = BTreeMap::new();
        for &fi in &accepted {
            let f = &mprog.functions[fi];
            for j in 0..f.ops.len() {
                if matches!(f.ops[j], MachOp::Label(_)) {
                    continue;
                }
                let name = op_name(&f.ops[j]);
                let has = mutants(f, j, target)
                    .iter()
                    .any(|(k, _)| k.starts_with(&format!("{name}.")));
                if !has {
                    *no_operand.entry(name).or_default() += 1;
                }
            }
        }
        let mut bodies = std::collections::BTreeSet::new();
        for &fi in &accepted {
            let b = format!("{:?}", mprog.functions[fi].ops);
            let norm: String = b
                .split([',', '}'])
                .map(|p| if p.contains("imm:") || p.contains("func:") { "_" } else { p })
                .collect::<Vec<_>>()
                .join(",");
            bodies.insert(norm);
        }
        // The jump-table index write deleted, in every function with a dense jump table.
        let s0 = mach::reg_info(target).s0;
        let mut jt_fns = 0u64;
        let mut jt_orig: BTreeMap<String, u64> = BTreeMap::new();
        let mut jt_mut: BTreeMap<String, u64> = BTreeMap::new();
        let mut jt_nowrite = 0u64;
        for (fi, f) in mprog.functions.iter().enumerate() {
            let Some(jt) = f.jump_tables.iter().find(|t| t.kind == SwitchTableKind::Dense) else {
                continue;
            };
            jt_fns += 1;
            *jt_orig
                .entry(verdict_class(&linear_check(low, fi, target, f, mctx)))
                .or_default() += 1;
            let Some(d) = f.ops.iter().position(|o| *o == MachOp::Label(jt.dispatch)) else {
                jt_nowrite += 1;
                continue;
            };
            let Some(w) = (0..d).rev().find(|&k| writes_reg(&f.ops[k], s0)) else {
                jt_nowrite += 1;
                continue;
            };
            let mut g = f.clone();
            g.ops.remove(w);
            *jt_mut
                .entry(verdict_class(&linear_check(low, fi, target, &g, mctx)))
                .or_default() += 1;
        }
        let map_json = |m: &BTreeMap<String, u64>| {
            let v: Vec<String> = m.iter().map(|(k, n)| format!("\"{}\":{}", esc(k), n)).collect();
            format!("{{{}}}", v.join(","))
        };
        let mut j = String::new();
        let _ = write!(
            j,
            "{{\"target\":\"{}\",\"functions\":{},\"accepted\":{},\"distinct_bodies\":{},\"mutants\":{},\"rejected\":{},\"equivalent\":{},\"escapes\":{},\"undecided\":{},\"undecided_by_reason\":{},{}\"equivalent_by_rule\":{},\"by_kind\":{{",
            label(target),
            n,
            accepted.len(),
            bodies.len(),
            rows.len(),
            rows.len() as u64 - escapes - equiv - unknown_n,
            equiv,
            escapes,
            unknown_n,
            map_json(&reasons),
            if ask_rejected { format!("\"rejected_equivalent\":{rejected_equiv},") } else { String::new() },
            map_json(&rules.iter().map(|(k, v)| (k.to_string(), *v)).collect())
        );
        let kv: Vec<String> = kinds
            .iter()
            .map(|(k, (t, q, e, u))| {
                format!("\"{}\":{{\"mutants\":{},\"equivalent\":{},\"escapes\":{},\"undecided\":{}}}", esc(k), t, q, e, u)
            })
            .collect();
        j.push_str(&kv.join(","));
        let _ = write!(
            j,
            "}},\"ops_without_operand_mutants\":{},\"jump_table_index_delete\":{{\"functions\":{},\"original\":{},\"mutant\":{},\"no_index_write\":{}}},\"seconds\":{:.1}}}",
            map_json(&no_operand),
            jt_fns,
            map_json(&jt_orig),
            map_json(&jt_mut),
            jt_nowrite,
            t0.elapsed().as_secs_f64()
        );
        println!("{j}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::abi::StackMapRoot;

    fn func(ops: Vec<MachOp>, nrets: u32) -> PhysMachFunction {
        PhysMachFunction {
            id: beamc_core::ssa::FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 0,
            nparams: 0,
            nrets,
            frame_size: 0,
            saved_csr_mask: 0,
            num_labels: 0,
            ops,
            jump_tables: Vec::new(),
            safepoints: vec![mach::MachSafepoint { line: 0, roots: Vec::new() }],
            regalloc: beamc_core::witness::FuncRegAllocWitness {
                func: beamc_core::ssa::FuncId(0),
                frame_size: 0,
                assignments: Vec::new(),
            },
            regalloc_source: mach::RegAllocSource::Baseline,
            prims: Vec::new(),
        }
    }

    fn mv(dst: u8, src: u8) -> MachOp {
        MachOp::MovRR { dst, src }
    }

    const T: Target = Target::LinuxX86_64;
    const PATHS: Option<&str> = Some("same effect on every path (whole function run symbolically)");

    fn slot(kind: GcRootKind, off: i16) -> StackMapRoot {
        StackMapRoot { loc_kind: GcLocKind::StackSlot, root_kind: kind, reg_or_slot: off }
    }

    /// `func` whose only safepoint has these roots.
    fn func_at(ops: Vec<MachOp>, nrets: u32, roots: Vec<StackMapRoot>) -> PhysMachFunction {
        PhysMachFunction { safepoints: vec![mach::MachSafepoint { line: 0, roots }], ..func(ops, nrets) }
    }

    fn deleted(f: &PhysMachFunction, j: usize) -> PhysMachFunction {
        let mut g = f.clone();
        g.ops.remove(j);
        g
    }

    fn replaced(f: &PhysMachFunction, j: usize, op: MachOp) -> PhysMachFunction {
        let mut g = f.clone();
        g.ops[j] = op;
        g
    }

    /// The rule says "same" only where the caller cannot tell.
    #[test]
    fn same_segment_decides_by_what_the_caller_sees() {
        // rax = rdi; rcx = rsi; rax = rcx; ret   (returns rsi; the first move is dead)
        let f = func(vec![mv(0, 7), mv(1, 6), mv(0, 1), MachOp::Ret], 1);
        let del = |j: usize| {
            let mut g = f.clone();
            g.ops.remove(j);
            g
        };
        assert_eq!(equivalent(&f, &del(0), 0, "delete.MovRR", T, &[]), Some("same effect (straight-line moves run symbolically)"));
        // Deleting the move the result depends on, or swapping the two that depend on each
        // other, changes the result.
        assert_eq!(equivalent(&f, &del(1), 1, "delete.MovRR", T, &[]), None);
        let mut sw = f.clone();
        sw.ops.swap(1, 2);
        assert_eq!(equivalent(&f, &sw, 1, "swap.MovRR.MovRR", T, &[]), None);
        // With two results (rax, rdx), a write to rdx is visible; to rcx is not.
        let f2 = func(vec![mv(2, 7), mv(1, 6), MachOp::Ret], 2);
        let mut g2 = f2.clone();
        g2.ops.remove(0);
        assert_eq!(equivalent(&f2, &g2, 0, "delete.MovRR", T, &[]), None);
        let mut g3 = f2.clone();
        g3.ops.remove(1);
        assert!(equivalent(&f2, &g3, 1, "delete.MovRR", T, &[]).is_some());
        // A callee-saved register (rbx) is visible at Ret.
        let f4 = func(vec![mv(3, 7), MachOp::Ret], 1);
        let mut g4 = f4.clone();
        g4.ops.remove(0);
        assert_eq!(equivalent(&f4, &g4, 0, "delete.MovRR", T, &[]), None);
        // Before anything but Ret, every register counts.
        let f5 = func(vec![mv(1, 6), MachOp::Trap], 1);
        let mut g5 = f5.clone();
        g5.ops.remove(0);
        assert_eq!(equivalent(&f5, &g5, 0, "delete.MovRR", T, &[]), None);
    }

    #[test]
    fn stores_commute_only_when_disjoint() {
        let st = |src: u8, off: i32| MachOp::Store { src, base: 4, off };
        let f = func(vec![st(0, 0), st(1, 8), MachOp::Ret], 1);
        let mut g = f.clone();
        g.ops.swap(0, 1);
        assert!(equivalent(&f, &g, 0, "swap.Store.Store", T, &[]).is_some());
        let f = func(vec![st(0, 0), st(1, 4), MachOp::Ret], 1);
        let mut g = f.clone();
        g.ops.swap(0, 1);
        assert_eq!(equivalent(&f, &g, 0, "swap.Store.Store", T, &[]), None);
        let f = func(vec![st(0, 0), MachOp::Ret], 1);
        let mut g = f.clone();
        g.ops.remove(0);
        assert_eq!(equivalent(&f, &g, 0, "delete.Store", T, &[]), None);
    }

    #[test]
    fn loads_commute_only_when_independent() {
        let ld = |dst: u8, base: u8, off: i32| MachOp::Load { dst, base, off };
        let st = |src: u8, off: i32| MachOp::Store { src, base: 4, off };
        let swapped = |f: &PhysMachFunction, j: usize| {
            let mut g = f.clone();
            g.ops.swap(j, j + 1);
            g
        };
        let rule = Some("same effect (straight-line moves run symbolically)");
        // Two reloads from the frame after a yield, then a jump: independent, same effect.
        let f = func(vec![ld(0, 4, 0), ld(1, 4, 8), MachOp::Trap], 1);
        assert_eq!(equivalent(&f, &swapped(&f, 0), 0, "swap.Load.Load", T, &[]), rule);
        // Same destination: the last one wins, so the swap changes it.
        let f = func(vec![ld(0, 4, 0), ld(0, 4, 8), MachOp::Trap], 1);
        assert_eq!(equivalent(&f, &swapped(&f, 0), 0, "swap.Load.Load", T, &[]), None);
        // The second load's base is the first one's destination.
        let f = func(vec![ld(5, 4, 0), ld(1, 5, 8), MachOp::Trap], 1);
        assert_eq!(equivalent(&f, &swapped(&f, 0), 0, "swap.Load.Load", T, &[]), None);
        // A load and a store to the same slot do not commute.
        let f = func(vec![st(0, 0), ld(1, 4, 0), MachOp::Trap], 1);
        assert_eq!(equivalent(&f, &swapped(&f, 0), 0, "swap.Store.Load", T, &[]), None);
        // Reordered disjoint stores around a load: the load sees another memory.
        let f = func(vec![st(0, 0), ld(1, 4, 0), st(2, 8), MachOp::Trap], 1);
        let mut g = f.clone();
        g.ops.swap(0, 2);
        assert_eq!(equivalent(&f, &g, 0, "swap.Store.Store", T, &[]), None);
        // A changed offset reads another slot.
        let f = func(vec![ld(0, 4, 0), MachOp::Trap], 1);
        let mut g = f.clone();
        g.ops[0] = ld(0, 4, 8);
        assert_eq!(equivalent(&f, &g, 0, "Load.off", T, &[]), None);
    }

    /// The two OTP shapes the straight-line rule cannot decide: a dead entry move
    /// (`encode_null/2`, whose first argument is unused) and a yield save of a register that holds
    /// a copy of another (`ssh_channel:start/5`); and the mutants of the same functions that do
    /// change what the callee gets.
    #[test]
    fn whole_function_paths_decide_dead_moves_and_copies() {
        use beamc_core::mach::{AluOp, Cond, RtSym};
        let paths = Some("same effect on every path (whole function run symbolically)");
        let st = |src: u8, off: i32| MachOp::Store { src, base: 4, off };
        let ld = |dst: u8, off: i32| MachOp::Load { dst, base: 4, off };
        let reds = MachOp::AluRI { op: AluOp::Sub, dst: 14, imm: 1 };
        let jle = MachOp::Jcc { cond: Cond::Le, label: 5 };
        let yld = MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 };
        // encode_null/2: r0 = rdi is dead (r0 is overwritten before the tail call and not saved).
        let f = func(vec![
            MachOp::FrameEnter { frame: 8 }, mv(0, 7), mv(1, 6), reds.clone(), jle.clone(), MachOp::Label(6),
            mv(0, 1), mv(7, 0), MachOp::MovRI { dst: 6, imm: 27 }, MachOp::MovRI { dst: 2, imm: 15 },
            MachOp::FrameExit { frame: 8 }, MachOp::TailJmpFunc { func: 1 }, MachOp::Trap, MachOp::Label(5),
            st(1, 0), mv(7, 15), yld.clone(), ld(1, 0), MachOp::Jmp { label: 6 },
        ], 1);
        let del = |f: &PhysMachFunction, j: usize| {
            let mut g = f.clone();
            g.ops.remove(j);
            g
        };
        assert_eq!(equivalent(&f, &del(&f, 1), 1, "delete.MovRR", T, &[]), paths);
        // Deleting r1 = rsi changes the callee's first argument.
        assert_eq!(equivalent(&f, &del(&f, 2), 2, "delete.MovRR", T, &[]), None);
        // Saving another register across the yield changes it on the slow path.
        let mut g = f.clone();
        g.ops[14] = st(2, 0);
        assert_eq!(equivalent(&f, &g, 14, "Store.src", T, &[]), None);
        // rsi is the callee's second argument: dead for a one-parameter callee, not otherwise.
        assert_eq!(equivalent(&f, &del(&f, 8), 8, "delete.MovRI", T, &[0, 3]), None);
        assert_eq!(equivalent(&f, &del(&f, 8), 8, "delete.MovRI", T, &[0, 1]), paths);
        // ssh_channel:start/5 (reduced): r7 = r8 on entry, so saving r8 for r7 is the same.
        let f = func(vec![
            MachOp::FrameEnter { frame: 40 }, mv(0, 7), mv(7, 8), reds, jle, MachOp::Label(6), mv(8, 7), mv(7, 0),
            MachOp::FrameExit { frame: 40 }, MachOp::TailJmpFunc { func: 1 }, MachOp::Trap, MachOp::Label(5),
            st(0, 0), st(7, 32), mv(7, 15), yld, ld(0, 0), ld(7, 32), MachOp::Jmp { label: 6 },
        ], 1);
        let mut g = f.clone();
        g.ops[13] = st(8, 32);
        assert_eq!(equivalent(&f, &g, 13, "Store.src", T, &[]), paths);
        let mut g = f.clone();
        g.ops[13] = st(9, 32);
        assert_eq!(equivalent(&f, &g, 13, "Store.src", T, &[]), None);
    }

    /// A caller-saved register does not hold after a runtime call what it held before: deleting the
    /// reload after a yield is not equivalent, though the slot holds the value the register held
    /// (`ct_logs:get_ts_html_wrapper/5`: the reload right after the yield, E's control).
    #[test]
    fn a_reload_after_a_runtime_call_is_needed() {
        use beamc_core::mach::RtSym;
        let yld = MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 };
        for t in [T, Target::LinuxAArch64] {
            let ri = mach::reg_info(t);
            let st = |src: u8, off: i32| MachOp::Store { src, base: ri.sp, off };
            let ld = |dst: u8, off: i32| MachOp::Load { dst, base: ri.sp, off };
            let (a, b) = (ri.args[0], ri.args[1]);
            for roots in [vec![], vec![slot(GcRootKind::TaggedTerm, 0), slot(GcRootKind::TaggedTerm, 8)]] {
                // both arguments saved, the yield, both reloaded, a tail call with both
                let f = func_at(vec![
                    MachOp::FrameEnter { frame: 32 }, st(a, 0), st(b, 8), yld.clone(), ld(a, 0), ld(b, 8),
                    MachOp::FrameExit { frame: 32 }, MachOp::TailJmpFunc { func: 1 }, MachOp::Trap,
                ], 1, roots);
                assert_eq!(equivalent(&f, &deleted(&f, 4), 4, "delete.Load", t, &[0, 2]), None);
                assert_eq!(equivalent(&f, &deleted(&f, 5), 5, "delete.Load", t, &[0, 2]), None);
                // the callee reads one parameter: the second reload is dead
                assert_eq!(equivalent(&f, &deleted(&f, 5), 5, "delete.Load", t, &[0, 1]), PATHS);
                // the two reloads in the other order
                let mut g = f.clone();
                g.ops.swap(4, 5);
                assert!(equivalent(&f, &g, 4, "swap.Load.Load", t, &[0, 2]).is_some());
            }
        }
    }

    /// After a collection a root slot and a slot that is no root differ though they held one term;
    /// two root slots that held one term do not.
    #[test]
    fn only_root_slots_are_moved_by_a_runtime_call() {
        use beamc_core::mach::RtSym;
        let st = |src: u8, off: i32| MachOp::Store { src, base: 4, off };
        let ld = |dst: u8, off: i32| MachOp::Load { dst, base: 4, off };
        let term = |off| slot(GcRootKind::TaggedTerm, off);
        let ops = vec![
            MachOp::FrameEnter { frame: 16 }, st(7, 0), st(7, 8), MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
            ld(7, 0), MachOp::FrameExit { frame: 16 }, MachOp::TailJmpFunc { func: 1 }, MachOp::Trap,
        ];
        let other = |f: &PhysMachFunction| equivalent(f, &replaced(f, 4, ld(7, 8)), 4, "Load.off", T, &[0, 1]);
        assert_eq!(other(&func_at(ops.clone(), 1, vec![term(0), term(8)])), PATHS);
        assert_eq!(other(&func_at(ops.clone(), 1, vec![term(0)])), None);
        assert_eq!(other(&func_at(ops.clone(), 1, vec![])), None);
        assert_eq!(other(&func_at(ops.clone(), 1, vec![term(0), slot(GcRootKind::RawHeapPtr, 8)])), None);
        // The collector reads the roots and no other word of the frame: a store to a slot that is no
        // root and is never loaded is dead, a store to a root slot is not.
        let f = func_at(ops.clone(), 1, vec![term(0)]);
        assert_eq!(equivalent(&f, &deleted(&f, 2), 2, "delete.Store", T, &[0, 1]), PATHS);
        let f = func_at(ops, 1, vec![term(0), term(8)]);
        assert_eq!(equivalent(&f, &deleted(&f, 2), 2, "delete.Store", T, &[0, 1]), None);
        // A match base is four words, each read by the collector.
        let f = func_at(vec![
            MachOp::FrameEnter { frame: 32 }, st(7, 24), MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
            MachOp::FrameExit { frame: 32 }, MachOp::TailJmpFunc { func: 1 }, MachOp::Trap,
        ], 1, vec![slot(GcRootKind::BinaryMatchBase, 0)]);
        assert_eq!(equivalent(&f, &deleted(&f, 1), 1, "delete.Store", T, &[0, 0]), None);
        // A callee-saved root register is read by the collector.
        let rbx = StackMapRoot { loc_kind: GcLocKind::PhysReg, root_kind: GcRootKind::TaggedTerm, reg_or_slot: 0 };
        let ops = vec![mv(3, 7), MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 }, MachOp::MovRI { dst: 3, imm: 0 }, MachOp::Ret];
        let f = func_at(ops.clone(), 0, vec![rbx]);
        assert_eq!(equivalent(&f, &deleted(&f, 0), 0, "delete.MovRR", T, &[]), None);
        let f = func_at(ops, 0, vec![]);
        assert_eq!(equivalent(&f, &deleted(&f, 0), 0, "delete.MovRR", T, &[]), PATHS);
    }

    /// A dead load through another base may fault, so it is not the original's dead load
    /// (`raw_file_io_delayed:sendfile/8`: `ctx.x1` loaded and overwritten); without the load, or
    /// from another context word, nothing changes.
    #[test]
    fn a_dead_load_through_another_base_can_fault() {
        let ld = |base: u8, off: i32| MachOp::Load { dst: 0, base, off };
        for sep in [MachOp::MovRI { dst: 1, imm: 1 }, MachOp::Label(1)] {
            // rax = [r15+112] (dead); ...; rax = 5; ret, in one segment and across a label
            let f = func(vec![ld(15, 112), sep, MachOp::MovRI { dst: 0, imm: 5 }, MachOp::Ret], 1);
            assert_eq!(equivalent(&f, &replaced(&f, 0, ld(0, 112)), 0, "Load.base", T, &[]), None);
            assert!(equivalent(&f, &replaced(&f, 0, ld(15, 120)), 0, "Load.off", T, &[]).is_some());
            assert!(equivalent(&f, &deleted(&f, 0), 0, "delete.Load", T, &[]).is_some());
        }
        // the original itself loads through rsi: the same load moved is fine, another offset is not
        let f = func(vec![ld(6, 0), MachOp::Label(1), MachOp::MovRI { dst: 0, imm: 5 }, MachOp::Ret], 1);
        assert_eq!(equivalent(&f, &replaced(&f, 0, ld(6, 8)), 0, "Load.off", T, &[]), None);
        assert_eq!(equivalent(&f, &deleted(&f, 0), 0, "delete.Load", T, &[]), PATHS);
    }

    /// The frame, the context, the x_extra buffer and a heap object loaded from do not alias; any
    /// other two bases may (`a_load_is_in_the_heap_only_through_a_term`). A frame's words are dead
    /// once it is left. `Raise` reads its class and reason.
    #[test]
    fn regions_frame_exit_and_raise() {
        use beamc_core::mach::RtSym;
        let mem = |src: u8, base: u8, off: i32| MachOp::Store { src, base, off };
        let ld = |dst: u8, base: u8, off: i32| MachOp::Load { dst, base, off };
        let tail = MachOp::TailJmpFunc { func: 1 };
        // a frame word written, a context word written through r15, the frame word read back
        let f = func(vec![
            MachOp::FrameEnter { frame: 8 }, mem(6, 4, 0), ld(1, 15, CTX_OFF_X_EXTRA), mem(7, 1, 0), mem(6, 15, 0x68),
            mv(0, 2), ld(7, 4, 0), MachOp::FrameExit { frame: 8 }, tail.clone(), MachOp::Trap,
        ], 1);
        assert_eq!(equivalent(&f, &deleted(&f, 5), 5, "delete.MovRR", T, &[0, 1]), PATHS);
        for j in [1, 3, 4, 6] {
            assert_eq!(equivalent(&f, &deleted(&f, j), j, "delete.Store", T, &[0, 1]), None, "op {j}");
        }
        // the same through a pointer of unknown origin (rcx = rsi): not decided
        let mut g = f.clone();
        g.ops[2] = mv(1, 6);
        assert_eq!(equivalent(&g, &deleted(&g, 5), 5, "delete.MovRR", T, &[0, 1]), None);
        // a frame word written and never read is dead at the exit; without the exit it is not
        let f = func(vec![MachOp::FrameEnter { frame: 8 }, mem(6, 4, 0), MachOp::FrameExit { frame: 8 }, MachOp::Ret], 0);
        assert_eq!(equivalent(&f, &deleted(&f, 1), 1, "delete.Store", T, &[]), PATHS);
        let f = func(vec![mem(6, 4, 0), MachOp::Label(1), MachOp::Ret], 0);
        assert_eq!(equivalent(&f, &deleted(&f, 0), 0, "delete.Store", T, &[]), None);
        // Raise(ctx, class, reason) in rdi, rsi, rdx; rcx is not read
        let f = func(vec![
            mv(7, 15), MachOp::MovRI { dst: 6, imm: 1 }, mv(2, 0), mv(1, 0), MachOp::CallRt { sym: RtSym::Raise, safepoint: 0 },
            MachOp::Ret,
        ], 1);
        for j in 0..3 {
            assert_eq!(equivalent(&f, &deleted(&f, j), j, "delete.MovRR", T, &[]), None, "op {j}");
        }
        assert_eq!(equivalent(&f, &deleted(&f, 3), 3, "delete.MovRR", T, &[]), PATHS);
    }

    /// A load through a term commutes with a store to the context or the frame. Through an address
    /// computed from `sp`, `ctx` or `x_extra`, or of unknown origin, it does not: it may be the word
    /// stored.
    #[test]
    fn a_load_is_in_the_heap_only_through_a_term() {
        use beamc_core::mach::{AluOp, RtSym};
        for t in [T, Target::LinuxAArch64] {
            let ri = mach::reg_info(t);
            let (sp, ctx, a, b, r) = (ri.sp, ri.ctx, ri.args[0], ri.args[1], ri.args[3]);
            let st = |src: u8, base: u8, off: i32| MachOp::Store { src, base, off };
            let ld = |dst: u8, base: u8, off: i32| MachOp::Load { dst, base, off };
            let lea = |base: u8, off: i32| MachOp::Lea { dst: r, base, off };
            // Two parameters; `pre`, a frame, `inner`, then the load through `r` into the
            // callee's argument and the store, in this order and swapped. The labels keep each
            // out of a longer straight-line segment.
            let run = |pre: Vec<MachOp>, inner: Vec<MachOp>, load: MachOp, store: MachOp| {
                let mut ops = pre;
                ops.push(MachOp::FrameEnter { frame: 32 });
                ops.extend(inner);
                ops.push(MachOp::Label(1));
                let j = ops.len();
                ops.extend([load, store, MachOp::Label(2), ld(b, sp, 8), MachOp::FrameExit { frame: 32 }]);
                ops.extend([MachOp::TailJmpFunc { func: 1 }, MachOp::Trap]);
                let f = PhysMachFunction { nparams: 2, ..func_at(ops, 1, vec![slot(GcRootKind::TaggedTerm, 8)]) };
                let mut g = f.clone();
                g.ops.swap(j, j + 1);
                let both = [
                    equivalent(&f, &g, j, "swap.Load.Store", t, &[0, 2]),
                    equivalent(&g, &f, j, "swap.Store.Load", t, &[0, 2]),
                ];
                assert_eq!(both[0], both[1]);
                both[0]
            };
            let (frame, x0) = (st(b, sp, 8), st(b, ctx, CTX_OFF_X_REGS));
            // the same word: through the frame, the context, a copy of the outer sp, x_extra
            let add = |imm: i32| vec![mv(r, sp), MachOp::AluRI { op: AluOp::Add, dst: r, imm }];
            assert_eq!(run(vec![], vec![lea(sp, 8)], ld(a, r, 0), frame.clone()), None);
            assert_eq!(run(vec![], add(8), ld(a, r, 0), frame.clone()), None);
            assert_eq!(run(vec![], vec![lea(ctx, CTX_OFF_X_REGS)], ld(a, r, 0), x0.clone()), None);
            assert_eq!(run(vec![mv(r, sp)], vec![], ld(a, r, -24), frame.clone()), None);
            let extra = vec![ld(ri.args[2], ctx, CTX_OFF_X_EXTRA), MachOp::Lea { dst: r, base: ri.args[2], off: 8 }];
            assert_eq!(run(vec![], extra, ld(a, r, 0), st(b, ri.args[2], 8)), None);
            // `sp` added to a term, `sp` saved and reloaded across a call, a register that is no
            // parameter, a context word that is no x register
            let mixed = vec![mv(r, a), MachOp::AluRR { op: AluOp::Add, dst: r, src: sp }];
            assert_eq!(run(vec![], mixed, ld(a, r, 0), frame.clone()), None);
            let yld = MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 };
            let saved = vec![st(sp, sp, 0), yld.clone(), ld(r, sp, 0)];
            assert_eq!(run(vec![], saved, ld(a, r, 8), frame.clone()), None);
            assert_eq!(run(vec![], vec![], ld(a, r, 0), frame.clone()), None);
            assert_eq!(run(vec![], vec![ld(r, ctx, 0)], ld(a, r, 0), frame.clone()), None);
            // a parameter, a word of the object it points to, a parameter moved by a collection
            let root = vec![st(a, sp, 8), yld, ld(r, sp, 8)];
            for inner in [vec![mv(r, a)], vec![ld(r, a, -1)], root] {
                for store in [&x0, &frame] {
                    assert_eq!(run(vec![], inner.clone(), ld(a, r, 7), store.clone()), PATHS);
                }
            }
            // a load the original does not make can fault, through a term too
            let f = PhysMachFunction {
                nparams: 2,
                ..func(vec![ld(r, a, -1), MachOp::Label(1), MachOp::MovRI { dst: r, imm: 0 }, MachOp::Ret], 1)
            };
            assert_eq!(equivalent(&f, &replaced(&f, 0, ld(r, a, 7)), 0, "Load.off", t, &[]), None);
            assert_eq!(equivalent(&deleted(&f, 0), &f, 0, "delete.Load", t, &[]), None);
        }
    }

    /// The words at the top of the frame hold the caller's callee-saved registers (on AArch64 the
    /// return address above them), which `FrameExit` restores: a store there is never dead, whether
    /// the frame is left at once or a runtime call comes first.
    #[test]
    fn a_store_into_the_save_area_is_not_dead() {
        use beamc_core::mach::RtSym;
        for (t, mask, content) in [(T, 1u8, 24), (T, 0, 32), (Target::LinuxAArch64, 0, 24), (Target::LinuxAArch64, 1, 16)] {
            let ri = mach::reg_info(t);
            let st = |off: i32| MachOp::Store { src: ri.args[1], base: ri.sp, off };
            for call in [false, true] {
                let mut ops = vec![MachOp::FrameEnter { frame: 32 }, st(0)];
                if call {
                    ops.push(MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 });
                }
                ops.extend([MachOp::FrameExit { frame: 32 }, MachOp::Ret]);
                let mut f = func(ops, 0);
                f.frame_size = 32;
                f.saved_csr_mask = mask;
                for off in [8, 16, 24, 32] {
                    let want = if off < content { PATHS } else { None };
                    let got = equivalent(&f, &replaced(&f, 1, st(off)), 1, "Store.off", t, &[]);
                    assert_eq!(got, want, "{t:?}, saved {mask}, call {call}, [sp+{off}]");
                }
            }
        }
    }

    /// A runtime call saves no FP register: the same constant moved into one again is needed.
    #[test]
    fn a_runtime_call_clobbers_the_fp_registers() {
        use beamc_core::mach::{RtSym, FPR_BASE};
        for t in [T, Target::LinuxAArch64] {
            let ri = mach::reg_info(t);
            let (a, d) = (ri.args[1], FPR_BASE);
            let bits = MachOp::MovRI { dst: a, imm: 0x3ff0_0000_0000_0000 };
            let f = func(vec![
                bits.clone(), mv(d, a), MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 }, bits, mv(d, a),
                MachOp::Label(1), MachOp::Store { src: d, base: ri.ctx, off: 0x68 }, MachOp::Ret,
            ], 0);
            assert_eq!(equivalent(&f, &deleted(&f, 4), 4, "delete.MovRR", t, &[]), None);
            // the first one is dead
            assert_eq!(equivalent(&f, &deleted(&f, 1), 1, "delete.MovRR", t, &[]), PATHS);
        }
    }

    /// On AArch64 `and` does not write the flags, so a branch after `cmp x1, x2; and x3, x4`
    /// reads the compare: a changed (and afterwards dead) `x1` changes the branch.
    #[test]
    fn paths_keep_the_flags_of_the_op_that_wrote_them() {
        use beamc_core::mach::{AluOp, Cond};
        let a64 = Target::LinuxAArch64;
        let and = MachOp::AluRR { op: AluOp::And, dst: 3, src: 4 };
        let f = func(vec![
            mv(1, 5), MachOp::CmpRR { a: 1, b: 2 }, and, MachOp::Jcc { cond: Cond::Lt, label: 1 },
            MachOp::MovRI { dst: 1, imm: 0 }, MachOp::Ret, MachOp::Label(1), MachOp::MovRI { dst: 1, imm: 0 },
            MachOp::Ret,
        ], 1);
        let mut g = f.clone();
        g.ops[0] = mv(1, 6);
        assert_eq!(equivalent(&f, &g, 0, "MovRR.src", a64, &[]), None);
        // On x86-64 the `and` writes the flags, so the branch reads it, the same in both.
        assert_eq!(
            equivalent(&f, &g, 0, "MovRR.src", T, &[]),
            Some("same effect on every path (whole function run symbolically)")
        );
    }

    /// `func` whose safepoints 0 and 1 have different roots, without jump tables.
    fn func_two(ops: Vec<MachOp>) -> PhysMachFunction {
        let at = |off| mach::MachSafepoint { line: 0, roots: vec![slot(GcRootKind::TaggedTerm, off)] };
        PhysMachFunction { safepoints: vec![at(0), at(8)], nparams: 3, ..func(ops, 1) }
    }

    /// The ops of `ops` from `at` on, each replaced by its `with`: not the same as the original.
    fn all_differ(f: &PhysMachFunction, t: Target, with: Vec<(usize, MachOp)>) {
        assert!(run_paths(f, t, &[], &mut Interner::default()).is_ok(), "the original is run");
        for (j, op) in with {
            assert!(!same_paths(f, &replaced(f, j, op.clone()), t, &[]), "op {j} as {op:?}");
        }
    }

    /// `MakeFun(ctx, entry, arity - nfree, nfree)` with one captured term in x0. Both blocks before it copy one register to
    /// another, so either can be the one stored (`xmerl_xsd_type:minInclusive_fun/2`).
    #[test]
    fn make_fun_reads_its_captures_and_arguments() {
        use beamc_core::mach::{Cond, RtSym};
        for t in [T, Target::LinuxAArch64] {
            let ri = mach::reg_info(t);
            let (a, ctx) = (ri.args, ri.ctx);
            let (from, copy) = (a[4], a[5]);
            let x0 = |src: u8| MachOp::Store { src, base: ctx, off: CTX_OFF_X_REGS };
            let imm = |dst: u8, imm: u64| MachOp::MovRI { dst, imm };
            let entry = |n: u32| MachOp::LeaSym { dst: a[1], sym: SymRef::XEntry(n) };
            let make = |safepoint: u32| MachOp::CallRt { sym: RtSym::MakeFun, safepoint };
            let f = func_two(vec![
                MachOp::CmpRI { a: a[0], imm: 0 }, MachOp::Jcc { cond: Cond::Eq, label: 1 }, mv(copy, from), MachOp::Jmp { label: 2 },
                MachOp::Label(1), mv(copy, from), MachOp::Label(2), x0(copy), mv(a[0], ctx), entry(5), imm(a[2], 1), imm(a[3], 1),
                // x0 is written again after the call: what it held is seen by the call alone
                make(0), x0(ri.rets[0]), MachOp::Ret,
            ]);
            assert_eq!(equivalent(&f, &replaced(&f, 7, x0(from)), 7, "Store.src", t, &[]), PATHS);
            assert_eq!(undecided(&f, "Store.src", t, &[]), None);
            // the capture not stored; another value stored; the copy missing before one of the two
            assert_eq!(equivalent(&f, &deleted(&f, 7), 7, "delete.Store", t, &[]), None);
            assert_eq!(equivalent(&f, &replaced(&f, 7, x0(a[0])), 7, "Store.src", t, &[]), None);
            let one = replaced(&f, 5, mv(copy, a[3]));
            assert_eq!(equivalent(&one, &replaced(&one, 7, x0(from)), 7, "Store.src", t, &[]), None);
            all_differ(&f, t, vec![(9, entry(6)), (10, imm(a[2], 0)), (11, imm(a[3], 0)), (12, make(1)), (7, MachOp::Store {
                src: copy, base: ctx, off: CTX_OFF_X_REGS + 8,
            })]);
        }
    }

    /// The two resolvers and the jump to what they return: the function or the packed name, the count, an argument in x0 and
    /// the register jumped through are read; a register that none of them reads is not.
    #[test]
    fn resolvers_and_the_jump_read_their_arguments() {
        use beamc_core::mach::{Cond, RtSym};
        let packed = (0..=u32::MAX).rev().take(64).find(|&f| native_thunk_symbol(f) == Some("beamrt_apply_mfa_packed_thunk")).unwrap();
        for t in [T, Target::LinuxAArch64] {
            let ri = mach::reg_info(t);
            let (a, ctx) = (ri.args, ri.ctx);
            let x0 = |src: u8| MachOp::Store { src, base: ctx, off: CTX_OFF_X_REGS };
            let imm = |dst: u8, imm: u64| MachOp::MovRI { dst, imm };
            let fun = |safepoint: u32| MachOp::CallRt { sym: RtSym::ApplyFun, safepoint };
            let mfa = |safepoint: u32| MachOp::CallFunc { func: packed, safepoint };
            for (call, other, args) in [(fun(0), fun(1), [mv(a[1], a[4]), imm(a[2], 1)]), (mfa(0), mfa(1), [imm(a[1], 77), imm(a[4], 1)])] {
                let is_fun = matches!(call, MachOp::CallRt { .. });
                let f = func_two(vec![
                    x0(a[5]), mv(a[0], ctx), args[0].clone(), args[1].clone(), call, MachOp::CmpRI { a: ri.cret, imm: 0 },
                    MachOp::Jcc { cond: Cond::Eq, label: 1 }, MachOp::TailJmpInd { reg: ri.cret }, MachOp::Label(1), MachOp::Ret,
                ]);
                let first = if is_fun { mv(a[1], a[3]) } else { imm(a[1], 78) };
                all_differ(&f, t, vec![(0, x0(a[3])), (2, first), (4, other), (7, MachOp::TailJmpInd { reg: a[5] })]);
                assert_eq!(equivalent(&f, &deleted(&f, 0), 0, "delete.Store", t, &[]), None);
                // the count is an argument of `ApplyFun` alone; `A(4)` is one of neither
                assert_eq!(equivalent(&f, &deleted(&f, 3), 3, "delete.MovRI", t, &[]), if is_fun { None } else { PATHS });
                // the target changed after the call, and a jump table: another kind of jump
                let mut g = f.clone();
                g.ops.insert(7, mv(ri.cret, a[5]));
                assert!(!same_paths(&f, &g, t, &[]));
                g = f.clone();
                g.jump_tables.push(mach::JumpTable::dense(1, vec![1]));
                assert!(undecided(&g, "MovRR.src", t, &[]).is_some_and(|w| w.contains("jump table")));
            }
        }
    }

    /// Growing the stack keeps the argument and the callee-saved registers and no other one.
    #[test]
    fn growing_the_stack_keeps_the_arguments() {
        for t in [T, Target::LinuxAArch64] {
            let ri = mach::reg_info(t);
            let (a, csr) = (ri.args, mach::csr_regs(t));
            let grow = |frame: u32| MachOp::GrowStack { frame };
            // a copy of the first argument made before the call: the argument is still the same, the copy in a scratch
            // register is lost, the one in a callee-saved register is not
            let f = |copy: u8| func(vec![mv(copy, a[0]), grow(16), mv(ri.rets[0], a[0]), MachOp::Trap], 1);
            let from_copy = |copy: u8| same_paths(&f(copy), &replaced(&f(copy), 2, mv(ri.rets[0], copy)), t, &[]);
            assert!(from_copy(csr[0]));
            assert!(from_copy(a[4]));
            assert!(!from_copy(ri.s0));
            all_differ(&f(a[4]), t, vec![(1, grow(32)), (0, mv(a[4], a[1])), (2, mv(ri.rets[0], a[1]))]);
            // after a store, or in a frame: not modelled
            let st = MachOp::Store { src: a[0], base: ri.ctx, off: CTX_OFF_X_REGS };
            for before in [st, MachOp::FrameEnter { frame: 16 }] {
                let g = func(vec![before, grow(16), MachOp::Ret], 1);
                assert!(undecided(&g, "Store.src", t, &[]).is_some_and(|w| w.contains("GrowStack")));
            }
        }
    }

    /// A function with a call the model does not know is undecided, with the call's name; a mutant of a function it can run is an
    /// escape, also when the mutant itself cannot be run, and so is one of a kind `same_paths` is never asked about.
    #[test]
    fn what_cannot_be_run_is_undecided_not_an_escape() {
        use beamc_core::mach::RtSym;
        let f = func(vec![mv(7, 15), MachOp::CallRt { sym: RtSym::Send, safepoint: 0 }, MachOp::Ret], 1);
        assert_eq!(undecided(&f, "MovRR.src", T, &[]).as_deref(), Some("no model of CallRt Send"));
        assert_eq!(undecided(&f, "CallRt.safepoint", T, &[]), None);
        let known = func(vec![
            MachOp::Store { src: 7, base: 15, off: 104 }, MachOp::Store { src: 7, base: 15, off: 112 }, MachOp::Label(1), MachOp::Ret,
        ], 1);
        let clash = replaced(&known, 1, MachOp::Store { src: 7, base: 6, off: 112 });
        assert!(run_paths(&clash, T, &[], &mut Interner::default()).is_err());
        assert_eq!(equivalent(&known, &clash, 1, "Store.base", T, &[]), None);
        assert_eq!(undecided(&known, "Store.base", T, &[]), None);
    }
}
