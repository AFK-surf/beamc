//! `selection-mutants`: mutation-escape count of the selection checker (`linear_check`).
//!
//! ```text
//! cargo run --release -p beamc-bench --bin selection-mutants -- \
//!     [--target linux-x86_64|linux-aarch64|macos-aarch64]... [--escapes FILE.tsv] FILE.beam...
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
//! path (`same_paths`: moves, `LeaSym`, loads, stores, ALU, branches, frame, the `Yield` and `CallBifDirect` calls), ends every
//! path with the same visible registers, memory and trace. A load's value is the address it reads (an unchanged base register
//! and the offset) and the number of stores before it in the segment. Escapes and equivalent mutants are both listed (`--escapes`), with
//! their context. The number that must be 0 is `escapes`.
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
use beamc_core::abi_names::direct_bif;
use beamc_core::abi_names::native_thunk::native_thunk_symbol;
use beamc_core::lower_rt::LowProgram;
use beamc_core::mach::{self, negate_cond, MachOp, PhysMachFunction, SwitchTableKind};
use beamc_core::mach_verify::linear::{linear_check, LinearVerdict};
use beamc_core::Target;
use std::collections::BTreeMap;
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
}

/// What a path of a function ends with: its branch decisions, the terminating op, the values the
/// next code can see (registers, all memory written) and its trace (every branch condition and
/// every runtime call's inputs, in order).
type PathEnd = (MachOp, Vec<(u8, u32)>, Vec<((u32, i32), u32)>, Vec<u32>);

/// Every path of `f` from its entry, run symbolically. `None` when an op outside the modelled
/// set is met (moves, `LeaSym`, loads, stores, ALU and compares, labels, jumps, frame enter / exit, the
/// `Yield` runtime call, the `CallBifDirect` thunk call with an immediate key, and the terminators `Ret`, `TailJmpFunc`, `Trap`), a load or store may
/// alias another slot, or the function has too many paths or steps (a loop).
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
    #[derive(Clone)]
    struct St {
        pc: usize,
        regs: BTreeMap<u8, u32>,
        mem: BTreeMap<(u32, i32), u32>,
        flags: Option<u32>,
        trace: Vec<u32>,
        calls: u32,
        dec: Vec<bool>,
    }
    let mut out = BTreeMap::new();
    let mut work = vec![St { pc: 0, regs: BTreeMap::new(), mem: BTreeMap::new(), flags: None, trace: vec![], calls: 0, dec: vec![] }];
    let mut steps = 0usize;
    let pinned = [ri.sp, ri.ctx, ri.reds, ri.heap];
    while let Some(mut st) = work.pop() {
        loop {
            steps += 1;
            if steps > 20_000 || out.len() > 64 {
                return Err("too many steps or paths".into());
            }
            let get = |it: &mut Interner, st: &St, r: u8| -> u32 {
                match st.regs.get(&r) {
                    Some(v) => *v,
                    None => it.node(format!("init{r}"), vec![]),
                }
            };
            let op = f.ops.get(st.pc).ok_or("ran off the end")?.clone();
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
                    st.regs.insert(dst, v);
                }
                MachOp::Load { dst, base, off } | MachOp::Store { src: dst, base, off } => {
                    let b = get(it, &st, base);
                    // A slot of another base, or an overlapping slot of the same base: aliasing
                    // is not modelled.
                    if st.mem.keys().any(|&(kb, ko)| kb != b || (ko != off && (ko - off).abs() < 8)) {
                        return Err("possible alias".into());
                    }
                    if matches!(op, MachOp::Load { .. }) {
                        let v = match st.mem.get(&(b, off)) {
                            Some(v) => *v,
                            None => it.node(format!("mem{off}@{}", st.calls), vec![b]),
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
                    st.regs.insert(dst, v);
                }
                MachOp::AluRR { op, dst, src } => {
                    let (a, b) = (get(it, &st, dst), get(it, &st, src));
                    let v = it.node(format!("{op:?}"), vec![a, b]);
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
                    let tag = if matches!(op, MachOp::FrameEnter { .. }) { "enter" } else { "exit" };
                    let v = it.node(format!("{tag}{frame}"), vec![sp]);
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
                    // The runtime reads the context argument, the pinned registers and (GC) the
                    // frame; afterwards every register and slot is some function of what it held.
                    let mut ins: Vec<u32> = pinned.iter().map(|&r| get(it, &st, r)).collect();
                    ins.push(get(it, &st, ri.args[0]));
                    for (&(b, o), &v) in &st.mem {
                        let a = it.node(format!("slot{o}"), vec![b, v]);
                        ins.push(a);
                    }
                    let c = it.node(format!("yield{safepoint}"), ins);
                    st.trace.push(c);
                    st.calls += 1;
                    // The stack pointer is the same on return (a moved stack moves its slots too).
                    let regs: Vec<u8> = (0..32).filter(|&r| r != ri.sp).collect();
                    for r in regs {
                        let prev = get(it, &st, r);
                        let v = it.node(format!("after{}", st.calls), vec![c, prev]);
                        st.regs.insert(r, v);
                    }
                    let keys: Vec<(u32, i32)> = st.mem.keys().copied().collect();
                    for k in keys {
                        let prev = st.mem[&k];
                        let v = it.node(format!("after{}", st.calls), vec![c, prev]);
                        st.mem.insert(k, v);
                    }
                    st.flags = None;
                }
                // `CallBifDirect` (`beamrt_call_bif_direct`): reads `A(1)`, the direct key, and
                // `A(2 + i)` for the arity its registry row gives (`direct_bif::split_key`,
                // `MFAS`), the pinned registers (ctx implicit on x86-64, `A(0)` on AArch64, as
                // the matcher's `Sync::BifDirect` asks) and (GC) the frame; afterwards, as at
                // `Yield`, every register but the stack pointer and every slot is some function
                // of what it held.
                MachOp::CallFunc { func, safepoint }
                    if native_thunk_symbol(func) == Some("beamrt_call_bif_direct") =>
                {
                    let key = get(it, &st, ri.args[1]);
                    let w = it.imm_of(key).ok_or("CallBifDirect without an immediate key")?;
                    let (_, id) = direct_bif::split_key(u32::try_from(w).map_err(|_| "key above u32")?);
                    let arity = direct_bif::MFAS.get(id).ok_or("key outside the registry")?.2 as usize;
                    let mut ins: Vec<u32> = pinned.iter().map(|&r| get(it, &st, r)).collect();
                    if t != Target::LinuxX86_64 {
                        ins.push(get(it, &st, ri.args[0]));
                    }
                    for &r in &ri.args[1..2 + arity] {
                        ins.push(get(it, &st, r));
                    }
                    for (&(b, o), &v) in &st.mem {
                        let a = it.node(format!("slot{o}"), vec![b, v]);
                        ins.push(a);
                    }
                    let c = it.node(format!("bifdirect{safepoint}"), ins);
                    st.trace.push(c);
                    st.calls += 1;
                    let regs: Vec<u8> = (0..32).filter(|&r| r != ri.sp).collect();
                    for r in regs {
                        let prev = get(it, &st, r);
                        let v = it.node(format!("after{}", st.calls), vec![c, prev]);
                        st.regs.insert(r, v);
                    }
                    let keys: Vec<(u32, i32)> = st.mem.keys().copied().collect();
                    for k in keys {
                        let prev = st.mem[&k];
                        let v = it.node(format!("after{}", st.calls), vec![c, prev]);
                        st.mem.insert(k, v);
                    }
                    st.flags = None;
                }
                MachOp::Ret | MachOp::TailJmpFunc { .. } | MachOp::Trap => {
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
                        _ => seen.extend(0..32u8),
                    }
                    seen.extend(csr.iter());
                    seen.extend(pinned.iter());
                    seen.sort();
                    seen.dedup();
                    let regs = seen.iter().map(|&r| (r, get(it, &st, r))).collect();
                    let mem = st.mem.iter().map(|(k, v)| (*k, *v)).collect();
                    out.insert(st.dec.clone(), (op, regs, mem, st.trace.clone()));
                    break;
                }
                other => return Err(format!("{other:?}").split([' ', '(']).next().unwrap_or("").to_string()),
            }
            st.pc += 1;
        }
    }
    Ok(out)
}

/// Whether `f` and `g` do the same on every path: each runs symbolically from its entry over the
/// whole function (`run_paths`), the two give the same paths, and each path ends with the same
/// op, the same values in the registers the next code can read (at `Ret` the `nrets` returns, at
/// `TailJmpFunc` the callee's argument registers, then the callee-saved and pinned ones; at `Trap` all), the same memory
/// and the same trace of branch conditions and runtime-call inputs.
fn same_paths(f: &PhysMachFunction, g: &PhysMachFunction, t: Target, params: &[u32]) -> bool {
    let mut it = Interner::default();
    match (run_paths(f, t, params, &mut it), run_paths(g, t, params, &mut it)) {
        (Ok(a), Ok(b)) => {
            if a != b && std::env::var_os("SF_PATHS_WHY").is_some() {
                let why = if a.keys().ne(b.keys()) {
                    "paths"
                } else {
                    let (x, y) = a.values().zip(b.values()).find(|(x, y)| x != y).expect("differ");
                    if x.0 != y.0 { "end op" } else if x.1 != y.1 { "registers" } else if x.2 != y.2 { "memory" } else { "trace" }
                };
                eprintln!("paths: differ in {why}");
            }
            a == b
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
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--target" => targets.push(parse_target(&args.next().unwrap_or_default())),
            "--escapes" => escapes_path = args.next(),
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
        // (kind, accepted, equivalence rule, detail of an accepted mutant)
        type Row = (String, bool, Option<&'static str>, Option<String>);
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
                                    let rule = if escaped { equivalent(f, &g, j, &kind, target, params) } else { None };
                                    let detail = escaped.then(|| {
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
                                    rows.push((kind, escaped, rule, detail));
                                }
                            }
                        }
                        rows
                    })
                })
                .collect();
            hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        // kind -> (mutants, equivalent, escapes)
        let mut kinds: BTreeMap<String, (u64, u64, u64)> = BTreeMap::new();
        let mut rules: BTreeMap<&str, u64> = BTreeMap::new();
        let (mut escapes, mut equiv) = (0u64, 0u64);
        for (kind, accepted_m, rule, detail) in &rows {
            let e = kinds.entry(kind.clone()).or_default();
            e.0 += 1;
            if *accepted_m {
                match rule {
                    Some(r) => {
                        e.1 += 1;
                        equiv += 1;
                        *rules.entry(r).or_default() += 1;
                    }
                    None => {
                        e.2 += 1;
                        escapes += 1;
                    }
                }
                if let (Some(w), Some(d)) = (esc_out.as_mut(), detail) {
                    let _ = writeln!(w, "{}\t{}\t{}", label(target), rule.unwrap_or("ESCAPE"), d);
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
            "{{\"target\":\"{}\",\"functions\":{},\"accepted\":{},\"distinct_bodies\":{},\"mutants\":{},\"rejected\":{},\"equivalent\":{},\"escapes\":{},\"equivalent_by_rule\":{},\"by_kind\":{{",
            label(target),
            n,
            accepted.len(),
            bodies.len(),
            rows.len(),
            rows.len() as u64 - escapes - equiv,
            equiv,
            escapes,
            map_json(&rules.iter().map(|(k, v)| (k.to_string(), *v)).collect())
        );
        let kv: Vec<String> = kinds
            .iter()
            .map(|(k, (t, q, e))| {
                format!("\"{}\":{{\"mutants\":{},\"equivalent\":{},\"escapes\":{}}}", esc(k), t, q, e)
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
            safepoints: Vec::new(),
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
}
