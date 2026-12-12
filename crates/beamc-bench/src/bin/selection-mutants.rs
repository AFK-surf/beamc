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
//! transfer deleted, or a mutated register move / store whose straight-line segment, run
//! symbolically in both, ends with the same stores and the same registers (at `Ret`, the ones
//! the caller can see). Escapes and equivalent mutants are both listed (`--escapes`), with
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
}

type Stores = Vec<(Sym, i32, Sym)>;

/// Symbolic run of the register moves and stores from `start` to the first other op: the
/// final registers (written ones only), the stores in order, and where it stopped.
fn run_moves(ops: &[MachOp], start: usize) -> (BTreeMap<u8, Sym>, Stores, usize) {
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
            MachOp::Store { src, base, off } => stores.push((get(&regs, base), off, get(&regs, src))),
            _ => break,
        }
        k += 1;
    }
    (regs, stores, k)
}

fn is_move(op: &MachOp) -> bool {
    matches!(op, MachOp::MovRR { .. } | MachOp::MovRI { .. } | MachOp::Store { .. })
}

/// The same memory effect: the same stores in the same order, or, when every store goes to the
/// same base at offsets at least 8 apart, the same set of stores. That relies on `Store` writing
/// 8 bytes (no wider): a wider store would need the gap rechecked. Segments have no loads.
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
    let (ra, sa, ea) = run_moves(&f.ops, s);
    let (rb, sb, eb) = run_moves(&g.ops, s);
    if ea <= j || f.ops[ea..] != g.ops[eb..] || !same_stores(&sa, &sb) {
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

/// Mutation kinds of register moves and stores (the only ones `same_segment` can decide).
fn g_is_moves(kind: &str) -> bool {
    ["MovRR", "MovRI", "Store"].iter().any(|m| kind.starts_with(&format!("{m}.")) || kind == format!("delete.{m}"))
        || (kind.starts_with("swap.") && kind[5..].split('.').all(|m| ["MovRR", "MovRI", "Store"].contains(&m)))
}

/// `Some(rule)` when the mutant provably behaves as the original (see the module comment).
fn equivalent(f: &PhysMachFunction, g: &PhysMachFunction, j: usize, kind: &str, t: Target) -> Option<&'static str> {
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
                    s.spawn(move || {
                        let mut rows: Vec<Row> = Vec::new();
                        for &fi in accepted.iter().skip(w).step_by(threads) {
                            let f = &mprog.functions[fi];
                            for j in 0..f.ops.len() {
                                for (kind, g) in mutants(f, j, target) {
                                    let v = linear_check(low, fi, target, &g, mctx);
                                    let escaped = v.accepted();
                                    let rule = if escaped { equivalent(f, &g, j, &kind, target) } else { None };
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
        assert_eq!(equivalent(&f, &del(0), 0, "delete.MovRR", T), Some("same effect (straight-line moves run symbolically)"));
        // Deleting the move the result depends on, or swapping the two that depend on each
        // other, changes the result.
        assert_eq!(equivalent(&f, &del(1), 1, "delete.MovRR", T), None);
        let mut sw = f.clone();
        sw.ops.swap(1, 2);
        assert_eq!(equivalent(&f, &sw, 1, "swap.MovRR.MovRR", T), None);
        // With two results (rax, rdx), a write to rdx is visible; to rcx is not.
        let f2 = func(vec![mv(2, 7), mv(1, 6), MachOp::Ret], 2);
        let mut g2 = f2.clone();
        g2.ops.remove(0);
        assert_eq!(equivalent(&f2, &g2, 0, "delete.MovRR", T), None);
        let mut g3 = f2.clone();
        g3.ops.remove(1);
        assert!(equivalent(&f2, &g3, 1, "delete.MovRR", T).is_some());
        // A callee-saved register (rbx) is visible at Ret.
        let f4 = func(vec![mv(3, 7), MachOp::Ret], 1);
        let mut g4 = f4.clone();
        g4.ops.remove(0);
        assert_eq!(equivalent(&f4, &g4, 0, "delete.MovRR", T), None);
        // Before anything but Ret, every register counts.
        let f5 = func(vec![mv(1, 6), MachOp::Trap], 1);
        let mut g5 = f5.clone();
        g5.ops.remove(0);
        assert_eq!(equivalent(&f5, &g5, 0, "delete.MovRR", T), None);
    }

    #[test]
    fn stores_commute_only_when_disjoint() {
        let st = |src: u8, off: i32| MachOp::Store { src, base: 4, off };
        let f = func(vec![st(0, 0), st(1, 8), MachOp::Ret], 1);
        let mut g = f.clone();
        g.ops.swap(0, 1);
        assert!(equivalent(&f, &g, 0, "swap.Store.Store", T).is_some());
        let f = func(vec![st(0, 0), st(1, 4), MachOp::Ret], 1);
        let mut g = f.clone();
        g.ops.swap(0, 1);
        assert_eq!(equivalent(&f, &g, 0, "swap.Store.Store", T), None);
        let f = func(vec![st(0, 0), MachOp::Ret], 1);
        let mut g = f.clone();
        g.ops.remove(0);
        assert_eq!(equivalent(&f, &g, 0, "delete.Store", T), None);
    }
}
