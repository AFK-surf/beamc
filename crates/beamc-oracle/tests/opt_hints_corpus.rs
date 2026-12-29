//! Route B hint derivation (`beamc_core::opt_verify::derive`) on the repo corpus.
//!
//! Replays the optimizer pipeline (`opt::optimize_program_with_stats`, sequential reference
//! order) on every tracked `.beam`, with the oracle's planning witness, and around every call
//! of a pass with a derivation it snapshots the input `f`, runs the real pass to get `g`,
//! derives the hint from `(f, g)` and checks it is **complete**: replaying the hint on `f`
//! (a test-only reference applier) reproduces `g` exactly. Prints the coverage per pass and
//! requires 100%.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::opt::{self, facts, fold, gvn, ir, licm, rewrite, sink, spec, sroa, unbox, OptStats};
use beamc_core::opt_verify::{cert, cut, derive};
use beamc_core::opt_verify::hints::Hints;
use beamc_core::ssa::{lift_program, BlockId, PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId};
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Default, Debug)]
struct Cov {
    calls: u64,
    changed: u64,
    complete: u64,
    misses: Vec<String>,
    /// Cut-point certificates built (`cert::cert_*`) and passing `cut::check_structure`.
    certs: u64,
    cert_valid: u64,
    cert_misses: Vec<String>,
    /// `cut::validate_cut` result code -> count, over the structurally valid certificates.
    vcodes: std::collections::BTreeMap<u8, u64>,
    vmisses: Vec<String>,
    /// Changes no certificate is built for by design (unroll groups with a deopt or a binary
    /// match, LV 17:34 option B): the stage keeps its input there.
    declined: u64,
    /// Harness: certificate generation / `validate_cut` time (ns) and estimated encoded size
    /// (bytes, `cert_bytes`) over the certificates built.
    gen_ns: u64,
    check_ns: u64,
    bytes: u64,
    /// Harness: rejection class (`why_key`) -> count.
    why: std::collections::BTreeMap<String, u64>,
    ep: Eplus,
}

/// E⁺ (Front K C0 + C1): over the certificates the engine accepts, the emitted `certfmt::Cert`
/// (`opt_verify::emit`) checked by the small checker (`certcheck::check_ssa`).
#[derive(Default, Debug)]
struct Eplus {
    /// emit code (non-zero: engine accepted but emission failed) / checker code -> count.
    codes: std::collections::BTreeMap<(u8, u8), u64>,
    emit_ns: u64,
    check_ns: u64,
    misses: Vec<String>,
}

impl Eplus {
    fn merge(&mut self, o: Eplus) {
        for (k, v) in o.codes {
            *self.codes.entry(k).or_default() += v;
        }
        self.emit_ns += o.emit_ns;
        self.check_ns += o.check_ns;
        for m in o.misses {
            if self.misses.len() < 8 {
                self.misses.push(m);
            }
        }
    }

    fn run(&mut self, module: &str, f: &SsaFunction, g: &SsaFunction, c: &cut::CutCert) {
        let t0 = std::time::Instant::now();
        let (e, cert) = beamc_core::opt_verify::emit::emit_cert(f, g, c);
        self.emit_ns += t0.elapsed().as_nanos() as u64;
        let k = match cert {
            Some(cert) => {
                let t1 = std::time::Instant::now();
                let r = beamc_core::certcheck::check_ssa(f, g, &cert);
                self.check_ns += t1.elapsed().as_nanos() as u64;
                (e, r)
            }
            None => (e, u8::MAX),
        };
        if k.1 != 0 && k.1 != u8::MAX {
            let few = |d: &str| std::fs::read_dir(d).map(|r| r.count() < 12).unwrap_or(false);
            if let Some(dir) = std::env::var("EPLUS_DUMP").ok().filter(|d| few(d)) {
                let p = std::path::Path::new(&dir).join(format!("cc{}_{}_{}.txt", k.1, module.replace('/', "_"), f.fun_atom));
                if let Ok(mut out) = std::fs::OpenOptions::new().write(true).create_new(true).open(&p) {
                    use std::io::Write;
                    let (_, cert) = beamc_core::opt_verify::emit::emit_cert(f, g, c);
                    // The rejected path: the checker walks paths in order and stops at the first
                    // reject, so its cumulative work locates it.
                    if let Some(cert) = cert.as_ref() {
                        let (_, w) = beamc_core::certcheck::check_ssa_work(f, g, cert, u64::MAX / 4);
                        let rows = |h: &SsaFunction, bs: &[u32]| bs.iter().map(|&b| h.blocks[b as usize].instrs.len() as u64 + 1).sum::<u64>();
                        let mut acc = 0u64;
                        let mut at = usize::MAX;
                        for (i, pc) in cert.cut.paths.iter().enumerate() {
                            acc += rows(g, &pc.g_blocks) + rows(f, &pc.f_blocks);
                            if acc == w && at == usize::MAX {
                                at = i;
                            }
                        }
                        if at != usize::MAX {
                            let _ = writeln!(out, "FAILPATH {at}\nPATH {:#?}\nEXT {:#?}", cert.cut.paths[at], cert.paths[at]);
                        }
                    }
                    let _ = writeln!(out, "F {f:#?}\nG {g:#?}\nCERT {cert:#?}");
                }
            }
        }
        if k != (0, 0) && self.misses.len() < 8 {
            self.misses.push(format!("{module} fun_atom {} emit {} checker {}", f.fun_atom, k.0, k.1));
        }
        *self.codes.entry(k).or_default() += 1;
    }

    fn line(&self, name: &str) {
        let n: u64 = self.codes.values().sum();
        if n == 0 {
            return;
        }
        let ok = self.codes.get(&(0, 0)).copied().unwrap_or(0);
        eprintln!(
            "eplus {name}	engine_accept {n}	checker_accept {ok}	{:.2}%	emit_ms {:.1}	check_ms {:.1}	{:?}",
            100.0 * ok as f64 / n as f64,
            self.emit_ns as f64 / 1e6,
            self.check_ns as f64 / 1e6,
            self.codes
        );
        for m in &self.misses {
            eprintln!("  eplus miss {name}: {m}");
        }
    }
}

impl Cov {
    /// Adds the tally of the next module of a sequential replay: the same counts and the same
    /// (capped) miss lists as one context replaying both.
    fn append(&mut self, o: Cov) {
        self.calls += o.calls;
        self.changed += o.changed;
        self.complete += o.complete;
        self.certs += o.certs;
        self.cert_valid += o.cert_valid;
        self.declined += o.declined;
        self.gen_ns += o.gen_ns;
        self.check_ns += o.check_ns;
        self.bytes += o.bytes;
        self.ep.merge(o.ep);
        for (k, v) in o.vcodes {
            *self.vcodes.entry(k).or_default() += v;
        }
        for (k, v) in o.why {
            *self.why.entry(k).or_default() += v;
        }
        capped(&mut self.misses, o.misses, 20);
        capped(&mut self.cert_misses, o.cert_misses, 20);
        capped(&mut self.vmisses, o.vmisses, 5);
    }

    fn merge(&mut self, o: Cov) {
        self.calls += o.calls;
        self.changed += o.changed;
        self.complete += o.complete;
        self.certs += o.certs;
        self.cert_valid += o.cert_valid;
        self.declined += o.declined;
        self.gen_ns += o.gen_ns;
        self.check_ns += o.check_ns;
        self.bytes += o.bytes;
        self.ep.merge(o.ep);
        for (k, v) in o.vcodes {
            *self.vcodes.entry(k).or_default() += v;
        }
        for (k, v) in o.why {
            *self.why.entry(k).or_default() += v;
        }
        for m in o.misses.into_iter().chain(o.cert_misses).chain(o.vmisses) {
            if self.vmisses.len() < 8 {
                self.vmisses.push(m);
            }
        }
    }
}

/// Estimated encoded size of a certificate: 4 bytes per `u32` field, 12 per `ValExpr` /
/// `PathEnd` / `PureNode` leaf, 20 per fact, 8 per vector length.
fn cert_bytes(c: &cut::CutCert) -> u64 {
    let mut n = 8 * 4 + 8 * c.cuts.len() as u64 + 24 * c.pure.len() as u64;
    for i in &c.inv {
        n += 16 + 16 * i.eqs.len() as u64 + 24 * i.facts.len() as u64;
    }
    for p in &c.paths {
        n += 32 + 12 + 4 * (p.g_blocks.len() + p.g_arms.len() + p.f_blocks.len() + p.f_arms.len()) as u64;
    }
    n
}

/// The stage input's facts as `validate_cut` reads them: `vals[f.id]` is `fv` (all `Any`
/// without one: a certificate without facts does not read them).
fn facts_for(f: &SsaFunction, fv: Option<&cert::FactView>) -> facts::Facts {
    let fi = f.id.0 as usize;
    let mut vals: Vec<Vec<beamc_core::witness::ValFact>> = vec![Vec::new(); fi + 1];
    vals[fi] = match fv {
        Some(fv) => fv.vals.clone(),
        None => vec![beamc_core::witness::ValFact::Any; f.val_types.len()],
    };
    facts::Facts { vals, rets: Vec::new(), exec: Vec::new(), accepted: beamc_core::opt::util::BitSet::new(fi + 1) }
}

/// Does the stage input have a `TypeTest Float` (the float gate of `validate_cut`)? Taken over
/// the function, the unit the replay validates.
fn has_float_test(f: &SsaFunction) -> bool {
    f.blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i, SsaInstr::Prim { op: PrimOp::TypeTest(beamc_core::ssa::TypeTest::Float), .. })))
}

/// With `P4_DUMPV=<dir>`: the first three `(f, g)` pairs per stage and rejection code, as
/// `<dir>/<stage>_<code>_<n>.txt`, for triage.
/// Short kind of an SSA row: its variant, and for `Prim` its op (variant only).
fn row_kind(r: &SsaInstr) -> String {
    let d = format!("{r:?}");
    let v: String = d.chars().take_while(|c| c.is_alphanumeric()).collect();
    if let SsaInstr::Prim { op, fail, .. } = r {
        let o = format!("{op:?}");
        let o: String = o.chars().take_while(|c| c.is_alphanumeric()).collect();
        let o = if o == "Bif" { format!("{op:?}").split(',').next().unwrap_or("").replace("Bif { bif: ", "Bif:") } else { o };
        return format!("Prim/{o}{}", if fail.is_some() { "/fallible" } else { "" });
    }
    v
}

fn term_kind(t: &SsaTerm) -> String {
    format!("{t:?}").chars().take_while(|c| c.is_alphanumeric()).collect()
}

/// What a CFG-preserving rewrite did, by row (harness `shape` histogram for fold / peephole):
/// the set of rewrite kinds found between `f` and `g` with the same value ids.
fn shape_features(f: &SsaFunction, g: &SsaFunction) -> String {
    use std::collections::{BTreeSet, HashMap};
    let mut fdef: HashMap<u32, &SsaInstr> = HashMap::new();
    for b in &f.blocks {
        for r in &b.instrs {
            let mut ds = Vec::new();
            ir::instr_defs(r, &mut ds);
            for d in ds {
                fdef.insert(d.0, r);
            }
        }
    }
    let mut gdef: HashMap<u32, &SsaInstr> = HashMap::new();
    for b in &g.blocks {
        for r in &b.instrs {
            let mut ds = Vec::new();
            ir::instr_defs(r, &mut ds);
            for d in ds {
                gdef.insert(d.0, r);
            }
        }
    }
    let is_const = |v: &ValId| matches!(fdef.get(&v.0), Some(SsaInstr::ConstSmall { .. } | SsaInstr::ConstAtom { .. } | SsaInstr::ConstNil { .. } | SsaInstr::ConstLiteral { .. } | SsaInstr::ConstFloatBits { .. }));
    let mut out: BTreeSet<&'static str> = BTreeSet::new();
    for (v, fr) in &fdef {
        let gr = gdef.get(v);
        match (fr, gr) {
            (SsaInstr::UnboxI64 { src, .. }, Some(SsaInstr::ConstSmall { .. })) => {
                out.insert(if is_const(src) { "unbox(lit)->const" } else { "unbox(x:fact)->const" });
            }
            (SsaInstr::BoxI64 { .. }, Some(SsaInstr::ConstSmall { .. })) => {
                out.insert("box(x:fact)->const");
            }
            (SsaInstr::CallBif { .. }, Some(SsaInstr::Prim { .. })) => {
                out.insert("CallBif->Prim Bif");
            }
            (SsaInstr::Prim { op: PrimOp::Cmp(_), .. }, Some(SsaInstr::CmpLt { .. } | SsaInstr::CmpEq { .. })) => {
                out.insert("term Cmp->I64 Cmp on unboxed");
            }
            (SsaInstr::UnboxI64 { .. }, None) => {
                out.insert("unbox removed (uses its source)");
            }
            (SsaInstr::Prim { op: PrimOp::FloatUnbox, .. }, None) => {
                out.insert("FloatUnbox removed");
            }
            (SsaInstr::TupleGet { .. }, None) => {
                out.insert("TupleGet removed (projection)");
            }
            (a, Some(b)) if format!("{a:?}") != format!("{b:?}") => {
                out.insert("other row rewrite");
            }
            (_, None) => {
                out.insert("other row removed");
            }
            _ => {}
        }
    }
    for (b, fb) in f.blocks.iter().enumerate() {
        let Some(gb) = g.blocks.get(b) else { continue };
        if let (SsaTerm::Branch { cond, .. }, SsaTerm::Jump { .. }) = (&fb.term, &gb.term) {
            let k = match fdef.get(&cond.0) {
                Some(SsaInstr::Prim { op: PrimOp::Cmp(_), args, .. }) if args.len() == 2 && args[0] == args[1] => "branch pruned: x op x",
                Some(SsaInstr::Prim { args, .. }) if !args.is_empty() && args.iter().all(is_const) => "branch pruned: test on literal",
                Some(SsaInstr::Prim { .. }) => "branch pruned: test on value (fact)",
                Some(SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. }) => "branch pruned: I64 compare (fact)",
                _ => "branch pruned: other",
            };
            out.insert(k);
        }
        if let (SsaTerm::Switch { .. }, SsaTerm::Jump { .. }) = (&fb.term, &gb.term) {
            out.insert("switch pruned");
        }
    }
    out.into_iter().collect::<Vec<_>>().join(" + ")
}

/// Where the engine rejected, as a class key (harness `why` histogram).
fn why_key(f: &SsaFunction, g: &SsaFunction, c: &cut::CutCert, code: u8) -> String {
    let d = beamc_core::opt_verify::sim::check_paths_diag(f, g, c);
    if code == 7 {
        use beamc_core::ssa::verify::{verify_code, verify_code_reachable};
        return format!(
            "7 verify: g full {} g reachable {} f reachable {}",
            verify_code(g),
            verify_code_reachable(g),
            verify_code_reachable(f)
        );
    }
    if d.code == 0 || d.code != code {
        return format!("{code} before paths (paths {})", d.code);
    }
    if d.path == u32::MAX {
        // Per-cut rejection: `block` is the cut index, `row` the g value (becc7b8b).
        let e = c.inv.get(d.block as usize).and_then(|i| i.eqs.iter().find(|x| x.0 == d.row)).map(|x| format!("{:?}", x.1));
        let e: String = e.unwrap_or_else(|| "no-eq".into()).chars().take_while(|c| c.is_alphanumeric()).collect();
        return format!("{} cut-level {e}", d.code);
    }
    let side = if d.f_side { f } else { g };
    let sn = if d.f_side { "f" } else { "g" };
    if (d.block as usize) < side.blocks.len() {
        let b = &side.blocks[d.block as usize];
        if (d.row as usize) < b.instrs.len() {
            return format!("{} {sn} row {}", d.code, row_kind(&b.instrs[d.row as usize]));
        }
        return format!("{} {sn} term {}", d.code, term_kind(&b.term));
    }
    if (d.path as usize) < c.paths.len() {
        let pc = &c.paths[d.path as usize];
        let gl = pc.g_blocks.last().map(|b| term_kind(&g.blocks[*b as usize].term)).unwrap_or_default();
        let fl = pc.f_blocks.last().map(|b| term_kind(&f.blocks[*b as usize].term)).unwrap_or_default();
        let e = format!("{:?}", pc.end);
        let e: String = e.chars().take_while(|c| c.is_alphanumeric()).collect();
        return format!("{} path end {e} g-last {gl} f-last {fl}", d.code);
    }
    format!("{} cut-level", d.code)
}

fn dump_reject(stage: &str, code: u8, module: &str, f: &SsaFunction, g: &SsaFunction, c: &cut::CutCert) {
    let Ok(dir) = std::env::var("P4_DUMPV") else { return };
    let stem: String = stage.chars().map(|c| if c.is_alphanumeric() { c } else { '_' }).collect();
    for n in 0..3 {
        let p = Path::new(&dir).join(format!("{stem}_{code}_{n}.txt"));
        if std::fs::create_dir_all(&dir).is_ok() {
            // Claim the slot atomically (the harness dumps from many threads).
            let Ok(mut out) = std::fs::OpenOptions::new().write(true).create_new(true).open(&p) else { continue };
            let d = beamc_core::opt_verify::sim::check_paths_diag(f, g, c);
            let mut head = format!("{module} fun_atom {} code {code}\ndiag {d:?}\n", f.fun_atom);
            if (d.path as usize) < c.paths.len() {
                let pc = &c.paths[d.path as usize];
                head += &format!("path {pc:?}\n");
                let start = c.cuts.iter().position(|x| Some(&x.0) == pc.g_blocks.first());
                if let Some(k) = start {
                    head += &format!("start cut {:?} inv {:?}\n", c.cuts[k], c.inv[k]);
                }
                let side = if d.f_side { f } else { g };
                if (d.block as usize) < side.blocks.len() {
                    let b = &side.blocks[d.block as usize];
                    head += &format!("{} block {} params {:?}\n", if d.f_side { "f" } else { "g" }, d.block, b.params);
                    for (i, r) in b.instrs.iter().enumerate() {
                        head += &format!("  {}{i}: {r:?}\n", if i as u32 == d.row { ">" } else { " " });
                    }
                    head += &format!("  term: {:?}\n", b.term);
                }
                for (k, gb) in pc.g_blocks.iter().enumerate() {
                    let b = &g.blocks[*gb as usize];
                    head += &format!("g path block {gb} (arm {}) params {:?}\n", pc.g_arms[k], b.params);
                    for (i, r) in b.instrs.iter().enumerate() {
                        head += &format!("    {i}: {r:?}\n");
                    }
                    head += &format!("    term: {:?}\n", b.term);
                }
                for (k, fb) in pc.f_blocks.iter().enumerate() {
                    let b = &f.blocks[*fb as usize];
                    head += &format!("f path block {fb} (arm {}) params {:?}\n", pc.f_arms[k], b.params);
                    for (i, r) in b.instrs.iter().enumerate() {
                        head += &format!("    {i}: {r:?}\n");
                    }
                    head += &format!("    term: {:?}\n", b.term);
                }
            }
            use std::io::Write;
            let _ = write!(out, "{head}\n== f ==\n{f:#?}\n== g ==\n{g:#?}\n== cert ==\n{c:#?}\n");
            return;
        }
    }
}

/// The full validator on a structurally valid certificate.
fn validate(f: &SsaFunction, g: &SsaFunction, c: &cut::CutCert, fv: Option<&cert::FactView>) -> u8 {
    cut::validate_cut(f, g, c, &facts_for(f, fv), has_float_test(f))
}

const PASSES: [&str; 8] = ["remove_unreachable", "merge_blocks", "tco", "bsm_hoist", "licm", "sink", "unroll", "spec_loops"];

type Derive = fn(&SsaFunction, &SsaFunction) -> Hints;
type Check = fn(&SsaFunction, &Hints, &SsaFunction) -> bool;

fn is_empty(h: &Hints) -> bool {
    h.blocks.source.is_empty()
        && h.merges.is_empty()
        && h.points.moved.is_empty()
        && h.edge_hoists.is_empty()
        && h.tco.is_empty()
        && h.inserted.is_empty()
        && h.unroll.is_empty()
}

/// spec_loops: complete when (1) every resume function has a `ResumeFnHint` whose mapped
/// blocks are copies of the named source blocks of `f` or `g`, (2) every new block of `g` is a
/// `Resume` or a preheader `Jump`, (3) removing the `Inserted` instructions from each old block
/// leaves `f`'s instructions in order (each with the same definitions, or replaced by an
/// inserted `BoxI64` of its value), and (4) every new value defined in an old block is a
/// `ReprMap` shadow, a `ValueMap` rebox, a constant or a match position.
fn check_spec(f: &SsaFunction, g: &SsaFunction, created: &[SsaFunction], h: &Hints) -> bool {
    let nf = f.blocks.len();
    let nfv = f.val_types.len() as u32;
    if h.resume_fns.len() != created.len() || h.blocks.source.len() != g.blocks.len() {
        return false;
    }
    for (r, fh) in created.iter().zip(&h.resume_fns) {
        if fh.block_source.len() != r.blocks.len() {
            return false;
        }
        for (k, &s) in fh.block_source.iter().enumerate().skip(1) {
            if s == u32::MAX {
                if k + 1 != r.blocks.len() || !matches!(r.blocks[k].term, SsaTerm::Unreachable) {
                    return false;
                }
                continue;
            }
            let s = s as usize;
            let same = |b: &beamc_core::ssa::SsaBlock| b.params == r.blocks[k].params && b.instrs.len() == r.blocks[k].instrs.len();
            if !(same(&f.blocks[s]) || g.blocks.get(s).is_some_and(same)) {
                return false;
            }
        }
    }
    for (b, blk) in g.blocks.iter().enumerate().skip(nf) {
        let resume = h.resumes.resumes.iter().any(|r| r.deopt_block as usize == b);
        let pre = matches!(&blk.term, SsaTerm::Jump { target, .. } if (target.0 as usize) < nf);
        if !(resume || pre) {
            return false;
        }
    }
    let shadows: std::collections::HashSet<u32> = h.reprs.reprs.iter().map(|r| r.shadow).collect();
    for b in 0..nf {
        let ins: Vec<usize> = h.inserted.iter().filter(|x| x.block as usize == b).map(|x| x.index as usize).collect();
        let gb = &g.blocks[b];
        let mut kept = Vec::new();
        let mut boxed = std::collections::HashSet::new();
        for (i, gi) in gb.instrs.iter().enumerate() {
            if ins.contains(&i) {
                if let SsaInstr::BoxI64 { dst, .. } = gi {
                    boxed.insert(dst.0);
                }
                let mut ds = Vec::new();
                ir::instr_defs(gi, &mut ds);
                for d in ds {
                    let explained = d.0 < nfv
                        || shadows.contains(&d.0)
                        || h.values.source[d.0 as usize] != u32::MAX
                        || matches!(gi, SsaInstr::ConstSmall { .. } | SsaInstr::Prim { op: PrimOp::BsGetPosition, .. });
                    if !explained {
                        return false;
                    }
                }
            } else {
                kept.push(gi);
            }
        }
        let mut k = kept.into_iter();
        for fi in &f.blocks[b].instrs {
            let mut fd = Vec::new();
            ir::instr_defs(fi, &mut fd);
            if fd.len() == 1 && boxed.contains(&fd[0].0) {
                continue;
            }
            let Some(gi) = k.next() else { return false };
            let mut gd = Vec::new();
            ir::instr_defs(gi, &mut gd);
            if fd != gd {
                return false;
            }
        }
        if k.next().is_some() {
            return false;
        }
    }
    true
}

/// Incoming edges (side exits + terminator arms) per block (`rewrite::pred_counts`).
fn pred_counts(f: &SsaFunction) -> Vec<u32> {
    let mut c = vec![0u32; f.blocks.len()];
    for blk in &f.blocks {
        for i in &blk.instrs {
            if let Some(t) = ir::instr_side_exit(i) {
                c[t.0 as usize] += 1;
            }
        }
        let mut arms = Vec::new();
        ir::term_arms(&blk.term, &mut arms);
        for (_, t) in arms {
            c[t.0 as usize] += 1;
        }
    }
    c
}

/// The trivial-phi forwarding half of `rewrite::forward_single_pred_params` (before its
/// unroll and remat steps). The end-of-replay comparison with the real optimizer checks
/// this copy stays faithful.
fn forward_only(f: &mut SsaFunction) {
    let edges = rewrite::in_edges(f);
    let preds = pred_counts(f);
    let mut subst = rewrite::identity_subst(f.val_types.len());
    let mut n = 0;
    for b in 1..f.blocks.len() {
        if !f.blocks[b].params.is_empty() && edges[b].len() == 1 && preds[b] == 1 {
            let (pred, arm) = edges[b][0];
            if pred as usize != b {
                let ps = std::mem::take(&mut f.blocks[b].params);
                if let Some(args) = ir::arm_args_mut(&mut f.blocks[pred as usize].term, arm) {
                    for k in 0..ps.len().min(args.len()) {
                        subst[ps[k].0 as usize] = args[k];
                    }
                    *args = Vec::new();
                }
                n += 1;
            }
        }
    }
    if n > 0 {
        rewrite::apply_subst(f, &mut subst);
    }
}

/// unroll: the hint is complete when (1) the old blocks of `g` are `f`'s with entry edges
/// redirected `H -> H4`, (2) every new block is mapped to its source, and (3) every value
/// defined in a new block either has a `ValueMap` source or is one of the group's own values
/// (step constants, the guard, reduction sums, `RedsCheck` has none).
fn check_unroll(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    let nf = f.blocks.len();
    if h.blocks.source.len() != g.blocks.len() || h.unroll.is_empty() {
        return false;
    }
    let mut norm = g.clone();
    norm.blocks.truncate(nf);
    for u in &h.unroll {
        for blk in &mut norm.blocks {
            ir::term_retarget(&mut blk.term, BlockId(u.group_header), BlockId(u.source_header));
        }
    }
    if norm.blocks != f.blocks {
        return false;
    }
    // Every new block covered; count the unexplained new values per group.
    let mut unexplained = 0usize;
    for b in nf..g.blocks.len() {
        if h.blocks.source[b] == u32::MAX {
            return false;
        }
        for i in &g.blocks[b].instrs {
            let mut ds = Vec::new();
            ir::instr_defs(i, &mut ds);
            for d in ds {
                if h.values.source[d.0 as usize] == u32::MAX {
                    unexplained += 1;
                }
            }
        }
    }
    // Per group: K step constants + guard (1 bs, or limit + compare) + per reduction at most
    // K-1 tree adds + 1 final add.
    let k = beamc_core::opt::spec::UNROLL_K as usize;
    let allowed: usize = h
        .unroll
        .iter()
        .map(|u| k + if u.bs_ctx_param != u32::MAX { 1 } else { 2 } + u.reductions.len() * k)
        .sum();
    unexplained <= allowed
}

// ---------------------------------------------------------------------------------
// Mutants: `g` is untrusted on the Route B path, so deriving from a malformed output must not
// panic (it may only give no hint).

/// Deterministic mutants of `g`: a block deleted / duplicated, a terminator target, an
/// instruction's uses or definitions pointed out of range, `val_types` truncated, a block's
/// instructions truncated. `seed` picks the positions.
fn mutants(g: &SsaFunction, seed: u64) -> Vec<SsaFunction> {
    let mut x = seed | 1;
    let mut rnd = |n: usize| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        if n == 0 { 0 } else { (x % n as u64) as usize }
    };
    let nb = g.blocks.len();
    let mut out = Vec::new();
    if nb == 0 {
        return out;
    }
    let far = ValId(u32::MAX - 1);
    let bad_vals = vec![far; g.val_types.len()];
    let mut m = g.clone();
    m.blocks.remove(rnd(nb));
    out.push(m);
    let mut m = g.clone();
    let b = rnd(nb);
    m.blocks.push(g.blocks[b].clone());
    out.push(m);
    let mut m = g.clone();
    let b = rnd(nb);
    let mut succ = Vec::new();
    ir::term_succs(&m.blocks[b].term, &mut succ);
    if let Some(&t) = succ.first() {
        ir::term_retarget(&mut m.blocks[b].term, t, BlockId(1_000_000));
    }
    let mut ins: Vec<(usize, usize)> = Vec::new();
    for (bi, blk) in g.blocks.iter().enumerate() {
        for ii in 0..blk.instrs.len() {
            ins.push((bi, ii));
        }
    }
    if let Some(&(bi, ii)) = ins.get(rnd(ins.len())) {
        ir::instr_retarget(&mut m.blocks[bi].instrs[ii], BlockId(0), BlockId(1_000_000));
        if let Some(e) = ir::instr_side_exit(&m.blocks[bi].instrs[ii]) {
            ir::instr_retarget(&mut m.blocks[bi].instrs[ii], e, BlockId(1_000_000));
        }
    }
    out.push(m);
    if let Some(&(bi, ii)) = ins.get(rnd(ins.len())) {
        let mut m = g.clone();
        ir::instr_subst_uses(&mut m.blocks[bi].instrs[ii], &bad_vals);
        out.push(m);
        let mut m = g.clone();
        ir::instr_subst_defs(&mut m.blocks[bi].instrs[ii], &bad_vals);
        out.push(m);
    }
    let mut m = g.clone();
    let b = rnd(nb);
    ir::term_subst_uses(&mut m.blocks[b].term, &bad_vals);
    out.push(m);
    let mut m = g.clone();
    m.val_types.truncate(g.val_types.len() / 2);
    out.push(m);
    let mut m = g.clone();
    let b = rnd(nb);
    let half = m.blocks[b].instrs.len() / 2;
    m.blocks[b].instrs.truncate(half);
    m.blocks[b].params.clear();
    out.push(m);
    out
}

fn no_panic<T>(what: &str, run: impl FnOnce() -> T) {
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
    assert!(r.is_ok(), "derive panicked on a malformed output: {what}");
}

// ---------------------------------------------------------------------------------
// Reference appliers (test-only): what a hint claims `g` is, built from `f`.

fn apply_remove_unreachable(f: &SsaFunction, h: &Hints) -> Option<SsaFunction> {
    let src = &h.blocks.source;
    let mut map = vec![0u32; f.blocks.len()];
    for (j, &s) in src.iter().enumerate() {
        *map.get_mut(s as usize)? = j as u32;
    }
    let mut g = f.clone();
    g.blocks = src
        .iter()
        .enumerate()
        .map(|(j, &s)| {
            let mut b = f.blocks[s as usize].clone();
            b.id = BlockId(j as u32);
            for i in &mut b.instrs {
                ir::instr_remap_blocks(i, &map);
            }
            ir::term_remap_blocks(&mut b.term, &map);
            b
        })
        .collect();
    Some(g)
}

fn apply_merges(f: &SsaFunction, h: &Hints) -> Option<SsaFunction> {
    let mut g = f.clone();
    let mut subst = rewrite::identity_subst(f.val_types.len());
    for m in &h.merges {
        let (a, b) = (m.into as usize, m.from as usize);
        if g.blocks[a].instrs.len() != m.at as usize {
            return None;
        }
        let args = match &g.blocks[a].term {
            SsaTerm::Jump { target, args } if target.0 as usize == b => args.clone(),
            _ => return None,
        };
        let fb = f.blocks[b].clone();
        for (k, p) in fb.params.iter().enumerate() {
            subst[p.0 as usize] = *args.get(k)?;
        }
        g.blocks[a].instrs.extend(fb.instrs);
        g.blocks[a].term = fb.term;
        g.blocks[b].instrs.clear();
        g.blocks[b].params.clear();
        g.blocks[b].term = SsaTerm::Unreachable;
    }
    rewrite::apply_subst(&mut g, &mut subst);
    Some(g)
}

/// `g`'s new blocks that only forward to an old block (licm preheaders): `(block, target)`.
fn forwarders(g: &SsaFunction, nf: usize) -> Vec<(BlockId, BlockId)> {
    (nf..g.blocks.len())
        .filter_map(|j| match &g.blocks[j].term {
            SsaTerm::Jump { target, args } if *args == g.blocks[j].params => Some((BlockId(j as u32), *target)),
            _ => None,
        })
        .collect()
}

fn retarget_all(f: &mut SsaFunction, from: BlockId, to: BlockId) {
    for b in &mut f.blocks {
        for i in &mut b.instrs {
            ir::instr_retarget(i, from, to);
        }
        ir::term_retarget(&mut b.term, from, to);
    }
}

/// licm / sink: `f` with the moved instructions taken out and placed at their `g` positions;
/// new blocks (licm preheaders) take params and terminator from `g`, and edges `g` redirects
/// to a new forwarding block are compared modulo that redirection (the validator infers it
/// from `BlockMap` = `NONE`).
fn check_moves(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    let nf = f.blocks.len();
    if g.blocks.len() < nf || g.val_types.get(..f.val_types.len()) != Some(&f.val_types[..]) {
        return false;
    }
    let mut is_moved = vec![Vec::new(); nf];
    for (b, blk) in f.blocks.iter().enumerate() {
        is_moved[b] = vec![false; blk.instrs.len()];
    }
    let mut placed: Vec<Vec<Option<SsaInstr>>> = g.blocks.iter().map(|b| vec![None; b.instrs.len()]).collect();
    for m in &h.points.moved {
        let Some(i) = f.blocks.get(m.from_block as usize).and_then(|b| b.instrs.get(m.from_index as usize)) else {
            return false;
        };
        is_moved[m.from_block as usize][m.from_index as usize] = true;
        let Some(slot) = placed.get_mut(m.to_block as usize).and_then(|b| b.get_mut(m.to_index as usize)) else {
            return false;
        };
        *slot = Some(i.clone());
    }
    let mut out = f.clone();
    out.val_types = g.val_types.clone();
    for (b, slots) in placed.into_iter().enumerate() {
        let mut stay = if b < nf {
            f.blocks[b].instrs.iter().zip(&is_moved[b]).filter(|(_, m)| !**m).map(|(i, _)| i.clone()).collect::<Vec<_>>()
        } else {
            Vec::new()
        }
        .into_iter();
        let instrs: Option<Vec<SsaInstr>> = slots.into_iter().map(|s| s.or_else(|| stay.next())).collect();
        let Some(instrs) = instrs else { return false };
        if stay.next().is_some() {
            return false;
        }
        if b < nf {
            out.blocks[b].instrs = instrs;
        } else {
            let mut nb = g.blocks[b].clone();
            nb.instrs = instrs;
            out.blocks.push(nb);
        }
    }
    let mut gn = g.clone();
    for (ph, hd) in forwarders(g, nf) {
        retarget_all(&mut gn, ph, hd);
        retarget_all(&mut out, ph, hd);
    }
    out == gn
}

fn check_with(apply: fn(&SsaFunction, &Hints) -> Option<SsaFunction>, f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    apply(f, h).as_ref() == Some(g)
}

fn check_remove_unreachable(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    check_with(apply_remove_unreachable, f, h, g)
}

fn check_merges(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    check_with(apply_merges, f, h, g)
}

fn check_tco(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    let hd = h.tco.first().map(|t| t.header);
    let mut out = f.clone();
    out.val_types = g.val_types.clone();
    let Some(entry) = g.blocks.first() else { return false };
    let moved = rewrite::prepend_entry(&mut out, entry.params.clone(), Vec::new(), entry.params.clone());
    if Some(moved) != hd {
        return false;
    }
    for (b, blk) in out.blocks.iter_mut().enumerate() {
        if let SsaTerm::TailCallDirect { callee, args } = &blk.term {
            if *callee == f.id {
                let args = args.clone();
                if h.inserted.iter().any(|x| x.block as usize == b && x.index as usize == blk.instrs.len()) {
                    blk.instrs.push(SsaInstr::RedsCheck { cost: 1 });
                }
                blk.term = SsaTerm::Jump { target: BlockId(moved), args };
            }
        }
    }
    out == *g
}

fn check_bsm(f: &SsaFunction, h: &Hints, g: &SsaFunction) -> bool {
    let mut out = f.clone();
    out.val_types = g.val_types.clone();
    let mut subst = rewrite::identity_subst(g.val_types.len());
    for e in &h.edge_hoists {
        let Some(SsaInstr::Prim { dsts, args, fail, .. }) =
            f.blocks.get(e.header as usize).and_then(|b| b.instrs.get(e.from_index as usize)).cloned()
        else {
            return false;
        };
        subst[dsts[0].0 as usize] = args[0];
        for &(p, _, nm) in &e.copies {
            let Some(blk) = out.blocks.get_mut(p as usize) else { return false };
            let a = match &mut blk.term {
                SsaTerm::Jump { args: ja, .. } => match ja.get_mut(e.param_index as usize) {
                    Some(x) => std::mem::replace(x, ValId(nm)),
                    None => return false,
                },
                _ => return false,
            };
            blk.instrs.push(SsaInstr::Prim { dsts: vec![ValId(nm)], op: PrimOp::BsStartMatch, args: vec![a], fail });
        }
    }
    // Remove the header starts (indices are `f`'s; copies are only appended at block ends).
    for e in &h.edge_hoists {
        let blk = &mut out.blocks[e.header as usize];
        let fl = f.blocks[e.header as usize].instrs.len();
        let tail: Vec<SsaInstr> = blk.instrs.split_off(fl);
        blk.instrs.remove(e.from_index as usize);
        blk.instrs.extend(tail);
    }
    rewrite::apply_subst(&mut out, &mut subst);
    out == *g
}

// ---------------------------------------------------------------------------------
// Instrumented pipeline.

struct Ctx {
    tally: Vec<Cov>,
    module: String,
    /// Facts `licm` runs with, for its certificate.
    facts: Option<cert::FactView>,
    /// CFG-preserving stages: `cut::identity_cert(f)` checked against each changed output.
    same: Vec<SameCov>,
    /// Harness mode: no mutants or swapped-pair robustness checks, no hint completeness
    /// (measures generation and validation only).
    quick: bool,
    /// Quick mode: functions whose replay differs from the production optimizer's output.
    diverged: u64,
    /// `Some`: the mutant checks are collected here and run after the replay (`Deferred`);
    /// `None`: they run inline, seeded with this context's own changed counts.
    deferred: Option<Vec<Deferred>>,
}

/// A no-panic check on the mutants of a changed output. Its seed is the pass's changed count
/// at that point of a sequential replay of the corpus: `n` within the module, plus the changed
/// counts of the modules before it (known once every module has replayed, in any order).
enum Deferred {
    Check { pass: usize, n: u64, f: Arc<SsaFunction>, g: Arc<SsaFunction>, derive: Derive },
    Spec { n: u64, f: Arc<SsaFunction>, g: Arc<SsaFunction>, created: Vec<SsaFunction>, first: u32 },
}

fn fn_rows(f: &SsaFunction) -> usize {
    f.blocks.iter().map(|b| b.instrs.len() + 1).sum()
}

impl Deferred {
    fn weight(&self) -> usize {
        match self {
            Deferred::Check { f, g, .. } => fn_rows(f) + fn_rows(g),
            Deferred::Spec { f, g, created, .. } => fn_rows(f) + fn_rows(g) + created.iter().map(fn_rows).sum::<usize>(),
        }
    }

    /// Runs the check with the changed counts `before` of the modules before this one; returns
    /// the number of mutants.
    fn run(&self, module: &str, before: &[u64]) -> u64 {
        match self {
            Deferred::Check { pass, n, f, g, derive } => mutant_checks(module, *pass, before[*pass] + n, f, g, *derive),
            Deferred::Spec { n, f, g, created, first } => spec_mutant_checks(module, before[7] + n, f, g, created, *first),
        }
    }
}

/// `derive(f, m)` does not panic on the mutants of `g` (pass `pass`, `n`th changed call).
fn mutant_checks(module: &str, pass: usize, n: u64, f: &SsaFunction, g: &SsaFunction, derive: Derive) -> u64 {
    let ms = mutants(g, n.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    for (k, m) in ms.iter().enumerate() {
        no_panic(&format!("{} mutant {k} of {module}", PASSES[pass]), || derive(f, m));
    }
    ms.len() as u64
}

/// `derive_spec_loops` does not panic on the mutants of `g` and of the first resume function.
fn spec_mutant_checks(module: &str, n: u64, f: &SsaFunction, g: &SsaFunction, created: &[SsaFunction], first: u32) -> u64 {
    let seed = n.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let ms = mutants(g, seed);
    for (k, m) in ms.iter().enumerate() {
        no_panic(&format!("spec_loops mutant {k} of {module}"), || derive::derive_spec_loops(f, m, created, first));
    }
    let rs = mutants(&created[0], seed ^ 1);
    for (k, m) in rs.iter().enumerate() {
        let mut c = created.to_vec();
        c[0] = m.clone();
        no_panic(&format!("spec_loops resume-fn mutant {k} of {module}"), || derive::derive_spec_loops(f, g, &c, first));
    }
    (ms.len() + rs.len()) as u64
}

/// One CFG-preserving stage over the corpus.
#[derive(Default)]
struct SameCov {
    name: &'static str,
    calls: u64,
    changed: u64,
    /// Changed outputs whose block count or per-block edges differ from the input.
    cfg_changed: u64,
    valid: u64,
    /// `check_structure` result code -> count, over the rejected ones.
    codes: std::collections::BTreeMap<u8, u64>,
    misses: Vec<String>,
    /// `validate_cut` result code -> count, over the structurally valid ones.
    vcodes: std::collections::BTreeMap<u8, u64>,
    vmisses: Vec<String>,
    gen_ns: u64,
    check_ns: u64,
    bytes: u64,
    why: std::collections::BTreeMap<String, u64>,
    ep: Eplus,
}

/// `to` extended with `from` up to `cap` entries (the cap the replay pushes with).
fn capped(to: &mut Vec<String>, from: Vec<String>, cap: usize) {
    let room = cap.saturating_sub(to.len());
    to.extend(from.into_iter().take(room));
}

impl SameCov {
    /// As `Cov::append`.
    fn append(&mut self, o: SameCov) {
        self.calls += o.calls;
        self.changed += o.changed;
        self.cfg_changed += o.cfg_changed;
        self.valid += o.valid;
        self.gen_ns += o.gen_ns;
        self.check_ns += o.check_ns;
        self.bytes += o.bytes;
        self.ep.merge(o.ep);
        for (k, v) in o.codes {
            *self.codes.entry(k).or_default() += v;
        }
        for (k, v) in o.vcodes {
            *self.vcodes.entry(k).or_default() += v;
        }
        for (k, v) in o.why {
            *self.why.entry(k).or_default() += v;
        }
        capped(&mut self.misses, o.misses, 5);
        capped(&mut self.vmisses, o.vmisses, 5);
    }

    fn merge(&mut self, o: SameCov) {
        self.calls += o.calls;
        self.changed += o.changed;
        self.cfg_changed += o.cfg_changed;
        self.valid += o.valid;
        self.gen_ns += o.gen_ns;
        self.check_ns += o.check_ns;
        self.bytes += o.bytes;
        self.ep.merge(o.ep);
        for (k, v) in o.codes {
            *self.codes.entry(k).or_default() += v;
        }
        for (k, v) in o.vcodes {
            *self.vcodes.entry(k).or_default() += v;
        }
        for (k, v) in o.why {
            *self.why.entry(k).or_default() += v;
        }
        for m in o.vmisses.into_iter().chain(o.misses) {
            if self.vmisses.len() < 8 {
                self.vmisses.push(m);
            }
        }
    }
}

fn same_edges(f: &SsaFunction, g: &SsaFunction) -> bool {
    f.blocks.len() == g.blocks.len() && (0..f.blocks.len()).all(|b| cut::block_edges(&f.blocks[b]) == cut::block_edges(&g.blocks[b]))
}

/// The certificate of pass `pass` (the seven with one so far).
fn cert_for(pass: usize, f: &SsaFunction, g: &SsaFunction, h: &Hints, fv: Option<&cert::FactView>) -> Option<Option<cut::CutCert>> {
    match pass {
        0 => Some(cert::cert_remove_unreachable(f, g, h)),
        1 => Some(cert::cert_merge_blocks(f, g, h)),
        2 => Some(cert::cert_tco(f, g, h)),
        3 => Some(cert::cert_bsm_hoist(f, g, h)),
        4 => Some(fv.and_then(|fv| cert::cert_licm(f, g, h, fv))),
        5 => Some(cert::cert_sink(f, g, h)),
        6 => Some(cert::cert_unroll(f, g, h)),
        _ => None,
    }
}

/// Returns `(old, new)` when `f` differs from `prev`, cloning `f` only once and updating
/// `prev` so consecutive passes share the same snapshot.
fn take_change(prev: &mut Arc<SsaFunction>, f: &SsaFunction) -> Option<(Arc<SsaFunction>, Arc<SsaFunction>)> {
    if **prev == *f {
        None
    } else {
        let next = Arc::new(f.clone());
        let old = std::mem::replace(prev, next.clone());
        Some((old, next))
    }
}

impl Ctx {
    fn same_cfg_idx(&mut self, name: &'static str) -> usize {
        match self.same.iter().position(|c| c.name == name) {
            Some(k) => k,
            None => {
                self.same.push(SameCov { name, ..Default::default() });
                self.same.len() - 1
            }
        }
    }

    fn same_cfg_noop(&mut self, name: &'static str) {
        let k = self.same_cfg_idx(name);
        self.same[k].calls += 1;
    }

    fn same_cfg_step(&mut self, name: &'static str, prev: &mut Arc<SsaFunction>, f: &SsaFunction) {
        let Some((old, next)) = take_change(prev, f) else {
            self.same_cfg_noop(name);
            return;
        };
        let k = self.same_cfg_idx(name);
        let cov = &mut self.same[k];
        cov.calls += 1;
        let f = old.as_ref();
        let g = next.as_ref();
        cov.changed += 1;
        if !same_edges(f, g) {
            cov.cfg_changed += 1;
        }
        // `identity_cert` when the edges are unchanged; otherwise the arm-mapped certificate
        // (`cert::cert_same_blocks`); 255: no certificate. The swapped pair must not panic.
        let fv = self.facts.as_ref();
        if !self.quick {
            let _ = cert::cert_same_blocks(g, f, fv);
        }
        let t0 = std::time::Instant::now();
        let same_params = f.blocks.len() == g.blocks.len() && (0..f.blocks.len()).all(|b| f.blocks[b].params == g.blocks[b].params);
        // Arm-mapped first: a block whose edges are unchanged may still have reordered failing
        // rows (schedule), which the identity certificate numbers wrongly.
        let c = match cert::cert_same_blocks(f, g, fv) {
            Some(c) => Some(c),
            None if same_edges(f, g) && same_params => Some(cut::identity_cert(f)),
            None => None,
        };
        cov.gen_ns += t0.elapsed().as_nanos() as u64;
        if let Some(c) = &c {
            cov.bytes += cert_bytes(c);
        }
        let code = match &c {
            Some(c) => cut::check_structure(f, g, c),
            None => {
                dump_reject(name, 255, &self.module, f, g, &cut::identity_cert(f));
                255
            }
        };
        if let (0, Some(c)) = (code, &c) {
            let t1 = std::time::Instant::now();
            let v = validate(f, g, c, fv);
            cov.check_ns += t1.elapsed().as_nanos() as u64;
            if v == 0 {
                cov.ep.run(&self.module, f, g, c);
            }
            if v != 0 {
                if self.quick {
                    let k = why_key(f, g, c, v);
                    dump_reject(&format!("{name}__{k}"), v, &self.module, f, g, c);
                    *cov.why.entry(k).or_default() += 1;
                    if name.starts_with("fold") || name == "peephole" {
                        *cov.why.entry(format!("shape: {}", shape_features(f, g))).or_default() += 1;
                    }
                } else {
                    dump_reject(name, v, &self.module, f, g, c);
                }
            }
            *cov.vcodes.entry(v).or_default() += 1;
            if v != 0 && cov.vmisses.len() < 5 {
                cov.vmisses.push(format!("{} fun_atom {} code {v} ({} -> {} blocks)", self.module, f.fun_atom, f.blocks.len(), g.blocks.len()));
            }
        }
        if code == 0 {
            cov.valid += 1;
        } else {
            *cov.codes.entry(code).or_default() += 1;
            if cov.misses.len() < 5 {
                cov.misses.push(format!("{} fun_atom {} code {code} ({} -> {} blocks)", self.module, f.fun_atom, f.blocks.len(), g.blocks.len()));
            }
        }
    }

    fn check_noop(&mut self, pass: usize) {
        self.tally[pass].calls += 1;
    }

    fn check_step(&mut self, pass: usize, prev: &mut Arc<SsaFunction>, f: &SsaFunction, derive: Derive, complete: Check) {
        let Some((old, next)) = take_change(prev, f) else {
            self.check_noop(pass);
            return;
        };
        let cov = &mut self.tally[pass];
        cov.calls += 1;
        let f = old.as_ref();
        let g = next.as_ref();
        cov.changed += 1;
        // Hints are untrusted input: deriving from a mismatched pair or a malformed output must
        // not panic.
        if !self.quick {
            let _ = derive(g, f);
            match &mut self.deferred {
                Some(d) => d.push(Deferred::Check { pass, n: cov.changed, f: Arc::clone(&old), g: Arc::clone(&next), derive }),
                None => {
                    mutant_checks(&self.module, pass, cov.changed, f, g, derive);
                }
            }
        }
        let t0 = std::time::Instant::now();
        let h = derive(f, g);
        let derive_ns = t0.elapsed().as_nanos() as u64;
        if let Ok(dir) = std::env::var("P4_DUMPU") {
            if !h.unroll.is_empty() {
                let _ = std::fs::create_dir_all(&dir);
                let p = Path::new(&dir).join(format!("unroll_{}_{}.txt", self.module.replace('/', "_"), cov.changed));
                let _ = std::fs::write(&p, format!("{} fun_atom {}\n== f ==\n{f:#?}\n== g ==\n{g:#?}\n", self.module, f.fun_atom));
            }
        }
        for u in &h.unroll {
            eprintln!(
                "unroll group in {}: bs {} reductions {} resumes {}",
                self.module,
                u.bs_ctx_param != u32::MAX,
                u.reductions.len(),
                h.resumes.resumes.len()
            );
        }
        if self.quick || (!is_empty(&h) && complete(f, &h, g)) {
            cov.complete += 1;
        } else if cov.misses.len() < 20 {
            cov.misses.push(format!("{} fun_atom {} ({} -> {} blocks)", self.module, f.fun_atom, f.blocks.len(), g.blocks.len()));
        }
        // Certificates are built from untrusted pairs too: never panic.
        if !self.quick {
            let _ = cert_for(pass, g, f, &h, self.facts.as_ref());
        }
        let declined = pass == 6 && (!h.resumes.resumes.is_empty() || h.unroll.iter().any(|u| u.bs_ctx_param != u32::MAX));
        if declined {
            cov.declined += 1;
        } else if let Some(c) = {
            let t1 = std::time::Instant::now();
            let c = cert_for(pass, f, g, &h, self.facts.as_ref());
            cov.gen_ns += derive_ns + t1.elapsed().as_nanos() as u64;
            c
        } {
            cov.certs += 1;
            if let Some(c) = &c {
                cov.bytes += cert_bytes(c);
            }
            let code = match &c {
                Some(c) => cut::check_structure(f, g, c),
                None => u8::MAX,
            };
            if let (0, Some(c)) = (code, &c) {
                let t2 = std::time::Instant::now();
                let v = validate(f, g, c, self.facts.as_ref());
                cov.check_ns += t2.elapsed().as_nanos() as u64;
                if v == 0 {
                    cov.ep.run(&self.module, f, g, c);
                }
                if v != 0 {
                    if self.quick {
                        let k = why_key(f, g, c, v);
                        dump_reject(&format!("{}__{k}", PASSES[pass]), v, &self.module, f, g, c);
                        *cov.why.entry(k).or_default() += 1;
                    } else {
                        dump_reject(PASSES[pass], v, &self.module, f, g, c);
                    }
                }
                *cov.vcodes.entry(v).or_default() += 1;
                if v != 0 && cov.vmisses.len() < 5 {
                    cov.vmisses.push(format!("{} fun_atom {} code {v} ({} -> {} blocks)", self.module, f.fun_atom, f.blocks.len(), g.blocks.len()));
                }
            }
            if code == 0 {
                cov.cert_valid += 1;
            } else if cov.cert_misses.len() < 20 {
                cov.cert_misses.push(format!("{} fun_atom {} code {code} ({} -> {} blocks)", self.module, f.fun_atom, f.blocks.len(), g.blocks.len()));
            }
        }
    }

    fn check_spec_step(&mut self, prev: &mut Arc<SsaFunction>, f: &SsaFunction, created: &[SsaFunction], first: u32) {
        let cov = &mut self.tally[7];
        cov.calls += 1;
        if created.is_empty() {
            assert_eq!(**prev, *f, "spec_loops changed a function without creating a resume function");
            return;
        }
        let next = Arc::new(f.clone());
        let old = std::mem::replace(prev, next.clone());
        let f = old.as_ref();
        let g = next.as_ref();
        cov.changed += 1;
        let _ = derive::derive_spec_loops(g, f, created, first);
        let _ = derive::derive_spec_loops(f, g, &created[..created.len() - 1], first);
        match &mut self.deferred {
            Some(d) => d.push(Deferred::Spec { n: cov.changed, f: Arc::clone(&old), g: Arc::clone(&next), created: created.to_vec(), first }),
            None => {
                spec_mutant_checks(&self.module, cov.changed, f, g, created, first);
            }
        }
        for wrong in [0, first.wrapping_add(1), u32::MAX] {
            no_panic("spec_loops first_id", || derive::derive_spec_loops(f, g, created, wrong));
        }
        let h = derive::derive_spec_loops(f, g, created, first);
        if check_spec(f, g, created, &h) {
            cov.complete += 1;
        } else if cov.misses.len() < 20 {
            cov.misses.push(format!("{} fun_atom {} ({} -> {} blocks)", self.module, f.fun_atom, f.blocks.len(), g.blocks.len()));
        }
    }

    fn cleanup(&mut self, prev: &mut Arc<SsaFunction>, f: &mut SsaFunction) {
        rewrite::remove_unreachable(f);
        self.check_step(0, prev, f, derive::derive_remove_unreachable, check_remove_unreachable);
        if rewrite::merge_blocks(f) > 0 {
            self.check_step(1, prev, f, derive::derive_merge_blocks, check_merges);
        } else {
            assert!(**prev == *f, "merge_blocks returned 0 but modified function");
            self.check_noop(1);
        }
        rewrite::remove_unreachable(f);
        self.check_step(0, prev, f, derive::derive_remove_unreachable, check_remove_unreachable);
        for _ in 0..2 {
            rewrite::dce(f);
            self.same_cfg_step("dce", prev, f);
        }
        if rewrite::schedule_coalesce_adjacent_arith(f) > 0 {
            self.same_cfg_step("schedule", prev, f);
        } else {
            assert!(**prev == *f, "schedule_coalesce_adjacent_arith returned 0 but modified function");
            self.same_cfg_noop("schedule");
        }
    }
}

/// `optimize_program_with_stats` with every `rewrite::cleanup` instrumented. Asserts at the
/// end that the replay produced the same program as the real optimizer.
fn replay(ctx: &mut Ctx, prog: &SsaProgram, w: &beamc_core::witness::ProgramWitness) {
    let Ok(mut run) = opt::opt_begin(prog, w) else { return };
    if run.fell_back || run.empty {
        return;
    }
    // Step 4: fold_one.
    for i in 0..run.p.functions.len() {
        let mut prev = Arc::new(run.p.functions[i].clone());
        fold::fold_function(&mut run.p, i, &mut run.fx, true);
        ctx.same_cfg_step("fold (fold_one)", &mut prev, &run.p.functions[i]);
        ctx.cleanup(&mut prev, &mut run.p.functions[i]);
    }
    opt::opt_fold_done(&mut run);
    opt::opt_checkpoint(&mut run);
    // Steps 5-6.
    if !run.fell_back {
        opt::opt_inline(&mut run);
        for i in 0..run.p.functions.len() {
            let mut prev = Arc::new(run.p.functions[i].clone());
            run.st.tco_loops += opt::tco::tco(&mut run.p, i, &mut run.fx);
            ctx.check_step(2, &mut prev, &run.p.functions[i], derive::derive_tco, check_tco);
            let h = opt::bsm::hoist_starts(&mut run.p.functions[i], &mut run.fx, i);
            ctx.check_step(3, &mut prev, &run.p.functions[i], derive::derive_bsm_hoist, check_bsm);
            if h > 0 {
                run.st.bs_starts_hoisted += h;
                ctx.cleanup(&mut prev, &mut run.p.functions[i]);
            }
        }
        opt::opt_tco_done(&mut run);
    }
    opt::opt_checkpoint(&mut run);
    let w2 = w.clone();
    opt::opt_sroa_dualabi(&mut run, &w2);
    opt::opt_checkpoint(&mut run);
    opt::opt_prepare_rounds(&mut run);
    if opt::rounds_enabled(&run) {
        for round in 0..opt::SCALAR_ROUNDS {
            let mut i = 0;
            while i < run.p.functions.len() {
                let mut prev = Arc::new(run.p.functions[i].clone());
                scalar_pre(ctx, &mut prev, &mut run.p, &mut run.fx, i, &mut run.st);
                if round == 1 {
                    let n0 = run.p.functions.len();
                    let created = spec::spec_loops(&mut run.p, i, &mut run.fx, &run.no_spec);
                    ctx.check_spec_step(&mut prev, &run.p.functions[i], &run.p.functions[n0..], n0 as u32);
                    for &c in &created {
                        run.no_spec.insert(c);
                        let o = run.origin[i];
                        run.origin.push(o);
                    }
                    run.st.spec_loops += created.len() as u32;
                    if !created.is_empty() {
                        ctx.cleanup(&mut prev, &mut run.p.functions[i]);
                    }
                }
                scalar_post(ctx, &mut prev, &mut run.p, &mut run.fx, i, &mut run.st);
                i += 1;
            }
            opt::opt_end_round(&mut run, round);
        }
    }
    if !run.fell_back {
        for i in 0..run.p.functions.len() {
            let f = &mut run.p.functions[i];
            let mut prev = Arc::new(f.clone());
            ctx.cleanup(&mut prev, f);
            // `rewrite::forward_single_pred_params`, split at the unroll step.
            forward_only(f);
            ctx.same_cfg_step("forward", &mut prev, f);
            spec::unroll_counted(f);
            ctx.check_step(6, &mut prev, f, derive::derive_unroll, check_unroll);
            if rewrite::remat_consts(f) > 0 {
                ctx.same_cfg_step("remat", &mut prev, f);
            } else {
                assert!(*prev == *f, "remat_consts returned 0 but modified function");
                ctx.same_cfg_noop("remat");
            }
            ctx.cleanup(&mut prev, f);
        }
    }
    // Same program as the real optimizer (before the final flag sanitizing / validation).
    let (real, _) = opt::optimize_program_with_stats(prog, w).expect("optimizer");
    if !run.fell_back && real.functions.len() == run.p.functions.len() {
        for (a, b) in real.functions.iter().zip(&run.p.functions) {
            if ctx.quick {
                // Production keeps a stage's input where its certificate is rejected; the replay
                // always takes the output, so later stages may see other functions (counted).
                if a.blocks != b.blocks {
                    ctx.diverged += 1;
                }
            } else {
                assert_eq!(a.blocks, b.blocks, "replay diverged from the optimizer in {}", ctx.module);
            }
        }
    }
}

fn scalar_pre(ctx: &mut Ctx, prev: &mut Arc<SsaFunction>, p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    fx.reset_exec_one(p, i);
    fold::canon_cmps(p, i, fx);
    ctx.same_cfg_step("canon_cmps", prev, &p.functions[i]);
    fold::local_fixpoint(p, i, fx);
    ctx.same_cfg_step("fold (local_fixpoint)", prev, &p.functions[i]);
    fold::fold_function(p, i, fx, false);
    ctx.same_cfg_step("fold (rounds)", prev, &p.functions[i]);
    ctx.cleanup(prev, &mut p.functions[i]);
    ctx.facts = Some(cert::FactView::of(fx, i, prev));
    st.sroa_phis += sroa::sroa_phis(p, i, fx);
    ctx.same_cfg_step("sroa_phis", prev, &p.functions[i]);
    ctx.facts = None;
    ctx.facts = Some(cert::FactView::of(fx, i, prev));
    st.unboxed += unbox::unbox(p, i, fx);
    ctx.same_cfg_step("unbox", prev, &p.functions[i]);
    ctx.facts = None;
    ctx.cleanup(prev, &mut p.functions[i]);
}

fn scalar_post(ctx: &mut Ctx, prev: &mut Arc<SsaFunction>, p: &mut SsaProgram, fx: &mut facts::Facts, i: usize, st: &mut OptStats) {
    fold::peephole(p, i, fx);
    ctx.same_cfg_step("peephole", prev, &p.functions[i]);
    st.gvn_removed += gvn::gvn(p, i);
    ctx.same_cfg_step("gvn", prev, &p.functions[i]);
    ctx.cleanup(prev, &mut p.functions[i]);
    fold::local_fixpoint(p, i, fx);
    ctx.same_cfg_step("fold (post-gvn)", prev, &p.functions[i]);
    ctx.facts = Some(cert::FactView::of(fx, i, prev));
    st.licm_hoisted += licm::licm(p, i, fx);
    ctx.check_step(4, prev, &p.functions[i], derive::derive_licm, check_moves);
    ctx.facts = None;
    ctx.cleanup(prev, &mut p.functions[i]);
    st.boxes_sunk += sink::sink_boxes(&mut p.functions[i]);
    ctx.check_step(5, prev, &p.functions[i], derive::derive_sink, check_moves);
}

/// Tracked `.beam` files (`git ls-files`), or every `.beam` under the tree outside `target/`
/// (a checkout without a git index, such as a synced mirror).
fn corpus(root: &Path) -> Vec<PathBuf> {
    let git = std::process::Command::new("git").args(["ls-files", "*.beam"]).current_dir(root).output();
    if let Ok(o) = git {
        if o.status.success() && !o.stdout.is_empty() {
            return String::from_utf8(o.stdout).unwrap().lines().map(|l| root.join(l)).collect();
        }
    }
    let mut out = Vec::new();
    let mut work = vec![root.to_path_buf()];
    while let Some(d) = work.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for e in rd.flatten() {
            let p = e.path();
            let name = e.file_name();
            let name = name.to_string_lossy();
            if p.is_dir() {
                if name != "target" && !name.starts_with('.') {
                    work.push(p);
                }
            } else if name.ends_with(".beam") {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

fn report(name: &str, c: &Cov) -> bool {
    let pct = if c.changed == 0 { 100.0 } else { 100.0 * c.complete as f64 / c.changed as f64 };
    eprintln!("{name}: calls {} changed {} complete {} ({pct:.2}%)", c.calls, c.changed, c.complete);
    for m in &c.misses {
        eprintln!("  miss: {m}");
    }
    if c.certs > 0 {
        eprintln!(
            "{name}: certificates {} structurally valid {} validate_cut {:?} declined {}",
            c.certs, c.cert_valid, c.vcodes, c.declined
        );
        for m in &c.vmisses {
            eprintln!("  validate miss: {m}");
        }
        for m in &c.cert_misses {
            eprintln!("  cert miss: {m}");
        }
    }
    c.complete == c.changed && c.cert_valid == c.certs
}

/// Replays one module of the corpus with deferred mutant checks; `None` if it does not decode
/// or lift (not counted).
fn replay_module(root: &Path, path: &Path) -> Option<Ctx> {
    let bytes = std::fs::read(path).ok()?;
    let m = decode_module(&bytes).ok()?;
    let beam = BeamProgram { modules: vec![m] };
    let ssa = lift_program(&beam).ok()?;
    let w = beamc_oracle::plan_program(&beam, &ssa);
    let mut ctx = Ctx {
        tally: (0..PASSES.len()).map(|_| Cov::default()).collect(),
        module: path.strip_prefix(root).unwrap_or(path).display().to_string(),
        facts: None,
        same: Vec::new(),
        quick: false,
        diverged: 0,
        deferred: Some(Vec::new()),
    };
    replay(&mut ctx, &ssa, &w);
    Some(ctx)
}

/// Runs `work(i)` for every `i` in `order` on up to 8 threads, each taking the next index from
/// a shared counter; the results come back indexed by `i`.
fn par_indexed<T: Send>(n: usize, order: &[usize], work: impl Fn(usize) -> T + Sync) -> Vec<Option<T>> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(8);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut out: Vec<Option<T>> = (0..n).map(|_| None).collect();
    std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let mut done = Vec::new();
                    while let Some(&i) = order.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                        done.push((i, work(i)));
                    }
                    done
                })
            })
            .collect();
        for w in workers {
            for (i, r) in w.join().unwrap_or_else(|e| std::panic::resume_unwind(e)) {
                out[i] = Some(r);
            }
        }
    });
    out
}

#[test]
fn derived_hints_are_complete_on_the_repo_corpus() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let files = corpus(&root);
    assert!(files.len() >= 100, "corpus not found ({} files)", files.len());
    // Modules replay side by side, largest first (their sizes differ a lot); the tallies are
    // added in corpus order, so the counts and miss lists are those of one sequential replay.
    let mut order: Vec<usize> = (0..files.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(std::fs::metadata(&files[i]).map_or(0, |m| m.len())));
    let runs = par_indexed(files.len(), &order, |i| replay_module(&root, &files[i]));
    let mut tally: Vec<Cov> = (0..PASSES.len()).map(|_| Cov::default()).collect();
    let mut same: Vec<SameCov> = Vec::new();
    let mut modules = 0;
    // Mutant checks with the changed counts of the modules before theirs.
    let mut deferred: Vec<(String, Vec<u64>, Deferred)> = Vec::new();
    for ctx in runs.into_iter().flatten().flatten() {
        modules += 1;
        let before: Vec<u64> = tally.iter().map(|c| c.changed).collect();
        for d in ctx.deferred.into_iter().flatten() {
            deferred.push((ctx.module.clone(), before.clone(), d));
        }
        for (k, c) in ctx.tally.into_iter().enumerate() {
            tally[k].append(c);
        }
        for c in ctx.same {
            match same.iter().position(|x| x.name == c.name) {
                Some(k) => same[k].append(c),
                None => same.push(c),
            }
        }
    }
    let mut order: Vec<usize> = (0..deferred.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(deferred[i].2.weight()));
    let mutants: u64 = par_indexed(deferred.len(), &order, |i| deferred[i].2.run(&deferred[i].0, &deferred[i].1))
        .into_iter()
        .flatten()
        .sum();
    eprintln!("modules replayed: {modules} of {}", files.len());
    eprintln!("mutant checks: {} changed outputs, {mutants} mutants", deferred.len());
    for c in &same {
        eprintln!(
            "same-cfg {}: calls {} changed {} cfg_changed {} valid {} rejected {:?} validate_cut {:?}",
            c.name, c.calls, c.changed, c.cfg_changed, c.valid, c.codes, c.vcodes
        );
        for m in &c.vmisses {
            eprintln!("  validate miss: {m}");
        }
        for m in &c.misses {
            eprintln!("  same-cfg miss: {m}");
        }
    }
    let mut ok = true;
    for (k, name) in PASSES.iter().enumerate() {
        ok &= report(name, &tally[k]);
        assert!(tally[k].changed > 0, "{name} never changed a function: the replay does not exercise it");
    }
    assert!(ok, "incomplete derived hints");
}

/// Acceptance harness (P4, E⁺ measurement): every `.beam` under `P4_CORPUS_DIR` (default
/// `corpus-otp/` at the repo root), replayed module by module on all cores in quick mode. Per
/// stage: changed functions, certificates, structurally valid, engine accepts
/// (`validate_cut == VALID`), declined, rejection codes, estimated certificate bytes and
/// generation / check time. The checker column joins when P1's `certfmt` checker lands.
/// `cargo test --release -p beamc-oracle --test opt_hints_corpus -- --ignored --nocapture harness`
#[test]
#[ignore]
fn harness() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = std::env::var("P4_CORPUS_DIR").map(PathBuf::from).unwrap_or_else(|_| root.join("corpus-otp"));
    let mut files = Vec::new();
    let mut work = vec![dir.clone()];
    while let Some(d) = work.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                work.push(p);
            } else if p.extension().is_some_and(|x| x == "beam") {
                files.push(p);
            }
        }
    }
    files.sort();
    assert!(!files.is_empty(), "no .beam under {}", dir.display());
    let next = std::sync::Mutex::new(0usize);
    let done: std::sync::Mutex<(Vec<Cov>, Vec<SameCov>, u64, u64)> =
        std::sync::Mutex::new(((0..PASSES.len()).map(|_| Cov::default()).collect(), Vec::new(), 0, 0));
    let nt = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let t0 = std::time::Instant::now();
    std::thread::scope(|s| {
        for _ in 0..nt {
            s.spawn(|| loop {
                let i = {
                    let mut g = next.lock().unwrap();
                    let i = *g;
                    *g += 1;
                    i
                };
                if i >= files.len() {
                    break;
                }
                let path = &files[i];
                let Ok(bytes) = std::fs::read(path) else { continue };
                let Ok(m) = decode_module(&bytes) else { continue };
                let beam = BeamProgram { modules: vec![m] };
                let Ok(ssa) = lift_program(&beam) else { continue };
                let w = beamc_oracle::plan_program(&beam, &ssa);
                let mut ctx = Ctx {
                    tally: (0..PASSES.len()).map(|_| Cov::default()).collect(),
                    module: path.strip_prefix(&dir).unwrap_or(path).display().to_string(),
                    facts: None,
                    same: Vec::new(),
                    quick: true,
                    diverged: 0,
                    deferred: None,
                };
                replay(&mut ctx, &ssa, &w);
                let mut d = done.lock().unwrap();
                for (k, c) in ctx.tally.into_iter().enumerate() {
                    d.0[k].merge(c);
                }
                for c in ctx.same {
                    match d.1.iter().position(|x| x.name == c.name) {
                        Some(k) => d.1[k].merge(c),
                        None => d.1.push(c),
                    }
                }
                d.2 += 1;
                d.3 += ctx.diverged;
            });
        }
    });
    let (tally, same, modules, diverged) = done.into_inner().unwrap();
    eprintln!(
        "harness: {} modules replayed of {} under {} in {:.1} s on {nt} threads; {diverged} functions differ from production (a rejected stage kept its input there)",
        modules,
        files.len(),
        dir.display(),
        t0.elapsed().as_secs_f64()
    );
    eprintln!("stage\tchanged\tcerts\tstruct_valid\tengine_accept\tdeclined\taccept_%\tbytes\tgen_ms\tcheck_ms\tcodes");
    let row = |name: &str, changed: u64, certs: u64, valid: u64, vcodes: &std::collections::BTreeMap<u8, u64>, declined: u64, bytes: u64, gen: u64, chk: u64| {
        let acc = vcodes.get(&0).copied().unwrap_or(0);
        let pct = if changed == 0 { 100.0 } else { 100.0 * acc as f64 / changed as f64 };
        eprintln!(
            "{name}\t{changed}\t{certs}\t{valid}\t{acc}\t{declined}\t{pct:.2}\t{bytes}\t{:.1}\t{:.1}\t{vcodes:?}",
            gen as f64 / 1e6,
            chk as f64 / 1e6
        );
    };
    for (k, name) in PASSES.iter().enumerate() {
        let c = &tally[k];
        row(name, c.changed, c.certs, c.cert_valid, &c.vcodes, c.declined, c.bytes, c.gen_ns, c.check_ns);
    }
    for c in &same {
        row(&format!("same-cfg {}", c.name), c.changed, c.changed, c.valid, &c.vcodes, 0, c.bytes, c.gen_ns, c.check_ns);
    }
    for (k, name) in PASSES.iter().enumerate() {
        tally[k].ep.line(name);
    }
    for c in &same {
        c.ep.line(&format!("same-cfg {}", c.name));
    }
    eprintln!("rejection classes (code side where kind: count):");
    for (k, name) in PASSES.iter().enumerate() {
        let mut w: Vec<_> = tally[k].why.iter().collect();
        w.sort_by(|a, b| b.1.cmp(a.1));
        for (key, n) in w {
            eprintln!("  why {name}\t{key}\t{n}");
        }
    }
    for c in &same {
        let mut w: Vec<_> = c.why.iter().collect();
        w.sort_by(|a, b| b.1.cmp(a.1));
        for (key, n) in w {
            eprintln!("  why same-cfg {}\t{key}\t{n}", c.name);
        }
    }
    for (k, name) in PASSES.iter().enumerate() {
        for m in &tally[k].vmisses {
            eprintln!("  {name} miss: {m}");
        }
    }
    for c in &same {
        for m in &c.vmisses {
            eprintln!("  same-cfg {} miss: {m}", c.name);
        }
    }
}
