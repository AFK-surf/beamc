//! V3: Witness-verified specialization, Dual ABI unboxing, SROA, FBIP, GVN/LICM/BCE/DCE (Track 3: opus-opt).
//!
//! # Trust model
//! Every input from `beamc-oracle` (facts, inline plans, Dual ABI / SROA plans, escape
//! hints) is *untrusted*. Each one is re-validated here in O(N) (facts: inductive
//! certificate check, `facts::check`; plans: local structural/semantic preconditions)
//! and silently ignored when invalid. After every pass the whole program is re-checked
//! against the IR contract (`wf::check_program`) and the soft real-time invariant (no
//! new `RedsCheck`-free cycle); on any violation the *unoptimized* input is returned.
//!
//! # CoreSSA semantics assumed (Architect-approved, 2026-11-30)
//! * Side exits (`fail` / `overflow` / `exc` / `timeout_bb`) carry no block arguments,
//!   and the defined values of the exiting instruction are not available on them.
//! * `ValType::I64` is a full signed 64-bit integer; `Add/Sub/Mul` on `I64` with
//!   `overflow: Some(bb)` branch on *64-bit* overflow, with `None` they are proven not to
//!   overflow. `BoxI64` of a non-fixnum `i64` yields a bignum (allocated by the backend's own
//!   slow path, no preceding `HeapCheck`); of a fixnum it is a pure tag.
//! * `Add/Sub/Mul` on `Term` with `overflow: None` is full Erlang arithmetic (bignum
//!   slow path, `badarith`); with `Some(bb)` it falls through only for fixnum operands
//!   and a fixnum result.
//! * `UnboxI64` succeeds exactly for fixnum terms. `TupleGet.idx` is 0-based.
//! * `Branch` on a `Term` condition takes `then` iff the condition is the atom `true`.
//! * Functions not in `exports` are reachable only via `CallDirect`/`TailCallDirect`
//!   (closure targets must be listed in `exports` until `MakeFun` exists, see
//!   `callgraph::address_taken`).

// Aeneas-subset style (explicit `Vec::new` + `resize`, explicit `match`/`if`) is preferred
// over the clippy-suggested idioms, which Charon/Aeneas model less directly.
#![allow(
    clippy::slow_vector_initialization,
    clippy::collapsible_match,
    clippy::match_like_matches_macro,
    clippy::vec_init_then_push,
    clippy::manual_unwrap_or_default
)]

pub mod bsm;
pub mod callgraph;
pub mod cfg;
pub mod dualabi;
pub mod escape;
pub mod facts;
pub mod fold;
pub mod gvn;
pub mod inline;
pub mod ir;
pub mod licm;
pub mod regcheck;
pub mod rewrite;
pub mod sink;
pub mod spec;
pub mod specret;
pub mod sroa;
pub mod tco;
pub mod unbox;
pub mod util;
pub mod wf;

use crate::ssa::SsaProgram;
use crate::witness::ProgramWitness;
use crate::CompileError;
use util::BitSet;

/// Counters reported by `optimize_program_with_stats` (for tests and benchmarks).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct OptStats {
    pub facts_accepted: u32,
    pub facts_rejected: u32,
    pub inlined: u32,
    pub tco_loops: u32,
    pub sroa_sites: u32,
    pub dual_abi: u32,
    pub gvn_removed: u32,
    pub licm_hoisted: u32,
    pub unboxed: u32,
    pub sroa_phis: u32,
    pub spec_loops: u32,
    pub escape: escape::EscapeStats,
    pub flags_cleared: u32,
    /// Loop-header `bs_start_match`es moved to the loop entry (`bsm`).
    pub bs_starts_hoisted: u32,
    /// Recursive workers given a speculative unboxed-return clone (`specret`).
    pub spec_returns: u32,
    /// `BoxI64`s moved out of hot blocks to their only (exit) use (`sink`).
    pub boxes_sunk: u32,
    /// `true` when a post-pass validation failed and the input was returned unchanged.
    pub fell_back: bool,
}

pub fn optimize_program(
    prog: &SsaProgram,
    witness: &ProgramWitness,
) -> Result<SsaProgram, CompileError> {
    match optimize_program_with_stats(prog, witness) {
        Ok((p, _)) => Ok(p),
        Err(e) => Err(e),
    }
}

fn reds_free_cycles(p: &SsaProgram) -> BitSet {
    let mut s = BitSet::new(p.functions.len());
    let mut i = 0;
    while i < p.functions.len() {
        if cfg::has_reds_free_cycle(&p.functions[i]) {
            s.insert(i);
        }
        i += 1;
    }
    s
}

/// Soft-RT post-condition: a function may only have a `RedsCheck`-free cycle if the
/// input function it derives from already had one (new functions derive from `origin`).
fn soft_rt_preserved(input_bad: &BitSet, out: &SsaProgram, origin: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < out.functions.len() {
        if cfg::has_reds_free_cycle(&out.functions[i]) {
            let o = if i < origin.len() {
                origin[i] as usize
            } else {
                usize::MAX
            };
            if o == usize::MAX || !input_bad.contains(o) {
                ok = false;
            }
        }
        i += 1;
    }
    ok
}

fn verify_all(p: &SsaProgram) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < p.functions.len() {
        if crate::ssa::verify_function(&p.functions[i]).is_err() {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn track_origins(origin: &mut alloc::vec::Vec<u32>, p: &SsaProgram, src: u32) {
    while origin.len() < p.functions.len() {
        origin.push(src);
    }
}

fn cleanup_all(p: &mut SsaProgram) {
    let mut i = 0;
    while i < p.functions.len() {
        rewrite::cleanup(&mut p.functions[i]);
        i += 1;
    }
}

/// Final, fact-independent cleanup for the backend: trivial-phi forwarding (see
/// `rewrite::forward_single_pred_params`), then the standard cleanup.
fn finish_all(p: &mut SsaProgram) {
    let mut i = 0;
    while i < p.functions.len() {
        rewrite::forward_single_pred_params(&mut p.functions[i]);
        rewrite::cleanup(&mut p.functions[i]);
        i += 1;
    }
}

pub fn optimize_program_with_stats(
    prog: &SsaProgram,
    witness: &ProgramWitness,
) -> Result<(SsaProgram, OptStats), CompileError> {
    wf::check_program(prog)?;
    let mut st = OptStats::default();
    if prog.functions.is_empty() {
        return Ok((prog.clone(), st));
    }
    let input_bad = reds_free_cycles(prog);
    let mut p = prog.clone();
    // 1. Facts certificate.
    let mut fx = facts::check(&p, &witness.value_facts);
    let mut i = 0;
    while i < witness.value_facts.len() {
        let fi = witness.value_facts[i].func.0 as usize;
        if fi < p.functions.len() && fx.accepted.contains(fi) {
            st.facts_accepted += 1;
        } else {
            st.facts_rejected += 1;
        }
        i += 1;
    }
    // 2. Resolve inline plans to stable keys on the input numbering.
    let rec = callgraph::recursive_set(&p);
    let keys = inline::resolve(&p, &witness.inline_sites, &rec);
    // 3. Escape flags (validated) on the input numbering.
    st.escape = escape::apply(&mut p, &fx, &witness.escape_hints, &witness.noescape_params);
    // 4. Interprocedural SCCP application with the certificate's executable sets.
    i = 0;
    while i < p.functions.len() {
        fold::fold_function(&mut p, i, &mut fx, true);
        rewrite::cleanup(&mut p.functions[i]);
        i += 1;
    }
    fx.reset_exec(&p);
    let mut origin: alloc::vec::Vec<u32> = alloc::vec::Vec::new();
    track_origins(&mut origin, &p, 0);
    i = 0;
    while i < origin.len() {
        origin[i] = i as u32;
        i += 1;
    }
    if wf::check_program(&p).is_err() {
        st.fell_back = true;
        return Ok((prog.clone(), st));
    }
    // 5. Inlining (stable keys).
    i = 0;
    while i < keys.len() {
        if inline::inline_site(&mut p, &mut fx, &keys[i]) {
            st.inlined += 1;
        }
        i += 1;
    }
    // 6. TCO -> loops; binary-match loops start their match context before the loop.
    i = 0;
    while i < p.functions.len() {
        st.tco_loops += tco::tco(&mut p, i, &mut fx);
        let h = bsm::hoist_starts(&mut p.functions[i], &mut fx, i);
        if h > 0 {
            st.bs_starts_hoisted += h;
            rewrite::cleanup(&mut p.functions[i]);
        }
        i += 1;
    }
    fx.reset_exec(&p);
    if wf::check_program(&p).is_err() {
        st.fell_back = true;
        return Ok((prog.clone(), st));
    }
    // 7. SROA multi-value returns.
    let mut done = BitSet::new(p.functions.len());
    let before = p.functions.len();
    let mut sroa_wrappers: alloc::vec::Vec<u32> = alloc::vec::Vec::new();
    st.sroa_sites = sroa::sroa(
        &mut p,
        &mut fx,
        &witness.sroa_returns,
        &mut done,
        &mut sroa_wrappers,
    );
    i = before;
    let mut w = 0;
    while i < p.functions.len() && w < sroa_wrappers.len() {
        // Each SROA plan appends one worker; its origin is the wrapper the plan was
        // applied to (wrapper keeps the original FuncId, worker is new). No scanning.
        let wrapper = sroa_wrappers[w] as usize;
        let src = if wrapper < origin.len() { origin[wrapper] } else { wrapper as u32 };
        origin.push(src);
        i += 1;
        w += 1;
    }
    // 8. Dual ABI worker/wrapper.
    let before = p.functions.len();
    let specs = dualabi::dual_abi(&mut p, &mut fx, &witness.type_hints, &mut done);
    st.dual_abi = specs.len() as u32;
    // dualabi appends `worker` (and optionally `generic`) per applied spec; both
    // originate from the wrapper. Fill origin in append order from the specs.
    i = before;
    while i < p.functions.len() {
        // Find the spec whose worker or generic equals `i`. Specs are small (O(dualabi
        // candidates)); linear is fine and stays Aeneas-friendly (no closures).
        let mut src = i as u32;
        let mut s = 0;
        while s < specs.len() {
            let sp = &specs[s];
            let is_worker = sp.worker == i;
            let is_generic = match sp.generic {
                Some(g) => g == i,
                None => false,
            };
            if is_worker || is_generic {
                let wi = sp.wrapper;
                src = if wi < origin.len() { origin[wi] } else { wi as u32 };
            }
            s += 1;
        }
        origin.push(src);
        i += 1;
    }
    if wf::check_program(&p).is_err() {
        st.fell_back = true;
        return Ok((prog.clone(), st));
    }
    // 9. Scalar optimisation rounds. Speculative loop versioning runs in round 1, once
    //    round 0 has forwarded inlined tuple fields (SROA / folding) to plain arithmetic, so
    //    every loop-carried integer (e.g. an accumulator fed by inlined record fields) is
    //    speculated, not only the counters visible before cleanup.
    let mut no_spec = BitSet::new(p.functions.len() + 64);
    i = 0;
    while i < specs.len() {
        if let Some(g) = specs[i].generic {
            no_spec.insert(g);
        }
        i += 1;
    }
    let mut round = 0;
    while round < 3 {
        i = 0;
        while i < p.functions.len() {
            fx.reset_exec_one(&p, i);
            fold::canon_cmps(&mut p, i, &mut fx);
            fold::local_fixpoint(&p, i, &mut fx);
            fold::fold_function(&mut p, i, &mut fx, false);
            rewrite::cleanup(&mut p.functions[i]);
            st.sroa_phis += sroa::sroa_phis(&mut p, i, &mut fx);
            st.unboxed += unbox::unbox(&mut p, i, &mut fx);
            rewrite::cleanup(&mut p.functions[i]);
            if round == 1 {
                let created = spec::spec_loops(&mut p, i, &mut fx, &no_spec);
                let mut c = 0;
                while c < created.len() {
                    no_spec.insert(created[c]);
                    origin.push(origin[i]);
                    c += 1;
                }
                st.spec_loops += created.len() as u32;
                if !created.is_empty() {
                    rewrite::cleanup(&mut p.functions[i]);
                }
            }
            fold::peephole(&mut p, i, &mut fx);
            st.gvn_removed += gvn::gvn(&mut p, i);
            rewrite::cleanup(&mut p.functions[i]);
            st.licm_hoisted += licm::licm(&mut p, i, &mut fx);
            rewrite::cleanup(&mut p.functions[i]);
            st.boxes_sunk += sink::sink_boxes(&mut p.functions[i]);
            i += 1;
        }
        dualabi::redirect_all(&mut p, &mut fx, &specs);
        if round == 0 {
            // Speculative unboxed returns of recursive Dual ABI workers (`fib`), once their
            // self calls have been redirected to themselves.
            i = 0;
            while i < specs.len() {
                let wi = specs[i].worker;
                if let Some(si) = specret::spec_return(&mut p, &mut fx, wi) {
                    origin.push(origin[wi]);
                    no_spec.insert(si);
                    st.spec_returns += 1;
                }
                i += 1;
            }
        }
        round += 1;
    }
    cleanup_all(&mut p);
    finish_all(&mut p);
    st.flags_cleared = escape::sanitize_flags(&mut p, &fx, &witness.noescape_params);
    // 10. Final validation: our IR contract, Track 1's CoreSSA verifier, soft-RT.
    if wf::check_program(&p).is_err() || !verify_all(&p) || !soft_rt_preserved(&input_bad, &p, &origin) {
        st.fell_back = true;
        return Ok((prog.clone(), st));
    }
    Ok((p, st))
}

// `origin_of_clone` was removed in Track 6E R2: SROA/dualabi now report each clone's
// wrapper directly, so the per-clone O(program_size) scan is gone.
