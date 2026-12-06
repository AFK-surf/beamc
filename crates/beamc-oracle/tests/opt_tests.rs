//! Track 3 tests: verified optimizer + untrusted oracle, differential against the
//! reference evaluator in `common` (test-only), adversarial witnesses and fuzzing.

pub mod common;

use beamc_core::abi::{ATOM_BADARITH, ATOM_ERROR, ATOM_OK, EXC_ERROR};
use beamc_core::beam::BeamProgram;
use beamc_core::opt::{self, cfg, regcheck, wf};
use beamc_core::ssa::*;
use beamc_core::witness::*;
use beamc_core::Target;
use common::*;

// ---------------------------------------------------------------------------------
// Programs

/// fib(N) when N < 2 -> N; fib(N) -> fib(N-1) + fib(N-2).   (exported, generic Term)
pub fn fib_program() -> SsaProgram {
    let t = ValType::Term;
    let (mut fb, ps) = Fb::new(0, 10, &[t], &[t]);
    let b0 = BlockId(0);
    let two = fb.small(b0, 2);
    let c = fb.lt(b0, ps[0], two);
    let (b1, p1) = fb.block(&[t]);
    let (b2, p2) = fb.block(&[t]);
    fb.term(b0, SsaTerm::Branch { cond: c, then_bb: b1, then_args: vec![ps[0]], else_bb: b2, else_args: vec![ps[0]] });
    fb.term(b1, SsaTerm::Return(vec![p1[0]]));
    let one = fb.small(b2, 1);
    let a = fb.sub(b2, p2[0], one);
    let r1 = fb.call(b2, 0, &[a]);
    let two2 = fb.small(b2, 2);
    let bb = fb.sub(b2, p2[0], two2);
    let r2 = fb.call(b2, 0, &[bb]);
    let s = fb.add(b2, r1, r2);
    fb.term(b2, SsaTerm::Return(vec![s]));
    program(vec![fb.finish()], &[0])
}

/// sum(N) -> loop(0, 0, N).  loop(I, Acc, N) when I < N -> loop(I+1, Acc+I, N); loop(_, Acc, _) -> Acc.
/// count(N) -> cnt(0, N).    cnt(I, N) when I < N -> cnt(I+1, N); cnt(I, _) -> I.
pub fn loop_program() -> SsaProgram {
    let t = ValType::Term;
    // f0 sum
    let (mut s, sp) = Fb::new(0, 11, &[t], &[t]);
    let z = s.small(BlockId(0), 0);
    let r = s.call(BlockId(0), 1, &[z, z, sp[0]]);
    s.term(BlockId(0), SsaTerm::Return(vec![r]));
    // f1 loop
    let (mut l, lp) = Fb::new(1, 12, &[t, t, t], &[t]);
    let b0 = BlockId(0);
    let c = l.lt(b0, lp[0], lp[2]);
    let (b1, q) = l.block(&[t, t, t]);
    let (b2, e) = l.block(&[t]);
    l.term(b0, SsaTerm::Branch { cond: c, then_bb: b1, then_args: vec![lp[0], lp[1], lp[2]], else_bb: b2, else_args: vec![lp[1]] });
    let one = l.small(b1, 1);
    let i1 = l.add(b1, q[0], one);
    let a1 = l.add(b1, q[1], q[0]);
    l.term(b1, SsaTerm::TailCallDirect { callee: FuncId(1), args: vec![i1, a1, q[2]] });
    l.term(b2, SsaTerm::Return(vec![e[0]]));
    // f2 count
    let (mut cn, cp) = Fb::new(2, 13, &[t], &[t]);
    let z = cn.small(BlockId(0), 0);
    let r = cn.call(BlockId(0), 3, &[z, cp[0]]);
    cn.term(BlockId(0), SsaTerm::Return(vec![r]));
    // f3 cnt
    let (mut k, kp) = Fb::new(3, 14, &[t, t], &[t]);
    let c = k.lt(b0, kp[0], kp[1]);
    let (k1, kq) = k.block(&[t, t]);
    let (k2, ke) = k.block(&[t]);
    k.term(b0, SsaTerm::Branch { cond: c, then_bb: k1, then_args: vec![kp[0], kp[1]], else_bb: k2, else_args: vec![kp[0]] });
    let one = k.small(k1, 1);
    let i1 = k.add(k1, kq[0], one);
    k.term(k1, SsaTerm::TailCallDirect { callee: FuncId(3), args: vec![i1, kq[1]] });
    k.term(k2, SsaTerm::Return(vec![ke[0]]));
    program(vec![s.finish(), l.finish(), cn.finish(), k.finish()], &[0, 2])
}

/// safe_div(A, B) -> case B of 0 -> {error, badarith}; _ -> {ok, A div B} end   (internal)
/// user(A, B) -> case safe_div(A, B) of {ok, V} -> V + 1; _ -> -1 end           (exported)
pub fn tuple_ok_program() -> SsaProgram {
    let t = ValType::Term;
    let (mut d, dp) = Fb::new(0, 15, &[t, t], &[t]);
    let b0 = BlockId(0);
    let z = d.small(b0, 0);
    let c = d.eq(b0, dp[1], z);
    let (b1, _) = d.block(&[]);
    let (b2, q) = d.block(&[t, t]);
    let (b3, _) = d.block(&[]);
    d.term(b0, SsaTerm::Branch { cond: c, then_bb: b1, then_args: vec![], else_bb: b2, else_args: vec![dp[0], dp[1]] });
    let e = d.atom(b1, ATOM_ERROR);
    let ba = d.atom(b1, ATOM_BADARITH);
    let te = d.tuple(b1, &[e, ba]);
    d.term(b1, SsaTerm::Return(vec![te]));
    let qv = d.val(t);
    d.push(b2, SsaInstr::IntDiv { dst: qv, lhs: q[0], rhs: q[1], fail: b3 });
    let ok = d.atom(b2, ATOM_OK);
    let to = d.tuple(b2, &[ok, qv]);
    d.term(b2, SsaTerm::Return(vec![to]));
    let reason = d.atom(b3, ATOM_BADARITH);
    d.term(b3, SsaTerm::Raise { class: EXC_ERROR, reason });

    let (mut u, up) = Fb::new(1, 16, &[t, t], &[t]);
    let r = u.call(b0, 0, &[up[0], up[1]]);
    let tag = u.get(b0, r, 0);
    let v = u.get(b0, r, 1);
    let oka = u.atom(b0, ATOM_OK);
    let c = u.eq(b0, tag, oka);
    let (u1, uv) = u.block(&[t]);
    let (u2, _) = u.block(&[]);
    u.term(b0, SsaTerm::Branch { cond: c, then_bb: u1, then_args: vec![v], else_bb: u2, else_args: vec![] });
    let one = u.small(u1, 1);
    let w = u.add(u1, uv[0], one);
    u.term(u1, SsaTerm::Return(vec![w]));
    let m1 = u.small(u2, -1);
    u.term(u2, SsaTerm::Return(vec![m1]));
    program(vec![d.finish(), u.finish()], &[1])
}

/// dist2({X, Y}) -> X*X + Y*Y (internal, param only read);  main(A, B) -> dist2({A, B}).
/// notify(Pid, X) -> Pid ! {ok, 7}, Pid ! {ok, X}, ok.  echo(Pid) -> T = {ok, 1}, Pid ! T, T.
pub fn escape_program() -> SsaProgram {
    let t = ValType::Term;
    let b0 = BlockId(0);
    let (mut d, dp) = Fb::new(0, 17, &[t], &[t]);
    let x = d.get(b0, dp[0], 0);
    let y = d.get(b0, dp[0], 1);
    let xx = d.mul(b0, x, x);
    let yy = d.mul(b0, y, y);
    let s = d.add(b0, xx, yy);
    d.term(b0, SsaTerm::Return(vec![s]));

    let (mut m, mp) = Fb::new(1, 18, &[t, t], &[t]);
    let tt = m.tuple(b0, &[mp[0], mp[1]]);
    let r = m.call(b0, 0, &[tt]);
    m.term(b0, SsaTerm::Return(vec![r]));

    let (mut n, np) = Fb::new(2, 19, &[t, t], &[t]);
    let k = n.small(b0, 7);
    let oka = n.atom(b0, ATOM_OK);
    let m1 = n.tuple(b0, &[oka, k]);
    let s1 = n.val(t);
    n.push(b0, SsaInstr::Send { dst: s1, pid: np[0], msg: m1, move_unique: false });
    let m2 = n.tuple(b0, &[oka, np[1]]);
    let s2 = n.val(t);
    n.push(b0, SsaInstr::Send { dst: s2, pid: np[0], msg: m2, move_unique: false });
    n.term(b0, SsaTerm::Return(vec![oka]));

    let (mut e, ep) = Fb::new(3, 20, &[t], &[t]);
    let one = e.small(b0, 1);
    let oka = e.atom(b0, ATOM_OK);
    let tt = e.tuple(b0, &[oka, one]);
    let s3 = e.val(t);
    e.push(b0, SsaInstr::Send { dst: s3, pid: ep[0], msg: tt, move_unique: false });
    e.term(b0, SsaTerm::Return(vec![tt]));
    program(vec![d.finish(), m.finish(), n.finish(), e.finish()], &[1, 2, 3])
}

/// accum(N, K) -> acc_loop(0, 0, N, K).
/// acc_loop(I, Acc, N, K) when I >= N -> Acc; acc_loop(I, Acc, N, K) -> acc_loop(I+1, Acc+K, N, K).
/// Written like the Track 1 lifter (`Prim Cmp(Ge)` guard); `Acc` overflows i64 for large K.
pub fn bigsum_program() -> SsaProgram {
    let t = ValType::Term;
    let b0 = BlockId(0);
    let (mut a, ap) = Fb::new(0, 21, &[t, t], &[t]);
    let z = a.small(b0, 0);
    let r = a.call(b0, 1, &[z, z, ap[0], ap[1]]);
    a.term(b0, SsaTerm::Return(vec![r]));
    let (mut l, lp) = Fb::new(1, 22, &[t, t, t, t], &[t]);
    l.push(b0, SsaInstr::RedsCheck { cost: 1 });
    let c = l.val(ValType::Bool);
    l.push(b0, SsaInstr::Prim { dsts: vec![c], op: PrimOp::Cmp(CmpOp::Ge), args: vec![lp[0], lp[2]], fail: None });
    let (done, dp) = l.block(&[t]);
    let (body, q) = l.block(&[t, t, t, t]);
    l.term(b0, SsaTerm::Branch { cond: c, then_bb: done, then_args: vec![lp[1]], else_bb: body, else_args: lp.clone() });
    l.term(done, SsaTerm::Return(vec![dp[0]]));
    let one = l.small(body, 1);
    let i1 = l.add(body, q[0], one);
    let a1 = l.add(body, q[1], q[3]);
    l.term(body, SsaTerm::TailCallDirect { callee: FuncId(1), args: vec![i1, a1, q[2], q[3]] });
    program(vec![a.finish(), l.finish()], &[0])
}

fn ints(v: &[i128]) -> Vec<Term> {
    v.iter().map(|&x| Term::Int(x)).collect()
}

struct Case {
    name: &'static str,
    prog: SsaProgram,
    inputs: Vec<(u32, Vec<Term>)>,
}

fn cases() -> Vec<Case> {
    let mut fib_in: Vec<(u32, Vec<Term>)> = (-3..=18).map(|n| (0, ints(&[n]))).collect();
    fib_in.push((0, vec![Term::Atom(5)]));
    fib_in.push((0, vec![Term::Nil]));
    let mut loop_in: Vec<(u32, Vec<Term>)> = Vec::new();
    for n in [-5i128, 0, 1, 2, 7, 100, 1000] {
        loop_in.push((0, ints(&[n])));
        loop_in.push((2, ints(&[n])));
    }
    loop_in.push((0, vec![Term::Atom(9)]));
    loop_in.push((2, vec![Term::Nil]));
    loop_in.push((2, ints(&[FIX_MAX])));
    let mut t_in = Vec::new();
    for (a, b) in [(7i128, 2i128), (7, 0), (-9, 4), (0, 5), (FIX_MAX, 1), (FIX_MIN, -1)] {
        t_in.push((1, ints(&[a, b])));
    }
    t_in.push((1, vec![Term::Atom(3), Term::Int(1)]));
    let e_in = vec![
        (1, ints(&[3, 4])),
        (1, ints(&[FIX_MAX, 2])),
        (1, vec![Term::Atom(1), Term::Int(2)]),
        (2, vec![Term::Pid(5), Term::Int(9)]),
        (3, vec![Term::Pid(6)]),
    ];
    let mut b_in: Vec<(u32, Vec<Term>)> = Vec::new();
    for (n, k) in [(0i128, 5i128), (10, 3), (1000, 7), (40, FIX_MAX), (40, FIX_MIN), (20, -FIX_MAX), (5, 1i128 << 70)] {
        b_in.push((0, ints(&[n, k])));
    }
    b_in.push((0, vec![Term::Int(3), Term::Atom(4)]));
    b_in.push((0, vec![Term::Int(0), Term::Atom(4)]));
    b_in.push((0, vec![Term::Atom(4), Term::Int(1)]));
    vec![
        Case { name: "bigsum", prog: bigsum_program(), inputs: b_in },
        Case { name: "fib", prog: fib_program(), inputs: fib_in },
        Case { name: "loop", prog: loop_program(), inputs: loop_in },
        Case { name: "tuple_ok", prog: tuple_ok_program(), inputs: t_in },
        Case { name: "escape", prog: escape_program(), inputs: e_in },
    ]
}

fn inputs_of(name: &str) -> Vec<(u32, Vec<Term>)> {
    cases().into_iter().find(|c| c.name == name).unwrap().inputs
}

fn oracle_witness(p: &SsaProgram) -> ProgramWitness {
    beamc_oracle::plan_program(&BeamProgram { modules: vec![] }, p)
}

/// Optimize with `w` and check: Ok, well-formed, soft-RT preserved, and observationally
/// equal to the input on every input; no stack-escape / use-after-move at runtime.
fn check_equiv(name: &str, input: &SsaProgram, inputs: &[(u32, Vec<Term>)], w: &ProgramWitness) -> (SsaProgram, opt::OptStats) {
    let r1 = eval_many(input, inputs);
    check_equiv_with(name, input, inputs, &r1, w)
}

fn check_equiv_with(
    name: &str,
    input: &SsaProgram,
    inputs: &[(u32, Vec<Term>)],
    r1_all: &[EvalResult],
    w: &ProgramWitness,
) -> (SsaProgram, opt::OptStats) {
    let (out, st) = opt::optimize_program_with_stats(input, w).unwrap_or_else(|e| panic!("{name}: optimize failed: {e:?}"));
    wf::check_program(&out).unwrap_or_else(|e| panic!("{name}: output not well-formed: {e:?}"));
    for f in &out.functions {
        let orig_bad = (f.id.0 as usize) < input.functions.len() && cfg::has_reds_free_cycle(&input.functions[f.id.0 as usize]);
        if !orig_bad {
            assert!(!cfg::has_reds_free_cycle(f), "{name}: RedsCheck-free cycle in f{}", f.id.0);
        }
    }
    // Only inputs on which the input program is defined (no UB / fuel exhaustion).
    let defined: Vec<usize> = (0..inputs.len()).filter(|&k| !matches!(r1_all[k].0, Outcome::Ub(_) | Outcome::Fuel)).collect();
    let sel: Vec<(u32, Vec<Term>)> = defined.iter().map(|&k| inputs[k].clone()).collect();
    let r2 = eval_many(&out, &sel);
    for (j, &k) in defined.iter().enumerate() {
        let (f, args) = &inputs[k];
        let (o1, ob1, _) = &r1_all[k];
        let (o2, ob2, c2) = &r2[j];
        assert_eq!(o1, o2, "{name}: f{f}({args:?}) differs");
        assert_eq!(ob1, ob2, "{name}: f{f}({args:?}) outbox differs");
        assert_eq!(c2.escape_violations, 0, "{name}: stack tuple escaped at runtime");
        assert_eq!(c2.move_violations, 0, "{name}: moved message used after send");
    }
    (out, st)
}

// ---------------------------------------------------------------------------------
// Happy path + metrics

fn dyn_counts(p: &SsaProgram, inputs: &[(u32, Vec<Term>)]) -> EvalCounters {
    let mut tot = EvalCounters::default();
    for (_, _, c) in eval_many(p, inputs) {
        tot.calls += c.calls;
        tot.allocs += c.allocs;
        tot.boxes += c.boxes;
        tot.instrs += c.instrs;
        tot.reds += c.reds;
    }
    tot
}

#[test]
fn optimize_with_oracle_preserves_semantics_and_reports_metrics() {
    // One thread per case (`Term` uses `Rc`: each thread builds its own cases).
    let n = cases().len();
    std::thread::scope(|s| {
        for ci in 0..n {
            s.spawn(move || oracle_case(&cases()[ci]));
        }
    });
}

fn oracle_case(c: &Case) {
    {
        let w = oracle_witness(&c.prog);
        let (out, st) = check_equiv(c.name, &c.prog, &c.inputs, &w);
        assert!(!st.fell_back, "{}: fell back: {st:?}", c.name);
        let (mb, ma) = (metrics(&c.prog), metrics(&out));
        // Benchmark set: inputs whose original run completes normally.
        let orig = eval_many(&c.prog, &c.inputs);
        let bench: Vec<(u32, Vec<Term>)> =
            c.inputs.iter().zip(&orig).filter(|(_, r)| matches!(r.0, Outcome::Ok(_))).map(|(i, _)| i.clone()).collect();
        let (db, da) = (dyn_counts(&c.prog, &bench), dyn_counts(&out, &bench));
        println!("== {} ==\n  stats  {st:?}\n  static before {mb:?}\n  static after  {ma:?}\n  dynamic before {db:?}\n  dynamic after  {da:?}", c.name);
    }
}

#[test]
fn fib_gets_dual_abi_worker_with_unboxed_recursion() {
    let p = fib_program();
    let w = oracle_witness(&p);
    let (out, st) = check_equiv("fib", &p, &inputs_of("fib"), &w);
    assert_eq!(st.dual_abi, 1);
    let worker = out.functions.iter().find(|f| f.conv == CallConv::UnboxedWorker).expect("worker");
    assert_eq!(worker.param_types, vec![ValType::I64]);
    // The worker's recursive calls go to itself with I64 args, compare is on I64.
    let mut self_calls = 0;
    let mut i64_cmp = 0;
    for b in &worker.blocks {
        for i in &b.instrs {
            match i {
                SsaInstr::CallDirect { callee, .. } if *callee == worker.id => self_calls += 1,
                SsaInstr::CmpLt { lhs, .. } if worker.val_types[lhs.0 as usize] == ValType::I64 => i64_cmp += 1,
                _ => {}
            }
        }
    }
    assert_eq!(self_calls, 2, "{worker:#?}");
    assert_eq!(i64_cmp, 1);
    // The exported wrapper keeps the Boxed ABI and the original FuncId.
    assert_eq!(out.functions[0].conv, CallConv::Boxed);
}

#[test]
fn loop_tco_keeps_reds_check_on_back_edge_and_unboxes_counter() {
    let p = loop_program();
    let w = oracle_witness(&p);
    let (out, st) = check_equiv("loop", &p, &inputs_of("loop"), &w);
    assert!(st.tco_loops >= 2, "{st:?}");
    for f in &out.functions {
        assert!(!f.blocks.iter().any(|b| matches!(&b.term, SsaTerm::TailCallDirect { callee, .. } if *callee == f.id)));
        assert!(!cfg::has_reds_free_cycle(f));
        let loops = cfg::natural_loops(f, &cfg::build(f));
        for (k, _) in loops.headers.iter().enumerate() {
            let body = &loops.bodies[k];
            let has_reds = f.blocks.iter().enumerate().any(|(b, blk)| body.contains(b) && blk.instrs.iter().any(|i| matches!(i, SsaInstr::RedsCheck { .. })));
            assert!(has_reds, "loop without RedsCheck in f{}", f.id.0);
        }
    }
    // cnt's counter: an I64 block parameter in some loop header.
    let unboxed_phi = out.functions.iter().any(|f| f.blocks.iter().skip(1).any(|b| b.params.iter().any(|v| f.val_types[v.0 as usize] == ValType::I64)));
    assert!(unboxed_phi, "expected an unboxed loop counter");
}

#[test]
fn tuple_ok_sroa_removes_result_allocation() {
    let p = tuple_ok_program();
    let mut w = oracle_witness(&p);
    // SROA alone (no inlining) must remove the {ok, V} allocation on the caller path.
    w.inline_sites.clear();
    let (out, st) = check_equiv("tuple_ok/sroa", &p, &inputs_of("tuple_ok"), &w);
    assert_eq!(st.sroa_sites, 1, "{st:?}");
    let worker = out.functions.iter().find(|f| f.conv == CallConv::UnboxedWorker && f.ret_types.len() == 2).expect("sroa worker");
    assert!(!worker.blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i, SsaInstr::MakeTuple { .. }))));
    let ins = inputs_of("tuple_ok");
    let before = dyn_counts(&p, &ins);
    let after = dyn_counts(&out, &ins);
    println!("tuple_ok SROA dynamic allocs: before {} after {}", before.allocs, after.allocs);
    assert_eq!(after.allocs, 0);
}

#[test]
fn escape_stack_alloc_and_move_on_send_are_applied_when_valid() {
    let p = escape_program();
    let mut w = oracle_witness(&p);
    w.inline_sites.clear();
    let (out, st) = check_equiv("escape", &p, &inputs_of("escape"), &w);
    assert!(st.escape.stack_alloc >= 1, "{st:?}");
    assert!(st.escape.move_on_send >= 1, "{st:?}");
    let main = &out.functions[1];
    assert!(main.blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i, SsaInstr::MakeTuple { stack_alloc: true, .. }))));
    // notify: the {ok, 7} message is moved, the {ok, X} message (X shared) is not.
    let sends: Vec<bool> = out.functions[2].blocks.iter().flat_map(|b| b.instrs.iter()).filter_map(|i| match i {
        SsaInstr::Send { move_unique, .. } => Some(*move_unique),
        _ => None,
    }).collect();
    assert_eq!(sends, vec![true, false]);
    // echo: the message is returned after the send -> not movable.
    assert!(!out.functions[3].blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i, SsaInstr::Send { move_unique: true, .. }))));
}

#[test]
fn move_on_send_requires_an_unused_send_result() {
    let mut p = escape_program();
    let echo = &mut p.functions[3].blocks[0];
    let (msg, dst) = echo.instrs.iter().find_map(|ins| match ins {
        SsaInstr::Send { msg, dst, .. } => Some((*msg, *dst)),
        _ => None,
    }).unwrap();
    echo.term = SsaTerm::Return(vec![dst]);

    let mut w = oracle_witness(&p);
    w.inline_sites.clear();
    w.escape_hints = vec![EscapeWitness { func: FuncId(3), val: msg, kind: EscapeKind::MoveOnSend }];
    let (out, st) = check_equiv("escape/send_result", &p, &inputs_of("escape"), &w);
    assert_eq!(st.escape.move_on_send, 0);
    assert_eq!(st.escape.rejected, 1);
    assert!(out.functions[3].blocks.iter().flat_map(|b| &b.instrs).any(|ins| {
        matches!(ins, SsaInstr::Send { move_unique: false, .. })
    }));
}

#[test]
fn inlining_cross_function_preserves_semantics() {
    for c in cases() {
        let w = oracle_witness(&c.prog);
        let (_, st) = check_equiv(c.name, &c.prog, &c.inputs, &w);
        if c.name == "tuple_ok" || c.name == "escape" {
            assert!(st.inlined >= 1, "{}: {st:?}", c.name);
        }
    }
}

// ---------------------------------------------------------------------------------
// Adversarial witnesses

#[test]
fn adversarial_forged_facts_are_rejected() {
    // 1. Exported param claimed to be a small range.
    let p = fib_program();
    let mut w = oracle_witness(&p);
    let n = p.functions[0].blocks[0].params[0];
    w.value_facts[0].vals[n.0 as usize] = ValFact::SmallInt { lo: 0, hi: 10 };
    let (_, st) = check_equiv("fib/forged-param", &p, &inputs_of("fib"), &w);
    assert!(st.facts_rejected >= 1, "{st:?}");
    println!("forged exported-param fact: {st:?}");

    // 2. Loop: claim the loop condition is always true (would delete the exit).
    let p = loop_program();
    let mut w = oracle_witness(&p);
    let f1 = &p.functions[3];
    let cond = match &f1.blocks[0].term {
        SsaTerm::Branch { cond, .. } => *cond,
        _ => unreachable!(),
    };
    w.value_facts[3].vals[cond.0 as usize] = ValFact::Atom { id: beamc_core::abi::ATOM_TRUE };
    let (_, st) = check_equiv("loop/forged-cond", &p, &inputs_of("loop"), &w);
    assert!(st.facts_rejected >= 1, "{st:?}");

    // 3. Loop counter claimed bounded [0, 5] (violated by the back edge).
    let mut w = oracle_witness(&p);
    let i = p.functions[3].blocks[0].params[0];
    w.value_facts[3].vals[i.0 as usize] = ValFact::SmallInt { lo: 0, hi: 5 };
    let (_, st) = check_equiv("loop/forged-range", &p, &inputs_of("loop"), &w);
    assert!(st.facts_rejected >= 1, "{st:?}");

    // 4. Consistent-looking forgery: fib returns a fixnum in [0, 100] + I64 return ABI.
    let p = fib_program();
    let mut w = oracle_witness(&p);
    w.value_facts[0].rets[0] = ValFact::SmallInt { lo: 0, hi: 100 };
    w.type_hints = vec![FuncTypeWitness { func: FuncId(0), specialize_unboxed: true, param_types: vec![ValType::I64], ret_types: vec![ValType::I64] }];
    let (_, st) = check_equiv("fib/forged-ret", &p, &inputs_of("fib"), &w);
    assert!(st.facts_rejected >= 1, "{st:?}");
}

#[test]
fn adversarial_type_and_plan_witnesses_are_ignored() {
    let p = tuple_ok_program();
    let mut w = oracle_witness(&p);
    w.type_hints = vec![
        // I64 return for a function returning tuples.
        FuncTypeWitness { func: FuncId(1), specialize_unboxed: true, param_types: vec![ValType::Term, ValType::Term], ret_types: vec![ValType::I64] },
        // F64 param (unsupported) and wrong arity.
        FuncTypeWitness { func: FuncId(0), specialize_unboxed: true, param_types: vec![ValType::F64], ret_types: vec![ValType::Term] },
        FuncTypeWitness { func: FuncId(99), specialize_unboxed: true, param_types: vec![], ret_types: vec![] },
    ];
    w.sroa_returns = vec![SroaReturnPlan { func: FuncId(0), arity: 3 }, SroaReturnPlan { func: FuncId(1), arity: 2 }];
    w.inline_sites = vec![
        InlineSitePlan { caller: FuncId(1), block: BlockId(0), instr_idx: 1, callee: FuncId(0) }, // not a call
        InlineSitePlan { caller: FuncId(0), block: BlockId(0), instr_idx: 0, callee: FuncId(0) }, // self
        InlineSitePlan { caller: FuncId(7), block: BlockId(0), instr_idx: 0, callee: FuncId(0) }, // bogus caller
    ];
    let (_, st) = check_equiv("tuple_ok/bogus-plans", &p, &inputs_of("tuple_ok"), &w);
    assert_eq!((st.dual_abi, st.sroa_sites, st.inlined), (0, 0, 0), "{st:?}");
}

#[test]
fn adversarial_escape_witnesses_are_rejected() {
    let p = escape_program();
    let mut w = oracle_witness(&p);
    w.inline_sites.clear();
    w.escape_hints.clear();
    // echo: tuple is sent AND returned -> neither stack-allocatable nor movable.
    let echo = &p.functions[3];
    let tt = echo.blocks[0].instrs.iter().find_map(|i| match i {
        SsaInstr::MakeTuple { dst, .. } => Some(*dst),
        _ => None,
    }).unwrap();
    w.escape_hints.push(EscapeWitness { func: FuncId(3), val: tt, kind: EscapeKind::StackAlloc });
    w.escape_hints.push(EscapeWitness { func: FuncId(3), val: tt, kind: EscapeKind::MoveOnSend });
    // notify: second message contains the shared param X -> not unique.
    let m2 = p.functions[2].blocks[0].instrs.iter().filter_map(|i| match i {
        SsaInstr::MakeTuple { dst, .. } => Some(*dst),
        _ => None,
    }).nth(1).unwrap();
    w.escape_hints.push(EscapeWitness { func: FuncId(2), val: m2, kind: EscapeKind::MoveOnSend });
    // Forged no-escape claim for a param that is returned (dist2 returns derived ints only,
    // so claim it for `echo`'s pid which is sent) + stack alloc relying on it.
    w.noescape_params.push(NoEscapeParam { func: FuncId(3), param: 0 });
    w.escape_hints.push(EscapeWitness { func: FuncId(2), val: ValId(9999), kind: EscapeKind::StackAlloc });
    w.escape_hints.push(EscapeWitness { func: FuncId(3), val: tt, kind: EscapeKind::InPlaceReuse { dead_src: tt } });
    let (out, st) = check_equiv("escape/forged", &p, &inputs_of("escape"), &w);
    assert_eq!(st.escape.stack_alloc, 0, "{st:?}");
    assert_eq!(st.escape.move_on_send, 0, "{st:?}");
    assert_eq!(st.escape.inplace_reuse_verified, 0, "{st:?}");
    assert_eq!(st.escape.rejected, 5, "{st:?}");
    assert!(!out.functions.iter().any(|f| f.blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i, SsaInstr::MakeTuple { stack_alloc: true, .. } | SsaInstr::Send { move_unique: true, .. })))));
    println!("forged escape witnesses: {:?}", st.escape);
}

#[test]
fn adversarial_regalloc_witnesses_are_rejected() {
    for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
        for c in cases() {
            let w = oracle_witness(&c.prog);
            let out = opt::optimize_program(&c.prog, &w).unwrap();
            for f in &out.functions {
                let (ra, _) = beamc_oracle::regalloc::allocate_function(f, target);
                regcheck::validate_function(f, &ra, target).unwrap_or_else(|e| panic!("{}: oracle regalloc invalid: {e:?}", c.name));
            }
        }
    }
    // Forgeries on fib's worker (x86-64).
    let p = fib_program();
    let out = opt::optimize_program(&p, &oracle_witness(&p)).unwrap();
    let f = out.functions.iter().find(|f| f.conv == CallConv::UnboxedWorker).unwrap();
    let (good, _) = beamc_oracle::regalloc::allocate_function(f, Target::LinuxX86_64);
    let ig = beamc_oracle::regalloc::build_interference(f);
    // (a) colliding: two interfering register-allocated values forced into one register.
    let regs: Vec<(usize, ValId, u8)> = good.assignments.iter().enumerate().filter_map(|(k, (v, l))| match l {
        PhysLoc::Reg(r) => Some((k, *v, *r)),
        _ => None,
    }).collect();
    let mut collided = None;
    'o: for a in &regs {
        for b in &regs {
            if a.1 != b.1 && ig.interferes(a.1 .0, b.1 .0) {
                let mut bad = good.clone();
                bad.assignments[b.0].1 = PhysLoc::Reg(a.2);
                collided = Some(bad);
                break 'o;
            }
        }
    }
    match collided {
        Some(bad) => {
            let e = regcheck::validate_function(f, &bad, Target::LinuxX86_64).unwrap_err();
            println!("colliding regalloc witness -> {e:?}");
        }
        None => {
            // fib's worker keeps almost everything spilled across its two calls; forge the
            // collision on the speculative loop of `sum` instead.
            let lp = loop_program();
            let lo = opt::optimize_program(&lp, &oracle_witness(&lp)).unwrap();
            let mut hit = false;
            for g in &lo.functions {
                let (ok, _) = beamc_oracle::regalloc::allocate_function(g, Target::LinuxX86_64);
                let gig = beamc_oracle::regalloc::build_interference(g);
                let rs: Vec<(usize, ValId, u8)> = ok.assignments.iter().enumerate().filter_map(|(k, (v, l))| match l {
                    PhysLoc::Reg(r) => Some((k, *v, *r)),
                    _ => None,
                }).collect();
                for a in &rs {
                    for b in &rs {
                        if !hit && a.1 != b.1 && gig.interferes(a.1 .0, b.1 .0) {
                            let mut bad = ok.clone();
                            bad.assignments[b.0].1 = PhysLoc::Reg(a.2);
                            let e = regcheck::validate_function(g, &bad, Target::LinuxX86_64).unwrap_err();
                            println!("colliding regalloc witness -> {e:?}");
                            hit = true;
                        }
                    }
                }
            }
            assert!(hit, "need two interfering register values");
        }
    }
    // (b) pinned register (r14 = reds_left).
    let mut bad = good.clone();
    let k = regs[0].0;
    bad.assignments[k].1 = PhysLoc::Reg(14);
    assert!(regcheck::validate_function(f, &bad, Target::LinuxX86_64).is_err());
    // (c) unsorted.
    let mut bad = good.clone();
    bad.assignments.swap(0, 1);
    assert!(regcheck::validate_function(f, &bad, Target::LinuxX86_64).is_err());
    // (d) value live across a call kept in a caller-saved register (r9).
    let mut bad = good.clone();
    let spilled = bad.assignments.iter().position(|(_, l)| matches!(l, PhysLoc::SpillSlot(_)));
    if let Some(sp) = spilled {
        bad.assignments[sp].1 = PhysLoc::Reg(9);
        assert!(regcheck::validate_function(f, &bad, Target::LinuxX86_64).is_err());
    }
    // (e) spill slot outside the frame; (f) missing assignment.
    let mut bad = good.clone();
    bad.assignments[0].1 = PhysLoc::SpillSlot(4096);
    assert!(regcheck::validate_function(f, &bad, Target::LinuxX86_64).is_err());
    let mut bad = good.clone();
    bad.assignments.remove(0);
    assert!(regcheck::validate_function(f, &bad, Target::LinuxX86_64).is_err());
    // (g) x18 on Darwin.
    let (ga, _) = beamc_oracle::regalloc::allocate_function(f, Target::MacOSAArch64);
    let mut bad = ga.clone();
    if let Some(k) = bad.assignments.iter().position(|(_, l)| matches!(l, PhysLoc::Reg(_))) {
        bad.assignments[k].1 = PhysLoc::Reg(18);
        assert!(regcheck::validate_function(f, &bad, Target::MacOSAArch64).is_err());
    }
}

// ---------------------------------------------------------------------------------
// Fuzz: random corruption of every witness field never causes miscompilation.

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.next() % n }
    }
    fn fact(&mut self) -> ValFact {
        match self.below(8) {
            0 => ValFact::Any,
            1 | 2 => {
                let a = self.below(40) as i64 - 20;
                let b = a + self.below(30) as i64;
                ValFact::SmallInt { lo: a, hi: b }
            }
            3 => ValFact::Atom { id: self.below(4) as u32 },
            4 => ValFact::Boolean,
            5 => ValFact::Tuple { arity: self.below(4) as u32 },
            6 => ValFact::SmallInt { lo: -(1 << 59), hi: (1 << 59) - 1 },
            _ => ValFact::Nil,
        }
    }
    fn ty(&mut self) -> ValType {
        [ValType::Term, ValType::I64, ValType::F64, ValType::Bool][self.below(4) as usize]
    }
}

fn mutate(rng: &mut Rng, p: &SsaProgram, w: &mut ProgramWitness) {
    let nf = p.functions.len() as u64;
    for _ in 0..1 + rng.below(4) {
        match rng.below(9) {
            0 | 1 => {
                if !w.value_facts.is_empty() {
                    let k = rng.below(w.value_facts.len() as u64) as usize;
                    let n = w.value_facts[k].vals.len() as u64;
                    if n > 0 {
                        let v = rng.below(n) as usize;
                        w.value_facts[k].vals[v] = rng.fact();
                    }
                }
            }
            2 => {
                if !w.value_facts.is_empty() {
                    let k = rng.below(w.value_facts.len() as u64) as usize;
                    if !w.value_facts[k].rets.is_empty() {
                        w.value_facts[k].rets[0] = rng.fact();
                    }
                }
            }
            3 => {
                let f = rng.below(nf + 1) as u32;
                let np = rng.below(4) as usize;
                w.type_hints.push(FuncTypeWitness {
                    func: FuncId(f),
                    specialize_unboxed: rng.below(4) != 0,
                    param_types: (0..np).map(|_| rng.ty()).collect(),
                    ret_types: (0..1 + rng.below(2) as usize).map(|_| rng.ty()).collect(),
                });
            }
            4 => {
                let f = rng.below(nf) as usize;
                let fun = &p.functions[f];
                let b = rng.below(fun.blocks.len() as u64) as u32;
                w.inline_sites.push(InlineSitePlan {
                    caller: FuncId(f as u32),
                    block: BlockId(b),
                    instr_idx: rng.below(6) as u32,
                    callee: FuncId(rng.below(nf) as u32),
                });
            }
            5 | 6 => {
                let f = rng.below(nf) as u32;
                let nv = p.functions[f as usize].val_types.len() as u64;
                let val = ValId(rng.below(nv + 2) as u32);
                let kind = match rng.below(3) {
                    0 => EscapeKind::StackAlloc,
                    1 => EscapeKind::MoveOnSend,
                    _ => EscapeKind::InPlaceReuse { dead_src: ValId(rng.below(nv) as u32) },
                };
                w.escape_hints.push(EscapeWitness { func: FuncId(f), val, kind });
            }
            7 => w.noescape_params.push(NoEscapeParam { func: FuncId(rng.below(nf + 1) as u32), param: rng.below(3) as u32 }),
            _ => w.sroa_returns.push(SroaReturnPlan { func: FuncId(rng.below(nf + 1) as u32), arity: rng.below(4) as u32 }),
        }
    }
}

#[test]
fn fuzz_corrupted_witnesses_never_miscompile() {
    // One thread per case (deterministic per-case RNG streams) keeps the 10 s pre-commit
    // check budget without cutting the number of corrupted witnesses.
    // (`Term` uses `Rc`: each thread builds its own cases.)
    let n = cases().len();
    let per_case: Vec<(u32, u32)> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..n)
            .map(|ci| {
                s.spawn(move || {
                    let all = cases();
                    let c = &all[ci];
                    let mut rng = Rng(0x9E37_79B9_7F4A_7C15 ^ ((ci as u64 + 1) << 32));
                    let base = oracle_witness(&c.prog);
                    // Keep the fuzz fast: a subset of inputs per case.
                    let inputs: Vec<(u32, Vec<Term>)> = c.inputs.iter().step_by(2).cloned().collect();
                    let r1 = eval_many(&c.prog, &inputs);
                    let (mut total, mut rejected) = (0u32, 0u32);
                    for _ in 0..150 {
                        let mut w = base.clone();
                        mutate(&mut rng, &c.prog, &mut w);
                        let (_, st) = check_equiv_with(c.name, &c.prog, &inputs, &r1, &w);
                        total += 1;
                        rejected += st.facts_rejected;
                    }
                    (total, rejected)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let total: u32 = per_case.iter().map(|x| x.0).sum();
    let rejected_facts: u32 = per_case.iter().map(|x| x.1).sum();
    println!("fuzz: {total} corrupted witnesses, {rejected_facts} fact certificates rejected, 0 miscompilations");
}

#[test]
fn empty_witness_is_safe_and_only_does_local_opts() {
    for c in cases() {
        check_equiv(c.name, &c.prog, &c.inputs, &ProgramWitness::default());
    }
}

#[test]
fn malformed_input_is_rejected_by_wf() {
    let mut p = fib_program();
    p.functions[0].blocks[1].term = SsaTerm::Return(vec![ValId(999)]);
    assert!(opt::optimize_program(&p, &ProgramWitness::default()).is_err());
}

#[test]
fn type_chunk_roundtrip_and_malformed() {
    use beamc_oracle::type_chunk::*;
    let t = TypeTable {
        version: 3,
        entries: vec![
            BeamType { kinds: BEAM_TYPE_INTEGER, min: Some(0), max: Some(255), unit: None },
            BeamType { kinds: BEAM_TYPE_ATOM | BEAM_TYPE_NIL, min: None, max: None, unit: None },
            BeamType { kinds: BEAM_TYPE_BITSTRING, min: None, max: None, unit: Some(8) },
        ],
    };
    let bytes = encode(&t);
    let back = parse(&bytes).unwrap();
    assert_eq!(back.entries.len(), 3);
    assert_eq!(back.entries[0].to_fact(), ValFact::SmallInt { lo: 0, hi: 255 });
    assert_eq!(back.int_bounds(), vec![0, 255]);
    assert!(parse(&bytes[..bytes.len() - 1]).is_none());
    let mut bad = bytes.clone();
    bad[3] = 9;
    assert!(parse(&bad).is_none());
}

// ---------------------------------------------------------------------------------
// Real OTP 29 `.beam` fixtures (Track 1 lifter) through oracle + verified optimizer.

fn fixture(name: &str) -> Vec<u8> {
    let p = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../beamc-core/tests/fixtures").join(name);
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

#[test]
fn real_beam_fixtures_lift_optimize_and_verify() {
    for set in [vec!["features.beam"], vec!["xa.beam", "xb.beam"], vec!["features_zlib.beam", "xa.beam", "xb.beam"]] {
        let modules: Vec<_> = set.iter().map(|n| beamc_core::beam::decode_module(&fixture(n)).expect("decode")).collect();
        let beam = BeamProgram { modules };
        let ssa = beamc_core::ssa::lift_program(&beam).expect("lift");
        for t in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            let w = beamc_oracle::analyze_program_for(&beam, &ssa, t);
            let (out, st) = opt::optimize_program_with_stats(&ssa, &w).expect("optimize");
            assert!(!st.fell_back, "{set:?}: optimizer fell back: {st:?}");
            assert_eq!(st.facts_rejected, 0, "{set:?}: oracle facts rejected: {st:?}");
            wf::check_program(&out).expect("wf");
            for f in &out.functions {
                beamc_core::ssa::verify_function(f).unwrap_or_else(|e| panic!("{set:?} f{}: {e:?}", f.id.0));
            }
            regcheck::validate_program(&out.functions, &w.regalloc, t).unwrap_or_else(|e| panic!("{set:?} {t:?}: {e:?}"));
            assert_eq!(w.regalloc.len(), out.functions.len());
            if t == Target::LinuxX86_64 {
                println!("fixture {set:?}: {} -> {} fns\n  stats {st:?}\n  before {:?}\n  after  {:?}", ssa.functions.len(), out.functions.len(), metrics(&ssa), metrics(&out));
            }
        }
    }
}

#[test]
fn bigsum_speculative_i64_loop_has_no_boxing_and_deopts_to_bignums() {
    let p = bigsum_program();
    let w = oracle_witness(&p);
    let (out, st) = check_equiv("bigsum", &p, &inputs_of("bigsum"), &w);
    assert!(st.spec_loops >= 1, "{st:?}");
    // Find the fast loop: a loop whose body contains a checked I64 add.
    let mut fast = 0;
    for f in &out.functions {
        let g = cfg::build(f);
        let loops = cfg::natural_loops(f, &g);
        for body in &loops.bodies {
            let blocks: Vec<&SsaBlock> = f.blocks.iter().enumerate().filter(|(b, _)| body.contains(*b)).map(|(_, b)| b).collect();
            let checked = blocks.iter().flat_map(|b| b.instrs.iter()).any(|i| matches!(i, SsaInstr::Add { dst, overflow: Some(_), .. } if f.val_types[dst.0 as usize] == ValType::I64));
            if checked {
                fast += 1;
                let boxing = blocks.iter().flat_map(|b| b.instrs.iter()).filter(|i| matches!(i, SsaInstr::BoxI64 { .. } | SsaInstr::UnboxI64 { .. })).count();
                assert_eq!(boxing, 0, "fast loop of f{} still boxes", f.id.0);
                assert!(blocks.iter().any(|b| b.instrs.iter().any(|i| matches!(i, SsaInstr::RedsCheck { .. }))));
            }
        }
    }
    assert!(fast >= 1, "no speculative I64 loop found");
    // Dynamic: zero boxes per iteration on the small-number path.
    let small: Vec<(u32, Vec<Term>)> = vec![(0, ints(&[1000, 7]))];
    let before = dyn_counts(&p, &small);
    let after = dyn_counts(&out, &small);
    println!("bigsum(1000, 7): before {before:?}\n                 after  {after:?}");
    assert!(after.boxes <= 2, "{after:?}");
    // Overflowing inputs reach the generic bignum loop and still agree (checked above).
    let (o, _, _) = eval(&out, 0, ints(&[40, FIX_MAX]));
    assert_eq!(o, Outcome::Ok(vec![Term::Int(40 * FIX_MAX)]));
}

/// Regression (Track 6C corpus audit F3, OTP `qlc_pt`, l4h `epgsql_fdatetime`):
/// `sroa::rewrite_calls` recorded `(block, instr)` of every call site up front, then deleted
/// the `TupleGet`s of the first site, shifting the second site's index in the same block
/// (`index out of bounds` panic or a rewrite of the wrong instruction).
/// pair(X) -> {X, X + 1} (internal);  two(A, B) -> {P, Q} = pair(A), {R, S} = pair(B), P + Q + R + S.
#[test]
fn sroa_rewrites_several_call_sites_in_one_block() {
    let t = ValType::Term;
    let b0 = BlockId(0);
    let (mut d, dp) = Fb::new(0, 15, &[t], &[t]);
    let one = d.small(b0, 1);
    let x1 = d.add(b0, dp[0], one);
    let tp = d.tuple(b0, &[dp[0], x1]);
    d.term(b0, SsaTerm::Return(vec![tp]));
    let (mut u, up) = Fb::new(1, 16, &[t, t], &[t]);
    let r1 = u.call(b0, 0, &[up[0]]);
    let p = u.get(b0, r1, 0);
    let q = u.get(b0, r1, 1);
    let r2 = u.call(b0, 0, &[up[1]]);
    let r = u.get(b0, r2, 0);
    let s = u.get(b0, r2, 1);
    let a = u.add(b0, p, q);
    let b = u.add(b0, a, r);
    let c = u.add(b0, b, s);
    u.term(b0, SsaTerm::Return(vec![c]));
    let prog = program(vec![d.finish(), u.finish()], &[1]);
    let mut w = oracle_witness(&prog);
    w.inline_sites.clear();
    w.sroa_returns = vec![beamc_core::witness::SroaReturnPlan { func: FuncId(0), arity: 2 }];
    let ins: Vec<(u32, Vec<Term>)> = vec![(1, ints(&[3, 10])), (1, ints(&[-5, 7])), (1, ints(&[0, 0]))];
    let (out, st) = check_equiv("sroa_two_sites", &prog, &ins, &w);
    assert_eq!(st.sroa_sites, 2, "{st:?}");
    let caller = &out.functions[1];
    let calls: Vec<_> = caller
        .blocks
        .iter()
        .flat_map(|b| b.instrs.iter())
        .filter_map(|i| match i {
            SsaInstr::CallDirect { dsts, .. } => Some(dsts.len()),
            _ => None,
        })
        .collect();
    assert_eq!(calls, vec![2, 2], "both sites return their elements unboxed: {caller:#?}");
}
