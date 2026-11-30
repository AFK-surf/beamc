//! Track 8C: the unboxed `F64` pipeline.
//!
//! * SSA unit tests: `FloatBox`/`FloatUnbox` cancellation, float literals, loop-carried `F64`
//!   phis, `F64` Dual ABI parameters and returns (and the core rejecting an unprovable `F64`
//!   return witness), inline `FloatBox`/`FloatUnbox` in `mach` (no `beamrt_prim` call on the
//!   hot path).
//! * CLBG hot loops: `spectralnorm`'s inner loops carry their accumulator unboxed (zero
//!   `FloatBox`/`FloatUnbox` inside the loop); `nbody` keeps no `FloatUnbox(FloatBox ..)` pair
//!   and boxes only the floats it stores into the planet tuples.
//! * End to end: `float_fixtures/float_opt.erl` (OTP edge cases: `badarith` on `1.0 / 0.0`,
//!   on overflow to infinity and on NaN, `-0.0 =:= 0.0` vs `==`, many boxed floats across GCs)
//!   compiled by beamc and run, byte-for-byte against OTP 29.1.2 `erl`
//!   (`float_fixtures/float_opt.out`).

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use beamc_core::lower_rt;
use beamc_core::mach::{self, MachOp, RtSym};
use beamc_core::opt::{self, cfg};
use beamc_core::ssa::{
    BlockId, CallConv, FloatOp, FuncId, LitNode, PrimOp, SsaBlock, SsaFunction, SsaInstr,
    SsaProgram, SsaTerm, TypeTest, ValId, ValType,
};
use beamc_core::witness::{FuncTypeWitness, ProgramWitness};
use beamc_driver::link::{host_target, link_executable};
use beamc_driver::{append_entry_glue, compile_beams, entry_xentry_symbol, write_object};

// ---------------------------------------------------------------------------------------------
// Helpers

fn clbg(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/clbg_fixtures").join(rel)
}

fn float_fixture(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/float_fixtures").join(rel)
}

/// `main` + the CLBG closed world (OTP 29.1.2 `lists`/`io_lib`/`io_lib_format`, shim `io`).
fn world(main: PathBuf) -> Vec<Vec<u8>> {
    let mut files = vec![main];
    for m in ["lists", "io_lib", "io_lib_format"] {
        files.push(clbg(&format!("otp29/{m}.beam")));
    }
    for m in ["io", "file", "rpc", "clbg_stdin"] {
        files.push(clbg(&format!("shim/{m}.beam")));
    }
    files.iter().map(|p| std::fs::read(p).unwrap()).collect()
}

/// Optimized SSA (oracle on), exactly as `compile_beams_timed` builds it.
fn optimized(raw: &[Vec<u8>]) -> SsaProgram {
    let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();
    let beam = beamc_driver::pipeline::decode_all(&slices).unwrap();
    let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
    let (inf, value_facts) = beamc_oracle::infer_values(&beam, &ssa);
    let fx = opt::facts::check(&ssa, &value_facts);
    let w = beamc_oracle::plan_with_facts(&ssa, &inf, value_facts, &fx, &mut |_| {});
    let mut t = beamc_driver::Timings::default();
    let (p, _) = beamc_driver::pipeline::optimize_program_par(&ssa, &w, Some(fx), &mut t).unwrap();
    p
}

fn name(p: &SsaProgram, f: &SsaFunction) -> String {
    format!(
        "{}:{}/{}",
        p.atom_table[f.mod_atom as usize], p.atom_table[f.fun_atom as usize], f.arity
    )
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
struct FloatCount {
    boxes: usize,
    unboxes: usize,
    arith: usize,
}

fn is_prim(i: &SsaInstr, want: &PrimOp) -> bool {
    matches!(i, SsaInstr::Prim { op, .. } if op == want)
}

fn count_in(f: &SsaFunction, blocks: &[usize]) -> FloatCount {
    let mut c = FloatCount::default();
    for &b in blocks {
        for i in &f.blocks[b].instrs {
            if let SsaInstr::Prim { op, .. } = i {
                match op {
                    PrimOp::FloatBox => c.boxes += 1,
                    PrimOp::FloatUnbox => c.unboxes += 1,
                    PrimOp::FloatArith(_) => c.arith += 1,
                    _ => {}
                }
            }
        }
    }
    c
}

fn all_blocks(f: &SsaFunction) -> Vec<usize> {
    (0..f.blocks.len()).collect()
}

/// Blocks inside some natural loop of `f`.
fn loop_blocks(f: &SsaFunction) -> Vec<usize> {
    let g = cfg::build(f);
    let loops = cfg::natural_loops(f, &g);
    (0..f.blocks.len()).filter(|&b| loops.depth[b] > 0).collect()
}

/// `FloatUnbox`es whose operand is defined by a `FloatBox` (the cancellation leaves none).
fn unbox_of_box(f: &SsaFunction) -> usize {
    let mut boxed = vec![false; f.val_types.len()];
    for b in &f.blocks {
        for i in &b.instrs {
            if let SsaInstr::Prim { dsts, op: PrimOp::FloatBox, .. } = i {
                boxed[dsts[0].0 as usize] = true;
            }
        }
    }
    let mut n = 0;
    for b in &f.blocks {
        for i in &b.instrs {
            if let SsaInstr::Prim { args, op: PrimOp::FloatUnbox | PrimOp::FloatFromTerm, .. } = i {
                if boxed[args[0].0 as usize] {
                    n += 1;
                }
            }
        }
    }
    n
}

// --- Tiny SSA builder ------------------------------------------------------------------------

struct Fb {
    f: SsaFunction,
}

impl Fb {
    fn new(id: u32, params: &[ValType], rets: &[ValType]) -> (Fb, Vec<ValId>) {
        let mut fb = Fb {
            f: SsaFunction {
                id: FuncId(id),
                mod_atom: 0,
                fun_atom: 10 + id,
                arity: params.len() as u16,
                conv: CallConv::Boxed,
                param_types: params.to_vec(),
                ret_types: rets.to_vec(),
                blocks: Vec::new(),
                val_types: Vec::new(),
            },
        };
        let (_, ps) = fb.block(params);
        (fb, ps)
    }
    fn val(&mut self, t: ValType) -> ValId {
        self.f.val_types.push(t);
        ValId(self.f.val_types.len() as u32 - 1)
    }
    fn block(&mut self, params: &[ValType]) -> (BlockId, Vec<ValId>) {
        let ps: Vec<ValId> = params.iter().map(|t| self.val(*t)).collect();
        let id = BlockId(self.f.blocks.len() as u32);
        self.f.blocks.push(SsaBlock { id, params: ps.clone(), instrs: Vec::new(), term: SsaTerm::Unreachable });
        (id, ps)
    }
    fn push(&mut self, b: BlockId, i: SsaInstr) {
        self.f.blocks[b.0 as usize].instrs.push(i);
    }
    fn term(&mut self, b: BlockId, t: SsaTerm) {
        self.f.blocks[b.0 as usize].term = t;
    }
    fn prim(&mut self, b: BlockId, op: PrimOp, args: &[ValId], t: ValType) -> ValId {
        let d = self.val(t);
        self.push(b, SsaInstr::Prim { dsts: vec![d], op, args: args.to_vec(), fail: None });
        d
    }
    fn unbox(&mut self, b: BlockId, x: ValId) -> ValId {
        self.prim(b, PrimOp::FloatUnbox, &[x], ValType::F64)
    }
    fn fbox(&mut self, b: BlockId, x: ValId) -> ValId {
        self.prim(b, PrimOp::FloatBox, &[x], ValType::Term)
    }
    fn arith(&mut self, b: BlockId, op: FloatOp, x: ValId, y: ValId) -> ValId {
        self.prim(b, PrimOp::FloatArith(op), &[x, y], ValType::F64)
    }
    fn fconst(&mut self, b: BlockId, bits: u64, t: ValType) -> ValId {
        let d = self.val(t);
        self.push(b, SsaInstr::ConstFloatBits { dst: d, bits });
        d
    }
}

fn program(functions: Vec<SsaFunction>, exports: &[u32], literals: Vec<LitNode>) -> SsaProgram {
    SsaProgram {
        atom_table: (0..64).map(|i| format!("a{i}")).collect(),
        functions,
        exports: exports.iter().map(|&f| (0, 10 + f, 1, FuncId(f))).collect(),
        literals,
        ..Default::default()
    }
}

const ONE: u64 = 0x3FF0_0000_0000_0000;
const HALF: u64 = 0x3FE0_0000_0000_0000;

// ---------------------------------------------------------------------------------------------
// SSA unit tests

/// `f(X) -> Y = X + X, Y * Y` as the BEAM compiler lowers it when `Y` is spilled across a
/// call: box, then unbox again. Also `FloatUnbox(float literal)`.
#[test]
fn box_unbox_cancellation_and_literals() {
    let t = ValType::Term;
    let (mut fb, ps) = Fb::new(0, &[t], &[t]);
    let b0 = BlockId(0);
    let x = fb.unbox(b0, ps[0]);
    let y = fb.arith(b0, FloatOp::Add, x, x);
    let yb = fb.fbox(b0, y);
    let y2 = fb.unbox(b0, yb);
    let lit = fb.val(t);
    fb.push(b0, SsaInstr::ConstLiteral { dst: lit, lit: 0 });
    let l = fb.unbox(b0, lit);
    let z = fb.arith(b0, FloatOp::Mul, y2, y2);
    let z2 = fb.arith(b0, FloatOp::Add, z, l);
    // `FloatBox(FloatUnbox X)` is `X` itself.
    let xb = fb.fbox(b0, x);
    let r = fb.fbox(b0, z2);
    let tup = fb.val(t);
    fb.push(b0, SsaInstr::MakeTuple { dst: tup, elems: vec![r, xb], stack_alloc: false });
    fb.term(b0, SsaTerm::Return(vec![tup]));
    let p = program(vec![fb.finish()], &[0], vec![LitNode::FloatBits(HALF)]);
    let (o, st) = opt::optimize_program_with_stats(&p, &ProgramWitness::default()).unwrap();
    assert!(!st.fell_back);
    let f = &o.functions[0];
    let c = count_in(f, &all_blocks(f));
    assert_eq!(c, FloatCount { boxes: 1, unboxes: 1, arith: 3 }, "{f:#?}");
    assert_eq!(unbox_of_box(f), 0);
    // The literal became an unboxed constant.
    assert!(f.blocks.iter().flat_map(|b| &b.instrs).any(
        |i| matches!(i, SsaInstr::ConstFloatBits { dst, bits: HALF } if f.val_types[dst.0 as usize] == ValType::F64)
    ));
    // The tuple stores the original `X` term (no re-box).
    let mk = f.blocks.iter().flat_map(|b| &b.instrs).find_map(|i| match i {
        SsaInstr::MakeTuple { elems, .. } => Some(elems.clone()),
        _ => None,
    });
    assert_eq!(mk.unwrap()[1], f.blocks[0].params[0]);
}

impl Fb {
    fn finish(self) -> SsaFunction {
        self.f
    }
}

/// `acc(N, X)`-style loop: `loop(I, Acc) -> if I < 10 -> loop(I + 1, Acc + 0.5) ; true -> Acc`
/// with the accumulator entering as a float constant. The loop-carried `Term` phi becomes an
/// `F64` phi and the only remaining box sits on the exit.
#[test]
fn loop_carried_f64_phi() {
    let t = ValType::Term;
    let (mut fb, _ps) = Fb::new(0, &[], &[t]);
    let b0 = BlockId(0);
    let zero = fb.val(t);
    fb.push(b0, SsaInstr::ConstSmall { dst: zero, val: 0 });
    let acc0 = fb.fconst(b0, 0, t);
    let (hdr, hp) = fb.block(&[t, t]);
    let (body, _) = fb.block(&[]);
    let (exit, _) = fb.block(&[]);
    fb.term(b0, SsaTerm::Jump { target: hdr, args: vec![zero, acc0] });
    fb.push(hdr, SsaInstr::RedsCheck { cost: 1 });
    let ten = fb.val(t);
    fb.push(hdr, SsaInstr::ConstSmall { dst: ten, val: 10 });
    let c = fb.val(ValType::Bool);
    fb.push(hdr, SsaInstr::CmpLt { dst: c, lhs: hp[0], rhs: ten });
    fb.term(hdr, SsaTerm::Branch { cond: c, then_bb: body, then_args: vec![], else_bb: exit, else_args: vec![] });
    let one = fb.val(t);
    fb.push(body, SsaInstr::ConstSmall { dst: one, val: 1 });
    let i1 = fb.val(t);
    fb.push(body, SsaInstr::Add { dst: i1, lhs: hp[0], rhs: one, overflow: None });
    let a = fb.unbox(body, hp[1]);
    let h = fb.fconst(body, HALF, ValType::F64);
    let a1 = fb.arith(body, FloatOp::Add, a, h);
    let a1b = fb.fbox(body, a1);
    fb.term(body, SsaTerm::Jump { target: hdr, args: vec![i1, a1b] });
    fb.term(exit, SsaTerm::Return(vec![hp[1]]));
    let p = program(vec![fb.finish()], &[0], vec![]);
    let (o, st) = opt::optimize_program_with_stats(&p, &ProgramWitness::default()).unwrap();
    assert!(!st.fell_back);
    let f = &o.functions[0];
    let lb = loop_blocks(f);
    assert!(!lb.is_empty());
    assert_eq!(count_in(f, &lb), FloatCount { boxes: 0, unboxes: 0, arith: 1 }, "{f:#?}");
    assert_eq!(count_in(f, &all_blocks(f)).boxes, 1);
    // Some block parameter is now F64.
    assert!(f.blocks.iter().flat_map(|b| &b.params).any(|v| f.val_types[v.0 as usize] == ValType::F64));
}

/// `half(X) -> X / 2.0` (internal) called as `half(1.0 + 1.0) + 1.0` from an exported caller:
/// an `F64` param + `F64` return Dual ABI worker; the caller calls the worker directly with
/// raw bits and keeps the result unboxed.
fn half_program() -> SsaProgram {
    let t = ValType::Term;
    // f0 (exported): caller.
    let (mut c, _cp) = Fb::new(0, &[], &[t]);
    let b0 = BlockId(0);
    let one = c.fconst(b0, ONE, ValType::F64);
    let two = c.arith(b0, FloatOp::Add, one, one);
    let twob = c.fbox(b0, two);
    let r = c.val(t);
    c.push(b0, SsaInstr::CallDirect { dsts: vec![r], callee: FuncId(1), args: vec![twob], exc: None });
    let ru = c.unbox(b0, r);
    let s = c.arith(b0, FloatOp::Add, ru, one);
    let sb = c.fbox(b0, s);
    c.term(b0, SsaTerm::Return(vec![sb]));
    // f1 (internal): half.
    let (mut h, hp) = Fb::new(1, &[t], &[t]);
    let x = h.unbox(b0, hp[0]);
    let hv = h.fconst(b0, HALF, ValType::F64);
    let y = h.arith(b0, FloatOp::Mul, x, hv);
    let yb = h.fbox(b0, y);
    h.term(b0, SsaTerm::Return(vec![yb]));
    program(vec![c.finish(), h.finish()], &[0], vec![])
}

fn f64_witness(params: Vec<ValType>, rets: Vec<ValType>) -> ProgramWitness {
    ProgramWitness {
        type_hints: vec![FuncTypeWitness { func: FuncId(1), specialize_unboxed: true, param_types: params, ret_types: rets }],
        ..Default::default()
    }
}

#[test]
fn f64_dual_abi_param_and_return() {
    let p = half_program();
    let w = f64_witness(vec![ValType::F64], vec![ValType::F64]);
    let (o, st) = opt::optimize_program_with_stats(&p, &w).unwrap();
    assert!(!st.fell_back);
    assert_eq!(st.dual_abi, 1);
    let worker = o
        .functions
        .iter()
        .find(|f| f.conv == CallConv::UnboxedWorker)
        .expect("F64 worker");
    assert_eq!(worker.param_types, vec![ValType::F64]);
    assert_eq!(worker.ret_types, vec![ValType::F64]);
    // Worker: no box / unbox at all (raw bits in, raw bits out).
    assert_eq!(count_in(worker, &all_blocks(worker)), FloatCount { boxes: 0, unboxes: 0, arith: 1 });
    // Caller: calls the worker directly; only the final result is boxed.
    let caller = &o.functions[0];
    assert!(caller.blocks.iter().flat_map(|b| &b.instrs).any(
        |i| matches!(i, SsaInstr::CallDirect { callee, .. } if *callee == worker.id)
    ));
    assert_eq!(count_in(caller, &all_blocks(caller)), FloatCount { boxes: 1, unboxes: 0, arith: 2 });
    // Wrapper (keeps FuncId 1): dynamic `is_float` test before unboxing.
    let wrapper = &o.functions[1];
    assert!(wrapper.blocks.iter().flat_map(|b| &b.instrs).any(
        |i| is_prim(i, &PrimOp::TypeTest(TypeTest::Float))
    ));
}

/// An `F64` return the core cannot prove (the function may return a non-float) is rejected
/// (the whole witness, as for an unprovable `I64` return); an `F64` param alone is fine.
#[test]
fn f64_return_witness_must_be_provable() {
    let t = ValType::Term;
    // f1(X) -> X (returns its argument, may be anything).
    let (mut c, _) = Fb::new(0, &[], &[t]);
    let b0 = BlockId(0);
    let a = c.val(t);
    c.push(b0, SsaInstr::ConstAtom { dst: a, atom_id: 3 });
    let r = c.val(t);
    c.push(b0, SsaInstr::CallDirect { dsts: vec![r], callee: FuncId(1), args: vec![a], exc: None });
    c.term(b0, SsaTerm::Return(vec![r]));
    let (mut id, ip) = Fb::new(1, &[t], &[t]);
    id.term(b0, SsaTerm::Return(vec![ip[0]]));
    let p = program(vec![c.finish(), id.finish()], &[0], vec![]);
    let (o, st) = opt::optimize_program_with_stats(&p, &f64_witness(vec![t], vec![ValType::F64])).unwrap();
    assert!(!st.fell_back);
    assert_eq!(st.dual_abi, 0);
    assert!(o.functions.iter().all(|f| f.ret_types.iter().all(|r| *r != ValType::F64)));
    // F64 param on a non-float argument: accepted, the wrapper's `is_float` test sends the
    // atom to the generic clone; the direct call site is *not* redirected (unproven).
    let (o, st) = opt::optimize_program_with_stats(&p, &f64_witness(vec![ValType::F64], vec![t])).unwrap();
    assert!(!st.fell_back);
    assert_eq!(st.dual_abi, 1);
    let caller = &o.functions[0];
    assert!(caller.blocks.iter().flat_map(|b| &b.instrs).any(
        |i| matches!(i, SsaInstr::CallDirect { callee: FuncId(1), .. })
    ));
}

/// `FloatBox` is an inline bump allocation and `FloatUnbox` an inline header check: the only
/// `beamrt_prim` calls left are `FloatArith` and the cold `badarith` path of the unbox.
#[test]
fn mach_inlines_float_box_and_unbox() {
    let t = ValType::Term;
    let (mut fb, ps) = Fb::new(0, &[t, t], &[t]);
    let b0 = BlockId(0);
    let x = fb.unbox(b0, ps[0]);
    let y = fb.unbox(b0, ps[1]);
    let z = fb.arith(b0, FloatOp::Add, x, y);
    let zb = fb.fbox(b0, z);
    let k = fb.fconst(b0, HALF, ValType::F64);
    let kb = fb.fbox(b0, k);
    let tup = fb.val(t);
    fb.push(b0, SsaInstr::MakeTuple { dst: tup, elems: vec![zb, kb], stack_alloc: false });
    fb.term(b0, SsaTerm::Return(vec![tup]));
    let p = program(vec![fb.finish()], &[0], vec![]);
    for target in [
        beamc_core::Target::LinuxX86_64,
        beamc_core::Target::LinuxAArch64,
        beamc_core::Target::MacOSAArch64,
    ] {
        let low = lower_rt::lower_program(&p, target).unwrap();
        let m = mach::select_and_validate(&low, target, &[]).unwrap();
        let f = &m.functions[0];
        let prim_calls = f.ops.iter().filter(|o| matches!(o, MachOp::CallRt { sym: RtSym::Prim, .. })).count();
        // 2 cold unbox slow paths + 1 FloatArith; nothing for the two boxes.
        assert_eq!(prim_calls, 3, "{target:?}: {:#?}", f.ops);
        assert_eq!(f.prims.iter().filter(|p| **p == PrimOp::FloatBox).count(), 0);
        assert_eq!(f.prims.iter().filter(|p| **p == PrimOp::FloatUnbox).count(), 2);
        // One heap check covers both boxes and the tuple (2 + 2 + 3 words).
        let gc = f.ops.iter().filter(|o| matches!(o, MachOp::CallRt { sym: RtSym::GcAlloc, .. })).count();
        assert_eq!(gc, 1);
        // Both encoders accept the new operand forms (unscaled negative offsets, masks).
        beamc_core::encode::encode_program(&m, target).unwrap();
    }
}

// ---------------------------------------------------------------------------------------------
// CLBG hot loops

fn clbg_optimized(task: &str) -> SsaProgram {
    optimized(&world(clbg(&format!("{task}.beam"))))
}

fn functions<'a>(p: &'a SsaProgram, n: &str) -> Vec<&'a SsaFunction> {
    p.functions.iter().filter(|f| name(p, f) == n).collect()
}

#[test]
fn spectralnorm_inner_loops_carry_floats_unboxed() {
    let p = clbg_optimized("spectralnorm");
    for n in ["spectralnorm:avloop/4", "spectralnorm:atvloop/4"] {
        let fs = functions(&p, n);
        let worker = fs
            .iter()
            .find(|f| f.param_types.last() == Some(&ValType::F64))
            .unwrap_or_else(|| panic!("{n}: no F64 Dual ABI worker among {:?}", fs.iter().map(|f| &f.param_types).collect::<Vec<_>>()));
        let lb = loop_blocks(worker);
        assert!(!lb.is_empty(), "{n}: no loop");
        let c = count_in(worker, &lb);
        assert_eq!((c.boxes, c.unboxes), (0, 0), "{n}: {worker:#?}");
        assert!(c.arith >= 4);
        assert!(worker.blocks.iter().flat_map(|b| &b.params).any(|v| worker.val_types[v.0 as usize] == ValType::F64));
    }
    for f in &p.functions {
        assert_eq!(unbox_of_box(f), 0, "{}", name(&p, f));
    }
}

#[test]
fn nbody_boxes_only_tuple_fields() {
    let p = clbg_optimized("nbody");
    for f in &p.functions {
        assert_eq!(unbox_of_box(f), 0, "{}", name(&p, f));
    }
    // adv1/4's loop: 14 planet-tuple field reads + the `math:sqrt` result are unboxed, the 6
    // updated velocity fields + the `math:sqrt` argument are boxed (before the box/unbox
    // cancellation: 22 unboxes, 11 boxes).
    let f = functions(&p, "nbody:adv1/4")[0];
    let c = count_in(f, &loop_blocks(f));
    assert_eq!((c.boxes, c.unboxes, c.arith), (7, 15, 25), "{f:#?}");
}

// ---------------------------------------------------------------------------------------------
// End to end

fn libbeamrt() -> &'static Path {
    static LIB: OnceLock<PathBuf> = OnceLock::new();
    LIB.get_or_init(|| {
        if let Some(p) = std::env::var_os("BEAMRT_LIB") {
            return PathBuf::from(p);
        }
        let exe = std::env::current_exe().unwrap();
        let mut cands: Vec<PathBuf> = Vec::new();
        let mut scan = |dir: &Path, prefix: &str| {
            if let Ok(rd) = std::fs::read_dir(dir) {
                for e in rd.flatten() {
                    let n = e.file_name().to_string_lossy().into_owned();
                    if n.starts_with(prefix) && n.ends_with(".a") {
                        cands.push(e.path());
                    }
                }
            }
        };
        for dir in exe.ancestors() {
            if matches!(dir.file_name().and_then(|n| n.to_str()), Some("debug" | "release")) {
                scan(dir, "libbeamrt");
                scan(&dir.join("deps"), "libbeamrt-");
                if let Ok(rd) = std::fs::read_dir(dir.join("build").join("beamrt")) {
                    for e in rd.flatten() {
                        scan(&e.path().join("out"), "libbeamrt-");
                    }
                }
                break;
            }
        }
        cands
            .into_iter()
            .max_by_key(|p| p.metadata().and_then(|m| m.modified()).ok())
            .expect("libbeamrt.a not found (beamrt is a dev-dependency; or set BEAMRT_LIB)")
    })
}

#[test]
fn float_opt_e2e_matches_otp() {
    let raw = world(float_fixture("float_opt.beam"));
    // The fixture exercises the new paths: an F64 worker and an F64 loop phi exist.
    let p = optimized(&raw);
    let ours: Vec<&SsaFunction> = p.functions.iter().filter(|f| name(&p, f).starts_with("float_opt:")).collect();
    assert!(ours.iter().any(|f| f.param_types.contains(&ValType::F64)), "no F64 Dual ABI worker");
    assert!(ours.iter().any(|f| f.ret_types.contains(&ValType::F64)), "no F64 return");
    assert!(ours.iter().any(|f| f.blocks.iter().flat_map(|b| &b.params).any(|v| f.val_types[v.0 as usize] == ValType::F64 && b_is_not_entry(f, *v))));
    let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();
    let mut prog = compile_beams(&slices, host_target(), true).unwrap();
    let x = entry_xentry_symbol(&prog, "float_opt", "main", 1).unwrap();
    append_entry_glue(&mut prog, &x, 1).unwrap();
    let dir = std::env::temp_dir().join(format!("beamc-float-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("float_opt");
    let obj = exe.with_extension("o");
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    link_executable(host_target(), obj, libbeamrt().to_path_buf(), exe.clone(), Vec::new()).unwrap();
    let out = Command::new(&exe).arg("1").output().unwrap();
    let want = std::fs::read_to_string(float_fixture("float_opt.out")).unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), want, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success());
    let _ = std::fs::remove_dir_all(&dir);
}

fn b_is_not_entry(f: &SsaFunction, v: ValId) -> bool {
    !f.blocks[0].params.contains(&v)
}

// ---------------------------------------------------------------------------------------------
// Inspection helper (not a test): `TASK=nbody FULL=1 FN=adv1 cargo test --release -p
// beamc-driver --test float_opt_tests -- --ignored --nocapture`.

#[test]
#[ignore]
fn dump_task() {
    let task = std::env::var("TASK").unwrap_or("nbody".into());
    let p = clbg_optimized(&task);
    for f in &p.functions {
        let n = name(&p, f);
        if !n.starts_with(&format!("{task}:")) {
            continue;
        }
        let c = count_in(f, &all_blocks(f));
        let l = count_in(f, &loop_blocks(f));
        println!("== {n} id={} params={:?} rets={:?} all={c:?} loops={l:?}", f.id.0, f.param_types, f.ret_types);
        let full = std::env::var("FULL").is_ok();
        let pick = std::env::var("FN").map(|x| format!("{n} id={}", f.id.0).contains(&x)).unwrap_or(true);
        if full && pick {
            for b in &f.blocks {
                println!("  b{} {:?}", b.id.0, b.params.iter().map(|v| (v.0, f.val_types[v.0 as usize])).collect::<Vec<_>>());
                for i in &b.instrs {
                    println!("    {i:?}");
                }
                println!("    -> {:?}", b.term);
            }
        }
    }
}
