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

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use beamc_core::lower_rt;
use beamc_core::mach::{self, MachOp, RtSym};
use beamc_core::opt::{self, cfg};
use beamc_core::ssa::{
    BlockId, CallConv, FloatOp, FuncId, InlineBif, LitNode, PrimOp, SsaBlock, SsaFunction, SsaInstr,
    SsaProgram, SsaTerm, TypeTest, ValId, ValType,
};
use beamc_core::witness::{FuncTypeWitness, ProgramWitness};
use beamc_driver::link::{host_target, link_executable};
use beamc_driver::{append_entry_glue, compile_beams, entry_xentry_symbol, write_object};
use common::TempDir;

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
    // adv1/4's loop: the 14 planet-tuple field reads are unboxed and the 6 updated velocity
    // fields are boxed; `math:sqrt` is a hardware `FloatArith(Sqrt)` on the unboxed distance
    // (Track 9A: its argument box and result unbox are gone, 25 + 1 float ops).
    let f = functions(&p, "nbody:adv1/4")[0];
    let c = count_in(f, &loop_blocks(f));
    assert_eq!((c.boxes, c.unboxes, c.arith), (6, 14, 26), "{f:#?}");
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
                if let Ok(rd) = std::fs::read_dir(dir.join("build").join("beamrt-static")) {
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
            .expect("libbeamrt.a not found (beamrt-static is a dev-dependency; or set BEAMRT_LIB)")
    })
}

/// Compile `float_fixtures/<module>.beam` (+ the CLBG closed world) for `target`, link it
/// against `lib` and run `<module>:main/1` (through `runner` when cross-running).
fn run_fixture(module: &str, target: beamc_core::Target, lib: &Path, runner: &[&str]) -> std::process::Output {
    let raw = world(float_fixture(&format!("{module}.beam")));
    let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();
    let mut prog = compile_beams(&slices, target, true).unwrap();
    let x = entry_xentry_symbol(&prog, module, "main", 1).unwrap();
    append_entry_glue(&mut prog, &x, 1).unwrap();
    let dir = TempDir::new(&format!("float-{module}-{target:?}"));
    let exe = dir.join(module);
    let obj = exe.with_extension("o");
    std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
    link_executable(target, obj, lib.to_path_buf(), exe.clone(), Vec::new()).unwrap();
    if runner.is_empty() {
        Command::new(&exe).arg("1").output().unwrap()
    } else {
        Command::new(runner[0]).args(&runner[1..]).arg(&exe).arg("1").output().unwrap()
    }
}

fn assert_matches_otp(module: &str, out: &std::process::Output) {
    let want = std::fs::read_to_string(float_fixture(&format!("{module}.out"))).unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), want, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success());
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
    let out = run_fixture("float_opt", host_target(), libbeamrt(), &[]);
    assert_matches_otp("float_opt", &out);
}

/// Track 10A: every `trunc/1` of the fixture is an inline `PrimOp::Bif(Trunc)` whose machine
/// code converts in hardware (`FloatToInt`), and the program prints exactly what OTP 29
/// prints: signs, -0.0, both sides of the 2^59 fixnum boundary, huge floats and bignums
/// (bignum results from the slow path), `badarg` via `try` / `catch` / guards, and loops
/// with live values and allocation across the slow path.
#[test]
fn t10a_inline_trunc_e2e_matches_otp() {
    let raw = world(float_fixture("trunc_bif.beam"));
    let p = optimized(&raw);
    let ours: Vec<&SsaFunction> = p.functions.iter().filter(|f| name(&p, f).starts_with("trunc_bif:")).collect();
    for f in &ours {
        for c in call_bifs(&p, f) {
            assert!(!["erlang:trunc/1", "erlang:rem/2", "erlang:div/2"].contains(&c.as_str()), "{}: {c} not inlined", name(&p, f));
        }
    }
    assert!(ours.iter().filter(|f| has_bif(f, InlineBif::Trunc)).count() >= 3);
    assert!(ours.iter().any(|f| has_bif(f, InlineBif::Rem)) && ours.iter().any(|f| has_bif(f, InlineBif::Div)));
    for target in [beamc_core::Target::LinuxX86_64, beamc_core::Target::LinuxAArch64] {
        let low = lower_rt::lower_program(&p, target).unwrap();
        let m = mach::select_and_validate(&low, target, &[]).unwrap();
        let n = m.functions.iter().flat_map(|f| &f.ops).filter(|o| matches!(o, MachOp::FloatToInt { .. })).count();
        assert!(n >= 3, "{target:?}: {n} FloatToInt");
    }
    let out = run_fixture("trunc_bif", host_target(), libbeamrt(), &[]);
    assert_matches_otp("trunc_bif", &out);
}

/// Track 10A end to end: the EEx-template-shaped `eex_like:render/1` (2,600 call results, wide
/// binary constructions; previously `invalid spill frame size` with and without the oracle)
/// and `wide_ops` (IRC witness over split >16-operand `Prim`s) run natively, with the oracle's
/// IRC witnesses and with the baseline allocator, printing exactly what OTP 29 prints.
#[test]
fn t10a_eex_like_and_wide_ops_e2e_match_otp() {
    let dir_in = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/t10a_fixtures");
    for module in ["eex_like", "wide_ops"] {
        let want = std::fs::read_to_string(dir_in.join(format!("{module}.out"))).unwrap();
        for oracle in [true, false] {
            let raw = world(dir_in.join(format!("{module}.beam")));
            let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();
            let target = host_target();
            let mut prog = compile_beams(&slices, target, oracle).unwrap();
            let x = entry_xentry_symbol(&prog, module, "main", 1).unwrap();
            append_entry_glue(&mut prog, &x, 1).unwrap();
            let dir = TempDir::new(&format!("t10a-{module}-{oracle}"));
            let exe = dir.join(module);
            let obj = exe.with_extension("o");
            std::fs::write(&obj, write_object(&prog).unwrap()).unwrap();
            link_executable(target, obj, libbeamrt().to_path_buf(), exe.clone(), Vec::new()).unwrap();
            let out = Command::new(&exe).arg("1").output().unwrap();
            assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{module} oracle={oracle}: {}", String::from_utf8_lossy(&out.stderr));
            assert!(out.status.success());
        }
    }
}

fn b_is_not_entry(f: &SsaFunction, v: ValId) -> bool {
    !f.blocks[0].params.contains(&v)
}

// ---------------------------------------------------------------------------------------------
// Track 9A: hardware floating point and inline BIF fast paths

fn prims_of<'a>(f: &'a SsaFunction) -> impl Iterator<Item = &'a PrimOp> + 'a {
    f.blocks.iter().flat_map(|b| &b.instrs).filter_map(|i| match i {
        SsaInstr::Prim { op, .. } => Some(op),
        _ => None,
    })
}

fn has_bif(f: &SsaFunction, want: InlineBif) -> bool {
    prims_of(f).any(|op| matches!(op, PrimOp::Bif { bif, .. } if *bif == want))
}

fn call_bifs<'a>(p: &'a SsaProgram, f: &'a SsaFunction) -> Vec<String> {
    f.blocks
        .iter()
        .flat_map(|b| &b.instrs)
        .filter_map(|i| match i {
            SsaInstr::CallBif { mod_atom, fun_atom, args, .. } => Some(format!(
                "{}:{}/{}",
                p.atom_table[*mod_atom as usize],
                p.atom_table[*fun_atom as usize],
                args.len()
            )),
            _ => None,
        })
        .collect()
}

/// Every `element/2`, `tuple_size/1`, `hd/1`, `tl/1`, `byte_size/1`, `bit_size/1` and
/// `math:sqrt/1` call of the fixture is an inline `PrimOp::Bif` (or, for `math:sqrt` of a
/// float, a hardware `FloatArith(Sqrt)`), and the program prints exactly what OTP 29 prints:
/// valid inputs, boundaries, `badarg` / `badarith` through `try`, `catch` and guard fail
/// edges, `-0.0`, overflow to infinity, NaN, bignum `fconv`, GC with live values.
#[test]
fn t9a_inline_bif_e2e_matches_otp() {
    let raw = world(float_fixture("inline_bif.beam"));
    let p = optimized(&raw);
    let ours: Vec<&SsaFunction> = p.functions.iter().filter(|f| name(&p, f).starts_with("inline_bif:")).collect();
    let inlined = [
        "erlang:element/2",
        "erlang:tuple_size/1",
        "erlang:hd/1",
        "erlang:tl/1",
        "erlang:byte_size/1",
        "erlang:bit_size/1",
        "math:sqrt/1",
    ];
    for f in &ours {
        for c in call_bifs(&p, f) {
            assert!(!inlined.contains(&c.as_str()), "{}: {c} not inlined", name(&p, f));
        }
    }
    for b in [
        InlineBif::Element,
        InlineBif::TupleSize,
        InlineBif::Hd,
        InlineBif::Tl,
        InlineBif::ByteSize,
        InlineBif::BitSize,
        InlineBif::MathSqrt,
    ] {
        assert!(ours.iter().any(|f| has_bif(f, b)), "no inline {b:?}");
    }
    // `sqrt_f(X) when is_float(X)`, `dist/1` and `sqrt_sum/2` (wherever they were inlined):
    // hardware sqrt of a proven float.
    let hw = ours.iter().map(|f| prims_of(f).filter(|op| **op == PrimOp::FloatArith(FloatOp::Sqrt)).count()).sum::<usize>();
    assert!(hw >= 3, "only {hw} hardware sqrts");
    for n in ["inline_bif:dist/1", "inline_bif:sqrt_sum/2"] {
        for f in functions(&p, n) {
            assert!(!has_bif(f, InlineBif::MathSqrt), "{n}: {f:#?}");
        }
    }
    let out = run_fixture("inline_bif", host_target(), libbeamrt(), &[]);
    assert_matches_otp("inline_bif", &out);
}

/// Track 11C: `trunc/1` of a certain float is `FloatTrunc` of the unboxed float (no
/// `FloatBox` feeding it, no inline `Bif { Trunc }` left in those functions; `fasta`'s
/// `select_random` loop included), and the program prints exactly what OTP 29 prints: the
/// fixnum boundary on both sides, `±2^63`, `±2^64`, `±DBL_MAX`, `-0.0`, subnormals, bignum
/// results on the cold path with unboxed floats live in FP registers across it.
#[test]
fn t11c_float_trunc_e2e_matches_otp() {
    let raw = world(float_fixture("float_trunc.beam"));
    let p = optimized(&raw);
    for n in ["float_trunc:tf/1", "float_trunc:live_loop/4", "float_trunc:select/3"] {
        let fs = functions(&p, n);
        assert!(!fs.is_empty(), "{n}");
        let truncs = fs.iter().map(|f| prims_of(f).filter(|op| matches!(op, PrimOp::FloatTrunc { .. })).count()).sum::<usize>();
        assert!(truncs >= 1, "{n}: no FloatTrunc");
        for f in &fs {
            assert!(!has_bif(f, InlineBif::Trunc), "{n}: {f:#?}");
        }
    }
    // `select/3`: the loop truncates without boxing a float.
    for f in functions(&p, "float_trunc:select/3") {
        for b in loop_blocks(f) {
            for i in &f.blocks[b].instrs {
                assert!(!matches!(i, SsaInstr::Prim { op: PrimOp::FloatBox, .. }), "select/3 boxes: {f:#?}");
            }
        }
    }
    let p = clbg_optimized("fasta");
    let all: Vec<&SsaFunction> = p.functions.iter().filter(|f| name(&p, f).starts_with("fasta:")).collect();
    assert!(all.iter().any(|f| prims_of(f).any(|op| matches!(op, PrimOp::FloatTrunc { .. }))), "fasta: no FloatTrunc");
    assert!(!all.iter().any(|f| has_bif(f, InlineBif::Trunc)), "fasta: boxed trunc left");
    let out = run_fixture("float_trunc", host_target(), libbeamrt(), &[]);
    assert_matches_otp("float_trunc", &out);
}

/// `float` segments (binary64, binary32, binary16, both endiannesses) and `float/1` print
/// exactly what OTP 29 prints: integers and floats rounded once, to nearest, ties to even;
/// bignums through binary64 first; infinity past a narrower width's largest finite value;
/// `badarg` only for an integer past the largest double.
#[test]
fn float_segments_round_as_otp() {
    let out = run_fixture("float_seg", host_target(), libbeamrt(), &[]);
    assert_matches_otp("float_seg", &out);
}

/// Bit syntax sizes and `size/1` print exactly what OTP 29 prints: `system_limit` for a
/// segment size past a small integer or overflowing with its unit, `badarg` for a negative or
/// non-integer one, whole bytes from `size/1`, and a float segment of no bits matching as 0.0.
#[test]
fn bit_syntax_sizes_match_otp() {
    let out = run_fixture("bs_size", host_target(), libbeamrt(), &[]);
    assert_matches_otp("bs_size", &out);
}

/// Integers past `BIG_ARITY_MAX` (65535 digits) behave as in OTP 29: `system_limit` from every
/// operation whose result would need more digits, on the direct and the resumable paths,
/// `badarg` for a bad digit first and from `binary_to_term`, and results of exactly 65535
/// digits valid.
#[test]
fn bignum_size_limit_matches_otp() {
    let out = run_fixture("big_limit", host_target(), libbeamrt(), &[]);
    assert_matches_otp("big_limit", &out);
}

/// `list_to_integer` of texts of a million characters or more at the same limit, in OTP 29's
/// order of checks (a non-digit among the first `digits_per_small + 1` is `badarg`, then the
/// size limits, then the digits).
#[test]
fn bignum_list_text_limit_matches_otp() {
    let out = run_fixture("big_limit_list", host_target(), libbeamrt(), &[]);
    assert_matches_otp("big_limit_list", &out);
}

/// Track 12A: every `band`/`bor`/`bxor`/`bnot`/`bsl`/`bsr` of the fixture is an inline
/// `PrimOp::Bif` (no `CallBif` left), `mandelbrot`'s pixel packing (`Bits bsl 1`) and
/// `fannkuchredux`'s `Index band 1` are inline too, and the program prints exactly what OTP 29
/// prints (fixnum boundary, bignum results and operands on the slow path, constant and
/// variable shift amounts, `badarith` through `try` / `catch` / guards, loops with GC).
#[test]
fn t12a_bitwise_bif_e2e_matches_otp() {
    let raw = world(float_fixture("bitwise_bif.beam"));
    let p = optimized(&raw);
    let ours: Vec<&SsaFunction> = p.functions.iter().filter(|f| name(&p, f).starts_with("bitwise_bif:")).collect();
    let ops = ["band", "bor", "bxor", "bnot", "bsl", "bsr"];
    for f in &ours {
        for c in call_bifs(&p, f) {
            assert!(!ops.iter().any(|o| c.starts_with(&format!("erlang:{o}/"))), "{}: {c} not inlined", name(&p, f));
        }
    }
    for b in [InlineBif::Band, InlineBif::Bor, InlineBif::Bxor, InlineBif::Bnot, InlineBif::Bsl, InlineBif::Bsr] {
        assert!(ours.iter().any(|f| has_bif(f, b)), "{b:?} missing");
    }
    for (task, want) in [("mandelbrot", InlineBif::Bsl), ("fannkuchredux", InlineBif::Band)] {
        let p = clbg_optimized(task);
        let fs: Vec<&SsaFunction> = p.functions.iter().filter(|f| name(&p, f).starts_with(&format!("{task}:"))).collect();
        assert!(fs.iter().any(|f| has_bif(f, want)), "{task}: no inline {want:?}");
        for f in &fs {
            for c in call_bifs(&p, f) {
                assert!(!ops.iter().any(|o| c.starts_with(&format!("erlang:{o}/"))), "{task}: {c} not inlined");
            }
        }
    }
    let out = run_fixture("bitwise_bif", host_target(), libbeamrt(), &[]);
    assert_matches_otp("bitwise_bif", &out);
}

/// The same fixtures compiled for Linux AArch64 and run natively on an AArch64 host, else under
/// `qemu-aarch64` (exercises the `fmov`/`fadd`/`fsqrt`/`scvtf` encodings, the three-address ALU
/// fusion and every fast path). See `common::Aarch64Runner`; on an AArch64 host the other
/// tests of this file already run these fixtures, so this one is for the x86-64 host.
#[cfg(not(all(target_arch = "aarch64", target_os = "linux")))]
#[test]
#[ignore = "needs BEAMRT_LIB_AARCH64, clang and qemu-aarch64; CI runs these fixtures natively in check-aarch64"]
fn t9a_inline_bif_e2e_aarch64_qemu() {
    let runner = common::Aarch64Runner::get()
        .expect("set BEAMRT_LIB_AARCH64 (an aarch64-unknown-linux-gnu libbeamrt.a) and install qemu-aarch64");
    let prefix: Vec<&str> = runner.prefix.iter().map(String::as_str).collect();
    for module in ["inline_bif", "float_opt", "trunc_bif", "float_trunc", "bitwise_bif", "float_chain", "bs_var", "bs_web", "float_seg", "bs_size", "big_limit", "big_limit_list"] {
        let out = run_fixture(module, beamc_core::Target::LinuxAArch64, &runner.runtime, &prefix);
        assert_matches_otp(module, &out);
    }
}

/// `spectralnorm`'s inner loops (`element/2` with a dynamic index, `fconv` of `a(I, J)` and of
/// the element) and `nbody`'s `adv1` loop (`math:sqrt`) contain no instruction that calls
/// the runtime on its main path: every value stays in its register across them.
#[test]
fn t9a_hot_loops_have_no_main_path_calls() {
    let p = clbg_optimized("spectralnorm");
    for n in ["spectralnorm:avloop/4", "spectralnorm:atvloop/4"] {
        let fs = functions(&p, n);
        let worker = fs.iter().find(|f| f.param_types.last() == Some(&ValType::F64)).expect("F64 worker");
        let lb = loop_blocks(worker);
        assert!(!lb.is_empty());
        let loop_instrs: Vec<&SsaInstr> = lb.iter().flat_map(|&b| &worker.blocks[b].instrs).collect();
        assert!(loop_instrs.iter().any(|i| matches!(i, SsaInstr::Prim { op: PrimOp::Bif { bif: InlineBif::Element, .. }, .. })), "{n}: {worker:#?}");
        assert!(loop_instrs.iter().any(|i| matches!(i, SsaInstr::Prim { op: PrimOp::FloatFromTerm, .. })), "{n}");
        for i in &loop_instrs {
            assert!(!opt::ir::is_call_like(worker, i), "{n}: main-path call in the loop: {i:?}");
            assert!(!matches!(i, SsaInstr::CallBif { .. }), "{n}: {i:?}");
        }
    }
    let p = clbg_optimized("nbody");
    let f = functions(&p, "nbody:adv1/4")[0];
    let lb = loop_blocks(f);
    let loop_instrs: Vec<&SsaInstr> = lb.iter().flat_map(|&b| &f.blocks[b].instrs).collect();
    assert!(loop_instrs.iter().any(|i| matches!(i, SsaInstr::Prim { op: PrimOp::FloatArith(FloatOp::Sqrt), .. })));
    for i in &loop_instrs {
        assert!(!matches!(i, SsaInstr::CallBif { .. } | SsaInstr::Prim { op: PrimOp::Bif { .. }, .. }), "{i:?}");
        assert!(!opt::ir::is_call_like(f, i), "nbody:adv1/4: main-path call in the loop: {i:?}");
    }
}

/// Machine code: `FloatArith` is a `FloatBin` / `FloatSqrt` (`Neg` a GPR `xor`) with a cold
/// `badarith` path, `FloatFromTerm` an inline small / boxed-float conversion, `PrimOp::Bif` an
/// inline fast path with a cold `beamrt_apply_mfa` call; none forces a spill, so a value live
/// across all of them keeps its register. All three encoders accept the new ops.
#[test]
fn t9a_mach_selects_hardware_fp_and_inline_bifs() {
    let t = ValType::Term;
    let (mut fb, ps) = Fb::new(0, &[t, t, t, t], &[t]);
    let b0 = BlockId(0);
    let x = fb.prim(b0, PrimOp::FloatFromTerm, &[ps[0]], ValType::F64);
    let y = fb.unbox(b0, ps[1]);
    // One source line per operation: no finiteness check is elided (Track 12A
    // `lower_rt::elide_float_checks` only works within a line), so each has its cold path.
    let a = fb.arith(b0, FloatOp::Add, x, y);
    fb.push(b0, SsaInstr::Line { line: 2 });
    let b = fb.arith(b0, FloatOp::Sub, a, y);
    fb.push(b0, SsaInstr::Line { line: 3 });
    let c = fb.arith(b0, FloatOp::Mul, b, x);
    fb.push(b0, SsaInstr::Line { line: 4 });
    let d = fb.arith(b0, FloatOp::Div, c, y);
    let e = fb.prim(b0, PrimOp::FloatArith(FloatOp::Neg), &[d], ValType::F64);
    fb.push(b0, SsaInstr::Line { line: 5 });
    let g = fb.prim(b0, PrimOp::FloatArith(FloatOp::Sqrt), &[e], ValType::F64);
    let gb = fb.fbox(b0, g);
    let el = fb.prim(b0, PrimOp::Bif { bif: InlineBif::Element, mod_atom: 1, fun_atom: 2 }, &[ps[2], ps[3]], t);
    let ts = fb.prim(b0, PrimOp::Bif { bif: InlineBif::TupleSize, mod_atom: 1, fun_atom: 3 }, &[ps[3]], t);
    let hd = fb.prim(b0, PrimOp::Bif { bif: InlineBif::Hd, mod_atom: 1, fun_atom: 4 }, &[ps[2]], t);
    let tl = fb.prim(b0, PrimOp::Bif { bif: InlineBif::Tl, mod_atom: 1, fun_atom: 5 }, &[ps[2]], t);
    let bs = fb.prim(b0, PrimOp::Bif { bif: InlineBif::ByteSize, mod_atom: 1, fun_atom: 6 }, &[ps[2]], t);
    let bi = fb.prim(b0, PrimOp::Bif { bif: InlineBif::BitSize, mod_atom: 1, fun_atom: 7 }, &[ps[2]], t);
    let sq = fb.prim(b0, PrimOp::Bif { bif: InlineBif::MathSqrt, mod_atom: 8, fun_atom: 9 }, &[ps[0]], t);
    let tup = fb.val(t);
    fb.push(b0, SsaInstr::MakeTuple { dst: tup, elems: vec![gb, el, ts, hd, tl, bs, bi, sq, ps[1]], stack_alloc: false });
    fb.term(b0, SsaTerm::Return(vec![tup]));
    let p = program(vec![fb.finish()], &[0], vec![]);
    let f = &p.functions[0];
    for i in &f.blocks[0].instrs {
        assert!(!opt::ir::is_call_like(f, i), "{i:?} forces spills");
    }
    for target in [
        beamc_core::Target::LinuxX86_64,
        beamc_core::Target::LinuxAArch64,
        beamc_core::Target::MacOSAArch64,
    ] {
        let low = lower_rt::lower_program(&p, target).unwrap();
        let m = mach::select_and_validate(&low, target, &[]).unwrap();
        let mf = &m.functions[0];
        let count = |pred: &dyn Fn(&MachOp) -> bool| mf.ops.iter().filter(|o| pred(o)).count();
        // The 4 arithmetic ops; each finiteness check is `fs1 = d - d` + `ucomisd fs1, fs1`
        // (5 `FloatArith` + the `math:sqrt/1` fast path).
        assert_eq!(count(&|o| matches!(o, MachOp::FloatBin { lhs, rhs, .. } if lhs != rhs)), 4, "{target:?}");
        assert_eq!(count(&|o| matches!(o, MachOp::FloatBin { lhs, rhs, .. } if lhs == rhs)), 6, "{target:?}");
        assert_eq!(count(&|o| matches!(o, MachOp::FloatCmp { a, b } if a == b)), 6, "{target:?}");
        // `Sqrt` + the `math:sqrt/1` fast path.
        assert_eq!(count(&|o| matches!(o, MachOp::FloatSqrt { .. })), 2, "{target:?}");
        assert_eq!(count(&|o| matches!(o, MachOp::IntToFloat { .. })), 1, "{target:?}");
        // Cold paths only: 5 `badarith` raises (+, -, *, /, sqrt), the `fconv` and unbox
        // fallbacks; 7 BIF fallbacks through the resolver.
        assert_eq!(count(&|o| matches!(o, MachOp::CallRt { sym: RtSym::Prim, .. })), 7, "{target:?}");
        assert_eq!(
            count(&|o| matches!(o, MachOp::CallRt { sym: RtSym::ApplyMfa, .. })
                || matches!(o, MachOp::CallFunc { func, .. } if beamc_core::abi_names::native_thunk::native_thunk_symbol(*func) == Some("beamrt_apply_mfa_packed_thunk"))),
            7,
            "{target:?}"
        );
        assert_eq!(count(&|o| matches!(o, MachOp::CallInd { .. })), 7, "{target:?}");
        assert!(mf.prims.iter().all(|p| !matches!(p, PrimOp::FloatArith(FloatOp::Sqrt) | PrimOp::Bif { .. })));
        beamc_core::encode::encode_program(&m, target).unwrap();
    }
}

/// Unchecked results of block 0 of the lowered function 0 (Track 12A
/// `lower_rt::elide_float_checks`), as the defined `ValId`s.
fn unchecked(p: &SsaProgram) -> Vec<ValId> {
    let low = lower_rt::lower_program(p, beamc_core::Target::LinuxX86_64).unwrap();
    let f = &low.functions[0].ssa;
    let mut v = Vec::new();
    for b in &f.blocks {
        for i in &b.instrs {
            if let SsaInstr::Prim { dsts, op: PrimOp::FloatArithUnchecked(_), fail, .. } = i {
                assert!(fail.is_none());
                v.push(dsts[0]);
            }
        }
    }
    v
}

/// Track 12A: a `FloatArith` whose non-finite result would make a later checked `FloatArith`
/// of the same line and exception edge fail (through `+ - *` operands, the `/` dividend,
/// `sqrt`, `-x`) drops its own check; a `/` divisor, another line, another exception edge, an
/// effect or another exception in between keep it. Every elided op still selects to a
/// `FloatBin` / `FloatSqrt` without a cold path, and all encoders accept the result.
#[test]
fn t12a_float_check_elision() {
    let t = ValType::Term;
    let f64t = ValType::F64;
    // a = x + y; b = a - y; c = b * x; d = c / y; e = -d; g = sqrt(e): only `g` is checked.
    let (mut fb, ps) = Fb::new(0, &[t, t], &[t]);
    let b0 = BlockId(0);
    fb.push(b0, SsaInstr::Line { line: 7 });
    let x = fb.unbox(b0, ps[0]);
    let y = fb.unbox(b0, ps[1]);
    let a = fb.arith(b0, FloatOp::Add, x, y);
    let b = fb.arith(b0, FloatOp::Sub, a, y);
    let c = fb.arith(b0, FloatOp::Mul, b, x);
    let d = fb.arith(b0, FloatOp::Div, c, y);
    let e = fb.prim(b0, PrimOp::FloatArith(FloatOp::Neg), &[d], f64t);
    let g = fb.prim(b0, PrimOp::FloatArith(FloatOp::Sqrt), &[e], f64t);
    let gb = fb.fbox(b0, g);
    fb.term(b0, SsaTerm::Return(vec![gb]));
    let p = program(vec![fb.finish()], &[0], vec![]);
    assert_eq!(unchecked(&p), vec![a, b, c, d]);
    for target in [beamc_core::Target::LinuxX86_64, beamc_core::Target::LinuxAArch64, beamc_core::Target::MacOSAArch64] {
        let low = lower_rt::lower_program(&p, target).unwrap();
        let m = mach::select_and_validate(&low, target, &[]).unwrap();
        let mf = &m.functions[0];
        let count = |pred: &dyn Fn(&MachOp) -> bool| mf.ops.iter().filter(|o| pred(o)).count();
        assert_eq!(count(&|o| matches!(o, MachOp::FloatBin { lhs, rhs, .. } if lhs != rhs)), 4, "{target:?}");
        // One finiteness check (`fs1 = g - g`), one `badarith` cold path (+ 2 unbox fallbacks).
        assert_eq!(count(&|o| matches!(o, MachOp::FloatBin { lhs, rhs, .. } if lhs == rhs)), 1, "{target:?}");
        assert_eq!(count(&|o| matches!(o, MachOp::CallRt { sym: RtSym::Prim, .. })), 3, "{target:?}");
        beamc_core::encode::encode_program(&m, target).unwrap();
    }

    // Kept: divisor (`q = y / a`), a `Line` in between, a different exception edge, a call
    // in between, and a result only read by a later *unchecked*-able op of another line.
    let (mut fb, ps) = Fb::new(0, &[t, t], &[t]);
    let b0 = BlockId(0);
    let (h, _) = fb.block(&[]);
    fb.push(h, SsaInstr::Line { line: 9 });
    let ne = fb.val(t);
    fb.push(h, SsaInstr::ConstNil { dst: ne });
    fb.term(h, SsaTerm::Return(vec![ne]));
    let x = fb.unbox(b0, ps[0]);
    let y = fb.unbox(b0, ps[1]);
    let a = fb.arith(b0, FloatOp::Add, x, y); // divisor of `q`: kept
    let q = fb.arith(b0, FloatOp::Div, y, a); // read by `r` after a Line: kept
    fb.push(b0, SsaInstr::Line { line: 8 });
    let r = fb.arith(b0, FloatOp::Mul, q, q); // read by `s2` (other edge): kept
    let s2 = fb.val(f64t);
    fb.push(b0, SsaInstr::Prim { dsts: vec![s2], op: PrimOp::FloatArith(FloatOp::Add), args: vec![r, x], fail: Some(h) });
    let u = fb.arith(b0, FloatOp::Mul, s2, s2); // a call between it and `w`: kept
    let ub = fb.fbox(b0, u);
    let cd = fb.val(t);
    fb.push(b0, SsaInstr::CallDirect { dsts: vec![cd], callee: FuncId(0), args: vec![ub, ub], exc: None });
    let w = fb.arith(b0, FloatOp::Sub, u, x); // checked (last)
    let wb = fb.fbox(b0, w);
    fb.term(b0, SsaTerm::Return(vec![wb]));
    let p = program(vec![fb.finish()], &[0], vec![]);
    assert_eq!(unchecked(&p), Vec::<ValId>::new());
}

/// Track 12A end to end: one-line float expressions that overflow at their first, middle or
/// last operation (`try`, `catch`, guard fail edges, a send after the overflow, loops) raise
/// exactly what OTP 29 raises, in the same handler, with the elision active in the fixture,
/// in `mandelbrot`'s `m/5` and in `nbody`'s `adv1`.
#[test]
fn t12a_float_chain_e2e_matches_otp() {
    let count_unchecked = |p: &SsaProgram, prefix: &str| -> usize {
        let low = lower_rt::lower_program(p, host_target()).unwrap();
        low.functions
            .iter()
            .filter(|lf| name(p, &p.functions[lf.ssa.id.0 as usize]).starts_with(prefix))
            .flat_map(|lf| lf.ssa.blocks.iter().flat_map(|b| &b.instrs))
            .filter(|i| matches!(i, SsaInstr::Prim { op: PrimOp::FloatArithUnchecked(_), .. }))
            .count()
    };
    let p = optimized(&world(float_fixture("float_chain.beam")));
    let n = count_unchecked(&p, "float_chain:");
    assert!(n >= 8, "float_chain: {n} unchecked");
    for (task, f, min) in [("mandelbrot", "mandelbrot:m/", 3), ("nbody", "nbody:adv1/", 6)] {
        let p = clbg_optimized(task);
        let n = count_unchecked(&p, f);
        assert!(n >= min, "{f}: {n} unchecked");
    }
    let out = run_fixture("float_chain", host_target(), libbeamrt(), &[]);
    assert_matches_otp("float_chain", &out);
}

/// Track 12A: binary matching with run-time segment sizes stays on an inline match-context
/// web (`bs_skip` advances the offset inline, `bs_get` of a binary calls `beamrt_bs_match`
/// with the bit count in a register; no generic `beamrt_prim`), in the fixture's k-mer
/// counter and in `knucleotide:gen_freq_table/4`; the fixture prints exactly what OTP 29
/// prints (sizes 0 / exact / one too many / negative / non-integers incl. a run-time `all`,
/// units 1, 8, 16, 64, unaligned starts, sub-binaries).
#[test]
fn t12a_bs_var_size_web_e2e_matches_otp() {
    let web_fns = |p: &SsaProgram, prefix: &str| -> usize {
        let mut n = 0;
        for f in p.functions.iter().filter(|f| name(p, f).starts_with(prefix)) {
            let webs = lower_rt::bs_webs(f);
            let mut var_skip = false;
            let mut var_get = false;
            for b in &f.blocks {
                for i in &b.instrs {
                    if let SsaInstr::Prim { op, args, .. } = i {
                        let on_web = !args.is_empty() && webs.of(args[0]) != lower_rt::BS_WEB_NONE;
                        let var = lower_rt::bs_var_size_ok(op, args) && lower_rt::bs_const_bits(&lower_rt::const_table(f), op, args) == u64::MAX;
                        match op {
                            PrimOp::BsSkip { .. } if on_web && var => var_skip = true,
                            PrimOp::BsGet { .. } if on_web && var => var_get = true,
                            _ => {}
                        }
                    }
                }
            }
            if var_skip && var_get {
                n += 1;
            }
        }
        n
    };
    let p = optimized(&world(float_fixture("bs_var.beam")));
    assert!(web_fns(&p, "bs_var:count/4") >= 1, "bs_var:count/4: no variable-size web");
    let k = clbg_optimized("knucleotide");
    assert!(web_fns(&k, "knucleotide:gen_freq_table/4") >= 1, "knucleotide: no variable-size web");
    let out = run_fixture("bs_var", host_target(), libbeamrt(), &[]);
    assert_matches_otp("bs_var", &out);
}

fn clang_text(triple: &str, asm: &str) -> Option<Vec<u8>> {
    let dir = TempDir::new(&format!("t9a-asm-{triple}"));
    let (src, obj) = (dir.join("a.s"), dir.join("a.o"));
    std::fs::write(&src, asm).unwrap();
    let ok = Command::new("clang")
        .arg(format!("--target={triple}"))
        .args(["-c", "-o"])
        .arg(&obj)
        .arg(&src)
        .status()
        .map(|s| s.success())
        .unwrap_or(false);
    if ok { beamc_driver::obj_elf::read_section(&std::fs::read(&obj).unwrap(), ".text") } else { None }
}

/// SSE2 encodings (`movq`, `addsd`..`divsd`, `sqrtsd`, `cvtsi2sd`, `xorps`) agree with LLVM.
#[test]
fn t9a_x86_sse_encodings_match_llvm() {
    use beamc_core::encode::x86_64::{cond_code, X86Emitter};
    use beamc_core::mach::{Cond, FloatBin};
    #[allow(clippy::type_complexity)]
    let cases: Vec<(&str, Box<dyn Fn(&mut X86Emitter)>)> = vec![
        ("movq xmm14, rax", Box::new(|e| e.movq_x_r(14, 0))),
        ("movq xmm15, r12", Box::new(|e| e.movq_x_r(15, 12))),
        ("movq xmm0, rdi", Box::new(|e| e.movq_x_r(0, 7))),
        ("movq r10, xmm14", Box::new(|e| e.movq_r_x(10, 14))),
        ("movq rbx, xmm14", Box::new(|e| e.movq_r_x(3, 14))),
        ("addsd xmm14, xmm15", Box::new(|e| e.float_sd(FloatBin::Add, 14, 15))),
        ("subsd xmm14, xmm15", Box::new(|e| e.float_sd(FloatBin::Sub, 14, 15))),
        ("mulsd xmm14, xmm15", Box::new(|e| e.float_sd(FloatBin::Mul, 14, 15))),
        ("divsd xmm14, xmm15", Box::new(|e| e.float_sd(FloatBin::Div, 14, 15))),
        ("addsd xmm1, xmm2", Box::new(|e| e.float_sd(FloatBin::Add, 1, 2))),
        ("sqrtsd xmm14, xmm14", Box::new(|e| e.sqrtsd(14, 14))),
        ("cvtsi2sd xmm14, r10", Box::new(|e| e.cvtsi2sd(14, 10))),
        ("cvtsi2sd xmm14, rax", Box::new(|e| e.cvtsi2sd(14, 0))),
        ("xorps xmm14, xmm14", Box::new(|e| e.xorps(14, 14))),
        ("cvttsd2si r10, xmm14", Box::new(|e| e.cvttsd2si(10, 14))),
        ("cvttsd2si rax, xmm14", Box::new(|e| e.cvttsd2si(0, 14))),
        ("cvttsd2si rbx, xmm15", Box::new(|e| e.cvttsd2si(3, 15))),
        // Track 11C: FP-register allocation (selection numbers `xmm n` as `32 + n`).
        ("movaps xmm0, xmm13", Box::new(|e| e.movaps(32, 45))),
        ("movaps xmm9, xmm2", Box::new(|e| e.movaps(41, 34))),
        ("movsd xmm3, qword ptr [rsp + 16]", Box::new(|e| e.movsd_load(35, 4, 16))),
        ("movsd xmm12, qword ptr [rbx + 6]", Box::new(|e| e.movsd_load(44, 3, 6))),
        ("movsd xmm8, qword ptr [r13 + 8]", Box::new(|e| e.movsd_load(40, 13, 8))),
        ("movsd xmm1, qword ptr [rsp + 4096]", Box::new(|e| e.movsd_load(33, 4, 4096))),
        ("movsd qword ptr [r13 + 8], xmm14", Box::new(|e| e.movsd_store(46, 13, 8))),
        ("movsd qword ptr [rsp], xmm5", Box::new(|e| e.movsd_store(37, 4, 0))),
        ("movsd qword ptr [r12 + 512], xmm10", Box::new(|e| e.movsd_store(42, 12, 512))),
        ("xorpd xmm7, xmm15", Box::new(|e| e.xorpd(39, 47))),
        ("pcmpeqd xmm15, xmm15", Box::new(|e| e.pcmpeqd(47, 47))),
        ("psllq xmm15, 63", Box::new(|e| e.psllq_ri(47, 63))),
        ("ucomisd xmm15, xmm15", Box::new(|e| e.ucomisd(47, 47))),
        ("ucomisd xmm1, xmm11", Box::new(|e| e.ucomisd(33, 43))),
        ("movq xmm11, rbp", Box::new(|e| e.mov_any(43, 5))),
        ("movq r9, xmm3", Box::new(|e| e.mov_any(9, 35))),
        ("movaps xmm4, xmm12", Box::new(|e| e.mov_any(36, 44))),
        ("addsd xmm4, xmm12", Box::new(|e| e.float_bin(FloatBin::Add, 36, 36, 44))),
        ("mulsd xmm4, xmm1", Box::new(|e| e.float_bin(FloatBin::Mul, 36, 33, 36))),
        ("movaps xmm5, xmm1\n    subsd xmm5, xmm2", Box::new(|e| e.float_bin(FloatBin::Sub, 37, 33, 34))),
        ("movaps xmm15, xmm1\n    divsd xmm15, xmm5\n    movaps xmm5, xmm15", Box::new(|e| e.float_bin(FloatBin::Div, 37, 33, 37))),
        ("cvtsi2sd xmm9, rax", Box::new(|e| e.cvtsi2sd(41, 0))),
        ("sqrtsd xmm13, xmm13", Box::new(|e| e.sqrtsd(45, 45))),
        ("cvttsd2si rax, xmm8", Box::new(|e| e.cvttsd2si(0, 40))),
        // `Cond::Unord` / `Ord` are `jp` / `jnp` (rel32 to the next instruction).
        ("{disp32} jp 1f\n1:", Box::new(|e| e.buf.extend([0x0F, 0x80 | cond_code(Cond::Unord), 0, 0, 0, 0]))),
        ("{disp32} jnp 1f\n1:", Box::new(|e| e.buf.extend([0x0F, 0x80 | cond_code(Cond::Ord), 0, 0, 0, 0]))),
    ];
    let mut mine = Vec::new();
    let mut asm = String::from(".intel_syntax noprefix\n");
    for (txt, f) in &cases {
        let mut e = X86Emitter::new();
        f(&mut e);
        mine.push(e.buf);
        asm.push_str(&format!("    {txt}\n"));
    }
    let Some(bytes) = clang_text("x86_64-linux-gnu", &asm) else {
        eprintln!("skipping: clang missing");
        return;
    };
    let mut off = 0;
    for (k, (txt, _)) in cases.iter().enumerate() {
        let n = mine[k].len();
        assert_eq!(&bytes[off..off + n], &mine[k][..], "`{txt}`");
        off += n;
    }
    assert_eq!(off, bytes.len());
}

/// AArch64 FP encodings agree with LLVM, and `MovRR` + a two-address ALU / shift op fuses
/// into one three-address instruction (bit-exact with LLVM), but never when it would read
/// the overwritten register, use SP/XZR or the encoder scratch `x16`.
#[test]
fn t9a_a64_fp_encodings_and_alu_fusion() {
    use beamc_core::encode::aarch64::*;
    use beamc_core::mach::{AluOp, FloatBin, ShiftOp};
    let fuse = |d: u8, a: u8, next: MachOp| -> Option<Vec<u32>> {
        let mut e = A64Emitter::new();
        if e.fuse_mov(d, a, &next) {
            Some(e.buf.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect())
        } else {
            None
        }
    };
    let one = |v: Option<Vec<u32>>| -> u32 {
        let v = v.expect("fused");
        assert_eq!(v.len(), 1);
        v[0]
    };
    let cases: Vec<(&str, u32)> = vec![
        ("fmov d30, x3", fmov_d_x(30, 3)),
        ("fmov d31, x17", fmov_d_x(31, 17)),
        ("fmov x0, d30", fmov_x_d(0, 30)),
        ("fmov x17, d30", fmov_x_d(17, 30)),
        ("fadd d30, d30, d31", fp_dp2(FloatBin::Add, 30, 30, 31)),
        ("fsub d30, d30, d31", fp_dp2(FloatBin::Sub, 30, 30, 31)),
        ("fmul d30, d30, d31", fp_dp2(FloatBin::Mul, 30, 30, 31)),
        ("fdiv d30, d30, d31", fp_dp2(FloatBin::Div, 30, 30, 31)),
        ("fsqrt d30, d30", fsqrt(30, 30)),
        ("scvtf d30, x17", scvtf(30, 17)),
        ("fcvtzs x17, d30", fcvtzs(17, 30)),
        ("fcvtzs x0, d30", fcvtzs(0, 30)),
        // Track 11C: FP-register allocation (selection numbers `d n` as `32 + n`).
        ("fmov d0, d29", fmov_d_d(32, 61)),
        ("fmov d17, d3", fmov_d_d(49, 35)),
        ("fneg d5, d16", fneg(37, 48)),
        ("fadd d1, d2, d29", fp_dp2(FloatBin::Add, 33, 34, 61)),
        ("fsub d31, d4, d4", fp_dp2(FloatBin::Sub, 63, 36, 36)),
        ("fcmp d31, d31", fcmp(63, 63)),
        ("fcmp d0, d21", fcmp(32, 53)),
        ("fsqrt d7, d16", fsqrt(39, 48)),
        ("scvtf d20, x9", scvtf(52, 9)),
        ("fcvtzs x15, d6", fcvtzs(15, 38)),
        ("fmov d22, x15", fmov_d_x(54, 15)),
        ("fmov x16, d22", fmov_x_d(16, 54)),
        ("ldr d3, [sp, #16]", ldr_d_uimm(35, 31, 16)),
        ("ldr d3, [x5, #32760]", ldr_d_uimm(35, 5, 32760)),
        ("str d29, [x26, #8]", str_d_uimm(61, 26, 8)),
        ("ldur d2, [x9, #6]", ldur_d(34, 9, 6)),
        ("ldur d2, [x9, #-256]", ldur_d(34, 9, -256)),
        ("stur d18, [x1, #-8]", stur_d(50, 1, -8)),
        ("ldr d4, [x3, x16]", ldr_d_reg(36, 3, 16)),
        ("str d4, [sp, x16]", str_d_reg(36, 31, 16)),
        ("b.vs #0", 0x5400_0000 | cond_code(beamc_core::mach::Cond::Unord)),
        ("b.vc #0", 0x5400_0000 | cond_code(beamc_core::mach::Cond::Ord)),
        ("adds x1, x2, x3", one(fuse(1, 2, MachOp::AluRR { op: AluOp::Add, dst: 1, src: 3 }))),
        ("subs x1, x2, x3", one(fuse(1, 2, MachOp::AluRR { op: AluOp::Sub, dst: 1, src: 3 }))),
        ("and x1, x2, x3", one(fuse(1, 2, MachOp::AluRR { op: AluOp::And, dst: 1, src: 3 }))),
        ("orr x17, x2, x3", one(fuse(17, 2, MachOp::AluRR { op: AluOp::Or, dst: 17, src: 3 }))),
        ("eor x1, x2, x3", one(fuse(1, 2, MachOp::AluRR { op: AluOp::Xor, dst: 1, src: 3 }))),
        ("mul x1, x2, x3", one(fuse(1, 2, MachOp::AluRR { op: AluOp::Mul, dst: 1, src: 3 }))),
        ("adds x17, x5, #31", one(fuse(17, 5, MachOp::AluRI { op: AluOp::Add, dst: 17, imm: 31 }))),
        ("subs x17, x5, #9", one(fuse(17, 5, MachOp::AluRI { op: AluOp::Sub, dst: 17, imm: 9 }))),
        ("adds x17, x5, #9", one(fuse(17, 5, MachOp::AluRI { op: AluOp::Sub, dst: 17, imm: -9 }))),
        ("and x17, x5, #0xf", one(fuse(17, 5, MachOp::AluRI { op: AluOp::And, dst: 17, imm: 15 }))),
        ("orr x17, x5, #0xf", one(fuse(17, 5, MachOp::AluRI { op: AluOp::Or, dst: 17, imm: 15 }))),
        ("lsl x17, x5, #1", one(fuse(17, 5, MachOp::Shift { op: ShiftOp::Shl, dst: 17, amt: 1 }))),
        ("lsr x17, x5, #53", one(fuse(17, 5, MachOp::Shift { op: ShiftOp::Shr, dst: 17, amt: 53 }))),
        ("asr x17, x5, #4", one(fuse(17, 5, MachOp::Shift { op: ShiftOp::Sar, dst: 17, amt: 4 }))),
    ];
    // Large immediates still fuse (through `x16`): `mov x16, #imm; adds x1, x2, x16`.
    let big = fuse(1, 2, MachOp::AluRI { op: AluOp::Add, dst: 1, imm: 0x12345 }).expect("fused");
    assert_eq!(big.len(), 3);
    assert_eq!(big[2], addsub_reg(false, true, 1, 2, IP0, 0, 0));
    // Not fused.
    assert!(fuse(1, 2, MachOp::AluRR { op: AluOp::Add, dst: 1, src: 1 }).is_none());
    assert!(fuse(1, 2, MachOp::AluRR { op: AluOp::Add, dst: 3, src: 4 }).is_none());
    assert!(fuse(1, 31, MachOp::AluRI { op: AluOp::Add, dst: 1, imm: 1 }).is_none());
    assert!(fuse(31, 2, MachOp::AluRI { op: AluOp::Add, dst: 31, imm: 1 }).is_none());
    assert!(fuse(1, IP0, MachOp::AluRI { op: AluOp::Add, dst: 1, imm: 0x12345 }).is_none());
    assert!(fuse(1, 2, MachOp::CmpRI { a: 1, imm: 1 }).is_none());
    assert!(fuse(1, 2, MachOp::MulOvf { dst: 1, src: 3 }).is_none());
    // `d = a op d` with `a == d` is the plain two-address op.
    assert_eq!(fuse(1, 1, MachOp::AluRR { op: AluOp::Add, dst: 1, src: 1 }), Some(vec![addsub_reg(false, true, 1, 1, 1, 0, 0)]));
    let asm: String = cases.iter().map(|(s, _)| format!("    {s}\n")).collect();
    let Some(bytes) = clang_text("aarch64-linux-gnu", &asm) else {
        eprintln!("skipping: clang missing");
        return;
    };
    assert_eq!(bytes.len(), cases.len() * 4);
    for (k, (txt, word)) in cases.iter().enumerate() {
        let got = u32::from_le_bytes(bytes[4 * k..4 * k + 4].try_into().unwrap());
        assert_eq!(*word, got, "`{txt}`: beamc {word:#010x} vs llvm-mc {got:#010x}");
    }
}

/// The fusion applies to real code: the AArch64 selection of the CLBG `nbody` closed world has
/// many `MovRR` + ALU / shift pairs, each encoded as one instruction instead of two.
#[test]
fn t9a_a64_fusion_applies_to_real_code() {
    let p = optimized(&world(clbg("nbody.beam")));
    let low = lower_rt::lower_program(&p, beamc_core::Target::LinuxAArch64).unwrap();
    let m = mach::select_and_validate(&low, beamc_core::Target::LinuxAArch64, &[]).unwrap();
    let mut pairs = 0;
    for f in &m.functions {
        for w in f.ops.windows(2) {
            if let MachOp::MovRR { dst, src } = w[0] {
                let mut e = beamc_core::encode::aarch64::A64Emitter::new();
                if e.fuse_mov(dst, src, &w[1]) {
                    pairs += 1;
                }
            }
        }
    }
    assert!(pairs > 100, "only {pairs} fusable pairs");
}

/// Regression (cowlib `cow_http` / `cow_cookie`, Elixir `URI.decode/1`): `lower_rt::bs_webs`
/// unioned a match-context web that an earlier edge had already marked escaping into a
/// clean root, clearing the mark; the web was then selected inline and its raw bit offset
/// reached `bs_start_match` as a Term. `v2(<<C, R/bits>>) when ... -> v2(R); v2(<<>>) -> ok`.
#[test]
fn t9a_bs_web_escape_mark_survives_union() {
    // The exact shape: block 3 passes its context param `v2` to a non-context param (the web
    // escapes) and is visited before block 6, whose edge then unions `v2` with a fresh
    // context `v7` under the root `v7`.
    let t = ValType::Term;
    let (mut fb, ps) = Fb::new(0, &[t], &[t]);
    let bin = ps[0];
    let (b1, y) = fb.block(&[t]);
    let (b2, _) = fb.block(&[]);
    let (b3, v2) = fb.block(&[t]);
    let (b4, _) = fb.block(&[]);
    let (b5, _) = fb.block(&[]);
    let (b6, _) = fb.block(&[]);
    fb.term(BlockId(0), SsaTerm::Jump { target: b6, args: vec![] });
    fb.term(b1, SsaTerm::Return(vec![y[0]]));
    let a = fb.val(t);
    fb.push(b2, SsaInstr::ConstAtom { dst: a, atom_id: 1 });
    fb.term(b2, SsaTerm::Jump { target: b1, args: vec![a] });
    fb.term(b3, SsaTerm::Jump { target: b1, args: vec![v2[0]] });
    fb.term(b4, SsaTerm::Jump { target: b2, args: vec![] });
    fb.term(b5, SsaTerm::Jump { target: b4, args: vec![] });
    let v7 = fb.prim(b6, PrimOp::BsStartMatch, &[bin], t);
    fb.term(b6, SsaTerm::Jump { target: b3, args: vec![v7] });
    let f = fb.finish();
    let webs = lower_rt::bs_webs(&f);
    assert_eq!(webs.of(v7), lower_rt::BS_WEB_NONE, "escaping context web selected inline");
    assert_eq!(webs.of(v2[0]), lower_rt::BS_WEB_NONE);
    // End to end on the cowlib / `URI` shapes (byte-exact with OTP 29).
    let out = run_fixture("bs_web", host_target(), libbeamrt(), &[]);
    assert_matches_otp("bs_web", &out);
}

// ---------------------------------------------------------------------------------------------
// Inspection helper (not a test): `TASK=nbody FULL=1 FN=adv1 cargo test --release -p
// beamc-driver --test float_opt_tests -- --ignored --nocapture` (`FIXTURE=1 TASK=bs_var`: a
// `float_fixtures` module).

#[test]
#[ignore]
fn dump_task() {
    let task = std::env::var("TASK").unwrap_or("nbody".into());
    // `FIXTURE=1`: `float_fixtures/<TASK>.beam` instead of a CLBG program.
    let p = if std::env::var_os("FIXTURE").is_some() {
        optimized(&world(float_fixture(&format!("{task}.beam"))))
    } else {
        clbg_optimized(&task)
    };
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

/// Track 11C: the oracle's FP register class (`regcheck`) is exactly the backend's
/// allocatable FPR set, `F64` is the only FPR-class type, and no FP scratch / AAPCS64
/// callee-saved register (`d8..d15`) is allocatable.
#[test]
fn t11c_fpr_sets_agree() {
    use beamc_core::opt::regcheck;
    assert_eq!(&regcheck::X86_64_FPR[..], &mach::X86_FALLOC[..]);
    assert_eq!(&regcheck::AARCH64_FPR[..], &mach::A64_FALLOC[..]);
    assert!(regcheck::value_in_fpr(ValType::F64));
    for t in [ValType::Term, ValType::I64, ValType::Bool] {
        assert!(!regcheck::value_in_fpr(t));
    }
    let x = mach::reg_info(beamc_core::Target::LinuxX86_64);
    assert!(!x.falloc.contains(&x.fs0) && !x.falloc.contains(&x.fs1));
    assert_eq!((x.fs0, x.fs1), (32 + 14, 32 + 15));
    for t in [beamc_core::Target::LinuxAArch64, beamc_core::Target::MacOSAArch64] {
        let a = mach::reg_info(t);
        assert_eq!((a.fs0, a.fs1), (32 + 30, 32 + 31));
        assert!(a.falloc.iter().all(|&r| !(40..48).contains(&r) && r != a.fs0 && r != a.fs1));
    }
}

/// `BoxI64` fused only into `FloatFromTerm` never allocates on any path, so its 2-word
/// `HeapCheck` budget may be dropped. `BoxI64` fused into `InlineBif::Element` still takes
/// `sel_bif_dynamic -> store_xargs -> emit_box_raw_into_s0` on the cold slow path, which
/// allocates a 2-word bignum when the raw `i64` is outside fixnum range; its `HeapCheck`
/// must be preserved.
#[test]
fn mach_element_fused_box_preserves_heap_check_for_cold_bignum() {
    use beamc_core::ssa::InlineBif;
    let t = ValType::Term;
    let i = ValType::I64;
    let f = ValType::F64;

    // Case 1: BoxI64 fused into Element -> HeapCheck must remain (1 GcAlloc).
    let (mut fb1, ps1) = Fb::new(0, &[i, t], &[t]);
    let b0 = BlockId(0);
    let boxed1 = fb1.val(t);
    fb1.push(b0, SsaInstr::BoxI64 { dst: boxed1, src: ps1[0] });
    let elem = fb1.val(t);
    fb1.push(
        b0,
        SsaInstr::Prim {
            dsts: vec![elem],
            op: PrimOp::Bif {
                mod_atom: 0,
                fun_atom: 1,
                bif: InlineBif::Element,
            },
            args: vec![boxed1, ps1[1]],
            fail: None,
        },
    );
    fb1.term(b0, SsaTerm::Return(vec![elem]));
    let p1 = program(vec![fb1.finish()], &[0], vec![]);

    // Case 2: BoxI64 fused only into FloatFromTerm -> HeapCheck drops (0 GcAlloc).
    let (mut fb2, ps2) = Fb::new(0, &[i], &[f]);
    let boxed2 = fb2.val(t);
    fb2.push(b0, SsaInstr::BoxI64 { dst: boxed2, src: ps2[0] });
    let flt = fb2.prim(b0, PrimOp::FloatFromTerm, &[boxed2], f);
    fb2.term(b0, SsaTerm::Return(vec![flt]));
    let p2 = program(vec![fb2.finish()], &[0], vec![]);

    for target in [
        beamc_core::Target::LinuxX86_64,
        beamc_core::Target::LinuxAArch64,
        beamc_core::Target::MacOSAArch64,
    ] {
        let low1 = lower_rt::lower_program(&p1, target).unwrap();
        let m1 = mach::select_and_validate(&low1, target, &[]).unwrap();
        let gc1 = m1.functions[0]
            .ops
            .iter()
            .filter(|o| matches!(o, MachOp::CallRt { sym: RtSym::GcAlloc, .. }))
            .count();
        assert_eq!(gc1, 1, "{target:?}: Element-fused BoxI64 dropped HeapCheck");
        beamc_core::encode::encode_program(&m1, target).unwrap();

        let low2 = lower_rt::lower_program(&p2, target).unwrap();
        let m2 = mach::select_and_validate(&low2, target, &[]).unwrap();
        let gc2 = m2.functions[0]
            .ops
            .iter()
            .filter(|o| matches!(o, MachOp::CallRt { sym: RtSym::GcAlloc, .. }))
            .count();
        assert_eq!(gc2, 0, "{target:?}: FloatFromTerm-only BoxI64 kept redundant HeapCheck");
        beamc_core::encode::encode_program(&m2, target).unwrap();
    }
}
