module
public import BeamcCore.CertCheck.Types
public import BeamcCore.Opt.Funs
public import BeamcCore.Mach.Funs
public import BeamcCore.Beam.Funs
public import BeamcCore.Lift.Funs
public import BeamcCore.LowerRt.Funs
@[expose] public section

open Aeneas Aeneas.Std Result

/-! The calls of the cut checkers (`certcheck::check_ssa` / `check_ssa_work`,
`certcheck_mach::path_check::check_mach`) that the `certcheck` slice does not translate: the Opt
slice's translations of `opt_verify::shape` and `ssa::verify` (`--opaque` in `extract_certcheck`),
and the std functions, modelled as the other slices model them. Hand-written, axiom-free. -/

namespace BeamcCore.CertCheck

/-- `core::cmp::PartialEq<bool>::ne` (as in the Opt slice). -/
def Bool.Insts.CoreCmpPartialEqBool.ne := BeamcCore.Opt.Bool.Insts.CoreCmpPartialEqBool.ne

/-- `(a, b) == (c, d)`: component-wise, left to right, short-circuiting like Rust's (as in the
Verify slice). -/
def Pair.Insts.CoreCmpPartialEqPair.eq {U : Type _} {T : Type _} (u : core.cmp.PartialEq U U)
    (t : core.cmp.PartialEq T T) (x y : U × T) : Result Bool := do
  let first ← u.eq x.1 y.1
  if first then t.eq x.2 y.2 else ok false

/-- `i64::wrapping_neg`: negation modulo 2^64 (`i64::MIN` maps to itself). -/
def core.num.I64.wrapping_neg (x : Std.I64) : Result Std.I64 :=
  ok ⟨-x.bv⟩

/-- `u64::wrapping_neg`: negation modulo 2^64, including zero (as in the Lift slice). -/
def core.num.U64.wrapping_neg (x : Std.U64) : Result Std.U64 :=
  ok ⟨-x.bv⟩

/-- `u64::saturating_mul`: the product, or `u64::MAX` when it does not fit. -/
def core.num.U64.saturating_mul (x y : Std.U64) : Result Std.U64 :=
  ok ⟨BitVec.ofNat 64 (min (x.val * y.val) (2 ^ 64 - 1))⟩

/-- `Option<T>: Clone` (the Opt slice's translation of the std body). -/
def core.option.Option.Insts.CoreCloneClone.clone {T : Type _}
    (cloneCloneInst : core.clone.Clone T) (self : Option T) : Result (Option T) :=
  BeamcCore.Opt.core.option.Option.Insts.CoreCloneClone.clone cloneCloneInst self

/-- `String::clone`: `check_program_cut`'s ABI copies the atom table (`cut_abi`,
`names.to_vec()`); the Aeneas library model, as in the Beam / Opt slices. -/
def alloc.string.String.Insts.CoreCloneClone.clone (s : String) : Result String :=
  _root_.alloc.string.String.Insts.CoreCloneClone.clone s

/-- `opt_verify::shape::same_instr_shape` (Opt slice). -/
def opt_verify.shape.same_instr_shape := BeamcCore.Opt.opt_verify.shape.same_instr_shape

/-- `opt_verify::shape::same_term_shape` (Opt slice). -/
def opt_verify.shape.same_term_shape := BeamcCore.Opt.opt_verify.shape.same_term_shape

/-- `ssa::verify::instr_defs` (Opt slice). -/
def ssa.verify.instr_defs := BeamcCore.Opt.ssa.verify.instr_defs

/-- `ssa::verify::instr_edge` (Opt slice). -/
def ssa.verify.instr_edge := BeamcCore.Opt.ssa.verify.instr_edge

/-- `ssa::verify::instr_uses` (Opt slice). -/
def ssa.verify.instr_uses := BeamcCore.Opt.ssa.verify.instr_uses

/-- `ssa::verify::term_succs` (Opt slice). -/
def ssa.verify.term_succs := BeamcCore.Opt.ssa.verify.term_succs

/-- `ssa::verify::term_uses` (Opt slice). -/
def ssa.verify.term_uses := BeamcCore.Opt.ssa.verify.term_uses

/-- `mach::reg_info` (Mach slice; the E2 producer `mach_verify::segprod`). -/
def mach.reg_info := BeamcCore.Mach.mach.reg_info

/-- `abi_names::direct_bif::lookup` (Mach slice; the E2 producer's direct-BIF names). -/
def abi_names.direct_bif.lookup := BeamcCore.Mach.abi_names.direct_bif.lookup

/-- `(V, U, T) == (V, U, T)`: field by field, short-circuiting (the Lift slice's model). -/
def TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq := @_root_.TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq

/-- `String == &str` (the Beam slice's model). -/
def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq :=
  _root_.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq

/-- `String: Deref<Target = str>` (the Beam slice's model). -/
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref :=
  _root_.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref

/-- `Option<T>: PartialEq` (the LowerRt slice's translation of the std body). -/
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _}
    (cmpPartialEqInst : core.cmp.PartialEq T T) (self other : Option T) : Result Bool :=
  BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq cmpPartialEqInst self other

/-- `str::as_bytes` (the Beam slice's model; `mach_verify::linear::table::f0_builtin`'s name
comparison, the folded packed resolver, #1737). -/
def core.str.Str.as_bytes := _root_.core.str.Str.as_bytes

/-- `ssa::bifs::resolves_to_bif` (Lift slice; `certcheck_mach::path_check::bif_first`). -/
def ssa.bifs.resolves_to_bif := BeamcCore.Lift.ssa.bifs.resolves_to_bif

end BeamcCore.CertCheck
