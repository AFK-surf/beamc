import BeamcProofs.Top.F0.CutAccepted
import BeamcProofs.Top.R10.DynTailSample

/-!
# The CUT checker accepts the dynamic tail call sample (x86-64)

`accepted_dyn`: `check_program_cut` accepts the compiled `dyn_tail.erl` (`DynTailSample.lowD`, `DynTailData.machD`) with
the producer's certificates. As for the other samples (`F0.CutAccepted`, `R10.Accepted`), its parts are evaluated with
`cbv`, one theorem per part and host word width.
-/

namespace BeamcProofs.Top.R10.DynTailAccepted

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.CertCheck
open scoped BeamcProofs.CertCheck.Eval BeamcProofs.CertCheck.EvalSparse
open BeamcProofs.Top.F0.CutAccepted (resolves_module_info)
open BeamcProofs.Top.F0.RunData (vec)
open BeamcProofs.Top.R10.DynTailData (machD machD0)
open BeamcProofs.Top.R10.DynTailSample

set_option maxRecDepth 1048576
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 200000000

/-- The checker's signatures of the sample: the entry parameters and the result count of each function. -/
def sigsD : alloc.vec.Vec (U32 × U32) :=
  vec [(2#u32, 1#u32), (3#u32, 1#u32), (6#u32, 1#u32), (0#u32, 1#u32), (1#u32, 1#u32)]

theorem sigs_dyn : certcheck_mach.path_check.check_program_cut_loop0 lowD.functions machD.functions
    (alloc.vec.Vec.len machD.functions) (alloc.vec.Vec.new (U32 × U32)) 0#usize
    (alloc.vec.Vec.len machD.functions) = ok (sigsD, 5#usize) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals (conv_lhs => cbv)
  all_goals rfl

/-! ## Integers

The value of a scalar made by a cast (from a length, say) evaluates to `Int.ofNat n`, which `cbv`'s
integer arithmetic does not take for a literal: its test against `-2^59` would go by the instance and not end. -/

section
open Lean Meta Lean.Meta.Tactic.Cbv

scoped cbv_simproc cbv_eval literalOfNat (Int.ofNat _) := fun e => do
  let_expr Int.ofNat n := e | return .rfl
  let some n := Sym.getNatValue? n | return .rfl
  let r ← Sym.share (toExpr (n : Int))
  return .step r (← Sym.mkEqRefl r)

scoped cbv_simproc cbv_eval literalNegSucc (Int.negSucc _) := fun e => do
  let_expr Int.negSucc n := e | return .rfl
  let some n := Sym.getNatValue? n | return .rfl
  let r ← Sym.share (toExpr (Int.negSucc n))
  return .step r (← Sym.mkEqRefl r)

end

/-! ## Scalars with a short proof of their bound

A scalar's value holds a proof that it is in range, which under `cbv` carries the evaluation the scalar came from. On a
32-bit host a cast between `u32` and `usize` keeps that proof, so an index into a table holds the table it was made
from, and evaluation slows as it goes. `shortBound` gives each scalar below `2^32` a proof made of its value alone. -/

/-- A power of two that a scalar type of any host holds. -/
def low : UScalarTy → Nat
  | .U8 => 256
  | .U16 => 65536
  | _ => 4294967296

theorem low_lt (ty : UScalarTy) (n : Nat) (h : Nat.blt n (low ty) = true) : n < 2 ^ ty.numBits := by
  have h1 : n < low ty := by simpa using h
  refine Nat.lt_of_lt_of_le h1 ?_
  cases ty <;> simp only [low, UScalarTy.numBits] <;> try decide
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

open Lean Meta Lean.Meta.Tactic.Cbv in
scoped cbv_simproc cbv_eval shortBound (UScalar.mk _) := fun e => do
  let_expr UScalar.mk ty b := e | return .rfl
  let_expr BitVec.ofFin w f := b | return .rfl
  let_expr Fin.mk m n p := f | return .rfl
  if p.isAppOf ``low_lt then return .rfl
  let some k := Sym.getNatValue? n | return .rfl
  let bound := if ty.isConstOf ``UScalarTy.U8 then 256 else if ty.isConstOf ``UScalarTy.U16 then 65536 else 4294967296
  if k ≥ bound then return .rfl
  let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let r ← Sym.share (mkApp2 (mkConst ``UScalar.mk) ty
    (mkApp2 (mkConst ``BitVec.ofFin) w (mkApp3 (mkConst ``Fin.mk) m n (mkApp3 (mkConst ``low_lt) ty n h))))
  return .step r (← Sym.mkEqRefl r)

attribute [local cbv_opaque] BeamcCore.CertCheck.ssa.bifs.resolves_to_bif
attribute [local cbv_eval] resolves_module_info BeamcProofs.CertCheck.EvalSparse.from_sl

/-! ## The parts -/

theorem header_dyn : certcheck_mach.path_check.cut_header lowD machD = ok (0#usize, 0#u8) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals (conv_lhs => cbv)
  all_goals rfl

theorem calls_dyn : certcheck_mach.path_check.cut_calls lowD .LinuxX86_64 machD = ok (5#usize, 0#u8) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals (conv_lhs => cbv)
  all_goals rfl

/-- The check of function `fi`. -/
def checkD (fi : Usize) : Result U8 :=
  certcheck_mach.path_check.check_function_cut lowD .LinuxX86_64 machD certsD (alloc.vec.Vec.deref sigsD) fi

theorem fn0_32 (h : System.Platform.numBits = 32) : checkD 0#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn0_64 (h : System.Platform.numBits = 64) : checkD 0#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn1_32 (h : System.Platform.numBits = 32) : checkD 1#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn1_64 (h : System.Platform.numBits = 64) : checkD 1#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn2_32 (h : System.Platform.numBits = 32) : checkD 2#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn2_64 (h : System.Platform.numBits = 64) : checkD 2#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn3_32 (h : System.Platform.numBits = 32) : checkD 3#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn3_64 (h : System.Platform.numBits = 64) : checkD 3#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn4_32 (h : System.Platform.numBits = 32) : checkD 4#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn4_64 (h : System.Platform.numBits = 64) : checkD 4#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

/-! ## The loop over the functions -/

/-- The checker's loop from function `fi`. -/
def loopD (fi : Usize) : Result (Usize × U8) :=
  certcheck_mach.path_check.check_program_cut_loop1 lowD.atom_table lowD.functions lowD.exports lowD.literals
    lowD.on_load lowD.records .LinuxX86_64 machD.atom_table machD.functions machD.exports machD.literals machD.on_load
    machD.records certsD (alloc.vec.Vec.len machD.functions) sigsD fi opt_verify.VALID

theorem len_dyn : (alloc.vec.Vec.len machD.functions).val = 5 := by
  rw [alloc.vec.Vec.len_val]
  decide

theorem valid_eq : opt_verify.VALID = 0#u8 := by simp [opt_verify.VALID]

theorem loop_step {fi fi' : Usize} (lt : fi.val < 5) (next : fi + 1#usize = ok fi') (h : checkD fi = ok 0#u8) :
    loopD fi = loopD fi' := by
  have hlt : fi < alloc.vec.Vec.len machD.functions := by
    show fi.val < _
    rw [len_dyn]; exact lt
  unfold checkD at h
  unfold loopD certcheck_mach.path_check.check_program_cut_loop1
  conv_lhs => rw [loop.eq_1]
  simp only [certcheck_mach.path_check.check_program_cut_loop1.body, hlt, ↓reduceIte, h, valid_eq, next, bind_ok]

theorem loop_end : loopD 5#usize = ok (5#usize, opt_verify.VALID) := by
  have hge : ¬ (5#usize : Usize) < alloc.vec.Vec.len machD.functions := by
    show ¬ (5#usize : Usize).val < _
    rw [len_dyn]; decide
  unfold loopD certcheck_mach.path_check.check_program_cut_loop1
  rw [loop.eq_1]
  simp only [certcheck_mach.path_check.check_program_cut_loop1.body, hge, ↓reduceIte, bind_ok]

theorem next0 : (0#usize : Usize) + 1#usize = ok 1#usize := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem next1 : (1#usize : Usize) + 1#usize = ok 2#usize := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem next2 : (2#usize : Usize) + 1#usize = ok 3#usize := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem next3 : (3#usize : Usize) + 1#usize = ok 4#usize := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem next4 : (4#usize : Usize) + 1#usize = ok 5#usize := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem loop_dyn : loopD 0#usize = ok (5#usize, opt_verify.VALID) := by
  rw [loop_step (by decide) next0 (System.Platform.numBits_eq.elim fn0_32 fn0_64),
    loop_step (by decide) next1 (System.Platform.numBits_eq.elim fn1_32 fn1_64),
    loop_step (by decide) next2 (System.Platform.numBits_eq.elim fn2_32 fn2_64),
    loop_step (by decide) next3 (System.Platform.numBits_eq.elim fn3_32 fn3_64),
    loop_step (by decide) next4 (System.Platform.numBits_eq.elim fn4_32 fn4_64),
    loop_end]

/-! ## A barrier among the producer's segments -/

/-- A step of the segment is a barrier. -/
def barrier (s : opt_verify.seg.Segment) : Bool :=
  s.steps.val.any fun a => match a.kind with
    | .Barrier _ _ _ _ => true
    | _ => false

/-- Whether the producer's segments of `none/2` have a barrier. -/
def barrierNone (sigs : Slice (U32 × U32)) : Result Bool := do
  let ar ← ssa_sym.sym.Arena.new
  let (r, _) ← mach_verify.segprod.produce ar machD0 .LinuxX86_64 (alloc.vec.Vec.len low0.ssa.blocks)
    (alloc.vec.Vec.deref cert0.cut.cuts) sigs (alloc.vec.Vec.deref lowD.atom_table)
  match r with
  | .Ok out => ok (out.segs.val.any barrier)
  | .Err _ => ok false

/-- **The producer's segments of `none/2` have a barrier**, whatever the signatures: `none/2` calls no compiled
function. It is its dynamic apply's (`DynTailStats.apply_call`). -/
theorem barrier_made (sigs : Slice (U32 × U32)) : barrierNone sigs = ok true := by
  rcases System.Platform.numBits_eq with h | h
  all_goals (conv_lhs => cbv)
  all_goals rfl

/-! ## The whole check -/

/-- **The checker accepts the compiled sample.** -/
theorem accepted_dyn : certcheck_mach.path_check.check_program_cut lowD .LinuxX86_64 machD certsD =
    ok (5#usize, opt_verify.VALID) := by
  have same : alloc.vec.Vec.len lowD.functions = alloc.vec.Vec.len machD.functions := by
    apply UScalar.eq_of_val_eq
    rw [len_dyn, alloc.vec.Vec.len_val]
    decide
  have five : ¬ (5#usize : Usize) < alloc.vec.Vec.len machD.functions := by
    show ¬ (5#usize : Usize).val < _
    rw [len_dyn]; decide
  have loop := loop_dyn
  unfold loopD at loop
  unfold certcheck_mach.path_check.check_program_cut
  have zero : ¬ ((0#u8 : U8) != 0#u8) = true := by simp
  rw [valid_eq] at loop ⊢
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, sigs_dyn, bind_ok, header_dyn, calls_dyn]
  refine (ite_eq_right five).trans ?_
  refine (ite_eq_right zero).trans ?_
  rw [loop]
  refine (bind_ok _ _).trans ?_
  exact ite_eq_right zero

end BeamcProofs.Top.R10.DynTailAccepted
