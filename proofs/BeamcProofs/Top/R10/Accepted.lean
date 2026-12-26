import BeamcProofs.Top.F0.CutAccepted
import BeamcProofs.Top.R10.Sample

/-!
# The CUT checker accepts the second sample (x86-64)

`accepted_r10`: `check_program_cut` accepts the compiled `r10.erl` (`Sample.lowR`, `Sample.machR`) with the producer's
certificates. As for the F0 sample (`F0.CutAccepted`), its parts are evaluated with `cbv`, one theorem per part and
host word width.
-/

namespace BeamcProofs.Top.R10.Accepted

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.CertCheck
open scoped BeamcProofs.CertCheck.Eval BeamcProofs.CertCheck.EvalSparse
open BeamcProofs.Sim.BeamToSsa.LiftBifSearch (len_ok resolves_of_search)
open BeamcProofs.Top.F0.CutAccepted (bytes_ext isModuleInfo resolves_module_info)
open BeamcProofs.Top.F0.RunData (vec)
open BeamcProofs.Top.R10.Sample

set_option maxRecDepth 1048576
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 200000000

/-- The checker's signatures of the sample: the entry parameters and the result count of each function. -/
def sigsR : alloc.vec.Vec (U32 × U32) :=
  vec [(1#u32, 1#u32), (1#u32, 1#u32), (1#u32, 1#u32), (0#u32, 1#u32), (1#u32, 1#u32)]

theorem sigs_r10 : certcheck_mach.path_check.check_program_cut_loop0 lowR.functions machR.functions
    (alloc.vec.Vec.len machR.functions) (alloc.vec.Vec.new (U32 × U32)) 0#usize
    (alloc.vec.Vec.len machR.functions) = ok (sigsR, 5#usize) := by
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

/-! ## The builtins the sample calls -/

/-- The name `erlang:monotonic_time/1`, on the bytes. -/
def isMonotonicTime (m f : List U8) (a : U32) : Bool :=
  m.map (·.val) == [101, 114, 108, 97, 110, 103] &&
  f.map (·.val) == [109, 111, 110, 111, 116, 111, 110, 105, 99, 95, 116, 105, 109, 101] && a.val == 1

/-- `resolves_to_bif` on the sample's builtins, without evaluating the builtin table under `cbv`. -/
theorem resolves_r10 (m f : Str) (a : U32) :
    BeamcCore.CertCheck.ssa.bifs.resolves_to_bif m f a =
      if isMonotonicTime m.val f.val a = true then ok true
      else if isModuleInfo m.val f.val a = true then ok true
      else BeamcCore.Lift.ssa.bifs.resolves_to_bif m f a := by
  split
  · rename_i h
    simp only [isMonotonicTime, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hm, hf⟩, ha⟩ := h
    have em : m = Slice.from [101#u8, 114#u8, 108#u8, 97#u8, 110#u8, 103#u8] (len_ok _ (by decide)) :=
      Slice.ext _ _ (by rw [Slice.from_val]; exact bytes_ext (hm.trans (by decide)))
    have ef : f = Slice.from [109#u8, 111#u8, 110#u8, 111#u8, 116#u8, 111#u8, 110#u8, 105#u8, 99#u8, 95#u8, 116#u8,
        105#u8, 109#u8, 101#u8] (len_ok _ (by decide)) :=
      Slice.ext _ _ (by rw [Slice.from_val]; exact bytes_ext (hf.trans (by decide)))
    rw [em, ef, show a = 1#u32 from UScalar.eq_of_val_eq (ha.trans (by decide))]
    exact resolves_of_search (by decide +kernel)
  · exact resolves_module_info m f a

attribute [local cbv_opaque] BeamcCore.CertCheck.ssa.bifs.resolves_to_bif
attribute [local cbv_eval] resolves_r10 BeamcProofs.CertCheck.EvalSparse.from_sl

/-! ## The parts -/

theorem header_r10 : certcheck_mach.path_check.cut_header lowR machR = ok (0#usize, 0#u8) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals (conv_lhs => cbv)
  all_goals rfl

theorem calls_r10 : certcheck_mach.path_check.cut_calls lowR .LinuxX86_64 machR = ok (5#usize, 0#u8) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals (conv_lhs => cbv)
  all_goals rfl

/-- The check of function `fi`. -/
def checkR (fi : Usize) : Result U8 :=
  certcheck_mach.path_check.check_function_cut lowR .LinuxX86_64 machR certsR (alloc.vec.Vec.deref sigsR) fi

theorem fn0_32 (h : System.Platform.numBits = 32) : checkR 0#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn0_64 (h : System.Platform.numBits = 64) : checkR 0#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn1_32 (h : System.Platform.numBits = 32) : checkR 1#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn1_64 (h : System.Platform.numBits = 64) : checkR 1#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn2_32 (h : System.Platform.numBits = 32) : checkR 2#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn2_64 (h : System.Platform.numBits = 64) : checkR 2#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn3_32 (h : System.Platform.numBits = 32) : checkR 3#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn3_64 (h : System.Platform.numBits = 64) : checkR 3#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn4_32 (h : System.Platform.numBits = 32) : checkR 4#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn4_64 (h : System.Platform.numBits = 64) : checkR 4#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

/-! ## The loop over the functions -/

/-- The checker's loop from function `fi`. -/
def loopR (fi : Usize) : Result (Usize × U8) :=
  certcheck_mach.path_check.check_program_cut_loop1 lowR.atom_table lowR.functions lowR.exports lowR.literals
    lowR.on_load lowR.records .LinuxX86_64 machR.atom_table machR.functions machR.exports machR.literals machR.on_load
    machR.records certsR (alloc.vec.Vec.len machR.functions) sigsR fi opt_verify.VALID

theorem len_r10 : (alloc.vec.Vec.len machR.functions).val = 5 := by
  rw [alloc.vec.Vec.len_val]
  decide

theorem valid_eq : opt_verify.VALID = 0#u8 := by simp [opt_verify.VALID]

theorem loop_step {fi fi' : Usize} (lt : fi.val < 5) (next : fi + 1#usize = ok fi') (h : checkR fi = ok 0#u8) :
    loopR fi = loopR fi' := by
  have hlt : fi < alloc.vec.Vec.len machR.functions := by
    show fi.val < _
    rw [len_r10]; exact lt
  unfold checkR at h
  unfold loopR certcheck_mach.path_check.check_program_cut_loop1
  conv_lhs => rw [loop.eq_1]
  simp only [certcheck_mach.path_check.check_program_cut_loop1.body, hlt, ↓reduceIte, h, valid_eq, next, bind_ok]

theorem loop_end : loopR 5#usize = ok (5#usize, opt_verify.VALID) := by
  have hge : ¬ (5#usize : Usize) < alloc.vec.Vec.len machR.functions := by
    show ¬ (5#usize : Usize).val < _
    rw [len_r10]; decide
  unfold loopR certcheck_mach.path_check.check_program_cut_loop1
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

theorem loop_r10 : loopR 0#usize = ok (5#usize, opt_verify.VALID) := by
  rw [loop_step (by decide) next0 (System.Platform.numBits_eq.elim fn0_32 fn0_64),
    loop_step (by decide) next1 (System.Platform.numBits_eq.elim fn1_32 fn1_64),
    loop_step (by decide) next2 (System.Platform.numBits_eq.elim fn2_32 fn2_64),
    loop_step (by decide) next3 (System.Platform.numBits_eq.elim fn3_32 fn3_64),
    loop_step (by decide) next4 (System.Platform.numBits_eq.elim fn4_32 fn4_64),
    loop_end]

/-! ## A raise among the producer's segments -/

/-- An entry of the segment ends one of its steps in a raise. -/
def raiseEnds (s : opt_verify.seg.Segment) : Bool :=
  s.ends.val.any fun x =>
    (match x.2 with
      | .Raise _ _ => true
      | _ => false) &&
    (match s.steps.val[x.1.val]? with
      | some a => (match a.kind with
        | .End => true
        | _ => false)
      | none => false)

/-- Whether the producer's segments of `g` have a raise. -/
def raisesG (sigs : Slice (U32 × U32)) : Result Bool := do
  let ar ← ssa_sym.sym.Arena.new
  let (r, _) ← mach_verify.segprod.produce ar mach1 .LinuxX86_64 (alloc.vec.Vec.len low1.ssa.blocks)
    (alloc.vec.Vec.deref cert1.cut.cuts) sigs (alloc.vec.Vec.deref lowR.atom_table)
  match r with
  | .Ok out => ok (out.segs.val.any raiseEnds)
  | .Err _ => ok false

/-- **The producer's segments of `g` have a raise**, whatever the signatures: `g` calls no function. -/
theorem raise_made (sigs : Slice (U32 × U32)) : raisesG sigs = ok true := by
  rcases System.Platform.numBits_eq with h | h
  all_goals (conv_lhs => cbv)
  all_goals rfl

/-! ## The whole check -/

/-- **The checker accepts the compiled sample.** -/
theorem accepted_r10 : certcheck_mach.path_check.check_program_cut lowR .LinuxX86_64 machR certsR =
    ok (5#usize, opt_verify.VALID) := by
  have same : alloc.vec.Vec.len lowR.functions = alloc.vec.Vec.len machR.functions := by
    apply UScalar.eq_of_val_eq
    rw [len_r10, alloc.vec.Vec.len_val]
    decide
  have five : ¬ (5#usize : Usize) < alloc.vec.Vec.len machR.functions := by
    show ¬ (5#usize : Usize).val < _
    rw [len_r10]; decide
  have loop := loop_r10
  unfold loopR at loop
  unfold certcheck_mach.path_check.check_program_cut
  have zero : ¬ ((0#u8 : U8) != 0#u8) = true := by simp
  rw [valid_eq] at loop ⊢
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, sigs_r10, bind_ok, header_r10, calls_r10]
  refine (ite_eq_right five).trans ?_
  refine (ite_eq_right zero).trans ?_
  rw [loop]
  refine (bind_ok _ _).trans ?_
  exact ite_eq_right zero

end BeamcProofs.Top.R10.Accepted
