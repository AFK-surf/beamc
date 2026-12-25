import BeamcProofs.CertCheck.EvalSparse
import BeamcProofs.Sim.BeamToSsa.LiftBifSearch
import BeamcProofs.Top.F0.CutCerts

/-!
# The CUT checker accepts the F0 sample (x86-64)

`accepted_f0`: `check_program_cut`, the whole check of a CUT build (its header, the structural and the frame checks
and every function's path checks), accepts the really compiled program `stF0` with the producer's certificates. Its
parts are evaluated with `cbv`, one theorem per part and host word width: the signatures, the header, each function's
check and the calls. The tables the checker allocates stay sparse (`EvalSparse`).
-/

namespace BeamcProofs.Top.F0.CutAccepted

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.CertCheck
open scoped BeamcProofs.CertCheck.Eval BeamcProofs.CertCheck.EvalSparse
open BeamcProofs.Top.F0.CutCerts (certsF0)
open BeamcProofs.Top.F0.RunData (stF0 vec)
open BeamcProofs.Sim.BeamToSsa.LiftBifSearch (len_ok resolves_of_search)

set_option maxRecDepth 1048576
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 200000000

/-- The checker's signatures of the sample: the entry parameters and the result count of each function. -/
def sigsF0 : alloc.vec.Vec (U32 × U32) := vec [(0#u32, 1#u32), (0#u32, 1#u32), (1#u32, 1#u32)]

/-! ## The parts -/

theorem sigs_f0 : certcheck_mach.path_check.check_program_cut_loop0 stF0.low.functions stF0.mach.functions
    (alloc.vec.Vec.len stF0.mach.functions) (alloc.vec.Vec.new (U32 × U32)) 0#usize
    (alloc.vec.Vec.len stF0.mach.functions) = ok (sigsF0, 3#usize) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals (conv_lhs => cbv)
  all_goals rfl

theorem header_f0 : certcheck_mach.path_check.cut_header stF0.low stF0.mach = ok (0#usize, 0#u8) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals (conv_lhs => cbv)
  all_goals rfl

theorem calls_f0 : certcheck_mach.path_check.cut_calls stF0.low .LinuxX86_64 stF0.mach = ok (3#usize, 0#u8) := by
  rcases System.Platform.numBits_eq with h | h
  all_goals (conv_lhs => cbv)
  all_goals rfl

/-! ### The builtin the sample tail-calls -/

/-- The names `erlang:get_module_info/1,2`, on the bytes. -/
def isModuleInfo (m f : List U8) (a : U32) : Bool :=
  m.map (·.val) == [101, 114, 108, 97, 110, 103] &&
  f.map (·.val) == [103, 101, 116, 95, 109, 111, 100, 117, 108, 101, 95, 105, 110, 102, 111] &&
  (a.val == 1 || a.val == 2)

theorem bytes_ext {l l' : List U8} (h : l.map (·.val) = l'.map (·.val)) : l = l' :=
  List.map_injective_iff.mpr (fun _ _ e => UScalar.eq_of_val_eq e) h

/-- `resolves_to_bif` on those names, without evaluating the builtin table under `cbv`; the kernel searches it
once per arity. -/
theorem resolves_module_info (m f : Str) (a : U32) :
    BeamcCore.CertCheck.ssa.bifs.resolves_to_bif m f a =
      if isModuleInfo m.val f.val a = true then ok true
      else BeamcCore.Lift.ssa.bifs.resolves_to_bif m f a := by
  show BeamcCore.Lift.ssa.bifs.resolves_to_bif m f a = _
  split
  · rename_i h
    simp only [isModuleInfo, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hm, hf⟩, ha⟩ := h
    have em : m = Slice.from [101#u8, 114#u8, 108#u8, 97#u8, 110#u8, 103#u8] (len_ok _ (by decide)) :=
      Slice.ext _ _ (by rw [Slice.from_val]; exact bytes_ext (hm.trans (by decide)))
    have ef : f = Slice.from [103#u8, 101#u8, 116#u8, 95#u8, 109#u8, 111#u8, 100#u8, 117#u8, 108#u8, 101#u8, 95#u8,
        105#u8, 110#u8, 102#u8, 111#u8] (len_ok _ (by decide)) :=
      Slice.ext _ _ (by rw [Slice.from_val]; exact bytes_ext (hf.trans (by decide)))
    rw [em, ef]
    rcases ha with ha | ha
    · rw [show a = 1#u32 from UScalar.eq_of_val_eq (ha.trans (by decide))]
      exact resolves_of_search (by decide +kernel)
    · rw [show a = 2#u32 from UScalar.eq_of_val_eq (ha.trans (by decide))]
      exact resolves_of_search (by decide +kernel)
  · rfl

attribute [local cbv_opaque] BeamcCore.CertCheck.ssa.bifs.resolves_to_bif
attribute [local cbv_eval] resolves_module_info BeamcProofs.CertCheck.EvalSparse.from_sl

/-- The check of function `fi`. -/
def checkF0 (fi : Usize) : Result U8 :=
  certcheck_mach.path_check.check_function_cut stF0.low .LinuxX86_64 stF0.mach certsF0 (alloc.vec.Vec.deref sigsF0) fi

theorem fn0_32 (h : System.Platform.numBits = 32) : checkF0 0#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn0_64 (h : System.Platform.numBits = 64) : checkF0 0#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn1_32 (h : System.Platform.numBits = 32) : checkF0 1#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn1_64 (h : System.Platform.numBits = 64) : checkF0 1#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn2_32 (h : System.Platform.numBits = 32) : checkF0 2#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

theorem fn2_64 (h : System.Platform.numBits = 64) : checkF0 2#usize = ok 0#u8 := by
  conv_lhs => cbv
  rfl

/-! ## The loop over the functions -/

/-- The checker's loop from function `fi`. -/
def loopF0 (fi : Usize) : Result (Usize × U8) :=
  certcheck_mach.path_check.check_program_cut_loop1 stF0.low.atom_table stF0.low.functions stF0.low.exports
    stF0.low.literals stF0.low.on_load stF0.low.records .LinuxX86_64 stF0.mach.atom_table stF0.mach.functions
    stF0.mach.exports stF0.mach.literals stF0.mach.on_load stF0.mach.records certsF0
    (alloc.vec.Vec.len stF0.mach.functions) sigsF0 fi opt_verify.VALID

theorem len_f0 : (alloc.vec.Vec.len stF0.mach.functions).val = 3 := by
  rw [alloc.vec.Vec.len_val]
  decide

theorem valid_eq : opt_verify.VALID = 0#u8 := by simp [opt_verify.VALID]

theorem loop_step {fi fi' : Usize} (lt : fi.val < 3) (next : fi + 1#usize = ok fi') (h : checkF0 fi = ok 0#u8) :
    loopF0 fi = loopF0 fi' := by
  have hlt : fi < alloc.vec.Vec.len stF0.mach.functions := by
    show fi.val < _
    rw [len_f0]; exact lt
  unfold checkF0 at h
  unfold loopF0 certcheck_mach.path_check.check_program_cut_loop1
  conv_lhs => rw [loop.eq_1]
  simp only [certcheck_mach.path_check.check_program_cut_loop1.body, hlt, ↓reduceIte, h, valid_eq, next, bind_ok]

theorem loop_end : loopF0 3#usize = ok (3#usize, opt_verify.VALID) := by
  have hge : ¬ (3#usize : Usize) < alloc.vec.Vec.len stF0.mach.functions := by
    show ¬ (3#usize : Usize).val < _
    rw [len_f0]; decide
  unfold loopF0 certcheck_mach.path_check.check_program_cut_loop1
  rw [loop.eq_1]
  simp only [certcheck_mach.path_check.check_program_cut_loop1.body, hge, ↓reduceIte, bind_ok]

theorem next0 : (0#usize : Usize) + 1#usize = ok 1#usize := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem next1 : (1#usize : Usize) + 1#usize = ok 2#usize := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem next2 : (2#usize : Usize) + 1#usize = ok 3#usize := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> rfl

theorem loop_f0 : loopF0 0#usize = ok (3#usize, opt_verify.VALID) := by
  rw [loop_step (by decide) next0 (System.Platform.numBits_eq.elim fn0_32 fn0_64),
    loop_step (by decide) next1 (System.Platform.numBits_eq.elim fn1_32 fn1_64),
    loop_step (by decide) next2 (System.Platform.numBits_eq.elim fn2_32 fn2_64), loop_end]

/-! ## The whole check -/

/-- **The checker accepts the compiled sample.** -/
theorem accepted_f0 : certcheck_mach.path_check.check_program_cut stF0.low .LinuxX86_64 stF0.mach certsF0 =
    ok (3#usize, opt_verify.VALID) := by
  have same : alloc.vec.Vec.len stF0.low.functions = alloc.vec.Vec.len stF0.mach.functions := by
    apply UScalar.eq_of_val_eq
    rw [len_f0, alloc.vec.Vec.len_val]
    decide
  have three : ¬ (3#usize : Usize) < alloc.vec.Vec.len stF0.mach.functions := by
    show ¬ (3#usize : Usize).val < _
    rw [len_f0]; decide
  have loop := loop_f0
  unfold loopF0 at loop
  unfold certcheck_mach.path_check.check_program_cut
  have zero : ¬ ((0#u8 : U8) != 0#u8) = true := by simp
  rw [valid_eq] at loop ⊢
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, sigs_f0, bind_ok, header_f0, calls_f0]
  refine (ite_eq_right three).trans ?_
  refine (ite_eq_right zero).trans ?_
  rw [loop]
  refine (bind_ok _ _).trans ?_
  exact ite_eq_right zero

end BeamcProofs.Top.F0.CutAccepted
