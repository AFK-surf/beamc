/-
L1 (stage 101, Route B): the premises of the split's proof about `f`, from the checks `lower_rt`
runs before splitting (`verify_code`).

* `FUses`: `lower_rt`'s use lists are the verifier's (`verifierInstructionUses` /
  `verifierTerminatorUses`), whose values are below `val_types` (`verify_code_use_lists`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideStage
import BeamcProofs.Opt.Preserve.DceTermUses
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideUnaliased

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Facts

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok add1_ok loop_ind)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierInstructionUses verifierTerminatorUses
  verifierInstructionUses_eq)
open BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics (push_all_val)

theorem push_all_deref {init out : alloc.vec.Vec ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    (h : lower_rt.push_all init (alloc.vec.Vec.deref args) = ok out) : out.val = init.val ++ args.val := by
  rw [push_all_val h, deref_val]

/-- `lower_rt`'s instruction use list is the verifier's. -/
theorem lower_instr_uses_eq {instruction : ssa.SsaInstr} {values : alloc.vec.Vec ssa.ValId}
    (computed : lower_rt.instr_uses instruction (alloc.vec.Vec.new ssa.ValId) = ok values) :
    values.val = verifierInstructionUses instruction := by
  cases instruction <;> simp only [verifierInstructionUses, lower_rt.instr_uses] at computed ⊢
  case' RecvWait timeout _ => cases timeout
  all_goals try dsimp only at computed
  all_goals
    repeat' first
      | change Std.bind _ _ = _ at computed
        rw [bind_eq_ok] at computed
        obtain ⟨_, more, computed⟩ := computed
        first
        | replace more := BeamcProofs.Ssa.push_ok _ _ _ more
        | replace more := push_all_deref more
  all_goals
    first
    | replace computed := BeamcProofs.Ssa.push_ok _ _ _ computed
    | replace computed := push_all_deref computed
    | cases Result.ok_injective computed
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from,
      Slice.from_val, List.nil_append, List.cons_append, Option.toList]

theorem lower_term_uses_loop_eq (cases : alloc.vec.Vec ssa.SwitchCase)
    (out r : alloc.vec.Vec ssa.ValId)
    (h : lower_rt.term_uses_loop cases out 0#usize = ok r) :
    r.val = out.val ++ cases.val.flatMap (fun c => c.args.val) := by
  unfold lower_rt.term_uses_loop at h
  refine loop_ind _ (fun (z : alloc.vec.Vec ssa.ValId × Std.Usize) => cases.val.length - z.2.val)
    (fun z => z.2.val ≤ cases.val.length ∧
      z.1.val = out.val ++ (cases.val.take z.2.val).flatMap (fun c => c.args.val))
    (fun r => r.val = out.val ++ cases.val.flatMap (fun c => c.args.val)) ?_ _ _
    ⟨by simp, by simp⟩ h
  rintro ⟨o, k⟩ ⟨hk, ho⟩
  simp only at hk ho
  constructor
  · intro y hy
    simp only [lower_rt.term_uses_loop.body] at hy
    split at hy
    · simp [bind_eq_ok] at hy
    · rename_i hge; simp at hy; subst hy
      have : k.val = cases.val.length := by
        have : ¬ k.val < cases.val.length := by simpa using hge
        omega
      rw [ho, this, List.take_length]
  · intro x' hx'
    simp only [lower_rt.term_uses_loop.body] at hx'
    split at hx'
    · rename_i hlt
      rw [bind_eq_ok] at hx'; obtain ⟨sc, hsc, hx'⟩ := hx'
      obtain ⟨hil, rfl⟩ := vidx_ok _ _ _ hsc
      rw [bind_eq_ok] at hx'; obtain ⟨o1, ho1, hx'⟩ := hx'
      rw [bind_eq_ok] at hx'; obtain ⟨k1, hk1, hx'⟩ := hx'
      simp at hx'; subst hx'
      have hk1v := add1_ok _ _ hk1
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [push_all_deref ho1, ho, hk1v, List.take_add_one, List.getElem?_eq_getElem hil,
        Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    · simp at hx'

/-- `lower_rt`'s terminator use list is the verifier's. -/
theorem lower_term_uses_eq {t : ssa.SsaTerm} {values : alloc.vec.Vec ssa.ValId}
    (computed : lower_rt.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok values) :
    values.val = verifierTerminatorUses t := by
  cases t
  case Switch v kind cs d da =>
    simp only [verifierTerminatorUses, lower_rt.term_uses] at computed ⊢
    rw [bind_eq_ok] at computed; obtain ⟨o1, h1, computed⟩ := computed
    rw [bind_eq_ok] at computed; obtain ⟨o2, h2, computed⟩ := computed
    rw [push_all_deref computed, lower_term_uses_loop_eq _ _ _ h2, BeamcProofs.Ssa.push_ok _ _ _ h1]
    simp [alloc.vec.Vec.new, List.append_assoc]
  all_goals simp only [verifierTerminatorUses, lower_rt.term_uses] at computed ⊢
  all_goals
    repeat' first
      | change Std.bind _ _ = _ at computed
        rw [bind_eq_ok] at computed
        obtain ⟨_, more, computed⟩ := computed
        first
        | replace more := BeamcProofs.Ssa.push_ok _ _ _ more
        | replace more := push_all_deref more
  all_goals
    first
    | replace computed := BeamcProofs.Ssa.push_ok _ _ _ computed
    | replace computed := push_all_deref computed
    | cases Result.ok_injective computed
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from,
      Slice.from_val, List.nil_append, List.cons_append]

/-- **`FUses` from `verify_code`.** -/
theorem fuses_of_verify {f : ssa.SsaFunction} (hverify : ssa.verify.verify_code f = ok 0#u8) :
    Live.FUses f := by
  have lists := BeamcProofs.Opt.Extracted.VerifyBounds.verify_code_use_lists hverify
  intro b blk hb
  have hmem : blk ∈ f.blocks.val := List.mem_of_getElem? hb
  obtain ⟨hins, ⟨tu, htu, tbound⟩⟩ := lists blk hmem
  refine ⟨fun ins hi uses hu y hy => ?_, fun uses hu y hy => ?_⟩
  · obtain ⟨vu, hvu, vbound⟩ := hins ins hi
    have e1 := lower_instr_uses_eq hu
    have e2 := verifierInstructionUses_eq hvu
    exact vbound y (by rw [e2, ← e1]; exact hy)
  · have e1 := lower_term_uses_eq hu
    have e2 := BeamcProofs.Opt.Preserve.verify_term_uses_eq htu
    exact tbound y (by rw [e2, ← e1]; exact hy)

/-- **`FFacts` from `verify_code` and `prims_unaliased`.** -/
theorem ffacts_of_checks {f : ssa.SsaFunction} (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hun : lower_rt.prims_unaliased f = ok true) : Chains.FFacts f := by
  have bounds := BeamcProofs.Opt.Extracted.VerifyBounds.verify_code_instr_bounds hverify
  have scan := Unaliased.prims_unaliased_spec hun
  intro b blk hb i hi
  have hmem : blk ∈ f.blocks.val := List.mem_of_getElem? hb
  obtain ⟨bd, bo⟩ := bounds blk i hmem hi
  have below : ∀ v ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests i ++
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands i, v.val < f.val_types.val.length := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact bd v h
    · exact bo v h
  refine ⟨below, ?_⟩
  rintro ⟨dsts, op, args, fail, rfl⟩
  obtain ⟨nd, nt⟩ := Unaliased.prim_unaliased_spec (scan b blk hb _ hi)
  exact ⟨below, nd, nt⟩

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Facts
