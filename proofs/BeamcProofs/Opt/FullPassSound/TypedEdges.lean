import BeamcProofs.Opt.FullPassSound.TypedRegs
/-!
# Register typing across a lowered edge

An edge of the full-form translation (`CoreToFullSsa.edge`) writes the target block's
parameters from the edge's arguments. When the arguments have the parameters' types
(`EdgeTyped`, the `wf` terminator rule), the step keeps `RegsTyped`. The statement is about the
edge itself, so it serves every terminator lowered to an edge: `Jump`, `Branch`, and the
`Switch` forms of `programExt` (a constant selector, a guard, or an extended `select` row).
-/

namespace BeamcProofs.SsaSym

open Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted
open CoreToFullSsa (operand slot)

variable {World : Type}

/-- What a sequence of register writes leaves in a slot: the old value, or one of the values
written to that slot. -/
theorem foldl_write_read (pairs : List (Nat × FullVal)) (regs : RegFile) (s : Nat) (x : FullVal)
    (read : (pairs.foldl (fun regs (dst, value) => regs.write dst value) regs) s = some x) :
    regs s = some x ∨ (s, x) ∈ pairs := by
  induction pairs generalizing regs with
  | nil => exact .inl read
  | cons head rest ih =>
    obtain ⟨dst, value⟩ := head
    rcases ih _ read with old | later
    · by_cases same : dst = s
      · subst same
        right
        simp only [RegFile.write, ite_true] at old
        cases Option.some.inj old
        exact List.mem_cons_self
      · left
        simpa [RegFile.write, same] using old
    · exact .inr (List.mem_cons_of_mem _ later)

/-- A jump keeps the registers. -/
theorem jump_regs {runtime : Runtime World} {s after : State World} {target : Nat} {trace : Trace}
    (run : jump runtime s target = .next trace after) : after.frame.regs = s.frame.regs := by
  unfold jump at run
  split at run <;> (obtain ⟨-, rfl⟩ := TracedStep.next.inj run; rfl)

/-- **A lowered edge keeps the typing** when its arguments have its parameters' types. -/
theorem RegsTyped.commit_edge {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {target : ssa.BlockId} {args : List ssa.ValId} {e : Edge}
    {runtime : Runtime World} {before after : State World} {trace : Trace}
    (lowered : CoreToFullSsa.edge f base entry target args = some e)
    (typed : EdgeTyped f target args)
    (known : RegsTyped f entry before.frame.regs)
    (run : execEdge runtime before e = .next trace after) :
    RegsTyped f entry after.frame.regs := by
  unfold CoreToFullSsa.edge at lowered
  obtain ⟨blk, atBlk, rest⟩ := Option.bind_eq_some_iff.mp lowered
  split at rest
  · rename_i width
    cases Option.some.inj rest
    obtain ⟨blk', atBlk', pairs⟩ := typed
    cases Option.some.inj (atBlk.symm.trans atBlk')
    unfold execEdge at run
    split at run
    · cases run
    · rename_i written reads
      have regs := jump_regs run
      intro id x read
      change after.frame.regs (slot entry id) = some x at read
      rw [regs] at read
      change (written.foldl (fun regs (dst, value) => regs.write dst value) before.frame.regs)
        (slot entry id) = some x at read
      rcases foldl_write_read written _ _ _ read with old | member
      · exact known id x old
      · -- the pair comes from an argument read
        obtain ⟨k, atK⟩ := List.mem_iff_getElem?.mp member
        have related := List.mapM_eq_some_iff_forall₂.mp reads
        have inside : k < written.length := (List.getElem?_eq_some_iff.mp atK).1
        have lengths := related.length_eq
        simp only [List.length_map] at lengths
        obtain ⟨input, atInput⟩ : ∃ input, ((blk.params.val.zip args).map
            (fun (dst, arg) => (slot entry dst, operand entry arg)))[k]? = some input :=
          ⟨_, List.getElem?_eq_getElem (by simp only [List.length_map]; omega)⟩
        have entryRead := forall₂_getElem? related atInput atK
        rw [List.getElem?_map] at atInput
        obtain ⟨⟨param, arg⟩, atZip, rfl⟩ := Option.map_eq_some_iff.mp atInput
        obtain ⟨value, readArg, same⟩ := Option.map_eq_some_iff.mp entryRead
        obtain ⟨slotEq, rfl⟩ := Prod.mk.inj same
        cases CoreToFullSsa.slot_injective entry slotEq
        rw [List.getElem?_zip_eq_some] at atZip
        obtain ⟨atParam, atArg⟩ := atZip
        obtain ⟨t, argTy, paramTy⟩ := forall₂_getElem? pairs atArg atParam
        obtain ⟨t', argTy', rep⟩ := known arg value readArg
        cases Option.some.inj (argTy.symm.trans argTy')
        exact ⟨t, paramTy, rep⟩
  · cases rest

end BeamcProofs.SsaSym
