import BeamcProofs.Opt.Extracted.CoreToFullSsaExtRows
import BeamcProofs.Refine.FrameTargets

/-!
# `CERT-OPT`: the targets of the rows `programExt` lowers (LV, 12-12)

Every static target of a lowered row (`FrameTargets.localTargets`) is the next row or the first
row of a block of the same function (`InFunc`), and every local call target
(`FrameTargets.callTargets`) is the entry the link gives some function of the same module
(`CalleeEntry`). With `FrameTargets.frameStep_lands` this is what keeps an unchanged function's
steps inside it (`RelocParts.closed`).
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Refine.FrameTargets (localTargets callTargets termTargets termCalls modeNext)

/-- A PC the link gives as the entry of a function of module `modAtom`. -/
def CalleeEntry (link : Link) (modAtom pc : Nat) : Prop :=
  ∃ cid g, link.callee cid = some (g, pc) ∧ g.mod_atom.val = modAtom

/-- The first row of a block of `f`. -/
def BlockStart (f : ssa.SsaFunction) (base t : Nat) : Prop :=
  ∃ b blk, f.blocks.val[b]? = some blk ∧ t = blockPc f base b

/-- The calls `instr` lowers name link entries of the caller's module. -/
theorem instr_calls {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {ins : ssa.SsaInstr} {t : Term} (h : instr f base entry ins link = some (.control t)) :
    ∀ x ∈ termCalls t, CalleeEntry link f.mod_atom.val x := by
  intro x hx
  have noncall {t : Term} (h : ∃ c, t = .checkReductions c) (hx : x ∈ termCalls t) : False := by
    obtain ⟨c, rfl⟩ := h
    simp [termCalls] at hx
  cases ins
  case CallDirect dsts id args fail =>
    obtain ⟨-, t', ht, call⟩ := instr_callDirect h
    cases Block.control.inj ht
    rcases CoreToFullSsa.directCall_relocate_entry_info call call
        (Rel := fun c sp _ _ => CalleeEntry link c sp)
        (fun cid fS pcS found => ⟨fS, pcS, found, rfl, rfl, rfl, rfl, rfl,
          fun hm => ⟨cid, fS, found, hm⟩⟩)
        (fun _ _ _ => rfl) with ⟨sp, _, reps, shape, -, rel⟩ | ⟨mi, ni, shape, -⟩
    · cases reps with
      | none =>
        simp only at shape
        rw [shape] at hx
        simp only [termCalls, List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [hx]
        exact rel
      | some r =>
        simp only at shape
        rw [shape] at hx
        simp only [termCalls, List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [hx]
        exact rel
    · rw [shape] at hx
      simp [termCalls] at hx
  case CallBif d m n xs fl =>
    cases fl <;> simp only [instr, Option.some.injEq, Block.control.injEq, reduceCtorEq] at h
    subst h
    simp [termCalls] at hx
  case CallApply d m n xs fl =>
    cases fl <;> simp only [instr, Option.some.injEq, Block.control.injEq, reduceCtorEq] at h
    subst h
    simp [termCalls] at hx
  case CallFun d g xs fl =>
    cases fl <;> simp only [instr, Option.some.injEq, Block.control.injEq, reduceCtorEq] at h
    subst h
    simp [termCalls] at hx
  case Prim ds op xs fl =>
    cases op
    case Bif k m n =>
      exfalso
      cases fl with
      | none =>
        simp only [instr] at h
        split at h
        · simp only [Option.some.injEq, Block.control.injEq] at h
          subst h
          simp [termCalls] at hx
        · cases h
      | some e =>
        simp only [instr, Bind.bind, Option.bind] at h
        cases hp : prim (.Bif k m n) <;> simp only [hp] at h
        · cases h
        · cases hc : Internal.continuation f base (some e) <;> simp_all
    all_goals exact (noncall (instr_control_noncall h (by intro _ _ _ _ e; cases e)
      (by intro _ _ _ _ _ e; cases e) (by intro _ _ _ _ _ e; cases e)
      (by intro _ _ _ _ e; cases e) (by intro _ _ _ _ _ _ e; cases e)) hx).elim
  all_goals exact (noncall (instr_control_noncall h (by intro _ _ _ _ e; cases e)
    (by intro _ _ _ _ _ e; cases e) (by intro _ _ _ _ _ e; cases e)
    (by intro _ _ _ _ e; cases e) (by intro _ _ _ _ _ _ e; cases e)) hx).elim

end BeamcProofs.Opt.Extracted.CoreToFullSsa
