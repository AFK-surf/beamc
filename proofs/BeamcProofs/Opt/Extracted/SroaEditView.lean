import BeamcProofs.Opt.Extracted.SroaEditReads
/-
  How steps of the caller keep its register view.

  Writes that miss the call's results and the tuple keep the view
  (`CallEdit.EditRegs.write`, `foldWrites`, `writeMany`). The call
  dominates a position only if it dominates every position stepping into it
  but its own site (`pdom_of_edge`, `CallEdit.callDom_back`), so the view
  of a position carries to its successors. The layout counts the retained
  positions before a PC (`position_succ`, `position_le_iff`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)

theorem position_succ (keep : Nat → Bool) (k : Nat) :
    Compaction.position keep (k + 1) = Compaction.position keep k + (if keep k then 1 else 0) := by
  induction k generalizing keep with
  | zero => simp [Compaction.position]
  | succ k ih =>
    rw [Compaction.position, ih (fun i => keep (i + 1)), Compaction.position]
    simp only [Nat.add_assoc]

/-- From a retained PC, the layout keeps the order of every PC. -/
theorem position_le_iff (keep : Nat → Bool) {pc x : Nat} (kept : keep pc = true) :
    Compaction.position keep x ≤ Compaction.position keep pc ↔ x ≤ pc := by
  constructor
  · intro le
    by_contra greater
    have := Compaction.position_mono keep (show pc + 1 ≤ x by omega)
    rw [position_succ, kept] at this
    simp at this
    omega
  · exact fun le => Compaction.position_mono keep le

/-- A dominator of a position other than itself and the entry dominates
every position stepping into it. -/
theorem pdom_of_edge {g : ssa.SsaFunction} {a u w : Pos} (dom : PDom g a w) (edge : PosEdge g u w) (ne : a ≠ w)
    (notRoot : a ≠ (0, 0)) : PDom g a u := by
  rcases dom with root | blocked
  · exact absurd root notRoot
  · exact .inr fun avoids => blocked (avoids.tail ⟨edge, fun same => ne same.symm⟩)

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

/-- **The call dominates a position stepped into only if it dominates the
position stepping, but at its own site.** -/
theorem CallEdit.callDom_back {u w : Pos} (uValid : Valid edit.caller u) (wValid : Valid edit.caller w)
    (edge : PosEdge edit.caller u w) (notSite : w ≠ (edit.block.val, edit.index.val + 1))
    (dom : edit.CallDom p0 (posPc edit.caller (edit.base p0) w)) :
    edit.CallDom p0 (posPc edit.caller (edit.base p0) u) := by
  obtain ⟨w', w'Valid, atPc, dominates⟩ := dom
  obtain rfl := pos_pc_inj w'Valid wValid atPc
  exact ⟨u, uValid, rfl, pdom_of_edge dominates edge (fun same => notSite same.symm) (by simp)⟩

variable {edit p0} {entry : List ssa.ValId}

theorem CallEdit.EditRegs.mono {pc pc' : Nat} {tregs sregs : RegFile} (regs : edit.EditRegs p0 entry pc tregs sregs)
    (dom : edit.CallDom p0 pc' → edit.CallDom p0 pc) : edit.EditRegs p0 entry pc' tregs sregs :=
  ⟨regs.1, fun dominated => regs.2 (dom dominated)⟩

/-- **Writing the same value to a register that is no result and not the
tuple keeps the view.** -/
theorem CallEdit.EditRegs.write {pc : Nat} {tregs sregs : RegFile} (regs : edit.EditRegs p0 entry pc tregs sregs)
    {r : Nat} (notResult : r ∉ edit.resultRegs entry) (notTuple : r ≠ CoreToFullSsa.slot entry tuple)
    (v : FullVal) : edit.EditRegs p0 entry pc (tregs.write r v) (sregs.write r v) := by
  refine ⟨fun x v' found notR notD notT => ?_, fun dominated => ?_⟩
  · simp only [RegFile.write] at found ⊢
    split at found
    · rename_i same
      simp only [same, ↓reduceIte]
      exact found
    · rename_i other
      simp only [other, ↓reduceIte]
      exact regs.1 x v' found notR notD notT
  · obtain ⟨vs, tupleRead, length, elements⟩ := regs.2 dominated
    refine ⟨vs, ?_, length, fun k x v' at_ found => ?_⟩
    · simp only [RegFile.write]
      split
      · rename_i same
        exact absurd same notTuple
      · exact tupleRead
    · have member : x ∈ edit.resultRegs entry := List.mem_of_getElem? at_
      have different : r ≠ x := fun same => notResult (same ▸ member)
      simp only [RegFile.write, different, ↓reduceIte] at found
      exact elements k x v' at_ found

theorem CallEdit.EditRegs.foldWrites {pc : Nat} {tregs sregs : RegFile} (regs : edit.EditRegs p0 entry pc tregs sregs)
    (pairs : List (Nat × FullVal))
    (avoid : ∀ pair ∈ pairs, pair.1 ∉ edit.resultRegs entry ∧ pair.1 ≠ CoreToFullSsa.slot entry tuple) :
    edit.EditRegs p0 entry pc (pairs.foldl (fun regs (dst, value) => regs.write dst value) tregs)
      (pairs.foldl (fun regs (dst, value) => regs.write dst value) sregs) := by
  induction pairs generalizing tregs sregs with
  | nil => exact regs
  | cons pair rest ih =>
    obtain ⟨notR, notT⟩ := avoid pair List.mem_cons_self
    exact ih (regs.write notR notT pair.2) (fun p member => avoid p (List.mem_cons_of_mem _ member))

theorem CallEdit.EditRegs.writeMany {pc : Nat} {tregs sregs : RegFile} (regs : edit.EditRegs p0 entry pc tregs sregs)
    {dsts : List Nat} (avoid : ∀ r ∈ dsts, r ∉ edit.resultRegs entry ∧ r ≠ CoreToFullSsa.slot entry tuple)
    {values : List FullVal} {tr : RegFile} (written : tregs.writeMany dsts values = some tr) :
    ∃ sr, sregs.writeMany dsts values = some sr ∧ edit.EditRegs p0 entry pc tr sr := by
  induction dsts generalizing tregs sregs values with
  | nil =>
    cases values with
    | nil =>
      simp only [RegFile.writeMany, Option.some.injEq] at written
      exact ⟨sregs, rfl, written ▸ regs⟩
    | cons => simp [RegFile.writeMany] at written
  | cons d rest ih =>
    cases values with
    | nil => simp [RegFile.writeMany] at written
    | cons v vs =>
      simp only [RegFile.writeMany] at written ⊢
      obtain ⟨notR, notT⟩ := avoid d List.mem_cons_self
      exact ih (regs.write notR notT v) (fun r member => avoid r (List.mem_cons_of_mem _ member)) written

end BeamcProofs.Opt.Extracted.Sroa
