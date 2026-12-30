import BeamcProofs.Sim.ReprRules.TermCmp
import BeamcProofs.Sim.FullReprFacts
import BeamcProofs.Sim.MachEv

/-!
# The walk's term comparison: right for every pair of words (TERMCMP-ROW-CARRY)

The arena is shared by the paths of a cut, so it holds comparison nodes of calls this run did not make, and
about those the runtime's row says nothing. The walk's environment therefore takes `viewCmp names tc`: the
runtime's word `tc` where it orders the terms the two operand words represent in the environment's view, and
otherwise a word that does (`exists_cmpHolds`: a view gives each word one term). At a call the row says that
the runtime's word is right, so there `viewCmp` is the runtime's word (`viewCmp_row`), and every comparison
node of the arena has `beamrt_bif_cmp`'s contract (`viewCmp_holds`), whichever path made it.
-/

namespace BeamcProofs.RouteB.E2.TermCmp

open BeamcProofs.Sim BeamcProofs.Spec BeamcProofs.Sim.ReprRules

/-- The word `w` has `beamrt_bif_cmp(x)`'s contract for whatever terms `wa`, `wb` represent in `v`. -/
def CmpHolds (names : List String) (v : HeapView) (x wa wb w : BitVec 64) : Prop :=
  ∀ va vb, FullRepr v wa va → FullRepr v wb vb → BifCmpResult names (decide (x ≠ 0)) va vb w

/-- Some word has the contract on `va`, `vb`. -/
theorem exists_bifCmpResult (names : List String) (exact : Bool) (va vb : FullVal) :
    ∃ w, BifCmpResult names exact va vb w := by
  cases exact with
  | true =>
    refine ⟨if va.exactEq vb = true then 0#64 else 1#64, ⟨fun h => by simp at h, fun _ => ?_⟩⟩
    cases va.exactEq vb <;> decide
  | false =>
    cases ho : va.compareTerm names vb with
    | none => exact ⟨0#64, ⟨fun _ o h => by simp [ho] at h, fun h => by simp at h⟩⟩
    | some o =>
      refine ⟨match (generalizing := false) o with | .lt => BitVec.allOnes 64 | .eq => 0#64 | .gt => 1#64,
        ⟨fun _ o' h => ?_, fun h => by simp at h⟩⟩
      rw [ho] at h
      obtain rfl := Option.some.inj h
      cases o <;> decide

theorem exists_cmpHolds (names : List String) (v : HeapView) (x wa wb : BitVec 64) :
    ∃ w, CmpHolds names v x wa wb w := by
  by_cases h : ∃ va vb, FullRepr v wa va ∧ FullRepr v wb vb
  · obtain ⟨va, vb, ra, rb⟩ := h
    obtain ⟨w, hw⟩ := exists_bifCmpResult names (decide (x ≠ 0)) va vb
    refine ⟨w, fun va' vb' ra' rb' => ?_⟩
    obtain rfl := FullRepr.functional ra ra'
    obtain rfl := FullRepr.functional rb rb'
    exact hw
  · exact ⟨0#64, fun va vb ra rb => absurd ⟨va, vb, ra, rb⟩ h⟩

open Classical in
/-- **The walk's comparison** of the runtime's `tc`: `tc`'s word where it has the contract in the view. -/
noncomputable def viewCmp (names : List String)
    (tc : BitVec 64 → Memory → BitVec 64 → BitVec 64 → BitVec 64) :
    HeapView → BitVec 64 → Memory → BitVec 64 → BitVec 64 → BitVec 64 := fun v x M wa wb =>
  if CmpHolds names v x wa wb (tc x M wa wb) then tc x M wa wb else (exists_cmpHolds names v x wa wb).choose

theorem viewCmp_holds (names : List String)
    (tc : BitVec 64 → Memory → BitVec 64 → BitVec 64 → BitVec 64) (v : HeapView) (x : BitVec 64)
    (M : Memory) (wa wb : BitVec 64) : CmpHolds names v x wa wb (viewCmp names tc v x M wa wb) := by
  unfold viewCmp
  split
  · assumption
  · exact (exists_cmpHolds names v x wa wb).choose_spec

theorem viewCmp_eq {names : List String} {tc : BitVec 64 → Memory → BitVec 64 → BitVec 64 → BitVec 64}
    {v : HeapView} {x : BitVec 64} {M : Memory} {wa wb : BitVec 64}
    (h : CmpHolds names v x wa wb (tc x M wa wb)) : viewCmp names tc v x M wa wb = tc x M wa wb := by
  unfold viewCmp
  exact if_pos h

/-- `names` is a list of the linked atom table's names (`Prog.atomCount`, `Prog.atomName`). -/
def AtomNames (names : List String) (prog : MachEv.Prog) : Prop :=
  names.length ≤ prog.atomCount ∧ ∀ i n, names[i]? = some n → n = prog.atomName i

/-- **At a call the walk's comparison is the runtime's**, in every view the call's extends. -/
theorem viewCmp_row {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {runtime : Runtime W} {s s' : MachEv.State W} {tr : Trace} {w₁ : W}
    (h : MachEv.RowSem.holds arch abi prog runtime .termCmp s tr w₁ s')
    {names : List String} (hn : AtomNames names prog) {v : HeapView}
    (le : v.Le (MachEv.heapView arch prog s)) :
    viewCmp names runtime.termCmpWord v (arch.arg s.m 3) s.m.mem (arch.arg s.m 1) (arch.arg s.m 2) =
      s'.m.regs arch.retReg := by
  have e : s'.m.regs arch.retReg =
      runtime.termCmpWord (arch.arg s.m 3) s.m.mem (arch.arg s.m 1) (arch.arg s.m 2) := h.2.2.1
  rw [e]
  refine viewCmp_eq fun va vb ra rb => ?_
  obtain ⟨va', vb', ra', rb', r⟩ := bifCmpResult_of_termCmp h names hn.1 hn.2
  obtain rfl := FullRepr.functional (FullRepr.mono le ra) ra'
  obtain rfl := FullRepr.functional (FullRepr.mono le rb) rb'
  rw [← e]
  exact r

end BeamcProofs.RouteB.E2.TermCmp
