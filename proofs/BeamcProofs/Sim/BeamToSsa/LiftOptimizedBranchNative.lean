import BeamcProofs.Sim.EndToEnd.FullTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchNative

open Aeneas Aeneas.Std Spec FullMachine

def argument (hit : Bool) : FullVal := .int (if hit then 0 else 1)
def answer (hit : Bool) : Int := if hit then 7 else 9

private def debit : List U8 := [73#u8, 131#u8, 238#u8, 1#u8]
private def yieldBranch : List U8 := [15#u8, 142#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def enter : List U8 := [233#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def compare : List U8 := [72#u8, 131#u8, 248#u8, 15#u8]
private def choose : List U8 := [15#u8, 132#u8, 11#u8, 0#u8, 0#u8, 0#u8]
private def constant (low : U8) : List U8 :=
  [72#u8, 184#u8, low, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def ret : List U8 := [195#u8]

def bytes : List U8 :=
  debit ++ yieldBranch ++ enter ++ compare ++ choose ++ constant 159#u8 ++ ret ++ constant 127#u8 ++ ret

def abi : EventABI X86St Unit where
  definingModule := fun _ => 31
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  exitAt := fun _ _ => False
  returnAt := fun cpu value => ∃ n : Int, value = .int n ∧ cpu.pc = 47 ∧ cpu.r 0 = (encodeSmall n).toBitVec
  otherEvent := fun _ _ _ _ _ => False

def costs (pc : Nat) : Option Nat := if pc = 0 then some 1 else none

private def initialCPU (hit : Bool) : X86St :=
  ⟨0, fun i => if i = 0 then (encodeSmall (if hit then 0 else 1)).toBitVec else if i = 14 then 10 else 0,
    ⟨none, none, false, none, none⟩, fun address => if address = 0 then 47 else 0⟩

private def checked (hit : Bool) : X86St := ((initialCPU hit).alu .Sub 14 1).adv 10
private def entered (hit : Bool) : X86St := (checked hit).adv 5
private def compared (hit : Bool) : X86St :=
  ({ entered hit with flags := x86SubFlags ((entered hit).r 0) 15 }).adv 4

private def chosen (hit : Bool) : X86St := { compared hit with pc := if hit then 36 else 25 }

private def written (hit : Bool) : X86St :=
  ((chosen hit).write 0 (encodeSmall (answer hit)).toBitVec).adv 10

def state (hit : Bool) : Nat → EventState X86St Unit
  | 0 => ⟨initialCPU hit, ()⟩
  | 1 => ⟨checked hit, ()⟩
  | 2 => ⟨entered hit, ()⟩
  | 3 => ⟨chosen hit, ()⟩
  | _ => ⟨written hit, ()⟩

private abbrev Edge (runtime : Runtime Unit) :=
  EventEdge (x86LTS bytes) abi runtime (x86RedsBackend bytes) costs

private theorem charge (runtime : Runtime Unit) (hit : Bool) :
    Edge runtime (state hit 0) [] (state hit 1) := by
  change Edge runtime (state hit 0) (yieldTrace false) (state hit 1)
  apply EventEdge.reduction (cost := 1) rfl
  change X86Reduction bytes (initialCPU hit) 1 false (checked hit)
  refine ⟨debit, yieldBranch, 0x83, [1], 0, 0, 0, 0, by decide, rfl,
    ⟨[], yieldBranch ++ enter ++ compare ++ choose ++ constant 159#u8 ++ ret ++ constant 127#u8 ++ ret, rfl, rfl⟩, ?_,
    ⟨debit, enter ++ compare ++ choose ++ constant 159#u8 ++ ret ++ constant 127#u8 ++ ret, rfl, rfl⟩, ?_, ?_, ?_⟩
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · cases hit <;> with_unfolding_all rfl
  · exact .jccNot (n := 6) (cc := 14#8) (by decide) (by cases hit <;> with_unfolding_all rfl)

private theorem jumpEntry (runtime : Runtime Unit) (hit : Bool) :
    Edge runtime (state hit 1) [] (state hit 2) := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, enter, ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩,
    ⟨debit ++ yieldBranch, compare ++ choose ++ constant 159#u8 ++ ret ++ constant 127#u8 ++ ret, rfl, rfl⟩, ?_, ?_⟩
  · with_unfolding_all rfl
  · exact .jmp (t := 15) (by rfl)

private theorem compareEdge (runtime : Runtime Unit) (hit : Bool) :
    Edge runtime (state hit 2) [] ⟨compared hit, ()⟩ := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, compare, ⟨0, true, [0x83], 7, some (.reg 0), [15]⟩,
    ⟨debit ++ yieldBranch ++ enter, choose ++ constant 159#u8 ++ ret ++ constant 127#u8 ++ ret, rfl, rfl⟩, ?_, ?_⟩
  · with_unfolding_all rfl
  · exact .cmpRI (by with_unfolding_all rfl)

private theorem conditionalEdge (runtime : Runtime Unit) (hit : Bool) :
    Edge runtime ⟨compared hit, ()⟩ [] (state hit 3) := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, choose, ⟨0, false, [0x0F, 0x84], 0, none, [11, 0, 0, 0]⟩,
    ⟨debit ++ yieldBranch ++ enter ++ compare, constant 159#u8 ++ ret ++ constant 127#u8 ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, ?_⟩
  cases hit
  · exact .jccNot (n := 6) (cc := 4#8) (by decide) (by with_unfolding_all rfl)
  · exact .jccTaken (n := 6) (cc := 4#8) (t := 36) (by decide) (by with_unfolding_all rfl) rfl

private theorem writeEdge (runtime : Runtime Unit) (hit : Bool) :
    Edge runtime (state hit 3) [] (state hit 4) := by
  cases hit <;> apply EventEdge.instruction rfl
  · refine ⟨rfl, constant 159#u8, ⟨0, true, [0xB8], 0, none, [159, 0, 0, 0, 0, 0, 0, 0]⟩,
      ⟨debit ++ yieldBranch ++ enter ++ compare ++ choose, ret ++ constant 127#u8 ++ ret, rfl, rfl⟩, ?_, ?_⟩
    · with_unfolding_all rfl
    · exact .movRI rfl (by with_unfolding_all rfl)
  · refine ⟨rfl, constant 127#u8, ⟨0, true, [0xB8], 0, none, [127, 0, 0, 0, 0, 0, 0, 0]⟩,
      ⟨debit ++ yieldBranch ++ enter ++ compare ++ choose ++ constant 159#u8 ++ ret, ret, rfl, rfl⟩, ?_, ?_⟩
    · with_unfolding_all rfl
    · exact .movRI rfl (by with_unfolding_all rfl)

set_option maxHeartbeats 1000000 in
private theorem returnEdge (runtime : Runtime Unit) (hit : Bool) :
    Edge runtime (state hit 4) [] ⟨(written hit).ret, ()⟩ := by
  cases hit <;> apply EventEdge.instruction rfl
  · exact ⟨rfl, ret, ⟨0, false, [0xC3], 0, none, []⟩,
      ⟨debit ++ yieldBranch ++ enter ++ compare ++ choose ++ constant 159#u8, constant 127#u8 ++ ret, rfl, rfl⟩,
      by with_unfolding_all rfl, .ret⟩
  · exact ⟨rfl, ret, ⟨0, false, [0xC3], 0, none, []⟩,
      ⟨debit ++ yieldBranch ++ enter ++ compare ++ choose ++ constant 159#u8 ++ ret ++ constant 127#u8, [], rfl, rfl⟩,
      by with_unfolding_all rfl, .ret⟩

private theorem terminal (hit : Bool) :
    EventFinal abi ⟨(written hit).ret, ()⟩ [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) :=
  .returned ⟨answer hit, rfl, by cases hit <;> with_unfolding_all rfl, by cases hit <;> with_unfolding_all rfl⟩

private theorem groupPath (runtime : Runtime Unit) (hit : Bool) (i : Nat) (inside : i < 4) :
    EventPath (Edge runtime) (state hit i) [] (state hit (i + 1)) := by
  interval_cases i
  · exact .step (charge runtime hit) (.refl _)
  · exact .step (jumpEntry runtime hit) (.refl _)
  · exact .step (compareEdge runtime hit) (.step (conditionalEdge runtime hit) (.refl _))
  · exact .step (writeEdge runtime hit) (.refl _)

private theorem state_injective (hit : Bool) {i j : Nat} (hi : i ≤ 4) (hj : j ≤ 4)
    (same : state hit i = state hit j) : i = j := by
  have pc := congrArg (fun n : EventState X86St Unit => n.cpu.pc) same
  cases hit <;> interval_cases i <;> interval_cases j <;> first | rfl | cases pc

private def selectionAtCuts (runtime : Runtime Unit) (program : FullSsa.Program)
    (layout : SsaToMach.FullTrace.Placement) (hit : Bool) (ssa : Nat → State Unit)
    (last : Nat) (cut : Nat → Nat)
    (within : ∀ i ≤ last, cut i ≤ 4)
    (ordered : ∀ i j, i ≤ last → j ≤ last → cut i = cut j → i = j)
    (paths : ∀ i < last, EventPath (Edge runtime) (state hit (cut i)) [] (state hit (cut (i + 1))))
    (lastCut : cut last = 4)
    (steps : ∀ i < last, FullSsa.step runtime program (ssa i) = .next [] (ssa (i + 1)))
    (finished : FullSsa.step runtime program (ssa last) =
      .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit)))) :
    EndToEnd.TraceSelection (x86LTS bytes) abi runtime (x86RedsBackend bytes)
      costs (SsaToMach.FullTrace.step runtime program layout) where
  represents := fun s n => ∃ i ≤ last, s = ssa i ∧ n = state hit (cut i)
  group := fun a events b =>
    ∃ i < last, a = state hit (cut i) ∧ events = [] ∧ b = state hit (cut (i + 1))
  stops := fun native events final =>
    native = state hit (cut last) ∧ events = [.evReturn (.int (answer hit))] ∧
      final = .returned (.int (answer hit))
  groupPath := by
    rintro _ _ _ ⟨i, inside, rfl, rfl, rfl⟩
    exact paths i inside
  stopPath := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    rw [lastCut]
    exact ⟨_, [], _, .step (returnEdge runtime hit) (.refl _), terminal hit, rfl⟩
  step := by
    rintro _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, same, rfl, rfl⟩
    have indexEq := ordered i j hi (by omega)
      (state_injective hit (within i hi) (within j (by omega)) same)
    subst j
    exact ⟨_, [], (SsaToMach.FullTrace.step_correct _ _ _ _).trans (steps i hj),
      ⟨i + 1, by omega, rfl, rfl⟩, rfl⟩
  finish := by
    rintro _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨same, rfl, rfl⟩
    obtain rfl := ordered i last hi (Nat.le_refl _)
      (state_injective hit (within i hi) (within last (Nat.le_refl _)) same)
    exact ⟨_, (SsaToMach.FullTrace.step_correct _ _ _ _).trans finished, rfl⟩

private theorem selectionAtCuts_returns (runtime : Runtime Unit) (program : FullSsa.Program)
    (layout : SsaToMach.FullTrace.Placement) (hit : Bool) (ssa : Nat → State Unit)
    (last : Nat) (cut : Nat → Nat) (within) (ordered) (paths) (lastCut)
    (steps : ∀ i < last, FullSsa.step runtime program (ssa i) = .next [] (ssa (i + 1)))
    (finished : FullSsa.step runtime program (ssa last) =
      .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit)))) :
    let selected := selectionAtCuts runtime program layout hit ssa last cut within ordered paths lastCut steps finished
    selected.represents (ssa 0) (state hit (cut 0)) ∧
      EndToEnd.SelectedTrace selected.group selected.stops (state hit (cut 0)) [.evReturn (.int (answer hit))] := by
  refine ⟨⟨0, Nat.zero_le _, rfl, rfl⟩, ?_⟩
  have remaining (count i : Nat) (sum : i + count = last) :
      EndToEnd.SelectedTrace
        (selectionAtCuts runtime program layout hit ssa last cut within ordered paths lastCut steps finished).group
        (selectionAtCuts runtime program layout hit ssa last cut within ordered paths lastCut steps finished).stops
        (state hit (cut i)) [.evReturn (.int (answer hit))] := by
    induction count generalizing i with
    | zero =>
      obtain rfl : i = last := by omega
      exact .final (final := .returned (.int (answer hit))) ⟨rfl, rfl, rfl⟩
    | succ count next =>
      exact .step (first := []) ⟨i, by omega, rfl, rfl, rfl⟩ (next (i + 1) (by omega))
  exact remaining last 0 (Nat.zero_add last)

/-- The original branch places the entry jump in its own native group. -/
def selection (runtime : Runtime Unit) (program : FullSsa.Program)
    (layout : SsaToMach.FullTrace.Placement) (hit : Bool) (ssa : Nat → State Unit)
    (steps : ∀ i < 4, FullSsa.step runtime program (ssa i) = .next [] (ssa (i + 1)))
    (finished : FullSsa.step runtime program (ssa 4) =
      .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit)))) :
    EndToEnd.TraceSelection (x86LTS bytes) abi runtime (x86RedsBackend bytes)
      costs (SsaToMach.FullTrace.step runtime program layout) :=
  selectionAtCuts runtime program layout hit ssa 4 id (fun _ h => h)
    (fun _ _ _ _ h => h) (groupPath runtime hit) rfl steps finished

theorem selection_returns (runtime : Runtime Unit) (program : FullSsa.Program)
    (layout : SsaToMach.FullTrace.Placement) (hit : Bool) (ssa : Nat → State Unit)
    (steps : ∀ i < 4, FullSsa.step runtime program (ssa i) = .next [] (ssa (i + 1)))
    (finished : FullSsa.step runtime program (ssa 4) =
      .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit)))) :
    let selected := selection runtime program layout hit ssa steps finished
    selected.represents (ssa 0) (state hit 0) ∧
      EndToEnd.SelectedTrace selected.group selected.stops (state hit 0) [.evReturn (.int (answer hit))] :=
  selectionAtCuts_returns runtime program layout hit ssa 4 id _ _ _ rfl steps finished

private def mergedCut : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ => 4

private theorem mergedPaths (runtime : Runtime Unit) (hit : Bool) (i : Nat) (inside : i < 3) :
    EventPath (Edge runtime) (state hit (mergedCut i)) [] (state hit (mergedCut (i + 1))) := by
  interval_cases i
  · exact groupPath runtime hit 0 (by decide)
  · exact .step (jumpEntry runtime hit)
      (.step (compareEdge runtime hit) (.step (conditionalEdge runtime hit) (.refl _)))
  · exact groupPath runtime hit 3 (by decide)

/-- After the entry edge is merged, the same decoded jump joins the
native group for the optimized SSA comparison. -/
def mergedSelection (runtime : Runtime Unit) (program : FullSsa.Program)
    (layout : SsaToMach.FullTrace.Placement) (hit : Bool) (ssa : Nat → State Unit)
    (steps : ∀ i < 3, FullSsa.step runtime program (ssa i) = .next [] (ssa (i + 1)))
    (finished : FullSsa.step runtime program (ssa 3) =
      .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit)))) :
    EndToEnd.TraceSelection (x86LTS bytes) abi runtime (x86RedsBackend bytes)
      costs (SsaToMach.FullTrace.step runtime program layout) :=
  selectionAtCuts runtime program layout hit ssa 3 mergedCut
    (by intro i hi; interval_cases i <;> decide)
    (by intro i j hi hj h; interval_cases i <;> interval_cases j <;> first | rfl | cases h)
    (mergedPaths runtime hit) rfl steps finished

theorem merged_selection_returns (runtime : Runtime Unit) (program : FullSsa.Program)
    (layout : SsaToMach.FullTrace.Placement) (hit : Bool) (ssa : Nat → State Unit)
    (steps : ∀ i < 3, FullSsa.step runtime program (ssa i) = .next [] (ssa (i + 1)))
    (finished : FullSsa.step runtime program (ssa 3) =
      .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit)))) :
    let selected := mergedSelection runtime program layout hit ssa steps finished
    selected.represents (ssa 0) (state hit 0) ∧
      EndToEnd.SelectedTrace selected.group selected.stops (state hit 0) [.evReturn (.int (answer hit))] :=
  selectionAtCuts_returns runtime program layout hit ssa 3 mergedCut _ _ _ rfl steps finished

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchNative
