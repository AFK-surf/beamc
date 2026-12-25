import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailInputs
import BeamcProofs.Sim.BeamToSsa.LiftOptimized

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailNative

open Aeneas.Std Spec FullMachine

private def debit : List U8 := [73#u8, 131#u8, 238#u8, 1#u8]
private def yieldBranch : List U8 := [15#u8, 142#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def jump : List U8 := [233#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def ret : List U8 := [195#u8]
private def check : List U8 := debit ++ yieldBranch
private def callerEntry : List U8 := check ++ jump
private def tailTransfer : List U8 := check ++ jump

def bytes : List U8 := callerEntry ++ tailTransfer ++ check ++ ret

def costs (pc : Nat) : Option Nat := if pc = 0 ∨ pc = 15 ∨ pc = 30 then some 1 else none

def abi : EventABI X86St Unit where
  definingModule := fun _ => 31
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  exitAt := fun _ _ => False
  returnAt := fun cpu result => cpu.pc = 41 ∧ cpu.r 0 = (encodeSmall 27).toBitVec ∧ result = value
  otherEvent := fun _ _ _ _ _ => False
  failStopAt := fun _ => False

private def initialCPU : X86St :=
  ⟨0, fun i => if i = 0 then (encodeSmall 27).toBitVec else if i = 14 then 10 else 0,
    ⟨none, none, false, none, none⟩, fun a => if a = 0 then 41 else 0⟩

private def debitCPU (cpu : X86St) : X86St := (cpu.alu .Sub 14 1).adv 10
private def callerChecked : X86St := debitCPU initialCPU
private def callerEntered : X86St := callerChecked.adv 5
private def callerDebited : X86St := debitCPU callerEntered
private def calleeEntered : X86St := callerDebited.adv 5
private def calleeChecked : X86St := debitCPU calleeEntered

def state : Nat → EventState X86St Unit
  | 0 => ⟨initialCPU, ()⟩
  | 1 => ⟨callerChecked, ()⟩
  | 2 => ⟨callerEntered, ()⟩
  | 3 => ⟨calleeEntered, ()⟩
  | _ => ⟨calleeChecked, ()⟩

private abbrev Edge (runtime : Runtime Unit) := EventEdge (x86LTS bytes) abi runtime (x86RedsBackend bytes) costs

private theorem checked (runtime : Runtime Unit) (cpu : X86St)
    (price : costs cpu.pc = some 1)
    (first : X86BytesAt bytes cpu.pc debit)
    (second : X86BytesAt bytes (cpu.pc + debit.length) yieldBranch)
    (branch : x86CondHolds ((cpu.alu .Sub 14 1).adv debit.length).flags 14 = some false) :
    Edge runtime ⟨cpu, ()⟩ [] ⟨debitCPU cpu, ()⟩ := by
  change Edge runtime ⟨cpu, ()⟩ (yieldTrace false) ⟨debitCPU cpu, ()⟩
  apply EventEdge.reduction (cost := 1) price
  change X86Reduction bytes cpu 1 false (debitCPU cpu)
  refine Or.inl ⟨debit, yieldBranch, 0x83, [1], 0, 0, 0, 0, by decide, rfl, first, ?_,
    second, ?_, branch, ?_⟩
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · exact .jccNot (n := 6) (cc := 14#8) (by decide) branch

private theorem entryCheck (runtime : Runtime Unit) : Edge runtime (state 0) [] (state 1) :=
  checked runtime initialCPU rfl
    ⟨[], yieldBranch ++ jump ++ tailTransfer ++ check ++ ret, rfl, rfl⟩
    ⟨debit, jump ++ tailTransfer ++ check ++ ret, rfl, rfl⟩ (by with_unfolding_all rfl)

private theorem entryJump (runtime : Runtime Unit) : Edge runtime (state 1) [] (state 2) := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, jump, ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩,
    ⟨check, tailTransfer ++ check ++ ret, rfl, rfl⟩, by with_unfolding_all rfl, .jmp (t := 15) rfl⟩

private theorem callCheck (runtime : Runtime Unit) : Edge runtime (state 2) [] ⟨callerDebited, ()⟩ :=
  checked runtime callerEntered rfl
    ⟨callerEntry, yieldBranch ++ jump ++ check ++ ret, rfl, rfl⟩
    ⟨callerEntry ++ debit, jump ++ check ++ ret, rfl, rfl⟩ (by with_unfolding_all rfl)

private theorem callJump (runtime : Runtime Unit) : Edge runtime ⟨callerDebited, ()⟩ [] (state 3) := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, jump, ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩,
    ⟨callerEntry ++ check, check ++ ret, rfl, rfl⟩, by with_unfolding_all rfl, .jmp (t := 30) rfl⟩

private theorem calleeCheck (runtime : Runtime Unit) : Edge runtime (state 3) [] (state 4) :=
  checked runtime calleeEntered rfl
    ⟨callerEntry ++ tailTransfer, yieldBranch ++ ret, rfl, rfl⟩
    ⟨callerEntry ++ tailTransfer ++ debit, ret, rfl, rfl⟩ (by with_unfolding_all rfl)

private theorem returnEdge (runtime : Runtime Unit) : Edge runtime (state 4) [] ⟨calleeChecked.ret, ()⟩ := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, ret, ⟨0, false, [0xC3], 0, none, []⟩,
    ⟨callerEntry ++ tailTransfer ++ check, [], rfl, rfl⟩, by with_unfolding_all rfl, .ret⟩

private theorem terminal : EventFinal abi ⟨calleeChecked.ret, ()⟩ [.evReturn value] (.returned value) :=
  .returned ⟨by with_unfolding_all rfl, rfl, rfl⟩ id

private theorem groupPath (runtime : Runtime Unit) (i : Nat) (inside : i < 4) :
    EventPath (Edge runtime) (state i) [] (state (i + 1)) := by
  interval_cases i
  · exact .step (entryCheck runtime) (.refl _)
  · exact .step (entryJump runtime) (.refl _)
  · exact .step (callCheck runtime) (.step (callJump runtime) (.refl _))
  · exact .step (calleeCheck runtime) (.refl _)

private theorem state_injective {i j : Nat} (hi : i ≤ 4) (hj : j ≤ 4) (same : state i = state j) : i = j := by
  have pc := congrArg (fun s : EventState X86St Unit => s.cpu.pc) same
  interval_cases i <;> interval_cases j <;> first | rfl | cases pc

def layout : SsaToMach.FullTrace.Placement where
  place _ slot := .gpr slot
  slot _ location := match location with
    | .gpr slot => some slot
    | _ => none
  recover _ _ := rfl

/-- The direct tail call lowers to one checked debit and a decoded jump.
The native return still consumes the original caller's return address. -/
def selection (runtime : Runtime Unit) (program : FullSsa.Program) (ssa : Nat → State Unit)
    (steps : ∀ i < 4, FullSsa.step runtime program (ssa i) = .next [] (ssa (i + 1)))
    (finished : FullSsa.step runtime program (ssa 4) = .done [.evReturn value] (.returned value)) :
    EndToEnd.TraceSelection (x86LTS bytes) abi runtime (x86RedsBackend bytes) costs
      (SsaToMach.FullTrace.step runtime program layout) where
  represents := fun s n => ∃ i ≤ 4, s = ssa i ∧ n = state i
  group := fun a events b => ∃ i < 4, a = state i ∧ events = [] ∧ b = state (i + 1)
  stops := fun n events final => n = state 4 ∧ events = [.evReturn value] ∧ final = .returned value
  groupPath := by
    rintro _ _ _ ⟨i, inside, rfl, rfl, rfl⟩
    exact groupPath runtime i inside
  stopPath := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨_, [], _, .step (returnEdge runtime) (.refl _), terminal, rfl⟩
  step := by
    rintro _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, same, rfl, rfl⟩
    have equal := state_injective hi (by omega) same
    subst j
    exact ⟨_, [], (SsaToMach.FullTrace.step_correct _ _ _ _).trans (steps i hj),
      ⟨i + 1, by omega, rfl, rfl⟩, rfl⟩
  finish := by
    rintro _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨same, rfl, rfl⟩
    obtain rfl := state_injective hi (by decide) same
    exact ⟨_, (SsaToMach.FullTrace.step_correct _ _ _ _).trans finished, rfl⟩

theorem selection_returns (runtime : Runtime Unit) (program : FullSsa.Program) (ssa : Nat → State Unit)
    (steps : ∀ i < 4, FullSsa.step runtime program (ssa i) = .next [] (ssa (i + 1)))
    (finished : FullSsa.step runtime program (ssa 4) = .done [.evReturn value] (.returned value)) :
    let selected := selection runtime program ssa steps finished
    selected.represents (ssa 0) (state 0) ∧
      EndToEnd.SelectedTrace selected.group selected.stops (state 0) [.evReturn value] := by
  refine ⟨⟨0, by decide, rfl, rfl⟩, ?_⟩
  have remaining (count i : Nat) (sum : i + count = 4) :
      EndToEnd.SelectedTrace (selection runtime program ssa steps finished).group
        (selection runtime program ssa steps finished).stops (state i) [.evReturn value] := by
    induction count generalizing i with
    | zero =>
      obtain rfl : i = 4 := by omega
      exact .final (final := .returned value) ⟨rfl, rfl, rfl⟩
    | succ count next =>
      exact .step (first := []) ⟨i, by omega, rfl, rfl, rfl⟩ (next (i + 1) (by omega))
  exact remaining 4 0 rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailNative
