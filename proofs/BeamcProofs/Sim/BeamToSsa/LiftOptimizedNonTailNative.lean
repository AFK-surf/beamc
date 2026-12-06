import BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailNative

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailNative

open Aeneas.Std Spec FullMachine

def value : FullVal := .int 42

def argument : FullVal := .int 27

def result : FullVal := .int 69

private def debit : List U8 := [73#u8, 131#u8, 238#u8, 1#u8]
private def branch : List U8 := [15#u8, 142#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def check : List U8 := debit ++ branch
private def jump : List U8 := [233#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def reserve : List U8 := [72#u8, 131#u8, 236#u8, 8#u8]
private def save : List U8 := [72#u8, 137#u8, 4#u8, 36#u8]
private def setArg : List U8 := [72#u8, 184#u8, 191#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def call : List U8 := [232#u8, 16#u8, 0#u8, 0#u8, 0#u8]
private def restore : List U8 := [72#u8, 139#u8, 12#u8, 36#u8]
private def add : List U8 := [72#u8, 1#u8, 200#u8]
private def removeTag : List U8 := [72#u8, 131#u8, 232#u8, 15#u8]
private def release : List U8 := [72#u8, 131#u8, 196#u8, 8#u8]
private def ret : List U8 := [195#u8]

private def entry : List U8 := check ++ jump
private def prepare : List U8 := reserve ++ save ++ setArg
private def combine : List U8 := restore ++ add ++ removeTag
private def continuation : List U8 := combine ++ release ++ ret

def bytes : List U8 := entry ++ prepare ++ check ++ call ++ continuation ++ check ++ ret

def costs (pc : Nat) : Option Nat := if pc = 0 ∨ pc = 33 ∨ pc = 64 then some 1 else none

def abi : EventABI X86St Unit where
  definingModule := fun _ => 31
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  exitAt := fun _ _ => False
  returnAt := fun cpu result => cpu.pc = 80 ∧ cpu.r 0 = (encodeSmall 69).toBitVec ∧ result = .int 69
  otherEvent := fun _ _ _ _ _ => False

private def initialCPU : X86St :=
  ⟨0, fun i => if i = 0 then (encodeSmall 42).toBitVec else if i = 4 then 256 else if i = 14 then 10 else 0,
    ⟨none, none, false, none, none⟩, Memory.write64 (fun _ => 0) 256 80⟩

private def debitCPU (cpu : X86St) : X86St := (cpu.alu .Sub 14 1).adv 10
private def callerChecked : X86St := debitCPU initialCPU
private def callerEntered : X86St := callerChecked.adv 5
private def reserved : X86St := (callerEntered.alu .Sub 4 8).adv 4
private def saved : X86St :=
  ({ reserved with mem := reserved.mem.write64 (reserved.addr 4 0) (reserved.r 0) }).adv 4
private def argumentReady : X86St := (saved.write 0 (encodeSmall 27).toBitVec).adv 10
private def callChecked : X86St := debitCPU argumentReady
private def called : X86St := callChecked.call 5 64
private def calleeChecked : X86St := debitCPU called
private def resumed : X86St := calleeChecked.ret
private def restored : X86St := (resumed.write 1 (resumed.mem.read64 (resumed.addr 4 0))).adv 4
private def added : X86St := (restored.alu .Add 0 (restored.r 1)).adv 3
private def combined : X86St := (added.alu .Sub 0 15).adv 4
private def released : X86St := (combined.alu .Add 4 8).adv 4

def state : Nat → EventState X86St Unit
  | 0 => ⟨initialCPU, ()⟩
  | 1 => ⟨callerChecked, ()⟩
  | 2 => ⟨callerEntered, ()⟩
  | 3 => ⟨argumentReady, ()⟩
  | 4 => ⟨called, ()⟩
  | 5 => ⟨calleeChecked, ()⟩
  | 6 => ⟨resumed, ()⟩
  | _ => ⟨combined, ()⟩

private abbrev Edge (runtime : Runtime Unit) := EventEdge (x86LTS bytes) abi runtime (x86RedsBackend bytes) costs

private theorem checked (runtime : Runtime Unit) (cpu : X86St)
    (price : costs cpu.pc = some 1)
    (first : X86BytesAt bytes cpu.pc debit)
    (second : X86BytesAt bytes (cpu.pc + debit.length) branch)
    (fallsThrough : x86CondHolds ((cpu.alu .Sub 14 1).adv debit.length).flags 14 = some false) :
    Edge runtime ⟨cpu, ()⟩ [] ⟨debitCPU cpu, ()⟩ := by
  change Edge runtime ⟨cpu, ()⟩ (yieldTrace false) ⟨debitCPU cpu, ()⟩
  apply EventEdge.reduction (cost := 1) price
  change X86Reduction bytes cpu 1 false (debitCPU cpu)
  refine ⟨debit, branch, 0x83, [1], 0, 0, 0, 0, by decide, rfl, first, ?_,
    second, ?_, fallsThrough, ?_⟩
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · exact .jccNot (n := 6) (cc := 14#8) (by decide) fallsThrough

private theorem entryCheck (runtime : Runtime Unit) : Edge runtime (state 0) [] (state 1) :=
  checked runtime initialCPU rfl
    ⟨[], branch ++ jump ++ prepare ++ check ++ call ++ continuation ++ check ++ ret, rfl, rfl⟩
    ⟨debit, jump ++ prepare ++ check ++ call ++ continuation ++ check ++ ret, rfl, rfl⟩
    (by with_unfolding_all rfl)

private theorem entryJump (runtime : Runtime Unit) : Edge runtime (state 1) [] (state 2) := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, jump, ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩,
    ⟨check, prepare ++ check ++ call ++ continuation ++ check ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, .jmp (t := 15) rfl⟩

private theorem reserveEdge (runtime : Runtime Unit) : Edge runtime (state 2) [] ⟨reserved, ()⟩ := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, reserve, ⟨0, true, [0x83], 5, some (.reg 4), [8]⟩,
    ⟨entry, save ++ setArg ++ check ++ call ++ continuation ++ check ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, .aluRI (op := .Sub) (v := 8) (by intro eq; cases eq) rfl⟩

private theorem saveEdge (runtime : Runtime Unit) : Edge runtime ⟨reserved, ()⟩ [] ⟨saved, ()⟩ := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, save, ⟨0, true, [0x89], 0, some (.mem 4 0), []⟩,
    ⟨entry ++ reserve, setArg ++ check ++ call ++ continuation ++ check ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, .store64⟩

private theorem argumentEdge (runtime : Runtime Unit) : Edge runtime ⟨saved, ()⟩ [] (state 3) := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, setArg, ⟨0, true, [0xB8], 0, none, [191, 1, 0, 0, 0, 0, 0, 0]⟩,
    ⟨entry ++ reserve ++ save, check ++ call ++ continuation ++ check ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, .movRI rfl (by with_unfolding_all rfl)⟩

private theorem callCheck (runtime : Runtime Unit) : Edge runtime (state 3) [] ⟨callChecked, ()⟩ :=
  checked runtime argumentReady rfl
    ⟨entry ++ prepare, branch ++ call ++ continuation ++ check ++ ret, rfl, rfl⟩
    ⟨entry ++ prepare ++ debit, call ++ continuation ++ check ++ ret, rfl, rfl⟩
    (by with_unfolding_all rfl)

private theorem callEdge (runtime : Runtime Unit) : Edge runtime ⟨callChecked, ()⟩ [] (state 4) := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, call, ⟨0, false, [0xE8], 0, none, [16, 0, 0, 0]⟩,
    ⟨entry ++ prepare ++ check, continuation ++ check ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, .call (t := 64) rfl⟩

private theorem calleeCheck (runtime : Runtime Unit) : Edge runtime (state 4) [] (state 5) :=
  checked runtime called rfl
    ⟨entry ++ prepare ++ check ++ call ++ continuation, branch ++ ret, rfl, rfl⟩
    ⟨entry ++ prepare ++ check ++ call ++ continuation ++ debit, ret, rfl, rfl⟩
    (by with_unfolding_all rfl)

private theorem calleeReturn (runtime : Runtime Unit) : Edge runtime (state 5) [] (state 6) := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, ret, ⟨0, false, [0xC3], 0, none, []⟩,
    ⟨entry ++ prepare ++ check ++ call ++ continuation ++ check, [], rfl, rfl⟩,
    by with_unfolding_all rfl, .ret⟩

private theorem restoreEdge (runtime : Runtime Unit) : Edge runtime (state 6) [] ⟨restored, ()⟩ := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, restore, ⟨0, true, [0x8B], 1, some (.mem 4 0), []⟩,
    ⟨entry ++ prepare ++ check ++ call, add ++ removeTag ++ release ++ ret ++ check ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, .load64⟩

private theorem addEdge (runtime : Runtime Unit) : Edge runtime ⟨restored, ()⟩ [] ⟨added, ()⟩ := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, add, ⟨0, true, [1], 1, some (.reg 0), []⟩,
    ⟨entry ++ prepare ++ check ++ call ++ restore, removeTag ++ release ++ ret ++ check ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, .aluRR (op := .Add)⟩

private theorem removeTagEdge (runtime : Runtime Unit) : Edge runtime ⟨added, ()⟩ [] (state 7) := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, removeTag, ⟨0, true, [0x83], 5, some (.reg 0), [15]⟩,
    ⟨entry ++ prepare ++ check ++ call ++ restore ++ add, release ++ ret ++ check ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, .aluRI (op := .Sub) (v := 15) (by intro eq; cases eq) rfl⟩

private theorem releaseEdge (runtime : Runtime Unit) : Edge runtime (state 7) [] ⟨released, ()⟩ := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, release, ⟨0, true, [0x83], 0, some (.reg 4), [8]⟩,
    ⟨entry ++ prepare ++ check ++ call ++ combine, ret ++ check ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, .aluRI (op := .Add) (v := 8) (by intro eq; cases eq) rfl⟩

private theorem returnEdge (runtime : Runtime Unit) : Edge runtime ⟨released, ()⟩ [] ⟨released.ret, ()⟩ := by
  apply EventEdge.instruction rfl
  exact ⟨rfl, ret, ⟨0, false, [0xC3], 0, none, []⟩,
    ⟨entry ++ prepare ++ check ++ call ++ combine ++ release, check ++ ret, rfl, rfl⟩,
    by with_unfolding_all rfl, .ret⟩

private theorem terminal : EventFinal abi ⟨released.ret, ()⟩ [.evReturn result] (.returned result) :=
  .returned ⟨by with_unfolding_all rfl, rfl, rfl⟩

private theorem stopPath (runtime : Runtime Unit) :
    EventPath (Edge runtime) (state 7) [] ⟨released.ret, ()⟩ :=
  .step (releaseEdge runtime) (.step (returnEdge runtime) (.refl _))

/-- The return address and live value occupy distinct stack slots. After
RET, the caller adds its saved value to the callee's result and removes
one duplicated tag from the sum. -/
theorem native_frame :
    (state 4).cpu.r 4 = 240 ∧ (state 4).cpu.mem.read64 240 = 48 ∧
    (state 4).cpu.mem.read64 248 = (encodeSmall 42).toBitVec ∧
    (state 6).cpu.pc = 48 ∧ (state 6).cpu.r 4 = 248 ∧
    (state 6).cpu.mem.read64 248 = (encodeSmall 42).toBitVec ∧
    (state 6).cpu.r 0 = (encodeSmall 27).toBitVec ∧
    (state 7).cpu.r 0 = (encodeSmall 69).toBitVec := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem groupPath (runtime : Runtime Unit) (i : Nat) (inside : i < 7) :
    EventPath (Edge runtime) (state i) [] (state (i + 1)) := by
  interval_cases i
  · exact .step (entryCheck runtime) (.refl _)
  · exact .step (entryJump runtime) (.refl _)
  · exact .step (reserveEdge runtime) (.step (saveEdge runtime) (.step (argumentEdge runtime) (.refl _)))
  · exact .step (callCheck runtime) (.step (callEdge runtime) (.refl _))
  · exact .step (calleeCheck runtime) (.refl _)
  · exact .step (calleeReturn runtime) (.refl _)
  · exact .step (restoreEdge runtime) (.step (addEdge runtime) (.step (removeTagEdge runtime) (.refl _)))

private theorem state_injective {i j : Nat} (hi : i ≤ 7) (hj : j ≤ 7) (same : state i = state j) : i = j := by
  have pc := congrArg (fun s : EventState X86St Unit => s.cpu.pc) same
  interval_cases i <;> interval_cases j <;> first | rfl | cases pc

def selection (runtime : Runtime Unit) (program : FullSsa.Program) (ssa : Nat → State Unit)
    (steps : ∀ i < 7, FullSsa.step runtime program (ssa i) = .next [] (ssa (i + 1)))
    (finished : FullSsa.step runtime program (ssa 7) = .done [.evReturn result] (.returned result)) :
    EndToEnd.TraceSelection (x86LTS bytes) abi runtime (x86RedsBackend bytes) costs
      (SsaToMach.FullTrace.step runtime program LiftOptimizedTailNative.layout) where
  represents := fun s n => ∃ i ≤ 7, s = ssa i ∧ n = state i
  group := fun a events b => ∃ i < 7, a = state i ∧ events = [] ∧ b = state (i + 1)
  stops := fun n events final => n = state 7 ∧ events = [.evReturn result] ∧ final = .returned result
  groupPath := by
    rintro _ _ _ ⟨i, inside, rfl, rfl, rfl⟩
    exact groupPath runtime i inside
  stopPath := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨_, [], _, stopPath runtime, terminal, rfl⟩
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
    (steps : ∀ i < 7, FullSsa.step runtime program (ssa i) = .next [] (ssa (i + 1)))
    (finished : FullSsa.step runtime program (ssa 7) = .done [.evReturn result] (.returned result)) :
    let selected := selection runtime program ssa steps finished
    selected.represents (ssa 0) (state 0) ∧
      EndToEnd.SelectedTrace selected.group selected.stops (state 0) [.evReturn result] := by
  refine ⟨⟨0, by decide, rfl, rfl⟩, ?_⟩
  have remaining (count i : Nat) (sum : i + count = 7) :
      EndToEnd.SelectedTrace (selection runtime program ssa steps finished).group
        (selection runtime program ssa steps finished).stops (state i) [.evReturn result] := by
    induction count generalizing i with
    | zero =>
      obtain rfl : i = 7 := by omega
      exact .final (final := .returned result) ⟨rfl, rfl, rfl⟩
    | succ count next =>
      exact .step (first := []) ⟨i, by omega, rfl, rfl, rfl⟩ (next (i + 1) (by omega))
  exact remaining 7 0 rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailNative
