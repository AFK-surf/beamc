import BeamcProofs.Sim.EndToEnd.FullTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho

open Spec FullMachine
open Aeneas Aeneas.Std

private def debitBytes : List U8 := [73#u8, 131#u8, 238#u8, 1#u8]
private def conditionalBytes : List U8 := [15#u8, 142#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def jumpBytes : List U8 := [233#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def returnBytes : List U8 := [195#u8]
def echoBytes := debitBytes ++ conditionalBytes ++ jumpBytes ++ returnBytes

private def echoCPU : X86St :=
  ⟨0, fun i => if i = 0 then (encodeSmall 27).toBitVec else if i = 14 then 10 else 0, ⟨none, none, false, none, none⟩,
    fun addr => if addr = 0 then 16 else 0⟩

def echoStart : EventState X86St Unit := ⟨echoCPU, ()⟩
def echoMiddle : EventState X86St Unit := ⟨(echoCPU.alu .Sub 14 1).adv 10, ()⟩
def echoReady : EventState X86St Unit := ⟨echoMiddle.cpu.adv 5, ()⟩
def echoFinal : EventState X86St Unit := ⟨echoReady.cpu.ret, ()⟩

def echoCosts (pc : Nat) : Option Nat := if pc = 0 then some 1 else none

def echoAbi : EventABI X86St Unit where
  definingModule := fun _ => 31
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  exitAt := fun _ _ => False
  returnAt := fun cpu value => cpu.pc = 16 ∧ cpu.r 0 = (encodeSmall 27).toBitVec ∧ value = .int 27
  otherEvent := fun _ _ _ _ _ => False
  failStopAt := fun _ => False

private abbrev EchoEdge (runtime : Runtime Unit) :=
  EventEdge (x86LTS echoBytes) echoAbi runtime (x86RedsBackend echoBytes) echoCosts

theorem echoDebit (runtime : Runtime Unit) : EchoEdge runtime echoStart [] echoMiddle := by
  change EchoEdge runtime echoStart (yieldTrace false) echoMiddle
  apply EventEdge.reduction (cost := 1) rfl
  change X86Reduction echoBytes echoCPU 1 false echoMiddle.cpu
  refine Or.inl ⟨debitBytes, conditionalBytes, 0x83, [1], 0, 0, 0, 0, by decide, rfl,
    ⟨[], conditionalBytes ++ jumpBytes ++ returnBytes, rfl, rfl⟩, ?_,
    ⟨debitBytes, jumpBytes ++ returnBytes, rfl, rfl⟩, ?_, ?_, ?_⟩
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · exact .jccNot (n := 6) (cc := 14#8) (by decide) (by with_unfolding_all rfl)

theorem echoBranch (runtime : Runtime Unit) : EchoEdge runtime echoMiddle [] echoReady := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, jumpBytes, ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩,
    ⟨debitBytes ++ conditionalBytes, returnBytes, rfl, rfl⟩, ?_, ?_⟩
  · with_unfolding_all rfl
  · exact .jmp (t := 15) (by rfl)

theorem echoReturn (runtime : Runtime Unit) : EchoEdge runtime echoReady [] echoFinal := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, returnBytes, ⟨0, false, [0xC3], 0, none, []⟩,
    ⟨debitBytes ++ conditionalBytes ++ jumpBytes, [], rfl, rfl⟩, ?_, .ret⟩
  with_unfolding_all rfl

theorem echoTerminal : EventFinal echoAbi echoFinal [.evReturn (.int 27)] (.returned (.int 27)) :=
  .returned ⟨by with_unfolding_all rfl, rfl, rfl⟩ id

def echoLayout : SsaToMach.FullTrace.Placement where
  place _ slot := .gpr slot
  slot _ location := match location with
    | .gpr slot => some slot
    | _ => none
  recover _ _ := rfl

theorem nativePc {a b : EventState X86St Unit} (h : a = b) : a.cpu.pc = b.cpu.pc :=
  congrArg (fun s => s.cpu.pc) h

def echoSelection {runtime : Runtime Unit} {prog : FullSsa.Program}
    {entry middle ready : State Unit}
    (debit : FullSsa.step runtime prog entry = .next [] middle)
    (branch : FullSsa.step runtime prog middle = .next [] ready)
    (returns : FullSsa.step runtime prog ready = .done [.evReturn (.int 27)] (.returned (.int 27))) :
    EndToEnd.TraceSelection (x86LTS echoBytes) echoAbi runtime (x86RedsBackend echoBytes)
      echoCosts (SsaToMach.FullTrace.step runtime prog echoLayout) where
  represents := fun s n =>
    (s = entry ∧ n = echoStart) ∨ (s = middle ∧ n = echoMiddle) ∨ (s = ready ∧ n = echoReady)
  group := fun before events after => events = [] ∧
    ((before = echoStart ∧ after = echoMiddle) ∨ (before = echoMiddle ∧ after = echoReady))
  stops := fun native events final => native = echoReady ∧ events = [.evReturn (.int 27)] ∧
    final = .returned (.int 27)
  groupPath := by
    rintro _ _ _ ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .step (echoDebit runtime) (.refl _)
    · exact .step (echoBranch runtime) (.refl _)
  stopPath := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨echoFinal, [], _, .step (echoReturn runtime) (.refl _), echoTerminal, rfl⟩
  step := by
    rintro s _ _ _ linked ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases linked with ⟨rfl, _⟩ | ⟨_, bad⟩ | ⟨_, bad⟩
      · exact ⟨middle, [], by rw [SsaToMach.FullTrace.step_correct]; exact debit,
          .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · nomatch nativePc bad
      · nomatch nativePc bad
    · rcases linked with ⟨_, bad⟩ | ⟨rfl, _⟩ | ⟨_, bad⟩
      · nomatch nativePc bad
      · exact ⟨ready, [], by rw [SsaToMach.FullTrace.step_correct]; exact branch,
          .inr (.inr ⟨rfl, rfl⟩), rfl⟩
      · nomatch nativePc bad
  finish := by
    rintro s _ _ _ linked ⟨rfl, rfl, rfl⟩
    rcases linked with ⟨_, bad⟩ | ⟨_, bad⟩ | ⟨rfl, _⟩
    · nomatch nativePc bad
    · nomatch nativePc bad
    · exact ⟨_, by rw [SsaToMach.FullTrace.step_correct]; exact returns, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho
