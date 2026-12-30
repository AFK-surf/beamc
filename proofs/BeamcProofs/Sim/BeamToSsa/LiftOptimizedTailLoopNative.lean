import BeamcProofs.Sim.BeamToSsa.LiftOptimized

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailLoopNative

open Aeneas.Std Spec FullMachine
open BeamcProofs.Opt.FullPassSound (accumulated)
open LiftOptimized (NativeCuts)

set_option maxRecDepth 4096

def value : FullVal := .int 27

private def debit : List U8 := [73#u8, 131#u8, 238#u8, 1#u8]
private def branch : List U8 := [15#u8, 142#u8, 1#u8, 0#u8, 0#u8, 0#u8]
private def reload : List U8 := [73#u8, 199#u8, 198#u8, 1#u8, 0#u8, 0#u8, 0#u8]
private def enter : List U8 := [233#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def back : List U8 := [233#u8, 210#u8, 255#u8, 255#u8, 255#u8]
private def ordinary : List U8 := [144#u8]
private def check : List U8 := debit ++ branch ++ ordinary
private def prologue : List U8 := check ++ reload ++ enter

/-- Each taken reduction branch skips the ordinary continuation and enters a decoded one-credit reload.
The final jump returns to the same code and register state. -/
def bytes : List U8 := prologue ++ check ++ reload ++ back

def costs (pc : Nat) : Option Nat := if pc = 0 ∨ pc = 23 then some 1 else none

def abi : EventABI X86St Unit where
  definingModule := fun _ => 31
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  exitAt := fun _ _ => False
  returnAt := fun _ _ => False
  otherEvent := fun _ _ _ _ _ => False
  failStopAt := fun _ => False

private def cpu (pc : Nat) (credit : BitVec 64) : X86St :=
  ⟨pc, Function.update (fun i => if i = 0 then (encodeSmall 27).toBitVec else 0) 14 credit,
    x86SubFlags 1 1, fun _ => 0⟩

private def onEdge : Nat → EventState X86St Unit
  | 0 => ⟨cpu 0 1, ()⟩
  | 1 => ⟨cpu 11 0, ()⟩
  | 2 => ⟨cpu 18 1, ()⟩
  | 3 => ⟨cpu 23 1, ()⟩
  | 4 => ⟨cpu 34 0, ()⟩
  | _ => ⟨cpu 41 1, ()⟩

def state (n : Nat) : EventState X86St Unit := onEdge (n % 6)

def events (n : Nat) : Trace :=
  if n % 6 = 0 ∨ n % 6 = 3 then [.evYield] else []

private abbrev Edge (runtime : Runtime Unit) :=
  EventEdge (x86LTS bytes) abi runtime (x86RedsBackend bytes) costs

private theorem charged (runtime : Runtime Unit) {pc : Nat}
    (price : costs pc = some 1)
    (atDebit : X86BytesAt bytes pc debit)
    (atBranch : X86BytesAt bytes (pc + debit.length) branch) :
    Edge runtime ⟨cpu pc 1, ()⟩ [.evYield] ⟨cpu (pc + 11) 0, ()⟩ := by
  change Edge runtime ⟨cpu pc 1, ()⟩ (yieldTrace true) ⟨cpu (pc + 11) 0, ()⟩
  apply EventEdge.reduction (cost := 1) price
  change X86Reduction bytes (cpu pc 1) 1 true (cpu (pc + 11) 0)
  have debited : ((cpu pc 1).alu .Sub 14 1).adv 4 = cpu (pc + 4) 0 := by
    simp [cpu, X86St.alu, X86St.write, X86St.adv, x86AluFlags, aluVal, Function.update_idem]
  have taken : x86CondHolds (cpu (pc + 4) 0).flags 14 = some true := by change x86CondHolds (x86SubFlags 1 1) 14 = some true; decide
  refine Or.inl ⟨debit, branch, 0x83, [1], 1, 0, 0, 0, by decide, rfl, atDebit, ?_, atBranch, ?_, ?_, ?_⟩
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · change x86CondHolds (((cpu pc 1).alu .Sub 14 1).adv 4).flags 14 = some true
    rw [debited]
    exact taken
  · change ExecX86 6 (((cpu pc 1).alu .Sub 14 1).adv 4) _ _
    rw [debited]
    apply ExecX86.jccTaken (n := 6) (cc := 14#8) (t := pc + 11) (by decide) taken
    change x86Target (pc + 4) 6 1 = some (pc + 11)
    simp [x86Target]
    omega

private theorem reloaded (runtime : Runtime Unit) {pc : Nat}
    (price : costs pc = none) (atReload : X86BytesAt bytes pc reload) :
    Edge runtime ⟨cpu pc 0, ()⟩ [] ⟨cpu (pc + 7) 1, ()⟩ := by
  apply EventEdge.instruction price
  refine ⟨rfl, reload, ⟨0, true, [0xC7], 0, some (.reg 14), [1, 0, 0, 0]⟩,
    atReload, by with_unfolding_all rfl, ?_⟩
  have moved := ExecX86.movRI (s := cpu pc 0) (n := 7) (d := 14) (v := 1)
    (i := ⟨0, true, [0xC7], 0, some (.reg 14), [1, 0, 0, 0]⟩) rfl (by with_unfolding_all rfl)
  simpa [cpu, X86St.write, X86St.adv, Function.update_idem, reload] using moved

private theorem edge_at (runtime : Runtime Unit) (i : Nat) (inside : i < 6) :
    Edge runtime (state i) (events i) (state (i + 1)) := by
  interval_cases i
  · exact charged runtime rfl
      ⟨[], branch ++ ordinary ++ reload ++ enter ++ check ++ reload ++ back, rfl, rfl⟩
      ⟨debit, ordinary ++ reload ++ enter ++ check ++ reload ++ back, rfl, rfl⟩
  · exact reloaded runtime rfl ⟨check, enter ++ check ++ reload ++ back, rfl, rfl⟩
  · apply EventEdge.instruction rfl
    exact ⟨rfl, enter, ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩,
      ⟨check ++ reload, check ++ reload ++ back, rfl, rfl⟩, by with_unfolding_all rfl, .jmp (t := 23) rfl⟩
  · exact charged runtime rfl
      ⟨prologue, branch ++ ordinary ++ reload ++ back, rfl, rfl⟩
      ⟨prologue ++ debit, ordinary ++ reload ++ back, rfl, rfl⟩
  · exact reloaded runtime rfl ⟨prologue ++ check, back, rfl, rfl⟩
  · apply EventEdge.instruction rfl
    exact ⟨rfl, back, ⟨0, false, [0xE9], 0, none, [210, 255, 255, 255]⟩,
      ⟨prologue ++ check ++ reload, [], rfl, rfl⟩, by with_unfolding_all rfl, .jmp (t := 0) rfl⟩

theorem edge (runtime : Runtime Unit) (n : Nat) :
    Edge runtime (state n) (events n) (state (n + 1)) := by
  have next : (n % 6 + 1) % 6 = (n + 1) % 6 := by omega
  have run := edge_at runtime (n % 6) (Nat.mod_lt _ (by decide))
  simpa only [state, events, Nat.mod_mod, next] using run

private def cutOffset : Nat → Nat
  | 0 => 0
  | 1 => 2
  | _ => 3

def groupEvents (i : Nat) : Trace := if i % 3 = 1 then [] else [.evYield]
private def boundary (i : Nat) : EventState X86St Unit := state (cutOffset (i % 3))

private theorem groupPath (runtime : Runtime Unit) (i : Nat) (inside : i < 3) :
    EventPath (Edge runtime) (boundary i) (groupEvents i) (boundary (i + 1)) := by
  interval_cases i
  · exact .step (edge_at runtime 0 (by decide)) (.step (edge_at runtime 1 (by decide)) (.refl _))
  · exact .step (edge_at runtime 2 (by decide)) (.refl _)
  · exact .step (edge_at runtime 3 (by decide)) (.step (edge_at runtime 4 (by decide))
      (.step (edge_at runtime 5 (by decide)) (.refl _)))

private theorem boundary_injective {i j : Nat} (hi : i < 3) (hj : j < 3) (same : boundary i = boundary j) :
    i = j := by
  have pc := congrArg (fun s : EventState X86St Unit => s.cpu.pc) same
  interval_cases i <;> interval_cases j <;> first | rfl | cases pc

def layout : SsaToMach.FullTrace.Placement where
  place _ slot := .gpr slot
  slot _ location := match location with
    | .gpr slot => some slot
    | _ => none
  recover _ _ := rfl

def selection (runtime : Runtime Unit) (program : FullSsa.Program) (ssa : Nat → State Unit)
    (steps : ∀ i < 3, FullSsa.step runtime program (ssa i) = .next (groupEvents i) (ssa ((i + 1) % 3))) :
    EndToEnd.TraceSelection (x86LTS bytes) abi runtime (x86RedsBackend bytes) costs
      (SsaToMach.FullTrace.step runtime program layout) where
  represents := fun s n => ∃ i < 3, s = ssa i ∧ n = boundary i
  group := fun a ev b => ∃ i < 3, a = boundary i ∧ ev = groupEvents i ∧ b = boundary (i + 1)
  stops := fun _ _ _ => False
  groupPath := by
    rintro _ _ _ ⟨i, inside, rfl, rfl, rfl⟩
    exact groupPath runtime i inside
  stopPath := fun _ _ _ stopped => stopped.elim
  step := by
    rintro _ _ _ _ ⟨i, hi, rfl, rfl⟩ ⟨j, hj, same, rfl, rfl⟩
    obtain rfl := boundary_injective hi hj same
    exact ⟨_, _, (SsaToMach.FullTrace.step_correct _ _ _ _).trans (steps i hi),
      ⟨(i + 1) % 3, Nat.mod_lt _ (by decide), rfl, by change state (cutOffset ((i + 1) % 3)) = state (cutOffset ((i + 1) % 3 % 3)); rw [Nat.mod_mod]⟩, rfl⟩
  finish := fun _ _ _ _ _ stopped => stopped.elim

theorem initial (runtime : Runtime Unit) (program : FullSsa.Program) (ssa : Nat → State Unit)
    (steps : ∀ i < 3, FullSsa.step runtime program (ssa i) = .next (groupEvents i) (ssa ((i + 1) % 3))) :
    (selection runtime program ssa steps).represents (ssa 0) (state 0) :=
  ⟨0, by decide, rfl, rfl⟩

private def cut (n : Nat) : Nat := 6 * (n / 3) + cutOffset (n % 3)

private theorem nextCut (n : Nat) :
    cut (n + 1) = cut n + (if n % 3 = 0 then 2 else if n % 3 = 1 then 1 else 3) := by
  have bound := Nat.mod_lt n (by decide : 0 < 3)
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · have next : (n + 1) % 3 = 1 := by omega
    simp only [cut, h, next, cutOffset, ↓reduceIte, Nat.add_zero]
    omega
  · have next : (n + 1) % 3 = 2 := by omega
    simp only [cut, h, next, cutOffset, Nat.one_ne_zero, ↓reduceIte]
    omega
  · have next : (n + 1) % 3 = 0 := by omega
    simp only [cut, h, next, cutOffset, Nat.succ_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Nat.add_zero]
    omega

private theorem atCut (n : Nat) : state (cut n) = boundary n := by
  unfold state cut boundary
  congr 1
  omega

private theorem cutPartition (n : Nat) :
    accumulated events (cut (n + 1)) = accumulated events (cut n) ++ groupEvents n := by
  rw [nextCut]
  have h : n % 3 < 3 := Nat.mod_lt _ (by decide)
  have offset : cut n % 6 = cutOffset (n % 3) := by
    unfold cut
    interval_cases r : n % 3 <;> simp only [cutOffset] <;> omega
  interval_cases r : n % 3
  · have e0 : events (cut n) = [.evYield] := by simp [events, offset, cutOffset]
    have e1 : events (cut n + 1) = [] := by
      have atOne : (cut n + 1) % 6 = 1 := by simp only [cutOffset] at offset; omega
      simp [events, atOne]
    simp [r, accumulated, e0, e1, groupEvents]
  · have e0 : events (cut n) = [] := by simp [events, offset, cutOffset]
    simp [r, accumulated, e0, groupEvents]
  · have e0 : events (cut n) = [.evYield] := by simp [events, offset, cutOffset]
    have e1 : events (cut n + 1) = [] := by
      have atFour : (cut n + 1) % 6 = 4 := by simp only [cutOffset] at offset; omega
      simp [events, atFour]
    have e2 : events (cut n + 2) = [] := by
      have atFive : (cut n + 2) % 6 = 5 := by simp only [cutOffset] at offset; omega
      simp [events, atFive]
    simp [r, accumulated, e0, e1, e2, groupEvents]

/-- Every finite group cut sits on a real decoded path. The same cuts
continue indefinitely because each six-edge round restores the CPU. -/
def cuts (runtime : Runtime Unit) (program : FullSsa.Program) (ssa : Nat → State Unit)
    (steps : ∀ i < 3, FullSsa.step runtime program (ssa i) = .next (groupEvents i) (ssa ((i + 1) % 3))) :
    NativeCuts (selection runtime program ssa steps) (state 0) events where
  states := state
  edge := edge runtime
  start := rfl
  grouped := groupEvents
  cut := cut
  zero := rfl
  progress := by intro n; rw [nextCut]; split <;> (first | omega | split <;> omega)
  group := by
    intro n
    have next : (n % 3 + 1) % 3 = (n + 1) % 3 := by omega
    refine ⟨n % 3, Nat.mod_lt _ (by decide), ?_, ?_, ?_⟩
    · change state (cut n) = boundary (n % 3)
      rw [atCut, boundary, boundary, Nat.mod_mod]
    · simp only [groupEvents, Nat.mod_mod]
    · change state (cut (n + 1)) = boundary (n % 3 + 1)
      rw [atCut, boundary, boundary, next]
  partition := cutPartition

theorem native_yields (runtime : Runtime Unit) : Edge runtime (state 0) [.evYield] (state 1) :=
  edge_at runtime 0 (by decide)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedTailLoopNative
