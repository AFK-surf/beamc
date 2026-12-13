import BeamcProofs.Sim.BeamToSsa.LiftOptimized

/-! A decoded x86 loop for the loop example. Each SSA step is one group of
two native edges: a reduction step is a credit reload and the debit with its
taken branch (a scheduler yield), and a jump is two jumps. The back jump's
group branches to the loop header's group, so the native cycle has the same
shape as the SSA cycle. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopNative

open Aeneas.Std Spec FullMachine
open BeamcProofs.Opt.FullPassSound (accumulated)
open LiftOptimized (NativeCuts)

set_option maxRecDepth 4096

private def reload : List U8 := [73#u8, 199#u8, 198#u8, 1#u8, 0#u8, 0#u8, 0#u8]
private def debit : List U8 := [73#u8, 131#u8, 238#u8, 1#u8]
private def ahead : List U8 := [15#u8, 142#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def behind : List U8 := [15#u8, 142#u8, 212#u8, 255#u8, 255#u8, 255#u8]
private def hop : List U8 := [233#u8, 0#u8, 0#u8, 0#u8, 0#u8]

/-- Six groups, one per SSA row: the entry's check, the entry's jump, the
forward jump, the header's check, the fall-through, and the back jump. The
back jump charges a reduction, and its branch goes 44 bytes back to the
header's group. -/
def bytes : List U8 :=
  reload ++ debit ++ ahead ++ hop ++ hop ++ hop ++ hop ++ reload ++ debit ++ ahead ++ hop ++ hop ++
    reload ++ debit ++ behind

def costs (pc : Nat) : Option Nat := if pc = 7 ∨ pc = 44 ∨ pc = 71 then some 1 else none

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
  ⟨pc, Function.update (fun _ => 0) 14 credit, x86SubFlags 1 1, fun _ => 0⟩

/-- The SSA successor of each group. -/
def nextp (p : Nat) : Nat := if p = 5 then 3 else p + 1

/-- The groups that take a reduction, and their events. -/
def groupEvents (p : Nat) : Trace := if p = 0 ∨ p = 3 ∨ p = 5 then [.evYield] else []

private def start : Nat → Nat
  | 0 => 0
  | 1 => 17
  | 2 => 27
  | 3 => 37
  | 4 => 54
  | _ => 64

private def boundary (p : Nat) : EventState X86St Unit := ⟨cpu (start p) 0, ()⟩

private def middle (p : Nat) : EventState X86St Unit :=
  if p = 0 ∨ p = 3 ∨ p = 5 then ⟨cpu (start p + 7) 1, ()⟩ else ⟨cpu (start p + 5) 0, ()⟩

/-- The group of the `k`th SSA step: the first three once, then the loop. -/
def position (k : Nat) : Nat := if k < 3 then k else 3 + (k - 3) % 3

theorem position_lt (k : Nat) : position k < 6 := by
  unfold position
  split <;> omega

theorem position_succ (k : Nat) : position (k + 1) = nextp (position k) := by
  unfold position nextp
  split <;> split <;> split <;> omega

def state (n : Nat) : EventState X86St Unit :=
  if n % 2 = 0 then boundary (position (n / 2)) else middle (position (n / 2))

def events (n : Nat) : Trace := if n % 2 = 0 then [] else groupEvents (position (n / 2))

private abbrev Edge (runtime : Runtime Unit) :=
  EventEdge (x86LTS bytes) abi runtime (x86RedsBackend bytes) costs

private theorem charged (runtime : Runtime Unit) {pc target : Nat} {second : List U8}
    {d0 d1 d2 d3 : BitVec 8}
    (price : costs pc = some 1)
    (atDebit : X86BytesAt bytes pc debit)
    (atBranch : X86BytesAt bytes (pc + 4) second)
    (decoded : X86.decodeX86 (second.map (·.bv)) = some ⟨0, false, [0x0F, 0x8E], 0, none, [d0, d1, d2, d3]⟩)
    (size : second.length = 6)
    (aim : x86Target (pc + 4) 6 (X86.le32val d0 d1 d2 d3) = some target) :
    Edge runtime ⟨cpu pc 1, ()⟩ [.evYield] ⟨cpu target 0, ()⟩ := by
  change Edge runtime ⟨cpu pc 1, ()⟩ (yieldTrace true) ⟨cpu target 0, ()⟩
  apply EventEdge.reduction (cost := 1) price
  change X86Reduction bytes (cpu pc 1) 1 true (cpu target 0)
  have debited : ((cpu pc 1).alu .Sub 14 1).adv 4 = cpu (pc + 4) 0 := by
    simp [cpu, X86St.alu, X86St.write, X86St.adv, x86AluFlags, aluVal, Function.update_idem]
  have taken : x86CondHolds (cpu (pc + 4) 0).flags 14 = some true := by
    change x86CondHolds (x86SubFlags 1 1) 14 = some true; decide
  refine Or.inl ⟨debit, second, 0x83, [1], d0, d1, d2, d3, by decide, rfl, atDebit, ?_, atBranch, decoded, ?_, ?_⟩
  · with_unfolding_all rfl
  · change x86CondHolds (((cpu pc 1).alu .Sub 14 1).adv 4).flags 14 = some true
    rw [debited]
    exact taken
  · change ExecX86 second.length (((cpu pc 1).alu .Sub 14 1).adv 4) _ _
    rw [debited, size]
    exact ExecX86.jccTaken (n := 6) (cc := 14#8) (by decide) taken aim

private theorem reloaded (runtime : Runtime Unit) {pc : Nat}
    (price : costs pc = none) (atReload : X86BytesAt bytes pc reload) :
    Edge runtime ⟨cpu pc 0, ()⟩ [] ⟨cpu (pc + 7) 1, ()⟩ := by
  apply EventEdge.instruction price
  refine ⟨rfl, reload, ⟨0, true, [0xC7], 0, some (.reg 14), [1, 0, 0, 0]⟩,
    atReload, by with_unfolding_all rfl, ?_⟩
  have moved := ExecX86.movRI (s := cpu pc 0) (n := 7) (d := 14) (v := 1)
    (i := ⟨0, true, [0xC7], 0, some (.reg 14), [1, 0, 0, 0]⟩) rfl (by with_unfolding_all rfl)
  simpa [cpu, X86St.write, X86St.adv, Function.update_idem, reload] using moved

private theorem hopped (runtime : Runtime Unit) {pc : Nat}
    (price : costs pc = none) (atHop : X86BytesAt bytes pc hop)
    (aim : x86Target pc 5 (X86.le32val 0 0 0 0) = some (pc + 5)) :
    Edge runtime ⟨cpu pc 0, ()⟩ [] ⟨cpu (pc + 5) 0, ()⟩ := by
  apply EventEdge.instruction price
  exact ⟨rfl, hop, ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩, atHop, by with_unfolding_all rfl,
    .jmp (t := pc + 5) aim⟩

private theorem bytes_at {pc : Nat} {bs : List U8} (found : (bytes.drop pc).take bs.length = bs)
    (fits : pc ≤ bytes.length) : X86BytesAt bytes pc bs := by
  refine ⟨bytes.take pc, (bytes.drop pc).drop bs.length, ?_, by simp; omega⟩
  conv_lhs => rw [← List.take_append_drop pc bytes, ← List.take_append_drop bs.length (bytes.drop pc), found]
  simp

/-- The bytes at a concrete offset. -/
local macro "bytes_at" : tactic => `(tactic| exact bytes_at (by with_unfolding_all rfl) (by decide))

private theorem enter (runtime : Runtime Unit) (p : Nat) (inside : p < 6) :
    Edge runtime (boundary p) [] (middle p) := by
  interval_cases p
  · exact reloaded runtime rfl (by bytes_at)
  · exact hopped runtime rfl (by bytes_at) rfl
  · exact hopped runtime rfl (by bytes_at) rfl
  · exact reloaded runtime rfl (by bytes_at)
  · exact hopped runtime rfl (by bytes_at) rfl
  · exact reloaded runtime rfl (by bytes_at)

private theorem leave (runtime : Runtime Unit) (p : Nat) (inside : p < 6) :
    Edge runtime (middle p) (groupEvents p) (boundary (nextp p)) := by
  interval_cases p
  · exact charged runtime rfl (by bytes_at) (second := ahead) (by bytes_at) (by with_unfolding_all rfl) rfl rfl
  · exact hopped runtime rfl (by bytes_at) rfl
  · exact hopped runtime rfl (by bytes_at) rfl
  · exact charged runtime rfl (by bytes_at) (second := ahead) (by bytes_at) (by with_unfolding_all rfl) rfl rfl
  · exact hopped runtime rfl (by bytes_at) rfl
  · exact charged runtime rfl (by bytes_at) (second := behind) (by bytes_at) (by with_unfolding_all rfl) rfl rfl

theorem edge (runtime : Runtime Unit) (n : Nat) : Edge runtime (state n) (events n) (state (n + 1)) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have mid : (2 * k + 1) / 2 = k := by omega
    have run := enter runtime (position k) (position_lt k)
    simpa [state, events, mid] using run
  · have mid : (2 * k + 1) / 2 = k := by omega
    have next : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have run := leave runtime (position k) (position_lt k)
    rw [← position_succ] at run
    simpa [state, events, mid, next, Nat.add_mod] using run

private theorem boundary_injective {p q : Nat} (hp : p < 6) (hq : q < 6) (same : boundary p = boundary q) :
    p = q := by
  have pc := congrArg (fun s : EventState X86St Unit => s.cpu.pc) same
  interval_cases p <;> interval_cases q <;> first | rfl | cases pc

def layout : SsaToMach.FullTrace.Placement where
  place _ slot := .gpr slot
  slot _ location := match location with
    | .gpr slot => some slot
    | _ => none
  recover _ _ := rfl

/-- The SSA steps the native groups follow: the six positions, the last
returning to the loop header. -/
def Steps (runtime : Runtime Unit) (program : FullSsa.Program) (ssa : Nat → State Unit) : Prop :=
  ∀ p < 6, FullSsa.step runtime program (ssa p) = .next (groupEvents p) (ssa (nextp p))

theorem nextp_lt {p : Nat} (inside : p < 6) : nextp p < 6 := by
  unfold nextp
  split <;> omega

def selection (runtime : Runtime Unit) (program : FullSsa.Program) (ssa : Nat → State Unit)
    (steps : Steps runtime program ssa) :
    EndToEnd.TraceSelection (x86LTS bytes) abi runtime (x86RedsBackend bytes) costs
      (SsaToMach.FullTrace.step runtime program layout) where
  represents := fun s n => ∃ p < 6, s = ssa p ∧ n = boundary p
  group := fun a ev b => ∃ p < 6, a = boundary p ∧ ev = groupEvents p ∧ b = boundary (nextp p)
  stops := fun _ _ _ => False
  groupPath := by
    rintro _ _ _ ⟨p, inside, rfl, rfl, rfl⟩
    have path : EventPath (Edge runtime) (boundary p) ([] ++ (groupEvents p ++ [])) (boundary (nextp p)) :=
      .step (enter runtime p inside) (.step (leave runtime p inside) (.refl _))
    rw [List.nil_append, List.append_nil] at path
    exact path
  stopPath := fun _ _ _ stopped => stopped.elim
  step := by
    rintro _ _ _ _ ⟨p, hp, rfl, rfl⟩ ⟨q, hq, same, rfl, rfl⟩
    obtain rfl := boundary_injective hp hq same
    exact ⟨_, _, (SsaToMach.FullTrace.step_correct _ _ _ _).trans (steps p hp),
      ⟨nextp p, nextp_lt hp, rfl, rfl⟩, rfl⟩
  finish := fun _ _ _ _ _ stopped => stopped.elim

theorem initial (runtime : Runtime Unit) (program : FullSsa.Program) (ssa : Nat → State Unit)
    (steps : Steps runtime program ssa) :
    (selection runtime program ssa steps).represents (ssa 0) (state 0) :=
  ⟨0, by decide, rfl, rfl⟩

/-- Every group is two native edges, so the `n`th group ends at edge `2n`. -/
def cuts (runtime : Runtime Unit) (program : FullSsa.Program) (ssa : Nat → State Unit)
    (steps : Steps runtime program ssa) :
    NativeCuts (selection runtime program ssa steps) (state 0) events where
  states := state
  edge := edge runtime
  start := rfl
  grouped n := groupEvents (position n)
  cut n := 2 * n
  zero := rfl
  progress := by intro n; omega
  group := by
    intro n
    refine ⟨position n, position_lt n, ?_, rfl, ?_⟩
    · simp [state]
      rfl
    · have twice : (2 * (n + 1)) / 2 = n + 1 := by omega
      simp only [state, twice, position_succ]
      simp
      rfl
  partition := by
    intro n
    have even : (2 * n) % 2 = 0 := by omega
    have odd : (2 * n + 1) % 2 = 1 := by omega
    have half : (2 * n + 1) / 2 = n := by omega
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp [accumulated, events, even, odd, half]

/-- The decoded loop's first group takes a reduction and yields. -/
theorem native_yields (runtime : Runtime Unit) :
    EventPath (Edge runtime) (state 0) [.evYield] (state 2) :=
  .step (edge runtime 0) (.step (edge runtime 1) (.refl _))

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopNative
