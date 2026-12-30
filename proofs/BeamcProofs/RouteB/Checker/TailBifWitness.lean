import BeamcProofs.RouteB.Checker.CutDepth

/-!
# Witnesses: the wait at a tail BIF in the cut composition (TAIL-BIF-LAST; LV)

`CutDepth.ObligationsD` is satisfiable with an index of its own for the wait (`CutWhole.WCut.left`), with events owed
there. Both instances are closed, on a small transition system, not on a compiled program:

* `Outer`: the run's outermost function makes an ordinary runtime call and then at once the tail-called builtin. The
  source stands at the same row before and after the builtin's call, so the state does not tell the two positions
  apart; the cut does (`tellsApart`). The source stays at the call (`WCut.left`'s `b = false`) and at the return.
* `Caller`: a function with a caller runs silently to its tail call (`b = true`), where the source waits with the
  caller's frame still pending; at the target's return the caller's destination gets the answer, and another live
  register of its, with a different value, keeps its own.
-/

namespace BeamcProofs.RouteB.Checker.TailBifWitness

open BeamcProofs.Spec FullMachine
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.RouteB.Checker.CutDepth
open BeamcProofs.RouteB.CutRank

/-- A path of one step: from cut `c` to cut `d`, moving the source if `s`. -/
def one (c d : Nat) (s : Bool) : CPath := ⟨⟨1, fun _ => s, c, d⟩, fun _ => 0⟩

theorem one_extends {c d c' i : Nat} {s : Bool} {π : Nat → Nat} (h : Extends (one c d s) c' π i) : c = c' ∧ i = 0 :=
  ⟨h.1, by have := h.2.1; simp only [one] at this; omega⟩

theorem one_start (c d : Nat) (s : Bool) (π : Nat → Nat) : Extends (one c d s) c π 0 :=
  ⟨rfl, Nat.one_pos, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- An ordinary runtime call's event, and the tail-called builtin's. -/
def callEv : Event := .evApply 1 1 []
def bifEv : Event := .evApply 2 1 []

/-! ## In the outermost function -/

namespace Outer

/-- The source: the call's row `0`, then the `TailCallBif`'s row `1`, whose step is the run's end (no step to another
state). The target: before the call `0`, back from it `1`, back from the builtin `2`, stopped `3`. -/
abbrev S : Sem where
  Src := Nat
  Tgt := Nat
  Ev := Event
  srcStep s ev s' := s = 0 ∧ ev = [callEv] ∧ s' = 1
  tgtStep t ev t' := (t = 0 ∧ ev = [callEv] ∧ t' = 1) ∨ (t = 1 ∧ ev = [bifEv] ∧ t' = 2) ∨ (t = 2 ∧ ev = [] ∧ t' = 3)
  erase := id
  erase_nil := rfl
  erase_append _ _ := rfl

/-- Cut `0` the entry, `1` the resume point after the ordinary call, `2` the wait. -/
def Contract (c : Nat) (s t : Nat) : Prop := (c = 0 ∧ s = 0 ∧ t = 0) ∨ (c = 1 ∧ s = 1 ∧ t = 1) ∨ (c = 2 ∧ s = 1 ∧ t = 2)

abbrev C : Checked S where
  paths := [one 0 1 true, one 1 2 false, one 2 0 true]
  cutRank c := 2 - c
  M := 2
  Contract := Contract
  Inv c _ i s t := i = 0 ∧ Contract c s t
  Exit s t := s = 1 ∧ t = 3

/-- The target's frames, plus one while it runs. -/
def depth (t : Nat) : Nat := if t = 3 then 0 else 1

/-- What is owed: the builtin's call at the wait and at the exit, nothing at the resume point. -/
def owe : Option Nat → Nat → Nat → List Event
  | none, _, _ => [bifEv]
  | some 2, _, _ => [bifEv]
  | some _, _, _ => []

/-- **The source's state is the same at the two positions; what is owed is not.** -/
theorem tellsApart : C.Contract 1 1 1 ∧ C.Contract 2 1 2 ∧ owe (some 1) 1 1 ≠ owe (some 2) 1 2 :=
  ⟨.inr (.inl ⟨rfl, rfl, rfl⟩), .inr (.inr ⟨rfl, rfl, rfl⟩), by simp [owe]⟩

theorem obligations : ObligationsD C depth owe where
  rank := by
    intro p hp
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, fun h => absurd (h 0 (by decide)) (by decide)⟩
    · exact ⟨by decide, fun _ => by decide⟩
    · exact ⟨by decide, fun h => absurd (h 0 (by decide)) (by decide)⟩
  start := by
    intro c s t h
    refine ⟨fun _ => ⟨rfl, h⟩, ?_⟩
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, List.mem_cons_self .., one_start ..⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), one_start ..⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), one_start ..⟩
  determined := by
    intro c π i b p q hp hq ep eq _ _
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | exact ⟨rfl, Iff.rfl, fun _ => rfl⟩
        | exact absurd ((one_extends ep).1.trans (one_extends eq).1.symm) (by decide)
  step := by
    rintro c π i s t ev t' ⟨rfl, h⟩ - st
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨-, rfl, rfl⟩ : (0 : Nat) = 0 ∧ ev = [callEv] ∧ t' = 1 := by
        rcases st with h | ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · cases h
        · cases h
      exact ⟨_, List.mem_cons_self .., one_start .., (1 : Nat), [callEv],
        .inl ⟨(1 : Nat), [callEv], [], ⟨rfl, rfl, rfl⟩, .refl _, rfl⟩, .inl ⟨.inr (.inl ⟨rfl, rfl, rfl⟩), rfl⟩⟩
    · obtain ⟨-, rfl, rfl⟩ : (1 : Nat) = 1 ∧ ev = [bifEv] ∧ t' = 2 := by
        rcases st with ⟨h, -⟩ | h | ⟨h, -⟩
        · cases h
        · exact h
        · cases h
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), one_start .., (1 : Nat), [],
        ⟨rfl, rfl, Nat.le_refl 1⟩, .inl ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), rfl⟩⟩
    · obtain ⟨-, rfl, rfl⟩ : (2 : Nat) = 2 ∧ ev = [] ∧ t' = 3 := by
        rcases st with ⟨h, -⟩ | ⟨h, -⟩ | h
        · cases h
        · cases h
        · exact h
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), one_start .., (1 : Nat), [],
        .inr ⟨rfl, rfl, Nat.zero_lt_one⟩, .inr ⟨⟨rfl, rfl⟩, rfl⟩⟩
  exit_final := by
    rintro s t ev t' ⟨rfl, rfl⟩ st
    rcases st with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- The step form of the composition holds of it, the wait's stutter included. -/
theorem certSim : CertSimMD C depth owe := certSimMD_of_obligationsD C depth owe obligations

end Outer

/-! ## With a caller -/

namespace Caller

/-- The caller's two registers: the call's destination and another live one. -/
structure Regs where
  dst : Nat
  other : Nat
  deriving DecidableEq

/-- A source state: its row, and the caller's registers (its continuation's until it returns). -/
structure Src where
  row : Nat
  caller : Regs
  deriving DecidableEq

/-- A target state: its position, its frames, the return register, and the caller's other register in its frame. -/
structure Tgt where
  pos : Nat
  frames : Nat
  ret : Nat
  other : Nat
  deriving DecidableEq

/-- The builtin's answer, and the other register's value. -/
def ans : Nat := 5
def oth : Nat := 7

def s0 : Src := ⟨0, ⟨0, oth⟩⟩
def s1 : Src := ⟨1, ⟨0, oth⟩⟩
def s2 : Src := ⟨2, ⟨ans, oth⟩⟩
def t0 : Tgt := ⟨0, 1, 0, oth⟩
def t1 : Tgt := ⟨1, 1, ans, oth⟩
def t2 : Tgt := ⟨2, 0, ans, oth⟩

/-- The source: a silent row, then the `TailCallBif`'s, whose one step makes the call and returns to the caller. The
target: the call, then the return. -/
abbrev S : Sem where
  Src := Src
  Tgt := Tgt
  Ev := Event
  srcStep s ev s' := (s = s0 ∧ ev = [] ∧ s' = s1) ∨ (s = s1 ∧ ev = [bifEv] ∧ s' = s2)
  tgtStep t ev t' := (t = t0 ∧ ev = [bifEv] ∧ t' = t1) ∨ (t = t1 ∧ ev = [] ∧ t' = t2)
  erase := id
  erase_nil := rfl
  erase_append _ _ := rfl

/-- Cut `0` the entry, `1` the wait, `2` the caller's resume point: there the destination holds the word returned and
the other register what the frame kept. -/
def Contract (c : Nat) (s : Src) (t : Tgt) : Prop :=
  (c = 0 ∧ s = s0 ∧ t = t0) ∨ (c = 1 ∧ s = s1 ∧ t = t1) ∨
    (c = 2 ∧ s.row = 2 ∧ t.pos = 2 ∧ s.caller.dst = t.ret ∧ s.caller.other = t.other)

abbrev C : Checked S where
  paths := [one 0 1 true, one 1 2 true, one 2 0 true]
  cutRank _ := 0
  M := 2
  Contract := Contract
  Inv c _ i s t := i = 0 ∧ Contract c s t
  Exit _ _ := False

def owe : Option Nat → Src → Tgt → List Event
  | some 1, _, _ => [bifEv]
  | _, _, _ => []

/-- While the source waits it has one continuation more than its return leaves, as the target has its frame; the two
registers differ at the resume point. -/
theorem resumed : C.Contract 2 s2 t2 ∧ s2.caller.dst ≠ s2.caller.other :=
  ⟨.inr (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩), by decide⟩

theorem obligations : ObligationsD C (fun t => t.frames + 1) owe where
  rank := by
    intro p hp
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      exact ⟨by decide, fun h => absurd (h 0 (by decide)) (by decide)⟩
  start := by
    intro c s t h
    refine ⟨fun _ => ⟨rfl, h⟩, ?_⟩
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, List.mem_cons_self .., one_start ..⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), one_start ..⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), one_start ..⟩
  determined := by
    intro c π i b p q hp hq ep eq _ _
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | exact ⟨rfl, Iff.rfl, fun _ => rfl⟩
        | exact absurd ((one_extends ep).1.trans (one_extends eq).1.symm) (by decide)
  step := by
    rintro c π i s t ev t' ⟨rfl, h⟩ - st
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, hp, -⟩
    · obtain ⟨-, rfl, rfl⟩ : t0 = t0 ∧ ev = [bifEv] ∧ t' = t1 := by
        rcases st with h | ⟨h, -⟩
        · exact h
        · exact absurd h (by decide)
      exact ⟨_, List.mem_cons_self .., one_start .., s1, [],
        .inl ⟨s1, [], [], .inl ⟨rfl, rfl, rfl⟩, .refl _, rfl⟩, .inl ⟨.inr (.inl ⟨rfl, rfl, rfl⟩), rfl⟩⟩
    · obtain ⟨-, rfl, rfl⟩ : t1 = t1 ∧ ev = [] ∧ t' = t2 := by
        rcases st with ⟨h, -⟩ | h
        · exact absurd h (by decide)
        · exact h
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), one_start .., s2, [bifEv],
        .inl ⟨s2, [bifEv], [], .inr ⟨rfl, rfl, rfl⟩, .refl _, rfl⟩, .inl ⟨resumed.1, rfl⟩⟩
    · rcases st with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd hp (by decide)
  exit_final := fun _ _ _ _ h => h.elim

theorem certSim : CertSimMD C (fun t => t.frames + 1) owe := certSimMD_of_obligationsD C _ owe obligations

end Caller

end BeamcProofs.RouteB.Checker.TailBifWitness
