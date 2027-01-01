import BeamcProofs.RouteB.Checker.EmptySteps
import BeamcProofs.RouteB.Checker.MacroPred

/-!
# The empty steps, way by way (EMPTY-STEPS, COMPOSE-CUT-TRACE; LV)

`EmptySteps.arr` and `EmptySteps.lead` at each way a run comes to a cut point and at each call it comes to next, as
the producer's steps ask (`EmptySteps`' header):

* the `End Edge` is left (`arr = 1`) after a producer call other than a `Jmp` and a tail jump: a `Jcc` to the cut, a
  fall-through into its `Label`, a runtime call returning before it (`arr_of_call`); back from a cold stub
  (`arr_stub`); past a resolver's call (`arr_window`); where a callee returned (`arr_ret`);
* nothing is left (`arr = 0`) after a `Jmp` (`EmptySteps.arr_jmp`), over absorbed ops (`arr_absorbed`), at a callee's
  entry (`EmptySteps.arr_enter`), and at the start (`EmptySteps.arr_zero`);
* the next call has an empty step first (`lead = 1`) exactly when it is a `LeadOp` (`lead_one`; `lead_zero`, and
  `lead_window` for a resolver's call, whose next state is no boundary).
-/

namespace BeamcProofs.RouteB.Checker.EmptySteps

open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroPred (CallAt)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- **Only a call of a function pushes a frame.** -/
theorem frames_le_step {P : WProg World} {mabi : MachEv.Abi} {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') (nc : ¬ CallAt P s.func s.m.pc) :
    s'.frames.length ≤ s.frames.length := by
  cases h with
  | callFunc _ hop ht =>
    exact absurd ⟨by simp [MachEv.AbiTable.calleeAt, hop, ht], .inl ⟨_, _, hop⟩⟩ nc
  | callInd _ hop => exact absurd ⟨by simp [MachEv.AbiTable.calleeAt, hop], .inr ⟨_, _, hop⟩⟩ nc
  | ret _ _ hfr => rw [hfr]; exact Nat.le_succ _
  | xret _ _ _ hfr => rw [hfr]; exact Nat.le_succ _
  | rtCall _ _ _ hrow =>
    unfold MachEv.RowSat at hrow
    obtain ⟨hres, -⟩ := hrow
    split at hres
    · obtain ⟨-, -, hfr, -⟩ := hres
      exact Nat.le_of_eq (congrArg List.length hfr)
    · obtain ⟨-, -, hfr, -⟩ := hres
      exact Nat.le_of_eq (congrArg List.length hfr)
    · obtain ⟨-, hfr, -⟩ := hres
      rw [hfr]
      exact Nat.zero_le _
  | _ => exact Nat.le_refl _

section Arr
variable {P : WProg World} {st : Nat → MachEv.State World}

theorem arr_pos {k : Nat} (hc : Cut P st k) (hp : ¬ InProp P st k) (h : Arrived P st k) : 0 < arr P st k := by
  unfold arr
  by_cases hh : HandlerClobArr P st k
  · rw [if_pos ⟨hc, hp, hh⟩]; omega
  · rw [if_neg fun h' => hh h'.2.2, if_pos ⟨hc, hp, h⟩]; omega

theorem arr_handler_clob {i : Nat} (hc : Cut P st (i + 1)) (hp : ¬ InProp P st (i + 1))
    (h1 : HandlerClobAt P (st i))
    (ht : ∃ cond l, opOf P (st i) = some (.Jcc cond l) ∧ (st i).m.condition cond = some true)
    (h2 : Produced P (st i)) (hf : (st (i + 1)).frames.length ≤ (st i).frames.length) :
    arr P st (i + 1) = 2 :=
  if_pos ⟨hc, hp, i, rfl, h1, ht, h2, hf⟩

theorem arr_one {k : Nat} (hc : Cut P st k) (hp : ¬ InProp P st k) (h : Arrived P st k)
    (nh : ¬ HandlerClobArr P st k) : arr P st k = 1 := by
  unfold arr
  rw [if_neg fun h' => nh h'.2.2, if_pos ⟨hc, hp, h⟩]

/-- **After a producer call that is no jump of its own and enters no callee, the `End Edge` is left**: a `Jcc` to the
cut, taken, an op that falls into the cut's `Label`, a runtime call that returned before it. -/
theorem arr_of_call {mabi : MachEv.Abi} {i : Nat} {tr : Trace} (hc : Cut P st (i + 1)) (hp : ¬ InProp P st (i + 1))
    (hpr : Produced P (st i)) (hs : MachEvStep P.arch mabi P.prog P.tbl P.runtime (st i) tr (st (i + 1)))
    (nc : ¬ CallAt P (st i).func (st i).m.pc) (nj : ∀ l, opOf P (st i) ≠ some (.Jmp l))
    (nf : ∀ g, opOf P (st i) ≠ some (.TailJmpFunc g)) (nt : ∀ r, opOf P (st i) ≠ some (.TailJmpInd r))
    (nh : ¬ HandlerClobAt P (st i)) :
    arr P st (i + 1) = 1 :=
  arr_one hc hp (.inr (.inr (.inl ⟨i, rfl, hpr, nj, nf, nt, frames_le_step hs nc⟩)))
    (by
      rintro ⟨i', h', hcl, -⟩
      obtain rfl : i' = i := by omega
      exact nh hcl)

/-- The `Jcc` to a cut (not a `handler_jcc`, which has `arr = 2`). -/
theorem arr_jcc {mabi : MachEv.Abi} {i : Nat} {tr : Trace} {cond : beamc_core.mach.Cond} {l : Aeneas.Std.U32}
    (hc : Cut P st (i + 1)) (hp : ¬ InProp P st (i + 1)) (hpr : Produced P (st i))
    (hs : MachEvStep P.arch mabi P.prog P.tbl P.runtime (st i) tr (st (i + 1)))
    (hop : opOf P (st i) = some (.Jcc cond l)) (nh : ¬ HandlerClobAt P (st i)) : arr P st (i + 1) = 1 := by
  refine arr_of_call hc hp hpr hs ?_ (fun _ h => ?_) (fun _ h => ?_) (fun _ h => ?_) nh
  · rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases hop.symm.trans h
  all_goals cases hop.symm.trans h

/-- Back from a cold stub. -/
theorem arr_stub {k : Nat} (hc : Cut P st k) (hp : ¬ InProp P st k) (h : StubBack P st k)
    (nh : ¬ HandlerClobArr P st k) : arr P st k = 1 :=
  arr_one hc hp (.inl h) nh

/-- Past a resolver's call that entered no callee. -/
theorem arr_window {k : Nat} (hc : Cut P st k) (hp : ¬ InProp P st k) (h : PastWindow P st k)
    (nh : ¬ HandlerClobArr P st k) : arr P st k = 1 :=
  arr_one hc hp (.inr (.inl h)) nh

/-- **Where a callee returned.** -/
theorem arr_ret_pos {i : Nat} (hc : Cut P st (i + 1)) (hp : ¬ InProp P st (i + 1)) (he : AtEnd P (st i))
    (hf : (st (i + 1)).frames.length < (st i).frames.length) : 0 < arr P st (i + 1) :=
  arr_pos hc hp (.inr (.inr (.inr (.inl ⟨i, rfl, he, hf⟩))))

theorem arr_ret {i : Nat} (hc : Cut P st (i + 1)) (hp : ¬ InProp P st (i + 1)) (he : AtEnd P (st i))
    (hf : (st (i + 1)).frames.length < (st i).frames.length) (nh : ¬ HandlerClobArr P st (i + 1)) :
    arr P st (i + 1) = 1 :=
  arr_one hc hp (.inr (.inr (.inr (.inl ⟨i, rfl, he, hf⟩)))) nh

/-- **Over an absorbed op nothing is left**: the arriving path's `End Edge` is the macro step. -/
theorem arr_absorbed {i : Nat} (hs : ¬ StubBack P st (i + 1)) (hw : ¬ AfterWindow P st (i + 1))
    (hpr : ¬ Produced P (st i)) (he : ¬ AtEnd P (st i)) (nh : ¬ HandlerJump P (st i)) : arr P st (i + 1) = 0 := by
  unfold arr
  rw [if_neg, if_neg]
  · rintro ⟨-, -, h | h | ⟨i', h, h', -⟩ | ⟨i', h, h', -⟩ | ⟨i', h, h', -⟩⟩
    · exact hs h
    · exact hw h.1
    · obtain rfl : i' = i := by omega
      exact hpr h'
    · obtain rfl : i' = i := by omega
      exact he h'
    · obtain rfl : i' = i := by omega
      exact nh h'
  · rintro ⟨-, -, i', h, -, -, h', -⟩
    obtain rfl : i' = i := by omega
    exact hpr h'

/-- **A `LeadOp` is the next call**: its first step is empty. -/
theorem lead_one {len : Option Nat} {k i : Nat} (hp : ¬ InProp P st k) (hki : k ≤ i)
    (hi : BeamcProofs.Top.InLen len i) (nb : ∀ m, k < m → m ≤ i → ¬ B P st m) (hs : ¬ InStub P st i)
    (hw : ¬ InWindow P st i) (hl : LeadOp P (st i)) : lead P st len k = 1 :=
  if_pos ⟨hp, i, hki, hi, nb, hs, hw, hl⟩

/-- **The next call is no `LeadOp`**: none of its steps is empty. `i` is the call's op, `abs` the ops the run goes
over to it, and the call done is a boundary (`b_of_produced`, `b_of_end`). -/
theorem lead_zero {len : Option Nat} {k i : Nat} (hki : k ≤ i) (abs : ∀ m, k ≤ m → m < i → ¬ LeadOp P (st m))
    (hl : ¬ LeadOp P (st i)) (hb : B P st (i + 1)) : lead P st len k = 0 := by
  refine if_neg ?_
  rintro ⟨-, j, hkj, -, nb, -, -, hj⟩
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · exact abs j hkj h hj
  · exact hl hj
  · exact nb (i + 1) (by omega) (by omega) hb

/-- **The next call is a resolver's, and it returned**: no step of it is empty. The states inside its call are no
positions of the walk (`InWindow`), and the one past it is a boundary (`AfterWindow`). -/
theorem lead_window {len : Option Nat} {k i : Nat} (hki : k ≤ i) (abs : ∀ m, k ≤ m → m < i → ¬ LeadOp P (st m))
    (hr : Resolved P st i) : lead P st len k = 0 := by
  have hl : ¬ LeadOp P (st i) := by
    obtain ⟨c, hc, hcr⟩ := hr.1.1
    rintro (⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, e, -⟩) <;>
      (unfold opOf at e; simp [MachEv.AbiTable.calleeAt, e] at hc <;>
        (subst hc; rcases hcr with h | h | h <;> cases h))
  refine if_neg ?_
  rintro ⟨-, j, hkj, -, nb, -, nw, hj⟩
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · exact abs j hkj h hj
  · exact hl hj
  · by_cases ht : AtTailResolver P (st i)
    · by_cases h3 : j < i + 3
      · exact nw ⟨i, h, by omega, hr, fun _ => h3⟩
      · exact nb (i + 3) (by omega) (by omega) (.inr (.inr (.inl ⟨i, hr, .inr ⟨rfl, ht⟩⟩)))
    · by_cases h4 : j < i + 4
      · exact nw ⟨i, h, h4, hr, fun h' => absurd h' ht⟩
      · exact nb (i + 4) (by omega) (by omega) (.inr (.inr (.inl ⟨i, hr, .inl rfl⟩)))

/-- The ops the producer goes over without a step, `Label` and `Jmp`, are no `LeadOp` (`lead_zero`'s `abs`). -/
theorem not_leadOp_goto {s : MachEv.State World} {l : Aeneas.Std.U32}
    (h : opOf P s = some (.Label l) ∨ opOf P s = some (.Jmp l)) : ¬ LeadOp P s := by
  rintro (⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, e, -⟩) <;> rcases h with h | h <;> cases h.symm.trans e

/-- **A run that arrives with its `End Edge` left and then comes to a `LeadOp` has two empty steps.** -/
theorem E_two {len : Option Nat} {k : Nat} (ha : arr P st k = 1) (hl : lead P st len k = 1) : E P st len k = 2 := by
  unfold E
  omega

end Arr

end BeamcProofs.RouteB.Checker.EmptySteps
