import BeamcProofs.RouteB.Checker.MacroFacts

/-!
# The empty steps of a run (EMPTY-STEPS, COMPOSE-CUT-TRACE; LV, the counts with P4)

A walk step no machine op makes is an empty step of the boundary it is at (`MTrace.hop`). `Followed` takes their
number `E k` and the position `arr k` of the cut point as given; this file defines both from the run's states alone:
the traversal is defined with `E`, so `E` cannot be read off it. From the producer's calls (`segprod.rs` `one_op`; P4,
12-22), the calls that push more than one step:

* `GrowStack`, `CallRt Yield`, `CallRt GcAlloc` and a `Jcc` to a cold stub push `Float, Gc`; the machine moves at the
  `Gc`, so the `Float` is empty (`lead`). The op may lie behind absorbed ops: `lead k` looks up to the next boundary;
* a `Jcc` to a cut pushes `Branch, End Edge`, and one to a stub that comes back at a cut `Float, Gc, End Edge`: the
  machine is at the cut's `Label` when the `End Edge` is left. A cut `Label` the walk runs into pushes the `End Edge`
  itself, empty when the machine is at the `Label`. So a path that arrives at a cut has one step left there (`arr`),
  if the step that brought the machine to the `Label` was another walk step's. It was the `End Edge` itself after a
  `Jmp` to the cut, and when only absorbed ops lay between the last boundary and the `Label`;
* the tail resolver's three steps each move the machine. The non-tail resolver pushes its `Barrier` only: the producer
  goes over its `CmpRI`, `Jcc` and `CallInd` without a step (BIFCMP-ROW-TRUSTED (a), #2108), so past the window
  (`AfterWindow`) no step of it is left. Where its `CallInd` entered an export, the callee's path starts there
  (`PastWindow` is false). Every other call pushes one step.

The entry of a callee and the boot start a path: nothing arrives there. The unwinding relation has no empty steps.
-/

namespace BeamcProofs.RouteB.Checker.EmptySteps

open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.Sim

variable {World : Type}

/-- **The state is at an op whose call pushes a `Float` before its `Gc`.** -/
def LeadOp (P : WProg World) (s : MachEv.State World) : Prop :=
  (∃ n, opOf P s = some (.GrowStack n)) ∨ (∃ n, opOf P s = some (.CallRt .Yield n)) ∨
    (∃ n, opOf P s = some (.CallRt .GcAlloc n)) ∨ ∃ sb, AtStub P s sb

/-- **The call the run comes to from boundary `k`, before the next boundary, has an empty step first.** `len`: the
run's length, so that the position is one the run comes to. -/
def Leads (P : WProg World) (st : Nat → MachEv.State World) (len : Option Nat) (k : Nat) : Prop :=
  ¬ InProp P st k ∧ ∃ i, k ≤ i ∧ BeamcProofs.Top.InLen len i ∧ (∀ m, k < m → m ≤ i → ¬ B P st m) ∧
    ¬ InStub P st i ∧ ¬ InWindow P st i ∧ LeadOp P (st i)

/-- **A resolver's call is done at `k`, and its `CallInd` entered no callee**: the frames at `k` are no deeper than at
one of the four positions before it, which are the resolver's ops. -/
def PastWindow (P : WProg World) (st : Nat → MachEv.State World) (k : Nat) : Prop :=
  AfterWindow P st k ∧ ∃ i, i < k ∧ k ≤ i + 4 ∧ (st k).frames.length ≤ (st i).frames.length

/-- **The machine came to `k` by a walk step that is not the arriving path's `End Edge`**: back from a stub, a
resolver's call done, or past an op the producer pushed a step for, other than a `Jmp` (its step to a cut is the
`End Edge`), a tail jump or a call that entered its callee; or a callee returned, also by the `TailJmpInd` of its tail
resolver, whose call pushed its steps at the resolver (P4). -/
def Arrived (P : WProg World) (st : Nat → MachEv.State World) (k : Nat) : Prop :=
  StubBack P st k ∨ PastWindow P st k ∨ (∃ i, k = i + 1 ∧ Produced P (st i) ∧
    (∀ l, opOf P (st i) ≠ some (.Jmp l)) ∧ (∀ g, opOf P (st i) ≠ some (.TailJmpFunc g)) ∧
    (∀ r, opOf P (st i) ≠ some (.TailJmpInd r)) ∧ (st (i + 1)).frames.length ≤ (st i).frames.length) ∨
  (∃ i, k = i + 1 ∧ AtEnd P (st i) ∧ (st (i + 1)).frames.length < (st i).frames.length) ∨
  (∃ i, k = i + 1 ∧ HandlerJump P (st i) ∧ (st (i + 1)).frames.length ≤ (st i).frames.length) ∨
  HandlerChk P st k

/-- **The state is at a `handler_jcc` `Jcc`** (`pos - 5` is a `CallRt ApplyMfa` with `resolver_handler_call_at = ok true`):
its taken branch to a cut pushes `Float [Reg cret := NONE]` before `End Edge` (`segprod.rs:3165`). -/
def HandlerClobAt (P : WProg World) (s : MachEv.State World) : Prop :=
  (∃ cond l, opOf P s = some (.Jcc cond l) ∧
    BeamcCore.CertCheck.mach_verify.segprod.stub_at (P.W s.func).p0 (P.W s.func).mf l = .ok none) ∧
  5 ≤ s.m.pc ∧
  ∃ q : Aeneas.Std.Usize, q.val = s.m.pc - 5 ∧
    (∃ n, (P.W s.func).mf.ops.val[q.val]? = some (.CallRt .ApplyMfa n)) ∧
    BeamcCore.CertCheck.mach_verify.segprod.resolver_handler_call_at (P.W s.func).p0 (P.W s.func).mf q = .ok true

/-- **The machine came to `k` by a `handler_jcc` taken jump**: `Branch -> Float [cret := NONE] -> End Edge`,
so two empty steps (`Float`, then `End Edge`) are left at the cut point `k`. -/
def HandlerClobArr (P : WProg World) (st : Nat → MachEv.State World) (k : Nat) : Prop :=
  ∃ i, k = i + 1 ∧ HandlerClobAt P (st i) ∧
    (∃ cond l, opOf P (st i) = some (.Jcc cond l) ∧ (st i).m.condition cond = some true) ∧
    Produced P (st i) ∧ (st (i + 1)).frames.length ≤ (st i).frames.length

open Classical in
/-- The empty steps of the next call. -/
noncomputable def lead (P : WProg World) (st : Nat → MachEv.State World) (len : Option Nat) (k : Nat) : Nat :=
  if Leads P st len k then 1 else 0

open Classical in
/-- **The empty steps at `k` of the path that arrives there**: its `End Edge`, at a cut point (and the
preceding `Float [cret := NONE]` clobber after a taken `handler_jcc`). -/
noncomputable def arr (P : WProg World) (st : Nat → MachEv.State World) (k : Nat) : Nat :=
  if Cut P st k ∧ ¬ InProp P st k ∧ HandlerClobArr P st k then 2
  else if Cut P st k ∧ ¬ InProp P st k ∧ Arrived P st k then 1 else 0

/-- **The empty steps at boundary `k`.** -/
noncomputable def E (P : WProg World) (st : Nat → MachEv.State World) (len : Option Nat) (k : Nat) : Nat :=
  arr P st k + lead P st len k

/-- **The cut points of a run, as positions.** -/
def CutAt (P : WProg World) (st : Nat → MachEv.State World) (x : Nat × Nat) : Prop :=
  Cut P st x.1 ∧ x.2 = arr P st x.1

/-- `Followed.cutB`. -/
theorem cutB {P : WProg World} {st : Nat → MachEv.State World} {len : Option Nat} (x : Nat × Nat) (h : CutAt P st x) :
    B P st x.1 ∧ x.2 ≤ E P st len x.1 :=
  ⟨cut_sub h.1, by rw [h.2]; exact Nat.le_add_right _ _⟩

/-- Nothing arrives at position `0`. -/
theorem arr_zero (P : WProg World) (st : Nat → MachEv.State World) : arr P st 0 = 0 := by
  unfold arr
  rw [if_neg, if_neg]
  · rintro ⟨-, -, ⟨i, _, h, -⟩ | ⟨-, i, h, -⟩ | ⟨i, h, -⟩ | ⟨i, h, -⟩⟩ <;> omega
  · rintro ⟨-, -, i, h, -⟩; omega

/-- `Followed.cut0`, for a run that starts at a cut point (`MacroBounds.cut_zero`). -/
theorem cut0 {P : WProg World} {st : Nat → MachEv.State World} (h : Cut P st 0) : CutAt P st (0, 0) :=
  ⟨h, (arr_zero P st).symm⟩

/-- `arr k` counts only at a cut point. -/
theorem arr_off {P : WProg World} {st : Nat → MachEv.State World} {k : Nat} (h : ¬ Cut P st k) : arr P st k = 0 := by
  unfold arr
  rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.1]

/-- **In propagation code there is no empty step.** -/
theorem E_prop {P : WProg World} {st : Nat → MachEv.State World} {len : Option Nat} {k : Nat} (h : InProp P st k) :
    E P st len k = 0 := by
  have h1 : arr P st k = 0 := by
    unfold arr
    rw [if_neg fun h' => h'.2.1 h, if_neg fun h' => h'.2.1 h]
  have h2 : lead P st len k = 0 := if_neg fun h' => h'.1 h
  unfold E
  omega

/-- **Where a callee is entered nothing arrives**: the step pushed a frame, at no stub, and the run is past no resolver
(`EmptyCall.cutAt_entered`), or past one whose `CallInd` entered the callee (`pastWindow_enter`). -/
theorem arr_enter {P : WProg World} {st : Nat → MachEv.State World} {i : Nat} (hs : ¬ StubBack P st (i + 1))
    (hw : ¬ PastWindow P st (i + 1)) (hf : (st i).frames.length < (st (i + 1)).frames.length) :
    arr P st (i + 1) = 0 := by
  unfold arr
  rw [if_neg, if_neg]
  · rintro ⟨-, -, h | h | ⟨i', h, -, -, -, -, hle⟩ | ⟨i', h, -, hle⟩ | ⟨i', h, -, hle⟩⟩
    · exact hs h
    · exact hw h
    · obtain rfl : i' = i := by omega
      omega
    · obtain rfl : i' = i := by omega
      omega
    · obtain rfl : i' = i := by omega
      omega
  · rintro ⟨-, -, i', h, -, -, hle⟩
    obtain rfl : i' = i := by omega
    omega

/-- **Where a resolver's `CallInd` entered an export the call is not done**: the frames are deeper than at each of its
ops. -/
theorem pastWindow_enter {P : WProg World} {st : Nat → MachEv.State World} {k : Nat}
    (hf : ∀ i, i < k → k ≤ i + 4 → (st i).frames.length < (st k).frames.length) : ¬ PastWindow P st k := by
  rintro ⟨-, i, h1, h2, h3⟩
  have := hf i h1 h2
  omega

/-- **After a `Jmp` nothing is left of the arriving path**, but where the `Jmp` brings the run back from a stub. -/
theorem arr_jmp {P : WProg World} {st : Nat → MachEv.State World} {i : Nat} {l : Aeneas.Std.U32}
    (hs : ¬ StubBack P st (i + 1)) (hw : ¬ AfterWindow P st (i + 1)) (hop : opOf P (st i) = some (.Jmp l)) :
    arr P st (i + 1) = 0 := by
  unfold arr
  rw [if_neg, if_neg]
  · rintro ⟨-, -, h | h | ⟨i', h, -, hj, -⟩ | ⟨i', h, ⟨op, ho, he⟩, -⟩ | ⟨i', h, ⟨_, _, _, _, _, _, _, ho, -⟩, -⟩⟩
    · exact hs h
    · exact hw h.1
    · obtain rfl : i' = i := by omega
      exact hj l hop
    · obtain rfl : i' = i := by omega
      obtain rfl : op = .Jmp l := Option.some.inj (ho.symm.trans hop)
      simp [EndOp] at he
    · obtain rfl : i' = i := by omega
      rw [hop] at ho
      simp at ho
  · rintro ⟨-, -, i', h, hhj, -⟩
    obtain ⟨⟨_, _, ho, -⟩, -⟩ := hhj
    obtain rfl : i' = i := by omega
    rw [hop] at ho
    exact absurd ho (by simp)

/-- **`FollowedAt`** of a run followed at these boundaries, cut points and propagation codes. -/
theorem followedAt {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
    {σ0 : BeamcProofs.Spec.FullMachine.State World}
    {τ : BeamcProofs.Top.Traj (BeamcProofs.RouteB.Checker.CutWholeRuns.edgeW P mabi) s0}
    {F : BeamcProofs.RouteB.Checker.CutWholeRuns.Followed P mabi σ0 τ}
    (hB : F.B = B P τ.st) (hC : F.Cut = CutAt P τ.st) (hU : F.U = Raising P τ.st)
    (held : ∀ ks σs σt, F.Stack ks σs σt →
      BeamcProofs.CertCheck.CaughtPos.Held P.arch mabi P.prog P.code σs σt) :
    MacroFacts.FollowedAt F :=
  ⟨hB, ⟨arr P τ.st, hC⟩, hU, held⟩

end BeamcProofs.RouteB.Checker.EmptySteps
