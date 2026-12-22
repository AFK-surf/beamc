import BeamcProofs.Sim.MachEvFrameChain
import BeamcProofs.Sim.F0.Hop

/-! # CUT-P-DEAD from the guard (LV)

`Top/ComposeX86Narrow.MachSimAtBoot`'s last conjunct asks that a machine state with no step, no end
and no permitted middle stop (`MidStop`) is matched by a stuck source. The guard the same hop owes at
every state it relates (`LiveGuard`, part of CUT-P-GUARD's) already excludes almost all of them, at any state,
between two walk boundaries too, with no relation to the source:

* a running state off the runtime calls steps (`CanStep`);
* a returned state ends (`LandingVal`: its result is represented, or its exception is recorded);
* a running state at a runtime call satisfies `CallSiteOk`: a row that may exhaust is a `Halts`.

What is left (`dead_cases`) is a `fault` state, which only a `Trap` op makes (`fault_pred`), or a
runtime call whose row never exhausts and has no outcome. In the concrete table every modeled row may
exhaust, and the unmodeled one has an empty domain, which the guard's `PreHere` excludes
(`no_rowless`). So `not_dead` concludes that no reachable state is dead from the guard and one named
premise on the reachable states, `noTrap` (**DEAD-NO-TRAP**): no reachable running state is at a
`Trap`.
-/

namespace BeamcProofs.RouteB.Checker.CutDead

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Top
open BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0 (MidStop)

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable W} {runtime : Runtime W}

/-- **What of the guard rules out a dead state**: the call-site condition, progress off the runtime
calls, a representable result, and the called row's domain. `GuardLC` has all four (`ofLC`); a
guard that allows an indirect call (K2's cut guard: no `NoIndirect`) has them too. -/
structure LiveGuard (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) (s : MachEv.State W) : Prop where
  site : ∀ c, tbl.calleeAt prog s.func s.m.pc = some c → CallSiteOk arch abi prog (tbl.row c) c s
  canStep : CanStep arch abi prog tbl s
  landing : LandingVal arch abi prog s
  pre : PreHere arch abi prog tbl s

theorem LiveGuard.ofLC {rows : Nat → Option (Nat × List FLoc)} {s : MachEv.State W}
    (g : GuardLC arch abi prog tbl rows s) : LiveGuard arch abi prog tbl s :=
  ⟨g.1.1.1, g.1.1.2.2.2.1, g.1.2, g.2.2.1⟩

/-- **A dead state under the guard** is a fault, or at a runtime call that cannot exhaust and whose
row has no outcome. -/
theorem dead_cases {s : MachEv.State W} (g : LiveGuard arch abi prog tbl s)
    (noStep : ¬ ∃ tr s', MachEvStep arch abi prog tbl runtime s tr s')
    (noEnd : ¬ ∃ last final, MachEv.Ends arch abi prog tbl s last final)
    (noStop : ¬ MidStop arch abi prog tbl s) :
    s.outcome = .fault ∨
      ∃ c, s.outcome = .running ∧ tbl.calleeAt prog s.func s.m.pc = some c ∧
        CallSiteOk arch abi prog (tbl.row c) c s ∧ (tbl.row c).mayExhaust = false ∧
        ∀ tr s', ¬ RowSat arch abi prog runtime tbl.signals (tbl.row c) s tr s' := by
  obtain ⟨site, canStep, landing, -⟩ := g
  cases ho : s.outcome with
  | fault => exact .inl rfl
  | running =>
    right
    cases hc : tbl.calleeAt prog s.func s.m.pc with
    | none => exact absurd (canStep ho hc runtime) noStep
    | some c =>
      have hs := site c hc
      refine ⟨c, rfl, rfl, hs, ?_, fun tr s' hr => noStep ⟨tr, s', .rtCall ho hc hs hr⟩⟩
      cases he : (tbl.row c).mayExhaust with
      | false => rfl
      | true => exact absurd (.inl ⟨ho, c, hc, hs, he⟩) noStop
  | returned w =>
    exfalso
    cases hp : s.proc.pendingExit with
    | some r => exact noEnd ⟨_, _, .pendingAtReturn ho hp⟩
    | none =>
      obtain ⟨hv, hx⟩ := landing w ho hp
      by_cases hw : w = theNonValue
      · subst hw
        by_cases hcl : ctxWord abi s .excClass = 0
        · exact noEnd ⟨_, _, .nonValueNormal ho hp hcl⟩
        · obtain ⟨e, he⟩ := hx rfl hcl
          exact noEnd ⟨_, _, .uncaught ho hp hcl he⟩
      · obtain ⟨v, hv⟩ := hv hw
        exact noEnd ⟨_, _, .returned ho hp hv⟩

/-- **Only a `Trap` makes a fault.** -/
theorem step_fault {s s' : MachEv.State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (hf : s'.outcome = .fault) :
    s.outcome = .running ∧ prog.opAt s.func s.m.pc = some .Trap := by
  cases h with
  | trap hr ht => exact ⟨hr, ht⟩
  | rtCall hr hc hs hrow =>
    have : s'.outcome = .running := hrow.2.1
    rw [this] at hf; cases hf
  | _ => simp_all

/-- A path from a state that is no fault to a fault passes a running state at a `Trap`. -/
theorem fault_pred {k : Nat} {tr : Trace} {s t : MachEv.State W}
    (path : RelSeg (MachEvStep arch abi prog tbl runtime) s k tr t) :
    s.outcome ≠ .fault → t.outcome = .fault →
      ∃ k' tr' u, RelSeg (MachEvStep arch abi prog tbl runtime) s k' tr' u ∧
        u.outcome = .running ∧ prog.opAt u.func u.m.pc = some .Trap := by
  induction path with
  | nil m => exact fun hn hf => absurd hf hn
  | cons step rest ih =>
    intro hn hf
    rename_i a b _ _ _ _
    by_cases hm : b.outcome = .fault
    · obtain ⟨hr, ht⟩ := step_fault step hm
      exact ⟨0, [], a, .nil a, hr, ht⟩
    · obtain ⟨k', tr', u, hp, hu⟩ := ih hm hf
      exact ⟨_, _, u, .cons step hp, hu⟩

/-- A row of the concrete table that cannot exhaust is the unmodeled one. -/
theorem rowOf_noExhaust {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {o : Option RtEntry}
    (h : (rowOf arch unpack exportOf o).mayExhaust = false) :
    (rowOf arch unpack exportOf o).sem = .unmodeled := by
  unfold rowOf at h ⊢
  repeat' split at h
  all_goals first
    | rfl
    | (simp [osBodyRow] at h; done)
    | (simp_all [osBodyRow, unmodeledRow]; done)

/-- **No runtime call under the guard is at a row without an exhaustion** (`PreHere`: the unmodeled
row's domain is empty). -/
theorem no_rowless {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s : MachEv.State W} {c : Callee}
    (pre : PreHere arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s)
    (hr : s.outcome = .running)
    (hc : (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func s.m.pc = some c) :
    ((abiTable (W := W) arch thunkOf unpack exportOf).row c).mayExhaust = true := by
  cases he : ((abiTable (W := W) arch thunkOf unpack exportOf).row c).mayExhaust with
  | true => rfl
  | false =>
    exfalso
    cases hf : prog.funcs[s.func]? with
    | none => simp [AbiTable.calleeAt, Prog.opAt, hf] at hc
    | some ops =>
      have hop : prog.opAt s.func s.m.pc = ops[s.m.pc]? := by simp [Prog.opAt, hf]
      have hn : nextNonLabel ops s.m.pc = s.m.pc := by
        cases ho : ops[s.m.pc]? with
        | none => simp [AbiTable.calleeAt, hop, ho] at hc
        | some op =>
          refine nextNonLabel_of_not_label ho fun l hl => ?_
          subst hl
          simp [AbiTable.calleeAt, hop, ho] at hc
      have hp := pre hr ops hf c (by rw [hn]; exact hc)
      have hs : ((abiTable (W := W) arch thunkOf unpack exportOf).row c).sem = .unmodeled :=
        rowOf_noExhaust he
      rw [hs] at hp
      exact hp

/-- **No reachable state is dead** (CUT-P-DEAD, for every state of a run, walk boundary or not):
from the guard at the reachable states (CUT-P-GUARD: `LiveGuard`) and
`noTrap`. -/
theorem not_dead {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s0 : MachEv.State W}
    (h0 : s0.outcome ≠ .fault)
    (guard : ∀ k tr t, RelSeg (MachEvStep arch abi prog
        (abiTable (W := W) arch thunkOf unpack exportOf) runtime) s0 k tr t →
      LiveGuard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) t)
    (noTrap : ∀ k tr t, RelSeg (MachEvStep arch abi prog
        (abiTable (W := W) arch thunkOf unpack exportOf) runtime) s0 k tr t →
      t.outcome = .running → prog.opAt t.func t.m.pc ≠ some .Trap)
    {k : Nat} {tr : Trace} {t : MachEv.State W}
    (path : RelSeg (MachEvStep arch abi prog
      (abiTable (W := W) arch thunkOf unpack exportOf) runtime) s0 k tr t) :
    (∃ tr' t', MachEvStep arch abi prog
        (abiTable (W := W) arch thunkOf unpack exportOf) runtime t tr' t') ∨
      (∃ last final, MachEv.Ends arch abi prog
        (abiTable (W := W) arch thunkOf unpack exportOf) t last final) ∨
      MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) t := by
  by_contra hd
  simp only [not_or] at hd
  obtain ⟨noStep, noEnd, noStop⟩ := hd
  have g := guard k tr t path
  rcases dead_cases g noStep noEnd noStop with hf | ⟨c, hr, hc, -, he, -⟩
  · obtain ⟨k', tr', u, hp, hu, ht⟩ := fault_pred path h0 hf
    exact noTrap k' tr' u hp hu ht
  · rw [no_rowless g.pre hr hc] at he
    cases he

end BeamcProofs.RouteB.Checker.CutDead
