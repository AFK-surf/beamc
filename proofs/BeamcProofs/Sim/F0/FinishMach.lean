/-
# F0 templates: `MachEv` instances that finish

The `MachEv` side of `Flight` (`Refine/TemplateFlight.lean`), from what the template lemmas give:

* `MFlight.ofRun`: a determined run (`Run`, every step the only one, `Sim/F0/Det.lean`) without
  events before an in-flight state;
* `MFlight.ofRunDone`: a nonempty determined run whose last step completes the instance;
* `MFlight.atCall`: a runtime call, for every post-state its row allows (`step_call`: at a runtime
  call site every step satisfies the row), at a higher rank in the first component;
* `MFlight.atEnter`: a nonzero `FrameEnter`, for every post-state (`step_enter`);
* `MFlight.terminal`: a state that has stopped running, whose ends the source matches;
* `pendingExit` is kept by every step of the concrete table (`step_pendingExit`): the table admits
  no exit signal, so no runtime call ends in `Ends.exited` from a boundary.
-/
import BeamcProofs.Refine.TemplateFlight
import BeamcProofs.Sim.F0.Moves

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine BeamcProofs.Top MachEv
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseInternalEvents eraseInternalEvents_append)

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W} {S : Type} {low : StepFn S} {R : MachEv.State W → S → Prop}
  {stop : MachEv.State W → Prop}

/-- **The called row's domain at a runtime call** (`RowSem.pre`, `THUNK-RETURN-ROWPRE`): at a running
state whose op is a runtime call, the state meets the row's `pre`. Every step from a call state gives
it (`preAt_of_step`: `RowSat` → `RowSem.holds` → `RowSem.pre_of_holds`); a call the hop stops at
(`Halts`, no step) gets it from its template (`MFlight.atCall`'s `pre`). `PreHere` (the op past
`Label`s) follows on the related states (`NarrowGLC`). -/
def PreAt (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (s : MachEv.State W) : Prop :=
  s.outcome = .running → ∀ c, tbl.calleeAt prog s.func s.m.pc = some c →
    (tbl.row c).sem.pre arch abi prog s

/-- `PreAt` at a state at no runtime call. -/
theorem preAt_of_none {s : MachEv.State W} (h : tbl.calleeAt prog s.func s.m.pc = none) :
    PreAt arch abi prog tbl s := fun _ c hc => by rw [h] at hc; cases hc

/-- `PreAt` at a state that does not run. -/
theorem preAt_of_stopped {s : MachEv.State W} (h : s.outcome ≠ .running) :
    PreAt arch abi prog tbl s := fun r => (h r).elim

/-- `Flight` over `MachEv`, with the call-site guard, `WKAt` (what the next edge writes may be
written), the stack chain and the called row's domain (`PreAt`) as the invariant of in-flight
states. -/
abbrev MFlight (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W)
    (low : StepFn S) (R : MachEv.State W → S → Prop) (stop : MachEv.State W → Prop) :
    Nat × Nat → MachEv.State W → S → Trace → Prop :=
  Flight (MachEvStep arch abi prog tbl runtime) (MachEv.Ends arch abi prog tbl) low R stop
    (fun u => MachEv.Guard arch abi prog tbl u ∧ WKAt arch abi prog u ∧ ChainHereF arch prog tbl u ∧
      PreAt arch abi prog tbl u)

/-! ## Facts about single steps -/

/-- Every step starts from a running state. -/
theorem _root_.BeamcProofs.Sim.MachEvStep.running' {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s') : s.outcome = .running := by
  cases e <;> assumption

/-- A running state with no pending exit does not end where no runtime call may exit. -/
theorem noEnd_running {s : MachEv.State W} (running : s.outcome = .running)
    (noExit : s.proc.pendingExit = none) {out : Trace} {fin : Final} :
    ¬ MachEv.Ends arch abi prog tbl s out fin := by
  intro e
  cases e with
  | pendingAtReturn ho => rw [running] at ho; cases ho
  | returned ho => rw [running] at ho; cases ho
  | uncaught ho => rw [running] at ho; cases ho
  | nonValueNormal ho => rw [running] at ho; cases ho
  | exited _ _ _ _ hex =>
    obtain ⟨r, hr, -⟩ := hex
    rw [noExit] at hr; cases hr

theorem calleeAt_of_op {s : MachEv.State W} {op : mach.MachOp}
    (hop : prog.opAt s.func s.m.pc = some op)
    (notCall : ∀ sym x, op ≠ .CallRt sym x) (notGrow : ∀ x, op ≠ .GrowStack x)
    (notFunc : ∀ g x, op ≠ .CallFunc g x) : tbl.calleeAt prog s.func s.m.pc = none := by
  unfold AbiTable.calleeAt
  rw [hop]
  cases op with
  | CallRt sym x => exact absurd rfl (notCall sym x)
  | GrowStack x => exact absurd rfl (notGrow x)
  | CallFunc g x => exact absurd rfl (notFunc g x)
  | _ => rfl

/-- **At a runtime call site every step is the call**: under `CallSiteOk`, satisfying the row. -/
theorem step_call' {s : MachEv.State W} {c : Callee}
    (hc : tbl.calleeAt prog s.func s.m.pc = some c) {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    CallSiteOk arch abi prog (tbl.row c) c s ∧
      RowSat arch abi prog runtime tbl.signals (tbl.row c) s tr s' := by
  have noneOf : ∀ {op : mach.MachOp}, prog.opAt s.func s.m.pc = some op →
      (∀ sym x, op ≠ .CallRt sym x) → (∀ x, op ≠ .GrowStack x) → (∀ g x, op ≠ .CallFunc g x) →
      False := fun hop a b d => by
    rw [calleeAt_of_op hop a b d] at hc; cases hc
  cases e with
  | localOp _ hops h =>
    exfalso
    unfold AbiTable.calleeAt at hc
    split at hc
    · rename_i hop; exact opAt_nonLocal hops h hop trivial
    · rename_i hop; exact opAt_nonLocal hops h hop trivial
    · rename_i hop; exact opAt_nonLocal hops h hop trivial
    · cases hc
  | rtCall _ hc' site sat => rw [hc] at hc'; cases hc'; exact ⟨site, sat⟩
  | callFunc _ hop hth =>
    unfold AbiTable.calleeAt at hc
    rw [hop] at hc
    simp [hth] at hc
  | callInd _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | callXret _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | ret _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | retTop _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | tailFunc _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | tailInd _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | xret _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | xretTop _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | frameNop _ hop =>
    rcases hop with hop | hop <;> exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | frameEnter _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | frameExit _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | trap _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim
  | jumpTable _ hop => exact (noneOf hop (by simp) (by simp) (by simp)).elim

theorem step_call {s : MachEv.State W} {c : Callee}
    (hc : tbl.calleeAt prog s.func s.m.pc = some c) {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    RowSat arch abi prog runtime tbl.signals (tbl.row c) s tr s' :=
  (step_call' hc e).2

/-- `WriteKeptAt` holds at an op that writes no memory. -/
theorem writeKeptAt_of_op {s : MachEv.State W} {ops : List mach.MachOp} {j : Nat}
    {op : mach.MachOp} (h : ops[j]? = some op) (ns : ∀ r b off, op ≠ .Store r b off)
    (nd : ∀ rem, op ≠ .DivRem rem) : MachEv.WriteKeptAt abi s ops j :=
  ⟨fun r b off hst => (by rw [hst] at h; cases h; exact (ns r b off rfl).elim),
   fun rem hst => (by rw [hst] at h; cases h; exact (nd rem rfl).elim)⟩

/-- `WriteKeptAt` holds past the end of the code. -/
theorem writeKeptAt_none {s : MachEv.State W} {ops : List mach.MachOp} {j : Nat}
    (h : ops[j]? = none) : MachEv.WriteKeptAt abi s ops j :=
  ⟨fun r b off hst => (by rw [hst] at h; cases h), fun rem hst => (by rw [hst] at h; cases h)⟩

/-- Past the end of the code, `nextNonLabel` is the pc. -/
theorem nextNonLabel_none {ops : List mach.MachOp} {pc : Nat} (h : ops[pc]? = none) :
    nextNonLabel ops pc = pc := by
  have : ¬ pc < ops.length := fun lt => by rw [List.getElem?_eq_getElem lt] at h; cases h
  rw [nextNonLabel]; simp only [this, ↓reduceDIte]

/-- At an op that is neither a `Label` nor writes memory, `StoreKept` holds. -/
theorem storeKept_of_op {s : MachEv.State W} {op : mach.MachOp}
    (hop : prog.opAt s.func s.m.pc = some op) (nl : ∀ l, op ≠ .Label l)
    (ns : ∀ r b off, op ≠ .Store r b off) (nd : ∀ rem, op ≠ .DivRem rem) :
    MachEv.StoreKept abi prog s := by
  intro ops hops
  have h : ops[s.m.pc]? = some op := by
    simpa only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] using hop
  rw [nextNonLabel_of_not_label h nl]
  exact writeKeptAt_of_op h ns nd

/-- At a runtime call site, `StoreKept` holds. -/
theorem storeKept_of_callee {s : MachEv.State W} {c : Callee}
    (hc : tbl.calleeAt prog s.func s.m.pc = some c) : MachEv.StoreKept abi prog s := by
  intro ops hops
  have at' : ∀ {op}, ops[s.m.pc]? = some op → prog.opAt s.func s.m.pc = some op := fun h => by
    simp only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some]; exact h
  rcases h : ops[s.m.pc]? with _ | op
  · rw [nextNonLabel_none h]; exact writeKeptAt_none h
  · have notNone : ∀ {op'}, prog.opAt s.func s.m.pc = some op' → (∀ sym x, op' ≠ .CallRt sym x) →
        (∀ x, op' ≠ .GrowStack x) → (∀ g x, op' ≠ .CallFunc g x) → False := fun hop a b c' => by
      rw [calleeAt_of_op (tbl := tbl) hop a b c'] at hc; cases hc
    have nl : ∀ l, op ≠ .Label l := fun l heq => by
      subst heq; exact notNone (at' h) (by simp) (by simp) (by simp)
    rw [nextNonLabel_of_not_label h nl]
    exact writeKeptAt_of_op h
      (fun r b off heq => by subst heq; exact notNone (at' h) (by simp) (by simp) (by simp))
      (fun rem heq => by subst heq; exact notNone (at' h) (by simp) (by simp) (by simp))

/-- At an op that neither is a `Label` nor returns, `RetKept` holds. -/
theorem retKept_of_op {s : MachEv.State W} {op : mach.MachOp}
    (hop : prog.opAt s.func s.m.pc = some op) (nl : ∀ l, op ≠ .Label l) (nr : op ≠ .Ret)
    (nt : ∀ r, op ≠ .TailJmpInd r) : MachEv.RetKept arch prog s := by
  intro ops hops _ hret
  have h : ops[s.m.pc]? = some op := by
    simpa only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] using hop
  rw [nextNonLabel_of_not_label h nl, h] at hret
  rcases hret with hr | ⟨r, hr, -⟩
  · cases hr; exact (nr rfl).elim
  · cases hr; exact (nt r rfl).elim

/-- At a runtime call site, `RetKept` holds. -/
theorem retKept_of_callee {s : MachEv.State W} {c : Callee}
    (hc : tbl.calleeAt prog s.func s.m.pc = some c) : MachEv.RetKept arch prog s := by
  intro ops hops _ hret
  have at' : ∀ {op}, ops[s.m.pc]? = some op → prog.opAt s.func s.m.pc = some op := fun h => by
    simp only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some]; exact h
  have notNone : ∀ {op'}, prog.opAt s.func s.m.pc = some op' → (∀ sym x, op' ≠ .CallRt sym x) →
      (∀ x, op' ≠ .GrowStack x) → (∀ g x, op' ≠ .CallFunc g x) → False := fun hop a b c' => by
    rw [calleeAt_of_op (tbl := tbl) hop a b c'] at hc; cases hc
  rcases h : ops[s.m.pc]? with _ | op
  · rw [nextNonLabel_none h, h] at hret
    rcases hret with hr | ⟨r, hr, -⟩ <;> cases hr
  · have nl : ∀ l, op ≠ .Label l := fun l heq => by
      subst heq; exact notNone (at' h) (by simp) (by simp) (by simp)
    rw [nextNonLabel_of_not_label h nl, h] at hret
    rcases hret with hr | ⟨r, hr, -⟩
    · cases hr; exact (notNone (at' h) (by simp) (by simp) (by simp)).elim
    · cases hr; exact (notNone (at' h) (by simp) (by simp) (by simp)).elim

/-- The step of a `Store`. -/
theorem machStep_store_eq {ops : List mach.MachOp} {m m' : MState} {r b : Std.U8} {off : Std.I32}
    (h : MachStep ops m m') (hs : ops[m.pc]? = some (.Store r b off)) :
    m' = (m.store64 r.val b.val off).adv := by
  cases h <;> simp_all

/-- The step of a `DivRem`. -/
theorem machStep_divRem_eq {ops : List mach.MachOp} {m m' : MState} {rem : Bool}
    (h : MachStep ops m m') (hs : ops[m.pc]? = some (.DivRem rem)) :
    m' = (m.divRem rem).adv := by
  cases h <;> simp_all

/-- A state with an edge, at an op that writes memory: the edge is that op's `localOp`. -/
theorem localOp_of_write {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W} {op : mach.MachOp}
    (e : MachEvStep arch abi prog tbl runtime s tr s') (hst : prog.opAt s.func s.m.pc = some op)
    (hw : (∃ r b off, op = .Store r b off) ∨ ∃ rem, op = .DivRem rem) :
    ∃ ops m', prog.funcs[s.func]? = some ops ∧ ops[s.m.pc]? = some op ∧ MachStep ops s.m m' ∧
      HeapLimitKept abi s m' := by
  have hc : tbl.calleeAt prog s.func s.m.pc = none := by
    rcases hw with ⟨r, b, off, rfl⟩ | ⟨rem, rfl⟩ <;>
      exact calleeAt_of_op hst (by simp) (by simp) (by simp)
  have other : ∀ {op' : mach.MachOp}, prog.opAt s.func s.m.pc = some op' →
      (∀ r b off, op' ≠ .Store r b off) → (∀ rem, op' ≠ .DivRem rem) → False := fun hop ns nd => by
    rw [hst] at hop; cases hop
    rcases hw with ⟨r, b, off, rfl⟩ | ⟨rem, rfl⟩
    · exact ns r b off rfl
    · exact nd rem rfl
  cases e with
  | @localOp ops m' _ hops step kept =>
    refine ⟨ops, m', hops, ?_, step, kept⟩
    simpa only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] using hst
  | rtCall _ hc' => rw [hc] at hc'; cases hc'
  | callFunc _ hop => exact (other hop (by simp) (by simp)).elim
  | callInd _ hop => exact (other hop (by simp) (by simp)).elim
  | callXret _ hop => exact (other hop (by simp) (by simp)).elim
  | ret _ hop => exact (other hop (by simp) (by simp)).elim
  | retTop _ hop => exact (other hop (by simp) (by simp)).elim
  | tailFunc _ hop => exact (other hop (by simp) (by simp)).elim
  | tailInd _ hop => exact (other hop (by simp) (by simp)).elim
  | xret _ hop => exact (other hop (by simp) (by simp)).elim
  | xretTop _ hop => exact (other hop (by simp) (by simp)).elim
  | frameNop _ hop => rcases hop with hop | hop <;> exact (other hop (by simp) (by simp)).elim
  | frameEnter _ hop => exact (other hop (by simp) (by simp)).elim
  | frameExit _ hop => exact (other hop (by simp) (by simp)).elim
  | trap _ hop => exact (other hop (by simp) (by simp)).elim
  | jumpTable _ hop => exact (other hop (by simp) (by simp)).elim

/-- The step of a `Label`. -/
theorem machStep_label_eq {ops : List mach.MachOp} {m m' : MState} {l : Std.U32}
    (h : MachStep ops m m') (hs : ops[m.pc]? = some (.Label l)) : m' = m.adv := by
  cases h <;> simp_all

/-- A state with an edge at a `Label`: the edge is the label's `localOp`. -/
theorem step_of_label {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W} {l : Std.U32}
    (e : MachEvStep arch abi prog tbl runtime s tr s') (hst : prog.opAt s.func s.m.pc = some (.Label l)) :
    s' = { s with m := s.m.adv } := by
  have hc : tbl.calleeAt prog s.func s.m.pc = none := calleeAt_of_op hst (by simp) (by simp) (by simp)
  have other : ∀ {op' : mach.MachOp}, prog.opAt s.func s.m.pc = some op' →
      (∀ l', op' ≠ .Label l') → False := fun hop nl => by
    rw [hst] at hop; cases hop; exact nl l rfl
  cases e with
  | @localOp ops m' _ hops step _ =>
    have hs : ops[s.m.pc]? = some (.Label l) := by
      simpa only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] using hst
    rw [machStep_label_eq step hs]
  | rtCall _ hc' => rw [hc] at hc'; cases hc'
  | callFunc _ hop => exact (other hop (by simp)).elim
  | callInd _ hop => exact (other hop (by simp)).elim
  | callXret _ hop => exact (other hop (by simp)).elim
  | ret _ hop => exact (other hop (by simp)).elim
  | retTop _ hop => exact (other hop (by simp)).elim
  | tailFunc _ hop => exact (other hop (by simp)).elim
  | tailInd _ hop => exact (other hop (by simp)).elim
  | xret _ hop => exact (other hop (by simp)).elim
  | xretTop _ hop => exact (other hop (by simp)).elim
  | frameNop _ hop => rcases hop with hop | hop <;> exact (other hop (by simp)).elim
  | frameEnter _ hop => exact (other hop (by simp)).elim
  | frameExit _ hop => exact (other hop (by simp)).elim
  | trap _ hop => exact (other hop (by simp)).elim
  | jumpTable _ hop => exact (other hop (by simp)).elim

/-- A state that steps keeps the heap-limit word at its next write: at an op that writes memory,
its step is that op's `localOp`, whose premise it is; at a `Label`, `label` gives the successor's
(the look-ahead runs past the label to the same op, from the same registers and memory). -/
theorem storeKept_of_step {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s')
    (label : ∀ l, prog.opAt s.func s.m.pc = some (.Label l) → MachEv.StoreKept abi prog s') :
    MachEv.StoreKept abi prog s := by
  intro ops hops
  have at' : ∀ {op}, ops[s.m.pc]? = some op → prog.opAt s.func s.m.pc = some op := fun h => by
    simp only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some]; exact h
  rcases h : ops[s.m.pc]? with _ | op
  · rw [nextNonLabel_none h]; exact writeKeptAt_none h
  · by_cases isLabel : ∃ l, op = .Label l
    · obtain ⟨l, rfl⟩ := isLabel
      have k := label l (at' h)
      rw [step_of_label e (at' h)] at k
      have := k ops hops
      rw [← nextNonLabel_label h]
      exact this
    · have nl : ∀ l, op ≠ .Label l := fun l heq => isLabel ⟨l, heq⟩
      rw [nextNonLabel_of_not_label h nl]
      refine ⟨fun r b off hst => ?_, fun rem hst => ?_⟩
      · obtain ⟨ops', m', hops', hs, step, kept⟩ :=
          localOp_of_write e (at' hst) (.inl ⟨r, b, off, rfl⟩)
        rw [hops] at hops'; cases hops'
        rw [machStep_store_eq step hs] at kept
        exact kept
      · obtain ⟨ops', m', hops', hs, step, kept⟩ :=
          localOp_of_write e (at' hst) (.inr ⟨rem, rfl⟩)
        rw [hops] at hops'; cases hops'
        rw [machStep_divRem_eq step hs] at kept
        exact kept

/-- A state that steps has the boot return address at its next top-level return: at a `Ret` /
tail jump to `beamc_xret` with no caller frame, its step is `retTop` / `xretTop`, whose premise
it is; at a `Label`, `label` gives the successor's. -/
theorem retKept_of_step {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s')
    (ni : MachEv.NoIndirect prog s)
    (label : ∀ l, prog.opAt s.func s.m.pc = some (.Label l) → MachEv.RetKept arch prog s') :
    MachEv.RetKept arch prog s := by
  intro ops hops top hret
  have at' : ∀ {op}, ops[s.m.pc]? = some op → prog.opAt s.func s.m.pc = some op := fun h => by
    simp only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some]; exact h
  rcases h : ops[s.m.pc]? with _ | op
  · rw [nextNonLabel_none h, h] at hret
    rcases hret with hr | ⟨r, hr, -⟩ <;> cases hr
  · by_cases isLabel : ∃ l, op = .Label l
    · obtain ⟨l, rfl⟩ := isLabel
      have k := label l (at' h)
      rw [step_of_label e (at' h)] at k
      rw [← nextNonLabel_label h] at hret
      exact k ops hops top hret
    · have nl : ∀ l, op ≠ .Label l := fun l heq => isLabel ⟨l, heq⟩
      rw [nextNonLabel_of_not_label h nl, h] at hret
      have hop := at' h
      rcases hret with hr | ⟨r, hr, hx, xnone⟩
      · cases hr
        cases e with
        | ret _ _ hfr => rw [top] at hfr; cases hfr
        | retTop _ _ _ ra => exact ra
        | localOp _ hops' step _ =>
          rw [hops] at hops'; cases hops'
          exact (opAt_nonLocal (s := s) hops step hop trivial).elim
        | rtCall _ hc => rw [calleeAt_of_op hop (by simp) (by simp) (by simp)] at hc; cases hc
        | _ => simp_all
      · cases hr
        cases e with
        | xret _ _ _ hfr => rw [top] at hfr; cases hfr
        | xretTop _ _ _ _ ra => exact ra
        | tailInd _ hop' hf =>
          rw [hop] at hop'; cases hop'
          rw [hx, xnone] at hf; cases hf
        | localOp _ hops' step _ =>
          rw [hops] at hops'; cases hops'
          exact (opAt_nonLocal (s := s) hops step hop trivial).elim
        | rtCall _ hc => rw [calleeAt_of_op hop (by simp) (by simp) (by simp)] at hc; cases hc
        | jumpTable running hop' hd => rw [(ni running).2.2 _ hop'] at hd; cases hd
        | _ => simp_all

/-- **Every step from a call state is in the row's domain** (`RowSem.pre_of_holds`). -/
theorem preAt_of_step {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s') : PreAt arch abi prog tbl s := by
  intro _ c hc
  obtain ⟨-, sat⟩ := step_call' hc e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, holds, -⟩ := sat
  exact RowSem.pre_of_holds holds

/-- A state that steps satisfies the guard. -/
theorem guard_of_step {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s') (ni : MachEv.NoIndirect prog s)
    (label : ∀ l, prog.opAt s.func s.m.pc = some (.Label l) →
      MachEv.StoreKept abi prog s' ∧ MachEv.RetKept arch prog s') :
    MachEv.Guard arch abi prog tbl s :=
  ⟨fun _ hc => (step_call' hc e).1, storeKept_of_step e (fun l h => (label l h).1),
    retKept_of_step e ni (fun l h => (label l h).2), MachEv.canStep_of_step e, ni⟩

/-- A state some step stops running at is at no runtime call (it is at a `Ret`, a tail jump to
`beamc_xret` or a `Trap`). -/
theorem calleeAt_of_stopped {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s') (stopped : s'.outcome ≠ .running) :
    tbl.calleeAt prog s'.func s'.m.pc = none := by
  cases e with
  | localOp running => exact (stopped running).elim
  | rtCall _ _ _ sat => exact (stopped sat.2.1).elim
  | callFunc running => exact (stopped running).elim
  | callInd running => exact (stopped running).elim
  | callXret running => exact (stopped running).elim
  | ret running => exact (stopped running).elim
  | retTop _ hop => exact calleeAt_of_op hop (by simp) (by simp) (by simp)
  | tailFunc running => exact (stopped running).elim
  | tailInd running => exact (stopped running).elim
  | jumpTable running => exact (stopped running).elim
  | xret running => exact (stopped running).elim
  | xretTop _ hop => exact calleeAt_of_op hop (by simp) (by simp) (by simp)
  | frameNop running => exact (stopped running).elim
  | frameEnter running => exact (stopped running).elim
  | frameExit running => exact (stopped running).elim
  | trap _ hop => exact calleeAt_of_op hop (by simp) (by simp) (by simp)

/-- The state a run stops running at is at no runtime call. -/
theorem Run.calleeAt_end {s : MachEv.State W} {tr : Trace} {se : MachEv.State W}
    (run : Run arch abi prog tbl runtime s tr se) :
    s.outcome = .running → se.outcome ≠ .running → tbl.calleeAt prog se.func se.m.pc = none := by
  induction run with
  | refl => intro h1 h2; exact absurd h1 h2
  | @step s₁ tr₁ s₂ tr₂ s₃ e _ rest ih =>
    intro _ h2
    by_cases hm : s₂.outcome = .running
    · exact ih hm h2
    · cases rest with
      | refl => exact calleeAt_of_stopped e h2
      | step e' => exact absurd e'.running' hm

/-- A state some step stops running at writes no memory (it is at a `Ret`, a tail jump to
`beamc_xret` or a `Trap`). -/
theorem storeKept_of_stopped {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s') (stopped : s'.outcome ≠ .running) :
    MachEv.StoreKept abi prog s' := by
  cases e with
  | localOp running => exact (stopped running).elim
  | rtCall _ _ _ sat => exact (stopped sat.2.1).elim
  | callFunc running => exact (stopped running).elim
  | callInd running => exact (stopped running).elim
  | callXret running => exact (stopped running).elim
  | ret running => exact (stopped running).elim
  | retTop _ hop => exact storeKept_of_op hop (by simp) (by simp) (by simp)
  | tailFunc running => exact (stopped running).elim
  | tailInd running => exact (stopped running).elim
  | jumpTable running => exact (stopped running).elim
  | xret running => exact (stopped running).elim
  | xretTop _ hop => exact storeKept_of_op hop (by simp) (by simp) (by simp)
  | frameNop running => exact (stopped running).elim
  | frameEnter running => exact (stopped running).elim
  | frameExit running => exact (stopped running).elim
  | trap _ hop => exact storeKept_of_op hop (by simp) (by simp) (by simp)

/-- A state some step stops running at has the boot return address if it is at a return. -/
theorem retKept_of_stopped {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s') (stopped : s'.outcome ≠ .running) :
    MachEv.RetKept arch prog s' := by
  cases e with
  | localOp running => exact (stopped running).elim
  | rtCall _ _ _ sat => exact (stopped sat.2.1).elim
  | callFunc running => exact (stopped running).elim
  | callInd running => exact (stopped running).elim
  | callXret running => exact (stopped running).elim
  | ret running => exact (stopped running).elim
  | retTop _ _ _ ra => exact fun _ _ _ _ => ra
  | tailFunc running => exact (stopped running).elim
  | tailInd running => exact (stopped running).elim
  | jumpTable running => exact (stopped running).elim
  | xret running => exact (stopped running).elim
  | xretTop _ _ _ _ ra => exact fun _ _ _ _ => ra
  | frameNop running => exact (stopped running).elim
  | frameEnter running => exact (stopped running).elim
  | frameExit running => exact (stopped running).elim
  | trap _ hop => exact retKept_of_op hop (by simp) (by simp) (by simp)

/-- The state a run stops running at has the boot return address if it is at a return. -/
theorem Run.retKept_end {s : MachEv.State W} {tr : Trace} {se : MachEv.State W}
    (run : Run arch abi prog tbl runtime s tr se) :
    s.outcome = .running → se.outcome ≠ .running → MachEv.RetKept arch prog se := by
  induction run with
  | refl => intro h1 h2; exact absurd h1 h2
  | @step s₁ tr₁ s₂ tr₂ s₃ e _ rest ih =>
    intro _ h2
    by_cases hm : s₂.outcome = .running
    · exact ih hm h2
    · cases rest with
      | refl => exact retKept_of_stopped e h2
      | step e' => exact absurd e'.running' hm

/-- The state a run stops running at writes no memory. -/
theorem Run.storeKept_end {s : MachEv.State W} {tr : Trace} {se : MachEv.State W}
    (run : Run arch abi prog tbl runtime s tr se) :
    s.outcome = .running → se.outcome ≠ .running → MachEv.StoreKept abi prog se := by
  induction run with
  | refl => intro h1 h2; exact absurd h1 h2
  | @step s₁ tr₁ s₂ tr₂ s₃ e _ rest ih =>
    intro _ h2
    by_cases hm : s₂.outcome = .running
    · exact ih hm h2
    · cases rest with
      | refl => exact storeKept_of_stopped e h2
      | step e' => exact absurd e'.running' hm

/-- The state a run stops running at satisfies the call-site guard. -/
theorem Run.guard_end {s : MachEv.State W} {tr : Trace} {se : MachEv.State W}
    (run : Run arch abi prog tbl runtime s tr se) (running : s.outcome = .running)
    (stopped : se.outcome ≠ .running) : MachEv.Guard arch abi prog tbl se := by
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [Run.calleeAt_end run running stopped] at hc
    cases hc
  · exact ⟨Run.storeKept_end run running stopped, Run.retKept_end run running stopped,
      MachEv.canStep_of_stopped stopped, MachEv.noIndirect_of_stopped stopped⟩

/-- A run from a running state to a runtime call site ends running. -/
theorem Run.running_of_callee {s : MachEv.State W} {tr : Trace} {sc : MachEv.State W}
    (run : Run arch abi prog tbl runtime s tr sc) (running : s.outcome = .running) {c : Callee}
    (callee : tbl.calleeAt prog sc.func sc.m.pc = some c) : sc.outcome = .running := by
  by_contra h
  rw [Run.calleeAt_end run running h] at callee
  cases callee

/-- **At a nonzero `FrameEnter` every step is the frame entry**, to some post-state. -/
theorem step_enter {s : MachEv.State W} {fr : Std.U32}
    (hop : prog.opAt s.func s.m.pc = some (.FrameEnter fr)) (nz : fr.val ≠ 0) {tr : Trace}
    {s' : MachEv.State W} (e : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ ∃ m', FrameEnterPost arch (prog.saved arch s.func) fr.val s.m m' ∧
      s' = { s with m := m', entered := true } := by
  have none : tbl.calleeAt prog s.func s.m.pc = none :=
    calleeAt_of_op hop (by simp) (by simp) (by simp)
  cases e with
  | localOp _ hops' h' => exact (opAt_nonLocal hops' h' hop trivial).elim
  | rtCall _ hc => rw [none] at hc; cases hc
  | frameNop _ hop' z =>
    rcases hop' with hop' | hop' <;> rw [hop] at hop' <;> cases hop'
    exact absurd z nz
  | frameEnter _ hop' _ _ post =>
    rw [hop] at hop'; cases hop'
    exact ⟨rfl, _, post, rfl⟩
  | _ => simp_all

/-- The concrete table keeps the pending exit: it admits no exit signal. -/
theorem step_pendingExit {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s : MachEv.State W} {tr : Trace}
    {s' : MachEv.State W}
    (e : MachEvStep arch abi prog (abiTable arch thunkOf unpack exportOf) runtime s tr s') :
    s'.proc.pendingExit = s.proc.pendingExit := by
  cases e with
  | rtCall _ _ _ sat =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, -, sig, -⟩ := sat
    split at sig
    · obtain ⟨msgs, exit, hs, -, -, hp, -⟩ := sig
      obtain ⟨-, rfl, -⟩ := hs
      rw [hp]
      cases s.proc.pendingExit <;> rfl
    · exact sig.2.2
  | _ => rfl

/-- A row post-state of the concrete table keeps the pending exit. -/
theorem rowSat_pendingExit {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {row : AbiRow} {s : MachEv.State W}
    {tr : Trace} {s' : MachEv.State W}
    (sat : RowSat arch abi prog runtime (abiTable (W := W) arch thunkOf unpack exportOf).signals
      row s tr s') :
    s'.proc.pendingExit = s.proc.pendingExit := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, -, sig, -⟩ := sat
  split at sig
  · obtain ⟨msgs, exit, hs, -, -, hp, -⟩ := sig
    obtain ⟨-, rfl, -⟩ := hs
    rw [hp]
    cases s.proc.pendingExit <;> rfl
  · exact sig.2.2

theorem Run.pendingExit {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s : MachEv.State W} {tr : Trace}
    {s' : MachEv.State W}
    (run : Run arch abi prog (abiTable arch thunkOf unpack exportOf) runtime s tr s') :
    s'.proc.pendingExit = s.proc.pendingExit := by
  induction run with
  | refl => rfl
  | step e _ _ ih => rw [ih, step_pendingExit e]

/-- **`WKAt` at a runtime call site**: a `CallRt` or `GrowStack` writes nothing an edge may not; a
`CallFunc` to a native thunk pushes its return address (x86-64) inside the process stack
(`CallSiteOk`: `stackLo + raPush ≤ SP ≤ stackTop`). -/
theorem wkAt_of_callee (archOk : ArchOk arch) {s : MachEv.State W} {c : Callee}
    (hc : tbl.calleeAt prog s.func s.m.pc = some c)
    (site : CallSiteOk arch abi prog (tbl.row c) c s) : WKAt arch abi prog s := by
  obtain ⟨lo, hi, -⟩ := site
  have opOf : ∃ op, prog.opAt s.func s.m.pc = some op ∧
      ((∃ sym x, op = .CallRt sym x) ∨ (∃ x, op = .GrowStack x) ∨ ∃ g x, op = .CallFunc g x) := by
    unfold AbiTable.calleeAt at hc
    split at hc
    · exact ⟨_, ‹_›, .inl ⟨_, _, rfl⟩⟩
    · exact ⟨_, ‹_›, .inr (.inl ⟨_, rfl⟩)⟩
    · exact ⟨_, ‹_›, .inr (.inr ⟨_, _, rfl⟩)⟩
    · cases hc
  obtain ⟨op, hop, hk⟩ := opOf
  have nst : ∀ r b off, op ≠ .Store r b off := by
    intro r b off h; subst h; rcases hk with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have ndv : ∀ rem, op ≠ .DivRem rem := by
    intro rem h; subst h; rcases hk with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have nci : ∀ r sp, op ≠ .CallInd r sp := by
    intro r sp h; subst h; rcases hk with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have nfe : ∀ fr, op ≠ .FrameEnter fr := by
    intro fr h; subst h; rcases hk with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have nti : ∀ r, op ≠ .TailJmpInd r := by
    intro r h; subst h; rcases hk with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  refine ⟨fun hs os bs _ => ?_, fun r b off h => ?_, fun rem h => ?_⟩
  rotate_left
  · rw [hop] at h; cases h; exact absurd rfl (nst r b off)
  · rw [hop] at h; cases h; exact absurd rfl (ndv rem)
  refine ⟨⟨fun r b off h => ?_, fun rem h _ => ?_⟩, fun h hnone => ?_, fun fr h => ?_,
    fun f ⟨_, hx⟩ j _ => ?_⟩
  · rw [hop] at h; cases h; exact absurd rfl (nst r b off)
  · rw [hop] at h; cases h; exact absurd rfl (ndv rem)
  · have ra8 : arch.raPush = 8 := by
      rcases archOk.ra with ⟨-, -, h8⟩ | ⟨r, -, hr, -⟩
      · exact h8
      · rw [hnone] at hr; cases hr
    have stackLt := s.stackTop.isLt
    have e : (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush).toNat =
        (s.m.regs arch.spReg).toNat - arch.raPush := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact wordKeeps_stack hs os bs (by rw [e]; omega) (by rw [e]; omega)
  · rw [hop] at h; cases h; exact absurd rfl (nfe fr)
  · rcases hx with ⟨r, sp, h, -⟩ | ⟨r, h, -⟩
    · rw [hop] at h; cases h; exact absurd rfl (nci r sp)
    · rw [hop] at h; cases h; exact absurd rfl (nti r)

/-- **`WKAt` at a nonzero `FrameEnter`** whose frame fits below SP (`room`, the edge's premise) with
SP in the process stack. -/
theorem wkAt_enter {u : MachEv.State W} {fr : Std.U32}
    (hop : prog.opAt u.func u.m.pc = some (.FrameEnter fr))
    (room : u.stackLo.toNat + fr.val ≤ (u.m.regs arch.spReg).toNat)
    (top : (u.m.regs arch.spReg).toNat ≤ u.stackTop.toNat) : WKAt arch abi prog u := by
  refine ⟨fun hs os bs _ => ?_, fun r b off h => ?_, fun rem h => ?_⟩
  rotate_left
  · rw [hop] at h; cases h
  · rw [hop] at h; cases h
  refine ⟨⟨fun r b off h => ?_, fun rem h _ => ?_⟩, fun h _ => ?_, fun fr' h p hp => ?_,
    fun f ⟨_, hx⟩ j _ => ?_⟩
  rotate_right
  · rcases hx with ⟨r, sp, h, -⟩ | ⟨r, h, -⟩ <;> rw [hop] at h <;> cases h
  · rw [hop] at h; cases h
  · rw [hop] at h; cases h
  · rcases h with ⟨f, sp, h⟩ | ⟨r, sp, h⟩ <;> rw [hop] at h <;> cases h
  · rw [hop] at h; cases h
    have stackLt := u.stackTop.isLt
    have frLt : fr.val < 2 ^ 64 := by omega
    have e : (u.m.regs arch.spReg - BitVec.ofNat 64 fr.val).toNat =
        (u.m.regs arch.spReg).toNat - fr.val := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt frLt]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt frLt]
    exact byteKeeps_frame hs os bs (by rw [e]; omega) (by rw [e]; omega) hp

/-- A state some step stops running at is at a quiet op (a `Ret`, a tail jump to `beamc_xret` or
a `Trap`), so `WKAt` holds there. -/
theorem wkAt_of_stopped {s : MachEv.State W} {tr : Trace} {s' : MachEv.State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s') (stopped : s'.outcome ≠ .running) :
    WKAt arch abi prog s' ∧ ChainHereF arch prog tbl s' := by
  cases e with
  | localOp running => exact (stopped running).elim
  | rtCall _ _ _ sat => exact (stopped sat.2.1).elim
  | callFunc running => exact (stopped running).elim
  | callInd running => exact (stopped running).elim
  | callXret running => exact (stopped running).elim
  | ret running => exact (stopped running).elim
  | retTop _ hop => exact ⟨wkAt_of_op hop (by simp [Quiet]),
      chainHereF_of_op hop (by simp) (calleeAt_of_op hop (by simp) (by simp) (by simp))⟩
  | tailFunc running => exact (stopped running).elim
  | tailInd running => exact (stopped running).elim
  | jumpTable running => exact (stopped running).elim
  | xret running => exact (stopped running).elim
  | xretTop _ hop => exact ⟨wkAt_of_op' hop (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun _ _ hr => by simp at hr),
      chainHereF_of_op hop (by simp) (calleeAt_of_op hop (by simp) (by simp) (by simp))⟩
  | frameNop running => exact (stopped running).elim
  | frameEnter running => exact (stopped running).elim
  | frameExit running => exact (stopped running).elim
  | trap _ hop => exact ⟨wkAt_of_op hop (by simp [Quiet]),
      chainHereF_of_op hop (by simp) (calleeAt_of_op hop (by simp) (by simp) (by simp))⟩

/-- The state a run stops running at satisfies `WKAt`. -/
theorem Run.wkAt_end {s : MachEv.State W} {tr : Trace} {se : MachEv.State W}
    (run : Run arch abi prog tbl runtime s tr se) :
    s.outcome = .running → se.outcome ≠ .running →
      WKAt arch abi prog se ∧ ChainHereF arch prog tbl se := by
  induction run with
  | refl => intro h1 h2; exact absurd h1 h2
  | @step s₁ tr₁ s₂ tr₂ s₃ e _ rest ih =>
    intro _ h2
    by_cases hm : s₂.outcome = .running
    · exact ih hm h2
    · cases rest with
      | refl => exact wkAt_of_stopped e h2
      | step e' => exact absurd e'.running' hm

/-- `ChainHereF` at a `grow` call: nothing to show (the chain is asked at other calls only). -/
theorem chainHereF_grow {s : MachEv.State W}
    (hc : tbl.calleeAt prog s.func s.m.pc = some .grow) : ChainHereF arch prog tbl s := by
  intro _ ops hops c hc' ng
  have opOf : ∃ x, prog.opAt s.func s.m.pc = some (.GrowStack x) := by
    unfold AbiTable.calleeAt at hc
    split at hc
    · cases hc
    · exact ⟨_, by assumption⟩
    · rename_i h; simp only [Option.map_eq_some_iff] at hc; obtain ⟨_, _, e⟩ := hc; cases e
    · cases hc
  obtain ⟨x, hop⟩ := opOf
  have h : ops[s.m.pc]? = some (.GrowStack x) := by
    simpa only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] using hop
  rw [nextNonLabel_of_not_label h (by simp), hc] at hc'
  cases hc'
  exact (ng rfl).elim

/-! ## Building `MFlight` -/

variable {s : S} {owed : Trace}

/-- **A determined run without events before an in-flight state**, at the same first rank
component. -/
theorem MFlight.ofRun
    (re : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed) :
    ∀ {m m' : MachEv.State W} {tr : Trace}, Run arch abi prog tbl runtime m tr m' → tr = [] →
      ∀ {a b : Nat}, MFlight arch abi prog tbl runtime low R stop (a, b) m' s owed →
        ∃ b', MFlight arch abi prog tbl runtime low R stop (a, b') m s owed
  | _, _, _, .refl _, _, _, b, h => ⟨b, h⟩
  | _, _, _, .step e d rest, empty, a, b, h => by
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp empty
    subst h1
    obtain ⟨b', h'⟩ := MFlight.ofRun re rest h2 h
    exact ⟨b' + 1, Flight.cons (r₁ := (a, b')) e d.1 d.2.1 re (by rw [List.append_nil]; exact h')
      (rlt_right (Nat.lt_succ_self _)) ⟨guard_of_step e d.2.2.1 (fun _ _ =>
        ⟨(Flight.inv' h').1.2.1, (Flight.inv' h').1.2.2.1⟩), d.2.2.2.1, d.2.2.2.2 (Flight.inv' h').2.2.1,
        preAt_of_step e⟩⟩

/-- **A determined run whose last step completes the instance.** -/
theorem MFlight.ofRunDone
    (re : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (rKept : ∀ {m : MachEv.State W} {s' : S}, R m s' →
      MachEv.StoreKept abi prog m ∧ MachEv.RetKept arch prog m ∧
        ∀ tbl' : AbiTable W, ChainHereF arch prog tbl' m)
    (a : Nat) :
    ∀ {m₁ m' : MachEv.State W} {tr : Trace}, Run arch abi prog tbl runtime m₁ tr m' → tr = [] →
      ∀ {m : MachEv.State W}, MachEvStep arch abi prog tbl runtime m [] m₁ →
        Det arch abi prog tbl runtime m [] m₁ → Completes low R s owed m' →
        ∃ b, MFlight arch abi prog tbl runtime low R stop (a, b) m s owed
  | _, _, _, .refl _, _, _, e, d, done =>
    ⟨0, Flight.last e d.1 d.2.1 re (by rw [List.append_nil]; exact done) ⟨guard_of_step e d.2.2.1 (fun _ _ => by
      obtain ⟨_, _, _, _, _, _, hR⟩ := done
      exact ⟨(rKept hR).1, (rKept hR).2.1⟩), d.2.2.2.1, d.2.2.2.2 (by
      obtain ⟨_, _, _, _, _, _, hR⟩ := done
      exact (rKept hR).2.2 tbl), preAt_of_step e⟩⟩
  | _, _, _, .step e' d' rest, empty, _, e, d, done => by
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp empty
    subst h1
    obtain ⟨b, h⟩ := MFlight.ofRunDone re rKept a rest h2 e' d' done
    exact ⟨b + 1, Flight.cons (r₁ := (a, b)) e d.1 d.2.1 re (by rw [List.append_nil]; exact h)
      (rlt_right (Nat.lt_succ_self _)) ⟨guard_of_step e d.2.2.1 (fun _ _ =>
        ⟨(Flight.inv' h).1.2.1, (Flight.inv' h).1.2.2.1⟩), d.2.2.2.1, d.2.2.2.2 (Flight.inv' h).2.2.1,
        preAt_of_step e⟩⟩

/-- **A determined run without events to a boundary**: it completes the instance when it is not
empty; when it is, the boundary is the start (`ifEmpty`). -/
theorem MFlight.ofRunTo
    (re : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (rKept : ∀ {m : MachEv.State W} {s' : S}, R m s' →
      MachEv.StoreKept abi prog m ∧ MachEv.RetKept arch prog m ∧
        ∀ tbl' : AbiTable W, ChainHereF arch prog tbl' m)
    (a : Nat) :
    ∀ {m m' : MachEv.State W} {tr : Trace}, Run arch abi prog tbl runtime m tr m' → tr = [] →
      Completes low R s owed m' →
      (m' = m → ∃ b, MFlight arch abi prog tbl runtime low R stop (a, b) m s owed) →
      ∃ b, MFlight arch abi prog tbl runtime low R stop (a, b) m s owed
  | _, _, _, .refl _, _, _, ifEmpty => ifEmpty rfl
  | _, _, _, .step e d rest, empty, done, _ => by
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp empty
    subst h1
    exact MFlight.ofRunDone re rKept a rest h2 e d done

/-- **After a runtime call**: a determined run without events from the post-state to a
boundary; the call itself completes the instance when the run is empty. -/
theorem MFlight.postRun
    (re : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (rKept : ∀ {m : MachEv.State W} {s' : S}, R m s' →
      MachEv.StoreKept abi prog m ∧ MachEv.RetKept arch prog m ∧
        ∀ tbl' : AbiTable W, ChainHereF arch prog tbl' m)
    (a : Nat) :
    ∀ {sr sf : MachEv.State W} {tr : Trace}, Run arch abi prog tbl runtime sr tr sf → tr = [] →
      Completes low R s owed sf →
      Completes low R s owed sr ∨ ∃ b, MFlight arch abi prog tbl runtime low R stop (a, b) sr s owed
  | _, _, _, .refl _, _, done => .inl done
  | _, _, _, .step e d rest, empty, done => by
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp empty
    subst h1
    exact .inr (MFlight.ofRunDone re rKept a rest h2 e d done)

/-- **A runtime call**: every post-state its row allows completes the instance or is in flight
with first rank component `a`. -/
theorem MFlight.atCall (archOk : ArchOk arch) {sc : MachEv.State W} (running : sc.outcome = .running) {c : Callee}
    (callee : tbl.calleeAt prog sc.func sc.m.pc = some c)
    (site : CallSiteOk arch abi prog (tbl.row c) c sc) (chain : ChainHereF arch prog tbl sc)
    (pre : (tbl.row c).sem.pre arch abi prog sc)
    (noExit : sc.proc.pendingExit = none)
    (re : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (live : (∃ tr s', MachEvStep arch abi prog tbl runtime sc tr s') ∨ stop sc) {a : Nat}
    (post : ∀ tr sr, RowSat arch abi prog runtime tbl.signals (tbl.row c) sc tr sr →
      Completes low R s (owed ++ tr) sr ∨
        ∃ b, MFlight arch abi prog tbl runtime low R stop (a, b) sr s (owed ++ tr)) :
    MFlight arch abi prog tbl runtime low R stop (a + 1, 0) sc s owed := by
  refine Flight.mk' (fun tr sr e => ?_) (fun out fin e => (noEnd_running running noExit e).elim)
    re ?_ ⟨⟨fun c' hc => (by rw [callee] at hc; cases hc; exact site), storeKept_of_callee callee,
      retKept_of_callee callee, (fun _ hc => by rw [callee] at hc; cases hc),
      fun _ => ⟨(fun r n h => by simp [AbiTable.calleeAt, h] at callee),
        (fun r h => by simp [AbiTable.calleeAt, h] at callee),
        (fun r h => by simp [AbiTable.calleeAt, h] at callee)⟩⟩, wkAt_of_callee archOk callee site, chain,
      fun _ c' hc => by rw [callee] at hc; cases hc; exact pre⟩
  · rcases post tr sr (step_call callee e) with done | ⟨b, h⟩
    · exact .inl done
    · exact .inr ⟨(a, b), rlt_left (Nat.lt_succ_self a), h⟩
  · rcases live with st | sp
    · exact .inl st
    · exact .inr (.inr sp)

/-- **A nonzero `FrameEnter`**: every post-state is in flight with first rank component `a`. -/
theorem MFlight.atEnter {u : MachEv.State W} (running : u.outcome = .running) {fr : Std.U32}
    (hop : prog.opAt u.func u.m.pc = some (.FrameEnter fr)) (nz : fr.val ≠ 0)
    (noExit : u.proc.pendingExit = none)
    (re : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (live : ∃ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m')
    (room : u.stackLo.toNat + fr.val ≤ (u.m.regs arch.spReg).toNat)
    (top : (u.m.regs arch.spReg).toNat ≤ u.stackTop.toNat) {a : Nat}
    (post : ∀ m', FrameEnterPost arch (prog.saved arch u.func) fr.val u.m m' →
      ∃ b, MFlight arch abi prog tbl runtime low R stop (a, b) { u with m := m', entered := true }
        s owed) :
    MFlight arch abi prog tbl runtime low R stop (a + 1, 0) u s owed := by
  refine Flight.mk' (fun tr u' e => ?_) (fun out fin e => (noEnd_running running noExit e).elim)
    re ?_ ⟨⟨fun c hc => (by
      rw [calleeAt_of_op hop (by simp) (by simp) (by simp)] at hc; cases hc),
      storeKept_of_op hop (by simp) (by simp) (by simp), retKept_of_op hop (by simp) (by simp) (by simp),
      fun _ _ rt => let ⟨m', hpost⟩ := live; ⟨[], _, .frameEnter (runtime := rt) running hop nz room hpost⟩,
      MachEv.noIndirect_of_op hop (by simp) (by simp)⟩, wkAt_enter hop room top,
      chainHereF_of_op hop (by simp) (calleeAt_of_op hop (by simp) (by simp) (by simp)),
      preAt_of_none (calleeAt_of_op hop (by simp) (by simp) (by simp))⟩
  · obtain ⟨rfl, m', hpost, rfl⟩ := step_enter hop nz e
    obtain ⟨b, h⟩ := post m' hpost
    exact .inr ⟨(a, b), rlt_left (Nat.lt_succ_self a), by rw [List.append_nil]; exact h⟩
  · obtain ⟨m', hpost⟩ := live
    exact .inl ⟨[], _, .frameEnter running hop nz room hpost⟩

/-- **A state that has stopped running**, whose every end the source matches. -/
theorem MFlight.terminal {se : MachEv.State W} (stopped : se.outcome ≠ .running)
    (ends : ∀ out fin, MachEv.Ends arch abi prog tbl se out fin → EndMatched low s owed out fin)
    (re : owed ≠ [] → Realized (stepEdge (resumeStep low)) (stepEnds (resumeStep low)) s owed)
    (live : (∃ out fin, MachEv.Ends arch abi prog tbl se out fin) ∨ stop se)
    (guard : MachEv.Guard arch abi prog tbl se)
    (wk : WKAt arch abi prog se ∧ ChainHereF arch prog tbl se) (r : Nat × Nat) :
    MFlight arch abi prog tbl runtime low R stop r se s owed := by
  refine Flight.mk' (fun tr m' e => (stopped e.running').elim) ends re ?_
    ⟨guard, wk.1, wk.2, preAt_of_stopped stopped⟩
  rcases live with en | sp
  · exact .inr (.inl en)
  · exact .inr (.inr sp)

end BeamcProofs.Sim.F0
