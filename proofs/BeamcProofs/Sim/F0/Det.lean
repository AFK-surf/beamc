/-
# F0 templates: determined `MachEv` steps

`TemplateSim.step` quantifies over every `MachEvStep` from a state in flight, so a template must
know that the step it runs is the only one. `MachEvStep` is a relation: runtime calls (`rtCall`)
and `FrameEnter` allow many post-states, and the template lemmas hold for each. Everything else a
template runs is determined:

* `machStep_det`: a local op (`MachStep`) has one post-state when each label is placed once
  (`LabelsUnique`, a `Jmp` / taken `Jcc` goes to its label);
* `step_local`: at a state whose op is local, every `MachEvStep` is that local step
  (calls, returns, tail jumps, frame ops, `Trap` and runtime calls have other ops);
* `step_frameExit`: a nonzero `FrameExit` has one post-state;
* `step_retTop` / `step_xretTop`: a top-level `Ret` / tail jump to `beamc_xret` has one
  post-state (`beamc_xret` is no function: `ProgOk.xret`);
* `Det s tr s'`: every step from `s` is `tr` to `s'`, and `s` has no `Ends`;
* `ProgOk`: the program-level premises these need (each function's labels placed once,
  `beamc_xret` not a function address), checked by `mach_verify`.
-/
import BeamcProofs.Sim.MachRel

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec MachEv

variable {W : Type}

/-- Each label of a function is placed once. -/
def LabelsUnique (ops : List mach.MachOp) : Prop :=
  ∀ l k k', LabelAt ops l k → LabelAt ops l k' → k = k'

/-- **A local op has one post-state.** -/
theorem machStep_det {ops : List mach.MachOp} (u : LabelsUnique ops) {m m1 m2 : MState}
    (h1 : MachStep ops m m1) (h2 : MachStep ops m m2) : m1 = m2 := by
  cases h1 with
  | jmp hop hl =>
    cases h2 with
    | jmp hop' hl' =>
      rw [hop] at hop'; cases hop'; rw [u _ _ _ hl hl']
    | _ => simp_all
  | jccTaken hop hc hl =>
    cases h2 with
    | jccTaken hop' hc' hl' =>
      rw [hop] at hop'; cases hop'; rw [u _ _ _ hl hl']
    | _ => simp_all
  | _ => cases h2 <;> simp_all

/-- Ops `MachStep` does not run: calls, returns, tail jumps, frame ops, `Trap`. -/
def NonLocal : mach.MachOp → Prop
  | .CallRt _ _ => True
  | .GrowStack _ => True
  | .CallFunc _ _ => True
  | .CallInd _ _ => True
  | .Ret => True
  | .TailJmpFunc _ => True
  | .TailJmpInd _ => True
  | .FrameEnter _ => True
  | .FrameExit _ => True
  | .Trap => True
  | _ => False

/-- A local step's op is not one of `NonLocal`. -/
theorem machStep_op_local {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m') :
    ∃ op, ops[m.pc]? = some op ∧ ¬ NonLocal op := by
  cases h <;> exact ⟨_, by assumption, by simp [NonLocal]⟩

theorem machStep_isLocal {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m') :
    ∀ op, ops[m.pc]? = some op → ¬ NonLocal op := by
  intro op hop
  obtain ⟨op', hop', nl⟩ := machStep_op_local h
  rw [hop] at hop'; cases hop'; exact nl

/-- **The program-level premises of determinism**: every function places each label once, and
`beamc_xret` is not a function address. -/
structure ProgOk (prog : Prog) : Prop where
  labels : ∀ (g : Nat) (ops : List mach.MachOp), prog.funcs[g]? = some ops → LabelsUnique ops
  xret : prog.funcAt prog.xret = none

variable {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}

/-- Every step from `s` is `tr` to `s'`, and `s` does not end. -/
def Det (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W)
    (s : MachEv.State W) (tr : Trace) (s' : MachEv.State W) : Prop :=
  (∀ tr' s'', MachEvStep arch abi prog tbl runtime s tr' s'' → tr' = tr ∧ s'' = s') ∧
    (∀ out fin, ¬ MachEv.Ends arch abi prog tbl s out fin) ∧ MachEv.NoIndirect prog s

theorem opAt_nonLocal {s : MachEv.State W} {ops : List mach.MachOp}
    (hops : prog.funcs[s.func]? = some ops) {m' : MState} (h : MachStep ops s.m m')
    {op : mach.MachOp} (hop : prog.opAt s.func s.m.pc = some op) (nl : NonLocal op) : False := by
  simp only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at hop
  exact machStep_isLocal h op hop nl

theorem calleeAt_none {s : MachEv.State W} {ops : List mach.MachOp}
    (hops : prog.funcs[s.func]? = some ops) {m' : MState} (h : MachStep ops s.m m') :
    tbl.calleeAt prog s.func s.m.pc = none := by
  unfold AbiTable.calleeAt
  split
  · rename_i hop; exact (opAt_nonLocal hops h hop trivial).elim
  · rename_i hop; exact (opAt_nonLocal hops h hop trivial).elim
  · rename_i hop; exact (opAt_nonLocal hops h hop trivial).elim
  · rfl

/-- **A local step is the only step**, and a running state does not end. -/
theorem step_local {s : MachEv.State W} {ops : List mach.MachOp} (running : s.outcome = .running)
    (hops : prog.funcs[s.func]? = some ops) (u : LabelsUnique ops) {m' : MState}
    (h : MachStep ops s.m m') :
    Det arch abi prog tbl runtime s [] { s with m := m' } := by
  have none := calleeAt_none (tbl := tbl) hops h
  refine ⟨fun tr' s'' e => ?_, fun out fin e => ?_, fun _ => ⟨fun r n hop =>
    (opAt_nonLocal hops h hop trivial).elim, fun r hop => (opAt_nonLocal hops h hop trivial).elim⟩⟩
  · cases e with
    | localOp _ hops' h' =>
      rw [hops] at hops'; cases hops'
      exact ⟨rfl, by rw [machStep_det u h h']⟩
    | rtCall _ hc => rw [none] at hc; cases hc
    | callFunc _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | callInd _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | ret _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | retTop _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | tailFunc _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | tailInd _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | xret _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | xretTop _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | frameNop _ hop =>
      rcases hop with hop | hop <;> exact (opAt_nonLocal hops h hop trivial).elim
    | frameEnter _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | frameExit _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | trap _ hop => exact (opAt_nonLocal hops h hop trivial).elim
  · cases e with
    | pendingAtReturn ho => rw [running] at ho; cases ho
    | returned ho => rw [running] at ho; cases ho
    | uncaught ho => rw [running] at ho; cases ho
    | nonValueNormal ho => rw [running] at ho; cases ho
    | exited _ hc => rw [none] at hc; cases hc

/-- A nonzero `FrameExit` has one post-state. -/
theorem frameExitPost_det {saved : List Nat} {frame : Nat} {m m1 m2 : MState}
    (h1 : FrameExitPost arch saved frame m m1) (h2 : FrameExitPost arch saved frame m m2) :
    m1 = m2 := by
  obtain ⟨sp1, sv1, lr1, oth1, mem1, pc1, env1, fl1, mo1, xf1⟩ := h1
  obtain ⟨sp2, sv2, lr2, oth2, mem2, pc2, env2, fl2, mo2, xf2⟩ := h2
  have regs : m1.regs = m2.regs := by
    funext r
    by_cases hsp : r = arch.spReg
    · subst hsp; rw [sp1, sp2]
    by_cases hs : r ∈ saved
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
      rw [sv1 k hk, sv2 k hk]
    by_cases hl : ∃ lr slot, arch.lr = some (lr, slot) ∧ r = lr
    · obtain ⟨lr, slot, hlr, rfl⟩ := hl
      rw [lr1 _ _ hlr, lr2 _ _ hlr]
    · have nl : ∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr :=
        fun lr slot h e => hl ⟨lr, slot, h, e⟩
      rw [oth1 r hsp hs nl, oth2 r hsp hs nl]
  cases m1; cases m2
  simp only at regs mem1 mem2 pc1 pc2 env1 env2 fl1 fl2 mo1 mo2 xf1 xf2
  subst regs; simp_all

/-- **A nonzero `FrameExit` is the only step.** -/
theorem step_frameExit {s : MachEv.State W} {frame : Std.U32} (running : s.outcome = .running)
    (hop : prog.opAt s.func s.m.pc = some (.FrameExit frame)) (nz : frame.val ≠ 0) {m' : MState}
    (post : FrameExitPost arch (prog.saved arch s.func) frame.val s.m m') :
    Det arch abi prog tbl runtime s [] { s with m := m' } := by
  have none : tbl.calleeAt prog s.func s.m.pc = none := by
    simp only [AbiTable.calleeAt, hop]
  refine ⟨fun tr' s'' e => ?_, fun out fin e => ?_,
    MachEv.noIndirect_of_op hop (by simp) (by simp)⟩
  · cases e with
    | localOp _ hops' h' =>
      exact (opAt_nonLocal hops' h' hop trivial).elim
    | rtCall _ hc => rw [none] at hc; cases hc
    | frameNop _ hop' _ =>
      rcases hop' with hop' | hop' <;> rw [hop] at hop' <;> cases hop' <;> contradiction
    | frameExit _ hop' _ post' =>
      rw [hop] at hop'; cases hop'
      exact ⟨rfl, by rw [frameExitPost_det post post']⟩
    | _ => simp_all
  · cases e with
    | pendingAtReturn ho => rw [running] at ho; cases ho
    | returned ho => rw [running] at ho; cases ho
    | uncaught ho => rw [running] at ho; cases ho
    | nonValueNormal ho => rw [running] at ho; cases ho
    | exited _ hc => rw [none] at hc; cases hc

/-- A zero `FrameEnter` / `FrameExit` is the only step. -/
theorem step_frameNop {s : MachEv.State W} {frame : Std.U32} (running : s.outcome = .running)
    (hop : prog.opAt s.func s.m.pc = some (.FrameEnter frame) ∨
      prog.opAt s.func s.m.pc = some (.FrameExit frame)) (z : frame.val = 0) :
    Det arch abi prog tbl runtime s [] { s with m := s.m.adv, entered := true } := by
  have none : tbl.calleeAt prog s.func s.m.pc = none := by
    rcases hop with hop | hop <;> simp only [AbiTable.calleeAt, hop]
  refine ⟨fun tr' s'' e => ?_, fun out fin e => ?_, by
    rcases hop with hop | hop <;> exact MachEv.noIndirect_of_op hop (by simp) (by simp)⟩
  · cases e with
    | localOp _ hops' h' =>
      rcases hop with hop | hop <;> exact (opAt_nonLocal hops' h' hop trivial).elim
    | rtCall _ hc => rw [none] at hc; cases hc
    | frameNop _ hop' _ => exact ⟨rfl, rfl⟩
    | frameEnter _ hop' nz =>
      rcases hop with hop | hop <;> rw [hop] at hop' <;> cases hop'; exact absurd z nz
    | frameExit _ hop' nz =>
      rcases hop with hop | hop <;> rw [hop] at hop' <;> cases hop'; exact absurd z nz
    | _ => rcases hop with hop | hop <;> simp_all
  · cases e with
    | pendingAtReturn ho => rw [running] at ho; cases ho
    | returned ho => rw [running] at ho; cases ho
    | uncaught ho => rw [running] at ho; cases ho
    | nonValueNormal ho => rw [running] at ho; cases ho
    | exited _ hc => rw [none] at hc; cases hc

/-- **A top-level `Ret` is the only step.** -/
theorem step_retTop {s : MachEv.State W} (running : s.outcome = .running)
    (hop : prog.opAt s.func s.m.pc = some .Ret) (top : s.frames = []) :
    Det arch abi prog tbl runtime s [] { s with outcome := .returned (s.m.regs arch.retReg) } := by
  have none : tbl.calleeAt prog s.func s.m.pc = none := by
    simp only [AbiTable.calleeAt, hop]
  refine ⟨fun tr' s'' e => ?_, fun out fin e => ?_,
    MachEv.noIndirect_of_op hop (by simp) (by simp)⟩
  · cases e with
    | localOp _ hops' h' => exact (opAt_nonLocal hops' h' hop trivial).elim
    | rtCall _ hc => rw [none] at hc; cases hc
    | ret _ _ hfr => rw [top] at hfr; cases hfr
    | retTop => exact ⟨rfl, rfl⟩
    | frameNop _ hop' _ =>
      rcases hop' with hop' | hop' <;> rw [hop] at hop' <;> cases hop'
    | _ => simp_all
  · cases e with
    | pendingAtReturn ho => rw [running] at ho; cases ho
    | returned ho => rw [running] at ho; cases ho
    | uncaught ho => rw [running] at ho; cases ho
    | nonValueNormal ho => rw [running] at ho; cases ho
    | exited _ hc => rw [none] at hc; cases hc

/-- **A top-level tail jump to `beamc_xret` is the only step.** -/
theorem step_xretTop (pok : ProgOk prog) {s : MachEv.State W} (running : s.outcome = .running)
    {r : Std.U8} (hop : prog.opAt s.func s.m.pc = some (.TailJmpInd r))
    (hx : s.m.regs r.val = prog.xret) (top : s.frames = []) :
    Det arch abi prog tbl runtime s [] { s with outcome := .returned (ctxWord abi s (.xReg 0)) } := by
  have none : tbl.calleeAt prog s.func s.m.pc = none := by
    simp only [AbiTable.calleeAt, hop]
  refine ⟨fun tr' s'' e => ?_, fun out fin e => ?_, fun _ => ⟨(fun r' n h => by rw [hop] at h; cases h),
    (fun r' h => by rw [hop] at h; cases h; exact hx)⟩⟩
  · cases e with
    | localOp _ hops' h' => exact (opAt_nonLocal hops' h' hop trivial).elim
    | rtCall _ hc => rw [none] at hc; cases hc
    | tailInd _ hop' hf =>
      rw [hop] at hop'; cases hop'
      rw [hx, pok.xret] at hf; cases hf
    | xret _ _ _ hfr => rw [top] at hfr; cases hfr
    | xretTop _ hop' => rw [hop] at hop'; cases hop'; exact ⟨rfl, rfl⟩
    | frameNop _ hop' _ =>
      rcases hop' with hop' | hop' <;> rw [hop] at hop' <;> cases hop'
    | _ => simp_all
  · cases e with
    | pendingAtReturn ho => rw [running] at ho; cases ho
    | returned ho => rw [running] at ho; cases ho
    | uncaught ho => rw [running] at ho; cases ho
    | nonValueNormal ho => rw [running] at ho; cases ho
    | exited _ hc => rw [none] at hc; cases hc

/-- A local step is the only step, under `ProgOk`. -/
theorem step_local' (pok : ProgOk prog) {s : MachEv.State W} {ops : List mach.MachOp}
    (running : s.outcome = .running) (hops : prog.funcs[s.func]? = some ops) {m' : MState}
    (h : MachStep ops s.m m') :
    Det arch abi prog tbl runtime s [] { s with m := m' } :=
  step_local running hops (pok.labels _ _ hops) h

end BeamcProofs.Sim.F0
