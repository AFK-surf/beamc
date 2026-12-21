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
import BeamcProofs.Sim.OffKeep

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec MachEv

variable {W : Type}

/-- The bytes of a frame's CSR save area and, on AArch64, its LR slot (`mach.rs` frame layout). -/
def saveBytes (arch : Arch) (prog : Prog) (g : Nat) : Nat :=
  8 * ((prog.saved arch g).length + (if arch.lr.isSome then 1 else 0))

/-- A frame slot of function `g`: below the save area of a frame that fits in 31 bits. -/
def SlotIn (arch : Arch) (prog : Prog) (g : Nat) (o : BitVec 64) : Prop :=
  o.toNat + 8 + saveBytes arch prog g ≤ prog.frameSize g ∧ prog.frameSize g < 2 ^ 31

/-- The `ctx` offset of an x register. -/
def XOff (abi : Abi) (o : BitVec 64) : Prop :=
  ∃ i, i < abi.xRegs ∧ o.toNat = abi.ctxOff (.xReg i)

/-- A covered memory operand: a frame slot off SP, or a `ctx` x register. -/
def AddrOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (b : Std.U8) (off : Std.I32) : Prop :=
  (b.val = arch.spReg ∧ SlotIn arch prog g (off.bv.signExtend 64)) ∨
  (b.val = arch.ctxReg ∧ XOff abi (off.bv.signExtend 64))

/-- A byte offset of an `x_extra` word: 8-aligned and below `8 · xExtraCap`. -/
def XeOff (abi : Abi) (o : BitVec 64) : Prop :=
  o.toNat % 8 = 0 ∧ o.toNat + 8 ≤ 8 * xExtraCap abi

/-- **The store at the state's op, if any, writes a frame slot or a `ctx` x register**
(`AddrOk`), or an `x_extra` word through a base holding the buffer's address (which ends at
`stackLo`, `XExtraSep`'s pin), and the op is no `DivRem`: so it writes no return-address slot,
given the frame link (`SP + frameSize` is the entry SP). -/
def StoreShapeAt (arch : Arch) (abi : Abi) (prog : Prog) (s : MachEv.State W) : Prop :=
  (∀ r b off, prog.opAt s.func s.m.pc = some (.Store r b off) →
      (AddrOk arch abi prog s.func b off ∧ (s.entered = true ∨ prog.frameSize s.func = 0)) ∨
      (b.val ≠ arch.spReg ∧ b.val ≠ arch.ctxReg ∧ s.m.regs b.val = ctxWord abi s .xExtra ∧
        XeOff abi (off.bv.signExtend 64) ∧
        (ctxWord abi s .xExtra).toNat + 8 * xExtraCap abi = s.stackLo.toNat)) ∧
    ∀ rem, prog.opAt s.func s.m.pc ≠ some (.DivRem rem)

/-- **What the state's next edge writes may be written** when the state is separated
(`StepWritesKeep`, MACHEV-OFF-IN-MEM's premise; `w` of `MachEv.reach_mem`). Carried by every
in-flight state of a template (`Det`, `MFlight`). -/
def WKAt (arch : Arch) (abi : Abi) (prog : Prog) (s : MachEv.State W) : Prop :=
  (CtxApart abi s → OffSeparated abi prog s → BinsSeparated abi s → XExtraSep abi prog s →
      StepWritesKeep arch abi prog s) ∧
    StoreShapeAt arch abi prog s

/-- An op that writes nothing an edge from it may not: no `Store`, no `DivRem`, no call, no
indirect tail jump (an x-entry stub may shift arguments into the `ctx` x registers), and no
nonzero `FrameEnter`. -/
def Quiet (op : mach.MachOp) : Prop :=
  (∀ r b off, op ≠ .Store r b off) ∧ (∀ rem, op ≠ .DivRem rem) ∧ (∀ f sp, op ≠ .CallFunc f sp) ∧
    (∀ r sp, op ≠ .CallInd r sp) ∧ (∀ fr, op = .FrameEnter fr → fr.val = 0) ∧
    ∀ r, op ≠ .TailJmpInd r

/-- **`WKAt` at an op that writes nothing**, given that an indirect tail jump there enters no
function (`nx`). -/
theorem wkAt_of_op' {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}
    {op : mach.MachOp} (hop : prog.opAt s.func s.m.pc = some op)
    (q1 : ∀ r b off, op ≠ .Store r b off) (q2 : ∀ rem, op ≠ .DivRem rem)
    (q3 : ∀ f sp, op ≠ .CallFunc f sp) (q4 : ∀ r sp, op ≠ .CallInd r sp)
    (q5 : ∀ fr, op = .FrameEnter fr → fr.val = 0)
    (nx : ∀ r, op = .TailJmpInd r → s.outcome = .running → prog.funcAt (s.m.regs r.val) = none) :
    WKAt arch abi prog s := by
  refine ⟨fun _ _ _ _ => ?_, fun r b off h => ?_, fun rem h => ?_⟩
  rotate_left
  · rw [hop] at h; cases h; exact absurd rfl (q1 r b off)
  · rw [hop] at h; cases h; exact absurd rfl (q2 rem)
  refine ⟨⟨fun r b off h => ?_, fun rem h _ => ?_⟩, fun h _ => ?_, fun fr h p hp => ?_,
    fun f ⟨running, hx⟩ j _ => ?_⟩
  · rw [hop] at h; cases h; exact absurd rfl (q1 r b off)
  · rw [hop] at h; cases h; exact absurd rfl (q2 rem)
  · rcases h with ⟨f, sp, h⟩ | ⟨r, sp, h⟩
    · rw [hop] at h; cases h; exact absurd rfl (q3 f sp)
    · rw [hop] at h; cases h; exact absurd rfl (q4 r sp)
  · rw [hop] at h; cases h
    have := q5 fr rfl
    omega
  · rcases hx with ⟨r, sp, h, _⟩ | ⟨r, h, hf⟩
    · rw [hop] at h; cases h; exact absurd rfl (q4 r sp)
    · rw [hop] at h; cases h; rw [nx r rfl running] at hf; cases hf

/-- **`WKAt` at a quiet op.** -/
theorem wkAt_of_op {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}
    {op : mach.MachOp} (hop : prog.opAt s.func s.m.pc = some op) (q : Quiet op) :
    WKAt arch abi prog s :=
  let ⟨q1, q2, q3, q4, q5, q6⟩ := q
  wkAt_of_op' hop q1 q2 q3 q4 q5 fun r h => absurd h (q6 r)

/-- **`WKAt` at a tail jump to `beamc_xret`**, which is no function's x-entry. -/
theorem wkAt_of_xret {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}
    {r : Std.U8} (hop : prog.opAt s.func s.m.pc = some (.TailJmpInd r))
    (hx : s.m.regs r.val = prog.xret) (xret : prog.funcAt prog.xret = none) :
    WKAt arch abi prog s :=
  wkAt_of_op' hop (by simp) (by simp) (by simp) (by simp) (by simp)
    fun r' h _ => by cases h; rw [hx]; exact xret

/-- `WKAt` at a quiet op of the function's code. -/
theorem wkAt_ops {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}
    {ops : List mach.MachOp} {op : mach.MachOp} (hops : prog.funcs[s.func]? = some ops)
    (hk : ops[s.m.pc]? = some op) (q : Quiet op) : WKAt arch abi prog s :=
  wkAt_of_op (by simp [Prog.opAt, hops, hk]) q

/-- **The stack chain at a runtime call ahead** (x86-64; the narrow build makes no
non-tail call): when the first op at or after the pc that is not a `Label` is a runtime call other
than `grow`, there are no caller frames and the word `E` just above the set-up frame
(`SP + frameSize = E`) holds the boot return address (`FrameChainX86` / `ChainHere`, K2). -/
def ChainHereF (arch : Arch) (prog : Prog) (tbl : AbiTable W) (s : MachEv.State W) : Prop :=
  arch = Arch.x86 → ∀ ops, prog.funcs[s.func]? = some ops → ∀ c,
    tbl.calleeAt prog s.func (nextNonLabel ops s.m.pc) = some c → c ≠ .grow →
      ∃ E : Nat, s.frames = [] ∧ s.m.mem.read64 (BitVec.ofNat 64 E) = prog.entryRet ∧
        (s.m.regs arch.spReg).toNat + prog.frameSize s.func = E ∧ E + 8 ≤ s.stackTop.toNat

/-- `ChainHereF` at an op that is neither a `Label` nor a runtime call: nothing to show. -/
theorem chainHereF_of_op {arch : Arch} {prog : Prog} {tbl : AbiTable W} {s : MachEv.State W}
    {op : mach.MachOp} (hop : prog.opAt s.func s.m.pc = some op) (nl : ∀ l, op ≠ .Label l)
    (nc : tbl.calleeAt prog s.func s.m.pc = none) : ChainHereF arch prog tbl s := by
  intro _ ops hops c hc
  have h : ops[s.m.pc]? = some op := by
    simpa only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] using hop
  rw [nextNonLabel_of_not_label h nl, nc] at hc
  cases hc

/-- `ChainHereF` across a `Label` step (the machine state only advances the pc). -/
theorem chainHereF_label {arch : Arch} {prog : Prog} {tbl : AbiTable W} {s : MachEv.State W}
    {ops : List mach.MachOp} {l : Std.U32} (hops : prog.funcs[s.func]? = some ops)
    (hl : ops[s.m.pc]? = some (.Label l))
    (h : ChainHereF arch prog tbl { s with m := s.m.adv }) : ChainHereF arch prog tbl s := by
  intro ra ops' hops' c hc ng
  rw [hops] at hops'; cases hops'
  have e : nextNonLabel ops (s.m.adv.pc) = nextNonLabel ops s.m.pc := by
    simpa [MState.adv] using nextNonLabel_label hl
  obtain ⟨E, fr, slot, sp, top⟩ := h ra ops hops c (by rw [e]; exact hc) ng
  exact ⟨E, fr, by simpa [MState.adv] using slot, by simpa [MState.adv] using sp, top⟩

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
  /-- No dense jump table (MACHEV-JUMP-TABLE: the F0 fragment and the certified build, #1348, select
  none), so `MachEvStep.jumpTable` never fires. By default from a program with no tables
  (`Prog.denseTables`'s default), so the pinned witnesses need not name it. -/
  noDense : ∀ f pc, prog.denseAt f pc = none := by
    exact BeamcProofs.Sim.MachEv.Prog.denseAt_none_of (fun _ _ => rfl)

variable {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}

/-- Every step from `s` is `tr` to `s'`, and `s` does not end. -/
def Det (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W)
    (s : MachEv.State W) (tr : Trace) (s' : MachEv.State W) : Prop :=
  (∀ tr' s'', MachEvStep arch abi prog tbl runtime s tr' s'' → tr' = tr ∧ s'' = s') ∧
    (∀ out fin, ¬ MachEv.Ends arch abi prog tbl s out fin) ∧ MachEv.NoIndirect prog s ∧
    WKAt arch abi prog s ∧ (ChainHereF arch prog tbl s' → ChainHereF arch prog tbl s)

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
    (h : MachStep ops s.m m') (wk : WKAt arch abi prog s) :
    Det arch abi prog tbl runtime s [] { s with m := m' } := by
  have none := calleeAt_none (tbl := tbl) hops h
  refine ⟨fun tr' s'' e => ?_, fun out fin e => ?_, fun _ => ⟨fun r n hop =>
    (opAt_nonLocal hops h hop trivial).elim, fun r hop => (opAt_nonLocal hops h hop trivial).elim,
    fun r hop => (opAt_nonLocal hops h hop trivial).elim⟩,
    wk, fun hc => ?_⟩
  rotate_right
  · obtain ⟨op, hk, -⟩ := machStep_op_local h
    by_cases isLabel : ∃ l, op = .Label l
    · obtain ⟨l, rfl⟩ := isLabel
      have e : m' = s.m.adv := machStep_det u h (.label hk)
      subst e
      exact chainHereF_label hops hk hc
    · exact chainHereF_of_op (by simp [Prog.opAt, hops, hk])
        (fun l e => isLabel ⟨l, e⟩) none
  · cases e with
    | localOp _ hops' h' =>
      rw [hops] at hops'; cases hops'
      exact ⟨rfl, by rw [machStep_det u h h']⟩
    | rtCall _ hc => rw [none] at hc; cases hc
    | callFunc _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | callInd _ hop => exact (opAt_nonLocal hops h hop trivial).elim
    | callXret _ hop => exact (opAt_nonLocal hops h hop trivial).elim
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
    | jumpTable _ hop => exact (opAt_nonLocal hops h hop trivial).elim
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
    MachEv.noIndirect_of_op hop (by simp) (by simp), wkAt_of_op hop (by simp [Quiet]),
    fun _ => chainHereF_of_op hop (by simp) none⟩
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
  have wk : WKAt arch abi prog s := by
    rcases hop with hop | hop
    · exact wkAt_of_op hop ⟨by simp, by simp, by simp, by simp, fun fr h => by cases h; exact z, by simp⟩
    · exact wkAt_of_op hop (by simp [Quiet])
  have ch : ChainHereF arch prog tbl s := by
    rcases hop with hop | hop <;> exact chainHereF_of_op hop (by simp) none
  refine ⟨fun tr' s'' e => ?_, fun out fin e => ?_, by
    rcases hop with hop | hop <;> exact MachEv.noIndirect_of_op hop (by simp) (by simp), wk,
    fun _ => ch⟩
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
    MachEv.noIndirect_of_op hop (by simp) (by simp), wkAt_of_op hop (by simp [Quiet]),
    fun _ => chainHereF_of_op hop (by simp) none⟩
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
    (fun r' h => by rw [hop] at h; cases h; exact hx), fun _ _ => pok.noDense _ _⟩, wkAt_of_xret hop hx pok.xret,
    fun _ => chainHereF_of_op hop (by simp) none⟩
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
    | jumpTable _ _ hd => rw [pok.noDense] at hd; cases hd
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
    (h : MachStep ops s.m m') (wk : WKAt arch abi prog s) :
    Det arch abi prog tbl runtime s [] { s with m := m' } :=
  step_local running hops (pok.labels _ _ hops) h wk

end BeamcProofs.Sim.F0
