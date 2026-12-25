import BeamcProofs.RouteB.Checker.CutWhole

/-!
# The unwinding relation, concrete (LV, EXC-UNWIND-MULTI; lead 12-20 21:21 / 22:07)

`CutWhole`'s instance relates a target running a frame's propagation code to a source stopped at
its raise through `WProg.unw L j`. This file gives that relation (`unwW`), read off the code.

**The code.** On the cut route an exception that leaves its frame leaves every compiled frame
(`tgt_cover` refuses a barrier with an exception handler, `CC_COVER`). A BIF call whose own code
checks for the exception (U1) goes on in its frame and does not come here. After a raise (`mach.rs`, `SsaTerm::Raise`) the
frame runs `CallRt Raise; Jmp propagate`, after a call that returned the non-value it runs the
folded check `CmpRI retReg, NV; Jcc Eq propagate` (T11, E2-PPROP), and `propagate` is exactly
`MovRI retReg, NV; [FrameExit frame]; Ret` (`segprod.rs` `prop_block`), with non-cut labels
between. `PropOp` is one such op and the op after it, `PropCode` the run of them ending at `Ret`.
A `Label` is a machine step (`MachStep.label`), so the code's length `L` counts the labels; the
lengths a program uses are `WProg.ulens`.

**The relation** (`unwW L j σs σt`): the source ends with the uncaught exit `e` (one step,
`FullMachine.unwind` with no handler: `stepEnds`), after events `pre` the target has already
emitted (`CutWhole.preOf`, what is owed: a raising runtime call's `evBif`); the target is at step `j` of an `L`-step
propagation code of its function, running, `retReg` holding the non-value or, before the code's `MovRI`, the word
its check compares with (`0` after a packed resolver; RAISE-RESOLVER), the flags of the
`CmpRI` when the step is the `Jcc`, no pending exit, a nonzero exception class and the exception
words decoding to `e` up to its stack trace; and every frame below returns to a propagation code
of the program (`PropSite`), the op after its call, whose check the producer steps and whose `Jcc` it folds
(`RetSite`; what the positions of the next code are read off, `UnwindPos.lean`).

**`unwStep_of`** proves `CutWhole.UnwStepM` (on machine steps; `CutWhole.unwStep_of_M` takes it to the run) for `unwW` from the ops' machine steps: each op before
the `Ret` keeps the relation, silently and at the same depth; the `Ret` lands in the caller's
propagation code (`PropSite`, a contract of `unwind L'`, one frame shallower) or, from the last
frame, returns the non-value with the exception recorded, whose every `MachEv` end is the source's
up to the stack trace (`Exit`). Its premises: `P.unw = unwW P mabi` and `UnwArch` (the return and
heap registers survive `FrameExit` and `Ret`, as F0's `ArchOk`). Label uniqueness of the jump
targets is part of `PropOp`.
-/

namespace BeamcProofs.RouteB.Checker.CutUnwind

open beamc_core
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker
open Aeneas

variable {World : Type}

/-- **One op of a frame's propagation code** at op `pc` of `ops` (function `g`), and the op `pc'`
the target goes to next. -/
inductive PropOp (arch : MachEv.Arch) (prog : MachEv.Prog) (g : Nat) (ops : List mach.MachOp) :
    Nat → Nat → Prop where
  /-- The folded check after a call: `CmpRI retReg, NV`; after a packed resolver, `CmpRI retReg, 0`. -/
  | cmp {pc a imm} : ops[pc]? = some (.CmpRI a imm) → a.val = arch.retReg →
      (imm.bv.signExtend 64 = MachEv.theNonValue ∨ imm.bv.signExtend 64 = 0) → PropOp arch prog g ops pc (pc + 1)
  /-- Its `Jcc Eq propagate`, taken (the returned word is the one checked). -/
  | jcc {pc l k} : ops[pc]? = some (.Jcc .Eq l) → LabelAt ops l k → (∀ k', LabelAt ops l k' → k' = k) →
      PropOp arch prog g ops pc k
  /-- A label in between. -/
  | label {pc l} : ops[pc]? = some (.Label l) → PropOp arch prog g ops pc (pc + 1)
  /-- After a raise: `Jmp propagate`. -/
  | jmp {pc l k} : ops[pc]? = some (.Jmp l) → LabelAt ops l k → (∀ k', LabelAt ops l k' → k' = k) →
      PropOp arch prog g ops pc k
  /-- `MovRI retReg, NV`. -/
  | movNV {pc d imm} : ops[pc]? = some (.MovRI d imm) → d.val = arch.retReg →
      imm.bv = MachEv.theNonValue → PropOp arch prog g ops pc (pc + 1)
  /-- The frame's `FrameExit` (a framed function). -/
  | frameExit {pc fr} : ops[pc]? = some (.FrameExit fr) → fr.val = prog.frameSize g →
      fr.val ≠ 0 → PropOp arch prog g ops pc (pc + 1)

/-- **A frame's propagation code**: the ops `pcs` it runs through, each to the next by `PropOp`,
the last a `Ret`. -/
def PropCode (arch : MachEv.Arch) (prog : MachEv.Prog) (g : Nat) (ops : List mach.MachOp)
    (pcs : List Nat) : Prop :=
  0 < pcs.length ∧
  (∀ k (hk : k + 1 < pcs.length), PropOp arch prog g ops pcs[k] pcs[k + 1]) ∧
  (∃ last, pcs.getLast? = some last ∧ ops[last]? = some .Ret) ∧
  -- the `Jcc` comes right after its `CmpRI`
  (∀ k (hk : k + 1 < pcs.length) l, ops[pcs[k + 1]]? = some (.Jcc .Eq l) →
    ∃ (a : Std.U8) (imm : Std.I32), ops[pcs[k]]? = some (.CmpRI a imm)) ∧
  -- a check comes first
  (∀ k (hk : k + 1 < pcs.length) (a : Std.U8) (imm : Std.I32), ops[pcs[k + 1]]? ≠ some (.CmpRI a imm))

/-- **The code still loads the non-value** at step `j` or later (`MovRI retReg, NV`). -/
def Loads (ops : List mach.MachOp) (pcs : List Nat) (j : Nat) : Prop :=
  ∃ m, ∃ (hm : m < pcs.length), j ≤ m ∧ ∃ d imm, ops[pcs[m]]? = some (.MovRI d imm)

/-- Past an op that is not the load. -/
theorem Loads.next {ops : List mach.MachOp} {pcs : List Nat} {j : Nat} (h : Loads ops pcs j) {p : Nat}
    (hp : ∀ hj : j < pcs.length, pcs[j] = p) (hn : ∀ d imm, ops[p]? ≠ some (.MovRI d imm)) : Loads ops pcs (j + 1) := by
  obtain ⟨m, hm, hle, d, imm, h⟩ := h
  rcases Nat.lt_or_eq_of_le hle with h' | rfl
  · exact ⟨m, hm, h', d, imm, h⟩
  · rw [hp hm] at h
    exact absurd h (hn d imm)

/-- **A frame returns to a propagation code**: the op after its call starts an `L`-step code of
the program (the folded check, `CmpRI retReg, NV` first). -/
def PropSite (arch : MachEv.Arch) (prog : MachEv.Prog) (L : Nat) (fr : MachFrame) : Prop :=
  ∃ ops pcs, prog.funcs[fr.func]? = some ops ∧ PropCode arch prog fr.func ops pcs ∧
    pcs.length = L ∧ pcs[0]? = some fr.retOp ∧
    ∃ a imm, ops[fr.retOp]? = some (.CmpRI a imm) ∧ imm.bv.signExtend 64 = MachEv.theNonValue

/-- **The producer has a step at op `pc` of function `g`**: some step of some segment of `g` was pushed by a call at that
op, and the op is no `Label`. -/
def StepAt (P : WProg World) (g pc : Nat) : Prop :=
  g < P.nfun ∧ ∃ (ci : Std.Usize) (hs : ci.val < (P.X g).segs.val.length) (st : Nat) (c : _),
    st < (P.X g).segs.val[ci.val].steps.val.length ∧
    (P.W g).C ci st = some c ∧ c.pos.val = pc ∧ ∀ l, c.op ≠ .Label l

/-- **The op after a call, as the producer reads it** (N2, beside `PropSite`): it has a step for the check's `CmpRI` at
`a`, and goes over the `Jcc Eq` after it without one (the fold). -/
def RetSite (P : WProg World) (g a : Nat) : Prop :=
  0 < a ∧ StepAt P g a ∧ (∃ l, P.prog.opAt g (a + 1) = some (.Jcc .Eq l)) ∧ ¬ StepAt P g (a + 1)

/-- **The unwinding relation** at step `j` of an `L`-step propagation code. -/
def unwW (P : WProg World) (mabi : MachEv.Abi) (L j : Nat) (σs : State World)
    (σt : MachEv.State World) : Prop :=
  ∃ (e : Exception) (ops : List mach.MachOp) (pcs : List Nat) (hj : j < pcs.length),
    -- the source: its next step ends the run with `e`, after the events `pre` (`preOf`: a raising
    -- runtime call's `evBif`, which the target has already emitted)
    (∃ pre, stepEnds (low P.runtime P.code) σs (pre ++ [.evExit e]) (.exited e)) ∧
    -- the target's code
    pcs.length = L ∧ P.prog.funcs[σt.func]? = some ops ∧ PropCode P.arch P.prog σt.func ops pcs ∧
    σt.m.pc = pcs[j] ∧ σt.outcome = .running ∧
    -- its registers and flags
    ((σt.m.regs P.arch.retReg = MachEv.theNonValue ∨ Loads ops pcs j) ∧
      ∀ (a : Std.U8) (imm : Std.I32), ops[pcs[j]]? = some (.CmpRI a imm) →
        imm.bv.signExtend 64 = σt.m.regs P.arch.retReg) ∧
    (∀ l, ops[pcs[j]]? = some (.Jcc .Eq l) →
      σt.m.flags = some (σt.m.regs P.arch.retReg, σt.m.regs P.arch.retReg)) ∧
    -- the exception it carries
    σt.proc.pendingExit = none ∧ MachEv.ctxWord mabi σt .excClass ≠ 0 ∧
    (∃ e', MachEv.ExcOf P.arch mabi P.prog σt e' ∧ e'.cls = e.cls ∧ e'.reason = e.reason) ∧
    -- the frames below
    ∀ fr ∈ σt.frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp

/-! ## The steps of the code -/

/-- The architecture facts the code's steps use (`ArchOk`-style table facts): the return and heap
registers are neither SP, nor saved, nor the link register, nor clobbered by `Ret`, and differ. -/
structure UnwArch (arch : MachEv.Arch) (prog : MachEv.Prog) : Prop where
  retHeap : arch.retReg ≠ arch.heapReg
  retSp : arch.retReg ≠ arch.spReg
  heapSp : arch.heapReg ≠ arch.spReg
  retSaved : ∀ g, arch.retReg ∉ prog.saved arch g
  heapSaved : ∀ g, arch.heapReg ∉ prog.saved arch g
  retLr : ∀ lr slot, arch.lr = some (lr, slot) → arch.retReg ≠ lr
  heapLr : ∀ lr slot, arch.lr = some (lr, slot) → arch.heapReg ≠ lr
  retHavoc : arch.retReg ∉ arch.havoc
  heapHavoc : arch.heapReg ∉ arch.havoc

/-- The ops a propagation code runs as local machine steps. -/
def LocalOp : mach.MachOp → Prop
  | .CmpRI .. => True
  | .Jcc .. => True
  | .Label .. => True
  | .Jmp .. => True
  | .MovRI .. => True
  | _ => False

/-- **A local op's machine step is its `MachStep`**: no other edge of `MachEv` leaves an op of
`LocalOp`. -/
theorem localOp_step {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {tbl : MachEv.AbiTable World} {runtime : Runtime World} {s s' : MachEv.State World}
    {ev : Trace} {op : mach.MachOp} (hs : MachEvStep arch abi prog tbl runtime s ev s')
    (hop : prog.opAt s.func s.m.pc = some op) (hl : LocalOp op) :
    ev = [] ∧ ∃ ops m', prog.funcs[s.func]? = some ops ∧ MachStep ops s.m m' ∧
      s' = { s with m := m' } := by
  cases hs with
  | localOp _ hf hm _ => exact ⟨rfl, _, _, hf, hm, rfl⟩
  | rtCall _ hc _ _ =>
    unfold MachEv.AbiTable.calleeAt at hc
    rw [hop] at hc
    cases op <;> simp_all [LocalOp]
  | callFunc _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | callInd _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | callXret _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | ret _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | retTop _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | tailFunc _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | tailInd _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | xret _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | xretTop _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | frameNop _ ho =>
    rcases ho with ho | ho <;> rw [hop] at ho <;> cases ho <;> exact hl.elim
  | frameEnter _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | frameExit _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | trap _ ho => rw [hop] at ho; cases ho; exact hl.elim
  | jumpTable _ ho => rw [hop] at ho; cases ho; exact hl.elim

/-! ### The machine steps of the code's ops -/

section MachStepInv
variable {ops : List mach.MachOp} {m m' : MState}

theorem ms_label (hm : MachStep ops m m') {l : Std.U32} (h : ops[m.pc]? = some (.Label l)) :
    m' = m.adv := by
  cases hm <;> simp_all

theorem ms_cmpRI (hm : MachStep ops m m') {a : Std.U8} {imm : Std.I32}
    (h : ops[m.pc]? = some (.CmpRI a imm)) :
    m' = (m.setFlags (some (m.regs a.val, imm.bv.signExtend 64))).adv := by
  cases hm <;> simp_all

theorem ms_movRI (hm : MachStep ops m m') {d : Std.U8} {imm : Std.U64}
    (h : ops[m.pc]? = some (.MovRI d imm)) : m' = (m.set d.val imm.bv).adv := by
  cases hm <;> simp_all

theorem ms_jmp (hm : MachStep ops m m') {l : Std.U32} (h : ops[m.pc]? = some (.Jmp l)) :
    ∃ k, LabelAt ops l k ∧ m' = m.goto k := by
  cases hm with
  | jmp h1 hk => rw [h] at h1; cases h1; exact ⟨_, hk, rfl⟩
  | _ => simp_all

theorem ms_jcc (hm : MachStep ops m m') {c : mach.Cond} {l : Std.U32}
    (h : ops[m.pc]? = some (.Jcc c l)) :
    (m.condition c = some true ∧ ∃ k, LabelAt ops l k ∧ m' = m.goto k) ∨
      (m.condition c = some false ∧ m' = m.adv) := by
  cases hm with
  | jccTaken h1 hc hk => rw [h] at h1; cases h1; exact .inl ⟨hc, _, hk, rfl⟩
  | jccNot h1 hc => rw [h] at h1; cases h1; exact .inr ⟨hc, rfl⟩
  | _ => simp_all

end MachStepInv

section EvInv
variable {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable World} {runtime : Runtime World} {s s' : MachEv.State World} {ev : Trace}

/-- **`FrameExit` (nonzero) steps by `FrameExitPost`** and nothing else. -/
theorem frameExit_step (hs : MachEvStep arch abi prog tbl runtime s ev s') {fr : Std.U32}
    (hop : prog.opAt s.func s.m.pc = some (.FrameExit fr)) (hfr : fr.val ≠ 0) :
    ev = [] ∧ ∃ m', MachEv.FrameExitPost arch (prog.saved arch s.func) fr.val s.m m' ∧
      s' = { s with m := m' } := by
  cases hs with
  | localOp _ hf hm _ =>
    have h2 := hop
    simp [MachEv.Prog.opAt, hf] at h2
    cases hm <;> simp_all
  | rtCall _ hc _ _ =>
    unfold MachEv.AbiTable.calleeAt at hc
    rw [hop] at hc
    simp at hc
  | callFunc _ ho => rw [hop] at ho; cases ho
  | callInd _ ho => rw [hop] at ho; cases ho
  | callXret _ ho => rw [hop] at ho; cases ho
  | ret _ ho => rw [hop] at ho; cases ho
  | retTop _ ho => rw [hop] at ho; cases ho
  | tailFunc _ ho => rw [hop] at ho; cases ho
  | tailInd _ ho => rw [hop] at ho; cases ho
  | xret _ ho => rw [hop] at ho; cases ho
  | xretTop _ ho => rw [hop] at ho; cases ho
  | frameNop _ ho h0 =>
    rcases ho with ho | ho <;> rw [hop] at ho <;> cases ho
    exact absurd h0 hfr
  | frameEnter _ ho => rw [hop] at ho; cases ho
  | frameExit _ ho _ hp => rw [hop] at ho; cases ho; exact ⟨rfl, _, hp, rfl⟩
  | trap _ ho => rw [hop] at ho; cases ho
  | jumpTable _ ho => rw [hop] at ho; cases ho

/-- **`Ret` steps by `ret` into the caller or by `retTop`** and nothing else. -/
theorem ret_step (hs : MachEvStep arch abi prog tbl runtime s ev s')
    (hop : prog.opAt s.func s.m.pc = some .Ret) :
    ev = [] ∧
      ((∃ fr rest m', s.frames = fr :: rest ∧ MachEv.RetPost arch s.m (prog.consts fr.func) fr.retOp m' ∧
          s' = { s with m := m', func := fr.func, frames := rest, entered := true }) ∨
        (s.frames = [] ∧ s' = { s with outcome := .returned (s.m.regs arch.retReg) })) := by
  cases hs with
  | localOp _ hf hm _ =>
    have h2 := hop
    simp [MachEv.Prog.opAt, hf] at h2
    cases hm <;> simp_all
  | rtCall _ hc _ _ =>
    unfold MachEv.AbiTable.calleeAt at hc
    rw [hop] at hc
    simp at hc
  | callFunc _ ho => rw [hop] at ho; cases ho
  | callInd _ ho => rw [hop] at ho; cases ho
  | callXret _ ho => rw [hop] at ho; cases ho
  | ret _ _ hfr _ _ hp => exact ⟨rfl, .inl ⟨_, _, _, hfr, hp, rfl⟩⟩
  | retTop _ _ hfr _ => exact ⟨rfl, .inr ⟨hfr, rfl⟩⟩
  | tailFunc _ ho => rw [hop] at ho; cases ho
  | tailInd _ ho => rw [hop] at ho; cases ho
  | xret _ ho => rw [hop] at ho; cases ho
  | xretTop _ ho => rw [hop] at ho; cases ho
  | frameNop _ ho => rcases ho with ho | ho <;> rw [hop] at ho <;> cases ho
  | frameEnter _ ho => rw [hop] at ho; cases ho
  | frameExit _ ho => rw [hop] at ho; cases ho
  | trap _ ho => rw [hop] at ho; cases ho
  | jumpTable _ ho => rw [hop] at ho; cases ho

end EvInv

/-! ### What the code's steps keep -/

section Keep
variable {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog} {s s' : MachEv.State World}

theorem ctxWord_congr (hm : s'.m.mem = s.m.mem) (hp : s'.proc = s.proc) (f : MachEv.CtxField) :
    MachEv.ctxWord abi s' f = MachEv.ctxWord abi s f := by
  unfold MachEv.ctxWord; rw [hm, hp]

theorem heapView_congr (hm : s'.m.mem = s.m.mem)
    (hh : s'.m.regs arch.heapReg = s.m.regs arch.heapReg) (hp : s'.proc = s.proc) :
    MachEv.heapView arch prog s' = MachEv.heapView arch prog s := by
  unfold MachEv.heapView; rw [hm, hh, hp]

theorem excOf_congr (hm : s'.m.mem = s.m.mem)
    (hh : s'.m.regs arch.heapReg = s.m.regs arch.heapReg) (hp : s'.proc = s.proc) {e : Exception} :
    MachEv.ExcOf arch abi prog s' e ↔ MachEv.ExcOf arch abi prog s e := by
  unfold MachEv.ExcOf
  rw [ctxWord_congr hm hp, ctxWord_congr hm hp, ctxWord_congr hm hp, heapView_congr hm hh hp, hp]

/-- Two exceptions the same state records have the same class and reason. -/
theorem excOf_same {e₁ e₂ : Exception} (h₁ : MachEv.ExcOf arch abi prog s e₁)
    (h₂ : MachEv.ExcOf arch abi prog s e₂) : e₁.cls = e₂.cls ∧ e₁.reason = e₂.reason :=
  ⟨Option.some.inj (h₁.1.symm.trans h₂.1), FullRepr.functional h₁.2.1 h₂.2.1⟩

theorem strip_of {e₁ e₂ : Exception} (h₁ : e₁.cls = e₂.cls) (h₂ : e₁.reason = e₂.reason) :
    e₁.strip = e₂.strip := by
  obtain ⟨c₁, r₁, t₁⟩ := e₁
  obtain ⟨c₂, r₂, t₂⟩ := e₂
  simp only at h₁ h₂
  subst h₁ h₂
  rfl

end Keep

/-- What the source owes is the events of its last step before the exit. -/
theorem preOf_of {P : WProg World} {σs : State World} {pre : Trace} {e : Exception}
    (h : stepEnds (low P.runtime P.code) σs (pre ++ [.evExit e]) (.exited e)) : preOf P σs = pre := by
  unfold preOf
  rw [show low P.runtime P.code σs = _ from h]
  simp

/-- **One op of the code keeps the relation**: the next state keeps the function, frames, outcome,
process, memory and heap register, holds the non-value or has it still loaded, is at the next op, and has the compare's
flags if that op is the `Jcc`. -/
theorem unwW_next {P : WProg World} {mabi : MachEv.Abi} {L j : Nat} {σs : State World}
    {σt σt' : MachEv.State World} {e : Exception} {ops : List mach.MachOp} {pcs : List Nat}
    (hjl : j + 1 < pcs.length)
    (hsrc : ∃ pre, stepEnds (low P.runtime P.code) σs (pre ++ [.evExit e]) (.exited e))
    (hlen : pcs.length = L)
    (hops : P.prog.funcs[σt.func]? = some ops) (hpc : PropCode P.arch P.prog σt.func ops pcs)
    (hrun : σt.outcome = .running) (hpend : σt.proc.pendingExit = none)
    (hcls : MachEv.ctxWord mabi σt .excClass ≠ 0)
    (hexc : ∃ e', MachEv.ExcOf P.arch mabi P.prog σt e' ∧ e'.cls = e.cls ∧ e'.reason = e.reason)
    (hfr : ∀ fr ∈ σt.frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp)
    (hfunc : σt'.func = σt.func) (hfrs : σt'.frames = σt.frames) (hout : σt'.outcome = σt.outcome)
    (hp : σt'.proc = σt.proc) (hm : σt'.m.mem = σt.m.mem)
    (hh : σt'.m.regs P.arch.heapReg = σt.m.regs P.arch.heapReg)
    (hr : σt'.m.regs P.arch.retReg = MachEv.theNonValue ∨ Loads ops pcs (j + 1)) (hpc' : σt'.m.pc = pcs[j + 1])
    (hfl : ∀ l, ops[pcs[j + 1]]? = some (.Jcc .Eq l) →
      σt'.m.flags = some (σt'.m.regs P.arch.retReg, σt'.m.regs P.arch.retReg)) :
    unwW P mabi L (j + 1) σs σt' := by
  refine ⟨e, ops, pcs, hjl, hsrc, hlen, by rw [hfunc]; exact hops, by rw [hfunc]; exact hpc, hpc',
    by rw [hout]; exact hrun, ⟨hr, fun a imm h => absurd h (hpc.2.2.2.2 j hjl a imm)⟩, hfl, by rw [hp]; exact hpend, by rw [ctxWord_congr hm hp]; exact hcls,
    ?_, by rw [hfrs]; exact hfr⟩
  obtain ⟨e', h₁, h₂, h₃⟩ := hexc
  exact ⟨e', (excOf_congr hm hh hp).2 h₁, h₂, h₃⟩

/-- **`UnwStepM` for the concrete relation** (EXC-UNWIND-MULTI): every op of a propagation code
keeps `unwW` with no event and no deeper target; its `Ret` lands in the caller's propagation code
(`PropSite`, a contract of `unwind L'`, one frame shallower) or, from the last frame, returns the
non-value with the exception recorded, which ends exactly as the source does up to the stack
trace (`Exit`, the running bit dropped). -/
theorem unwStep_of (P : WProg World) (mabi : MachEv.Abi)
    (hP : P.unw = unwW P mabi) (hA : UnwArch P.arch P.prog) : UnwStepM P mabi := by
  intro L j σs σt ev σt' _ hj hu hs
  have hu' := hu
  rw [hP] at hu'
  obtain ⟨e, ops, pcs, hjl, hsrc, hlen, hops, hpc, hpcj, hrun, ⟨hret, hchk⟩, hflg, hpend, hcls, hexc,
    hfr⟩ := hu'
  have hpc0 := hpc
  obtain ⟨_, hstep, ⟨last, hlast, hlastOp⟩, hjcc, -⟩ := hpc0
  constructor
  · intro hj1
    have hj1' : j + 1 < pcs.length := by omega
    have hpo := hstep j hj1'
    have hjc : ∀ l, ops[pcs[j + 1]]? = some (.Jcc .Eq l) → ∃ (a : Std.U8) (imm : Std.I32),
        ops[pcs[j]]? = some (.CmpRI a imm) := fun l h => hjcc j hj1' l h
    generalize hp0 : pcs[j] = p0 at hpo hpcj hjc
    generalize hp1 : pcs[j + 1] = p1 at hpo hjc ⊢
    have hopAt : ∀ op, ops[p0]? = some op → P.prog.opAt σt.func σt.m.pc = some op := by
      intro op h; simp [MachEv.Prog.opAt, hops, hpcj, h]
    have keep : (∀ d imm, ops[p0]? ≠ some (.MovRI d imm)) →
        σt.m.regs P.arch.retReg = MachEv.theNonValue ∨ Loads ops pcs (j + 1) :=
      fun hn => hret.imp_right fun h => h.next (fun _ => hp0) hn
    rw [hP]
    cases hpo with
    | cmp hop ha himm =>
      obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      have hm' := ms_cmpRI hm (by rw [hpcj]; exact hop); subst hm'
      refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
      exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl rfl
        (keep (by simp [hop])) (by simp [MState.adv, MState.setFlags, hpcj, hp1]) (fun _ _ => by
          simp [MState.adv, MState.setFlags, ha, hchk _ _ (by rw [hp0]; exact hop)])
    | jcc hop hk huniq =>
      obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      have hfl := hflg _ (by rw [hp0]; exact hop)
      rcases ms_jcc hm (by rw [hpcj]; exact hop) with ⟨_, k', hk', rfl⟩ | ⟨hc, _⟩
      · have := huniq k' hk'; subst this
        refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
        exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl rfl
          (keep (by simp [hop])) (by simp [MState.goto, hp1]) (fun _ _ => by simpa [MState.goto] using hfl)
      · simp [MState.condition, hfl, cmpCond] at hc
    | label hop =>
      obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      have hm' := ms_label hm (by rw [hpcj]; exact hop); subst hm'
      refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
      exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl rfl
        (keep (by simp [hop])) (by simp [MState.adv, hpcj, hp1]) (fun l hl => by
          obtain ⟨_, _, h⟩ := hjc l (by rw [← hp1]; exact hl)
          rw [hop] at h; cases h)
    | jmp hop hk huniq =>
      obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      obtain ⟨k', hk', rfl⟩ := ms_jmp hm (by rw [hpcj]; exact hop)
      have := huniq k' hk'; subst this
      refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
      exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl rfl
        (keep (by simp [hop])) (by simp [MState.goto, hp1]) (fun l hl => by
          obtain ⟨_, _, h⟩ := hjc l (by rw [← hp1]; exact hl)
          rw [hop] at h; cases h)
    | movNV hop hd himm =>
      obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      have hm' := ms_movRI hm (by rw [hpcj]; exact hop); subst hm'
      refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
      exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl
        (by simp [MState.adv, MState.set, hd, Function.update_of_ne hA.retHeap.symm])
        (.inl (by simp [MState.adv, MState.set, hd, himm])) (by simp [MState.adv, MState.set, hpcj, hp1])
        (fun l hl => by
          obtain ⟨_, _, h⟩ := hjc l (by rw [← hp1]; exact hl)
          rw [hop] at h; cases h)
    | frameExit hop _ hnz =>
      obtain ⟨rfl, m', hpost, rfl⟩ := frameExit_step hs (hopAt _ hop) hnz
      obtain ⟨_, _, _, hkeep, hmem, hpcm, _⟩ := hpost
      refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
      exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl hmem
        (hkeep _ hA.heapSp (hA.heapSaved _) hA.heapLr)
        ((keep (by simp [hop])).imp_left (hkeep _ hA.retSp (hA.retSaved _) hA.retLr).trans)
        (by rw [hpcm, hpcj, hp1])
        (fun l hl => by
          obtain ⟨_, _, h⟩ := hjc l (by rw [← hp1]; exact hl)
          rw [hop] at h; cases h)
  · intro hj1
    have hjl' : j = pcs.length - 1 := by omega
    have hlastEq : pcs[j] = last := by
      rw [List.getLast?_eq_getElem?, ← hjl', List.getElem?_eq_getElem hjl] at hlast
      exact Option.some.inj hlast
    have hret : σt.m.regs P.arch.retReg = MachEv.theNonValue := by
      refine hret.resolve_right fun ⟨m, hm, hle, d, imm, h⟩ => ?_
      obtain rfl : m = j := by omega
      rw [hlastEq, hlastOp] at h
      cases h
    have hopR : P.prog.opAt σt.func σt.m.pc = some .Ret := by
      simp [MachEv.Prog.opAt, hops, hpcj, hlastEq, hlastOp]
    obtain ⟨rfl, hr⟩ := ret_step hs hopR
    rcases hr with ⟨fr, rest, m', hfrs, hpost, rfl⟩ | ⟨hfrs, rfl⟩
    · -- into the caller's propagation code
      obtain ⟨L', hL', ⟨ops', pcs', hf', hpc', hlen', h0, a, imm, hcmp, himm⟩, -⟩ :=
        hfr fr (by rw [hfrs]; exact List.mem_cons_self ..)
      obtain ⟨_, hkeep, hmem, hpcm, _⟩ := hpost
      have hpos' : 0 < pcs'.length := hpc'.1
      have h00 : pcs'[0] = fr.retOp := by
        rw [List.getElem?_eq_getElem hpos'] at h0; exact Option.some.inj h0
      have hh : m'.regs P.arch.heapReg = σt.m.regs P.arch.heapReg :=
        hkeep _ hA.heapHavoc hA.heapSp
      have hcw : ∀ f, MachEv.ctxWord mabi
          { σt with m := m', func := fr.func, frames := rest, entered := true } f =
          MachEv.ctxWord mabi σt f := ctxWord_congr hmem rfl
      have hex : ∀ e₀, MachEv.ExcOf P.arch mabi P.prog
          { σt with m := m', func := fr.func, frames := rest, entered := true } e₀ ↔
          MachEv.ExcOf P.arch mabi P.prog σt e₀ := by
        intro _; apply excOf_congr hmem hh; rfl
      refine ⟨σs, [], .inr ⟨rfl, rfl, by simp [wdepth, hfrs, hrun]⟩, .inr ⟨L', ⟨hL', ?_⟩, erase_append_nil _⟩⟩
      rw [hP]
      refine ⟨e, ops', pcs', hpos', hsrc, hlen', hf', hpc', by rw [hpcm, h00], hrun,
        ⟨.inl ((hkeep _ hA.retHavoc hA.retSp).trans hret), fun a' imm' h => ?_⟩, fun l hl => ?_, hpend,
        by rw [hcw]; exact hcls, ?_, ?_⟩
      · rw [h00, hcmp] at h
        cases h
        exact himm.trans ((hkeep _ hA.retHavoc hA.retSp).trans hret).symm
      · rw [h00, hcmp] at hl; cases hl
      · obtain ⟨e', h₁, h₂, h₃⟩ := hexc
        exact ⟨e', (hex e').2 h₁, h₂, h₃⟩
      · intro fr' hfr'
        exact hfr fr' (by rw [hfrs]; exact List.mem_cons_of_mem _ hfr')
    · -- the last frame returns the non-value: the run ends as the source's
      refine ⟨σs, [], .inr ⟨rfl, rfl, by simp [wdepth, hfrs, hrun]⟩, .inl ⟨⟨by simp, ?_, ?_⟩, erase_append_nil _⟩⟩
      · intro w hw _
        simp only at hw
        cases hw
        obtain ⟨e', hexc', -⟩ := hexc
        exact ⟨fun h => absurd hret h, fun _ _ => ⟨e', (excOf_congr rfl rfl rfl).2 hexc'⟩⟩
      intro output final hE
      obtain ⟨pre, hpre⟩ := hsrc
      obtain ⟨e', hexc', hc₁, hc₂⟩ := hexc
      cases hE with
      | returned hw _ hr' =>
        simp only at hw
        cases hw
        rw [hret] at hr'
        exact (FullRepr.not_theNonValue hr').elim
      | uncaught _ _ _ exc =>
        obtain ⟨h₁, h₂⟩ := excOf_same exc hexc'
        have hst := strip_of (h₁.trans hc₁) (h₂.trans hc₂)
        refine ⟨0, [], σs, pre ++ [.evExit _], .nil σs, ⟨pre ++ [.evExit e], .exited e, hpre, ?_, ?_⟩,
          by rw [preOf_of hpre]; rfl⟩
        · simp [Event.strip, hst]
        · simp [Final.strip, hst]
      | nonValueNormal _ _ h0 => exact (hcls h0).elim

end BeamcProofs.RouteB.Checker.CutUnwind
