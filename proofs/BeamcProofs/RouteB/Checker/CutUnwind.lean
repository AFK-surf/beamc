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
between. `PropOp` is one such op and the op after it, `PropCode` the run of them ending at `Ret` (`PropOps.lean`).
A `Label` is a machine step (`MachStep.label`), so the code's length `L` counts the labels; the
lengths a program uses are `WProg.ulens`.

**The relation** (`unwW L j σs σt`): the source ends with the uncaught exit `e` (one step,
`FullMachine.unwind` with no handler: `stepEnds`), after events `pre` the target has already
emitted (`CutWhole.preOf`, what is owed: a raising runtime call's `evBif`); the target is at step `j` of an `L`-step
propagation code of its function, running, `retReg` holding the non-value or, before the code's `MovRI`, the word
its check compares with (`0` after a packed resolver; RAISE-RESOLVER) in the register the check reads (`Carries`: after a
failed addition or subtraction moves and reloads come before the check, ARITH-CALL-RUN), equal flags when the step is
the `Jcc`, no pending exit, a nonzero exception class and the exception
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

/-- **An op between a failed addition or subtraction and its check** (ARITH-CALL-RUN): a move, a reload, or the check
against the non-value. -/
inductive WinOp : mach.MachOp → Prop where
  | move {d s : Std.U8} : WinOp (.MovRR d s)
  | load {d b : Std.U8} {o : Std.I32} : WinOp (.Load d b o)
  | check {a : Std.U8} {imm : Std.I32} : imm.bv.signExtend 64 = MachEv.theNonValue → WinOp (.CmpRI a imm)

/-- A move or a reload. -/
def IsMove : mach.MachOp → Prop
  | .MovRR .. => True
  | .Load .. => True
  | _ => False

/-- A move, a reload or a compare: the ops a check is made of. -/
def IsWin : mach.MachOp → Prop
  | .MovRR .. => True
  | .Load .. => True
  | .CmpRI .. => True
  | _ => False

/-- **One op the target runs while it unwinds**: a propagation code's, or one of an arithmetic call's window. -/
def RunOp (arch : MachEv.Arch) (prog : MachEv.Prog) (g : Nat) (ops : List mach.MachOp) (pc pc' : Nat) : Prop :=
  PropOp arch prog g ops pc pc' ∨ ∃ op, ops[pc]? = some op ∧ WinOp op ∧ pc' = pc + 1

/-- An op of no window is a propagation code's. -/
theorem RunOp.std {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {ops : List mach.MachOp} {a b : Nat}
    (h : RunOp arch prog g ops a b) (hn : ∀ op, ops[a]? = some op → ¬ IsWin op) : PropOp arch prog g ops a b := by
  rcases h with h | ⟨op, hop, hw, -⟩
  · exact h
  · exact absurd (by cases hw <;> trivial) (hn op hop)

/-- **The check ahead reads register `r` and wants `v` there**: over reloads, and back through the moves. -/
inductive Carries (ops : List mach.MachOp) (pcs : List Nat) : Nat → Nat → BitVec 64 → Prop where
  | cmp {j p} {a : Std.U8} {imm : Std.I32} : pcs[j]? = some p → ops[p]? = some (.CmpRI a imm) →
      Carries ops pcs j a.val (imm.bv.signExtend 64)
  | move {j p v} {d s : Std.U8} : pcs[j]? = some p → ops[p]? = some (.MovRR d s) →
      Carries ops pcs (j + 1) d.val v → Carries ops pcs j s.val v
  | load {j p r v} {d b : Std.U8} {o : Std.I32} : pcs[j]? = some p → ops[p]? = some (.Load d b o) →
      Carries ops pcs (j + 1) r v → Carries ops pcs j r v

/-- **The op at `p` leaves in `r` what the check after it reads**: a move into `r`, or a reload of another register. -/
def Passes (ops : List mach.MachOp) (p r : Nat) : Prop :=
  (∃ d s : Std.U8, ops[p]? = some (.MovRR d s) ∧ d.val = r) ∨
    ∃ (d b : Std.U8) (o : Std.I32), ops[p]? = some (.Load d b o) ∧ d.val ≠ r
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

/-- **The code the target unwinds through**: a `PropCode` (`PropCode.run`), or one behind the window of a failed addition
or subtraction. -/
structure RunCode (arch : MachEv.Arch) (prog : MachEv.Prog) (g : Nat) (ops : List mach.MachOp)
    (pcs : List Nat) : Prop where
  pos : 0 < pcs.length
  steps : ∀ k (hk : k + 1 < pcs.length), RunOp arch prog g ops pcs[k] pcs[k + 1]
  ret : ∃ last, pcs.getLast? = some last ∧ ops[last]? = some .Ret
  /-- The `Jcc` comes right after its `CmpRI`. -/
  jcc : ∀ k (hk : k + 1 < pcs.length) l, ops[pcs[k + 1]]? = some (.Jcc .Eq l) →
    ∃ (a : Std.U8) (imm : Std.I32), ops[pcs[k]]? = some (.CmpRI a imm)
  /-- The window comes first. -/
  win : ∀ k (hk : k + 1 < pcs.length) op, ops[pcs[k + 1]]? = some op → IsWin op →
    ∃ o, ops[pcs[k]]? = some o ∧ IsMove o
  /-- What the check reads is passed on to it. -/
  pass : ∀ k (hk : k + 1 < pcs.length) r v, Carries ops pcs (k + 1) r v → Passes ops pcs[k] r
  /-- After the window the code loads the non-value. -/
  loads : ∀ k (hk : k + 1 < pcs.length) op, ops[pcs[k]]? = some op → IsMove op → Loads ops pcs (k + 1)
  /-- No move and no reload writes the heap register. -/
  heap : ∀ k (hk : k < pcs.length) (d : Std.U8), ((∃ s, ops[pcs[k]]? = some (.MovRR d s)) ∨
    ∃ b o, ops[pcs[k]]? = some (.Load d b o)) → d.val ≠ arch.heapReg
  /-- No move and no reload writes SP or an unsaved CSR. -/
  free : ∀ k (hk : k < pcs.length) (d : Std.U8), ((∃ s, ops[pcs[k]]? = some (.MovRR d s)) ∨
    ∃ b o, ops[pcs[k]]? = some (.Load d b o)) →
    d.val ≠ arch.spReg ∧ (d.val ∈ arch.csrs → d.val ∈ prog.saved arch g)
  /-- The frame is popped at most once. -/
  once : ∀ k m (hk : k < pcs.length) (hm : m < pcs.length), k < m → ∀ f f', ops[pcs[k]]? = some (.FrameExit f) →
    ops[pcs[m]]? ≠ some (.FrameExit f')

/-- Past an op of no window comes none of a window. -/
theorem RunCode.next_std {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {ops : List mach.MachOp}
    {pcs : List Nat} (h : RunCode arch prog g ops pcs) {k : Nat} (hk : k + 1 < pcs.length)
    (hn : ∀ op, ops[pcs[k]]? = some op → ¬ IsWin op) : ∀ op, ops[pcs[k + 1]]? = some op → ¬ IsWin op := by
  intro op hop hw
  obtain ⟨o, ho, hm⟩ := h.win k hk op hop hw
  refine hn o ho ?_
  cases o <;> first | trivial | exact hm.elim

/-- The check ahead starts with a compare, a move or a reload. -/
theorem Carries.isWin {ops : List mach.MachOp} {pcs : List Nat} {j r : Nat} {v : BitVec 64}
    (h : Carries ops pcs j r v) : ∃ p op, pcs[j]? = some p ∧ ops[p]? = some op ∧ IsWin op := by
  cases h with
  | cmp h1 h2 => exact ⟨_, _, h1, h2, trivial⟩
  | move h1 h2 _ => exact ⟨_, _, h1, h2, trivial⟩
  | load h1 h2 _ => exact ⟨_, _, h1, h2, trivial⟩

/-- No check is ahead of an op that is none of its own. -/
theorem no_carries {ops : List mach.MachOp} {pcs : List Nat} {j r : Nat} {v : BitVec 64}
    (hn : ∀ p op, pcs[j]? = some p → ops[p]? = some op → ¬ IsWin op) : ¬ Carries ops pcs j r v := by
  intro h
  obtain ⟨p, op, h1, h2, h3⟩ := h.isWin
  exact hn p op h1 h2 h3

/-- A propagation code's op is no move and no reload. -/
theorem PropOp.not_move {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {ops : List mach.MachOp} {a b : Nat}
    (h : PropOp arch prog g ops a b) {op : mach.MachOp} (hop : ops[a]? = some op) : ¬ IsMove op := by
  cases h with
  | cmp h _ _ | jcc h _ _ | label h | jmp h _ _ | movNV h _ _ | frameExit h _ _ =>
    rw [hop] at h
    cases h
    exact id

section Strict
variable {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {ops : List mach.MachOp} {pcs : List Nat}

/-- No op of a propagation code is a move or a reload. -/
theorem PropCode.not_move (h : PropCode arch prog g ops pcs) {k : Nat} (hk : k < pcs.length) {op : mach.MachOp}
    (hop : ops[pcs[k]]? = some op) : ¬ IsMove op := by
  obtain ⟨-, st, ⟨last, hl, hr⟩, -⟩ := h
  rcases Nat.lt_or_ge (k + 1) pcs.length with h | h
  · exact (st k h).not_move hop
  · have e : pcs[k] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = k by omega, List.getElem?_eq_getElem hk] at hl
      exact Option.some.inj hl
    rw [e, hr] at hop
    cases hop
    exact id

/-- Past its first op a propagation code has no check. -/
theorem PropCode.no_carries (h : PropCode arch prog g ops pcs) {k : Nat} (hk : k + 1 < pcs.length) {r : Nat}
    {v : BitVec 64} : ¬ Carries ops pcs (k + 1) r v := by
  refine CutUnwind.no_carries fun p op hp hop hw => ?_
  rw [List.getElem?_eq_getElem hk] at hp
  cases Option.some.inj hp
  cases op with
  | CmpRI a imm => exact h.2.2.2.2.1 k hk a imm hop
  | MovRR _ _ => exact h.not_move hk hop trivial
  | Load _ _ _ => exact h.not_move hk hop trivial
  | _ => exact hw

/-- **A propagation code is one the target can run through.** -/
theorem PropCode.run (h : PropCode arch prog g ops pcs) : RunCode arch prog g ops pcs where
  pos := h.1
  steps k hk := .inl (h.2.1 k hk)
  ret := h.2.2.1
  jcc := h.2.2.2.1
  win k hk op hop hw := by
    exfalso
    cases op with
    | CmpRI a imm => exact h.2.2.2.2.1 k hk a imm hop
    | MovRR _ _ => exact h.not_move hk hop trivial
    | Load _ _ _ => exact h.not_move hk hop trivial
    | _ => exact hw
  pass k hk _ _ hc := (h.no_carries hk hc).elim
  loads k hk _ hop hm := (h.not_move (Nat.lt_of_succ_lt hk) hop hm).elim
  heap k hk d := by
    rintro (⟨_, h'⟩ | ⟨_, _, h'⟩)
    · exact (h.not_move hk h' trivial).elim
    · exact (h.not_move hk h' trivial).elim
  free k hk d := by
    rintro (⟨_, h'⟩ | ⟨_, _, h'⟩)
    · exact (h.not_move hk h' trivial).elim
    · exact (h.not_move hk h' trivial).elim
  once := h.2.2.2.2.2

/-- **From any non-window op on, the rest of a `RunCode` is a `PropCode`.** -/
theorem RunCode.prop_after {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {ops : List mach.MachOp}
    {pcs : List Nat} (h : RunCode arch prog g ops pcs) {j : Nat} (hj : j < pcs.length)
    (hn : ∀ op, ops[pcs[j]]? = some op → ¬ IsWin op) : PropCode arch prog g ops (pcs.drop j) := by
  have nwin : ∀ k (hk : j + k < pcs.length) op, ops[pcs[j + k]]? = some op → ¬ IsWin op := by
    intro k
    induction k with
    | zero => exact fun _ => hn
    | succ k ih =>
      intro hk
      exact h.next_std (by omega) (ih (by omega))
  have hd : (pcs.drop j).length = pcs.length - j := List.length_drop
  refine ⟨by omega, fun k hk => ?_, ?_, fun k hk l hl => ?_, fun k hk a imm ha => ?_,
    fun k m hk hm hkm f f' hf hf' => ?_⟩
  · have hlt : j + k + 1 < pcs.length := by omega
    have e1 : (pcs.drop j)[k]'(by omega) = pcs[j + k]'(by omega) := List.getElem_drop
    have e2 : (pcs.drop j)[k + 1]'(by omega) = pcs[j + k + 1]'hlt := by
      simp [List.getElem_drop, Nat.add_assoc]
    rw [e1, e2]
    exact (h.steps (j + k) hlt).std (nwin k (by omega))
  · obtain ⟨last, hl, hr⟩ := h.ret
    refine ⟨last, ?_, hr⟩
    rw [List.getLast?_drop]
    rw [if_neg (by omega)]
    exact hl
  · have hlt : j + k + 1 < pcs.length := by omega
    have e1 : (pcs.drop j)[k]'(by omega) = pcs[j + k]'(by omega) := List.getElem_drop
    have e2 : (pcs.drop j)[k + 1]'(by omega) = pcs[j + k + 1]'hlt := by
      simp [List.getElem_drop, Nat.add_assoc]
    rw [e2] at hl
    rw [e1]
    exact h.jcc (j + k) hlt l hl
  · have hlt : j + k + 1 < pcs.length := by omega
    have e2 : (pcs.drop j)[k + 1]'(by omega) = pcs[j + k + 1]'hlt := by
      simp [List.getElem_drop, Nat.add_assoc]
    rw [e2] at ha
    exact nwin (k + 1) hlt (.CmpRI a imm) ha trivial
  · have hk' : j + k < pcs.length := by omega
    have hm' : j + m < pcs.length := by omega
    rw [List.getElem_drop] at hf hf'
    exact h.once (j + k) (j + m) hk' hm' (by omega) f f' hf hf'

/-- **What a propagation code's first op asks**: only its own check reads a register, the return register. -/
theorem PropCode.carries_zero (h : PropCode arch prog g ops pcs) {p : Nat} (h0 : pcs[0]? = some p) {r : Nat}
    {v : BitVec 64} (hc : Carries ops pcs 0 r v) :
    r = arch.retReg ∧ ∃ (a : Std.U8) (imm : Std.I32), ops[p]? = some (.CmpRI a imm) ∧ imm.bv.signExtend 64 = v := by
  have hpos : 0 < pcs.length := h.1
  have e0 : pcs[0] = p := by
    rw [List.getElem?_eq_getElem hpos] at h0
    exact Option.some.inj h0
  generalize hz : (0 : Nat) = z at hc
  cases hc with
  | cmp h1 h2 =>
    subst hz
    rw [h0] at h1
    cases Option.some.inj h1
    refine ⟨?_, _, _, h2, rfl⟩
    rcases Nat.lt_or_ge (0 + 1) pcs.length with h3 | h3
    · have hs := h.2.1 0 h3
      rw [e0] at hs
      generalize hq : pcs[0 + 1] = q at hs
      cases hs with
      | cmp h _ _ => rw [h2] at h; cases h; assumption
      | jcc h _ _ | label h | jmp h _ _ | movNV h _ _ | frameExit h _ _ => rw [h2] at h; cases h
    · obtain ⟨last, hl, hr⟩ := h.2.2.1
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = 0 by omega, h0] at hl
      cases Option.some.inj hl
      rw [h2] at hr
      cases hr
  | move h1 h2 _ =>
    subst hz
    rw [h0] at h1
    cases Option.some.inj h1
    exact (h.not_move hpos (op := .MovRR _ _) (by rw [e0]; exact h2) trivial).elim
  | load h1 h2 _ =>
    subst hz
    rw [h0] at h1
    cases Option.some.inj h1
    exact (h.not_move hpos (op := .Load _ _ _) (by rw [e0]; exact h2) trivial).elim

end Strict

/-- **Past an op that is no move and no reload there is no check ahead.** -/
theorem RunCode.no_carries {arch : MachEv.Arch} {prog : MachEv.Prog} {g : Nat} {ops : List mach.MachOp}
    {pcs : List Nat} (h : RunCode arch prog g ops pcs) {k : Nat} (hk : k + 1 < pcs.length) {op : mach.MachOp}
    (hop : ops[pcs[k]]? = some op) (hn : ¬ IsMove op) {r : Nat} {v : BitVec 64} : ¬ Carries ops pcs (k + 1) r v := by
  intro hc
  rcases h.pass k hk _ _ hc with ⟨_, _, h', -⟩ | ⟨_, _, _, h', -⟩ <;>
    · rw [hop] at h'
      cases h'
      exact hn trivial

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

/-- The code checks a call's exception itself (`own_check_at`): `CmpRI cret, NV; Jcc Eq l` jumping to non-prop `l`. -/
/-- The call at `pc` is checked locally (either `own_check_at` with non-propagating `Jcc Eq, l`, or a `CallInd`
followed by `Label l_chk; CmpRI cret, TERM_THE_NON_VALUE; Jcc Eq, l` where `prop_block l ≠ ok true`, as in
`resolver_handler_call_at`'s cold trampoline return target `l_chk`). -/
def LocalCheck (P : WProg World) (g pc : Nat) : Prop :=
  (∃ (q : Std.Usize) (l : Std.U32), q.val = pc ∧
    BeamcCore.CertCheck.mach_verify.segprod.own_check_at (Aeneas.Std.alloc.vec.Vec.deref (P.W g).mf.ops) (P.W g).p0.ri.cret q =
      Aeneas.Std.Result.ok true ∧
    (P.W g).mf.ops.val[pc + 2]? = some (.Jcc .Eq l) ∧
    BeamcCore.CertCheck.mach_verify.segprod.prop_block (P.W g).p0 (P.W g).mf l ≠ Aeneas.Std.Result.ok true) ∨
    ∃ (r : Std.U8) (n : Std.U32) (l_chk l : Std.U32) (imm : Std.I32),
      (P.W g).mf.ops.val[pc]? = some (.CallInd r n) ∧
      (P.W g).mf.ops.val[pc + 1]? = some (.Label l_chk) ∧
      (P.W g).mf.ops.val[pc + 2]? = some (.CmpRI (P.W g).p0.ri.cret imm) ∧
      Std.IScalar.hcast .U64 (Std.IScalar.cast .I64 imm) =
        BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE ∧
      (P.W g).mf.ops.val[pc + 3]? = some (.Jcc .Eq l) ∧
      BeamcCore.CertCheck.mach_verify.segprod.prop_block (P.W g).p0 (P.W g).mf l ≠ Aeneas.Std.Result.ok true

/-- Compatibility alias for `LocalCheck` (now includes the `CallInd` + `Label l_chk` arm directly). -/
abbrev LocalCheckOrLabel (P : WProg World) (g pc : Nat) : Prop :=
  LocalCheck P g pc

/-- **The op after a call, as the producer reads it** (N2, beside `PropSite`): it has a step for the check's `CmpRI` at
`a`, and goes over the `Jcc Eq` after it without one (the fold). -/
def RetSite (P : WProg World) (g a : Nat) : Prop :=
  0 < a ∧ StepAt P g a ∧ (∃ l, P.prog.opAt g (a + 1) = some (.Jcc .Eq l)) ∧ ¬ StepAt P g (a + 1)

/-- **The code checks the call at `pc` for an exception itself** (U1), as the producer reads it (`segprod.rs`
`own_check`): the next two ops compare the returned word with the non-value and branch on it (`own_check_at`), and the
branch does not lead to a propagation block (`prop_block`), so the check is not folded and the source takes the call's
exception edge inside the function. `OwnCheck.lean`: the producer's flag at the call says exactly this. -/
def LocalCheck (P : WProg World) (g pc : Nat) : Prop :=
  ∃ (q : Std.Usize) (l : Std.U32), q.val = pc ∧
    BeamcCore.CertCheck.mach_verify.segprod.own_check_at (Aeneas.Std.alloc.vec.Vec.deref (P.W g).mf.ops) (P.W g).p0.ri.cret q =
      Aeneas.Std.Result.ok true ∧
    (P.W g).mf.ops.val[pc + 2]? = some (.Jcc .Eq l) ∧
    BeamcCore.CertCheck.mach_verify.segprod.prop_block (P.W g).p0 (P.W g).mf l ≠ Aeneas.Std.Result.ok true

/-- **The unwinding relation** at step `j` of an `L`-step propagation code. -/
def unwW (P : WProg World) (mabi : MachEv.Abi) (L j : Nat) (σs : State World)
    (σt : MachEv.State World) : Prop :=
  ∃ (e : Exception) (ops : List mach.MachOp) (pcs : List Nat) (hj : j < pcs.length),
    -- the source: its next step unwinds `e` from some frame state `g` (which may land in a
    -- caller's handler or exit the run), after the events `pre` (`preOf`: a raising runtime
    -- call's `evBif`, which the target has already emitted)
    (∃ pre g, RaiseFrom.RaisesFrom P.runtime P.code σs pre e g) ∧
    -- the target's code
    pcs.length = L ∧ P.prog.funcs[σt.func]? = some ops ∧ RunCode P.arch P.prog σt.func ops pcs ∧
    σt.m.pc = pcs[j] ∧ σt.outcome = .running ∧
    -- its registers and flags
    ((σt.m.regs P.arch.retReg = MachEv.theNonValue ∨ Loads ops pcs j) ∧
      ∀ r v, Carries ops pcs j r v → σt.m.regs r = v) ∧
    (∀ l, ops[pcs[j]]? = some (.Jcc .Eq l) → ∃ w, σt.m.flags = some (w, w)) ∧
    -- the exception it carries
    σt.proc.pendingExit = none ∧ MachEv.ctxWord mabi σt .excClass ≠ 0 ∧
    (∃ e', MachEv.ExcOf P.arch mabi P.prog σt e' ∧ e'.cls = e.cls ∧ e'.reason = e.reason) ∧
    -- the frames below
    ∀ fr ∈ σt.frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp) ∨
      LocalCheck P fr.func (fr.retOp - 1)

/-! ## The steps of the code -/

/-- The architecture facts the code's steps use (`ArchOk`-style table facts): the return and heap
registers are neither SP, nor saved, nor the link register, nor clobbered by `Ret`, and differ; the link register is
not callee-saved. -/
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
  csrLr : ∀ lr slot, arch.lr = some (lr, slot) → ∀ r ∈ arch.csrs, r ≠ lr

/-- The ops a propagation code runs as local machine steps. -/
def LocalOp : mach.MachOp → Prop
  | .CmpRI .. => True
  | .Jcc .. => True
  | .Label .. => True
  | .Jmp .. => True
  | .MovRI .. => True
  | .MovRR .. => True
  | .Load .. => True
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

theorem ms_movRR (hm : MachStep ops m m') {d s : Std.U8} (h : ops[m.pc]? = some (.MovRR d s)) :
    m' = (m.set d.val (m.regs s.val)).adv := by
  cases hm <;> simp_all

theorem ms_load (hm : MachStep ops m m') {d b : Std.U8} {o : Std.I32} (h : ops[m.pc]? = some (.Load d b o)) :
    m' = (m.load64 d.val b.val o).adv := by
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

/-- What `FullMachine.unwind` can return: an uncaught exit with `[evExit exc]`, or a silent
landing at a handler. -/
theorem unwind_shape {pr : Process World} {exc : Exception} :
    ∀ (stack : List Continuation) (frame : Frame),
      unwind pr exc frame stack = .done [.evExit exc] (.exited exc) ∨
      ∃ s', unwind pr exc frame stack = .next [] s'
  | [], frame => by
    cases hf : frame.handlers with
    | nil => exact .inl (by unfold unwind; simp [hf])
    | cons _ _ => exact .inr ⟨_, by unfold unwind; simp [hf]; rfl⟩
  | c :: rest, frame => by
    cases hf : frame.handlers with
    | cons _ _ => exact .inr ⟨_, by unfold unwind; simp [hf]; rfl⟩
    | nil =>
      cases hc : c.callHandler with
      | some _ => exact .inr ⟨_, by unfold unwind; simp [hf, hc]; rfl⟩
      | none =>
        simpa [unwind, hf, hc] using unwind_shape rest c.frame

/-- What the source owes is the events before the unwinding (`RaisesFrom.step`). -/
theorem preOf_of_raisesFrom {P : WProg World} {σs g : State World} {pre : Trace} {e : Exception}
    (h : RaiseFrom.RaisesFrom P.runtime P.code σs pre e g) : preOf P σs = pre := by
  unfold preOf
  rw [h.step]
  rcases unwind_shape g.stack g.frame (pr := g.process) (exc := e) with hdone | ⟨s', hnext⟩
  · rw [hdone]
    simp [TracedStep.prepend]
  · rw [hnext]
    simp [TracedStep.prepend]

/-- What the source owes is the events of its last step before the exit. -/
theorem preOf_of {P : WProg World} {σs : State World} {pre : Trace} {e : Exception}
    (h : stepEnds (low P.runtime P.code) σs (pre ++ [.evExit e]) (.exited e)) : preOf P σs = pre := by
  unfold preOf
  rw [show low P.runtime P.code σs = _ from h]
  simp

/-- **One op of the code keeps the relation**: the next state keeps the function, frames, outcome,
process, memory and heap register, holds the non-value or has it still loaded, is at the next op, has a compare's equal
flags if that op is the `Jcc`, and holds what a check ahead reads (`hcar`). -/
theorem unwW_next {P : WProg World} {mabi : MachEv.Abi} {L j : Nat} {σs : State World}
    {σt σt' : MachEv.State World} {e : Exception} {ops : List mach.MachOp} {pcs : List Nat}
    (hjl : j + 1 < pcs.length)
    (hsrc : ∃ pre g, RaiseFrom.RaisesFrom P.runtime P.code σs pre e g)
    (hlen : pcs.length = L)
    (hops : P.prog.funcs[σt.func]? = some ops) (hpc : RunCode P.arch P.prog σt.func ops pcs)
    (hrun : σt.outcome = .running) (hpend : σt.proc.pendingExit = none)
    (hcls : MachEv.ctxWord mabi σt .excClass ≠ 0)
    (hexc : ∃ e', MachEv.ExcOf P.arch mabi P.prog σt e' ∧ e'.cls = e.cls ∧ e'.reason = e.reason)
    (hfr : ∀ fr ∈ σt.frames, (∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp) ∨
      LocalCheck P fr.func (fr.retOp - 1))
    (hfunc : σt'.func = σt.func) (hfrs : σt'.frames = σt.frames) (hout : σt'.outcome = σt.outcome)
    (hp : σt'.proc = σt.proc) (hm : σt'.m.mem = σt.m.mem)
    (hh : σt'.m.regs P.arch.heapReg = σt.m.regs P.arch.heapReg)
    (hr : σt'.m.regs P.arch.retReg = MachEv.theNonValue ∨ Loads ops pcs (j + 1)) (hpc' : σt'.m.pc = pcs[j + 1])
    (hfl : ∀ l, ops[pcs[j + 1]]? = some (.Jcc .Eq l) → ∃ w, σt'.m.flags = some (w, w))
    (hcar : ∀ r v, Carries ops pcs (j + 1) r v → σt'.m.regs r = v) :
    unwW P mabi L (j + 1) σs σt' := by
  refine ⟨e, ops, pcs, hjl, hsrc, hlen, by rw [hfunc]; exact hops, by rw [hfunc]; exact hpc, hpc',
    by rw [hout]; exact hrun, ⟨hr, hcar⟩, hfl, by rw [hp]; exact hpend,
    by rw [ctxWord_congr hm hp]; exact hcls, ?_, by rw [hfrs]; exact hfr⟩
  obtain ⟨e', h₁, h₂, h₃⟩ := hexc
  exact ⟨e', (excOf_congr hm hh hp).2 h₁, h₂, h₃⟩

/-- **`UnwStepM` for the concrete relation** (EXC-UNWIND-MULTI): every op of a propagation code
keeps `unwW` with no event and no deeper target; its `Ret` lands in the caller's propagation code
(`PropSite`, a contract of `unwind L'`, one frame shallower) or, from the last frame, returns the
non-value with the exception recorded, which ends exactly as the source does up to the stack
trace (`Exit`, the running bit dropped). `hlast_nil` supplies `g.stack = []` at the last frame
(from `UnwStacked`). -/
theorem unwStep_of_gen (P : WProg World) (mabi : MachEv.Abi)
    (hP : P.unw = unwW P mabi) (hA : UnwArch P.arch P.prog)
    {L j : Nat} {σs : State World} {σt : MachEv.State World} {ev : List (semM P mabi).Ev}
    {σt' : MachEv.State World} (hL : L ∈ P.ulens) (hj : j < L) (hu : P.unw L j σs σt)
    (hs : (semM P mabi).tgtStep σt ev σt')
    (hlast_nil : j + 1 = L → ∀ pre e g, σt.frames = [] →
      RaiseFrom.RaisesFrom P.runtime P.code σs pre e g → g.stack = [])
    (htop_prop : j + 1 = L → ∀ fr rest, σt.frames = fr :: rest →
      ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp) :
    (j + 1 < L → (semM P mabi).erase ev = [] ∧ P.unw L (j + 1) σs σt' ∧ wdepth σt' ≤ wdepth σt) ∧
    (j + 1 = L → ∃ σs' evs,
      ((semM P mabi).SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ wdepth σt' < wdepth σt)) ∧
      ((ExitM P mabi σs' σt' ∧
          (semM P mabi).erase (List.append (preOf P σs) ev) =
            (semM P mabi).erase (List.append evs (preOf P σs'))) ∨
        (∃ L', σs' = σs ∧ (L' ∈ P.ulens ∧ P.unw L' 0 σs' σt') ∧
          (semM P mabi).erase (List.append (preOf P σs) ev) =
            (semM P mabi).erase (List.append evs (preOf P σs'))))) := by
  have hu' := hu
  rw [hP] at hu'
  obtain ⟨e, ops, pcs, hjl, hsrc, hlen, hops, hpc, hpcj, hrun, ⟨hret, hchk⟩, hflg, hpend, hcls, hexc,
    hfr⟩ := hu'
  have hpc0 := hpc
  obtain ⟨_, hstep, ⟨last, hlast, hlastOp⟩, hjcc, -, hpass, hloads, hheap⟩ := hpc0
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
    -- past an op that is no move and no reload no check is ahead
    have noc : ∀ op, ops[p0]? = some op → ¬ IsMove op → ∀ {m : MState} r v, Carries ops pcs (j + 1) r v →
        m.regs r = v := fun op h hn {_} r v hc =>
      absurd hc (hpc.no_carries hj1' (by rw [hp0]; exact h) hn)
    -- and the next op is no `Jcc` where this one is no compare
    have noj : ∀ op, ops[p0]? = some op → (∀ a imm, op ≠ .CmpRI a imm) → ∀ {m : MState} l,
        ops[pcs[j + 1]]? = some (.Jcc .Eq l) → ∃ w, m.flags = some (w, w) := fun op h hn {_} l hl => by
      obtain ⟨a, imm, h'⟩ := hjc l (by rw [← hp1]; exact hl)
      rw [h] at h'
      exact absurd (Option.some.inj h') (hn a imm)
    have cmpCase : ∀ {a : Std.U8} {imm : Std.I32}, ops[p0]? = some (.CmpRI a imm) → p1 = p0 + 1 →
        (semM P mabi).erase ev = [] ∧ unwW P mabi L (j + 1) σs σt' ∧ wdepth σt' ≤ wdepth σt := by
      intro a imm hop e1
      obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      have hm' := ms_cmpRI hm (by rw [hpcj]; exact hop); subst hm'
      refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
      have hv := hchk _ _ (.cmp (List.getElem?_eq_getElem hjl) (by rw [hp0]; exact hop))
      exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl rfl
        (keep (by simp [hop])) (by simp [MState.adv, MState.setFlags, hpcj, hp1, e1])
        (fun _ _ => ⟨σt.m.regs a.val, by simp [MState.adv, MState.setFlags, hv]⟩) (noc _ hop id)
    rw [hP]
    rcases hpo with hpo | ⟨op, hop, hw, e1⟩
    swap
    · cases hw with
      | check himm => exact cmpCase hop e1
      | @move d s =>
        have hd : d.val ≠ P.arch.heapReg := hheap j hjl d (.inl ⟨s, by rw [hp0]; exact hop⟩)
        obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
        rw [hops] at hf2; cases hf2
        have hm' := ms_movRR hm (by rw [hpcj]; exact hop); subst hm'
        refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
        exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl
          (by simp [MState.adv, MState.set, Function.update_of_ne hd.symm])
          (.inr (hloads j hj1' (.MovRR d s) (by rw [hp0]; exact hop) trivial)) (by simp [MState.adv, MState.set, hpcj, hp1, e1])
          (noj _ hop (by simp)) (fun r v hc => by
            have hv := hchk s.val v (.move (List.getElem?_eq_getElem hjl) (by rw [hp0]; exact hop)
              (by
                rcases hpass j hj1' _ _ hc with ⟨d', s', h', rfl⟩ | ⟨_, _, _, h', -⟩
                · rw [hp0, hop] at h'
                  cases h'
                  exact hc
                · rw [hp0, hop] at h'
                  cases h'))
            rcases hpass j hj1' _ _ hc with ⟨d', s', h', rfl⟩ | ⟨_, _, _, h', -⟩
            · rw [hp0, hop] at h'
              cases h'
              simpa [MState.adv, MState.set] using hv
            · rw [hp0, hop] at h'
              cases h')
      | @load d b o =>
        have hd : d.val ≠ P.arch.heapReg := hheap j hjl d (.inr ⟨b, o, by rw [hp0]; exact hop⟩)
        obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
        rw [hops] at hf2; cases hf2
        have hm' := ms_load hm (by rw [hpcj]; exact hop); subst hm'
        refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
        exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl
          (by simp [MState.adv, MState.load64, MState.set, Function.update_of_ne hd.symm])
          (.inr (hloads j hj1' (.Load d b o) (by rw [hp0]; exact hop) trivial))
          (by simp [MState.adv, MState.load64, MState.set, hpcj, hp1, e1])
          (noj _ hop (by simp)) (fun r v hc => by
            have hv := hchk _ _ (.load (List.getElem?_eq_getElem hjl) (by rw [hp0]; exact hop) hc)
            rcases hpass j hj1' _ _ hc with ⟨_, _, h', -⟩ | ⟨d', _, _, h', hne⟩
            · rw [hp0, hop] at h'
              cases h'
            · rw [hp0, hop] at h'
              cases h'
              simpa [MState.adv, MState.load64, MState.set, Function.update_of_ne hne.symm] using hv)
    cases hpo with
    | cmp hop _ _ => exact cmpCase hop rfl
    | jcc hop hk huniq =>
      obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      obtain ⟨w, hfl⟩ := hflg _ (by rw [hp0]; exact hop)
      rcases ms_jcc hm (by rw [hpcj]; exact hop) with ⟨_, k', hk', rfl⟩ | ⟨hc, _⟩
      · have := huniq k' hk'; subst this
        refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
        exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl rfl
          (keep (by simp [hop])) (by simp [MState.goto, hp1]) (noj _ hop (by simp)) (noc _ hop id)
      · simp [MState.condition, hfl, cmpCond] at hc
    | label hop =>
      obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      have hm' := ms_label hm (by rw [hpcj]; exact hop); subst hm'
      refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
      exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl rfl
        (keep (by simp [hop])) (by simp [MState.adv, hpcj, hp1]) (noj _ hop (by simp)) (noc _ hop id)
    | jmp hop hk huniq =>
      obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      obtain ⟨k', hk', rfl⟩ := ms_jmp hm (by rw [hpcj]; exact hop)
      have := huniq k' hk'; subst this
      refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
      exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl rfl
        (keep (by simp [hop])) (by simp [MState.goto, hp1]) (noj _ hop (by simp)) (noc _ hop id)
    | movNV hop hd himm =>
      obtain ⟨rfl, ops2, m', hf2, hm, rfl⟩ := localOp_step hs (hopAt _ hop) trivial
      rw [hops] at hf2; cases hf2
      have hm' := ms_movRI hm (by rw [hpcj]; exact hop); subst hm'
      refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
      exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl rfl
        (by simp [MState.adv, MState.set, hd, Function.update_of_ne hA.retHeap.symm])
        (.inl (by simp [MState.adv, MState.set, hd, himm])) (by simp [MState.adv, MState.set, hpcj, hp1])
        (noj _ hop (by simp)) (noc _ hop id)
    | frameExit hop _ hnz =>
      obtain ⟨rfl, m', hpost, rfl⟩ := frameExit_step hs (hopAt _ hop) hnz
      obtain ⟨_, _, _, hkeep, hmem, hpcm, _⟩ := hpost
      refine ⟨(semM P mabi).erase_nil, ?_, Nat.le_refl _⟩
      exact unwW_next hj1' hsrc hlen hops hpc hrun hpend hcls hexc hfr rfl rfl rfl rfl hmem
        (hkeep _ hA.heapSp (hA.heapSaved _) hA.heapLr)
        ((keep (by simp [hop])).imp_left (hkeep _ hA.retSp (hA.retSaved _) hA.retLr).trans)
        (by rw [hpcm, hpcj, hp1]) (noj _ hop (by simp)) (noc _ hop id)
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
        htop_prop hj1 fr rest hfrs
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
      refine ⟨σs, [], .inr ⟨rfl, rfl, by simp [wdepth, hfrs, hrun]⟩, .inr ⟨L', rfl, ⟨hL', ?_⟩, erase_append_nil _⟩⟩
      rw [hP]
      refine ⟨e, ops', pcs', hpos', hsrc, hlen', hf', hpc'.run, by rw [hpcm, h00], hrun,
        ⟨.inl ((hkeep _ hA.retHavoc hA.retSp).trans hret), fun r v hc => ?_⟩, fun l hl => ?_, hpend,
        by rw [hcw]; exact hcls, ?_, ?_⟩
      · obtain ⟨rfl, a', imm', h, rfl⟩ := hpc'.carries_zero h0 hc
        rw [hcmp] at h
        cases h
        exact ((hkeep _ hA.retHavoc hA.retSp).trans hret).trans himm.symm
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
      obtain ⟨pre, g, hrf⟩ := hsrc
      have hpre := hrf.ends (hlast_nil hj1 pre e g hfrs hrf)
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

/-- **`UnwStepM` at the last frame's `Ret`**: given the exact source exit `hpre` (`RaisesFrom.ends`
when `g.stack = []`), the target returns the non-value with the exception recorded and ends as the
source does up to the stack trace (`Exit`). -/
theorem unwStep_exit (P : WProg World) (mabi : MachEv.Abi)
    (hP : P.unw = unwW P mabi) {L j : Nat} {σs : State World} {σt : MachEv.State World}
    {ev : List (semM P mabi).Ev} {σt' : MachEv.State World} {pre : Trace} {e : Exception}
    (hj : j < L) (hj1 : j + 1 = L) (hu : P.unw L j σs σt) (hs : (semM P mabi).tgtStep σt ev σt')
    (hfrs : σt.frames = [])
    (hpre : stepEnds (low P.runtime P.code) σs (pre ++ [.evExit e]) (.exited e)) :
    ∃ σs' evs,
      ((semM P mabi).SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ wdepth σt' < wdepth σt)) ∧
      ((ExitM P mabi σs' σt' ∧
          (semM P mabi).erase (List.append (preOf P σs) ev) =
            (semM P mabi).erase (List.append evs (preOf P σs'))) ∨
        (∃ L', σs' = σs ∧ (L' ∈ P.ulens ∧ P.unw L' 0 σs' σt') ∧
          (semM P mabi).erase (List.append (preOf P σs) ev) =
            (semM P mabi).erase (List.append evs (preOf P σs')))) := by
  have hu' := hu
  rw [hP] at hu'
  obtain ⟨e0, ops, pcs, hjl, ⟨pre0, g0, hsrc0⟩, hlen, hops, hpc, hpcj, hrun, ⟨hret, -⟩, -, -, hcls, hexc, -⟩ := hu'
  have he0 : e0 = e := by
    have hlow : low P.runtime P.code σs =
        (unwind g0.process e0 g0.frame g0.stack).prepend pre0 := hsrc0.step
    rw [show low P.runtime P.code σs = .done (pre ++ [.evExit e]) (.exited e) from hpre] at hlow
    rcases unwind_shape g0.stack g0.frame (pr := g0.process) (exc := e0) with hd | ⟨s', hn⟩
    · rw [hd] at hlow; simp [TracedStep.prepend] at hlow; exact hlow.2.symm
    · rw [hn] at hlow; simp [TracedStep.prepend] at hlow
  subst he0
  obtain ⟨-, -, ⟨last, hlast, hlastOp⟩, -, -⟩ := hpc
  have hjl' : j = pcs.length - 1 := by omega
  have hlastEq : pcs[j] = last := by
    rw [List.getLast?_eq_getElem?, ← hjl', List.getElem?_eq_getElem hjl] at hlast
    exact Option.some.inj hlast
  have hretNV : σt.m.regs P.arch.retReg = MachEv.theNonValue := by
    refine hret.resolve_right fun ⟨m, hm, hle, d, imm, h⟩ => ?_
    obtain rfl : m = j := by omega
    rw [hlastEq, hlastOp] at h
    cases h
  have hopR : P.prog.opAt σt.func σt.m.pc = some .Ret := by
    simp [MachEv.Prog.opAt, hops, hpcj, hlastEq, hlastOp]
  obtain ⟨rfl, hr⟩ := ret_step hs hopR
  rcases hr with ⟨fr, rest, m', hfrs', -, -⟩ | ⟨-, rfl⟩
  · rw [hfrs] at hfrs'; cases hfrs'
  · refine ⟨σs, [], .inr ⟨rfl, rfl, by simp [wdepth, hfrs, hrun]⟩, .inl ⟨⟨by simp, ?_, ?_⟩, erase_append_nil _⟩⟩
    · intro w hw _
      simp only at hw
      cases hw
      obtain ⟨e', hexc', -⟩ := hexc
      exact ⟨fun h => absurd hretNV h, fun _ _ => ⟨e', (excOf_congr rfl rfl rfl).2 hexc'⟩⟩
    intro output final hE
    obtain ⟨e', hexc', hc₁, hc₂⟩ := hexc
    cases hE with
    | returned hw _ hr' =>
      simp only at hw
      cases hw
      rw [hretNV] at hr'
      exact (FullRepr.not_theNonValue hr').elim
    | uncaught _ _ _ exc =>
      obtain ⟨h₁, h₂⟩ := excOf_same exc hexc'
      have hst := strip_of (h₁.trans hc₁) (h₂.trans hc₂)
      refine ⟨0, [], σs, pre ++ [.evExit _], .nil σs, ⟨pre ++ [.evExit e0], .exited e0, hpre, ?_, ?_⟩,
        by rw [preOf_of hpre]; rfl⟩
      · simp [Event.strip, hst]
      · simp [Final.strip, hst]
    | nonValueNormal _ _ h0 => exact (hcls h0).elim

end BeamcProofs.RouteB.Checker.CutUnwind
