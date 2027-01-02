import BeamcProofs.RouteB.Checker.CutUnwind
import BeamcProofs.RouteB.E2.ApplyMfaProd
import BeamcProofs.Sim.FullReprFacts

/-!
# The walk boundaries and the cut points of a run (MACRO-FACTS, COMPOSE-CUT-TRACE; LV)

`CutWhole.WRun` takes the boundaries `B` and the cut points `Cut` of a run as given. This file
defines them from the run's states and the producer's calls (`WProg.W`), as checked with P4 against
`segprod.rs` (12-21 / 12-22):

* **a producer call** (`Produced`): the op is one the producer pushed a step for. The ops it absorbs
  (`Label`, a plain `Jmp`, a folded `Jcc`, a packed resolver's `CmpRI` (#2108) and
  `CallInd`) are not; a cut `Label` is a call
  where another segment runs into it, and is left out (`Cut` covers it);
* **a cold stub** (`InStub`, T6): a `Jcc` to a yield / allocation / stack-growth stub is one `Gc`
  step, whose next position is the `Label` the stub jumps back to. Taken, the machine runs the stub
  (saves, one runtime call, restores, `Jmp back`) before it is there; not taken, it falls through to
  that `Label`, or to a `Jmp` to it (`segprod.rs` `falls_to`, G7's #2076), which is no absorbed op
  where the `Label` is a cut. Either way the next boundary is the `Label`;
* **propagation code** (`InProp`): entered by an unwinding jump (the folded check's `Jcc` taken, or the `Jmp` after
  `CallRt Raise`) or by a builtin's call that raised (`BifRaised`: the code does not take the exception itself, and may
  have no check, `[Label;] [FrameExit;] Ret` handing the non-value on; CALL-PROP-CHECK), every op is
  one step of the unwinding relation. A walk can run into
  the same code by another jump; then its ops are steps of that walk, so what counts is how the run got there.

* **the call through an `ApplyMfa` resolver** (`InWindow`, E2-APPLYMFA-RESTATE): the resolver runs the
  builtin and hands back `beamc_xret`; the result stays in `x[0]` until the `CallInd` / `TailJmpInd`
  moves it to the return register. The walk's barrier step already has the result there, so its
  position corresponds to no machine state before the call's ops are done: the states up to the
  `CallInd` are no boundaries, the one past it is (`AfterWindow`). In a **tail call** the walk goes on
  with the `FrameExit`'s step and the `Return`, so the boundary is at the `FrameExit` (three ops after
  the resolver), and again past it, at the `TailJmpInd`; the result is still in `x[0]` at both, which is
  where the walk's relation reads it (P4's `seen`; Fable, 12-22). A resolver
  that raised (`0` in the return register) leaves the frame at its failure check, whose ops are
  steps of the unwinding relation, each state from its `CmpRI` on a boundary (`InProp`'s second case;
  RAISE-RESOLVER, `RULES.md`);
* **the end of an activation** (`EndOp`: `Ret`, a tail jump): the state after it, in the caller or at
  the callee's entry, is a boundary.

`Cut` holds at a state at a cut point of its function, and `B` after a producer call, at a cut point,
where a stub jumps back, where a resolver's call is done, and in propagation code. Proved here: `Cut ⊆ B`
(`cut_sub`), and both hold at
position 0 of a run that starts at a cut contract (`cut_zero`). What is owed of them is stated in
`RouteB/Checker/MacroFacts.lean`.
-/

namespace BeamcProofs.RouteB.Checker.MacroBounds

open beamc_core Aeneas Aeneas.Std Result
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutUnwind
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- The op the state `s` is at. -/
abbrev opOf (P : WProg World) (s : MachEv.State World) : Option mach.MachOp :=
  P.prog.opAt s.func s.m.pc

/-- **The state is at a producer call**: some step of some segment of its function was pushed by a
call at its op, and the op is no `Label` (`CutUnwind.StepAt`). -/
def Produced (P : WProg World) (s : MachEv.State World) : Prop :=
  StepAt P s.func s.m.pc

/-- **The state is at a cut point of its function.** -/
def AtCut (P : WProg World) (s : MachEv.State World) : Prop :=
  s.func < P.nfun ∧ ∃ c, c < (P.X s.func).cert.cut.cuts.val.length ∧
    s.m.pc = cutPc (P.X s.func) c

/-- **The state is at a `Jcc` to the cold stub `sb`** (`segprod.rs` `stub_at`, T6), taken or not: on
both sides the run comes to `sb.back` before the walk goes on. -/
def AtStub (P : WProg World) (s : MachEv.State World)
    (sb : BeamcCore.CertCheck.mach_verify.segprod.Stub) : Prop :=
  ∃ c l, opOf P s = some (.Jcc c l) ∧
    BeamcCore.CertCheck.mach_verify.segprod.stub_at (P.W s.func).p0 (P.W s.func).mf l = ok (some sb)

/-- The state is at the label the stub `sb` jumps back to. -/
def AtBack (P : WProg World) (s : MachEv.State World)
    (sb : BeamcCore.CertCheck.mach_verify.segprod.Stub) : Prop :=
  opOf P s = some (.Label sb.back)

/-- **Position `j` is between the stub's `Jcc` at `i` and the label it comes back to.** -/
def InStubAt (P : WProg World) (st : Nat → MachEv.State World) (i j : Nat)
    (sb : BeamcCore.CertCheck.mach_verify.segprod.Stub) : Prop :=
  i < j ∧ AtStub P (st i) sb ∧ ∀ m, i < m → m ≤ j → ¬ AtBack P (st m) sb

def InStub (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  ∃ i sb, InStubAt P st i j sb

/-- **The run is back from a cold stub at `j`.** -/
def StubBack (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  ∃ i sb, i < j ∧ AtStub P (st i) sb ∧ AtBack P (st j) sb ∧
    ∀ m, i < m → m < j → ¬ AtBack P (st m) sb

/-- A `Jcc Eq` that is part of a `try/catch` `ApplyMfa` handler call (`resolver_handler_call_at`):
either the resolver-error branch `q + 2` (`Jcc Eq, l_rerr`) or the post-call handler branch `q + 6` (`Jcc Eq, h1`).
Neither is an `UnwindJump`. -/
def IsHandlerJcc (P : WProg World) (s : MachEv.State World) : Prop :=
  ∃ (q : Usize) (c : MachEv.Callee),
    (s.m.pc = q.val + 2 ∨ s.m.pc = q.val + 6) ∧
    P.tbl.calleeAt P.prog s.func q.val = some c ∧ ResolverCallee c ∧
    BeamcCore.CertCheck.mach_verify.segprod.resolver_handler_call_at (P.W s.func).p0 (P.W s.func).mf q = ok true

/-- A taken `Jcc Eq` at `q + 6` of a `try/catch` `ApplyMfa` handler call: jumps directly to the local handler block
`h1` (`!prop_block h1`) with `retReg = TERM_THE_NON_VALUE`, strictly separate from `UnwindJump`. -/
def HandlerJump (P : WProg World) (s : MachEv.State World) : Prop :=
  ∃ (q : Usize) (c : MachEv.Callee) (l : U32),
    s.m.pc = q.val + 6 ∧
    P.tbl.calleeAt P.prog s.func q.val = some c ∧ ResolverCallee c ∧
    BeamcCore.CertCheck.mach_verify.segprod.resolver_handler_call_at (P.W s.func).p0 (P.W s.func).mf q = ok true ∧
    opOf P s = some (.Jcc .Eq l) ∧
    s.m.condition .Eq = some true

/-- The state is at a `try/catch` handler `ApplyMfa` resolver (`resolver_handler_call_at`):
its `Jcc Eq h1` branches to a local handler (`!prop_block h1`), not to propagation code. -/
def AtHandlerResolver (P : WProg World) (s : MachEv.State World) : Prop :=
  (∃ c, P.tbl.calleeAt P.prog s.func s.m.pc = some c ∧ ResolverCallee c) ∧
  ∃ q : Usize, s.m.pc = q.val ∧
    BeamcCore.CertCheck.mach_verify.segprod.resolver_handler_call_at (P.W s.func).p0 (P.W s.func).mf q = ok true

/-- **An unwinding jump**: the folded check's `Jcc Eq` (no producer call, not a `try/catch` handler branch), taken,
or the `Jmp` after `CallRt Raise`. -/
def UnwindJump (P : WProg World) (s : MachEv.State World) : Prop :=
  (∃ l, opOf P s = some (.Jcc .Eq l) ∧ ¬ Produced P s ∧ ¬ IsHandlerJcc P s ∧ s.m.condition .Eq = some true) ∨
  ∃ l p safepoint, opOf P s = some (.Jmp l) ∧ s.m.pc = p + 1 ∧
    P.prog.opAt s.func p = some (.CallRt .Raise safepoint)

/-- **The state is at an `ApplyMfa` resolver** whose call is the four ops (`segprod.rs`
`resolver_call_at`; `CmpRI`, `Jcc Eq`, `CallInd`) or the start of a tail call (`tail_mfa_at`;
`CmpRI`, `Jcc Eq`, `FrameExit`, then `TailJmpInd`). -/
def AtResolver (P : WProg World) (s : MachEv.State World) : Prop :=
  (∃ c, P.tbl.calleeAt P.prog s.func s.m.pc = some c ∧ ResolverCallee c) ∧
  ∃ q : Usize, s.m.pc = q.val ∧
    ((BeamcCore.CertCheck.mach_verify.segprod.resolver_call_at (P.W s.func).p0 (P.W s.func).mf q = ok true ∨
        BeamcCore.CertCheck.mach_verify.segprod.resolver_handler_call_at (P.W s.func).p0 (P.W s.func).mf q = ok true) ∨
      BeamcCore.CertCheck.mach_verify.segprod.tail_mfa_at (P.W s.func).p0 (P.W s.func).mf q = ok true)

/-- **The state calls the packed resolver**, whose target is a builtin the producer admitted (`B_CALL_BIF` or a tail call,
never a non-tail export call `B_CALL_APPLY`). -/
def AtPacked (P : WProg World) (s : MachEv.State World) : Prop :=
  P.tbl.calleeAt P.prog s.func s.m.pc = some (.thunk .applyMfaPacked) ∧
    ∃ (a1 : U8) (k : U64) (m f n : U32) (pos : Usize),
      pos.val = s.m.pc ∧
      (P.W s.func).p0.ri.args.val[1]? = some a1 ∧
      BeamcCore.CertCheck.mach_verify.segprod.const_before (P.W s.func).mf pos a1 = ok (some k) ∧
      BeamcProofs.RouteB.E2.MfaDecode k m f n ∧
      ∃ sm sf dm df,
        Slice.index_usize (P.W s.func).atoms (UScalar.cast .Usize m) = ok sm ∧
        Slice.index_usize (P.W s.func).atoms (UScalar.cast .Usize f) = ok sf ∧
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
        BeamcCore.CertCheck.mach_verify.linear.table.f0_builtin dm df (UScalar.cast .Usize n) = ok true

/-- **The code checks the call at `pc` for an exception itself** (U1), as the producer reads it (`segprod.rs`
`own_check`): the next two ops compare the returned word with the non-value and branch on it (`own_check_at`), and the
branch does not lead to a propagation block (`prop_block`), so the check is not folded and the source takes the call's
exception edge inside the function. `OwnCheck.lean`: the producer's flag at the call says exactly this. -/
abbrev LocalCheck (P : WProg World) (g pc : Nat) : Prop := CutUnwind.LocalCheck P g pc

/-- Either `LocalCheck` or a `Label` before `CmpRI cret, TERM_THE_NON_VALUE; Jcc Eq, l` (where `prop_block l ≠ ok true`,
as in `resolver_handler_call_at`'s cold trampoline return target `l_chk`). -/
abbrev LocalCheckOrLabel (P : WProg World) (g pc : Nat) : Prop := CutUnwind.LocalCheckOrLabel P g pc

/-- The state is at a runtime call that can raise by itself: the addition, the subtraction, the multiplication or the send. -/
def AtRtRaise (P : WProg World) (s : MachEv.State World) : Prop :=
  ∃ (y : beamc_core.mach.RtSym) (n : U32), opOf P s = some (.CallRt y n) ∧
    (y = .BifAdd ∨ y = .BifSub ∨ y = .BifMul ∨ y = .Send)

/-- **The builtin called at `i` raised, and the exception leaves the frame**: its call, not a resolver's (a direct
builtin's, or the runtime's addition, subtraction or send, ARITH-CALL-RUN, SEND-CALL-RUN), handed back the
non-value, and the code does not check for it itself (`LocalCheck`). -/
def BifRaised (P : WProg World) (st : Nat → MachEv.State World) (i : Nat) : Prop :=
  ∃ c, P.tbl.calleeAt P.prog (st i).func (st i).m.pc = some c ∧ ¬ ResolverCallee c ∧
    ((P.tbl.row c).sem = .bifDirect ∨ AtRtRaise P (st i)) ∧ (st (i + 1)).m.regs P.arch.retReg = MachEv.theNonValue ∧
    ¬ LocalCheck P (st i).func (st i).m.pc

/-- A builtin that returned a value did not raise. -/
theorem not_bifRaised {P : WProg World} {st : Nat → MachEv.State World} {i : Nat} {h : HeapView} {v : FullVal}
    (hv : FullRepr h ((st (i + 1)).m.regs P.arch.retReg) v) : ¬ BifRaised P st i := by
  rintro ⟨-, -, -, -, e, -⟩
  rw [e] at hv
  exact FullRepr.not_theNonValue hv

/-- **Position `j` is in propagation code the run entered by an unwinding jump** or by a builtin's call that raised:
from the landing on, every step is a propagation op; or it is at the check after a packed resolver whose builtin raised
(it returned `0`; the check's `CmpRI` is no producer call, and its `Jcc` is the unwinding jump; RAISE-RESOLVER). -/
def InProp (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  (∃ i, i < j ∧ (UnwindJump P (st i) ∨ BifRaised P st i) ∧ ∀ m, i < m → m < j →
    ∃ ops, P.prog.funcs[(st m).func]? = some ops ∧ (st (m + 1)).func = (st m).func ∧
      RunOp P.arch P.prog (st m).func ops (st m).m.pc (st (m + 1)).m.pc) ∨
  ∃ i, i < j ∧ j ≤ i + 2 ∧ AtResolver P (st i) ∧ ¬ AtHandlerResolver P (st i) ∧
    (st (i + 1)).m.regs P.arch.retReg = 0

/-- The state is at the resolver of a tail call (`tail_mfa_at`: `FrameExit`, `TailJmpInd` after the
failure check). -/
def AtTailResolver (P : WProg World) (s : MachEv.State World) : Prop :=
  ∃ q : Usize, s.m.pc = q.val ∧
    BeamcCore.CertCheck.mach_verify.segprod.tail_mfa_at (P.W s.func).p0 (P.W s.func).mf q = ok true

/-- The resolver at position `i` returned (`beamc_xret` in the return register, not `0`). -/
def Resolved (P : WProg World) (st : Nat → MachEv.State World) (i : Nat) : Prop :=
  AtResolver P (st i) ∧ (st (i + 1)).m.regs P.arch.retReg ≠ 0

/-- **Position `j` is inside a resolver's call**: no walk position corresponds to it (up to the
`CallInd`, or in a tail call up to the `FrameExit`). -/
def InWindow (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  ∃ i, i < j ∧ j < i + 4 ∧ Resolved P st i ∧ (AtTailResolver P (st i) → j < i + 3)

/-- **Position `j` is inside a raised `try/catch` `ApplyMfa` handler trampoline** (before `Label l_chk` at `i + 6`,
where `m.pc = cl.pos.val + 4` and `retReg = TERM_THE_NON_VALUE`). -/
def InHandler (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  ∃ i, i < j ∧ j < i + 6 ∧ AtHandlerResolver P (st i) ∧ (st (i + 1)).m.regs P.arch.retReg = 0

/-- **A raised `try/catch` `ApplyMfa` handler trampoline reached `Label l_chk` (`i + 6`, `pc = cl.pos.val + 4`).** -/
def HandlerChk (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  ∃ i, j = i + 6 ∧ AtHandlerResolver P (st i) ∧ (st (i + 1)).m.regs P.arch.retReg = 0

/-- **A resolver's call is done at `j`.** -/
def AfterWindow (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  ∃ i, Resolved P st i ∧ (j = i + 4 ∨ (j = i + 3 ∧ AtTailResolver P (st i)))

/-- **The state is at an op that ends its activation.** -/
def AtEnd (P : WProg World) (s : MachEv.State World) : Prop :=
  ∃ op, opOf P s = some op ∧ EndOp op

/-- **The cut points of a run.** -/
def Cut (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  AtCut P (st j) ∧ ¬ InStub P st j

/-- **The walk boundaries of a run.** -/
def B (P : WProg World) (st : Nat → MachEv.State World) (j : Nat) : Prop :=
  Cut P st j ∨ StubBack P st j ∨ AfterWindow P st j ∨ InProp P st j ∨
    ∃ i, j = i + 1 ∧
      ((Produced P (st i) ∧ ¬ InStub P st j ∧ ¬ InWindow P st j ∧
          ¬ (AtHandlerResolver P (st i) ∧ (st j).m.regs P.arch.retReg = 0) ∧
          ¬ InHandler P st j) ∨
        AtEnd P (st i) ∨ HandlerJump P (st i) ∨ HandlerChk P st j)

theorem cut_sub {P : WProg World} {st : Nat → MachEv.State World} {j : Nat} (h : Cut P st j) :
    B P st j := .inl h

theorem not_inStub_zero (P : WProg World) (st : Nat → MachEv.State World) : ¬ InStub P st 0 := by
  rintro ⟨i, sb, hi, -⟩
  exact Nat.not_lt_zero i hi

/-- **Position 0 is a cut point** of a run that starts at a cut contract (the boot's,
`CutWholeBoot.BootX`). -/
theorem cut_zero {P : WProg World} {st : Nat → MachEv.State World} {g e : Nat}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} (hg : g < P.nfun)
    (hX : (P.X g).func = g) (hc : CutContract (P.X g) eC pin e σs (st 0)) : Cut P st 0 := by
  obtain ⟨hlt, -, -, hf, hpc, -⟩ := hc
  rw [hX] at hf
  refine ⟨?_, not_inStub_zero P st⟩
  unfold AtCut
  rw [hf]
  exact ⟨hg, e, hlt, hpc⟩

/-- Just after a producer call, outside a stub and a resolver's call, is a boundary. -/
theorem b_of_produced {P : WProg World} {st : Nat → MachEv.State World} {i : Nat}
    (h : Produced P (st i)) (hs : ¬ InStub P st (i + 1))
    (hw : ¬ InWindow P st (i + 1))
    (nh : ¬ (AtHandlerResolver P (st i) ∧ (st (i + 1)).m.regs P.arch.retReg = 0))
    (nhi : ¬ InHandler P st (i + 1)) : B P st (i + 1) :=
  .inr (.inr (.inr (.inr ⟨i, rfl, .inl ⟨h, hs, hw, nh, nhi⟩⟩)))

/-- Just after an unwinding jump is a boundary. -/
theorem b_of_unwind {P : WProg World} {st : Nat → MachEv.State World} {i : Nat}
    (h : UnwindJump P (st i)) : B P st (i + 1) :=
  .inr (.inr (.inr (.inl (.inl ⟨i, Nat.lt_succ_self i, .inl h, fun m h1 h2 => by omega⟩))))

/-- Just after a taken `try/catch` `ApplyMfa` handler jump is a boundary. -/
theorem b_of_handler {P : WProg World} {st : Nat → MachEv.State World} {i : Nat}
    (h : HandlerJump P (st i)) : B P st (i + 1) :=
  .inr (.inr (.inr (.inr ⟨i, rfl, .inr (.inr (.inl h))⟩)))

/-- At `Label l_chk` (`i + 6`, `pc = cl.pos.val + 4`, `retReg = TERM_THE_NON_VALUE`) of a raised `try/catch`
`ApplyMfa` handler trampoline is a boundary. -/
theorem b_of_handlerChk {P : WProg World} {st : Nat → MachEv.State World} {i : Nat}
    (h : AtHandlerResolver P (st i)) (z : (st (i + 1)).m.regs P.arch.retReg = 0) : B P st (i + 6) :=
  .inr (.inr (.inr (.inr ⟨i + 5, rfl, .inr (.inr (.inr ⟨i, rfl, h, z⟩))⟩)))

/-- **A resolver met on the way to the next boundary `k'` returned**, when `k'` is in no propagation code: after one
whose builtin raised the next state is a boundary, in the code. -/
theorem returned_of_np {P : WProg World} {st : Nat → MachEv.State World} {k k' i : Nat}
    (nB : ∀ j, k < j → j < k' → ¬ B P st j) (np : ¬ InProp P st k') (h1 : k ≤ i) (h2 : i < k')
    (hr : AtResolver P (st i)) (nh : ¬ AtHandlerResolver P (st i)) : (st (i + 1)).m.regs P.arch.retReg ≠ 0 := by
  intro z
  have h : InProp P st (i + 1) := .inr ⟨i, Nat.lt_succ_self i, by omega, hr, nh, z⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h2) with h3 | rfl
  · exact nB (i + 1) (by omega) h3 (.inr (.inr (.inr (.inl h))))
  · exact np h

/-- Where an activation ended is a boundary (the caller's resume point, `WRun.Returns`' `B kr`). -/
theorem b_of_end {P : WProg World} {st : Nat → MachEv.State World} {i : Nat}
    (h : AtEnd P (st i)) : B P st (i + 1) :=
  .inr (.inr (.inr (.inr ⟨i, rfl, .inr (.inl h)⟩)))

end BeamcProofs.RouteB.Checker.MacroBounds
