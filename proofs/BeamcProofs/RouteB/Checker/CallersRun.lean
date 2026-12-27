import BeamcProofs.RouteB.Checker.CallChecks
import BeamcProofs.RouteB.Checker.RetSiteOf
import BeamcProofs.RouteB.Checker.RunPos
import BeamcProofs.RouteB.Checker.WholeStep

/-!
# Every caller's frame is at its propagation site where an exception is raised (EXC-UNWIND-MULTI, P4)

`RaiseClause.RaiseSite.callers` and `RtcallClause`'s ask it of the machine at a runtime call that may raise: each frame
of the stack returns to a propagation code (`PropSite`) whose check the producer folds (`RetSite`). `callers_run` has it
at every position of a run whose function has such a call, wherever in the function the call is.

`CallersStat` is what it asks of the program, `Top/CutCallers.lean`'s `callersStat_of` for an accepted one: a call of a
compiled function has its check and its propagation code after it, or the callee raises nothing. That the producer has a
step at the call (`StepAt`, for `retSite_of`) is of the run, not of the program: the run was there (`stepAt_call`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.CallersRun

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CallChecks
open BeamcProofs.RouteB.Checker.CutUnwind (RunOp PropSite RetSite StepAt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf window_op)
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt NextOk retSite_of)
open BeamcProofs.RouteB.Checker.RunPos (Pos OnProp)
open BeamcProofs.RouteB.Checker.StubBounds (StubLike)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **What the run's stack asks of the program.** `NT`: functions that raise nothing. -/
structure CallersStat (P : WProg World) : Prop where
  /-- After a call of a compiled function its check follows, on a propagation code, or the callee raises nothing. -/
  calls : ∃ NT : Nat → Prop, NtSet P NT ∧ ∀ g pc f sf, P.prog.opAt g pc = some (.CallFunc f sf) →
    P.tbl.thunkOf f.val = none → NT f.val ∨
      (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (P.W g).p0 (P.W g).mf q l) ∧
      ∀ fr : MachFrame, fr.func = g → fr.retOp = pc + 1 → ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr
  /-- Every `CallInd` is a packed resolver's. -/
  ind : ∀ g pc r sf, P.prog.opAt g pc = some (.CallInd r sf) → OfResolver P g pc
  /-- A plain step of a segment goes on to a later one. -/
  next : ∀ g, g < P.nfun → ∀ (ci : Usize) (h : ci.val < (P.X g).segs.val.length), NextOk (P.X g).segs.val[ci.val]

/-- An op of a propagation code is no call. -/
theorem no_call_prop {s : MachEv.State World} (h : OnProp P s) {f n : U32} :
    P.prog.opAt s.func s.m.pc ≠ some (.CallFunc f n) := by
  intro hop
  obtain ⟨ops, pcs, j, hj, hf, ⟨-, steps, ⟨last, hl, hret⟩, -⟩, hp⟩ := h
  have ho : ops[pcs[j]]? = some (.CallFunc f n) := by
    rw [← hop]
    simp only [MachEv.Prog.opAt, hf, hp, Option.bind_eq_bind, Option.bind_some]
  have key : ∀ {a b : Nat}, RunOp P.arch P.prog s.func ops a b → ops[a]? ≠ some (.CallFunc f n) := by
    intro a b h e
    rcases h with h | ⟨op, h, hw, -⟩
    swap
    · rw [h] at e
      cases e
      cases hw
    cases h with
    | cmp h _ _ => rw [h] at e; cases e
    | jcc h _ _ => rw [h] at e; cases e
    | label h => rw [h] at e; cases e
    | jmp h _ _ => rw [h] at e; cases e
    | movNV h _ _ => rw [h] at e; cases e
    | frameExit h _ _ => rw [h] at e; cases e
  rcases Nat.lt_or_ge (j + 1) pcs.length with h | h
  · exact key (steps j h) ho
  · have e : pcs[j] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = j by omega, List.getElem?_eq_getElem hj] at hl
      exact Option.some.inj hl
    rw [e, hret] at ho
    cases ho

/-- **A direct call the run comes to is a producer's**: it has a step there. -/
theorem stepAt_call (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i : Nat} (hin : InLen τ.len i)
    (h : Pos P τ.st i) (stub : InStub P τ.st i → ∃ op, opOf P (τ.st i) = some op ∧ StubLike op) {f n : U32}
    (hop : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.CallFunc f n)) :
    StepAt P (τ.st i).func (τ.st i).m.pc := by
  rcases h with ⟨hfn, ca, q, hp, hr, -⟩ | ⟨hlt, hfn, ci, hs, j, ca, hj, hC, hp⟩ | h | h | h | h
  · exfalso
    have e : ca.op = .CallFunc f n := Option.some.inj ((call_opAt ca hfn hp).symm.trans hop)
    rcases goto_op ca hr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h.symm.trans e
  · refine ⟨hlt, ci, hs, j, ca, hj, hC, hp, fun l hl => ?_⟩
    have e : ca.op = .CallFunc f n := Option.some.inj ((call_opAt ca hfn hp.symm).symm.trans hop)
    cases hl.symm.trans e
  · exfalso
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h.symm.trans hop
  · exact absurd hop (no_call_prop h)
  · obtain ⟨op, ho, hl⟩ := stub h
    exact absurd (Option.some.inj (ho.symm.trans hop)) (hl.2.1 f n)
  · obtain ⟨-, op, ho, h⟩ := window_op hP hin h
    have e := Option.some.inj (ho.symm.trans hop)
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h.symm.trans e

/-- **Where the machine is in a function with a runtime call that may raise, every frame is at its propagation site**
(`RaiseSite.callers`; `RtcallClause`'s, for a direct builtin and a packed resolver). The call is anywhere in the
function, so it may be asked at the walk's boundary before it. `pos`, `stub`, `xret`: what is known of the run so
far. -/
theorem callers_run {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (C : CallersStat P)
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) {τ : Traj (edgeW P mabi) s0}
    (pos : ∀ k, InLen τ.len (k + 1) → Pos P τ.st k)
    (stub : ∀ k, InLen τ.len k → InStub P τ.st k → ∃ op, opOf P (τ.st k) = some op ∧ StubLike op)
    (xret : ∀ i, InLen τ.len (i + 1) → Resolved P τ.st i → AtPacked P (τ.st i) →
    (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret)
    {m : Nat} (hin : InLen τ.len m) {pc : Nat} {c : MachEv.Callee}
    (hc : P.tbl.calleeAt P.prog (τ.st m).func pc = some c) (nq : ¬ Quiet c) :
    ∀ fr ∈ (τ.st m).frames, ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P fr.func fr.retOp := by
  obtain ⟨NT, nt, site⟩ := C.calls
  have fn : ∀ {g pc op}, P.prog.opAt g pc = some op → g < P.nfun := by
    intro g pc op h
    unfold MachEv.Prog.opAt at h
    obtain ⟨ops, ho, -⟩ := Option.bind_eq_some_iff.mp h
    exact S.all _ _ ho
  have H := stackOk_run
    (Ck := fun g a => ∀ fr : MachFrame, fr.func = g → fr.retOp = a →
      ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr ∧ RetSite P g a)
    nt h0 (τ := τ)
    (fun k hk f sf hop ht => by
      rcases site _ _ f sf hop ht with n | ⟨⟨q, l, hq, K⟩, ps⟩
      · exact .inr n
      · have hg := fn hop
        have T := (S.fn _ hg).table
        have hk' : InLen τ.len k := hk.le (Nat.le_succ k)
        have st := stepAt_call S.prod hk' (pos k hk) (stub k hk') hop
        have hat : (P.W (τ.st k).func).mf.ops.val[q.val]? = some (.CallFunc f sf) := by
          rw [← hop, hq]
          simp [MachEv.Prog.opAt, T.code]
        have R := retSite_of T hg (C.next _ hg) K hat
          (.inr ⟨f, sf, rfl, fun e => by rw [S.thunk f e] at ht; cases ht⟩) (by rw [hq]; exact st)
        rw [hq] at R
        refine .inl fun fr e1 e2 => ?_
        obtain ⟨L', h1, h2⟩ := ps fr e1 e2
        exact ⟨L', h1, h2, R⟩)
    (fun k hk r sf hop =>
      callInd_none S.prod h0 hz ⟨S.thunk, S.xret, fun i hi => xret i (hk.le hi)⟩ (Nat.lt_succ_self k) hk
        (S.fn _ (fn hop)).table hop (C.ind _ _ r sf hop))
    m hin
  exact fun fr hfr => H.checked (not_nt_of_raise nt hc nq) fr hfr fr rfl rfl

end BeamcProofs.RouteB.Checker.CallersRun
