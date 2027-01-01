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
compiled function has its check and its propagation code after it, or the callee raises nothing; a `CallInd` is a
resolver's and has them too. That the producer has a
step at the call (`StepAt`, for `retSite_of` and `retSite_resolver`) is of the run, not of the program: the run was
there (`stepAt_call`).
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
open BeamcProofs.RouteB.Checker.MacroPred (edge_running resolver_back)
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf resolver_ops window_op)
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt NextOk retSite_of retSite_resolver)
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
  /-- Every `CallInd` is a resolver's, and its check follows, on a propagation code. -/
  ind : ∀ g pc r sf, P.prog.opAt g pc = some (.CallInd r sf) → OfResolver P g pc ∧
    (∃ (q : Usize) (l : U32), q.val = pc ∧ CheckAt (P.W g).p0 (P.W g).mf q l) ∧
    ∀ fr : MachFrame, fr.func = g → fr.retOp = pc + 1 → ∃ L' ∈ P.ulens, PropSite P.arch P.prog L' fr
  /-- A plain step of a segment goes on to a later one. -/
  next : ∀ g, g < P.nfun → ∀ (ci : Usize) (h : ci.val < (P.X g).segs.val.length), NextOk (P.X g).segs.val[ci.val]

/-- The calls the stack's frames are of: a direct one, or a resolver. -/
def FrameCall (op : beamc_core.mach.MachOp) : Prop :=
  (∃ f n, op = .CallFunc f n) ∨ (∃ n, op = .CallRt .ApplyMfa n) ∨ ∃ n, op = .CallRt .ApplyFun n

theorem frameCall_resOp {op : beamc_core.mach.MachOp} (h : BeamcProofs.RouteB.E2.ResOp op) : FrameCall op := by
  rcases h with ⟨f, n, -, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
  · exact .inl ⟨f, n, h⟩
  · exact .inr (.inl ⟨n, h⟩)
  · exact .inr (.inr ⟨n, h⟩)

/-- An op of a propagation code is no call. -/
theorem no_call_prop {s : MachEv.State World} (h : OnProp P s) {op : beamc_core.mach.MachOp} (hc : FrameCall op) :
    P.prog.opAt s.func s.m.pc ≠ some op := by
  intro hop
  obtain ⟨ops, pcs, j, hj, hf, ⟨-, steps, ⟨last, hl, hret⟩, -⟩, hp⟩ := h
  have ho : ops[pcs[j]]? = some op := by
    rw [← hop]
    simp only [MachEv.Prog.opAt, hf, hp, Option.bind_eq_bind, Option.bind_some]
  have key : ∀ {a b : Nat}, RunOp P.arch P.prog s.func ops a b → ops[a]? ≠ some op := by
    intro a b h e
    rcases h with h | ⟨op, h, hw, -⟩
    swap
    · rw [h] at e
      cases e
      cases hw <;> rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    cases h with
    | cmp h _ _ => rw [h] at e; cases e; rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | jcc h _ _ => rw [h] at e; cases e; rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | label h => rw [h] at e; cases e; rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | jmp h _ _ => rw [h] at e; cases e; rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | movNV h _ _ => rw [h] at e; cases e; rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | frameExit h _ _ => rw [h] at e; cases e; rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rcases Nat.lt_or_ge (j + 1) pcs.length with h | h
  · exact key (steps j h) ho
  · have e : pcs[j] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = j by omega, List.getElem?_eq_getElem hj] at hl
      exact Option.some.inj hl
    rw [e, hret] at ho
    cases ho
    rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- **A call the run comes to is a producer's**: it has a step there. -/
theorem stepAt_call (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i : Nat} (hin : InLen τ.len i)
    (h : Pos P τ.st i) (stub : InStub P τ.st i → ∃ op, opOf P (τ.st i) = some op ∧ StubLike op)
    {op : beamc_core.mach.MachOp} (hc : FrameCall op) (hop : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some op) :
    StepAt P (τ.st i).func (τ.st i).m.pc := by
  rcases h with ⟨hfn, ca, q, hp, hr, -⟩ | ⟨hlt, hfn, ci, hs, j, ca, hj, hC, hp⟩ | h | h | h | h
  · exfalso
    have e : ca.op = op := Option.some.inj ((call_opAt ca hfn hp).symm.trans hop)
    rcases goto_op ca hr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      (have h' := h.symm.trans e
       rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h'.trans h)
  · refine ⟨hlt, ci, hs, j, ca, hj, hC, hp, fun l hl => ?_⟩
    have e : ca.op = op := Option.some.inj ((call_opAt ca hfn hp.symm).symm.trans hop)
    have h' := hl.symm.trans e
    rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h'.trans h
  · exfalso
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;>
      (have h' := Option.some.inj (h.symm.trans hop)
       rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h'.trans h)
  · exact absurd hop (no_call_prop h hc)
  · obtain ⟨op', ho, hl⟩ := stub h
    obtain rfl := Option.some.inj (ho.symm.trans hop)
    rcases hc with ⟨f, n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩
    · exact absurd h (hl.2.1 f n)
    · rcases hl.2.2.2.2.2 _ _ h with h | h <;> cases h
    · rcases hl.2.2.2.2.2 _ _ h with h | h <;> cases h
  · rcases h with h | h
    · obtain ⟨-, op', ho, h⟩ := window_op hP hin h
      obtain rfl := Option.some.inj (ho.symm.trans hop)
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;>
        (have h' := h
         rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h'.symm.trans h)
    · obtain ⟨j, h1, h2, hres, z⟩ := h
      obtain ⟨⟨c', hcal, hcr⟩, q, hq, hshape⟩ := hres
      obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step j (hin.le (by omega)))
      obtain ⟨hres', -, -⟩ := hrow
      rw [hP.next c' hcr] at hres'
      obtain ⟨hpc1, hfn1, -⟩ := hres'
      obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st j).func]? = some ops := by
        cases hf' : P.prog.funcs[(τ.st j).func]? with
        | some ops => exact ⟨ops, rfl⟩
        | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
      have hmf := hP.ops _ _ hops
      subst hmf
      obtain ⟨hcmp, l1, -, -, -, hjcc, -, -, -⟩ := resolver_handler_call_spec hshape
      have at_ : ∀ m, P.prog.opAt (τ.st j).func m = (P.W (τ.st j).func).mf.ops.val[m]? := by
        intro m; simp [MachEv.Prog.opAt, hops]
      have ho1 : P.prog.opAt (τ.st (j + 1)).func (τ.st (j + 1)).m.pc =
          some (.CmpRI (P.W (τ.st j).func).p0.ri.cret 0#i32) := by
        rw [hfn1, hpc1, at_, hq]; exact hcmp
      rcases Nat.lt_or_ge i (j + 2) with hlt | hge
      · obtain rfl : i = j + 1 := by omega
        have h' := Option.some.inj (ho1.symm.trans hop)
        rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h'.trans h
      · obtain rfl : i = j + 2 := by omega
        obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (j + 1) hin)
        have ho2 : P.prog.opAt (τ.st (j + 2)).func (τ.st (j + 2)).m.pc = some (.Jcc .Eq l1) := by
          rw [show (τ.st (j + 2)).func = (τ.st j).func by rw [e2]; exact hfn1,
              show (τ.st (j + 2)).m.pc = (τ.st j).m.pc + 2 by rw [e2]; simp [MState.adv, MState.setFlags, hpc1],
              at_, hq]; exact hjcc
        have h' := Option.some.inj (ho2.symm.trans hop)
        rcases hc with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h'.trans h

/-- **Where the machine is in a function with a runtime call that may raise, every frame is at its propagation site**
(`RaiseSite.callers`; `RtcallClause`'s, for a direct builtin and a resolver). The call is anywhere in the
function, so it may be asked at the walk's boundary before it. `pos`, `stub`: what is known of the run so
far. -/
theorem callers_run {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (C : CallersStat P)
    (h0 : s0.frames = []) (hz : s0.m.pc = 0) {τ : Traj (edgeW P mabi) s0}
    (pos : ∀ k, InLen τ.len (k + 1) → Pos P τ.st k)
    (stub : ∀ k, InLen τ.len k → InStub P τ.st k → ∃ op, opOf P (τ.st k) = some op ∧ StubLike op)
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
        have st := stepAt_call S.prod hk' (pos k hk) (stub k hk') (.inl ⟨f, sf, rfl⟩) hop
        have hat : (P.W (τ.st k).func).mf.ops.val[q.val]? = some (.CallFunc f sf) := by
          rw [← hop, hq]
          simp [MachEv.Prog.opAt, T.code]
        have R := retSite_of T hg (C.next _ hg) K hat
          (.inr ⟨f, sf, rfl, fun e => by rw [S.thunk f e] at ht; cases ht⟩) (by rw [hq]; exact st)
        rw [hq] at R
        refine .inl fun fr e1 e2 => ?_
        obtain ⟨L', h1, h2⟩ := ps fr e1 e2
        exact ⟨L', h1, h2, R⟩)
    (fun k hk r sf hop => by
      obtain ⟨⟨q, op, hq, ho, hat, hres⟩, ⟨q3, l, hq3, K⟩, ps⟩ := C.ind _ _ r sf hop
      have hg := fn hop
      have T := (S.fn _ hg).table
      have hk' : InLen τ.len k := hk.le (Nat.le_succ k)
      have at_ : ∀ j, P.prog.opAt (τ.st k).func j = (P.W (τ.st k).func).mf.ops.val[j]? := fun j => by
        simp [MachEv.Prog.opAt, T.code]
      -- the run was at the resolver
      obtain ⟨_, _, o1, o2, o3⟩ := resolver_ops hres
      rw [← at_] at o1 o2 o3
      obtain ⟨cal, hcal, -⟩ := ResolverOp.callee_of_resOp S.thunk ho hat
      obtain ⟨i, rfl, f0, p0, -⟩ := resolver_back h0 hz hk' (edge_running (τ.step k hk)) rfl hq
        (by simp [MachEv.AbiTable.calleeAt, o3]) (fun _ h => by rw [o3] at h; cases h) o1 o2 hcal
      have st := stepAt_call S.prod (hk'.le (by omega)) (pos i (hk'.le (by omega))) (stub i (hk'.le (by omega)))
        (frameCall_resOp ho) (by rw [f0, p0]; exact hat)
      rw [f0, p0] at st
      have R := retSite_resolver T hg (C.next _ hg) (hq3.trans hq) K (by rw [← at_]; exact hat) ho hres st
      intro fr e1 e2
      obtain ⟨L', h1, h2⟩ := ps fr e1 e2
      rw [hq]
      exact ⟨L', h1, h2, R⟩)
    m hin
  exact fun fr hfr => H.checked (not_nt_of_raise nt hc nq) fr hfr fr rfl rfl

end BeamcProofs.RouteB.Checker.CallersRun
