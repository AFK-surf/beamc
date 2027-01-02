import BeamcProofs.CertCheck.CaughtPos
import BeamcProofs.CertCheck.CutEndLabel
import BeamcProofs.CertCheck.MachSymsEnv
import BeamcProofs.CertCheck.NoNewValue
import BeamcProofs.CertCheck.SegCheckSound
import BeamcProofs.CertCheck.SegprodOpPrem
import BeamcProofs.RouteB.Checker.BranchHopOf
import BeamcProofs.RouteB.Checker.EmptyWire
import BeamcProofs.RouteB.Checker.FollowStub
import BeamcProofs.RouteB.Checker.HeapStepRun
import BeamcProofs.RouteB.Checker.RunGuard
import BeamcProofs.RouteB.E2.CallRun

/-!
# The heap register's move at the next step of a followed run (`RunsOwe.moves`, HEAP-BUMP-8, MACRO-FACTS; LV)

`HeapStepRun.heapMoves_of_invBody` (P3) gives the move at a state where the walk's invariant holds. A run followed up to
`n` has it at `n`:

* at the last boundary `k` before `n` the machine is at a walk position (`walkB_followed`), or in propagation code;
* from `k` to `n` there is no boundary, so every step is one of an op the producer absorbs that only moves the pc
  (`body_step`): at the walk's current call, inside a resolver's call, at a tail resolver's exit or at a cut edge the
  next position, or this one, would be a boundary. So the invariant holds at `n` for the **same** walk state
  (`body_between`);
* a resolver's window and propagation code have no op that changes the heap register.

`moves_owed` is `RunsOwe.moves`. Named premises: `stub`, the move at a step inside a cold stub (T6, G7); of the program,
`MoveStat` (each field with its owner) and `RunStatic`.
-/

namespace BeamcProofs.RouteB.Checker.HeapMovesRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CaughtPos (Held)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodDispatch (DataOp OpPrem)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts SegWF)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.HeapRun (HeapHere HeapMoves)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroPred
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.NoTrapRun (NoB stub_stays window_stays)
open BeamcProofs.RouteB.Checker.RunPos (OnProp)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## The walk's position at a boundary -/

section Bound
variable {P : WProg World} {mabi : MachEv.Abi}

/-- **At a boundary of a run the whole-program instance follows** the machine is at a walk position past the boundary's
empty steps, or at an op of a propagation code, after which the run is at a boundary (`WalkPos.atB_run`, with the walk
position itself and the stack relation of the same source state). -/
theorem walkB_run {R : WRun P mabi} {Stack : List (Kont World) → State World → MachEv.State World → Prop}
    (ob : CutDepth.ObligationsD (wholeChecked P mabi R Stack) (wdepthT R) (oweW P))
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    {k : Nat} (rel : ∃ x σ, RelI (wholeChecked P mabi R Stack) x σ (k, 0))
    (run : (R.T.st k).outcome = .running)
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt) (hin : InLen R.T.len k) :
    (∃ σs, (∃ g pin ci y, OnWalkAt R g pin ci y (k, R.E k) σs) ∧
        ∃ ks, Stack ks σs (R.T.st k) ∨ StackL P mabi Stack ks σs (R.T.st k)) ∨
      (OnProp P (R.T.st k) ∧ (InLen R.T.len (k + 1) → R.B (k + 1))) := by
  obtain ⟨x, σ, hx⟩ := rel
  obtain ⟨x', σ', hx'⟩ := rel_full ob run hin (R.E k) 0 (Nat.zero_add _) hx
  have key : ∀ {c : Nat} {π : Nat → Nat} {i : Nat},
      (wholeChecked P mabi R Stack).Inv c π i σ' (k, R.E k) →
      (∃ p ∈ (wholeChecked P mabi R Stack).paths, Extends p c π i) →
      (∃ σs, (∃ g pin ci y, OnWalkAt R g pin ci y (k, R.E k) σs) ∧
          ∃ ks, Stack ks σs (R.T.st k) ∨ StackL P mabi Stack ks σs (R.T.st k)) ∨
        (OnProp P (R.T.st k) ∧ (InLen R.T.len (k + 1) → R.B (k + 1))) := by
    intro c π i hI hex
    rcases onWalk_or_prop_stack fn len lastNoCall hI hex with h | ⟨L, j, σ1, hj, hu, hp⟩
    · exact .inl ⟨σ', h⟩
    · refine .inr ⟨?_, fun hlt => (hp.2 0 (by omega) fun m e => hlt m e).1⟩
      obtain ⟨_, ops, pcs, hj, -, -, hf, hcode, hp, -⟩ := unw _ _ _ _ hu
      exact ⟨ops, pcs, _, hj, hf, hcode, hp⟩
  cases x' with
  | exit =>
    have h : WExit P mabi R σ' (k, R.E k) := hx'
    exact absurd run h.1
  | atCut c =>
    obtain ⟨hI, hex⟩ := ob.start c σ' _ hx'
    exact key (hI _) hex
  | inPath c π i => exact key hx'.1 hx'.2

variable {s0 : MachEv.State World} {σ0 : State World}

/-- **`walkB_run` of a followed run**, with what the source's frame holds of a caught exception. -/
theorem walkB_followed {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) (hF : MacroFacts.FollowedAt F)
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    {k : Nat} (hin : InLen τ.len k) (run : (τ.st k).outcome = .running) (hb : B P τ.st k) :
    (∃ σs, (∃ g pin ci y, OnWalkAt (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) σs) ∧
        Held P.arch mabi P.prog P.code σs (τ.st k)) ∨
      (OnProp P (τ.st k) ∧ (InLen τ.len (k + 1) → B P τ.st (k + 1))) := by
  rcases walkB_run (P := withProph P F.cm F.ma F.pw)
    (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) (Stack := F.Stack) F.obl.obl
    (fun g hg => (fn g hg).withProph _ _ _) len lastNoCall (k := k)
    (by
      obtain ⟨_, _, σ, _, _, -, ⟨x, hx, -, -⟩, -⟩ :=
        F.boundaries.settled k (show F.B k by rw [hF.bounds]; exact hb) hin
      exact ⟨x, σ, hx⟩) run unw hin with ⟨σs, h, ks, st | ⟨pr, st, -⟩⟩ | ⟨h, hn⟩
  · exact .inl ⟨σs, h, hF.held ks σs _ st⟩
  · -- `Held` reads the frame and the callers, not the process
    have hd := hF.held ks _ _ st
    exact .inl ⟨σs, h, ⟨⟨hd.link.1, hd.link.2⟩, hd.pos⟩⟩
  · refine .inr ⟨h, fun hi => ?_⟩
    have h1 : F.B (k + 1) := hn hi
    rw [hF.bounds] at h1
    exact h1

end Bound

/-! ## From a boundary to the next one -/

section Between
variable {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {τ : Traj (edgeW P mabi) s0}
  (hP : ProducerOf P) (h0 : s0.frames = []) (hz : s0.m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  {g : Nat} (T : TableOf P g)

include hP h0 hz thunk T in
/-- **An absorbed `CallInd` is inside its resolver's call**: the resolver three steps before it returned. -/
theorem callInd_window {i : Nat} (hin : InLen τ.len (i + 1)) {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    {q : Usize} {reg : U8} {n : U32} (hf : (τ.st i).func = g) (hp : (τ.st i).m.pc = ca.pos.val)
    (hr : ca.r = .Ok (.Goto q)) (ok' : CallOk (P.W g).p0 ca) (hop : ca.op = .CallInd reg n) : InWindow P τ.st i := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  obtain ⟨-, hne, hpos, hres⟩ := Call_callInd_resolver ca hr hop
  obtain ⟨op0, ho, hcall⟩ := ok'.res hne
  obtain ⟨l, n1, o1, o2, o3, hres0⟩ : ∃ l n1,
      (P.W g).mf.ops.val[ca.pB.resolver_pos.val + 1]? = some (.CmpRI ca.pB.ri.cret 0#i32) ∧
      (P.W g).mf.ops.val[ca.pB.resolver_pos.val + 2]? = some (.Jcc .Eq l) ∧
      (P.W g).mf.ops.val[ca.pB.resolver_pos.val + 3]? = some (.CallInd ca.pB.ri.cret n1) ∧
      (mach_verify.segprod.resolver_call_at (P.W g).p0 (P.W g).mf ca.pB.resolver_pos = ok true ∨
        mach_verify.segprod.resolver_handler_call_at (P.W g).p0 (P.W g).mf ca.pB.resolver_pos = ok true) := by
    rcases hres with hres | hres
    · obtain ⟨l, n1, o1, o2, o3⟩ := resolver_ops hres
      exact ⟨l, n1, o1, o2, o3, .inl (resolver_call_at_congr ok'.pb.2 hres)⟩
    · obtain ⟨l, n1, o1, o2, o3⟩ := MacroWindow.resolver_handler_ops hres
      exact ⟨l, n1, o1, o2, o3, .inr (BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_at_congr ok'.pb.2 hres)⟩
  rw [← at_] at hcall o1 o2 o3
  obtain ⟨cal, hcal, hcrs⟩ := ResolverOp.callee_of_resOp thunk ho hcall
  obtain ⟨j, rfl, f0, p0, ne⟩ := resolver_back h0 hz (hin.le (Nat.le_succ i))
    (edge_running (τ.step i hin)) hf (hp.trans hpos) (by simp [MachEv.AbiTable.calleeAt, o3])
    (fun _ h => by rw [o3] at h; cases h) o1 o2 hcal
  have hcr : ca.pB.ri.cret.val = P.arch.retReg := by rw [ok'.pb.2.ri]; exact hP.cret g
  have ne' : (τ.st (j + 1)).m.regs P.arch.retReg ≠ 0 := by
    rw [hcr] at ne
    simpa using ne
  refine ⟨j, by omega, by omega,
    ⟨⟨⟨_, by rw [f0, p0]; exact hcal, hcrs⟩, ca.pB.resolver_pos, p0, .inl (by rw [f0]; exact hres0)⟩, ne'⟩, fun ht
      => ?_⟩
  -- a tail call's fourth op is a `FrameExit`
  exfalso
  obtain ⟨q', hq', ht⟩ := ht
  rw [f0] at ht
  obtain ⟨_, _, -, -, h3, -⟩ := tail_ops ht
  rw [← at_, ← hq', p0, o3] at h3
  cases h3

include h0 hz thunk T in
/-- **An absorbed `CmpRI` is the op after a resolver.** -/
theorem cmpRI_after {i : Nat} (hin : InLen τ.len (i + 1)) {ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    {q : Usize} {reg : U8} {imm : I32} (hf : (τ.st i).func = g) (hp : (τ.st i).m.pc = ca.pos.val)
    (hr : ca.r = .Ok (.Goto q)) (ok' : CallOk (P.W g).p0 ca) (hop : ca.op = .CmpRI reg imm) :
    ∃ j, i = j + 1 ∧ AtResolver P (τ.st j) := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  obtain ⟨q0, op0, hpos, ho, hcall, hres⟩ := BranchHopOf.cmpRI_resolver ca hr hop
  have o : P.prog.opAt g (q0.val + 1) = some (.CmpRI reg imm) := by rw [at_, ← hpos, ca.atOp, hop]
  rw [← at_] at hcall
  obtain ⟨cal, hcal, hcrs⟩ := ResolverOp.callee_of_resOp thunk ho hcall
  obtain ⟨j, hj, f0, p0⟩ := pred_at (p := q0.val) h0 hz (hin.le (Nat.le_succ i)) (edge_running (τ.step i hin)) hf
    (hp.trans hpos) (by simp [MachEv.AbiTable.calleeAt, o]) (fun _ h => by rw [o] at h; cases h)
    (fun h => by rw [h.1] at hcal; cases hcal)
  refine ⟨j, hj, ⟨_, by rw [f0, p0]; exact hcal, hcrs⟩, q0, p0, .inl ?_⟩
  rw [f0]
  rcases hres with hres | hres
  · exact .inl (resolver_call_at_congr ok'.pb.2 hres)
  · exact .inr (resolver_handler_call_at_congr ok'.pb.2 hres)

variable (hg : g < P.nfun) (F : FnFacts P g) {k n : Nat} (hin : InLen τ.len n) (no : NoB P τ.st k n)
  (nS : ¬ InStub P τ.st n) (nW : ¬ InWindow P τ.st n) (nH : ¬ InHandler P τ.st n) (np : ¬ InProp P τ.st k)
  {eC : Nat → BitVec 64} {pin : EntryPin} {c : Nat} {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm}
  {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa} {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets}
  {σs : State World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {y : WState}
  {psT : certcheck_mach.path_check.P}
  (moved : ∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (τ.st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l)

include hP h0 hz thunk T hg F hin no nS nW nH np moved in
/-- **A step before the next boundary only moves the pc and keeps the walk's invariant**, for the same walk state: it is
an absorbed op's. -/
theorem body_step {i : Nat} (hki : k ≤ i) (hi : i + 1 ≤ n)
    (hb : InvBody (P.X g) eC pin c cm ma pw (P.W g) σs (τ.st i) pi ci ar0 w0 y psT)
    (ne : ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (τ.st i) d y) :
    (∃ q, τ.st (i + 1) = MidState.movePc (τ.st i) q) ∧
      InvBody (P.X g) eC pin c cm ma pw (P.W g) σs (τ.st (i + 1)) pi ci ar0 w0 y psT ∧
      ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (τ.st (i + 1)) d y := by
  have hin' : InLen τ.len (i + 1) := hin.le hi
  have hst := τ.step i hin'
  have tpOf : ∀ {s : MachEv.State World}, InvBody (P.X g) eC pin c cm ma pw (P.W g) σs s pi ci ar0 w0 y psT →
      TgtPc (P.X g) (P.W g) pin ci s y := by
    rintro s ⟨_, _, _, -, -, -, -, -, -, h⟩
    exact h
  have tp := tpOf hb
  have hf : (τ.st i).func = g := tp.1.trans F.func
  obtain ⟨-, hs, _, _, -, I, -⟩ := id tp
  have outS : ∀ j, k ≤ j → j ≤ n → ¬ InStub P τ.st j := fun j h1 h2 h => nS (stub_stays h h1 h2 no)
  have outW : ∀ j, k ≤ j → j ≤ n → ¬ InWindow P τ.st j := fun j h1 h2 h => nW (window_stays h h1 h2 no)
  have noB : ¬ B P τ.st (i + 1) := no (i + 1) (by omega) hi
  have hfn : P.prog.funcs[(τ.st i).func]? = some (P.W g).mf.ops.val := by rw [hf]; exact F.code
  obtain ⟨mv, body⟩ : (∃ q, τ.st (i + 1) = MidState.movePc (τ.st i) q) ∧
      InvBody (P.X g) eC pin c cm ma pw (P.W g) σs (τ.st (i + 1)) pi ci ar0 w0 y psT := by
    rcases MidState.tgtPc_head' tp with
      ⟨c1, hc, hp⟩ | ⟨ca, q, hp, hr, np', lp, next⟩ | ⟨c1, d, hc, tl⟩ | ⟨c1, d, hc, ed⟩
    · -- at the walk's current call: the next position is a boundary, or this one is
      exfalso
      by_cases hl : ∃ l, c1.op = .Label l
      · obtain ⟨l, hl⟩ := hl
        rcases Nat.lt_or_ge k i with hlt | hge
        · obtain ⟨e, he, hpe⟩ := F.cutLabel ci hs _ c1 l hc hl
          have hat : AtCut P (τ.st i) := by
            unfold AtCut
            rw [hf]
            exact ⟨hg, e, he, hp.symm.trans hpe⟩
          exact no i hlt (by omega) (.inl ⟨hat, outS i hki (by omega)⟩)
        · obtain rfl : i = k := by omega
          exact moved c1 hc hp.symm l hl
      · have hprod : Produced P (τ.st i) := by
          unfold Produced
          rw [hf]
          exact ⟨hg, ci, hs, _, c1, I.lt hc, hc, hp, fun l h => hl ⟨l, h⟩⟩
        by_cases hnh : AtHandlerResolver P (τ.st i) ∧ (τ.st (i + 1)).m.regs P.arch.retReg = 0
        · exfalso
          rcases Nat.lt_or_ge n (i + 9) with hn9 | hn9
          · exact nH ⟨i, by omega, hn9, hnh.1, hnh.2⟩
          · have hj := ((MacroWindow.handler_state hP (hin.le (by omega)) (by omega) (by omega) hnh.1 hnh.2).2.2 rfl).1
            exact no (i + 9) (by omega) hn9 (b_of_handler hj)
        · by_cases hinh : InHandler P τ.st (i + 1)
          · exfalso
            obtain ⟨i0, h1', h2', hr, hz⟩ := hinh
            rcases Nat.lt_or_ge n (i0 + 9) with hn9 | hn9
            · exact nH ⟨i0, by omega, hn9, hr, hz⟩
            · have hj := ((MacroWindow.handler_state hP (hin.le (by omega)) (by omega) (by omega) hr hz).2.2 rfl).1
              exact no (i0 + 9) (by omega) hn9 (b_of_handler hj)
          · exact noB (b_of_produced hprod (outS _ (by omega) hi) (outW _ (by omega) hi) hnh hinh)
    · have hop : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some ca.op := call_opAt ca hfn hp.symm
      rcases goto_op ca hr with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨cc, l, hl⟩ | ⟨reg, m, hl⟩ | ⟨reg, imm, hl⟩
      · obtain ⟨-, e, hsp⟩ := absorb_label_step ca hr hl hst hop hp.symm
        rw [e]
        refine ⟨⟨_, rfl⟩, ?_⟩
        exact MidState.invBody_goto hb (next hsp)
      · obtain ⟨-, e, hsp⟩ := absorb_jmp_step ca hr hl (labelPosOK_of_lp lp.pb.1 T.below l) T.uniq hfn hst hop
        rw [e]
        refine ⟨⟨_, rfl⟩, ?_⟩
        exact MidState.invBody_goto hb (next hsp)
      · obtain ⟨hq, hsp, rfl⟩ := MidState.absorbed_jcc ca hr np' hl
        rw [hl] at hop
        cases hcond : (τ.st i).m.condition .Eq with
        | none => exact (WalkReach.jcc_none_stuck hst hop hcond).elim
        | some b =>
          cases b with
          | false =>
            obtain ⟨-, e⟩ := BeamcProofs.RouteB.E2.step_jccNot hop hcond hst
            have hm : ({ τ.st i with m := (τ.st i).m.adv } : MachEv.State World) = MidState.movePc (τ.st i) q.val := by
              simp only [MidState.movePc, MState.adv, MState.goto, hq, hp]
            rw [e, hm]
            refine ⟨⟨_, rfl⟩, ?_⟩
            exact MidState.invBody_goto hb (next hsp)
          | true =>
            by_cases hj : IsHandlerJcc P (τ.st i)
            · rcases hj with ⟨q', c', hpc2 | hpc6, hcal', hcr', hres'⟩
              · exfalso
                obtain ⟨o1, l', -, -, -, o2, -, -, -⟩ :=
                  BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hres'
                have ho1 : P.prog.opAt (τ.st i).func (q'.val + 1) =
                    some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
                  rw [hf]; simp only [MachEv.Prog.opAt, T.code, Option.bind_eq_bind, Option.bind_some]; rwa [← hf]
                have ho2 : P.prog.opAt (τ.st i).func (q'.val + 2) = some (.Jcc .Eq l') := by
                  rw [hf]; simp only [MachEv.Prog.opAt, T.code, Option.bind_eq_bind, Option.bind_some]; rwa [← hf]
                obtain ⟨i1, hi1, f1, p1⟩ := MacroPred.pred_at (p := q'.val + 1) h0 hz (hin.le (by omega))
                  (edge_running hst) rfl hpc2 (by simp [MachEv.AbiTable.calleeAt, ho2])
                  (fun _ h => by rw [ho2] at h; cases h)
                  (by rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> (rw [ho1] at h; cases h))
                obtain ⟨i0, hi0, f0, p0⟩ := MacroPred.pred_at (p := q'.val) h0 hz (hin.le (by omega))
                  (edge_running (τ.step i1 (hin.le (by omega)))) f1 p1
                  (by simp [MachEv.AbiTable.calleeAt, ho1])
                  (fun _ h => by rw [ho1] at h; cases h)
                  (by rintro ⟨h, -⟩; rw [hcal'] at h; cases h)
                have ho1_i1 : opOf P (τ.st i1) = some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
                  change P.prog.opAt (τ.st i1).func (τ.st i1).m.pc = _
                  rw [f1, p1]; exact ho1
                obtain ⟨-, e1⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1_i1 (τ.step i1 (hin.le (by omega)))
                have hreg0 : (τ.st (i0 + 1)).m.regs P.arch.retReg = 0 := by
                  have hc2 : (τ.st i).m.condition .Eq = some true := hcond
                  rw [show i = i1 + 1 by omega, e1] at hc2
                  simp only [MState.condition, MState.setFlags, MState.adv, cmpCond] at hc2
                  rw [hP.cret] at hc2
                  have hbv0 : ((τ.st i1).m.regs P.arch.retReg : BitVec 64) = 0 := by
                    simpa [cmpCond] using hc2
                  rw [show i0 + 1 = i1 by omega]
                  exact hbv0
                have hr0 : AtHandlerResolver P (τ.st i0) :=
                  ⟨⟨c', by rw [f0, p0]; exact hcal', hcr'⟩, q', p0, by rw [f0]; exact hres'⟩
                rcases Nat.lt_or_ge n (i0 + 9) with hn9 | hn9
                · exact nH ⟨i0, by omega, hn9, hr0, hreg0⟩
                · have hj8 := ((MacroWindow.handler_state hP (hin.le (by omega)) (by omega) (by omega) hr0 hreg0).2.2 rfl).1
                  exact no (i0 + 9) (by omega) hn9 (b_of_handler hj8)
              · exact (noB (b_of_handler ⟨q', c', l, hpc6, hcal', hcr', hres', hop, hcond⟩)).elim
            · exact (noB (b_of_unwind (.inl ⟨l, hop, not_produced_of_fold T hf hp.symm hr np' lp hl, hj, hcond⟩))).elim
      · exact (outW i hki (by omega) (callInd_window hP h0 hz thunk T hin' hf hp.symm hr lp hl)).elim
      · exfalso
        obtain ⟨j, rfl, res⟩ := cmpRI_after h0 hz thunk T hin' hf hp.symm hr lp hl
        by_cases z : (τ.st (j + 1)).m.regs P.arch.retReg = 0
        · by_cases hh : AtHandlerResolver P (τ.st j)
          · rcases Nat.lt_or_ge n (j + 9) with hn9 | hn9
            · exact nH ⟨j, by omega, hn9, hh, z⟩
            · have hj := ((MacroWindow.handler_state hP (hin.le (by omega)) (by omega) (by omega) hh z).2.2 rfl).1
              exact no (j + 9) (by omega) hn9 (b_of_handler hj)
          · have hip : InProp P τ.st (j + 1) := .inr ⟨j, by omega, by omega, res, hh, z⟩
            rcases Nat.lt_or_ge k (j + 1) with hlt | hge
            · exact no (j + 1) hlt (by omega) (.inr (.inr (.inr (.inl hip))))
            · obtain rfl : k = j + 1 := by omega
              exact np hip
        · exact outW (j + 1) hki (by omega) ⟨j, by omega, by omega, ⟨res, z⟩, fun _ => by omega⟩
    · exact (noB (tail_of hP h0 hz hin' thunk F.code hf (I.ok _ _ hc) tl)).elim
    · exact (ne c1 d hc ed).elim
  refine ⟨mv, body, fun c1 d hc ed => ?_⟩
  have hf1 : (τ.st (i + 1)).func = g := (tpOf body).1.trans F.func
  exact noB (.inl ⟨(EmptyMoved.edgeAt_atCut F hg hs I hf1 hc ed).1, outS _ (by omega) hi⟩)

include hP h0 hz thunk T hg F hin no nS nW nH np moved in
/-- **The walk's invariant at every position before the next boundary**, for the walk state of the boundary `k`; the
machine there differs from the boundary's in the pc alone. -/
theorem body_between (hkn : k ≤ n) (hb : InvBody (P.X g) eC pin c cm ma pw (P.W g) σs (τ.st k) pi ci ar0 w0 y psT)
    (notEdge : ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (τ.st k) d y) :
    (∃ q, τ.st n = MidState.movePc (τ.st k) q) ∧
      InvBody (P.X g) eC pin c cm ma pw (P.W g) σs (τ.st n) pi ci ar0 w0 y psT ∧
      ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (τ.st n) d y := by
  have key : ∀ d, k + d ≤ n →
      (∃ q, τ.st (k + d) = MidState.movePc (τ.st k) q) ∧
        InvBody (P.X g) eC pin c cm ma pw (P.W g) σs (τ.st (k + d)) pi ci ar0 w0 y psT ∧
        ∀ c d', (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (τ.st (k + d)) d' y := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨⟨(τ.st k).m.pc, rfl⟩, hb, notEdge⟩
    | succ d ih =>
      intro h
      obtain ⟨⟨q, e⟩, h1, h2⟩ := ih (by omega)
      obtain ⟨⟨q', e'⟩, h3⟩ :=
        body_step hP h0 hz thunk T hg F hin no nS nW nH np moved (i := k + d) (by omega) (by omega) h1 h2
      have twice : MidState.movePc (τ.st (k + d)) q' = MidState.movePc (τ.st k) q' := by
        rw [e]
        first | done | rfl
      exact ⟨⟨q', e'.trans twice⟩, h3⟩
  have h := key (n - k) (by omega)
  rw [show k + (n - k) = n by omega] at h
  exact h

end Between

/-! ## The step at `n` -/

/-- A `MovRI`'s step keeps every register but its destination. -/
theorem movRI_keep {ops : List beamc_core.mach.MachOp} {m m' : MState} {d : U8} {imm : U64}
    (hop : ops[m.pc]? = some (.MovRI d imm)) (h : MachStep ops m m') {r : Nat} (hr : r ≠ d.val) :
    m'.regs r = m.regs r := by
  cases h <;> simp_all [MState.set, MState.adv]

/-- A step at a `LoadIdx` has a size of 1, 2, 4 or 8. -/
theorem loadIdx_size {ops : List beamc_core.mach.MachOp} {m m' : MState} {dst base index size : U8}
    (hop : ops[m.pc]? = some (.LoadIdx dst base index size)) (st : MachStep ops m m') :
    size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8 := by
  cases st <;> simp_all [LoadIdxSize]

/-- **No op of a propagation code changes the heap register** at a local step. -/
theorem prop_keep {P : WProg World} (ua : CutUnwind.UnwArch P.arch P.prog) {s : MachEv.State World} (h : OnProp P s)
    {ops : List beamc_core.mach.MachOp} (hops : P.prog.funcs[s.func]? = some ops) {m' : MState}
    (step : MachStep ops s.m m') : m'.regs P.arch.heapReg = s.m.regs P.arch.heapReg := by
  by_contra keep
  obtain ⟨op, hop, dat, ncmp⟩ := HeapStepRun.machStep_data step keep
  obtain ⟨ops', pcs, j, hj, hf', code, hp⟩ := h
  obtain ⟨-, hsteps, ⟨last, hl, hret⟩, -⟩ := id code
  obtain rfl : ops = ops' := Option.some.inj (hops.symm.trans hf')
  rw [hp] at hop
  rcases Nat.lt_or_ge (j + 1) pcs.length with h | h
  · have hs := hsteps j h
    generalize pcs[j + 1] = q at hs
    rcases hs with hs | ⟨op', h1, hw, -⟩
    swap
    · cases hw with
      | check _ => rw [hop] at h1; cases h1; exact ncmp _ _ rfl
      | move =>
        refine keep ?_
        rw [CutUnwind.ms_movRR step (by rw [hp]; exact h1)]
        simp [MState.adv, MState.set, Function.update_of_ne (code.heap j hj _ (.inl ⟨_, h1⟩)).symm]
      | load =>
        refine keep ?_
        rw [CutUnwind.ms_load step (by rw [hp]; exact h1)]
        simp [MState.adv, MState.load64, MState.set,
          Function.update_of_ne (code.heap j hj _ (.inr ⟨_, _, h1⟩)).symm]
    cases hs with
    | cmp h1 _ _ => rw [hop] at h1; cases h1; exact ncmp _ _ rfl
    | jcc h1 _ _ => rw [hop] at h1; cases h1; exact dat.1
    | label h1 => rw [hop] at h1; cases h1; exact dat.1
    | jmp h1 _ _ => rw [hop] at h1; cases h1; exact dat.1
    | movNV h1 hd _ =>
      rw [← hp] at h1
      exact keep (movRI_keep h1 step (by rw [hd]; exact ua.retHeap.symm))
    | frameExit h1 _ _ => rw [hop] at h1; cases h1; exact dat.2.2 _ rfl
  · have e : pcs[j] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = j by omega, List.getElem?_eq_getElem hj] at hl
      exact Option.some.inj hl
    rw [e, hret] at hop
    cases hop
    exact dat.1

/-- **No op inside a resolver's call changes the heap register** at a local step. -/
theorem window_keep {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} (hP : ProducerOf P)
    {τ : Traj (edgeW P mabi) s0} {n : Nat} (hin : InLen τ.len n) (hw : InWindow P τ.st n)
    {ops : List beamc_core.mach.MachOp} (hops : P.prog.funcs[(τ.st n).func]? = some ops) {m' : MState}
    (step : MachStep ops (τ.st n).m m') : m'.regs P.arch.heapReg = (τ.st n).m.regs P.arch.heapReg := by
  by_contra keep
  obtain ⟨op, hop, dat, ncmp⟩ := HeapStepRun.machStep_data step keep
  obtain ⟨-, op', ho, h⟩ := window_op hP hin hw
  simp only [MachEv.Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at ho
  rw [hop] at ho
  cases ho
  rcases h with ⟨a, v, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨f, rfl⟩
  · exact ncmp _ _ rfl
  · exact dat.1
  · exact dat.1
  · exact dat.2.2 _ rfl

/-- **After an iteration that leaves it running** the walk is at the accepted path's next step, and has one. -/
theorem tgtAt_after {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    (hA : Accepted X pi ci ar0 w0) {tr : List (Nat × Nat)} (ht : PathTrace X pi ci tr) {i : Nat}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) {y z : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hT : TgtAt X pi ci ar0 w0 i y psT lits)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y z)
    (rz : z.2.2.2.2 = true) : TgtAt X pi ci ar0 w0 (i + 1) z psT lits ∧ i + 1 < tr.length := by
  have hT' : TgtAt X pi ci ar0 w0 (i + 1) z psT lits := by
    obtain ⟨a, b, c, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, al, h1, h2, h3, h4, h5, h6, w⟩ := hT
    exact ⟨a, b, c, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, al, h1, h2, h3, h4, h5, h6, .iter w hi⟩
  refine ⟨hT', ?_⟩
  rcases EmptyMoved.step_of_trace hT' ht rz with ⟨_, h⟩ | hn
  · exact (List.getElem?_eq_some_iff.mp h).1
  -- a walk past the segment does not go on
  exfalso
  obtain ⟨_, _, u, hu, fine⟩ := BeamcProofs.CertCheck.WalkNext.tgtAt_next hA hT' rz
  obtain ⟨ar, st, cur, ev, r⟩ := z
  simp only at rz hn
  subst rz
  have hn' : cur.step = ssa_sym.sym.NONE := UScalar.eq_of_val_eq (hn.trans (by
    unfold opt_verify.seg.NONE ssa_sym.sym.NONE; rfl))
  have e := BeamcProofs.CertCheck.CutEndLabel.body_none (z := u) hn' hu
  subst e
  rcases fine with h | h
  · cases h
  · rcases h certcheck_mach.CM_SEGMENT with h | h
    · exact h rfl
    · revert h
      unfold certcheck_mach.CM_SEGMENT opt_verify.VALID
      decide

/-- **What the heap register's move asks of function `g`** (of the program and its certificate; named premises, the
fields of V2's `HopMachOf.SegStat` of the same names). -/
structure MoveStat (P : WProg World) (g : Nat) : Prop where
  /-- `cut_abi`'s heap register. -/
  hreg : (P.X g).abi.heap_reg.val = P.arch.heapReg
  /-- `check_segment` accepts each segment in the producer's arena. -/
  chk : ∀ (ci : Usize) (hs : ci.val < (P.X g).segs.val.length),
    opt_verify.seg.check_segment (P.W g).arF (P.X g).segs.val[ci.val] = ok true
  logic : (P.prog.consts g).logicFlags = true

section Run
variable {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow}
  {sigs : Sigs}

/-- **HEAP-BUMP-8 at a walk position**: `HeapStepRun.heapMoves_of_invBody` with its premises about the walk read off the
accepted path, and those of the program from `FnStat` and `MoveStat`. -/
theorem moves_at_walk {g : Nat} (F : FnFacts P g) (S : FnStat P mabi sigs g) (G : MoveStat P g)
    (x86 : P.arch = MachEv.Arch.x86) {eC : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {σs : State World} {s : MachEv.State World} {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {y : WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {tr : List (Nat × Nat)} {i : Nat}
    (hb : InvBody (P.X g) eC pin c cm ma pw (P.W g) σs s pi ci ar0 w0 y psT)
    (hA : Accepted (P.X g) pi ci ar0 w0) (ht : PathTrace (P.X g) pi ci tr) (hlt : i < tr.length)
    (hT : TgtAt (P.X g) pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true) (fa : Facts y.1)
    (env : s.m.env = P.prog.consts s.func) (here : HeapHere P.arch mabi s)
    {ops : List beamc_core.mach.MachOp} (hops : P.prog.funcs[s.func]? = some ops) {m' : MState}
    (step : MachStep ops s.m m') : HeapMoves P.arch mabi s { s with m := m' } := by
  obtain ⟨_, _, _, -, -, -, -, -, -, tp⟩ := id hb
  have hf : s.func = g := tp.1.trans F.func
  have ops_eq : ops = (P.W g).mf.ops.val := by
    rw [hf, F.code] at hops
    exact (Option.some.inj hops).symm
  have hops' : (P.X g).prog.funcs[s.func]? = some ops := by rw [F.prog]; exact hops
  subst ops_eq
  obtain ⟨hpc, hs, z, iz, fz⟩ := BeamcProofs.CertCheck.WalkNext.tgtAt_next hA hT hr
  have pre := S.grow i pi ci ar0 w0 y psT lits hA hT
  have hn : (P.X g).abi.heap_reg ≠ ssa_sym.sym.NONE := by
    intro h
    have e := G.hreg
    rw [h, x86] at e
    revert e
    unfold ssa_sym.sym.NONE
    decide
  have envN : s.m.env = (P.X g).prog.consts (P.X g).func := by rw [F.prog, F.func, env, hf]
  have h := HeapStepRun.heapMoves_of_invBody (arch := P.arch) (z := z) hb hT hr hn G.hreg
    (by rw [S.mabi]; exact here) (choices := alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms)
    (fun _ => iz) fz ⟨pre, fun h => by rw [S.room] at h; cases h⟩ fa
    (fun rz => by
      obtain ⟨hT', hi'⟩ := tgtAt_after hA ht hpc hs hT iz rz
      exact (EmptyWire.facts_at hA ht hi' hT' rz).1)
    (fun rz gr => by
      obtain ⟨hT', hi'⟩ := tgtAt_after hA ht hpc hs hT iz rz
      exact BeamcProofs.CertCheck.NoNewValue.tgtAt_noNew (Reads.ofState s.m) hA ht hlt hi' hT hT' hr rz gr)
    (fun h stp hstp => by
      have pr := BeamcProofs.CertCheck.Coh.wArena_prefix pre
      have wf0 : BeamcProofs.SsaSym.W.Arena.WF (wArena (P.W g).arF) := fun a n h =>
        fa.1 a n (BeamcProofs.CertCheck.AddSound.prefix_getElem? pr h)
      exact SegWF.mono pr (BeamcProofs.CertCheck.SegCheckSound.segWF_of_check_segment wf0 (G.chk ci h) hstp))
    hops' step
    (fun cl hc dat hop E we => by
      exact
        { hop := hop
          st := fun _ _ => step
          logic := by rw [env, hf]; exact G.logic
          syms := BeamcProofs.CertCheck.MachSyms.envSyms_of_machSyms we.2 envN
          setcc := fun cond dst h => by
            obtain ⟨-, _, _, _, _, I, _⟩ := id tp
            obtain ⟨cl', hc', o, -⟩ := I.get _ _ (List.getElem?_eq_getElem (I.lt hc))
            obtain rfl := Option.some.inj (hc.symm.trans hc')
            obtain ⟨kind, hcr, -⟩ := HeapStepRun.data_step cl dat o
            have e := cl.eq
            rw [hcr, h] at e
            exact BeamcProofs.CertCheck.SegprodOpPrem.one_op_setCC_cond e
          idx := fun _ _ _ _ h => loadIdx_size (by rw [hop, h]) step
          frameSp := fun f h => (h.elim (dat.2.1 f) (dat.2.2 f)).elim
          enter := fun f h => absurd h (dat.2.1 f)
          exit := fun f h => absurd h (dat.2.2 f) })
  rw [S.mabi] at h
  exact h

/-- **The walk's invariant holds of the machine at `s`**, for a running walk state of an accepted path of `g`. -/
def AtBody (P : WProg World) (g : Nat) (s : MachEv.State World) : Prop :=
  g < P.nfun ∧ ∃ (eC : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm) (ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets) (σs : State World) (pi ci : Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64) (y : WState) (psT : certcheck_mach.path_check.P)
    (lits : certcheck_word.Lits) (tr : List (Nat × Nat)) (i : Nat),
    InvBody (P.X g) eC pin c cm ma pw (P.W g) σs s pi ci ar0 w0 y psT ∧ Accepted (P.X g) pi ci ar0 w0 ∧
    PathTrace (P.X g) pi ci tr ∧ i < tr.length ∧ TgtAt (P.X g) pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧
    Facts y.1

/-- `AtBody` with the source's state `σs`. -/
def AtBodyAt (P : WProg World) (g : Nat) (s : MachEv.State World) (σs : State World) : Prop :=
  g < P.nfun ∧ ∃ (eC : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm) (ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets) (pi ci : Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64) (y : WState) (psT : certcheck_mach.path_check.P)
    (lits : certcheck_word.Lits) (tr : List (Nat × Nat)) (i : Nat),
    InvBody (P.X g) eC pin c cm ma pw (P.W g) σs s pi ci ar0 w0 y psT ∧ Accepted (P.X g) pi ci ar0 w0 ∧
    PathTrace (P.X g) pi ci tr ∧ i < tr.length ∧ TgtAt (P.X g) pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧
    Facts y.1

theorem AtBodyAt.at {P : WProg World} {g : Nat} {s : MachEv.State World} {σs : State World} (h : AtBodyAt P g s σs) :
    AtBody P g s := by
  obtain ⟨hg, eC, pin, c, cm, ma, pw, pi, ci, ar0, w0, y, psT, lits, tr, i, h⟩ := h
  exact ⟨hg, eC, pin, c, cm, ma, pw, σs, pi, ci, ar0, w0, y, psT, lits, tr, i, h⟩

/-- **At a position of a followed run outside the cold stubs and the resolvers' calls** the walk's invariant holds, and
of the same source state `Held`: what its frame holds of a caught exception is what the machine has pending. Or the run
is at an op of a propagation code. -/
theorem here_held {cert : MachRel.Cert} (b : Boot P mabi cert s0 σ0) (S : ProgStat P mabi row sigs)
    {τ : Traj (edgeW P mabi) s0} {n j : Nat} (hin : InLen τ.len n) (hj : j ≤ n)
    (run : ∀ k, k ≤ n → (τ.st k).outcome = .running) (H : FollowedTo σ0 τ n) (nS : ¬ InStub P τ.st j)
    (nW : ¬ InWindow P τ.st j) (nH : ¬ InHandler P τ.st j) :
    (∃ g σs, AtBodyAt P g (τ.st j) σs ∧ Held P.arch mabi P.prog P.code σs (τ.st j)) ∨ OnProp P (τ.st j) := by
  obtain ⟨_, _, _, _, init, -⟩ := b.boot
  obtain ⟨F, hF, owes, -⟩ := H
  obtain ⟨k, hk, hb, no⟩ := last_boundary (b_zero hF) j
  have hkn : k ≤ n := hk.trans hj
  rcases walkB_followed F hF S.facts (len_of S.trace) (lastNoCall_of S.trace)
      (fun _ _ _ _ h => by rw [S.unw] at h; exact h) (hin.le hkn) (run k hkn) hb with
    ⟨σs, ⟨g, pin, ci, y, hw⟩, hd⟩ | ⟨hp, hn⟩
  · obtain ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, trav, hA, ht, hlt, hT, hr, fa, hbk⟩ := id hw
    have np : ¬ InProp P τ.st k := by
      have h : ¬ F.U k := trav.2.2
      rw [hF.prop] at h
      exact not_inProp_of h
    obtain ⟨⟨q, e⟩, hbn, -⟩ := body_between S.prod init.2.2.1 init.2.1 S.thunk (S.fn g hg).table hg (S.facts g hg)
      (hin.le hj) no nS nW nH np (owes.moved k hkn hb g pin ci y hw.on) hk hbk
      (owes.notEdge k hkn hb g pin ci y hw.on)
    refine .inl ⟨g, σs, ⟨hg, eC, pin, _, _, _, _, pi, ci, ar0, w0, y, psT, lits, tr, i, hbn, hA, ht, hlt, hT, hr, fa⟩,
      hd.mach fun ex h => ?_⟩
    -- the pc is not read by `ExcOf`
    rw [e]
    exact h
  · rcases Nat.lt_or_ge k j with h | h
    · exact (no (k + 1) (by omega) h (hn (hin.le (by omega)))).elim
    · obtain rfl : k = j := by omega
      exact .inr hp

/-- `here_held` without the exception. -/
theorem here_followed {cert : MachRel.Cert} (b : Boot P mabi cert s0 σ0) (S : ProgStat P mabi row sigs)
    {τ : Traj (edgeW P mabi) s0} {n j : Nat} (hin : InLen τ.len n) (hj : j ≤ n)
    (run : ∀ k, k ≤ n → (τ.st k).outcome = .running) (H : FollowedTo σ0 τ n) (nS : ¬ InStub P τ.st j)
    (nW : ¬ InWindow P τ.st j) (nH : ¬ InHandler P τ.st j) : (∃ g, AtBody P g (τ.st j)) ∨ OnProp P (τ.st j) :=
  (here_held b S hin hj run H nS nW nH).imp_left fun ⟨g, _, h, _⟩ => ⟨g, h.at⟩

set_option maxHeartbeats 800000 in
/-- **HEAP-BUMP-8 at a local step from a running state of a followed run.** `stub`: inside a cold stub (T6, G7). -/
theorem moves_local {cert : MachRel.Cert} (b : Boot P mabi cert s0 σ0) (S : ProgStat P mabi row sigs)
    (G : ∀ g, g < P.nfun → MoveStat P g) (x86 : P.arch = MachEv.Arch.x86) {τ : Traj (edgeW P mabi) s0} {n : Nat}
    (hin : InLen τ.len n) (run : ∀ k, k ≤ n → (τ.st k).outcome = .running) (H : FollowedTo σ0 τ n)
    (here : HeapHere P.arch mabi (τ.st n)) {ops : List beamc_core.mach.MachOp} {m' : MState}
    (stub : InStub P τ.st n → HeapMoves P.arch mabi (τ.st n) { τ.st n with m := m' })
    (hops : P.prog.funcs[(τ.st n).func]? = some ops) (step : MachStep ops (τ.st n).m m') :
    HeapMoves P.arch mabi (τ.st n) { τ.st n with m := m' } := by
  obtain ⟨_, _, _, _, init, -⟩ := b.boot
  by_cases nS : InStub P τ.st n
  · exact stub nS
  by_cases nW : InWindow P τ.st n
  · exact .inl (window_keep S.prod hin nW hops step)
  by_cases nH : InHandler P τ.st n
  · obtain ⟨i, h1, h2, hres, z⟩ := nH
    have ⟨⟨c', hcal, hcr⟩, q, hq, hshape⟩ := hres
    obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step i (hin.le (by omega)))
    obtain ⟨hres', -, -⟩ := hrow
    rw [S.prod.next c' hcr] at hres'
    obtain ⟨hpc1, hfn1, -⟩ := hres'
    obtain ⟨ops0, hops0⟩ : ∃ ops0, P.prog.funcs[(τ.st i).func]? = some ops0 := by
      cases hf' : P.prog.funcs[(τ.st i).func]? with
      | some ops0 => exact ⟨ops0, rfl⟩
      | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
    have hmf := S.prod.ops _ _ hops0
    obtain ⟨hlp, hbelow, huniq, hrets0⟩ := S.prod.tramp _ _ hops0
    subst hmf
    obtain ⟨hcmp0, l_rerr, l_chk, h1l, lp_rerr, d_nv, imm_nv, imm_chk,
      hj1, hlp_rerr, hlbl_rerr, hd_nv, hmov, himm_nv, hjmp, hlbl_chk, hcmp1, himm_chk, hj2⟩ :=
      MacroWindow.resolver_tramp_spec hshape hlp hbelow
    have at_ : ∀ m, P.prog.opAt (τ.st i).func m = (P.W (τ.st i).func).mf.ops.val[m]? := by
      intro m; simp [MachEv.Prog.opAt, hops0]
    have ho1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
        some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
      rw [hfn1, hpc1, at_, hq]; exact hcmp0
    rcases Nat.lt_or_ge n (i + 2) with hlt | hge
    · obtain rfl : n = i + 1 := by omega
      simp [MachEv.Prog.opAt, hops] at ho1
      exact .inl (by
        cases step <;> (try simp_all only [Option.some.injEq, reduceCtorEq]) <;>
          simp [MState.adv, MState.setFlags])
    obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (i + 1) (hin.le (by omega)))
    have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn1
    have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
      rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
    have ho2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
      rw [f2, p2, at_, hq]; exact hj1
    rcases Nat.lt_or_ge n (i + 3) with hlt | hge
    · obtain rfl : n = i + 2 := by omega
      simp [MachEv.Prog.opAt, hops] at ho2
      exact .inl (by
        cases step <;> (try simp_all only [Option.some.injEq, reduceCtorEq]) <;>
          simp [MState.adv, MState.goto, MState.setFlags])
    have hcond2 : (τ.st (i + 2)).m.condition .Eq = some true := by
      rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
      rw [S.prod.cret, z]; simp
    obtain ⟨q3, hq3_lbl, e3⟩ := MacroWindow.local_step_jccTaken (by rw [f2]; exact hops0) ho2 hcond2
      (τ.step (i + 2) (hin.le (by omega)))
    have hq3_eq : q3 = lp_rerr.val := by
      obtain ⟨l', hl', heq⟩ := hlp.2 l_rerr.val lp_rerr hlp_rerr hlbl_rerr
      rcases heq with heq | hlast
      · exact huniq l_rerr q3 lp_rerr.val hq3_lbl (by rwa [UScalar.eq_of_val_eq heq] at hl')
      · have := hbelow q3 l_rerr hq3_lbl
        have := hlp.1
        omega
    have f3 : (τ.st (i + 3)).func = (τ.st i).func := by rw [e3]; exact f2
    have p3 : (τ.st (i + 3)).m.pc = lp_rerr.val := by rw [e3]; exact hq3_eq
    have ho3 : P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = some (.Label l_rerr) := by
      rw [f3, p3, at_, ← hq3_eq]; exact hq3_lbl
    rcases Nat.lt_or_ge n (i + 4) with hlt | hge
    · obtain rfl : n = i + 3 := by omega
      simp [MachEv.Prog.opAt, hops] at ho3
      exact .inl (by
        cases step <;> (try simp_all only [Option.some.injEq, reduceCtorEq]) <;>
          simp [MState.adv])
    have e4 := MacroWindow.local_step_label (by rw [f3]; exact hops0) ho3 (τ.step (i + 3) (hin.le (by omega)))
    have f4 : (τ.st (i + 4)).func = (τ.st i).func := by rw [e4]; exact f3
    have p4 : (τ.st (i + 4)).m.pc = lp_rerr.val + 1 := by rw [e4]; simp [MState.adv, p3]
    have ho4 : P.prog.opAt (τ.st (i + 4)).func (τ.st (i + 4)).m.pc = some (.MovRI d_nv imm_nv) := by
      rw [f4, p4, at_]; exact hmov
    rcases Nat.lt_or_ge n (i + 5) with hlt | hge
    · obtain rfl : n = i + 4 := by omega
      simp [MachEv.Prog.opAt, hops] at ho4
      have hne : d_nv.val ≠ P.arch.heapReg := by
        have hr := hrets0 d_nv hd_nv
        have hrh : P.arch.retReg ≠ P.arch.heapReg := S.arch.retHeap
        omega
      exact .inl (by
        cases step <;> (try simp_all only [Option.some.injEq, reduceCtorEq, beamc_core.mach.MachOp.MovRI.injEq]) <;>
          simp [MState.adv, MState.set, Function.update_of_ne hne.symm])
    have e5 := MacroWindow.local_step_movRI (by rw [f4]; exact hops0) ho4 (τ.step (i + 4) (hin.le (by omega)))
    have f5 : (τ.st (i + 5)).func = (τ.st i).func := by rw [e5]; exact f4
    have p5 : (τ.st (i + 5)).m.pc = lp_rerr.val + 2 := by rw [e5]; simp [MState.adv, MState.set]; omega
    have ho5 : P.prog.opAt (τ.st (i + 5)).func (τ.st (i + 5)).m.pc = some (.Jmp l_chk) := by
      rw [f5, p5, at_]; exact hjmp
    rcases Nat.lt_or_ge n (i + 6) with hlt | hge
    · obtain rfl : n = i + 5 := by omega
      simp [MachEv.Prog.opAt, hops] at ho5
      exact .inl (by
        cases step <;> (try simp_all only [Option.some.injEq, reduceCtorEq]) <;>
          simp [MState.adv, MState.goto])
    obtain ⟨q6, hq6_lbl, e6⟩ := MacroWindow.local_step_jmp (by rw [f5]; exact hops0) ho5
      (τ.step (i + 5) (hin.le (by omega)))
    have hq6_eq : q6 = q.val + 4 := huniq l_chk q6 (q.val + 4) hq6_lbl hlbl_chk
    have f6 : (τ.st (i + 6)).func = (τ.st i).func := by rw [e6]; exact f5
    have p6 : (τ.st (i + 6)).m.pc = q.val + 4 := by rw [e6]; exact hq6_eq
    have ho6 : P.prog.opAt (τ.st (i + 6)).func (τ.st (i + 6)).m.pc = some (.Label l_chk) := by
      rw [f6, p6, at_]; exact hlbl_chk
    rcases Nat.lt_or_ge n (i + 7) with hlt | hge
    · obtain rfl : n = i + 6 := by omega
      simp [MachEv.Prog.opAt, hops] at ho6
      exact .inl (by
        cases step <;> (try simp_all only [Option.some.injEq, reduceCtorEq]) <;>
          simp [MState.adv])
    have e7 := MacroWindow.local_step_label (by rw [f6]; exact hops0) ho6 (τ.step (i + 6) (hin.le (by omega)))
    have f7 : (τ.st (i + 7)).func = (τ.st i).func := by rw [e7]; exact f6
    have p7 : (τ.st (i + 7)).m.pc = q.val + 5 := by rw [e7]; simp [MState.adv, p6]
    have ho7 : P.prog.opAt (τ.st (i + 7)).func (τ.st (i + 7)).m.pc =
        some (.CmpRI (P.W (τ.st i).func).p0.ri.cret imm_chk) := by
      rw [f7, p7, at_]; exact hcmp1
    rcases Nat.lt_or_ge n (i + 8) with hlt | hge
    · obtain rfl : n = i + 7 := by omega
      simp [MachEv.Prog.opAt, hops] at ho7
      exact .inl (by
        cases step <;> (try simp_all only [Option.some.injEq, reduceCtorEq]) <;>
          simp [MState.adv, MState.setFlags])
    · obtain rfl : n = i + 8 := by omega
      obtain ⟨-, e8⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho7 (τ.step (i + 7) (hin.le (by omega)))
      have ho8 : P.prog.opAt (τ.st (i + 8)).func (τ.st (i + 8)).m.pc = some (.Jcc .Eq h1l) := by
        rw [show (τ.st (i + 8)).func = (τ.st i).func by rw [e8]; exact f7,
            show (τ.st (i + 8)).m.pc = q.val + 6 by rw [e8]; simp [MState.adv, MState.setFlags, p7],
            at_]; exact hj2
      simp [MachEv.Prog.opAt, hops] at ho8
      exact .inl (by
        cases step <;> (try simp_all only [Option.some.injEq, reduceCtorEq]) <;>
          simp [MState.adv, MState.goto])
  rcases here_followed b S hin (Nat.le_refl n) run H nS nW nH with
    ⟨g, hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbn, hA, ht, hlt, hT, hr, fa⟩ | hp
  · have env : (τ.st n).m.env = P.prog.consts (τ.st n).func := by
      refine BeamcProofs.RouteB.E2.envOk_run (fun k hk => τ.step k (hin.le hk)) ?_ n le_rfl
      show (τ.st 0).m.env = P.prog.consts (τ.st 0).func
      rw [τ.start, init.1]
      exact init.2.2.2.2.2.2.1
    exact moves_at_walk (S.facts g hg) (S.fn g hg) (G g hg) x86 hbn hA ht hlt hT hr fa env here hops step
  · exact .inl (prop_keep S.arch hp hops step)

/-- **What a local step inside a cold stub is owed** (named premise; T6, G7): asked of a followed run only. -/
def StubMoves (P : WProg World) (mabi : MachEv.Abi) (σ0 : State World) (s0 : MachEv.State World) : Prop :=
  ∀ (τ : Traj (edgeW P mabi) s0) n, InLen τ.len n → SoFar σ0 τ → FollowedTo σ0 τ n → InStub P τ.st n →
    ∀ ops m', P.prog.funcs[(τ.st n).func]? = some ops → MachStep ops (τ.st n).m m' →
      HeapMoves P.arch mabi (τ.st n) { τ.st n with m := m' }

/-- **`RunsOwe.moves`**: the next step of a followed run, unless a runtime row, keeps the heap register or moves it to an
aligned word of the young generation. -/
theorem moves_owed {cert : MachRel.Cert} (b : Boot P mabi cert s0 σ0) (S : ProgStat P mabi row sigs)
    (G : ∀ g, g < P.nfun → MoveStat P g) (x86 : P.arch = MachEv.Arch.x86)
    (real : mabi = BeamcProofs.Sim.F0.AbiWitness.abiReal) {dep : Nat → Nat → Bool}
    (st : RunFrames.RunStatic P.prog P.tbl dep)
    (stub : StubMoves P mabi σ0 s0) (τ : Traj (edgeW P mabi) s0) (n : Nat) (hn : InLen τ.len (n + 1))
    (so : SoFar σ0 (upto τ n (hn.le (Nat.le_succ n)))) (H : FollowedTo σ0 (upto τ n (hn.le (Nat.le_succ n))) n)
    (here : ∀ k, k ≤ n → HeapHere P.arch mabi (τ.st k))
    (nr : ¬ ∃ c, MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals (P.tbl.row c) (τ.st n) (τ.ev n)
      (τ.st (n + 1))) :
    HeapMoves P.arch mabi (τ.st n) (τ.st (n + 1)) := by
  have h : MachEvStep P.arch mabi P.prog P.tbl P.runtime (τ.st n) (τ.ev n) (τ.st (n + 1)) := τ.step n hn
  have loc : ∀ ops m', P.prog.funcs[(τ.st n).func]? = some ops → MachStep ops (τ.st n).m m' →
      τ.st (n + 1) = { τ.st n with m := m' } → HeapMoves P.arch mabi (τ.st n) (τ.st (n + 1)) := by
    intro ops m' hops step e
    rw [e]
    exact moves_local (τ := upto τ n (hn.le (Nat.le_succ n))) b S G x86 (inLen_upto n)
      (fun k hk => running_of_step (τ := τ) (hn.le (Nat.succ_le_succ hk))) H (here n (Nat.le_refl n))
      (fun hs => stub _ n (inLen_upto n) so H hs ops m' hops step) hops step
  subst real
  rw [x86] at h nr loc ⊢
  exact RunGuard.moves_of_walk st loc h nr

end Run

end BeamcProofs.RouteB.Checker.HeapMovesRun
