import BeamcProofs.RouteB.Checker.EmptySel
import BeamcProofs.RouteB.Checker.HeapStepRun
import BeamcProofs.RouteB.Checker.RunBounds

/-!
# The walk is at no unwinding jump (UNW-BOUNDARY; LV)

* `unw_of`: a walk position outside `Raising` is at no unwinding jump. At the folded check's `Jcc`, taken, the step
  before was its `CmpRI` with the exception's word in the return register (`AtFail`); at the `Jmp` after
  `CallRt Raise`, the step before was that call. The walk's other positions are at no such op.
* `retSafe_of`: a return whose value the return register represents lands at no check that fails: the caller's check
  compares with the non-value, which represents nothing.
* `body_here`, `tgtPc_here`, `pinCtx_here`: the walk's position from the invariant and a listed path that extends it.
-/

namespace BeamcProofs.RouteB.Checker.RaisingRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodSound (call_exc_value_spec p_prop_spec jcc_goto imm_cast_bv)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf (absorbed_noStub)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroPred
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.ResolverTgt (index_of)
open BeamcProofs.RouteB.Checker.RetSiteOf (CheckAt packed_ok)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## What a check compares with -/

theorem nonValue_bv : (abi.TERM_THE_NON_VALUE : U64).bv = MachEv.theNonValue := by
  unfold abi.TERM_THE_NON_VALUE
  rfl

/-- A direct call of another function than the packed resolver signals an exception by the non-value only. -/
theorem exc_direct {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {q : Usize} {k : U64}
    {f n : U32} (hat : mf.ops.val[q.val]? = some (.CallFunc f n))
    (nf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f)
    (h : mach_verify.segprod.call_exc_value p mf q k = ok true) : k = abi.TERM_THE_NON_VALUE := by
  obtain ⟨t, ht⟩ := packed_ok
  have ne : f ≠ t := by
    rintro rfl
    exact nf ht
  unfold mach_verify.segprod.call_exc_value at h
  rw [index_of hat] at h
  simp only [bind_tc_ok, ht] at h
  rw [if_neg ne] at h
  simpa using Result.ok_injective h

section
variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **The check an absorbed `Jcc` ends**, as the producer reads it. -/
theorem checkAt_absorbed {p0 : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} (c : Call mf sigs atoms) {l : U32} (hop : c.op = .Jcc .Eq l)
    {g : Usize} (hr : c.r = .Ok (.Goto g)) (np : c.pA.steps.val.length = c.pB.steps.val.length) (ok' : CallOk p0 c) :
    ∃ (q : Usize) (imm : I32), c.pos.val = q.val + 2 ∧ CheckAt p0 mf q l ∧
      mf.ops.val[q.val + 1]? = some (.CmpRI p0.ri.cret imm) := by
  have hst := absorbed_noStub c hop hr np
  have e := c.eq
  rw [hop, hr] at e
  obtain ⟨-, -, -, -, -, -, -, -, imm, k, o1, conv, hp⟩ := jcc_goto (one_op_jcc_eq e) hst
  obtain ⟨h2, q, hq, hx, hb⟩ := p_prop_spec hp
  have hpos : c.pos.val = q.val + 2 := by omega
  have o1 : mf.ops.val[q.val + 1]? = some (.CmpRI p0.ri.cret imm) := by
    rw [show q.val + 1 = c.pos.val - 1 by omega, o1, ok'.pb.2.ri]
  have hat : mf.ops.val[c.pos.val]? = some (.Jcc .Eq l) := by rw [c.atOp, hop]
  refine ⟨q, imm, hpos, ⟨?_, by rw [← hpos]; exact hat, imm, k, o1, conv, fun p hri hl => ?_⟩, o1⟩
  · rw [← propBlock_congr ok'.pb.2]
    exact hb
  · exact call_exc_value_congr (hri.trans ok'.pb.2.ri.symm) (fun r n h => (hl r n h).trans
      (UScalar.eq_of_val_eq (ok'.ci.2 .Eq l q.val r n p0.ri.cret imm hat hpos h o1)).symm) hx

/-- **A walk position outside `Raising` is at no unwinding jump.** -/
theorem unw_of (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0) {k : Nat}
    (hin : InLen τ.len k) (run : (τ.st k).outcome = .running) {g : Nat} (hg : g < P.nfun) (T : TableOf P g)
    (hf : (τ.st k).func = g) {pin : EntryPin} {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    (hpc : TgtPc (P.X g) (P.W g) pin ci (τ.st k) y) (nr : ¬ Raising P τ.st k) : ¬ UnwindJump P (τ.st k) := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  rintro (⟨l, hop, np, hcond⟩ | ⟨l, p, sf, hop, hp, hcall⟩)
  · obtain ⟨-, hs, c, d, -, I, hc, pos, -⟩ := hpc
    have hop1 : (P.W g).mf.ops.val[(τ.st k).m.pc]? = some (.Jcc .Eq l) := by
      rw [← at_, ← hf]
      exact hop
    rcases pos with ⟨ab, -, -⟩ | tl | ed
    · generalize hy : c.entry = y' at ab
      cases ab with
      | refl =>
        have hp : c.pos.val = (τ.st k).m.pc := congrArg Prod.fst hy
        refine np ?_
        unfold Produced
        rw [hf]
        refine ⟨hg, ci, hs, _, c, I.lt hc, hc, hp, fun l' h' => ?_⟩
        have h := c.atOp
        rw [hp, hop1, h'] at h
        cases h
      | goto ca hx hr nps ok' _ _ =>
        have hp : ca.pos.val = (τ.st k).m.pc := congrArg Prod.fst hx
        have hop2 : ca.op = .Jcc .Eq l := Option.some.inj (ca.atOp.symm.trans (by rw [hp]; exact hop1))
        obtain ⟨q, imm, hpos, K, o1⟩ := checkAt_absorbed ca hop2 hr nps ok'
        have oj : P.prog.opAt g (q.val + 1 + 1) = some (.Jcc .Eq l) := by
          rw [at_, show q.val + 1 + 1 = (τ.st k).m.pc by omega]
          exact hop1
        have oc : P.prog.opAt g (q.val + 1) = some (.CmpRI (P.W g).p0.ri.cret imm) := by rw [at_]; exact o1
        obtain ⟨i, rfl, hfi, hpi⟩ := pred_at (p := q.val + 1) h0 hz hin run hf (by omega)
          (by simp [MachEv.AbiTable.calleeAt, oj]) (fun _ h => by cases oj.symm.trans h) (by
            rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases oc.symm.trans h)
        have hopi : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.CmpRI (P.W g).p0.ri.cret imm) := by
          rw [hfi, hpi]
          exact oc
        obtain ⟨-, e1⟩ := BeamcProofs.RouteB.E2.step_cmpRI hopi (τ.step i hin)
        rw [e1, MState.condition_of_flags _ .Eq nofun
          (a := (τ.st i).m.regs (P.W g).p0.ri.cret.val) (b := imm.bv.signExtend 64) rfl] at hcond
        have hreg : (τ.st i).m.regs (P.W g).p0.ri.cret.val = imm.bv.signExtend 64 := by
          simpa [cmpCond] using hcond
        rw [hP.cret g] at hreg
        refine nr (.inr (.inr ⟨i, rfl, .inl ⟨edge_running (τ.step i hin), q, l, imm, ?_⟩⟩))
        rw [hfi]
        exact ⟨K, hpi, hopi, hreg⟩
    · obtain ⟨⟨-, _, _, _, n, -, -, -, -, h3, h4⟩, ⟨-, hp, -⟩ | ⟨-, hp, -⟩⟩ := tl
      · rw [hp] at hop1
        cases hop1.symm.trans h3
      · rw [hp] at hop1
        cases hop1.symm.trans h4
    · obtain ⟨-, -, cond, l1, l', -, -, hp⟩ := ed
      rcases (I.ok _ _ hc).pb.1.labOk l' with h | ⟨l2, h⟩
      · have lt := (List.getElem?_eq_some_iff.mp hop1).1
        have le : (P.W g).mf.ops.val.length ≤ Usize.max := (P.W g).mf.ops.property
        rw [hp, h, HeapStepRun.nopos_val] at lt
        omega
      · rw [← hp, hop1] at h
        cases h
  · rw [hf] at hcall
    have oj : P.prog.opAt g (p + 1) = some (.Jmp l) := by
      rw [← hf, ← hp]
      exact hop
    obtain ⟨i, rfl, hfi, hpi⟩ := pred_at (p := p) h0 hz hin run hf hp
      (by simp [MachEv.AbiTable.calleeAt, oj]) (fun _ h => by cases oj.symm.trans h) (by
        rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> cases hcall.symm.trans h)
    refine nr (.inr (.inr ⟨i, rfl, .inr ⟨sf, ?_⟩⟩))
    show P.prog.opAt (τ.st i).func (τ.st i).m.pc = _
    rw [hfi, hpi]
    exact hcall

/-- **A value returned is no failure** (`RetSafe`). -/
theorem retSafe_of (hP : ProducerOf P)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {R : WRun P mabi} (h0 : (R.T.st 0).frames = []) : RetSafe P R := by
  rintro i hin hop h v hv ⟨run, q, l, imm, K, hpc, hopc, hreg⟩
  obtain ⟨imm', k, o1, conv, exc⟩ := K.cmp
  have hopc : P.prog.opAt (R.T.st (i + 1)).func (R.T.st (i + 1)).m.pc =
    some (.CmpRI (P.W (R.T.st (i + 1)).func).p0.ri.cret imm) := hopc
  have code : P.prog.funcs[(R.T.st (i + 1)).func]? = some (P.W (R.T.st (i + 1)).func).mf.ops.val := by
    cases hfs : P.prog.funcs[(R.T.st (i + 1)).func]? with
    | none => simp [MachEv.Prog.opAt, hfs] at hopc
    | some ops => rw [hP.ops _ _ hfs]
  have at_ : ∀ j, P.prog.opAt (R.T.st (i + 1)).func j = (P.W (R.T.st (i + 1)).func).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, code]
  obtain rfl : imm = imm' := by
    have h1 := hopc
    rw [at_, hpc, o1] at h1
    cases h1
    rfl
  have hx := exc { (P.W (R.T.st (i + 1)).func).p0 with last_callind := q } rfl fun _ _ _ => rfl
  obtain ⟨op, ho, alt⟩ := call_exc_value_spec hx
  rcases pred_step (R.T.step i hin) (framesOk_run (τ := trajOf R) h0 i (hin.le (Nat.le_succ i))) run
      (by simp [MachEv.AbiTable.calleeAt, hopc]) (by omega) (fun _ h => by cases hopc.symm.trans h) with
    ⟨a, b⟩ | ⟨pc, a, b⟩
  · have h1 : opOf P (R.T.st i) = some op := by
      show P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some op
      rw [a, show (R.T.st i).m.pc = q.val by omega, at_]
      exact ho
    rcases hop with h2 | ⟨r, h2⟩ <;>
      rcases alt with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases h1.symm.trans h2
  · obtain rfl : pc = q.val := by omega
    have hk : k = abi.TERM_THE_NON_VALUE := by
      rcases alt with ⟨f, n, rfl, -⟩ | ⟨_, _, rfl, hk, -⟩ | ⟨_, rfl, hk⟩ | ⟨rs, n, rfl, -⟩
      · refine exc_direct ho (fun hp => ?_) hx
        have h1 := b.1
        have h2 : P.prog.opAt (R.T.st (i + 1)).func q.val = some (.CallFunc f n) := by rw [at_]; exact ho
        simp [MachEv.AbiTable.calleeAt, h2, thunk f hp] at h1
      · exact hk
      · exact hk
      · exfalso
        rcases b.2 with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rw [at_, ho] at h1 <;> cases h1
    obtain ⟨i1, c1, c2⟩ := conv
    have e : k.bv = imm.bv.signExtend 64 := imm_cast_bv c1 c2
    have e2 : (R.T.st (i + 1)).m.regs P.arch.retReg = MachEv.theNonValue :=
      hreg.trans (e.symm.trans (by rw [hk]; exact nonValue_bv))
    rw [e2] at hv
    exact FullRepr.not_theNonValue hv

/-- **`Inv`'s conclusion on one accepted run** where it holds and a listed path goes on. -/
theorem body_here {g : Nat} (F : FnFacts P g) {eC : Nat → BitVec 64} {pin : EntryPin}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c i : Nat} {π : Nat → Nat} {σs : State World}
    {σt : MachEv.State World} (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs σt)
    (hpx : ∃ p ∈ P.paths g, Extends p c π i) : ∃ pi ci ar0 w0 y psT,
      InvBody (P.X g) eC pin c cm ma pw (P.W g) σs σt pi ci ar0 w0 y psT := by
  obtain ⟨p, hp, hc0, hlt, hch⟩ := hpx
  obtain ⟨xp, c', hxp, hsg, t, hpo, harm, hpe⟩ := (F.paths p).mp hp
  have lenp : p.shape.len = t.length := by rw [hpe]; rfl
  have chp : ∀ j, p.choice j = BeamcProofs.CertCheck.CutShape.choiceAt t j := fun j => by rw [hpe]; rfl
  have cst : p.shape.startCut = c' := by rw [hpe]; rfl
  obtain ⟨pi, ci, ar0, w0, hpi, hci, hA⟩ := F.acc xp c' hsg hpo
  subst hpi hci
  have ht : PathTrace (P.X g) pi ci t := ⟨hxp, hsg, harm⟩
  have hit : i < t.length := by omega
  obtain ⟨y, psT, lits, hT, hr, fa, vu⟩ := WalkPos.tgtAt_facts hA ht i hit
  exact ⟨pi, ci, ar0, w0, y, psT, hI pi ci ar0 w0 t (cst.symm.trans hc0) hA ht hit
    (fun j hj => by rw [← chp]; exact hch j hj) y psT lits hT fa vu hr⟩

/-- **The walk's position** where the invariant holds and a listed path goes on. -/
theorem tgtPc_here {g : Nat} (F : FnFacts P g) {eC : Nat → BitVec 64} {pin : EntryPin}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c i : Nat} {π : Nat → Nat} {σs : State World}
    {σt : MachEv.State World} (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs σt)
    (hpx : ∃ p ∈ P.paths g, Extends p c π i) : ∃ ci y, TgtPc (P.X g) (P.W g) pin ci σt y := by
  obtain ⟨_, ci, _, _, y, _, _, _, _, -, -, -, -, -, -, h⟩ := body_here F hI hpx
  exact ⟨ci, y, h⟩

/-- **The pinned `ctx` word is the machine's `ctx` address** where the invariant holds and a listed path goes on. -/
theorem pinCtx_here {g : Nat} (F : FnFacts P g) {eC : Nat → BitVec 64} {pin : EntryPin}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {c i : Nat} {π : Nat → Nat} {σs : State World}
    {σt : MachEv.State World} (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin cm ma pw (P.W g) c π i σs σt)
    (hpx : ∃ p ∈ P.paths g, Extends p c π i) : pin.ctx = σt.proc.ctxAddr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, ⟨h, -⟩, -⟩ := body_here F hI hpx
  exact h

end

end BeamcProofs.RouteB.Checker.RaisingRun
