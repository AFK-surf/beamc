import BeamcProofs.CertCheck.BarNcState
import BeamcProofs.CertCheck.BarTgtWalk

/-!
# The checker's half at a paired call that moves nothing (V1b)

`B_ADD` and `B_SUB` pair with a source instruction and open an epoch, and do not collect: what `BarTgtWalk` proves at a
collecting call from one function that moves every root, `coh_barrier_nc` proves here from what stays (`NcMach`: the
registers the step does not write, the frame's words, the objects of the view). It is the second case of
`EventStep.BarTgt`; the pins after are the ones before and the results', new or paired, at the words the call returned.

* `ncCarry`: what an accepted non-collecting `barrier_gc_step` carries;
* `NcMach`: the machine's half;
* `coh_barrier_nc`: the valuation after the call.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarNcWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (prefix_getElem? Grows grows_refl)
open BeamcProofs.CertCheck.AliveCollect (wVal)
open BeamcProofs.CertCheck.BarNcState
open BeamcProofs.CertCheck.BarResPin (fzOf fzNew_of fzOf_place)
open BeamcProofs.CertCheck.BarPlace (Place)
open BeamcProofs.CertCheck.BarRetReg (OnlyRets)
open BeamcProofs.CertCheck.BarTerms (TermLeaf)
open BeamcProofs.CertCheck.BarTgtWalk (bar_once pendVal_of_src)
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.FactDefs (NodeFacts FactsKept)
open BeamcProofs.CertCheck.FinishBarrier (WritesReg)
open BeamcProofs.CertCheck.HomesSp (HomesInv)
open BeamcProofs.CertCheck.PendPin
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.CertCheck.ResVal (ResVal)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk (CohAtP Facts ValUniq InArena AliveIn AliveVal Grow heapViewLe_trans)
open BeamcProofs.CertCheck.ZonesIn (ZonesIn)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.Sim (LaneRepr)
open BeamcProofs.Sim.MachEv (heapView)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

/-- **What a paired result means after the call** (BAR-RES-REPR), at the prophecy the run's (`pwOf`). -/
private theorem ret_repr {X : CutCtx World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {i : Nat} {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar1 ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa : Facts ar) (fa1 : Facts ar1) (fa2 : Facts ar2)
    (uq2 : ValUniq ar2) (preY : y.1.nodes.val <+: ar.nodes.val)
    {hv' : BeamcProofs.Sim.HeapView} {R' : Reads} {RR : Arena → U64 → Nat → Reads}
    {H : Nat → BeamcProofs.Sim.HeapView} (hRR : RR ar0 w0 (i + 1) = R') (hH : H (i + 1) = hv')
    {stp : opt_verify.seg.SymStep} {rets : List U32} (onlyR : OnlyRets rets stp.writes.val)
    (retW : ∀ q ∈ rets, (∃ v, LaneRepr hv' .Term (R'.reg q.val) v) ∨
      (R'.reg q.val = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step))
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term)
    (hnot11 : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
      ¬ (bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64))
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    {Es : BeamcProofs.SsaSym.Env}
    (pv : PendVal (pwOf X RR H ci pi ar0 w0) ar psT vn Es)
    (pp : PendPinned (pwOf X RR H ci pi ar0 w0).word y.1 psT npin) (ba : Below (ar, st))
    (pf : PendFree psT psT.lits (ar, st)) (pf2 : PendFree ps' ps'.lits (ar2, st2))
    {vals res terms : alloc.vec.Vec U32} (vals0 : vals.val = [] ∨ ∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2 = vals)
    (l1 : BeamcProofs.CertCheck.TgtBarrier.L1Inv ar vals.val ar1 res.val) (once : ∀ b ∈ psT.bars.val, b.step ≠ step)
    {ws : alloc.vec.Vec SegWrite} {cc : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena}
    {stA stN st3 : certcheck_mach.MState} {v : alloc.vec.Vec U32} (R : Reads)
    (run : BeamcProofs.CertCheck.FinishBarrierRun.FinishRun X.segs.val[ci.val] ar1 st step (alloc.vec.Vec.deref res)
      (alloc.vec.Vec.deref terms) ar2 st2 stp ws cc arA stA stN v st3)
    {bar : certcheck_mach.path_check.Bar} (hbar : ps'.bars.val[psT.bars.val.length]? = some bar)
    (hbr : bar.results = res) :
    ∀ e ∈ st2.regs.val, e.2 ∈ res.val → (∃ k, ar1.nodes.val[e.2.val]? = some (.Val k)) →
      ∃ t x, excVn psT ps' npin vn e.2.val = some (t, x) ∧ LaneRepr hv' t (R'.reg e.1.val) x := by
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x h => lt_of_lt_of_le (ba.2.1 r x h) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  have pre1 : ar.nodes.val <+: ar1.nodes.val := l1.1
  intro e he hm ⟨k, hkB⟩
  rcases l1.2.2.2 e.2 hm with hin | hnew
  · have hp : Pend psT e.2.val := by
      rcases vals0 with h0 | ⟨e', he', hes, rfl⟩
      · rw [h0] at hin; cases hin
      · exact ⟨e', he', fun b hb hbs => once b hb (hbs.trans hes), e.2, hin, rfl⟩
    have hrx : RegHolds st2 e.1.val e.2.val := ⟨e, he, rfl, rfl⟩
    obtain ⟨n, hvx, -, hvn⟩ := (pv e.2.val hp).resolve_left fun ⟨j, hj⟩ => by
      rw [prefix_getElem? pre1 hj] at hkB; cases hkB
    have hold : ¬ RegHolds st e.1.val e.2.val := fun h =>
      BeamcProofs.CertCheck.RetWord.not_pend_of_reg pf fa h hvx hp
    have hlu : e.2.val < ar.nodes.val.length := by
      obtain ⟨m, hm1, -⟩ := hvx
      exact (List.getElem?_eq_some_iff.mp hm1).1
    obtain ⟨q, hq, hqe⟩ := BeamcProofs.CertCheck.BarRetReg.result_ret R run onlyR fa2.2.2.1 ba1
      fa1.2.2.2.1 hold (lt_of_lt_of_le hlu pre1.length_le) hrx
    have hqe : q.val = e.1.val := by first | exact hqe | exact hqe.symm
    have hmb : e.2 ∈ bar.results.val := by rw [hbr]; exact hm
    have hty : X.f.val_types.val[n]? = some .Term := by
      obtain ⟨m, hm1, hm2⟩ := hvx
      rw [← hm2]
      exact resTy bar hbar e.2 hmb m hm1
    have bat := BeamcProofs.CertCheck.RetWord.barAt_of (p := .reg e.1.val) hpc hsg ht hi hte fa2 uq2 ba pf pf2 hp
      hvx hrx
    rcases retW q hq with ⟨x, hx⟩ | ⟨hnv, -⟩
    · rw [hqe] at hx
      have rep : LaneRepr (H (i + 1)) .Term ((RR ar0 w0 (i + 1)).reg e.1.val) x := by
        rw [hH, hRR]
        exact hx
      rw [BeamcProofs.CertCheck.RetWord.pwOf_val bat hrx hty rep] at hvn
      have hl := (BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr rep).1
      exact ⟨_, x, excVn_some hvn, by rw [hl]; exact hx⟩
    · have hno : (pwOf X RR H ci pi ar0 w0).val n = none := by
        unfold Rets.val
        rw [BeamcProofs.CertCheck.RetWord.pwOf_eq bat hrx]
        show BeamcProofs.CertCheck.RetWord.retVal X.f (H (i + 1)) ((RR ar0 w0 (i + 1)).reg e.1.val) n = none
        unfold BeamcProofs.CertCheck.RetWord.retVal
        rw [dif_neg]
        rintro ⟨v, t, ht1, hr1⟩
        obtain rfl : t = .Term := Option.some.inj (ht1.symm.trans hty)
        rw [hRR, ← hqe, hnv] at hr1
        exact BeamcProofs.Sim.FullRepr.not_theNonValue hr1
      rw [hno] at hvn
      obtain ⟨n', w, hv', hw, hnp⟩ := (pp e.2.val hp).resolve_left fun ⟨j, hj⟩ => by
        rw [prefix_getElem? (preY.trans pre1) hj] at hkB; cases hkB
      have hw' := BeamcProofs.CertCheck.RetWord.pwRet_of (R := RR) (H := H) hpc hsg ht hi hte fa2 uq2 ba pf pf2
        e.1.val e.2.val n' w hrx hp (hv'.mono preY) hw
      have ew : w = BeamcProofs.Sim.MachEv.theNonValue := by rw [← hw', hRR, ← hqe, hnv]
      rw [ew] at hnp
      refine ⟨.I64, .i64 (Int64.ofInt BeamcProofs.Sim.MachEv.theNonValue.toInt), ?_, ?_⟩
      · unfold excVn
        rw [if_pos ⟨hp, ⟨bar, hbar, e.2, hmb, rfl⟩, hvn, .inl ⟨hnp, hnot11⟩⟩, hnp]
        rfl
      · rw [← hqe, hnv]
        rfl
  · obtain ⟨k', hk'⟩ := l1.2.2.1 fa1.2.2.1 e.2.val _ (hnew fa1.2.2.1).1 hkB
    cases hk'

/-- **What a non-collecting barrier carries**: `noncollect_frame_carry`'s writes; the arena and the state stay. -/
theorem ncCarry {ar ar1 : Arena} {st st1 : MState} {op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : Slice SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st (.Barrier op imm args roots) ws = ok (some c, ar1, st1))
    (nc : certcheck_mach.barrier_collects op = ok false) :
    certcheck_mach.noncollect_frame_carry ar st op (alloc.vec.Vec.deref args) = ok c ∧ ar1 = ar ∧ st1 = st := by
  unfold certcheck_mach.barrier_gc_step at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [nc] at hb
  cases Result.ok_injective hb
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨c1, hc1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨hc1, rfl, rfl⟩
  · have e := Result.ok_injective h
    simp at e

/-- **What the machine did across a call that moves nothing**, at the checker's states: the stack and context zones
stay and the heap zone grows, to every word the view after reads; objects stay; so do the registers the step does not
write, and the frame's words from the stack pointer, the call's third argument, up. `P` is the walk's environment before. -/
structure NcMach (X : CutCtx World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (R R' : Reads) (P : WEnv → Prop)
    (stp : opt_verify.seg.SymStep) (args : Slice U32) (ar : Arena) (st : MState) (Zn Zn' : Zones) : Prop where
  zones : ZonesIn X.mabi σt' Zn'
  stack : Zn'.stack = Zn.stack
  ctx : Zn'.ctx = Zn.ctx
  old : ∀ a w, Zn.heap a w → Zn'.heap a w
  cursor : ∀ a w, Zn.cursor a w → Zn'.cursor a w
  heap : ∀ a x, (heapView X.arch X.prog σt').stable a = some x → Zn'.heap a 8
  view : (heapView X.arch X.prog σt).Le (heapView X.arch X.prog σt')
  regs : ∀ r : U32, (∀ w ∈ stp.writes.val, w.loc ≠ .Reg r) → (∃ x, RegHolds st r.val x) → R'.reg r.val = R.reg r.val
  frame : ∃ spW, FrameWords P Zn R R' spW ∧ ∀ (A : Arena) E ρ φ, ar.nodes.val <+: A.nodes.val → Facts A →
    Coh Zn R A st E ρ φ → P E → ∀ i1 sb sk, args.val[2]? = some i1 → certcheck_mach.base_off A i1 = ok (sb, sk) →
      A.nodes.val[sb.val]? = some .SpEntry → spW = E.spEntry + sk.bv

private theorem record_ctx_slots_ne_prim {st st' : MState} {op : U32} {imm : Slice U64} {terms : Slice U32}
    (hne : op ≠ certcheck_mach.path_check.B_PRIM)
    (h : certcheck_mach.path_check.record_ctx_slots st op imm terms = ok st') : st' = st := by
  unfold certcheck_mach.path_check.record_ctx_slots at h
  have hf : certcheck_mach.path_check.is_bs_start_match_barrier op imm = ok false := by
    unfold certcheck_mach.path_check.is_bs_start_match_barrier
    simp [hne]
  rw [hf, Aeneas.Std.bind_ok] at h
  exact (Result.ok_injective h).symm

private theorem bar_finish_eq_of_ne_prim {ar ar2 : Arena} {seg : opt_verify.seg.Segment} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm args}
    (hne : op ≠ certcheck_mach.path_check.B_PRIM)
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    {vals ar1 res terms st1}
    (bp : BeamcProofs.CertCheck.EventBarrier.BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2)
    (hf : certcheck_mach.finish_barrier ar1 seg st step (alloc.vec.Vec.deref res)
      (alloc.vec.Vec.deref terms) cur = ok (true, ar2, st1, cur2)) : st2 = st1 := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  obtain ⟨i, hi', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ss, hss', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨nres, hn', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨t0, h0', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨⟨ar1', res'⟩, h1', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨prev, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨terms', ht', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (Std.bind _ _) = _ at h
  obtain ⟨⟨b, ar3, st1', cur1⟩, hf', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hb, h⟩ | ⟨-, h⟩
  · subst hb
    obtain ⟨st1'', hrec, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hs1 : st1'' = st1' := record_ctx_slots_ne_prim hne hrec
    obtain ⟨-, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨-, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨-, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨v16, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨v17, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      obtain ⟨_, -, h4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h3
      obtain ⟨_, -, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
      have e := Result.ok_injective h5
      simp only [Prod.mk.injEq] at e
      have hs2 : st2 = st1' := e.2.2.1.symm.trans hs1
      have hfeq : st1' = st1 := by
        obtain ⟨i0, ss0, nres0, t00, hi0, hss0, hn0, h00, hv0, h10, ht0⟩ := bp.2.2.2.2
        have ei := Result.ok_injective (hi0.symm.trans hi')
        subst ei
        have ess := Result.ok_injective (hss0.symm.trans hss')
        subst ess
        have enr := Result.ok_injective (hn0.symm.trans hn')
        subst enr
        have et0 := Result.ok_injective (h00.symm.trans h0')
        subst et0
        subst hv0
        have e1 := Result.ok_injective (h10.symm.trans h1')
        simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        have etm := Result.ok_injective (ht0.symm.trans ht')
        subst etm
        have ef := Result.ok_injective (hf.symm.trans hf')
        simp only [Prod.mk.injEq] at ef
        exact ef.2.2.1.symm
      exact hs2.trans hfeq
    · obtain ⟨_, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
      obtain ⟨_, -, h4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h3
      obtain ⟨_, -, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
      have e := Result.ok_injective h5
      simp only [Prod.mk.injEq] at e
      have hs2 : st2 = st1' := e.2.2.1.symm.trans hs1
      have hfeq : st1' = st1 := by
        obtain ⟨i0, ss0, nres0, t00, hi0, hss0, hn0, h00, hv0, h10, ht0⟩ := bp.2.2.2.2
        have ei := Result.ok_injective (hi0.symm.trans hi')
        subst ei
        have ess := Result.ok_injective (hss0.symm.trans hss')
        subst ess
        have enr := Result.ok_injective (hn0.symm.trans hn')
        subst enr
        have et0 := Result.ok_injective (h00.symm.trans h0')
        subst et0
        subst hv0
        have e1 := Result.ok_injective (h10.symm.trans h1')
        simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        have etm := Result.ok_injective (ht0.symm.trans ht')
        subst etm
        have ef := Result.ok_injective (hf.symm.trans hf')
        simp only [Prod.mk.injEq] at ef
        exact ef.2.2.1.symm
      exact hs2.trans hfeq
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)

set_option maxHeartbeats 3000000 in
/-- **The valuation after a paired call that moves nothing**, of an accepted path, from the machine's half: `R`, `R'` the
reads before and after, the prophecy the run's (`pwOf`), which has the state after at the next walk index (`hRR`, `hH`).
`fz`: the pins before, and each new node a register holds after at that register's word. -/
theorem coh_barrier_nc (gcG : GcGrows) {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {ma : BeamcProofs.SsaSym.W.Openings} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat} (hlt : i + 1 < tr.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : Arena} {st st2 : MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (uq2 : ValUniq ar2)
    (sia2 : InArena (ar2, st2)) {stp : opt_verify.seg.SymStep} {op' : U32} {imm' : alloc.vec.Vec U64}
    {args' : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (hstp : X.segs.val[ci.val].steps.val[step.val]? = some stp) (hk : stp.kind = .Barrier op' imm' args' ro)
    (hcol' : certcheck_mach.barrier_collects op' = ok false) (hsp : certcheck_mach.sp_args op' = ok 1#usize)
    {arC : Arena} (chk : opt_verify.seg.check_segment arC X.segs.val[ci.val] = ok true)
    (off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt')
    (sees : (heapView X.arch X.prog σt').Sees X.prog.literals)
    (memOpen : ma.Opens st2.epoch.val σt'.m.mem (heapView X.arch X.prog σt')) (gcs : st2.epoch ∈ ps'.gc_epochs.val)
    {R R' : Reads} (memR : R'.mem = σt'.m.mem)
    {RR : Arena → U64 → Nat → Reads} {H : Nat → BeamcProofs.Sim.HeapView} (hRR : RR ar0 w0 (i + 1) = R')
    (hH : H (i + 1) = heapView X.arch X.prog σt') {rets : List U32} (onlyR : OnlyRets rets stp.writes.val)
    (retW : ∀ q ∈ rets, (∃ v, LaneRepr (heapView X.arch X.prog σt') .Term (R'.reg q.val) v) ∨
      (R'.reg q.val = BeamcProofs.Sim.MachEv.theNonValue ∧ ResNamed ar psT ps' step))
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
      ar.nodes.val[r.val]? = some (.Val u) → X.f.val_types.val[u.val]? = some .Term)
    (noF0 : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j))
    (ba0 : Below (y.1, y.2.1)) (pf0 : PendFree psT psT.lits (y.1, y.2.1)) (al0 : AliveIn y.1 psT y.2.1.epoch)
    {Zn Zn' : Zones} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (vo : ValOf X c σs (heapView X.arch X.prog σt) pi ci ar0 w0 (pwOf X RR H ci pi ar0 w0) y psT vn npin)
    (coh : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn R (heapView X.arch X.prog σt) cm ma vn npin psT.lits (ar, st))
    (M : NcMach X σt σt' R R' (CutEnvV X eC pin ma Zn npin y psT) stp (alloc.vec.Vec.deref args') ar st Zn Zn') :
    ∃ fz mv, CohAtP (CutEnvV X eC pin ma Zn' (barPin ps' npin fz st2 R' mv)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn' R'
        (heapView X.arch X.prog σt') cm ma (excVn psT ps' npin vn) fz ps'.lits (ar2, st2) ∧
      (∀ x w, npin x = some w → fz x = some w) ∧
      (∀ x w, mv x = some w → npin x = none → fz x = some w) := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have g2 : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) g2 fa2
  have gy : Grow (y.1, y.2.1) (ar, st) := iter_grow hi (good_of_event hte)
  have fy : Facts y.1 := BeamcProofs.CertCheck.Walk.facts_back' (a := (y.1, y.2.1)) (b := (ar, st)) gy fa
  have preY : y.1.nodes.val <+: ar.nodes.val := gy.1
  have pre2 : ar.nodes.val <+: ar2.nodes.val := g2.1
  have nn2 := (BeamcProofs.CertCheck.NoNewValue.event_noNew R hA ct hlt ht hpc hsg hi hte).2
  -- the state the walk stops in
  have ss := BeamcProofs.CertCheck.CallMove.stop_sstep R hi
  have hterms : st.terms = y.2.1.terms := ss.1.2.2.2.2.2.2.2.1
  have hep : y.2.1.epoch = st.epoch := ss.1.2.2.2.2.1.symm
  have ba : Below (ar, st) := coh.1
  have pf := BeamcProofs.CertCheck.CallMove.pendFree_stop R hi ba0 pf0
  obtain ⟨arH, homY⟩ := BeamcProofs.CertCheck.StartGrows.homesInv_tgtAt' R gcG ht (.inl hr)
  have hom : HomesInv arH (ar, st) := BeamcProofs.CertCheck.HomesSp.homesInv_step ss.1 homY
  obtain ⟨rv0, dj⟩ := BeamcProofs.CertCheck.PendBarrier.res_at gcG R ht hr fy.2.2.1
  have rv : ResVal psT ar := fun e he v hv =>
    (rv0 e he v hv).imp (fun ⟨k, hk⟩ => ⟨k, prefix_getElem? preY hk⟩) (fun ⟨j, hj⟩ => ⟨j, prefix_getElem? preY hj⟩)
  have pf2 := BeamcProofs.CertCheck.PendBarrier.pendFree_barrier R hte ba hom rv dj sia2 pf
    (by rw [(BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).2.1, ss.1.2.2.2.2.1]
        exact (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1)
  obtain ⟨hrb, hbs⟩ := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  have hsub := BeamcProofs.CertCheck.WalkRecord.barrier_lits_sub R hte
  have nf : NodeFacts ar st vn :=
    vo.2.2.2.2.keep (.of_eq (BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).1) preY
  obtain ⟨EsP, pv0⟩ := pendVal_of_src R gcG hA ht hr vo.1 rv0
  have pv : PendVal (pwOf X RR H ci pi ar0 w0) ar psT vn EsP := pv0.of_push preY rfl (fun _ h => h)
  -- the event's parts
  obtain ⟨vals, ar1, res, terms, bp, hbars⟩ := barrier_bar hte
  have valsVal : ∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k) := fun t ht => by
    rcases BeamcProofs.CertCheck.ResVal.valsVal_of bp.1 rv t ht with hV | ⟨j, hj⟩
    · exact hV
    · rcases bp.1 with h0 | ⟨e, he, hes, rfl⟩
      · rw [h0] at ht; cases ht
      · exact absurd hj (noF0 e he hes t ht j)
  have noFresh : ResNamed ar psT ps' step → ∀ t ∈ (alloc.vec.Vec.deref terms).val,
      ¬ ∃ k, ar1.nodes.val[t.val]? = some (.Fresh k) := fun h =>
    terms_named bp valsVal (h.imp_left fun hb => hb { step, op, imm, args, results := res, epoch := st.epoch }
      (by rw [hbars, List.getElem?_append_right le_rfl]; simp))
  have l1 := bp.2.1
  obtain ⟨g1, fa1, -, -, -, resNodes⟩ := EventBarrier.barParts_grow gcG.2 bp fa2 (fun t ht => .inl (valsVal t ht))
    (fzOf ar ar1 ar2 st2 pin.ctx R') (fzNew_of _ _ _ _ _ _)
  have pre1 : ar.nodes.val <+: ar1.nodes.val := g1.1
  have no1 : ar1.overflow = false := fa1.2.2.1
  have no2 : ar2.overflow = false := fa2.2.2.1
  have dm : ∀ {t : U32}, t ∈ (alloc.vec.Vec.deref res).val → t ∈ res.val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val] at h
  have md : ∀ {t : U32}, t ∈ res.val → t ∈ (alloc.vec.Vec.deref res).val := fun h => by
    rwa [BeamcProofs.Ssa.deref_val]
  obtain ⟨_, _, nres, _, -, -, -, -, -, hl, -⟩ := bp.2.2.2.2
  obtain ⟨once, -⟩ := bar_once R gcG ct hpc hsg ht hi chk fy.2.2.1 bp.1
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x h => lt_of_lt_of_le (ba.2.1 r x h) pre1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf pre1.length_le⟩
  have hP : BeamcProofs.CertCheck.Walk.FrameStable (CutEnvV X eC pin ma Zn npin y psT) :=
    BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _
  obtain ⟨st1_fb, hfin_fb, cs_fb, hcs_fb⟩ := bp.2.2.2.1
  have hop_ne : op ≠ certcheck_mach.path_check.B_PRIM := by
    have hop_eq : op' = op := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi hstp hk
    rw [← hop_eq]
    intro heq
    rw [heq] at hsp
    unfold certcheck_mach.sp_args at hsp
    simp [certcheck_mach.path_check.B_PRIM, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB,
      mach_verify.segprod.B_BS_START, mach_verify.segprod.B_BS_MATCH] at hsp
  have hst_eq : st2 = st1_fb := bar_finish_eq_of_ne_prim hop_ne hte bp hfin_fb
  rw [← hst_eq] at hfin_fb
  have resHeld := BeamcProofs.CertCheck.BarrierSorted.results_held' R hfin_fb ba.1
    (BeamcProofs.CertCheck.BarrierSorted.nonNone_of_nodes fa1.2.2.2.1 resNodes)
    fun stp1 h1 => by rw [← Option.some.inj (hstp.symm.trans h1)]; exact onlyR.noMem
  -- `finish_barrier`'s run: nothing collected
  obtain ⟨stp1, ws, cc, arA, stA, stN, v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hfin_fb
      fun _ _ _ _ _ _ h => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R h ba1.1
  obtain rfl : stp1 = stp := Option.some.inj (run.1.symm.trans hstp)
  obtain ⟨-, hg, hst2, hvt, wi, ⟨v1, hv1, est'⟩, wlen, wall, hl2, -, -⟩ := id run
  have memSub := (BeamcProofs.CertCheck.BarResPin.barrierGc_nc hg fun o1 _ _ _ h => by
    rw [hk] at h
    cases h
    exact hcol').1
  rw [hk] at hg
  obtain ⟨hcar, eA, eS⟩ := ncCarry hg hcol'
  subst arA
  subst stA
  obtain ⟨Tnk, hTnk, -, hne2⟩ := hst2
  obtain ⟨ie, ve, -, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne2
  obtain ⟨fg2, est3, -, -, hregs⟩ := wi
  have to3 : ∀ {r x}, RegHolds st2 r x → RegHolds st3 r x := fun ⟨e, he, h1, h2⟩ =>
    ⟨e, by rw [est'] at he; exact he, h1, h2⟩
  have sf : ∀ {α : Type} (f : MState → α), (∀ s w, f { s with epoch_regs := w } = f s) → f st2 = f st3 :=
    fun f h => (congrArg f est').trans (h _ _)
  have emem : st2.mem = cc := run.mem_eq onlyR.noMem
  have eterms : st2.terms = v := (sf (·.terms) fun _ _ => rfl).trans (by rw [est3])
  have etags : st2.tags = st.tags := (sf (·.tags) fun _ _ => rfl).trans (by rw [est3])
  have esizes : st2.sizes = st.sizes := (sf (·.sizes) fun _ _ => rfl).trans (by rw [est3])
  have eflags : st2.flags = ssa_sym.sym.NONE := (sf (·.flags) fun _ _ => rfl).trans (by rw [est3])
  have elo : st2.stack_lo = st.stack_lo := (sf (·.stack_lo) fun _ _ => rfl).trans (by rw [est3])
  have ehi : st2.stack_hi = st.stack_hi := (sf (·.stack_hi) fun _ _ => rfl).trans (by rw [est3])
  have eroom : st2.room = 0#i64 := (sf (·.room) fun _ _ => rfl).trans (by rw [est3])
  have ectx : st2.ctx_slots = st.ctx_slots := (sf (·.ctx_slots) fun _ _ => rfl).trans (by rw [est3])
  have emf : st2.mem_facts.val = st2.mem.val.length := by
    have e1 : st3.mem = cc := (sf (·.mem) fun _ _ => rfl).symm.trans emem
    have e2 : st3.mem_facts = alloc.vec.Vec.len st3.mem := congrArg certcheck_mach.MState.mem_facts est3
    rw [emem, sf (·.mem_facts) fun _ _ => rfl]
    rw [e2, e1]
    simp
  have eregs : st2.epoch_regs.val = st2.regs.val := by
    rw [est']
    exact hv1
  -- the new nodes
  have new : ∀ x, ar.nodes.val.length ≤ x → x < ar2.nodes.val.length →
      ∃ k, ar2.nodes.val[x]? = some (.Fresh k) := by
    intro x h1 h2
    by_cases hx : x < ar1.nodes.val.length
    · obtain ⟨k, hk'⟩ := l1.2.2.1 no1 x _ h1 (List.getElem?_eq_getElem hx)
      exact ⟨k, prefix_getElem? fg2.1 (by rw [List.getElem?_eq_getElem hx, hk'])⟩
    · obtain ⟨k, hk'⟩ := fg2.2.2 no2 x (by omega) _ (List.getElem?_eq_getElem h2)
      exact ⟨k, by rw [List.getElem?_eq_getElem h2, hk']⟩
  have freshLo : ∀ t ∈ res.val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) → ar.nodes.val.length ≤ t.val := by
    rintro t htm ⟨k, hf⟩
    rcases l1.2.2.2 t htm with h | h
    · obtain ⟨u, hu⟩ := valsVal t h
      have e := (prefix_getElem? pre1 hu).symm.trans hf
      simp at e
    · exact (h no1).1
  have valsLt : ∀ t ∈ vals.val, t.val < ar.nodes.val.length := fun t h => by
    obtain ⟨k', hk'⟩ := valsVal t h
    exact (List.getElem?_eq_some_iff.mp hk').1
  have memLt : ∀ e ∈ cc.val, e.2.2.val < ar.nodes.val.length := fun e he => (coh.2.1 e (memSub e he)).2
  have one : ∀ r r' x, ar.nodes.val.length ≤ x → RegHolds st2 r x → RegHolds st2 r' x → r = r' := by
    intro r r' x hx h h'
    by_cases hx1 : x < ar1.nodes.val.length
    · have nd := BeamcProofs.CertCheck.BarResPin.res_new_nodup hl no1 valsLt
      obtain ⟨e, he, h1, rfl⟩ := id h
      exact Place.reg.inj (BeamcProofs.CertCheck.BarResPin.placeOne_c R run no2 fa1.2.2.2.1 ba1
        (n0 := ar.nodes.val.length) (fun r x h => ba.2.1 r x h) (by simpa [BeamcProofs.Ssa.deref_val] using nd)
        (fun e' he' h1' => by have := memLt e' he'; omega) hx hx1 (A := wArena ar2) (p := .reg r) (p' := .reg r') h h')
    · refine BeamcProofs.CertCheck.FinishBarrierRun.freshOne_of_loop2 (n := ar1.nodes.val.length) ?_ (le_refl _)
        ?_ (fun r1 _ y hr1 _ hy => ?_) (fun j hj hne => ?_) hl2 no2 r r' x (to3 h) (to3 h')
        (by omega)
      · exact ba1.1
      · exact fun r y hr => ba1.2.1 r y hr
      · have := ba1.2.1 r1 y hr1
        simp only at this
        omega
      · rcases resNodes _ ((wall j hj (by omega)).2.2 hne) with ⟨k, h1⟩ | ⟨k, h1⟩ <;>
          exact (List.getElem?_eq_some_iff.mp h1).1
  -- the pins: the old ones, and the new nodes' words
  obtain ⟨ba0', bm0', rb0', lb0', E0, ρ0, φ0, hc0, opq0, cv0, lt0, ll0, vw0, ci0, ecm0, ema0, evn0, pn0, hE0⟩ := id coh
  let mv : Nat → Option (BitVec 64) :=
    open Classical in
    fun x => if (∃ t ∈ Tnk.val, t.val = x) ∧ ¬ (∃ t ∈ st.terms.val, t.val = x) ∧
        ρ0 x ≠ BeamcProofs.Sim.MachEv.theNonValue then some (ρ0 x) else none
  have mv_lt : ∀ x, (∃ t ∈ Tnk.val, t.val = x) → ¬ (∃ t ∈ st.terms.val, t.val = x) → x < ar.nodes.val.length := by
    rintro x ⟨t, ht, rfl⟩ hnt
    rcases hTnk t ht with hm | ⟨e, he, rfl⟩ | ⟨c, hc, rfl⟩
    · exact absurd ⟨t, hm, rfl⟩ hnt
    · exact ba.2.1 e.1.val e.2.val ⟨e, he, rfl, rfl⟩
    · exact (coh.2.1 c hc).2
  let fz0 : Nat → Option (BitVec 64) := fun x => (npin x).or (mv x)
  have mv_ge : ∀ x, ar.nodes.val.length ≤ x → mv x = none := fun x hx => by
    dsimp only [mv]
    rw [ite_eq_right]; intro h; have := mv_lt x h.1 h.2.1; omega
  obtain ⟨fz, fzE⟩ : ∃ f : Nat → Option (BitVec 64), f = fun x => (fz0 x).or (fzOf ar ar2 ar2 st2 pin.ctx R' x) :=
    ⟨_, rfl⟩
  have fzA : ∀ x, fz x = (fz0 x).or (fzOf ar ar2 ar2 st2 pin.ctx R' x) := fun x => by rw [fzE]
  have fzOld : ∀ x w, npin x = some w → fz x = some w := fun x w h => by rw [fzA]; dsimp only [fz0]; rw [h]; rfl
  have fzMv : ∀ x w, mv x = some w → npin x = none → fz x = some w := fun x w hm hn => by
    rw [fzA]; dsimp only [fz0]; rw [hn, Option.none_or, hm]; rfl
  have fzNew : ∀ r x, ar.nodes.val.length ≤ x → RegHolds st2 r x → fz x = some (R'.reg r) := by
    intro r x hx h
    have hn : npin x = none := by
      cases hp : npin x with
      | none => rfl
      | some w =>
        have h1 : x < ar.nodes.val.length := (pn0 _ _ hp).1
        omega
    rw [fzA]; dsimp only [fz0]; rw [hn, mv_ge x hx, Option.none_or, Option.none_or]
    refine fzOf_place (p := .reg r) ⟨hx, sia2.1.2.1 r x h⟩ h fun p' h' => ?_
    cases p' with
    | reg r' => exact congrArg Place.reg (one r' r x hx h' h)
    | ctx off' =>
      obtain ⟨e, he, -, h1⟩ := h'
      have := memLt e (by rwa [emem] at he)
      omega
  have fzRes : ∀ e ∈ st2.regs.val, e.2 ∈ res.val → (∃ k, ar1.nodes.val[e.2.val]? = some (.Val k)) →
      fz e.2.val = some (R'.reg e.1.val) := by
    rintro e he hm ⟨k, hkA⟩
    have hge : ar.nodes.val.length ≤ e.2.val ∨ e.2.val < ar.nodes.val.length := le_or_gt _ _
    have hp := BeamcProofs.CertCheck.BarResPin.resPend bp.1 l1 once no1 (grows_refl ar1) hm (wVal hkA)
    have hnoFr : ∀ j, y.1.nodes.val[e.2.val]? ≠ some (.Fresh j) := fun j hj => by
      have hj1 := prefix_getElem? (preY.trans pre1) hj
      rw [hkA] at hj1; cases hj1
    have hres_pin := BeamcProofs.CertCheck.EventBarrier.resPin_pend (fz := fzOf ar ar2 ar2 st2 pin.ctx R')
      vo.2.1 hp hnoFr (y := e.2.val) (W := R'.reg e.1.val)
      fun n w hvx hw => by
        rw [← hRR]
        exact BeamcProofs.CertCheck.RetWord.pwRet_of hpc hsg ht hi hte fa2 uq2 ba pf pf2 _ _ n w ⟨e, he, rfl, rfl⟩ hp
          (hvx.mono preY) hw
    rw [fzA]; dsimp only [fz0]
    cases hn0 : npin e.2.val with
    | some w =>
      rw [Option.some_or, Option.some_or]
      rw [hn0, Option.some_or] at hres_pin
      exact hres_pin
    | none =>
      rw [hn0, Option.none_or] at hres_pin
      rw [Option.none_or]
      rcases hge with hge | hlt
      · rw [mv_ge _ hge, Option.none_or]; exact hres_pin
      · exfalso
        have h1 : ∃ w, fzOf ar ar2 ar2 st2 pin.ctx R' e.2.val = some w := ⟨_, hres_pin⟩
        exact absurd (fzNew_of _ _ _ _ _ _ _ _ h1.choose_spec).1 (not_le.mpr hlt)
  have hbar : ps'.bars.val[psT.bars.val.length]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [hbars, List.getElem?_append_right le_rfl]; simp
  have hnc_op : op = op' := (BeamcProofs.CertCheck.CutEndLabel.barrierEv_op hi hstp hk).symm
  have hnot11 : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
      ¬ (bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) := by
    intro bar hb ⟨hop, _⟩
    rw [hbar] at hb; cases hb
    dsimp only at hop
    have hnc := hcol'
    rw [← hnc_op, hop] at hnc
    unfold certcheck_mach.barrier_collects certcheck_mach.barrier_rt_row at hnc
    have h1 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_BIFCMP := by
      unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BIFCMP; decide
    have h2 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_ADD := by
      unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_ADD; decide
    have h3 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_SUB := by
      unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_SUB; decide
    have h4 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_MUL := by
      unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_MUL; decide
    have h5 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_BS_START := by
      unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BS_START; decide
    have h6 : certcheck_mach.path_check.B_PRIM ≠ mach_verify.segprod.B_BS_MATCH := by
      unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_BS_MATCH; decide
    simp [h1, h2, h3, h4, h5, h6] at hnc
  have retP := ret_repr ht hpc hsg hi hte fa fa1 fa2 uq2 preY hRR hH onlyR retW resTy hnot11 pv vo.2.1 ba pf pf2 bp.1 l1
    once R run hbar rfl
  have hexc_eq : excVn psT ps' fz0 vn = excVn psT ps' npin vn := by
    funext x
    unfold excVn
    by_cases hp : Pend psT x
    · rcases vo.2.1 x hp with ⟨j, hj⟩ | ⟨_, w, -, -, hn⟩
      · cases hn0 : npin x with
        | some w0 =>
          have hf : fz0 x = some w0 := by dsimp only [fz0]; rw [hn0]; rfl
          rw [hf]
        | none =>
          have hf : fz0 x = mv x := by dsimp only [fz0]; rw [hn0, Option.none_or]
          by_cases hmv0 : mv x = none
          · rw [hf, hmv0]
          · cases hmv' : mv x with
            | none => exact absurd hmv' hmv0
            | some w0 =>
              rw [hf, hmv']
              unfold mv at hmv'
              split at hmv'
              · rename_i hm
                have hno_nv : w0 ≠ BeamcProofs.Sim.MachEv.theNonValue := by
                  have hw0 : ρ0 x = w0 := Option.some.inj hmv'
                  rw [← hw0]; exact hm.2.2
                have hne_nv : ¬ (some w0 = some BeamcProofs.Sim.MachEv.theNonValue ∧
                    ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
                      ¬ (bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64)) :=
                  fun ⟨heq, _⟩ => hno_nv (Option.some.inj heq)
                rw [ite_eq_right (fun h => h.2.2.2.elim hne_nv (fun ⟨b, hb, ho, hi, _⟩ => hnot11 b hb ⟨ho, hi⟩)),
                    ite_eq_right (fun h => h.2.2.2.elim (fun ⟨heq, _⟩ => by cases heq) (fun ⟨b, hb, ho, hi, _⟩ => hnot11 b hb ⟨ho, hi⟩))]
              · cases hmv'
      · have hf : fz0 x = some w := by dsimp only [fz0]; rw [hn]; rfl
        have e : fz0 x = npin x := hf.trans hn.symm
        rw [e]
    · simp only [hp, false_and, ↓reduceIte]
  have c_mv0 : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn R (heapView X.arch X.prog σt) cm ma
      vn fz0 psT.lits (ar, st) := by
    refine ⟨ba0', bm0', rb0', lb0', E0, ρ0, φ0, hc0, opq0, cv0, lt0, ll0, vw0, ci0, ecm0, ema0, evn0, ?_, hE0⟩
    intro x w hx
    dsimp only [fz0] at hx
    cases hn0 : npin x with
    | some w0 => rw [hn0, Option.some_or] at hx; cases hx; exact pn0 x w hn0
    | none =>
      rw [hn0, Option.none_or] at hx
      dsimp only [mv] at hx
      split at hx
      · rename_i hm
        cases hx
        exact ⟨mv_lt x hm.1 hm.2.1, rfl⟩
      · cases hx
  have c_mv : CohAtP (CutEnvV X eC pin ma Zn npin y psT) Zn R (heapView X.arch X.prog σt) cm ma
      (excVn psT ps' npin vn) fz0 ps'.lits (ar, st) := by
    rw [← hexc_eq]
    exact CohAtP.lits_sub (cohAtP_excVn (ps' := ps') c_mv0 pf) hsub
  have c2 := BeamcProofs.CertCheck.FinishBarrierWalk.cohAtP_grow_pin hP R
    c_mv (ar' := ar2) ⟨g2.1, g2.2⟩ fa2 nn2
    (fzOf ar ar2 ar2 st2 pin.ctx R') fun x w h => ⟨(fzNew_of _ _ _ _ _ _ x w h).1,
      new x (fzNew_of _ _ _ _ _ _ x w h).1 (fzNew_of _ _ _ _ _ _ x w h).2⟩
  rw [← fzE] at c2
  -- the paired results the state names
  let L : Nat → Prop := fun x => ∃ e ∈ st2.regs.val, e.2.val = x ∧ e.2 ∈ res.val ∧
    ∃ k, ar1.nodes.val[x]? = some (.Val k)
  have resL : ∀ t ∈ res.val, (∃ k, ar1.nodes.val[t.val]? = some (.Val k)) → L t.val := by
    intro t htm h
    obtain ⟨e, he, rfl⟩ := resHeld t (md htm)
    exact ⟨e, he, rfl, htm, h⟩
  have regsK : ∀ r x, RegHolds st2 r x → (RegHolds st r x ∧ R'.reg r = R.reg r) ∨
      (fz x = some (R'.reg r) ∧ ((∃ k, ar2.nodes.val[x]? = some (.Fresh k)) ∨ L x)) := by
    intro r x hrx
    rcases hregs r x (to3 hrx) with ⟨h0, hnw⟩ | ⟨j, -, hj, hw, ⟨hne, hx⟩ | ⟨-, hx⟩⟩
    · obtain ⟨e, he, hr1, hx1⟩ := h0
      refine .inl ⟨⟨e, he, hr1, hx1⟩, ?_⟩
      rw [← hr1]
      refine M.regs e.1 (fun w hwm hl => ?_) ⟨x, e, he, rfl, hx1⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwm
      have hj' : j < ws.val.length := by omega
      exact hnw j hj' ⟨hj', e.1, ((wall j hj' hj).1).trans hl, hr1⟩
    · have hin := (wall j hj (by omega)).2.2 hne
      obtain ⟨e, he, hr1, hx1⟩ := id hrx
      have ee : e.2 = ws.val[j].val := UScalar.eq_of_val_eq (hx1.trans hx)
      rw [← ee] at hin
      rw [← hx1]
      rcases resNodes _ hin with h | h
      · refine .inr ⟨fzNew r _ (freshLo _ (dm hin) h) (by rw [hx1]; exact hrx), .inl ?_⟩
        exact h.imp fun k h => prefix_getElem? fg2.1 h
      · exact .inr ⟨by rw [← hr1]; exact fzRes e he (dm hin) h, .inr ⟨e, he, rfl, dm hin, h⟩⟩
    · have hx' : ar1.nodes.val.length ≤ x := hx.resolve_right fun h => by rw [no2] at h; cases h
      have hx0 := pre1.length_le.trans hx'
      exact .inr ⟨fzNew r x hx0 hrx, .inl (new x hx0 (sia2.1.2.1 r x hrx))⟩
  -- the terms
  have hold := bp.2.2.1
  have bterm := BeamcProofs.CertCheck.BarTerms.barTerms_at bp
    (fun t htm => (BeamcProofs.CertCheck.BarTerms.termRes_at R gcG ht (.inl hr) t htm).mono preY) resNodes
  have hnk_all : ∀ t ∈ Tnk.val, t ∉ st.terms.val →
      ∃ known, certcheck_mach.known_terms ar1 st = ok known ∧ ∃ tg sz, (t, tg, sz) ∈ known.val := by
    intro t ht_nk ht_old
    obtain ⟨st1', hfin, cs', hcs'⟩ := bp.2.2.2.1
    unfold certcheck_mach.finish_barrier at hfin
    obtain ⟨i2, hi2, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
    obtain ⟨stp2, hstp2, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
    obtain ⟨hil2, estp2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hstp2
    have hi2v : i2.val = step.val := by
      have := congrArg UScalar.val (Result.ok_injective hi2)
      exact this.symm.trans (by simp [UScalar.cast_val_mod_pow_of_inBounds_eq])
    have hget : X.segs.val[ci.val].steps.val[step.val]? = some stp2 := by
      rw [← hi2v, List.getElem?_eq_getElem hil2, estp2]
    obtain rfl : stp2 = stp1 := Option.some.inj (hget.symm.trans hstp)
    try dsimp only at hfin
    obtain ⟨bw2, hbw2, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
    cases bw2 with
    | false => simp at hfin
    | true =>
    try simp only [↓reduceIte] at hfin
    obtain ⟨⟨ws2, k2, ok1⟩, -, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
    change (if ok1 = true then _ else _) = ok (true, ar2, st1', cur2) at hfin
    split at hfin
    · rename_i hok1
      subst hok1
      change (if k2 = (alloc.vec.Vec.deref res).len then _ else _) = ok (true, ar2, st1', cur2) at hfin
      split at hfin
      · rename_i hk2
        try dsimp only at hfin
        obtain ⟨⟨optc, arA2, stA2⟩, hgc2, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
        cases optc with
        | none => simp at hfin
        | some c2 =>
          try dsimp only at hfin
          obtain ⟨nc2, hnc2, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
          have hnc_true : nc2 = true := by
            rw [hk] at hnc2
            simp [hcol'] at hnc2
            exact hnc2
          subst hnc_true
          obtain ⟨st2a, hname, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
          obtain ⟨st2b, hne2', hfin⟩ := (bind_eq_ok _ _ _).mp hfin
          obtain ⟨cm2, -, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
          obtain ⟨v2, hv2, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
          obtain ⟨⟨ar2', st3'⟩, hre2, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
          obtain ⟨v1', -, hfin⟩ := (bind_eq_ok _ _ _).mp hfin
          obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective hfin)
          rw [hk] at hgc2
          obtain ⟨_, eA2, eS2⟩ := ncCarry hgc2 hcol'
          subst eA2; subst eS2
          obtain ⟨_, _, _, -, eN2⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne2'
          obtain ⟨_, -, hst2a_eq⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hname
          unfold certcheck_mach.name_known at hname
          obtain ⟨known, hkt, hname⟩ := (bind_eq_ok _ _ _).mp hname
          unfold certcheck_mach.name_known_loop at hname
          have hloop := BeamcProofs.Opt.Escape.loop_success
            (fun (x : MState × Usize) => certcheck_mach.name_known_loop.body known x.1 x.2)
            (fun x => ∀ y ∈ x.1.terms.val, y ∈ stA2.terms.val ∨ ∃ tg sz, (y, tg, sz) ∈ known.val)
            (fun r => ∀ y ∈ r.terms.val, y ∈ stA2.terms.val ∨ ∃ tg sz, (y, tg, sz) ∈ known.val)
            (by
              rintro ⟨s1, j1⟩ ⟨s2, j2⟩ inv step
              dsimp only at inv ⊢
              unfold certcheck_mach.name_known_loop.body at step
              dsimp only at step
              split at step
              · obtain ⟨⟨w, tg, sz⟩, hw, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨b0, -, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨v0, hv0, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨j3, -, step⟩ := (bind_eq_ok _ _ _).mp step
                have e := Result.ok_injective step
                simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
                obtain ⟨rfl, rfl⟩ := e
                intro y hy
                split at hv0
                · dsimp only at hy
                  rw [← Result.ok_injective hv0] at hy
                  exact inv y hy
                · dsimp only at hy
                  rw [BeamcProofs.Ssa.push_ok _ _ _ hv0] at hy
                  rcases List.mem_append.mp hy with h1 | h1
                  · exact inv y h1
                  · rw [List.mem_singleton.mp h1]
                    obtain ⟨_, hweq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw
                    exact .inr ⟨tg, sz, hweq ▸ List.getElem_mem _⟩
              · simp at step)
            (by
              rintro ⟨s1, j1⟩ r inv step
              dsimp only at inv ⊢
              unfold certcheck_mach.name_known_loop.body at step
              dsimp only at step
              split at step
              · obtain ⟨⟨w, tg, sz⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨b0, -, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨v0, -, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                simp at step
              · have e := Result.ok_injective step
                simp only [ControlFlow.done.injEq] at e
                subst e
                exact inv)
            _ _ (fun _ h => .inl h) hname
          have ht_st2a : t ∈ st2a.terms.val := by
            have h1 : st3'.terms = v2 := by
              have w := BeamcProofs.CertCheck.FinishBarrier.loop2_spec
                (st0 := { st2b with flags := ssa_sym.sym.NONE, mem := cm2, terms := v2, mem_facts := alloc.vec.Vec.len cm2 })
                rfl (by rw [eN2, hst2a_eq]; exact ba1.1) hre2
              exact congrArg certcheck_mach.MState.terms w.2.1
            have h2 : v2.val = st2a.terms.val ++ (alloc.vec.Vec.deref terms).val := by
              have h := BeamcProofs.CertCheck.FinishBarrier.loop1_zero hv2
              rw [eN2] at h; exact h
            have h3 : Tnk.val = st2a.terms.val := List.append_cancel_right (by
              have hst2_t : st2.terms = st3'.terms := by rw [hcs']
              have heq : Tnk.val ++ (alloc.vec.Vec.deref terms).val = st2a.terms.val ++ (alloc.vec.Vec.deref terms).val := by
                rw [← hvt, ← eterms, hst2_t]
                exact (congrArg (fun x => x.val) h1).trans h2
              exact heq)
            exact h3 ▸ ht_nk
          exact ⟨known, hkt, (hloop t ht_st2a).resolve_left ht_old⟩
      · simp at hfin
    · simp at hfin
  have termsK : ∀ t ∈ st2.terms.val,
      t ∈ st.terms.val ∨
      (((∃ e ∈ st.regs.val, e.2 = t) ∨ (∃ c ∈ st.mem.val, c.2.2 = t) ∨
        (∃ k, ar2.nodes.val[t.val]? = some (.Fresh k)) ∨ L t.val) ∧
       ∀ e ∈ st.tags.val, e.1 ≠ t) := by
    intro t htm
    rw [eterms, hvt] at htm
    rcases List.mem_append.mp htm with h | h
    · have ht_nk : t ∈ Tnk.val := h
      by_cases ht_old : t ∈ st.terms.val
      · exact .inl ht_old
      · refine .inr ?_
        obtain ⟨known, hkt, tg, sz, hk_mem⟩ := hnk_all t ht_nk ht_old
        have hfull := BeamcProofs.CertCheck.FinishBarrier.known_terms_mem_full hkt (t, tg, sz) hk_mem
        have hsrc : (∃ e ∈ st.regs.val, e.2 = t) ∨ (∃ c ∈ st.mem.val, c.2.2 = t) := hfull.1
        exact ⟨hsrc.imp id .inl, (hfull.2.1.resolve_left ht_old).1⟩
    · have hm := hold t h
      refine .inr ⟨?_, fun e he h1 => ?_⟩
      · rcases resNodes t hm with hf | hv
        · exact .inr (.inr (.inl (hf.imp fun k h => prefix_getElem? fg2.1 h)))
        · exact .inr (.inr (.inr (resL t (dm hm) hv)))
      · rcases resNodes t hm with hf | hv
        · have h2 := nf.tagsIn e he
          have h3 := freshLo t (dm hm) hf
          rw [h1] at h2
          omega
        · obtain ⟨k, hkA⟩ := hv
          have hp := BeamcProofs.CertCheck.BarResPin.resPend bp.1 l1 once no1 (grows_refl ar1) (dm hm) (wVal hkA)
          obtain ⟨e', he', -, u, hu, hut⟩ := id hp
          rcases rv e' he' u hu with ⟨k', hk'⟩ | ⟨j', hj'⟩
          · rw [hut] at hk'
            have hrl := pf.1 t.val (.inl (.inr (.inr (.inl ⟨e, he, by rw [h1]⟩))))
            exact BeamcProofs.CertCheck.PendFree.reachL_here hrl fa.2.2.1 fa.2.2.2.1 fa.1 t.val .refl
              (BeamcProofs.CertCheck.PendFree.val_isValue hk') hp
          · rw [hut] at hj'
            rw [prefix_getElem? pre1 hj'] at hkA; cases hkA
  -- the environment of the new epoch
  have retT : ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
      ∃ w x, barPin ps' npin fz st2 R' mv t.val = some w ∧
        BeamcProofs.Sim.LaneRepr (heapView X.arch X.prog σt') .Term w x ∧
        BeamcProofs.CertCheck.FactDefs.ObjFacts st2 t x := by
    intro t htm hf
    have htm' : t ∈ terms.val := by simpa [BeamcProofs.Ssa.deref_val] using htm
    obtain ⟨e, he, rfl⟩ := resHeld t (bp.2.2.1 t htm)
    have hr : ∃ r, RegHolds st2 r e.2.val := ⟨e.1.val, e, he, rfl, rfl⟩
    have np : ¬ Pend ps' e.2.val := fun p => by
      obtain ⟨e', he', -, u, hu, hux⟩ := p.of_push hrb hbs
      have hge := freshLo e.2 (dm (bp.2.2.1 e.2 htm)) hf
      rcases rv e' he' u hu with ⟨k', hk'⟩ | ⟨j', hj'⟩
      · rw [hux] at hk'; have := (List.getElem?_eq_some_iff.mp hk').1; omega
      · rw [hux] at hj'; have := (List.getElem?_eq_some_iff.mp hj').1; omega
    obtain ⟨x, hx⟩ := BeamcProofs.CertCheck.BarRetReg.retTerm_of R R' run onlyR l1 valsVal ba no2 no1 fa1.2.2.2.1
      (fun t htm => dm (bp.2.2.1 t (by simpa [BeamcProofs.Ssa.deref_val] using htm)))
      (fun q hq h => (retW q hq).resolve_right fun hn => by
        obtain ⟨t', htm', hf', -⟩ := h
        exact noFresh hn.2 t' (by simpa [BeamcProofs.Ssa.deref_val] using htm') hf')
      (Classical.choose hr) e.2 htm' hf (Classical.choose_spec hr)
    refine ⟨_, x, by unfold barPin; rw [ite_eq_right np, dite_eq_left hr], hx,
      ⟨fun f hf' h => by rw [etags] at hf'; have h2 := nf.tagsIn f hf'; have h3 := freshLo e.2 (dm (hold e.2 (by simpa [BeamcProofs.Ssa.deref_val] using htm'))) hf; rw [h] at h2; omega,
       fun f hf' h => by rw [esizes] at hf'; have h2 := nf.sizesIn f hf'; have h3 := freshLo e.2 (dm (hold e.2 (by simpa [BeamcProofs.Ssa.deref_val] using htm'))) hf; rw [h] at h2; omega⟩⟩
  have pinOld : ∀ x w, npin x = some w → barPin ps' npin fz st2 R' mv x = some w := by
    intro x w hw
    unfold barPin
    split
    · rename_i w' heq
      split at heq
      · rw [fzOld x w hw] at heq; exact heq.symm
      · cases heq
    split
    · rename_i hrx
      rcases regsK _ x (Classical.choose_spec hrx) with ⟨h0, hkr⟩ | ⟨hp, -⟩
      · exact congrArg some (hkr.trans ((hc0.hm.regs _ _ h0).trans (pn0 x w hw).2))
      · exact hp.symm.trans (fzOld x w hw)
    · rw [if_pos (by rw [hw]; rfl)]
      exact fzOld x w hw
  have env : ∀ E, CutEnvV X eC pin ma Zn npin y psT E → E.view.Le (heapView X.arch X.prog σt) →
      CutEnvV X eC pin ma Zn' (barPin ps' npin fz st2 R' mv)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps'
        { E with view := heapView X.arch X.prog σt', epoch := st2.epoch.val, live := fun i => E.live i ∨ L i } := by
    intro E hE le
    have h := BeamcProofs.CertCheck.BarOpen.cutEnvV_opens (entryCsr' := eC) (Zn' := Zn')
      (npin' := barPin ps' npin fz st2 R' mv)
      (y' := (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)) (ps' := ps')
      (live' := fun i => E.live i ∨ L i) hE (BeamcProofs.Sim.HeapView.Le.refl _) off memOpen sees ?_ ?_ gcs
    · have e : E.csr = fun k => some (eC k) := hE.1.1.1
      cases E
      dsimp only at e
      subst e
      exact h
    · -- alive in the new epoch: alive before, or a paired result
      obtain ⟨_, _, res', nw, prev, -, -, -, hprev, hal, hnw, hbars'⟩ :=
        BeamcProofs.CertCheck.AliveStep.barrier_alive gcG.2 hte
      have er : res' = res := by simpa using hbars'.symm.trans hbars
      subst er
      rintro u ⟨⟨alv, ha, u', hu', rfl⟩, hv1, np⟩
      rw [BeamcProofs.CertCheck.AliveStep.alive_at_push hal ha] at hu'
      rcases hnw u' hu' with h | h
      · have hprev' : certcheck_mach.path_check.alive_at psT y.2.1.epoch = ok prev := by rw [hep]; exact hprev
        exact .inl (hE.2.live _ (AliveVal.back al0 (preY.trans pre2)
          ⟨⟨prev, hprev', u', h, rfl⟩, hv1, (al0 prev hprev' u' h).2⟩))
      · rcases resNodes u' (md h) with ⟨k, hf⟩ | h1
        · have h2 : (wArena ar2)[u'.val]? = _ :=
            BeamcProofs.CertCheck.SegStep.wArena_plain (prefix_getElem? fg2.1 hf) (by simp [decodeLeaf])
          simp only [h2] at hv1
          simp [ofExtracted, isValueNode] at hv1
        · exact .inr (resL u' h h1)
    · -- what the walk knows of the view
      have k0 : ViewFacts X.f Zn npin ar st E.view :=
        hE.2.known.1.keep preY hterms (fun _ => rfl) (.of_eq (TagsWalk.step_facts ss.1).1)
      refine ⟨M.heap, fun t htm => ?_⟩
      simp only at htm
      rw [eterms, hvt] at htm
      rcases List.mem_append.mp htm with h | h
      · by_cases ht_old : t ∈ st.terms.val
        · rcases k0.2 t ht_old with h1 | ⟨wn, w, x, hw, hrp, ho⟩
          · exact .inl (TermLeaf.mono pre2 h1)
          · exact .inr ⟨wn.mono pre2, w, x, pinOld _ w hw,
              BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono (heapViewLe_trans le M.view) hrp,
              ho.keep (.of_eq ⟨etags, esizes⟩)⟩
        · obtain ⟨known, hkt, tg, sz, hk_mem⟩ := hnk_all t h ht_old
          have hfull := BeamcProofs.CertCheck.FinishBarrier.known_terms_mem_full hkt (t, tg, sz) hk_mem
          have hnt_ns := hfull.2.1.resolve_left ht_old
          have hik := BeamcProofs.CertCheck.FinishBarrier.known_terms_is_known hkt (t, tg, sz) hk_mem
          have hlf := BeamcProofs.CertCheck.FinishBarrier.known_terms_is_load_or_fresh hkt (t, tg, sz) hk_mem
          have hwn : WordNode ar2 t.val := by
            rcases hlf with ⟨a0, ep0, ha0⟩ | ⟨k0', hk0'⟩
            · exact .inr ⟨a0, ep0, prefix_getElem? fg2.1 ha0⟩
            · exact .inl ⟨k0', prefix_getElem? fg2.1 hk0'⟩
          have hrepr0 : ∃ x, BeamcProofs.Sim.FullRepr E0.view (ρ0 t.val) x := by
            have held0 : ∀ b ∈ st.terms.val, ∃ v, BeamcProofs.Sim.FullRepr E0.view (ρ0 b.val) v ∧
                BeamcProofs.CertCheck.FactDefs.ObjFacts st b v := fun b hb => by
              have hbY : b ∈ y.2.1.terms.val := by rwa [← hterms]
              obtain ⟨v, hr', ho'⟩ := BeamcProofs.CertCheck.BranchFactsOf.term_repr R gcG hA ht hr vo.1
                vo.2.2.2.1 vo.2.2.2.2 preY fa hE0.2.known.1 hc0.pv cv0 pn0 evn0 hbY hb
              exact ⟨v, hr', ho'.keep (.of_eq (TagsWalk.step_facts ss.1).1)⟩
            have ht_lt_ar : t.val < ar.nodes.val.length := by
              rcases hfull.1 with ⟨e, he, rfl⟩ | ⟨c, hc, rfl⟩
              · exact ba.2.1 e.1.val e.2.val ⟨e, he, rfl, rfl⟩
              · exact (coh.2.1 c hc).2
            obtain ⟨m0, hm0, hvw0⟩ := hE0.2.view
            have hm0' : E0.memAt st.epoch.val = some m0 := by
              rw [show st.epoch = y.2.1.epoch from ss.1.2.2.2.2.1, ← hE0.2.epoch]
              exact hm0
            rcases (BeamcProofs.CertCheck.CmpOperands.known_cases hik).2 with hx | hf' | hi' | hl'
            · exact absurd hx ht_old
            · obtain ⟨a, b, k, hn1, hbo, ne, tw⟩ := BeamcProofs.CertCheck.NameField.isField_cases hf'
              have hn0 : ar.nodes.val[t.val]? = some (.Load a st.epoch) := by
                have hnd : ar.nodes.val[t.val]? = some (ar.nodes.val[t.val]'ht_lt_ar) := List.getElem?_eq_getElem ht_lt_ar
                have hnd1 := prefix_getElem? pre1 hnd
                rw [hn1] at hnd1
                rwa [← Option.some.inj hnd1] at hnd
              have hbv : b ∈ st.terms.val := by
                simpa [BeamcProofs.Ssa.deref_val] using BeamcProofs.CertCheck.Region.contains_mem tw.1
              have wl : (wArena ar)[t.val]? = some (.Load a st.epoch) := by
                simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain hn0 (by simp [decodeLeaf])
              have ha_lt : a.val < ar.nodes.val.length := lt_trans (fa.1 t.val _ wl) ht_lt_ar
              have hget_back : ∀ (x : Std.U32), x.val < ar.nodes.val.length →
                  ∀ {nd}, ssa_sym.sym.Arena.get ar1 x = ok nd →
                    ar.nodes.val[x.val]? = some nd ∧ ssa_sym.sym.Arena.get ar x = ok nd := by
                intro x hx nd hnd1
                unfold ssa_sym.sym.Arena.get at hnd1 ⊢
                obtain ⟨i, hi, hnd1⟩ := (bind_eq_ok _ _ _).mp hnd1
                rw [hi, bind_ok]
                have hix : i.val = x.val := by
                  simpa [lift] using congrArg UScalar.val (Result.ok_injective hi).symm
                obtain ⟨hlt', rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hnd1
                have hlt : i.val < ar.nodes.val.length := by rw [hix]; exact hx
                have he : ar.nodes.val[i.val]'hlt = ar1.nodes.val[i.val]'hlt' := pre1.getElem hlt
                refine ⟨by rw [← hix, ← he]; exact List.getElem?_eq_getElem hlt, ?_⟩
                rw [alloc.vec.Vec.index_slice_index]
                unfold alloc.vec.Vec.index_usize
                have h1' : ar.nodes[i.val]? = some (ar1.nodes.val[i.val]'hlt') := by
                  change ar.nodes.val[i.val]? = _
                  rw [← he]; exact List.getElem?_eq_getElem hlt
                rw [h1']
              have hbo0 : certcheck_mach.base_off ar a = ok (b, k) := by
                unfold certcheck_mach.base_off at hbo ⊢
                obtain ⟨na, hna, hbo'⟩ := (bind_eq_ok _ _ _).mp hbo
                obtain ⟨hna0, hga0⟩ := hget_back a ha_lt hna
                rw [hga0, bind_ok]
                cases na with
                | Add b1 k1 =>
                  dsimp only at hbo' ⊢
                  obtain ⟨nk1, hnk1, hbo''⟩ := (bind_eq_ok _ _ _).mp hbo'
                  have wna0 : (wArena ar)[a.val]? = some (.Add b1 k1) := by
                    simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain hna0 (by simp [decodeLeaf])
                  have hk1_lt : k1.val < ar.nodes.val.length := lt_trans (fa.1 a.val _ wna0).2 ha_lt
                  rw [(hget_back k1 hk1_lt hnk1).2, bind_ok]
                  exact hbo''
                | Sub b1 k1 =>
                  dsimp only at hbo' ⊢
                  obtain ⟨nk1, hnk1, hbo''⟩ := (bind_eq_ok _ _ _).mp hbo'
                  have wna0 : (wArena ar)[a.val]? = some (.Sub b1 k1) := by
                    simpa [ofExtracted] using BeamcProofs.CertCheck.Rebuild.w_plain hna0 (by simp [decodeLeaf])
                  have hk1_lt : k1.val < ar.nodes.val.length := lt_trans (fa.1 a.val _ wna0).2 ha_lt
                  rw [(hget_back k1 hk1_lt hnk1).2, bind_ok]
                  exact hbo''
                | _ => exact hbo'
              have low : ∀ a' y', E0.view.stable a' = some y' → a' < 2 ^ 64 := fun a' y' hy' => by
                have h1 := hvw0 a' y' hy'
                unfold BeamcProofs.Sim.Memory.words at h1
                split at h1
                · rename_i al; exact al.2
                · cases h1
              obtain ⟨vb, hrb, hob⟩ := held0 b hbv
              obtain ⟨yw, v', hyw, hr'⟩ := BeamcProofs.CertCheck.FieldVal.field_word low hrb hob tw ne
              have hww := hvw0 _ _ hyw
              unfold BeamcProofs.Sim.Memory.words at hww
              split at hww
              swap
              · cases hww
              have el : ρ0 t.val = m0.read64 (ρ0 a.val) := hc0.pv.load _ _ _ m0 wl hm0'
              have ea : ρ0 a.val = ρ0 b.val + k.bv :=
                BeamcProofs.CertCheck.MemReadSem.base_off_sound (BeamcProofs.CertCheck.FieldVal.addrVal hc0.pv) hbo0
              have ey : yw.toNat = (m0.read64 (ρ0 a.val)).toNat := by
                rw [← Option.some.inj hww, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.ofNat_toNat,
                  BitVec.setWidth_eq, ea]
              refine ⟨v', ?_⟩
              rw [el, ← BitVec.setWidth_eq (m0.read64 (ρ0 a.val)), ← BitVec.ofNat_toNat, ← ey]
              exact hr'
            · exfalso
              obtain ⟨k', hk', -⟩ := BeamcProofs.CertCheck.CmpOperands.imm_repr hi'
              rcases hlf with ⟨a0, ep0, ha0⟩ | ⟨k0', hk0'⟩
              · rw [hk'] at ha0; cases ha0
              · rw [hk'] at hk0'; cases hk0'
            · exfalso
              obtain ⟨n', hn'⟩ := BeamcProofs.CertCheck.CmpOperands.literal_leaf hl'
              rcases hlf with ⟨a0, ep0, ha0⟩ | ⟨k0', hk0'⟩
              · rw [hn'] at ha0; cases ha0
              · rw [hn'] at hk0'; cases hk0'
          obtain ⟨x, hx⟩ := hrepr0
          have hpin_t : barPin ps' npin fz st2 R' mv t.val = some (ρ0 t.val) := by
            by_cases hnp_t' : Pend ps' t.val
            · unfold barPin
              rw [ite_eq_left hnp_t']
              cases hnp' : npin t.val with
              | some w0 =>
                rw [fzOld t.val w0 hnp', Option.some_or]
                exact congrArg some (pn0 t.val w0 hnp').2.symm
              | none =>
                have hmv_t : mv t.val = some (ρ0 t.val) := by
                  dsimp only [mv]
                  rw [ite_eq_left ⟨⟨t, h, rfl⟩, fun ⟨t', ht', heq⟩ => ht_old (by rwa [show t = t' from UScalar.eq_of_val_eq heq.symm]),
                    fun heq => BeamcProofs.Sim.FullRepr.not_theNonValue (heq ▸ hx)⟩]
                rw [fzMv t.val (ρ0 t.val) hmv_t hnp', Option.some_or]
            · unfold barPin
              rw [ite_eq_right hnp_t']
              dsimp only
              split
              · rename_i hrx
                rcases regsK _ t.val (Classical.choose_spec hrx) with ⟨h0, hkr⟩ | ⟨hp, -⟩
                · exact congrArg some (hkr.trans (hc0.hm.regs _ _ h0))
                · have ht_lt : t.val < ar.nodes.val.length := by
                    rcases hfull.1 with ⟨e, he, rfl⟩ | ⟨c, hc, rfl⟩
                    · exact ba.2.1 e.1.val e.2.val ⟨e, he, rfl, rfl⟩
                    · exact (coh.2.1 c hc).2
                  rw [fzA] at hp; dsimp only [fz0] at hp
                  cases hnp' : npin t.val with
                  | some w1 =>
                    rw [hnp', Option.some_or, Option.some_or] at hp
                    cases hp; exact congrArg some (pn0 t.val _ hnp').2.symm
                  | none =>
                    rw [hnp', Option.none_or] at hp
                    cases hmv' : mv t.val with
                    | some w1 =>
                      rw [hmv', Option.some_or] at hp
                      have hw1 : w1 = R'.reg (Classical.choose hrx) := Option.some.inj hp
                      dsimp only [mv] at hmv'; split at hmv'
                      · have hρ : ρ0 t.val = w1 := Option.some.inj hmv'
                        exact congrArg some (hw1.symm.trans hρ.symm)
                      · cases hmv'
                    | none =>
                      rw [hmv', Option.none_or] at hp
                      exfalso
                      exact absurd (BeamcProofs.CertCheck.BarResPin.fzNew_of ar ar2 ar2 st2 pin.ctx R' t.val _ hp).1 (not_le_of_gt ht_lt)
              · rename_i hnr
                cases hnp' : npin t.val with
                | some w0 =>
                  simp only [Option.isSome_some, ↓reduceIte]
                  rw [fzOld t.val w0 hnp']
                  exact congrArg some (pn0 t.val w0 hnp').2.symm
                | none =>
                  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [mv]
                  rw [ite_eq_left ⟨⟨t, h, rfl⟩, fun ⟨t', ht', heq⟩ => ht_old (by rwa [show t = t' from UScalar.eq_of_val_eq heq.symm]),
                    fun heq => BeamcProofs.Sim.FullRepr.not_theNonValue (heq ▸ hx)⟩]
          have ho_t : BeamcProofs.CertCheck.FactDefs.ObjFacts st2 t x :=
            ⟨fun tg' hft' heq => absurd heq (hnt_ns.1 tg' (by rwa [etags] at hft')),
             fun sz' hfs' heq => absurd heq (hnt_ns.2 sz' (by rwa [esizes] at hfs'))⟩
          exact .inr ⟨hwn, ρ0 t.val, x, hpin_t,
            BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono (heapViewLe_trans vw0 M.view) hx, ho_t⟩
      · rcases (bterm t h).2 with hf | h1
        · exact .inr ⟨.inl (hf.imp fun k h => prefix_getElem? fg2.1 h), retT t h hf⟩
        · exact .inl (TermLeaf.mono fg2.1 h1)
  obtain ⟨spW, fr, spA⟩ := M.frame
  refine ⟨fz, mv, cohAtP_ncState R R' c2 sia2 M.view eflags emf (fun e he => memSub e (by rwa [emem] at he)) etags esizes
    elo ehi eroom ectx eregs (by rw [memR]; exact memOpen) L ?_ regsK termsK ?_ M.stack M.ctx M.old M.cursor env, fzOld, fzMv⟩
  · rintro _ ⟨e, he, rfl, hm, h⟩
    obtain ⟨t, x, hx, hrp⟩ := retP e he hm h
    have h2 : ∃ k, ar2.nodes.val[e.2.val]? = some (.Val k) := h.imp fun k h => prefix_getElem? fg2.1 h
    exact ⟨(List.getElem?_eq_some_iff.mp h2.choose_spec).1, h2, t, x, _, hx, fzRes e he hm h, hrp⟩
  · intro E ρ φ hc hE e he
    have hc1 := coh_prefix hc fg2.1 no1
    exact kept_of_frame fr hsp hcar hc1 hE (spA ar1 E ρ φ pre1 fa1 hc1 hE) e (by rwa [emem] at he)

end BeamcProofs.CertCheck.BarNcWalk
