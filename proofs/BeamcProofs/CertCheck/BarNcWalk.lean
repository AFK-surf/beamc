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
open BeamcProofs.CertCheck.BarTgtWalk (bar_once ret_repr pendVal_of_src)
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
    ∃ fz, CohAtP (CutEnvV X eC pin ma Zn' (barPin ps' npin fz st2 R')
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn' R'
        (heapView X.arch X.prog σt') cm ma (excVn psT ps' npin vn) fz ps'.lits (ar2, st2) ∧
      ∀ x w, npin x = some w → fz x = some w := by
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
    simp [certcheck_mach.path_check.B_PRIM, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB] at hsp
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
  obtain ⟨ie, ve, -, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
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
  obtain ⟨-, -, -, -, E0, ρ0, φ0, hc0, -, -, -, -, -, -, -, -, -, pn0, -⟩ := id coh
  obtain ⟨fz, fzE⟩ : ∃ f : Nat → Option (BitVec 64), f = fun x => (npin x).or (fzOf ar ar2 ar2 st2 pin.ctx R' x) :=
    ⟨_, rfl⟩
  have fzA : ∀ x, fz x = (npin x).or (fzOf ar ar2 ar2 st2 pin.ctx R' x) := fun x => by rw [fzE]
  have fzOld : ∀ x w, npin x = some w → fz x = some w := fun x w h => by rw [fzA, h]; rfl
  have fzNew : ∀ r x, ar.nodes.val.length ≤ x → RegHolds st2 r x → fz x = some (R'.reg r) := by
    intro r x hx h
    have hn : npin x = none := by
      cases hp : npin x with
      | none => rfl
      | some w =>
        have h1 : x < ar.nodes.val.length := (pn0 _ _ hp).1
        omega
    rw [fzA, hn, Option.none_or]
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
    rw [fzA]
    have hp := BeamcProofs.CertCheck.BarResPin.resPend bp.1 l1 once no1 (grows_refl ar1) hm (wVal hkA)
    have hnoFr : ∀ j, y.1.nodes.val[e.2.val]? ≠ some (.Fresh j) := fun j hj => by
      have hj1 := prefix_getElem? (preY.trans pre1) hj
      rw [hkA] at hj1; cases hj1
    refine BeamcProofs.CertCheck.EventBarrier.resPin_pend vo.2.1 hp hnoFr fun n w hvx hw => ?_
    rw [← hRR]
    exact BeamcProofs.CertCheck.RetWord.pwRet_of hpc hsg ht hi hte fa2 uq2 ba pf pf2 _ _ n w ⟨e, he, rfl, rfl⟩ hp
      (hvx.mono preY) hw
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
    simp [h1, h2, h3, h4] at hnc
  have retP := ret_repr ht hpc hsg hi hte fa fa1 fa2 uq2 preY hRR hH onlyR retW resTy hnot11 pv vo.2.1 ba pf pf2 bp.1 l1
    once R run hbar rfl
  have c2 := BeamcProofs.CertCheck.FinishBarrierWalk.cohAtP_grow_pin hP R
    (CohAtP.lits_sub (cohAtP_excVn (ps' := ps') coh pf) hsub) (ar' := ar2) ⟨g2.1, g2.2⟩ fa2 nn2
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
  have termsK : ∀ t ∈ st2.terms.val, t ∈ st.terms.val ∨
      ((∃ k, ar2.nodes.val[t.val]? = some (.Fresh k)) ∨ L t.val) ∧ ∀ e ∈ st.tags.val, e.1 ≠ t := by
    intro t htm
    rw [eterms, hvt] at htm
    rcases List.mem_append.mp htm with h | h
    · exact .inl h
    · have hm := hold t h
      refine .inr ?_
      rcases resNodes t hm with hf | hv
      · refine ⟨.inl (hf.imp fun k h => prefix_getElem? fg2.1 h), fun e he h1 => ?_⟩
        have h2 := nf.tagsIn e he
        have h3 := freshLo t (dm hm) hf
        rw [h1] at h2
        omega
      · refine ⟨.inr (resL t (dm hm) hv), fun e he h1 => ?_⟩
        obtain ⟨k, hkA⟩ := hv
        have hp := BeamcProofs.CertCheck.BarResPin.resPend bp.1 l1 once no1 (grows_refl ar1) (dm hm) (wVal hkA)
        obtain ⟨e', he', -, u, hu, hut⟩ := id hp
        rcases rv e' he' u hu with ⟨k', hk'⟩ | ⟨j', hj'⟩
        · rw [hut] at hk'
          have hrl := pf.1 t.val (.inl (.inr (.inr (.inl ⟨e, he, by rw [h1]⟩))))
          exact BeamcProofs.CertCheck.PendFree.reachL_here hrl fa.2.2.1 fa.2.2.2.1 fa.1 t.val .refl
            (BeamcProofs.CertCheck.PendFree.val_isValue hk') hp
        · have hj1 := prefix_getElem? pre1 hj'
          rw [hut, hkA] at hj1; cases hj1
  -- the environment of the new epoch
  have retT : ∀ t ∈ (alloc.vec.Vec.deref terms).val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) →
      ∃ w x, barPin ps' npin fz st2 R' t.val = some w ∧
        BeamcProofs.Sim.LaneRepr (heapView X.arch X.prog σt') .Term w x ∧
        BeamcProofs.CertCheck.FactDefs.ObjFacts st2 t x := by
    intro t ht hf
    obtain ⟨e, he, rfl⟩ := resHeld t (bp.2.2.1 t ht)
    have hr : ∃ r, RegHolds st2 r e.2.val := ⟨e.1.val, e, he, rfl, rfl⟩
    have np : ¬ Pend ps' e.2.val := fun p => by
      obtain ⟨e', he', -, u, hu, heu⟩ := p.of_push hrb hbs
      have hlt : u.val < ar.nodes.val.length := by
        rcases rv e' he' u hu with ⟨_, hk⟩ | ⟨_, hj⟩
        · exact (List.getElem?_eq_some_iff.mp hk).1
        · exact (List.getElem?_eq_some_iff.mp hj).1
      have := freshLo e.2 (dm (bp.2.2.1 e.2 ht)) hf
      omega
    obtain ⟨x, hx⟩ := BeamcProofs.CertCheck.BarRetReg.retTerm_of R R' run onlyR l1 valsVal ba no2 no1 fa1.2.2.2.1
      (fun t htm => dm (bp.2.2.1 t htm))
      (fun q hq h => (retW q hq).resolve_right fun hn => by
        obtain ⟨t, htm, hf, -⟩ := h
        exact noFresh hn.2 t htm hf)
      (Classical.choose hr) e.2 ht hf (Classical.choose_spec hr)
    exact ⟨_, x, by unfold barPin; rw [if_neg np, dif_pos hr], hx,
      (nf.fresh (freshLo _ (dm (bp.2.2.1 _ ht)) hf) x).keep (BeamcProofs.CertCheck.TagsWalk.tgt_event_facts R hte)⟩
  have pinOld : ∀ x w, npin x = some w → barPin ps' npin fz st2 R' x = some w := by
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
      CutEnvV X eC pin ma Zn' (barPin ps' npin fz st2 R')
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps'
        { E with view := heapView X.arch X.prog σt', epoch := st2.epoch.val, live := fun i => E.live i ∨ L i } := by
    intro E hE le
    have h := BeamcProofs.CertCheck.BarOpen.cutEnvV_opens (entryCsr' := eC) (Zn' := Zn')
      (npin' := barPin ps' npin fz st2 R')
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
      · rcases k0.2 t h with h1 | ⟨wn, w, x, hw, hrp, ho⟩
        · exact .inl (TermLeaf.mono pre2 h1)
        · exact .inr ⟨wn.mono pre2, w, x, pinOld _ w hw,
            BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono (heapViewLe_trans le M.view) hrp,
            ho.keep (.of_eq ⟨etags, esizes⟩)⟩
      · rcases (bterm t h).2 with hf | h1
        · exact .inr ⟨.inl (hf.imp fun k h => prefix_getElem? fg2.1 h), retT t h hf⟩
        · exact .inl (TermLeaf.mono fg2.1 h1)
  obtain ⟨spW, fr, spA⟩ := M.frame
  refine ⟨fz, cohAtP_ncState R R' c2 sia2 M.view eflags emf (fun e he => memSub e (by rwa [emem] at he)) etags esizes
    elo ehi eroom ectx eregs (by rw [memR]; exact memOpen) L ?_ regsK termsK ?_ M.stack M.ctx M.old M.cursor env, fzOld⟩
  · rintro _ ⟨e, he, rfl, hm, h⟩
    obtain ⟨t, x, hx, hrp⟩ := retP e he hm h
    have h2 : ∃ k, ar2.nodes.val[e.2.val]? = some (.Val k) := h.imp fun k h => prefix_getElem? fg2.1 h
    exact ⟨(List.getElem?_eq_some_iff.mp h2.choose_spec).1, h2, t, x, _, hx, fzRes e he hm h, hrp⟩
  · intro E ρ φ hc hE e he
    have hc1 := coh_prefix hc fg2.1 no1
    exact kept_of_frame fr hsp hcar hc1 hE (spA ar1 E ρ φ pre1 fa1 hc1 hE) e (by rwa [emem] at he)

end BeamcProofs.CertCheck.BarNcWalk
