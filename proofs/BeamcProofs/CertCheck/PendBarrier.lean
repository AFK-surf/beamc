import BeamcProofs.CertCheck.AliveStep
import BeamcProofs.CertCheck.BarResPin
import BeamcProofs.CertCheck.BarrierSorted
import BeamcProofs.CertCheck.BifCmpWalk
import BeamcProofs.CertCheck.CallMove
import BeamcProofs.CertCheck.FinishBarrierCollect
import BeamcProofs.CertCheck.PendCollect
import BeamcProofs.CertCheck.PendFreeStart
import BeamcProofs.CertCheck.StartGrows

/-!
# After a barrier the pending results stay out of the state (OPEN-SIDE; LV)

* `named_boundary`, `named_barrier`: what a barrier's collection, or a barrier that does not collect, leaves in the
  tables reaches only `L` value nodes, if what the state named before did (`PendCollect.cov_gcOut`'s argument).
* `cov_finish`: so does the state after the barrier's writes, if the results do: a written register is a result or a
  new `Fresh` node.
* `pendFree_barrier`: with `L` the nodes not pending after the event. A result is a new `Fresh` node, or a paired value
  of this very barrier, which it stops being pending (`ResDisj`: no other barrier has it).
* `open_barrier`: `OpenPrem`'s `pf` and `al` at a barrier of an accepted path; `alive_event`: `al` at every event.

`sia` (`InArena` after the event) is `BarrierInArena.inArena_event`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.PendBarrier

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.HomesSp (SpTerm HomesInv)
open BeamcProofs.CertCheck.ApplyGcSpec (BoundaryOut)
open BeamcProofs.CertCheck.FinishBarrierRun (FinishRun)
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.CertCheck.BarResPin (barrierGc_cases)
open BeamcProofs.CertCheck.ResVal (ResVal)
open BeamcProofs.CertCheck.AliveStep (ResDisj)
open BeamcProofs.CertCheck.PendCollect (rl_spTerm rl_csr)
open BeamcProofs.CertCheck.Walk (InArena AliveIn)
open BeamcProofs.CertCheck.CutWalk

/-- Every node these tables name reaches only `L` value nodes. -/
structure Named (L : Nat → Prop) (ar : Arena) (regs : List (U32 × U32)) (mem : List (U32 × U8 × U32))
    (tags : List (U32 × U64)) (terms : List U32) : Prop where
  reg : ∀ e ∈ regs, RL L ar e.2.val
  mem : ∀ e ∈ mem, RL L ar e.1.val ∧ RL L ar e.2.2.val
  tag : ∀ e ∈ tags, RL L ar e.1.val
  trm : ∀ t ∈ terms, RL L ar t.val

variable {R : Reads} {lits : certcheck_word.Lits}

set_option maxHeartbeats 1000000 in
/-- **The tables after a collecting boundary**, the carried memory `carry` with them. -/
theorem named_boundary {ar ar1 ar2 : Arena} {st st1 st2 : MState} {roots saved : Slice opt_verify.seg.Loc}
    {en : Bool} {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (out : BoundaryOut R lits ar st roots saved en carry true ar1 st1 ar2 st2) {L : Nat → Prop}
    (ba : Below (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (c : Cov L ar st) :
    Named L ar2 st2.regs.val carry.val st2.tags.val st2.terms.val := by
  obtain ⟨v, T, G, Z, Mv, Pa, C, rfl, -, ch, -, -, hcar0, g12, hlen, hreg, hG, hT, -, -, cov⟩ := out
  have hcar := hcar0 rfl
  have c1 := (cov L (fun _ => ba) c).2
  have homes := fun no => BeamcProofs.CertCheck.HomesSp.homesSp_of_inv
    (BeamcProofs.CertCheck.HomesSp.homesInv_step ch.1 hom) no
  have g2 : Grows ar1 ar2 := ⟨g12.1, g12.2.1⟩
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun t ht => ?_⟩
  · intro T' g no sm wf
    have no2 := ovf_of_grows g no
    obtain ⟨e0, he0, -, hok⟩ := BeamcProofs.CertCheck.WalkGcStep.regOK_of_mem hlen hreg he
    rcases hok with ⟨eq, -⟩ | hf
    · rw [eq]
      exact c1 _ (.inl (.inl ⟨e0, he0, rfl⟩)) T' (grows_trans g2 g) no sm wf
    · obtain ⟨-, k, hk⟩ := hf no2
      exact rl_fresh hk T' g no sm wf
  · refine ⟨fun T' g no sm wf => ?_, fun T' g no sm wf => ?_⟩ <;>
      (have no1 := ovf_of_grows (grows_trans g2 g) no)
    · rcases hcar e he with hr | ⟨-, -, r, hr, hne, -⟩ | hcx | ⟨-, ⟨-, hsp⟩, -⟩
      · exact rl_spTerm hr.1.2 T' (grows_trans g2 g) no sm wf
      · obtain ⟨r', hm⟩ := BeamcProofs.CertCheck.ApplyGc.csr_home_slot_mem hr hne
        exact rl_spTerm (homes no1 r' _ hm) T' (grows_trans g2 g) no sm wf
      · have rl_noVal : ∀ {x : Nat},
            BeamcProofs.CertCheck.Collect.Stable (wArena ar1) st1.epoch.val (BeamcProofs.CertCheck.ApplyGc.ubS st1) x →
            (∀ y w, BeamcProofs.CertCheck.Live.Reaches (wArena ar1) x y → (wArena ar1)[y]? = some w → isValueNode w = false) →
            RL L ar2 x := by
          intro x hst hnv T'' g'' _ _ _ y hy hv
          have pre : wArena ar1 <+: wArena T'' := wArena_prefix (grows_trans g2 g'').1
          have lift_get : ∀ {b : Nat} {w}, (wArena ar1)[b]? = some w → (wArena T'')[b]? = some w := by
            intro b w hw
            obtain ⟨hbl, hbw⟩ := List.getElem?_eq_some_iff.mp hw
            rw [List.getElem?_eq_getElem (lt_of_lt_of_le hbl pre.length_le), ← pre.getElem hbl]
            exact congrArg some hbw
          have hy1 : BeamcProofs.CertCheck.Live.Reaches (wArena ar1) x y := by
            clear hv
            induction hy with
            | refl => exact .refl
            | @tail b c _ hbc ih =>
              obtain ⟨w, hw, -, -, -, -⟩ := hst b ih
              obtain ⟨w', hw', hvn, hmem⟩ := hbc
              have heq := lift_get hw
              rw [heq] at hw'; cases Option.some.inj hw'
              exact ih.tail ⟨w, hw, hvn, hmem⟩
          obtain ⟨w, hw, -, -, -, -⟩ := hst y hy1
          rw [lift_get hw] at hv
          simp [hnv y w hy1 hw] at hv
        exact rl_noVal hcx.2.2.2.2.1 hcx.2.2.2.2.2.1 T' g no sm wf
      · exact rl_spTerm hsp T' (grows_trans g2 g) no sm wf
    · rcases hcar e he with hr | ⟨-, -, r, -, -, hn⟩ | hcx | ⟨-, -, -, -, hfr⟩
      · obtain ⟨e', he', eq⟩ := hr.2.2.1 no1
        rw [← eq]
        exact c1 _ (.inl (.inr (.inl ⟨e', he', .inr rfl⟩))) T' (grows_trans g2 g) no sm wf
      · exact rl_csr (hn no1) T' (grows_trans g2 g) no sm wf
      · obtain ⟨e', he', eq⟩ := hcx.2.2.2.1 no1
        rw [← eq]
        exact c1 _ (.inl (.inr (.inl ⟨e', he', .inr rfl⟩))) T' (grows_trans g2 g) no sm wf
      · obtain ⟨-, -, f, hf⟩ := hfr (ovf_of_grows g no)
        exact rl_fresh hf T' g no sm wf
  · exact (c1 _ (.inl (.inr (.inr (.inl ⟨e, (hG e he).1, rfl⟩))))).mono g2
  · exact (c1 _ (.inl (.inr (.inr (.inr (.inr ⟨t, (hT t ht).1, rfl⟩)))))).mono g2

/-- `barrier_gc_step` grows the arena. -/
theorem barrierGc_grows (R : Reads) {ar ar1 : Arena} {st st1 : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1)) : Grows ar ar1 := by
  rcases barrierGc_cases R h with ⟨_, _, _, _, out⟩ | ⟨-, rfl, -⟩
  · obtain ⟨v, T, G, Z, Mv, Pa, C, -, -, ch, -, -, -, g12, -⟩ := out
    exact grows_trans ch.1.1 ⟨g12.1, g12.2.1⟩
  · exact BeamcProofs.CertCheck.AddSound.grows_refl _

/-- **The tables after `barrier_gc_step`**, whether the barrier collects or not. -/
theorem named_barrier (R : Reads) {ar ar1 : Arena} {st st1 : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1)) {L : Nat → Prop}
    (ba : Below (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (cv : Cov L ar st) :
    Named L ar1 st1.regs.val c.val st1.tags.val st1.terms.val := by
  rcases barrierGc_cases R h with ⟨_, _, _, _, out⟩ | ⟨hc0, rfl, rfl⟩
  · exact named_boundary out ba hom cv
  · exact ⟨fun e he => cv _ (.inl (.inl ⟨e, he, rfl⟩)), fun e he =>
        ⟨cv _ (.inl (.inr (.inl ⟨e, hc0 e he, .inl rfl⟩))), cv _ (.inl (.inr (.inl ⟨e, hc0 e he, .inr rfl⟩)))⟩,
      fun e he => cv _ (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩)))),
      fun t ht => cv _ (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))⟩

/-- The address of a `ctx` x register reaches no value node. -/
theorem rl_ctxX {L : Nat → Prop} {ar : Arena} {x : Nat} (h : FinishBarrierRun.CtxXNode ar x) : RL L ar x := by
  intro T g _ _ _ y hy hv
  obtain ⟨w, hw, rfl | ⟨c, rfl⟩ | ⟨b, k, rfl⟩ | ⟨b, k, rfl⟩⟩ := (h.mono g.1).reach hy
  all_goals
    rw [hw] at hv
    simp [isValueNode] at hv

/-- **The state after the barrier's writes**: a written register is a result or a new `Fresh` node. -/
theorem cov_finish {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState} {step : U32}
    {results terms : Slice U32} {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
    {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena} {stA st2 st3 : MState} {v : alloc.vec.Vec U32}
    (run : FinishRun s ar st step results terms ar' st' stp ws c arA stA st2 v st3) {L : Nat → Prop}
    (n : Named L arA stA.regs.val c.val stA.tags.val stA.terms.val)
    (res : ∀ r ∈ results.val, RL L arA r.val) (trm : ∀ t ∈ terms.val, t ∈ results.val)
    (gA : Grows ar arA)
    (lt : ∀ r x, RegHolds st' r x → x < ar'.nodes.val.length) : Grows arA ar' ∧ Cov L ar' st' := by
  obtain ⟨-, -, hst2, hvt, wi, ⟨v1, hv1, rfl⟩, wlen, wall, -, -, -, mr⟩ := run
  obtain ⟨ie, ve, -, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
  obtain ⟨fg, est3, -, -, hregs⟩ := wi
  have gr : Grows arA ar' := ⟨fg.1, fg.2.1⟩
  have em : st3.mem.val = c.val ++ FinishBarrier.memWrites ws.val := mr.mem
  have ef : st3.flags = ssa_sym.sym.NONE := by rw [est3]
  have et : st3.terms = v := by rw [est3]
  have eg : st3.tags = stA.tags := by rw [est3]
  have reg : ∀ e ∈ st3.regs.val, RL L ar' e.2.val := by
    intro e he
    rcases hregs _ _ ⟨e, he, rfl, rfl⟩ with ⟨⟨e0, he0, -, h0⟩, -⟩ | ⟨j, -, hj, -, ⟨hne, hy⟩ | ⟨-, hy⟩⟩
    · rw [← h0]
      exact (n.reg e0 he0).mono gr
    · rw [hy]
      exact (res _ ((wall j hj (by omega)).2.2 hne)).mono gr
    · intro T g no sm wf
      have no' := ovf_of_grows g no
      have hlt : e.2.val < ar'.nodes.val.length := lt _ _ ⟨e, he, rfl, rfl⟩
      have hle : arA.nodes.val.length ≤ e.2.val := by
        rcases hy with h | h
        · exact h
        · rw [no'] at h; cases h
      obtain ⟨f, hf⟩ := fg.2.2 no' _ hle _ (List.getElem?_eq_getElem hlt)
      exact rl_fresh (by rw [List.getElem?_eq_getElem hlt, hf]) T g no sm wf
  refine ⟨gr, fun x hx => ?_⟩
  rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, -⟩
  · exact reg e he
  · have he' : e ∈ c.val ++ FinishBarrier.memWrites ws.val := by rw [← em]; exact he
    rcases List.mem_append.mp he' with he' | he'
    · rcases hx with rfl | rfl
      · exact (n.mem e he').1.mono gr
      · exact (n.mem e he').2.mono gr
    · obtain ⟨-, ha, hv⟩ := mr.vals e he'
      rcases hx with rfl | rfl
      · exact (rl_ctxX (FinishBarrierRun.ctxXNode_of ha)).mono (grows_trans gA gr)
      · exact (res _ hv).mono gr
  · have he' : e ∈ stA.tags.val := by rw [← eg]; exact he
    exact (n.tag e he').mono gr
  · have he' : e ∈ st3.regs.val := by rw [← hv1]; exact he
    exact reg e he'
  · have ht' : t ∈ v.val := by rw [← et]; exact ht
    rw [hvt] at ht'
    rcases List.mem_append.mp ht' with h | h
    · exact (n.trm t h).mono gr
    · exact (res t (trm t h)).mono gr
  · exact absurd ef hne

/-- **After an accepted `Barrier` event no state node and no literal reaches a pending result.** -/
theorem pendFree_barrier (R : Reads) {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (ba : Below (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (rv : ResVal ps ar) (dj : ResDisj ps)
    (sia : InArena (ar2, st2)) (pf : PendFree ps ps.lits (ar, st)) : PendFree ps1 ps1.lits (ar2, st2) := by
  obtain ⟨vals, ar1, res, terms, hv, l1, trm, hf⟩ := BeamcProofs.CertCheck.TgtBarrier.tgtEvent_barrier h
  obtain ⟨hr, hb⟩ := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps h
  have hsub := BeamcProofs.CertCheck.WalkRecord.barrier_lits_sub R h
  -- this barrier is in the record
  have here : ∃ b ∈ ps1.bars.val, b.step = step := by
    cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R h with
    | same _ nb _ _ => exact absurd rfl (nb _ _ _ _)
    | lit _ _ _ _ nb _ _ _ _ _ _ => exact absurd rfl (nb _ _ _ _)
    | barrier _ _ _ _ _ _ _ _ h4 _ _ _ =>
      exact ⟨_, by rw [h4]; exact List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  have down : ∀ i, ¬ Pend ps i → ¬ Pend ps1 i := fun i hn hp => hn (hp.of_push hr hb)
  have g01 : Grows ar ar1 := ⟨l1.1, l1.2.1⟩
  have cv : Cov (fun i => ¬ Pend ps1 i) ar1 st := (pf.1.monoL down).mono g01
  have ba1 : Below (ar1, st) := by
    refine ⟨ba.1, fun r x hx => lt_of_lt_of_le (ba.2.1 r x hx) g01.1.length_le, ?_⟩
    rcases ba.2.2 with h | h
    · exact .inl h
    · exact .inr (lt_of_lt_of_le h g01.1.length_le)
  have hom1 : HomesInv arH (ar1, st) := ⟨hom.1, grows_trans hom.2 g01⟩
  -- the results
  have hres : ∀ r ∈ res.val, RL (fun i => ¬ Pend ps1 i) ar1 r.val := by
    intro x hx
    rcases l1.2.2.2 x hx with hin | hnew
    · rcases hv with h0 | ⟨e, hee, hes, rfl⟩
      · rw [h0] at hin; cases hin
      · rcases rv e hee x hin with ⟨k, hk⟩ | ⟨j, hj⟩
        · refine rl_val (BeamcProofs.CertCheck.AddSound.prefix_getElem? g01.1 hk) ?_
          rintro ⟨e', he', hn, w, hw, hwx⟩
          rw [hr] at he'
          obtain rfl : w = x := UScalar.eq_of_val_eq hwx
          have heq := dj e hee e' he' w hin hw
          subst heq
          obtain ⟨b, hb1, hb2⟩ := here
          exact hn b hb1 (hb2.trans hes.symm)
        · exact rl_fresh (BeamcProofs.CertCheck.AddSound.prefix_getElem? g01.1 hj)
    · intro T g no sm wf
      have no1 := ovf_of_grows g no
      obtain ⟨lo, hi⟩ := hnew no1
      obtain ⟨k, hk⟩ := l1.2.2.1 no1 _ _ lo (List.getElem?_eq_getElem hi)
      exact rl_fresh (by rw [List.getElem?_eq_getElem hi, hk]) T g no sm wf
  obtain ⟨stp, ws, c, arA, stA, st2', v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hf
      fun _ _ _ _ _ _ h => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R h ba.1
  have g1A := barrierGc_grows R run.2.1
  have nm := named_barrier R run.2.1 ba1 hom1 cv
  obtain ⟨gA2, cv2⟩ := cov_finish run nm
    (fun r hr => (hres r (by rwa [BeamcProofs.Ssa.deref_val] at hr)).mono g1A)
    (fun t ht => trm t (by rwa [BeamcProofs.Ssa.deref_val] at ht)) g1A sia.1.2.1
  exact ⟨cv2, fun p hp =>
    ((pf.2 p (hsub p hp)).mono (grows_trans g01 (grows_trans g1A gA2))).monoL down⟩

/-! ## On an accepted path -/

variable {World : Type}

/-- The paired results of a walk state's record: `Val` leaves, and of one barrier each. -/
theorem res_at (gcG : GcGrows) (R : Reads) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64}
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true) (no : y.1.overflow = false) :
    ResVal psT y.1 ∧ ResDisj psT := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, al, bar_cont, smf_allow, hsr, hal, hpr, htr, hsm, hbf, hbc, hsmf, hw⟩ := ht
  have g := walkRun_grow R gcG (barGrows gcG) hw (.inl hr)
  have nov : ar4.overflow = false := ovf_of_grows g no
  refine ⟨BeamcProofs.CertCheck.ResVal.resVal_run R gcG hw (.inl hr)
    (BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env rd lits bf br tr al) rfl hpr nov), ?_⟩
  unfold ResDisj
  rw [BeamcProofs.CertCheck.ResVal.walkRun_barRes hw]
  exact BeamcProofs.CertCheck.PairedVal.paired_results_disj hpr nov

/-- **`OpenPrem`'s `al` after any event**: the alive nodes are in the arena and none is pending. -/
private theorem postEv_empty (f : BeamcCore.Opt.ssa.SsaFunction)
    (ar2 : Arena) (st st2 : MState) (ev : certcheck_mach.Ev) :
    BeamcProofs.CertCheck.SrcMustFacts.postEv f (alloc.vec.Vec.deref (alloc.vec.Vec.new _))
      (alloc.vec.Vec.deref (alloc.vec.Vec.new _)) ar2 st st2 ev st2 := by
  have ⟨ts, hts⟩ : ∃ ts, certcheck_mach.path_check.ev_barrier_step ev = ok ts := by
    cases ev <;> exact ⟨_, rfl⟩
  refine ⟨ts, hts, ?_⟩
  unfold certcheck_mach.path_check.post_barrier_must_facts
  by_cases hc : (opt_verify.VALID != opt_verify.VALID) = true
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    by_cases hnone : ts = ssa_sym.sym.NONE
    · rw [ite_eq_left hnone]
    · rw [ite_eq_right hnone]
      by_cases hle : st2.epoch <= st.epoch
      · rw [ite_eq_left hle]
      · rw [ite_eq_right hle]
        unfold certcheck_mach.path_check.post_barrier_must_facts_loop
        rw [Aeneas.Std.loop.eq_1]
        simp [certcheck_mach.path_check.post_barrier_must_facts_loop.body]

theorem alive_event (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena}
    {w0 : Std.U64} {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar2 : Arena} {st st2 : MState} {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {ps' : certcheck_mach.path_check.P} (hi : Iter s choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (no : ar2.overflow = false)
    (al : AliveIn y.1 psT y.2.1.epoch) : AliveIn ar2 ps' st2.epoch := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hp := postEv_empty X.f ar2 st st2 ev
  have w := ((WalkRun.refl (f := X.f) (bar_cont := alloc.vec.Vec.deref (alloc.vec.Vec.new _))
    (ps0 := psT)).iter hi).event hte hp
  have g := walkRun_grow R gcG (barGrows gcG) w (.inl rfl)
  obtain ⟨rv, dj⟩ := res_at gcG R ht hr (ovf_of_grows g no)
  exact BeamcProofs.CertCheck.AliveStep.aliveIn_run R gcG w rfl no rv dj hr al

/-- **`OpenPrem`'s `pf` and `al` after a barrier** of an accepted path. -/
theorem open_barrier (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena}
    {w0 : Std.U64} {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar2 : Arena} {st st2 : MState} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    {ps' : certcheck_mach.path_check.P} (hi : Iter s choices y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (no : ar2.overflow = false)
    (sia : InArena (ar2, st2)) (ba : Below (y.1, y.2.1)) (pf : PendFree psT psT.lits (y.1, y.2.1))
    (al : AliveIn y.1 psT y.2.1.epoch) : PendFree ps' ps'.lits (ar2, st2) ∧ AliveIn ar2 ps' st2.epoch := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hp := postEv_empty X.f ar2 st st2 (.Barrier step op imm args)
  have g := walkRun_grow R gcG (barGrows gcG)
    (((WalkRun.refl (f := X.f) (bar_cont := alloc.vec.Vec.deref (alloc.vec.Vec.new _))
      (ps0 := psT)).iter hi).event hte hp) (.inl rfl)
  obtain ⟨rv, dj⟩ := res_at gcG R ht hr (ovf_of_grows g no)
  have ss := BeamcProofs.CertCheck.CallMove.stop_sstep R hi
  have g0 : Grows y.1 ar := ss.1.1
  have noA : ar.overflow = false :=
    ovf_of_grows (tgt_event_grow (barGrows gcG) hte) no
  obtain ⟨arH, hom⟩ := BeamcProofs.CertCheck.StartGrows.homesInv_tgtAt' R gcG ht (.inl hr)
  exact ⟨pendFree_barrier R hte (BeamcProofs.CertCheck.CovIter.below_of_sstep ss ba noA)
      (BeamcProofs.CertCheck.HomesSp.homesInv_step ss.1 hom) (rv.mono g0.1) dj sia
      (BeamcProofs.CertCheck.CallMove.pendFree_stop R hi ba pf),
    alive_event R gcG ht hi hte no al⟩

end BeamcProofs.CertCheck.PendBarrier
