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
    (ba : Below (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (c : Cov L ar st)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    Named L ar2 st2.regs.val carry.val st2.tags.val st2.terms.val := by
  obtain ⟨v, T, G, Z, Mv, Pa, C, rfl, ⟨-, hrec⟩, ch, -, -, hcar0, g12, hlen, hreg, hG, hT, -, -, cov, -⟩ := out
  have hcar := hcar0 rfl
  have c1 := (cov L (fun _ => ba) c).2
  have homes := fun no => BeamcProofs.CertCheck.HomesSp.homesSp_of_inv
    (BeamcProofs.CertCheck.HomesSp.homesInv_step ch.1 hom) no
  have g2 : Grows ar1 ar2 := ⟨g12.1, g12.2.1⟩
  have hreg_rl : ∀ e ∈ v.val, RL L ar2 e.2.val := by
    intro e he T' g no sm wf
    have no2 := ovf_of_grows g no
    obtain ⟨e0, he0, -, hok⟩ := BeamcProofs.CertCheck.WalkGcStep.regOK_of_mem hlen hreg he
    rcases hok with ⟨eq, -⟩ | hf
    · rw [eq]
      exact c1 _ (.inl (.inl ⟨e0, he0, rfl⟩)) T' (grows_trans g2 g) no sm wf
    · obtain ⟨-, k, hk⟩ := hf no2
      exact rl_fresh hk T' g no sm wf
  have hmem_rl : ∀ e ∈ carry.val, RL L ar2 e.1.val ∧ RL L ar2 e.2.2.val := by
    intro e he
    refine ⟨fun T' g no sm wf => ?_, fun T' g no sm wf => ?_⟩ <;>
      (have no1 := ovf_of_grows (grows_trans g2 g) no)
    · rcases hcar e he with hr | ⟨-, -, ⟨r, hr, hne, -⟩, -⟩ | hcx | ⟨-, ⟨-, hsp⟩, -⟩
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
    · rcases hcar e he with hr | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | hcx | ⟨-, -, -, -, hfr⟩
      · obtain ⟨e', he', eq, -⟩ := hr.2.2.1 no1
        rw [← eq]
        exact c1 _ (.inl (.inr (.inl ⟨e', he', .inr rfl⟩))) T' (grows_trans g2 g) no sm wf
      · exact rl_csr (hn no1) T' (grows_trans g2 g) no sm wf
      · obtain ⟨e', he', eq⟩ := hcx.2.2.2.1 no1
        rw [← eq]
        exact c1 _ (.inl (.inr (.inl ⟨e', he', .inr rfl⟩))) T' (grows_trans g2 g) no sm wf
      · obtain ⟨-, -, f, hf⟩ := hfr (ovf_of_grows g no)
        exact rl_fresh hf T' g no sm wf
  have hmv_rl : ∀ ep' w x, ep'.val = st1.epoch.val + 1 → (ep', w, x) ∈ Mv.val → RL L ar2 x.val := by
    intro ep' w x hep' hm T' g no sm wf
    have no2 := ovf_of_grows g no
    obtain ⟨-, nw, hMvEq, hnw⟩ := hrec
    have hmnw : (ep', w, x) ∈ nw := by
      rw [hMvEq] at hm
      rcases List.mem_append.mp hm with h0 | h1
      · have hle := hMv _ (by rw [← (BeamcProofs.CertCheck.TagsWalk.step_facts ch.1).2.1]; exact h0)
        have hep : st1.epoch.val = st.epoch.val := congrArg UScalar.val ch.1.2.2.2.2.1
        have hle' : ep'.val ≤ st.epoch.val := hle
        rw [hep] at hep'
        omega
      · exact h1
    rcases hnw _ hmnw with ⟨_, hne, j, hj1, hj2, he1, he2, -⟩ | ⟨-, hsq⟩
    · have hrk := hreg j hj1 hj2
      simp [BeamcProofs.CertCheck.ApplyGc.RegOK, he1, he2] at hrk
      rcases hrk.2 with ⟨heq, -⟩ | hfr
      · exact absurd heq.symm hne
      · obtain ⟨kf, hkf⟩ := (hfr no2).2
        exact rl_fresh hkf T' g no sm wf
    · obtain ⟨u, -, -, hcmem⟩ := hsq.2.2.2.2
      exact (hmem_rl _ hcmem).2 T' g no sm wf
  refine ⟨hreg_rl, hmem_rl, fun e he => ?_, fun t ht => ?_⟩
  · rcases hG e he with ⟨h0, -⟩ | ⟨ep', w, sz, hep', hm, -⟩
    · exact (c1 _ (.inl (.inr (.inr (.inl ⟨e, h0, rfl⟩))))).mono g2
    · exact hmv_rl ep' w e.1 hep' hm
  · rcases hT t ht with ⟨h0, -⟩ | ⟨ep', w, tag, sz, hep', hm, -⟩
    · exact (c1 _ (.inl (.inr (.inr (.inr (.inr ⟨t, h0, rfl⟩)))))).mono g2
    · exact hmv_rl ep' w t hep' hm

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
    (ba : Below (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (cv : Cov L ar st)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) :
    Named L ar1 st1.regs.val c.val st1.tags.val st1.terms.val := by
  rcases barrierGc_cases R h with ⟨_, _, _, _, out⟩ | ⟨hc0, rfl, rfl⟩
  · exact named_boundary out ba hom cv hMv
  · exact ⟨fun e he => cv _ (.inl (.inl ⟨e, he, rfl⟩)), fun e he =>
        ⟨cv _ (.inl (.inr (.inl ⟨e, hc0 e he, .inl rfl⟩))), cv _ (.inl (.inr (.inl ⟨e, hc0 e he, .inr rfl⟩)))⟩,
      fun e he => cv _ (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩)))),
      fun t ht => cv _ (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))⟩

set_option maxHeartbeats 2000000 in
/-- **The write loop puts nodes of its arena in the registers.** -/
theorem loop2_lt {ws : alloc.vec.Vec SegWrite} {ar0 ar2 : Arena} {st0 st3 : MState}
    (h : certcheck_mach.finish_barrier_loop2 ar0 st0 ws true 0#usize = ok (ar2, st3))
    (hs : BeamcProofs.CertCheck.RegFile.Sorted st0.regs.val)
    (h0 : ∀ r y, RegHolds st0 r y → y < ar0.nodes.val.length)
    (hw : ∀ j (hj : j < ws.val.length), ws.val[j].val ≠ ssa_sym.sym.NONE →
      ws.val[j].val.val < ar0.nodes.val.length) :
    ar2.overflow = false → ∀ r y, RegHolds st3 r y → y < ar2.nodes.val.length := by
  unfold certcheck_mach.finish_barrier_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Arena × MState × Usize) =>
      certcheck_mach.finish_barrier_loop2.body ws true x.1 x.2.1 x.2.2)
    (fun x => ar0.nodes.val <+: x.1.nodes.val ∧ BeamcProofs.CertCheck.RegFile.Sorted x.2.1.regs.val ∧
      (x.1.overflow = false → ∀ r y, RegHolds x.2.1 r y → y < x.1.nodes.val.length))
    (fun y => y.1.overflow = false → ∀ r x, RegHolds y.2 r x → x < y.1.nodes.val.length)
    ?_ ?_ _ _ ⟨List.prefix_refl _, hs, fun _ => h0⟩ h
  · rintro ⟨ar1, st1, j⟩ ⟨ar1', st1', j'⟩ ⟨pre, srt, bnd⟩ step
    dsimp only at pre srt bnd ⊢
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · obtain ⟨w, hiw, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hwl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hiw
      obtain ⟨⟨ar3, v⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨st4, hst, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j4, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have hval : ar1.nodes.val <+: ar3.nodes.val ∧ (ar1.overflow = true → ar3.overflow = true) ∧
          (ar3.overflow = false → v.val < ar3.nodes.val.length) := by
        split at hv
        · obtain ⟨⟨v1, ar5⟩, hfr, hv⟩ := (bind_eq_ok _ _ _).mp hv
          have e := Result.ok_injective hv
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨fpre, fov, fid⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hfr
          refine ⟨fpre, fov, fun hno => ?_⟩
          obtain ⟨-, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hfr hno
          rw [fid hno, hnodes]
          simp
        · rename_i hn
          have e := Result.ok_injective hv
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨List.prefix_refl _, id, fun _ => lt_of_lt_of_le (hw _ hwl hn) pre.length_le⟩
      obtain ⟨p13, o13, hlt⟩ := hval
      have old : ar3.overflow = false → ∀ r y, RegHolds st1 r y → y < ar3.nodes.val.length :=
        fun no r y hr => lt_of_lt_of_le (bnd (ovf_of_grows ⟨p13, o13⟩ no) r y hr) p13.length_le
      refine ⟨pre.trans p13, ?_⟩
      cases hloc : ws.val[j.val].loc with
      | Reg r =>
        rw [hloc] at hst
        dsimp only at hst
        obtain ⟨srt2, -, iff2⟩ := BeamcProofs.CertCheck.RegFile.reg_set_spec srt hst
        refine ⟨srt2, fun no r' y hr => ?_⟩
        rcases (iff2 r' y).mp hr with ⟨-, hy⟩ | ⟨-, hr1⟩
        · rw [hy]; exact hlt no
        · exact old no r' y hr1
      | Mem a wd =>
        rw [hloc] at hst
        dsimp only at hst
        have e := Result.ok_injective hst
        subst e
        exact ⟨srt, old⟩
      | Flags =>
        rw [hloc] at hst
        dsimp only at hst
        have e := Result.ok_injective hst
        subst e
        exact ⟨srt, old⟩
    · have e := Result.ok_injective step
      simp at e
  · rintro ⟨ar1, st1, j⟩ ⟨ar1', st1'⟩ ⟨-, -, bnd⟩ step
    dsimp only at bnd ⊢
    unfold certcheck_mach.finish_barrier_loop2.body at step
    dsimp only at step
    split at step
    · obtain ⟨w, hw, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar3, v⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨st4, hst, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j4, hj4, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp at e
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact bnd

/-- Registers after `barrier_gc_step` hold nodes of its arena (from `Below` alone). -/
theorem reg_lt_barrier (R : Reads) {ar ar1 : Arena} {st st1 : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1)) (ba : Below (ar, st))
    (no : ar1.overflow = false) : ∀ r y, RegHolds st1 r y → y < ar1.nodes.val.length := by
  intro r y ⟨e, he, _, hy⟩
  rw [← hy]
  rcases barrierGc_cases R h with ⟨_, _, _, _, out⟩ | ⟨-, rfl, rfl⟩
  · obtain ⟨v, T, G, Z, Mv, Pa, C, rfl, -, ch, -, -, -, g12, hlen, hreg, -, -, -, -, cov, -⟩ := out
    have no1 : _ = false := ovf_of_grows ⟨g12.1, g12.2.1⟩ no
    have b1 : Below (_, _) :=
      (cov (fun _ => True) (fun _ => ba) (fun _ _ _ _ _ _ _ _ _ _ => trivial)).1 no1
    obtain ⟨e0, he0, -, hok⟩ := BeamcProofs.CertCheck.WalkGcStep.regOK_of_mem hlen hreg he
    rcases hok with ⟨eq, -⟩ | hf
    · rw [eq]
      exact lt_of_lt_of_le (b1.2.1 _ _ ⟨e0, he0, rfl, rfl⟩) g12.1.length_le
    · obtain ⟨-, k, hk⟩ := hf no
      exact (List.getElem?_eq_some_iff.mp hk).1
  · exact ba.2.1 _ _ ⟨e, he, rfl, rfl⟩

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
    (memA : ∀ c0 ∈ stA.mem.val, RL L arA c0.2.2.val)
    (res : ∀ r ∈ results.val, RL L arA r.val) (trm : ∀ t ∈ terms.val, t ∈ results.val)
    (gA : Grows ar arA)
    (lt : ar'.overflow = false → ∀ r x, RegHolds st' r x → x < ar'.nodes.val.length) : Grows arA ar' ∧ Cov L ar' st' := by
  obtain ⟨-, -, hst2, hvt, wi, ⟨v1, hv1, rfl⟩, wlen, wall, -, -, -, mr⟩ := run
  obtain ⟨Tnk, hTnk, -, hne2⟩ := hst2
  obtain ⟨ie, ve, -, -, rfl⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne2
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
      have hlt : e.2.val < ar'.nodes.val.length := lt no' _ _ ⟨e, he, rfl, rfl⟩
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
    · rcases hTnk t h with ht0 | ⟨e0, he0, rfl⟩ | ⟨c0, hc0, rfl⟩
      · exact (n.trm t ht0).mono gr
      · exact (n.reg e0 he0).mono gr
      · exact (memA c0 hc0).mono gr
    · exact (res t (trm t h)).mono gr
  · exact absurd ef hne

/-- **After an accepted `Barrier` event no state node and no literal reaches a pending result.** -/
theorem pendFree_barrier (R : Reads) {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (ba : Below (ar, st)) {arH : Arena} (hom : HomesInv arH (ar, st)) (rv : ResVal ps ar) (dj : ResDisj ps)
    (sia : InArena (ar2, st2)) (pf : PendFree ps ps.lits (ar, st))
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val) : PendFree ps1 ps1.lits (ar2, st2) := by
  obtain ⟨vals, ar1, res, terms, ⟨hv, l1, trm, hf, -⟩, hrm⟩ :=
    BeamcProofs.CertCheck.EventBarrier.barParts_of_remap h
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
  obtain ⟨st1, hf, cs, rfl⟩ := hf
  obtain ⟨stp, ws, c, arA, stA, st2', v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hf
      fun _ _ _ _ _ _ h => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R h ba.1
  have g1A := barrierGc_grows R run.2.1
  have nm := named_barrier R run.2.1 ba1 hom1 cv hMv
  have memA : ∀ c0 ∈ stA.mem.val, RL (fun i => ¬ Pend ps1 i) arA c0.2.2.val := by
    rcases barrierGc_cases R run.2.1 with ⟨_, _, _, _, out⟩ | ⟨-, rfl, rfl⟩
    · obtain ⟨v0, T0, G0, Z0, Mv0, Pa0, C0, rfl, -, -, -, -, -, g12, -, -, -, -, -, -, cov0, -⟩ := out
      exact fun c0 hc0 => ((cov0 _ (fun _ => ba1) cv).2 _ (.inl (.inr (.inl ⟨c0, hc0, .inr rfl⟩)))).mono ⟨g12.1, g12.2.1⟩
    · exact fun c0 hc0 => cv _ (.inl (.inr (.inl ⟨c0, hc0, .inr rfl⟩)))
  have hresLt : ∀ r ∈ (alloc.vec.Vec.deref res).val, arA.overflow = false → r.val < arA.nodes.val.length := by
    intro x hx noA
    rw [BeamcProofs.Ssa.deref_val] at hx
    have no1 : ar1.overflow = false := ovf_of_grows g1A noA
    refine lt_of_lt_of_le ?_ g1A.1.length_le
    rcases l1.2.2.2 x hx with hin | hnew
    · rcases hv with h0 | ⟨e, hee, -, rfl⟩
      · rw [h0] at hin; cases hin
      · rcases rv e hee x hin with ⟨k, hk⟩ | ⟨j, hj⟩
        · exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 g01.1.length_le
        · exact lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 g01.1.length_le
    · exact (hnew no1).2
  have hltB : ar2.overflow = false → ∀ r x, RegHolds st1 r x → x < ar2.nodes.val.length := by
    intro noB
    obtain ⟨-, hg', hst2', -, wi', ⟨v1', hv1', rfl⟩, wlen', wall', hl2', srtA', -⟩ := run
    rcases hst2' with ⟨_, _, _, hne_eq⟩
    obtain ⟨ie', ve', -, -, est2'⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hne_eq
    obtain ⟨fg', -, -, -, -⟩ := wi'
    have noA := ovf_of_grows ⟨fg'.1, fg'.2.1⟩ noB
    intro r x hr
    rw [est2'] at hl2'
    exact loop2_lt hl2' srtA' (fun r y hry => reg_lt_barrier R hg' ba1 noA r y hry)
      (fun j hj hne => hresLt _ ((wall' j hj (by omega)).2.2 hne) noA) noB r x hr
  obtain ⟨gA2, cv2⟩ := cov_finish run nm memA
    (fun r hr => (hres r (by rwa [BeamcProofs.Ssa.deref_val] at hr)).mono g1A)
    (fun t ht => trm t ht) g1A hltB
  have hpwB : ∀ q ∈ ps1.src_proj_words.val, RL (fun i => ¬ Pend ps1 i) ar2 q.2.val := by
    intro q hq
    rw [hrm] at hq
    exact ((pf.2.2 q hq).mono (grows_trans g01 (grows_trans g1A gA2))).monoL down
  exact ⟨cv2, fun p hp =>
    ((pf.2.1 p (hsub p hp)).mono (grows_trans g01 (grows_trans g1A gA2))).monoL down,
    hpwB⟩

/-! ## On an accepted path -/

variable {World : Type}

/-- The paired results of a walk state's record: `Val` leaves, and of one barrier each. -/
theorem res_at (gcG : GcGrows) (R : Reads) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64}
    {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hr : y.2.2.2.2 = true) (no : y.1.overflow = false) :
    ResVal psT y.1 ∧ ResDisj psT := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := ht
  obtain ⟨p4s, o4s, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
  have g := walkRun_grow R gcG (barGrows gcG) hw (.inl hr)
  have nov4s : ar4s.overflow = false := ovf_of_grows g no
  have nov : ar4.overflow = false := ovf_of_grows ⟨p4s, o4s⟩ nov4s
  have h0 : ResVal ps0 ar4s := by
    intro e he v hv
    rw [hps0] at he
    rcases BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env rd lits bf br tr al) rfl hpr nov e he v hv with
      ⟨k, hk⟩ | ⟨j, hj⟩
    · exact .inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hk⟩
    · exact .inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hj⟩
  refine ⟨BeamcProofs.CertCheck.ResVal.resVal_run R gcG hw (.inl hr) h0, ?_⟩
  unfold ResDisj
  rw [BeamcProofs.CertCheck.ResVal.walkRun_barRes hw, hps0]
  exact BeamcProofs.CertCheck.PairedVal.paired_results_disj hpr nov

/-- **`OpenPrem`'s `al` after any event**: the alive nodes are in the arena and none is pending. -/
theorem alive_event (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena}
    {w0 : Std.U64} {i : Nat} {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar2 : Arena} {st st2 : MState} {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {ps' : certcheck_mach.path_check.P} (hi : Iter s choices y (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (no : ar2.overflow = false)
    (al : AliveIn y.1 psT y.2.1.epoch) : AliveIn ar2 ps' st2.epoch := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have gy := BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi
    (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)
  have gte := tgt_event_grow (barGrows gcG) hte
  have no_y : y.1.overflow = false := by
    cases h0 : y.1.overflow
    · rfl
    · exfalso; have := gte.2 (gy.2 h0); simp [no] at this
  obtain ⟨rv, dj⟩ := res_at gcG R ht hr no_y
  have he := BeamcProofs.CertCheck.WalkRecord.iter_evEp R hi
    (.inr (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte rfl)) (.inr ⟨.inl hr, rfl⟩)
  have al_ar : AliveIn ar psT y.2.1.epoch := fun alv ha x hx =>
    ⟨lt_of_lt_of_le (al alv ha x hx).1 gy.1.length_le, (al alv ha x hx).2⟩
  exact BeamcProofs.CertCheck.AliveStep.aliveIn_event R gcG.2 hte he (rv.mono gy.1) dj no al_ar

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
  have gy := BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi
    (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)
  have gte := tgt_event_grow (barGrows gcG) hte
  have no_y : y.1.overflow = false := by
    cases h0 : y.1.overflow
    · rfl
    · exfalso; have := gte.2 (gy.2 h0); simp [no] at this
  obtain ⟨rv, dj⟩ := res_at gcG R ht hr no_y
  have ss := BeamcProofs.CertCheck.CallMove.stop_sstep R hi
  have g0 : Grows y.1 ar := ss.1.1
  have noA : ar.overflow = false :=
    ovf_of_grows (tgt_event_grow (barGrows gcG) hte) no
  obtain ⟨arH, hom⟩ := BeamcProofs.CertCheck.StartGrows.homesInv_tgtAt' R gcG ht (.inl hr)
  exact ⟨pendFree_barrier R hte (BeamcProofs.CertCheck.CovIter.below_of_sstep ss ba noA)
      (BeamcProofs.CertCheck.HomesSp.homesInv_step ss.1 hom) (rv.mono g0.1) dj sia
      (BeamcProofs.CertCheck.CallMove.pendFree_stop R hi ba pf)
      (by rw [(BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).2.1, ss.1.2.2.2.2.1]
          exact (BeamcProofs.CertCheck.MovedRec.tgtAt_upTo R ht hr).1),
    alive_event R gcG ht hi hte no al⟩

end BeamcProofs.CertCheck.PendBarrier
