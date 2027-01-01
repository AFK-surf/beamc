import BeamcProofs.CertCheck.StartNodes
import BeamcProofs.CertCheck.StartReadsOf
import BeamcProofs.CertCheck.PendFreeStart
import BeamcProofs.CertCheck.SrcToNext
import BeamcProofs.CertCheck.SrcProjSound
import BeamcProofs.CertCheck.BarrierReady
import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.CertCheck.CutTrace
import BeamcProofs.CertCheck.SrcSteps

/-!
# `Inv` at index 0 with its `lift` proved (`CUT-P-START`; P1)

`StartLift.cohAtP_start` at the preamble's state (`StartNodes.startShape_of_startRun`) gives `inv0`'s
`lift`; `srcStartBlock_of` gives its `srcStartBlock` from `src_walk`'s own check. What is left of the `lift` is the run's: the memory prophecy of epoch 0 is the machine's memory at the
cut (`hma`; `MemAtProphecy.memAtOf_start`), and the call prophecy has a word for every paired result
(`pwAll`). `CmpProphecyAt` is not needed here: the start takes `cm` as it is, and evaluates the
arena's comparison nodes under it (`cmpInv_whole`).
-/

namespace BeamcProofs.CertCheck.CutWalk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Walk
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- The call prophecy `pw`, keyed by the source value, has a word for the value of every paired result
of every path of cut `c`. -/
def PairedWords (X : CutCtx World) (c : Nat) (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) : Prop :=
  ∀ (pi ci : Std.Usize) ar0 w0 (y : BeamcProofs.RouteB.Checker.Walk.WState) psT lits, ci.val = c →
    Accepted X pi ci ar0 w0 → TgtAt X pi ci ar0 w0 0 y psT lits →
    ∀ v (k : Std.U32), BeamcProofs.CertCheck.PendPin.Pend psT v → y.1.nodes.val[v]? = some (.Val k) →
      ∃ w, (pw pi ar0 w0).word k.val = some w

/-- **`inv0`'s `lift`**, from the run's prophecies. -/
theorem startLift_of {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {σt : BeamcProofs.Sim.MachEv.State World}
    -- the start's epoch opens with the machine's memory and the entry view (`StartSide.mem`)
    (hma : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits → (ma pi ar0 w0).Opens y.2.1.epoch.val σt.m.mem pin.view)
    (pwAll : PairedWords X c pw) :
    StartLiftOb X entryCsr pin c cm ma pw σt := by
  intro pi ci ar0 w0 y psT lits w1 ar3 st stM env rd ar4 br bf tr sp ar4s st2s ps0 al
    hci hacc ht hpc hpx hsr hal hpr htr hsm hbf hsps hasp hps0eq fa pf Zn E ρ φ hco hcsr hsp hctx hsy evw hvw
  have words := pwAll pi ci ar0 w0 y psT lits hci hacc ht
  have hm := hma pi ci ar0 w0 y psT lits hci hacc ht
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1', ar3', st', stM', env', rd', ar4', br', bf', tr', sp', ar4s', st2s', ps0', al', smf0, q0,
    hsr', hal', hpr', htr', hsm', hbf', hsps', hasp', hsmf0, hw⟩ := ht
  obtain ⟨rfl, rfl, -⟩ := WalkRun.zero hw rfl
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := startRun_det hsr hsr'
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hsm] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hsps] at hsps'; obtain rfl := Result.ok_injective hsps'
  rw [hps0eq] at hasp
  rw [hasp] at hasp'
  have easp := Result.ok_injective hasp'
  simp only [Prod.mk.injEq] at easp
  obtain ⟨rfl, rfl, -⟩ := easp
  obtain ⟨p4s, o4s, ⟨_, _, _, hst2s⟩, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
  have no4 : ar4.overflow = false := fa.2.2.1
  have vals := BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env' rd' lits bf br tr al')
    rfl hpr no4
  have sh := BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr (paired_results_grow hpr) no4
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  have hstM_ep : stM.epoch = st'.epoch := by
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
  have hbelow := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_below hsm
  have shM : BeamcProofs.CertCheck.StartLift.StartShape ar4 stM lits := by
    refine ⟨by rw [hmf]; exact sh.flags, by rw [hmf]; exact sh.epoch,
      by rw [hmf]; exact sh.facts, by rw [hmf]; exact sh.room,
      by rw [hmf]; exact sh.ctx_slots, ?_, sh.lits⟩
    intro x hx
    apply sh.named x
    rw [hmf] at hx
    rcases hx with hx | hf
    · rcases hx with hr | hm | ⟨e, he, rfl⟩ | her | ht
      · exact .inl (.inl hr)
      · exact .inl (.inr (.inl hm))
      · rcases hbelow.2.1 e he with h | ⟨htm, _⟩
        · exact .inl (.inr (.inr (.inl ⟨e, h, rfl⟩)))
        · exact .inl (.inr (.inr (.inr (.inr ⟨e.1, htm, rfl⟩))))
      · exact .inl (.inr (.inr (.inr (.inl her))))
      · exact .inl (.inr (.inr (.inr (.inr ht))))
    · exact .inr hf
  simp only at hm
  rw [hst2s, hstM_ep, sh.epoch] at hm
  exact BeamcProofs.CertCheck.StartLift.cohAtP_start
    (P := fun E' => WalkEnv entryCsr pin.sp pin.ctx X.syms E' ∧ E'.view = E.view)
    (fun E1 E2 a h => ⟨frameStable_walkEnv entryCsr pin.sp pin.ctx X.syms E1 E2 a h.1, a.2.1.trans h.2⟩)
    (cm pi ar0 w0) (ma pi ar0 w0) _ (pw pi ar0 w0).word hco fa shM pf
    (fun v ⟨e, he, _, u, hu, hv⟩ => by
      rw [hps0eq] at he
      rcases vals e he u hu with ⟨k, hk⟩ | ⟨j, hj⟩
      · exact .inl ⟨k, hv ▸ hk⟩
      · exact .inr ⟨j, hv ▸ hj⟩)
    (fun v k hv hk => by
      apply words v k
      · obtain ⟨e, he, hne, u, hu, hve⟩ := hv
        exact ⟨e, by rw [hps0]; rw [hps0eq] at he; exact he, by rw [hps0]; rw [hps0eq] at hne; exact hne, u, hu, hve⟩
      · exact BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hk)
    (evw ▸ hm)
    (fun k wa wb _ => by rw [hsy.2.1]; rfl) (evw ▸ hvw) ⟨⟨⟨hcsr, hsp, hctx⟩, hsy⟩, rfl⟩

/-- `src_walk` starts at the start cut's src block, or refuses (`CC_FORMAT`; R3 #1707). -/
theorem src_walk_start {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ps : certcheck_mach.path_check.P} {w : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps' : certcheck_mach.path_check.P} {w' : Std.U64}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (fo, ar', ps', w'))
    (good : ∀ c, fo = .Bad c → c = opt_verify.VALID) {b : Std.U32}
    (hb : pc.f_blocks.val[0]? = some b) :
    ∃ p, cert.cut.cuts.val[ci.val]? = some p ∧ b = p.2 := by
  have ne : certcheck.CC_FORMAT ≠ opt_verify.VALID := by
    unfold opt_verify.VALID certcheck.CC_FORMAT; decide
  unfold certcheck_mach.path_check.src_walk at h
  dsimp only at h
  split at h
  · ok_inj h; exact absurd (good _ h.1.symm) ne
  split at h
  · ok_inj h; exact absurd (good _ h.1.symm) ne
  obtain ⟨⟨g0, start⟩, hc, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, hce⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hc
  obtain ⟨e, he, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hee : e = false := by
    unfold alloc.vec.Vec.is_empty at he
    have := Result.ok_injective he
    rw [← this]
    cases hl : pc.f_blocks.val with
    | nil => rw [hl] at hb; simp at hb
    | cons x xs => simp [hl]
  subst hee
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i3, hi3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨h0, e3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
  have eb : b = i3 := by
    have : pc.f_blocks.val[0]? = some i3 := by
      rw [e3]; exact List.getElem?_eq_getElem h0
    rw [hb] at this; exact Option.some.inj this
  split at h
  · ok_inj h; exact absurd (good _ h.1.symm) ne
  · rename_i hs
    exact ⟨(g0, start), by rw [hce]; exact List.getElem?_eq_getElem hlt, by
      rw [eb]; exact UScalar.eq_of_val_eq (by simpa using hs)⟩

/-- **`srcStartBlock`**: an accepted path's src walk starts at its cut's src block. -/
theorem srcStartBlock_of {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hacc : Accepted X pi ci ar0 w0) (b : Std.U32)
    (hb : X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some b) : b.val = cutBlock X ci.val := by
  obtain ⟨_, _, _, _, _, fo, _, _, _, _, hwalk, good, _⟩ := src_walk_of_accepted hacc
  obtain ⟨p, hp, e⟩ := src_walk_start hwalk good hb
  simp [cutBlock, hp, e]

/-- `alias_lookup` preserves any function that agrees on all pairs in `al`. -/
private theorem alias_lookup_eq {α : Type} {val : Nat → α} {al : Slice (Std.U32 × Std.U32)} {u v : Std.U32}
    (h : certcheck_mach.path_check.alias_lookup al u = ok v)
    (hall : ∀ p ∈ al.val, val p.1.val = val p.2.val) :
    val u.val = val v.val := by
  rcases BeamcProofs.CertCheck.SrcProjSound.alias_lookup_mem h with rfl | hmem
  · rfl
  · exact hall (u, v) hmem

/-- Upgrade `NodeFacts ar4s st2s vn` from `cohAtP_apply_src_projs_start` to any `vn'` that agrees
with `vn` on `st.terms`: every tag/size fact pushed by `apply_src_projs` at start is either on an
element of `st.terms` or on a fresh `WordNode` (`¬ isValueNode`). -/
private theorem nodeFacts_of_start_tags
    {ar4 ar4s : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2s : certcheck_mach.MState}
    {ps0 psT : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin' : Nat → Option (BitVec 64)} {view : BeamcProofs.Sim.HeapView}
    (hasp : certcheck_mach.path_check.apply_src_projs ar4 st ps0 ssa_sym.sym.NONE = ok (ar4s, st2s, psT))
    (hov : ar4s.overflow = false)
    (hTagsIn : ∀ e ∈ st.tags.val, e.1 ∈ st.terms.val)
    (hSizesIn : ∀ e ∈ st.sizes.val, e.1 ∈ st.terms.val)
    (hpw0 : ps0.src_proj_words.val = [])
    (htIn0 : ∀ t ∈ st.terms.val, t.val < ar4.nodes.val.length)
    (hnf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar4s st2s vn)
    (hpw : ∀ (t : Std.U32) (p : Std.U32 × Std.U32), p ∈ psT.src_proj_words.val → p.2 = t →
      WordNode ar4s t.val ∧ ∃ w x, npin' t.val = some w ∧
        BeamcProofs.Sim.LaneRepr view .Term w x ∧
        BeamcProofs.CertCheck.FactDefs.ObjFacts st2s t x) :
    ∀ vn', (∀ t ∈ st.terms.val, vn' t.val = vn t.val) →
      BeamcProofs.CertCheck.FactDefs.NodeFacts ar4s st2s vn' := by
  obtain ⟨-, -, -, htg, hsz, -⟩ :=
    BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts hasp hov htIn0
      (fun q hq => by rw [hpw0] at hq; cases hq)
  have word_not_val : ∀ t : Std.U32, WordNode ar4s t.val →
      ((wArena ar4s)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = false := by
    rintro t (⟨k, hk⟩ | ⟨a, e, hk⟩) <;>
    simp [wArena, hk, BeamcProofs.SsaSym.W.isValueNode, ofExtractedLeaf, decodeLeaf, ofExtracted]
  intro vn' hag
  refine ⟨hnf.tagsIn, hnf.sizesIn, hnf.sizesPos, fun t v hv hvn' => ⟨?_, ?_⟩⟩
  · intro e he het
    subst het
    rcases htg e he with h0 | ⟨_, _, _, _, ⟨ht, _⟩ | ⟨q, hq, _⟩ | ⟨q, hq, _, hqt⟩⟩
    · exact (hnf.val e.1 v hv (by rw [← hag e.1 (hTagsIn e h0)]; exact hvn')).1 e he rfl
    · exact (hnf.val e.1 v hv (by rw [← hag e.1 ht]; exact hvn')).1 e he rfl
    · rw [hpw0] at hq; cases hq
    · have hw := (hpw e.1 q hq hqt).1
      rw [word_not_val e.1 hw] at hv; cases hv

  · intro e he het
    subst het
    rcases hsz e he with h0 | ⟨_, _, _, _, _, ⟨ht, _⟩ | ⟨q, hq, _⟩ | ⟨q, hq, _, hqt⟩⟩
    · exact (hnf.val e.1 v hv (by rw [← hag e.1 (hSizesIn e h0)]; exact hvn')).2 e he rfl
    · exact (hnf.val e.1 v hv (by rw [← hag e.1 ht]; exact hvn')).2 e he rfl
    · rw [hpw0] at hq; cases hq
    · have hw := (hpw e.1 q hq hqt).1
      rw [word_not_val e.1 hw] at hv; cases hv

/-- Any `Ev.Barrier` emitted by `next_event` has `step ≠ ssa_sym.sym.NONE`
(`next_event_loop.body` checks `cur.step = NONE` before returning any non-`Bad` event). -/
private def badNextBar : ControlFlow (BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
    certcheck_mach.Cursor × certcheck_mach.Ev × Bool)
    (certcheck_mach.Ev × BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
      certcheck_mach.Cursor) → Prop
  | .cont (_, _, _, .Barrier s0 _ _ _, _) => s0 = ssa_sym.sym.NONE
  | .done (.Barrier s0 _ _ _, _, _, _) => s0 = ssa_sym.sym.NONE
  | _ => False

set_option maxHeartbeats 800000 in
private theorem next_event_step_avoid {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (st1 : certcheck_mach.MState)
    (cur1 : certcheck_mach.Cursor) (ev1 : certcheck_mach.Ev) (run1 : Bool)
    (hx : ∀ s0 o0 i0 a0, ev1 = .Barrier s0 o0 i0 a0 → s0 ≠ ssa_sym.sym.NONE) :
    Avoid badNextBar
      (certcheck_mach.next_event_loop.body s choices ar1 st1 cur1 ev1 run1) := by
  have hleaf_bad : ∀ a b c d e, Avoid badNextBar
      (ok (ControlFlow.cont (a, b, c, certcheck_mach.Ev.Bad d, e))) :=
    fun _ _ _ _ _ => avoid_ok id
  have hleaf_ev1 : ∀ a b c e, Avoid badNextBar
      (ok (ControlFlow.cont (a, b, c, ev1, e))) :=
    fun _ _ _ _ => avoid_ok (by cases ev1 <;> first | exact id | exact hx _ _ _ _ rfl)
  have hleaf_end : ∀ a b c d e f, Avoid badNextBar
      (ok (ControlFlow.cont (a, b, c, certcheck_mach.Ev.End d e, f))) :=
    fun _ _ _ _ _ _ => avoid_ok id
  have hleaf_br : ∀ a b c d e f g, Avoid badNextBar
      (ok (ControlFlow.cont (a, b, c, certcheck_mach.Ev.Branch d e f, g))) :=
    fun _ _ _ _ _ _ _ => avoid_ok id
  have hleaf_gc : ∀ a b c d e, Avoid badNextBar
      (ok (ControlFlow.cont (a, b, c, certcheck_mach.Ev.Gc d, e))) :=
    fun _ _ _ _ _ => avoid_ok id
  have hleaf_fl : ∀ a b c d e f g, Avoid badNextBar
      (ok (ControlFlow.cont (a, b, c, certcheck_mach.Ev.Fails d e f, g))) :=
    fun _ _ _ _ _ _ _ => avoid_ok id
  unfold certcheck_mach.next_event_loop.body
  cases run1
  · simp only [Bool.false_eq_true, ite_false]
    exact avoid_ok (by cases ev1 <;> first | exact id | exact hx _ _ _ _ rfl)
  · refine avoid_ite_true rfl ?_
    by_cases hnone : cur1.step = ssa_sym.sym.NONE
    · rw [ite_eq_left hnone]; exact hleaf_bad _ _ _ _ _
    · rw [ite_eq_right hnone]
      have hleaf_bar : ∀ a b c o imm' args' e, Avoid badNextBar
          (ok (ControlFlow.cont (a, b, c, certcheck_mach.Ev.Barrier cur1.step o imm' args', e))) :=
        fun _ _ _ _ _ _ _ => avoid_ok hnone
      refine avoid_bind fun _ => ?_
      dsimp only
      refine avoid_ite (hleaf_bad _ _ _ _ _) ?_
      refine avoid_bind fun _ => ?_
      refine avoid_bind fun stp => ?_
      cases stp.kind with
      | Float =>
        refine avoid_ite ?_ ?_
        · refine avoid_bind fun _ => avoid_ite (hleaf_bad _ _ _ _ _) ?_
          refine avoid_bind fun _ => avoid_bind fun _ => avoid_ite (hleaf_bad _ _ _ _ _) ?_
          refine avoid_bind fun _ => avoid_bind fun _ => avoid_bind fun _ => ?_
          refine avoid_bind fun _ => avoid_ite (hleaf_bad _ _ _ _ _) ?_
          refine avoid_ite ?_ ?_
          · exact avoid_ite (hleaf_fl _ _ _ _ _ _ _) (hleaf_fl _ _ _ _ _ _ _)
          · refine avoid_bind fun _ => avoid_ite ?_ (hleaf_bad _ _ _ _ _)
            exact avoid_ite (hleaf_fl _ _ _ _ _ _ _) (hleaf_fl _ _ _ _ _ _ _)
        · refine avoid_bind fun _ => avoid_ite (hleaf_ev1 _ _ _ _) (hleaf_bad _ _ _ _ _)
      | Stutter =>
        refine avoid_bind fun _ => avoid_ite (hleaf_ev1 _ _ _ _) (hleaf_bad _ _ _ _ _)
      | Barrier op' imm' args' a' =>
        refine avoid_bind fun _ => avoid_ite ?_ ?_
        · refine avoid_bind fun _ => avoid_bind fun _ => avoid_ite (hleaf_bad _ _ _ _ _) ?_
          refine avoid_bind fun _ => avoid_ite ?_ (hleaf_bad _ _ _ _ _)
          refine avoid_bind fun _ => avoid_ite ?_ (hleaf_bad _ _ _ _ _)
          refine avoid_bind fun _ => avoid_bind fun _ => avoid_bind fun _ => ?_
          exact hleaf_gc _ _ _ _ _
        · refine avoid_bind fun _ => avoid_bind fun _ => avoid_ite (hleaf_bad _ _ _ _ _) ?_
          refine avoid_bind fun _ => avoid_ite (hleaf_bad _ _ _ _ _) ?_
          refine avoid_bind fun _ => hleaf_bar _ _ _ _ _ _ _
      | Gc sp roots kept room =>
        refine avoid_bind fun _ => avoid_ite (hleaf_gc _ _ _ _ _) (hleaf_bad _ _ _ _ _)
      | Branch cond th el =>
        refine avoid_bind fun _ => avoid_ite (hleaf_bad _ _ _ _ _) ?_
        refine avoid_bind fun _ => avoid_bind fun _ => avoid_ite (hleaf_bad _ _ _ _ _) ?_
        refine avoid_bind fun _ => avoid_bind fun _ => avoid_bind fun _ => ?_
        refine avoid_bind fun _ => avoid_ite (hleaf_bad _ _ _ _ _) ?_
        refine avoid_bind fun _ => avoid_ite (hleaf_br _ _ _ _ _ _ _) (hleaf_br _ _ _ _ _ _ _)
      | Join =>
        refine avoid_bind fun _ => avoid_ite (hleaf_ev1 _ _ _ _) (hleaf_bad _ _ _ _ _)
      | End =>
        refine avoid_bind fun o => ?_
        cases o with
        | none => exact hleaf_bad _ _ _ _ _
        | some e =>
          refine avoid_bind fun ⟨o1, ar1', st1'⟩ => ?_
          cases o1 with
          | none => exact hleaf_bad _ _ _ _ _
          | some r =>
            refine avoid_bind fun _ => avoid_ite (hleaf_bad _ _ _ _ _) (hleaf_end _ _ _ _ _ _)

theorem next_event_barrier_ne_none {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {step op : Std.U32} {imm : alloc.vec.Vec Std.U64} {args : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.next_event ar s st choices cur = ok (ev, ar', st', cur'))
    (hev : ev = .Barrier step op imm args) :
    step ≠ ssa_sym.sym.NONE := by
  unfold certcheck_mach.next_event certcheck_mach.next_event_loop at h
  have hinv := BeamcProofs.Opt.Escape.loop_success _
    (fun r => ∀ s0 o0 i0 a0, r.2.2.2.1 = .Barrier s0 o0 i0 a0 → s0 ≠ ssa_sym.sym.NONE)
    (fun r => ∀ s0 o0 i0 a0, r.1 = .Barrier s0 o0 i0 a0 → s0 ≠ ssa_sym.sym.NONE)
    (fun x x' hx stp => by
      obtain ⟨ar1, st1, cur1, ev1, run1⟩ := x
      have hnb := next_event_step_avoid ar1 st1 cur1 ev1 run1 hx (ControlFlow.cont x') stp
      intro s0 o0 i0 a0 hev1 heq
      obtain ⟨a, b, c, d, e⟩ := x'
      dsimp only at hev1
      rw [hev1] at hnb
      exact hnb heq)
    (fun x r hx stp => by
      obtain ⟨ar1, st1, cur1, ev1, run1⟩ := x
      have hnb := next_event_step_avoid ar1 st1 cur1 ev1 run1 hx (ControlFlow.done r) stp
      intro s0 o0 i0 a0 hev1 heq
      obtain ⟨a, b, c, d⟩ := r
      dsimp only at hev1
      rw [hev1] at hnb
      exact hnb heq)
    _ _ (fun _ _ _ _ hh => by cases hh) h
  exact hinv step op imm args hev

set_option maxHeartbeats 1000000 in
/-- `tgt_event` preserves `∀ bar ∈ ps.bars.val, bar.step ≠ ssa_sym.sym.NONE` whenever a `Barrier`
event has `step ≠ ssa_sym.sym.NONE`, regardless of whether the returned code is `VALID`. -/
theorem tgtEvent_bars_ne_none {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {c2 : Std.U8} {e2 : Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((c2, e2), ar2, st2, ps1, cur2))
    (h0 : ∀ bar ∈ ps.bars.val, bar.step ≠ ssa_sym.sym.NONE)
    (hev : ∀ step op imm args, ev = .Barrier step op imm args → step ≠ ssa_sym.sym.NONE) :
    ∀ bar ∈ ps1.bars.val, bar.step ≠ ssa_sym.sym.NONE := by
  by_cases hc : c2 = opt_verify.VALID
  · subst hc
    cases e2 with
    | none =>
      intro bar hb
      rcases BeamcProofs.CertCheck.BarStepOnce.tgtEvent_bars h bar hb with h1 | ⟨step, op, imm, args, heq, hst⟩
      · exact h0 bar h1
      · rw [hst]; exact hev step op imm args heq
    | some e =>
      obtain ⟨_, _, _, _, _, rfl, _⟩ := tgt_event_some h
      exact h0
  · let bad : (Std.U8 × Option opt_verify.seg.SegEnd) × BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState × certcheck_mach.path_check.P × certcheck_mach.Cursor → Prop :=
      fun y => y.1.1 ≠ opt_verify.VALID ∧ ∃ bar ∈ y.2.2.2.1.bars.val, bar.step = ssa_sym.sym.NONE
    have av : Avoid bad
        (certcheck_mach.path_check.tgt_event ar seg st ps cur ev) := by
      cases ev with
      | Barrier step op imm args =>
        intro y hy ⟨hyc, bar, hb, heq⟩
        unfold certcheck_mach.path_check.tgt_event at hy
        simp only at hy
        peel_bind hy
        peel_bind hy
        peel_bind hy
        peel_bind hy as r0 with hr0
        obtain ⟨hb0, -⟩ := BeamcProofs.CertCheck.EventBarrier.loop0_ps hr0
        change (Std.bind _ _) = _ at hy
        peel_bind hy
        change (Std.bind _ _) = _ at hy
        peel_bind hy
        change (Std.bind _ _) = _ at hy
        peel_bind hy
        change (Std.bind _ _) = _ at hy
        peel_bind hy
        change (ite _ _ _) = _ at hy
        rw [ite_eq_iff] at hy
        rcases hy with ⟨-, hy⟩ | ⟨-, hy⟩
        · peel_bind hy
          peel_bind hy
          peel_bind hy
          peel_bind hy
          peel_bind hy
          split at hy
          · peel_bind hy; peel_bind hy; peel_bind hy; peel_bind hy
            ok_inj hy; subst hy; exact hyc rfl
          · try peel_bind hy
            try peel_bind hy
            try peel_bind hy
            try peel_bind hy
            ok_inj hy; subst hy; exact hyc rfl
        · ok_inj hy; subst hy
          change bar ∈ r0.2.2.2.2.2.1.val at hb
          rw [hb0] at hb
          exact h0 bar hb heq
      | Branch _ _ _ =>
        unfold certcheck_mach.path_check.tgt_event; simp only
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        exact avoid_ok (by
          rintro ⟨-, bar, hb, heq⟩; exact h0 bar hb heq)
      | Fails _ _ _ =>
        unfold certcheck_mach.path_check.tgt_event; simp only
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_ite
        · exact avoid_ok (by
            rintro ⟨-, bar, hb, heq⟩; exact h0 bar hb heq)
        · exact avoid_ok (by
            rintro ⟨-, bar, hb, heq⟩; exact h0 bar hb heq)
      | Gc _ =>
        unfold certcheck_mach.path_check.tgt_event; simp only
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        apply avoid_bind; intro _
        exact avoid_ok (by
          rintro ⟨-, bar, hb, heq⟩; exact h0 bar hb heq)
      | End _ _ =>
        unfold certcheck_mach.path_check.tgt_event
        exact avoid_ok (by simp [bad])
      | Bad _ =>
        unfold certcheck_mach.path_check.tgt_event
        exact avoid_ok (by
          rintro ⟨-, bar, hb, heq⟩; exact h0 bar hb heq)
    intro bar hb heq
    exact av _ h ⟨hc, bar, hb, heq⟩

/-- Every barrier pushed during `path_loop1` has `step ≠ ssa_sym.sym.NONE`. -/
private theorem walkRun_bars_ne_none_aux
    {seg : opt_verify.seg.Segment} {ch : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : SmfState} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : SmfState}
    (h0ev : ∀ s0 o0 i0 a0, x0.2.2.2.1 = .Barrier s0 o0 i0 a0 → s0 ≠ ssa_sym.sym.NONE)
    (h : WalkRun seg ch cfg x0 ps0 q0 n y ps q)
    (h0 : ∀ bar ∈ ps0.bars.val, bar.step ≠ ssa_sym.sym.NONE) :
    (∀ s0 o0 i0 a0, y.2.2.2.1 = .Barrier s0 o0 i0 a0 → s0 ≠ ssa_sym.sym.NONE) ∧
    (∀ bar ∈ ps.bars.val, bar.step ≠ ssa_sym.sym.NONE) := by
  induction h with
  | refl => exact ⟨h0ev, h0⟩
  | @iter _ y' z' _ _ _ hi ih =>
    refine ⟨?_, ih.2⟩
    rcases y' with ⟨ar1, st1, cur1, ev1, run1⟩
    rcases z' with ⟨a, b, c, d, e⟩
    have hnb := next_event_step_avoid ar1 st1 cur1 ev1 run1 ih.1
      (ControlFlow.cont (a, b, c, d, e)) hi
    intro s0 o0 i0 a0 hev1 heq
    dsimp only at hev1
    rw [hev1] at hnb
    exact hnb heq
  | @event _ ar st cur ev ps1 _ _ _ _ _ _ _ _ ht _ ih =>
    exact ⟨(fun _ _ _ _ hh => by cases hh), tgtEvent_bars_ne_none ht ih.2 ih.1⟩

theorem walkRun_bars_ne_none
    {seg : opt_verify.seg.Segment} {ch : Slice Std.U32} {cfg : SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {q0 : SmfState} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} {q : SmfState}
    (h0ev : ∀ s0 o0 i0 a0, x0.2.2.2.1 = .Barrier s0 o0 i0 a0 → s0 ≠ ssa_sym.sym.NONE)
    (h : WalkRun seg ch cfg x0 ps0 q0 n y ps q)
    (h0 : ∀ bar ∈ ps0.bars.val, bar.step ≠ ssa_sym.sym.NONE) :
    ∀ bar ∈ ps.bars.val, bar.step ≠ ssa_sym.sym.NONE :=
  (walkRun_bars_ne_none_aux h0ev h h0).2

/-- `apply_src_projs` preserves `ps.bars`. -/
theorem apply_src_projs_bars {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P} {at_ : Std.U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar', st', ps')) :
    ps'.bars = ps.bars := by
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  rfl

/-- `src_walk` preserves `ps.bars` and every pair it consumes names a barrier in `ps.bars`. -/
theorem walk_paired_bars {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {x xe : WSt}
    (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e)
    (hbars0 : ∀ bar ∈ x.2.1.bars.val, bar.step ≠ ssa_sym.sym.NONE)
    (hp0 : ∀ i < x.2.1.next_pair.val, ∃ q b,
      px.pairs.val[i]? = some q ∧ x.2.1.bars.val[i]? = some b ∧ q.1 = b.step)
    (he0 : x.2.1.next_bar.val = x.2.1.next_pair.val) :
    (∀ bar ∈ xe.2.1.bars.val, bar.step ≠ ssa_sym.sym.NONE) ∧
    (∀ i < xe.2.1.next_pair.val, ∃ q b,
      px.pairs.val[i]? = some q ∧ xe.2.1.bars.val[i]? = some b ∧ q.1 = b.step) := by
  have src_row_bars : ∀ {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
      {b k : Std.Usize} {tk : Bool} {w w' : Std.U64} {o : certcheck_mach.path_check.RowOut},
      certcheck_mach.path_check.src_row ar f px ps b k tk w = ok (o, ar', ps', w') →
      (∀ e, o ≠ .Bad e) → ps'.bars = ps.bars := by
    intro ar ar' ps ps' b k tk w w' o hr hno
    cases o with
    | Bad e => exact absurd rfl (hno e)
    | Next =>
      cases tk
      · exact congrArg (·.1.1.1) (BeamcProofs.SsaSym.Ext.src_row_pair hr).1
      · exact absurd hr BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    | Left t a =>
      cases tk
      · exact absurd hr BeamcProofs.SsaSym.Ext.src_row_not_left
      · rcases BeamcProofs.SsaSym.Ext.src_taken_keep hr with h | ⟨-, -, hh⟩
        · exact congrArg (·.1.1.1) (congrArg (·.2.2) h)
        · exact congrArg (·.1.1.1) hh
  have term_inv : ∀ {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
      {b : Std.Usize} {arm : Std.U32} {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut}
      {sb : BeamcCore.Opt.ssa.SsaBlock},
      certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w') →
      f.blocks.val[b.val]? = some sb → (∀ e, o ≠ .Bad e) →
      ps'.bars = ps.bars ∧
      (ps.next_bar.val = ps.next_pair.val →
        (∀ i < ps.next_pair.val, ∃ q bb,
          px.pairs.val[i]? = some q ∧ ps.bars.val[i]? = some bb ∧ q.1 = bb.step) →
        ps'.next_bar.val = ps'.next_pair.val ∧
        (∀ i < ps'.next_pair.val, ∃ q bb,
          px.pairs.val[i]? = some q ∧ ps'.bars.val[i]? = some bb ∧ q.1 = bb.step)) := by
    intro ar ar' ps ps' b arm w w' o sb ht hsb hno
    rcases BeamcProofs.SsaSym.Ext.src_term_pair ht hsb hno with kp | ⟨c1, c2, hh, ⟨ts, rfl⟩, hbif⟩
    · refine ⟨congrArg (·.2.2.1.1.1) kp, fun he hp => ?_⟩
      have hnp : ps'.next_pair = ps.next_pair := congrArg (·.1) kp
      have hnb : ps'.next_bar = ps.next_bar := congrArg (·.2.1) kp
      have hbr : ps'.bars = ps.bars := congrArg (·.2.2.1.1.1) kp
      refine ⟨by rw [hnb, hnp]; exact he, fun i hi => ?_⟩
      rw [hnp] at hi; rw [hbr]; exact hp i hi
    · obtain ⟨ar1, _, _, _, _, _, hpb, -⟩ := BeamcProofs.SsaSym.Ext.src_term_left ht hsb hbif
      obtain ⟨bar, hb, hq, -⟩ := pair_barrier_pairs hpb
      have hbr : ps'.bars = ps.bars := congrArg (·.1.1.1) hh
      refine ⟨hbr, fun he hp => ⟨by omega, fun i hi => ?_⟩⟩
      rw [hbr]
      by_cases hin : i = ps.next_pair.val
      · subst hin; exact ⟨_, bar, hq, by rw [← he]; exact hb, rfl⟩
      · exact hp i (by omega)
  have step_inv : ∀ u v : WSt, ContStep (walkBody f px pc) u v →
      (∀ e, v.2.2.2.1 ≠ .Bad e) →
      (v.2.1.bars = u.2.1.bars) ∧
      (u.2.1.next_bar.val = u.2.1.next_pair.val →
        (∀ i < u.2.1.next_pair.val, ∃ q b,
          px.pairs.val[i]? = some q ∧ u.2.1.bars.val[i]? = some b ∧ q.1 = b.step) →
        v.2.1.next_bar.val = v.2.1.next_pair.val ∧
        (∀ i < v.2.1.next_pair.val, ∃ q b,
          px.pairs.val[i]? = some q ∧ v.2.1.bars.val[i]? = some b ∧ q.1 = b.step)) := by
    intro u v hs hnb
    obtain ⟨ar, ps, w, out, bi, going⟩ := u
    obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
    simp only at hnb ⊢
    obtain ⟨bu, ps2, ⟨_, arm, sb, fr, _, arR, psR, wR, left, k1, _, _, hsb, _, -, chR, _, tl⟩,
      after⟩ := src_block_spec hblk hnb
    have nbR : ∀ e, left ≠ some (.Bad e) := by
      intro e he
      rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
      · rw [he] at hl; exact hnb e (Option.some.inj hl).symm
      · rw [he] at hl; cases hl
    have rows_inv : ∀ {a b : BState},
        Relation.ReflTransGen (ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs))) a b →
        a.2.2.2.2 = none → (∀ e, b.2.2.2.2 ≠ some (.Bad e)) →
        b.2.1.bars = a.2.1.bars ∧
        (a.2.1.next_bar.val = a.2.1.next_pair.val →
          (∀ i < a.2.1.next_pair.val, ∃ q bb,
            px.pairs.val[i]? = some q ∧ a.2.1.bars.val[i]? = some bb ∧ q.1 = bb.step) →
          b.2.1.next_bar.val = b.2.1.next_pair.val ∧
          (∀ i < b.2.1.next_pair.val, ∃ q bb,
            px.pairs.val[i]? = some q ∧ b.2.1.bars.val[i]? = some bb ∧ q.1 = bb.step)) := by
      intro a b hch
      induction hch with
      | refl => intro _ _; exact ⟨rfl, fun he hp => ⟨he, hp⟩⟩
      | @tail m n hmn' hstep ih =>
        intro ha hbn
        obtain ⟨am, pm, wm, km, lm⟩ := m
        obtain ⟨-, hl, takes, ro, ar', ps', w', left', st', k', -, hrow, hleft, -, -, rfl⟩ :=
          blk_cont hstep
        subst hl
        have h1 := ih ha (by intro e; simp)
        have hnor : ∀ e, ro ≠ .Bad e := by
          intro e he; subst he
          simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
          exact hbn e hleft.symm
        have hbr := src_row_bars hrow hnor
        refine ⟨hbr.trans h1.1, fun he hp => ?_⟩
        obtain ⟨hem, hpm⟩ := h1.2 he hp
        cases ro with
        | Bad e => exact absurd rfl (hnor e)
        | Next =>
          cases takes with
          | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
          | false =>
            rcases (BeamcProofs.SsaSym.Ext.src_row_pair hrow).2 with ⟨c1, c2⟩ | ⟨c1, c2⟩
            · exact ⟨by rw [c2, c1]; exact hem, fun i hi => by rw [c1] at hi; rw [hbr]; exact hpm i hi⟩
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbr'⟩ :=
                BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply hrow (fun e => by rw [e] at c1; omega)
              have hpair : ∃ bar, pm.bars.val[pm.next_bar.val]? = some bar ∧
                  px.pairs.val[pm.next_pair.val]? = some (bar.step, pm.step) := by
                rcases hbr' with ⟨-, _, _, _, -, hbar⟩ | ⟨_, _, _, _, _, _, -, -, -, -, hcb⟩
                · rcases hbar with hbn | hbo
                  · obtain ⟨-, _, _, _, _, _, _, _, _, hpb, -⟩ := hbn
                    obtain ⟨bar, hb, hq, -⟩ := pair_barrier_pairs hpb; exact ⟨bar, hb, hq⟩
                  · obtain ⟨-, _, _, _, _, _, _, _, hpb, -⟩ := hbo
                    obtain ⟨bar, hb, hq, -⟩ := pair_barrier_pairs hpb; exact ⟨bar, hb, hq⟩
                · obtain ⟨ts, ss, bar, hq, hb, rfl, rfl, -⟩ :=
                    BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_meta hcb
                  exact ⟨bar, hb, hq⟩
              obtain ⟨bar, hb, hq⟩ := hpair
              refine ⟨by rw [c2, c1, hem], fun i hi => ?_⟩
              rw [hbr]
              by_cases hin : i = pm.next_pair.val
              · subst hin; exact ⟨_, bar, hq, by rw [← hem]; exact hb, rfl⟩
              · rw [c1] at hi; exact hpm i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hin)
        | Left t a =>
          cases takes with
          | false => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_not_left
          | true =>
            rcases BeamcProofs.SsaSym.Ext.src_taken_keep hrow with hk | ⟨c1, c2, hh⟩
            · have e1 : ps'.next_pair = pm.next_pair := congrArg (·.1) hk
              have e2 : ps'.next_bar = pm.next_bar := congrArg (·.2.1) hk
              exact ⟨by rw [e2, e1]; exact hem, fun i hi => by rw [e1] at hi; rw [hbr]; exact hpm i hi⟩
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tk', -⟩ :=
                BeamcProofs.SsaSym.Ext.src_row_taken hrow
              have hpair : ∃ bar, pm.bars.val[pm.next_bar.val]? = some bar ∧
                  px.pairs.val[pm.next_pair.val]? = some (bar.step, pm.step) := by
                rcases tk' with tk' | tk' | tk'
                · obtain ⟨-, _, _, _, _, -, hnd, -, -, -, _, -, rfl⟩ := tk'
                  obtain ⟨_, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd; dsimp only at c1; omega
                · obtain ⟨-, _, _, _, _, _, _, _, _, hpb, -⟩ := tk'
                  obtain ⟨bar, hb, hq, -⟩ := pair_barrier_pairs hpb; exact ⟨bar, hb, hq⟩
                · obtain ⟨-, -, _, _, _, _, _, -, hpb, -⟩ := tk'
                  obtain ⟨bar, hb, hq, -⟩ := pair_barrier_pairs hpb; exact ⟨bar, hb, hq⟩
              obtain ⟨bar, hb, hq⟩ := hpair
              have eb : _ := congrArg (·.1.1.1) hh
              dsimp only [BeamcProofs.SsaSym.Ext.RowHeld] at eb
              refine ⟨by dsimp only; rw [c2, c1, hem], fun i hi => ?_⟩
              dsimp only at hi ⊢
              rw [eb]
              by_cases hin : i = pm.next_pair.val
              · subst hin; exact ⟨_, bar, hq, by rw [← hem]; exact hb, rfl⟩
              · rw [c1] at hi; exact hpm i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hin)
    have hR := rows_inv chR rfl nbR
    have hT : ps2.bars = psR.bars ∧
        (psR.next_bar.val = psR.next_pair.val →
          (∀ i < psR.next_pair.val, ∃ q bb,
            px.pairs.val[i]? = some q ∧ psR.bars.val[i]? = some bb ∧ q.1 = bb.step) →
          ps2.next_bar.val = ps2.next_pair.val ∧
          (∀ i < ps2.next_pair.val, ∃ q bb,
            px.pairs.val[i]? = some q ∧ ps2.bars.val[i]? = some bb ∧ q.1 = bb.step)) := by
      rcases tl with ⟨-, -, rfl, -⟩ | ⟨hl, -, ps3, _, ⟨_, -, ht⟩, -, rfl⟩
      · exact ⟨rfl, fun he hp => ⟨he, hp⟩⟩
      · obtain ⟨hb3, hinv3⟩ := term_inv ht hsb hnb
        exact ⟨hb3, hinv3⟩
    have hA : ps1.bars = ps2.bars ∧
        (ps2.next_bar.val = ps2.next_pair.val →
          (∀ i < ps2.next_pair.val, ∃ q bb,
            px.pairs.val[i]? = some q ∧ ps2.bars.val[i]? = some bb ∧ q.1 = bb.step) →
          ps1.next_bar.val = ps1.next_pair.val ∧
          (∀ i < ps1.next_pair.val, ∃ q bb,
            px.pairs.val[i]? = some q ∧ ps1.bars.val[i]? = some bb ∧ q.1 = bb.step)) := by
      rcases after with ⟨_, _, -, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
      · have hh := BeamcProofs.SsaSym.Ext.bind_params_held hbp
        have hp1 := bind_params_pair hbp
        have hb1 := bind_params_bar hbp
        have hbr : ps1.bars = ps2.bars := congrArg (·.1.1.1) hh
        exact ⟨hbr, fun he hp => ⟨by rw [hb1, hp1]; exact he, fun i hi => by
          rw [hp1] at hi; rw [hbr]; exact hp i hi⟩⟩
      · exact ⟨rfl, fun he hp => ⟨he, hp⟩⟩
      · exact ⟨rfl, fun he hp => ⟨he, hp⟩⟩
    exact ⟨(hA.1.trans hT.1).trans hR.1, fun he hp =>
      let ⟨heR, hpR⟩ := hR.2 he hp
      let ⟨he2, hp2⟩ := hT.2 heR hpR
      hA.2 he2 hp2⟩
  suffices aux : ∀ {y : WSt}, Relation.ReflTransGen (ContStep (walkBody f px pc)) x y →
      Relation.ReflTransGen (ContStep (walkBody f px pc)) y xe →
      (∀ bar ∈ y.2.1.bars.val, bar.step ≠ ssa_sym.sym.NONE) ∧
      y.2.1.next_bar.val = y.2.1.next_pair.val ∧
      (∀ i < y.2.1.next_pair.val, ∃ q b,
        px.pairs.val[i]? = some q ∧ y.2.1.bars.val[i]? = some b ∧ q.1 = b.step) by
    obtain ⟨h1, -, h3⟩ := aux ch .refl
    exact ⟨h1, h3⟩
  intro y hch
  induction hch with
  | refl => intro _; exact ⟨hbars0, he0, hp0⟩
  | @tail u v _ hs ih =>
    intro rest
    obtain ⟨hb1, he1, hp1⟩ := ih (.head hs rest)
    obtain ⟨hbeq, hinv⟩ := step_inv u v hs (step_nb hs rest nb)
    obtain ⟨he2, hp2⟩ := hinv he1 hp1
    exact ⟨by rw [hbeq]; exact hb1, he2, hp2⟩

/-- Every pair in an accepted path's `PathExt.pairs` has `pr.1 ≠ ssa_sym.sym.NONE`. -/
theorem pairs_ne_none_of_accepted {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    (hA : Accepted X pi ci ar0 w0) :
    ∀ (hpx : pi.val < X.cert.paths.val.length) (pr : Std.U32 × Std.U32),
      pr ∈ X.cert.paths.val[pi.val].pairs.val → pr.1 ≠ ssa_sym.sym.NONE := by
  intro hpx pr hpr
  obtain ⟨hpc, hpx', arS0, psS0, wS0, fo, arE, psE, wE, hss, hwalk, hbad, hall⟩ := src_walk_of_accepted hA
  have hne := src_walk_nv hwalk
  have hnb : ∀ e, fo ≠ .Bad e := fun e he => hne (hbad e he ▸ he)
  obtain ⟨-, hnp⟩ := hall hnb
  have hbars0 : ∀ bar ∈ psS0.bars.val, bar.step ≠ ssa_sym.sym.NONE := by
    unfold SrcStart at hss
    obtain ⟨hpc0, hpx0, hs0, w1, ar3, st, stM, env, rd, lits, ar4, br, bf, tr, sp, ar4s, st2s, ps0,
      ar5, st3, ps, cur, tend, mem, ar6, st4, heap, st5, heap0, st0, st6, room, al,
      hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, ⟨smf0, -, hlp1⟩, hmem, hheap, hnew, hh0, hroom, harEq, hpsEq⟩ := hss
    have hb0 : ∀ bar ∈ ps0.bars.val, bar.step ≠ ssa_sym.sym.NONE := by
      rw [apply_src_projs_bars hasp]
      simp [startP]
    rw [hpsEq]
    change ∀ bar ∈ ps.bars.val, bar.step ≠ ssa_sym.sym.NONE
    obtain ⟨_, _, _, qE, -, hw⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hlp1
    exact walkRun_bars_ne_none (fun _ _ _ _ hh => by cases hh) hw hb0
  by_cases hemp : X.cert.cut.paths.val[pi.val].f_blocks.val = []
  · have hpsEq := src_walk_empty_ps hwalk hemp
    obtain ⟨-, hnp0, -⟩ := srcStart_zero hss
    rw [hpsEq] at hnp
    have hlen : X.cert.paths.val[pi.val].pairs.val.length = 0 := by
      have := congrArg UScalar.val hnp
      rw [hnp0] at this
      simpa [alloc.vec.Vec.len] using this.symm
    obtain ⟨i, hi, -⟩ := List.getElem_of_mem hpr
    omega
  · obtain ⟨bi, going, hch, -⟩ := src_walk_trace hwalk hnb hemp
    obtain ⟨-, hnp0, hnb0⟩ := srcStart_zero hss
    obtain ⟨hbE, hpE⟩ := walk_paired_bars hch hnb hbars0
      (fun i hi => by rw [hnp0] at hi; omega)
      (by rw [hnp0, hnb0])
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hpr
    have hi' : i < psE.next_pair.val := by
      have := congrArg UScalar.val hnp
      change psE.next_pair.val = X.cert.paths.val[pi.val].pairs.val.length at this
      omega
    obtain ⟨q, b, hq, hb, hst⟩ := hpE i hi'
    rw [List.getElem?_eq_getElem hi] at hq
    cases hq
    have hbm : b ∈ psE.bars.val := List.mem_of_getElem? hb
    rw [hget] at hst
    rw [hst]
    exact hbE b hbm

/-- Discharge `SrcProjsStartOb`'s conclusion from `ApplySrcProjs.cohAtP_apply_src_projs_start`
and `nodeFacts_of_start_tags`, given a step-indexed source value map `valOfStep` agreeing with
`E'.valNode` on `st.terms` at step 0 and validating every `NONE`-tagged projection in `sp` along
the strictly increasing row sequence `rows`. -/
private theorem srcProjsStartOb_of_valOf {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {σt : BeamcProofs.Sim.MachEv.State World}
    {ar4 ar4s : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2s : certcheck_mach.MState}
    {ps0 psT : certcheck_mach.path_check.P} {sp : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    {lits : certcheck_word.Lits} {Zn : BeamcProofs.CertCheck.Region.Zones} {E' : WEnv}
    {npin : Nat → Option (BitVec 64)}
    {valOfStep : Nat → Nat → Option BeamcProofs.Spec.FullVal}
    {rows : List Nat}
    (hasp : certcheck_mach.path_check.apply_src_projs ar4 st ps0 ssa_sym.sym.NONE = ok (ar4s, st2s, psT))
    (hspEq : ps0.src_projs = sp)
    (nf0 : BeamcProofs.CertCheck.FactDefs.NodeFacts ar4 st E'.valNode)
    (hTagsIn : ∀ e ∈ st.tags.val, e.1 ∈ st.terms.val)
    (hSizesIn : ∀ e ∈ st.sizes.val, e.1 ∈ st.terms.val)
    (hpw0 : ps0.src_proj_words.val = [])
    (fa4 : BeamcProofs.CertCheck.Walk.Facts ar4) (fa4s : BeamcProofs.CertCheck.Walk.Facts ar4s)
    (hco : BeamcProofs.CertCheck.Walk.CohAtP (fun E'' =>
      BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E'' ∧ E''.view = E'.view)
      Zn (Reads.ofState σt.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma
      E'.valNode npin lits (ar4, st))
    (hviewZ : ∀ a x, E'.view.stable a = some x → Zn.heap a 8)
    (hfin : ∀ a x, E'.view.stable a = some x → a + 8 ≤ 2 ^ 64)
    (hHasMem : ∃ M, ma st.epoch.val = some M)
    (hMem : ∀ M a x, ma st.epoch.val = some M →
      E'.view.stable a = some x →
      M.read64 a = BitVec.ofNat 64 x.toNat)
    (hVal : ∀ w v x, w ∈ st.terms.val → ar4.nodes.val[w.val]? = some (.Val v) →
      E'.valNode w.val = some (.Term, x) → valOfStep 0 v.val = some x)
    (hTermTy : ∀ t ∈ st.terms.val, ((wArena ar4)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ∀ ty x, E'.valNode t.val = some (ty, x) → ty = .Term)
    (hTerms0 : ∀ t ∈ st.terms.val, ((wArena ar4)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true)
    (hTermsIn : ∀ t ∈ st.terms.val, t.val < ar4.nodes.val.length)
    (hLen : (sp.val.filter (fun p => p.at == ssa_sym.sym.NONE)).length = rows.length)
    (hPw : rows.Pairwise (· < ·))
    (hStep : ∀ (idx : Nat) (h1 : idx < rows.length) p,
      (sp.val.filter (fun p => p.at == ssa_sym.sym.NONE))[idx]? = some p →
      ∀ x, valOfStep rows[idx] p.obj.val = some x →
        ∃ y, BeamcProofs.CertCheck.ApplySrcProjs.ProjShape p x y ∧ valOfStep (rows[idx] + 1) p.dst.val = some y)
    (hFrame : ∀ (idx : Nat) (h1 : idx < rows.length) p,
      (sp.val.filter (fun p => p.at == ssa_sym.sym.NONE))[idx]? = some p →
      ∀ (v : Nat), v ≠ p.dst.val → valOfStep (rows[idx] + 1) v = valOfStep rows[idx] v)
    (hGap : ∀ k1 k2, k1 ≤ k2 → (∀ r ∈ rows, ¬ (k1 ≤ r ∧ r < k2)) →
      ∀ v, valOfStep k2 v = valOfStep k1 v) :
    ∃ npin' : Nat → Option (BitVec 64),
      (∀ i w, npin i = some w → npin' i = some w) ∧
      BeamcProofs.CertCheck.Walk.CohAtP (fun E'' =>
        BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E'' ∧ E''.view = E'.view)
        Zn (Reads.ofState σt.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma
        E'.valNode npin' lits (ar4s, st2s) ∧
      (∀ vn', (∀ t ∈ st.terms.val, vn' t.val = E'.valNode t.val) →
        BeamcProofs.CertCheck.FactDefs.NodeFacts ar4s st2s vn') ∧
      (∀ (t : Std.U32) (p : Std.U32 × Std.U32), p ∈ psT.src_proj_words.val → p.2 = t →
        WordNode ar4s t.val ∧ ∃ w x, npin' t.val = some w ∧
          BeamcProofs.Sim.LaneRepr E'.view .Term w x ∧
          BeamcProofs.CertCheck.FactDefs.ObjFacts st2s t x) := by
  obtain ⟨ba0, bm0, rb0, lb0, E0, ρ0, φ0, hc0, opq0, cv0, lt0, ll0, vw0, ci0,
    ecm0, ema0, evn0, pn0, hPE0⟩ := hco
  have hviewLe : E'.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) := by
    rw [← hPE0.2]; exact vw0
  have hcoV : BeamcProofs.CertCheck.Walk.CohAtP (fun E'' =>
      BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E'' ∧ E''.view = E'.view)
      Zn (Reads.ofState σt.m) E'.view cm ma E'.valNode npin lits (ar4, st) :=
    ⟨ba0, bm0, rb0, lb0, E0, ρ0, φ0, hc0, opq0, cv0, lt0, ll0,
      by rw [hPE0.2]; exact .refl E'.view, ci0, ecm0, ema0, evn0, pn0, hPE0⟩
  have hzone : ∀ a x, E'.view.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn.heap a 8 :=
    fun a x hx => ⟨hfin a x hx, hviewZ a x hx⟩
  obtain ⟨npin', hmono, hco', hnf, hpw⟩ :=
    BeamcProofs.CertCheck.ApplySrcProjs.cohAtP_apply_src_projs_start
      (P := fun E'' => BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E'' ∧ E''.view = E'.view)
      (fun E1 E2 a h => ⟨frameStable_walkEnv entryCsr pin.sp pin.ctx X.syms E1 E2 a h.1, a.2.1.trans h.2⟩)
      hasp hcoV fa4s nf0
      (fun e he => hTerms0 e.1 (hTagsIn e he))
      (fun e he => hTerms0 e.1 (hSizesIn e he))
      hpw0 hzone hMem hHasMem hVal hTermTy hTerms0
      (by rwa [hspEq]) hPw (by rwa [hspEq]) (by rwa [hspEq]) hGap
  exact ⟨npin', hmono, BeamcProofs.CertCheck.Walk.CohAtP.viewMono hviewLe hco',
    nodeFacts_of_start_tags hasp fa4s.2.2.1 hTagsIn hSizesIn hpw0 hTermsIn hnf hpw, hpw⟩

/-- Unfold a private definition of `Opt/Extracted/CoreToFullSsa.lean` in a hypothesis. -/
local elab "unfold_c2f " helper:ident " at " h:ident : tactic => do
  let declaration := Lean.mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (Lean.Name.append `BeamcProofs.Opt.Extracted.CoreToFullSsa helper.getId.eraseMacroScopes)
  Lean.Elab.Tactic.unfoldLocalDecl declaration (← Lean.Elab.Tactic.getFVarId h)

private theorem safeFrom_next_local {S : Type} {step : BeamcProofs.Opt.FullPassSound.StepFn S}
    {s t : S} {tr : BeamcProofs.Spec.Trace}
    (hs : BeamcProofs.Top.SafeFrom step s) (hn : step s = .next tr t) :
    BeamcProofs.Top.SafeFrom step t := by
  intro n trace u seg
  exact hs (n + 1) (tr ++ trace) u (.cons (BeamcProofs.Top.resumeStep_next hn) seg)

/-- A pure `row_closes_proj = ok false` instruction steps deterministically to `k + 1`,
preserving every register other than its destination, and projecting exact tuple/cons values
for `TupleGet`/`ConsHead`/`ConsTail`. -/
private theorem pure_instr_step {X : CutCtx World} {b k : Nat} {blk : BeamcCore.Opt.ssa.SsaBlock}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {σ : State World}
    (rows : BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some blk)
    (hk : blk.instrs.val[k]? = some ins)
    (hpure : certcheck_mach.path_check.row_closes_proj ins = ok false)
    (hmod : σ.currentModule = X.m)
    (hpc : σ.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + k)
    (hsafe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) :
    ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      σ'.currentModule = X.m ∧
      σ'.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + (k + 1) ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' ∧
      match ins with
      | .TupleGet dst tuple idx =>
        ∃ (es : List BeamcProofs.Spec.FullVal) (hlt : idx.val < es.length),
          σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry tuple) = some (.tuple es) ∧
          σ'.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst) = some es[idx.val] ∧
          ∀ r, r ≠ BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst → σ'.frame.regs r = σ.frame.regs r
      | .ConsHead dst list =>
        ∃ hd tl, σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry list) = some (.cons hd tl) ∧
          σ'.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst) = some hd ∧
          ∀ r, r ≠ BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst → σ'.frame.regs r = σ.frame.regs r
      | .ConsTail dst list =>
        ∃ hd tl, σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry list) = some (.cons hd tl) ∧
          σ'.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst) = some tl ∧
          ∀ r, r ≠ BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst → σ'.frame.regs r = σ.frame.regs r
      | .ConstSmall dst _ | .ConstAtom dst _ | .ConstNil dst | .ConstFloatBits dst _
      | .ConstLiteral dst _ | .BoxI64 dst _ | .CmpEq dst _ _ | .CmpLt dst _ _
      | .MakeTuple dst _ _ | .MakeCons dst _ _ | .MakeFun dst _ _ =>
        ∀ r, r ≠ BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst → σ'.frame.regs r = σ.frame.regs r
      | .Line _ => ∀ r, σ'.frame.regs r = σ.frame.regs r
      | _ => True := by
  have hpure_c := BeamcProofs.CertCheck.SrcProjSound.row_closes_proj_false_pure hpure
  have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe 0 [] σ (.nil _)
  have step_prim1 : ∀ (op : BeamcProofs.Spec.Prim) (args : List FullSsa.Operand) (dst : BeamcCore.Opt.ssa.ValId),
      (X.code.blocks X.m)[BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + k]? =
        some (.prim ⟨op, args, [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst], none⟩) →
      (∀ vs exc proc tr, op.eval X.runtime X.m σ.process vs ≠ .failed exc proc tr) →
      ∃ tr σ', FullSsa.step X.runtime X.code σ = .next tr σ' ∧
        σ'.currentModule = X.m ∧
        σ'.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + (k + 1) ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' ∧
        ∀ r, r ≠ BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst → σ'.frame.regs r = σ.frame.regs r := by
    intro op args dst hcode hnf
    simp only [FullSsa.step, hmod, hpc, hcode, FullSsa.exec, FullSsa.execPrim] at hns
    cases hread : args.mapM (FullSsa.Operand.read σ.frame.regs) with
    | none => simp [hread] at hns
    | some vs =>
      cases heval : op.eval X.runtime X.m σ.process vs with
      | malformed => simp [hread, heval] at hns
      | failed exc proc tr => exact absurd heval (hnf vs exc proc tr)
      | values defs proc tr =>
        cases hbind : FullSsa.bindResults σ.frame.regs [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst] defs with
        | none => simp [hread, heval, hbind] at hns
        | some regs' =>
          have hstep : FullSsa.step X.runtime X.code σ =
              .next tr ({ σ with process := proc }.advance.withRegs regs') := by
            simp [FullSsa.step, hmod, hpc, hcode, FullSsa.exec, FullSsa.execPrim, hread, heval, hbind]
          refine ⟨tr, { σ with process := proc }.advance.withRegs regs', hstep,
            hmod, by simp only [State.withRegs, State.advance, State.atPc, hpc]; omega,
            safeFrom_next_local hsafe hstep, ?_⟩
          intro r hr
          simp only [State.withRegs, State.advance]
          unfold FullSsa.bindResults at hbind
          split at hbind
          · simp only [Option.some.injEq] at hbind
            cases defs with
            | nil => cases ‹1 = 0›
            | cons d ds =>
              cases ds with
              | nil =>
                rw [← hbind]
                simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
                  RegFile.write]
                exact ite_eq_right hr.symm
              | cons _ _ => simp at ‹1 = _›
          · cases hbind
  obtain ⟨blk', rws, hb', hbe, hcode_all⟩ := rows
  rw [hb] at hb'; cases hb'
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k ins hk
  have hcode := hcode_all k rw' hrw
  cases ins with
  | TupleGet dst tuple idx =>
    obtain ⟨es, hreg, hlt, -, -⟩ :=
      BeamcProofs.CertCheck.SrcProj.tupleGet_safe_of_row X.runtime X.code X.names
        ⟨blk, rws, hb, hbe, hcode_all⟩ hb hk ⟨hmod, hpc⟩ hsafe
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    unfold_c2f operation at lowered; dsimp only at lowered
    cases lowered
    have hstep : FullSsa.step X.runtime X.code σ =
        .next [] (σ.advance.withRegs (σ.frame.regs.write
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst) es[idx.val])) := by
      simp [FullSsa.step, hmod, hpc, hcode, FullSsa.exec, FullSsa.execPrim,
        FullSsa.Operand.read, BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, hreg,
        BeamcProofs.Spec.Prim.eval, hlt, FullSsa.bindResults, List.getElem?_eq_getElem hlt]
    refine ⟨[], _, hstep, hmod, by simp [State.withRegs, State.advance, State.atPc, hpc]; omega,
      safeFrom_next_local hsafe hstep, es, hlt, hreg, ?_, ?_⟩
    · simp [State.withRegs, State.advance, RegFile.write]
    · intro r hr; simp [State.withRegs, State.advance, RegFile.write, hr.symm]
  | ConsHead dst list =>
    obtain ⟨hd, tl, hreg, -⟩ :=
      BeamcProofs.CertCheck.SrcProj.consHead_safe_of_row X.runtime X.code X.names
        ⟨blk, rws, hb, hbe, hcode_all⟩ hb hk ⟨hmod, hpc⟩ hsafe
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    unfold_c2f operation at lowered; dsimp only at lowered
    cases lowered
    have hstep : FullSsa.step X.runtime X.code σ =
        .next [] (σ.advance.withRegs (σ.frame.regs.write
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst) hd)) := by
      simp [FullSsa.step, hmod, hpc, hcode, FullSsa.exec, FullSsa.execPrim,
        FullSsa.Operand.read, BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, hreg,
        BeamcProofs.Spec.Prim.eval, FullSsa.bindResults]
    refine ⟨[], _, hstep, hmod, by simp [State.withRegs, State.advance, State.atPc, hpc]; omega,
      safeFrom_next_local hsafe hstep, hd, tl, hreg, ?_, ?_⟩
    · simp [State.withRegs, State.advance, RegFile.write]
    · intro r hr; simp [State.withRegs, State.advance, RegFile.write, hr.symm]
  | ConsTail dst list =>
    obtain ⟨hd, tl, hreg, -⟩ :=
      BeamcProofs.CertCheck.SrcProj.consTail_safe_of_row X.runtime X.code X.names
        ⟨blk, rws, hb, hbe, hcode_all⟩ hb hk ⟨hmod, hpc⟩ hsafe
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    unfold_c2f operation at lowered; dsimp only at lowered
    cases lowered
    have hstep : FullSsa.step X.runtime X.code σ =
        .next [] (σ.advance.withRegs (σ.frame.regs.write
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst) tl)) := by
      simp [FullSsa.step, hmod, hpc, hcode, FullSsa.exec, FullSsa.execPrim,
        FullSsa.Operand.read, BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, hreg,
        BeamcProofs.Spec.Prim.eval, FullSsa.bindResults]
    refine ⟨[], _, hstep, hmod, by simp [State.withRegs, State.advance, State.atPc, hpc]; omega,
      safeFrom_next_local hsafe hstep, hd, tl, hreg, ?_, ?_⟩
    · simp [State.withRegs, State.advance, RegFile.write]
    · intro r hr; simp [State.withRegs, State.advance, RegFile.write, hr.symm]
  | Line _ =>
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    cases lowered
    have hstep : FullSsa.step X.runtime X.code σ = .next [] σ.advance := by
      simp [FullSsa.step, hmod, hpc, hcode, FullSsa.exec, FullSsa.execPrim,
        FullSsa.Operand.read, BeamcProofs.Spec.Prim.eval, FullSsa.bindResults]
      rfl
    exact ⟨[], σ.advance, hstep, hmod, by simp [State.advance, State.atPc, hpc]; omega,
      safeFrom_next_local hsafe hstep, fun _ => rfl⟩
  | ConstSmall dst n =>
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    unfold_c2f operation at lowered
    unfold_c2f smallValue at lowered
    unfold_c2f valueType at lowered
    cases hvt : X.f.val_types.val[dst.val]? with
    | none => simp [hvt] at lowered
    | some t =>
      cases t <;> simp [hvt] at lowered
      all_goals
        first
        | (cases lowered
           exact step_prim1 .move _ dst hcode (by intro vs exc proc tr h; cases vs with | nil => cases h | cons a xs => cases xs <;> cases h))
        | (by_cases h0 : n.val = 0
           · simp [h0] at lowered; cases lowered
             exact step_prim1 .move [.constant (.bool false)] dst hcode (by intro vs exc proc tr h; cases vs with | nil => cases h | cons a xs => cases xs <;> cases h)
           · by_cases h1 : n.val = 1
             · simp [h0, h1] at lowered; cases lowered
               exact step_prim1 .move [.constant (.bool true)] dst hcode (by intro vs exc proc tr h; cases vs with | nil => cases h | cons a xs => cases xs <;> cases h)
             · simp [h0, h1] at lowered)
  | ConstAtom dst a =>
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    unfold_c2f operation at lowered; dsimp only at lowered
    cases lowered
    exact step_prim1 .move [.constant (.atom a.val)] dst hcode (by intro vs exc proc tr h; cases vs with | nil => cases h | cons x xs => cases xs <;> cases h)
  | ConstNil dst =>
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    unfold_c2f operation at lowered; dsimp only at lowered
    cases lowered
    exact step_prim1 .move [.constant .nil] dst hcode (by intro vs exc proc tr h; cases vs with | nil => cases h | cons x xs => cases xs <;> cases h)
  | ConstFloatBits dst bits =>
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    unfold_c2f operation at lowered
    unfold_c2f valueType at lowered
    cases hvt : X.f.val_types.val[dst.val]? with
    | none => simp [hvt] at lowered
    | some t =>
      cases t <;> simp [hvt] at lowered
      all_goals cases lowered
      all_goals exact step_prim1 .move _ dst hcode (by intro vs exc proc tr h; cases vs with | nil => cases h | cons x xs => cases xs <;> cases h)
  | ConstLiteral dst id =>
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    unfold_c2f operation at lowered
    unfold_c2f valueType at lowered
    cases hvt : X.f.val_types.val[dst.val]? with
    | none => simp [hvt] at lowered
    | some t =>
      cases t <;> simp [hvt] at lowered
      cases hl : X.link.literal id.val with
      | none => simp [hl] at lowered
      | some v =>
        simp [hl] at lowered; cases lowered
        exact step_prim1 .move [.constant v] dst hcode (by intro vs exc proc tr h; cases vs with | nil => cases h | cons x xs => cases xs <;> cases h)
  | BoxI64 dst src =>
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    unfold_c2f operation at lowered; dsimp only at lowered
    cases lowered
    exact step_prim1 .boxI64 _ dst hcode (by
      intro vs exc proc tr h
      cases vs with
      | nil => cases h
      | cons x xs =>
        cases xs with
        | nil => cases x <;> cases h
        | cons _ _ => cases x <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
  | CmpEq dst lhs rhs =>
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge] at lowered
    cases hins : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr X.f X.base X.entry (.CmpEq dst lhs rhs) X.link with
    | none => simp [hins] at lowered
    | some blk_i =>
      simp only [hins, Option.bind_some] at lowered
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] at hins
      unfold_c2f operation at hins
      unfold_c2f valueType at hins
      split at hins
      · cases hcmp : BeamcProofs.Opt.Extracted.CoreToFullSsa.intComparison true X.f.val_types.val[dst.val]? with
        | none => simp [hcmp] at hins
        | some op =>
          simp [hcmp] at hins
          subst hins
          simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure, BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
          subst lowered
          exact step_prim1 op _ dst hcode (by
            intro vs exc proc tr h
            cases hvt : X.f.val_types.val[dst.val]? with
            | none => simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.intComparison, hvt] at hcmp
            | some t =>
              cases t <;> simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.intComparison, hvt] at hcmp
              all_goals
                subst hcmp
                cases vs with
                | nil => cases h
                | cons x xs =>
                  cases xs with
                  | nil => cases x <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h
                  | cons y ys =>
                    cases ys with
                    | nil => cases x <;> cases y <;> cases h
                    | cons _ _ => cases x <;> cases y <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      · cases hins
  | CmpLt dst lhs rhs =>
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge] at lowered
    cases hins : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr X.f X.base X.entry (.CmpLt dst lhs rhs) X.link with
    | none => simp [hins] at lowered
    | some blk_i =>
      simp only [hins, Option.bind_some] at lowered
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] at hins
      unfold_c2f operation at hins
      unfold_c2f valueType at hins
      split at hins
      · cases hcmp : BeamcProofs.Opt.Extracted.CoreToFullSsa.intComparison false X.f.val_types.val[dst.val]? with
        | none => simp [hcmp] at hins
        | some op =>
          simp [hcmp] at hins
          subst hins
          simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure, BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
          subst lowered
          exact step_prim1 op _ dst hcode (by
            intro vs exc proc tr h
            cases hvt : X.f.val_types.val[dst.val]? with
            | none => simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.intComparison, hvt] at hcmp
            | some t =>
              cases t <;> simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.intComparison, hvt] at hcmp
              all_goals
                subst hcmp
                cases vs with
                | nil => cases h
                | cons x xs =>
                  cases xs with
                  | nil => cases x <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h
                  | cons y ys =>
                    cases ys with
                    | nil => cases x <;> cases y <;> cases h
                    | cons _ _ => cases x <;> cases y <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      · cases hins
  | MakeTuple dst args _ =>
    simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
    unfold_c2f operation at lowered; dsimp only at lowered
    cases lowered
    exact step_prim1 .makeTuple _ dst hcode (by intro vs exc proc tr h; cases h)
  | MakeCons dst hd tl =>
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt] at lowered
    cases lowered
    simp only [FullSsa.step, hmod, hpc, hcode, FullSsa.exec, FullSsa.execExt,
      FullSsa.execExtPrimitive, List.mapM_cons, List.mapM_nil] at hns
    cases h1 : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry hd).read σ.frame.regs with
    | none => simp [h1] at hns
    | some v1 =>
      cases h2 : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry tl).read σ.frame.regs with
      | none => simp [h1, h2] at hns
      | some v2 =>
        have hstep : FullSsa.step X.runtime X.code σ =
            .next [] (σ.advance.withRegs (σ.frame.regs.write (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst) (.cons v1 v2))) := by
          simp [FullSsa.step, hmod, hpc, hcode, FullSsa.exec, FullSsa.execExt,
            FullSsa.execExtPrimitive, h1, h2, FullSsa.ExtPrim.eval, FullSsa.bindResults]
          rfl
        refine ⟨[], _, hstep, hmod, by simp only [State.withRegs, State.advance, State.atPc, hpc]; omega,
          safeFrom_next_local hsafe hstep, ?_⟩
        intro r hr
        simp only [State.withRegs, State.advance, RegFile.write, hr.symm, ite_false]
  | MakeFun dst id free =>
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.callEdge] at lowered
    cases hins : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr X.f X.base X.entry (.MakeFun dst id free) X.link with
    | none => simp [hins] at lowered
    | some blk_i =>
      simp only [hins, Option.bind_some] at lowered
      simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr] at hins
      unfold_c2f operation at hins
      cases hc : X.link.callee id with
      | none => simp [hc] at hins
      | some p =>
        rcases p with ⟨callee, base'⟩
        simp [hc] at hins
        cases hf : X.link.funs callee.mod_atom.val (X.link.closureKey callee.mod_atom.val id.val) with
        | none => simp [hf] at hins
        | some fe =>
          simp [hf] at hins
          obtain ⟨_, hblk_eq⟩ := hins
          subst hblk_eq
          simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure, BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at lowered
          subst lowered
          exact step_prim1 (.makeFun (.local callee.mod_atom.val (X.link.closureKey callee.mod_atom.val id.val) fe.signature.arity)) _ dst hcode (by intro vs exc proc tr h; cases h)
  | UnboxI64 _ _ _ => cases hpure_c
  | Add _ _ _ _ => cases hpure_c
  | Sub _ _ _ _ => cases hpure_c
  | Mul _ _ _ _ => cases hpure_c
  | IntDiv _ _ _ _ => cases hpure_c
  | IntRem _ _ _ _ => cases hpure_c
  | CallDirect _ _ _ _ => cases hpure_c
  | CallBif _ _ _ _ _ => cases hpure_c
  | CallApply _ _ _ _ _ => cases hpure_c
  | Send _ _ _ _ => cases hpure_c
  | RecvPeek _ _ => cases hpure_c
  | RecvWait _ _ => cases hpure_c
  | RecvRemove => cases hpure_c
  | RedsCheck _ => cases hpure_c
  | HeapCheck _ => cases hpure_c
  | CallFun _ _ _ _ => cases hpure_c
  | Prim _ _ _ _ => cases hpure_c

/-- A `Jump` terminator steps deterministically from the end of block `b` to the start of `tgt`,
writing each `tgt` parameter from its corresponding `args` register. -/
private theorem jump_term_step {X : CutCtx World} {b : Nat} {blk tblk : BeamcCore.Opt.ssa.SsaBlock}
    {tgt : Std.U32} {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {σ : State World}
    (rows : ∀ bi, bi < X.f.blocks.val.length →
      BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link bi)
    (hb : X.f.blocks.val[b]? = some blk)
    (hterm : blk.term = .Jump tgt args)
    (htb : X.f.blocks.val[tgt.val]? = some tblk)
    (hlen : args.val.length = tblk.params.val.length)
    (hmod : σ.currentModule = X.m)
    (hpc : σ.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + blk.instrs.val.length)
    (hsafe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) :
    ∃ tr σ',
      FullSsa.step X.runtime X.code σ = .next tr σ' ∧
      σ'.currentModule = X.m ∧
      σ'.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base tgt.val ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' ∧
      ∀ w, σ'.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry w) =
        match (tblk.params.val.zip args.val).reverse.find? (fun p => p.1 == w) with
        | some (_, av) => σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry av)
        | none => σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry w) := by
  have hblt : b < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨b', rws, hb', hblk, hcode_all⟩ := rows b hblt
  rw [hb] at hb'; cases hb'
  have htail_ex : ∃ tail,
      (X.code.blocks X.m)[BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + blk.instrs.val.length]? = some tail ∧
      BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt X.f X.base X.entry blk.term X.link
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + blk.instrs.val.length) = some tail := by
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt at hblk
    cases hbody : BeamcProofs.Opt.Extracted.CoreToFullSsa.bodyExt X.names X.f X.base X.entry X.link
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeEdge X.f X.base X.entry blk.term) blk.instrs.val with
    | none => simp [hbody] at hblk
    | some body =>
      cases htail : BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt X.f X.base X.entry blk.term X.link
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + blk.instrs.val.length) with
      | none => simp [hbody, htail] at hblk
      | some tail =>
        simp [hbody, htail] at hblk
        subst hblk
        have hlen_b : body.length = blk.instrs.val.length := by
          have : ∀ {ins : List BeamcCore.Opt.ssa.SsaInstr} {rows : List FullSsa.Block},
              BeamcProofs.Opt.Extracted.CoreToFullSsa.bodyExt X.names X.f X.base X.entry X.link
                (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeEdge X.f X.base X.entry blk.term) ins = some rows →
              rows.length = ins.length := by
            intro ins
            induction ins with
            | nil => intro rows h; simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.bodyExt] at h; subst h; rfl
            | cons i rest ih =>
              intro rows h
              unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.bodyExt at h
              cases h1 : BeamcProofs.Opt.Extracted.CoreToFullSsa.instrExt X.names X.f X.base X.entry i X.link
                  (if rest = [] then BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeEdge X.f X.base X.entry blk.term else none) with
              | none => simp [List.isEmpty_iff, h1] at h
              | some row =>
                cases h2 : BeamcProofs.Opt.Extracted.CoreToFullSsa.bodyExt X.names X.f X.base X.entry X.link
                    (BeamcProofs.Opt.Extracted.CoreToFullSsa.resumeEdge X.f X.base X.entry blk.term) rest with
                | none => simp [List.isEmpty_iff, h1, h2] at h
                | some rows' =>
                  simp [List.isEmpty_iff, h1, h2] at h
                  subst h
                  simp [ih h2]
          exact this hbody
        refine ⟨tail, hcode_all blk.instrs.val.length tail ?_, rfl⟩
        rw [List.getElem?_append_right (by omega), hlen_b, Nat.sub_self]
        rfl
  obtain ⟨tail, hcode, htail⟩ := htail_ex
  simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt, hterm,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt, BeamcProofs.Opt.Extracted.CoreToFullSsa.term,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.edge, htb, hlen.symm, ite_true,
    Bind.bind, Option.bind, Option.pure_def, Option.map] at htail
  cases htail
  have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe 0 [] σ (.nil _)
  let eargs := (tblk.params.val.zip args.val).map (fun (dst, arg) =>
    (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst, BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry arg))
  cases hm : eargs.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
  | none =>
    exfalso
    exact hns (by
      simp only [FullSsa.step, hmod, hpc, hcode, FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge]
      have hc : FullSsa.Operand.read σ.frame.regs (FullSsa.Operand.constant (FullVal.bool true)) =
          some (FullVal.bool true) := rfl
      rw [hc]
      simp only [ite_true]
      change (match eargs.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
        | none => _ | some _ => _) = _
      rw [hm])
  | some vals =>
    let regs' := vals.foldl (fun r (dst, val) => r.write dst val) σ.frame.regs
    let tr_j := if BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base tgt.val ≤ σ.frame.point.pc
      then (State.charge (σ.withRegs regs') X.runtime 1).1 else []
    let σ_j := (if BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base tgt.val ≤ σ.frame.point.pc
      then (State.charge (σ.withRegs regs') X.runtime 1).2 else σ.withRegs regs').atPc
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base tgt.val)
    have hstep : FullSsa.step X.runtime X.code σ = .next tr_j σ_j := by
      simp only [FullSsa.step, hmod, hpc, hcode, FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge]
      have hc : FullSsa.Operand.read σ.frame.regs (FullSsa.Operand.constant (FullVal.bool true)) =
          some (FullVal.bool true) := rfl
      rw [hc]
      simp only [ite_true]
      change (match eargs.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
        | none => _ | some _ => _) = _
      rw [hm]
      simp only [jump, regs', tr_j, σ_j, State.withRegs]
      by_cases hbe : BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base tgt.val ≤ σ.frame.point.pc <;>
        simp only [hbe, ite_true, ite_false]
    have hfa : List.Forall₂ (fun (p : Std.U32 × Std.U32) (q : Nat × FullVal) =>
        q.1 = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry p.1 ∧
        σ.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry p.2) = some q.2)
        (tblk.params.val.zip args.val) vals := by
      have := List.mapM_eq_some_iff_forall₂.mp hm
      exact (List.forall₂_map_left_iff.mp this).imp fun _ _ h => by
        simp only [Option.map_eq_some_iff, FullSsa.Operand.read, BeamcProofs.Opt.Extracted.CoreToFullSsa.operand] at h
        obtain ⟨v, hv, hq⟩ := h
        subst hq
        exact ⟨rfl, by simpa using hv⟩
    have hfw : ∀ (pairs : List (Std.U32 × Std.U32)) (vs : List (Nat × FullVal))
        (regs0 regs : RegFile) (w : Std.U32),
        List.Forall₂ (fun (p : Std.U32 × Std.U32) (q : Nat × FullVal) =>
          q.1 = BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry p.1 ∧
          regs0 (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry p.2) = some q.2) pairs vs →
        (vs.foldl (fun r (dst, val) => r.write dst val) regs) (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry w) =
          match pairs.reverse.find? (fun p => p.1 == w) with
          | some (_, av) => regs0 (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry av)
          | none => regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry w) := by
      intro pairs
      induction pairs with
      | nil =>
        intro vs regs0 regs w h
        cases h; rfl
      | cons hd tl ih =>
        intro vs regs0 regs w h
        cases h with
        | cons hp hrest =>
          obtain ⟨hdst, hval⟩ := hp
          simp only [List.foldl_cons, List.reverse_cons, List.find?_append, hdst]
          rw [ih _ regs0 (regs.write (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry hd.1) _) w hrest]
          cases hf : tl.reverse.find? (fun p => p.1 == w) with
          | some p => simp
          | none =>
            simp only [List.find?_cons, List.find?_nil]
            by_cases hw : hd.1 = w
            · subst hw
              simp [RegFile.write, hval]
            · have hne : (hd.1 == w) = false := by rw [beq_eq_false_iff_ne]; exact hw
              have hsn : BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry hd.1 ≠
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry w :=
                fun h => hw (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective X.entry h)
              simp [hne, RegFile.write, hsn]
    refine ⟨tr_j, σ_j, hstep,
      by dsimp only [σ_j]; split_ifs <;> (simp [State.atPc, State.charge, State.withRegs]; exact hmod),
      by simp [σ_j, State.atPc],
      safeFrom_next_local hsafe hstep, ?_⟩
    intro w
    have hσ_j_regs : σ_j.frame.regs = regs' := by
      dsimp only [σ_j]; split_ifs <;> simp [State.atPc, State.charge, State.withRegs]
    rw [hσ_j_regs]
    exact hfw _ vals σ.frame.regs σ.frame.regs w hfa

/-- On a `Jump tgt args` block, `src_block` returning `(o, more)` with `o = .Edge t a` and
`more = true` (from `left = none`) guarantees `pc.f_blocks[bi + 1] = tgt` and
`args.len = tblk.params.len`. -/
private theorem src_block_edge_next {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P}
    {bi : Std.Usize} {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, true), ar', ps', w')) :
    ∃ (b : Std.U32) (sb : BeamcCore.Opt.ssa.SsaBlock) (t : Std.U32) (a : alloc.vec.Vec Std.U32)
      (tblk : BeamcCore.Opt.ssa.SsaBlock) (arm : Std.U32),
      o = .Edge t a ∧
      pc.f_blocks.val[bi.val]? = some b ∧
      f.blocks.val[b.val]? = some sb ∧
      pc.f_arms.val[bi.val]? = some arm ∧
      pc.f_blocks.val[bi.val + 1]? = some t ∧
      f.blocks.val[t.val]? = some tblk ∧
      a.val.length = tblk.params.val.length := by
  unfold certcheck_mach.path_check.src_block at h
  peel_bind h as b with hb
  obtain ⟨hbi, hbg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
  peel_bind h as bu with hbu
  have hbuv : bu.val = b.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hbu).symm
  split at h
  · ok_inj h; simp at h
  · peel_bind h as arm with harm
    obtain ⟨harmlt, harmg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm
    peel_bind h as sb with hsb
    obtain ⟨hblt, hsbg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    peel_bind h as fr
    peel_bind h as nfail
    peel_bind h as ⟨ar1, ps1, work1, left⟩
    peel_bind h as by_term
    peel_bind h as ⟨ar2, ps2, work2, res⟩
    peel_bind h as last_only
    cases res with
    | Exit _ => ok_inj h; simp at h
    | Raise _ _ => ok_inj h; simp at h
    | Bad _ => ok_inj h; simp at h
    | Edge t a =>
      dsimp only at h
      peel_bind h as bi1 with hbi1
      have hbi1v : bi1.val = bi.val + 1 := by
        have hs := UScalar.add_equiv bi 1#usize
        rw [hbi1] at hs; simp at hs; omega
      split at h
      · rename_i hlt1
        split at h
        · ok_inj h; simp at h
        · peel_bind h as i4 with hi4
          obtain ⟨hbi1lt, hi4g⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi4
          split at h
          · ok_inj h; simp at h
          · rename_i heq
            have hi4t : i4 = t := UScalar.eq_of_val_eq (by simpa using heq)
            peel_bind h as ⟨b2, ps3⟩ with hbp
            change (ite _ _ _) = _ at h
            rw [ite_eq_iff] at h
            rcases h with ⟨hb2, h⟩ | ⟨-, h⟩
            · ok_inj h
              rw [hb2] at hbp
              obtain ⟨tblk, htb, hlen, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec hbp
              refine ⟨b, sb, t, a, tblk, arm, h.1.1.symm,
                by rw [hbg]; exact List.getElem?_eq_getElem hbi,
                by rw [← hbuv, hsbg]; exact List.getElem?_eq_getElem hblt,
                by rw [harmg]; exact List.getElem?_eq_getElem harmlt,
                by rw [← hbi1v, List.getElem?_eq_getElem hbi1lt, ← hi4g, hi4t],
                htb, by simpa [BeamcProofs.Ssa.deref_val] using hlen.symm⟩
            · ok_inj h; simp at h
      · ok_inj h; simp at h

/-- Helper: value of `core.num.U32.saturating_add`. -/
private theorem u32_sat_add_val (x y : Std.U32) :
    (core.num.U32.saturating_add x y).val = min (x.val + y.val) (2 ^ 32 - 1) := by
  have e : core.num.U32.saturating_add x y =
      ⟨BitVec.ofNat 32 (min (UScalar.max .U32) (x.val + y.val))⟩ := rfl
  rw [e, UScalar.max_U32_eq]
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  omega

/-- Helper: `src_row_at_loop` with `bad = true` preserves `out = none` and returns `bad = true`. -/
private theorem src_row_at_loop_bad {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss step : Std.U32}
    {out : Option (Std.Usize × Std.Usize × Bool)} {bi : Std.Usize}
    {r : Option (Std.Usize × Std.Usize × Bool) × Bool}
    (h : certcheck_mach.path_check.src_row_at_loop f pc ss step out true bi = ok r)
    (ho : out = none) : r.1 = none := by
  unfold certcheck_mach.path_check.src_row_at_loop at h
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun y => y.2.1 = none ∧ y.2.2.1 = true)
    (fun res => res.1 = none)
    (fun ⟨st, o, bd, j⟩ _ ⟨ho', hbd⟩ step => by
      unfold certcheck_mach.path_check.src_row_at_loop.body at step; dsimp only at step
      split at step
      · subst ho'; subst hbd; simp at step
      · simp at step)
    (fun ⟨st, o, bd, j⟩ res ⟨ho', hbd⟩ step => by
      unfold certcheck_mach.path_check.src_row_at_loop.body at step; dsimp only at step
      split at step
      · subst ho'; subst hbd; simp [core.option.Option.is_none] at step; subst step; rfl
      · ok_inj step; subst step; exact ho')
    _ _ ⟨ho, rfl⟩ h

/-- Helper: `src_row_at_loop` with `out = some v` returns `v` immediately. -/
private theorem src_row_at_loop_some {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss step : Std.U32}
    {v : Std.Usize × Std.Usize × Bool} {bad : Bool} {bi : Std.Usize}
    {r : Option (Std.Usize × Std.Usize × Bool) × Bool}
    (h : certcheck_mach.path_check.src_row_at_loop f pc ss step (some v) bad bi = ok r) :
    r.1 = some v := by
  unfold certcheck_mach.path_check.src_row_at_loop at h
  rw [loop.eq_1] at h
  obtain ⟨cf, hbody, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  unfold certcheck_mach.path_check.src_row_at_loop.body at hbody; dsimp only at hbody
  split at hbody
  · simp [core.option.Option.is_none] at hbody
    subst hbody; simp at hrest; subst hrest; rfl
  · ok_inj hbody; subst hbody; simp at hrest; subst hrest; rfl

/-- Helper: `src_row_at_loop` with `ss < step` and `out = none` never produces `some _`. -/
private theorem src_row_at_loop_lt_step {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss step : Std.U32}
    {bad : Bool} {bi : Std.Usize}
    {r : Option (Std.Usize × Std.Usize × Bool) × Bool}
    (h : certcheck_mach.path_check.src_row_at_loop f pc ss step none bad bi = ok r)
    (hlt : ss.val < step.val) : r.1 = none := by
  unfold certcheck_mach.path_check.src_row_at_loop at h
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun y => y.2.1 = none ∧ ss.val < y.1.val)
    (fun res => res.1 = none)
    (fun ⟨st, o, bd, j⟩ _ ⟨ho', hlt'⟩ stp => by
      unfold certcheck_mach.path_check.src_row_at_loop.body at stp; dsimp only at stp
      split at stp
      · subst ho'
        change (if true = true then _ else _) = _ at stp
        rw [ite_eq_left rfl] at stp
        split at stp
        · simp at stp
        · peel_bind stp as b0
          peel_bind stp as b1
          peel_bind stp as ⟨st1, o1, bd1⟩ with hbr
          peel_bind stp as j1
          ok_inj stp; subst stp
          split at hbr
          · ok_inj hbr; exact ⟨hbr.2.1.symm, by rw [← hbr.1]; exact hlt'⟩
          · split at hbr
            · ok_inj hbr; exact ⟨hbr.2.1.symm, by rw [← hbr.1]; exact hlt'⟩
            · peel_bind hbr as sb; peel_bind hbr as arm; peel_bind hbr as fr
              peel_bind hbr as n; peel_bind hbr as o2 with ho2
              peel_bind hbr as n32; peel_bind hbr as st2 with hst2
              peel_bind hbr as st3 with hst3
              ok_inj hbr
              have ho2n : o2 = none := by
                have hlt_ss : ss.val < st.val := hlt'
                rw [ite_eq_right (show ¬ (ss >= st) by change ¬ st.val ≤ ss.val; omega)] at ho2
                exact (Result.ok_injective ho2).symm
              have hst2_ge : st.val ≤ st2.val := by
                have hs := Result.ok_injective hst2
                rw [← hs, u32_sat_add_val]
                have hb : st.val < 2 ^ 32 := st.hBounds
                omega
              have hst3_ge : st2.val ≤ st3.val := by
                split at hst3
                · rw [← Result.ok_injective hst3]
                · rw [← Result.ok_injective hst3, u32_sat_add_val]
                  have hb : st2.val < 2 ^ 32 := st2.hBounds
                  omega
              exact ⟨by rw [← hbr.2.1]; exact ho2n, by rw [← hbr.1]; exact Nat.lt_of_lt_of_le hlt' (Nat.le_trans hst2_ge hst3_ge)⟩
      · simp at stp)
    (fun ⟨st, o, bd, j⟩ res ⟨ho', _⟩ stp => by
      unfold certcheck_mach.path_check.src_row_at_loop.body at stp; dsimp only at stp
      split at stp
      · subst ho'
        change (if true = true then _ else _) = _ at stp
        rw [ite_eq_left rfl] at stp
        split at stp
        · ok_inj stp; subst stp; rfl
        · peel_bind stp as _; peel_bind stp as _; peel_bind stp as ⟨_, _, _⟩; peel_bind stp as _; simp at stp
      · ok_inj stp; subst stp; exact ho')
    _ _ ⟨rfl, hlt⟩ h

/-- When `OpenBefore f pc ss` holds, every row `ss' < ss` lies inside block 0 (`pc.f_blocks[0]`)
at instruction index `k = ss'` (no terminator or failure row can occur before `ss`). -/
private theorem src_row_at_open_block0 {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Nat}
    (hs_max : ss < 2 ^ 32)
    (hopen : BeamcProofs.CertCheck.SrcProjSound.OpenBefore f pc ss) :
    ∀ ss' < ss, ∀ (hss : ss' < 2 ^ 32) {b k : Std.Usize},
      certcheck_mach.path_check.src_row_at f pc (Std.U32.ofNatCore ss' hss) = ok (some (b, k, false)) →
      ∃ (b0 : Std.U32), pc.f_blocks.val[0]? = some b0 ∧ b.val = b0.val ∧ k.val = ss' := by
  intro ss' hlt hss b k hrow
  have step_bi0 : ∀ (u : Std.U32) {res : Option (Std.Usize × Std.Usize × Bool)},
      certcheck_mach.path_check.src_row_at f pc u = ok res →
      ∀ {b0 : Std.U32} {b1 : Std.Usize} {sb : BeamcCore.Opt.ssa.SsaBlock} {arm fr : Std.U32} {n : Std.Usize},
        pc.f_blocks.val[0]? = some b0 → b1.val = b0.val →
        f.blocks.val[b1.val]? = some sb → pc.f_arms.val[0]? = some arm →
        opt_verify.cut.failure_row sb arm = ok fr →
        (if fr != ssa_sym.sym.NONE then do let i5 ← lift (UScalar.cast .Usize fr); i5 + 1#usize
         else ok (alloc.vec.Vec.len sb.instrs)) = ok n →
        (u.val < n.val → res = some (b1, Std.Usize.ofNatCore u.val (by scalar_tac), decide (u.val = fr.val))) ∧
        (u.val = n.val → n.val < 2 ^ 32 - 1 → fr = ssa_sym.sym.NONE → res = none) := by
    intro u res hu b0 b1 sb arm fr n hb0 hb1 hsb harm hfr hn
    unfold certcheck_mach.path_check.src_row_at at hu
    obtain ⟨⟨r1, bad⟩, hl, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
    have hres : res = if bad then none else r1 := by
      cases bad <;> (simp at hu; subst hu; rfl)
    unfold certcheck_mach.path_check.src_row_at_loop at hl
    rw [loop.eq_1] at hl
    obtain ⟨cf, hbody, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
    unfold certcheck_mach.path_check.src_row_at_loop.body at hbody; dsimp only at hbody
    have h0len : 0 < pc.f_blocks.val.length := (List.getElem?_eq_some_iff.mp hb0).1
    have h0arm : 0 < pc.f_arms.val.length := (List.getElem?_eq_some_iff.mp harm).1
    have hb1lt : b1.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hsb).1
    rw [ite_eq_left (by simp; exact h0len)] at hbody
    change (if true = true then _ else _) = _ at hbody
    rw [ite_eq_left rfl, ite_eq_right (by decide)] at hbody
    peel_bind hbody as b0' with hb0'
    obtain ⟨_, hb0'g⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb0'
    have hb0e : b0' = b0 := by
      have := List.getElem?_eq_getElem h0len; rw [hb0, show pc.f_blocks.val[0] = b0' by simpa using hb0'g.symm] at this
      exact Option.some.inj this.symm
    subst hb0e
    peel_bind hbody as b1' with hb1'
    have hb1e : b1' = b1 := UScalar.eq_of_val_eq (by
      have := congrArg UScalar.val (Result.ok_injective hb1').symm; simp at this; omega)
    subst hb1e
    peel_bind hbody as ⟨step1, out1, bad1⟩ with hbr
    peel_bind hbody as bi1
    ok_inj hbody; subst hbody; dsimp only at hrest
    rw [ite_eq_right (show ¬ (b1' >= alloc.vec.Vec.len f.blocks) by change ¬ f.blocks.val.length ≤ b1'.val; omega)] at hbr
    rw [ite_eq_right (by intro h; have : pc.f_arms.val.length ≤ 0 := h; omega)] at hbr
    peel_bind hbr as sb' with hsb'
    obtain ⟨_, hsb'g⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
    have hsbe : sb' = sb := by
      have := List.getElem?_eq_getElem hb1lt; rw [hsb, ← hsb'g] at this; exact Option.some.inj this.symm
    subst hsbe
    peel_bind hbr as arm' with harm'
    obtain ⟨_, harm'g⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm'
    have harme : arm' = arm := by
      have := List.getElem?_eq_getElem h0arm; rw [harm, show pc.f_arms.val[0] = arm' by simpa using harm'g.symm] at this
      exact Option.some.inj this.symm
    subst harme
    peel_bind hbr as fr' with hfr'
    have hfre : fr' = fr := Result.ok_injective (hfr'.symm.trans hfr)
    subst fr'
    peel_bind hbr as n' with hn'
    have hne : n' = n := Result.ok_injective (hn'.symm.trans hn)
    subst n'
    peel_bind hbr as out2 with hout2
    peel_bind hbr as n32 with hn32
    peel_bind hbr as step2 with hstep2
    peel_bind hbr as step3 with hstep3
    ok_inj hbr
    have hst3 : step3 = step1 := hbr.1
    have ho2 : out2 = out1 := hbr.2.1
    have hbd1 : bad1 = false := hbr.2.2.symm
    subst hst3; subst ho2; subst hbd1
    constructor
    · intro hult
      rw [ite_eq_left (by show 0 ≤ u.val; omega)] at hout2
      peel_bind hout2 as i5 with hi5
      have hi5v : i5.val = u.val := by
        have := UScalar.sub_equiv u 0#u32; rw [hi5] at this; simp at this; omega
      peel_bind hout2 as i6 with hi6
      have hi6v : i6.val = u.val := by
        have := congrArg UScalar.val (Result.ok_injective hi6).symm; simp at this; omega
      rw [ite_eq_left (by show i6.val < n.val; omega)] at hout2
      peel_bind hout2 as kv with hkv
      have hkvv : kv.val = u.val := by
        have := congrArg UScalar.val (Result.ok_injective hkv).symm; simp at this; omega
      peel_bind hout2 as kv32 with hkv32
      have hkv32v : kv32.val = u.val := by
        have := congrArg UScalar.val (Result.ok_injective hkv32).symm
        have hub : u.val < 2 ^ 32 := u.hBounds
        simp at this; omega
      ok_inj hout2
      rw [← hout2] at hrest
      have hr1 := src_row_at_loop_some hrest
      dsimp only at hr1
      have hbadf : bad = false := by
        rw [loop.eq_1] at hrest
        obtain ⟨cf2, hb2, hr2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrest
        unfold certcheck_mach.path_check.src_row_at_loop.body at hb2; dsimp only at hb2
        split at hb2
        · simp [core.option.Option.is_none] at hb2; subst hb2; simp at hr2; exact hr2.2
        · ok_inj hb2; subst hb2; simp at hr2; exact hr2.2
      rw [hres, hbadf, hr1]
      simp only [Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ite_false]
      refine ⟨trivial, UScalar.eq_of_val_eq hkvv, ?_⟩
      apply decide_eq_decide.mpr
      constructor
      · intro h; exact (congrArg UScalar.val h).symm.trans hkv32v |>.symm
      · intro h; exact UScalar.eq_of_val_eq (by omega)
    · intro hueq hlt_max hfrnone
      rw [ite_eq_left (by show 0 ≤ u.val; omega)] at hout2
      peel_bind hout2 as i5 with hi5
      have hi5v : i5.val = u.val := by
        have := UScalar.sub_equiv u 0#u32; rw [hi5] at this; simp at this; omega
      peel_bind hout2 as i6 with hi6
      have hi6v : i6.val = u.val := by
        have := congrArg UScalar.val (Result.ok_injective hi6).symm; simp at this; omega
      rw [ite_eq_right (by intro h; have : i6.val < n.val := h; omega)] at hout2
      have ho2n : out2 = none := (Result.ok_injective hout2).symm
      rw [ho2n] at hrest
      have hn32v : n32.val = n.val := by
        have := congrArg UScalar.val (Result.ok_injective hn32).symm
        simp at this; omega
      have hst2v : step2.val = n.val := by
        have := Result.ok_injective hstep2
        rw [← this, u32_sat_add_val, hn32v]
        change min (0 + n.val) (2 ^ 32 - 1) = n.val
        rw [Nat.zero_add]; exact Nat.min_eq_left (Nat.le_of_lt hlt_max)
      rw [ite_eq_right (show ¬ ((fr != ssa_sym.sym.NONE) = true) by simp [hfrnone])] at hstep3
      have hst3v : step3.val = step2.val + 1 := by
        have := Result.ok_injective hstep3
        rw [← this, u32_sat_add_val, hst2v]
        change min (n.val + 1) (2 ^ 32 - 1) = n.val + 1
        exact Nat.min_eq_left hlt_max
      have hult_st3 : u.val < step3.val := by omega
      have hr1n := src_row_at_loop_lt_step hrest hult_st3
      dsimp only at hr1n
      rw [hres, hr1n]; cases bad <;> rfl
  -- Unpack iteration 0 of hrow
  unfold certcheck_mach.path_check.src_row_at at hrow
  obtain ⟨⟨r1, bad⟩, hl, hrow⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrow
  have hbadf : bad = false := by
    cases bad
    · rfl
    · simp at hrow
  subst hbadf; simp at hrow; subst hrow
  unfold certcheck_mach.path_check.src_row_at_loop at hl
  rw [loop.eq_1] at hl
  obtain ⟨cf, hbody, hrest⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
  unfold certcheck_mach.path_check.src_row_at_loop.body at hbody; dsimp only at hbody
  split at hbody
  · rename_i h0len
    change (if true = true then _ else _) = _ at hbody
    rw [ite_eq_left rfl, ite_eq_right (by decide)] at hbody
    peel_bind hbody as b0 with hb0
    obtain ⟨h0lt, hb0g⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb0
    have hb0_get : pc.f_blocks.val[0]? = some b0 := by rw [hb0g]; exact List.getElem?_eq_getElem h0lt
    peel_bind hbody as b1 with hb1
    have hb1v : b1.val = b0.val := by
      have := congrArg UScalar.val (Result.ok_injective hb1).symm; simp [lift] at this; omega
    peel_bind hbody as ⟨step1, out1, bad1⟩ with hbr
    peel_bind hbody as bi1
    ok_inj hbody; subst hbody; dsimp only at hrest
    split at hbr
    · ok_inj hbr; rw [← hbr.2.1, ← hbr.2.2] at hrest
      have := src_row_at_loop_bad hrest rfl; simp at this
    · split at hbr
      · ok_inj hbr; rw [← hbr.2.1, ← hbr.2.2] at hrest
        have := src_row_at_loop_bad hrest rfl; simp at this
      · peel_bind hbr as sb with hsb
        obtain ⟨hb1lt, hsbg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
        have hsb_get : f.blocks.val[b1.val]? = some sb := by rw [hsbg]; exact List.getElem?_eq_getElem hb1lt
        peel_bind hbr as arm with harm
        obtain ⟨h0arm, harmg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm
        have harm_get : pc.f_arms.val[0]? = some arm := by rw [harmg]; exact List.getElem?_eq_getElem h0arm
        peel_bind hbr as fr with hfr
        peel_bind hbr as n with hn
        peel_bind hbr as out2 with hout2
        peel_bind hbr as n32 with hn32
        peel_bind hbr as step2 with hstep2
        peel_bind hbr as step3 with hstep3
        ok_inj hbr
        by_cases hss_lt_n : ss' < n.val
        · rw [ite_eq_left (by show 0 ≤ ss'; omega)] at hout2
          peel_bind hout2 as i5 with hi5
          have hi5v : i5.val = ss' := by
            have := UScalar.sub_equiv (Std.U32.ofNatCore ss' hss) 0#u32; rw [hi5] at this; simp at this; omega
          peel_bind hout2 as i6 with hi6
          have hi6v : i6.val = ss' := by
            have := congrArg UScalar.val (Result.ok_injective hi6).symm; simp [lift] at this; omega
          rw [ite_eq_left (by show i6.val < n.val; omega)] at hout2
          peel_bind hout2 as kv with hkv
          have hkvv : kv.val = ss' := by
            have := congrArg UScalar.val (Result.ok_injective hkv).symm; simp [lift] at this; omega
          peel_bind hout2 as kv32
          ok_inj hout2
          rw [← hbr.2.1, ← hout2] at hrest
          have hr1 := src_row_at_loop_some hrest
          simp only [Option.some.injEq, Prod.mk.injEq] at hr1
          exact ⟨b0, hb0_get, by rw [hr1.1, hb1v], by rw [hr1.2.1, hkvv]⟩
        · exfalso
          by_cases hfr_none : fr = ssa_sym.sym.NONE
          · have hnb : n.val < 2 ^ 32 := by omega
            have hnm : n.val < 2 ^ 32 - 1 := by omega
            obtain ⟨b', k', sb', ins', hrow', -⟩ := hopen n.val (by omega) hnb
            have := (step_bi0 (Std.U32.ofNatCore n.val hnb) hrow' hb0_get hb1v hsb_get harm_get hfr hn).2 rfl hnm hfr_none
            simp at this
          · have hn_fr : n.val = fr.val + 1 := by
              rw [ite_eq_left (by simp [hfr_none])] at hn
              peel_bind hn as i5 with hi5
              have hi5v : i5.val = fr.val := by
                have := congrArg UScalar.val (Result.ok_injective hi5).symm; simp [lift] at this; omega
              have := UScalar.add_equiv i5 1#usize; rw [hn] at this; simp at this; omega
            have hfrb : fr.val < 2 ^ 32 := by omega
            obtain ⟨b', k', sb', ins', hrow', -⟩ := hopen fr.val (by omega) hfrb
            have hres := (step_bi0 (Std.U32.ofNatCore fr.val hfrb) hrow' hb0_get hb1v hsb_get harm_get hfr hn).1 (show fr.val < n.val by omega)
            rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hres
            have hfalse : decide (fr.val = fr.val) = false := hres.2.2.symm
            simp at hfalse
  · ok_inj hbody; subst hbody; simp at hrest

/-- Step `FullSsa` through the first `m` open instructions of block `b` (all `TupleGet`,
`ConsHead`, `ConsTail`, or `Line`), returning the trace `σs` of intermediate states and exact
semantics of every instruction `j < m`. -/
private theorem step_open_prefix {X : CutCtx World} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (rows : BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb)
    {m : Nat} {σ0 : State World}
    (hopen : ∀ j < m, ∃ ins, sb.instrs.val[j]? = some ins ∧
      certcheck_mach.path_check.row_closes_proj ins = ok false)
    (hmod : σ0.currentModule = X.m)
    (hpc : σ0.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b)
    (hsafe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ0) :
    ∃ (σs : Nat → State World),
      σs 0 = σ0 ∧
      (∀ j ≤ m, (σs j).currentModule = X.m ∧
        (σs j).frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + j ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) (σs j)) ∧
      (∀ j < m, ∀ ins, sb.instrs.val[j]? = some ins →
        match ins with
        | .TupleGet dst tuple idx =>
          ∃ (es : List BeamcProofs.Spec.FullVal) (hlt : idx.val < es.length),
            (σs j).frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry tuple) = some (.tuple es) ∧
            (σs (j + 1)).frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst) = some es[idx.val] ∧
            ∀ r, r ≠ BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst →
              (σs (j + 1)).frame.regs r = (σs j).frame.regs r
        | .ConsHead dst list =>
          ∃ hd tl, (σs j).frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry list) = some (.cons hd tl) ∧
            (σs (j + 1)).frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst) = some hd ∧
            ∀ r, r ≠ BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst →
              (σs (j + 1)).frame.regs r = (σs j).frame.regs r
        | .ConsTail dst list =>
          ∃ hd tl, (σs j).frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry list) = some (.cons hd tl) ∧
            (σs (j + 1)).frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst) = some tl ∧
            ∀ r, r ≠ BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry dst →
              (σs (j + 1)).frame.regs r = (σs j).frame.regs r
        | .Line _ => ∀ r, (σs (j + 1)).frame.regs r = (σs j).frame.regs r
        | _ => False) := by
  induction m with
  | zero =>
    exact ⟨fun _ => σ0, rfl, fun j hj => by
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      subst this; exact ⟨hmod, by simpa using hpc, hsafe⟩,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m' ih =>
    obtain ⟨σs, h0, hst, hsem⟩ := ih (fun j hj => hopen j (Nat.lt_succ_of_lt hj))
    obtain ⟨ins, hins, hpure⟩ := hopen m' (Nat.lt_succ_self m')
    obtain ⟨hm', hp', hs'⟩ := hst m' (Nat.le_refl m')
    obtain ⟨tr, σnext, _, hmN, hpN, hsN, hpost⟩ := pure_instr_step rows hb hins hpure hm' hp' hs'
    let σs' : Nat → State World := fun j => if j = m' + 1 then σnext else σs j
    refine ⟨σs', by simp [σs', h0], fun j hj => ?_, fun j hj ins' hins' => ?_⟩
    · by_cases heq : j = m' + 1
      · subst heq; simp [σs', hmN, hpN, hsN]
      · simp [σs', heq]; exact hst j (by omega)
    · by_cases heq : j = m'
      · rw [heq] at hins' ⊢
        rw [hins] at hins'; cases hins'
        have h1 : σs' m' = σs m' := by simp [σs']
        have h2 : σs' (m' + 1) = σnext := by simp [σs']
        rw [h1, h2]
        have hpure_c := BeamcProofs.CertCheck.SrcProjSound.row_closes_proj_false_pure hpure
        cases ins <;> first | exact False.elim hpure_c | exact hpost
      · have hjlt : j < m' := by omega
        have h1 : σs' j = σs j := by dsimp only [σs']; exact if_neg (by omega)
        have h2 : σs' (j + 1) = σs (j + 1) := by dsimp only [σs']; exact if_neg (by omega)
        rw [h1, h2]
        exact hsem j hjlt ins' hins'

/-- `SrcProjsStartOb` at path start (`at = NONE`). -/
theorem srcProjsStartOb_of {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hC : CutContract X entryCsr pin c σs σt)
    (stat : ∀ Es : BeamcProofs.SsaSym.Env, BeamcProofs.SsaSym.EnvTyped X.f Es →
      Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (mean : ∀ d (hd : d < X.cert.contracts.val.length), ∀ x ∈ (X.cert.contracts.val[d]).mach_locs.val,
      BeamcProofs.CertCheck.StartWords.SimpleMean x.2)
    (facts : ∀ d (hd : d < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[d]).facts.val = [])
    (rows : ∀ b, b < X.f.blocks.val.length →
      BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (rf : BeamcProofs.SsaSym.Ext.RawFlow X.f)
    (named : ∀ d (hd : d < X.cert.contracts.val.length), ∀ v,
      BeamcProofs.CertCheck.StartCoh.Named (X.cert.contracts.val[d]).mach_locs.val v →
        v ≠ ssa_sym.sym.NONE.val)
    (smSound : ∀ ci ar0 w0 w1 ar3 ar4 st stM env rd lits (Es : BeamcProofs.SsaSym.Env),
      ci.val = c →
      StartRun X.f X.cert X.abi X.bifs c ar0 w0 w1 ar3 st env rd lits →
      ar3.overflow = false →
      ar3.nodes.val <+: ar4.nodes.val →
      (∀ ps : certcheck_mach.path_check.P, ps.env = env → ps.readable = rd →
        BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena ar3) Es X.f X.entry ps
          σs.frame.regs (cutBlock X c, 0)) →
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st = ok stM →
      BeamcProofs.CertCheck.SrcMustFacts.TagsSound ar4 st (fun ov => Es.val ov.val) stM.tags.val ∧
      BeamcProofs.CertCheck.SrcMustFacts.SizesSound ar4 st (fun ov => Es.val ov.val) stM.sizes.val) :
    SrcProjsStartOb X entryCsr pin c cm ma σs σt := by
  intro pi ci ar0 w0 y psT lits w1 ar3 st stM env rd ar4 br bf tr sp ar4s st2s ps0 al
    hci hacc ht hpc hpx hsr hal hpr htr hsm hbf hsp hasp hps0 fa4 fa4s Zn E' npin hco
    hEview hzi hviewZ hTermTy hfin hHasMem hMem hValTy hTerms0 hst4 hEs
  have hviewLe : E'.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) := by
    obtain ⟨_, _, _, _, E0, _, _, _, _, _, _, _, vw0, _, _, _, _, _, hPE0⟩ := hco
    rw [← hPE0.2]; exact vw0
  have htags0 : st.tags.val = [] := (BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr).1.1
  have hsizes0 : st.sizes.val = [] := (BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr).1.2
  have hpw0 : ps0.src_proj_words.val = [] := by rw [hps0]; rfl
  have hTermsIn : ∀ t ∈ st.terms.val, t.val < ar4.nodes.val.length := fun t ht => by
    obtain ⟨u, hu, _⟩ := hst4 t ht
    exact (List.getElem?_eq_some_iff.mp hu).1
  have g34 := paired_results_grow hpr
  have fa3 : Facts ar3 :=
    BeamcProofs.CertCheck.Walk.facts_back' (a := (ar3, st)) (b := (ar4, st)) ⟨g34.1, g34.2⟩ fa4
  obtain ⟨Es, hEnvEs, hvl⟩ := hEs
  have hValEs : ∀ w v x, w ∈ st.terms.val → ar4.nodes.val[w.val]? = some (.Val v) →
      E'.valNode w.val = some (.Term, x) → Es.val v.val = some x := by
    intro w v x hwm hw4 hvn
    have hlt3 : w.val < ar3.nodes.val.length := by
      have hsn := (BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr ⟨List.prefix_refl _, id⟩ fa3.2.2.1).named
        w.val (.inl (.inr (.inr (.inr (.inr ⟨w, hwm, rfl⟩)))))
      have hwa : (wArena ar3)[w.val]?.isSome = true := by
        rcases hsn with ⟨u, hu, -⟩ | hst'
        · simp [hu]
        · obtain ⟨u, hu, -⟩ := hst' w.val .refl; simp [hu]
      rw [Option.isSome_iff_exists] at hwa
      obtain ⟨u, hu⟩ := hwa
      have := (List.getElem?_eq_some_iff.mp hu).1
      simpa [wArena] using this
    have hw3 : ar3.nodes.val[w.val]? = some (.Val v) := by
      have hp := BeamcProofs.CertCheck.AddSound.prefix_getElem? g34.1
        (List.getElem?_eq_getElem hlt3)
      rw [hw4] at hp
      exact (List.getElem?_eq_getElem hlt3).trans hp.symm
    have hd := hvl w.val .Term x hlt3 hvn
    unfold BeamcProofs.SsaSym.denote at hd
    rw [show (BeamcProofs.SsaSym.Ext.absArena ar3)[w.val]? = some (.val v.val) by
      simp [BeamcProofs.SsaSym.Ext.absArena, hw3, BeamcProofs.SsaSym.Ext.absNode]] at hd
    exact hd
  have hne_pairs := pairs_ne_none_of_accepted hacc hpx
  obtain ⟨nP, mP, rs, hmP_le, hopenM, _, hPw, hrl, hflen, hidx, hline⟩ :=
    BeamcProofs.CertCheck.SrcProjSound.src_projs_none_seq hsp hne_pairs
  have hRegTerm : ∀ w v x, w ∈ st.terms.val → ar4.nodes.val[w.val]? = some (.Val v) →
      E'.valNode w.val = some (.Term, x) →
      ¬ BeamcProofs.SsaSym.Ext.RawId X.f v →
      σs.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry v) = some x := by
    intro w v x hwm hw4 hvn hnr
    have hsr' := hsr
    obtain ⟨hc_lt, _, _, _, _, _, _, _, _, _, _, v14, _, _,
      _, _, _, _, _, _, _, _, _, henv_res, hv14_res, hmr_res, _⟩ := hsr'
    have hsw := (BeamcProofs.CertCheck.StartWords.startRun_words hc_lt (mean ci.val hc_lt)
      (fun hi => facts ci.val hi) hsr).1
    obtain ⟨l, lane, u, hmem_loc, hty_u, har3_node⟩ := hsw.terms w hwm
    have hov_eq : u = v := by
      have hsub := BeamcProofs.CertCheck.AddSound.prefix_getElem? g34.1 (har3_node fa3.2.2.1)
      rw [hw4] at hsub; cases hsub; rfl
    subst hov_eq
    have hu_lt : u.val < X.f.val_types.val.length := (List.getElem?_eq_some_iff.mp hty_u).1
    have hne : u ≠ ssa_sym.sym.NONE := by
      intro heq
      exact named ci.val hc_lt u.val ⟨l, lane, u, hmem_loc, rfl⟩ (by rw [heq])
    have hlen_v14 : v14.val.length = X.f.val_types.val.length := by
      rw [BeamcProofs.CertCheck.SegprodGcStub.resize_new_false hv14_res, List.length_replicate]; rfl
    have hrd_u : rd.val[u.val]? = some true :=
      BeamcProofs.CertCheck.StartReadsOf.mark_readable_marks (mean ci.val hc_lt) hlen_v14
        hmr_res l lane u hmem_loc hu_lt hne
    have henv_u : env.val[u.val]? = some ssa_sym.sym.NONE := by
      have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
        (alloc.vec.Vec.len X.f.val_types) ssa_sym.sym.NONE rfl
      rw [henv_res] at spec
      have content : env.val = List.replicate X.f.val_types.val.length ssa_sym.sym.NONE := by
        simpa [List.resize] using (WP.spec_ok env).mp spec
      rw [content, List.getElem?_replicate, ite_eq_left hu_lt]
    have hreg := hEnvEs.2.1 u (by
        simp only [BeamcProofs.SsaSym.Ext.envOf, BeamcProofs.CertCheck.CutWalk.startP,
          List.getElem?_map, henv_u, Option.map_some]
        exact congrArg some (by simp [BeamcProofs.CertCheck.Coh.none_val, BeamcProofs.SsaSym.NONE]))
      (by simp [BeamcProofs.CertCheck.CutWalk.startP, hrd_u])
    exact (hreg.1 hnr).symm.trans (hValEs w u x hwm hw4 hvn)
  have ⟨valOfStep, hVal, hStep, hFrame, hGap⟩ :
      ∃ valOfStep : Nat → Nat → Option BeamcProofs.Spec.FullVal,
        (∀ w v x, w ∈ st.terms.val → ar4.nodes.val[w.val]? = some (.Val v) →
          E'.valNode w.val = some (.Term, x) → valOfStep 0 v.val = some x) ∧
        (∀ (idx : Nat) (h1 : idx < rs.length) p,
          (sp.val.filter (fun p => p.at == ssa_sym.sym.NONE))[idx]? = some p →
          ∀ x, valOfStep rs[idx] p.obj.val = some x →
            ∃ y, BeamcProofs.CertCheck.ApplySrcProjs.ProjShape p x y ∧ valOfStep (rs[idx] + 1) p.dst.val = some y) ∧
        (∀ (idx : Nat) (h1 : idx < rs.length) p,
          (sp.val.filter (fun p => p.at == ssa_sym.sym.NONE))[idx]? = some p →
          ∀ (v : Nat), v ≠ p.dst.val → valOfStep (rs[idx] + 1) v = valOfStep rs[idx] v) ∧
        (∀ k1 k2, k1 ≤ k2 → (∀ r ∈ rs, ¬ (k1 ≤ r ∧ r < k2)) →
          ∀ v, valOfStep k2 v = valOfStep k1 v) := by
    cases hrs : rs with
    | nil =>
      exact ⟨fun _ => Es.val, hValEs,
        fun _ h1 => absurd h1 (Nat.not_lt_zero _),
        fun _ h1 => absurd h1 (Nat.not_lt_zero _),
        fun _ _ _ _ _ => rfl⟩
    | cons r0 rs' =>
      have hr0_lt : r0 < mP := hrl r0 (by simp [hrs])
      have hmP_max : mP < 2 ^ 32 := Nat.lt_of_le_of_lt hmP_le nP.hBounds
      have h0_lt_m : 0 < mP := by omega
      have h0_b : 0 < 2 ^ 32 := by omega
      obtain ⟨b0', k0', sb0, ins0, hrow0, hsb0_get, _, _⟩ := hopenM 0 h0_lt_m h0_b
      obtain ⟨b0, hb0_pc, hb0'_eq, hk0'_eq⟩ := src_row_at_open_block0 hmP_max hopenM 0 h0_lt_m h0_b hrow0
      have hb0_cut : b0.val = cutBlock X c := by
        rw [← hci]; exact srcStartBlock_of hpc hacc b0 hb0_pc
      have hsb_get : X.f.blocks.val[cutBlock X c]? = some sb0 := by
        rwa [hb0'_eq, hb0_cut] at hsb0_get
      have hblt : cutBlock X c < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hsb_get).1
      have hsb_mem : sb0 ∈ X.f.blocks.val := List.mem_of_getElem? hsb_get
      have hopen_b0 : ∀ j < mP, ∃ ins, sb0.instrs.val[j]? = some ins ∧
          certcheck_mach.path_check.row_closes_proj ins = ok false := by
        intro j hj
        have hjb : j < 2 ^ 32 := Nat.lt_trans hj hmP_max
        obtain ⟨bj, kj, sbj, insj, hrowj, hsbj_get, hinsj_get, hcpj⟩ := hopenM j hj hjb
        obtain ⟨b0j, hb0j_pc, hbj_eq, hkj_eq⟩ := src_row_at_open_block0 hmP_max hopenM j hj hjb hrowj
        rw [hb0_pc] at hb0j_pc; cases hb0j_pc
        rw [hbj_eq, hb0_cut, hsb_get] at hsbj_get; cases hsbj_get
        exact ⟨insj, by rwa [← hkj_eq], hcpj⟩
      obtain ⟨σs', hσ0, _, hσsem⟩ := step_open_prefix (rows (cutBlock X c) hblt) hsb_get
        hopen_b0 hC.2.1 hC.2.2.1 hC.2.2.2.2.2.2.1
      open scoped Classical in
      let valOfStep : Nat → Nat → Option BeamcProofs.Spec.FullVal := fun k v =>
        if h : v < 2 ^ UScalarTy.U32.numBits then
          let u := Std.U32.ofNatCore v h
          if BeamcProofs.SsaSym.Ext.RawId X.f u then Es.val v
          else (σs' (min k mP)).frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry u)
        else none
      have hidx' : ∀ (idx : Nat) (h1 : idx < (r0 :: rs').length),
          ∃ (p : certcheck_mach.path_check.SrcProj) (hss : (r0 :: rs')[idx] < 2 ^ 32)
            (b k : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock) (ins : BeamcCore.Opt.ssa.SsaInstr),
            (sp.val.filter (fun p => p.at == ssa_sym.sym.NONE))[idx]? = some p ∧
            certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] (Std.U32.ofNatCore (r0 :: rs')[idx] hss) = ok (some (b, k, false)) ∧
            X.f.blocks.val[b.val]? = some sb ∧
            sb.instrs.val[k.val]? = some ins ∧
            BeamcProofs.CertCheck.SrcProjSound.ProjMatches p ins := by
        simpa [hrs] using hidx
      have hrow_match : ∀ (idx : Nat) (h1 : idx < (r0 :: rs').length) p,
          (sp.val.filter (fun p => p.at == ssa_sym.sym.NONE))[idx]? = some p →
          ∃ ins, sb0.instrs.val[(r0 :: rs')[idx]]? = some ins ∧
            BeamcProofs.CertCheck.SrcProjSound.ProjMatches p ins := by
        intro idx h1 p hp
        obtain ⟨q, hss, b, k, sb, ins, hq, hrowq, hsbq, hinsq, hpm⟩ := hidx' idx h1
        rw [hp] at hq; cases hq
        have hltm : (r0 :: rs')[idx] < mP := hrl _ (by rw [hrs]; exact List.getElem_mem h1)
        obtain ⟨b0q, hb0q_pc, hbq_eq, hkq_eq⟩ := src_row_at_open_block0 hmP_max hopenM _ hltm hss hrowq
        rw [hb0_pc] at hb0q_pc; cases hb0q_pc
        rw [hbq_eq, hb0_cut, hsb_get] at hsbq; cases hsbq
        exact ⟨ins, by rwa [← hkq_eq], hpm⟩
      refine ⟨valOfStep, ?_, ?_, ?_, ?_⟩
      · intro w v x hwm hw4 hvn
        dsimp only [valOfStep]
        rw [dif_pos v.hBounds]
        have hu_eq : Std.U32.ofNatCore v.val v.hBounds = v := UScalar.eq_of_val_eq rfl
        rw [hu_eq, Nat.zero_min]
        by_cases hraw : BeamcProofs.SsaSym.Ext.RawId X.f v
        · rw [if_pos hraw]; exact hValEs w v x hwm hw4 hvn
        · rw [if_neg hraw, hσ0]; exact hRegTerm w v x hwm hw4 hvn hraw
      · intro idx h1 p hp x hx
        obtain ⟨ins, hins, hpm⟩ := hrow_match idx h1 p hp
        have hltm : (r0 :: rs')[idx] < mP := hrl _ (by rw [hrs]; exact List.getElem_mem h1)
        have hmin0 : min (r0 :: rs')[idx] mP = (r0 :: rs')[idx] := Nat.min_eq_left (Nat.le_of_lt hltm)
        have hmin1 : min ((r0 :: rs')[idx] + 1) mP = (r0 :: rs')[idx] + 1 := Nat.min_eq_left hltm
        have hsem := hσsem (r0 :: rs')[idx] hltm ins hins
        have hins_mem : ins ∈ sb0.instrs.val := List.mem_of_getElem? hins
        cases ins with
        | TupleGet dst tuple idx' =>
          obtain ⟨hpobj, hptag, hpsz, hpdst, hpoff⟩ := hpm
          obtain ⟨es, hlt, hreg_obj, hreg_dst, _⟩ := hsem
          have hnr_obj : ¬ BeamcProofs.SsaSym.Ext.RawId X.f tuple :=
            rf.row sb0 hsb_mem _ hins_mem (by simp) tuple
              (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])
          have hnr_dst : ¬ BeamcProofs.SsaSym.Ext.RawId X.f dst :=
            rf.dst sb0 hsb_mem _ hins_mem (by simp) dst (by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations])
          have hx_eq : x = .tuple es := by
            dsimp only [valOfStep] at hx
            rw [hpobj, dif_pos tuple.hBounds, show Std.U32.ofNatCore tuple.val tuple.hBounds = tuple from UScalar.eq_of_val_eq rfl,
              if_neg hnr_obj, hmin0, hreg_obj] at hx
            exact (Option.some.inj hx).symm
          refine ⟨es[idx'.val], .inl ⟨hptag, es, idx'.val, hlt, hx_eq, hpsz, hpoff, rfl⟩, ?_⟩
          dsimp only [valOfStep]
          rw [hpdst, dif_pos dst.hBounds, show Std.U32.ofNatCore dst.val dst.hBounds = dst from UScalar.eq_of_val_eq rfl,
            if_neg hnr_dst, hmin1, hreg_dst]
        | ConsHead dst list =>
          obtain ⟨hpobj, hptag, hpsz, hpdst, hpoff⟩ := hpm
          obtain ⟨hd, tl, hreg_obj, hreg_dst, _⟩ := hsem
          have hnr_obj : ¬ BeamcProofs.SsaSym.Ext.RawId X.f list :=
            rf.row sb0 hsb_mem _ hins_mem (by simp) list
              (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])
          have hnr_dst : ¬ BeamcProofs.SsaSym.Ext.RawId X.f dst :=
            rf.dst sb0 hsb_mem _ hins_mem (by simp) dst (by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations])
          have hx_eq : x = .cons hd tl := by
            dsimp only [valOfStep] at hx
            rw [hpobj, dif_pos list.hBounds, show Std.U32.ofNatCore list.val list.hBounds = list from UScalar.eq_of_val_eq rfl,
              if_neg hnr_obj, hmin0, hreg_obj] at hx
            exact (Option.some.inj hx).symm
          refine ⟨hd, .inr ⟨hptag, hd, tl, hx_eq, hpsz, .inl ⟨hpoff, rfl⟩⟩, ?_⟩
          dsimp only [valOfStep]
          rw [hpdst, dif_pos dst.hBounds, show Std.U32.ofNatCore dst.val dst.hBounds = dst from UScalar.eq_of_val_eq rfl,
            if_neg hnr_dst, hmin1, hreg_dst]
        | ConsTail dst list =>
          obtain ⟨hpobj, hptag, hpsz, hpdst, hpoff⟩ := hpm
          obtain ⟨hd, tl, hreg_obj, hreg_dst, _⟩ := hsem
          have hnr_obj : ¬ BeamcProofs.SsaSym.Ext.RawId X.f list :=
            rf.row sb0 hsb_mem _ hins_mem (by simp) list
              (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])
          have hnr_dst : ¬ BeamcProofs.SsaSym.Ext.RawId X.f dst :=
            rf.dst sb0 hsb_mem _ hins_mem (by simp) dst (by simp [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations])
          have hx_eq : x = .cons hd tl := by
            dsimp only [valOfStep] at hx
            rw [hpobj, dif_pos list.hBounds, show Std.U32.ofNatCore list.val list.hBounds = list from UScalar.eq_of_val_eq rfl,
              if_neg hnr_obj, hmin0, hreg_obj] at hx
            exact (Option.some.inj hx).symm
          refine ⟨tl, .inr ⟨hptag, hd, tl, hx_eq, hpsz, .inr ⟨hpoff, rfl⟩⟩, ?_⟩
          dsimp only [valOfStep]
          rw [hpdst, dif_pos dst.hBounds, show Std.U32.ofNatCore dst.val dst.hBounds = dst from UScalar.eq_of_val_eq rfl,
            if_neg hnr_dst, hmin1, hreg_dst]
        | _ => exact False.elim hpm
      · intro idx h1 p hp v hv
        obtain ⟨ins, hins, hpm⟩ := hrow_match idx h1 p hp
        have hltm : (r0 :: rs')[idx] < mP := hrl _ (by rw [hrs]; exact List.getElem_mem h1)
        have hmin0 : min (r0 :: rs')[idx] mP = (r0 :: rs')[idx] := Nat.min_eq_left (Nat.le_of_lt hltm)
        have hmin1 : min ((r0 :: rs')[idx] + 1) mP = (r0 :: rs')[idx] + 1 := Nat.min_eq_left hltm
        have hsem := hσsem (r0 :: rs')[idx] hltm ins hins
        dsimp only [valOfStep]
        by_cases hvb : v < 2 ^ UScalarTy.U32.numBits
        · rw [dif_pos hvb, dif_pos hvb, hmin0, hmin1]
          split
          · rfl
          · cases ins with
            | TupleGet dst tuple idx' =>
              obtain ⟨_, _, _, hpdst, _⟩ := hpm
              obtain ⟨_, _, _, _, hfr⟩ := hsem
              exact hfr _ (fun e => hv (by
                rw [hpdst]
                exact congrArg UScalar.val (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective X.entry e)))
            | ConsHead dst list =>
              obtain ⟨_, _, _, hpdst, _⟩ := hpm
              obtain ⟨_, _, _, _, hfr⟩ := hsem
              exact hfr _ (fun e => hv (by
                rw [hpdst]
                exact congrArg UScalar.val (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective X.entry e)))
            | ConsTail dst list =>
              obtain ⟨_, _, _, hpdst, _⟩ := hpm
              obtain ⟨_, _, _, _, hfr⟩ := hsem
              exact hfr _ (fun e => hv (by
                rw [hpdst]
                exact congrArg UScalar.val (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective X.entry e)))
            | _ => exact False.elim hpm
        · rw [dif_neg hvb, dif_neg hvb]
      · intro k1 k2 hle hno v
        let a := min k1 mP
        let b := min k2 mP
        have hab : a ≤ b := by omega
        have hbm : b ≤ mP := Nat.min_le_right _ _
        have hstep_eq : ∀ d, a + d ≤ b →
            ∀ r, (σs' (a + d)).frame.regs r = (σs' a).frame.regs r := by
          intro d
          induction d with
          | zero => intro _ _; rfl
          | succ d ih =>
            intro hd r
            have hnot : a + d ∉ rs := fun hm => hno (a + d) (by rwa [← hrs]) ⟨by omega, by omega⟩
            have hltm : a + d < mP := by omega
            obtain ⟨hss, b', k, sb, ln, hrowl, hsbl, hinsl⟩ := hline (a + d) hltm hnot
            obtain ⟨b0l, hb0l_pc, hbl_eq, hkl_eq⟩ := src_row_at_open_block0 hmP_max hopenM (a + d) hltm hss hrowl
            rw [hb0_pc] at hb0l_pc; cases hb0l_pc
            rw [hbl_eq, hb0_cut, hsb_get] at hsbl; cases hsbl
            have hfr := hσsem (a + d) hltm (.Line ln) (by rwa [← hkl_eq])
            rw [show a + (d + 1) = a + d + 1 by omega, hfr r, ih (by omega) r]
        have h := hstep_eq (b - a) (by omega)
        rw [show a + (b - a) = b by omega] at h
        dsimp only [valOfStep]
        by_cases hvb : v < 2 ^ UScalarTy.U32.numBits
        · rw [dif_pos hvb, dif_pos hvb]; split <;> [rfl; exact h _]
        · rw [dif_neg hvb, dif_neg hvb]
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  have hTermsM : stM.terms = st.terms := by
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
  have hTermsInM : ∀ t ∈ stM.terms.val, t.val < ar4.nodes.val.length := fun t ht =>
    hTermsIn t (by rwa [← hTermsM])
  have hTermTyM : ∀ t ∈ stM.terms.val, ((wArena ar4)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ∀ ty x, E'.valNode t.val = some (ty, x) → ty = .Term := fun t ht =>
    hTermTy t (by rwa [← hTermsM])
  have hTerms0M : ∀ t ∈ stM.terms.val, ((wArena ar4)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true :=
    fun t ht => hTerms0 t (by rwa [← hTermsM])
  have hValM : ∀ w v x, w ∈ stM.terms.val → ar4.nodes.val[w.val]? = some (.Val v) →
      E'.valNode w.val = some (.Term, x) → valOfStep 0 v.val = some x := fun w v x hw =>
    hVal w v x (by rwa [← hTermsM])
  have hbelow := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_below hsm
  have hTagsInM : ∀ e ∈ stM.tags.val, e.1 ∈ stM.terms.val := fun e he => by
    rw [hTermsM]
    rcases hbelow.2.1 e he with h | ⟨htm, _⟩
    · rw [htags0] at h; cases h
    · exact htm
  have hSizesInM : ∀ e ∈ stM.sizes.val, e.1 ∈ stM.terms.val := fun e he => by
    rw [hTermsM]
    rcases hbelow.2.2 e he with h | ⟨htm, _⟩
    · rw [hsizes0] at h; cases h
    · exact htm
  have ⟨htS, hzS⟩ := smSound ci ar0 w0 w1 ar3 ar4 st stM env rd lits Es hci (hci ▸ hsr) fa3.2.2.1 g34.1
    (fun ps h1 h2 => by
      dsimp only [BeamcProofs.SsaSym.Ext.EnvDenote, BeamcProofs.SsaSym.Ext.envOf] at hEnvEs ⊢
      rw [h1, h2]
      simpa [BeamcProofs.CertCheck.CutWalk.startP] using hEnvEs)
    hsm
  have nf0 : BeamcProofs.CertCheck.FactDefs.NodeFacts ar4 stM E'.valNode := by
    refine ⟨fun e he => hTermsIn e.1 (by rw [← hTermsM]; exact hTagsInM e he),
      fun e he => hTermsIn e.1 (by rw [← hTermsM]; exact hSizesInM e he),
      fun e he => by
        rcases hzS e he with h0 | ⟨hpos, _⟩
        · rw [hsizes0] at h0; cases h0
        · exact hpos,
      fun t v hv hvn => ⟨?_, ?_⟩⟩
    · intro e he het
      subst het
      rcases htS e he with h0 | ⟨hm, ov, hn, _, _, hf⟩
      · rw [htags0] at h0; cases h0
      · exact (hf v (hValEs e.1 ov v hm hn hvn)).2
    · intro e he het
      subst het
      rcases hzS e he with h0 | ⟨_, hm, ov, hn, _, _, hf⟩
      · rw [hsizes0] at h0; cases h0
      · exact hf v (hValEs e.1 ov v hm hn hvn)
  obtain ⟨npin', hmono, hco', hnf, hpw⟩ := srcProjsStartOb_of_valOf (valOfStep := valOfStep) (rows := rs)
    hasp (by rw [hps0]) nf0 hTagsInM hSizesInM hpw0 fa4 fa4s hco hviewZ
    (fun a x hx => hfin a x (hviewLe.1 a x hx)) hHasMem
    (fun M a x hM hx => hMem M a x hM (hviewLe.1 a x hx))
    hValM hTermTyM hTerms0M hTermsInM hflen hPw hStep hFrame hGap
  refine ⟨npin', hmono, hco', fun vn' hv => hnf vn' (fun t ht => hv t (by rwa [← hTermsM])), fun t p hp hpt => ?_⟩
  rw [← hEview]
  exact hpw t p hp hpt

/-- Soundness of `src_must_facts` (plus `RowsAt`, `RawFlow`, and `named` for `src_projs` at cut
start) for every cut-entry source state meeting `CutContract`'s position and safety conditions. -/
structure SmSound (X : CutCtx World) (c : Nat) : Prop where
  sm : ∀ (σs : State World),
    σs.currentModule = X.m →
    σs.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base (cutBlock X c) →
    BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs →
    ∀ ci ar0 w0 w1 ar3 ar4 st stM env rd lits (Es : BeamcProofs.SsaSym.Env),
      ci.val = c →
      StartRun X.f X.cert X.abi X.bifs c ar0 w0 w1 ar3 st env rd lits →
      ar3.overflow = false →
      ar3.nodes.val <+: ar4.nodes.val →
      (∀ ps : certcheck_mach.path_check.P, ps.env = env → ps.readable = rd →
        BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena ar3) Es X.f X.entry ps
          σs.frame.regs (cutBlock X c, 0)) →
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st = ok stM →
      BeamcProofs.CertCheck.SrcMustFacts.TagsSound ar4 st (fun ov => Es.val ov.val) stM.tags.val ∧
      BeamcProofs.CertCheck.SrcMustFacts.SizesSound ar4 st (fun ov => Es.val ov.val) stM.sizes.val
  rows : ∀ b, b < X.f.blocks.val.length →
    BeamcProofs.SsaSym.Ext.RowsAt X.names X.code X.m X.f X.base X.entry X.link b
  rf : BeamcProofs.SsaSym.Ext.RawFlow X.f
  named : ∀ d (hd : d < X.cert.contracts.val.length), ∀ v,
    BeamcProofs.CertCheck.StartCoh.Named (X.cert.contracts.val[d]).mach_locs.val v →
      v ≠ ssa_sym.sym.NONE.val

/-- **`Inv` at index 0**, its `lift`, `srcStartBlock`, `pf0`, `asp0`, and `smSound` proved: from the contract, the producer's machine
position (`tpc`), the preamble's reads (`StartReads`) and the run's prophecies. -/
theorem inv0_start {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {π : Nat → Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hC : CutContract X entryCsr pin c σs σt) (R : Reads) (gcG : GcGrows)
    (sd : StartSide X c pin cm ma σt) (pwAll : PairedWords X c pw)
    (pwT : ∀ pi ar0 w0, BeamcProofs.CertCheck.PendFreeStart.RetsTyped X.f (pw pi ar0 w0))
    (stat : ∀ Es : BeamcProofs.SsaSym.Env, BeamcProofs.SsaSym.EnvTyped X.f Es →
      Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (mean : ∀ d (hd : d < X.cert.contracts.val.length), ∀ x ∈ (X.cert.contracts.val[d]).mach_locs.val,
      BeamcProofs.CertCheck.StartWords.SimpleMean x.2)
    (facts : ∀ d (hd : d < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[d]).facts.val = [])
    (tpc : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits → TgtPc X W pin ci σt y)
    (reads : BeamcProofs.CertCheck.PendFreeStart.StartReads X c)
    (smSound : SmSound X c) :
    Inv X entryCsr pin cm ma pw W c π 0 σs σt :=
  inv0 hC R gcG (fun _ _ _ _ hpc hci hacc b hb => by
    rw [← hci]; exact srcStartBlock_of hpc hacc b hb) sd
    (startLift_of sd.mem pwAll) tpc reads pwT
    (srcProjsStartOb_of hC stat mean facts smSound.rows smSound.rf smSound.named
      (smSound.sm σs hC.2.1 hC.2.2.1 hC.2.2.2.2.2.2.1))
    (fun ci ar0 w0 w1 ar3 ar4 st stM env rd lits Es hci hsr hno3 hpre henv hsmust =>
      let ⟨ht, hz⟩ := smSound.sm σs hC.2.1 hC.2.2.1 hC.2.2.2.2.2.2.1
        ci ar0 w0 w1 ar3 ar4 st stM env rd lits Es hci hsr hno3 hpre henv hsmust
      ⟨ht, hz, fun w ov hwm hnode => by
        subst hci
        have hsr' := hsr
        obtain ⟨hc_lt, _, _, _, _, _, _, _, _, _, _, v14, _, _,
          _, _, _, _, _, _, _, _, _, henv_res, hv14_res, hmr_res, _⟩ := hsr'
        have hsw := (BeamcProofs.CertCheck.StartWords.startRun_words hc_lt (mean ci.val hc_lt)
          (fun hi => facts ci.val hi) hsr).1
        obtain ⟨l, lane, u, hmem_loc, hty_u, har3_node⟩ := hsw.terms w hwm
        have hov_eq : u = ov := by
          have hsub := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre (har3_node hno3)
          rw [hnode] at hsub; cases hsub; rfl
        subst hov_eq
        have hu_lt : u.val < X.f.val_types.val.length := (List.getElem?_eq_some_iff.mp hty_u).1
        have hlen_v14 : v14.val.length = X.f.val_types.val.length := by
          rw [BeamcProofs.CertCheck.SegprodGcStub.resize_new_false hv14_res, List.length_replicate]; rfl
        have hrd_u : rd.val[u.val]? = some true :=
          BeamcProofs.CertCheck.StartReadsOf.mark_readable_marks (mean ci.val hc_lt) hlen_v14
            hmr_res l lane u hmem_loc hu_lt
            (fun heq => smSound.named ci.val hc_lt u.val ⟨l, lane, u, hmem_loc, rfl⟩ (by rw [heq]))
        have henv_u : env.val[u.val]? = some ssa_sym.sym.NONE := by
          have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
            (alloc.vec.Vec.len X.f.val_types) ssa_sym.sym.NONE rfl
          rw [henv_res] at spec
          have content : env.val = List.replicate X.f.val_types.val.length ssa_sym.sym.NONE := by
            simpa [List.resize] using (WP.spec_ok env).mp spec
          rw [content, List.getElem?_replicate, ite_eq_left hu_lt]
        exact ⟨henv_u, hrd_u⟩⟩)

/-! ## General soundness of `src_must_facts` from `SafeFrom` and `RowsAt` -/

section SmSoundProof

open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.SsaSym.Ext (EnvDenote RawFlow RawId RowsAt envOf)
open BeamcProofs.CertCheck.SrcMustFacts (PrefixSound SizesSound TagsSound srcMustStep_sound)

/-- Resolve an alias chain by taking the last matching binding in `aliases`. -/
private def smResolve (aliases : List (Std.U32 × Std.U32)) (v : Std.U32) : Std.U32 :=
  match aliases.reverse.find? (fun p => p.1 == v) with
  | some (_, ov) => ov
  | none => v

private theorem smResolve_append_none (aliases : List (Std.U32 × Std.U32)) (dst v : Std.U32) :
    smResolve (aliases ++ [(dst, ssa_sym.sym.NONE)]) v =
      if v = dst then ssa_sym.sym.NONE else smResolve aliases v := by
  unfold smResolve
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  by_cases h : v = dst
  · subst h
    simp
  · have hne : (dst == v) = false := by
      rw [beq_eq_false_iff_ne]
      exact Ne.symm h
    simp [hne, h]

private theorem smResolve_append_find_none {aliases added : List (Std.U32 × Std.U32)} {v : Std.U32}
    (hf : added.reverse.find? (fun p => p.1 == v) = none) :
    smResolve (aliases ++ added) v = smResolve aliases v := by
  unfold smResolve
  rw [List.reverse_append, List.find?_append, hf]
  rfl

private theorem smResolve_append_find_some {aliases added : List (Std.U32 × Std.U32)} {v ov : Std.U32}
    (hf : added.reverse.find? (fun p => p.1 == v) = some (v, ov)) :
    smResolve (aliases ++ added) v = ov := by
  unfold smResolve
  rw [List.reverse_append, List.find?_append, hf]
  rfl

private theorem safeFrom_of_next {S : Type} {step : BeamcProofs.Opt.FullPassSound.StepFn S}
    {s t : S} {tr : BeamcProofs.Spec.Trace}
    (hs : BeamcProofs.Top.SafeFrom step s) (hn : step s = .next tr t) :
    BeamcProofs.Top.SafeFrom step t := by
  intro n trace u seg
  exact hs (n + 1) (tr ++ trace) u (.cons (BeamcProofs.Top.resumeStep_next hn) seg)

private theorem bodyExt_length {ctx : ExtCtx} {f : BeamcCore.Opt.ssa.SsaFunction}
    {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId} {link : Link}
    {resume : Option FullSsa.Edge} :
    ∀ {ins : List BeamcCore.Opt.ssa.SsaInstr} {rows : List FullSsa.Block},
      bodyExt ctx f base entry link resume ins = some rows →
      rows.length = ins.length
  | [], rows, h => by
    simp [bodyExt] at h; subst h; rfl
  | i :: rest, rows, h => by
    unfold bodyExt at h
    cases h1 : instrExt ctx f base entry i link (if rest = [] then resume else none) with
    | none => simp [List.isEmpty_iff, h1] at h
    | some row =>
      cases h2 : bodyExt ctx f base entry link resume rest with
      | none => simp [List.isEmpty_iff, h1, h2] at h
      | some rows' =>
        simp [List.isEmpty_iff, h1, h2] at h
        subst h
        simp [bodyExt_length h2]

private theorem bodyExt_get {ctx : ExtCtx} {f : BeamcCore.Opt.ssa.SsaFunction}
    {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId} {link : Link}
    {resume : Option FullSsa.Edge} :
    ∀ {ins : List BeamcCore.Opt.ssa.SsaInstr} {rows : List FullSsa.Block}
      {idx : Nat} {si : BeamcCore.Opt.ssa.SsaInstr},
      bodyExt ctx f base entry link resume ins = some rows →
      ins[idx]? = some si →
      ∃ row, rows[idx]? = some row ∧
        instrExt ctx f base entry si link
          (if idx + 1 = ins.length then resume else none) = some row
  | [], _, _, _, _, hi => by cases hi
  | i :: rest, rows, 0, si, h, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    unfold bodyExt at h
    cases h1 : instrExt ctx f base entry i link (if rest = [] then resume else none) with
    | none => simp [List.isEmpty_iff, h1] at h
    | some row =>
      cases h2 : bodyExt ctx f base entry link resume rest with
      | none => simp [List.isEmpty_iff, h1, h2] at h
      | some rows' =>
        simp [List.isEmpty_iff, h1, h2] at h
        subst h
        refine ⟨row, rfl, ?_⟩
        have : (0 + 1 = (i :: rest).length) ↔ rest = [] := by
          cases rest <;> simp
        simpa [this] using h1
  | i :: rest, rows, idx + 1, si, h, hi => by
    simp only [List.getElem?_cons_succ] at hi
    unfold bodyExt at h
    cases h1 : instrExt ctx f base entry i link (if rest = [] then resume else none) with
    | none => simp [List.isEmpty_iff, h1] at h
    | some row0 =>
      cases h2 : bodyExt ctx f base entry link resume rest with
      | none => simp [List.isEmpty_iff, h1, h2] at h
      | some rows' =>
        simp [List.isEmpty_iff, h1, h2] at h
        subst h
        obtain ⟨row, hrow, hins⟩ := bodyExt_get h2 hi
        refine ⟨row, by simpa using hrow, ?_⟩
        have : (idx + 1 + 1 = (i :: rest).length) ↔ (idx + 1 = rest.length) := by
          simp [Nat.add_right_cancel_iff]
        simpa [this] using hins

private theorem rowsAt_instr {names : ExtCtx} {code : FullSsa.Program} {m : Nat}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {blk idx : Nat} {b : BeamcCore.Opt.ssa.SsaBlock}
    {si : BeamcCore.Opt.ssa.SsaInstr}
    (hr : RowsAt names code m f base entry link blk)
    (hb : f.blocks.val[blk]? = some b) (hi : b.instrs.val[idx]? = some si) :
    ∃ row, (code.blocks m)[blockPc f base blk + idx]? = some row ∧
      instrExt names f base entry si link
        (if idx + 1 = b.instrs.val.length then resumeEdge f base entry b.term else none) = some row := by
  obtain ⟨b', rows, hb', hblk, hcode⟩ := hr
  rw [hb] at hb'; cases hb'
  unfold blockExt at hblk
  cases hbody : bodyExt names f base entry link (resumeEdge f base entry b.term) b.instrs.val with
  | none => simp [hbody] at hblk
  | some body =>
    cases htail : termBlockExt f base entry b.term link (blockPc f base blk + b.instrs.val.length) with
    | none => simp [hbody, htail] at hblk
    | some tail =>
      simp [hbody, htail] at hblk
      subst hblk
      obtain ⟨row, hrow, hins⟩ := bodyExt_get hbody hi
      have hlen : body.length = b.instrs.val.length := bodyExt_length hbody
      have hlt : idx < body.length := by
        rw [hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
      refine ⟨row, hcode idx row (by rw [List.getElem?_append_left hlt]; exact hrow), hins⟩

private theorem rowsAt_tail {names : ExtCtx} {code : FullSsa.Program} {m : Nat}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {blk : Nat} {b : BeamcCore.Opt.ssa.SsaBlock}
    (hr : RowsAt names code m f base entry link blk)
    (hb : f.blocks.val[blk]? = some b) :
    ∃ tail, (code.blocks m)[blockPc f base blk + b.instrs.val.length]? = some tail ∧
      termBlockExt f base entry b.term link (blockPc f base blk + b.instrs.val.length) = some tail := by
  obtain ⟨b', rows, hb', hblk, hcode⟩ := hr
  rw [hb] at hb'; cases hb'
  unfold blockExt at hblk
  cases hbody : bodyExt names f base entry link (resumeEdge f base entry b.term) b.instrs.val with
  | none => simp [hbody] at hblk
  | some body =>
    cases htail : termBlockExt f base entry b.term link (blockPc f base blk + b.instrs.val.length) with
    | none => simp [hbody, htail] at hblk
    | some tail =>
      simp [hbody, htail] at hblk
      subst hblk
      have hlen : body.length = b.instrs.val.length := bodyExt_length hbody
      refine ⟨tail, hcode b.instrs.val.length tail ?_, rfl⟩
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl

private theorem foldl_write_spec {entry : List BeamcCore.Opt.ssa.ValId} :
    ∀ (pairs : List (Std.U32 × Std.U32)) (vals : List (Nat × FullVal))
      (regs0 regs : RegFile) (w : Std.U32),
      List.Forall₂ (fun (p : Std.U32 × Std.U32) (q : Nat × FullVal) =>
        q.1 = slot entry p.1 ∧ regs0 (slot entry p.2) = some q.2) pairs vals →
      (vals.foldl (fun r (dst, val) => r.write dst val) regs) (slot entry w) =
        match pairs.reverse.find? (fun p => p.1 == w) with
        | some (_, av) => regs0 (slot entry av)
        | none => regs (slot entry w)
  | [], [], _, regs, _, .nil => rfl
  | (pk, av) :: ps, (dst, val) :: vs, regs0, regs, w, .cons ⟨hdst, hval⟩ hrest => by
    subst hdst
    simp only [List.foldl_cons, List.reverse_cons, List.find?_append]
    rw [foldl_write_spec ps vs regs0 (regs.write (slot entry pk) val) w hrest]
    cases hf : ps.reverse.find? (fun p => p.1 == w) with
    | some p => simp
    | none =>
      simp only [List.find?_cons, List.find?_nil]
      by_cases hw : pk = w
      · subst hw
        simp [RegFile.write, hval]
      · have hne : (pk == w) = false := by rw [beq_eq_false_iff_ne]; exact hw
        have hsn : slot entry pk ≠ slot entry w := fun h => hw (slot_injective entry h)
        simp [hne, RegFile.write, hsn]

private theorem forall₂_app {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₁' : List α} {l₂ l₂' : List β},
      List.Forall₂ R l₁ l₂ → List.Forall₂ R l₁' l₂' → List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂')
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons hr h1, h2 => .cons hr (forall₂_app h1 h2)

private theorem forall₂_rev {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₁.reverse l₂.reverse
  | _, _, .nil => .nil
  | _, _, .cons hr hrest => by
    rw [List.reverse_cons, List.reverse_cons]
    exact forall₂_app (forall₂_rev hrest) (.cons hr .nil)

private theorem foldl_write_regs {entry : List BeamcCore.Opt.ssa.ValId}
    {pairs : List (Std.U32 × Std.U32)} {vals : List (Nat × FullVal)}
    {regs : RegFile} {w : Std.U32}
    (h : List.Forall₂ (fun (p : Std.U32 × Std.U32) (q : Nat × FullVal) =>
      q.1 = slot entry p.1 ∧ regs (slot entry p.2) = some q.2) pairs vals) :
    (vals.foldl (fun r (dst, val) => r.write dst val) regs) (slot entry w) =
      match pairs.reverse.find? (fun p => p.1 == w) with
      | some (_, av) => regs (slot entry av)
      | none => regs (slot entry w) :=
  foldl_write_spec pairs vals regs regs w h

/-- Step invariant for `src_must_facts`'s straight-line source prefix. -/
private def SmAt (X : CutCtx World) (rd : alloc.vec.Vec Bool) (env : alloc.vec.Vec Std.U32)
    (Es : BeamcProofs.SsaSym.Env) (blk idx : Nat) (aliases : List (Std.U32 × Std.U32)) : Prop :=
  ∃ (σ : State World) (b : BeamcCore.Opt.ssa.SsaBlock),
    X.f.blocks.val[blk]? = some b ∧
    idx ≤ b.instrs.val.length ∧
    σ.currentModule = X.m ∧
    σ.frame.point.pc = blockPc X.f X.base blk + idx ∧
    BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ ∧
    (∀ v ov, smResolve aliases v = ov →
      ov ≠ ssa_sym.sym.NONE →
      rd.val[ov.val]? = some true →
      env.val[ov.val]? = some ssa_sym.sym.NONE →
      ¬ RawId X.f ov →
      σ.frame.regs (slot X.entry v) = Es.val ov.val) ∧
    (∀ v ov, smResolve aliases v = ov →
      ov ≠ ssa_sym.sym.NONE →
      (RawId X.f v ↔ RawId X.f ov))

/-- **General soundness of `src_must_facts`** from `SafeFrom`, `RowsAt`, `RawFlow`, and `StartRun`:
no new TCB and no new premise at `Top/CutFollowedProg.lean`. -/
theorem smSound_of_rows {X : CutCtx World} {c : Nat}
    (rows : ∀ b, b < X.f.blocks.val.length → RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (rf : RawFlow X.f)
    (mean : ∀ d (hd : d < X.cert.contracts.val.length), ∀ x ∈ (X.cert.contracts.val[d]).mach_locs.val,
      BeamcProofs.CertCheck.StartWords.SimpleMean x.2)
    (facts : ∀ d (hd : d < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[d]).facts.val = [])
    (typed : ∀ d (hd : d < X.cert.contracts.val.length), ∀ v,
      BeamcProofs.CertCheck.StartCoh.Named (X.cert.contracts.val[d]).mach_locs.val v →
        ∃ t, X.f.val_types.val[v]? = some t)
    (named : ∀ d (hd : d < X.cert.contracts.val.length), ∀ v,
      BeamcProofs.CertCheck.StartCoh.Named (X.cert.contracts.val[d]).mach_locs.val v →
        v ≠ ssa_sym.sym.NONE.val) :
    SmSound X c := by
  refine ⟨?_, rows, rf, named⟩
  intro σs hmod hpc hsafe ci ar0 w0 w1 ar3 ar4 st stM env rd lits Es hci hsr hno3 hpre henv hsmust
  subst hci
  let ev (ov : Std.U32) : Option FullVal :=
    if ov ≠ ssa_sym.sym.NONE ∧ rd.val[ov.val]? = some true ∧
       env.val[ov.val]? = some ssa_sym.sym.NONE
    then Es.val ov.val
    else none
  have hstep_prim_one : ∀ {blk idx : Nat} {b : BeamcCore.Opt.ssa.SsaBlock}
      {aliases : List (Std.U32 × Std.U32)} {σ : State World} {op : BeamcProofs.Spec.Prim}
      {args : List FullSsa.Operand} {dst : Std.U32},
      SmAt X rd env Es blk idx aliases →
      X.f.blocks.val[blk]? = some b →
      idx < b.instrs.val.length →
      σ.currentModule = X.m →
      σ.frame.point.pc = blockPc X.f X.base blk + idx →
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ →
      (∀ v ov, smResolve aliases v = ov → ov ≠ ssa_sym.sym.NONE →
        rd.val[ov.val]? = some true → env.val[ov.val]? = some ssa_sym.sym.NONE →
        ¬ RawId X.f ov → σ.frame.regs (slot X.entry v) = Es.val ov.val) →
      (∀ v ov, smResolve aliases v = ov → ov ≠ ssa_sym.sym.NONE →
        (RawId X.f v ↔ RawId X.f ov)) →
      (X.code.blocks X.m)[blockPc X.f X.base blk + idx]? =
        some (.prim ⟨op, args, [slot X.entry dst], none⟩) →
      (∀ vs exc proc tr, op.eval X.runtime X.m σ.process vs ≠ .failed exc proc tr) →
      SmAt X rd env Es blk (idx + 1) (aliases ++ [(dst, ssa_sym.sym.NONE)]) := by
    intro blk idx b aliases σ op args dst _ hb hlt hmod' hpc' hsafe' hregs' hraw' hcode hnf
    have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
    simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim] at hns ⊢
    cases hread : args.mapM (FullSsa.Operand.read σ.frame.regs) with
    | none => simp [hread] at hns
    | some vs =>
      cases heval : op.eval X.runtime X.m σ.process vs with
      | malformed => simp [hread, heval] at hns
      | failed exc proc tr => exact absurd heval (hnf vs exc proc tr)
      | values defs proc tr =>
        cases hbind : FullSsa.bindResults σ.frame.regs [slot X.entry dst] defs with
        | none => simp [hread, heval, hbind] at hns
        | some regs' =>
          have hstep : FullSsa.step X.runtime X.code σ =
              .next tr ({ σ with process := proc }.advance.withRegs regs') := by
            simp [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim, hread, heval, hbind]
          have hreg_other : ∀ r, r ≠ slot X.entry dst → regs' r = σ.frame.regs r := by
            intro r hr
            unfold FullSsa.bindResults at hbind
            split at hbind
            · simp only [Option.some.injEq] at hbind
              cases defs with
              | nil => cases ‹1 = 0›
              | cons d ds =>
                cases ds with
                | nil =>
                  rw [← hbind]
                  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
                    RegFile.write]
                  exact ite_eq_right hr.symm
                | cons _ _ => simp at ‹1 = _›
            · cases hbind
          refine ⟨{ σ with process := proc }.advance.withRegs regs', b, hb, by omega,
            hmod', by simp only [State.withRegs, State.advance, State.atPc, hpc']; omega, safeFrom_of_next hsafe' hstep, ?_, ?_⟩
          · intro v ov hr hne hrd henv' hnr
            rw [smResolve_append_none] at hr
            split at hr
            · exact absurd hr.symm hne
            · rename_i hvd
              simp only [State.withRegs, State.advance]
              rw [hreg_other (slot X.entry v) (fun h => hvd (slot_injective X.entry h))]
              exact hregs' v ov hr hne hrd henv' hnr
          · intro v ov hr hne
            rw [smResolve_append_none] at hr
            split at hr
            · exact absurd hr.symm hne
            · exact hraw' v ov hr hne
  have hstep_silent : ∀ {blk idx : Nat} {b : BeamcCore.Opt.ssa.SsaBlock}
      {aliases : List (Std.U32 × Std.U32)},
      SmAt X rd env Es blk idx aliases →
      X.f.blocks.val[blk]? = some b →
      idx < b.instrs.val.length →
      (∃ cost, (X.code.blocks X.m)[blockPc X.f X.base blk + idx]? = some (.control (.checkReductions cost))) ∨
      (∃ op args, (X.code.blocks X.m)[blockPc X.f X.base blk + idx]? = some (.prim ⟨op, args, [], none⟩) ∧
        ∀ proc vs exc proc' tr, op.eval X.runtime X.m proc vs ≠ .failed exc proc' tr) →
      SmAt X rd env Es blk (idx + 1) aliases := by
    intro blk idx b aliases hat hb hlt hform
    obtain ⟨σ, b', hb', -, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
    rw [hb] at hb'; cases hb'
    have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
    rcases hform with ⟨cost, hcode⟩ | ⟨op, args, hcode, hnf⟩
    · have hstep : FullSsa.step X.runtime X.code σ =
          .next (σ.charge X.runtime cost).1 (σ.charge X.runtime cost).2.advance := by
        simp [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execTerm]
      refine ⟨(σ.charge X.runtime cost).2.advance, b, hb, by omega,
        by simp only [State.advance, State.atPc, State.charge]; exact hmod',
        by simp only [State.advance, State.atPc, State.charge]; rw [hpc']; omega,
        safeFrom_of_next hsafe' hstep,
        fun v ov hr hne hrd henv' hnr => by
          simp only [State.advance, State.charge]
          exact hregs' v ov hr hne hrd henv' hnr, hraw'⟩
    · simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim] at hns
      cases hread : args.mapM (FullSsa.Operand.read σ.frame.regs) with
      | none => simp [hread] at hns
      | some vs =>
        cases heval : op.eval X.runtime X.m σ.process vs with
        | malformed => simp [hread, heval] at hns
        | failed exc proc tr => exact absurd heval (hnf σ.process vs exc proc tr)
        | values defs proc tr =>
          cases hbind : FullSsa.bindResults σ.frame.regs [] defs with
          | none => simp [hread, heval, hbind] at hns
          | some regs' =>
            have hregs_eq : regs' = σ.frame.regs := by
              unfold FullSsa.bindResults at hbind
              split at hbind
              · cases defs with
                | nil => simp at hbind; exact hbind.symm
                | cons _ _ => simp at ‹0 = _›
              · cases hbind
            subst hregs_eq
            have hstep : FullSsa.step X.runtime X.code σ =
                .next tr ({ σ with process := proc }.advance.withRegs σ.frame.regs) := by
              simp [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim, hread, heval, hbind]
            exact ⟨{ σ with process := proc }.advance.withRegs σ.frame.regs, b, hb, by omega,
              hmod', by simp only [State.withRegs, State.advance, State.atPc, hpc']; omega, safeFrom_of_next hsafe' hstep,
              fun v ov hr hne hrd henv' hnr => by
                simp only [State.withRegs, State.advance]
                exact hregs' v ov hr hne hrd henv' hnr, hraw'⟩
  let ps : PrefixSound X.f ev := {
    At := SmAt X rd env Es
    tupleGet := by
      intro blk idx b dst tuple tidx aliases ov hb hi hat hov
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hilt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨row, hcode, hins⟩ := rowsAt_instr (rows blk hblt) hb hi
      simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
      cases hins
      obtain ⟨σ, b', hb', -, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
      rw [hb] at hb'; cases hb'
      refine ⟨fun val hev => ?_, ?_⟩
      · simp only [ev] at hev
        split_ifs at hev with hcond
        obtain ⟨hne, hrd, henv'⟩ := hcond
        have hr_eq : smResolve aliases tuple = ov := by
          unfold smResolve
          cases hfind : aliases.reverse.find? (fun p => p.1 == tuple) with
          | none => simp only [hfind] at hov; exact hov.symm
          | some p => simp only [hfind] at hov; exact hov.symm
        have hnr_t : ¬ RawId X.f tuple :=
          rf.row b (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hi) (by intro d a x h; cases h)
            tuple (by simp [BeamcProofs.SsaSym.Ext.symOperands, instrOperands])
        have hnr : ¬ RawId X.f ov := fun h => hnr_t ((hraw' tuple ov hr_eq hne).mpr h)
        have hreg := hregs' tuple ov hr_eq hne hrd henv' hnr
        have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
        simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim,
          List.mapM_cons, List.mapM_nil, FullSsa.Operand.read, operand, hreg, hev,
          Option.pure_def, Option.bind_some, Option.bind_eq_bind] at hns
        cases val with
        | tuple es =>
          have hge_eval : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
              (BeamcProofs.Spec.Prim.tupleGet tidx.val) [.tuple es] =
              match es[tidx.val]? with | some v => .values [v] σ.process | none => .malformed := rfl
          rw [hge_eval] at hns
          cases hge : es[tidx.val]? with
          | none => simp only [hge] at hns; exact absurd rfl hns
          | some _ => exact ⟨es, rfl, (List.getElem?_eq_some_iff.mp hge).1⟩
        | int x | atom x | nil | bool x | floatBits x | matchCtx x | rawStacktrace x | i64 x | f64 x
        | cons _ _ | bitstring x | map x | fn _ _ | record _ _ | pid x | port x | ref x =>
          rw [show BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
              (BeamcProofs.Spec.Prim.tupleGet tidx.val) [_] = .malformed from by
                change BeamcProofs.Spec.PrimOutcome.malformed = _; rfl] at hns
          exact absurd rfl hns
      · exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs exc proc tr h => by
            cases vs with
            | nil =>
              have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                  (BeamcProofs.Spec.Prim.tupleGet tidx.val) [] = .malformed := rfl
              rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | cons v2 vs'' =>
                cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h
              | nil =>
                cases v1 with
                | tuple es =>
                  have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                      (BeamcProofs.Spec.Prim.tupleGet tidx.val) [.tuple es] =
                      match es[tidx.val]? with | some v => .values [v] σ.process | none => .malformed := rfl
                  rw [this] at h
                  cases hge : es[tidx.val]? <;> rw [hge] at h <;> cases h
                | _ =>
                  simp only [BeamcProofs.Spec.Prim.eval] at h
                  cases h)
    consHead := by
      intro blk idx b dst list aliases ov hb hi hat hov
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hilt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨row, hcode, hins⟩ := rowsAt_instr (rows blk hblt) hb hi
      simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
      cases hins
      obtain ⟨σ, b', hb', -, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
      rw [hb] at hb'; cases hb'
      refine ⟨fun val hev => ?_, ?_⟩
      · simp only [ev] at hev
        split_ifs at hev with hcond
        obtain ⟨hne, hrd, henv'⟩ := hcond
        have hr_eq : smResolve aliases list = ov := by
          unfold smResolve
          cases hfind : aliases.reverse.find? (fun p => p.1 == list) with
          | none => simp only [hfind] at hov; exact hov.symm
          | some p => simp only [hfind] at hov; exact hov.symm
        have hnr_l : ¬ RawId X.f list :=
          rf.row b (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hi) (by intro d a x h; cases h)
            list (by simp [BeamcProofs.SsaSym.Ext.symOperands, instrOperands])
        have hnr : ¬ RawId X.f ov := fun h => hnr_l ((hraw' list ov hr_eq hne).mpr h)
        have hreg := hregs' list ov hr_eq hne hrd henv' hnr
        have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
        simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim,
          List.mapM_cons, List.mapM_nil, FullSsa.Operand.read, operand, hreg, hev,
          Option.pure_def, Option.bind_some, Option.bind_eq_bind] at hns
        cases val with
        | cons h t => exact ⟨h, t, rfl⟩
        | _ =>
          simp only [BeamcProofs.Spec.Prim.eval] at hns
          exact absurd rfl hns
      · exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs exc proc tr h => by
            cases vs with
            | nil =>
              have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                  BeamcProofs.Spec.Prim.consHead [] = .malformed := rfl
              rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | cons v2 vs'' =>
                cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h
              | nil =>
                cases v1 with
                | cons hd tl =>
                  have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                      BeamcProofs.Spec.Prim.consHead [.cons hd tl] = .values [hd] σ.process := rfl
                  rw [this] at h; cases h
                | _ =>
                  simp only [BeamcProofs.Spec.Prim.eval] at h
                  cases h)
    consTail := by
      intro blk idx b dst list aliases ov hb hi hat hov
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hilt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨row, hcode, hins⟩ := rowsAt_instr (rows blk hblt) hb hi
      simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
      cases hins
      obtain ⟨σ, b', hb', -, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
      rw [hb] at hb'; cases hb'
      refine ⟨fun val hev => ?_, ?_⟩
      · simp only [ev] at hev
        split_ifs at hev with hcond
        obtain ⟨hne, hrd, henv'⟩ := hcond
        have hr_eq : smResolve aliases list = ov := by
          unfold smResolve
          cases hfind : aliases.reverse.find? (fun p => p.1 == list) with
          | none => simp only [hfind] at hov; exact hov.symm
          | some p => simp only [hfind] at hov; exact hov.symm
        have hnr_l : ¬ RawId X.f list :=
          rf.row b (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hi) (by intro d a x h; cases h)
            list (by simp [BeamcProofs.SsaSym.Ext.symOperands, instrOperands])
        have hnr : ¬ RawId X.f ov := fun h => hnr_l ((hraw' list ov hr_eq hne).mpr h)
        have hreg := hregs' list ov hr_eq hne hrd henv' hnr
        have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
        simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execPrim,
          List.mapM_cons, List.mapM_nil, FullSsa.Operand.read, operand, hreg, hev,
          Option.pure_def, Option.bind_some, Option.bind_eq_bind] at hns
        cases val with
        | cons h t => exact ⟨h, t, rfl⟩
        | _ =>
          simp only [BeamcProofs.Spec.Prim.eval] at hns
          exact absurd rfl hns
      · exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs exc proc tr h => by
            cases vs with
            | nil =>
              have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                  BeamcProofs.Spec.Prim.consTail [] = .malformed := rfl
              rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | cons v2 vs'' =>
                cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h
              | nil =>
                cases v1 with
                | cons hd tl =>
                  have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process
                      BeamcProofs.Spec.Prim.consTail [.cons hd tl] = .values [tl] σ.process := rfl
                  rw [this] at h; cases h
                | _ =>
                  simp only [BeamcProofs.Spec.Prim.eval] at h
                  cases h)
    silent := by
      intro blk idx b si aliases hb hi hkind hat
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hilt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨row, hcode, hins⟩ := rowsAt_instr (rows blk hblt) hb hi
      cases si <;> simp only at hkind hins
      case RedsCheck cost =>
        cases hins; exact hstep_silent hat hb hilt (.inl ⟨cost.val, hcode⟩)
      case HeapCheck words =>
        simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
        cases hins; exact hstep_silent hat hb hilt (.inr ⟨.gcSafepoint words.val, [], hcode,
          fun _ vs _ _ _ h => by
            cases vs <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h⟩)
      case Line _ =>
        simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
        cases hins; exact hstep_silent hat hb hilt (.inr ⟨.discard, [.constant .nil], hcode,
          fun _ vs _ _ _ h => by
            cases vs with
            | nil => simp only [BeamcProofs.Spec.Prim.eval] at h; cases h
            | cons _ vs' => cases vs' <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h⟩)
    pureDef := by
      intro blk idx b si dst aliases hb hi hkind hat
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hilt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨row, hcode, hins⟩ := rowsAt_instr (rows blk hblt) hb hi
      obtain ⟨σ, b', hb', -, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
      rw [hb] at hb'; cases hb'
      cases si <;> simp only at hkind hins
      case ConstSmall d n =>
        subst hkind
        have hrow_eq : ∃ v, row = .prim ⟨.move, [.constant v], [slot X.entry d], none⟩ := by
          simp only [instrExt, callEdge] at hins
          have h_def : instr X.f X.base X.entry (.ConstSmall d n) X.link = none ∨
              ∃ v, instr X.f X.base X.entry (.ConstSmall d n) X.link =
                some (.prim ⟨.move, [.constant v], [slot X.entry d], none⟩) := by
            unfold instr
            simp only [Bind.bind, Option.bind]
            split
            · exact .inl rfl
            · rename_i v _; exact .inr ⟨v, rfl⟩
          rcases h_def with hnone | ⟨v, hsome⟩
          · simp [hnone] at hins
          · simp [hsome, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
            exact ⟨v, hins.symm⟩
        obtain ⟨v, hrow_v⟩ := hrow_eq; subst hrow_v
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [v1] = .values [v1] σ.process := rfl; rw [this] at h; cases h
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      case ConstAtom d a =>
        subst hkind; simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins; cases hins
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [v1] = .values [v1] σ.process := rfl; rw [this] at h; cases h
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      case ConstNil d =>
        subst hkind; simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins; cases hins
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [v1] = .values [v1] σ.process := rfl; rw [this] at h; cases h
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      case ConstFloatBits d bits =>
        subst hkind
        have hrow_eq : ∃ v, row = .prim ⟨.move, [.constant v], [slot X.entry d], none⟩ := by
          cases hi' : instr X.f X.base X.entry (.ConstFloatBits d bits) X.link with
          | none => simp only [instrExt, hi'] at hins; cases hins
          | some act =>
            rcases instr_floatBits_shape hi' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              (simp only [instrExt, hi', primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins; exact ⟨_, (Option.some.inj hins).symm⟩)
        obtain ⟨v, hrow_v⟩ := hrow_eq; subst hrow_v
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [v1] = .values [v1] σ.process := rfl; rw [this] at h; cases h
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      case ConstLiteral d id =>
        subst hkind
        have hrow_eq : ∃ v, row = .prim ⟨.move, [.constant v], [slot X.entry d], none⟩ := by
          cases hi' : instr X.f X.base X.entry (.ConstLiteral d id) X.link with
          | none => simp only [instrExt, hi'] at hins; cases hins
          | some act =>
            obtain ⟨_, v, _, rfl⟩ := instr_literal_shape hi'
            simp only [instrExt, hi', primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins
            exact ⟨v, (Option.some.inj hins).symm⟩
        obtain ⟨v, hrow_v⟩ := hrow_eq; subst hrow_v
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .move [v1] = .values [v1] σ.process := rfl; rw [this] at h; cases h
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h)
      case BoxI64 d src =>
        subst hkind; simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins; cases hins
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            cases vs with
            | nil => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .boxI64 [] = .malformed := rfl; rw [this] at h; cases h
            | cons v1 vs' =>
              cases vs' with
              | cons _ _ => cases v1 <;> simp only [BeamcProofs.Spec.Prim.eval] at h <;> cases h
              | nil =>
                cases v1 with
                | i64 x => have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .boxI64 [.i64 x] = .values [.int x.toInt] σ.process := rfl; rw [this] at h; cases h
                | _ => simp only [BeamcProofs.Spec.Prim.eval] at h; cases h)
      case MakeTuple d args _ =>
        subst hkind; simp only [instrExt, instr, primitiveBlock, rawFailure, lowerPrimitive, Option.bind_none] at hins; cases hins
        exact hstep_prim_one ⟨σ, b, hb, by omega, hmod', hpc', hsafe', hregs', hraw'⟩
          hb hilt hmod' hpc' hsafe' hregs' hraw' hcode
          (fun vs _ _ _ h => by
            have : BeamcProofs.Spec.Prim.eval X.runtime X.m σ.process .makeTuple vs = .values [.tuple vs] σ.process := rfl
            rw [this] at h; cases h)
      case MakeCons d hd tl =>
        subst hkind; simp only [instrExt] at hins; cases hins
        have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
        simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execExt,
          FullSsa.execExtPrimitive, List.mapM_cons, List.mapM_nil] at hns
        cases h1 : (operand X.entry hd).read σ.frame.regs with
        | none => simp [h1] at hns
        | some v1 =>
          cases h2 : (operand X.entry tl).read σ.frame.regs with
          | none => simp [h1, h2] at hns
          | some v2 =>
            have hregs'eq : FullSsa.bindResults σ.frame.regs [slot X.entry d] [.cons v1 v2] =
                some (σ.frame.regs.write (slot X.entry d) (.cons v1 v2)) := by
              simp [FullSsa.bindResults]
            have hstep : FullSsa.step X.runtime X.code σ =
                .next [] (σ.advance.withRegs (σ.frame.regs.write (slot X.entry d) (.cons v1 v2))) := by
              simp [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execExt,
                FullSsa.execExtPrimitive, h1, h2, FullSsa.ExtPrim.eval, hregs'eq]
              rfl
            refine ⟨σ.advance.withRegs (σ.frame.regs.write (slot X.entry d) (.cons v1 v2)),
              b, hb, by omega, hmod', by simp only [State.withRegs, State.advance, State.atPc, hpc']; omega,
              safeFrom_of_next hsafe' hstep, ?_, ?_⟩
            · intro v ov hr hne hrd henv' hnr
              rw [smResolve_append_none] at hr
              split at hr
              · exact absurd hr.symm hne
              · rename_i hvd
                simp only [State.withRegs, State.advance, RegFile.write]
                rw [ite_eq_right (fun h => hvd (slot_injective X.entry h).symm)]
                exact hregs' v ov hr hne hrd henv' hnr
            · intro v ov hr hne
              rw [smResolve_append_none] at hr
              split at hr
              · exact absurd hr.symm hne
              · exact hraw' v ov hr hne
    jump := by
      intro blk idx b target args nb aliases aliases' hb hge hterm hnb hlen hat ⟨added, hal_eq, hadd_len, hadd_all⟩
      have hblt : blk < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
      obtain ⟨σ, b', hb', hle, hmod', hpc', hsafe', hregs', hraw'⟩ := hat
      rw [hb] at hb'; cases hb'
      have hidx_eq : idx = b.instrs.val.length := by omega
      subst hidx_eq
      obtain ⟨tail, hcode, htail⟩ := rowsAt_tail (rows blk hblt) hb
      simp only [termBlockExt, hterm, termExt, term, edge, hnb, hlen.symm, ite_true,
        Bind.bind, Option.bind, Option.pure_def, Option.map] at htail
      cases htail
      have hns : FullSsa.step X.runtime X.code σ ≠ .stuck := hsafe' 0 [] σ (.nil _)
      let eargs := (nb.params.val.zip args.val).map (fun (dst, arg) => (slot X.entry dst, operand X.entry arg))
      cases hm : eargs.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
      | none =>
        exfalso
        exact hns (by
          simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execTerm,
            FullSsa.execEdge]
          have hc : FullSsa.Operand.read σ.frame.regs (FullSsa.Operand.constant (FullVal.bool true)) =
              some (FullVal.bool true) := rfl
          rw [hc]
          simp only [ite_true]
          change (match eargs.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
            | none => _ | some _ => _) = _
          rw [hm])
      | some vals =>
        let regs' := vals.foldl (fun r (dst, val) => r.write dst val) σ.frame.regs
        let tr_j := if blockPc X.f X.base target.val ≤ σ.frame.point.pc
          then (State.charge (σ.withRegs regs') X.runtime 1).1 else []
        let σ_j := (if blockPc X.f X.base target.val ≤ σ.frame.point.pc
          then (State.charge (σ.withRegs regs') X.runtime 1).2 else σ.withRegs regs').atPc (blockPc X.f X.base target.val)
        have hstep : FullSsa.step X.runtime X.code σ = .next tr_j σ_j := by
          simp only [FullSsa.step, hmod', hpc', hcode, FullSsa.exec, FullSsa.execTerm,
            FullSsa.execEdge]
          have hc : FullSsa.Operand.read σ.frame.regs (FullSsa.Operand.constant (FullVal.bool true)) =
              some (FullVal.bool true) := rfl
          rw [hc]
          simp only [ite_true]
          change (match eargs.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
            | none => _ | some _ => _) = _
          rw [hm]
          simp only [jump, regs', tr_j, σ_j, State.withRegs]
          by_cases hbe : blockPc X.f X.base target.val ≤ σ.frame.point.pc <;>
            simp only [hbe, ite_true, ite_false]
        have hfa : List.Forall₂ (fun (p : Std.U32 × Std.U32) (q : Nat × FullVal) =>
            q.1 = slot X.entry p.1 ∧ σ.frame.regs (slot X.entry p.2) = some q.2)
            (nb.params.val.zip args.val) vals := by
          have := List.mapM_eq_some_iff_forall₂.mp hm
          exact (List.forall₂_map_left_iff.mp this).imp fun _ _ h => by
            simp only [Option.map_eq_some_iff, FullSsa.Operand.read, operand] at h
            obtain ⟨v, hv, hq⟩ := h
            subst hq
            exact ⟨rfl, by simpa using hv⟩
        have hadd_f2 : List.Forall₂ (fun (p : Std.U32 × Std.U32) (a : Std.U32 × Std.U32) =>
            a.1 = p.1 ∧ a.2 = smResolve aliases p.2) (nb.params.val.zip args.val) added := by
          refine List.forall₂_iff_get.mpr ⟨by simp [hadd_len, hlen], fun j hj1 hj2 => ?_⟩
          have hj : j < nb.params.val.length := by simpa [hadd_len] using hj2
          obtain ⟨pk, av, hpk, hav, hadd⟩ := hadd_all j hj
          have h1 : (nb.params.val.zip args.val)[j] = (pk, av) := by
            simp only [List.getElem_zip]
            have hpk' : nb.params.val[j] = pk := by
              rw [List.getElem?_eq_getElem hj] at hpk; exact Option.some.inj hpk
            have hav' : args.val[j] = av := by
              rw [List.getElem?_eq_getElem (by omega)] at hav; exact Option.some.inj hav
            exact Prod.ext hpk' hav'
          have hadd' : added[j] = (pk, smResolve aliases av) := by
            rw [List.getElem?_eq_getElem hj2] at hadd; exact Option.some.inj hadd
          simp [h1, hadd']
        have hregs_after := fun w => foldl_write_regs (w := w) hfa
        refine ⟨σ_j,
          nb, hnb, Nat.zero_le _,
          by dsimp only [σ_j]; split_ifs <;> (simp [State.atPc, State.charge, State.withRegs]; exact hmod'),
          by simp [σ_j, State.atPc],
          safeFrom_of_next hsafe' hstep, ?_, ?_⟩
        · intro w ov hr hne hrd henv' hnr
          subst hal_eq
          have hσ_j_regs : σ_j.frame.regs = regs' := by
            dsimp only [σ_j]; split_ifs <;> simp [State.atPc, State.charge, State.withRegs]
          rw [hσ_j_regs]
          rw [show regs' (slot X.entry w) = _ from hregs_after w]
          cases hf : (nb.params.val.zip args.val).reverse.find? (fun p => p.1 == w) with
          | none =>
            have hfa_none : added.reverse.find? (fun p => p.1 == w) = none := by
              rw [List.find?_eq_none] at hf ⊢
              intro a ha
              have ha' := List.mem_reverse.mp ha
              have hmem_ex : ∀ {zs : List (Std.U32 × Std.U32)} {ad : List (Std.U32 × Std.U32)},
                  List.Forall₂ (fun (p : Std.U32 × Std.U32) (b : Std.U32 × Std.U32) =>
                    b.1 = p.1 ∧ b.2 = smResolve aliases p.2) zs ad →
                  a ∈ ad → ∃ p ∈ zs, a.1 = p.1 ∧ a.2 = smResolve aliases p.2 := by
                intro zs ad hrel ham
                induction hrel with
                | nil => cases ham
                | cons h0 _ ih =>
                  rcases List.mem_cons.mp ham with rfl | hrest
                  · exact ⟨_, List.mem_cons_self, h0.1, h0.2⟩
                  · obtain ⟨p, hp, h1, h2⟩ := ih hrest
                    exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
              obtain ⟨p, hp, h1, -⟩ := hmem_ex hadd_f2 ha'
              rw [h1]; exact hf p (List.mem_reverse.mpr hp)
            rw [smResolve_append_find_none hfa_none] at hr
            exact hregs' w ov hr hne hrd henv' hnr
          | some p =>
            obtain ⟨pk, av⟩ := p
            have hpk_w : pk = w := by
              have := List.find?_some hf; exact eq_of_beq this
            subst hpk_w
            have hfa_some : added.reverse.find? (fun p => p.1 == pk) = some (pk, smResolve aliases av) := by
              have hrev := forall₂_rev hadd_f2
              have hfind_ex : ∀ {zs ad : List (Std.U32 × Std.U32)},
                  List.Forall₂ (fun (p : Std.U32 × Std.U32) (b : Std.U32 × Std.U32) =>
                    b.1 = p.1 ∧ b.2 = smResolve aliases p.2) zs ad →
                  zs.find? (fun p => p.1 == pk) = some (pk, av) →
                  ad.find? (fun p => p.1 == pk) = some (pk, smResolve aliases av) := by
                intro zs ad hrel hfs
                induction hrel with
                | nil => cases hfs
                | cons h0 _ ih =>
                  simp only [List.find?_cons] at hfs ⊢
                  rw [h0.1]
                  cases hb : _ == pk <;> simp [hb] at hfs ⊢
                  · exact ih hfs
                  · cases hfs; exact Prod.ext h0.1 h0.2
              exact hfind_ex hrev hf
            rw [smResolve_append_find_some hfa_some] at hr
            exact hregs' av ov hr hne hrd henv' hnr
        · intro w ov hr hne
          subst hal_eq
          cases hf : (nb.params.val.zip args.val).reverse.find? (fun p => p.1 == w) with
          | none =>
            have hfa_none : added.reverse.find? (fun p => p.1 == w) = none := by
              rw [List.find?_eq_none] at hf ⊢
              intro a ha
              have ha' := List.mem_reverse.mp ha
              have hmem_ex : ∀ {zs ad : List (Std.U32 × Std.U32)},
                  List.Forall₂ (fun (p : Std.U32 × Std.U32) (b : Std.U32 × Std.U32) =>
                    b.1 = p.1 ∧ b.2 = smResolve aliases p.2) zs ad →
                  a ∈ ad → ∃ p ∈ zs, a.1 = p.1 ∧ a.2 = smResolve aliases p.2 := by
                intro zs ad hrel ham
                induction hrel with
                | nil => cases ham
                | cons h0 _ ih =>
                  rcases List.mem_cons.mp ham with rfl | hrest
                  · exact ⟨_, List.mem_cons_self, h0.1, h0.2⟩
                  · obtain ⟨p, hp, h1, h2⟩ := ih hrest
                    exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
              obtain ⟨p, hp, h1, -⟩ := hmem_ex hadd_f2 ha'
              rw [h1]; exact hf p (List.mem_reverse.mpr hp)
            rw [smResolve_append_find_none hfa_none] at hr
            exact hraw' w ov hr hne
          | some p =>
            obtain ⟨pk, av⟩ := p
            have hpk_w : pk = w := by
              have := List.find?_some hf; exact eq_of_beq this
            subst hpk_w
            have hfa_some : added.reverse.find? (fun p => p.1 == pk) = some (pk, smResolve aliases av) := by
              have hrev := forall₂_rev hadd_f2
              have hfind_ex : ∀ {zs ad : List (Std.U32 × Std.U32)},
                  List.Forall₂ (fun (p : Std.U32 × Std.U32) (b : Std.U32 × Std.U32) =>
                    b.1 = p.1 ∧ b.2 = smResolve aliases p.2) zs ad →
                  zs.find? (fun p => p.1 == pk) = some (pk, av) →
                  ad.find? (fun p => p.1 == pk) = some (pk, smResolve aliases av) := by
                intro zs ad hrel hfs
                induction hrel with
                | nil => cases hfs
                | cons h0 _ ih =>
                  simp only [List.find?_cons] at hfs ⊢
                  rw [h0.1]
                  cases hb : _ == pk <;> simp [hb] at hfs ⊢
                  · exact ih hfs
                  · cases hfs; exact Prod.ext h0.1 h0.2
              exact hfind_ex hrev hf
            rw [smResolve_append_find_some hfa_some] at hr
            have hm_zip : (pk, av) ∈ nb.params.val.zip args.val :=
              List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
            obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hm_zip
            simp only [List.getElem_zip] at hq_eq
            have hq_p : q < nb.params.val.length := by simp at hq_lt; omega
            have hq_a : q < args.val.length := by simp at hq_lt; omega
            have hpq : nb.params.val[q]? = some pk := by
              rw [List.getElem?_eq_getElem hq_p]
              exact congrArg some (congrArg Prod.fst hq_eq)
            have haq : args.val[q]? = some av := by
              rw [List.getElem?_eq_getElem hq_a]
              exact congrArg some (congrArg Prod.snd hq_eq)
            have hiff := rf.edge b (List.mem_of_getElem? hb) target args.val nb
              (by rw [hterm]; exact ⟨rfl, rfl⟩) hnb q av pk haq hpq
            exact hiff.symm.trans (hraw' av ov hr hne)
  }
  have hStartRead : ∀ (w ov : Std.U32), w ∈ st.terms.val →
      ar4.nodes.val[w.val]? = some (.Val ov) →
      env.val[ov.val]? = some ssa_sym.sym.NONE ∧ rd.val[ov.val]? = some true := by
    intro w ov hwm hnode
    have hsr' := hsr
    obtain ⟨hc_lt, _, _, _, _, _, _, _, _, _, _, v14, _, _,
      _, _, _, _, _, _, _, _, _, henv_res, hv14_res, hmr_res, _⟩ := hsr'
    have hsw := (BeamcProofs.CertCheck.StartWords.startRun_words hc_lt (mean ci.val hc_lt)
      (fun hi => facts ci.val hi) hsr).1
    obtain ⟨l, lane, u, hmem_loc, hty_u, har3_node⟩ := hsw.terms w hwm
    have hov_eq : u = ov := by
      have hsub := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre (har3_node hno3)
      rw [hnode] at hsub; cases hsub; rfl
    subst hov_eq
    have hu_lt : u.val < X.f.val_types.val.length := (List.getElem?_eq_some_iff.mp hty_u).1
    have hlen_v14 : v14.val.length = X.f.val_types.val.length := by
      rw [BeamcProofs.CertCheck.SegprodGcStub.resize_new_false hv14_res, List.length_replicate]; rfl
    have hne : u ≠ ssa_sym.sym.NONE :=
      fun heq => named ci.val hc_lt u.val ⟨l, lane, u, hmem_loc, rfl⟩ (by rw [heq])
    have hrd_u : rd.val[u.val]? = some true :=
      BeamcProofs.CertCheck.StartReadsOf.mark_readable_marks (mean ci.val hc_lt) hlen_v14
        hmr_res l lane u hmem_loc hu_lt hne
    have henv_u : env.val[u.val]? = some ssa_sym.sym.NONE := by
      have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
        (alloc.vec.Vec.len X.f.val_types) ssa_sym.sym.NONE rfl
      rw [henv_res] at spec
      have content : env.val = List.replicate X.f.val_types.val.length ssa_sym.sym.NONE := by
        simpa [List.resize] using (WP.spec_ok env).mp spec
      rw [content, List.getElem?_replicate, ite_eq_left hu_lt]
    exact ⟨henv_u, hrd_u⟩
  -- Handle out-of-range cut block without needing `b0`
  by_cases hcb_in : ∀ hci : ci.val < X.cert.cut.cuts.val.length,
      X.cert.cut.cuts.val[ci.val].2.val < X.f.blocks.val.length
  swap
  · push Not at hcb_in
    obtain ⟨hci, hge⟩ := hcb_in
    unfold BeamcProofs.CertCheck.SrcMustFacts.srcMustStep at hsmust
    have hci_u : ci < alloc.vec.Vec.len X.cert.cut.cuts := by
      change ci.val < X.cert.cut.cuts.val.length; exact hci
    rw [if_pos hci_u] at hsmust
    rw [BeamcProofs.Ssa.bind_eq_ok] at hsmust; obtain ⟨⟨_, i4⟩, hi4, hsmust⟩ := hsmust
    obtain ⟨_, heq4⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi4
    change (do let i5 ← lift (UScalar.cast .Usize i4); certcheck_mach.path_check.src_must_facts ar4 X.f st i5) = ok stM at hsmust
    rw [BeamcProofs.Ssa.bind_eq_ok] at hsmust; obtain ⟨i5, hi5, hsmust⟩ := hsmust
    have hi5_val : i5.val = X.cert.cut.cuts.val[ci.val].2.val := by
      have := Result.ok_injective hi5; subst this
      rw [BeamcProofs.Ssa.cast_usize i4]
      exact congrArg (fun p => p.2.val) heq4
    unfold certcheck_mach.path_check.src_must_facts at hsmust
    unfold certcheck_mach.path_check.src_must_facts_from at hsmust
    unfold certcheck_mach.path_check.src_must_facts_from_loop0 at hsmust
    have hblk_ge : ¬ (i5 < alloc.vec.Vec.len X.f.blocks) := by
      intro hlt; have : i5.val < X.f.blocks.val.length := hlt; omega
    have hst_eq : stM = st := by
      refine BeamcProofs.Opt.Escape.loop_success
        (fun (x : certcheck_mach.MState × alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize × Std.Usize ×
            Std.Usize × Std.Usize × Bool) =>
          certcheck_mach.path_check.src_must_facts_from_loop0.body ar4 X.f x.1 x.2.1 x.2.2.1 x.2.2.2.1
            x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
        (fun x => x.1 = st ∧ x.2.2.1 = i5)
        (fun r => r = st)
        ?_ ?_ (st, alloc.vec.Vec.new _, i5, 0#usize, 0#usize, 0#usize, false) stM
        ⟨rfl, rfl⟩ hsmust
      · rintro ⟨s1, al1, b1, i1, sp1, jp1, d1⟩ ⟨s2, al2, b2, i2, sp2, jp2, d2⟩ ⟨rfl, rfl⟩ step
        unfold certcheck_mach.path_check.src_must_facts_from_loop0.body at step
        dsimp only at step
        cases d1
        · simp only [Bool.false_eq_true, ite_false] at step
          by_cases hsp : sp1 < 256#usize
          · by_cases hjp : jp1 < 64#usize
            · simp [hsp, hjp, hblk_ge] at step
            · simp [hsp, hjp] at step
          · simp [hsp] at step
        · simp only [ite_true] at step
          cases Result.ok_injective step
      · rintro ⟨s1, al1, b1, i1, sp1, jp1, d1⟩ r ⟨rfl, rfl⟩ done
        unfold certcheck_mach.path_check.src_must_facts_from_loop0.body at done
        dsimp only at done
        cases d1
        · simp only [Bool.false_eq_true, ite_false] at done
          by_cases hsp : sp1 < 256#usize
          · by_cases hjp : jp1 < 64#usize
            · simp [hsp, hjp, hblk_ge] at done
              exact done.symm
            · simp [hsp, hjp] at done
              exact done.symm
          · simp [hsp] at done
            exact done.symm
        · simp only [ite_true] at done
          exact (ControlFlow.done.inj (Result.ok_injective done)).symm
    subst hst_eq
    exact ⟨BeamcProofs.CertCheck.SrcMustFacts.TagsSound.init _ _ _,
      BeamcProofs.CertCheck.SrcMustFacts.SizesSound.init _ _ _⟩
  -- Initial `SmAt` at `(cutBlock X ci.val, 0)` with `aliases = []`
  have hat0 : ∀ hci : ci.val < X.cert.cut.cuts.val.length,
      ps.At (X.cert.cut.cuts.val[ci.val].2.val) 0 [] := by
    intro hci
    have hcb : cutBlock X ci.val = X.cert.cut.cuts.val[ci.val].2.val := by
      simp [cutBlock, hci]
    have hblt0 : cutBlock X ci.val < X.f.blocks.val.length := by rw [hcb]; exact hcb_in hci
    rw [← hcb]
    have hpc0 : σs.frame.point.pc = blockPc X.f X.base (cutBlock X ci.val) + 0 := by simpa using hpc
    refine ⟨σs, X.f.blocks.val[cutBlock X ci.val], List.getElem?_eq_getElem hblt0, Nat.zero_le _, hmod, hpc0, hsafe, ?_, fun v ov hr _ => by
      simp [smResolve] at hr; subst hr; rfl⟩
    intro v ov hr hne hrd henv' hnr
    simp only [smResolve, List.reverse_nil, List.find?_nil] at hr
    subst hr
    let ps0 : certcheck_mach.path_check.P :=
      { env := env, readable := rd, lits := lits, lit_at := alloc.vec.Vec.new _,
        lits_ep := alloc.vec.Vec.new _, bars := alloc.vec.Vec.new _,
        next_bar := 0#usize, next_pair := 0#usize, next_dec := 0#usize,
        step := 0#u32, epoch := 0#u32, bifs := alloc.vec.Vec.new _,
        mem := alloc.vec.Vec.new _, heap := ssa_sym.sym.NONE, heap0 := ssa_sym.sym.NONE,
        room := 0#i64, bar_res := alloc.vec.Vec.new _, decided := alloc.vec.Vec.new _,
        term_res := alloc.vec.Vec.new _, gc_epochs := alloc.vec.Vec.new _,
        stack_lo := 0#i64, stack_hi := 0#i64,
        alive := alloc.vec.Vec.new _, moved := alloc.vec.Vec.new _,
        past := alloc.vec.Vec.new _, seed := alloc.vec.Vec.new _,
        lit_tuples := alloc.vec.Vec.new _,
        src_projs := alloc.vec.Vec.new _, src_proj_words := alloc.vec.Vec.new _ }
    have henv0 := (henv ps0 rfl rfl).2.1 v
    have h1 : (envOf ps0)[v.val]? = some BeamcProofs.SsaSym.NONE := by
      simp only [envOf, ps0, List.getElem?_map, henv', Option.map_some]
      simp [BeamcProofs.SsaSym.NONE, ssa_sym.sym.NONE, core.num.U32.MAX, Std.U32.rMax]
    have h2 : ps0.readable.val[v.val]? = some true := hrd
    exact ((henv0 h1 h2).1 hnr).symm
  -- Run `srcMustStep_sound` on `ev`
  have ⟨ht_ev, hz_ev⟩ := srcMustStep_sound ps hat0 hsmust
  -- Upgrade `ev` back to `fun ov => Es.val ov.val` using `StartWords` + `mark_readable_marks` + `StartRun`
  have hupgrade : ∀ (w ov : Std.U32),
      w ∈ st.terms.val → ar4.nodes.val[w.val]? = some (.Val ov) →
      ov ≠ ssa_sym.sym.NONE → st.raw.val[ov.val]? ≠ some true →
      ev ov = Es.val ov.val := by
    intro w ov hwm hnode hne _
    have hsr' := hsr
    obtain ⟨hc_lt, _, _, _, _, _, _, _, _, _, _, v14, _, _,
      _, _, _, _, _, _, _, _, _, henv_res, hv14_res, hmr_res, _⟩ := hsr'
    have hsw := (BeamcProofs.CertCheck.StartWords.startRun_words hc_lt (mean ci.val hc_lt)
      (fun hi => facts ci.val hi) hsr).1
    obtain ⟨l, lane, u, hmem_loc, hty_u, har3_node⟩ := hsw.terms w hwm
    have hov_eq : u = ov := by
      have hsub := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre (har3_node hno3)
      rw [hnode] at hsub; cases hsub; rfl
    subst hov_eq
    have hu_lt : u.val < X.f.val_types.val.length := (List.getElem?_eq_some_iff.mp hty_u).1
    have hlen_v14 : v14.val.length = X.f.val_types.val.length := by
      rw [BeamcProofs.CertCheck.SegprodGcStub.resize_new_false hv14_res, List.length_replicate]; rfl
    have hrd_u : rd.val[u.val]? = some true :=
      BeamcProofs.CertCheck.StartReadsOf.mark_readable_marks (mean ci.val hc_lt) hlen_v14
        hmr_res l lane u hmem_loc hu_lt hne
    have henv_u : env.val[u.val]? = some ssa_sym.sym.NONE := by
      have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
        (alloc.vec.Vec.len X.f.val_types) ssa_sym.sym.NONE rfl
      rw [henv_res] at spec
      have content : env.val = List.replicate X.f.val_types.val.length ssa_sym.sym.NONE := by
        simpa [List.resize] using (WP.spec_ok env).mp spec
      rw [content, List.getElem?_replicate, ite_eq_left hu_lt]
    simp [ev, hne, hrd_u, henv_u]
    intro h; exact absurd (UScalar.eq_of_val_eq h) hne
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rcases ht_ev e he with h | ⟨hm, ov, hn, hne, hnr, hf⟩
    · exact .inl h
    · exact .inr ⟨hm, ov, hn, hne, hnr, fun v hv => hf v (by rw [hupgrade e.1 ov hm hn hne hnr]; exact hv)⟩
  · rcases hz_ev e he with h | ⟨hpos, hm, ov, hn, hne, hnr, hf⟩
    · exact .inl h
    · exact .inr ⟨hpos, hm, ov, hn, hne, hnr, fun v hv => hf v (by rw [hupgrade e.1 ov hm hn hne hnr]; exact hv)⟩

end SmSoundProof

end BeamcProofs.CertCheck.CutWalk
