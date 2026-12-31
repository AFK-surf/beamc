import BeamcProofs.CertCheck.StartInv
import BeamcProofs.CertCheck.CutInvStep
import BeamcProofs.CertCheck.RaisedEntry

/-!
# Post-barrier `src_must_facts_at` soundness across `CutInv.InvBody` (P1)

Connects `SrcMustFacts.postEv_cases`, `SrcMustFacts.barrier_conts_mem`,
`StartInv.prefixSound_of_rows`, `SrcMustFacts.src_must_facts_at_sound`,
`SrcMustFacts.nodeFacts_of_sound_at`, and `CutInvStep.invBody_of_onlyFactsChanged`:

* If `postEv` leaves `st2` unchanged (`ev` is not a barrier, `st2.epoch ≤ st1.epoch`,
  or no `(ts, b, k)` entry in `bar_cont` matches `ts`), `InvBody` is literally unchanged.
* If `postEv` runs `src_must_facts_at ar2 f st2 b k = ok st3` on a matched barrier continuation,
  `OnlyFactsChanged st2 st3` preserves every field except `ViewFacts` and `NodeFacts ∨ (SrcStart ∧ SrcOff)`.
  `TagsSound`/`SizesSound` only record `.Val` nodes (disjoint from `WordNode`), preserving `ViewFacts`
  and hence `CohAtP`; on `SrcPart` paths `nodeFacts_of_sound_at` upgrades `NodeFacts`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (Env)
open BeamcProofs.CertCheck.SrcMustFacts
open BeamcProofs.CertCheck.FactDefs (NodeFacts)
open BeamcProofs.RouteB.Checker.MachInv (wArena decodeLeaf)
open BeamcProofs.SsaSym.W (isValueNode)

variable {World : Type}

/-- `OnlyFactsChanged` from `postEv` keeps `InvBody` when any matched barrier continuation's
added tags/sizes satisfy `TagsSound`/`SizesSound` (and `hcorr`/`hss` hold on the `SrcPart` /
`SrcOff` arms respectively). -/
theorem invBody_postEv_of_sound {X : CutCtx World} {entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs' : State World} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st1 st2 st3 : certcheck_mach.MState}
    {cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P}
    {ev : certcheck_mach.Ev}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool}
    (hp : postEv X.f bar_cont smf_allow ar2 st1 st2 ev st3)
    (hb2 : InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (hsound : ∀ ts b k, ev_barrier_step_val ev = some ts →
      ts ≠ ssa_sym.sym.NONE → st1.epoch < st2.epoch →
      (ts, b, k) ∈ bar_cont.val →
      certcheck_mach.path_check.src_must_facts_at_in ar2 X.f st2 b k true smf_allow = ok st3 →
      ∃ entryVal,
        TagsSound ar2 st2 entryVal st3.tags.val ∧
        SizesSound ar2 st2 entryVal st3.sizes.val ∧
        (∀ vn npin,
          SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
            (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin) →
          ∀ (w ov : Std.U32) v, w ∈ st2.terms.val →
            ar2.nodes.val[w.val]? = some (.Val ov) →
            ov ≠ ssa_sym.sym.NONE → st2.raw.val[ov.val]? ≠ some true →
            vn w.val = some (.Term, v) → entryVal ov = some v))
    (fa : BeamcProofs.CertCheck.Walk.Facts ar2)
    (hnoOff : ∀ npin, ¬ SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin)
    (htermT : ∀ vn npin,
      SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin) →
      ∀ b u t v, ar2.nodes.val[b]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some .Term → vn b = some (t, v) → t = .Term) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  rcases postEv_cases hp with rfl | ⟨ts, b, k, hev, hne, hlt_ep, hmem, hs⟩
  · exact hb2
  obtain ⟨entryVal, hTags, hSizes, hcorr⟩ := hsound ts b k hev hne hlt_ep hmem hs
  have hof : OnlyFactsChanged st2 st3 := (postEv_pbf hp).frame
  have heq_terms : st3.terms = st2.terms := by rw [hof]
  have htagsSub : ∀ e ∈ st3.tags.val, e ∈ st2.tags.val ∨ e.1 ∈ st2.terms.val :=
    fun e he => ((postEv_pbf hp).tags e he).imp id (·.1)
  have hnoTag : ∀ e ∈ st3.tags.val, e ∈ st2.tags.val ∨ ¬ WordNode ar2 e.1.val := fun e he => by
    rcases hTags e he with h | ⟨-, ov, hnode, -⟩
    · exact .inl h
    · exact .inr fun hwn => by rcases hwn with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [hnode] at h <;> cases h
  have hnoSize : ∀ e ∈ st3.sizes.val, e ∈ st2.sizes.val ∨ ¬ WordNode ar2 e.1.val := fun e he => by
    rcases hSizes e he with h | ⟨-, ov, hnode, -⟩
    · exact .inl h
    · exact .inr fun hwn => by rcases hwn with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [hnode] at h <;> cases h
  have hterm : ∀ w ∈ st2.terms.val, w.val < ar2.nodes.val.length := by
    obtain ⟨_, _, _, hco, -⟩ := hb2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE⟩ := hco
    intro w hw
    rcases hE.2.known.1.2 w hw with ⟨_, hnode, -⟩ | ⟨hwn, -⟩
    · exact (List.getElem?_eq_some_iff.mp hnode).1
    · rcases hwn with ⟨_, hnode⟩ | ⟨_, _, hnode⟩ <;> exact (List.getElem?_eq_some_iff.mp hnode).1
  refine invBody_of_onlyFactsChanged hof htagsSub hnoTag hnoSize ?_ hnoOff hb2
    (fun vn npin nf2 hsp => nodeFacts_of_sound_at nf2 hTags hSizes hterm (hcorr vn npin hsp))
  intro Zn vn npin E ρ φ hnf2 hsp evn hc hzi cv hkn vw hvm pn b0 k0 w0 hw0 tw
  have hnf3 : NodeFacts ar2 st3 vn := by
    rcases hnf2 with nf2 | ⟨-, hso⟩
    · exact nodeFacts_of_sound_at nf2 hTags hSizes hterm (hcorr vn npin hsp)
    · exact absurd hso (hnoOff npin)
  have hzone : ∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn.heap a 8 := fun a x hx => by
    refine ⟨?_, hkn.1 a x hx⟩
    obtain ⟨m, -, hm⟩ := hvm
    have hw := hm a x hx
    unfold BeamcProofs.Sim.Memory.words at hw
    split at hw
    · omega
    · cases hw
  have hb_mem : b0 ∈ st2.terms.val := by
    have := BeamcProofs.CertCheck.Region.contains_mem tw.1
    rwa [BeamcProofs.Ssa.deref_val, heq_terms] at this
  rcases hkn.2 b0 hb_mem with ⟨u, hnode, hft⟩ | ⟨hwn, wpin, x, hnp, hlr, ho⟩
  · have hisv : ((wArena ar2)[b0.val]?.any isValueNode) = true := by
      rw [BeamcProofs.CertCheck.Rebuild.w_plain hnode (by simp [decodeLeaf])]; rfl
    have hlive : E.live b0.val := by
      have hrl := cv b0.val (.inl (.inr (.inr (.inr (.inr ⟨b0, hb_mem, rfl⟩)))))
      exact (hrl ar2 ⟨List.prefix_refl _, id⟩ hc.noOvf hc.small fa.1) b0.val .refl
        (by rw [BeamcProofs.CertCheck.Rebuild.w_plain hnode (by simp [decodeLeaf])]; rfl)
    obtain ⟨t, v, hvnw, hlr⟩ := hc.pv.value b0.val hlive hisv
    have hvnw' : vn b0.val = some (t, v) := by rwa [← evn]
    have ht_term : t = .Term := htermT vn npin hsp b0.val u t v hnode hft hvnw'
    subst ht_term
    exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region hzone hlr (hnf3.val b0 v hisv hvnw') tw
  · have ho3 : BeamcProofs.CertCheck.FactDefs.ObjFacts st3 b0 x :=
      ⟨fun e he heq => by
        rcases hnoTag e he with h | hnot
        · exact ho.1 e h heq
        · rw [heq] at hnot; exact absurd hwn hnot,
       fun e he heq => by
        rcases hnoSize e he with h | hnot
        · exact ho.2 e h heq
        · rw [heq] at hnot; exact absurd hwn hnot⟩
    have hpin : ρ b0.val = wpin := (pn b0.val wpin hnp).2
    rw [hpin]
    exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region hzone hlr ho3 tw

/-- **`InvBody` across `postEv` using `StartInv.prefixSound_of_rows_pred (keep := fun _ => True)`**
and `SrcMustFacts.src_must_facts_at_sound`: given the safe source state `σp` at any matched barrier
continuation `(b, k)` (from `barrier_conts_mem` + `SrcPart`), upgrades `InvBody` from `st2` to `st3`
with zero TCB change and zero new assumptions. -/
theorem postBar_of_inv {X : CutCtx World} {entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs' : State World} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st1 st2 st3 : certcheck_mach.MState}
    {cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P}
    {ev : certcheck_mach.Ev}
    {bar_cont : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : alloc.vec.Vec Bool}
    (hp : postEv X.f (alloc.vec.Vec.deref bar_cont) (alloc.vec.Vec.deref smf_allow) ar2 st1 st2 ev st3)
    (hbc : certcheck_mach.path_check.barrier_conts X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] = ok bar_cont)
    (hb2 : InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (fa : BeamcProofs.CertCheck.Walk.Facts ar2)
    (hnoOff : ∀ npin, ¬ SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin)
    (stat : ∀ Es : Env, BeamcProofs.SsaSym.EnvTyped X.f Es → Es.literal = X.link.literal →
      X.SrcNames Es → Statics X Es)
    (hstep : ∀ ts b k ss k0 sb si ok_k,
      ev_barrier_step_val ev = some ts →
      ts ≠ ssa_sym.sym.NONE → st1.epoch < st2.epoch →
      (ts, ss) ∈ X.cert.paths.val[pi.val].pairs.val →
      certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss = ok (some (b, k0, false)) →
      X.f.blocks.val[b.val]? = some sb →
      sb.instrs.val[k0.val]? = some si →
      certcheck_mach.path_check.barrier_key si = ok (some ok_k) →
      k.val = k0.val + 1 →
      certcheck_mach.path_check.src_must_facts_at_in ar2 X.f st2 b k true (alloc.vec.Vec.deref smf_allow) = ok st3 →
      ∃ (σp : State World) (Es : Env) (arS : BeamcCore.Opt.ssa_sym.sym.Arena),
        k.val ≤ sb.instrs.val.length ∧
        σp.currentModule = X.m ∧
        σp.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b.val + k.val ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp ∧
        (∀ w ov, w ∈ st2.terms.val → ar2.nodes.val[w.val]? = some (.Val ov) →
          ov ≠ ssa_sym.sym.NONE → st2.raw.val[ov.val]? ≠ some true →
          ¬ BeamcProofs.SsaSym.Ext.RawId X.f ov →
          σp.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry ov) = Es.val ov.val) ∧
        ar2.nodes.val <+: arS.nodes.val ∧
        BeamcProofs.SsaSym.EnvTyped X.f Es ∧
        Es.literal = X.link.literal ∧
        X.SrcNames Es ∧
        (∀ vn npin,
          SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
            (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin) →
          ValLinkV arS arS vn Es))
    (hlinkT : ∀ vn npin,
      SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin) →
      ∀ b u t v, ar2.nodes.val[b]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some .Term → vn b = some (t, v) → t = .Term) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  refine invBody_postEv_of_sound hp hb2 ?_ fa hnoOff hlinkT
  intro ts b k hev hne hlt_ep hmem hs
  have hmem' : (ts, b, k) ∈ bar_cont.val := by simpa [BeamcProofs.Ssa.deref_val] using hmem
  obtain ⟨ss, k0, sb, si, ok_k, hpair, hrow, hblk, hinstr, -, hbk, hkval⟩ :=
    barrier_conts_mem hbc (ts, b, k) hmem'
  obtain ⟨σp, Es, arS, hkle, hmod, hpcσ, hsafe, hregs, hpre, envT, hlit, hnames, hlink⟩ :=
    hstep ts b k ss k0 sb si ok_k hev hne hlt_ep hpair hrow hblk hinstr hbk hkval hs
  have S := stat Es envT hlit hnames
  let keep : Std.U32 → Prop := fun ov =>
    ¬ BeamcProofs.SsaSym.Ext.RawId X.f ov →
    σp.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry ov) = Es.val ov.val
  let : DecidablePred keep := Classical.decPred keep
  let ev : Std.U32 → Option FullVal :=
    fun ov => if ov ≠ ssa_sym.sym.NONE ∧ keep ov then Es.val ov.val else none
  let ps : PrefixSound X.f ev :=
    prefixSound_of_rows_pred S.rows S.raw keep Es
  have hat0 : ps.At b.val k.val [] :=
    ⟨σp, sb, hblk, hkle, hmod, hpcσ, hsafe,
      fun v ov hr _ hk hnr => by
        simp only [smResolve, List.reverse_nil, List.find?_nil] at hr
        subst hr; exact hk hnr,
      fun v ov hr _ => by
        simp only [smResolve, List.reverse_nil, List.find?_nil] at hr
        subst hr; exact Iff.rfl⟩
  obtain ⟨ht_s, hz_s⟩ := src_must_facts_at_in_sound ps hat0 hs
  refine ⟨ev, ht_s, hz_s, fun vn npin hsp w ov v hw hnode hne_ov hnr hvn => ?_⟩
  have hlt_ar2 := (List.getElem?_eq_some_iff.mp hnode).1
  have hden := hlink vn npin hsp w.val .Term v (Nat.lt_of_lt_of_le hlt_ar2 hpre.length_le) hvn
  have hnodeS : arS.nodes.val[w.val]? = some (.Val ov) :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hnode
  have hes : Es.val ov.val = some v := by
    rcases hden with hd | hdead
    · rw [BeamcProofs.SsaSym.denote] at hd
      simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hnodeS, Option.map_some,
        BeamcProofs.SsaSym.Ext.absNode] at hd
      exact hd
    · cases hdead.1
  have hkeep : keep ov := hregs w ov hw hnode hne_ov hnr
  simp [ev, show ov.val ≠ ssa_sym.sym.NONE.val from fun h => hne_ov (UScalar.eq_of_val_eq h), hkeep, hes]

/-- Every tag/size fact added by `src_must_facts_at_in ... true allow` belongs to a `.Val ov` node
with `allow.val[ov.val]? = some true`. -/
private theorem src_must_facts_at_in_allow {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk start_idx : Std.Usize} {allow : Slice Bool}
    (h : certcheck_mach.path_check.src_must_facts_at_in ar f st start_blk start_idx true allow = ok st') :
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨
      ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧ allow.val[ov.val]? = some true) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨
      ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧ allow.val[ov.val]? = some true) := by
  unfold certcheck_mach.path_check.src_must_facts_at_in at h
  unfold certcheck_mach.path_check.src_must_facts_at_in_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : certcheck_mach.MState × Std.Usize × Std.Usize ×
        alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.src_must_facts_at_in_loop0.body ar f true allow
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x =>
      (∀ e ∈ x.1.tags.val, e ∈ st.tags.val ∨
        ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧ allow.val[ov.val]? = some true) ∧
      (∀ e ∈ x.1.sizes.val, e ∈ st.sizes.val ∨
        ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧ allow.val[ov.val]? = some true))
    (fun r =>
      (∀ e ∈ r.tags.val, e ∈ st.tags.val ∨
        ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧ allow.val[ov.val]? = some true) ∧
      (∀ e ∈ r.sizes.val, e ∈ st.sizes.val ∨
        ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧ allow.val[ov.val]? = some true))
    ?_ ?_ (st, start_blk, start_idx, alloc.vec.Vec.new _, 0#usize, 0#usize, false) st'
    ⟨fun _ he => .inl he, fun _ he => .inl he⟩ h
  · rintro ⟨s1, b1, i1, al1, sp1, jp1, d1⟩ ⟨s2, b2, i2, al2, sp2, jp2, d2⟩ ⟨ht1, hz1⟩ step
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0.body at step
    dsimp only at step
    split at step
    · nomatch Result.ok_injective step
    · split at step
      · split at step
        · split at step
          · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
            split at step
            · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨sp2', -, step⟩ := step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨si, -, step⟩ := step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨s2', al2', d2'⟩, hmid, step⟩ := step
              change (do let idx1 ← i1 + 1#usize; ok (ControlFlow.cont (s2', b1, idx1, al2', sp2', jp1, d2'))) =
                ok (ControlFlow.cont (s2, b2, i2, al2, sp2, jp2, d2)) at step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              have hr := ControlFlow.cont.inj (Result.ok_injective step)
              obtain ⟨rfl, -, -, -, -, -, -⟩ := by simpa using hr
              have hrec : ∀ {orig_v tag min_sz sOut},
                  certcheck_mach.path_check.record_must_tag ar s1 orig_v tag min_sz true allow = ok sOut →
                  (∀ e ∈ sOut.tags.val, e ∈ st.tags.val ∨
                    ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧ allow.val[ov.val]? = some true) ∧
                  (∀ e ∈ sOut.sizes.val, e ∈ st.sizes.val ∨
                    ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧ allow.val[ov.val]? = some true) := by
                intro orig_v tag min_sz sOut hrm
                obtain ⟨htr, hzr⟩ := BeamcProofs.CertCheck.SrcMustFacts.record_must_tag_spec hrm
                refine ⟨fun e he => ?_, fun e he => ?_⟩
                · rcases htr e he with h1 | ⟨-, hn, -, -, -, ha⟩
                  · exact ht1 e h1
                  · exact .inr ⟨orig_v, hn, ha rfl⟩
                · rcases hzr e he with h1 | ⟨-, hn, -, -, -, -, ha⟩
                  · exact hz1 e h1
                  · exact .inr ⟨orig_v, hn, ha rfl⟩
              cases si <;> dsimp only at hmid
              case TupleGet dst tuple tidx =>
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨ov, -, hmid⟩ := hmid
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨sOut, hrm, hmid⟩ := hmid
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, -, -⟩ := by simpa using hr'
                exact hrec hrm
              case ConsHead dst list =>
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨ov, -, hmid⟩ := hmid
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨sOut, hrm, hmid⟩ := hmid
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, -, -⟩ := by simpa using hr'
                exact hrec hrm
              case ConsTail dst list =>
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨ov, -, hmid⟩ := hmid
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨sOut, hrm, hmid⟩ := hmid
                rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, -, -⟩ := by simpa using hr'
                exact hrec hrm
              all_goals
                first
                  | (have hr' := Result.ok_injective hmid
                     obtain ⟨rfl, -, -⟩ := by simpa using hr'
                     exact ⟨ht1, hz1⟩)
                  | (rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                     have hr' := Result.ok_injective hmid
                     obtain ⟨rfl, -, -⟩ := by simpa using hr'
                     exact ⟨ht1, hz1⟩)
                  | (rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                     rw [BeamcProofs.Ssa.bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                     have hr' := Result.ok_injective hmid
                     obtain ⟨rfl, -, -⟩ := by simpa using hr'
                     exact ⟨ht1, hz1⟩)
            · generalize ht_eq : b.term = tm at step
              cases tm <;> dsimp only at step
              case Jump target args =>
                rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                split at step
                · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                  obtain ⟨rfl, -, -, -, -, -, -⟩ := by simpa using hr
                  exact ⟨ht1, hz1⟩
                · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                  split at step
                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                    obtain ⟨rfl, -, -, -, -, -, -⟩ := by simpa using hr
                    exact ⟨ht1, hz1⟩
                  · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                    obtain ⟨rfl, -, -, -, -, -, -⟩ := by simpa using hr
                    exact ⟨ht1, hz1⟩
              all_goals
                first
                  | (have hr := ControlFlow.cont.inj (Result.ok_injective step)
                     obtain ⟨rfl, -, -, -, -, -, -⟩ := by simpa using hr
                     exact ⟨ht1, hz1⟩)
                  | nomatch Result.ok_injective step
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · nomatch Result.ok_injective step
  · rintro ⟨s1, b1, i1, al1, sp1, jp1, d1⟩ r ⟨ht1, hz1⟩ step
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0.body at step
    dsimp only at step
    split at step
    · have := ControlFlow.done.inj (Result.ok_injective step); subst this; exact ⟨ht1, hz1⟩
    · split at step
      · split at step
        · split at step
          · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
            split at step
            · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨sp2', -, step⟩ := step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨s2', al2', d2'⟩, -, step⟩ := step
              change (do let idx1 ← i1 + 1#usize; ok (ControlFlow.cont (s2', b1, idx1, al2', sp2', jp1, d2'))) =
                ok (ControlFlow.done r) at step
              rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              nomatch Result.ok_injective step
            · generalize ht_eq : b.term = tm at step
              cases tm <;> dsimp only at step
              case Jump _ _ =>
                rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                split at step
                · nomatch Result.ok_injective step
                · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                  split at step
                  · nomatch Result.ok_injective step
                  · rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    nomatch Result.ok_injective step
              all_goals
                first
                  | (have := ControlFlow.done.inj (Result.ok_injective step); subst this; exact ⟨ht1, hz1⟩)
                  | nomatch Result.ok_injective step
          · have := ControlFlow.done.inj (Result.ok_injective step); subst this; exact ⟨ht1, hz1⟩
        · have := ControlFlow.done.inj (Result.ok_injective step); subst this; exact ⟨ht1, hz1⟩
      · have := ControlFlow.done.inj (Result.ok_injective step); subst this; exact ⟨ht1, hz1⟩

/-- Variant of `postBar_of_inv` that only requires `hregs` for `ov` permitted by `smf_allow`. -/
theorem postBar_of_inv_allow {X : CutCtx World} {entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs' : State World} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st1 st2 st3 : certcheck_mach.MState}
    {cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P}
    {ev : certcheck_mach.Ev}
    {bar_cont : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : alloc.vec.Vec Bool}
    (hp : postEv X.f (alloc.vec.Vec.deref bar_cont) (alloc.vec.Vec.deref smf_allow) ar2 st1 st2 ev st3)
    (hbc : certcheck_mach.path_check.barrier_conts X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] = ok bar_cont)
    (hb2 : InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (fa : BeamcProofs.CertCheck.Walk.Facts ar2)
    (hnoOff : ∀ npin, ¬ SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin)
    (stat : ∀ Es : Env, BeamcProofs.SsaSym.EnvTyped X.f Es → Es.literal = X.link.literal →
      X.SrcNames Es → Statics X Es)
    (hstep : ∀ ts b k ss k0 sb si ok_k,
      ev_barrier_step_val ev = some ts →
      ts ≠ ssa_sym.sym.NONE → st1.epoch < st2.epoch →
      (ts, ss) ∈ X.cert.paths.val[pi.val].pairs.val →
      certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss = ok (some (b, k0, false)) →
      X.f.blocks.val[b.val]? = some sb →
      sb.instrs.val[k0.val]? = some si →
      certcheck_mach.path_check.barrier_no_exc si = ok true →
      certcheck_mach.path_check.barrier_key si = ok (some ok_k) →
      k.val = k0.val + 1 →
      certcheck_mach.path_check.src_must_facts_at_in ar2 X.f st2 b k true (alloc.vec.Vec.deref smf_allow) = ok st3 →
      ∃ (σp : State World) (Es : Env) (arS : BeamcCore.Opt.ssa_sym.sym.Arena),
        k.val ≤ sb.instrs.val.length ∧
        σp.currentModule = X.m ∧
        σp.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b.val + k.val ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp ∧
        (∀ w ov, w ∈ st2.terms.val → ar2.nodes.val[w.val]? = some (.Val ov) →
          ov ≠ ssa_sym.sym.NONE → st2.raw.val[ov.val]? ≠ some true →
          smf_allow.val[ov.val]? = some true →
          ¬ BeamcProofs.SsaSym.Ext.RawId X.f ov →
          σp.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry ov) = Es.val ov.val) ∧
        ar2.nodes.val <+: arS.nodes.val ∧
        BeamcProofs.SsaSym.EnvTyped X.f Es ∧
        Es.literal = X.link.literal ∧
        X.SrcNames Es ∧
        (∀ vn npin,
          SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
            (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin) →
          ValLinkV arS arS vn Es))
    (hlinkT : ∀ vn npin,
      SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
        (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin) →
      ∀ b u t v, ar2.nodes.val[b]? = some (.Val u) →
        X.f.val_types.val[u.val]? = some .Term → vn b = some (t, v) → t = .Term) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  refine invBody_postEv_of_sound hp hb2 ?_ fa hnoOff hlinkT
  intro ts b k hev hne hlt_ep hmem hs
  have hmem' : (ts, b, k) ∈ bar_cont.val := by simpa [BeamcProofs.Ssa.deref_val] using hmem
  obtain ⟨ss, k0, sb, si, ok_k, hpair, hrow, hblk, hinstr, hno_exc, hbk, hkval⟩ :=
    barrier_conts_mem hbc (ts, b, k) hmem'
  obtain ⟨σp, Es, arS, hkle, hmod, hpcσ, hsafe, hregs, hpre, envT, hlit, hnames, hlink⟩ :=
    hstep ts b k ss k0 sb si ok_k hev hne hlt_ep hpair hrow hblk hinstr hno_exc hbk hkval hs
  have S := stat Es envT hlit hnames
  let keep : Std.U32 → Prop := fun ov =>
    smf_allow.val[ov.val]? = some true ∧
    (∃ w ∈ st2.terms.val, ar2.nodes.val[w.val]? = some (.Val ov) ∧
      ov ≠ ssa_sym.sym.NONE ∧ st2.raw.val[ov.val]? ≠ some true)
  let : DecidablePred keep := Classical.decPred keep
  let ev : Std.U32 → Option FullVal :=
    fun ov => if ov ≠ ssa_sym.sym.NONE ∧ keep ov then Es.val ov.val else none
  let evFull : Std.U32 → Option FullVal :=
    fun ov =>
      letI := Classical.propDecidable (smf_allow.val[ov.val]? = some true →
        ¬ BeamcProofs.SsaSym.Ext.RawId X.f ov →
        σp.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry ov) = Es.val ov.val)
      if ov ≠ ssa_sym.sym.NONE ∧ (smf_allow.val[ov.val]? = some true →
        ¬ BeamcProofs.SsaSym.Ext.RawId X.f ov →
        σp.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry ov) = Es.val ov.val)
      then Es.val ov.val else none
  have hev_eq : ∀ ov, smf_allow.val[ov.val]? = some true →
      ∀ (w : Std.U32), w ∈ st2.terms.val → ar2.nodes.val[w.val]? = some (.Val ov) →
      ov ≠ ssa_sym.sym.NONE → st2.raw.val[ov.val]? ≠ some true →
      ev ov = evFull ov := by
    intro ov ha w hw hn hne0 hnr
    have hk : keep ov := ⟨ha, w, hw, hn, hne0, hnr⟩
    simp only [ev, evFull, hne0, hk, and_self, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    split
    · rfl
    · rename_i hneg
      exact absurd ⟨hne0, fun _ hnr' => hregs w ov hw hn hne0 hnr ha hnr'⟩ hneg
  let ps : PrefixSound X.f ev :=
    prefixSound_of_rows_pred S.rows S.raw keep Es
  have hat0 : ps.At b.val k.val [] :=
    ⟨σp, sb, hblk, hkle, hmod, hpcσ, hsafe,
      fun v ov hr _ hk hnr => by
        simp only [smResolve, List.reverse_nil, List.find?_nil] at hr
        subst hr
        obtain ⟨ha, w, hw, hnode, hne0, hnr0⟩ := hk
        exact hregs w v hw hnode hne0 hnr0 ha hnr,
      fun v ov hr _ => by
        simp only [smResolve, List.reverse_nil, List.find?_nil] at hr
        subst hr; exact Iff.rfl⟩
  obtain ⟨ht_s, hz_s⟩ := src_must_facts_at_in_sound ps hat0 hs
  obtain ⟨ht_a, hz_a⟩ := src_must_facts_at_in_allow hs
  refine ⟨evFull,
    fun e he => ?_,
    fun e he => ?_,
    fun vn npin hsp w ov v hw hnode hne_ov hnr hvn => ?_⟩
  · rcases ht_s e he with h | ⟨hm, ov, hn, hne', hnr', hf⟩
    · exact .inl h
    · rcases ht_a e he with h | ⟨ov', hn', ha'⟩
      · exact .inl h
      · have : ov' = ov := by rw [hn] at hn'; cases hn'; rfl
        subst ov'
        exact .inr ⟨hm, ov, hn, hne', hnr', fun v hv => hf v (by rw [hev_eq ov (by simpa [BeamcProofs.Ssa.deref_val] using ha') e.1 hm hn hne' hnr']; exact hv)⟩
  · rcases hz_s e he with h | ⟨hm, ov, hn, hne', hnr', hf⟩
    · exact .inl h
    · rcases hz_a e he with h | ⟨ov', hn', ha'⟩
      · exact .inl h
      · have : ov' = ov := by rw [hn] at hn'; cases hn'; rfl
        subst ov'
        exact .inr ⟨hm, ov, hn, hne', hnr', fun v hv => hf v (by rw [hev_eq ov (by simpa [BeamcProofs.Ssa.deref_val] using ha') e.1 hm hn hne' hnr']; exact hv)⟩
  · have hlt_ar2 := (List.getElem?_eq_some_iff.mp hnode).1
    have hden := hlink vn npin hsp w.val .Term v (Nat.lt_of_lt_of_le hlt_ar2 hpre.length_le) hvn
    have hnodeS : arS.nodes.val[w.val]? = some (.Val ov) :=
      BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hnode
    have hes : Es.val ov.val = some v := by
      rcases hden with hd | hdead
      · rw [BeamcProofs.SsaSym.denote] at hd
        simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hnodeS, Option.map_some,
          BeamcProofs.SsaSym.Ext.absNode] at hd
        exact hd
      · cases hdead.1
    dsimp only [evFull]
    rw [if_pos ⟨hne_ov, hregs w ov hw hnode hne_ov hnr⟩]
    exact hes

/-- `hlinkT` for `postBar_of_inv_allow` from `ValLinkV`, `DeadIsMapGet`, `EnvTyped`, and `VnLane`. -/
theorem hlinkT_of_valLink {X : CutCtx World} {ar2 arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS ps' : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {Es : Env}
    (hpre : ar2.nodes.val <+: arS.nodes.val)
    (hlink : ValLinkV arS arS vn Es)
    (hnd : DeadIsMapGet arS psS ps' vn Es)
    (hvnl : BeamcProofs.CertCheck.VnLane.VnLane vn)
    (envT : BeamcProofs.SsaSym.EnvTyped X.f Es) :
    ∀ b u t v, ar2.nodes.val[b]? = some (.Val u) →
      X.f.val_types.val[u.val]? = some .Term → vn b = some (t, v) → t = .Term := by
  intro b u t v hnode hft hvn
  have hlt2 := (List.getElem?_eq_some_iff.mp hnode).1
  have hnodeS : arS.nodes.val[b]? = some (.Val u) :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hnode
  have hden : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena arS) Es b = some v := by
    rcases hlink b t v (Nat.lt_of_lt_of_le hlt2 hpre.length_le) hvn with hd | hdead
    · exact hd
    · exact absurd hnodeS ((hnd b t v hdead hvn).2 u)
  rw [BeamcProofs.SsaSym.denote] at hden
  simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hnodeS, Option.map_some,
    BeamcProofs.SsaSym.Ext.absNode] at hden
  exact (hvnl b t v hvn).trans (envT.1 u.val .Term v hft hden).1

/-- Variant of `CutInvStep.invBody_of_onlyFactsChanged` that takes `SrcPart` and `NodeFacts`
directly for the unpacked witness `(Zn, vn, npin)` instead of ruling out `SrcOff` globally. -/
theorem invBody_of_onlyFactsChanged_src {X : CutCtx World} {entryCsr' : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs' : State World} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 st3 : certcheck_mach.MState}
    {cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P}
    {Zn : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)}
    (hof : OnlyFactsChanged st2 st3)
    (htagsSub : ∀ e ∈ st3.tags.val, e ∈ st2.tags.val ∨ e.1 ∈ st2.terms.val)
    (hnoTag : ∀ e ∈ st3.tags.val, e ∈ st2.tags.val ∨ ¬ WordNode ar2 e.1.val)
    (hnoSize : ∀ e ∈ st3.sizes.val, e ∈ st2.sizes.val ∨ ¬ WordNode ar2 e.1.val)
    (hco : BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn npin
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn
      (BeamcProofs.SsaSym.W.Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0) vn npin ps'.lits
      (ar2, st2))
    (hzi : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn)
    (hpx : pin.ctx = σt'.proc.ctxAddr)
    (vnl : BeamcProofs.CertCheck.VnLane.VnLane vn)
    (hsm : SlotMem (cm pi ar0 w0) st2 σt')
    (nf2 : NodeFacts ar2 st2 vn)
    (hmvi : MovedInv X pi ci ar0 w0 vn ar2 st2.moved.val st2.epoch npin
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (ma pi ar0 w0))
    (hcp : CurPinned ps' st2 npin)
    (hpp : BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word ar2 ps' npin)
    (hpf : BeamcProofs.CertCheck.PendPin.PendFree ps' ps'.lits (ar2, st2))
    (hal : BeamcProofs.CertCheck.Walk.AliveIn ar2 ps' st2.epoch)
    (hsp : SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
      (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin))
    (htpc : TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    (nf3 : NodeFacts ar2 st3 vn)
    (htermOK : ∀ E ρ φ,
      E.valNode = vn →
      BeamcProofs.CertCheck.Coh.Coh Zn
        (BeamcProofs.SsaSym.W.Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        ar2 st2 E ρ φ →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar2 st2 →
      BeamcProofs.CertCheck.CutWalk.ViewFacts X.f Zn npin ar2 st2 E.view →
      E.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') →
      BeamcProofs.RouteB.Cut.Word.ViewMem E →
      BeamcProofs.CertCheck.Walk.Pinned npin ar2.nodes.val.length ρ →
      (∀ b k w, 0 < w.val → BeamcProofs.CertCheck.Region.TermWord b k w st3 →
        (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.heap (ρ b.val + k.bv).toNat w.val)) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  have heq_ep : st3.epoch = st2.epoch := by rw [hof]
  have heq_mem : st3.mem = st2.mem := by rw [hof]
  have heq_terms : st3.terms = st2.terms := by rw [hof]
  have heq_moved : st3.moved = st2.moved := by rw [hof]
  have heq_regs : st3.regs = st2.regs := by rw [hof]
  have heq_flags : st3.flags = st2.flags := by rw [hof]
  have heq_heap0 : st3.heap0 = st2.heap0 := by rw [hof]
  have heq_room : st3.room = st2.room := by rw [hof]
  have heq_mf : st3.mem_facts = st2.mem_facts := by rw [hof]
  have heq_er : st3.epoch_regs = st2.epoch_regs := by rw [hof]
  have heq_sl : st3.stack_lo = st2.stack_lo := by rw [hof]
  have heq_sh : st3.stack_hi = st2.stack_hi := by rw [hof]
  have heq_st_ep : st3.epoch.val = st2.epoch.val := congrArg (·.val) heq_ep
  have hsn : ∀ x, BeamcProofs.CertCheck.Live.StateNode st3 x → BeamcProofs.CertCheck.Live.StateNode st2 x := by
    intro x hx
    unfold BeamcProofs.CertCheck.Live.StateNode at hx ⊢
    rcases hx with h | h | ⟨e, he, rfl⟩ | h | h
    · exact .inl (by rwa [← heq_regs])
    · exact .inr (.inl (by rwa [← heq_mem]))
    · rcases htagsSub e he with h1 | h2
      · exact .inr (.inr (.inl ⟨e, h1, rfl⟩))
      · exact .inr (.inr (.inr (.inr ⟨e.1, h2, rfl⟩)))
    · exact .inr (.inr (.inr (.inl (by rwa [← heq_er]))))
    · exact .inr (.inr (.inr (.inr (by rwa [← heq_terms]))))
  have hsnF : ∀ x, BeamcProofs.CertCheck.LiveWalk.StateNodeF st3 x → BeamcProofs.CertCheck.LiveWalk.StateNodeF st2 x := by
    intro x hx
    rcases hx with h | h
    · exact .inl (hsn x h)
    · exact .inr (by rwa [← heq_flags])
  have hco3 : BeamcProofs.CertCheck.Walk.CohAtP
      (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn npin
        (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn
      (BeamcProofs.SsaSym.W.Reads.ofState (seen X W ci σt' (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0) vn npin ps'.lits
      (ar2, st3) := by
    obtain ⟨b1, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci1, ecm, ema, evn, pn, hE⟩ := hco
    have hc3 : BeamcProofs.CertCheck.Coh.Coh Zn
        (BeamcProofs.SsaSym.W.Reads.ofState (seen X W ci σt' (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
        ar2 st3 E ρ φ := by
      have hseen : seen X W ci σt' (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) =
          seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) := by
        unfold seen; rfl
      rw [hseen]
      have hm3 : BeamcProofs.RouteB.Checker.MachInv.HoldsM ρ φ E st3
          (BeamcProofs.SsaSym.W.Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m) := {
        regs := fun r x hr => hc.hm.regs r x (by
          unfold BeamcProofs.RouteB.Checker.MachInv.RegHolds at hr ⊢
          rwa [← heq_regs])
        flags := by rw [heq_flags]; exact hc.hm.flags
        mem := by rw [heq_ep, heq_mem]; exact hc.hm.mem
        facts := by rw [heq_ep, heq_mem, heq_mf]; exact hc.hm.facts
        view := by rw [heq_ep]; exact hc.hm.view
      }
      have hreg3 : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3 := {
        stack := fun k w hw hsw => hc.region.stack k w hw (by
          unfold BeamcProofs.CertCheck.Region.StackWord at hsw ⊢
          rwa [← heq_sl, ← heq_sh])
        ctx := hc.region.ctx
        alloc := fun b k w hw haw => hc.region.alloc b k w hw (by
          unfold BeamcProofs.CertCheck.Region.HeapWord at haw ⊢
          rwa [← heq_heap0, ← heq_room])
        term := fun b k w hw tw => htermOK E ρ φ evn hc cv hE.2.known.1 vw hE.2.view pn b k w hw tw
        no_cursor := by rw [hof]; exact hc.region.no_cursor
      }
      exact {
        pv := hc.pv
        fv := hc.fv
        hm := hm3
        noOvf := hc.noOvf
        small := hc.small
        mem8 := by rw [heq_mem]; exact hc.mem8
        region := hreg3
      }
    have cv3 : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar2 st3 :=
      fun x hx => cv x (hsnF x hx)
    refine ⟨by rw [hof]; exact b1, by rw [hof]; exact bm, by rw [hof]; exact rb, lb, E, ρ, φ, hc3, opq, cv3,
      lt, ll, vw, ci1, ecm, ema, evn, pn, ?_⟩
    refine ⟨hE.1, ?_⟩
    rw [heq_ep]
    refine ⟨hE.2.epoch, hE.2.mem, hE.2.view, hE.2.sees, hE.2.live, ⟨?_, hE.2.known.2⟩⟩
    refine ⟨hE.2.known.1.1, fun w hw => ?_⟩
    rw [heq_terms] at hw
    rcases hE.2.known.1.2 w hw with hl | ⟨hwn, wd, x, hnp, hlr, ho⟩
    · exact .inl hl
    · refine .inr ⟨hwn, wd, x, hnp, hlr, ?_, ?_⟩
      · intro e he heq
        rcases hnoTag e he with h | hnot
        · exact ho.1 e h heq
        · rw [heq] at hnot; exact absurd hwn hnot
      · intro e he heq
        rcases hnoSize e he with h | hnot
        · exact ho.2 e h heq
        · rw [heq] at hnot; exact absurd hwn hnot
  refine ⟨Zn, vn, npin, hco3, hzi, ⟨hpx, vnl, ?_, .inl nf3, ?_, ?_⟩, hpp, ⟨?_, ?_⟩, .inl ?_, ?_⟩
  · unfold SlotMem; rwa [heq_ep, heq_mem]
  · simpa only [heq_moved, heq_ep] using hmvi
  · rw [hof]; exact hcp
  · exact ⟨fun x hx => hpf.1 x (hsnF x hx), hpf.2⟩
  · rwa [heq_ep]
  · rwa [heq_st_ep]
  · rw [hof]; exact htpc

/-- Variant of `postBar_of_inv_allow` taking `SrcPart` and `NodeFacts` directly for the witness
`(Zn, vn, npin)` — requires no global `∀ npin, ¬ SrcOff`. -/
theorem postBar_of_inv_allow_src {X : CutCtx World} {entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs' : State World} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st1 st2 st3 : certcheck_mach.MState}
    {cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P}
    {ev : certcheck_mach.Ev}
    {bar_cont : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : alloc.vec.Vec Bool}
    {Zn : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)}
    (hp : postEv X.f (alloc.vec.Vec.deref bar_cont) (alloc.vec.Vec.deref smf_allow) ar2 st1 st2 ev st3)
    (hbc : certcheck_mach.path_check.barrier_conts X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] = ok bar_cont)
    (hco : BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr' pin (ma pi ar0 w0) Zn npin
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') Zn
      (BeamcProofs.SsaSym.W.Reads.ofState (seen X W ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (cm pi ar0 w0) (ma pi ar0 w0) vn npin ps'.lits
      (ar2, st2))
    (hzi : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt' Zn)
    (hctx : pin.ctx = σt'.proc.ctxAddr)
    (vnl : BeamcProofs.CertCheck.VnLane.VnLane vn)
    (hsm : SlotMem (cm pi ar0 w0) st2 σt')
    (nf2 : NodeFacts ar2 st2 vn)
    (hmvi : MovedInv X pi ci ar0 w0 vn ar2 st2.moved.val st2.epoch npin
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') (ma pi ar0 w0))
    (hcp : CurPinned ps' st2 npin)
    (hpp : BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word ar2 ps' npin)
    (hpf : BeamcProofs.CertCheck.PendPin.PendFree ps' ps'.lits (ar2, st2))
    (hal : BeamcProofs.CertCheck.Walk.AliveIn ar2 ps' st2.epoch)
    (hsp : SrcPart X c σs' pi ci ar0 w0 ps' vn (pw pi ar0 w0) st2.epoch.val
      (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin))
    (htpc : TgtPc X W pin ci σt' (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true))
    (fa : BeamcProofs.CertCheck.Walk.Facts ar2)
    (stat : ∀ Es : Env, BeamcProofs.SsaSym.EnvTyped X.f Es → Es.literal = X.link.literal →
      X.SrcNames Es → Statics X Es)
    (hstep : ∀ ts b k ss k0 sb si ok_k,
      ev_barrier_step_val ev = some ts →
      ts ≠ ssa_sym.sym.NONE → st1.epoch < st2.epoch →
      (ts, ss) ∈ X.cert.paths.val[pi.val].pairs.val →
      certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss = ok (some (b, k0, false)) →
      X.f.blocks.val[b.val]? = some sb →
      sb.instrs.val[k0.val]? = some si →
      certcheck_mach.path_check.barrier_no_exc si = ok true →
      certcheck_mach.path_check.barrier_key si = ok (some ok_k) →
      k.val = k0.val + 1 →
      certcheck_mach.path_check.src_must_facts_at_in ar2 X.f st2 b k true (alloc.vec.Vec.deref smf_allow) = ok st3 →
      ∃ (σp : State World) (Es : Env) (arS : BeamcCore.Opt.ssa_sym.sym.Arena),
        k.val ≤ sb.instrs.val.length ∧
        σp.currentModule = X.m ∧
        σp.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b.val + k.val ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp ∧
        (∀ w ov, w ∈ st2.terms.val → ar2.nodes.val[w.val]? = some (.Val ov) →
          ov ≠ ssa_sym.sym.NONE → st2.raw.val[ov.val]? ≠ some true →
          smf_allow.val[ov.val]? = some true →
          ¬ BeamcProofs.SsaSym.Ext.RawId X.f ov →
          σp.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry ov) = Es.val ov.val) ∧
        ar2.nodes.val <+: arS.nodes.val ∧
        BeamcProofs.SsaSym.EnvTyped X.f Es ∧
        Es.literal = X.link.literal ∧
        X.SrcNames Es ∧
        ValLinkV arS arS vn Es ∧
        ∀ b0 u t v, ar2.nodes.val[b0]? = some (.Val u) →
          X.f.val_types.val[u.val]? = some .Term → vn b0 = some (t, v) → t = .Term) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  rcases postEv_cases hp with rfl | ⟨ts, b, k, hev, hne, hlt_ep, hmem, hs⟩
  · exact ⟨Zn, vn, npin, hco, hzi, ⟨hctx, vnl, hsm, .inl nf2, hmvi, hcp⟩, hpp, ⟨hpf, hal⟩, .inl hsp, htpc⟩
  have hmem' : (ts, b, k) ∈ bar_cont.val := by simpa [BeamcProofs.Ssa.deref_val] using hmem
  obtain ⟨ss, k0, sb, si, ok_k, hpair, hrow, hblk, hinstr, hno_exc, hbk, hkval⟩ :=
    barrier_conts_mem hbc (ts, b, k) hmem'
  obtain ⟨σp, Es, arS, hkle, hmod, hpcσ, hsafe, hregs, hpre, envT, hlit, hnames, hlink, hlinkT⟩ :=
    hstep ts b k ss k0 sb si ok_k hev hne hlt_ep hpair hrow hblk hinstr hno_exc hbk hkval hs
  have S := stat Es envT hlit hnames
  let keep : Std.U32 → Prop := fun ov =>
    smf_allow.val[ov.val]? = some true ∧
    (∃ w ∈ st2.terms.val, ar2.nodes.val[w.val]? = some (.Val ov) ∧
      ov ≠ ssa_sym.sym.NONE ∧ st2.raw.val[ov.val]? ≠ some true)
  let : DecidablePred keep := Classical.decPred keep
  let ev : Std.U32 → Option FullVal :=
    fun ov => if ov ≠ ssa_sym.sym.NONE ∧ keep ov then Es.val ov.val else none
  let evFull : Std.U32 → Option FullVal :=
    fun ov =>
      letI := Classical.propDecidable (smf_allow.val[ov.val]? = some true →
        ¬ BeamcProofs.SsaSym.Ext.RawId X.f ov →
        σp.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry ov) = Es.val ov.val)
      if ov ≠ ssa_sym.sym.NONE ∧ (smf_allow.val[ov.val]? = some true →
        ¬ BeamcProofs.SsaSym.Ext.RawId X.f ov →
        σp.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry ov) = Es.val ov.val)
      then Es.val ov.val else none
  have hev_eq : ∀ ov, smf_allow.val[ov.val]? = some true →
      ∀ (w : Std.U32), w ∈ st2.terms.val → ar2.nodes.val[w.val]? = some (.Val ov) →
      ov ≠ ssa_sym.sym.NONE → st2.raw.val[ov.val]? ≠ some true →
      ev ov = evFull ov := by
    intro ov ha w hw hn hne0 hnr
    have hk : keep ov := ⟨ha, w, hw, hn, hne0, hnr⟩
    simp only [ev, evFull, hne0, hk, and_self, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    split
    · rfl
    · rename_i hneg
      exact absurd ⟨hne0, fun _ hnr' => hregs w ov hw hn hne0 hnr ha hnr'⟩ hneg
  let ps : PrefixSound X.f ev :=
    prefixSound_of_rows_pred S.rows S.raw keep Es
  have hat0 : ps.At b.val k.val [] :=
    ⟨σp, sb, hblk, hkle, hmod, hpcσ, hsafe,
      fun v ov hr _ hk hnr => by
        simp only [smResolve, List.reverse_nil, List.find?_nil] at hr
        subst hr
        obtain ⟨ha, w, hw, hnode, hne0, hnr0⟩ := hk
        exact hregs w v hw hnode hne0 hnr0 ha hnr,
      fun v ov hr _ => by
        simp only [smResolve, List.reverse_nil, List.find?_nil] at hr
        subst hr; exact Iff.rfl⟩
  obtain ⟨ht_s, hz_s⟩ := src_must_facts_at_in_sound ps hat0 hs
  obtain ⟨ht_a, hz_a⟩ := src_must_facts_at_in_allow hs
  have hof : OnlyFactsChanged st2 st3 := (postEv_pbf hp).frame
  have heq_terms : st3.terms = st2.terms := by rw [hof]
  have htagsSub : ∀ e ∈ st3.tags.val, e ∈ st2.tags.val ∨ e.1 ∈ st2.terms.val :=
    fun e he => ((postEv_pbf hp).tags e he).imp id (·.1)
  have hTags : TagsSound ar2 st2 evFull st3.tags.val := fun e he => by
    rcases ht_s e he with h | ⟨hm, ov, hn, hne', hnr', hf⟩
    · exact .inl h
    · rcases ht_a e he with h | ⟨ov', hn', ha'⟩
      · exact .inl h
      · have : ov' = ov := by rw [hn] at hn'; cases hn'; rfl
        subst ov'
        exact .inr ⟨hm, ov, hn, hne', hnr', fun v hv =>
          hf v (by rw [hev_eq ov (by simpa [BeamcProofs.Ssa.deref_val] using ha') e.1 hm hn hne' hnr']; exact hv)⟩
  have hSizes : SizesSound ar2 st2 evFull st3.sizes.val := fun e he => by
    rcases hz_s e he with h | ⟨hm, ov, hn, hne', hnr', hf⟩
    · exact .inl h
    · rcases hz_a e he with h | ⟨ov', hn', ha'⟩
      · exact .inl h
      · have : ov' = ov := by rw [hn] at hn'; cases hn'; rfl
        subst ov'
        exact .inr ⟨hm, ov, hn, hne', hnr', fun v hv =>
          hf v (by rw [hev_eq ov (by simpa [BeamcProofs.Ssa.deref_val] using ha') e.1 hm hn hne' hnr']; exact hv)⟩
  have hnoTag : ∀ e ∈ st3.tags.val, e ∈ st2.tags.val ∨ ¬ WordNode ar2 e.1.val := fun e he => by
    rcases hTags e he with h | ⟨-, ov, hnode, -⟩
    · exact .inl h
    · exact .inr fun hwn => by rcases hwn with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [hnode] at h <;> cases h
  have hnoSize : ∀ e ∈ st3.sizes.val, e ∈ st2.sizes.val ∨ ¬ WordNode ar2 e.1.val := fun e he => by
    rcases hSizes e he with h | ⟨-, ov, hnode, -⟩
    · exact .inl h
    · exact .inr fun hwn => by rcases hwn with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [hnode] at h <;> cases h
  have hterm : ∀ w ∈ st2.terms.val, w.val < ar2.nodes.val.length := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE⟩ := hco
    intro w hw
    rcases hE.2.known.1.2 w hw with ⟨_, hnode, -⟩ | ⟨hwn, -⟩
    · exact (List.getElem?_eq_some_iff.mp hnode).1
    · rcases hwn with ⟨_, hnode⟩ | ⟨_, _, hnode⟩ <;> exact (List.getElem?_eq_some_iff.mp hnode).1
  have hcorr : ∀ (w ov : Std.U32) v, w ∈ st2.terms.val →
      ar2.nodes.val[w.val]? = some (.Val ov) →
      ov ≠ ssa_sym.sym.NONE → st2.raw.val[ov.val]? ≠ some true →
      vn w.val = some (.Term, v) → evFull ov = some v := by
    intro w ov v hw hnode hne_ov hnr hvn
    have hlt_ar2 := (List.getElem?_eq_some_iff.mp hnode).1
    have hden := hlink w.val .Term v (Nat.lt_of_lt_of_le hlt_ar2 hpre.length_le) hvn
    have hnodeS : arS.nodes.val[w.val]? = some (.Val ov) :=
      BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hnode
    have hes : Es.val ov.val = some v := by
      rcases hden with hd | hdead
      · rw [BeamcProofs.SsaSym.denote] at hd
        simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hnodeS, Option.map_some,
          BeamcProofs.SsaSym.Ext.absNode] at hd
        exact hd
      · cases hdead.1
    dsimp only [evFull]
    rw [if_pos ⟨hne_ov, hregs w ov hw hnode hne_ov hnr⟩]
    exact hes
  have nf3 : NodeFacts ar2 st3 vn := nodeFacts_of_sound_at nf2 hTags hSizes hterm hcorr
  refine invBody_of_onlyFactsChanged_src hof htagsSub hnoTag hnoSize hco hzi hctx vnl hsm nf2 hmvi hcp
    hpp hpf hal hsp htpc nf3 ?_
  intro E ρ φ evn hc cv hkn vw hvm pn b0 k0 w0 hw0 tw
  have hzone : ∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn.heap a 8 := fun a x hx => by
    refine ⟨?_, hkn.1 a x hx⟩
    obtain ⟨m, -, hm⟩ := hvm
    have hw := hm a x hx
    unfold BeamcProofs.Sim.Memory.words at hw
    split at hw
    · omega
    · cases hw
  have hb_mem : b0 ∈ st2.terms.val := by
    have := BeamcProofs.CertCheck.Region.contains_mem tw.1
    rwa [BeamcProofs.Ssa.deref_val, heq_terms] at this
  rcases hkn.2 b0 hb_mem with ⟨u, hnode, hft⟩ | ⟨hwn, wpin, x, hnp, hlr, ho⟩
  · have hisv : ((wArena ar2)[b0.val]?.any isValueNode) = true := by
      rw [BeamcProofs.CertCheck.Rebuild.w_plain hnode (by simp [decodeLeaf])]; rfl
    have hlive : E.live b0.val := by
      have hrl := cv b0.val (.inl (.inr (.inr (.inr (.inr ⟨b0, hb_mem, rfl⟩)))))
      exact (hrl ar2 ⟨List.prefix_refl _, id⟩ hc.noOvf hc.small fa.1) b0.val .refl
        (by rw [BeamcProofs.CertCheck.Rebuild.w_plain hnode (by simp [decodeLeaf])]; rfl)
    obtain ⟨t, v, hvnw, hlr⟩ := hc.pv.value b0.val hlive hisv
    have hvnw' : vn b0.val = some (t, v) := by rwa [← evn]
    have ht_term : t = .Term := hlinkT b0.val u t v hnode hft hvnw'
    subst ht_term
    exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region hzone hlr (nf3.val b0 v hisv hvnw') tw
  · have ho3 : BeamcProofs.CertCheck.FactDefs.ObjFacts st3 b0 x :=
      ⟨fun e he heq => by
        rcases hnoTag e he with h | hnot
        · exact ho.1 e h heq
        · rw [heq] at hnot; exact absurd hwn hnot,
       fun e he heq => by
        rcases hnoSize e he with h | hnot
        · exact ho.2 e h heq
        · rw [heq] at hnot; exact absurd hwn hnot⟩
    have hpin : ρ b0.val = wpin := (pn b0.val wpin hnp).2
    rw [hpin]
    exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region hzone hlr ho3 tw

/-- `clear_defs` preserves `env[w]` and `readable[w]` for every `w` not in `defs`. -/
theorem clear_defs_keeps_outside {v : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {ps ps' : certcheck_mach.path_check.P}
    (h : certcheck_mach.path_check.clear_defs ps v = ok ps') :
    ∀ w : Nat, (∀ p ∈ v.val, p.1.val ≠ w) →
      ps'.env.val[w]? = ps.env.val[w]? ∧ ps'.readable.val[w]? = ps.readable.val[w]? := by
  unfold certcheck_mach.path_check.clear_defs certcheck_mach.path_check.clear_defs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => ∀ w : Nat, (∀ p ∈ v.val, p.1.val ≠ w) →
      x.1.env.val[w]? = ps.env.val[w]? ∧ x.1.readable.val[w]? = ps.readable.val[w]?)
    (fun r => ∀ w : Nat, (∀ p ∈ v.val, p.1.val ≠ w) →
      r.env.val[w]? = ps.env.val[w]? ∧ r.readable.val[w]? = ps.readable.val[w]?)
    ?_ ?_ (ps, 0#usize) ps' (fun _ _ => ⟨rfl, rfl⟩) h
  · rintro ⟨p1, d1⟩ ⟨p2, d2⟩ hP step
    unfold certcheck_mach.path_check.clear_defs_loop.body at step
    dsimp only at step
    by_cases hlt : d1 < Slice.len v
    · rw [if_pos hlt] at step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨vi, snd1⟩, hidx, step⟩ := step
      obtain ⟨hdlt, hveq⟩ : ∃ hi : d1.val < v.val.length, (vi, snd1) = v.val[d1.val] := by
        unfold Slice.index_usize at hidx
        split at hidx
        · simp at hidx
        · rename_i y hy
          have hi : d1.val < v.val.length := (List.getElem?_eq_some_iff.mp hy).1
          exact ⟨hi, by
            have := Result.ok_injective hidx
            subst this
            exact (List.getElem?_eq_some_iff.mp hy).2.symm⟩
      change (do
        let u ← lift (UScalar.cast .Usize vi)
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) p1.env u
        let (v, v1) ←
          if u < alloc.vec.Vec.len p1.readable then do
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) p1.readable u
            ok (index_mut_back ssa_sym.sym.NONE, index_mut_back1 false)
          else ok (index_mut_back ssa_sym.sym.NONE, p1.readable)
        let d1 ← d1 + 1#usize
        ok (ControlFlow.cont ({ p1 with env := v, readable := v1 }, d1))) = ok (ControlFlow.cont (p2, d2)) at step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨u, hu, step⟩ := step
      have hu_eq : u.val = vi.val := by
        have := Result.ok_injective hu; subst this; exact BeamcProofs.Ssa.cast_usize vi
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨_, back⟩, hbm, step⟩ := step
      obtain ⟨-, hback⟩ := BeamcProofs.CertCheck.SubstMemo.vec_index_mut_ok hbm
      change (do
        let (v, v1) ←
          if u < alloc.vec.Vec.len p1.readable then do
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) p1.readable u
            ok (back ssa_sym.sym.NONE, index_mut_back1 false)
          else ok (back ssa_sym.sym.NONE, p1.readable)
        let d1 ← d1 + 1#usize
        ok (ControlFlow.cont ({ p1 with env := v, readable := v1 }, d1))) = ok (ControlFlow.cont (p2, d2)) at step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨v', v1'⟩, hif, step⟩ := step
      change (do
        let d1 ← d1 + 1#usize
        ok (ControlFlow.cont ({ p1 with env := v', readable := v1' }, d1))) = ok (ControlFlow.cont (p2, d2)) at step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      have heq := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      by_cases hr : u < alloc.vec.Vec.len p1.readable
      · rw [if_pos hr] at hif
        rw [BeamcProofs.Ssa.bind_eq_ok] at hif; obtain ⟨⟨_, back1⟩, hbm1, hif⟩ := hif
        obtain ⟨-, hback1⟩ := BeamcProofs.CertCheck.SubstMemo.vec_index_mut_ok hbm1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hif)
        intro w hw
        have hne : u.val ≠ w := by
          rw [hu_eq]
          have hmem : v.val[d1.val] ∈ v.val := List.getElem_mem hdlt
          exact hw _ (hveq ▸ hmem)
        have ⟨he0, hr0⟩ := hP w hw
        exact ⟨by dsimp only; rw [hback ssa_sym.sym.NONE, List.getElem?_set_ne hne, he0],
               by dsimp only; rw [hback1 false, List.getElem?_set_ne hne, hr0]⟩
      · rw [if_neg hr] at hif
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hif)
        intro w hw
        have hne : u.val ≠ w := by
          rw [hu_eq]
          have hmem : v.val[d1.val] ∈ v.val := List.getElem_mem hdlt
          exact hw _ (hveq ▸ hmem)
        have ⟨he0, hr0⟩ := hP w hw
        exact ⟨by dsimp only; rw [hback ssa_sym.sym.NONE, List.getElem?_set_ne hne, he0], hr0⟩
    · rw [if_neg hlt] at step
      nomatch Result.ok_injective step
  · rintro ⟨p1, d1⟩ r hP step
    unfold certcheck_mach.path_check.clear_defs_loop.body at step
    dsimp only at step
    by_cases hlt : d1 < Slice.len v
    · rw [if_pos hlt] at step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨vi, _⟩, -, step⟩ := step
      change (do
        let u ← lift (UScalar.cast .Usize vi)
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) p1.env u
        let (v, v1) ←
          if u < alloc.vec.Vec.len p1.readable then do
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) p1.readable u
            ok (index_mut_back ssa_sym.sym.NONE, index_mut_back1 false)
          else ok (index_mut_back ssa_sym.sym.NONE, p1.readable)
        let d1 ← d1 + 1#usize
        ok (ControlFlow.cont ({ p1 with env := v, readable := v1 }, d1))) = ok (ControlFlow.done r) at step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨u, -, step⟩ := step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨_, back⟩, -, step⟩ := step
      change (do
        let (v, v1) ←
          if u < alloc.vec.Vec.len p1.readable then do
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) p1.readable u
            ok (back ssa_sym.sym.NONE, index_mut_back1 false)
          else ok (back ssa_sym.sym.NONE, p1.readable)
        let d1 ← d1 + 1#usize
        ok (ControlFlow.cont ({ p1 with env := v, readable := v1 }, d1))) = ok (ControlFlow.done r) at step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨⟨v', v1'⟩, -, step⟩ := step
      change (do
        let d1 ← d1 + 1#usize
        ok (ControlFlow.cont ({ p1 with env := v', readable := v1' }, d1))) = ok (ControlFlow.done r) at step
      rw [BeamcProofs.Ssa.bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · rw [if_neg hlt] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      exact hP

/-- `bind_params` preserves `env[w]` and `readable[w]` for every `w` not in `tblk.params`. -/
theorem bind_params_keeps_outside {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps ps' : certcheck_mach.path_check.P} {t : Std.U32} {a : Slice Std.U32}
    (h : certcheck_mach.path_check.bind_params f ps t a = ok (true, ps')) :
    ∃ tblk, f.blocks.val[t.val]? = some tblk ∧
      ∀ w : BeamcCore.Opt.ssa.ValId, w ∉ tblk.params.val →
        (BeamcProofs.SsaSym.Ext.envOf ps')[w.val]? = (BeamcProofs.SsaSym.Ext.envOf ps)[w.val]? ∧
        ps'.readable.val[w.val]? = ps.readable.val[w.val]? := by
  obtain ⟨tblk, htblk, -, hrd, -, -, -, hout, -⟩ := BeamcProofs.SsaSym.Ext.bind_params_spec h
  exact ⟨tblk, htblk, fun w hw => ⟨hout w hw, by rw [hrd]⟩⟩

/-- `join_row` preserves `env[w]` and `readable[w]` for every `w` not in `s3.defs`. -/
theorem join_row_keeps_outside {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {ps ps' : certcheck_mach.path_check.P}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Std.Usize × Std.U32)}
    (h : certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved')) :
    ∃ (uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (args : alloc.vec.Vec Std.U32)
      (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym),
      certcheck_mach.path_check.instr_sym ar1 f ins (alloc.vec.Vec.deref args) = ok (s3, ar') ∧
      ∀ w : Nat, (∀ p ∈ s3.defs.val, p.1.val ≠ w) →
        (BeamcProofs.SsaSym.Ext.envOf ps')[w]? = (BeamcProofs.SsaSym.Ext.envOf ps)[w]? ∧
        ps'.readable.val[w]? = ps.readable.val[w]? := by
  obtain ⟨uses, args, ar1, s3, -, -, -, -, hsym, -, hk⟩ := BeamcProofs.SsaSym.Ext.join_row_true h
  refine ⟨uses, args, ar1, s3, hsym, fun w hw => ?_⟩
  rcases hk with ⟨-, rfl, -⟩ | ⟨-, vi, i1, hdefs, -, henv, -, -, -, hread, -⟩
  · exact ⟨rfl, rfl⟩
  · have hne : vi.val ≠ w := hw (vi, i1) (by rw [hdefs]; simp)
    exact ⟨by rw [henv, List.getElem?_set_ne hne], by rw [hread, List.getElem?_set_ne hne]⟩

/-- `ssa.verify.instr_defs ins (Vec.new _)` computes `CoreToFullSsa.instrDests ins`. -/
theorem instr_defs_of_instrDests (ins : BeamcCore.Opt.ssa.SsaInstr) :
    ∀ defs, ssa.verify.instr_defs ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
      defs.val = BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins := by
  have hclone : ∀ (l : List BeamcCore.Opt.ssa.ValId)
      (r : { l' : List BeamcCore.Opt.ssa.ValId // l'.length = l.length }),
      List.mapM_with_length BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone.clone l = ok r →
      r.val = l := by
    intro l
    induction l with
    | nil =>
      intro r hr
      simp only [List.mapM_with_length] at hr
      exact congrArg Subtype.val (Result.ok_injective hr).symm
    | cons a t ih =>
      intro r hr
      simp only [List.mapM_with_length] at hr
      rw [BeamcProofs.Ssa.bind_eq_ok] at hr; obtain ⟨a', ha', hr⟩ := hr
      rw [BeamcProofs.Ssa.bind_eq_ok] at hr; obtain ⟨t', ht', hr⟩ := hr
      have hcl : a' = a := by
        unfold BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone.clone at ha'
        exact (Result.ok_injective ha').symm
      have heq := congrArg Subtype.val (Result.ok_injective hr).symm
      simp only [heq, hcl, ih t' ht']
  have hext : ∀ (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) defs,
      alloc.vec.Vec.extend_from_slice BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone
        (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) (alloc.vec.Vec.deref ds) = ok defs →
      defs.val = ds.val := by
    intro ds defs h
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.extend_from_slice, alloc.vec.Vec.deref] at h
    rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨s', hs', h⟩ := h
    have h1 := congrArg (·.val) (Result.ok_injective h).symm
    simpa [hclone ds.val s' hs'] using h1
  have hpush1 : ∀ (d : BeamcCore.Opt.ssa.ValId) defs,
      alloc.vec.Vec.push (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) d = ok defs →
      defs.val = [d] := by
    intro d defs h
    simp only [alloc.vec.Vec.push, alloc.vec.Vec.new] at h
    split at h
    · simpa using congrArg (·.val) (Result.ok_injective h).symm
    · simp at h
  intro defs h
  cases ins <;>
    unfold ssa.verify.instr_defs BeamcCore.Opt.ssa.verify.instr_defs at h <;>
    dsimp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests] at h ⊢
  all_goals first
    | exact hpush1 _ defs h
    | exact hext _ defs h
    | (exact congrArg (·.val) (Result.ok_injective h).symm)
    | (rw [BeamcProofs.Ssa.bind_eq_ok] at h; obtain ⟨v1, hv1, h⟩ := h
       have h1 := hpush1 _ v1 hv1
       simp only [alloc.vec.Vec.push] at h
       split at h
       · have h2 := congrArg (·.val) (Result.ok_injective h).symm
         simpa [h1] using h2
       · simp at h)

/-- Every supported `Recipe` produced by `BeamcProofs.SsaSym.Ext.recipe` only defines values in
`CoreToFullSsa.instrDests ins`. -/
theorem recipeDefs_in_instrDests {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : List Nat}
    {ar ar' : BeamcProofs.SsaSym.Ext.Arena} {r : BeamcProofs.SsaSym.Ext.InstrSym}
    (h : BeamcProofs.SsaSym.Ext.RecipeR ar (BeamcProofs.SsaSym.Ext.recipe f ins args) ar' r)
    (hsup : r.kind ≠ .unsupported) :
    ∀ p ∈ r.defs, ∃ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins, d.val = p.1 := by
  have hbase : ∀ (rc : BeamcProofs.SsaSym.Ext.Recipe),
      rc = BeamcProofs.SsaSym.Ext.baseRecipe f ins args →
      BeamcProofs.SsaSym.Ext.RecipeR ar rc ar' r →
      r.kind ≠ .unsupported →
      ∀ p ∈ r.defs, ∃ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins, d.val = p.1 := by
    intro rc hrc hR hk p hp
    subst hrc
    cases ins <;>
      unfold BeamcProofs.SsaSym.Ext.baseRecipe at hR <;>
      dsimp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests] at hR ⊢
    all_goals try (simp only [BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk)
    all_goals try (
      split at hR <;> try (split at hR) <;> try (split at hR)
      all_goals try (simp only [BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk)
      all_goals try (
        simp only [BeamcProofs.SsaSym.Ext.RecipeR] at hR
        rcases hR with ⟨_, _, hr⟩ | ⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, _, hr⟩
        all_goals (subst hr; simp at hp; exact ⟨_, by simp, hp.1.symm⟩)))
    case Prim dsts op pargs fail =>
      cases hdv : dsts.val with
      | nil => simp [hdv, BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk
      | cons d ds =>
        cases ds with
        | cons _ _ => simp [hdv, BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk
        | nil =>
          cases fail with
          | some _ => simp [hdv, BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk
          | none =>
            simp only [hdv] at hR
            split at hR
            · cases op <;> cases hps : pargs.val <;> try (
                simp [hps, BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk)
              all_goals (
                simp only [hps] at hR
                split at hR <;> try (simp [BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk)
                all_goals (
                  obtain ⟨_, _, hr⟩ := hR
                  subst hr; simp at hp; exact ⟨d, by simp, hp.1.symm⟩))
            · simp [BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk
    case CallDirect dsts _ _ exc =>
      split at hR
      · simp [BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk
      · obtain ⟨_, hr⟩ := hR
        subst hr; simp only [List.mem_map] at hp
        obtain ⟨d, hd, rfl⟩ := hp
        exact ⟨d, hd, rfl⟩
  have hext : ∀ (rc : BeamcProofs.SsaSym.Ext.Recipe),
      rc = BeamcProofs.SsaSym.Ext.extRecipe f ins args →
      BeamcProofs.SsaSym.Ext.RecipeR ar rc ar' r →
      r.kind ≠ .unsupported →
      ∀ p ∈ r.defs, ∃ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins, d.val = p.1 := by
    intro rc hrc hR hk p hp
    subst hrc
    cases ins with
    | Prim dsts op pargs fail =>
      cases op with
      | FloatBox =>
        unfold BeamcProofs.SsaSym.Ext.extRecipe at hR
        split at hR
        · split at hR
          · obtain ⟨_, _, hr⟩ := hR; subst hr; simp at hp
            exact ⟨_, by simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests, *], hp.1.symm⟩
          · simp [BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk
        · exact hbase _ rfl hR hk p hp
      | FloatUnbox =>
        unfold BeamcProofs.SsaSym.Ext.extRecipe at hR
        split at hR
        · split at hR
          · obtain ⟨_, _, _, _, _, hr⟩ := hR; subst hr; simp at hp
            exact ⟨_, by simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests, *], hp.1.symm⟩
          · simp [BeamcProofs.SsaSym.Ext.RecipeR] at hR; exact absurd hR.2 hk
        · exact hbase _ rfl hR hk p hp
      | _ => exact hbase _ rfl hR hk p hp
    | _ => exact hbase _ rfl hR hk p hp
  cases ins with
  | Prim dsts op pargs fail =>
    cases op with
    | HasMapFields | MapPutAssoc | MapPutExact | GetException | ReRaise =>
      unfold BeamcProofs.SsaSym.Ext.recipe at h
      split at h
      · obtain ⟨_, hr⟩ := h; subst hr; simp only [List.mem_map] at hp
        obtain ⟨d, hd, rfl⟩ := hp; exact ⟨d, hd, rfl⟩
      · simp [BeamcProofs.SsaSym.Ext.RecipeR] at h; exact absurd h.2 hsup
    | MapGetElements =>
      unfold BeamcProofs.SsaSym.Ext.recipe at h
      split at h
      · cases fail with
        | none =>
          obtain ⟨_, hr⟩ := h; subst hr; simp only [List.mem_map] at hp
          obtain ⟨d, hd, rfl⟩ := hp; exact ⟨d, hd, rfl⟩
        | some e =>
          obtain ⟨_, hr⟩ := h; subst hr; simp only [List.mem_map] at hp
          obtain ⟨d, hd, rfl⟩ := hp; exact ⟨d, hd, rfl⟩
      · simp [BeamcProofs.SsaSym.Ext.RecipeR] at h; exact absurd h.2 hsup
    | _ => exact hext _ rfl h hsup p hp
  | CallBif dst _ _ _ fl =>
    cases fl <;> (
      unfold BeamcProofs.SsaSym.Ext.recipe at h
      obtain ⟨_, hr⟩ := h; subst hr; simp at hp
      exact ⟨dst, by simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests], hp.1.symm⟩)
  | CallApply dst _ _ _ fl =>
    cases fl with
    | none =>
      unfold BeamcProofs.SsaSym.Ext.recipe at h
      obtain ⟨_, hr⟩ := h; subst hr; simp at hp
      exact ⟨dst, by simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests], hp.1.symm⟩
    | some _ => exact hext _ rfl h hsup p hp
  | CallFun dst _ _ fl =>
    cases fl with
    | none =>
      unfold BeamcProofs.SsaSym.Ext.recipe at h
      obtain ⟨_, hr⟩ := h; subst hr; simp at hp
      exact ⟨dst, by simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests], hp.1.symm⟩
    | some _ => exact hext _ rfl h hsup p hp
  | Send dst _ _ _ =>
    unfold BeamcProofs.SsaSym.Ext.recipe at h
    obtain ⟨_, hr⟩ := h; subst hr; simp at hp
    exact ⟨dst, by simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests], hp.1.symm⟩
  | MakeFun dst _ _ =>
    unfold BeamcProofs.SsaSym.Ext.recipe at h
    obtain ⟨_, hr⟩ := h; subst hr; simp at hp
    exact ⟨dst, by simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests], hp.1.symm⟩
  | _ => exact hext _ rfl h hsup p hp

/-- Every supported `path_check::instr_sym` call only defines values in
`CoreToFullSsa.instrDests ins` (and hence in `ssa.verify.instr_defs ins`). -/
theorem instr_sym_defs_in_instr_defs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : Slice Std.U32} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (h : certcheck_mach.path_check.instr_sym ar f ins args = ok (s3, ar'))
    (nov : ar'.overflow = false) (bound : (BeamcProofs.SsaSym.Ext.absArena ar').length < BeamcProofs.SsaSym.NONE)
    (hsup : s3.kind ≠ .Unsupported) :
    ∀ p ∈ s3.defs.val, ∃ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins, d.val = p.1.val := by
  have hr := BeamcProofs.SsaSym.Ext.instr_sym_realizes h nov bound
  have hnk : (BeamcProofs.SsaSym.Ext.absInstrSym s3).kind ≠ .unsupported := by
    cases hk : s3.kind <;> simp [BeamcProofs.SsaSym.Ext.absInstrSym, hk] at hsup ⊢
  rcases hr.2 with hbad | hR
  · exact absurd hbad hnk
  · intro p hp
    have hmem : (p.1.val, p.2.val) ∈ (BeamcProofs.SsaSym.Ext.absInstrSym s3).defs := by
      simp only [BeamcProofs.SsaSym.Ext.absInstrSym, List.mem_map]
      exact ⟨p, hp, rfl⟩
    exact recipeDefs_in_instrDests hR hnk (p.1.val, p.2.val) hmem

/-- `TailNext` preserves `env[w]` and `readable[w]` for every `w` not defined by `s3.defs`. -/
theorem tailNext_keeps_outside {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    {ar2 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : BeamcProofs.SsaSym.Ext.TailNext px ps w ins s3 ar2 ar' ps' w') :
    ∀ v : Nat, (∀ p ∈ s3.defs.val, p.1.val ≠ v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
      ps'.readable.val[v]? = ps.readable.val[v]? := by
  intro v hv
  rcases h with ⟨-, -, rfl, -⟩ | ⟨-, -, -, vi, i1, hdefs, -, henv, hread, -⟩ |
    ⟨-, vi, i1, _, _, hdefs, -, -, -, henv, hread, -⟩
  · exact ⟨rfl, rfl⟩
  · have hne : vi.val ≠ v := hv (vi, i1) (by rw [hdefs]; simp)
    exact ⟨by rw [henv, List.getElem?_set_ne hne], by rw [hread]⟩
  · have hne : vi.val ≠ v := hv (vi, i1) (by rw [hdefs]; simp)
    exact ⟨by rw [henv, List.getElem?_set_ne hne], by rw [hread]⟩

end BeamcProofs.CertCheck.CutWalk
