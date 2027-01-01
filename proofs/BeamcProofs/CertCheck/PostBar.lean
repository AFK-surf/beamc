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

/-- `absNode` is injective on `.Val`. -/
theorem absNode_eq_val_iff (n : BeamcCore.Opt.ssa_sym.sym.Node) (ov : Std.U32) :
    BeamcProofs.SsaSym.Ext.absNode n = .val ov.val ↔ n = .Val ov := by
  constructor
  · intro h
    cases n <;> simp only [BeamcProofs.SsaSym.Ext.absNode] at h
    · exact congrArg BeamcCore.Opt.ssa_sym.sym.Node.Val (UScalar.eq_of_val_eq (by injection h))
    all_goals try (split at h <;> cases h)
    all_goals cases h
  · intro h; subst h; rfl

/-- An `absArena` prefix preserves `.Val` node lookups. -/
theorem absPrefix_getElem?_val {a b : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hpre : BeamcProofs.SsaSym.Ext.absArena a <+: BeamcProofs.SsaSym.Ext.absArena b)
    {i : Nat} {ov : Std.U32} (h : a.nodes.val[i]? = some (.Val ov)) :
    b.nodes.val[i]? = some (.Val ov) := by
  have ha : (BeamcProofs.SsaSym.Ext.absArena a)[i]? = some (.val ov.val) := by
    simp [BeamcProofs.SsaSym.Ext.absArena, h, BeamcProofs.SsaSym.Ext.absNode]
  have hb := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre ha
  simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, Option.map_eq_some_iff] at hb
  obtain ⟨n, hn, heq⟩ := hb
  rw [(absNode_eq_val_iff n ov).mp heq] at hn
  exact hn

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
        BeamcProofs.SsaSym.Ext.absArena ar2 <+: BeamcProofs.SsaSym.Ext.absArena arS ∧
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
  have hlen_le : ar2.nodes.val.length ≤ arS.nodes.val.length := by
    simpa [BeamcProofs.SsaSym.Ext.absArena] using hpre.length_le
  have hden := hlink vn npin hsp w.val .Term v (Nat.lt_of_lt_of_le hlt_ar2 hlen_le) hvn
  have hnodeS : arS.nodes.val[w.val]? = some (.Val ov) :=
    absPrefix_getElem?_val hpre hnode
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
        BeamcProofs.SsaSym.Ext.absArena ar2 <+: BeamcProofs.SsaSym.Ext.absArena arS ∧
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
    have hlen_le : ar2.nodes.val.length ≤ arS.nodes.val.length := by
      simpa [BeamcProofs.SsaSym.Ext.absArena] using hpre.length_le
    have hden := hlink vn npin hsp w.val .Term v (Nat.lt_of_lt_of_le hlt_ar2 hlen_le) hvn
    have hnodeS : arS.nodes.val[w.val]? = some (.Val ov) :=
      absPrefix_getElem?_val hpre hnode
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
    (hpre : BeamcProofs.SsaSym.Ext.absArena ar2 <+: BeamcProofs.SsaSym.Ext.absArena arS)
    (hlink : ValLinkV arS arS vn Es)
    (hnd : DeadIsMapGet arS psS ps' vn Es)
    (hvnl : BeamcProofs.CertCheck.VnLane.VnLane vn)
    (envT : BeamcProofs.SsaSym.EnvTyped X.f Es) :
    ∀ b u t v, ar2.nodes.val[b]? = some (.Val u) →
      X.f.val_types.val[u.val]? = some .Term → vn b = some (t, v) → t = .Term := by
  intro b u t v hnode hft hvn
  have hlt2 := (List.getElem?_eq_some_iff.mp hnode).1
  have hnodeS : arS.nodes.val[b]? = some (.Val u) :=
    absPrefix_getElem?_val hpre hnode
  have hlen_le : ar2.nodes.val.length ≤ arS.nodes.val.length := by
    simpa [BeamcProofs.SsaSym.Ext.absArena] using hpre.length_le
  have hden : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena arS) Es b = some v := by
    rcases hlink b t v (Nat.lt_of_lt_of_le hlt2 hlen_le) hvn with hd | hdead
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
        BeamcProofs.SsaSym.Ext.absArena ar2 <+: BeamcProofs.SsaSym.Ext.absArena arS ∧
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
    have hlen_le : ar2.nodes.val.length ≤ arS.nodes.val.length := by
      simpa [BeamcProofs.SsaSym.Ext.absArena] using hpre.length_le
    have hden := hlink w.val .Term v (Nat.lt_of_lt_of_le hlt_ar2 hlen_le) hvn
    have hnodeS : arS.nodes.val[w.val]? = some (.Val ov) :=
      absPrefix_getElem?_val hpre hnode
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
      peel_bind hr as t' with ht'
      peel_bind hr as a' with ha'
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
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.extend_from_slice, alloc.vec.Vec.deref,
      List.clone] at h
    by_cases hle : (alloc.vec.Vec.from ([] : List BeamcCore.Opt.ssa.ValId) (by simp)).length +
        (Slice.from ds.val ds.property).length ≤ Usize.max
    · simp only [hle, ↓reduceDIte] at h
      peel_bind h as s' with hs'
      have h1 := congrArg (·.val) (Result.ok_injective h).symm
      have hs := hclone (Slice.from ds.val ds.property).val s' hs'
      simpa [hs] using h1
    · simp only [hle, ↓reduceDIte] at h
      simp at h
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
    {ar ar' : BeamcProofs.SsaSym.Arena} {r : BeamcProofs.SsaSym.InstrSym}
    (h : BeamcProofs.SsaSym.Ext.RecipeR ar (BeamcProofs.SsaSym.Ext.recipe f ins args) ar' r)
    (hsup : r.kind ≠ .unsupported) :
    ∀ p ∈ r.defs, ∃ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins, d.val = p.1.val := by
  let okD (rc : BeamcProofs.SsaSym.Ext.Recipe) (ds : List BeamcCore.Opt.ssa.ValId) : Prop :=
    match rc with
    | .pure d _ => d ∈ ds
    | .fallible d _ _ _ => d ∈ ds
    | .raising d _ _ => d ∈ ds
    | .effect dsts => ∀ d ∈ dsts, d ∈ ds
    | .effectExit d _ => d ∈ ds
    | .effectExits dsts _ => ∀ d ∈ dsts, d ∈ ds
    | .marker => True
    | .unsupported => True
  have hsound : ∀ (rc : BeamcProofs.SsaSym.Ext.Recipe) (ds : List BeamcCore.Opt.ssa.ValId),
      BeamcProofs.SsaSym.Ext.RecipeR ar rc ar' r →
      r.kind ≠ .unsupported →
      okD rc ds →
      ∀ p ∈ r.defs, ∃ d ∈ ds, d.val = p.1.val := by
    intro rc ds hR hk hok p hp
    cases rc with
    | pure d t =>
      obtain ⟨_, -, hr⟩ := hR; subst hr; simp at hp; subst hp; exact ⟨d, hok, rfl⟩
    | fallible d t u e =>
      obtain ⟨_, _, _, -, -, hr⟩ := hR; subst hr; simp at hp; subst hp; exact ⟨d, hok, rfl⟩
    | raising d t u =>
      obtain ⟨_, _, _, -, -, hr⟩ := hR; subst hr; simp at hp; subst hp; exact ⟨d, hok, rfl⟩
    | effect dsts =>
      obtain ⟨-, hr⟩ := hR; subst hr; simp only [List.mem_map] at hp
      obtain ⟨d, hd, rfl⟩ := hp; exact ⟨d, hok d hd, rfl⟩
    | effectExit d e =>
      obtain ⟨-, hr⟩ := hR; subst hr; simp at hp; subst hp; exact ⟨d, hok, rfl⟩
    | effectExits dsts e =>
      obtain ⟨-, hr⟩ := hR; subst hr; simp only [List.mem_map] at hp
      obtain ⟨d, hd, rfl⟩ := hp; exact ⟨d, hok d hd, rfl⟩
    | marker =>
      obtain ⟨-, hr⟩ := hR; subst hr; simp [BeamcProofs.SsaSym.InstrSym.other] at hp
    | unsupported =>
      exact absurd hR.2 hk
  have hbase : okD (BeamcProofs.SsaSym.Ext.baseRecipe f ins args)
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins) := by
    cases ins <;>
      simp only [BeamcProofs.SsaSym.Ext.baseRecipe,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests]
    all_goals repeat (first
      | exact trivial
      | exact List.mem_singleton_self _
      | exact fun _ hd => hd
      | split)
    all_goals simp_all [okD]
  have hext : okD (BeamcProofs.SsaSym.Ext.extRecipe f ins args)
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins) := by
    unfold BeamcProofs.SsaSym.Ext.extRecipe
    split
    · split
      · simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests]
        split <;> simp_all [okD]
      · simp [okD]
    · split
      · simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests]
        split <;> simp_all [okD]
      · simp [okD]
    · exact hbase
  have hrec : okD (BeamcProofs.SsaSym.Ext.recipe f ins args)
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins) := by
    unfold BeamcProofs.SsaSym.Ext.recipe
    split
    all_goals first
      | exact hext
      | (simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests]
         repeat (first | exact trivial | exact List.mem_singleton_self _ | exact fun _ hd => hd | split)
         all_goals simp_all [okD])
  exact hsound _ _ h hsup hrec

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
    cases hk : s3.kind <;> simp [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, hk] at hsup ⊢
  rcases hr.2 with hbad | hR
  · exact absurd hbad hnk
  · intro p hp
    have hmem : (p.1, p.2.val) ∈ (BeamcProofs.SsaSym.Ext.absInstrSym s3).defs := by
      simp only [BeamcProofs.SsaSym.Ext.absInstrSym, List.mem_map]
      exact ⟨p, hp, rfl⟩
    exact recipeDefs_in_instrDests hR hnk (p.1, p.2.val) hmem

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

/-- `Binds` preserves `env[w]` and `readable[w]` for every `w` not in `vs`. -/
theorem binds_keeps_outside {ps ps' : certcheck_mach.path_check.P}
    {vs : List BeamcCore.Opt.ssa.ValId} {rs : List Std.U32}
    (h : BeamcProofs.SsaSym.Ext.Binds ps ps' vs rs) :
    ∀ w : Nat, (∀ d ∈ vs, d.val ≠ w) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[w]? = (BeamcProofs.SsaSym.Ext.envOf ps)[w]? ∧
      ps'.readable.val[w]? = ps.readable.val[w]? := by
  have hfold : ∀ (l : List (BeamcCore.Opt.ssa.ValId × Std.U32)) (e : List Nat) (w : Nat),
      (∀ p ∈ l, p.1.val ≠ w) →
      (l.foldl (fun acc p => acc.set p.1.val p.2.val) e)[w]? = e[w]? := by
    intro l
    induction l with
    | nil => intro e w _; rfl
    | cons hd tl ih =>
      intro e w hw
      simp only [List.foldl_cons]
      rw [ih _ w (fun p hp => hw p (List.mem_cons_of_mem hd hp))]
      exact List.getElem?_set_ne (hw hd (List.mem_cons_self ..))
  intro w hw
  refine ⟨?_, by rw [h.2]⟩
  rw [h.1]
  exact hfold (vs.zip rs) (BeamcProofs.SsaSym.Ext.envOf ps) w fun p hp =>
    hw p.1 (List.of_mem_zip hp).1

/-- `prim_bo_row_loop` preserves `env[w]` and `readable[w]` for every `w` not in `defs`. -/
theorem prim_bo_row_loop_keeps_outside
    {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)} {res : Slice Std.U32}
    {p0 p1 : certcheck_mach.path_check.P} {d0 : Std.Usize}
    (h : certcheck_mach.path_check.prim_bo_row_loop p0 defs res d0 = ok p1) :
    ∀ w : Nat, (∀ q ∈ defs.val, q.1.val ≠ w) →
      (BeamcProofs.SsaSym.Ext.envOf p1)[w]? = (BeamcProofs.SsaSym.Ext.envOf p0)[w]? ∧
      p1.readable.val[w]? = p0.readable.val[w]? := by
  unfold certcheck_mach.path_check.prim_bo_row_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : certcheck_mach.path_check.P × Std.Usize => ∀ w : Nat, (∀ q ∈ defs.val, q.1.val ≠ w) →
      (BeamcProofs.SsaSym.Ext.envOf x.1)[w]? = (BeamcProofs.SsaSym.Ext.envOf p0)[w]? ∧
      x.1.readable.val[w]? = p0.readable.val[w]?)
    (fun y : certcheck_mach.path_check.P => ∀ w : Nat, (∀ q ∈ defs.val, q.1.val ≠ w) →
      (BeamcProofs.SsaSym.Ext.envOf y)[w]? = (BeamcProofs.SsaSym.Ext.envOf p0)[w]? ∧
      y.readable.val[w]? = p0.readable.val[w]?)
    ?_ ?_ (p0, d0) p1 (fun _ _ => ⟨rfl, rfl⟩) h
  · rintro ⟨p, d⟩ ⟨p', d'⟩ inv step
    unfold certcheck_mach.path_check.prim_bo_row_loop.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      peel_bind step as i1 with hi1
      peel_bind step as i2 with hi2
      peel_bind step as ⟨vi, ci⟩ with hvi
      peel_bind step as i3 with hi3
      peel_bind step as ⟨_, back⟩ with hm
      obtain ⟨-, hback⟩ := BeamcProofs.CertCheck.SubstMemo.vec_index_mut_ok hm
      have heq := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨hdlt, hdeq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
      have hi3v : i3.val = vi.val := by
        have := Result.ok_injective hi3; subst this; exact BeamcProofs.Ssa.cast_usize vi
      intro w hw
      have hne : i3.val ≠ w := by
        rw [hi3v]
        exact hw (vi, ci) (hdeq ▸ List.getElem_mem hdlt)
      obtain ⟨he0, hr0⟩ := inv w hw
      refine ⟨?_, hr0⟩
      simp only [BeamcProofs.SsaSym.Ext.envOf, hback i2, List.map_set, List.getElem?_set_ne hne]
      exact he0
    · nomatch Result.ok_injective step
  · rintro ⟨p, d⟩ y inv step
    unfold certcheck_mach.path_check.prim_bo_row_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as i1
      peel_bind step as i2
      peel_bind step as ⟨vi, ci⟩
      peel_bind step as i3
      peel_bind step as ⟨_, back⟩
      nomatch Result.ok_injective step
    · have hy := ControlFlow.done.inj (Result.ok_injective step)
      subst hy; exact inv

/-- `prim_bo_row` with `RowOut.Next` preserves `env[w]` and `readable[w]` outside `defs`. -/
theorem prim_bo_row_next_keeps_outside {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)} {res : Slice Std.U32}
    {handler : Std.U32} {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler false work =
      ok (.Next, ar', ps', w')) :
    ∀ w : Nat, (∀ q ∈ defs.val, q.1.val ≠ w) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[w]? = (BeamcProofs.SsaSym.Ext.envOf ps)[w]? ∧
      ps'.readable.val[w]? = ps.readable.val[w]? := by
  unfold certcheck_mach.path_check.prim_bo_row at h
  peel_bind h as i2 with hi2
  split at h
  · nomatch Result.ok_injective h
  · peel_bind h as ⟨zero, ar1⟩ with h0
    peel_bind h as i3 with h3
    peel_bind h as i4 with h4
    peel_bind h as ⟨raised, ar2⟩ with hr
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · nomatch Result.ok_injective h
    · peel_bind h as ⟨o, ps1⟩ with hnd
      obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      cases o with
      | none => nomatch Result.ok_injective h
      | some d =>
        peel_bind h as b with hb
        split at h
        · peel_bind h as ⟨j, ar3, w1⟩ with hj
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · nomatch Result.ok_injective h
          · split at h
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              peel_bind h as ps2 with hloop
              have heq := Result.ok_injective h
              obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj heq
              intro w hw
              simpa [BeamcProofs.SsaSym.Ext.envOf] using prim_bo_row_loop_keeps_outside hloop w hw
            · nomatch Result.ok_injective h
        · nomatch Result.ok_injective h

/-- A `RowOut.Next` row of `src_row` (with `takes = false`) preserves `env[w]` and `readable[w]`
for every `w` not in `CoreToFullSsa.instrDests ins`. -/
theorem src_row_next_keeps_outside {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (hov' : ar'.overflow = false)
    (hbound : (BeamcProofs.SsaSym.Ext.absArena ar').length < BeamcProofs.SsaSym.NONE) :
    ∃ blk ins, f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      ∀ v : Nat, (∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins, d.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
        ps'.readable.val[v]? = ps.readable.val[v]? := by
  by_cases hnp : ps'.next_pair = ps.next_pair
  · obtain ⟨blk, ins, uses, args, ar1, hb, hi, -, -, -, -, -, s3, ar2, hsym, hov2, htail⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_next h hnp
    refine ⟨blk, ins, hb, hi, fun v hv => ?_⟩
    have hsup : s3.kind ≠ .Unsupported := by
      intro hk
      rcases htail with ⟨hns, -⟩ | ⟨hkind, -⟩ | ⟨hkind, -⟩
      · simp [hk] at hns
      · simp [hk] at hkind
      · simp [hk] at hkind
    have hlen2 : (BeamcProofs.SsaSym.Ext.absArena ar2).length < BeamcProofs.SsaSym.NONE := by
      rcases htail with ⟨-, har, -⟩ | ⟨-, har, -⟩ | ⟨-, _, _, _, _, _, _, hj, -⟩
      · subst har; exact hbound
      · subst har; exact hbound
      · have hg := BeamcProofs.RouteB.Checker.SrcFrame.gt_just _ hj
        exact Nat.lt_of_le_of_lt (hg.2 hov' hbound).length_le hbound
    have hdefs : ∀ p ∈ s3.defs.val, p.1.val ≠ v := fun p hp => by
      obtain ⟨d, hd, hdv⟩ := instr_sym_defs_in_instr_defs hsym hov2 hlen2 hsup p hp
      rw [← hdv]; exact hv d hd
    exact tailNext_keeps_outside htail v hdefs
  · obtain ⟨blk, ins, uses, args, ar1, hb, hi, -, -, -, -, -, s3, ar2, hsym, hov2, hbar⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier h hnp
    refine ⟨blk, ins, hb, hi, fun v hv => ?_⟩
    have hsup : s3.kind ≠ .Unsupported := by
      rcases hbar with ⟨hk, -⟩ | ⟨hk, -⟩ <;> rcases hk with hk | hk <;> simp [hk]
    rcases hbar with ⟨-, key, ps1, ar3, r, w1, ps2, ar4, -, hpb, hov3, -, hexc, hbb⟩ |
      ⟨-, key, ps1, ar3, r, w1, handler, -, hpb, hov3, -, -, hbo⟩
    · have g := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hexc.choose_spec.2)
      have hlen2 : (BeamcProofs.SsaSym.Ext.absArena ar2).length < BeamcProofs.SsaSym.NONE := by
        have hov4 : ar4.overflow = false := by rw [← hbb.arena]; exact hov'
        have hb4 : (BeamcProofs.SsaSym.Ext.absArena ar4).length < BeamcProofs.SsaSym.NONE := by
          rw [← hbb.arena]; exact hbound
        exact Nat.lt_of_le_of_lt (g.2 hov4 hb4).length_le hb4
      have hdefs : ∀ p ∈ s3.defs.val, p.1.val ≠ v := fun p hp => by
        obtain ⟨d, hd, hdv⟩ := instr_sym_defs_in_instr_defs hsym hov2 hlen2 hsup p hp
        rw [← hdv]; exact hv d hd
      obtain ⟨-, -, -, henv1, hread1, -⟩ := pair_barrier_shape hpb
      obtain ⟨⟨n, hps2⟩, -⟩ := hexc.shape hov3
      obtain ⟨he2, hr2⟩ := binds_keeps_outside hbb.binds v fun d hd => by
        simp only [List.mem_map] at hd; obtain ⟨p, hp, rfl⟩ := hd; exact hdefs p hp
      exact ⟨by rw [he2, hps2]; simpa [BeamcProofs.SsaSym.Ext.envOf] using congrArg (·[v]?) henv1,
             by rw [hr2, hps2]; simpa using congrArg (fun a => a.val[v]?) hread1⟩
    · have g := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_bo_row _ hbo)
      have hlen2 : (BeamcProofs.SsaSym.Ext.absArena ar2).length < BeamcProofs.SsaSym.NONE :=
        Nat.lt_of_le_of_lt (g.2 hov' hbound).length_le hbound
      have hdefs : ∀ p ∈ s3.defs.val, p.1.val ≠ v := fun p hp => by
        obtain ⟨d, hd, hdv⟩ := instr_sym_defs_in_instr_defs hsym hov2 hlen2 hsup p hp
        rw [← hdv]; exact hv d hd
      obtain ⟨-, -, -, henv1, hread1, -⟩ := pair_barrier_shape hpb
      obtain ⟨he2, hr2⟩ := prim_bo_row_next_keeps_outside hbo v fun q hq =>
        hdefs q (by simpa [BeamcProofs.Ssa.deref_val] using hq)
      exact ⟨by rw [he2, henv1], by rw [hr2, hread1]⟩

/-- `join_cond_loop1` preserves `readable` everywhere and `env[v]` for every `v` not in `saved`. -/
theorem join_cond_loop1_keeps_outside {saved : alloc.vec.Vec (Std.Usize × Std.U32)}
    {psL psJ : certcheck_mach.path_check.P} {j : Std.Usize}
    (h : certcheck_mach.path_check.join_cond_loop1 psL saved j = ok psJ) :
    psJ.readable = psL.readable ∧
      ∀ v : Nat, (∀ x ∈ saved.val, x.1.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf psJ)[v]? = (BeamcProofs.SsaSym.Ext.envOf psL)[v]? := by
  unfold certcheck_mach.path_check.join_cond_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_mach.path_check.P × Std.Usize) =>
      st.1.readable = psL.readable ∧
      ∀ v : Nat, (∀ x ∈ saved.val, x.1.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf st.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf psL)[v]?)
    (fun r : certcheck_mach.path_check.P =>
      r.readable = psL.readable ∧
      ∀ v : Nat, (∀ x ∈ saved.val, x.1.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf r)[v]? = (BeamcProofs.SsaSym.Ext.envOf psL)[v]?)
    ?_ ?_ (psL, j) psJ ⟨rfl, fun _ _ => rfl⟩ h
  · rintro ⟨p, j1⟩ x' ⟨hrd, henv⟩ step
    unfold certcheck_mach.path_check.join_cond_loop1.body at step
    dsimp only at step
    split at step
    · peel_bind step as ⟨u, z⟩ with hu
      peel_bind step as ⟨z1, back⟩ with hm
      peel_bind step as j2 with hj2
      have st := ControlFlow.cont.inj (Result.ok_injective step)
      subst st
      obtain ⟨ltu, eu⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hu
      have es := BeamcProofs.SsaSym.Ext.env_set_none hm
      refine ⟨hrd, fun v hv => ?_⟩
      simp only [es]
      have hne : u.val ≠ v := by
        have hx : (saved.val[j1.val]'ltu) ∈ saved.val := List.getElem_mem ltu
        have h1 := hv _ hx
        rw [← eu] at h1; exact h1
      rw [List.getElem?_set_ne hne]
      exact henv v hv
    · nomatch Result.ok_injective step
  · rintro ⟨p, j1⟩ r inv step
    unfold certcheck_mach.path_check.join_cond_loop1.body at step
    dsimp only at step
    split at step
    · peel_bind step as ⟨u, z⟩
      peel_bind step as ⟨z1, back⟩
      peel_bind step as j2
      nomatch Result.ok_injective step
    · have st := ControlFlow.done.inj (Result.ok_injective step)
      subst st; exact inv

/-- `join_cond_loop0` only modifies `env`/`readable` at values defined by `sb.instrs`, and every
entry pushed into `saved` is defined by some instruction in `sb.instrs`. -/
theorem join_cond_loop0_keeps_outside {f : BeamcCore.Opt.ssa.SsaFunction} {t : Std.Usize}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hsb : f.blocks.val[t.val]? = some sb)
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps1 : certcheck_mach.path_check.P}
    {saved : alloc.vec.Vec (Std.Usize × Std.U32)}
    (h : certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types ps t (alloc.vec.Vec.new (Std.Usize × Std.U32))
      true 0#usize = ok (ar1, ps1, saved, true))
    (hov1 : ar1.overflow = false)
    (hbound : (BeamcProofs.SsaSym.Ext.absArena ar1).length < BeamcProofs.SsaSym.NONE) :
    (∀ x ∈ saved.val, ∃ si ∈ sb.instrs.val,
        ∃ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val = x.1.val) ∧
    (∀ v : Nat, (∀ si ∈ sb.instrs.val,
        ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
      (BeamcProofs.SsaSym.Ext.envOf ps1)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
      ps1.readable.val[v]? = ps.readable.val[v]?) := by
  let body := fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
      alloc.vec.Vec (Std.Usize × Std.U32) × Bool × Std.Usize) =>
    certcheck_mach.path_check.join_cond_loop0.body f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types t x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  have hok_back : ∀ {s s' : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
      alloc.vec.Vec (Std.Usize × Std.U32) × Bool × Std.Usize},
      Relation.ReflTransGen (ContStep body) s s' → s'.2.2.2.1 = true → s.2.2.2.1 = true := by
    intro s s' ch
    induction ch with
    | refl => exact id
    | @tail x y _ hs ih =>
      intro hy
      rcases BeamcProofs.SsaSym.Ext.join_loop0_body hs with ⟨_, _, _, _, _, hx', hokx, -⟩ | ⟨hx', -⟩
      · simp only [ControlFlow.cont.injEq] at hx'
        exact ih hokx
      · nomatch hx'
  have hlen_chain : ∀ {s s' : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
      alloc.vec.Vec (Std.Usize × Std.U32) × Bool × Std.Usize},
      Relation.ReflTransGen (ContStep body) s s' →
      s'.1.overflow = false →
      (BeamcProofs.SsaSym.Ext.absArena s'.1).length < BeamcProofs.SsaSym.NONE →
      (BeamcProofs.SsaSym.Ext.absArena s.1).length < BeamcProofs.SsaSym.NONE := by
    intro s s' ch
    induction ch with
    | refl => intro _ hb; exact hb
    | @tail x y _ hs ih =>
      intro hov hb
      rcases BeamcProofs.SsaSym.Ext.join_loop0_body hs with ⟨a2, p2, sv2, ok2, k2, hx', -, -, _, si, _, _, hj⟩ | ⟨hx', -⟩
      · simp only [ControlFlow.cont.injEq] at hx'
        have ha2 : y.1 = a2 := congrArg (·.1) hx'
        subst ha2
        have hg := BeamcProofs.RouteB.Checker.SrcFrame.gt_join_row _ hj
        have hlt : (BeamcProofs.SsaSym.Ext.absArena x.1).length < BeamcProofs.SsaSym.NONE :=
          Nat.lt_of_le_of_lt (hg.2 hov hb).length_le hb
        have hovx : x.1.overflow = false := by
          by_contra hc; simp only [Bool.not_eq_false] at hc; rw [hg.1 hc] at hov; cases hov
        exact ih hovx hlt
      · nomatch hx'
  unfold certcheck_mach.path_check.join_cond_loop0 at h
  obtain ⟨xn, ch, last⟩ := loop_trace body _ _ h
  have hdone : xn.1 = ar1 ∧ xn.2.1 = ps1 ∧ xn.2.2.1 = saved ∧ xn.2.2.2.1 = true := by
    rcases BeamcProofs.SsaSym.Ext.join_loop0_body last with ⟨_, _, _, _, _, hx', -⟩ | ⟨hx', -⟩
    · nomatch hx'
    · simp only [ControlFlow.done.injEq, Prod.mk.injEq] at hx'
      exact ⟨hx'.1.symm, hx'.2.1.symm, hx'.2.2.1.symm, hx'.2.2.2.symm⟩
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hdone
  have hovn : xn.1.overflow = false := by rw [hx1]; exact hov1
  have hbn : (BeamcProofs.SsaSym.Ext.absArena xn.1).length < BeamcProofs.SsaSym.NONE := by
    rw [hx1]; exact hbound
  have hgo : ∀ {s : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
      alloc.vec.Vec (Std.Usize × Std.U32) × Bool × Std.Usize},
      Relation.ReflTransGen (ContStep body) s xn →
      ((∀ q ∈ s.2.2.1.val, ∃ si ∈ sb.instrs.val,
        ∃ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val = q.1.val) ∧
      (∀ v : Nat, (∀ si ∈ sb.instrs.val,
          ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf s.2.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
        s.2.1.readable.val[v]? = ps.readable.val[v]?)) →
      (∀ q ∈ xn.2.2.1.val, ∃ si ∈ sb.instrs.val,
        ∃ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val = q.1.val) ∧
      (∀ v : Nat, (∀ si ∈ sb.instrs.val,
          ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf xn.2.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
        xn.2.1.readable.val[v]? = ps.readable.val[v]?) := by
    intro s c
    refine Relation.ReflTransGen.head_induction_on c id ?_
    intro x y hstep rest ih ⟨hsaved, hkeep⟩
    rcases BeamcProofs.SsaSym.Ext.join_loop0_body hstep with
      ⟨a2, p2, sv2, ok2, k2, hx', -, -, sb', si, hsb', hsi, hj⟩ | ⟨hx', -⟩
    · simp only [ControlFlow.cont.injEq] at hx'
      have hy_eq : y = (a2, p2, sv2, ok2, k2) := hx'
      subst hy_eq
      have hok2 : ok2 = true := hok_back rest hx4
      subst hok2
      have hlen2 : (BeamcProofs.SsaSym.Ext.absArena a2).length < BeamcProofs.SsaSym.NONE :=
        hlen_chain rest hovn hbn
      have hsbeq : sb' = sb := by rw [hsb] at hsb'; exact Option.some.inj hsb'.symm
      subst sb'
      have hsi_mem : si ∈ sb.instrs.val := List.mem_of_getElem? hsi
      obtain ⟨_, _, a1, s3, -, -, -, -, hsym, hov2, hk⟩ := BeamcProofs.SsaSym.Ext.join_row_true hj
      refine ih ⟨fun q hq => ?_, fun v hv => ?_⟩
      · rcases hk with ⟨-, rfl, rfl⟩ | ⟨hk_p, vi, i1, hdefs, -, -, -, -, -, -, -, u, old, hu, hsv⟩
        · exact hsaved q hq
        · rw [hsv, List.mem_append] at hq
          rcases hq with hq | hq
          · exact hsaved q hq
          · simp only [List.mem_singleton] at hq; subst hq
            have hsup : s3.kind ≠ .Unsupported := by rw [hk_p]; simp
            obtain ⟨d, hd, hdv⟩ := instr_sym_defs_in_instr_defs hsym hov2 hlen2 hsup (vi, i1) (by rw [hdefs]; simp)
            exact ⟨si, hsi_mem, d, hd, by rw [hdv, hu]⟩
      · rcases hk with ⟨-, rfl, -⟩ | ⟨hk_p, vi, i1, hdefs, -, henv, -, -, -, hread, -⟩
        · exact hkeep v hv
        · have hsup : s3.kind ≠ .Unsupported := by rw [hk_p]; simp
          obtain ⟨d, hd, hdv⟩ := instr_sym_defs_in_instr_defs hsym hov2 hlen2 hsup (vi, i1) (by rw [hdefs]; simp)
          have hne : vi.val ≠ v := by rw [← hdv]; exact hv si hsi_mem d hd
          obtain ⟨he0, hr0⟩ := hkeep v hv
          exact ⟨by rw [henv, List.getElem?_set_ne hne, he0], by rw [hread, List.getElem?_set_ne hne, hr0]⟩
    · nomatch hx'
  have res := hgo ch ⟨by simp [alloc.vec.Vec.new], fun _ _ => ⟨rfl, rfl⟩⟩
  rwa [hx2, hx3] at res

/-- `switch_is_tuple` preserves `env` and `readable`. -/
private theorem switch_is_tuple_env_readable {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {ta : Bool} {t0 : Std.U8} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple ar ps px ta v w = ok (t0, ar', ps', w')) :
    ps'.env = ps.env ∧ ps'.readable = ps.readable := by
  unfold certcheck_mach.path_check.switch_is_tuple at h
  cases ta
  · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl h)
    simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl⟩
  replace h := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl h
  peel_bind h as i
  peel_bind h as ⟨cond, ar1⟩
  peel_bind h as ⟨o, ps1⟩ with hnd
  obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  cases o with
  | none =>
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl⟩
  | some d =>
    peel_bind h as ⟨jj, ar2, w1⟩
    cases jj
    · peel_bind h as ⟨jj1, ar3, w2⟩
      cases jj1
      · have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl⟩
      · peel_bind h as dv
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl⟩
    · peel_bind h as dv
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl⟩

/-- `src_switch` returning `Edge` preserves `env` and `readable`. -/
private theorem src_switch_env_readable {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {val : BeamcCore.Opt.ssa.ValId}
    {kind : BeamcCore.Opt.ssa.SwitchKind} {cs : Slice BeamcCore.Opt.ssa.SwitchCase}
    {dflt : BeamcCore.Opt.ssa.BlockId} {dargs : Slice BeamcCore.Opt.ssa.ValId}
    {arm : Std.U32} {w w' : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_switch ar f px ps val kind cs dflt dargs arm w =
      ok (.Edge t a, ar', ps', w')) :
    ps'.env = ps.env ∧ ps'.readable = ps.readable := by
  have bad : ∀ {c : Std.U8} {a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {p1 : certcheck_mach.path_check.P}
      {d1 : Std.U64}, ok (certcheck_mach.path_check.SrcOut.Bad c, a1, p1, d1) ≠
      ok (certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w') := fun e => by
    have e' := Result.ok_injective e; simp at e'
  unfold certcheck_mach.path_check.src_switch at h
  peel_bind h as ta
  peel_bind h as vi0
  by_cases cv : vi0 >= alloc.vec.Vec.len f.val_types
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t cv h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteP_f cv h
  peel_bind h as vt0
  peel_bind h as b10
  cases hb10 : b10
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb10 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb10 h
  peel_bind h as i
  by_cases c2 : i > Slice.len cs
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t c2 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteP_f c2 h
  peel_bind h as ⟨v, ar1⟩
  cases c3 : ar1.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c3 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c3 h
  by_cases c4 : v = BeamcCore.CertCheck.ssa_sym.sym.NONE
  · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t c4 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteP_f c4 h
  peel_bind h as ⟨t0, art, pst, wt⟩ with ht
  cases c4b : art.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c4b h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c4b h
  by_cases ct2 : t0 = 2#u8
  · replace h := BeamcProofs.SsaSym.Ext.iteP_t ct2 h
    by_cases cne : (i != cs.len) = true
    · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t cne h) bad
    replace h := BeamcProofs.SsaSym.Ext.iteP_f cne h
    peel_bind h as ⟨ea, ar3⟩
    cases c7 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c7 h) bad
    replace h := BeamcProofs.SsaSym.Ext.iteB_f c7 h
    peel_bind h as b3
    cases c8 : b3
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c8 h) bad
    replace h := BeamcProofs.SsaSym.Ext.iteB_f c8 h
    have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
    exact switch_is_tuple_env_readable ht
  replace h := BeamcProofs.SsaSym.Ext.iteP_f ct2 h
  peel_bind h as last
  peel_bind h as ⟨v1, v2, i3, b1, ps1, w1, ok1⟩ with hlp
  cases c5 : b1
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c5 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c5 h
  cases c6 : ok1
  · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f c6 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_t c6 h
  peel_bind h as ⟨tb, targs⟩
  peel_bind h as ⟨ea, ar2⟩
  cases c7 : ar2.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c7 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c7 h
  peel_bind h as b3
  cases c8 : b3
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t c8 h) bad
  replace h := BeamcProofs.SsaSym.Ext.iteB_f c8 h
  have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]
  unfold certcheck_mach.path_check.src_switch_loop at hlp
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
      certcheck_mach.path_check.P × Std.U64 × Bool × Std.Usize) =>
        st.2.2.2.2.1.env = ps.env ∧ st.2.2.2.2.1.readable = ps.readable)
    (fun (r : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
      certcheck_mach.path_check.P × Std.U64 × Bool) =>
        r.2.2.2.2.1.env = ps.env ∧ r.2.2.2.2.1.readable = ps.readable)
    ?_ ?_ _ _ (switch_is_tuple_env_readable ht) hlp
  · rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1⟩ x' I1 step
    dsimp only at step
    unfold certcheck_mach.path_check.src_switch_loop.body at step
    cases k1
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl step); simp at e
    replace step := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl step
    by_cases hlt : j1 < last
    swap
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_f hlt step); simp at e
    replace step := BeamcProofs.SsaSym.Ext.iteP_t hlt step
    peel_bind step as sc
    peel_bind step as ⟨cd, a2⟩
    peel_bind step as ⟨a3, p3, w3, o3⟩ with hmid
    peel_bind step as o4
    peel_bind step as j2
    cases ControlFlow.cont.inj (Result.ok_injective step)
    show p3.env = ps.env ∧ p3.readable = ps.readable
    by_cases hcn : cd = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_t hcn hmid)
      simp only [Prod.mk.injEq] at e; rw [← e.2.1]; exact I1
    replace hmid := BeamcProofs.SsaSym.Ext.iteP_f hcn hmid
    peel_bind hmid as ⟨od, p2⟩ with hnd
    obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    cases od with
    | none =>
      have e := Result.ok_injective hmid; simp only [Prod.mk.injEq] at e; rw [← e.2.1]; exact I1
    | some d =>
      obtain ⟨⟨jj, a4, w4⟩, -, hmid⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmid
      obtain ⟨⟨p4, b4⟩, hp4, hmid⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hmid
      have e := Result.ok_injective hmid
      simp only [Prod.mk.injEq] at e; rw [← e.2.1]
      cases jj
      · have e4 := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl hp4)
        rw [← (Prod.mk.inj e4).1]; exact I1
      · replace hp4 := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl hp4
        obtain ⟨dv, -, hp4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp4
        have e4 := Result.ok_injective hp4
        rw [← (Prod.mk.inj e4).1]; exact I1
  · rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1⟩ r I1 step
    dsimp only at step
    unfold certcheck_mach.path_check.src_switch_loop.body at step
    cases k1
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl step); simp at e
      cases e; exact I1
    replace step := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl step
    by_cases hlt : j1 < last
    · replace step := BeamcProofs.SsaSym.Ext.iteP_t hlt step
      peel_bind step as sc
      peel_bind step as ⟨cd, a2⟩
      peel_bind step as ⟨a3, p3, w3, o3⟩
      peel_bind step as o4
      peel_bind step as j2
      nomatch Result.ok_injective step
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_f hlt step)
      simp only [ControlFlow.done.injEq] at e; rw [← e]; exact I1

/-- A `src_term` edge preserves `env[v]` and `readable[v]` for every `v` not defined in the
block's `Branch.then_bb` instructions. -/
theorem src_term_edge_keeps_outside {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b : Std.Usize} {arm : Std.U32} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[b.val]? = some blk)
    (h : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (.Edge t a, ar', ps', w'))
    (hov' : ar'.overflow = false)
    (hbound : (BeamcProofs.SsaSym.Ext.absArena ar').length < BeamcProofs.SsaSym.NONE) :
    ∀ v : Nat,
      (∀ cond then_bb then_args else_bb else_args sb,
        blk.term = .Branch cond then_bb then_args else_bb else_args →
        f.blocks.val[then_bb.val]? = some sb →
        ∀ si ∈ sb.instrs.val,
          ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
      ps'.readable.val[v]? = ps.readable.val[v]? := by
  intro v hv
  obtain ⟨-, hshape⟩ := BeamcProofs.SsaSym.Ext.src_term_edge h hb
  rcases hshape with hj | ⟨val, kind, cases, dflt, dargs, htm⟩ | ⟨args, htm⟩
  · obtain ⟨uses, ops, ar1, cond, edges, -, -, -, -, hts, _, -, -, -, hcase⟩ :=
      BeamcProofs.SsaSym.Ext.src_term_goto h hb hj
    rcases hcase with ⟨-, -, rfl, -⟩ | ⟨-, -, d, ps1, hnd, -, -, _, -, rfl⟩ |
      ⟨-, -, d, ps1, ar2, w1, hnd, -, -, hbj, -⟩
    · exact ⟨rfl, rfl⟩
    · obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      exact ⟨rfl, rfl⟩
    · obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      obtain ⟨harm1, c2, arJ, hjc, hc2, hjust⟩ := BeamcProofs.SsaSym.Ext.branch_join_step_join hbj
      obtain ⟨t0, e0, e1, sb, arL, psL, saved, uses', ops', ts, he0, he1, ht0, -, -, hsb, -, -, hl0, hovL, -, hsy, hovJ, -, -, -, hl1⟩ :=
        BeamcProofs.SsaSym.Ext.join_cond_T hjc hc2
      have hno : ∀ si ∈ sb.instrs.val,
          ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v := by
        have hte := BeamcProofs.SsaSym.Ext.term_sym_eq hts
        rcases hj with ⟨d0, a0, htm⟩ | ⟨c0, t1, a1, t2, a2, htm⟩
        · exfalso
          rw [htm] at hte
          simp [BeamcProofs.SsaSym.Ext.absTermSym, BeamcProofs.SsaSym.termSym] at hte
          obtain ⟨b0, hb0, -⟩ := hte.2
          have hlen : edges.val.length = 1 := by simpa using congrArg List.length hb0
          have hlt1 := (List.getElem?_eq_some_iff.mp he1).1
          simp only [BeamcProofs.Ssa.deref_val] at hlt1
          omega
        · rw [htm] at hte
          have he0_eq : e0.1.val = t1.val := by
            have he0' : edges.val[0]? = some e0 := by simpa [BeamcProofs.Ssa.deref_val] using he0
            simp only [BeamcProofs.SsaSym.Ext.absTermSym, BeamcProofs.SsaSym.termSym,
              BeamcProofs.SsaSym.TermSym.goto.injEq] at hte
            have hlist := congrArg (·[0]?) hte.2
            simp only [List.getElem?_map, he0', Option.map_some, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hlist
            exact congrArg (·.val) hlist.1
          have hsb' : f.blocks.val[t1.val]? = some sb := by rwa [← he0_eq, ← ht0]
          exact hv c0 t1 a1 t2 a2 sb htm hsb'
      have hovJ' : arJ.overflow = false := hovJ
      have hboundJ : (BeamcProofs.SsaSym.Ext.absArena arJ).length < BeamcProofs.SsaSym.NONE := by
        have hg := BeamcProofs.RouteB.Checker.SrcFrame.gt_just _ hjust
        exact Nat.lt_of_le_of_lt (hg.2 hov' hbound).length_le hbound
      have hboundL : (BeamcProofs.SsaSym.Ext.absArena arL).length < BeamcProofs.SsaSym.NONE := by
        have hg := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
        exact Nat.lt_of_le_of_lt (hg.2 hovJ' hboundJ).length_le hboundJ
      obtain ⟨hsaved, hkeep0⟩ := join_cond_loop0_keeps_outside hsb hl0 hovL hboundL
      obtain ⟨hread1, henv1⟩ := join_cond_loop1_keeps_outside hl1
      have hnot_saved : ∀ x ∈ saved.val, x.1.val ≠ v := fun x hx => by
        obtain ⟨si, hsi, d, hd, hdv⟩ := hsaved x hx
        rw [← hdv]; exact hno si hsi d hd
      obtain ⟨he0', hr0'⟩ := hkeep0 v hno
      exact ⟨by simpa [BeamcProofs.SsaSym.Ext.envOf] using (henv1 v hnot_saved).trans he0',
             by rw [hread1]; simpa using hr0'⟩
  · unfold certcheck_mach.path_check.src_term at h
    peel_bind h as sb with hsb
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have eb : f.blocks.val[b.val]'lt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    peel_bind h as uses
    peel_bind h as ⟨ops, ar1⟩
    cases hov1 : ar1.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov1 h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov1 h
    peel_bind h as b1
    cases hb1 : b1
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb1 h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    rw [eb, htm] at h
    obtain ⟨henv, hread⟩ := src_switch_env_readable h
    exact ⟨by simp [BeamcProofs.SsaSym.Ext.envOf, henv], by simp [hread]⟩
  · unfold certcheck_mach.path_check.src_term at h
    peel_bind h as sb with hsb
    obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have eb : f.blocks.val[b.val]'lt = blk :=
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hb)
    peel_bind h as uses
    peel_bind h as ⟨ops, ar1⟩
    cases hov1 : ar1.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov1 h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov1 h
    peel_bind h as b1
    cases hb1 : b1
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb1 h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1 h
    rw [eb, htm] at h
    peel_bind h as ts0 with hts
    have heq := BeamcProofs.SsaSym.Ext.term_sym_eq hts
    cases ts0 <;> simp [BeamcProofs.SsaSym.Ext.absTermSym, BeamcProofs.SsaSym.termSym] at heq
    cases ha : (arm != 0#u32)
    · replace h := BeamcProofs.SsaSym.Ext.iteB_f ha h
      peel_bind h as so
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl⟩
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_t ha h); simp at e

/-- A chain of `blkBody` steps ending with `left = none` preserves `env[v]` and `readable[v]`
for every `v` not defined by any instruction in `sb.instrs`. -/
theorem blkChain_keeps_outside {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hsb : f.blocks.val[b.val]? = some sb)
    {s s' : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s s')
    (hl : s'.2.2.2.2 = none)
    (hov' : s'.1.overflow = false)
    (hbound : (BeamcProofs.SsaSym.Ext.absArena s'.1).length < BeamcProofs.SsaSym.NONE) :
    ∀ v : Nat,
      (∀ si ∈ sb.instrs.val,
        ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
      (BeamcProofs.SsaSym.Ext.envOf s'.2.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf s.2.1)[v]? ∧
      s'.2.1.readable.val[v]? = s.2.1.readable.val[v]? := by
  have hstep_b : ∀ {x y : BState},
      ContStep (blkBody f px b fr n) x y →
      y.1.overflow = false →
      (BeamcProofs.SsaSym.Ext.absArena y.1).length < BeamcProofs.SsaSym.NONE →
      x.1.overflow = false ∧
      (BeamcProofs.SsaSym.Ext.absArena x.1).length < BeamcProofs.SsaSym.NONE := by
    intro x y hs hyov hyb
    obtain ⟨ar, ps, w, k, left⟩ := x
    obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, -, -, -, rfl⟩ := blk_cont hs
    have hg := BeamcProofs.RouteB.Checker.SrcFrame.gt_src_row _ hrow
    have hxov : ar.overflow = false := by
      by_contra hc; simp only [Bool.not_eq_false] at hc; rw [hg.1 hc] at hyov; cases hyov
    exact ⟨hxov, Nat.lt_of_le_of_lt (hg.2 hyov hyb).length_le hyb⟩
  have hchain_b : ∀ {x y : BState},
      Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x y →
      y.1.overflow = false →
      (BeamcProofs.SsaSym.Ext.absArena y.1).length < BeamcProofs.SsaSym.NONE →
      x.1.overflow = false ∧
      (BeamcProofs.SsaSym.Ext.absArena x.1).length < BeamcProofs.SsaSym.NONE := by
    intro x y c
    induction c with
    | refl => exact fun h1 h2 => ⟨h1, h2⟩
    | @tail a b' _ hs ih =>
      intro hbov hbb
      obtain ⟨haov, hab⟩ := hstep_b hs hbov hbb
      exact ih haov hab
  have hgo : ∀ {x : BState},
      Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x s' →
      ∀ v : Nat,
        (∀ si ∈ sb.instrs.val,
          ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf s'.2.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf x.2.1)[v]? ∧
        s'.2.1.readable.val[v]? = x.2.1.readable.val[v]? := by
    intro x c
    refine Relation.ReflTransGen.head_induction_on c (fun _ _ => ⟨rfl, rfl⟩) ?_
    intro a b' hstep rest ih v hv
    obtain ⟨ar, ps, w, k, left⟩ := a
    obtain ⟨-, hleft0, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, hleft, -, -, hb'⟩ :=
      blk_cont hstep
    subst hleft0; subst hb'
    have hl1 : left1 = none := by
      rcases Relation.ReflTransGen.cases_head rest with e | ⟨d, h2, -⟩
      · subst e; exact hl
      · exact (blk_cont h2).2.1
    subst hl1
    have hr : r = .Next := row_left_none hleft
    subst hr
    have htf : takes = false := by
      cases takes
      · rfl
      · exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    subst htf
    obtain ⟨hov1, hb1⟩ := hchain_b rest hov' hbound
    obtain ⟨blk', ins, hb', hi', hkeep⟩ := src_row_next_keeps_outside hrow hov1 hb1
    have hbeq : blk' = sb := by rw [hsb] at hb'; exact Option.some.inj hb'.symm
    subst blk'
    obtain ⟨he1, hr1⟩ := hkeep v (hv ins (List.mem_of_getElem? hi'))
    obtain ⟨he2, hr2⟩ := ih v hv
    exact ⟨by rw [he2]; simpa [BeamcProofs.SsaSym.Ext.envOf] using he1,
           by rw [hr2]; simpa using hr1⟩
  exact hgo ch

/-- A block body whose rows all returned `Next` (`left = none`) and whose terminator returned
`Edge` preserves `env[v]` and `readable[v]` for every `v` not defined by `sb.instrs` or
`sb`'s `Branch.then_bb`. -/
theorem blockBody_edge_keeps_outside {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {bi : Std.Usize} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {b : Std.Usize} {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {fr nfail : Std.U32}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps1 : certcheck_mach.path_check.P}
    {w1 : Std.U64} {k1 : Std.Usize} {ps3 : certcheck_mach.path_check.P} {st3 i2 : Std.U32}
    (hsb : f.blocks.val[b.val]? = some sb)
    (hch : Relation.ReflTransGen (ContStep (blkBody f px b fr (alloc.vec.Vec.len sb.instrs)))
      (ar, ps, w, 0#usize, none) (ar1, ps1, w1, k1, none))
    (hterm : certcheck_mach.path_check.src_term ar1 f px ps1 b i2 w1 =
      ok (.Edge t a, ar', ps3, w'))
    (hps' : ps' = { ps3 with step := st3 })
    (hov' : ar'.overflow = false)
    (hbound : (BeamcProofs.SsaSym.Ext.absArena ar').length < BeamcProofs.SsaSym.NONE) :
    ∀ v : Nat,
      (∀ si ∈ sb.instrs.val,
        ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
      (∀ cond then_bb then_args else_bb else_args tb,
        sb.term = .Branch cond then_bb then_args else_bb else_args →
        f.blocks.val[then_bb.val]? = some tb →
        ∀ si ∈ tb.instrs.val,
          ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
      ps'.readable.val[v]? = ps.readable.val[v]? := by
  intro v hv_ins hv_br
  subst hps'
  have hg := BeamcProofs.RouteB.Checker.SrcFrame.gt_src_term _ hterm
  have hov1 : ar1.overflow = false := by
    by_contra hc; simp only [Bool.not_eq_false] at hc; rw [hg.1 hc] at hov'; cases hov'
  have hbound1 : (BeamcProofs.SsaSym.Ext.absArena ar1).length < BeamcProofs.SsaSym.NONE :=
    Nat.lt_of_le_of_lt (hg.2 hov' hbound).length_le hbound
  obtain ⟨he1, hr1⟩ := blkChain_keeps_outside hsb hch rfl hov1 hbound1 v hv_ins
  obtain ⟨he2, hr2⟩ := src_term_edge_keeps_outside hsb hterm hov' hbound v hv_br
  exact ⟨by simpa [BeamcProofs.SsaSym.Ext.envOf] using he2.trans he1,
         by simpa using hr2.trans hr1⟩

/-- `prim_bo_row` returning `RowOut.Left` preserves `env[v]` and `readable[v]` outside `defs`. -/
private theorem prim_bo_row_left_keeps_outside {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)} {res : Slice Std.U32}
    {handler t : Std.U32} {a : alloc.vec.Vec Std.U32} {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler true work =
      ok (.Left t a, ar', ps', w')) :
    ∀ v : Nat, (∀ q ∈ defs.val, q.1.val ≠ v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
      ps'.readable.val[v]? = ps.readable.val[v]? := by
  intro v hv
  unfold certcheck_mach.path_check.prim_bo_row at h
  peel_bind h as i2
  split at h
  · nomatch Result.ok_injective h
  · peel_bind h as ⟨zero, ar1⟩
    peel_bind h as i3
    peel_bind h as i4
    peel_bind h as ⟨raised, ar2⟩
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · nomatch Result.ok_injective h
    · peel_bind h as ⟨o, ps1⟩ with hnd
      obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      cases o with
      | none => nomatch Result.ok_injective h
      | some d =>
        peel_bind h as b
        split at h
        · peel_bind h as ⟨j, ar3, w1⟩
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · nomatch Result.ok_injective h
          · split at h
            · simp only [↓reduceIte] at h
              peel_bind h as s
              peel_bind h as b1
              split at h
              · peel_bind h as ps2 with hcl
                have e := Result.ok_injective h
                simp only [Prod.mk.injEq] at e
                obtain ⟨-, -, rfl, -⟩ := e
                obtain ⟨he_cl, hr_cl⟩ := clear_defs_keeps_outside hcl v hv
                exact ⟨by simp only [BeamcProofs.SsaSym.Ext.envOf, List.getElem?_map, he_cl],
                       by simpa using hr_cl⟩
              · nomatch Result.ok_injective h
            · nomatch Result.ok_injective h
        · nomatch Result.ok_injective h

/-- `srcTail` returning `RowOut.Left` (with `takes = true`) preserves `env[v]` and `readable[v]`
for every `v` not in `CoreToFullSsa.instrDests ins`. -/
theorem srcTail_taken_keeps_outside {ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : alloc.vec.Vec Std.U32} {w w' : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.srcTail ar1 f px ps ins args true w =
      ok (.Left t a, ar', ps', w'))
    (hov' : ar'.overflow = false)
    (hbound : (BeamcProofs.SsaSym.Ext.absArena ar').length < BeamcProofs.SsaSym.NONE) :
    ∀ v : Nat,
      (∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins, d.val ≠ v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
      ps'.readable.val[v]? = ps.readable.val[v]? := by
  intro v hv
  unfold certcheck_mach.path_check.srcTail at h
  peel_bind h as b2
  cases hb2 : b2
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb2 h) (fun e => by cases Result.ok_injective e)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb2 h
  peel_bind h as ⟨s0, ar2⟩ with hq
  cases hov2 : ar2.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov2 h) (fun e => by cases Result.ok_injective e)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov2 h
  have hbar_out : ∀ {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym},
      s0.kind ≠ .Unsupported →
      s3.defs = s0.defs →
      (do
        let handler ← certcheck_mach.path_check.exit_block s3.exit
        let b3 ← certcheck_mach.path_check.takes_without_edge true handler
        if b3 then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_END, ar2, ps, w)
        else
          let o ← certcheck_mach.path_check.barrier_key ins
          match o with
          | none => ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF, ar2, ps, w)
          | some x =>
            let (paired, ar3, ps1, work1) ← certcheck_mach.path_check.pair_barrier ar2 f px ps x w
            if ar3.overflow then
              ok (certcheck_mach.path_check.RowOut.Bad opt_verify.REJECT_SIZE, ar3, ps1, work1)
            else match paired with
              | none => ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_SYNC, ar3, ps1, work1)
              | some r =>
                let (i, _, _) := x
                let b4 ← certcheck_mach.path_check.is_prim_branch_only i handler
                if b4 then
                  let s4 := alloc.vec.Vec.deref s3.defs
                  let s5 := alloc.vec.Vec.deref r
                  certcheck_mach.path_check.prim_bo_row ar3 ps1 px s4 s5 handler true work1
                else
                  let i1 := alloc.vec.Vec.len s3.defs
                  let i2 := alloc.vec.Vec.len r
                  if i1 != i2 then
                    ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_SYNC, ar3, ps1, work1)
                  else
                    let s4 := alloc.vec.Vec.deref s3.defs
                    let s5 := alloc.vec.Vec.deref r
                    let b5 ← certcheck_mach.path_check.results_named ar3 s4 s5 true
                    if b5 then
                      let s6 := alloc.vec.Vec.deref r
                      let (ex, ar4, ps2, work2) ←
                        certcheck_mach.path_check.exc_decide ar3 ps1 px s6 handler true work1
                      if ex = certcheck_mach.path_check.EXC_RAISED then
                        let s7 := alloc.vec.Vec.deref s3.defs
                        let ps3 ← certcheck_mach.path_check.clear_defs ps2 s7
                        ok (certcheck_mach.path_check.RowOut.Left handler
                          (alloc.vec.Vec.new Std.U32), ar4, ps3, work2)
                      else if ex != opt_verify.VALID then
                        ok (certcheck_mach.path_check.RowOut.Bad ex, ar4, ps2, work2)
                      else
                        let ps3 ← certcheck_mach.path_check.src_row_loop0 ps2 s3.defs r 0#usize
                        ok (certcheck_mach.path_check.RowOut.Next, ar4, ps3, work2)
                    else
                      ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_SYNC, ar3, ps1, work1)) =
      ok (.Left t a, ar', ps', w') →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
      ps'.readable.val[v]? = ps.readable.val[v]? := by
    intro s3 hsup hdefs hdo
    peel_bind hdo as handler with hh
    peel_bind hdo as b3 with hb3
    cases hb3v : b3
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb3v hdo) (fun e => by cases Result.ok_injective e)
    replace hdo := BeamcProofs.SsaSym.Ext.iteB_f hb3v hdo
    peel_bind hdo as o with ho
    rcases o with _ | key
    · nomatch Result.ok_injective hdo
    peel_bind hdo as ⟨paired, ar3, ps1, w1⟩ with hp
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 hdo) (fun e => by cases Result.ok_injective e)
    replace hdo := BeamcProofs.SsaSym.Ext.iteB_f hov3 hdo
    rcases paired with _ | r
    · nomatch Result.ok_injective hdo
    peel_bind hdo as b4 with hb4
    cases hb4v : b4
    case true =>
      replace hdo := BeamcProofs.SsaSym.Ext.iteB_t hb4v hdo
      have g := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hp).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_bo_row _ hdo)
      have hlen2 : (BeamcProofs.SsaSym.Ext.absArena ar2).length < BeamcProofs.SsaSym.NONE :=
        Nat.lt_of_le_of_lt (g.2 hov' hbound).length_le hbound
      have hdefs_v : ∀ p ∈ (alloc.vec.Vec.deref s3.defs).val, p.1.val ≠ v := fun p hp => by
        have hp' : p ∈ s0.defs.val := by rw [← hdefs]; simpa [BeamcProofs.Ssa.deref_val] using hp
        obtain ⟨d, hd, hdv⟩ := instr_sym_defs_in_instr_defs hq hov2 hlen2 hsup p hp'
        rw [← hdv]; exact hv d hd
      obtain ⟨he2, hr2⟩ := prim_bo_row_left_keeps_outside hdo v hdefs_v
      obtain ⟨-, -, -, henv1, hread1, -⟩ := pair_barrier_shape hp
      exact ⟨by rw [he2]; simpa [BeamcProofs.SsaSym.Ext.envOf] using congrArg (·[v]?) henv1,
             by rw [hr2]; simpa using congrArg (fun x => x.val[v]?) hread1⟩
    replace hdo := BeamcProofs.SsaSym.Ext.iteB_f hb4v hdo
    cases hlr : (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr hdo) (fun e => by cases Result.ok_injective e)
    replace hdo := BeamcProofs.SsaSym.Ext.iteB_f hlr hdo
    peel_bind hdo as b5
    cases b5
    · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl hdo) (fun e => by cases Result.ok_injective e)
    replace hdo := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl hdo
    peel_bind hdo as ⟨ex, ar4, ps2, w2⟩ with hex
    by_cases hraised : ex = certcheck_mach.path_check.EXC_RAISED
    · replace hdo := BeamcProofs.SsaSym.Ext.iteP_t hraised hdo
      peel_bind hdo as ps3c with hcl
      have e := Result.ok_injective hdo
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, har4, rfl, -⟩ := e
      have g := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hp).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex)
      have hlen2 : (BeamcProofs.SsaSym.Ext.absArena ar2).length < BeamcProofs.SsaSym.NONE :=
        Nat.lt_of_le_of_lt (g.2 (har4 ▸ hov') (har4 ▸ hbound)).length_le (har4 ▸ hbound)
      have hdefs_v : ∀ p ∈ (alloc.vec.Vec.deref s3.defs).val, p.1.val ≠ v := fun p hp => by
        have hp' : p ∈ s0.defs.val := by rw [← hdefs]; simpa [BeamcProofs.Ssa.deref_val] using hp
        obtain ⟨d, hd, hdv⟩ := instr_sym_defs_in_instr_defs hq hov2 hlen2 hsup p hp'
        rw [← hdv]; exact hv d hd
      obtain ⟨he_cl, hr_cl⟩ := clear_defs_keeps_outside hcl v hdefs_v
      obtain ⟨n, hps2⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
      obtain ⟨-, -, -, henv1, hread1, -⟩ := pair_barrier_shape hp
      exact ⟨by simp only [BeamcProofs.SsaSym.Ext.envOf, List.getElem?_map, he_cl, hps2]
                simpa [BeamcProofs.SsaSym.Ext.envOf, List.getElem?_map] using congrArg (·[v]?) henv1,
             by rw [hr_cl, hps2]; simpa using congrArg (fun x => x.val[v]?) hread1⟩
    · replace hdo := BeamcProofs.SsaSym.Ext.iteP_f hraised hdo
      cases hval : (ex != opt_verify.VALID)
      case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hval hdo) (fun e => by cases Result.ok_injective e)
      replace hdo := BeamcProofs.SsaSym.Ext.iteB_f hval hdo
      peel_bind hdo as ps3
      nomatch Result.ok_injective hdo
  peel_bind h as k1 with hk1
  have hkind_cases := BeamcProofs.SsaSym.Ext.arith_kind_cases hk1
  have hsup_of : k1 = .Raising ∨ k1 = .Effect → s0.kind ≠ .Unsupported := by
    intro hk hbad
    rcases hk with h0 | h0 <;> rw [h0, hbad] at hkind_cases <;> simp at hkind_cases
  cases k1
  · exact absurd (BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl h) (fun e => by cases Result.ok_injective e)
  · -- Fallible
    cases hl : (alloc.vec.Vec.len s0.defs != 1#usize)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hl h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hl h
    by_cases hfn : s0.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t hfn h) (fun e => by cases Result.ok_injective e)
    replace h := BeamcProofs.SsaSym.Ext.iteP_f hfn h
    peel_bind h as ⟨o, ps1⟩ with hnd
    obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    cases o with
    | none => nomatch Result.ok_injective h
    | some d =>
      peel_bind h as ⟨just, ar3, w1⟩
      cases hov3 : ar3.overflow
      case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun e => by cases Result.ok_injective e)
      replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
      cases just
      · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl h) (fun e => by cases Result.ok_injective e)
      replace h := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl h
      peel_bind h as dv
      replace h := BeamcProofs.SsaSym.Ext.iteB_t (c := true) rfl h
      cases hx : s0.exit with
      | none => rw [hx] at h; nomatch Result.ok_injective h
      | some tt =>
        rw [hx] at h
        have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; rw [← e.2.2.1]; exact ⟨rfl, rfl⟩
  · -- Raising
    exact hbar_out (hsup_of (.inl rfl)) rfl h
  · -- Effect
    exact hbar_out (hsup_of (.inr rfl)) rfl h
  · exact absurd h (fun e => by cases Result.ok_injective e)
  · exact absurd h (fun e => by cases Result.ok_injective e)

/-- A taken failure row of `src_row` returning `RowOut.Left` preserves `env[v]` and `readable[v]`
for every `v` not in `CoreToFullSsa.instrDests ins`. -/
theorem src_row_taken_keeps_outside {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w'))
    (hov' : ar'.overflow = false)
    (hbound : (BeamcProofs.SsaSym.Ext.absArena ar').length < BeamcProofs.SsaSym.NONE) :
    ∃ blk ins, f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      ∀ v : Nat, (∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests ins, d.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
        ps'.readable.val[v]? = ps.readable.val[v]? := by
  unfold certcheck_mach.path_check.src_row at h
  peel_bind h as blk with hb
  peel_bind h as ins with hi
  peel_bind h as uses with hu
  peel_bind h as ⟨args, ar1⟩ with hs
  cases hov1 : ar1.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov1 h) (fun e => by cases Result.ok_injective e)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov1 h
  peel_bind h as b1 with hb1
  cases hb1v : b1
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb1v h) (fun e => by cases Result.ok_injective e)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1v h
  obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
  obtain ⟨lt2, hins⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi
  refine ⟨_, ins, List.getElem?_eq_getElem lt1, by rw [hins]; exact List.getElem?_eq_getElem lt2, ?_⟩
  clear hi hins hu hs hb1
  cases ins
  case CallBif x0 x1 x2 x3 x4 =>
    peel_bind h as hk
    cases hkv : hk
    · exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hkv h) (fun e => by cases Result.ok_injective e)
    · exact srcTail_taken_keeps_outside (BeamcProofs.SsaSym.Ext.iteB_t hkv h) hov' hbound
  all_goals exact srcTail_taken_keeps_outside h hov' hbound

/-- A `blkBody` chain ending with `left = some (.Left t a)` preserves `env[v]` and `readable[v]`
for every `v` not defined by any instruction in `sb.instrs`. -/
theorem blkChain_left_keeps_outside {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hsb : f.blocks.val[b.val]? = some sb)
    {s s' : BState} {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s s')
    (hl : s'.2.2.2.2 = some (.Edge t a))
    (hov' : s'.1.overflow = false)
    (hbound : (BeamcProofs.SsaSym.Ext.absArena s'.1).length < BeamcProofs.SsaSym.NONE) :
    ∀ v : Nat,
      (∀ si ∈ sb.instrs.val,
        ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
      (BeamcProofs.SsaSym.Ext.envOf s'.2.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf s.2.1)[v]? ∧
      s'.2.1.readable.val[v]? = s.2.1.readable.val[v]? := by
  intro v hv
  have hgo : ∀ {x : BState},
      Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x s' →
      x.2.2.2.2 = none →
      (BeamcProofs.SsaSym.Ext.envOf s'.2.1)[v]? = (BeamcProofs.SsaSym.Ext.envOf x.2.1)[v]? ∧
      s'.2.1.readable.val[v]? = x.2.1.readable.val[v]? := by
    intro x c hx0
    rcases Relation.ReflTransGen.cases_tail c with rfl | ⟨y, c1, hs⟩
    · rw [hx0] at hl; cases hl
    · obtain ⟨ar, ps, w, k, left⟩ := y
      obtain ⟨-, hleft0, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, hleft, -, -, hs'⟩ :=
        blk_cont hs
      subst hleft0; subst hs'
      simp only at hl
      subst hl
      have hr_left : r = .Left t a := by
        cases r <;> simp [certcheck_mach.path_check.row_left] at hleft ⊢
        exact hleft
      subst hr_left
      have htf : takes = true := by
        cases takes
        · exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_not_left
        · rfl
      subst htf
      obtain ⟨blk', ins, hb', hi', hkeep_last⟩ := src_row_taken_keeps_outside hrow hov' hbound
      have hbeq : blk' = sb := by rw [hsb] at hb'; exact Option.some.inj hb'.symm
      subst blk'
      obtain ⟨he_last, hr_last⟩ := hkeep_last v (hv ins (List.mem_of_getElem? hi'))
      have hg := BeamcProofs.RouteB.Checker.SrcFrame.gt_src_row _ hrow
      have hov_y : ar.overflow = false := by
        by_contra hc; simp only [Bool.not_eq_false] at hc; rw [hg.1 hc] at hov'; cases hov'
      have hb_y : (BeamcProofs.SsaSym.Ext.absArena ar).length < BeamcProofs.SsaSym.NONE :=
        Nat.lt_of_le_of_lt (hg.2 hov' hbound).length_le hbound
      obtain ⟨he_pre, hr_pre⟩ := blkChain_keeps_outside hsb c1 rfl hov_y hb_y v hv
      exact ⟨by simpa [BeamcProofs.SsaSym.Ext.envOf] using he_last.trans he_pre,
             by simpa using hr_last.trans hr_pre⟩
  rcases Relation.ReflTransGen.cases_head ch with rfl | ⟨y, hs, -⟩
  · exact ⟨rfl, rfl⟩
  · exact hgo ch (blk_cont hs).2.1

/-- `src_block` returning `(.Edge t a, more)` preserves `env[v]` and `readable[v]` for every `v`
not defined by `sb.instrs`, `sb`'s `Branch.then_bb`, or (when `more = true`) the next block's params. -/
theorem src_block_edge_keeps_outside {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P}
    {bi : Std.Usize} {w w' : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32} {more : Bool}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w =
      ok ((.Edge t a, more), ar', ps', w'))
    (hov' : ar'.overflow = false)
    (hbound : (BeamcProofs.SsaSym.Ext.absArena ar').length < BeamcProofs.SsaSym.NONE) :
    ∃ (hbi : bi.val < pc.f_blocks.val.length) (sb : BeamcCore.Opt.ssa.SsaBlock),
      f.blocks.val[pc.f_blocks.val[bi.val].val]? = some sb ∧
      ∀ v : Nat, v < 2 ^ 32 →
        (∀ si ∈ sb.instrs.val,
          ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
        (∀ cond then_bb then_args else_bb else_args tb,
          sb.term = .Branch cond then_bb then_args else_bb else_args →
          f.blocks.val[then_bb.val]? = some tb →
          ∀ si ∈ tb.instrs.val,
            ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v) →
        (∀ (h1 : bi.val + 1 < pc.f_blocks.val.length) (nb : BeamcCore.Opt.ssa.SsaBlock),
          more = true → f.blocks.val[pc.f_blocks.val[bi.val + 1].val]? = some nb →
          ∀ p ∈ nb.params.val, p.val ≠ v) →
        (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
        ps'.readable.val[v]? = ps.readable.val[v]? := by
  obtain ⟨b, ps2, hbody, htail⟩ := src_block_spec h (fun x hx => by cases hx)
  obtain ⟨hbi, arm, sb, fr, nfail, ar1, ps1, w1, left, k1, hbv, -, hsb, -, -, hch, -, hfin⟩ := hbody
  have hsb' : f.blocks.val[pc.f_blocks.val[bi.val].val]? = some sb := by rwa [← hbv]
  refine ⟨hbi, sb, hsb', fun v hv32 hv_ins hv_br hv_par => ?_⟩
  have ⟨he_ps2, hr_ps2⟩ :
      (BeamcProofs.SsaSym.Ext.envOf ps2)[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]? ∧
      ps2.readable.val[v]? = ps.readable.val[v]? := by
    rcases hfin with ⟨hl, har, hps2, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, hterm⟩, -, hps2⟩
    · subst har hps2
      exact blkChain_left_keeps_outside hsb hch hl hov' hbound v hv_ins
    · subst hl
      exact blockBody_edge_keeps_outside (pc := pc) (bi := bi) (nfail := nfail) hsb hch hterm hps2 hov' hbound v hv_ins hv_br
  rcases htail with ⟨t', a', heq, hmore⟩ | ⟨hend, -⟩
  · rcases hmore with ⟨hm, h1, hnext, hbp⟩ | ⟨-, -, hps'⟩
    · obtain ⟨tblk, htblk, hbp_keep⟩ := bind_params_keeps_outside hbp
      have htblk' : f.blocks.val[pc.f_blocks.val[bi.val + 1].val]? = some tblk := by
        rwa [hnext]
      let vw : Std.U32 := ⟨BitVec.ofNat 32 v⟩
      have hvw : vw.val = v := Nat.mod_eq_of_lt hv32
      obtain ⟨he3, hr3⟩ := hbp_keep vw (by
        intro hmem
        exact hv_par h1 tblk hm htblk' vw hmem hvw)
      rw [hvw] at he3 hr3
      exact ⟨he3.trans he_ps2, hr3.trans hr_ps2⟩
    · subst hps'; exact ⟨he_ps2, hr_ps2⟩
  · rcases hend with ⟨_, hx⟩ | ⟨_, _, hx⟩ <;> cases hx

/-- `ssa.verify.instr_defs si (Vec.new _)` always succeeds and returns `instrDests si`. -/
private theorem instr_defs_total (si : BeamcCore.Opt.ssa.SsaInstr) :
    ∃ defs, ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs ∧
      defs.val = BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si := by
  have hpush1 : ∀ d : BeamcCore.Opt.ssa.ValId,
      ∃ defs, alloc.vec.Vec.push (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) d = ok defs ∧
        defs.val = [d] := fun d => by
    refine ⟨alloc.vec.Vec.from [d] (by simp; scalar_tac), ?_, rfl⟩
    simp [alloc.vec.Vec.push, alloc.vec.Vec.new]
    have hle : 1 ≤ Usize.max := by scalar_tac
    simp [hle]
  have hpush2 : ∀ d1 d2 : BeamcCore.Opt.ssa.ValId,
      ∃ defs, (do
        let v1 ← alloc.vec.Vec.push (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) d1
        alloc.vec.Vec.push v1 d2) = ok defs ∧ defs.val = [d1, d2] := fun d1 d2 => by
    obtain ⟨v1, hv1, h1⟩ := hpush1 d1
    refine ⟨alloc.vec.Vec.from [d1, d2] (by simp; scalar_tac), ?_, by simp [alloc.vec.Vec.from_val]⟩
    rw [hv1]
    simp [alloc.vec.Vec.push, h1]
    have hlt : 1 < U32.max ∨ 1 < Usize.max := Or.inl (by scalar_tac)
    simp [hlt]
  have hclone : ∀ (l : List BeamcCore.Opt.ssa.ValId),
      ∃ r : { l' : List BeamcCore.Opt.ssa.ValId // l'.length = l.length },
        List.mapM_with_length BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone.clone l = ok r ∧
        r.val = l := by
    intro l
    induction l with
    | nil => exact ⟨⟨[], rfl⟩, rfl, rfl⟩
    | cons a t ih =>
      obtain ⟨t', ht', hv⟩ := ih
      refine ⟨⟨a :: t', by simp [hv]⟩, ?_, by simp [hv]⟩
      simp [List.mapM_with_length, ht', BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone.clone,
        Functor.map]
  have hext : ∀ (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
      ∃ defs, alloc.vec.Vec.extend_from_slice BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone
        (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) (alloc.vec.Vec.deref ds) = ok defs ∧
        defs.val = ds.val := fun ds => by
    obtain ⟨r, hr, hrv⟩ := hclone (Slice.from ds.val ds.property).val
    refine ⟨alloc.vec.Vec.from ds.val ds.property, ?_, by simp [alloc.vec.Vec.from_val]⟩
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.extend_from_slice, alloc.vec.Vec.deref, List.clone]
    have hle : (alloc.vec.Vec.from ([] : List BeamcCore.Opt.ssa.ValId) (by simp)).length +
        (Slice.from ds.val ds.property).length ≤ Usize.max := by simpa using ds.property
    simp only [hle, ↓reduceDIte]
    rw [hr]
    simp [hrv]
  cases si <;>
    unfold ssa.verify.instr_defs BeamcCore.Opt.ssa.verify.instr_defs <;>
    dsimp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests]
  all_goals first
    | exact hpush1 _
    | exact hpush2 _ _
    | exact hext _
    | exact ⟨_, rfl, rfl⟩

/-- `src_block` only returns `more = true` on `SrcOut.Edge`. -/
private theorem src_block_more_true_ne_bad {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P}
    {bi : Std.Usize} {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, true), ar', ps', w')) :
    ∀ x, o ≠ .Bad x := by
  intro x hx; subst hx
  unfold certcheck_mach.path_check.src_block at h
  peel_bind h as i
  peel_bind h as b
  split at h
  · have e := Result.ok_injective h; simp at e
  peel_bind h as arm
  peel_bind h as sb
  peel_bind h as fr
  peel_bind h as nfail
  peel_bind h as ⟨ar1, ps1, w1, left⟩
  change (Std.bind _ _) = _ at h; peel_bind h as byt
  change (Std.bind _ _) = _ at h; peel_bind h as ⟨ar2, ps2, w2, res⟩
  change (Std.bind _ _) = _ at h; peel_bind h as lastOnly
  cases res <;> dsimp only at h
  · change (Std.bind _ _) = _ at h; peel_bind h as i2
    split at h
    · split at h
      · have e := Result.ok_injective h; simp at e
      peel_bind h as i4
      split at h
      · have e := Result.ok_injective h; simp at e
      peel_bind h as ⟨b1, ps3⟩
      change (ite _ _ _) = _ at h
      split at h <;> (have e := Result.ok_injective h; simp at e)
    · have e := Result.ok_injective h; simp at e
  · have e := Result.ok_injective h; simp at e
  · have e := Result.ok_injective h; simp at e
  · have e := Result.ok_injective h; simp at e

/-- Along any `SrcRows` prefix, every value allowed by `smf_allow_vals` keeps its `env` and
`readable` entries from `psS0`. -/
theorem srcRows_allow_keeps_outside {X : CutCtx World} {pi : Std.Usize} {b0 : Nat}
    {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS : certcheck_mach.path_check.P} {wS0 : Std.U64} {b k : Nat}
    {rd : Slice Bool} {smf_allow : alloc.vec.Vec Bool}
    (hrows : SrcRows X pi b0 arS0 psS0 wS0 b k arS psS)
    (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsmf : certcheck_mach.path_check.smf_allow_vals X.f X.cert.cut.paths.val[pi.val] rd =
      ok smf_allow)
    (hovS : arS.overflow = false)
    (hboundS : (BeamcProofs.SsaSym.Ext.absArena arS).length < BeamcProofs.SsaSym.NONE) :
    ∀ v : Nat, v < 2 ^ 32 → smf_allow.val[v]? = some true →
      (BeamcProofs.SsaSym.Ext.envOf psS)[v]? = (BeamcProofs.SsaSym.Ext.envOf psS0)[v]? ∧
      psS.readable.val[v]? = psS0.readable.val[v]? := by
  intro v hv32 hv
  obtain ⟨-, hspec⟩ := smf_allow_vals_join_spec hsmf v hv
  have hv_par : ∀ (bi : Nat) (hbi : bi < X.cert.cut.paths.val[pi.val].f_blocks.val.length)
      (blk : BeamcCore.Opt.ssa.SsaBlock),
      X.f.blocks.val[X.cert.cut.paths.val[pi.val].f_blocks.val[bi].val]? = some blk →
      0 < bi → ∀ p ∈ blk.params.val, p.val ≠ v :=
    fun bi hbi blk hblk hpos => (hspec bi hbi blk hblk).1 hpos
  have hv_ins : ∀ (bi : Nat) (hbi : bi < X.cert.cut.paths.val[pi.val].f_blocks.val.length)
      (blk : BeamcCore.Opt.ssa.SsaBlock),
      X.f.blocks.val[X.cert.cut.paths.val[pi.val].f_blocks.val[bi].val]? = some blk →
      ∀ si ∈ blk.instrs.val,
        ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v := by
    intro bi hbi blk hblk si hsi d hd
    obtain ⟨defs, hdef, hd_eq⟩ := instr_defs_total si
    exact (hspec bi hbi blk hblk).2.1 si hsi defs hdef d (by rw [hd_eq]; exact hd)
  have hv_br : ∀ (bi : Nat) (hbi : bi < X.cert.cut.paths.val[pi.val].f_blocks.val.length)
      (blk : BeamcCore.Opt.ssa.SsaBlock),
      X.f.blocks.val[X.cert.cut.paths.val[pi.val].f_blocks.val[bi].val]? = some blk →
      ∀ cond then_bb then_args else_bb else_args tb,
        blk.term = .Branch cond then_bb then_args else_bb else_args →
        X.f.blocks.val[then_bb.val]? = some tb →
        ∀ si ∈ tb.instrs.val,
          ∀ d ∈ BeamcProofs.Opt.Extracted.CoreToFullSsa.instrDests si, d.val ≠ v := by
    intro bi hbi blk hblk cond then_bb then_args else_bb else_args tb htm htb si hsi d hd
    obtain ⟨defs, hdef, hd_eq⟩ := instr_defs_total si
    exact (hspec bi hbi blk hblk).2.2 cond then_bb then_args else_bb else_args tb htm htb
      si hsi defs hdef d (by rw [hd_eq]; exact hd)
  obtain ⟨hpc', hpx, hbody⟩ := hrows
  rcases hbody with ⟨-, -, -, rfl, rfl⟩ | ⟨arB, psB, wB, out, bi, hch, hbm, hrest⟩
  · exact ⟨rfl, rfl⟩
  have ⟨hovB, hboundB, he_blk, hr_blk⟩ :
      arB.overflow = false ∧
      (BeamcProofs.SsaSym.Ext.absArena arB).length < BeamcProofs.SsaSym.NONE ∧
      (BeamcProofs.SsaSym.Ext.envOf psS)[v]? = (BeamcProofs.SsaSym.Ext.envOf psB)[v]? ∧
      psS.readable.val[v]? = psB.readable.val[v]? := by
    rcases hrest with ⟨-, rfl, rfl⟩ | ⟨wS, kk, sb, arm, fr, bu, hbu, hsb, -, -, hblk_ch, -⟩
    · exact ⟨hovS, hboundS, rfl, rfl⟩
    · have hbi_lt : bi.val < X.cert.cut.paths.val[pi.val].f_blocks.val.length := by
        simp only [Option.map_eq_some_iff] at hbm
        obtain ⟨bid, hbid, -⟩ := hbm
        exact (List.getElem?_eq_some_iff.mp hbid).1
      have hsb_bi : X.f.blocks.val[X.cert.cut.paths.val[pi.val].f_blocks.val[bi.val].val]? = some sb := by
        simp only [Option.map_eq_some_iff] at hbm
        obtain ⟨bid, hbid, hbv⟩ := hbm
        have hb' : X.cert.cut.paths.val[pi.val].f_blocks.val[bi.val] = bid := by
          rw [List.getElem?_eq_getElem hbi_lt] at hbid; exact Option.some.inj hbid
        rw [hb', hbv]; exact hsb
      have hsb_bu : X.f.blocks.val[bu.val]? = some sb := by rwa [hbu]
      obtain ⟨he_b, hr_b⟩ := blkChain_keeps_outside hsb_bu hblk_ch rfl hovS hboundS v
        (hv_ins bi hbi_lt sb hsb_bi)
      have hback_b : ∀ {x y : BState},
          Relation.ReflTransGen (ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr
            (alloc.vec.Vec.len sb.instrs))) x y →
          y.1.overflow = false →
          (BeamcProofs.SsaSym.Ext.absArena y.1).length < BeamcProofs.SsaSym.NONE →
          x.1.overflow = false ∧
          (BeamcProofs.SsaSym.Ext.absArena x.1).length < BeamcProofs.SsaSym.NONE := by
        intro x y c
        induction c with
        | refl => exact fun h1 h2 => ⟨h1, h2⟩
        | @tail a b' _ hs ih =>
          intro h1 h2
          obtain ⟨ar, ps, w, kk', left⟩ := a
          obtain ⟨-, -, _, _, _, _, _, _, _, _, -, hrow, -, -, -, rfl⟩ := blk_cont hs
          have hg := BeamcProofs.RouteB.Checker.SrcFrame.gt_src_row _ hrow
          have hxov : ar.overflow = false := by
            by_contra hc; simp only [Bool.not_eq_false] at hc; rw [hg.1 hc] at h1; cases h1
          exact ih hxov (Nat.lt_of_le_of_lt (hg.2 h1 h2).length_le h2)
      obtain ⟨hovB', hbB'⟩ := hback_b hblk_ch hovS hboundS
      exact ⟨hovB', hbB', by simpa [BeamcProofs.SsaSym.Ext.envOf] using he_b, by simpa using hr_b⟩
  have hwalk_go : ∀ {s : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
      Std.U64 × certcheck_mach.path_check.SrcOut × Std.Usize × Bool},
      Relation.ReflTransGen
        (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
        s (arB, psB, wB, out, bi, true) →
      (BeamcProofs.SsaSym.Ext.envOf psB)[v]? = (BeamcProofs.SsaSym.Ext.envOf s.2.1)[v]? ∧
      psB.readable.val[v]? = s.2.1.readable.val[v]? := by
    intro s c
    have hback_w : ∀ {x y : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
        Std.U64 × certcheck_mach.path_check.SrcOut × Std.Usize × Bool},
        Relation.ReflTransGen
          (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val])) x y →
        y.1.overflow = false →
        (BeamcProofs.SsaSym.Ext.absArena y.1).length < BeamcProofs.SsaSym.NONE →
        x.1.overflow = false ∧
        (BeamcProofs.SsaSym.Ext.absArena x.1).length < BeamcProofs.SsaSym.NONE := by
      intro x y cw
      induction cw with
      | refl => exact fun h1 h2 => ⟨h1, h2⟩
      | @tail a b' _ hs ih =>
        intro h1 h2
        obtain ⟨ar, ps, w, o, bi', going⟩ := a
        obtain ⟨-, -, o', more, ar1, ps1, w1, bi1, hsb_w, -, rfl⟩ := walk_cont hs
        have hg := BeamcProofs.CertCheck.PathGrows.gt_src_block _ hsb_w
        have hxov : ar.overflow = false := by
          by_contra hc; simp only [Bool.not_eq_false] at hc; rw [hg.1 hc] at h1; cases h1
        exact ih hxov (Nat.lt_of_le_of_lt (hg.2 h1 h2).length_le h2)
    have hinv : ∀ {x},
        Relation.ReflTransGen
          (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
          x (arB, psB, wB, out, bi, true) →
        (BeamcProofs.SsaSym.Ext.envOf psB)[v]? = (BeamcProofs.SsaSym.Ext.envOf x.2.1)[v]? ∧
        psB.readable.val[v]? = x.2.1.readable.val[v]? := by
      intro x cw
      refine Relation.ReflTransGen.head_induction_on cw ⟨rfl, rfl⟩ ?_
      intro a b' hstep rest ih
      obtain ⟨ar, ps, w, o, bi', going⟩ := a
      obtain ⟨-, hlt_w, o', more, ar1, ps1, w1, bi1, hsb_w, hbi1, hb'⟩ := walk_cont hstep
      subst hb'
      obtain ⟨hov1, hb1⟩ := hback_w rest hovB hboundB
      have hmore : more = true := by
        rcases Relation.ReflTransGen.cases_head rest with e | ⟨d, h2, -⟩
        · exact congrArg (·.2.2.2.2.2) e
        · exact (walk_cont h2).1
      cases o' with
      | Edge t a' =>
        obtain ⟨hbi_lt, sb', hsb_bi', hkeep_w⟩ := src_block_edge_keeps_outside hsb_w hov1 hb1
        obtain ⟨he_w, hr_w⟩ := hkeep_w v hv32 (hv_ins bi' hbi_lt sb' hsb_bi')
          (hv_br bi' hbi_lt sb' hsb_bi')
          (fun h1 nb _ hnb => hv_par (bi'.val + 1) h1 nb hnb (Nat.succ_pos _))
        exact ⟨ih.1.trans he_w, ih.2.trans hr_w⟩
      | Exit _ | Raise _ _ | Bad _ =>
        exfalso
        subst hmore
        have hnb := src_block_more_true_ne_bad hsb_w
        rcases src_block_spec hsb_w hnb with ⟨_, _, _, htail⟩
        rcases htail with ⟨_, _, hx, _⟩ | ⟨_, hm, _⟩
        · cases hx
        · cases hm
    exact hinv c
  obtain ⟨he_w, hr_w⟩ := hwalk_go hch
  exact ⟨he_blk.trans he_w, hr_blk.trans hr_w⟩

/-- From `EnvDenote` at `(arS, psS)` and `srcRows_allow_keeps_outside`, any allowed non-raw value
`ov` whose start state `psS0` either marks it readable (`env[ov] = NONE, readable[ov] = true`) or
binds it to a `.Val ov` node in `arS0` has `σp.frame.regs (slot X.entry ov) = Es.val ov.val`. -/
theorem hregs_of_srcRows_allow {X : CutCtx World} {pi : Std.Usize} {b0 : Nat}
    {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psS : certcheck_mach.path_check.P}
    {wS0 : Std.U64} {b k : Nat} {rd : Slice Bool} {smf_allow : alloc.vec.Vec Bool}
    {Es : Env} {σp : State World}
    (hrows : SrcRows X pi b0 arS0 psS0 wS0 b k arS psS)
    (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsmf : certcheck_mach.path_check.smf_allow_vals X.f X.cert.cut.paths.val[pi.val] rd =
      ok smf_allow)
    (hovS : arS.overflow = false)
    (hboundS : (BeamcProofs.SsaSym.Ext.absArena arS).length < BeamcProofs.SsaSym.NONE)
    (hpre0 : BeamcProofs.SsaSym.Ext.absArena arS0 <+: BeamcProofs.SsaSym.Ext.absArena arS)
    (hden : BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es
      X.f X.entry psS σp.frame.regs (b, k))
    {ov : Std.U32} (ha : smf_allow.val[ov.val]? = some true)
    (hnr : ¬ BeamcProofs.SsaSym.Ext.RawId X.f ov)
    (hstart :
      ((BeamcProofs.SsaSym.Ext.envOf psS0)[ov.val]? = some BeamcProofs.SsaSym.NONE ∧
        psS0.readable.val[ov.val]? = some true) ∨
      ∃ w : Nat, (BeamcProofs.SsaSym.Ext.envOf psS0)[ov.val]? = some w ∧
        w ≠ BeamcProofs.SsaSym.NONE ∧ arS0.nodes.val[w]? = some (.Val ov)) :
    σp.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry ov) = Es.val ov.val := by
  obtain ⟨he, hr⟩ := srcRows_allow_keeps_outside hrows hpc hsmf hovS hboundS ov.val (by scalar_tac) ha
  rcases hstart with ⟨he0, hr0⟩ | ⟨w, he0, hwne, hnode0⟩
  · have hreg := hden.2.1 ov (he.trans he0) (hr.trans hr0)
    exact (hreg.1 hnr).symm
  · have hreg := (hden.1 ov w (he.trans he0) hwne).2
    have hnodeS := absPrefix_getElem?_val hpre0 hnode0
    have hd : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena arS) Es w =
        Es.val ov.val := by
      rw [BeamcProofs.SsaSym.denote]
      simp [BeamcProofs.SsaSym.Ext.absArena, hnodeS, BeamcProofs.SsaSym.Ext.absNode]
    exact (hreg.1 hnr).symm.trans hd

/-- Along any `SrcRows` prefix, the abstract arena grows monotonically. -/
theorem srcRows_absPrefix {X : CutCtx World} {pi : Std.Usize} {b0 : Nat}
    {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psS : certcheck_mach.path_check.P}
    {wS0 : Std.U64} {b k : Nat}
    (hrows : SrcRows X pi b0 arS0 psS0 wS0 b k arS psS)
    (hovS : arS.overflow = false)
    (hboundS : (BeamcProofs.SsaSym.Ext.absArena arS).length < BeamcProofs.SsaSym.NONE) :
    BeamcProofs.SsaSym.Ext.absArena arS0 <+: BeamcProofs.SsaSym.Ext.absArena arS := by
  obtain ⟨hpc, hpx, hbody⟩ := hrows
  rcases hbody with ⟨-, -, -, rfl, rfl⟩ | ⟨arB, psB, wB, out, bi, hch, -, hrest⟩
  · exact List.prefix_refl _
  have hblk_pre : ∀ {x y : BState} {bu : Std.Usize} {fr : Std.U32} {len : Std.Usize},
      Relation.ReflTransGen (ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr len)) x y →
      y.1.overflow = false →
      (BeamcProofs.SsaSym.Ext.absArena y.1).length < BeamcProofs.SsaSym.NONE →
      x.1.overflow = false ∧
      (BeamcProofs.SsaSym.Ext.absArena x.1).length < BeamcProofs.SsaSym.NONE ∧
      BeamcProofs.SsaSym.Ext.absArena x.1 <+: BeamcProofs.SsaSym.Ext.absArena y.1 := by
    intro x y bu fr len c
    induction c with
    | refl => exact fun h1 h2 => ⟨h1, h2, List.prefix_refl _⟩
    | @tail a b' _ hs ih =>
      intro h1 h2
      obtain ⟨ar, ps, w, kk', left⟩ := a
      obtain ⟨-, -, _, _, _, _, _, _, _, _, -, hrow, -, -, -, rfl⟩ := blk_cont hs
      have hg := BeamcProofs.RouteB.Checker.SrcFrame.gt_src_row _ hrow
      have hxov : ar.overflow = false := by
        by_contra hc; simp only [Bool.not_eq_false] at hc; rw [hg.1 hc] at h1; cases h1
      have hxb := Nat.lt_of_le_of_lt (hg.2 h1 h2).length_le h2
      obtain ⟨h0, hb0, hp0⟩ := ih hxov hxb
      exact ⟨h0, hb0, hp0.trans (hg.2 h1 h2)⟩
  have ⟨hovB, hbB, hpre_b⟩ :
      arB.overflow = false ∧
      (BeamcProofs.SsaSym.Ext.absArena arB).length < BeamcProofs.SsaSym.NONE ∧
      BeamcProofs.SsaSym.Ext.absArena arB <+: BeamcProofs.SsaSym.Ext.absArena arS := by
    rcases hrest with ⟨-, rfl, rfl⟩ | ⟨wS, kk, sb, arm, fr, bu, -, -, -, -, hblk_ch, -⟩
    · exact ⟨hovS, hboundS, List.prefix_refl _⟩
    · exact hblk_pre hblk_ch hovS hboundS
  have hwalk_pre : ∀ {x y : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
      Std.U64 × certcheck_mach.path_check.SrcOut × Std.Usize × Bool},
      Relation.ReflTransGen
        (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val])) x y →
      y.1.overflow = false →
      (BeamcProofs.SsaSym.Ext.absArena y.1).length < BeamcProofs.SsaSym.NONE →
      BeamcProofs.SsaSym.Ext.absArena x.1 <+: BeamcProofs.SsaSym.Ext.absArena y.1 := by
    intro x y cw
    induction cw with
    | refl => exact fun _ _ => List.prefix_refl _
    | @tail a b' _ hs ih =>
      intro h1 h2
      obtain ⟨ar, ps, w, o, bi', going⟩ := a
      obtain ⟨-, -, o', more, ar1, ps1, w1, bi1, hsb_w, -, rfl⟩ := walk_cont hs
      have hg := BeamcProofs.CertCheck.PathGrows.gt_src_block _ hsb_w
      have hxov : ar.overflow = false := by
        by_contra hc; simp only [Bool.not_eq_false] at hc; rw [hg.1 hc] at h1; cases h1
      have hxb := Nat.lt_of_le_of_lt (hg.2 h1 h2).length_le h2
      exact (ih hxov hxb).trans (hg.2 h1 h2)
  exact (hwalk_pre hch hovB hbB).trans hpre_b

/-- Every accepted path has a `SrcStart` regardless of `X.abi.heap_reg`. -/
theorem srcStart_of_accepted_gen {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    (hA : Accepted X pi ci ar0 w0) :
    ∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 := by
  obtain ⟨ar', w', h, -⟩ := hA
  unfold certcheck_mach.path_check.path at h
  obtain ⟨_, hpc, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, hpx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, hk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, hseg, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hpcl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hpc
  obtain ⟨hpxl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hpx
  obtain ⟨hkl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hk
  obtain ⟨hsegl, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hseg
  obtain ⟨st0, hst0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨vub, hvub, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨vraw, hvraw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨homes, ar1⟩, hhomes, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨alive0, ar1a⟩, hal0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, work1, v5, v6, v7, v8, v9, mc, v10, st1, code⟩, h1, h⟩ :=
    (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, _, _, e1⟩ := BeamcProofs.CertCheck.PathRank.path_loop0_k h1
  simp only [Prod.mk.injEq] at e1
  obtain ⟨-, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, -⟩ := e1
  change (if _ then _ else _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hc, h⟩ | ⟨hcode, h⟩
  · have h1 := (Prod.mk.inj (Result.ok_injective h)).1; simp [h1] at hc
  have hcode' : code = opt_verify.VALID := by
    by_contra hne; exact hcode (by simp [hne])
  subst hcode'
  obtain ⟨⟨ar3, st2⟩, hheap, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v11, hv11, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨l, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v12, hv12, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨al, hal, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v13, hv13, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v14, hv14, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v15, hv15, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ci1, hci1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hil, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hci1
  obtain ⟨⟨ar40, l1⟩, hsf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨o, ar4⟩, hpr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rcases o with _ | br
  · have h1 := (Prod.mk.inj (Result.ok_injective h)).1
    exact absurd h1 (by simp [opt_verify.VALID, certcheck.CC_SYNC])
  obtain ⟨tr, htr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨stM, hsm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar_cont, hbc, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨smf_allow, hsmf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar5, work2, pc1, st3, code1, ps, cur, tend⟩, hloop, h⟩ :=
    (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hpc1 := BeamcProofs.CertCheck.PathRank.path_loop1_pc hloop
  simp only at hpc1
  subst hpc1
  change (if _ then _ else _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hc, h⟩ | ⟨hcode1, h⟩
  · have h1 := (Prod.mk.inj (Result.ok_injective h)).1; simp [h1] at hc
  have hcode1' : code1 = opt_verify.VALID := by
    by_contra hne; exact hcode1 (by simp [hne])
  subst hcode1'
  obtain ⟨i5, hi5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (if _ then _ else _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨-, h⟩
  · have h1 := (Prod.mk.inj (Result.ok_injective h)).1
    exact absurd h1 (by simp [opt_verify.VALID, certcheck.CC_SYNC])
  obtain ⟨v16, hv16, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar7, stH, hpv⟩, hh1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨stH2, hp0⟩, hh2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨stH3, rm⟩, hh3, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact ⟨ar7, _, work2, hpcl, hpxl, hsegl, work1, ar40, { st2 with epoch_regs := v11 }, stM,
    v13, v15, l1, ar4, br, v12, tr, ar5, st3, ps, cur, tend, v16, ar7, stH, hpv, stH2, hp0,
    st0, stH3, rm, al, bar_cont, smf_allow,
    ⟨hkl, hil, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l, v12, hst0, hvub, hhomes,
      ⟨alive0, ar1a, hal0, vraw, hvraw, h1⟩, hheap, hv11, rfl, hl, hv12, hv13, hv14, hv15, hsf⟩,
    ⟨hkl, homes, ar1, alive0, ar1a, hhomes, hal0, hal⟩,
    hpr, htr, hsm, hbc, hsmf, hv12, hloop, hv16, hh1, hst0, hh2, hh3, rfl, rfl⟩

/-- Every value allowed by `smf_allow_vals` at `psS0` has `env[ov] = NONE` and `readable[ov] = true`,
directly from `SrcStart`, `StartRun`, `smf_allow_vals_join_spec`, and `tgt_step`/loop `keep`. -/
theorem hstart_of_smf_allow {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    {smf_allow : alloc.vec.Vec Bool} {env : alloc.vec.Vec Std.U32} {rd : alloc.vec.Vec Bool}
    (hpc : pi.val < X.cert.cut.paths.val.length)
    (henv_res : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      (alloc.vec.Vec.len X.f.val_types) ssa_sym.sym.NONE = ok env)
    (hsmf : certcheck_mach.path_check.smf_allow_vals X.f X.cert.cut.paths.val[pi.val]
      (alloc.vec.Vec.deref rd) = ok smf_allow)
    (hkeep_env : psS0.env = env) (hkeep_rd : psS0.readable = rd)
    (hlen_rd : rd.val.length = X.f.val_types.val.length)
    {ov : Std.U32} (ha : smf_allow.val[ov.val]? = some true) :
    (BeamcProofs.SsaSym.Ext.envOf psS0)[ov.val]? = some BeamcProofs.SsaSym.NONE ∧
      psS0.readable.val[ov.val]? = some true := by
  have hrd_ov : rd.val[ov.val]? = some true := by
    have h1 := (smf_allow_vals_join_spec hsmf ov.val ha).1
    simpa [BeamcProofs.Ssa.deref_val] using h1
  have hov_lt : ov.val < X.f.val_types.val.length := by
    rw [← hlen_rd]
    exact (List.getElem?_eq_some_iff.mp hrd_ov).1
  have henv_content : env.val = List.replicate X.f.val_types.val.length ssa_sym.sym.NONE := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      (alloc.vec.Vec.len X.f.val_types) ssa_sym.sym.NONE rfl
    rw [henv_res] at spec
    simpa [List.resize] using (WP.spec_ok env).mp spec
  have henv_ov : env.val[ov.val]? = some ssa_sym.sym.NONE := by
    rw [henv_content, List.getElem?_replicate, ite_eq_left hov_lt]
  refine ⟨?_, ?_⟩
  · simp only [BeamcProofs.SsaSym.Ext.envOf, hkeep_env, List.getElem?_map, henv_ov, Option.map_some]
    simp [BeamcProofs.SsaSym.NONE, ssa_sym.sym.NONE, core.num.U32.MAX, Std.U32.rMax]
  · rw [hkeep_rd]; exact hrd_ov

/-- `mark_readable` preserves the vector length (without requiring `SimpleMean`). -/
theorem mark_readable_len {f : BeamcCore.Opt.ssa.SsaFunction}
    {k : BeamcCore.Opt.certfmt.ContractExt} {rd0 rd : alloc.vec.Vec Bool}
    (h : certcheck_mach.path_check.mark_readable f k rd0 = ok rd) :
    rd.val.length = rd0.val.length := by
  unfold certcheck_mach.path_check.mark_readable certcheck_mach.path_check.mark_readable_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => x.2.1.val.length = rd0.val.length)
    (fun y => y.val.length = rd0.val.length) ?_ ?_ (f, rd0, 0#usize) rd rfl h
  · rintro ⟨f1, rd1, i⟩ ⟨f', rd', i'⟩ hlen step
    unfold certcheck_mach.path_check.mark_readable_loop.body at step
    dsimp only at hlen step
    by_cases hlt : i < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hlt] at step
      obtain ⟨⟨_, lm⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨f2, rd2⟩, hu, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have eq := Result.ok_injective step
      have hrd' : rd' = rd2 := by injection eq with eq'; exact (Prod.mk.inj (Prod.mk.inj eq').2).1.symm
      rw [hrd']
      have hlen2 : rd2.val.length = rd1.val.length := by
        cases lm with
        | EntryWord _ => exact congrArg (fun x => x.2.val.length) (Result.ok_injective hu).symm
        | Val _ e =>
          dsimp only at hu
          obtain ⟨u, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
          by_cases hne : u != ssa_sym.sym.NONE
          · rw [if_pos hne] at hu
            obtain ⟨_, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
            obtain ⟨v3, hv3, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
            have hv_eq : rd2 = v3 := (Prod.mk.inj (Result.ok_injective hu)).2.symm
            rw [hv_eq]
            split at hv3
            · obtain ⟨_, -, hv3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hv3
              obtain ⟨⟨_, back⟩, hmut, hv3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hv3
              obtain ⟨-, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hmut
              rw [← Result.ok_injective hv3, hset true, List.length_set]
            · rw [← Result.ok_injective hv3]
          · rw [if_neg hne] at hu
            rw [(Prod.mk.inj (Result.ok_injective hu)).2]
      exact hlen2.trans hlen
    · rw [if_neg hlt] at step; cases Result.ok_injective step
  · rintro ⟨f1, rd1, i⟩ y hlen step
    unfold certcheck_mach.path_check.mark_readable_loop.body at step
    dsimp only at hlen step
    by_cases hlt : i < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hlt] at step
      obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rw [if_neg hlt] at step
      have eq := Result.ok_injective step
      injection eq with eq'
      rw [← eq']; exact hlen

/-- `path_loop1` preserves `ps.env` and `ps.readable`. -/
theorem path_loop1_keep {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {fi i i1 i2 cc v v1 v2 v3 work work' pc pc' seg st st' code code' ps ps' cur cur' e e' running}
    {bar_cont : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : alloc.vec.Vec Bool}
    (h : certcheck_mach.path_check.path_loop1 ar fi i i1 i2 cc v v1 v2 v3 work pc seg st code ps
      bar_cont smf_allow cur e running = ok (ar', work', pc', st', code', ps', cur', e')) :
    ps'.env = ps.env ∧ ps'.readable = ps.readable := by
  unfold certcheck_mach.path_check.path_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => x.2.2.2.2.1.env = ps.env ∧ x.2.2.2.2.1.readable = ps.readable)
    (fun r => r.2.2.2.2.2.1.env = ps.env ∧ r.2.2.2.2.2.1.readable = ps.readable)
    ?_ ?_ (ar, work, st, code, ps, cur, e, running)
    (ar', work', pc', st', code', ps', cur', e') ⟨rfl, rfl⟩ h
  · rintro ⟨a, w, s, c, p, cr, en, rn⟩ x' ⟨he, hr⟩ step
    unfold certcheck_mach.path_check.path_loop1.body at step
    dsimp only at he hr step
    split at step
    · split at step
      · obtain ⟨⟨ev, a1, s1, cr1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨bs, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨w1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨⟨c2, e2⟩, a2, s2, p1, cr2⟩, hte, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨c1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨s3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have hk := tgt_event_keep hte
        cases e2 with
        | none =>
          have eq := Result.ok_injective step; injection eq with eq'
          rw [← eq']; exact ⟨hk.1.trans he, hk.2.1.trans hr⟩
        | some _ =>
          have eq := Result.ok_injective step; injection eq with eq'
          rw [← eq']; exact ⟨hk.1.trans he, hk.2.1.trans hr⟩
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨a, w, s, c, p, cr, en, rn⟩ r ⟨he, hr⟩ step
    unfold certcheck_mach.path_check.path_loop1.body at step
    dsimp only at he hr step
    split at step
    · split at step
      · obtain ⟨⟨ev, a1, s1, cr1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨bs, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨w1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨⟨c2, e2⟩, a2, s2, p1, cr2⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨c1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨s3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases e2 <;> cases Result.ok_injective step
      · have eq := Result.ok_injective step; injection eq with eq'
        rw [← eq']; exact ⟨he, hr⟩
    · have eq := Result.ok_injective step; injection eq with eq'
      rw [← eq']; exact ⟨he, hr⟩

/-- Combined helper discharging `hregs` of `postBar_of_inv_allow_src` in one call from `SrcStart`,
`SrcRows`, and `EnvDenote` (using `path_loop1_keep`, `mark_readable_len`, `hstart_of_smf_allow`,
`srcRows_absPrefix`, and `hregs_of_srcRows_allow`). -/
theorem hregs_of_srcStart {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 wS0 : Std.U64}
    {psS0 psS : certcheck_mach.path_check.P} {b0 b k : Nat}
    {smf_allow : alloc.vec.Vec Bool} {Es : Env} {σp : State World}
    (hs0 : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hrows : SrcRows X pi b0 arS0 psS0 wS0 b k arS psS)
    (hovS : arS.overflow = false)
    (hboundS : (BeamcProofs.SsaSym.Ext.absArena arS).length < BeamcProofs.SsaSym.NONE)
    (hden : BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es
      X.f X.entry psS σp.frame.regs (b, k))
    (hsmf_at : ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (rd : alloc.vec.Vec Bool)
      (sa : alloc.vec.Vec Bool),
      certcheck_mach.path_check.smf_allow_vals X.f X.cert.cut.paths.val[pi.val]
        (alloc.vec.Vec.deref rd) = ok sa → sa = smf_allow)
    {ov : Std.U32} (ha : smf_allow.val[ov.val]? = some true)
    (hnr : ¬ BeamcProofs.SsaSym.Ext.RawId X.f ov) :
    σp.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry ov) = Es.val ov.val := by
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, lits, ar4, br, bf, trs, ar5, st3, ps, cur, tend, mem,
    ar6, st4, heap, st5, heap0, st0, st6, room, al, bar_cont, sa, hsr, hal, hpr, htrs, hsm, hbc, hsmf, hbf, hloop, hmem, hh1, hst0, hh2, hrm,
    harS0, hpsS0⟩ := hs0
  have hsa : sa = smf_allow := hsmf_at hpc rd sa hsmf
  subst hsa
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, v14, _, _, _, _, _, _, _, _, _, _, _,
    henv_res, hv14_res, hmr_res, _⟩ := hsr
  have hkeep := path_loop1_keep hloop
  have hke : psS0.env = env := by rw [hpsS0]; exact hkeep.1
  have hkr : psS0.readable = rd := by rw [hpsS0]; exact hkeep.2
  have hlen_v14 : v14.val.length = X.f.val_types.val.length := by
    rw [BeamcProofs.CertCheck.SegprodGcStub.resize_new_false hv14_res, List.length_replicate]; rfl
  have hlen_rd : rd.val.length = X.f.val_types.val.length :=
    (mark_readable_len hmr_res).trans hlen_v14
  have hstart := hstart_of_smf_allow (ci := ci) (ar0 := ar0) (w0 := w0) (arS0 := arS0) (wS0 := wS0)
    hpc henv_res hsmf hke hkr hlen_rd ha
  have hpre0 := srcRows_absPrefix hrows hovS hboundS
  exact hregs_of_srcRows_allow hrows hpc hsmf hovS hboundS hpre0 hden ha hnr (.inl hstart)

/-- `barrier_no_exc ins = ok true` says every handler/fail field of `ins` is `none`. -/
theorem barrier_no_exc_spec {ins : BeamcCore.Opt.ssa.SsaInstr}
    (h : certcheck_mach.path_check.barrier_no_exc ins = ok true) :
    (∀ ds func us exc, ins = .CallDirect ds func us exc → exc = none) ∧
    (∀ ds m fn us exc, ins = .CallBif ds m fn us exc → exc = none) ∧
    (∀ ds m fn us exc, ins = .CallApply ds m fn us exc → exc = none) ∧
    (∀ ds fn us exc, ins = .CallFun ds fn us exc → exc = none) ∧
    (∀ ds op args fail1, ins = .Prim ds op args fail1 → fail1 = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ exc he; subst he; unfold certcheck_mach.path_check.barrier_no_exc at h
    have e := Result.ok_injective h; cases exc <;> simp [core.option.Option.is_none] at e ⊢
  · intro _ _ _ _ exc he; subst he; unfold certcheck_mach.path_check.barrier_no_exc at h
    have e := Result.ok_injective h; cases exc <;> simp [core.option.Option.is_none] at e ⊢
  · intro _ _ _ _ exc he; subst he; unfold certcheck_mach.path_check.barrier_no_exc at h
    have e := Result.ok_injective h; cases exc <;> simp [core.option.Option.is_none] at e ⊢
  · intro _ _ _ exc he; subst he; unfold certcheck_mach.path_check.barrier_no_exc at h
    have e := Result.ok_injective h; cases exc <;> simp [core.option.Option.is_none] at e ⊢
  · intro _ _ _ fail1 he; subst he; unfold certcheck_mach.path_check.barrier_no_exc at h
    have e := Result.ok_injective h; cases fail1 <;> simp [core.option.Option.is_none] at e ⊢

/-- For any non-`Barrier` event, `postEv` leaves `st2` unchanged, so `InvBody` is unchanged. -/
theorem invBody_postEv_of_nonbarrier {X : CutCtx World} {entryCsr' : Nat → BitVec 64} {pin : EntryPin}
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
    (hnb : ∀ a b d e, ev ≠ .Barrier a b d e)
    (hp : postEv X.f bar_cont smf_allow ar2 st1 st2 ev st3)
    (hb2 : InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps') :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  have hnone : certcheck_mach.path_check.ev_barrier_step ev = ok ssa_sym.sym.NONE := by
    cases ev with
    | Barrier a b d e => exact absurd rfl (hnb a b d e)
    | _ => rfl
  rw [postEv_eq_of_none hnone hp]
  exact hb2

end BeamcProofs.CertCheck.CutWalk
