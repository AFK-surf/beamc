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

end BeamcProofs.CertCheck.CutWalk
