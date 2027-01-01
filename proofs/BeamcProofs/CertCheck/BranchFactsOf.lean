import BeamcProofs.CertCheck.BranchEvent
import BeamcProofs.CertCheck.UnboxedLane
import BeamcProofs.CertCheck.FieldVal

/-!
# BRANCH-FACTS: what `branch_facts` records is true (LV)

`branchFactsAt_of`: `BranchFactsAt` at every branch of an accepted path. The new facts change only what
`Region.TermWord` allows. A base of the walk's `st.terms` is a `Term` value's leaf or a node pinned to a term's word
(`ViewFacts`), so its word represents a term; the old facts are true of it (`NodeFacts`, `ObjFacts`), the new one is
where the literal is (`FactVal.branchFacts_obj`), and the word the facts allow is then a word of its object
(`HeapZoneOf.termWord_region`), in the heap zone. A term the branch adds is a field of such an object, so its word
represents a term too (`FieldVal`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BranchFactsOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.AddSound (prefix_getElem?)
open BeamcProofs.CertCheck.FactDefs (ObjFacts FactsKept)
open BeamcProofs.CertCheck.FactVal (branchFacts_obj)
open BeamcProofs.CertCheck.SubstState (substS)
open BeamcProofs.CertCheck.VnLane (VnLane)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped denote)
open BeamcProofs.SsaSym.Ext (absArena absNode)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **The walk's value map is the source's**: over the source walk's arena, which holds the target walk's, each value
node means its source value (`ValLinkV`), and that arena and those values are typed. Both cases of `SrcPart`. -/
theorem vals_linked_dead (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : BeamcProofs.CertCheck.PendPin.Rets} {ep : Nat}
    {rv : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) :
    ∃ (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (Es : Env), y.1.nodes.val <+: arS.nodes.val ∧
      BeamcProofs.SsaSym.TypedOps X.f (absArena arS) ∧ EnvTyped X.f Es ∧ ValLinkV arS arS vn Es ∧
      ∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
        ∀ u, arS.nodes.val[i]? ≠ some (.Val u) := by
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs, -⟩ := src_walk_of_accepted hA
  obtain ⟨_, hpx, _, _, _, _, _, _, _, _, _, run, -, preE, -, h0⟩ := tgt_rest R ht hy hs
  have pre0 : y.1.nodes.val <+: arS0.nodes.val := (rtg_grow R gcG run (.inr fun k hk => by cases hk)).trans preE
  rcases src arS0 psS0 wS0 hs with ⟨_, _, arS, _, Es, _, -, sy, -, -, -, -, envT, -, -, ⟨link, -⟩, hnd, -⟩ |
    ⟨_, _, _, _, arS, _, _, _, _, _, _, _, Es, -, -, -, -, -, -, -, -, preS, -, typed, -, -, envT, -, ⟨link, -⟩, hnd, -⟩
  · exact ⟨arS, Es, pre0.trans (src_sync_arena hA hs sy h0).2.1,
      typed_of_accepted hA _ _ _ hs _ _ _ _ sy, envT, link, fun i t v hd hv => (hnd i t v hd hv).2⟩
  · exact ⟨arS, Es, pre0.trans preS, typed, envT, link, fun i t v hd hv => (hnd i t v hd hv).2⟩

/-- **The walk's value map is the source's**: 6-field projection of `vals_linked_dead` for callers that do not need
the `DeadRaw` side condition. -/
theorem vals_linked (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : BeamcProofs.CertCheck.PendPin.Rets} {ep : Nat}
    {rv : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) :
    ∃ (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (Es : Env), y.1.nodes.val <+: arS.nodes.val ∧
      BeamcProofs.SsaSym.TypedOps X.f (absArena arS) ∧ EnvTyped X.f Es ∧ ValLinkV arS arS vn Es := by
  obtain ⟨arS, Es, pre, typed, envT, link, -⟩ := vals_linked_dead R gcG hA ht hy src
  exact ⟨arS, Es, pre, typed, envT, link⟩

/-- **The leaf of a `Term`-typed value has a `Term` meaning** in the walk's value map: it is the source value
(`ValLinkV`), whose lane is its type's (`EnvTyped`). -/
theorem termLeaf_lane (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : BeamcProofs.CertCheck.PendPin.Rets} {ep : Nat}
    {rv : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) (lane : VnLane vn) {t : Nat}
    {u : Std.U32} (hu : y.1.nodes.val[t]? = some (.Val u)) (hty : X.f.val_types.val[u.val]? = some .Term)
    {l : BeamcCore.Opt.ssa.ValType} {v : FullVal} (hvn : vn t = some (l, v)) : l = .Term := by
  obtain ⟨arS, Es, pre, -, envT, link, hnd⟩ := vals_linked_dead R gcG hA ht hy src
  have hn := prefix_getElem? pre hu
  have hd : Es.val u.val = some v := by
    have h0 := link t l v (List.getElem?_eq_some_iff.mp hn).1 hvn
    have ha : (absArena arS)[t]? = some (absNode (.Val u)) := by
      simp only [absArena, List.getElem?_map, hn, Option.map_some]
    rw [denote.eq_def, ha] at h0
    simp only [absNode] at h0
    exact h0.resolve_right fun hdr => hnd t l v hdr hvn u hn
  exact (lane t l v hvn).trans (envT.1 _ .Term v hty hd).1

/-- **A term of the walk's state represents a value** in the epoch's view, of which the state's facts are true: a
`Term` value's leaf by the coherent valuation, another node by its pin (`ViewFacts`). `ar1`, `st1`: a later state, whose
arena grew from the walk's and whose nodes are covered. -/
theorem term_repr (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : BeamcProofs.CertCheck.PendPin.Rets} {ep : Nat}
    {rv : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) (lane : VnLane vn)
    (nf : BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 y.2.1 vn) {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st1 : certcheck_mach.MState} (pre : y.1.nodes.val <+: ar1.nodes.val)
    (fa : BeamcProofs.CertCheck.Walk.Facts ar1) {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)} {E : WEnv} {ρ : Nat → BitVec 64}
    (known : ViewFacts X.f Zn npin y.1 y.2.1 E.view) (pv : PathVal (wArena ar1) E ρ)
    (cv : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1) {n : Nat}
    (pn : BeamcProofs.CertCheck.Walk.Pinned npin n ρ) (evn : E.valNode = vn) {b : Std.U32}
    (hb : b ∈ y.2.1.terms.val) (hb1 : b ∈ st1.terms.val) :
    ∃ x, BeamcProofs.Sim.FullRepr E.view (ρ b.val) x ∧ ObjFacts y.2.1 b x := by
  rcases known.2 b hb with ⟨u, hu, ty⟩ | ⟨-, w', x, hp, hr, ho⟩
  · have val : ∀ {a : BeamcCore.Opt.ssa_sym.sym.Arena}, a.nodes.val[b.val]? = some (.Val u) →
        ((wArena a)[b.val]?.any isValueNode) = true := fun h => by
      rw [BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])]
      rfl
    have hv := val (prefix_getElem? pre hu)
    have live := cv b.val (.inl (.inr (.inr (.inr (.inr ⟨b, hb1, rfl⟩))))) ar1
      ⟨List.prefix_refl _, id⟩ fa.2.2.1 fa.2.2.2.1 fa.1 b.val .refl hv
    obtain ⟨l, v, hvn, hr⟩ := pv.value b.val live hv
    rw [evn] at hvn
    obtain rfl := termLeaf_lane R gcG hA ht hy src lane hu ty hvn
    exact ⟨v, hr, nf.val b v (val hu) hvn⟩
  · exact ⟨x, by rw [(pn _ _ hp).2]; exact hr, ho⟩

/-- **BRANCH-FACTS**, at a branch event of an accepted path. -/
theorem branchFactsAt_of (gcG : GcGrows) {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {W : SegCalls} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {pw : BeamcProofs.CertCheck.PendPin.Rets} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (cc : Std.U32) (taken : Bool) (st2 : certcheck_mach.MState) :
    BranchFactsAt X entryCsr pin c W cm ma pw pi ci ar0 w0 σs σt y psT cc taken st2 := by
  intro cond ar1 st1 hs ar2 hbf fa Zn vn npin _ vof
  obtain ⟨src, -, -, vnl, nf⟩ := vof
  obtain ⟨ea, tg, sz, tm, crb, est, grown⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hbf
  rw [ea] at fa
  have ss := (substS (Reads.ofState σt.m) hs).1
  have pre : y.1.nodes.val <+: ar1.nodes.val := ss.1.1.1
  have ht1 : st1.terms = y.2.1.terms := ss.1.2.2.2.2.2.2.2.1
  have hep1 : st1.epoch = y.2.1.epoch := ss.1.2.2.2.2.1
  have kept1 : FactsKept y.2.1 st1 := .of_eq (BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).1
  have old2 : ∀ b ∈ y.2.1.terms.val, b ∈ st2.terms.val := by
    rw [est, ← ht1]
    exact grown.old
  -- a term of the state before represents a value with the facts of the state after
  have mem : ∀ {E : WEnv}, CutEnvV X entryCsr pin ma Zn npin y psT E → ∃ m, E.memAt st1.epoch.val = some m ∧
      ∀ a w, E.view.stable a = some w → BeamcProofs.Sim.Memory.words m a = some w := fun {E} hE => by
    obtain ⟨m, hm, hw⟩ := hE.2.view
    rw [hE.2.epoch, ← hep1] at hm
    exact ⟨m, hm, hw⟩
  have new : ∀ E ρ, PathVal (wArena ar1) E ρ → BeamcProofs.RouteB.Checker.MachInv.LitTrue ρ cc.val taken →
      CutEnvV X entryCsr pin ma Zn npin y psT E →
      BeamcProofs.CertCheck.Walk.Pinned npin ar1.nodes.val.length ρ → E.valNode = vn →
      BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st2 → NewTerms ar1 y.2.1 st2 E ρ := by
    intro E ρ pv lt hE pn evn cv t ht2 no
    obtain ⟨m, hm, hw⟩ := mem hE
    rw [est] at ht2
    obtain ⟨hf, nt, ns⟩ := grown.new ht2 (by rw [ht1]; exact no)
    obtain ⟨a, _, _, hn, -⟩ := BeamcProofs.CertCheck.NameField.isField_cases hf
    obtain ⟨x, hr⟩ := BeamcProofs.CertCheck.FieldVal.isField_repr hf pv hm hw fun b hb => by
      rw [ht1] at hb
      obtain ⟨v, hr, ho⟩ := term_repr (Reads.ofState σt.m) gcG hA ht hy src vnl nf pre fa hE.2.known.1 pv cv pn evn hb
        (old2 b hb)
      exact ⟨v, hr, ho.keep kept1⟩
    exact ⟨.inr ⟨a, _, hn⟩, x, hr, branchFacts_obj hbf pv lt hm hw (fun _ => hr)
      ⟨fun e he h => absurd h (nt e he), fun e he h => absurd h (ns e he)⟩⟩
  refine ⟨?_, new⟩
  intro E ρ φ hc lt rl hE pn evn _ _ _ cv _ _ _
  have kn : ViewFacts X.f Zn npin y.1 y.2.1 E.view := hE.2.known.1
  obtain ⟨m, hm, hw⟩ := mem hE
  have cv2 := BeamcProofs.CertCheck.LiveWalk.cov_branchFacts hbf cv rl
  rw [ea] at cv2
  -- a word of the view is a word of the heap zone
  have zone : ∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn.heap a 8 := fun a x h => by
    refine ⟨?_, kn.1 a x h⟩
    have h1 := hw a x h
    unfold BeamcProofs.Sim.Memory.words at h1
    split at h1
    · rename_i al
      omega
    · cases h1
  refine ⟨fun k w h0 h => ?_, hc.region.ctx, fun b k w h0 h => ?_, fun b k w h0 h => ?_, ?_⟩
  · refine hc.region.stack k w h0 ?_
    rw [est] at h
    exact h
  · refine hc.region.alloc b k w h0 ?_
    rw [est] at h
    exact h
  · -- the base's word represents a value of which the facts are true
    have hb : b ∈ st2.terms.val := by
      have h1 := BeamcProofs.CertCheck.Region.contains_mem h.1
      rwa [BeamcProofs.Ssa.deref_val] at h1
    have held : ∃ x, BeamcProofs.Sim.FullRepr E.view (ρ b.val) x ∧ ObjFacts st2 b x := by
      by_cases old : b ∈ y.2.1.terms.val
      · obtain ⟨x, hr, ho⟩ := term_repr (Reads.ofState σt.m) gcG hA ht hy src vnl nf pre fa kn hc.pv cv2 pn evn old hb
        exact ⟨x, hr, branchFacts_obj hbf hc.pv lt hm hw (fun _ => hr) (ho.keep kept1)⟩
      · exact (new E ρ hc.pv lt hE pn evn cv2 b hb old).2
    obtain ⟨x, hr, ho⟩ := held
    exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region zone hr ho h
  · intro b k w hw hcur
    have hce : certcheck_mach.cursor_region_of st2 b k w = certcheck_mach.cursor_region_of st1 b k w := by
      unfold certcheck_mach.cursor_region_of; rw [est]
    rw [hce] at hcur; exact hc.region.cursor b k w hw hcur

end BeamcProofs.CertCheck.BranchFactsOf
