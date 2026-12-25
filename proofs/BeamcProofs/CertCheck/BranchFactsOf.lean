import BeamcProofs.CertCheck.BranchEvent
import BeamcProofs.CertCheck.UnboxedLane

/-!
# BRANCH-FACTS: what `branch_facts` records is true (LV)

`branchFactsAt_of`: `BranchFactsAt` at every branch of an accepted path. The new facts change only what
`Region.TermWord` allows. A base of `st.terms` is a `Term` value's leaf or a node pinned to a term's word
(`ViewFacts`), so its word represents a term; the old facts are true of it (`NodeFacts`, `ObjFacts`), the new one is
where the literal is (`FactVal.branchFacts_obj`), and the word the facts allow is then a word of its object
(`HeapZoneOf.termWord_region`), in the heap zone.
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
theorem vals_linked (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : BeamcProofs.CertCheck.PendPin.Rets} {ep : Nat}
    {rv : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) :
    ∃ (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (Es : Env), y.1.nodes.val <+: arS.nodes.val ∧
      BeamcProofs.SsaSym.TypedOps X.f (absArena arS) ∧ EnvTyped X.f Es ∧ ValLinkV arS arS vn Es := by
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs, -⟩ := src_walk_of_accepted hA
  obtain ⟨_, _, _, _, _, _, _, _, run, -, preE, -, h0⟩ := tgt_rest R ht hy hs
  have pre0 : y.1.nodes.val <+: arS0.nodes.val := (rtg_grow R gcG run (.inr fun k hk => by cases hk)).trans preE
  rcases src arS0 psS0 wS0 hs with ⟨_, _, arS, _, Es, sy, -, -, -, -, envT, -, -, ⟨link, -⟩, -⟩ |
    ⟨_, _, _, _, arS, _, _, _, _, _, _, _, Es, _, -, -, -, -, -, -, -, -, preS, -, typed, -, -, -, envT, -, ⟨link, -⟩, -⟩
  · exact ⟨arS, Es, pre0.trans (src_sync_arena hA hs sy h0).2.1,
      typed_of_accepted hA _ _ _ hs _ _ _ _ sy, envT, link⟩
  · exact ⟨arS, Es, pre0.trans preS, typed, envT, link⟩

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
  obtain ⟨arS, Es, pre, -, envT, link⟩ := vals_linked R gcG hA ht hy src
  have hn := prefix_getElem? pre hu
  have hd := link t l v (List.getElem?_eq_some_iff.mp hn).1 hvn
  have ha : (absArena arS)[t]? = some (absNode (.Val u)) := by
    simp only [absArena, List.getElem?_map, hn, Option.map_some]
  unfold denote at hd
  rw [ha] at hd
  simp only [absNode] at hd
  exact (lane t l v hvn).trans (envT.1 _ .Term v hty hd).1

/-- **BRANCH-FACTS**, at a branch event of an accepted path. -/
theorem branchFactsAt_of (gcG : GcGrows) {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {W : SegCalls} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {pw : BeamcProofs.CertCheck.PendPin.Rets} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (cc : Std.U32) (taken : Bool) (st2 : certcheck_mach.MState) :
    BranchFactsAt X entryCsr pin c W cm ma pw pi ci ar0 w0 σs σt y psT cc taken st2 := by
  intro cond ar1 st1 hs ar2 hbf fa Zn vn npin _ vof E ρ φ hc lt _ hE pn evn _ _ _ cv _ _ _
  obtain ⟨src, -, -, vnl, nf⟩ := vof
  obtain ⟨ea, tg, sz, est⟩ := BeamcProofs.CertCheck.Walk.branchFacts_shape hbf
  rw [ea] at fa
  have ss := (substS (Reads.ofState σt.m) hs).1
  have pre : y.1.nodes.val <+: ar1.nodes.val := ss.1.1.1
  have ht1 : st1.terms = y.2.1.terms := ss.1.2.2.2.2.2.2.2.1
  have hep1 : st1.epoch = y.2.1.epoch := ss.1.2.2.2.2.1
  have kept1 : FactsKept y.2.1 st1 := .of_eq (BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).1
  have kn : ViewFacts X.f Zn npin y.1 y.2.1 E.view := hE.2.known
  obtain ⟨m, hm, hw⟩ := hE.2.view
  rw [hE.2.epoch, ← hep1] at hm
  -- a word of the view is a word of the heap zone
  have zone : ∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn.heap a 8 := fun a x h => by
    refine ⟨?_, kn.1 a x h⟩
    have h1 := hw a x h
    unfold BeamcProofs.Sim.Memory.words at h1
    split at h1
    · rename_i al
      omega
    · cases h1
  refine ⟨fun k w h0 h => ?_, hc.region.ctx, fun b k w h0 h => ?_, fun b k w h0 h => ?_⟩
  · refine hc.region.stack k w h0 ?_
    rw [est] at h
    exact h
  · refine hc.region.alloc b k w h0 ?_
    rw [est] at h
    exact h
  -- the base's word represents a value of which the facts before the branch are true
  have hb : b ∈ y.2.1.terms.val := by
    have h1 := BeamcProofs.CertCheck.Region.contains_mem h.1
    rw [BeamcProofs.Ssa.deref_val, est] at h1
    rw [← ht1]
    exact h1
  have held : ∃ x, BeamcProofs.Sim.FullRepr E.view (ρ b.val) x ∧ ObjFacts y.2.1 b x := by
    rcases kn.2 b hb with ⟨u, hu, ty⟩ | ⟨-, w', x, hp, hr, ho⟩
    · have val : ∀ {a : BeamcCore.Opt.ssa_sym.sym.Arena}, a.nodes.val[b.val]? = some (.Val u) →
          ((wArena a)[b.val]?.any isValueNode) = true := fun h => by
        rw [BeamcProofs.CertCheck.Rebuild.w_plain h (by simp [decodeLeaf])]
        rfl
      have hv := val (prefix_getElem? pre hu)
      have live := cv b.val (.inl (.inr (.inr (.inr (.inr ⟨b, by rw [ht1]; exact hb, rfl⟩))))) ar1
        ⟨List.prefix_refl _, id⟩ fa.2.2.1 fa.2.2.2.1 fa.1 b.val .refl hv
      obtain ⟨l, v, hvn, hr⟩ := hc.pv.value b.val live hv
      rw [evn] at hvn
      obtain rfl := termLeaf_lane (Reads.ofState σt.m) gcG hA ht hy src vnl hu ty hvn
      exact ⟨v, hr, nf.val b v (val hu) hvn⟩
    · exact ⟨x, by rw [(pn _ _ hp).2]; exact hr, ho⟩
  obtain ⟨x, hr, ho⟩ := held
  exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region zone hr
    (branchFacts_obj hbf hc.pv lt hm hw (fun _ => hr) (ho.keep kept1)) h

end BeamcProofs.CertCheck.BranchFactsOf
