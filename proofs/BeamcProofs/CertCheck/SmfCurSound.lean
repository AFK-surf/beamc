import BeamcProofs.CertCheck.SmfSound
import BeamcProofs.CertCheck.CutWalk
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Refine.Resumable
import BeamcProofs.CertCheck.BranchFactsOf
import BeamcProofs.SsaSym.RawFlow

-- ===== SmfBridge.lean =====
/-!
# Bridges from `SmfSound` to `CutInv` / `StayRuns.smfFacts`

Three small lemmas connecting `SmfSound.maybe_advance_smf_sound` to the exact obligations of
`StayRuns.smfFacts`:

1. `justifies_grows` — `justifies` only extends the arena (via `wordGrow_justifies`).
2. `viewFacts_of_sound` — `ViewFacts` is preserved when `TagsSound` / `SizesSound` only add
   facts on `Node.Val` nodes (disjoint from `WordNode`).
3. `regionFacts_of_smf` — `RegionFacts` is preserved across `OnlyFactsChanged` given
   `NodeFacts` and `ViewFacts` on `st3` (via `HeapZoneOf.termWord_region`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SmfBridge

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction)
open BeamcProofs.Spec (FullVal)
open BeamcProofs.CertCheck.FactDefs (NodeFacts ObjFacts)
open BeamcProofs.CertCheck.CutWalk (ViewFacts WordNode)
open BeamcProofs.CertCheck.SrcMustFacts (OnlyFactsChanged TagsSound SizesSound)
open BeamcProofs.RouteB.Checker.MachInv (wArena)

/-- `justifies` only extends the arena by appending nodes. -/
theorem justifies_grows
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {d : BeamcCore.Opt.certfmt.Decision} {cond : Std.U32} {holds b : Bool}
    {w w' : Std.U64}
    (h : certcheck_mach.path_check.justifies ar ps px d cond holds w = ok (b, ar', w')) :
    ar.nodes.val <+: ar'.nodes.val :=
  (BeamcProofs.RouteB.Checker.JustifiesFrame.wordGrow_justifies
    BeamcProofs.RouteB.Checker.JustifiesFrame.gtw_derive_decision h).1.1

/-- `WordNode` (`.Fresh` or `.Load`) is disjoint from `Node.Val`. -/
theorem wordNode_ne_val {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {t : Nat} {ov : Std.U32}
    (hw : WordNode ar t) (hv : ar.nodes.val[t]? = some (.Val ov)) : False := by
  rcases hw with ⟨k, hk⟩ | ⟨a, e, ha⟩
  · rw [hv] at hk; cases hk
  · rw [hv] at ha; cases ha

/-- `TagsSound` / `SizesSound` preserve `ViewFacts`: newly added facts only attach to
`Node.Val` nodes, never to `WordNode`s (`.Fresh` / `.Load`). -/
theorem viewFacts_of_sound
    {f : SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st2 st3 : certcheck_mach.MState}
    {ev : Std.U32 → Option FullVal}
    {v : BeamcProofs.Sim.HeapView}
    (htm : st3.terms = st2.terms)
    (ht : TagsSound ar st2 ev st3.tags.val)
    (hz : SizesSound ar st2 ev st3.sizes.val)
    (hvf : ViewFacts f Zn npin ar st2 v) :
    ViewFacts f Zn npin ar st3 v := by
  refine ⟨hvf.1, fun t hm => ?_⟩
  rw [htm] at hm
  rcases hvf.2 t hm with hval | ⟨hwn, w, x, hpin, hrepr, hobj⟩
  · exact .inl hval
  · refine .inr ⟨hwn, w, x, hpin, hrepr, ⟨?_, ?_⟩⟩
    · intro e he heq
      subst heq
      rcases ht e he with h0 | ⟨_, ov, hnode, _⟩
      · exact hobj.1 e h0 rfl
      · exact (wordNode_ne_val hwn hnode).elim
    · intro e he heq
      subst heq
      rcases hz e he with h0 | ⟨_, _, ov, hnode, _⟩
      · exact hobj.2 e h0 rfl
      · exact (wordNode_ne_val hwn hnode).elim

/-- `OnlyFactsChanged` preserves `RegionFacts` once `NodeFacts` and `ViewFacts` hold on `st3`. -/
theorem regionFacts_of_smf
    {f : SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st2 st3 : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {E : BeamcProofs.SsaSym.W.WEnv} {ρ : Nat → BitVec 64}
    (hfm : OnlyFactsChanged st2 st3)
    (hnf3 : NodeFacts ar st3 vn)
    (hvf3 : ViewFacts f Zn npin ar st3 E.view)
    (hpv : BeamcProofs.RouteB.Checker.MachInv.PathVal (wArena ar) E ρ)
    (hvn : E.valNode = vn)
    (hcov : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar st2)
    (hpin : BeamcProofs.CertCheck.Walk.Pinned npin ar.nodes.val.length ρ)
    (hnoOvf : ar.overflow = false)
    (hsmall : ar.nodes.val.length ≤ 4294967295)
    (hwf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar))
    (hmem8 : ∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64)
    (hty : ∀ b u t v, b ∈ st2.terms.val → ar.nodes.val[b.val]? = some (.Val u) →
      f.val_types.val[u.val]? = some .Term → vn b.val = some (t, v) → t = .Term)
    (hreg2 : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2) :
    BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3 := by
  unfold OnlyFactsChanged at hfm
  have hzone : ∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn.heap a 8 :=
    fun a x hx => ⟨hmem8 a x hx, hvf3.1 a x hx⟩
  refine ⟨fun k w h0 h => hreg2.stack k w h0 (by rw [hfm] at h; exact h),
    hreg2.ctx,
    fun b k w h0 h => hreg2.alloc b k w h0 (by rw [hfm] at h; exact h),
    fun b k w h0 h => ?_,
    fun b k w h0 h => ?_⟩
  · have hb : b ∈ st3.terms.val := by
      have h1 := BeamcProofs.CertCheck.Region.contains_mem h.1
      rwa [BeamcProofs.Ssa.deref_val] at h1
    have hb2 : b ∈ st2.terms.val := by rw [hfm] at hb; exact hb
    have held : ∃ x, BeamcProofs.Sim.FullRepr E.view (ρ b.val) x ∧ ObjFacts st3 b x := by
      rcases hvf3.2 b hb with ⟨u, hu, hterm⟩ | ⟨hwn, w', x, hpw, hrepr, hobj⟩
      · have hval : ((wArena ar)[b.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
          simp [wArena, hu, BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
            BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
            BeamcProofs.SsaSym.W.ofExtracted,
            BeamcProofs.SsaSym.W.isValueNode]
        have hreach := hcov b.val (.inl (.inr (.inr (.inr (.inr ⟨b, hb2, rfl⟩))))) ar
          (BeamcProofs.CertCheck.AddSound.grows_refl ar) hnoOvf hsmall hwf
        have hlive : E.live b.val := hreach b.val .refl hval
        obtain ⟨t, x, hx, hfr⟩ := hpv.value b.val hlive hval
        have hvnx : vn b.val = some (t, x) := by rw [← hvn]; exact hx
        have ht_eq : t = .Term := hty b u t x hb2 hu hterm hvnx
        subst ht_eq
        exact ⟨x, hfr, hnf3.val b x hval hvnx⟩
      · obtain ⟨-, hρ⟩ := hpin b.val w' hpw
        rw [hρ]
        exact ⟨x, hrepr, hobj⟩
    obtain ⟨x, hr, ho⟩ := held
    exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region hzone hr ho h
  · have hce : certcheck_mach.cursor_region_of st3 b k w =
        certcheck_mach.cursor_region_of st2 b k w := by
      unfold certcheck_mach.cursor_region_of
      rw [hfm]
    rw [hce] at h
    exact hreg2.cursor b k w h0 h

end BeamcProofs.CertCheck.SmfBridge
-- ===== SmfCurSound.lean =====
/-!
# `SmfCur` alias-resolution soundness for `smf_take_branch`

Strengthens `SmfAt.smf_take_branch_loop1_spec` and `SmfAt.smf_take_branch_loop2_spec`
from elementwise membership to the exact `resolveAlias` function used by
`SrcMustFacts.PrefixSound`, and provides `smf_take_branch_sound_at` which only requires
`PrefixSound.At` for the concrete `init_aliases` built by `smf_take_branch`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfCurSound

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction ValId)
open BeamcProofs.Spec (FullVal)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.CertCheck.SrcMustFacts
  (TagsSound SizesSound PrefixSound src_must_facts_loop0_sound)
open BeamcProofs.CertCheck.SmfSound (node_orig_val_cases)

/-- Alias lookup matching `SrcMustFacts.PrefixSound`. -/
def resolveAlias (al : List (Std.U32 × Std.U32)) (u : Std.U32) : Std.U32 :=
  match al.reverse.find? (fun p => p.1 == u) with
  | some (_, ov) => ov
  | none => u

@[simp] theorem resolveAlias_nil (u : Std.U32) : resolveAlias [] u = u := rfl

theorem resolveAlias_append_singleton (al : List (Std.U32 × Std.U32)) (k v u : Std.U32) :
    resolveAlias (al ++ [(k, v)]) u = if k = u then v else resolveAlias al u := by
  unfold resolveAlias
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  by_cases h : k = u
  · subst h; simp
  · have hbeq : (k == u) = false := by
      simp [beq_iff_eq, h]
    simp [hbeq, h]

/-- Total specification of `node_orig_val`. -/
def nodeOrig (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (w : Std.U32) : Std.U32 :=
  if w = ssa_sym.sym.NONE then ssa_sym.sym.NONE
  else match ar.nodes.val[w.val]? with
    | some (.Val ov) => ov
    | _ => ssa_sym.sym.NONE

theorem node_orig_val_eq {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {w mapped : Std.U32}
    (h : certcheck_mach.path_check.node_orig_val ar w = ok mapped) :
    mapped = nodeOrig ar w := by
  unfold certcheck_mach.path_check.node_orig_val at h
  unfold nodeOrig
  rw [ite_eq_iff] at h; rcases h with ⟨hne, h⟩ | ⟨heq, h⟩
  · rw [if_neg (by simpa using hne)]
    rw [bind_eq_ok] at h; obtain ⟨n, hn, h⟩ := h
    have hn' := BeamcProofs.CertCheck.ArenaOk.get_ok hn
    rw [hn']
    cases n with
    | Val ov =>
      exact (Result.ok_injective h).symm
    | _ =>
      exact (Result.ok_injective h).symm
  · rw [if_pos (UScalar.eq_of_val_eq (by simpa using heq))]
    exact (Result.ok_injective h).symm

private theorem cast_usize_u32_val {i : Std.Usize} {u : Std.U32}
    (hbound : i.val < 2 ^ UScalarTy.U32.numBits)
    (h : lift (UScalar.cast .U32 i) = ok u) : u.val = i.val := by
  have := Result.ok_injective h
  rw [← this, UScalar.cast_val_eq .U32 i, Nat.mod_eq_of_lt hbound]

private theorem add1_usize {i j : Std.Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have e := UScalar.add_equiv i 1#usize
  rw [h] at e
  simpa using e.2.1

/-- After `smf_take_branch_loop1`, `resolveAlias al' u = nodeOrig ar v[u]` for every `u < v.len`. -/
theorem smf_take_branch_loop1_resolve
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {v : alloc.vec.Vec Std.U32}
    {al al' : alloc.vec.Vec (Std.U32 × Std.U32)} {ei : Std.Usize}
    (h0 : ∀ (u : Std.U32), u.val < ei.val →
      match v.val[u.val]? with
      | some w => resolveAlias al.val u = nodeOrig ar w
      | none => True)
    (hhi0 : ∀ (u : Std.U32), ei.val ≤ u.val → resolveAlias al.val u = u)
    (hlen : v.val.length ≤ ssa_sym.sym.NONE.val)
    (h : certcheck_mach.path_check.smf_take_branch_loop1 ar v al ei = ok al') :
    ∀ (u : Std.U32), u.val < v.val.length →
      ∀ w, v.val[u.val]? = some w → resolveAlias al'.val u = nodeOrig ar w := by
  unfold certcheck_mach.path_check.smf_take_branch_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.smf_take_branch_loop1.body ar v x.1 x.2)
    (fun x =>
      (∀ (u : Std.U32), u.val < x.2.val →
        match v.val[u.val]? with
        | some w => resolveAlias x.1.val u = nodeOrig ar w
        | none => True) ∧
      (∀ (u : Std.U32), x.2.val ≤ u.val → resolveAlias x.1.val u = u))
    (fun r => ∀ (u : Std.U32), u.val < v.val.length →
      ∀ w, v.val[u.val]? = some w → resolveAlias r.val u = nodeOrig ar w)
    ?_ ?_ (al, ei) al' ⟨h0, hhi0⟩ h
  · rintro ⟨a1, i1⟩ ⟨a2, i2⟩ ⟨hlo, hhi⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop1.body at step
    dsimp only at hlo hhi step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨hlt, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨w0, hw0_idx, step⟩ := step
      obtain ⟨hw0_lt, hw0_eq⟩ := vidx_ok _ _ _ hw0_idx
      rw [bind_eq_ok] at step; obtain ⟨mapped, hmap, step⟩ := step
      have hmap_eq : mapped = nodeOrig ar w0 := node_orig_val_eq hmap
      rw [bind_eq_ok] at step; obtain ⟨i1_32, hi1_32, step⟩ := step
      have hlt_v : i1.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
      have hi1_lt_max : i1.val < 2 ^ UScalarTy.U32.numBits :=
        lt_of_lt_of_le hlt_v (le_trans hlen (le_of_lt ssa_sym.sym.NONE.hBounds))
      have hi1_val : i1_32.val = i1.val := cast_usize_u32_val hi1_lt_max hi1_32
      rw [bind_eq_ok] at step; obtain ⟨a1', ha1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', hi2', step⟩ := step
      have hi2_val : i2'.val = i1.val + 1 := add1_usize hi2'
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at ha1'; rcases ha1' with ⟨hne, ha1'⟩ | ⟨heq, ha1'⟩
      · rw [bind_eq_ok] at ha1'; obtain ⟨i2_32, hi2_32, ha1'⟩ := ha1'
        have hi2_32_val : i2_32.val = i1.val := cast_usize_u32_val hi1_lt_max hi2_32
        have ha_eq : a1'.val = a1.val ++ [(i2_32, mapped)] :=
          BeamcProofs.CertCheck.WalkRecord.push_val ha1'
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · rw [ha_eq, resolveAlias_append_singleton]
          by_cases hku : i2_32 = u
          · subst hku
            simp only [if_true, hmap_eq]
            rw [hi2_32_val, List.getElem?_eq_getElem hw0_lt, ← hw0_eq]
          · rw [if_neg hku]
            have hune : u.val ≠ i1.val := fun e => hku (UScalar.eq_of_val_eq (by omega))
            exact hlo u (by omega)
        · rw [ha_eq, resolveAlias_append_singleton]
          have hku : i2_32 ≠ u := fun e => by
            have := congrArg UScalar.val e; omega
          rw [if_neg hku]
          exact hhi u (by omega)
      · have := Result.ok_injective ha1'; subst this
        refine ⟨fun u hu => ?_, fun u hu => hhi u (by omega)⟩
        by_cases hune : u.val = i1.val
        · have hu_eq : u = i1_32 := UScalar.eq_of_val_eq (by omega)
          have hm_eq : mapped = u := UScalar.eq_of_val_eq (by
            have := congrArg UScalar.val (UScalar.eq_of_val_eq (by simpa using heq))
            omega)
          rw [hune, List.getElem?_eq_getElem hw0_lt, ← hw0_eq]
          dsimp only
          rw [hhi u (by omega), ← hmap_eq, hm_eq]
        · exact hlo u (by omega)
    · nomatch Result.ok_injective step
  · rintro ⟨a1, i1⟩ r ⟨hlo, _⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop1.body at step
    dsimp only at hlo step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨hge, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      intro u hu w hw
      have hlen_le : v.val.length ≤ i1.val := by simpa [alloc.vec.Vec.len] using hge
      have := hlo u (by omega)
      simpa [hw] using this

/-- After `smf_take_branch_loop2`, `resolveAlias al' u = nodeOrig ar v'[u]` for every `u < v.len`. -/
theorem smf_take_branch_loop2_resolve
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v v' : alloc.vec.Vec Std.U32}
    {prm : alloc.vec.Vec ValId} {vals : alloc.vec.Vec Std.U32}
    {al al' : alloc.vec.Vec (Std.U32 × Std.U32)} {pi : Std.Usize}
    (h0 : ∀ (u : Std.U32), ∀ w, v.val[u.val]? = some w → resolveAlias al.val u = nodeOrig ar w)
    (h : certcheck_mach.path_check.smf_take_branch_loop2 ar v prm vals al pi = ok (v', al')) :
    v'.val.length = v.val.length ∧
    ∀ (u : Std.U32), ∀ w, v'.val[u.val]? = some w → resolveAlias al'.val u = nodeOrig ar w := by
  unfold certcheck_mach.path_check.smf_take_branch_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.smf_take_branch_loop2.body ar prm vals x.1 x.2.1 x.2.2)
    (fun x => x.1.val.length = v.val.length ∧
      ∀ (u : Std.U32), ∀ w, x.1.val[u.val]? = some w → resolveAlias x.2.1.val u = nodeOrig ar w)
    (fun r => r.1.val.length = v.val.length ∧
      ∀ (u : Std.U32), ∀ w, r.1.val[u.val]? = some w → resolveAlias r.2.val u = nodeOrig ar w)
    ?_ ?_ (v, al, pi) (v', al') ⟨rfl, h0⟩ h
  · rintro ⟨v1, a1, i1⟩ ⟨v2, a2, i2⟩ ⟨hlen1, hres1⟩ step
    unfold certcheck_mach.path_check.smf_take_branch_loop2.body at step
    dsimp only at hlen1 hres1 step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨w0, _, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨mapped, hmap, step⟩ := step
      have hmap_eq : mapped = nodeOrig ar w0 := node_orig_val_eq hmap
      rw [bind_eq_ok] at step; obtain ⟨vi, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨a1', ha1', step⟩ := step
      have ha_eq : a1'.val = a1.val ++ [(vi, mapped)] :=
        BeamcProofs.CertCheck.WalkRecord.push_val ha1'
      rw [bind_eq_ok] at step; obtain ⟨i1u, hi1u, step⟩ := step
      have hi1u_val : i1u.val = vi.val := by
        have := Result.ok_injective hi1u
        rw [← this]
        exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
      rw [bind_eq_ok] at step; obtain ⟨v1', hv1', step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i2', -, step⟩ := step
      have hr := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj hr
      rw [ite_eq_iff] at hv1'; rcases hv1' with ⟨_, hv1'⟩ | ⟨hge, hv1'⟩
      · rw [bind_eq_ok] at hv1'; obtain ⟨i3u, hi3u, hv1'⟩ := hv1'
        have hi3u_val : i3u.val = vi.val := by
          have := Result.ok_injective hi3u
          rw [← this]
          exact BeamcProofs.CertCheck.ArenaFactsOk.cast_u32_usize vi
        rw [bind_eq_ok] at hv1'; obtain ⟨⟨_, back⟩, hmut, hv1'⟩ := hv1'
        have hback := Result.ok_injective hv1'
        subst hback
        have hset : (back w0).val = v1.val.set i3u.val w0 :=
          (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).2.2 w0
        have hlt3 : i3u.val < v1.val.length :=
          (BeamcProofs.CertCheck.ArenaFactsOk.vec_index_mut_get hmut).1
        refine ⟨by rw [hset, List.length_set, hlen1], fun u w hu => ?_⟩
        rw [ha_eq, resolveAlias_append_singleton]
        rw [hset] at hu
        by_cases hku : vi = u
        · subst hku
          have hlt' : vi.val < v1.val.length := by omega
          rw [hi3u_val, List.getElem?_set_self hlt'] at hu
          have : w0 = w := Option.some.inj hu
          subst this; simp [hmap_eq]
        · rw [if_neg hku]
          have hne : i3u.val ≠ u.val := fun e => hku (UScalar.eq_of_val_eq (by omega))
          rw [List.getElem?_set_ne hne] at hu
          exact hres1 u w hu
      · have := Result.ok_injective hv1'; subst this
        refine ⟨hlen1, fun u w hu => ?_⟩
        rw [ha_eq, resolveAlias_append_singleton]
        have hku : vi ≠ u := fun e => by
          have hlt_u : u.val < v1.val.length := (List.getElem?_eq_some_iff.mp hu).1
          have hge_v : v1.val.length ≤ i1u.val := by simpa [alloc.vec.Vec.len] using hge
          have := congrArg UScalar.val e
          omega
        rw [if_neg hku]
        exact hres1 u w hu
    · nomatch Result.ok_injective step
  · rintro ⟨v1, a1, i1⟩ r hinv step
    unfold certcheck_mach.path_check.smf_take_branch_loop2.body at step
    dsimp only at hinv step ⊢
    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
    · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr; exact hinv

/-- Soundness of `smf_take_branch` requiring `PrefixSound.At` only on the concrete `init_aliases`
constructed by `smf_take_branch_loop1` and `smf_take_branch_loop2`. -/
theorem smf_take_branch_sound_at
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {st0 st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur}
    {next_blk : Std.Usize} {next_args : Slice ValId} {took : Bool}
    {ev : Std.U32 → Option FullVal}
    (ps : PrefixSound f ev)
    (htm : st.terms = st0.terms) (hraw : st.raw = st0.raw)
    (ht : TagsSound ar st0 ev st.tags.val)
    (hz : SizesSound ar st0 ev st.sizes.val)
    (hlen : smf.env.val.length ≤ ssa_sym.sym.NONE.val)
    (hbranch : ∀ (v : alloc.vec.Vec Std.U32) (vals : alloc.vec.Vec Std.U32)
        (ia : alloc.vec.Vec (Std.U32 × Std.U32)),
      v.val.length = smf.env.val.length →
      (∀ (u : Std.U32) w, v.val[u.val]? = some w → resolveAlias ia.val u = nodeOrig ar w) →
      (∀ (j : Nat) (w : Std.U32), vals.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
        ∃ u : ValId, next_args.val[j]? = some u ∧ smf.env.val[u.val]? = some w) →
      ps.At next_blk.val 0 ia.val)
    (h : certcheck_mach.path_check.smf_take_branch ar f pc st smf next_blk next_args =
      ok (took, ar', st', smf')) :
    ar' = ar ∧
    TagsSound ar st0 ev st'.tags.val ∧
    SizesSound ar st0 ev st'.sizes.val := by
  unfold certcheck_mach.path_check.smf_take_branch at h
  rw [bind_eq_ok] at h; obtain ⟨i, -, h⟩ := h
  dsimp only at h
  split at h
  · have hr := Result.ok_injective h
    obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
    exact ⟨rfl, ht, hz⟩
  · rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h
      obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
      exact ⟨rfl, ht, hz⟩
    · split at h
      · have hr := Result.ok_injective h
        obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
        exact ⟨rfl, ht, hz⟩
      · rw [bind_eq_ok] at h; obtain ⟨sb, -, h⟩ := h
        split at h
        · have hr := Result.ok_injective h
          obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
          exact ⟨rfl, ht, hz⟩
        · rw [bind_eq_ok] at h; obtain ⟨vals, hvals, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨ia0, hia0, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨⟨v, ia1⟩, hia1, h⟩ := h
          change (do
            let i7 ← smf.dec + 1#usize
            let i8 ← smf.bi + 1#usize
            let st1 ← certcheck_mach.path_check.src_must_facts_from ar f st next_blk ia1
            ok (true, ar, st1, { smf with bi := i8, idx := 0#usize, dec := i7, env := v })) = ok _ at h
          rw [bind_eq_ok] at h; obtain ⟨i7, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨st1, hsf, h⟩ := h
          have hr := Result.ok_injective h
          obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
          have hia0_res := smf_take_branch_loop1_resolve
            (fun u hu => absurd hu (by simp)) (fun u _ => rfl) hlen hia0
          have hia1_res := smf_take_branch_loop2_resolve
            (fun u w hw => hia0_res u (List.getElem?_eq_some_iff.mp hw).1 w hw) hia1
          have hvals_mem : ∀ (j : Nat) (w : Std.U32), vals.val[j]? = some w → w ≠ ssa_sym.sym.NONE →
              ∃ u : ValId, next_args.val[j]? = some u ∧ smf.env.val[u.val]? = some w :=
            BeamcProofs.CertCheck.SmfAt.smf_take_branch_loop0_spec
              (fun j w hj _ => by simp [alloc.vec.Vec.new] at hj) (by simp [alloc.vec.Vec.new]) hvals
          -- Use `PrefixSound.At` on the concrete `ia1`
          unfold certcheck_mach.path_check.src_must_facts_from at hsf
          have hs := src_must_facts_loop0_sound ps htm hraw ht hz
            (fun _ => hbranch v vals ia1 hia1_res.1 hia1_res.2 hvals_mem) hsf
          exact ⟨rfl, hs.1, hs.2⟩

/-- `TagsSound` / `SizesSound` preserve `NodeFacts` when `ev` agrees with `vn` on `st2.terms`. -/
theorem nodeFacts_of_sound
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 st3 : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {ev : Std.U32 → Option FullVal}
    (hagree : ∀ (w ov : Std.U32) (v : FullVal),
      w ∈ st2.terms.val → ar.nodes.val[w.val]? = some (.Val ov) →
      vn w.val = some (.Term, v) → ev ov = some v)
    (ht : TagsSound ar st2 ev st3.tags.val)
    (hz : SizesSound ar st2 ev st3.sizes.val)
    (hnf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st2 vn) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar st3 vn := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun t v hv hvn => ⟨?_, ?_⟩⟩
  · rcases ht e he with h0 | ⟨_, ov, hn, -⟩
    · exact hnf.tagsIn e h0
    · exact (List.getElem?_eq_some_iff.mp hn).1
  · rcases hz e he with h0 | ⟨_, _, ov, hn, -⟩
    · exact hnf.sizesIn e h0
    · exact (List.getElem?_eq_some_iff.mp hn).1
  · rcases hz e he with h0 | ⟨hpos, _⟩
    · exact hnf.sizesPos e h0
    · exact hpos
  · intro e he heq; subst heq
    rcases ht e he with h0 | ⟨hmem, ov, hn, _, _, hptag⟩
    · exact (hnf.val e.1 v hv hvn).1 e h0 rfl
    · exact (hptag v (hagree e.1 ov v hmem hn hvn)).2
  · intro e he heq; subst heq
    rcases hz e he with h0 | ⟨_, hmem, ov, hn, _, _, hsz⟩
    · exact (hnf.val e.1 v hv hvn).2 e h0 rfl
    · exact hsz v (hagree e.1 ov v hmem hn hvn)

/-- Combined `StayRuns.smfFacts` postcondition from `TagsSound` and `SizesSound`. -/
theorem smfFacts_of_sound
    {f : SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 st3 : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {ev : Std.U32 → Option FullVal}
    (htm : st3.terms = st2.terms)
    (hfm : BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged st2 st3)
    (hagree : ∀ (w ov : Std.U32) (v : FullVal),
      w ∈ st2.terms.val → ar.nodes.val[w.val]? = some (.Val ov) →
      vn w.val = some (.Term, v) → ev ov = some v)
    (hnoOvf : ar.overflow = false)
    (hsmall : ar.nodes.val.length ≤ 4294967295)
    (hwf : BeamcProofs.SsaSym.W.Arena.WF (BeamcProofs.RouteB.Checker.MachInv.wArena ar))
    (hty : ∀ b u t v, b ∈ st2.terms.val → ar.nodes.val[b.val]? = some (.Val u) →
      f.val_types.val[u.val]? = some .Term → vn b.val = some (t, v) → t = .Term)
    (ht : TagsSound ar st2 ev st3.tags.val)
    (hz : SizesSound ar st2 ev st3.sizes.val)
    (hnf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st2 vn) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar st3 vn ∧
      (∀ v, BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st2 v →
        BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st3 v) ∧
      (∀ E ρ,
        BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena ar) E ρ →
        E.valNode = vn →
        BeamcProofs.CertCheck.Walk.Pinned npin ar.nodes.val.length ρ →
        BeamcProofs.CertCheck.LiveWalk.Cov E.live ar st2 →
        BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st2 E.view →
        (∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2 →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3) := by
  have hnf3 := nodeFacts_of_sound hagree ht hz hnf
  refine ⟨hnf3, fun v hvf => BeamcProofs.CertCheck.SmfBridge.viewFacts_of_sound htm ht hz hvf,
    fun E ρ hpv hvn hpin hcov hvf hmem8 hreg2 => ?_⟩
  have hvf3 := BeamcProofs.CertCheck.SmfBridge.viewFacts_of_sound htm ht hz hvf
  exact BeamcProofs.CertCheck.SmfBridge.regionFacts_of_smf
    hfm hnf3 hvf3 hpv hvn hcov hpin hnoOvf hsmall hwf hmem8 hty hreg2

end BeamcProofs.CertCheck.SmfCurSound

-- ===== SmfEnvSound.lean =====
/-!
# `SmfCur` environment invariants across `smf_cur_init` and `maybe_advance_smf`

Tracks the exact arena-bound and `nodeOrig` stability invariants of `SmfCur.env`:
1. `smf_cur_init` puts only nodes from `st.terms` with `ar.nodes[w] = .Val u` into `env`.
2. `maybe_advance_smf` clears any `env` entry pointing at or past `ar.nodes.len` back to `NONE`,
   so every non-`NONE` entry remains in bounds of `ar` and keeps its `nodeOrig`.
3. Non-branch events leave `(st, smf, work)` unchanged.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SmfEnvSound

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction ValId)
open BeamcProofs.Spec (FullVal)
open BeamcProofs.CertCheck.SmfCurSound (nodeOrig resolveAlias)
open BeamcProofs.CertCheck.SmfAt (smf_cur_init_spec maybe_advance_smf_loop_spec)
open BeamcProofs.CertCheck.SrcMustFacts (TagsSound SizesSound OnlyFactsChanged)
open BeamcProofs.Ssa (bind_eq_ok)

private theorem bind_ok_4 {α β γ δ ε} {x : Result (α × β × γ × δ)}
    {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c, d⟩, hx, h⟩ := h; exact ⟨a, b, c, d, hx, h⟩

/-- `nodeOrig` is invariant under arena prefix extension for in-bounds node IDs. -/
theorem nodeOrig_of_prefix {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {w : Std.U32}
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (hbound : w.val < ar.nodes.val.length) :
    nodeOrig ar' w = nodeOrig ar w := by
  unfold nodeOrig
  by_cases hw : w = ssa_sym.sym.NONE
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    have hlt : ar.nodes.val[w.val]? = ar'.nodes.val[w.val]? := by
      have ⟨t, ht⟩ := hpre
      rw [← ht, List.getElem?_append_left hbound]
    rw [hlt]

/-- Non-branch events leave `MState`, `SmfCur`, and `work` untouched in `maybe_advance_smf`. -/
theorem maybe_advance_smf_nonbranch
    {code : Std.U8}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur} {work work' : Std.U64}
    (h : certcheck_mach.path_check.maybe_advance_smf code false ar f pc px ps st smf work =
      ok (st', smf', work')) :
    st' = st ∧ smf' = smf ∧ work' = work := by
  unfold certcheck_mach.path_check.maybe_advance_smf at h
  rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hr := Result.ok_injective h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hr
    exact ⟨rfl, rfl, rfl⟩
  · have hr := Result.ok_injective h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hr
    exact ⟨rfl, rfl, rfl⟩

/-- `smfStep` on any event where `is_branch_event ev = ok false` leaves `st` unchanged. -/
theorem smfStep_nonbranch
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P}
    {st st' : certcheck_mach.MState}
    {ev : certcheck_mach.Ev}
    {q q' : BeamcProofs.CertCheck.CutWalk.SmfState}
    (hnb : certcheck_mach.path_check.is_branch_event ev = ok false)
    (h : BeamcProofs.CertCheck.CutWalk.smfStep cfg ar ps st ev q st' q') :
    st' = st ∧ q'.1 = q.1 := by
  obtain ⟨isb, w1, hisb, -, hma⟩ := h
  obtain rfl := Result.ok_injective (hisb.symm.trans hnb)
  obtain ⟨hs, hsm, -⟩ := maybe_advance_smf_nonbranch hma
  exact ⟨hs, hsm⟩

/-- Every non-`NONE` entry in `smf.env` points to a node strictly below `ar.nodes.len`. -/
def EnvInArena (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (smf : certcheck_mach.path_check.SmfCur) : Prop :=
  ∀ (u : Nat) (w : Std.U32), smf.env.val[u]? = some w → w ≠ ssa_sym.sym.NONE →
    w.val < ar.nodes.val.length

/-- `smf_cur_init` satisfies `EnvInArena` whenever every term node in `st.terms` is in `ar`. -/
theorem smf_cur_init_envInArena
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction} {st : certcheck_mach.MState}
    {start_blk : Std.Usize} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {smf : certcheck_mach.path_check.SmfCur}
    (hterms : ∀ w ∈ st.terms.val, w.val < ar.nodes.val.length)
    (h : certcheck_mach.path_check.smf_cur_init ar f st start_blk pc = ok smf) :
    EnvInArena ar smf := by
  intro u w hw hwne
  have ⟨hmem, _⟩ := smf_cur_init_spec h u w hw hwne
  exact hterms w hmem

/-- `EnvInArena` is preserved when `ar` grows by prefix. -/
theorem EnvInArena.mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {smf : certcheck_mach.path_check.SmfCur}
    (hpre : ar.nodes.val <+: ar'.nodes.val)
    (h : EnvInArena ar smf) : EnvInArena ar' smf := by
  intro u w hw hwne
  exact lt_of_lt_of_le (h u w hw hwne) hpre.length_le

/-- `maybe_advance_smf` always preserves `EnvInArena ar` (its cleanup loop drops all entries `>= ar.nodes.len`). -/
theorem maybe_advance_smf_envInArena
    {code : Std.U8} {is_branch_ev : Bool}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur} {work work' : Std.U64}
    (h0 : EnvInArena ar smf)
    (h : certcheck_mach.path_check.maybe_advance_smf code is_branch_ev ar f pc px ps st smf work =
      ok (st', smf', work')) :
    EnvInArena ar smf' := by
  unfold certcheck_mach.path_check.maybe_advance_smf at h
  rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · have hr := Result.ok_injective h
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact h0
      · rw [bind_eq_ok] at h; obtain ⟨ar_smf, -, h⟩ := h
        obtain ⟨ar1, st1, smf1, w1, -, h⟩ := bind_ok_4 h
        rw [bind_eq_ok] at h; obtain ⟨⟨bi, idx, dec, dn, env'⟩, hlp, h⟩ := h
        have hr := Result.ok_injective h
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr
        intro u w hw hwne
        have ⟨_, _, _, _, hspec⟩ := maybe_advance_smf_loop_spec hlp
        exact (hspec u w hw hwne).2
    · have hr := Result.ok_injective h
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact h0
  · have hr := Result.ok_injective h
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact h0

/-- `smfStep` preserves `EnvInArena` across arena growth. -/
theorem smfStep_envInArena
    {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P}
    {st st' : certcheck_mach.MState}
    {ev : certcheck_mach.Ev}
    {q q' : BeamcProofs.CertCheck.CutWalk.SmfState}
    (h0 : EnvInArena ar q.1)
    (h : BeamcProofs.CertCheck.CutWalk.smfStep cfg ar ps st ev q st' q')
    (hpre : ar.nodes.val <+: ar'.nodes.val) :
    EnvInArena ar' q'.1 := by
  obtain ⟨_, _, -, -, hma⟩ := h
  exact (maybe_advance_smf_envInArena h0 hma).mono hpre

/-- `maybe_advance_smf` on a non-branch event trivially satisfies `StayRuns.smfFacts`. -/
theorem smfFacts_nonbranch
    {f : SsaFunction} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {npin : Nat → Option (BitVec 64)}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 st3 : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    (heq : st3 = st2)
    (hnf : BeamcProofs.CertCheck.FactDefs.NodeFacts ar st2 vn) :
    BeamcProofs.CertCheck.FactDefs.NodeFacts ar st3 vn ∧
      (∀ v, BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st2 v →
        BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st3 v) ∧
      (∀ E ρ,
        BeamcProofs.RouteB.Checker.MachInv.PathVal (BeamcProofs.RouteB.Checker.MachInv.wArena ar) E ρ →
        E.valNode = vn →
        BeamcProofs.CertCheck.Walk.Pinned npin ar.nodes.val.length ρ →
        BeamcProofs.CertCheck.LiveWalk.Cov E.live ar st2 →
        BeamcProofs.CertCheck.CutWalk.ViewFacts f Zn npin ar st2 E.view →
        (∀ a x, E.view.stable a = some x → a + 8 ≤ 2 ^ 64) →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st2 →
        BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ st3) := by
  subst heq
  exact ⟨hnf, fun _ h => h, fun _ _ _ _ _ _ _ _ h => h⟩

end BeamcProofs.CertCheck.SmfEnvSound

-- ===== SmfPrefixSound.lean =====
/-!
# `PrefixSound` from `FullSsa` + `SafeFrom`

Instantiates `SrcMustFacts.PrefixSound f entryVal` for any lowered SSA function
starting from a `SafeFrom (FullSsa.step runtime p)` state `σ`:
- `TupleGet` / `ConsHead` / `ConsTail` prove the tuple arity / cons shape because
  `FullPrim` returns `.malformed` (hence `FullSsa.step = .stuck`) otherwise.
- `RedsCheck` / `HeapCheck` / `Line` advance to `idx + 1` with unchanged registers.
- Pure-def instructions (`Const*`, `BoxI64`, `MakeTuple`, `MakeCons`) advance to
  `idx + 1`, shadowing `dst` with `NONE`.
- Unconditional `Jump` transfers to `(target, 0)` and propagates the entry-value
  aliases to `target`'s params.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SmfPrefixSound

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa (SsaFunction SsaBlock SsaInstr ValId)
open BeamcProofs.Spec
open BeamcProofs.Spec.FullMachine (State RegFile)
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
  (slot slot_injective operand blockPc instr edge Link)
open BeamcProofs.Opt.FullPassSound (StepFn Segment)
open BeamcProofs.Top (SafeFrom resumeStep)
open BeamcProofs.CertCheck.SrcMustFacts (PrefixSound)
open BeamcProofs.CertCheck.SmfCurSound (resolveAlias resolveAlias_append_singleton)

/-- `List.mapM` returning `some` preserves length and relates entries pointwise. -/
private theorem list_mapM_some_spec {α β} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ j, j < xs.length →
      ∃ x y, xs[j]? = some x ∧ ys[j]? = some y ∧ f x = some y := by
  induction xs generalizing ys with
  | nil => simp only [List.mapM_nil, Pure.pure, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | cons x rest ih =>
    simp only [List.mapM_cons, Bind.bind, Option.bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      simp only [hx] at h
      cases hrest : rest.mapM f with
      | none => simp [hrest] at h
      | some ys' =>
        simp only [hrest, Pure.pure, Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hget⟩ := ih hrest
        refine ⟨by simp [hlen], fun j hj => ?_⟩
        cases j with
        | zero => exact ⟨x, y, rfl, rfl, hx⟩
        | succ k =>
          simp only [List.getElem?_cons_succ]
          exact hget k (by simpa using hj)

/-- Stepping once from a `SafeFrom` state preserves `SafeFrom`. -/
theorem safeFrom_step {S : Type} {step : StepFn S}
    {s s' : S} {tr : Trace}
    (hsafe : SafeFrom step s)
    (hstep : step s = .next tr s') :
    SafeFrom step s' := by
  intro n tr2 s2 hseg
  exact hsafe (n + 1) (tr ++ tr2) s2 (Segment.cons (by simp [resumeStep, hstep]) hseg)

/-- Agreement of `σ.frame.regs` with `entryVal ∘ resolveAlias aliases` at `(blk, idx)`. -/
def PrefixAt {World : Type} (runtime : Runtime World) (p : Program)
    (m : Nat) (f : SsaFunction) (base : Nat) (entry : List ValId)
    (entryVal : Std.U32 → Option FullVal)
    (blk idx : Nat) (aliases : List (Std.U32 × Std.U32)) : Prop :=
  ∃ (σ : State World),
    σ.currentModule = m ∧
    (∀ b, f.blocks.val[blk]? = some b →
      σ.frame.point.pc = blockPc f base blk + min idx b.instrs.val.length) ∧
    (∀ (u ov : Std.U32), resolveAlias aliases u = ov → ov ≠ ssa_sym.sym.NONE →
      ¬ BeamcProofs.SsaSym.Ext.RawId f u →
      ∀ v, entryVal ov = some v → σ.frame.regs (slot entry u) = some v) ∧
    SafeFrom (FullSsa.step runtime p) σ

/-- Updating a single register `dst` preserves `PrefixAt` when `dst` is shadowed by `NONE`. -/
private theorem regs_agree_shadow {f : SsaFunction} {entry : List ValId}
    {entryVal : Std.U32 → Option FullVal}
    {regs : RegFile} {aliases : List (Std.U32 × Std.U32)}
    {dst : ValId} {val : FullVal}
    (hagree : ∀ (u ov : Std.U32), resolveAlias aliases u = ov → ov ≠ ssa_sym.sym.NONE →
      ¬ BeamcProofs.SsaSym.Ext.RawId f u →
      ∀ v, entryVal ov = some v → regs (slot entry u) = some v) :
    ∀ (u ov : Std.U32), resolveAlias (aliases ++ [(dst, ssa_sym.sym.NONE)]) u = ov →
      ov ≠ ssa_sym.sym.NONE → ¬ BeamcProofs.SsaSym.Ext.RawId f u →
      ∀ v, entryVal ov = some v →
      (regs.write (slot entry dst) val) (slot entry u) = some v := by
  intro u ov hres hne hnr v hv
  rw [resolveAlias_append_singleton] at hres
  by_cases heq : dst = u
  · subst heq
    rw [if_pos rfl] at hres
    exact absurd hres.symm hne
  · rw [if_neg heq] at hres
    have hslot : slot entry dst ≠ slot entry u := fun h => heq (slot_injective entry h)
    simpa [RegFile.write, hslot] using hagree u ov hres hne hnr v hv

/-- A non-stuck single-destination `operation` with `failBlock = none` steps to `idx + 1`
and shadows `dst` with `NONE`. -/
private theorem step_operation_shadow {World : Type} {runtime : Runtime World} {p : Program}
    {m : Nat} {f : SsaFunction} {base blk idx : Nat} {entry : List ValId}
    {b : SsaBlock}
    {entryVal : Std.U32 → Option FullVal}
    {aliases : List (Std.U32 × Std.U32)}
    {σ : State World}
    {op : Prim} {dst : ValId} {args : List Operand}
    (hb : f.blocks.val[blk]? = some b)
    (hlt : idx < b.instrs.val.length)
    (hmod : σ.currentModule = m)
    (hpc : σ.frame.point.pc = blockPc f base blk + idx)
    (hagree : ∀ (u ov : Std.U32), resolveAlias aliases u = ov → ov ≠ ssa_sym.sym.NONE →
      ¬ BeamcProofs.SsaSym.Ext.RawId f u →
      ∀ v, entryVal ov = some v → σ.frame.regs (slot entry u) = some v)
    (hsafe : SafeFrom (FullSsa.step runtime p) σ)
    (hblk : (p.blocks m)[blockPc f base blk + idx]? =
      some (.prim ⟨op, args, [slot entry dst], none⟩))
    (hno_fail : ∀ argVals proc' exc tr,
      op.eval runtime m σ.process argVals ≠ .failed exc proc' tr) :
    PrefixAt runtime p m f base entry entryVal blk (idx + 1)
      (aliases ++ [(dst, ssa_sym.sym.NONE)]) := by
  have hns := hsafe 0 [] σ (Segment.nil _)
  unfold FullSsa.step at hns
  rw [hmod, hpc, hblk] at hns
  simp only [FullSsa.exec, FullSsa.execPrim] at hns
  cases hargs : args.mapM (Operand.read σ.frame.regs) with
  | none => simp [hargs] at hns
  | some argVals =>
    simp only [hargs] at hns
    cases hev : op.eval runtime σ.currentModule σ.process argVals with
    | malformed => simp [hev] at hns
    | failed exc proc' tr =>
      rw [hmod] at hev
      exact absurd hev (hno_fail argVals proc' exc tr)
    | values defs proc' tr =>
      simp only [hev] at hns
      cases hbind : bindResults σ.frame.regs [slot entry dst] defs with
      | none => simp [hbind] at hns
      | some regs' =>
        cases defs with
        | nil => simp [bindResults] at hbind
        | cons v rest =>
          cases rest with
          | cons _ _ => simp [bindResults] at hbind
          | nil =>
            simp only [bindResults] at hbind
            refine ⟨({ σ with process := proc' }.advance.withRegs (σ.frame.regs.write (slot entry dst) v)),
              hmod, fun b' hb' => by
                obtain rfl := Option.some.inj (hb.symm.trans hb')
                have hmin : min (idx + 1) b.instrs.val.length = idx + 1 := Nat.min_eq_left (by omega)
                simp [State.advance, State.atPc, State.withRegs, hpc, Nat.add_assoc, hmin],
              regs_agree_shadow hagree,
              safeFrom_step (tr := tr) hsafe (by
                unfold FullSsa.step; rw [hmod, hpc, hblk]
                simp [FullSsa.exec, FullSsa.execPrim, hargs, hev, bindResults])⟩

/-- `PrefixAt` after folding `params.zip args` writes into `regs`. -/
private theorem foldl_write_agree {f : SsaFunction} {entry : List ValId}
    {entryVal : Std.U32 → Option FullVal}
    {regs0 regs : RegFile}
    {aliases0 aliases added : List (Std.U32 × Std.U32)}
    {pairs : List (ValId × ValId)}
    {vals : List (Nat × FullVal)}
    (hagree0 : ∀ (u ov : Std.U32), resolveAlias aliases0 u = ov → ov ≠ ssa_sym.sym.NONE →
      ¬ BeamcProofs.SsaSym.Ext.RawId f u →
      ∀ v, entryVal ov = some v → regs0 (slot entry u) = some v)
    (hagree : ∀ (u ov : Std.U32), resolveAlias aliases u = ov → ov ≠ ssa_sym.sym.NONE →
      ¬ BeamcProofs.SsaSym.Ext.RawId f u →
      ∀ v, entryVal ov = some v → regs (slot entry u) = some v)
    (hlen_p : pairs.length = added.length)
    (hlen_v : pairs.length = vals.length)
    (hpair : ∀ j, j < pairs.length →
      ∃ pk av w, pairs[j]? = some (pk, av) ∧
        vals[j]? = some (slot entry pk, w) ∧
        added[j]? = some (pk, resolveAlias aliases0 av) ∧
        (¬ BeamcProofs.SsaSym.Ext.RawId f pk → ¬ BeamcProofs.SsaSym.Ext.RawId f av) ∧
        regs0 (slot entry av) = some w) :
    ∀ (u ov : Std.U32), resolveAlias (aliases ++ added) u = ov → ov ≠ ssa_sym.sym.NONE →
      ¬ BeamcProofs.SsaSym.Ext.RawId f u →
      ∀ v, entryVal ov = some v →
      (vals.foldl (fun r (d, w) => r.write d w) regs) (slot entry u) = some v := by
  induction added generalizing aliases pairs vals regs with
  | nil =>
    intro u ov hres hne hnr v hv
    have hvl : vals = [] := List.eq_nil_of_length_eq_zero (by
      have hp : pairs.length = 0 := by simpa using hlen_p
      exact hlen_v.symm.trans hp)
    subst hvl
    simpa using hagree u ov (by simpa using hres) hne hnr v hv
  | cons a rest ih =>
    cases pairs with
    | nil => simp at hlen_p
    | cons p prest =>
      cases vals with
      | nil => simp at hlen_v
      | cons vw vrest =>
        obtain ⟨pk, av, w, hp0, hv0, ha0, hnr0, hreg_av⟩ := hpair 0 (by simp)
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp0 hv0 ha0
        subst hp0; subst hv0; subst ha0
        intro u ov hres hne hnr v hv
        have hstep : ∀ (u' ov' : Std.U32),
            resolveAlias (aliases ++ [(pk, resolveAlias aliases0 av)]) u' = ov' →
            ov' ≠ ssa_sym.sym.NONE → ¬ BeamcProofs.SsaSym.Ext.RawId f u' →
            ∀ v', entryVal ov' = some v' →
            (regs.write (slot entry pk) w) (slot entry u') = some v' := by
          intro u' ov' hres' hne' hnr' v' hv'
          rw [resolveAlias_append_singleton] at hres'
          by_cases hku : pk = u'
          · subst hku
            simp only [ite_true] at hres'
            subst hres'
            have hreg_eq := hagree0 av (resolveAlias aliases0 av) rfl hne' (hnr0 hnr') v' hv'
            have hw : w = v' := Option.some.inj (hreg_av.symm.trans hreg_eq)
            subst hw
            simp [RegFile.write]
          · simp only [hku, ite_false] at hres'
            have hslot : slot entry pk ≠ slot entry u' := fun h => hku (slot_injective entry h)
            simpa [RegFile.write, hslot] using hagree u' ov' hres' hne' hnr' v' hv'
        have hres_eq : aliases ++ ((pk, resolveAlias aliases0 av) :: rest) =
            (aliases ++ [(pk, resolveAlias aliases0 av)]) ++ rest := by
          simp [List.append_assoc]
        rw [hres_eq] at hres
        exact ih hstep (by simpa using hlen_p) (by simpa using hlen_v)
          (fun j hj => by
            obtain ⟨pk', av', w', h1, h2, h3, h4, h5⟩ := hpair (j + 1) (by simp; omega)
            simp only [List.getElem?_cons_succ] at h1 h2 h3
            exact ⟨pk', av', w', h1, h2, h3, h4, h5⟩)
          u ov hres hne hnr v hv

/-- Lowered `TupleGet` / `ConsHead` / `ConsTail` / `RedsCheck` / `HeapCheck` / `Line` /
`Const*` / `BoxI64` / `MakeTuple` / `MakeCons` / `Jump` form a `PrefixSound` contract. -/
def prefixSound_of_safe {World : Type} (runtime : Runtime World) (p : Program)
    (m : Nat) (f : SsaFunction) (base : Nat) (entry : List ValId)
    (link : Link)
    (entryVal : Std.U32 → Option FullVal)
    (hraw_f : BeamcProofs.SsaSym.Ext.RawFlow f)
    (hnone : entryVal ssa_sym.sym.NONE = none)
    (hcode : ∀ blk idx (b : SsaBlock) (ins : SsaInstr),
      f.blocks.val[blk]? = some b →
      b.instrs.val[idx]? = some ins →
      match ins with
      | .TupleGet .. | .ConsHead .. | .ConsTail ..
      | .RedsCheck .. | .HeapCheck .. | .Line ..
      | .ConstSmall .. | .ConstAtom .. | .ConstNil .. | .ConstFloatBits ..
      | .ConstLiteral .. | .BoxI64 .. | .MakeTuple .. =>
        ∃ b', instr f base entry ins link = some b' ∧
          (p.blocks m)[blockPc f base blk + idx]? = some b'
      | .MakeCons d hd tl =>
        (p.blocks m)[blockPc f base blk + idx]? =
          some (.ext (.primitive .makeCons [operand entry hd, operand entry tl] [slot entry d] none))
      | _ => True)
    (hterm : ∀ blk (b : SsaBlock) target args,
      f.blocks.val[blk]? = some b →
      b.term = .Jump target args →
      ∃ e, edge f base entry target args.val = some e ∧
        (p.blocks m)[blockPc f base blk + b.instrs.val.length]? =
          some (.control (.condBr (.constant (.bool true)) e e))) :
    PrefixSound f entryVal where
  At := PrefixAt runtime p m f base entry entryVal
  tupleGet := by
    intro blk idx b dst tuple tidx aliases ov hb hins hat hres
    obtain ⟨σ, hmod, hpc_all, hagree, hsafe⟩ := hat
    have hlt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
    have hpc : σ.frame.point.pc = blockPc f base blk + idx := by
      have := hpc_all b hb; rwa [Nat.min_eq_left (by omega)] at this
    obtain ⟨b', hb', hblk⟩ := hcode blk idx b (.TupleGet dst tuple tidx) hb hins
    have hb'_eq : b' = .prim ⟨.tupleGet tidx.val, [operand entry tuple], [slot entry dst], none⟩ := by
      simp only [instr, Option.some.injEq] at hb'; exact hb'.symm
    subst hb'_eq
    have hns := hsafe 0 [] σ (Segment.nil _)
    unfold FullSsa.step at hns
    rw [hmod, hpc, hblk] at hns
    simp only [FullSsa.exec, FullSsa.execPrim, List.mapM_cons, List.mapM_nil,
      operand, Operand.read] at hns
    constructor
    · intro v hv
      have hres' : resolveAlias aliases tuple = ov := by
        unfold resolveAlias; cases hf : aliases.reverse.find? (fun p => p.1 == tuple) <;> simp [hf] at hres ⊢
        · exact hres.symm
        · exact hres.symm
      by_cases hov : ov = ssa_sym.sym.NONE
      · subst hov; simp [hnone] at hv
      · have hnr : ¬ BeamcProofs.SsaSym.Ext.RawId f tuple :=
          hraw_f.row b (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hins)
            (fun _ _ _ h => by cases h) tuple
            (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])
        have hreg := hagree tuple ov hres' hov hnr v hv
        simp only [hreg, Bind.bind, Option.bind, Pure.pure, Option.pure_def] at hns
        cases v <;> simp only [Prim.eval] at hns
        case tuple es =>
          cases hes : es[tidx.val]? with
          | none => simp [hes] at hns
          | some elem =>
            exact ⟨es, rfl, (List.getElem?_eq_some_iff.mp hes).1⟩
        all_goals exact absurd rfl hns
    · exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
        intro argVals proc' exc tr
        cases argVals with
        | nil => simp [Prim.eval]
        | cons v rest =>
          cases rest with
          | cons _ _ => simp [Prim.eval]
          | nil =>
            cases v <;> simp [Prim.eval]
            case tuple es =>
              cases es[tidx.val]? <;> simp)
  consHead := by
    intro blk idx b dst list aliases ov hb hins hat hres
    obtain ⟨σ, hmod, hpc_all, hagree, hsafe⟩ := hat
    have hlt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
    have hpc : σ.frame.point.pc = blockPc f base blk + idx := by
      have := hpc_all b hb; rwa [Nat.min_eq_left (by omega)] at this
    obtain ⟨b', hb', hblk⟩ := hcode blk idx b (.ConsHead dst list) hb hins
    have hb'_eq : b' = .prim ⟨.consHead, [operand entry list], [slot entry dst], none⟩ := by
      simp only [instr, Option.some.injEq] at hb'; exact hb'.symm
    subst hb'_eq
    have hns := hsafe 0 [] σ (Segment.nil _)
    unfold FullSsa.step at hns
    rw [hmod, hpc, hblk] at hns
    simp only [FullSsa.exec, FullSsa.execPrim, List.mapM_cons, List.mapM_nil,
      operand, Operand.read] at hns
    constructor
    · intro v hv
      have hres' : resolveAlias aliases list = ov := by
        unfold resolveAlias; cases hf : aliases.reverse.find? (fun p => p.1 == list) <;> simp [hf] at hres ⊢
        · exact hres.symm
        · exact hres.symm
      by_cases hov : ov = ssa_sym.sym.NONE
      · subst hov; simp [hnone] at hv
      · have hnr : ¬ BeamcProofs.SsaSym.Ext.RawId f list :=
          hraw_f.row b (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hins)
            (fun _ _ _ h => by cases h) list
            (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])
        have hreg := hagree list ov hres' hov hnr v hv
        simp only [hreg, Bind.bind, Option.bind, Pure.pure, Option.pure_def] at hns
        cases v <;> simp only [Prim.eval] at hns
        case cons hd tl => exact ⟨hd, tl, rfl⟩
        all_goals exact absurd rfl hns
    · exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
        intro argVals proc' exc tr
        cases argVals with
        | nil => simp [Prim.eval]
        | cons v rest =>
          cases rest with
          | cons _ _ => simp [Prim.eval]
          | nil => cases v <;> simp [Prim.eval])
  consTail := by
    intro blk idx b dst list aliases ov hb hins hat hres
    obtain ⟨σ, hmod, hpc_all, hagree, hsafe⟩ := hat
    have hlt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
    have hpc : σ.frame.point.pc = blockPc f base blk + idx := by
      have := hpc_all b hb; rwa [Nat.min_eq_left (by omega)] at this
    obtain ⟨b', hb', hblk⟩ := hcode blk idx b (.ConsTail dst list) hb hins
    have hb'_eq : b' = .prim ⟨.consTail, [operand entry list], [slot entry dst], none⟩ := by
      simp only [instr, Option.some.injEq] at hb'; exact hb'.symm
    subst hb'_eq
    have hns := hsafe 0 [] σ (Segment.nil _)
    unfold FullSsa.step at hns
    rw [hmod, hpc, hblk] at hns
    simp only [FullSsa.exec, FullSsa.execPrim, List.mapM_cons, List.mapM_nil,
      operand, Operand.read] at hns
    constructor
    · intro v hv
      have hres' : resolveAlias aliases list = ov := by
        unfold resolveAlias; cases hf : aliases.reverse.find? (fun p => p.1 == list) <;> simp [hf] at hres ⊢
        · exact hres.symm
        · exact hres.symm
      by_cases hov : ov = ssa_sym.sym.NONE
      · subst hov; simp [hnone] at hv
      · have hnr : ¬ BeamcProofs.SsaSym.Ext.RawId f list :=
          hraw_f.row b (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hins)
            (fun _ _ _ h => by cases h) list
            (by simp [BeamcProofs.SsaSym.Ext.symOperands, BeamcProofs.Opt.Extracted.CoreToFullSsa.instrOperands])
        have hreg := hagree list ov hres' hov hnr v hv
        simp only [hreg, Bind.bind, Option.bind, Pure.pure, Option.pure_def] at hns
        cases v <;> simp only [Prim.eval] at hns
        case cons hd tl => exact ⟨hd, tl, rfl⟩
        all_goals exact absurd rfl hns
    · exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
        intro argVals proc' exc tr
        cases argVals with
        | nil => simp [Prim.eval]
        | cons v rest =>
          cases rest with
          | cons _ _ => simp [Prim.eval]
          | nil => cases v <;> simp [Prim.eval])
  silent := by
    intro blk idx b si aliases hb hins hsi hat
    obtain ⟨σ, hmod, hpc_all, hagree, hsafe⟩ := hat
    have hlt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
    have hpc : σ.frame.point.pc = blockPc f base blk + idx := by
      have := hpc_all b hb; rwa [Nat.min_eq_left (by omega)] at this
    obtain ⟨b', hb', hblk⟩ : ∃ b', instr f base entry si link = some b' ∧
        (p.blocks m)[blockPc f base blk + idx]? = some b' := by
      have hc := hcode blk idx b si hb hins
      cases si <;> simp only at hsi hc <;> first | contradiction | exact hc
    cases si <;> simp only at hsi
    case RedsCheck cost =>
      simp only [instr, Option.some.injEq] at hb'; subst hb'
      refine ⟨(σ.charge runtime cost.val).2.advance, hmod,
        fun b' hb' => by
          obtain rfl := Option.some.inj (hb.symm.trans hb')
          simp [State.advance, State.atPc, State.charge, hpc, Nat.add_assoc, Nat.min_eq_left (Nat.succ_le_of_lt hlt)],
        by simpa [State.advance, State.atPc, State.charge] using hagree,
        safeFrom_step (tr := (σ.charge runtime cost.val).1) hsafe (by
          unfold FullSsa.step; rw [hmod, hpc, hblk]
          simp [FullSsa.exec, FullSsa.execTerm])⟩
    case HeapCheck words =>
      simp only [instr, Option.some.injEq] at hb'; subst hb'
      refine ⟨σ.advance, hmod,
        fun b' hb' => by
          obtain rfl := Option.some.inj (hb.symm.trans hb')
          simp [State.advance, State.atPc, hpc, Nat.add_assoc, Nat.min_eq_left (Nat.succ_le_of_lt hlt)],
        by simpa [State.advance, State.atPc] using hagree,
        safeFrom_step (tr := [.evGcSafepoint words.val]) hsafe (by
          unfold FullSsa.step; rw [hmod, hpc, hblk]
          simp [FullSsa.exec, FullSsa.execPrim, Prim.eval, bindResults, State.withRegs, State.advance, State.atPc])⟩
    case Line ln =>
      simp only [instr, Option.some.injEq] at hb'; subst hb'
      refine ⟨σ.advance, hmod,
        fun b' hb' => by
          obtain rfl := Option.some.inj (hb.symm.trans hb')
          simp [State.advance, State.atPc, hpc, Nat.add_assoc, Nat.min_eq_left (Nat.succ_le_of_lt hlt)],
        by simpa [State.advance, State.atPc] using hagree,
        safeFrom_step (tr := []) hsafe (by
          unfold FullSsa.step; rw [hmod, hpc, hblk]
          simp [FullSsa.exec, FullSsa.execPrim, Operand.read, Prim.eval, bindResults, State.withRegs, State.advance, State.atPc])⟩
  pureDef := by
    intro blk idx b si dst aliases hb hins hsi hat
    obtain ⟨σ, hmod, hpc_all, hagree, hsafe⟩ := hat
    have hlt : idx < b.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
    have hpc : σ.frame.point.pc = blockPc f base blk + idx := by
      have := hpc_all b hb; rwa [Nat.min_eq_left (by omega)] at this
    by_cases hmk : ∃ d hd tl, si = .MakeCons d hd tl
    · obtain ⟨d, hd, tl, rfl⟩ := hmk
      simp only at hsi
      subst hsi
      have hblk := hcode blk idx b (.MakeCons d hd tl) hb hins
      have hns := hsafe 0 [] σ (Segment.nil _)
      unfold FullSsa.step at hns
      rw [hmod, hpc, hblk] at hns
      simp only [FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive, List.mapM_cons, List.mapM_nil,
        operand, Operand.read] at hns
      cases hhd : σ.frame.regs (slot entry hd) with
      | none => simp [hhd] at hns
      | some vh =>
        cases htl : σ.frame.regs (slot entry tl) with
        | none => simp [hhd, htl] at hns
        | some vt =>
          have hstep : FullSsa.step runtime p σ =
              .next [] ((σ.withRegs (σ.frame.regs.write (slot entry d) (.cons vh vt))).advance) := by
            unfold FullSsa.step; rw [hmod, hpc, hblk]
            simp [FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive, ExtPrim.eval, operand, Operand.read,
              hhd, htl, bindResults, State.withRegs, State.advance, State.atPc]
          refine ⟨(σ.withRegs (σ.frame.regs.write (slot entry d) (.cons vh vt))).advance, hmod,
            fun b' hb' => by
              obtain rfl := Option.some.inj (hb.symm.trans hb')
              simp [State.advance, State.atPc, State.withRegs, hpc, Nat.add_assoc,
                Nat.min_eq_left (Nat.succ_le_of_lt hlt)],
            fun u ov hres hne hnr v hv => ?_,
            safeFrom_step (tr := []) hsafe hstep⟩
          by_cases hdu : d = u
          · subst hdu
            simp [resolveAlias, List.reverse_append] at hres
            subst hres; simp [hnone] at hv
          · have hne_beq : (d == u) = false := by
              cases h : (d == u)
              · rfl
              · exact absurd (eq_of_beq h) hdu
            have hres' : resolveAlias aliases u = ov := by
              simpa [resolveAlias, List.reverse_append, hne_beq] using hres
            have hslot : slot entry d ≠ slot entry u := fun h => hdu (slot_injective entry h)
            simpa [State.advance, State.atPc, State.withRegs, RegFile.write, hslot] using
              hagree u ov hres' hne hnr v hv
    obtain ⟨b', hb', hblk⟩ : ∃ b', instr f base entry si link = some b' ∧
        (p.blocks m)[blockPc f base blk + idx]? = some b' := by
      have hc := hcode blk idx b si hb hins
      cases si <;> simp only at hsi hc hmk <;> first | contradiction | exact hc | (exact absurd ⟨_, _, _, rfl⟩ hmk)
    cases si <;> simp only at hsi
    case ConstSmall d n =>
      subst hsi
      simp only [instr, Bind.bind, Option.bind] at hb'
      split at hb'
      · cases hb'
      · simp only [Pure.pure, Option.pure_def, Option.some.injEq] at hb'
        subst hb'
        exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
          intro argVals proc' exc tr
          cases argVals with
          | nil => simp [Prim.eval]
          | cons v rest => cases rest <;> simp [Prim.eval])
    case ConstAtom d atom =>
      subst hsi
      simp only [instr, Option.some.injEq] at hb'
      subst hb'
      exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
        intro argVals proc' exc tr
        cases argVals with
        | nil => simp [Prim.eval]
        | cons v rest => cases rest <;> simp [Prim.eval])
    case ConstNil d =>
      subst hsi
      simp only [instr, Option.some.injEq] at hb'
      subst hb'
      exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
        intro argVals proc' exc tr
        cases argVals with
        | nil => simp [Prim.eval]
        | cons v rest => cases rest <;> simp [Prim.eval])
    case ConstFloatBits d bits =>
      subst hsi
      dsimp only [instr] at hb'
      split at hb'
      · simp only [Option.some.injEq] at hb'; subst hb'
        exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
          intro argVals proc' exc tr
          cases argVals with
          | nil => simp [Prim.eval]
          | cons v rest => cases rest <;> simp [Prim.eval])
      · simp only [Option.some.injEq] at hb'; subst hb'
        exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
          intro argVals proc' exc tr
          cases argVals with
          | nil => simp [Prim.eval]
          | cons v rest => cases rest <;> simp [Prim.eval])
      · cases hb'
    case ConstLiteral d id =>
      subst hsi
      simp only [instr, Bind.bind, Option.bind, Pure.pure, Option.pure_def] at hb'
      split at hb'
      · cases hb'
      · dsimp only at hb'
        split at hb'
        · split at hb'
          · cases hb'
          · simp only [Option.some.injEq] at hb'; subst hb'
            exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
              intro argVals proc' exc tr
              cases argVals with
              | nil => simp [Prim.eval]
              | cons v rest => cases rest <;> simp [Prim.eval])
        · cases hb'
    case BoxI64 d src =>
      subst hsi
      simp only [instr, Option.some.injEq] at hb'
      subst hb'
      exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
        intro argVals proc' exc tr
        cases argVals with
        | nil => simp [Prim.eval]
        | cons v rest =>
          cases rest with
          | cons _ _ => simp [Prim.eval]
          | nil => cases v <;> simp [Prim.eval])
    case MakeTuple d args _ =>
      subst hsi
      simp only [instr, Option.some.injEq] at hb'
      subst hb'
      exact step_operation_shadow hb hlt hmod hpc hagree hsafe hblk (by
        intro argVals proc' exc tr; simp [Prim.eval])
    case MakeCons d hd tl =>
      exact absurd ⟨d, hd, tl, rfl⟩ hmk
  jump := by
    intro blk idx b target args nb aliases aliases' hb hidx hj hnb hlen hat hadded
    obtain ⟨σ, hmod, hpc_all, hagree, hsafe⟩ := hat
    have hpc : σ.frame.point.pc = blockPc f base blk + b.instrs.val.length := by
      have := hpc_all b hb; rwa [Nat.min_eq_right hidx] at this
    obtain ⟨e, he, hblk⟩ := hterm blk b target args hb hj
    obtain ⟨added, rfl, hadd_len, hadd_elem⟩ := hadded
    have he_def : e.target = blockPc f base target.val ∧
        e.arguments = (nb.params.val.zip args.val).map (fun (dst, arg) => (slot entry dst, operand entry arg)) := by
      unfold edge at he
      rw [hnb] at he
      simp only [Bind.bind, Option.bind, if_pos hlen.symm, Pure.pure, Option.pure_def, Option.some.injEq] at he
      rw [← he]
      exact ⟨rfl, rfl⟩
    have hns := hsafe 0 [] σ (Segment.nil _)
    unfold FullSsa.step at hns
    rw [hmod, hpc, hblk] at hns
    simp only [FullSsa.exec, FullSsa.execTerm] at hns
    rw [show (Operand.constant (.bool true)).read σ.frame.regs = some (.bool true) from rfl] at hns
    simp only [ite_true, FullSsa.execEdge] at hns
    cases hvals : e.arguments.mapM (fun (dst, op) => (op.read σ.frame.regs).map (dst, ·)) with
    | none => simp [hvals] at hns
    | some vals =>
      let regs' := vals.foldl (fun regs (dst, value) => regs.write dst value) σ.frame.regs
      have hmem := list_mapM_some_spec hvals
      have hlen_vals : vals.length = e.arguments.length := hmem.1
      have hlen_pairs : (nb.params.val.zip args.val).length = nb.params.val.length := by
        rw [List.length_zip, hlen, Nat.min_self]
      have hagree' : ∀ (u ov : Std.U32), resolveAlias (aliases ++ added) u = ov →
          ov ≠ ssa_sym.sym.NONE → ¬ BeamcProofs.SsaSym.Ext.RawId f u →
          ∀ v, entryVal ov = some v →
          regs' (slot entry u) = some v :=
        foldl_write_agree hagree hagree
          (hlen_pairs.trans hadd_len.symm)
          (by rw [hlen_pairs, hlen_vals, he_def.2, List.length_map, hlen_pairs])
          (fun j hj_lt => by
            have hjp : j < nb.params.val.length := by omega
            obtain ⟨pk, av, hpk, hav, haddj⟩ := hadd_elem j hjp
            have hzip : (nb.params.val.zip args.val)[j]? = some (pk, av) := by
              obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hpk
              obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp hav
              rw [List.getElem?_eq_getElem (by rw [List.length_zip]; omega)]
              simp [h2, h4]
            have hearg : e.arguments[j]? = some (slot entry pk, operand entry av) := by
              rw [he_def.2, List.getElem?_map, hzip]; rfl
            have hj_earg : j < e.arguments.length := by
              rw [he_def.2, List.length_map, hlen_pairs]; exact hjp
            obtain ⟨⟨ed, eop⟩, vw, harg_eq, hvj, hread⟩ := hmem.2 j hj_earg
            rw [hearg] at harg_eq
            have hpair_eq := Option.some.inj harg_eq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair_eq
            cases hrv : σ.frame.regs (slot entry av) with
            | none => simp [operand, Operand.read, hrv] at hread
            | some w =>
              simp only [operand, Operand.read, hrv, Option.map_some, Option.some.injEq] at hread
              subst hread
              refine ⟨pk, av, w, hzip, hvj, ?_, ?_, hrv⟩
              · rw [haddj]; unfold resolveAlias
                cases aliases.reverse.find? (fun p => p.1 == av) <;> rfl
              · intro hnr_pk
                have hedge := hraw_f.edge b (List.mem_of_getElem? hb) target args.val nb
                  (by rw [hj]; exact ⟨rfl, rfl⟩) hnb j av pk hav hpk
                exact fun hr_av => hnr_pk (hedge.mp hr_av))
      have hstep_ok : FullSsa.step runtime p σ = BeamcProofs.Spec.FullMachine.jump runtime (σ.withRegs regs') e.target := by
        unfold FullSsa.step; rw [hmod, hpc, hblk]
        simp only [FullSsa.exec, FullSsa.execTerm]
        rw [show (Operand.constant (.bool true)).read σ.frame.regs = some (.bool true) from rfl]
        simp only [ite_true, FullSsa.execEdge, hvals]
        rfl
      unfold BeamcProofs.Spec.FullMachine.jump at hstep_ok
      split at hstep_ok
      · refine ⟨((σ.withRegs regs').charge runtime 1).2.atPc e.target, hmod,
          fun nb' hnb' => by
            simp [State.atPc, State.charge, State.withRegs, he_def.1, Nat.min_eq_left (Nat.zero_le _)],
          by simpa [State.atPc, State.charge, State.withRegs] using hagree',
          safeFrom_step (tr := ((σ.withRegs regs').charge runtime 1).1) hsafe hstep_ok⟩
      · refine ⟨(σ.withRegs regs').atPc e.target, hmod,
          fun nb' hnb' => by
            simp [State.atPc, State.withRegs, he_def.1, Nat.min_eq_left (Nat.zero_le _)],
          by simpa [State.atPc, State.withRegs] using hagree',
          safeFrom_step (tr := []) hsafe hstep_ok⟩

end BeamcProofs.CertCheck.SmfPrefixSound
