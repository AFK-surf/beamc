import BeamcProofs.CertCheck.FactDefs
import BeamcProofs.CertCheck.CutContract
import BeamcProofs.CertCheck.ArenaFacts
import BeamcProofs.CertCheck.RawFlowOk
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Spec.FullSsaSpec
import BeamcProofs.Spec.FullPrim
import BeamcProofs.SsaSym.SrcWalk

/-!
# Source must-run facts at cut entry (`src_must_facts`, X1)

`certcheck_mach.path_check.src_must_facts` walks straight-line source instructions starting at the
cut's source block (`c.cuts[ci].2`) before any branch, call, throw, or halt, tracking entry-value
aliases across unconditional `Jump` terminators (and shadowing any `dst` with `NONE` so no SSA
uniqueness assumption is needed). It records:

- `(w, TAG_PRIMARY_BOXED)` and `(w, idx + 2)` from `TupleGet { tuple, idx, .. }`,
- `(w, TAG_PRIMARY_LIST)` from `ConsHead { list, .. }` / `ConsTail { list, .. }`,

only for nodes `w` already in `st.terms` whose entry `ValId` is not marked `raw`.

Because the cut state satisfies `SafeFrom (FullSsa.step X.runtime X.code) σs`, executing a
`TupleGet` / `ConsHead` / `ConsTail` on the straight-line prefix cannot hit `.malformed`
(`FullPrim.lean`), which proves the tag and lower-bound tuple-arity facts hold of the entry value
(`FactDefs.ObjFacts`, `FactDefs.NodeFacts`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SrcMustFacts

open BeamcCore.CertCheck
open BeamcCore.Opt.ssa
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.CertCheck.FactDefs (ObjFacts NodeFacts FactsKept)
open BeamcProofs.CertCheck.HeapZoneOf (ptag)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.Spec (FullVal Runtime)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

/-- The cut-entry wrapper mirroring `path_check::path` right before `path_loop1`. -/
def srcMustStep (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (f : SsaFunction)
    (cert : BeamcCore.Opt.certfmt.Cert) (ci : Std.Usize) (st : certcheck_mach.MState) :
    Result certcheck_mach.MState :=
  let i3 := alloc.vec.Vec.len cert.cut.cuts
  if ci < i3 then do
    let (_, i4) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Std.U32))
      cert.cut.cuts ci
    let i5 ← lift (UScalar.cast .Usize i4)
    certcheck_mach.path_check.src_must_facts ar f st i5
  else
    ok st

/-- `st'` agrees with `st` on every field except `tags` and `sizes`. -/
def OnlyFactsChanged (st st' : certcheck_mach.MState) : Prop :=
  st' = { st with tags := st'.tags, sizes := st'.sizes }

theorem OnlyFactsChanged.refl (st : certcheck_mach.MState) : OnlyFactsChanged st st := rfl

theorem OnlyFactsChanged.trans {a b c : certcheck_mach.MState}
    (h1 : OnlyFactsChanged a b) (h2 : OnlyFactsChanged b c) : OnlyFactsChanged a c := by
  unfold OnlyFactsChanged at *
  cases a; cases b; cases c
  simp_all

/-- Helper for the shared tail of `record_must_tag_frame`. -/
private theorem record_must_tag_tail_frame {st st' : certcheck_mach.MState}
    {found : Std.U32} {tag : Std.U64} {min_sz : Std.I64}
    (h : (if found = ssa_sym.sym.NONE then ok st
      else do
        let s := alloc.vec.Vec.deref st.tags
        let b1 ← certcheck_mach.path_check.has_tag_fact s found tag
        let v ← if b1 then ok st.tags else alloc.vec.Vec.push st.tags (found, tag)
        if min_sz > 0#i64 then
          let s1 := alloc.vec.Vec.deref st.sizes
          let i3 ← certcheck_mach.size_of_obj s1 found
          if i3 < min_sz then
            let v1 ← alloc.vec.Vec.push st.sizes (found, min_sz)
            ok { st with tags := v, sizes := v1 }
          else ok { st with tags := v }
        else ok { st with tags := v }) = ok st') :
    OnlyFactsChanged st st' := by
  unfold OnlyFactsChanged
  split at h
  · have hr := Result.ok_injective h; subst hr; rfl
  · rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨v, -, h⟩ := h
    split at h
    · rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
      split at h
      · rw [bind_eq_ok] at h; obtain ⟨v1, -, h⟩ := h
        have hr := Result.ok_injective h; subst hr; rfl
      · have hr := Result.ok_injective h; subst hr; rfl
    · have hr := Result.ok_injective h; subst hr; rfl

/-- `record_must_tag` only modifies `tags` and `sizes`. -/
theorem record_must_tag_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {orig_v : Std.U32} {tag : Std.U64} {min_sz : Std.I64}
    (h : certcheck_mach.path_check.record_must_tag ar st orig_v tag min_sz = ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.record_must_tag at h
  split at h
  · have hr := Result.ok_injective h; subst hr; rfl
  · rw [bind_eq_ok] at h; obtain ⟨i, -, h⟩ := h
    by_cases hlt : i < alloc.vec.Vec.len st.raw
    · simp only [hlt, ite_true] at h
      rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨b, -, h⟩ := h
      cases b
      · simp only [Bool.false_eq_true, ite_false] at h
        rw [bind_eq_ok] at h; obtain ⟨found, -, h⟩ := h
        exact record_must_tag_tail_frame h
      · simp only [ite_true] at h
        have hr := Result.ok_injective h; subst hr; rfl
    · simp only [hlt, ite_false] at h
      rw [bind_eq_ok] at h; obtain ⟨found, -, h⟩ := h
      exact record_must_tag_tail_frame h

/-- Postcondition for `record_must_tag_loop0` / `record_must_tag_loop1`. -/
private def FoundSpec (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (v : alloc.vec.Vec Std.U32)
    (orig_v found out : Std.U32) : Prop :=
  out = found ∨ (out ∈ v.val ∧ ar.nodes.val[out.val]? = some (.Val orig_v))

private theorem record_must_tag_loop0_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v : alloc.vec.Vec Std.U32} {orig_v found out : Std.U32} {i : Std.Usize}
    (h : certcheck_mach.path_check.record_must_tag_loop0 ar v orig_v found i = ok out) :
    FoundSpec ar v orig_v found out := by
  unfold certcheck_mach.path_check.record_must_tag_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun i1 => certcheck_mach.path_check.record_must_tag_loop0.body ar v orig_v found i1)
    (fun _ => True)
    (fun r => FoundSpec ar v orig_v found r)
    (fun _ _ _ _ => trivial)
    (fun i1 r _ step => ?_)
    i out trivial h
  unfold certcheck_mach.path_check.record_must_tag_loop0.body at step
  dsimp only at step
  split at step
  · rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨n, hn, step⟩ := step
    obtain ⟨hwl, hweq⟩ := vidx_ok _ _ _ hw
    cases n <;> dsimp only at step
    case Val u =>
      by_cases heq : u = orig_v
      · rw [if_pos heq] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step)
        cases hr
        right
        refine ⟨?_, ?_⟩
        · rw [hweq]; exact List.getElem_mem hwl
        · subst heq
          exact BeamcProofs.CertCheck.ArenaFacts.get_ok hn
      · rw [if_neg heq, bind_eq_ok] at step
        obtain ⟨_, -, step⟩ := step
        nomatch Result.ok_injective step
    all_goals
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
  · have hr := ControlFlow.done.inj (Result.ok_injective step)
    cases hr
    exact .inl rfl

private theorem record_must_tag_loop1_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v : alloc.vec.Vec Std.U32} {orig_v found out : Std.U32} {i : Std.Usize}
    (h : certcheck_mach.path_check.record_must_tag_loop1 ar v orig_v found i = ok out) :
    FoundSpec ar v orig_v found out := by
  unfold certcheck_mach.path_check.record_must_tag_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun i1 => certcheck_mach.path_check.record_must_tag_loop1.body ar v orig_v found i1)
    (fun _ => True)
    (fun r => FoundSpec ar v orig_v found r)
    (fun _ _ _ _ => trivial)
    (fun i1 r _ step => ?_)
    i out trivial h
  unfold certcheck_mach.path_check.record_must_tag_loop1.body at step
  dsimp only at step
  split at step
  · rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨n, hn, step⟩ := step
    obtain ⟨hwl, hweq⟩ := vidx_ok _ _ _ hw
    cases n <;> dsimp only at step
    case Val u =>
      by_cases heq : u = orig_v
      · rw [if_pos heq] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step)
        cases hr
        right
        refine ⟨?_, ?_⟩
        · rw [hweq]; exact List.getElem_mem hwl
        · subst heq
          exact BeamcProofs.CertCheck.ArenaFacts.get_ok hn
      · rw [if_neg heq, bind_eq_ok] at step
        obtain ⟨_, -, step⟩ := step
        nomatch Result.ok_injective step
    all_goals
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
  · have hr := ControlFlow.done.inj (Result.ok_injective step)
    cases hr
    exact .inl rfl

/-- Helper for the shared tail of `record_must_tag`. -/
private theorem record_must_tag_tail {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {orig_v found : Std.U32} {tag : Std.U64} {min_sz : Std.I64}
    (hfound : FoundSpec ar st.terms orig_v ssa_sym.sym.NONE found)
    (h : (if found = ssa_sym.sym.NONE then ok st
      else do
        let s := alloc.vec.Vec.deref st.tags
        let b1 ← certcheck_mach.path_check.has_tag_fact s found tag
        let v ← if b1 then ok st.tags else alloc.vec.Vec.push st.tags (found, tag)
        if min_sz > 0#i64 then
          let s1 := alloc.vec.Vec.deref st.sizes
          let i3 ← certcheck_mach.size_of_obj s1 found
          if i3 < min_sz then
            let v1 ← alloc.vec.Vec.push st.sizes (found, min_sz)
            ok { st with tags := v, sizes := v1 }
          else ok { st with tags := v }
        else ok { st with tags := v }) = ok st') :
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨
      (e.1 ∈ st.terms.val ∧ ar.nodes.val[e.1.val]? = some (.Val orig_v) ∧ e.2 = tag)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨
      (e.1 ∈ st.terms.val ∧ ar.nodes.val[e.1.val]? = some (.Val orig_v) ∧ e.2 = min_sz ∧
        0 < min_sz.val)) := by
  split at h
  · have hr := Result.ok_injective h
    subst hr
    exact ⟨fun _ he => .inl he, fun _ he => .inl he⟩
  · rename_i hne
    have hmem : found ∈ st.terms.val ∧ ar.nodes.val[found.val]? = some (.Val orig_v) := by
      rcases hfound with rfl | hm
      · exact absurd rfl hne
      · exact hm
    rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨v, hv, h⟩ := h
    have hv_mem : ∀ e ∈ v.val, e ∈ st.tags.val ∨
        (e.1 ∈ st.terms.val ∧ ar.nodes.val[e.1.val]? = some (.Val orig_v) ∧ e.2 = tag) := by
      cases b1
      · rw [BeamcProofs.Ssa.push_ok _ _ _ hv]
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact .inl he
        · exact .inr ⟨hmem.1, hmem.2, rfl⟩
      · have hr := Result.ok_injective hv
        subst hr
        exact fun _ he => .inl he
    split at h
    · rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
      split at h
      · rw [bind_eq_ok] at h; obtain ⟨v1, hv1, h⟩ := h
        have hr := Result.ok_injective h
        subst hr
        refine ⟨hv_mem, ?_⟩
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv1]
        intro e he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact .inl he
        · exact .inr ⟨hmem.1, hmem.2, rfl, by scalar_tac⟩
      · have hr := Result.ok_injective h
        subst hr
        exact ⟨hv_mem, fun _ he => .inl he⟩
    · have hr := Result.ok_injective h
      subst hr
      exact ⟨hv_mem, fun _ he => .inl he⟩

/-- Full specification of `record_must_tag`: existing facts are preserved, and any newly added
fact names a `Node.Val orig_v` node already in `st.terms`, with `orig_v ≠ NONE` and not marked raw. -/
theorem record_must_tag_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {orig_v : Std.U32} {tag : Std.U64} {min_sz : Std.I64}
    (h : certcheck_mach.path_check.record_must_tag ar st orig_v tag min_sz = ok st') :
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨
      (e.1 ∈ st.terms.val ∧ ar.nodes.val[e.1.val]? = some (.Val orig_v) ∧ e.2 = tag ∧
        orig_v ≠ ssa_sym.sym.NONE ∧ st.raw.val[orig_v.val]? ≠ some true)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨
      (e.1 ∈ st.terms.val ∧ ar.nodes.val[e.1.val]? = some (.Val orig_v) ∧ e.2 = min_sz ∧
        0 < min_sz.val ∧ orig_v ≠ ssa_sym.sym.NONE ∧ st.raw.val[orig_v.val]? ≠ some true)) := by
  unfold certcheck_mach.path_check.record_must_tag at h
  split at h
  · have hr := Result.ok_injective h; subst hr
    exact ⟨fun _ he => .inl he, fun _ he => .inl he⟩
  · rename_i hne
    rw [bind_eq_ok] at h; obtain ⟨i, hi, h⟩ := h
    have hi_val : i.val = orig_v.val := by
      have := Result.ok_injective hi; subst this; exact BeamcProofs.Ssa.cast_usize orig_v
    dsimp only at h
    split at h
    · rename_i hlt
      rw [bind_eq_ok] at h; obtain ⟨i2, hi2, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨b, hb, h⟩ := h
      have hi2_val : i2.val = orig_v.val := by
        have := Result.ok_injective hi2; subst this; exact BeamcProofs.Ssa.cast_usize orig_v
      obtain ⟨hbl, hbeq⟩ := vidx_ok _ _ _ hb
      cases b
      · simp only [Bool.false_eq_true, ite_false] at h
        have hnotraw : st.raw.val[orig_v.val]? ≠ some true := by
          rw [← hi2_val, List.getElem?_eq_getElem hbl, ← hbeq]
          simp
        rw [bind_eq_ok] at h; obtain ⟨found, hfound, h⟩ := h
        obtain ⟨ht, hz⟩ := record_must_tag_tail (record_must_tag_loop0_spec hfound) h
        exact ⟨fun e he => (ht e he).imp id fun ⟨m, g, eq⟩ => ⟨m, g, eq, hne, hnotraw⟩,
          fun e he => (hz e he).imp id fun ⟨m, g, eq, hpos⟩ => ⟨m, g, eq, hpos, hne, hnotraw⟩⟩
      · simp only [ite_true] at h
        have hr := Result.ok_injective h; subst hr
        exact ⟨fun _ he => .inl he, fun _ he => .inl he⟩
    · rename_i hge
      have hnotraw : st.raw.val[orig_v.val]? ≠ some true := by
        have : ¬ (orig_v.val < st.raw.val.length) := by scalar_tac
        simp [List.getElem?_eq_none (Nat.le_of_not_lt this)]
      rw [bind_eq_ok] at h; obtain ⟨found, hfound, h⟩ := h
      obtain ⟨ht, hz⟩ := record_must_tag_tail (record_must_tag_loop1_spec hfound) h
      exact ⟨fun e he => (ht e he).imp id fun ⟨m, g, eq⟩ => ⟨m, g, eq, hne, hnotraw⟩,
        fun e he => (hz e he).imp id fun ⟨m, g, eq, hpos⟩ => ⟨m, g, eq, hpos, hne, hnotraw⟩⟩

/-- `record_must_tag` only keeps existing facts or adds entries whose node is already in `st.terms`
and present in `ar.nodes`. -/
theorem record_must_tag_mem {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {orig_v : Std.U32} {tag : Std.U64} {min_sz : Std.I64}
    (h : certcheck_mach.path_check.record_must_tag ar st orig_v tag min_sz = ok st') :
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨
      (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length ∧ e.2 = tag)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨
      (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length ∧ e.2 = min_sz)) := by
  obtain ⟨ht, hz⟩ := record_must_tag_spec h
  refine ⟨fun e he => (ht e he).imp id fun ⟨m, g, eq, _, _⟩ => ⟨m, ?_, eq⟩,
    fun e he => (hz e he).imp id fun ⟨m, g, eq, _, _, _⟩ => ⟨m, ?_, eq⟩⟩
  · by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at g
  · by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at g

/-- `src_must_facts_loop0` only keeps `st.tags` / `st.sizes` or adds nodes already in `ar.nodes`. -/
theorem src_must_facts_loop0_below {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {blk idx : Std.Usize}
    {aliases : alloc.vec.Vec (Std.U32 × Std.U32)} {steps jumps : Std.Usize} {done1 : Bool}
    (h : certcheck_mach.path_check.src_must_facts_from_loop0 ar f st aliases blk idx steps jumps done1 =
      ok st') :
    st'.terms = st.terms ∧
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) := by
  unfold certcheck_mach.path_check.src_must_facts_from_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : certcheck_mach.MState × alloc.vec.Vec (Std.U32 × Std.U32) ×
        Std.Usize × Std.Usize × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.src_must_facts_from_loop0.body ar f x.1 x.2.1 x.2.2.1 x.2.2.2.1
        x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => x.1.terms = st.terms ∧
      (∀ e ∈ x.1.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
      (∀ e ∈ x.1.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)))
    (fun r => r.terms = st.terms ∧
      (∀ e ∈ r.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
      (∀ e ∈ r.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)))
    ?_ ?_ (st, aliases, blk, idx, steps, jumps, done1) st'
    ⟨rfl, fun _ he => .inl he, fun _ he => .inl he⟩ h
  · rintro ⟨s1, al1, b1, i1, sp1, jp1, d1⟩ ⟨s2, al2, b2, i2, sp2, jp2, d2⟩ ⟨htm1, ht1, hz1⟩ step
    unfold certcheck_mach.path_check.src_must_facts_from_loop0.body at step
    dsimp only at step
    cases d1
    · simp only [Bool.false_eq_true, ite_false] at step
      split at step
      · split at step
        · split at step
          · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
            split at step
            · rw [bind_eq_ok] at step; obtain ⟨sp2', -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨si, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨⟨sMid, alMid, dMid⟩, hmid, step⟩ := step
              change (do let idx1 ← i1 + 1#usize; ok (cont (sMid, alMid, b1, idx1, sp2', jp1, dMid))) = ok (cont (s2, al2, b2, i2, sp2, jp2, d2)) at step
              rw [bind_eq_ok] at step; obtain ⟨i2', -, step⟩ := step
              have hr := Result.ok_injective step
              have hsEq : sMid = s2 := congrArg Prod.fst (ControlFlow.cont.inj hr)
              subst hsEq
              cases si <;> simp only at hmid
              case TupleGet dst tuple tidx =>
                rw [bind_eq_ok] at hmid; obtain ⟨ov, -, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨i2v, -, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨msz, -, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨st2, hrmt, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨al2', -, hmid⟩ := hmid
                have := Result.ok_injective hmid
                have hstEq : st2 = sMid := by simpa using congrArg Prod.fst this
                subst hstEq
                have hfm := record_must_tag_frame hrmt
                unfold OnlyFactsChanged at hfm
                obtain ⟨mt, mz⟩ := record_must_tag_mem hrmt
                exact ⟨by rw [hfm]; exact htm1,
                  fun e he => (mt e he).elim (ht1 e) (fun ⟨hm, hlt, _⟩ => .inr ⟨by rwa [← htm1], hlt⟩),
                  fun e he => (mz e he).elim (hz1 e) (fun ⟨hm, hlt, _⟩ => .inr ⟨by rwa [← htm1], hlt⟩)⟩
              case ConsHead dst list =>
                rw [bind_eq_ok] at hmid; obtain ⟨ov, -, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨st2, hrmt, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨al2', -, hmid⟩ := hmid
                have := Result.ok_injective hmid
                have hstEq : st2 = sMid := by simpa using congrArg Prod.fst this
                subst hstEq
                have hfm := record_must_tag_frame hrmt
                unfold OnlyFactsChanged at hfm
                obtain ⟨mt, mz⟩ := record_must_tag_mem hrmt
                exact ⟨by rw [hfm]; exact htm1,
                  fun e he => (mt e he).elim (ht1 e) (fun ⟨hm, hlt, _⟩ => .inr ⟨by rwa [← htm1], hlt⟩),
                  fun e he => (mz e he).elim (hz1 e) (fun ⟨hm, hlt, _⟩ => .inr ⟨by rwa [← htm1], hlt⟩)⟩
              case ConsTail dst list =>
                rw [bind_eq_ok] at hmid; obtain ⟨ov, -, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨st2, hrmt, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨al2', -, hmid⟩ := hmid
                have := Result.ok_injective hmid
                have hstEq : st2 = sMid := by simpa using congrArg Prod.fst this
                subst hstEq
                have hfm := record_must_tag_frame hrmt
                unfold OnlyFactsChanged at hfm
                obtain ⟨mt, mz⟩ := record_must_tag_mem hrmt
                exact ⟨by rw [hfm]; exact htm1,
                  fun e he => (mt e he).elim (ht1 e) (fun ⟨hm, hlt, _⟩ => .inr ⟨by rwa [← htm1], hlt⟩),
                  fun e he => (mz e he).elim (hz1 e) (fun ⟨hm, hlt, _⟩ => .inr ⟨by rwa [← htm1], hlt⟩)⟩
              all_goals
                first
                  | (have := Result.ok_injective hmid
                     have hstEq : s1 = sMid := congrArg Prod.fst this
                     subst hstEq; exact ⟨htm1, ht1, hz1⟩)
                  | (rw [bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                     have := Result.ok_injective hmid
                     have hstEq : s1 = sMid := congrArg Prod.fst this
                     subst hstEq; exact ⟨htm1, ht1, hz1⟩)
            · generalize b.term = tm at step
              cases tm <;> dsimp only at step
              case Jump target args =>
                rw [bind_eq_ok] at step; obtain ⟨tb, -, step⟩ := step
                split at step
                · have := Result.ok_injective step
                  have hsEq : s1 = s2 := congrArg Prod.fst (ControlFlow.cont.inj this)
                  subst hsEq; exact ⟨htm1, ht1, hz1⟩
                · rw [bind_eq_ok] at step; obtain ⟨sb, -, step⟩ := step
                  split at step
                  · have := Result.ok_injective step
                    have hsEq : s1 = s2 := congrArg Prod.fst (ControlFlow.cont.inj this)
                    subst hsEq; exact ⟨htm1, ht1, hz1⟩
                  · rw [bind_eq_ok] at step; obtain ⟨res, -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨al', -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨jp', -, step⟩ := step
                    have := Result.ok_injective step
                    have hsEq : s1 = s2 := congrArg Prod.fst (ControlFlow.cont.inj this)
                    subst hsEq; exact ⟨htm1, ht1, hz1⟩
              all_goals
                have := Result.ok_injective step
                have hsEq : s1 = s2 := congrArg Prod.fst (ControlFlow.cont.inj this)
                subst hsEq; exact ⟨htm1, ht1, hz1⟩
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · nomatch Result.ok_injective step
    · nomatch Result.ok_injective step
  · rintro ⟨s1, al1, b1, i1, sp1, jp1, d1⟩ r hinv step
    unfold certcheck_mach.path_check.src_must_facts_from_loop0.body at step
    dsimp only at step
    cases d1
    · simp only [Bool.false_eq_true, ite_false] at step
      split at step
      · split at step
        · split at step
          · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
            split at step
            · rw [bind_eq_ok] at step; obtain ⟨spM, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨⟨sM, aM, dM⟩, -, step⟩ := step
              change (do let idx1 ← i1 + 1#usize; ok (cont (sM, aM, b1, idx1, spM, jp1, dM))) = ok (done r) at step
              rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              nomatch Result.ok_injective step
            · generalize b.term = tm at step
              cases tm <;> dsimp only at step
              case Jump =>
                rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                split at step
                · nomatch Result.ok_injective step
                · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                  split at step
                  · nomatch Result.ok_injective step
                  · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    nomatch Result.ok_injective step
              all_goals nomatch Result.ok_injective step
          · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact hinv
        · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact hinv
      · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact hinv
    · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact hinv

theorem srcMustStep_below {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {st st' : certcheck_mach.MState}
    (h : srcMustStep ar f cert ci st = ok st') :
    st'.terms = st.terms ∧
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) := by
  unfold srcMustStep at h
  by_cases hci : ci < alloc.vec.Vec.len cert.cut.cuts
  · rw [if_pos hci] at h
    rw [bind_eq_ok] at h; obtain ⟨⟨_, i4⟩, -, h⟩ := h
    change (do let i5 ← lift (UScalar.cast .Usize i4); certcheck_mach.path_check.src_must_facts ar f st i5) = ok st' at h
    rw [bind_eq_ok] at h; obtain ⟨i5, -, h⟩ := h
    unfold certcheck_mach.path_check.src_must_facts at h
    exact src_must_facts_loop0_below h
  · rw [ite_eq_right hci] at h
    have hr := Result.ok_injective h; subst hr
    exact ⟨rfl, fun _ he => .inl he, fun _ he => .inl he⟩

/-- `src_must_facts_loop0` only modifies `tags` and `sizes`. -/
theorem src_must_facts_loop0_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {blk idx : Std.Usize}
    {aliases : alloc.vec.Vec (Std.U32 × Std.U32)} {steps jumps : Std.Usize} {done1 : Bool}
    (h : certcheck_mach.path_check.src_must_facts_from_loop0 ar f st aliases blk idx steps jumps done1 =
      ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.src_must_facts_from_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : certcheck_mach.MState × alloc.vec.Vec (Std.U32 × Std.U32) ×
        Std.Usize × Std.Usize × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.src_must_facts_from_loop0.body ar f x.1 x.2.1 x.2.2.1 x.2.2.2.1
        x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => OnlyFactsChanged st x.1)
    (fun r => OnlyFactsChanged st r)
    ?_ ?_ (st, aliases, blk, idx, steps, jumps, done1) st' (OnlyFactsChanged.refl st) h
  · rintro ⟨s1, al1, b1, i1, sp1, jp1, d1⟩ ⟨s2, al2, b2, i2, sp2, jp2, d2⟩ hinv step
    unfold certcheck_mach.path_check.src_must_facts_from_loop0.body at step
    dsimp only at step
    cases d1
    · simp only [Bool.false_eq_true, ite_false] at step
      split at step
      · split at step
        · split at step
          · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
            split at step
            · rw [bind_eq_ok] at step; obtain ⟨sp2', -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨si, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨⟨sMid, alMid, dMid⟩, hmid, step⟩ := step
              change (do let idx1 ← i1 + 1#usize; ok (cont (sMid, alMid, b1, idx1, sp2', jp1, dMid))) = ok (cont (s2, al2, b2, i2, sp2, jp2, d2)) at step
              rw [bind_eq_ok] at step; obtain ⟨i2', -, step⟩ := step
              have hr := Result.ok_injective step
              have hsEq : sMid = s2 := congrArg Prod.fst (ControlFlow.cont.inj hr)
              subst hsEq
              cases si <;> simp only at hmid
              case TupleGet dst tuple tidx =>
                rw [bind_eq_ok] at hmid; obtain ⟨ov, -, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨i2v, -, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨msz, -, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨st2, hrmt, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨al2', -, hmid⟩ := hmid
                have := Result.ok_injective hmid
                have hstEq : st2 = sMid := by simpa using congrArg Prod.fst this
                subst hstEq
                exact hinv.trans (record_must_tag_frame hrmt)
              case ConsHead dst list =>
                rw [bind_eq_ok] at hmid; obtain ⟨ov, -, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨st2, hrmt, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨al2', -, hmid⟩ := hmid
                have := Result.ok_injective hmid
                have hstEq : st2 = sMid := by simpa using congrArg Prod.fst this
                subst hstEq
                exact hinv.trans (record_must_tag_frame hrmt)
              case ConsTail dst list =>
                rw [bind_eq_ok] at hmid; obtain ⟨ov, -, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨st2, hrmt, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨al2', -, hmid⟩ := hmid
                have := Result.ok_injective hmid
                have hstEq : st2 = sMid := by simpa using congrArg Prod.fst this
                subst hstEq
                exact hinv.trans (record_must_tag_frame hrmt)
              all_goals
                first
                  | (have := Result.ok_injective hmid
                     have hstEq : s1 = sMid := congrArg Prod.fst this
                     subst hstEq; exact hinv)
                  | (rw [bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                     have := Result.ok_injective hmid
                     have hstEq : s1 = sMid := congrArg Prod.fst this
                     subst hstEq; exact hinv)
            · generalize b.term = tm at step
              cases tm <;> dsimp only at step
              case Jump target args =>
                rw [bind_eq_ok] at step; obtain ⟨tb, -, step⟩ := step
                split at step
                · have := Result.ok_injective step
                  have hsEq : s1 = s2 := congrArg Prod.fst (ControlFlow.cont.inj this)
                  subst hsEq; exact hinv
                · rw [bind_eq_ok] at step; obtain ⟨sb, -, step⟩ := step
                  split at step
                  · have := Result.ok_injective step
                    have hsEq : s1 = s2 := congrArg Prod.fst (ControlFlow.cont.inj this)
                    subst hsEq; exact hinv
                  · rw [bind_eq_ok] at step; obtain ⟨res, -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨al', -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨jp', -, step⟩ := step
                    have := Result.ok_injective step
                    have hsEq : s1 = s2 := congrArg Prod.fst (ControlFlow.cont.inj this)
                    subst hsEq; exact hinv
              all_goals
                have := Result.ok_injective step
                have hsEq : s1 = s2 := congrArg Prod.fst (ControlFlow.cont.inj this)
                subst hsEq; exact hinv
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · nomatch Result.ok_injective step
    · nomatch Result.ok_injective step
  · rintro ⟨s1, al1, b1, i1, sp1, jp1, d1⟩ r hinv step
    unfold certcheck_mach.path_check.src_must_facts_from_loop0.body at step
    dsimp only at step
    cases d1
    · simp only [Bool.false_eq_true, ite_false] at step
      split at step
      · split at step
        · split at step
          · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
            split at step
            · rw [bind_eq_ok] at step; obtain ⟨spM, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨⟨sM, aM, dM⟩, -, step⟩ := step
              change (do let idx1 ← i1 + 1#usize; ok (cont (sM, aM, b1, idx1, spM, jp1, dM))) = ok (done r) at step
              rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              nomatch Result.ok_injective step
            · generalize b.term = tm at step
              cases tm <;> dsimp only at step
              case Jump =>
                rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                split at step
                · nomatch Result.ok_injective step
                · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                  split at step
                  · nomatch Result.ok_injective step
                  · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    nomatch Result.ok_injective step
              all_goals nomatch Result.ok_injective step
          · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact hinv
        · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact hinv
      · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact hinv
    · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact hinv

/-- `src_must_facts` only modifies `tags` and `sizes`. -/
theorem src_must_facts_from_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk : Std.Usize}
    {aliases : alloc.vec.Vec (Std.U32 × Std.U32)}
    (h : certcheck_mach.path_check.src_must_facts_from ar f st start_blk aliases = ok st') :
    OnlyFactsChanged st st' :=
  src_must_facts_loop0_frame h

theorem src_must_facts_from_below {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk : Std.Usize}
    {aliases : alloc.vec.Vec (Std.U32 × Std.U32)}
    (h : certcheck_mach.path_check.src_must_facts_from ar f st start_blk aliases = ok st') :
    st'.terms = st.terms ∧
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) :=
  src_must_facts_loop0_below h

theorem src_must_facts_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk : Std.Usize}
    (h : certcheck_mach.path_check.src_must_facts ar f st start_blk = ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.src_must_facts at h
  exact src_must_facts_from_frame h

/-- `srcMustStep` only modifies `tags` and `sizes`. -/
theorem srcMustStep_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {st st' : certcheck_mach.MState}
    (h : srcMustStep ar f cert ci st = ok st') :
    OnlyFactsChanged st st' := by
  unfold srcMustStep at h
  by_cases hci : ci < alloc.vec.Vec.len cert.cut.cuts
  · rw [if_pos hci] at h
    rw [bind_eq_ok] at h; obtain ⟨⟨_, i4⟩, -, h⟩ := h
    change (do let i5 ← lift (UScalar.cast .Usize i4); certcheck_mach.path_check.src_must_facts ar f st i5) = ok st' at h
    rw [bind_eq_ok] at h; obtain ⟨i5, -, h⟩ := h
    exact src_must_facts_frame h
  · rw [if_neg hci] at h
    have hr := Result.ok_injective h; subst hr; rfl

/-- Soundness of alias lookups: given a map `entryVal` from `ValId` to entry values,
`AliasSound aliases entryVal curVal` says the most recent binding of every key `k` in `aliases`
satisfies: if `ov ≠ NONE`, then `curVal k = entryVal ov`. Any key NOT in `aliases` keeps its
entry value (`curVal k = entryVal k`). -/
def AliasSound (aliases : List (Std.U32 × Std.U32))
    (entryVal curVal : Std.U32 → Option FullVal) : Prop :=
  ∀ (k : Std.U32),
    match (aliases.reverse.find? (fun p => p.1 == k)) with
    | some (_, ov) => ov ≠ ssa_sym.sym.NONE → curVal k = entryVal ov
    | none => curVal k = entryVal k

theorem AliasSound.nil (entryVal : Std.U32 → Option FullVal) :
    AliasSound [] entryVal entryVal := by
  intro k; simp

theorem AliasSound.push_none {aliases : List (Std.U32 × Std.U32)}
    {entryVal curVal curVal' : Std.U32 → Option FullVal} {dst : Std.U32}
    (h : AliasSound aliases entryVal curVal)
    (heq : ∀ k, k ≠ dst → curVal' k = curVal k) :
    AliasSound (aliases ++ [(dst, ssa_sym.sym.NONE)]) entryVal curVal' := by
  intro k
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  by_cases hk : dst = k
  · subst hk; simp
  · have hne : (dst == k) = false := beq_false_of_ne hk
    rw [hne]; dsimp only
    rw [heq k (Ne.symm hk)]
    exact h k

theorem AliasSound.resolve {aliases : List (Std.U32 × Std.U32)}
    {entryVal curVal : Std.U32 → Option FullVal} (h : AliasSound aliases entryVal curVal)
    (v : Std.U32) :
    let ov := match (aliases.reverse.find? (fun p => p.1 == v)) with
      | some (_, r) => r
      | none => v
    ov ≠ ssa_sym.sym.NONE → curVal v = entryVal ov := by
  have hv := h v
  cases hf : aliases.reverse.find? (fun p => p.1 == v) with
  | none =>
    simp only [hf] at hv ⊢
    intro _; exact hv
  | some p =>
    simp only [hf] at hv ⊢
    exact hv

theorem resolve_alias_loop_spec {aliases : Slice (Std.U32 × Std.U32)} {v out : Std.U32}
    {i : Std.Usize} (hi : i.val ≤ aliases.val.length)
    (h : certcheck_mach.path_check.resolve_alias_loop aliases v i = ok out) :
    match ((aliases.val.take i.val).reverse.find? (fun p => p.1 == v)) with
    | some (_, ov) => out = ov
    | none => out = v := by
  unfold certcheck_mach.path_check.resolve_alias_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun i1 => certcheck_mach.path_check.resolve_alias_loop.body aliases v i1)
    (fun i1 => i1.val ≤ aliases.val.length ∧
      (aliases.val.take i.val).reverse.find? (fun p => p.1 == v) =
      (aliases.val.take i1.val).reverse.find? (fun p => p.1 == v))
    (fun r => match (aliases.val.take i.val).reverse.find? (fun p => p.1 == v) with
      | some (_, ov) => r = ov
      | none => r = v)
    ?_ ?_ i out ⟨hi, rfl⟩ h
  · intro i1 i2 ⟨hle, hfind⟩ step
    unfold certcheck_mach.path_check.resolve_alias_loop.body at step
    by_cases hgt : i1 > 0#usize
    · rw [if_pos hgt] at step
      have hgt' : 0 < i1.val := by scalar_tac
      rw [bind_eq_ok] at step; obtain ⟨j, hj, step⟩ := step
      have hjv : j.val = i1.val - 1 := by
        have := UScalar.sub_equiv i1 1#usize
        rw [hj] at this; simp at this; omega
      rw [bind_eq_ok] at step; obtain ⟨⟨k, ov⟩, hk, step⟩ := step
      obtain ⟨hkl, hkeq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hk
      have htake : aliases.val.take i1.val = aliases.val.take j.val ++ [(k, ov)] := by
        rw [show i1.val = j.val + 1 by omega, List.take_add_one,
          List.getElem?_eq_getElem hkl, hkeq]
        simp
      by_cases heq : k = v
      · simp [heq] at step
      · simp [heq] at step
        subst step
        refine ⟨by omega, ?_⟩
        rw [hfind, htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.find?_cons, beq_false_of_ne heq]
    · rw [if_neg hgt] at step; nomatch Result.ok_injective step
  · intro i1 r ⟨hle, hfind⟩ step
    unfold certcheck_mach.path_check.resolve_alias_loop.body at step
    by_cases hgt : i1 > 0#usize
    · rw [if_pos hgt] at step
      have hgt' : 0 < i1.val := by scalar_tac
      rw [bind_eq_ok] at step; obtain ⟨j, hj, step⟩ := step
      have hjv : j.val = i1.val - 1 := by
        have := UScalar.sub_equiv i1 1#usize
        rw [hj] at this; simp at this; omega
      rw [bind_eq_ok] at step; obtain ⟨⟨k, ov⟩, hk, step⟩ := step
      obtain ⟨hkl, hkeq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hk
      have htake : aliases.val.take i1.val = aliases.val.take j.val ++ [(k, ov)] := by
        rw [show i1.val = j.val + 1 by omega, List.take_add_one,
          List.getElem?_eq_getElem hkl, hkeq]
        simp
      by_cases heq : k = v
      · simp [heq] at step
        subst step
        rw [hfind, htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.find?_cons, beq_iff_eq.mpr heq]
      · simp [heq] at step
    · rw [if_neg hgt] at step
      have hi1 : i1.val = 0 := by scalar_tac
      have hr := ControlFlow.done.inj (Result.ok_injective step)
      cases hr
      rw [hfind, hi1]
      simp
theorem resolve_alias_spec {aliases : Slice (Std.U32 × Std.U32)} {v out : Std.U32}
    (h : certcheck_mach.path_check.resolve_alias aliases v = ok out) :
    match (aliases.val.reverse.find? (fun p => p.1 == v)) with
    | some (_, ov) => out = ov
    | none => out = v := by
  unfold certcheck_mach.path_check.resolve_alias at h
  have := resolve_alias_loop_spec (i := Slice.len aliases) (le_refl _) h
  simpa using this

/-- `src_must_facts_from_loop0_loop0` resolves `args[0..next_params.len]` using `aliases`. -/
theorem src_must_facts_from_loop0_loop0_spec
    {aliases : alloc.vec.Vec (Std.U32 × Std.U32)}
    {args next_params : alloc.vec.Vec ValId}
    {resolved out : alloc.vec.Vec Std.U32} {i : Std.Usize}
    (hi : i.val ≤ next_params.val.length)
    (h : certcheck_mach.path_check.src_must_facts_from_loop0_loop0
      aliases args next_params resolved i = ok out) :
    resolved.val.length + (next_params.val.length - i.val) ≤ out.val.length ∧
    ∀ j, j < next_params.val.length - i.val →
      ∃ vi, args.val[i.val + j]? = some vi ∧
        out.val[resolved.val.length + j]? = some
          (match (aliases.val.reverse.find? (fun p => p.1 == vi)) with
            | some (_, ov) => ov
            | none => vi) := by
  unfold certcheck_mach.path_check.src_must_facts_from_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.src_must_facts_from_loop0_loop0.body aliases args next_params x.1 x.2)
    (fun x => i.val ≤ x.2.val ∧ x.2.val ≤ next_params.val.length ∧ x.1.val.length = resolved.val.length + (x.2.val - i.val) ∧
      ∀ j, j < x.2.val - i.val →
        ∃ vi, args.val[i.val + j]? = some vi ∧
          x.1.val[resolved.val.length + j]? = some
            (match (aliases.val.reverse.find? (fun p => p.1 == vi)) with
              | some (_, ov) => ov
              | none => vi))
    (fun r => resolved.val.length + (next_params.val.length - i.val) ≤ r.val.length ∧
      ∀ j, j < next_params.val.length - i.val →
        ∃ vi, args.val[i.val + j]? = some vi ∧
          r.val[resolved.val.length + j]? = some
            (match (aliases.val.reverse.find? (fun p => p.1 == vi)) with
              | some (_, ov) => ov
              | none => vi))
    ?_ ?_ (resolved, i) out ⟨le_refl _, hi, by simp, fun j hj => by simp at hj⟩ h
  · rintro ⟨res1, i1⟩ ⟨res2, i2⟩ ⟨hle, hleN, hlen, hall⟩ step
    dsimp only at hle hleN hlen hall
    unfold certcheck_mach.path_check.src_must_facts_from_loop0_loop0.body at step
    dsimp only at step
    by_cases hlt : i1 < alloc.vec.Vec.len next_params
    · rw [if_pos hlt] at step
      have hlt_nat : i1.val < next_params.val.length := by scalar_tac
      rw [bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨ov, hov, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨res', hpush, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨i', hi', step⟩ := step
      have hr := Result.ok_injective step
      have ⟨hres_eq, hi_eq⟩ := Prod.mk.inj (by simpa using hr.symm : (res2, i2) = (res', i'))
      obtain ⟨hvil, hvieq⟩ := vidx_ok _ _ _ hvi
      have hi'_val : i'.val = i1.val + 1 := BeamcProofs.Ssa.add1_ok i1 i' hi'
      have hres_val : res'.val = res1.val ++ [ov] := BeamcProofs.Ssa.push_ok _ _ _ hpush
      have hov_eq := resolve_alias_spec hov
      have h1 : i.val ≤ i'.val := by have := hle; omega
      have h2 : i'.val ≤ next_params.val.length := by omega
      rw [hres_eq, hi_eq]
      refine ⟨h1, h2, by rw [hres_val, List.length_append]; simp; have := hlen; omega, fun j hj => ?_⟩
      have hj' : j < i'.val - i.val := hj
      by_cases hlast : j < i1.val - i.val
      · obtain ⟨vj, hvj, hrv⟩ := hall j hlast
        refine ⟨vj, hvj, ?_⟩
        rw [hres_val, List.getElem?_append_left (by omega)]
        exact hrv
      · have hjeq : j = i1.val - i.val := by omega
        subst hjeq
        refine ⟨vi, ?_, ?_⟩
        · rw [show i.val + (i1.val - i.val) = i1.val by omega,
            List.getElem?_eq_getElem hvil, hvieq]
        · rw [hres_val, ← hlen, List.getElem?_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]
          simp only [alloc.vec.Vec.deref, Slice.from_val] at hov_eq
          cases hf : List.find? (fun (p : Std.U32 × Std.U32) => p.1 == vi) aliases.val.reverse <;>
            rw [hf] at hov_eq <;> exact hov_eq
    · rw [if_neg hlt] at step; nomatch Result.ok_injective step
  · rintro ⟨res1, i1⟩ r ⟨hle, hleN, hlen, hall⟩ step
    dsimp only at hle hleN hlen hall
    unfold certcheck_mach.path_check.src_must_facts_from_loop0_loop0.body at step
    dsimp only at step
    by_cases hlt : i1 < alloc.vec.Vec.len next_params
    · rw [if_pos hlt] at step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · rw [if_neg hlt] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step)
      cases hr
      have hi1_ge : next_params.val.length ≤ i1.val := by scalar_tac
      have hi1_eq : i1.val = next_params.val.length := by omega
      exact ⟨by rw [hlen, hi1_eq], fun j hj => hall j (by omega)⟩

/-- `src_must_facts_from_loop0_loop1` appends `(next_params[j], resolved[j])` onto `aliases`. -/
theorem src_must_facts_from_loop0_loop1_spec
    {aliases out : alloc.vec.Vec (Std.U32 × Std.U32)}
    {next_params : alloc.vec.Vec ValId}
    {resolved : alloc.vec.Vec Std.U32} {j : Std.Usize}
    (hj : j.val ≤ next_params.val.length)
    (h : certcheck_mach.path_check.src_must_facts_from_loop0_loop1
      aliases next_params resolved j = ok out) :
    ∃ added, out.val = aliases.val ++ added ∧
      added.length = next_params.val.length - j.val ∧
      ∀ k, k < added.length →
        ∃ pk rk, next_params.val[j.val + k]? = some pk ∧ resolved.val[j.val + k]? = some rk ∧
          added[k]? = some (pk, rk) := by
  unfold certcheck_mach.path_check.src_must_facts_from_loop0_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.src_must_facts_from_loop0_loop1.body next_params resolved x.1 x.2)
    (fun x => j.val ≤ x.2.val ∧ x.2.val ≤ next_params.val.length ∧ ∃ added, x.1.val = aliases.val ++ added ∧
      added.length = x.2.val - j.val ∧
      ∀ k, k < added.length →
        ∃ pk rk, next_params.val[j.val + k]? = some pk ∧ resolved.val[j.val + k]? = some rk ∧
          added[k]? = some (pk, rk))
    (fun r => ∃ added, r.val = aliases.val ++ added ∧
      added.length = next_params.val.length - j.val ∧
      ∀ k, k < added.length →
        ∃ pk rk, next_params.val[j.val + k]? = some pk ∧ resolved.val[j.val + k]? = some rk ∧
          added[k]? = some (pk, rk))
    ?_ ?_ (aliases, j) out ⟨le_refl _, hj, [], by simp, by simp, fun k hk => by simp at hk⟩ h
  · rintro ⟨al1, j1⟩ ⟨al2, j2⟩ ⟨hle, hleN, added, hal1, hlen, hall⟩ step
    dsimp only at hle hleN hal1 hlen hall
    unfold certcheck_mach.path_check.src_must_facts_from_loop0_loop1.body at step
    dsimp only at step
    by_cases hlt : j1 < alloc.vec.Vec.len next_params
    · rw [if_pos hlt] at step
      have hlt_nat : j1.val < next_params.val.length := by scalar_tac
      rw [bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨ri, hri, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨al', hpush, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨j', hj', step⟩ := step
      have hr := Result.ok_injective step
      have ⟨hal_eq, hj_eq⟩ := Prod.mk.inj (by simpa using hr.symm : (al2, j2) = (al', j'))
      obtain ⟨hvil, hvieq⟩ := vidx_ok _ _ _ hvi
      obtain ⟨hril, hrieq⟩ := vidx_ok _ _ _ hri
      have hj'_val : j'.val = j1.val + 1 := BeamcProofs.Ssa.add1_ok j1 j' hj'
      have h1 : j.val ≤ j'.val := by have := hle; omega
      have h2 : j'.val ≤ next_params.val.length := by omega
      rw [hal_eq, hj_eq]
      refine ⟨h1, h2, added ++ [(vi, ri)], ?_, ?_, ?_⟩
      · rw [BeamcProofs.Ssa.push_ok _ _ _ hpush, hal1, List.append_assoc]
      · rw [List.length_append]; simp; omega
      · intro k hk
        rw [List.length_append] at hk; simp at hk
        by_cases hlast : k < added.length
        · obtain ⟨pk, rk, hpk, hrk, ha⟩ := hall k hlast
          exact ⟨pk, rk, hpk, hrk, by rw [List.getElem?_append_left hlast]; exact ha⟩
        · have hkeq : k = added.length := by omega
          subst hkeq
          refine ⟨vi, ri, ?_, ?_, ?_⟩
          · rw [show j.val + added.length = j1.val by omega,
              List.getElem?_eq_getElem hvil, hvieq]
          · rw [show j.val + added.length = j1.val by omega,
              List.getElem?_eq_getElem hril, hrieq]
          · rw [List.getElem?_append_right (le_refl _)]; simp
    · rw [if_neg hlt] at step; nomatch Result.ok_injective step
  · rintro ⟨al1, j1⟩ r ⟨hle, hleN, added, hal1, hlen, hall⟩ step
    dsimp only at hle hleN hal1 hlen hall
    unfold certcheck_mach.path_check.src_must_facts_from_loop0_loop1.body at step
    dsimp only at step
    by_cases hlt : j1 < alloc.vec.Vec.len next_params
    · rw [if_pos hlt] at step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · rw [if_neg hlt] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step)
      cases hr
      have hj1_ge : next_params.val.length ≤ j1.val := by scalar_tac
      have hj1_eq : j1.val = next_params.val.length := by omega
      exact ⟨added, hal1, by rw [hlen, hj1_eq], hall⟩

/-- What `src_must_facts` ensures about every recorded tag fact relative to `st0` and `entryVal`. -/
def TagsSound (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st0 : certcheck_mach.MState)
    (entryVal : Std.U32 → Option FullVal) (tags : List (Std.U32 × Std.U64)) : Prop :=
  ∀ e ∈ tags, e ∈ st0.tags.val ∨
    (e.1 ∈ st0.terms.val ∧ ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧
      ov ≠ ssa_sym.sym.NONE ∧ st0.raw.val[ov.val]? ≠ some true ∧
      ∀ v, entryVal ov = some v → BeamcProofs.SsaSym.valLane v = .Term ∧ ptag v = e.2.val)

/-- What `src_must_facts` ensures about every recorded size fact relative to `st0` and `entryVal`. -/
def SizesSound (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st0 : certcheck_mach.MState)
    (entryVal : Std.U32 → Option FullVal) (sizes : List (Std.U32 × Std.I64)) : Prop :=
  ∀ e ∈ sizes, e ∈ st0.sizes.val ∨
    (1#i64 ≤ e.2 ∧ e.1 ∈ st0.terms.val ∧ ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧
      ov ≠ ssa_sym.sym.NONE ∧ st0.raw.val[ov.val]? ≠ some true ∧
      ∀ v, entryVal ov = some v → ∃ es, v = .tuple es ∧ e.2.val ≤ es.length + 1)

theorem TagsSound.init (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st0 : certcheck_mach.MState)
    (entryVal : Std.U32 → Option FullVal) : TagsSound ar st0 entryVal st0.tags.val :=
  fun _ he => .inl he

theorem SizesSound.init (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st0 : certcheck_mach.MState)
    (entryVal : Std.U32 → Option FullVal) : SizesSound ar st0 entryVal st0.sizes.val :=
  fun _ he => .inl he

/-- Any newly added fact from `src_must_facts` names a node in `st0.terms`, so if every node in
`st0.terms` is `< ar.nodes.val.length`, `TagsBelow` is preserved. -/
theorem tagsSound_below {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st0 : certcheck_mach.MState}
    {entryVal : Std.U32 → Option FullVal} {tags : List (Std.U32 × Std.U64)}
    (hs : TagsSound ar st0 entryVal tags)
    (h0 : ∀ e ∈ st0.tags.val, e.1.val < ar.nodes.val.length)
    (ht : ∀ w ∈ st0.terms.val, w.val < ar.nodes.val.length) :
    ∀ e ∈ tags, e.1.val < ar.nodes.val.length := by
  intro e he
  rcases hs e he with h | ⟨hm, _⟩
  · exact h0 e h
  · exact ht e.1 hm

/-- Convert `TagsSound` + `SizesSound` (when `st0` started with empty `tags`/`sizes`) into
`NodeFacts ar st' vn`, given the entry correspondence between `vn` and `entryVal` on nodes of
`st0.terms`. -/
theorem nodeFacts_of_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 st' : certcheck_mach.MState}
    {entryVal : Std.U32 → Option FullVal}
    {vn : Nat → Option (ValType × FullVal)}
    (ht0 : st0.tags.val = []) (hz0 : st0.sizes.val = [])
    (ht : TagsSound ar st0 entryVal st'.tags.val)
    (hz : SizesSound ar st0 entryVal st'.sizes.val)
    (hterm : ∀ w ∈ st0.terms.val, w.val < ar.nodes.val.length)
    (hcorr : ∀ (w ov : Std.U32) v, w ∈ st0.terms.val →
      ar.nodes.val[w.val]? = some (.Val ov) →
      ov ≠ ssa_sym.sym.NONE → st0.raw.val[ov.val]? ≠ some true →
      vn w.val = some (.Term, v) → entryVal ov = some v) :
    NodeFacts ar st' vn := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    rcases ht e he with h | ⟨hm, _⟩
    · rw [ht0] at h; cases h
    · exact hterm e.1 hm
  · intro e he
    rcases hz e he with h | ⟨_, hm, _⟩
    · rw [hz0] at h; cases h
    · exact hterm e.1 hm
  · intro e he
    rcases hz e he with h | ⟨hp, _⟩
    · rw [hz0] at h; cases h
    · exact hp
  · intro w v _ hvn
    refine ⟨?_, ?_⟩
    · intro e he hweq
      subst hweq
      rcases ht e he with h | ⟨hm, ov, hnode, hne, hnotraw, hp⟩
      · rw [ht0] at h; cases h
      · exact (hp v (hcorr e.1 ov v hm hnode hne hnotraw hvn)).2
    · intro e he hweq
      subst hweq
      rcases hz e he with h | ⟨_, hm, ov, hnode, hne, hnotraw, hsz⟩
      · rw [hz0] at h; cases h
      · exact hsz v (hcorr e.1 ov v hm hnode hne hnotraw hvn)

/-- `record_must_tag` preserves `TagsSound` and `SizesSound` when the recorded tag (and optional
minimum tuple size) holds of `entryVal orig_v`. -/
theorem record_must_tag_sound
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st0 st st' : certcheck_mach.MState}
    {entryVal : Std.U32 → Option FullVal}
    {orig_v : Std.U32} {tag : Std.U64} {min_sz : Std.I64}
    (htm : st.terms = st0.terms) (hraw : st.raw = st0.raw)
    (ht : TagsSound ar st0 entryVal st.tags.val)
    (hz : SizesSound ar st0 entryVal st.sizes.val)
    (htag : orig_v ≠ ssa_sym.sym.NONE → st0.raw.val[orig_v.val]? ≠ some true →
      ∀ v, entryVal orig_v = some v → BeamcProofs.SsaSym.valLane v = .Term ∧ ptag v = tag.val)
    (hsz : 0 < min_sz.val → orig_v ≠ ssa_sym.sym.NONE → st0.raw.val[orig_v.val]? ≠ some true →
      ∀ v, entryVal orig_v = some v → ∃ es, v = .tuple es ∧ min_sz.val ≤ es.length + 1)
    (h : certcheck_mach.path_check.record_must_tag ar st orig_v tag min_sz = ok st') :
    TagsSound ar st0 entryVal st'.tags.val ∧ SizesSound ar st0 entryVal st'.sizes.val := by
  obtain ⟨ht', hz'⟩ := record_must_tag_spec h
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rcases ht' e he with hold | ⟨hm, hnode, heq, hne, hnr⟩
    · exact ht e hold
    · rw [htm] at hm; rw [hraw] at hnr; subst heq
      exact .inr ⟨hm, orig_v, hnode, hne, hnr, htag hne hnr⟩
  · rcases hz' e he with hold | ⟨hm, hnode, heq, hpos, hne, hnr⟩
    · exact hz e hold
    · rw [htm] at hm; rw [hraw] at hnr; subst heq
      exact .inr ⟨by scalar_tac, hm, orig_v, hnode, hne, hnr, hsz hpos hne hnr⟩

/-- Abstract execution contract for the straight-line SSA prefix walked by `src_must_facts`.
Each step consumes one instruction or unconditional `Jump` in `f` and yields the facts implied
by `SafeFrom` on that instruction. -/
structure PrefixSound (f : SsaFunction) (entryVal : Std.U32 → Option FullVal) where
  /-- State predicate carried along the straight-line prefix. -/
  At : Nat → Nat → List (Std.U32 × Std.U32) → Prop
  /-- `TupleGet { dst, tuple, idx }` proves `tuple` is a tuple with `idx < es.length`. -/
  tupleGet : ∀ blk idx (b : SsaBlock) dst tuple tidx aliases ov,
    f.blocks.val[blk]? = some b →
    b.instrs.val[idx]? = some (.TupleGet dst tuple tidx) →
    At blk idx aliases →
    (match aliases.reverse.find? (fun p => p.1 == tuple) with
      | some (_, ov1) => ov = ov1
      | none => ov = tuple) →
    (∀ v, entryVal ov = some v → ∃ es, v = .tuple es ∧ tidx.val < es.length) ∧
      At blk (idx + 1) (aliases ++ [(dst, ssa_sym.sym.NONE)])
  /-- `ConsHead { dst, list }` proves `list` is a cons cell. -/
  consHead : ∀ blk idx (b : SsaBlock) dst list aliases ov,
    f.blocks.val[blk]? = some b →
    b.instrs.val[idx]? = some (.ConsHead dst list) →
    At blk idx aliases →
    (match aliases.reverse.find? (fun p => p.1 == list) with
      | some (_, ov1) => ov = ov1
      | none => ov = list) →
    (∀ v, entryVal ov = some v → ∃ h t, v = .cons h t) ∧
      At blk (idx + 1) (aliases ++ [(dst, ssa_sym.sym.NONE)])
  /-- `ConsTail { dst, list }` proves `list` is a cons cell. -/
  consTail : ∀ blk idx (b : SsaBlock) dst list aliases ov,
    f.blocks.val[blk]? = some b →
    b.instrs.val[idx]? = some (.ConsTail dst list) →
    At blk idx aliases →
    (match aliases.reverse.find? (fun p => p.1 == list) with
      | some (_, ov1) => ov = ov1
      | none => ov = list) →
    (∀ v, entryVal ov = some v → ∃ h t, v = .cons h t) ∧
      At blk (idx + 1) (aliases ++ [(dst, ssa_sym.sym.NONE)])
  /-- Silent metadata/check instructions (`RedsCheck`, `HeapCheck`, `Line`). -/
  silent : ∀ blk idx (b : SsaBlock) si aliases,
    f.blocks.val[blk]? = some b →
    b.instrs.val[idx]? = some si →
    (match si with
      | .RedsCheck .. | .HeapCheck .. | .Line .. => True
      | _ => False) →
    At blk idx aliases →
    At blk (idx + 1) aliases
  /-- Pure-def instructions whose `dst` is shadowed by `NONE` (`Const*`, `BoxI64`, `MakeTuple`, `MakeCons`). -/
  pureDef : ∀ blk idx (b : SsaBlock) si dst aliases,
    f.blocks.val[blk]? = some b →
    b.instrs.val[idx]? = some si →
    (match si with
      | .ConstSmall d _ | .ConstAtom d _ | .ConstNil d
      | .ConstFloatBits d _ | .ConstLiteral d _
      | .BoxI64 d _ | .MakeTuple d _ _ | .MakeCons d _ _ => d = dst
      | _ => False) →
    At blk idx aliases →
    At blk (idx + 1) (aliases ++ [(dst, ssa_sym.sym.NONE)])
  /-- Unconditional `Jump target args` propagates entry-value aliases to `target`'s params. -/
  jump : ∀ blk idx (b : SsaBlock) target args (nb : SsaBlock) aliases aliases',
    f.blocks.val[blk]? = some b →
    b.instrs.val.length ≤ idx →
    b.term = .Jump target args →
    f.blocks.val[target.val]? = some nb →
    args.val.length = nb.params.val.length →
    At blk idx aliases →
    (∃ added : List (Std.U32 × Std.U32),
      aliases' = aliases ++ added ∧
      added.length = nb.params.val.length ∧
      ∀ j, j < nb.params.val.length →
        ∃ pk av, nb.params.val[j]? = some pk ∧ args.val[j]? = some av ∧
          added[j]? = some (pk,
            match aliases.reverse.find? (fun p => p.1 == av) with
            | some (_, ov) => ov
            | none => av)) →
    At target.val 0 aliases'

/-- Soundness of `src_must_facts_loop0` given a `PrefixSound` contract. -/
theorem src_must_facts_loop0_sound
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st0 st st' : certcheck_mach.MState}
    {entryVal : Std.U32 → Option FullVal}
    (ps : PrefixSound f entryVal)
    {blk idx : Std.Usize} {aliases : alloc.vec.Vec (Std.U32 × Std.U32)}
    {steps jumps : Std.Usize} {done1 : Bool}
    (htm0 : st.terms = st0.terms) (hraw0 : st.raw = st0.raw)
    (ht0 : TagsSound ar st0 entryVal st.tags.val)
    (hz0 : SizesSound ar st0 entryVal st.sizes.val)
    (hat0 : done1 = false → ps.At blk.val idx.val aliases.val)
    (h : certcheck_mach.path_check.src_must_facts_from_loop0 ar f st aliases blk idx steps jumps done1 =
      ok st') :
    TagsSound ar st0 entryVal st'.tags.val ∧ SizesSound ar st0 entryVal st'.sizes.val := by
  unfold certcheck_mach.path_check.src_must_facts_from_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : certcheck_mach.MState × alloc.vec.Vec (Std.U32 × Std.U32) ×
        Std.Usize × Std.Usize × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.src_must_facts_from_loop0.body ar f x.1 x.2.1 x.2.2.1 x.2.2.2.1
        x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => x.1.terms = st0.terms ∧ x.1.raw = st0.raw ∧
      TagsSound ar st0 entryVal x.1.tags.val ∧
      SizesSound ar st0 entryVal x.1.sizes.val ∧
      (x.2.2.2.2.2.2 = false → ps.At x.2.2.1.val x.2.2.2.1.val x.2.1.val))
    (fun r => TagsSound ar st0 entryVal r.tags.val ∧ SizesSound ar st0 entryVal r.sizes.val)
    ?_ ?_ (st, aliases, blk, idx, steps, jumps, done1) st'
    ⟨htm0, hraw0, ht0, hz0, hat0⟩ h
  · rintro ⟨s1, al1, b1, i1, sp1, jp1, d1⟩ ⟨s2, al2, b2, i2, sp2, jp2, d2⟩
      ⟨htm1, hraw1, ht1, hz1, hat1⟩ step
    dsimp only at htm1 hraw1 ht1 hz1 hat1
    unfold certcheck_mach.path_check.src_must_facts_from_loop0.body at step
    dsimp only at step
    cases d1
    · have hat := hat1 rfl
      simp only [Bool.false_eq_true, ite_false] at step
      split at step
      · split at step
        · split at step
          · rw [bind_eq_ok] at step; obtain ⟨b, hb_idx, step⟩ := step
            obtain ⟨hb_lt, hb_eq⟩ := vidx_ok _ _ _ hb_idx
            have hb_some : f.blocks.val[b1.val]? = some b := by
              rw [List.getElem?_eq_getElem hb_lt, hb_eq]
            split at step
            · rename_i hlt_i
              rw [bind_eq_ok] at step; obtain ⟨sp2', -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨si, hsi_idx, step⟩ := step
              obtain ⟨hi_lt, hi_eq⟩ := vidx_ok _ _ _ hsi_idx
              have hsi_some : b.instrs.val[i1.val]? = some si := by
                rw [List.getElem?_eq_getElem hi_lt, hi_eq]
              rw [bind_eq_ok] at step; obtain ⟨⟨sMid, alMid, dMid⟩, hmid, step⟩ := step
              change (do let idx1 ← i1 + 1#usize; ok (cont (sMid, alMid, b1, idx1, sp2', jp1, dMid))) =
                ok (cont (s2, al2, b2, i2, sp2, jp2, d2)) at step
              rw [bind_eq_ok] at step; obtain ⟨i2', hi2', step⟩ := step
              have hi2'_val : i2'.val = i1.val + 1 := BeamcProofs.Ssa.add1_ok i1 i2' hi2'
              have hr := ControlFlow.cont.inj (Result.ok_injective step)
              obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl⟩ := by simpa using hr
              cases si <;> simp only at hmid
              case TupleGet dst tuple tidx =>
                rw [bind_eq_ok] at hmid; obtain ⟨ov, hov, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨i2v, hi2v, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨msz, hmsz, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨st2, hrmt, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hov_eq := resolve_alias_spec hov
                simp only [alloc.vec.Vec.deref, Slice.from_val] at hov_eq
                have hmsz_le : msz.val ≤ (tidx.val : Int) + 2 := by
                  have hadd := IScalar.add_equiv i2v 2#i64
                  rw [hmsz] at hadd
                  have h1 : msz.val = i2v.val + 2 := hadd.2.1
                  have hi2v_eq := Result.ok_injective hi2v
                  have h2 : i2v.val ≤ (tidx.val : Int) := by
                    rw [← hi2v_eq, UScalar.hcast_val_eq]
                    have hm := tidx.hmax
                    rw [Int.bmod_def]
                    simp only [IScalarTy.I64_numBits_eq, UScalarTy.U32_numBits_eq] at hm ⊢
                    split_ifs <;> omega
                  omega
                obtain ⟨htup, hat'⟩ := ps.tupleGet b1.val i1.val b dst tuple tidx al1.val ov hb_some hsi_some hat hov_eq
                have hfm := record_must_tag_frame hrmt; unfold OnlyFactsChanged at hfm
                obtain ⟨ht', hz'⟩ := record_must_tag_sound htm1 hraw1 ht1 hz1
                  (fun _ _ v hv => by obtain ⟨es, rfl, _⟩ := htup v hv; simp [BeamcProofs.SsaSym.valLane, ptag, abi.TAG_PRIMARY_BOXED])
                  (fun _ _ _ v hv => by obtain ⟨es, rfl, hlt⟩ := htup v hv; exact ⟨es, rfl, by omega⟩)
                  hrmt
                have hal_val : al2'.val = al1.val ++ [(dst, ssa_sym.sym.NONE)] :=
                  BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨by rw [hfm]; exact htm1, by rw [hfm]; exact hraw1, ht', hz',
                  fun _ => by rw [hi2'_val, hal_val]; exact hat'⟩
              case ConsHead dst list =>
                rw [bind_eq_ok] at hmid; obtain ⟨ov, hov, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨st2, hrmt, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hov_eq := resolve_alias_spec hov
                simp only [alloc.vec.Vec.deref, Slice.from_val] at hov_eq
                obtain ⟨hcons, hat'⟩ := ps.consHead b1.val i1.val b dst list al1.val ov hb_some hsi_some hat hov_eq
                have hfm := record_must_tag_frame hrmt; unfold OnlyFactsChanged at hfm
                obtain ⟨ht', hz'⟩ := record_must_tag_sound htm1 hraw1 ht1 hz1
                  (fun _ _ v hv => by obtain ⟨h, t, rfl⟩ := hcons v hv; simp [BeamcProofs.SsaSym.valLane, ptag, abi.TAG_PRIMARY_LIST])
                  (fun hpos => by norm_num at hpos)
                  hrmt
                have hal_val : al2'.val = al1.val ++ [(dst, ssa_sym.sym.NONE)] :=
                  BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨by rw [hfm]; exact htm1, by rw [hfm]; exact hraw1, ht', hz',
                  fun _ => by rw [hi2'_val, hal_val]; exact hat'⟩
              case ConsTail dst list =>
                rw [bind_eq_ok] at hmid; obtain ⟨ov, hov, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨st2, hrmt, hmid⟩ := hmid
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hov_eq := resolve_alias_spec hov
                simp only [alloc.vec.Vec.deref, Slice.from_val] at hov_eq
                obtain ⟨hcons, hat'⟩ := ps.consTail b1.val i1.val b dst list al1.val ov hb_some hsi_some hat hov_eq
                have hfm := record_must_tag_frame hrmt; unfold OnlyFactsChanged at hfm
                obtain ⟨ht', hz'⟩ := record_must_tag_sound htm1 hraw1 ht1 hz1
                  (fun _ _ v hv => by obtain ⟨h, t, rfl⟩ := hcons v hv; simp [BeamcProofs.SsaSym.valLane, ptag, abi.TAG_PRIMARY_LIST])
                  (fun hpos => by norm_num at hpos)
                  hrmt
                have hal_val : al2'.val = al1.val ++ [(dst, ssa_sym.sym.NONE)] :=
                  BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨by rw [hfm]; exact htm1, by rw [hfm]; exact hraw1, ht', hz',
                  fun _ => by rw [hi2'_val, hal_val]; exact hat'⟩
              case RedsCheck =>
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                exact ⟨htm1, hraw1, ht1, hz1,
                  fun _ => by rw [hi2'_val]; exact ps.silent b1.val i1.val b _ al1.val hb_some hsi_some trivial hat⟩
              case HeapCheck =>
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                exact ⟨htm1, hraw1, ht1, hz1,
                  fun _ => by rw [hi2'_val]; exact ps.silent b1.val i1.val b _ al1.val hb_some hsi_some trivial hat⟩
              case Line =>
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                exact ⟨htm1, hraw1, ht1, hz1,
                  fun _ => by rw [hi2'_val]; exact ps.silent b1.val i1.val b _ al1.val hb_some hsi_some trivial hat⟩
              case ConstSmall dst _ =>
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hal_val := BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨htm1, hraw1, ht1, hz1, fun _ => by
                  rw [hi2'_val, hal_val]
                  exact ps.pureDef b1.val i1.val b _ dst al1.val hb_some hsi_some rfl hat⟩
              case ConstAtom dst _ =>
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hal_val := BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨htm1, hraw1, ht1, hz1, fun _ => by
                  rw [hi2'_val, hal_val]
                  exact ps.pureDef b1.val i1.val b _ dst al1.val hb_some hsi_some rfl hat⟩
              case ConstNil dst =>
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hal_val := BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨htm1, hraw1, ht1, hz1, fun _ => by
                  rw [hi2'_val, hal_val]
                  exact ps.pureDef b1.val i1.val b _ dst al1.val hb_some hsi_some rfl hat⟩
              case ConstFloatBits dst _ =>
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hal_val := BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨htm1, hraw1, ht1, hz1, fun _ => by
                  rw [hi2'_val, hal_val]
                  exact ps.pureDef b1.val i1.val b _ dst al1.val hb_some hsi_some rfl hat⟩
              case ConstLiteral dst _ =>
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hal_val := BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨htm1, hraw1, ht1, hz1, fun _ => by
                  rw [hi2'_val, hal_val]
                  exact ps.pureDef b1.val i1.val b _ dst al1.val hb_some hsi_some rfl hat⟩
              case BoxI64 dst _ =>
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hal_val := BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨htm1, hraw1, ht1, hz1, fun _ => by
                  rw [hi2'_val, hal_val]
                  exact ps.pureDef b1.val i1.val b _ dst al1.val hb_some hsi_some rfl hat⟩
              case MakeTuple dst _ _ =>
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hal_val := BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨htm1, hraw1, ht1, hz1, fun _ => by
                  rw [hi2'_val, hal_val]
                  exact ps.pureDef b1.val i1.val b _ dst al1.val hb_some hsi_some rfl hat⟩
              case MakeCons dst _ _ =>
                rw [bind_eq_ok] at hmid; obtain ⟨al2', hpush, hmid⟩ := hmid
                have hr' := Result.ok_injective hmid
                obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                have hal_val := BeamcProofs.Ssa.push_ok _ _ _ hpush
                exact ⟨htm1, hraw1, ht1, hz1, fun _ => by
                  rw [hi2'_val, hal_val]
                  exact ps.pureDef b1.val i1.val b _ dst al1.val hb_some hsi_some rfl hat⟩
              all_goals
                first
                  | (have hr' := Result.ok_injective hmid
                     obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                     exact ⟨htm1, hraw1, ht1, hz1, fun hf => by cases hf⟩)
                  | (rw [bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                     have hr' := Result.ok_injective hmid
                     obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                     exact ⟨htm1, hraw1, ht1, hz1, fun hf => by cases hf⟩)
                  | (rw [bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                     rw [bind_eq_ok] at hmid; obtain ⟨_, -, hmid⟩ := hmid
                     have hr' := Result.ok_injective hmid
                     obtain ⟨rfl, rfl, rfl⟩ := by simpa using hr'
                     exact ⟨htm1, hraw1, ht1, hz1, fun hf => by cases hf⟩)
            · rename_i hge_i
              have hi_ge_len : b.instrs.val.length ≤ i1.val := by scalar_tac
              generalize ht_eq : b.term = tm at step
              cases tm <;> dsimp only at step
              case Jump target args =>
                rw [bind_eq_ok] at step; obtain ⟨tb, htb, step⟩ := step
                split at step
                · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                  obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl⟩ := by simpa using hr
                  exact ⟨htm1, hraw1, ht1, hz1, fun hf => by cases hf⟩
                · rw [bind_eq_ok] at step; obtain ⟨nb, hnb_idx, step⟩ := step
                  obtain ⟨hnb_lt, hnb_eq⟩ := vidx_ok _ _ _ hnb_idx
                  have hnb_some : f.blocks.val[tb.val]? = some nb := by
                    rw [List.getElem?_eq_getElem hnb_lt, hnb_eq]
                  have htb_val : tb.val = target.val := by
                    have := Result.ok_injective htb; subst this; exact BeamcProofs.Ssa.cast_usize target
                  rw [htb_val] at hnb_some
                  split at step
                  · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                    obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl⟩ := by simpa using hr
                    exact ⟨htm1, hraw1, ht1, hz1, fun hf => by cases hf⟩
                  · rename_i hlen_eq
                    have harg_len : args.val.length = nb.params.val.length := by scalar_tac
                    rw [bind_eq_ok] at step; obtain ⟨res, hres, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨al', hal', step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨jp', -, step⟩ := step
                    have hr := ControlFlow.cont.inj (Result.ok_injective step)
                    obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl⟩ := by simpa using hr
                    obtain ⟨hres_len, hres_all⟩ := src_must_facts_from_loop0_loop0_spec (by simp) hres
                    obtain ⟨added, hal_eq, hadd_len, hadd_all⟩ :=
                      src_must_facts_from_loop0_loop1_spec (by simp) hal'
                    refine ⟨htm1, hraw1, ht1, hz1, fun _ => ?_⟩
                    dsimp only
                    rw [htb_val]
                    refine ps.jump b1.val i1.val b target args nb al1.val al'.val hb_some hi_ge_len
                      ht_eq hnb_some harg_len hat ⟨added, hal_eq, hadd_len, fun j hj => ?_⟩
                    obtain ⟨pk, av, hpk, hresj, haddj⟩ := hadd_all j (by rw [hadd_len, UScalar.ofNatCore_val_eq, Nat.sub_zero]; exact hj)
                    obtain ⟨vi, havi, hresvi⟩ := hres_all j (by simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero]; exact hj)
                    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.length_nil, UScalar.ofNatCore_val_eq, Nat.zero_add] at hpk havi hresvi hresj
                    rw [hresvi] at hresj
                    simp only [Option.some.injEq] at hresj
                    exact ⟨pk, vi, hpk, havi, by rw [haddj, ← hresj]⟩
              all_goals
                have hr := ControlFlow.cont.inj (Result.ok_injective step)
                obtain ⟨rfl, rfl, rfl, rfl, -, -, rfl⟩ := by simpa using hr
                exact ⟨htm1, hraw1, ht1, hz1, fun hf => by cases hf⟩
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · nomatch Result.ok_injective step
    · nomatch Result.ok_injective step
  · rintro ⟨s1, al1, b1, i1, sp1, jp1, d1⟩ r ⟨_, _, ht1, hz1, _⟩ step
    unfold certcheck_mach.path_check.src_must_facts_from_loop0.body at step
    dsimp only at step
    cases d1
    · simp only [Bool.false_eq_true, ite_false] at step
      split at step
      · split at step
        · split at step
          · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
            split at step
            · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨⟨_, _, _⟩, -, step⟩ := step
              change (do let idx1 ← i1 + 1#usize; ok _) = ok (done r) at step
              rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
              nomatch Result.ok_injective step
            · generalize b.term = tm at step
              cases tm <;> dsimp only at step
              case Jump =>
                rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                split at step
                · nomatch Result.ok_injective step
                · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                  split at step
                  · nomatch Result.ok_injective step
                  · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                    nomatch Result.ok_injective step
              all_goals nomatch Result.ok_injective step
          · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact ⟨ht1, hz1⟩
        · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact ⟨ht1, hz1⟩
      · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact ⟨ht1, hz1⟩
    · have := ControlFlow.done.inj (Result.ok_injective step); cases this; exact ⟨ht1, hz1⟩

/-- Soundness of `srcMustStep` given a `PrefixSound` contract starting at the cut block. -/
theorem srcMustStep_sound
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize}
    {st st' : certcheck_mach.MState}
    {entryVal : Std.U32 → Option FullVal}
    (ps : PrefixSound f entryVal)
    (hat0 : ∀ hci : ci.val < cert.cut.cuts.val.length,
      ps.At (cert.cut.cuts.val[ci.val].2.val) 0 [])
    (h : srcMustStep ar f cert ci st = ok st') :
    TagsSound ar st entryVal st'.tags.val ∧ SizesSound ar st entryVal st'.sizes.val := by
  unfold srcMustStep at h
  by_cases hci : ci < alloc.vec.Vec.len cert.cut.cuts
  · rw [if_pos hci] at h
    have hci_nat : ci.val < cert.cut.cuts.val.length := by scalar_tac
    rw [bind_eq_ok] at h; obtain ⟨⟨_, i4⟩, hi4, h⟩ := h
    obtain ⟨_, heq4⟩ := vidx_ok _ _ _ hi4
    change (do let i5 ← lift (UScalar.cast .Usize i4); certcheck_mach.path_check.src_must_facts ar f st i5) = ok st' at h
    rw [bind_eq_ok] at h; obtain ⟨i5, hi5, h⟩ := h
    have hi5_val : i5.val = cert.cut.cuts.val[ci.val].2.val := by
      have := Result.ok_injective hi5; subst this
      rw [BeamcProofs.Ssa.cast_usize i4]
      exact congrArg (fun p => p.2.val) heq4
    unfold certcheck_mach.path_check.src_must_facts at h
    exact src_must_facts_loop0_sound ps rfl rfl (TagsSound.init _ _ _) (SizesSound.init _ _ _)
      (fun _ => by rw [hi5_val]; exact hat0 hci_nat) h
  · rw [if_neg hci] at h
    have hr := Result.ok_injective h; subst hr
    exact ⟨TagsSound.init _ _ _, SizesSound.init _ _ _⟩

/-! ## `smf_take_branch` frame and below -/

/-- `smf_take_branch` leaves the arena untouched and only modifies `st.tags` and `st.sizes`. -/
theorem smf_take_branch_frame {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur} {next_blk : Std.Usize}
    {next_args : Slice BeamcCore.Opt.ssa.ValId} {took : Bool}
    (h : certcheck_mach.path_check.smf_take_branch ar f pc st smf next_blk next_args =
      ok (took, ar', st', smf')) :
    ar' = ar ∧ OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.smf_take_branch at h
  rw [bind_eq_ok] at h; obtain ⟨i, -, h⟩ := h
  dsimp only at h
  split at h
  · have hr := Result.ok_injective h
    obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
    exact ⟨rfl, rfl⟩
  · rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h
      obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
      exact ⟨rfl, rfl⟩
    · split at h
      · have hr := Result.ok_injective h
        obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
        exact ⟨rfl, rfl⟩
      · rw [bind_eq_ok] at h; obtain ⟨sb, -, h⟩ := h
        split at h
        · have hr := Result.ok_injective h
          obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
          exact ⟨rfl, rfl⟩
        · rw [bind_eq_ok] at h; obtain ⟨vals, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨ia, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨⟨v, ia1⟩, -, h⟩ := h
          change (do
            let i7 ← smf.dec + 1#usize
            let i8 ← smf.bi + 1#usize
            let st1 ← certcheck_mach.path_check.src_must_facts_from ar f st next_blk ia1
            ok (true, ar, st1, { smf with bi := i8, idx := 0#usize, dec := i7, env := v })) = ok _ at h
          rw [bind_eq_ok] at h; obtain ⟨i7, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨st1, hst1, h⟩ := h
          have hr := Result.ok_injective h
          obtain ⟨-, rfl, rfl, -⟩ := Prod.mk.inj hr
          exact ⟨rfl, src_must_facts_from_frame hst1⟩

/-- Every fact added by `smf_take_branch` names a term in `st.terms` below `ar.nodes.val.length`. -/
theorem smf_take_branch_below {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur} {next_blk : Std.Usize}
    {next_args : Slice BeamcCore.Opt.ssa.ValId} {took : Bool}
    (h : certcheck_mach.path_check.smf_take_branch ar f pc st smf next_blk next_args =
      ok (took, ar', st', smf')) :
    st'.terms = st.terms ∧
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) := by
  unfold certcheck_mach.path_check.smf_take_branch at h
  rw [bind_eq_ok] at h; obtain ⟨i, -, h⟩ := h
  dsimp only at h
  split at h
  · have hr := Result.ok_injective h
    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
    exact ⟨rfl, fun _ he => .inl he, fun _ he => .inl he⟩
  · rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
    rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
    split at h
    · have hr := Result.ok_injective h
      obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
      exact ⟨rfl, fun _ he => .inl he, fun _ he => .inl he⟩
    · split at h
      · have hr := Result.ok_injective h
        obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
        exact ⟨rfl, fun _ he => .inl he, fun _ he => .inl he⟩
      · rw [bind_eq_ok] at h; obtain ⟨sb, -, h⟩ := h
        split at h
        · have hr := Result.ok_injective h
          obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
          exact ⟨rfl, fun _ he => .inl he, fun _ he => .inl he⟩
        · rw [bind_eq_ok] at h; obtain ⟨vals, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨ia, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨⟨v, ia1⟩, -, h⟩ := h
          change (do
            let i7 ← smf.dec + 1#usize
            let i8 ← smf.bi + 1#usize
            let st1 ← certcheck_mach.path_check.src_must_facts_from ar f st next_blk ia1
            ok (true, ar, st1, { smf with bi := i8, idx := 0#usize, dec := i7, env := v })) = ok _ at h
          rw [bind_eq_ok] at h; obtain ⟨i7, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨st1, hst1, h⟩ := h
          have hr := Result.ok_injective h
          obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
          exact src_must_facts_from_below hst1

/-! ## `advance_smf_after_branch` and `maybe_advance_smf` frame and below -/

private theorem bind_ok_2 {α β γ} {x : Result (α × β)} {f : α → β → Result γ} {r : γ}
    (h : (do let (a, b) ← x; f a b) = ok r) : ∃ a b, x = ok (a, b) ∧ f a b = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b⟩, hx, h⟩ := h; exact ⟨a, b, hx, h⟩

private theorem bind_ok_3 {α β γ δ} {x : Result (α × β × γ)} {f : α → β → γ → Result δ} {r : δ}
    (h : (do let (a, b, c) ← x; f a b c) = ok r) : ∃ a b c, x = ok (a, b, c) ∧ f a b c = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c⟩, hx, h⟩ := h; exact ⟨a, b, c, hx, h⟩

private theorem bind_ok_4 {α β γ δ ε} {x : Result (α × β × γ × δ)}
    {f : α → β → γ → δ → Result ε} {r : ε}
    (h : (do let (a, b, c, d) ← x; f a b c d) = ok r) :
    ∃ a b c d, x = ok (a, b, c, d) ∧ f a b c d = ok r := by
  rw [bind_eq_ok] at h; obtain ⟨⟨a, b, c, d⟩, hx, h⟩ := h; exact ⟨a, b, c, d, hx, h⟩

/-- Helper: `certcheck_mach.contains` returning `true` implies membership in the slice. -/
private theorem contains_ok_true {xs : Slice Std.U32} {x : Std.U32}
    (h : certcheck_mach.contains xs x = ok true) : x ∈ xs.val := by
  unfold certcheck_mach.contains certcheck_mach.contains_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (p : Std.Usize × Bool) => certcheck_mach.contains_loop.body xs x p.1 p.2)
    (fun p => p.2 = true → x ∈ xs.val) (fun b => b = true → x ∈ xs.val)
    ?_ ?_ (0#usize, false) true (fun hf => by cases hf) h rfl
  · rintro ⟨i, f⟩ ⟨i', f'⟩ inv step
    simp only [certcheck_mach.contains_loop.body] at step
    by_cases hi : i < Slice.len xs
    · cases f
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at step
        rw [bind_eq_ok] at step; obtain ⟨y, hy, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨j, -, step⟩ := step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨-, rfl⟩ := e
        obtain ⟨hlt, hyv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
        intro hf
        have hyx : y = x := by simpa using hf
        rw [← hyx, hyv]; exact List.getElem_mem hlt
      · simp only [hi, ↓reduceIte] at step; exact absurd (Result.ok_injective step) (by simp)
    · simp only [hi, ↓reduceIte] at step; exact absurd (Result.ok_injective step) (by simp)
  · rintro ⟨i, f⟩ b inv step
    simp only [certcheck_mach.contains_loop.body] at step
    by_cases hi : i < Slice.len xs
    · cases f
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at step
        rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        exact absurd (Result.ok_injective step) (by simp)
      · simp only [hi, ↓reduceIte] at step
        have hb := ControlFlow.done.inj (Result.ok_injective step)
        subst hb; exact inv
    · simp only [hi, ↓reduceIte] at step
      have hb := ControlFlow.done.inj (Result.ok_injective step)
      subst hb; exact inv

/-- `record_must_tag_node` only modifies `tags` and `sizes`. -/
theorem record_must_tag_node_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {found : Std.U32} {tag : Std.U64} {min_sz : Std.I64}
    (h : certcheck_mach.path_check.record_must_tag_node ar st found tag min_sz = ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.record_must_tag_node at h
  split at h
  · have hr := Result.ok_injective h; subst hr; rfl
  · rw [bind_eq_ok] at h; obtain ⟨b, -, h⟩ := h
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h
      have hr := Result.ok_injective h; subst hr; rfl
    · simp only [ite_true] at h
      rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
      cases b1
      · simp only [Bool.false_eq_true, ite_false] at h
        unfold OnlyFactsChanged
        rw [bind_eq_ok] at h; obtain ⟨b2, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨v, -, h⟩ := h
        split at h
        · rw [bind_eq_ok] at h; obtain ⟨i, -, h⟩ := h
          split at h
          · rw [bind_eq_ok] at h; obtain ⟨v1, -, h⟩ := h
            have hr := Result.ok_injective h; subst hr; rfl
          · have hr := Result.ok_injective h; subst hr; rfl
        · have hr := Result.ok_injective h; subst hr; rfl
      · simp only [ite_true] at h
        have hr := Result.ok_injective h; subst hr; rfl

/-- `record_smf_must_tag` only modifies `st.tags` and `st.sizes`. -/
theorem record_smf_must_tag_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {env : Slice Std.U32} {ins : SsaInstr}
    (h : certcheck_mach.path_check.record_smf_must_tag ar st env ins = ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.record_smf_must_tag at h
  cases ins <;>
    first
    | (have hr := Result.ok_injective h; subst hr; rfl)
    | (repeat' (rw [bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h);
       exact record_must_tag_node_frame h)

/-- `smf_step_instr` only modifies `st.tags` and `st.sizes`. -/
theorem smf_step_instr_frame {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : SsaFunction} {ps : certcheck_mach.path_check.P}
    {st st' : certcheck_mach.MState} {smf smf' : certcheck_mach.path_check.SmfCur}
    {ins : SsaInstr} {r : Std.U8}
    (h : certcheck_mach.path_check.smf_step_instr ar f ps st smf ins = ok (r, ar', st', smf')) :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.smf_step_instr at h
  rw [bind_eq_ok] at h; obtain ⟨st1, htag, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨r1, smf1⟩, -, h⟩ := h
  change (if (r1 != 3#u8) = true then ok (r1, ar, st1, smf1) else do
    let (r2, ar1, smf2) ← certcheck_mach.path_check.smf_step_pure ar f smf1 ins
    ok (r2, ar1, st1, smf2)) = ok (r, ar', st', smf') at h
  split at h
  · have hr := Result.ok_injective h
    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
    exact record_smf_must_tag_frame htag
  · rw [bind_eq_ok] at h; obtain ⟨⟨r2, ar1, smf2⟩, -, h⟩ := h
    have hr := Result.ok_injective h
    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
    exact record_smf_must_tag_frame htag

/-- `advance_smf_after_branch_loop0` only modifies `st.tags` and `st.sizes`. -/
theorem advance_smf_after_branch_loop0_frame
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {st st' : certcheck_mach.MState}
    {smf : certcheck_mach.path_check.SmfCur} {work work' : Std.U64}
    {n0 hops steps : Std.Usize} {pause : Bool}
    {bi idx dec bar : Std.Usize} {done1 : Bool} {env : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0 ar f pc px ps st smf work n0 hops steps pause =
      ok (ar', st', bi, idx, dec, bar, done1, env, work')) :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
        certcheck_mach.path_check.SmfCur × Std.U64 × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0.body f pc px ps n0
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => OnlyFactsChanged st x.2.1)
    (fun r => OnlyFactsChanged st r.2.1)
    ?_ ?_ (ar, st, smf, work, hops, steps, pause) (ar', st', bi, idx, dec, bar, done1, env, work')
    rfl h
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ ⟨a2, s2, sm2, w2, h2, sp2, p2⟩ hfm step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hfm step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
              obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
            · rw [bind_eq_ok] at step; obtain ⟨i1, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
              · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  obtain ⟨r, a1', s1', sm1', hsi, step⟩ := bind_ok_4 step
                  have hfm' := hfm.trans (smf_step_instr_frame hsi)
                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                  · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm'
                  · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩ <;>
                      (rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm')
                · generalize b.term = tm at step
                  cases tm
                  case Branch cond then_bb then_args else_bb else_args =>
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                    · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                      · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                      · rw [bind_eq_ok] at step; obtain ⟨arm, -, step⟩ := step
                        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                        · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                        · rw [bind_eq_ok] at step; obtain ⟨i6, -, step⟩ := step
                          rw [bind_eq_ok] at step; obtain ⟨cond_node, -, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                          · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                          · rw [bind_eq_ok] at step; obtain ⟨d, -, step⟩ := step
                            obtain ⟨b1, ar1, work1, -, step⟩ := bind_ok_3 step
                            rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                            · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                              · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                              · rw [bind_eq_ok] at step; obtain ⟨b2, -, step⟩ := step
                                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                · obtain ⟨ar2, st1, smf1, took, hbr, step⟩ := bind_ok_4 step
                                  have hfm' : OnlyFactsChanged st st1 := by
                                    rw [ite_eq_iff] at hbr
                                    rcases hbr with ⟨_, hbr⟩ | ⟨_, hbr⟩ <;>
                                      (rw [bind_eq_ok] at hbr; obtain ⟨i7, -, hbr⟩ := hbr;
                                       rw [bind_eq_ok] at hbr; obtain ⟨⟨t1, a3, s2m, sm2m⟩, htb, hbr⟩ := hbr;
                                       have hr := Result.ok_injective hbr;
                                       rw [← (Prod.mk.inj (Prod.mk.inj hr).2).1];
                                       exact hfm.trans (smf_take_branch_frame htb).2)
                                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                  · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                                    rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm'
                                  · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm'
                                · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                            · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                  all_goals
                    repeat' first
                      | (rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm)
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (rw [bind_eq_ok] at step;
                         first
                           | (obtain ⟨⟨_, _⟩, -, step⟩ := step)
                           | (obtain ⟨_, -, step⟩ := step))
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · rw [hp, if_pos rfl] at step; nomatch Result.ok_injective step
    · rw [hdn, if_pos rfl] at step; nomatch Result.ok_injective step
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ r hfm step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hfm step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · nomatch Result.ok_injective step
            · rw [bind_eq_ok] at step; obtain ⟨i1, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · nomatch Result.ok_injective step
              · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step
                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                  · cases (Result.ok_injective step)
                  · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩ <;> cases (Result.ok_injective step)
                · generalize b.term = tm at step
                  cases tm <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step)
                      | (obtain ⟨_, _, _, -, step⟩ := bind_ok_3 step)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
          · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm
        · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm
      · rw [hp, if_pos rfl] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm
    · rw [hdn, if_pos rfl] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm

/-- `maybe_advance_smf` only modifies `st.tags` and `st.sizes`. -/
theorem maybe_advance_smf_frame
    {code : Std.U8} {is_branch_ev : Bool}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur} {work work' : Std.U64}
    (h : certcheck_mach.path_check.maybe_advance_smf code is_branch_ev ar f pc px ps st smf work =
      ok (st', smf', work')) :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.maybe_advance_smf at h
  rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · have hr := Result.ok_injective h
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr; rfl
      · rw [bind_eq_ok] at h; obtain ⟨ar_smf, -, h⟩ := h
        obtain ⟨_, s1, smf1, w1, hab, h⟩ := bind_ok_4 h
        rw [bind_eq_ok] at h; obtain ⟨⟨i, i1, i2, i3, b, v⟩, -, h⟩ := h
        have hr := Result.ok_injective h
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
        unfold certcheck_mach.path_check.advance_smf_after_branch at hab
        rw [bind_eq_ok] at hab
        obtain ⟨⟨a1, s2, bi, idx, dec, bar, dn, env, w2⟩, hl, hab⟩ := hab
        have hr2 := Result.ok_injective hab
        obtain ⟨-, rfl, -, -⟩ := Prod.mk.inj hr2
        exact advance_smf_after_branch_loop0_frame hl
    · have hr := Result.ok_injective h
      obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr; rfl
  · have hr := Result.ok_injective h
    obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr; rfl

/-- Every tag/size fact added to `st` (relative to `st0`) names a node already in `st0.terms`. -/
def OnlyTermsBelow (st0 st : certcheck_mach.MState) : Prop :=
  st.terms = st0.terms ∧
  (∀ e ∈ st.tags.val, e ∈ st0.tags.val ∨ e.1 ∈ st0.terms.val) ∧
  (∀ e ∈ st.sizes.val, e ∈ st0.sizes.val ∨ e.1 ∈ st0.terms.val)

theorem OnlyTermsBelow.refl (st : certcheck_mach.MState) : OnlyTermsBelow st st :=
  ⟨rfl, fun _ h => .inl h, fun _ h => .inl h⟩

theorem OnlyTermsBelow.trans {a b c : certcheck_mach.MState}
    (h1 : OnlyTermsBelow a b) (h2 : OnlyTermsBelow b c) : OnlyTermsBelow a c :=
  ⟨h2.1.trans h1.1,
    fun e he => (h2.2.1 e he).elim (h1.2.1 e) (fun ht => .inr (h1.1 ▸ ht)),
    fun e he => (h2.2.2 e he).elim (h1.2.2 e) (fun ht => .inr (h1.1 ▸ ht))⟩

/-- `record_must_tag_node` only adds tag/size facts whose node is already in `st.terms`. -/
theorem record_must_tag_node_terms {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {found : Std.U32} {tag : Std.U64} {min_sz : Std.I64}
    (h : certcheck_mach.path_check.record_must_tag_node ar st found tag min_sz = ok st') :
    OnlyTermsBelow st st' := by
  unfold certcheck_mach.path_check.record_must_tag_node at h
  split at h
  · have hr := Result.ok_injective h; subst hr; exact OnlyTermsBelow.refl _
  · rw [bind_eq_ok] at h; obtain ⟨b, hb, h⟩ := h
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h
      have hr := Result.ok_injective h; subst hr; exact OnlyTermsBelow.refl _
    · simp only [ite_true] at h
      have hmem : found ∈ st.terms.val := by
        simpa [alloc.vec.Vec.deref] using contains_ok_true hb
      rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
      cases b1
      · simp only [Bool.false_eq_true, ite_false] at h
        rw [bind_eq_ok] at h; obtain ⟨b2, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨v, hv, h⟩ := h
        have hv_mem : ∀ e ∈ v.val, e ∈ st.tags.val ∨ e.1 ∈ st.terms.val := by
          cases b2
          · rw [BeamcProofs.Ssa.push_ok _ _ _ hv]
            intro e he
            simp only [List.mem_append, List.mem_singleton] at he
            exact he.elim .inl (fun heq => .inr (heq ▸ hmem))
          · have hr := Result.ok_injective hv; subst hr; exact fun _ he => .inl he
        split at h
        · rw [bind_eq_ok] at h; obtain ⟨i, -, h⟩ := h
          split at h
          · rw [bind_eq_ok] at h; obtain ⟨v1, hv1, h⟩ := h
            have hr := Result.ok_injective h; subst hr
            refine ⟨rfl, hv_mem, ?_⟩
            rw [BeamcProofs.Ssa.push_ok _ _ _ hv1]
            intro e he
            simp only [List.mem_append, List.mem_singleton] at he
            exact he.elim .inl (fun heq => .inr (heq ▸ hmem))
          · have hr := Result.ok_injective h; subst hr
            exact ⟨rfl, hv_mem, fun _ he => .inl he⟩
        · have hr := Result.ok_injective h; subst hr
          exact ⟨rfl, hv_mem, fun _ he => .inl he⟩
      · simp only [ite_true] at h
        have hr := Result.ok_injective h; subst hr; exact OnlyTermsBelow.refl _

/-- `record_smf_must_tag` only adds tag/size facts whose node is already in `st.terms`. -/
theorem record_smf_must_tag_terms {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {env : Slice Std.U32} {ins : SsaInstr}
    (h : certcheck_mach.path_check.record_smf_must_tag ar st env ins = ok st') :
    OnlyTermsBelow st st' := by
  unfold certcheck_mach.path_check.record_smf_must_tag at h
  cases ins <;>
    first
    | (have hr := Result.ok_injective h; subst hr; exact OnlyTermsBelow.refl _)
    | (repeat' (rw [bind_eq_ok] at h; obtain ⟨_, -, h⟩ := h);
       exact record_must_tag_node_terms h)

/-- `smf_step_instr` only adds tag/size facts whose node is already in `st.terms`. -/
theorem smf_step_instr_terms {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : SsaFunction} {ps : certcheck_mach.path_check.P}
    {st st' : certcheck_mach.MState} {smf smf' : certcheck_mach.path_check.SmfCur}
    {ins : SsaInstr} {r : Std.U8}
    (h : certcheck_mach.path_check.smf_step_instr ar f ps st smf ins = ok (r, ar', st', smf')) :
    OnlyTermsBelow st st' := by
  unfold certcheck_mach.path_check.smf_step_instr at h
  rw [bind_eq_ok] at h; obtain ⟨st1, htag, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨r1, smf1⟩, -, h⟩ := h
  change (if (r1 != 3#u8) = true then ok (r1, ar, st1, smf1) else do
    let (r2, ar1, smf2) ← certcheck_mach.path_check.smf_step_pure ar f smf1 ins
    ok (r2, ar1, st1, smf2)) = ok (r, ar', st', smf') at h
  split at h
  · have hr := Result.ok_injective h
    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
    exact record_smf_must_tag_terms htag
  · rw [bind_eq_ok] at h; obtain ⟨⟨r2, ar1, smf2⟩, -, h⟩ := h
    have hr := Result.ok_injective h
    obtain ⟨-, -, rfl, -⟩ := Prod.mk.inj hr
    exact record_smf_must_tag_terms htag

/-- `advance_smf_after_branch_loop0` only adds tag/size facts whose nodes are already in `st.terms`. -/
theorem advance_smf_after_branch_loop0_terms
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {st st' : certcheck_mach.MState}
    {smf : certcheck_mach.path_check.SmfCur} {work work' : Std.U64}
    {n0 hops steps : Std.Usize} {pause : Bool}
    {bi idx dec bar : Std.Usize} {done1 : Bool} {env : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.advance_smf_after_branch_loop0 ar f pc px ps st smf work n0 hops steps pause =
      ok (ar', st', bi, idx, dec, bar, done1, env, work')) :
    OnlyTermsBelow st st' := by
  unfold certcheck_mach.path_check.advance_smf_after_branch_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
        certcheck_mach.path_check.SmfCur × Std.U64 × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.advance_smf_after_branch_loop0.body f pc px ps n0
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => OnlyTermsBelow st x.2.1)
    (fun r => OnlyTermsBelow st r.2.1)
    ?_ ?_ (ar, st, smf, work, hops, steps, pause) (ar', st', bi, idx, dec, bar, done1, env, work')
    (OnlyTermsBelow.refl st) h
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ ⟨a2, s2, sm2, w2, h2, sp2, p2⟩ hfm step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hfm step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · have hr := ControlFlow.cont.inj (Result.ok_injective step)
              obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
            · rw [bind_eq_ok] at step; obtain ⟨i1, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · have hr := ControlFlow.cont.inj (Result.ok_injective step)
                obtain ⟨-, rfl, -⟩ := Prod.mk.inj hr; exact hfm
              · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  obtain ⟨r, a1', s1', sm1', hsi, step⟩ := bind_ok_4 step
                  have hfm' := hfm.trans (smf_step_instr_terms hsi)
                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                  · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm'
                  · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩ <;>
                      (rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm')
                · generalize b.term = tm at step
                  cases tm
                  case Branch cond then_bb then_args else_bb else_args =>
                    rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                    · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                    · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                      · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                      · rw [bind_eq_ok] at step; obtain ⟨arm, -, step⟩ := step
                        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                        · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                        · rw [bind_eq_ok] at step; obtain ⟨i6, -, step⟩ := step
                          rw [bind_eq_ok] at step; obtain ⟨cond_node, -, step⟩ := step
                          rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                          · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                          · rw [bind_eq_ok] at step; obtain ⟨d, -, step⟩ := step
                            obtain ⟨b1, ar1, work1, -, step⟩ := bind_ok_3 step
                            rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                            · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                              · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                              · rw [bind_eq_ok] at step; obtain ⟨b2, -, step⟩ := step
                                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                · obtain ⟨ar2, st1, smf1, took, hbr, step⟩ := bind_ok_4 step
                                  have hfm' : OnlyTermsBelow st st1 := by
                                    rw [ite_eq_iff] at hbr
                                    rcases hbr with ⟨_, hbr⟩ | ⟨_, hbr⟩ <;>
                                      (rw [bind_eq_ok] at hbr; obtain ⟨i7, -, hbr⟩ := hbr;
                                       rw [bind_eq_ok] at hbr; obtain ⟨⟨t1, a3, s2m, sm2m⟩, htb, hbr⟩ := hbr;
                                       have hr := Result.ok_injective hbr;
                                       rw [← (Prod.mk.inj (Prod.mk.inj hr).2).1];
                                       have hbt := smf_take_branch_below htb;
                                       exact hfm.trans ⟨hbt.1,
                                         fun e he => (hbt.2.1 e he).imp_right And.left,
                                         fun e he => (hbt.2.2 e he).imp_right And.left⟩)
                                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                                  · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
                                    rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm'
                                  · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm'
                                · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                            · rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm
                  all_goals
                    repeat' first
                      | (rw [← (Prod.mk.inj (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2).1]; exact hfm)
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (rw [bind_eq_ok] at step;
                         first
                           | (obtain ⟨⟨_, _⟩, -, step⟩ := step)
                           | (obtain ⟨_, -, step⟩ := step))
          · nomatch Result.ok_injective step
        · nomatch Result.ok_injective step
      · rw [hp, if_pos rfl] at step; nomatch Result.ok_injective step
    · rw [hdn, if_pos rfl] at step; nomatch Result.ok_injective step
  · rintro ⟨a1, s1, sm1, w1, h1, sp1, p1⟩ r hfm step
    unfold certcheck_mach.path_check.advance_smf_after_branch_loop0.body at step
    dsimp only at hfm step ⊢
    cases hdn : sm1.done
    · rw [hdn, if_neg Bool.false_ne_true] at step
      cases hp : p1
      · rw [hp, if_neg Bool.false_ne_true] at step
        rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
        · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
          · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
            · nomatch Result.ok_injective step
            · rw [bind_eq_ok] at step; obtain ⟨i1, -, step⟩ := step
              rw [bind_eq_ok] at step; obtain ⟨blk, -, step⟩ := step
              rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
              · nomatch Result.ok_injective step
              · rw [bind_eq_ok] at step; obtain ⟨b, -, step⟩ := step
                rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                · rw [bind_eq_ok] at step; obtain ⟨steps1, -, step⟩ := step
                  rw [bind_eq_ok] at step; obtain ⟨ins, -, step⟩ := step
                  obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step
                  rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩
                  · cases (Result.ok_injective step)
                  · rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩ <;> cases (Result.ok_injective step)
                · generalize b.term = tm at step
                  cases tm <;>
                    (repeat' first
                      | (cases (Result.ok_injective step))
                      | (rw [ite_eq_iff] at step; rcases step with ⟨_, step⟩ | ⟨_, step⟩)
                      | (obtain ⟨_, _, _, _, -, step⟩ := bind_ok_4 step)
                      | (obtain ⟨_, _, _, -, step⟩ := bind_ok_3 step)
                      | (obtain ⟨_, _, -, step⟩ := bind_ok_2 step)
                      | (rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step))
          · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm
        · have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm
      · rw [hp, if_pos rfl] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm
    · rw [hdn, if_pos rfl] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step); subst hr; exact hfm

/-- `maybe_advance_smf` only adds tag/size facts whose nodes are already in `st.terms`. -/
theorem maybe_advance_smf_terms
    {code : Std.U8} {is_branch_ev : Bool}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {st st' : certcheck_mach.MState}
    {smf smf' : certcheck_mach.path_check.SmfCur} {work work' : Std.U64}
    (h : certcheck_mach.path_check.maybe_advance_smf code is_branch_ev ar f pc px ps st smf work =
      ok (st', smf', work')) :
    OnlyTermsBelow st st' := by
  unfold certcheck_mach.path_check.maybe_advance_smf at h
  rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [ite_eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · have hr := Result.ok_injective h
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr; exact OnlyTermsBelow.refl _
      · rw [bind_eq_ok] at h; obtain ⟨ar_smf, -, h⟩ := h
        obtain ⟨_, s1, smf1, w1, hab, h⟩ := bind_ok_4 h
        rw [bind_eq_ok] at h; obtain ⟨⟨i, i1, i2, i3, b, v⟩, -, h⟩ := h
        have hr := Result.ok_injective h
        obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr
        unfold certcheck_mach.path_check.advance_smf_after_branch at hab
        rw [bind_eq_ok] at hab
        obtain ⟨⟨a1, s2, bi, idx, dec, bar, dn, env, w2⟩, hl, hab⟩ := hab
        have hr2 := Result.ok_injective hab
        obtain ⟨-, rfl, -, -⟩ := Prod.mk.inj hr2
        exact advance_smf_after_branch_loop0_terms hl
    · have hr := Result.ok_injective h
      obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr; exact OnlyTermsBelow.refl _
  · have hr := Result.ok_injective h
    obtain ⟨rfl, -, -⟩ := Prod.mk.inj hr; exact OnlyTermsBelow.refl _

end BeamcProofs.CertCheck.SrcMustFacts
