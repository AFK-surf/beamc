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
    {orig_v : Std.U32} {tag : Std.U64} {min_sz : Std.I64} {check_allow : Bool} {allow : Slice Bool}
    (h : certcheck_mach.path_check.record_must_tag ar st orig_v tag min_sz check_allow allow = ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.record_must_tag at h
  by_cases hnone : orig_v = ssa_sym.sym.NONE
  · rw [if_pos hnone] at h; have hr := Result.ok_injective h; subst hr; rfl
  · rw [if_neg hnone] at h
    cases check_allow
    · simp only [Bool.false_eq_true, ite_false] at h
      rw [bind_eq_ok] at h; obtain ⟨i, -, h⟩ := h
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
    · simp only [ite_true] at h
      rw [bind_eq_ok] at h; obtain ⟨i0, -, h⟩ := h
      by_cases hge : i0 >= Slice.len allow
      · simp only [hge, ite_true] at h
        have hr := Result.ok_injective h; subst hr; rfl
      · simp only [hge, ite_false] at h
        rw [bind_eq_ok] at h; obtain ⟨i2a, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨ba, -, h⟩ := h
        cases ba
        · simp only [Bool.false_eq_true, ite_false] at h
          have hr := Result.ok_injective h; subst hr; rfl
        · simp only [ite_true] at h
          rw [bind_eq_ok] at h; obtain ⟨i, -, h⟩ := h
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

private theorem record_must_tag_loop2_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v : alloc.vec.Vec Std.U32} {orig_v found out : Std.U32} {i : Std.Usize}
    (h : certcheck_mach.path_check.record_must_tag_loop2 ar v orig_v found i = ok out) :
    FoundSpec ar v orig_v found out := by
  unfold certcheck_mach.path_check.record_must_tag_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun i1 => certcheck_mach.path_check.record_must_tag_loop2.body ar v orig_v found i1)
    (fun _ => True)
    (fun r => FoundSpec ar v orig_v found r)
    (fun _ _ _ _ => trivial)
    (fun i1 r _ step => ?_)
    i out trivial h
  unfold certcheck_mach.path_check.record_must_tag_loop2.body at step
  dsimp only at step
  split at step
  · rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨n, hn, step⟩ := step
    obtain ⟨hwl, hweq⟩ := vidx_ok _ _ _ hw
    cases n <;> dsimp only at step
    case Val u =>
      split at step
      · rename_i heq
        subst heq
        have hr := ControlFlow.done.inj (Result.ok_injective step)
        subst hr
        refine .inr ⟨by rw [hweq]; exact List.getElem_mem hwl, ?_⟩
        exact BeamcProofs.CertCheck.ArenaFacts.get_ok hn
      · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        nomatch Result.ok_injective step
    all_goals
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
  · have hr := ControlFlow.done.inj (Result.ok_injective step)
    subst hr; exact .inl rfl

private theorem record_must_tag_loop3_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v : alloc.vec.Vec Std.U32} {orig_v found out : Std.U32} {i : Std.Usize}
    (h : certcheck_mach.path_check.record_must_tag_loop3 ar v orig_v found i = ok out) :
    FoundSpec ar v orig_v found out := by
  unfold certcheck_mach.path_check.record_must_tag_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun i1 => certcheck_mach.path_check.record_must_tag_loop3.body ar v orig_v found i1)
    (fun _ => True)
    (fun r => FoundSpec ar v orig_v found r)
    (fun _ _ _ _ => trivial)
    (fun i1 r _ step => ?_)
    i out trivial h
  unfold certcheck_mach.path_check.record_must_tag_loop3.body at step
  dsimp only at step
  split at step
  · rw [bind_eq_ok] at step; obtain ⟨w, hw, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨n, hn, step⟩ := step
    obtain ⟨hwl, hweq⟩ := vidx_ok _ _ _ hw
    cases n <;> dsimp only at step
    case Val u =>
      split at step
      · rename_i heq
        subst heq
        have hr := ControlFlow.done.inj (Result.ok_injective step)
        subst hr
        refine .inr ⟨by rw [hweq]; exact List.getElem_mem hwl, ?_⟩
        exact BeamcProofs.CertCheck.ArenaFacts.get_ok hn
      · rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        nomatch Result.ok_injective step
    all_goals
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
  · have hr := ControlFlow.done.inj (Result.ok_injective step)
    subst hr; exact .inl rfl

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
fact names a `Node.Val orig_v` node already in `st.terms`, with `orig_v ≠ NONE` and not marked raw
(and when `check_allow = true`, `allow.val[orig_v.val]? = some true`). -/
theorem record_must_tag_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {orig_v : Std.U32} {tag : Std.U64} {min_sz : Std.I64} {check_allow : Bool} {allow : Slice Bool}
    (h : certcheck_mach.path_check.record_must_tag ar st orig_v tag min_sz check_allow allow = ok st') :
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨
      (e.1 ∈ st.terms.val ∧ ar.nodes.val[e.1.val]? = some (.Val orig_v) ∧ e.2 = tag ∧
        orig_v ≠ ssa_sym.sym.NONE ∧ st.raw.val[orig_v.val]? ≠ some true ∧
        (check_allow = true → allow.val[orig_v.val]? = some true))) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨
      (e.1 ∈ st.terms.val ∧ ar.nodes.val[e.1.val]? = some (.Val orig_v) ∧ e.2 = min_sz ∧
        0 < min_sz.val ∧ orig_v ≠ ssa_sym.sym.NONE ∧ st.raw.val[orig_v.val]? ≠ some true ∧
        (check_allow = true → allow.val[orig_v.val]? = some true))) := by
  unfold certcheck_mach.path_check.record_must_tag at h
  by_cases hne : orig_v = ssa_sym.sym.NONE
  · rw [if_pos hne] at h
    have hr := Result.ok_injective h; subst hr
    exact ⟨fun _ he => .inl he, fun _ he => .inl he⟩
  · rw [if_neg hne] at h
    cases check_allow
    · simp only [Bool.false_eq_true, ite_false] at h
      rw [bind_eq_ok] at h; obtain ⟨i, hi, h⟩ := h
      have hi_val : i.val = orig_v.val := by
        have := Result.ok_injective hi; subst this; exact BeamcProofs.Ssa.cast_usize orig_v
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
            rw [← hi2_val, List.getElem?_eq_getElem hbl, ← hbeq]; simp
          rw [bind_eq_ok] at h; obtain ⟨found, hfound, h⟩ := h
          obtain ⟨ht, hz⟩ := record_must_tag_tail (record_must_tag_loop2_spec hfound) h
          exact ⟨fun e he => (ht e he).imp id fun ⟨m, g, eq⟩ => ⟨m, g, eq, hne, hnotraw, by simp⟩,
            fun e he => (hz e he).imp id fun ⟨m, g, eq, hpos⟩ => ⟨m, g, eq, hpos, hne, hnotraw, by simp⟩⟩
        · simp only [ite_true] at h
          have hr := Result.ok_injective h; subst hr
          exact ⟨fun _ he => .inl he, fun _ he => .inl he⟩
      · rename_i hge
        have hnotraw : st.raw.val[orig_v.val]? ≠ some true := by
          have : ¬ (orig_v.val < st.raw.val.length) := by scalar_tac
          simp [List.getElem?_eq_none (Nat.le_of_not_lt this)]
        rw [bind_eq_ok] at h; obtain ⟨found, hfound, h⟩ := h
        obtain ⟨ht, hz⟩ := record_must_tag_tail (record_must_tag_loop3_spec hfound) h
        exact ⟨fun e he => (ht e he).imp id fun ⟨m, g, eq⟩ => ⟨m, g, eq, hne, hnotraw, by simp⟩,
          fun e he => (hz e he).imp id fun ⟨m, g, eq, hpos⟩ => ⟨m, g, eq, hpos, hne, hnotraw, by simp⟩⟩
    · simp only [ite_true] at h
      rw [bind_eq_ok] at h; obtain ⟨i0, hi0, h⟩ := h
      have hi0_val : i0.val = orig_v.val := by
        have := Result.ok_injective hi0; subst this; exact BeamcProofs.Ssa.cast_usize orig_v
      by_cases hge : i0 >= Slice.len allow
      · simp only [hge, ite_true] at h
        have hr := Result.ok_injective h; subst hr
        exact ⟨fun _ he => .inl he, fun _ he => .inl he⟩
      · simp only [hge, ite_false] at h
        rw [bind_eq_ok] at h; obtain ⟨i2a, hi2a, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨ba, hba, h⟩ := h
        have hi2a_val : i2a.val = orig_v.val := by
          have := Result.ok_injective hi2a; subst this; exact BeamcProofs.Ssa.cast_usize orig_v
        have hlt_a : i2a.val < allow.length := by
          have : i0.val < allow.length := by scalar_tac
          omega
        have hba_eq : allow.val[i2a.val]? = some ba := by
          have hsp := Slice.index_usize_spec allow i2a hlt_a
          rw [hba] at hsp
          have hval : ba = allow.val[i2a.val]'hlt_a := (WP.spec_ok ba).mp hsp
          rw [List.getElem?_eq_getElem hlt_a, hval]
        cases ba
        · simp only [Bool.false_eq_true, ite_false] at h
          have hr := Result.ok_injective h; subst hr
          exact ⟨fun _ he => .inl he, fun _ he => .inl he⟩
        · have hall : allow.val[orig_v.val]? = some true := by
            rwa [← hi2a_val]
          simp only [ite_true] at h
          rw [bind_eq_ok] at h; obtain ⟨i, hi, h⟩ := h
          have hi_val : i.val = orig_v.val := by
            have := Result.ok_injective hi; subst this; exact BeamcProofs.Ssa.cast_usize orig_v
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
                rw [← hi2_val, List.getElem?_eq_getElem hbl, ← hbeq]; simp
              rw [bind_eq_ok] at h; obtain ⟨found, hfound, h⟩ := h
              obtain ⟨ht, hz⟩ := record_must_tag_tail (record_must_tag_loop0_spec hfound) h
              exact ⟨fun e he => (ht e he).imp id fun ⟨m, g, eq⟩ => ⟨m, g, eq, hne, hnotraw, fun _ => hall⟩,
                fun e he => (hz e he).imp id fun ⟨m, g, eq, hpos⟩ => ⟨m, g, eq, hpos, hne, hnotraw, fun _ => hall⟩⟩
            · simp only [ite_true] at h
              have hr := Result.ok_injective h; subst hr
              exact ⟨fun _ he => .inl he, fun _ he => .inl he⟩
          · rename_i hge2
            have hnotraw : st.raw.val[orig_v.val]? ≠ some true := by
              have : ¬ (orig_v.val < st.raw.val.length) := by scalar_tac
              simp [List.getElem?_eq_none (Nat.le_of_not_lt this)]
            rw [bind_eq_ok] at h; obtain ⟨found, hfound, h⟩ := h
            obtain ⟨ht, hz⟩ := record_must_tag_tail (record_must_tag_loop1_spec hfound) h
            exact ⟨fun e he => (ht e he).imp id fun ⟨m, g, eq⟩ => ⟨m, g, eq, hne, hnotraw, fun _ => hall⟩,
              fun e he => (hz e he).imp id fun ⟨m, g, eq, hpos⟩ => ⟨m, g, eq, hpos, hne, hnotraw, fun _ => hall⟩⟩

/-- `record_must_tag` only keeps existing facts or adds entries whose node is already in `st.terms`
and present in `ar.nodes`. -/
theorem record_must_tag_mem {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {orig_v : Std.U32} {tag : Std.U64} {min_sz : Std.I64} {check_allow : Bool} {allow : Slice Bool}
    (h : certcheck_mach.path_check.record_must_tag ar st orig_v tag min_sz check_allow allow = ok st') :
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨
      (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length ∧ e.2 = tag)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨
      (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length ∧ e.2 = min_sz)) := by
  obtain ⟨ht, hz⟩ := record_must_tag_spec h
  refine ⟨fun e he => (ht e he).imp id fun ⟨m, g, eq, _, _, _⟩ => ⟨m, ?_, eq⟩,
    fun e he => (hz e he).imp id fun ⟨m, g, eq, _, _, _, _⟩ => ⟨m, ?_, eq⟩⟩
  · by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at g
  · by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at g

/-- `src_must_facts_at_loop0` only keeps `st.tags` / `st.sizes` or adds nodes already in `ar.nodes`. -/
theorem src_must_facts_at_loop0_below {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {check_allow : Bool} {allow : Slice Bool} {blk idx : Std.Usize}
    {aliases : alloc.vec.Vec (Std.U32 × Std.U32)} {steps jumps : Std.Usize} {done1 : Bool}
    (h : certcheck_mach.path_check.src_must_facts_at_in_loop0 ar f st check_allow allow blk idx aliases steps jumps done1 =
      ok st') :
    st'.terms = st.terms ∧
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) := by
  unfold certcheck_mach.path_check.src_must_facts_at_in_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : certcheck_mach.MState × Std.Usize × Std.Usize ×
        alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.src_must_facts_at_in_loop0.body ar f check_allow allow x.1 x.2.1 x.2.2.1 x.2.2.2.1
        x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => x.1.terms = st.terms ∧
      (∀ e ∈ x.1.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
      (∀ e ∈ x.1.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)))
    (fun r => r.terms = st.terms ∧
      (∀ e ∈ r.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
      (∀ e ∈ r.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)))
    ?_ ?_ (st, blk, idx, aliases, steps, jumps, done1) st'
    ⟨rfl, fun _ he => .inl he, fun _ he => .inl he⟩ h
  · rintro ⟨s1, b1, i1, al1, sp1, jp1, d1⟩ ⟨s2, b2, i2, al2, sp2, jp2, d2⟩ ⟨htm1, ht1, hz1⟩ step
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0.body at step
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
              change (do let idx1 ← i1 + 1#usize; ok (cont (sMid, b1, idx1, alMid, sp2', jp1, dMid))) = ok (cont (s2, b2, i2, al2, sp2, jp2, d2)) at step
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
  · rintro ⟨s1, b1, i1, al1, sp1, jp1, d1⟩ r hinv step
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0.body at step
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
              change (do let idx1 ← i1 + 1#usize; ok (cont (sM, b1, idx1, aM, spM, jp1, dM))) = ok (done r) at step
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
    unfold certcheck_mach.path_check.src_must_facts certcheck_mach.path_check.src_must_facts_at at h
    rw [bind_eq_ok] at h; obtain ⟨s, -, h⟩ := h
    exact src_must_facts_at_loop0_below h
  · rw [if_neg hci] at h
    have hr := Result.ok_injective h; subst hr
    exact ⟨rfl, fun _ he => .inl he, fun _ he => .inl he⟩

/-- `src_must_facts_at_loop0` only modifies `tags` and `sizes`. -/
theorem src_must_facts_at_loop0_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {check_allow : Bool} {allow : Slice Bool} {blk idx : Std.Usize}
    {aliases : alloc.vec.Vec (Std.U32 × Std.U32)} {steps jumps : Std.Usize} {done1 : Bool}
    (h : certcheck_mach.path_check.src_must_facts_at_in_loop0 ar f st check_allow allow blk idx aliases steps jumps done1 =
      ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.src_must_facts_at_in_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : certcheck_mach.MState × Std.Usize × Std.Usize ×
        alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.src_must_facts_at_in_loop0.body ar f check_allow allow x.1 x.2.1 x.2.2.1 x.2.2.2.1
        x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => OnlyFactsChanged st x.1)
    (fun r => OnlyFactsChanged st r)
    ?_ ?_ (st, blk, idx, aliases, steps, jumps, done1) st' (OnlyFactsChanged.refl st) h
  · rintro ⟨s1, b1, i1, al1, sp1, jp1, d1⟩ ⟨s2, b2, i2, al2, sp2, jp2, d2⟩ hinv step
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0.body at step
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
              change (do let idx1 ← i1 + 1#usize; ok (cont (sMid, b1, idx1, alMid, sp2', jp1, dMid))) = ok (cont (s2, b2, i2, al2, sp2, jp2, d2)) at step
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
  · rintro ⟨s1, b1, i1, al1, sp1, jp1, d1⟩ r hinv step
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0.body at step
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
              change (do let idx1 ← i1 + 1#usize; ok (cont (sM, b1, idx1, aM, spM, jp1, dM))) = ok (done r) at step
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
theorem src_must_facts_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk : Std.Usize}
    (h : certcheck_mach.path_check.src_must_facts ar f st start_blk = ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.src_must_facts certcheck_mach.path_check.src_must_facts_at at h
  rw [bind_eq_ok] at h; obtain ⟨s, -, h⟩ := h
  exact src_must_facts_at_loop0_frame h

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

/-- `src_must_facts_at_loop0_loop0` resolves `args[0..next_params.len]` using `aliases`. -/
theorem src_must_facts_at_loop0_loop0_spec
    {aliases : alloc.vec.Vec (Std.U32 × Std.U32)}
    {args next_params : alloc.vec.Vec ValId}
    {resolved out : alloc.vec.Vec Std.U32} {i : Std.Usize}
    (hi : i.val ≤ next_params.val.length)
    (h : certcheck_mach.path_check.src_must_facts_at_in_loop0_loop0
      aliases args next_params resolved i = ok out) :
    resolved.val.length + (next_params.val.length - i.val) ≤ out.val.length ∧
    ∀ j, j < next_params.val.length - i.val →
      ∃ vi, args.val[i.val + j]? = some vi ∧
        out.val[resolved.val.length + j]? = some
          (match (aliases.val.reverse.find? (fun p => p.1 == vi)) with
            | some (_, ov) => ov
            | none => vi) := by
  unfold certcheck_mach.path_check.src_must_facts_at_in_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.src_must_facts_at_in_loop0_loop0.body aliases args next_params x.1 x.2)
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
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0_loop0.body at step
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
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0_loop0.body at step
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

/-- `src_must_facts_at_loop0_loop1` appends `(next_params[j], resolved[j])` onto `aliases`. -/
theorem src_must_facts_at_loop0_loop1_spec
    {aliases out : alloc.vec.Vec (Std.U32 × Std.U32)}
    {next_params : alloc.vec.Vec ValId}
    {resolved : alloc.vec.Vec Std.U32} {j : Std.Usize}
    (hj : j.val ≤ next_params.val.length)
    (h : certcheck_mach.path_check.src_must_facts_at_in_loop0_loop1
      aliases next_params resolved j = ok out) :
    ∃ added, out.val = aliases.val ++ added ∧
      added.length = next_params.val.length - j.val ∧
      ∀ k, k < added.length →
        ∃ pk rk, next_params.val[j.val + k]? = some pk ∧ resolved.val[j.val + k]? = some rk ∧
          added[k]? = some (pk, rk) := by
  unfold certcheck_mach.path_check.src_must_facts_at_in_loop0_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.path_check.src_must_facts_at_in_loop0_loop1.body next_params resolved x.1 x.2)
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
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0_loop1.body at step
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
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0_loop1.body at step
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
    (e.1 ∈ st0.terms.val ∧ ∃ ov, ar.nodes.val[e.1.val]? = some (.Val ov) ∧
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
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases ht e he with h | ⟨hm, _⟩
    · rw [ht0] at h; cases h
    · exact hterm e.1 hm
  · intro e he
    rcases hz e he with h | ⟨hm, _⟩
    · rw [hz0] at h; cases h
    · exact hterm e.1 hm
  · intro w v _ hvn
    refine ⟨?_, ?_⟩
    · intro e he hweq
      subst hweq
      rcases ht e he with h | ⟨hm, ov, hnode, hne, hnotraw, hp⟩
      · rw [ht0] at h; cases h
      · exact (hp v (hcorr e.1 ov v hm hnode hne hnotraw hvn)).2
    · intro e he hweq
      subst hweq
      rcases hz e he with h | ⟨hm, ov, hnode, hne, hnotraw, hsz⟩
      · rw [hz0] at h; cases h
      · exact hsz v (hcorr e.1 ov v hm hnode hne hnotraw hvn)

/-- Upgrade `NodeFacts ar st0 vn` across a `src_must_facts_at` run given `TagsSound` and
`SizesSound` on the added entries. -/
theorem nodeFacts_of_sound_at {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st0 st' : certcheck_mach.MState}
    {entryVal : Std.U32 → Option FullVal}
    {vn : Nat → Option (ValType × FullVal)}
    (hnf0 : NodeFacts ar st0 vn)
    (ht : TagsSound ar st0 entryVal st'.tags.val)
    (hz : SizesSound ar st0 entryVal st'.sizes.val)
    (hterm : ∀ w ∈ st0.terms.val, w.val < ar.nodes.val.length)
    (hcorr : ∀ (w ov : Std.U32) v, w ∈ st0.terms.val →
      ar.nodes.val[w.val]? = some (.Val ov) →
      ov ≠ ssa_sym.sym.NONE → st0.raw.val[ov.val]? ≠ some true →
      vn w.val = some (.Term, v) → entryVal ov = some v) :
    NodeFacts ar st' vn := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases ht e he with h | ⟨hm, _⟩
    · exact hnf0.tagsIn e h
    · exact hterm e.1 hm
  · intro e he
    rcases hz e he with h | ⟨hm, _⟩
    · exact hnf0.sizesIn e h
    · exact hterm e.1 hm
  · intro w v hty hvn
    refine ⟨?_, ?_⟩
    · intro e he hweq
      subst hweq
      rcases ht e he with h | ⟨hm, ov, hnode, hne, hnotraw, hp⟩
      · exact (hnf0.val e.1 v hty hvn).1 e h rfl
      · exact (hp v (hcorr e.1 ov v hm hnode hne hnotraw hvn)).2
    · intro e he hweq
      subst hweq
      rcases hz e he with h | ⟨hm, ov, hnode, hne, hnotraw, hsz⟩
      · exact (hnf0.val e.1 v hty hvn).2 e h rfl
      · exact hsz v (hcorr e.1 ov v hm hnode hne hnotraw hvn)

/-- `record_must_tag` preserves `TagsSound` and `SizesSound` when the recorded tag (and optional
minimum tuple size) holds of `entryVal orig_v` (or when `check_allow = true`, only on `allow`). -/
theorem record_must_tag_sound
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st0 st st' : certcheck_mach.MState}
    {entryVal : Std.U32 → Option FullVal}
    {orig_v : Std.U32} {tag : Std.U64} {min_sz : Std.I64} {check_allow : Bool} {allow : Slice Bool}
    (htm : st.terms = st0.terms) (hraw : st.raw = st0.raw)
    (ht : TagsSound ar st0 entryVal st.tags.val)
    (hz : SizesSound ar st0 entryVal st.sizes.val)
    (htag : orig_v ≠ ssa_sym.sym.NONE → st0.raw.val[orig_v.val]? ≠ some true →
      (check_allow = true → allow.val[orig_v.val]? = some true) →
      ∀ v, entryVal orig_v = some v → BeamcProofs.SsaSym.valLane v = .Term ∧ ptag v = tag.val)
    (hsz : 0 < min_sz.val → orig_v ≠ ssa_sym.sym.NONE → st0.raw.val[orig_v.val]? ≠ some true →
      (check_allow = true → allow.val[orig_v.val]? = some true) →
      ∀ v, entryVal orig_v = some v → ∃ es, v = .tuple es ∧ min_sz.val ≤ es.length + 1)
    (h : certcheck_mach.path_check.record_must_tag ar st orig_v tag min_sz check_allow allow = ok st') :
    TagsSound ar st0 entryVal st'.tags.val ∧ SizesSound ar st0 entryVal st'.sizes.val := by
  obtain ⟨ht', hz'⟩ := record_must_tag_spec h
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rcases ht' e he with hold | ⟨hm, hnode, heq, hne, hnr, hall⟩
    · exact ht e hold
    · rw [htm] at hm; rw [hraw] at hnr; subst heq
      exact .inr ⟨hm, orig_v, hnode, hne, hnr, htag hne hnr hall⟩
  · rcases hz' e he with hold | ⟨hm, hnode, heq, hpos, hne, hnr, hall⟩
    · exact hz e hold
    · rw [htm] at hm; rw [hraw] at hnr; subst heq
      exact .inr ⟨hm, orig_v, hnode, hne, hnr, hsz hpos hne hnr hall⟩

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

/-- Soundness of `src_must_facts_at_loop0` given a `PrefixSound` contract. -/
theorem src_must_facts_at_loop0_sound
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
    (h : certcheck_mach.path_check.src_must_facts_at_in_loop0 ar f st check_allow allow blk idx aliases steps jumps done1 =
      ok st') :
    TagsSound ar st0 entryVal st'.tags.val ∧ SizesSound ar st0 entryVal st'.sizes.val := by
  unfold certcheck_mach.path_check.src_must_facts_at_in_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : certcheck_mach.MState × Std.Usize × Std.Usize ×
        alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize × Std.Usize × Bool) =>
      certcheck_mach.path_check.src_must_facts_at_in_loop0.body ar f check_allow allow x.1 x.2.1 x.2.2.1 x.2.2.2.1
        x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (fun x => x.1.terms = st0.terms ∧ x.1.raw = st0.raw ∧
      TagsSound ar st0 entryVal x.1.tags.val ∧
      SizesSound ar st0 entryVal x.1.sizes.val ∧
      (x.2.2.2.2.2.2 = false → ps.At x.2.1.val x.2.2.1.val x.2.2.2.1.val))
    (fun r => TagsSound ar st0 entryVal r.tags.val ∧ SizesSound ar st0 entryVal r.sizes.val)
    ?_ ?_ (st, blk, idx, aliases, steps, jumps, done1) st'
    ⟨htm0, hraw0, ht0, hz0, hat0⟩ h
  · rintro ⟨s1, b1, i1, al1, sp1, jp1, d1⟩ ⟨s2, b2, i2, al2, sp2, jp2, d2⟩
      ⟨htm1, hraw1, ht1, hz1, hat1⟩ step
    dsimp only at htm1 hraw1 ht1 hz1 hat1
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0.body at step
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
              change (do let idx1 ← i1 + 1#usize; ok (cont (sMid, b1, idx1, alMid, sp2', jp1, dMid))) =
                ok (cont (s2, b2, i2, al2, sp2, jp2, d2)) at step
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
                  (fun _ _ _ v hv => by obtain ⟨es, rfl, _⟩ := htup v hv; simp [BeamcProofs.SsaSym.valLane, ptag, abi.TAG_PRIMARY_BOXED])
                  (fun _ _ _ _ v hv => by obtain ⟨es, rfl, hlt⟩ := htup v hv; exact ⟨es, rfl, by omega⟩)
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
                  (fun _ _ _ v hv => by obtain ⟨h, t, rfl⟩ := hcons v hv; simp [BeamcProofs.SsaSym.valLane, ptag, abi.TAG_PRIMARY_LIST])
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
                  (fun _ _ _ v hv => by obtain ⟨h, t, rfl⟩ := hcons v hv; simp [BeamcProofs.SsaSym.valLane, ptag, abi.TAG_PRIMARY_LIST])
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
                    obtain ⟨hres_len, hres_all⟩ := src_must_facts_at_loop0_loop0_spec (by simp) hres
                    obtain ⟨added, hal_eq, hadd_len, hadd_all⟩ :=
                      src_must_facts_at_loop0_loop1_spec (by simp) hal'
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
  · rintro ⟨s1, b1, i1, al1, sp1, jp1, d1⟩ r ⟨_, _, ht1, hz1, _⟩ step
    unfold certcheck_mach.path_check.src_must_facts_at_in_loop0.body at step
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
    unfold certcheck_mach.path_check.src_must_facts certcheck_mach.path_check.src_must_facts_at at h
    rw [bind_eq_ok] at h; obtain ⟨s, -, h⟩ := h
    exact src_must_facts_at_loop0_sound ps rfl rfl (TagsSound.init _ _ _) (SizesSound.init _ _ _)
      (fun _ => by rw [hi5_val]; exact hat0 hci_nat) h
  · rw [if_neg hci] at h
    have hr := Result.ok_injective h; subst hr
    exact ⟨TagsSound.init _ _ _, SizesSound.init _ _ _⟩

/-! ## Post-barrier `src_must_facts_at` helpers -/

/-- `src_must_facts_at_in` only modifies `tags` and `sizes`. -/
theorem src_must_facts_at_in_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk start_idx : Std.Usize}
    {check_allow : Bool} {allow : Slice Bool}
    (h : certcheck_mach.path_check.src_must_facts_at_in ar f st start_blk start_idx
        check_allow allow = ok st') :
    OnlyFactsChanged st st' :=
  src_must_facts_at_loop0_frame h

/-- `src_must_facts_at_in` only keeps `st.tags` / `st.sizes` or adds nodes already in `ar.nodes`. -/
theorem src_must_facts_at_in_below {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk start_idx : Std.Usize}
    {check_allow : Bool} {allow : Slice Bool}
    (h : certcheck_mach.path_check.src_must_facts_at_in ar f st start_blk start_idx
        check_allow allow = ok st') :
    st'.terms = st.terms ∧
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) :=
  src_must_facts_at_loop0_below h

/-- Soundness of `src_must_facts_at_in` given a `PrefixSound` contract starting at `(start_blk, start_idx)`. -/
theorem src_must_facts_at_in_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk start_idx : Std.Usize}
    {check_allow : Bool} {allow : Slice Bool}
    {entryVal : Std.U32 → Option FullVal}
    (ps : PrefixSound f entryVal)
    (hat0 : ps.At start_blk.val start_idx.val [])
    (h : certcheck_mach.path_check.src_must_facts_at_in ar f st start_blk start_idx
        check_allow allow = ok st') :
    TagsSound ar st entryVal st'.tags.val ∧ SizesSound ar st entryVal st'.sizes.val :=
  src_must_facts_at_loop0_sound ps rfl rfl (TagsSound.init _ _ _) (SizesSound.init _ _ _)
    (fun _ => hat0) h

/-- `src_must_facts_at` only modifies `tags` and `sizes`. -/
theorem src_must_facts_at_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk start_idx : Std.Usize}
    (h : certcheck_mach.path_check.src_must_facts_at ar f st start_blk start_idx = ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.src_must_facts_at at h
  rw [bind_eq_ok] at h; obtain ⟨s, -, h⟩ := h
  exact src_must_facts_at_in_frame h

/-- `src_must_facts_at` only keeps `st.tags` / `st.sizes` or adds nodes already in `ar.nodes`. -/
theorem src_must_facts_at_below {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk start_idx : Std.Usize}
    (h : certcheck_mach.path_check.src_must_facts_at ar f st start_blk start_idx = ok st') :
    st'.terms = st.terms ∧
    (∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) ∧
    (∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)) := by
  unfold certcheck_mach.path_check.src_must_facts_at at h
  rw [bind_eq_ok] at h; obtain ⟨s, -, h⟩ := h
  exact src_must_facts_at_in_below h

/-- Soundness of `src_must_facts_at` given a `PrefixSound` contract starting at `(start_blk, start_idx)`. -/
theorem src_must_facts_at_sound {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {start_blk start_idx : Std.Usize}
    {entryVal : Std.U32 → Option FullVal}
    (ps : PrefixSound f entryVal)
    (hat0 : ps.At start_blk.val start_idx.val [])
    (h : certcheck_mach.path_check.src_must_facts_at ar f st start_blk start_idx = ok st') :
    TagsSound ar st entryVal st'.tags.val ∧ SizesSound ar st entryVal st'.sizes.val := by
  unfold certcheck_mach.path_check.src_must_facts_at at h
  rw [bind_eq_ok] at h; obtain ⟨s, -, h⟩ := h
  exact src_must_facts_at_in_sound ps hat0 h

/-- `ev_barrier_step` always succeeds. -/
theorem ev_barrier_step_total (ev : certcheck_mach.Ev) :
    ∃ s, certcheck_mach.path_check.ev_barrier_step ev = ok s := by
  cases ev <;> exact ⟨_, rfl⟩

/-- `post_barrier_must_facts_loop` only modifies `tags` and `sizes`. -/
theorem post_barrier_must_facts_loop_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st : certcheck_mach.MState} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ts : Std.U32} {i0 : Std.Usize} {st' : certcheck_mach.MState}
    (h : certcheck_mach.path_check.post_barrier_must_facts_loop ar f
        st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo st.stack_hi
        st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0
        st.room st.csr_homes st.mem_facts st.moved st.past st.ctx_slots
        bar_cont allow ts i0 = ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.post_barrier_must_facts_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun r => OnlyFactsChanged st r) (fun _ _ _ _ => trivial) ?_ i0 st' trivial h
  rintro i1 r - step
  unfold certcheck_mach.path_check.post_barrier_must_facts_loop.body at step
  dsimp only at step
  by_cases hlt : i1 < Slice.len bar_cont
  · rw [if_pos hlt] at step
    rw [bind_eq_ok] at step; obtain ⟨⟨t, b, k⟩, -, step⟩ := step
    change (if t = ts then do
      let s ← certcheck_mach.path_check.src_must_facts_at_in ar f st b k true allow
      ok (done s)
    else do
      let i13 ← i1 + 1#usize
      ok (cont i13)) = ok (done r) at step
    by_cases heq : t = ts
    · rw [if_pos heq] at step
      rw [bind_eq_ok] at step; obtain ⟨s, hs, step⟩ := step
      have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      exact src_must_facts_at_in_frame hs
    · rw [if_neg heq] at step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
  · rw [if_neg hlt] at step
    have hr := ControlFlow.done.inj (Result.ok_injective step)
    subst hr
    exact OnlyFactsChanged.refl st

/-- `post_barrier_must_facts` only modifies `tags` and `sizes`. -/
theorem post_barrier_must_facts_frame {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ts ep_before : Std.U32} {code : Std.U8}
    (h : certcheck_mach.path_check.post_barrier_must_facts ar f st bar_cont allow ts ep_before code =
      ok st') :
    OnlyFactsChanged st st' := by
  unfold certcheck_mach.path_check.post_barrier_must_facts at h
  by_cases hc : (code != opt_verify.VALID) = true
  · rw [if_pos hc] at h; cases Result.ok_injective h; exact OnlyFactsChanged.refl st
  · rw [if_neg hc] at h
    by_cases ht : ts = ssa_sym.sym.NONE
    · rw [if_pos ht] at h; cases Result.ok_injective h; exact OnlyFactsChanged.refl st
    · rw [if_neg ht] at h
      by_cases he : st.epoch <= ep_before
      · rw [if_pos he] at h; cases Result.ok_injective h; exact OnlyFactsChanged.refl st
      · rw [if_neg he] at h
        exact post_barrier_must_facts_loop_frame h

/-- `post_barrier_must_facts` leaves `st` unchanged when `ts = NONE`. -/
theorem post_barrier_must_facts_eq_of_none {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ep_before : Std.U32} {code : Std.U8}
    (h : certcheck_mach.path_check.post_barrier_must_facts ar f st bar_cont allow ssa_sym.sym.NONE
        ep_before code = ok st') :
    st' = st := by
  unfold certcheck_mach.path_check.post_barrier_must_facts at h
  by_cases hc : (code != opt_verify.VALID) = true
  · rw [if_pos hc] at h; exact (Result.ok_injective h).symm
  · rw [if_neg hc, if_pos rfl] at h; exact (Result.ok_injective h).symm

/-- `post_barrier_must_facts` leaves `st` unchanged when `st` is not a barrier or did not advance
the epoch. -/
theorem post_barrier_must_facts_eq_of_le {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ts ep_before : Std.U32} {code : Std.U8}
    (hle : st.epoch <= ep_before)
    (h : certcheck_mach.path_check.post_barrier_must_facts ar f st bar_cont allow ts ep_before code =
      ok st') :
    st' = st := by
  unfold certcheck_mach.path_check.post_barrier_must_facts at h
  by_cases hc : (code != opt_verify.VALID) = true
  · rw [if_pos hc] at h; exact (Result.ok_injective h).symm
  · rw [if_neg hc] at h
    by_cases ht : ts = ssa_sym.sym.NONE
    · rw [if_pos ht] at h; exact (Result.ok_injective h).symm
    · rw [if_neg ht, if_pos hle] at h; exact (Result.ok_injective h).symm

/-- What `post_barrier_must_facts` preserves: every field except `tags`/`sizes`, and any added
`tags`/`sizes` entry names a node already in `st.terms` and below `ar.nodes.len`. -/
structure PostBarFacts (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st st' : certcheck_mach.MState) : Prop where
  frame : OnlyFactsChanged st st'
  tags : ∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)
  sizes : ∀ e ∈ st'.sizes.val, e ∈ st.sizes.val ∨ (e.1 ∈ st.terms.val ∧ e.1.val < ar.nodes.val.length)

theorem PostBarFacts.refl (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState) :
    PostBarFacts ar st st :=
  ⟨OnlyFactsChanged.refl st, fun _ h => .inl h, fun _ h => .inl h⟩

/-- `post_barrier_must_facts_loop` preserves `OnlyFactsChanged` and only adds fact nodes from
`st.terms` below `ar.nodes.len`. -/
theorem post_barrier_must_facts_loop_pbf {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st : certcheck_mach.MState} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ts : Std.U32} {i0 : Std.Usize} {st' : certcheck_mach.MState}
    (h : certcheck_mach.path_check.post_barrier_must_facts_loop ar f
        st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo st.stack_hi
        st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0
        st.room st.csr_homes st.mem_facts st.moved st.past st.ctx_slots
        bar_cont allow ts i0 = ok st') :
    PostBarFacts ar st st' := by
  unfold certcheck_mach.path_check.post_barrier_must_facts_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun r => PostBarFacts ar st r) (fun _ _ _ _ => trivial) ?_ i0 st' trivial h
  rintro i1 r - step
  unfold certcheck_mach.path_check.post_barrier_must_facts_loop.body at step
  dsimp only at step
  by_cases hlt : i1 < Slice.len bar_cont
  · rw [if_pos hlt] at step
    rw [bind_eq_ok] at step; obtain ⟨⟨t, b, k⟩, -, step⟩ := step
    change (if t = ts then do
      let s ← certcheck_mach.path_check.src_must_facts_at_in ar f st b k true allow
      ok (done s)
    else do
      let i13 ← i1 + 1#usize
      ok (cont i13)) = ok (done r) at step
    by_cases heq : t = ts
    · rw [if_pos heq] at step
      rw [bind_eq_ok] at step; obtain ⟨s, hs, step⟩ := step
      have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      exact ⟨src_must_facts_at_in_frame hs, (src_must_facts_at_in_below hs).2.1, (src_must_facts_at_in_below hs).2.2⟩
    · rw [if_neg heq] at step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
  · rw [if_neg hlt] at step
    have hr := ControlFlow.done.inj (Result.ok_injective step)
    subst hr
    exact PostBarFacts.refl ar st

/-- `post_barrier_must_facts` satisfies `PostBarFacts`. -/
theorem post_barrier_must_facts_pbf {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ts ep_before : Std.U32} {code : Std.U8}
    (h : certcheck_mach.path_check.post_barrier_must_facts ar f st bar_cont allow ts ep_before code =
      ok st') :
    PostBarFacts ar st st' := by
  unfold certcheck_mach.path_check.post_barrier_must_facts at h
  by_cases hc : (code != opt_verify.VALID) = true
  · rw [if_pos hc] at h; cases Result.ok_injective h; exact PostBarFacts.refl ar st
  · rw [if_neg hc] at h
    by_cases ht : ts = ssa_sym.sym.NONE
    · rw [if_pos ht] at h; cases Result.ok_injective h; exact PostBarFacts.refl ar st
    · rw [if_neg ht] at h
      by_cases he : st.epoch <= ep_before
      · rw [if_pos he] at h; cases Result.ok_injective h; exact PostBarFacts.refl ar st
      · rw [if_neg he] at h
        exact post_barrier_must_facts_loop_pbf h

/-- The deterministic post-barrier `src_must_facts_at_in` step after an accepted `tgt_event`. -/
def postEv (f : SsaFunction) (bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize))
    (allow : Slice Bool) (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st st2 : certcheck_mach.MState)
    (ev : certcheck_mach.Ev) (st3 : certcheck_mach.MState) : Prop :=
  ∃ ts, certcheck_mach.path_check.ev_barrier_step ev = ok ts ∧
    certcheck_mach.path_check.post_barrier_must_facts ar2 f st2 bar_cont allow ts st.epoch
      opt_verify.VALID = ok st3

theorem postEv_det {f : SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev} {st3 st3' : certcheck_mach.MState}
    (h1 : postEv f bar_cont allow ar2 st st2 ev st3)
    (h2 : postEv f bar_cont allow ar2 st st2 ev st3') :
    st3 = st3' := by
  obtain ⟨ts1, ht1, hp1⟩ := h1
  obtain ⟨ts2, ht2, hp2⟩ := h2
  have hts : ts1 = ts2 := Result.ok_injective (ht1.symm.trans ht2)
  subst hts
  exact Result.ok_injective (hp1.symm.trans hp2)

theorem postEv_pbf {f : SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev} {st3 : certcheck_mach.MState}
    (h : postEv f bar_cont allow ar2 st st2 ev st3) : PostBarFacts ar2 st2 st3 := by
  obtain ⟨_, _, hp⟩ := h
  exact post_barrier_must_facts_pbf hp

theorem postEv_eq_of_none {f : SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev} {st3 : certcheck_mach.MState}
    (hn : certcheck_mach.path_check.ev_barrier_step ev = ok ssa_sym.sym.NONE)
    (h : postEv f bar_cont allow ar2 st st2 ev st3) : st3 = st2 := by
  obtain ⟨ts, ht, hp⟩ := h
  have hts : ts = ssa_sym.sym.NONE := Result.ok_injective (ht.symm.trans hn)
  subst hts
  exact post_barrier_must_facts_eq_of_none hp

theorem postEv_eq_of_le {f : SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev} {st3 : certcheck_mach.MState}
    (hle : st2.epoch <= st.epoch)
    (h : postEv f bar_cont allow ar2 st st2 ev st3) : st3 = st2 := by
  obtain ⟨_, _, hp⟩ := h
  exact post_barrier_must_facts_eq_of_le hle hp

/-- If `post_barrier_must_facts` succeeds and matches an entry `(ts, b, k)` in `bar_cont`,
then `st' = st` or there exists `(b, k)` with `(ts, b, k) ∈ bar_cont` and
`src_must_facts_at_in ar f st b k true allow = ok st'`. -/
theorem post_barrier_must_facts_loop_cases {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st : certcheck_mach.MState} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ts : Std.U32} {i0 : Std.Usize} {st' : certcheck_mach.MState}
    (h : certcheck_mach.path_check.post_barrier_must_facts_loop ar f
        st.regs st.flags st.mem st.epoch st.epoch_regs st.stack_lo st.stack_hi
        st.terms st.unboxed st.raw st.tags st.sizes st.heap_reg st.heap0
        st.room st.csr_homes st.mem_facts st.moved st.past st.ctx_slots
        bar_cont allow ts i0 = ok st') :
    st' = st ∨ ∃ b k, (ts, b, k) ∈ bar_cont.val ∧
      certcheck_mach.path_check.src_must_facts_at_in ar f st b k true allow = ok st' := by
  unfold certcheck_mach.path_check.post_barrier_must_facts_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun r => r = st ∨ ∃ b k, (ts, b, k) ∈ bar_cont.val ∧
      certcheck_mach.path_check.src_must_facts_at_in ar f st b k true allow = ok r)
    (fun _ _ _ _ => trivial) ?_ i0 st' trivial h
  rintro i1 r - step
  unfold certcheck_mach.path_check.post_barrier_must_facts_loop.body at step
  dsimp only at step
  by_cases hlt : i1 < Slice.len bar_cont
  · rw [if_pos hlt] at step
    rw [bind_eq_ok] at step; obtain ⟨⟨t, b, k⟩, hidx, step⟩ := step
    obtain ⟨hlt', heq_t⟩ := vidx_ok _ _ _ hidx
    change (if t = ts then do
      let s ← certcheck_mach.path_check.src_must_facts_at_in ar f st b k true allow
      ok (done s)
    else do
      let i13 ← i1 + 1#usize
      ok (cont i13)) = ok (done r) at step
    by_cases heq : t = ts
    · rw [if_pos heq] at step
      rw [bind_eq_ok] at step; obtain ⟨s, hs, step⟩ := step
      have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr heq
      exact .inr ⟨b, k, by
        have heq_t' : bar_cont.val[i1.val] = (t, b, k) := heq_t.symm
        have hmem' : bar_cont.val[i1.val] ∈ bar_cont.val := List.getElem_mem hlt'
        rwa [heq_t'] at hmem', hs⟩
    · rw [if_neg heq] at step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
  · rw [if_neg hlt] at step
    have hr := ControlFlow.done.inj (Result.ok_injective step)
    subst hr
    exact .inl rfl

def ev_barrier_step_val : certcheck_mach.Ev → Option Std.U32
  | .Barrier step _ _ _ => some step
  | _ => none

theorem postEv_cases {f : SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {ev : certcheck_mach.Ev} {st3 : certcheck_mach.MState}
    (h : postEv f bar_cont allow ar2 st st2 ev st3) :
    st3 = st2 ∨ ∃ ts b k, ev_barrier_step_val ev = some ts ∧
      ts ≠ ssa_sym.sym.NONE ∧ st.epoch < st2.epoch ∧
      (ts, b, k) ∈ bar_cont.val ∧
      certcheck_mach.path_check.src_must_facts_at_in ar2 f st2 b k true allow = ok st3 := by
  obtain ⟨ts, hts, hp⟩ := h
  unfold certcheck_mach.path_check.post_barrier_must_facts at hp
  by_cases hc : (opt_verify.VALID != opt_verify.VALID) = true
  · rw [if_pos hc] at hp; exact .inl (Result.ok_injective hp).symm
  · rw [if_neg hc] at hp
    by_cases hnone : ts = ssa_sym.sym.NONE
    · rw [if_pos hnone] at hp; exact .inl (Result.ok_injective hp).symm
    · rw [if_neg hnone] at hp
      by_cases hle : st2.epoch <= st.epoch
      · rw [if_pos hle] at hp; exact .inl (Result.ok_injective hp).symm
      · rw [if_neg hle] at hp
        rcases post_barrier_must_facts_loop_cases hp with heq | ⟨b, k, hmem, hs⟩
        · exact .inl heq
        · refine .inr ⟨ts, b, k, ?_, hnone, by scalar_tac, hmem, hs⟩
          cases ev <;> simp_all [certcheck_mach.path_check.ev_barrier_step, ev_barrier_step_val]

/-- Every entry `(ts, b, k)` produced by `barrier_conts` came from a pair `(ts, ss) ∈ px.pairs`
whose `src_row_at` is `some (b, k₀, false)` with `k = k₀ + 1` and `barrier_key` `some _`. -/
theorem barrier_conts_mem {f : SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {bar_cont : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)}
    (h : certcheck_mach.path_check.barrier_conts f pc px = ok bar_cont) :
    ∀ e ∈ bar_cont.val, ∃ ss k0 sb si ok_k,
      (e.1, ss) ∈ px.pairs.val ∧
      certcheck_mach.path_check.src_row_at f pc ss = ok (some (e.2.1, k0, false)) ∧
      f.blocks.val[e.2.1.val]? = some sb ∧
      sb.instrs.val[k0.val]? = some si ∧
      certcheck_mach.path_check.barrier_no_exc si = ok true ∧
      certcheck_mach.path_check.barrier_key si = ok (some ok_k) ∧
      e.2.2.val = k0.val + 1 := by
  let P : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize) → Prop := fun out =>
    ∀ e ∈ out.val, ∃ ss k0 sb si ok_k,
      (e.1, ss) ∈ px.pairs.val ∧
      certcheck_mach.path_check.src_row_at f pc ss = ok (some (e.2.1, k0, false)) ∧
      f.blocks.val[e.2.1.val]? = some sb ∧
      sb.instrs.val[k0.val]? = some si ∧
      certcheck_mach.path_check.barrier_no_exc si = ok true ∧
      certcheck_mach.path_check.barrier_key si = ok (some ok_k) ∧
      e.2.2.val = k0.val + 1
  unfold certcheck_mach.path_check.barrier_conts certcheck_mach.path_check.barrier_conts_loop at h
  have step_out : ∀ {f1 : SsaFunction} {out : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)}
      {i : Std.Usize} {f2 : SsaFunction} {out2 : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)}
      {i2 : Std.Usize},
      f1 = f ∧ P out →
      certcheck_mach.path_check.barrier_conts_loop.body pc px f1 out i = ok (cont (f2, out2, i2)) →
      f2 = f ∧ P out2 := by
    rintro f1 out i f2 out2 i2 ⟨rfl, hP⟩ step
    unfold certcheck_mach.path_check.barrier_conts_loop.body at step
    dsimp only at step
    by_cases hlt : i < alloc.vec.Vec.len px.pairs
    · rw [if_pos hlt] at step
      rw [bind_eq_ok] at step; obtain ⟨⟨ts, ss⟩, hidx, step⟩ := step
      obtain ⟨hlt', hpair⟩ := vidx_ok _ _ _ hidx
      have step : (do
        let o ← certcheck_mach.path_check.src_row_at f1 pc ss
        let (f1, out1) ← match o with
          | none => ok (f1, out)
          | some t =>
            let (b, k, b1) := t
            if b1 then ok (f1, out) else do
              let sb ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaBlock) f1.blocks b
              let si ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaInstr) sb.instrs k
              let b2 ← certcheck_mach.path_check.barrier_no_exc si
              let v ← if b2 then do
                let o1 ← certcheck_mach.path_check.barrier_key si
                let b3 := core.option.Option.is_some o1
                if b3 then do
                  let i2 ← k + 1#usize
                  alloc.vec.Vec.push out (ts, b, i2)
                else ok out
              else ok out
              ok (f1, v)
        let i2 ← i + 1#usize
        ok (cont (f1, out1, i2))) = ok (cont (f2, out2, i2)) := step
      rw [bind_eq_ok] at step; obtain ⟨o, ho, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨⟨f', out'⟩, hmatch, step⟩ := step
      change (do let i2 ← i + 1#usize; ok (cont (f', out', i2))) = ok (cont (f2, out2, i2)) at step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      have hc := ControlFlow.cont.inj (Result.ok_injective step)
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, -⟩ := hc
      cases o with
      | none =>
        have hr := Result.ok_injective hmatch
        cases hr; exact ⟨rfl, hP⟩
      | some t =>
        obtain ⟨b, k0, b1⟩ := t
        cases b1
        · change (do
            let sb ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaBlock) f1.blocks b
            let si ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaInstr) sb.instrs k0
            let b2 ← certcheck_mach.path_check.barrier_no_exc si
            let v ← if b2 then do
              let o1 ← certcheck_mach.path_check.barrier_key si
              let b3 := core.option.Option.is_some o1
              if b3 then do
                let i2 ← k0 + 1#usize
                alloc.vec.Vec.push out (ts, b, i2)
              else ok out
            else ok out
            ok (f1, v)) = ok (f', out') at hmatch
          rw [bind_eq_ok] at hmatch; obtain ⟨sb, hsb, hmatch⟩ := hmatch
          obtain ⟨hsblt, hsb_eq⟩ := vidx_ok _ _ _ hsb
          rw [bind_eq_ok] at hmatch; obtain ⟨si, hsi, hmatch⟩ := hmatch
          obtain ⟨hsilt, hsi_eq⟩ := vidx_ok _ _ _ hsi
          rw [bind_eq_ok] at hmatch; obtain ⟨b2, hb2, hmatch⟩ := hmatch
          rw [bind_eq_ok] at hmatch; obtain ⟨v, hv, hmatch⟩ := hmatch
          have hr := Result.ok_injective hmatch
          cases hr
          refine ⟨rfl, fun e he => ?_⟩
          cases b2 with
          | false =>
            have hv_eq := Result.ok_injective hv; subst hv_eq; exact hP e he
          | true =>
            simp only [ite_true] at hv
            rw [bind_eq_ok] at hv; obtain ⟨o1, ho1, hv⟩ := hv
            cases o1 with
            | none =>
              have hv_eq := Result.ok_injective hv; subst hv_eq; exact hP e he
            | some ok_k =>
              simp only [core.option.Option.is_some, Option.isSome_some, ite_true] at hv
              rw [bind_eq_ok] at hv; obtain ⟨i_next, hin, hv⟩ := hv
              have hpush := BeamcProofs.Ssa.push_ok _ _ _ hv
              rw [hpush] at he
              rcases List.mem_append.mp he with he | he
              · exact hP e he
              · rw [List.mem_singleton] at he; subst he
                refine ⟨ss, k0, sb, si, ok_k, by have hm := List.getElem_mem hlt'; rwa [← hpair] at hm, ho,
                  by rw [List.getElem?_eq_getElem hsblt, hsb_eq],
                  by rw [List.getElem?_eq_getElem hsilt, hsi_eq], hb2, ho1, ?_⟩
                dsimp only
                have e_add := UScalar.add_equiv k0 1#usize
                rw [hin] at e_add
                simpa using e_add.2.1
        · dsimp only at hmatch
          have hr := Result.ok_injective hmatch
          cases hr; exact ⟨rfl, hP⟩
    · rw [if_neg hlt] at step
      nomatch Result.ok_injective step
  refine BeamcProofs.Opt.Escape.loop_success _ (fun s => s.1 = f ∧ P s.2.1) P
    (fun s1 s2 hs step => step_out hs step) ?_ (f, alloc.vec.Vec.new _, 0#usize) bar_cont
    ⟨rfl, fun _ h => by simp at h⟩ h
  rintro ⟨f1, out1, i1⟩ r ⟨rfl, hP⟩ done
  unfold certcheck_mach.path_check.barrier_conts_loop.body at done
  dsimp only at done
  by_cases hlt : i1 < alloc.vec.Vec.len px.pairs
  · rw [if_pos hlt] at done
    rw [bind_eq_ok] at done; obtain ⟨⟨ts, ss⟩, -, done⟩ := done
    change (do
      let o ← certcheck_mach.path_check.src_row_at f1 pc ss
      let (f1, out1) ← match o with
        | none => ok (f1, out1)
        | some t =>
          let (b, k, b1) := t
          if b1 then ok (f1, out1) else do
            let sb ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaBlock) f1.blocks b
            let si ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaInstr) sb.instrs k
            let b2 ← certcheck_mach.path_check.barrier_no_exc si
            let v ← if b2 then do
              let o1 ← certcheck_mach.path_check.barrier_key si
              let b3 := core.option.Option.is_some o1
              if b3 then do
                let i2 ← k + 1#usize
                alloc.vec.Vec.push out1 (ts, b, i2)
              else ok out1
            else ok out1
            ok (f1, v)
      let i2 ← i1 + 1#usize
      ok (cont (f1, out1, i2))) = ok (ControlFlow.done r) at done
    rw [bind_eq_ok] at done; obtain ⟨_, -, done⟩ := done
    rw [bind_eq_ok] at done; obtain ⟨⟨f', out'⟩, -, done⟩ := done
    change (do let i2 ← i1 + 1#usize; ok (cont (f', out', i2))) = ok (ControlFlow.done r) at done
    rw [bind_eq_ok] at done; obtain ⟨_, -, done⟩ := done
    nomatch Result.ok_injective done
  · rw [if_neg hlt] at done
    have hr := ControlFlow.done.inj (Result.ok_injective done)
    subst hr; exact hP

/-- `post_barrier_must_facts` only inspects `ep_before` via `st.epoch <= ep_before`. -/
theorem post_barrier_must_facts_ep_congr {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : SsaFunction}
    {st st' : certcheck_mach.MState} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {allow : Slice Bool} {ts ep1 ep2 : Std.U32} {code : Std.U8}
    (heq : (st.epoch <= ep1) = (st.epoch <= ep2))
    (h : certcheck_mach.path_check.post_barrier_must_facts ar f st bar_cont allow ts ep1 code =
      ok st') :
    certcheck_mach.path_check.post_barrier_must_facts ar f st bar_cont allow ts ep2 code = ok st' := by
  unfold certcheck_mach.path_check.post_barrier_must_facts at h ⊢
  simp only [heq] at h ⊢
  exact h

/-- `clear_vals` only flips entries named in `vs` from `true` to `false`. -/
theorem clear_vals_spec {vs : Slice BeamcCore.Opt.ssa.ValId} {allow allow' : Slice Bool}
    (h : certcheck_mach.path_check.clear_vals vs allow = ok allow') :
    ∀ v : Nat, allow'.val[v]? = some true →
      allow.val[v]? = some true ∧ ∀ vi ∈ vs.val, vi.val ≠ v := by
  unfold certcheck_mach.path_check.clear_vals certcheck_mach.path_check.clear_vals_loop at h
  have hinv := BeamcProofs.Opt.Escape.loop_success
    (fun (x : Slice Bool × Std.Usize) => certcheck_mach.path_check.clear_vals_loop.body vs x.1 x.2)
    (fun x => ∀ v : Nat, x.1.val[v]? = some true →
      allow.val[v]? = some true ∧ ∀ (j : Nat), j < x.2.val → ∀ hj : j < vs.val.length, vs.val[j].val ≠ v)
    (fun r => ∀ v : Nat, r.val[v]? = some true →
      allow.val[v]? = some true ∧ ∀ vi ∈ vs.val, vi.val ≠ v)
    ?_ ?_ (allow, 0#usize) allow'
    (fun v hv => ⟨hv, fun _ hj => by simp at hj⟩) h
  · exact hinv
  · rintro ⟨a1, i1⟩ ⟨a2, i2⟩ hP step
    unfold certcheck_mach.path_check.clear_vals_loop.body at step
    dsimp only at step
    by_cases hlt : i1 < Slice.len vs
    · rw [if_pos hlt] at step
      rw [bind_eq_ok] at step; obtain ⟨vi, hvi, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨vv, hvv, step⟩ := step
      obtain ⟨hvil, hvieq⟩ : i1.val < vs.length ∧ vs.val[i1.val]'(by scalar_tac) = vi := by
        have hl : i1.val < vs.length := by scalar_tac
        have hsp := Slice.index_usize_spec vs i1 hl
        rw [hvi] at hsp
        exact ⟨hl, ((WP.spec_ok vi).mp hsp).symm⟩
      have hvv_eq : vv.val = vi.val := by
        have := Result.ok_injective hvv; subst this; exact BeamcProofs.Ssa.cast_usize vi
      have hstep' : ∀ (aMid : Slice Bool),
          (∀ v : Nat, aMid.val[v]? = some true → a1.val[v]? = some true ∧ vi.val ≠ v) →
          (do let i3 ← i1 + 1#usize; ok (ControlFlow.cont (β := Slice Bool) (aMid, i3))) =
            ok (ControlFlow.cont (β := Slice Bool) (a2, i2)) →
          ∀ v : Nat, a2.val[v]? = some true →
            allow.val[v]? = some true ∧ ∀ (j : Nat), j < i2.val → ∀ hj : j < vs.val.length, vs.val[j].val ≠ v := by
        intro aMid hm hs v hv
        rw [bind_eq_ok] at hs; obtain ⟨i3, hi3, hs⟩ := hs
        have heq := ControlFlow.cont.inj (Result.ok_injective hs)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hi3_val : i3.val = i1.val + 1 := by
          have := UScalar.add_equiv i1 1#usize; rw [hi3] at this; simp at this; omega
        obtain ⟨hprev, hne⟩ := hm v hv
        obtain ⟨h0, hprevj⟩ := hP v hprev
        refine ⟨h0, fun j hj hjlen => ?_⟩
        rw [hi3_val] at hj
        by_cases hji : j = i1.val
        · subst hji; rw [hvieq]; exact hne
        · exact hprevj j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hji) hjlen
      by_cases hvlt : vv < Slice.len a1
      · simp only [hvlt, ite_true] at step
        rw [bind_eq_ok] at step; obtain ⟨aMid, hupd, step⟩ := step
        refine hstep' aMid (fun v hv => ?_) step
        have hval : aMid.val = a1.val.set vv.val false := by
          have hvlt' : vv.val < a1.val.length := by scalar_tac
          have hsp := Slice.update_spec a1 vv false hvlt'
          rw [hupd] at hsp
          have heq_a : aMid = a1.set vv false := (WP.spec_ok aMid).mp hsp
          rw [heq_a]
          simp [Slice.set, Slice.setAtNat]
        by_cases hveq : v = vv.val
        · subst hveq
          rw [hval, List.getElem?_set_self (by scalar_tac)] at hv; cases hv
        · rw [hval, List.getElem?_set_ne (Ne.symm hveq)] at hv
          exact ⟨hv, fun he => hveq (by rw [hvv_eq, he])⟩
      · simp only [hvlt, ite_false] at step
        have hge : a1.val.length ≤ vv.val := by scalar_tac
        refine hstep' a1 (fun v hv => ⟨hv, fun he => ?_⟩) (by simpa using step)
        have hvlt_a : v < a1.val.length := (List.getElem?_eq_some_iff.mp hv).1
        omega
    · rw [if_neg hlt] at step
      nomatch Result.ok_injective step
  · rintro ⟨a1, i1⟩ r hP step
    unfold certcheck_mach.path_check.clear_vals_loop.body at step
    dsimp only at step
    by_cases hlt : i1 < Slice.len vs
    · rw [if_pos hlt] at step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨allow1, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · rw [if_neg hlt] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      have hlen : vs.val.length ≤ i1.val := by scalar_tac
      intro v hv
      obtain ⟨h0, hj⟩ := hP v hv
      refine ⟨h0, fun vi hmem => ?_⟩
      obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact hj j (Nat.lt_of_lt_of_le hjlt hlen) hjlt

/-- `clear_block_defs` only flips params (when `clear_params = true`) and instruction defs from
`true` to `false`. -/
theorem clear_block_defs_spec {blk : BeamcCore.Opt.ssa.SsaBlock} {clear_params : Bool}
    {allow allow' : Slice Bool}
    (h : certcheck_mach.path_check.clear_block_defs blk clear_params allow = ok allow') :
    ∀ v : Nat, allow'.val[v]? = some true →
      allow.val[v]? = some true ∧
      (clear_params = true → ∀ p ∈ blk.params.val, p.val ≠ v) ∧
      (∀ si ∈ blk.instrs.val, ∀ defs,
        ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
        ∀ d ∈ defs.val, d.val ≠ v) := by
  unfold certcheck_mach.path_check.clear_block_defs at h
  have ha1 : ∃ allow1,
      (∀ v : Nat, allow1.val[v]? = some true →
        allow.val[v]? = some true ∧ (clear_params = true → ∀ p ∈ blk.params.val, p.val ≠ v)) ∧
      certcheck_mach.path_check.clear_block_defs_loop blk allow1 0#usize = ok allow' := by
    cases clear_params
    · simp only [Bool.false_eq_true, ite_false] at h
      exact ⟨allow, fun v hv => ⟨hv, fun hc => by cases hc⟩, by simpa using h⟩
    · simp only [ite_true] at h
      rw [bind_eq_ok] at h; obtain ⟨⟨blk1, allow1⟩, h1, h⟩ := h
      rw [bind_eq_ok] at h1; obtain ⟨allow2, hcv, h1⟩ := h1
      have heq := Result.ok_injective h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨allow2, fun v hv => by
        obtain ⟨h0, hnp⟩ := clear_vals_spec hcv v hv
        exact ⟨h0, fun _ p hp => hnp p (by simpa [alloc.vec.Vec.deref] using hp)⟩, h⟩
  obtain ⟨allow1, hcp, hloop⟩ := ha1
  unfold certcheck_mach.path_check.clear_block_defs_loop at hloop
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : Slice Bool × Std.Usize) => certcheck_mach.path_check.clear_block_defs_loop.body blk x.1 x.2)
    (fun x => ∀ v : Nat, x.1.val[v]? = some true →
      allow.val[v]? = some true ∧
      (clear_params = true → ∀ p ∈ blk.params.val, p.val ≠ v) ∧
      (∀ j, j < x.2.val → ∀ hj : j < blk.instrs.val.length, ∀ defs,
        ssa.verify.instr_defs blk.instrs.val[j] (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
        ∀ d ∈ defs.val, d.val ≠ v))
    (fun r => ∀ v : Nat, r.val[v]? = some true →
      allow.val[v]? = some true ∧
      (clear_params = true → ∀ p ∈ blk.params.val, p.val ≠ v) ∧
      (∀ si ∈ blk.instrs.val, ∀ defs,
        ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
        ∀ d ∈ defs.val, d.val ≠ v))
    ?_ ?_ (allow1, 0#usize) allow'
    (fun v hv => ⟨(hcp v hv).1, (hcp v hv).2, fun _ hj => by simp at hj⟩) hloop
  · rintro ⟨a1, k1⟩ ⟨a2, k2⟩ hP step
    unfold certcheck_mach.path_check.clear_block_defs_loop.body at step
    dsimp only at step
    by_cases hlt : k1 < alloc.vec.Vec.len blk.instrs
    · rw [if_pos hlt] at step
      rw [bind_eq_ok] at step; obtain ⟨si, hsi, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨defs, hdefs, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨aMid, hcv, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨kNext, hkNext, step⟩ := step
      have heq := ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨hsil, hsieq⟩ := vidx_ok _ _ _ hsi
      have hk_val : kNext.val = k1.val + 1 := by
        have := UScalar.add_equiv k1 1#usize; rw [hkNext] at this; simp at this; omega
      intro v hv
      obtain ⟨hprev, hnd⟩ := clear_vals_spec hcv v hv
      obtain ⟨h0, hp, hj⟩ := hP v hprev
      refine ⟨h0, hp, fun j hjl hjlen d1 hd1 d hd => ?_⟩
      rw [hk_val] at hjl
      by_cases hjk : j = k1.val
      · subst hjk
        rw [← hsieq] at hd1
        have heqd : d1 = defs := Result.ok_injective (hd1.symm.trans hdefs)
        subst heqd
        exact hnd d (by simpa [alloc.vec.Vec.deref] using hd)
      · exact hj j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjl) hjk) hjlen d1 hd1 d hd
    · rw [if_neg hlt] at step
      nomatch Result.ok_injective step
  · rintro ⟨a1, k1⟩ r hP step
    unfold certcheck_mach.path_check.clear_block_defs_loop.body at step
    dsimp only at step
    by_cases hlt : k1 < alloc.vec.Vec.len blk.instrs
    · rw [if_pos hlt] at step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      nomatch Result.ok_injective step
    · rw [if_neg hlt] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      have hlen : blk.instrs.val.length ≤ k1.val := by scalar_tac
      intro v hv
      obtain ⟨h0, hp, hj⟩ := hP v hv
      refine ⟨h0, hp, fun si hmem defs hdefs d hd => ?_⟩
      obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact hj j (Nat.lt_of_lt_of_le hjlt hlen) hjlt defs hdefs d hd

theorem clear_branch_join_defs_spec {f : SsaFunction} {blk : BeamcCore.Opt.ssa.SsaBlock}
    {allow allow' : Slice Bool}
    (h : certcheck_mach.path_check.clear_branch_join_defs f blk allow = ok allow') :
    ∀ v : Nat, allow'.val[v]? = some true →
      allow.val[v]? = some true ∧
      ∀ cond then_bb then_args else_bb else_args sb,
        blk.term = .Branch cond then_bb then_args else_bb else_args →
        f.blocks.val[then_bb.val]? = some sb →
        ∀ si ∈ sb.instrs.val, ∀ defs,
          ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
          ∀ d ∈ defs.val, d.val ≠ v := by
  unfold certcheck_mach.path_check.clear_branch_join_defs at h
  cases hterm : blk.term <;> simp only [hterm] at h
  case Branch cond then_bb then_args else_bb else_args =>
    rw [bind_eq_ok] at h; obtain ⟨t, ht, h⟩ := h
    have ht_eq : t.val = then_bb.val := by
      have := Result.ok_injective ht; subst this; exact BeamcProofs.Ssa.cast_usize then_bb
    by_cases hlt : t < alloc.vec.Vec.len f.blocks
    · rw [if_pos hlt] at h
      rw [bind_eq_ok] at h; obtain ⟨sb', hsb', hcbd⟩ := h
      obtain ⟨hsbl, hsbeq⟩ := vidx_ok _ _ _ hsb'
      intro v hv
      obtain ⟨hprev, -, hnd⟩ := clear_block_defs_spec hcbd v hv
      refine ⟨hprev, fun cond' then_bb' then_args' else_bb' else_args' sb hterm' hsb => ?_⟩
      cases hterm'
      have hget : f.blocks.val[then_bb.val]? = some sb' := by
        rw [← ht_eq, List.getElem?_eq_getElem hsbl, ← hsbeq]
      rw [hget] at hsb; cases hsb
      exact hnd
    · rw [if_neg hlt] at h
      have heq := Result.ok_injective h
      subst heq
      intro v hv
      refine ⟨hv, fun _ _ _ _ _ sb hterm' hsb => ?_⟩
      cases hterm'
      have hlen : then_bb.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hsb).1
      exact absurd (show t.val < (alloc.vec.Vec.len f.blocks).val by rw [ht_eq]; exact hlen) (by scalar_tac)
  all_goals
    have heq := Result.ok_injective h
    subst heq
    intro v hv
    exact ⟨hv, fun _ _ _ _ _ _ hterm' => by cases hterm'⟩

/-- Every `ov` with `allow.val[ov]? = some true` after `smf_allow_vals` is entry-readable and is
never defined by any instruction in `pc.f_blocks` or any block parameter of `pc.f_blocks[1..]`
or any `Branch.then_bb` successor of a block in `pc.f_blocks`. -/
theorem smf_allow_vals_join_spec {f : SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {readable : Slice Bool} {allow : alloc.vec.Vec Bool}
    (h : certcheck_mach.path_check.smf_allow_vals f pc readable = ok allow) :
    ∀ v : Nat, allow.val[v]? = some true →
      readable.val[v]? = some true ∧
      ∀ (bi : Nat) (hbi : bi < pc.f_blocks.val.length) (blk : BeamcCore.Opt.ssa.SsaBlock),
        f.blocks.val[pc.f_blocks.val[bi].val]? = some blk →
        (0 < bi → ∀ p ∈ blk.params.val, p.val ≠ v) ∧
        (∀ si ∈ blk.instrs.val, ∀ defs,
          ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
          ∀ d ∈ defs.val, d.val ≠ v) ∧
        (∀ cond then_bb then_args else_bb else_args sb,
          blk.term = .Branch cond then_bb then_args else_bb else_args →
          f.blocks.val[then_bb.val]? = some sb →
          ∀ si ∈ sb.instrs.val, ∀ defs,
            ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
            ∀ d ∈ defs.val, d.val ≠ v) := by
  unfold certcheck_mach.path_check.smf_allow_vals at h
  rw [bind_eq_ok] at h; obtain ⟨a0, ha0, h⟩ := h
  have ha0_val : a0.val = readable.val := by
    have := alloc.slice.Slice.to_vec_spec core.clone.CloneBool readable (fun _ _ => rfl)
    rw [ha0] at this
    exact congrArg (·.val) ((WP.spec_ok a0).mp this).symm
  unfold certcheck_mach.path_check.smf_allow_vals_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : alloc.vec.Vec Bool × Std.Usize) =>
      certcheck_mach.path_check.smf_allow_vals_loop.body f pc x.1 x.2)
    (fun x => ∀ v : Nat, x.1.val[v]? = some true →
      readable.val[v]? = some true ∧
      ∀ (bi : Nat) (hbi : bi < x.2.val) (hb : bi < pc.f_blocks.val.length) (blk : BeamcCore.Opt.ssa.SsaBlock),
        f.blocks.val[pc.f_blocks.val[bi].val]? = some blk →
        (0 < bi → ∀ p ∈ blk.params.val, p.val ≠ v) ∧
        (∀ si ∈ blk.instrs.val, ∀ defs,
          ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
          ∀ d ∈ defs.val, d.val ≠ v) ∧
        (∀ cond then_bb then_args else_bb else_args sb,
          blk.term = .Branch cond then_bb then_args else_bb else_args →
          f.blocks.val[then_bb.val]? = some sb →
          ∀ si ∈ sb.instrs.val, ∀ defs,
            ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
            ∀ d ∈ defs.val, d.val ≠ v))
    (fun r => ∀ v : Nat, r.val[v]? = some true →
      readable.val[v]? = some true ∧
      ∀ (bi : Nat) (hbi : bi < pc.f_blocks.val.length) (blk : BeamcCore.Opt.ssa.SsaBlock),
        f.blocks.val[pc.f_blocks.val[bi].val]? = some blk →
        (0 < bi → ∀ p ∈ blk.params.val, p.val ≠ v) ∧
        (∀ si ∈ blk.instrs.val, ∀ defs,
          ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
          ∀ d ∈ defs.val, d.val ≠ v) ∧
        (∀ cond then_bb then_args else_bb else_args sb,
          blk.term = .Branch cond then_bb then_args else_bb else_args →
          f.blocks.val[then_bb.val]? = some sb →
          ∀ si ∈ sb.instrs.val, ∀ defs,
            ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
            ∀ d ∈ defs.val, d.val ≠ v))
    ?_ ?_ (a0, 0#usize) allow
    (fun v hv => ⟨by rwa [← ha0_val], fun _ hbi => by simp at hbi⟩) h
  · rintro ⟨a1, bi1⟩ ⟨a2, bi2⟩ hP step
    unfold certcheck_mach.path_check.smf_allow_vals_loop.body at step
    dsimp only at step
    by_cases hlt : bi1 < alloc.vec.Vec.len pc.f_blocks
    · rw [if_pos hlt] at step
      rw [bind_eq_ok] at step; obtain ⟨biVal, hbiVal, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨bIdx, hbIdx, step⟩ := step
      by_cases hge : bIdx >= alloc.vec.Vec.len f.blocks
      · rw [if_pos hge] at step; nomatch Result.ok_injective step
      · rw [if_neg hge] at step
        rw [bind_eq_ok] at step; obtain ⟨sb, hsb, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨⟨s, back⟩, hdm, step⟩ := step
        change (do
          let s1 ← certcheck_mach.path_check.clear_block_defs sb (decide (bi1 > 0#usize)) s
          let allow1 := back s1
          let (s2, back1) ← lift (alloc.vec.Vec.deref_mut allow1)
          let s3 ← certcheck_mach.path_check.clear_branch_join_defs f sb s2
          let bi1 ← bi1 + 1#usize
          let allow2 := back1 s3
          ok (cont (allow2, bi1))) = ok (cont (a2, bi2)) at step
        rw [bind_eq_ok] at step; obtain ⟨s1, hcbd, step⟩ := step
        dsimp only at step
        rw [bind_eq_ok] at step; obtain ⟨⟨s2, back1⟩, hdm1, step⟩ := step
        change (do
          let s3 ← certcheck_mach.path_check.clear_branch_join_defs f sb s2
          let bi1 ← bi1 + 1#usize
          let allow2 := back1 s3
          ok (cont (allow2, bi1))) = ok (cont (a2, bi2)) at step
        rw [bind_eq_ok] at step; obtain ⟨s3, hcbj, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨biNext, hbiNext, step⟩ := step
        have heq := ControlFlow.cont.inj (Result.ok_injective step)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨hbil, hbieq⟩ := vidx_ok _ _ _ hbiVal
        obtain ⟨hsbl, hsbeq⟩ := vidx_ok _ _ _ hsb
        have hb_eq : bIdx.val = biVal.val := by
          have := Result.ok_injective hbIdx; subst this; exact BeamcProofs.Ssa.cast_usize biVal
        have hbi_val : biNext.val = bi1.val + 1 := by
          have := UScalar.add_equiv bi1 1#usize; rw [hbiNext] at this; simp at this; omega
        have hdm' : (s, back) = alloc.vec.Vec.deref_mut a1 := (Result.ok_injective hdm).symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdm'
        have hdm1' : (s2, back1) = alloc.vec.Vec.deref_mut (back s1) := (Result.ok_injective hdm1).symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdm1'
        intro v hv
        dsimp only at hv
        obtain ⟨hprev1, hbj⟩ := clear_branch_join_defs_spec hcbj v hv
        obtain ⟨hprev, hp, hnd⟩ := clear_block_defs_spec hcbd v hprev1
        obtain ⟨h0, hprevb⟩ := hP v hprev
        refine ⟨h0, fun bi hbilt hbil2 blk hblk => ?_⟩
        rw [hbi_val] at hbilt
        by_cases hbeq : bi = bi1.val
        · subst hbeq
          have hget : f.blocks.val[pc.f_blocks.val[bi1.val].val]? = some sb := by
            rw [← hbieq, ← hb_eq, List.getElem?_eq_getElem hsbl, ← hsbeq]
          rw [hget] at hblk; cases hblk
          exact ⟨fun hpos => hp (by simp [hpos]), hnd, hbj⟩
        · exact hprevb bi (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hbilt) hbeq) hbil2 blk hblk
    · rw [if_neg hlt] at step
      nomatch Result.ok_injective step
  · rintro ⟨a1, bi1⟩ r hP step
    unfold certcheck_mach.path_check.smf_allow_vals_loop.body at step
    dsimp only at step
    by_cases hlt : bi1 < alloc.vec.Vec.len pc.f_blocks
    · rw [if_pos hlt] at step
      rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨bIdx, -, step⟩ := step
      by_cases hge : bIdx >= alloc.vec.Vec.len f.blocks
      · rw [if_pos hge] at step
        have hr := ControlFlow.done.inj (Result.ok_injective step)
        subst hr
        intro v hv; simp [alloc.vec.Vec.new] at hv
      · rw [if_neg hge] at step
        rw [bind_eq_ok] at step; obtain ⟨sb, -, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨⟨s, back⟩, -, step⟩ := step
        change (do
          let s1 ← certcheck_mach.path_check.clear_block_defs sb (decide (bi1 > 0#usize)) s
          let allow1 := back s1
          let (s2, back1) ← lift (alloc.vec.Vec.deref_mut allow1)
          let s3 ← certcheck_mach.path_check.clear_branch_join_defs f sb s2
          let bi1 ← bi1 + 1#usize
          let allow2 := back1 s3
          ok (cont (allow2, bi1))) = ok (done r) at step
        rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        dsimp only at step
        rw [bind_eq_ok] at step; obtain ⟨⟨s2, back1⟩, -, step⟩ := step
        change (do
          let s3 ← certcheck_mach.path_check.clear_branch_join_defs f sb s2
          let bi1 ← bi1 + 1#usize
          let allow2 := back1 s3
          ok (cont (allow2, bi1))) = ok (done r) at step
        rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        rw [bind_eq_ok] at step; obtain ⟨_, -, step⟩ := step
        nomatch Result.ok_injective step
    · rw [if_neg hlt] at step
      have hr := ControlFlow.done.inj (Result.ok_injective step)
      subst hr
      have hlen : pc.f_blocks.val.length ≤ bi1.val := by scalar_tac
      intro v hv
      obtain ⟨h0, hprevb⟩ := hP v hv
      exact ⟨h0, fun bi hbilt blk hblk => hprevb bi (Nat.lt_of_lt_of_le hbilt hlen) hbilt blk hblk⟩

/-- Every `ov` with `allow.val[ov]? = some true` after `smf_allow_vals` is entry-readable and is
never defined by any instruction in `pc.f_blocks` or any block parameter of `pc.f_blocks[1..]`. -/
theorem smf_allow_vals_spec {f : SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {readable : Slice Bool} {allow : alloc.vec.Vec Bool}
    (h : certcheck_mach.path_check.smf_allow_vals f pc readable = ok allow) :
    ∀ v : Nat, allow.val[v]? = some true →
      readable.val[v]? = some true ∧
      ∀ (bi : Nat) (hbi : bi < pc.f_blocks.val.length) (blk : BeamcCore.Opt.ssa.SsaBlock),
        f.blocks.val[pc.f_blocks.val[bi].val]? = some blk →
        (0 < bi → ∀ p ∈ blk.params.val, p.val ≠ v) ∧
        (∀ si ∈ blk.instrs.val, ∀ defs,
          ssa.verify.instr_defs si (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok defs →
          ∀ d ∈ defs.val, d.val ≠ v) := by
  intro v hv
  obtain ⟨hr, hb⟩ := smf_allow_vals_join_spec h v hv
  exact ⟨hr, fun bi hbi blk hblk => ⟨(hb bi hbi blk hblk).1, (hb bi hbi blk hblk).2.1⟩⟩

end BeamcProofs.CertCheck.SrcMustFacts
