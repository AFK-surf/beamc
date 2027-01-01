import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.CertCheck.PairedVal
import BeamcProofs.CertCheck.LiveRebuild
import BeamcProofs.CertCheck.LiveWalk
import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.BarResPin
import BeamcProofs.CertCheck.FinishBarrierCollect
import BeamcProofs.CertCheck.CovIter
import BeamcProofs.CertCheck.RetWord
import BeamcProofs.CertCheck.MovedRec
import BeamcProofs.CertCheck.ApplySrcProjs

/-! # No arena node references a pending `.Fresh` node as a child

`FinishBarrierWalk.cohAtP_repin_fresh` needs:
`∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd → ∀ ch ∈ kidsW nd, ch.val ≠ flag.val`.

For a pending `.Fresh` node `flag` allocated by `paired_results` at the path start:
- Every node existing before `paired_results` has children `< ar3.nodes.val.length ≤ flag.val` (`Arena.WF`).
- Every node appended by `paired_results` is a `.Val` or `.Fresh` leaf (`kidsW = []`).
- Every `ar.intern` of a node whose children are all `≠ flag.val` preserves `NoKid flag.val ar`, and
  if the interned node is not `.Fresh`, its returned id is `≠ flag.val`.
- Every `ar.fresh` appends a `.Fresh` leaf at `ar.nodes.val.length > flag.val`, preserving `NoKid`.
-/

namespace BeamcProofs.CertCheck.PendFresh

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable (kidsW)
open BeamcProofs.CertCheck.Coh (wArena_prefix)
open BeamcProofs.CertCheck.AddSound (Grows prefix_getElem?)
open BeamcProofs.CertCheck.LiveWalk (StateNodeF)

/-- No node in `wArena ar` has `x` as a direct child. -/
def NoKid (x : Nat) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd → ∀ ch ∈ kidsW nd, ch.val ≠ x

/-- No node in `wArena ar` has `x` as a child, and neither `st` nor `lits` names `x`. -/
def NoKidS (x : Nat) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState)
    (lits : certcheck_word.Lits) : Prop :=
  NoKid x ar ∧ ¬ StateNodeF st x ∧ ∀ p ∈ lits.v.val, p.1.val ≠ x

/-- `NoKid` for a predicate `P` on node indices. -/
def NoKidP (P : Nat → Prop) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ (i : Nat) (nd : WNode), (wArena ar)[i]? = some nd → ∀ ch ∈ kidsW nd, ¬ P ch.val

theorem NoKidP.at {P : Nat → Prop} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : NoKidP P ar) {x : Nat} (hx : P x) : NoKid x ar :=
  fun i nd hnd ch hch heq => h i nd hnd ch hch (heq ▸ hx)

/-- `intern` either leaves `nodes` unchanged (dedup hit or overflow) or appends `[n]`. -/
theorem intern_nodes_eq_or_push {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) :
    ar'.nodes.val = ar.nodes.val ∨ ar'.nodes.val = ar.nodes.val ++ [n] := by
  unfold ssa_sym.sym.Arena.intern at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨self1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  have keep : self1.nodes = ar.nodes := by
    split at hs1
    · exact (BeamcProofs.CertCheck.ArenaOk.grow_frame hs1).1
    · cases Result.ok_injective hs1; rfl
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨slot1, found⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  change (if (found != ssa_sym.sym.NONE) = true then ok (found, self1) else _) = ok (id, ar') at h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact .inl (by rw [keep])
  · obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact .inl (by rw [keep])
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact .inr (by
        show v.val = ar.nodes.val ++ [n]
        rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hv, keep])

/-- `intern` preserves `NoKid` when the new node's children are all `≠ x`. -/
theorem intern_noKid {x : Nat} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar'))
    (nk : NoKid x ar)
    (hk : ∀ ch ∈ kidsW (ofExtractedLeaf n), ch.val ≠ x) :
    NoKid x ar' := by
  intro i nd hnd ch hch
  rcases intern_nodes_eq_or_push h with heq | hpush
  · have hnd' : (wArena ar)[i]? = some nd := by
      unfold wArena at hnd ⊢
      rwa [heq] at hnd
    exact nk i nd hnd' ch hch
  · unfold wArena at hnd
    rw [hpush, List.map_append, List.map_singleton] at hnd
    by_cases hlt : i < (ar.nodes.val.map ofExtractedLeaf).length
    · rw [List.getElem?_append_left hlt] at hnd
      exact nk i nd hnd ch hch
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hnd
      simp only [List.getElem?_cons] at hnd
      split at hnd
      · simp only [Option.some.injEq] at hnd
        subst hnd
        exact hk ch hch
      · cases hnd

/-- `intern` of a non-`.Fresh` node never returns an existing `.Fresh` node's id. -/
theorem intern_ne_fresh {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar'))
    (noOvf : ar'.overflow = false)
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hn : ∀ k, n ≠ .Fresh k) :
    id.val ≠ x := by
  intro heq
  obtain ⟨pre, named, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
  rcases named with ho | hnd
  · rw [noOvf] at ho; cases ho
  · rw [heq] at hnd
    have hfr' := prefix_getElem? pre hfr
    rw [hfr'] at hnd
    simp only [Option.some.injEq] at hnd
    exact hn kf hnd.symm

/-- `Arena.impl.fresh` either leaves `nodes` unchanged (overflow) or appends `[.Fresh k]` at `ar.nodes.val.length`. -/
theorem fresh_nodes_eq_or_push {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {id : U32}
    (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar')) :
    ar'.nodes.val = ar.nodes.val ∨
      ∃ k, ar'.nodes.val = ar.nodes.val ++ [.Fresh k] ∧ id.val = ar.nodes.val.length := by
  unfold ssa_sym.sym.Arena.impl.fresh at h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hi2
  have hi2' := (Result.ok_injective hi2).symm
  subst hi2'
  try dsimp only at h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact .inl rfl
  · obtain ⟨idv, hid, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ns, hpush, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hnp := BeamcProofs.CertCheck.ArenaOk.vec_push_val hpush
    have eid : idv.val = ar.nodes.val.length := by
      have e1 : UScalar.cast .U32 (alloc.vec.Vec.len ar.nodes) = idv := by
        first | exact Result.ok_injective hid | (simp only [lift] at hid; exact Result.ok_injective hid)
      rw [← e1, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
      simp [alloc.vec.Vec.len]
    exact .inr ⟨i1, hnp, eid⟩

/-- `Arena.impl.fresh` preserves `NoKid` (a `.Fresh` leaf has no children). -/
theorem fresh_noKid {x : Nat} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {id : U32}
    (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar'))
    (nk : NoKid x ar) : NoKid x ar' := by
  intro i nd hnd ch hch
  rcases fresh_nodes_eq_or_push h with heq | ⟨k, hpush, -⟩
  · have hnd' : (wArena ar)[i]? = some nd := by
      unfold wArena at hnd ⊢
      rwa [heq] at hnd
    exact nk i nd hnd' ch hch
  · unfold wArena at hnd
    rw [hpush, List.map_append, List.map_singleton] at hnd
    by_cases hlt : i < (ar.nodes.val.map ofExtractedLeaf).length
    · rw [List.getElem?_append_left hlt] at hnd
      exact nk i nd hnd ch hch
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hnd
      simp only [List.getElem?_cons] at hnd
      split at hnd
      · simp only [Option.some.injEq] at hnd
        subst hnd
        simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch
      · cases hnd

/-- Every node appended between `ar` and `ar'` is a childless leaf (`.Val` or `.Fresh`). -/
def OnlyLeavesAdded (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ar.nodes.val <+: ar'.nodes.val ∧
    ∀ i nd, ar.nodes.val.length ≤ i → ar'.nodes.val[i]? = some nd →
      kidsW (ofExtractedLeaf nd) = []

theorem OnlyLeavesAdded.refl (ar : BeamcCore.Opt.ssa_sym.sym.Arena) : OnlyLeavesAdded ar ar :=
  ⟨List.prefix_refl _, fun i nd hge hnd => by
    have hlt := (List.getElem?_eq_some_iff.mp hnd).1; omega⟩

theorem OnlyLeavesAdded.trans {a b c : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h1 : OnlyLeavesAdded a b) (h2 : OnlyLeavesAdded b c) : OnlyLeavesAdded a c :=
  ⟨h1.1.trans h2.1, fun i nd hge hnd => by
    by_cases hlt : i < b.nodes.val.length
    · rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? h2.1 (List.getElem?_eq_getElem hlt)] at hnd
      simp only [Option.some.injEq] at hnd
      exact h1.2 i nd hge (by rw [← hnd]; exact List.getElem?_eq_getElem hlt)
    · exact h2.2 i nd (Nat.le_of_not_lt hlt) hnd⟩

theorem fresh_onlyLeaves {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {id : U32}
    (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar')) : OnlyLeavesAdded ar ar' := by
  rcases fresh_nodes_eq_or_push h with heq | ⟨k, hpush, -⟩
  · refine ⟨by rw [heq], fun i nd hge hnd => ?_⟩
    rw [heq] at hnd; have := (List.getElem?_eq_some_iff.mp hnd).1; omega
  · refine ⟨⟨[.Fresh k], by rw [hpush]⟩, fun i nd hge hnd => ?_⟩
    rw [hpush, List.getElem?_append_right hge] at hnd
    simp only [List.getElem?_cons] at hnd
    split at hnd
    · simp only [Option.some.injEq] at hnd; subst hnd
      simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW]
    · cases hnd

theorem val_onlyLeaves {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {v id : U32}
    (h : ssa_sym.sym.Arena.val ar v = ok (id, ar')) : OnlyLeavesAdded ar ar' := by
  unfold ssa_sym.sym.Arena.val at h
  rcases intern_nodes_eq_or_push h with heq | hpush
  · refine ⟨by rw [heq], fun i nd hge hnd => ?_⟩
    rw [heq] at hnd; have := (List.getElem?_eq_some_iff.mp hnd).1; omega
  · refine ⟨⟨[.Val v], by rw [hpush]⟩, fun i nd hge hnd => ?_⟩
    rw [hpush, List.getElem?_append_right hge] at hnd
    simp only [List.getElem?_cons] at hnd
    split at hnd
    · simp only [Option.some.injEq] at hnd; subst hnd
      simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW]
    · cases hnd

/-- `pair_results_loop` only adds `.Val` leaves. -/
theorem pair_results_loop_onlyLeaves {defs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seen vs : alloc.vec.Vec U32} {dup : Bool} {d : Usize} {r}
    (h : certcheck_mach.path_check.pair_results_loop ar seen defs vs dup d = ok r) :
    OnlyLeavesAdded ar r.1 := by
  unfold certcheck_mach.path_check.pair_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (s : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize) =>
      certcheck_mach.path_check.pair_results_loop.body defs s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun s => OnlyLeavesAdded ar s.1)
    (fun s => OnlyLeavesAdded ar s.1) ?_ ?_ _ _ (OnlyLeavesAdded.refl ar) h
  · rintro ⟨a, sn, v, dp, i⟩ ⟨a', sn', v', dp', i'⟩ inv step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step ⊢
    split at step
    · split at step
      · simp at step
      · obtain ⟨vi, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a1, sn1, v1, dp1⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := step
        split at hbr
        · simp only [Result.ok.injEq, Prod.mk.injEq] at hbr
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hbr
          exact inv
        · obtain ⟨sn2, -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨nd, a2⟩, hval, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨v2, -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          simp only [Result.ok.injEq, Prod.mk.injEq] at hbr
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hbr
          exact inv.trans (val_onlyLeaves hval)
    · simp at step
  · rintro ⟨a, sn, v, dp, i⟩ ⟨a', sn', v', dp'⟩ inv step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step ⊢
    split at step
    · split at step
      · simp only [Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl, rfl, rfl⟩ := step
        exact inv
      · obtain ⟨vi, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a1, sn1, v1, dp1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
    · simp only [Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl, rfl, rfl⟩ := step
      exact inv

/-- `paired_results` only adds childless leaves (`.Val` or `.Fresh`). -/
theorem pair_results_onlyLeaves {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : U32} {seen : alloc.vec.Vec U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r) :
    OnlyLeavesAdded ar r.2.1 := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho
  rcases o with _ | ⟨b, k, left⟩
  · ok_inj h; subst h; exact OnlyLeavesAdded.refl ar
  · change (Std.bind _ _) = _ at h
    peel_bind h as sb
    peel_bind h as row
    peel_bind h as o1
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; exact OnlyLeavesAdded.refl ar
    · rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · ok_inj h; subst h; exact OnlyLeavesAdded.refl ar
      · peel_bind h as defs
        peel_bind h as b2
        peel_bind h as ⟨ar0, vs0⟩ with hf
        have o0 : OnlyLeavesAdded ar ar0 := by
          rw [ite_eq_iff] at hf
          rcases hf with ⟨-, hf⟩ | ⟨-, hf⟩
          · peel_bind hf as ⟨i, ar2⟩ with hfr
            peel_bind hf as vs1
            ok_inj hf; obtain ⟨rfl, rfl⟩ := hf
            exact fresh_onlyLeaves hfr
          · ok_inj hf; obtain ⟨rfl, rfl⟩ := hf
            exact OnlyLeavesAdded.refl ar
        peel_bind h as ⟨ar1, seen1, vs, dup⟩ with hl
        have o1 := o0.trans (pair_results_loop_onlyLeaves hl)
        change (if dup = true then ok (core.result.Result.Err (), ar1, seen1)
          else ok (core.result.Result.Ok (some vs), ar1, seen1)) = ok r at h
        split at h <;> (ok_inj h; subst h; exact o1)

theorem paired_results_onlyLeaves {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {rd : Slice Bool}
    {out : alloc.vec.Vec (U32 × alloc.vec.Vec U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar')) :
    OnlyLeavesAdded ar ar' := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : OnlyLeavesAdded ar ar1 := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => OnlyLeavesAdded ar x.1)
      (fun y => OnlyLeavesAdded ar y.1) ?_ ?_ _ _ (OnlyLeavesAdded.refl ar) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' inv step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r1, a1, sn1⟩ with hpr
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          have o1 := inv.trans (pair_results_onlyLeaves hpr)
          rcases r1 with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v
            ok_inj hm; obtain ⟨rfl, -, -, -⟩ := hm
            exact o1
          · ok_inj hm; obtain ⟨rfl, -, -, -⟩ := hm
            exact o1
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y inv step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r1, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step; exact inv
      · ok_inj step; subst step; exact inv
  change (if ok1 = true then ok (some out1, ar1) else ok (none, ar1)) = ok (some out, ar') at h
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; exact inv
  · ok_inj h; simp at h

/-- In a well-formed arena `ar` whose value-node kids are also `< i`, no node has a child `ch ≥ ar.nodes.val.length`
(other than `NONE`). -/
theorem noKid_of_wf {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (wf : ∀ i nd, (wArena ar)[i]? = some nd → ∀ ch ∈ kidsW nd, ch ≠ ssa_sym.sym.NONE → ch.val < i)
    {x : Nat} (hge : ar.nodes.val.length ≤ x) (hnn : x ≠ ssa_sym.sym.NONE.val) :
    NoKid x ar := by
  intro i nd hnd ch hch heq
  have hi : i < ar.nodes.val.length := by
    have h := (List.getElem?_eq_some_iff.mp hnd).1
    simpa [wArena, List.length_map] using h
  by_cases hne : ch = ssa_sym.sym.NONE
  · exact hnn (heq.symm.trans (congrArg UScalar.val hne))
  · have := wf i nd hnd ch hch hne; omega

/-- If `OnlyLeavesAdded ar ar'`, then `NoKid x ar` lifts to `NoKid x ar'`. -/
theorem NoKid.of_onlyLeaves {x : Nat} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : OnlyLeavesAdded ar ar') (nk : NoKid x ar) : NoKid x ar' := by
  intro i nd hnd ch hch
  by_cases hlt : i < ar.nodes.val.length
  · have hnd' : (wArena ar)[i]? = some nd := by
      have hpre := wArena_prefix h.1
      have hi : i < (wArena ar).length := by simpa [wArena, List.length_map] using hlt
      rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre (List.getElem?_eq_getElem hi)] at hnd
      simp only [Option.some.injEq] at hnd
      rw [← hnd]; exact List.getElem?_eq_getElem hi
    exact nk i nd hnd' ch hch
  · unfold wArena at hnd
    rw [List.getElem?_map] at hnd
    cases hg : ar'.nodes.val[i]? with
    | none => rw [hg] at hnd; cases hnd
    | some raw =>
      rw [hg] at hnd
      simp only [Option.map_some, Option.some.injEq] at hnd
      subst hnd
      have hkl := h.2 i raw (Nat.le_of_not_lt hlt) hg
      rw [hkl] at hch
      cases hch

/-- Right after `paired_results`, no node in `ar4` has any newly allocated `.Fresh` node `x` as a child. -/
theorem paired_results_noKid {ar3 ar4 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {rd : Slice Bool}
    {out : alloc.vec.Vec (U32 × alloc.vec.Vec U32)}
    (wf3 : ∀ i nd, (wArena ar3)[i]? = some nd → ∀ ch ∈ kidsW nd, ch ≠ ssa_sym.sym.NONE → ch.val < i)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some out, ar4))
    {x : Nat} (hge : ar3.nodes.val.length ≤ x) (hnn : x ≠ ssa_sym.sym.NONE.val) :
    NoKid x ar4 :=
  (noKid_of_wf wf3 hge hnn).of_onlyLeaves (paired_results_onlyLeaves hpr)

/-! ## `NoKid` across `imm`, `rebuild`, and `add` -/

theorem reaches_ne_of_noKid {x : Nat} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (nk : NoKid x ar)
    {a b : Nat} (ha : a ≠ x) (hr : BeamcProofs.CertCheck.Live.Reaches (wArena ar) a b) : b ≠ x := by
  cases hr with
  | refl => exact ha
  | tail _ hk =>
    obtain ⟨w, hw, -, k, hk, rfl⟩ := hk
    exact nk _ w hw k hk

theorem imm_noKid {x : Nat} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {c : U64} {id : U32}
    (h : ssa_sym.sym.Arena.imm ar c = ok (id, ar')) (nk : NoKid x ar) : NoKid x ar' :=
  intern_noKid h nk (by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW])

theorem imm_ne_fresh {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {c : U64} {id : U32}
    (h : ssa_sym.sym.Arena.imm ar c = ok (id, ar')) (noOvf : ar'.overflow = false)
    (hfr : ar.nodes.val[x]? = some (.Fresh kf)) : id.val ≠ x :=
  intern_ne_fresh h noOvf hfr (by intro k h; cases h)

theorem fold2_noKid {x : Nat} {kf : U32} {ar0 out : BeamcCore.Opt.ssa_sym.sym.Arena}
    {live : alloc.vec.Vec (U32 × Bool)} {acc0 accOut : U32}
    (hfr0 : ar0.nodes.val[x]? = some (.Fresh kf))
    (nk0 : NoKid x ar0)
    (hm : ∀ t ∈ live.val, t.1.val ≠ x)
    (h0 : acc0 = ssa_sym.sym.NONE ∨ acc0.val ≠ x)
    (h : ssa_sym.sym.Arena.rebuild_loop2 ar0 live acc0 0#usize = ok (out, accOut)) :
    Grows ar0 out ∧ (out.overflow = false → NoKid x out) ∧
      (out.overflow = false → accOut = ssa_sym.sym.NONE ∨ accOut.val ≠ x) := by
  unfold ssa_sym.sym.Arena.rebuild_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : BeamcCore.Opt.ssa_sym.sym.Arena × U32 × Usize) =>
      Grows ar0 s.1 ∧ (s.1.overflow = false → NoKid x s.1) ∧
        (s.1.overflow = false → s.2.1 = ssa_sym.sym.NONE ∨ s.2.1.val ≠ x))
    (fun (r : BeamcCore.Opt.ssa_sym.sym.Arena × U32) =>
      Grows ar0 r.1 ∧ (r.1.overflow = false → NoKid x r.1) ∧
        (r.1.overflow = false → r.2 = ssa_sym.sym.NONE ∨ r.2.val ≠ x))
    ?_ ?_ _ _ ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => nk0, fun _ => h0⟩ h
  · rintro ⟨self, acc, i⟩ x' ⟨hg, nk, hacc⟩ step
    simp only at hg nk hacc
    unfold ssa_sym.sym.Arena.rebuild_loop2.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨i2, b⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      have hi2 : i2.val ≠ x := by
        obtain ⟨h2b, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
        have := hm _ (List.getElem_mem h2b); rw [← e2] at this; exact this
      obtain ⟨⟨self1, acc1⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step; subst step
      split at hbr
      · ok_inj hbr; obtain ⟨rfl, rfl⟩ := hbr; exact ⟨hg, nk, hacc⟩
      · split at hbr
        · ok_inj hbr; obtain ⟨rfl, rfl⟩ := hbr; exact ⟨hg, nk, fun _ => .inr hi2⟩
        · rename_i hn
          obtain ⟨⟨acc2, self2⟩, hint, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          have e := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have g2 := BeamcProofs.CertCheck.AddSound.intern_grows hint
          refine ⟨⟨hg.1.trans g2.1, fun e => g2.2 (hg.2 e)⟩, ?_, fun ho => .inr ?_⟩
          · intro ho
            have hself := BeamcProofs.CertCheck.ArenaOk.intern_overflow hint ho
            exact intern_noKid hint (nk hself) (by
              intro ch hch
              simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch
              rcases hch with rfl | rfl
              · exact (hacc hself).resolve_left hn
              · exact hi2)
          · exact intern_ne_fresh hint ho (prefix_getElem? hg.1 hfr0) (by intro k h; cases h)
    · simp at step
  · rintro ⟨self, acc, i⟩ r ⟨hg, nk, hacc⟩ step
    simp only at hg nk hacc
    unfold ssa_sym.sym.Arena.rebuild_loop2.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact ⟨hg, nk, hacc⟩

theorem fold3_noKid {x : Nat} {kf : U32} {ar0 out : BeamcCore.Opt.ssa_sym.sym.Arena}
    {live : alloc.vec.Vec (U32 × Bool)} {acc0 accOut : U32}
    (hfr0 : ar0.nodes.val[x]? = some (.Fresh kf))
    (nk0 : NoKid x ar0)
    (hm : ∀ t ∈ live.val, t.1.val ≠ x)
    (h0 : acc0 = ssa_sym.sym.NONE ∨ acc0.val ≠ x)
    (h : ssa_sym.sym.Arena.rebuild_loop3 ar0 live acc0 0#usize = ok (out, accOut)) :
    Grows ar0 out ∧ (out.overflow = false → NoKid x out) ∧
      (out.overflow = false → accOut = ssa_sym.sym.NONE ∨ accOut.val ≠ x) := by
  unfold ssa_sym.sym.Arena.rebuild_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : BeamcCore.Opt.ssa_sym.sym.Arena × U32 × Usize) =>
      Grows ar0 s.1 ∧ (s.1.overflow = false → NoKid x s.1) ∧
        (s.1.overflow = false → s.2.1 = ssa_sym.sym.NONE ∨ s.2.1.val ≠ x))
    (fun (r : BeamcCore.Opt.ssa_sym.sym.Arena × U32) =>
      Grows ar0 r.1 ∧ (r.1.overflow = false → NoKid x r.1) ∧
        (r.1.overflow = false → r.2 = ssa_sym.sym.NONE ∨ r.2.val ≠ x))
    ?_ ?_ _ _ ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => nk0, fun _ => h0⟩ h
  · rintro ⟨self, acc, i⟩ x' ⟨hg, nk, hacc⟩ step
    simp only at hg nk hacc
    unfold ssa_sym.sym.Arena.rebuild_loop3.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨i2, b⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      have hi2 : i2.val ≠ x := by
        obtain ⟨h2b, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
        have := hm _ (List.getElem_mem h2b); rw [← e2] at this; exact this
      obtain ⟨⟨self1, acc1⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step; subst step
      split at hbr
      · obtain ⟨⟨self2, base⟩, hb0, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        obtain ⟨⟨acc2, self3⟩, hint, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        have e := Result.ok_injective hbr
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hbase : Grows self self2 ∧ (self2.overflow = false → NoKid x self2) ∧
            (self2.overflow = false → base.val ≠ x) := by
          split at hb0
          · obtain ⟨⟨base1, self4⟩, himm, hb0⟩ := (bind_eq_ok _ _ _).mp hb0
            have e0 := Result.ok_injective hb0
            simp only [Prod.mk.injEq] at e0
            obtain ⟨rfl, rfl⟩ := e0
            refine ⟨BeamcProofs.CertCheck.AddSound.intern_grows himm, ?_, ?_⟩
            · intro ho2
              have ho1 := BeamcProofs.CertCheck.ArenaOk.intern_overflow himm ho2
              exact imm_noKid himm (nk ho1)
            · intro ho2
              exact imm_ne_fresh himm ho2 (prefix_getElem? hg.1 hfr0)
          · rename_i hn
            have e0 := Result.ok_injective hb0
            simp only [Prod.mk.injEq] at e0
            obtain ⟨rfl, rfl⟩ := e0
            exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, nk, fun ho => (hacc ho).resolve_left hn⟩
        obtain ⟨g1, nk1, hb1⟩ := hbase
        have g2 := BeamcProofs.CertCheck.AddSound.intern_grows hint
        refine ⟨⟨(hg.1.trans g1.1).trans g2.1, fun e => g2.2 (g1.2 (hg.2 e))⟩, ?_, fun ho => .inr ?_⟩
        · intro ho
          have hself2 := BeamcProofs.CertCheck.ArenaOk.intern_overflow hint ho
          exact intern_noKid hint (nk1 hself2) (by
            intro ch hch
            simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch
            rcases hch with rfl | rfl
            · exact hb1 hself2
            · exact hi2)
        · exact intern_ne_fresh hint ho (prefix_getElem? (hg.1.trans g1.1) hfr0) (by intro k h; cases h)
      · have e := Result.ok_injective hbr
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨hg, nk, hacc⟩
    · simp at step
  · rintro ⟨self, acc, i⟩ r ⟨hg, nk, hacc⟩ step
    simp only at hg nk hacc
    unfold ssa_sym.sym.Arena.rebuild_loop3.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · ok_inj step; subst step; exact ⟨hg, nk, hacc⟩

theorem rebuild_noKid {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {terms terms1 : alloc.vec.Vec (U32 × Bool)} {k : U64} {r : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (nk : NoKid x ar)
    (hp : ∀ t ∈ terms.val, t.1.val ≠ x)
    (h : ssa_sym.sym.Arena.rebuild ar terms k = ok (r, ar', terms1)) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar') ∧ (ar'.overflow = false → r.val ≠ x) := by
  unfold ssa_sym.sym.Arena.rebuild at h
  obtain ⟨t1, ht1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨live, hlive, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨self1, acc⟩, hf2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨self2, acc1⟩, hf3, h⟩ := (bind_eq_ok _ _ _).mp h
  have hm := BeamcProofs.CertCheck.AddReach.sort_allS
    (BeamcProofs.CertCheck.AddReach.cancel_allP (P := fun u => u.val ≠ x) ht1 (fun t ht => .inr (hp t ht))) hlive
  obtain ⟨g2, nk2, a2⟩ := fold2_noKid hfr nk hm (.inl rfl) hf2
  replace h : (if acc1 = ssa_sym.sym.NONE then (do
        let (acc2, self3) ← ssa_sym.sym.Arena.imm self2 k
        ok (acc2, self3, t1))
      else if k = 0#u64 then ok (acc1, self2, t1)
      else (do
        let (c, self3) ← ssa_sym.sym.Arena.imm self2 k
        let (acc2, self4) ← ssa_sym.sym.Arena.intern self3 (BeamcCore.Opt.ssa_sym.sym.Node.Add acc1 c)
        ok (acc2, self4, t1))) = ok (r, ar', terms1) := h
  by_cases ho1 : self1.overflow = true
  · have g3 := (BeamcProofs.CertCheck.AddReach.fold3_reach
      (C := fun _ => True) (G := fun _ _ => True)
      ⟨fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
      (fun _ _ _ _ _ _ => trivial) (.inr (fun _ _ _ _ => trivial)) hf3).1
    have ho2 : self2.overflow = true := g3.2 ho1
    have htail : Grows self2 ar' ∧ ar'.overflow = true := by
      split at h
      · obtain ⟨⟨acc2, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, -⟩ := e
        have gi := BeamcProofs.CertCheck.AddSound.intern_grows himm
        exact ⟨gi, gi.2 ho2⟩
      · split at h
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, -⟩ := e
          exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, ho2⟩
        · obtain ⟨⟨c, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨acc2, self4⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, -⟩ := e
          have gi := BeamcProofs.CertCheck.AddSound.intern_grows himm
          have gn := BeamcProofs.CertCheck.AddSound.intern_grows hint
          exact ⟨⟨gi.1.trans gn.1, fun e => gn.2 (gi.2 e)⟩, gn.2 (gi.2 ho2)⟩
    obtain ⟨gf, ho'⟩ := htail
    refine ⟨⟨(g2.1.trans g3.1).trans gf.1, fun e => gf.2 (g3.2 (g2.2 e))⟩, ?_, ?_⟩
    · intro ho; rw [ho'] at ho; cases ho
    · intro ho; rw [ho'] at ho; cases ho
  · have hno1 : self1.overflow = false := by cases h1 : self1.overflow <;> simp_all
    obtain ⟨g3, nk3, a3⟩ := fold3_noKid (prefix_getElem? g2.1 hfr) (nk2 hno1) hm (a2 hno1) hf3
    have g23 : Grows ar self2 := ⟨g2.1.trans g3.1, fun e => g3.2 (g2.2 e)⟩
    split at h
    · obtain ⟨⟨acc2, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      have gi := BeamcProofs.CertCheck.AddSound.intern_grows himm
      refine ⟨⟨g23.1.trans gi.1, fun e => gi.2 (g23.2 e)⟩, ?_, ?_⟩
      · intro ho
        exact imm_noKid himm (nk3 (BeamcProofs.CertCheck.ArenaOk.intern_overflow himm ho))
      · intro ho
        exact imm_ne_fresh himm ho (prefix_getElem? g23.1 hfr)
    · rename_i hn
      split at h
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact ⟨g23, nk3, fun ho => (a3 ho).resolve_left hn⟩
      · obtain ⟨⟨c, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨acc2, self4⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        have gi := BeamcProofs.CertCheck.AddSound.intern_grows himm
        have gn := BeamcProofs.CertCheck.AddSound.intern_grows hint
        refine ⟨⟨(g23.1.trans gi.1).trans gn.1, fun e => gn.2 (gi.2 (g23.2 e))⟩, ?_, ?_⟩
        · intro ho
          have hself3 := BeamcProofs.CertCheck.ArenaOk.intern_overflow hint ho
          have hself2 := BeamcProofs.CertCheck.ArenaOk.intern_overflow himm hself3
          exact intern_noKid hint (imm_noKid himm (nk3 hself2)) (by
            intro ch hch
            simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch
            rcases hch with rfl | rfl
            · exact (a3 hself2).resolve_left hn
            · exact imm_ne_fresh himm hself3 (prefix_getElem? g23.1 hfr))
        · intro ho
          exact intern_ne_fresh hint ho (prefix_getElem? (g23.1.trans gi.1) hfr) (by intro k h; cases h)

theorem add_noKid {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {a b r : U32} {neg : Bool}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (nk : NoKid x ar)
    (ha : a.val ≠ x) (hb : b.val ≠ x)
    (h : ssa_sym.sym.Arena.add ar a b neg = ok (r, ar')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar') ∧ (ar'.overflow = false → r.val ≠ x) := by
  unfold ssa_sym.sym.Arena.add at h
  obtain ⟨⟨b1, terms, k⟩, hfa, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨terms1, k1, ok1⟩, hfb, h⟩ := (bind_eq_ok _ _ _).mp h
  have fa := BeamcProofs.CertCheck.AddReach.flatten_reach ar a false _ _ _ hfa
  replace h : (if ok1 then (do
        let (i, self1, _) ← ssa_sym.sym.Arena.rebuild ar terms1 k1
        ok (i, self1))
      else (do
        let n ← if neg then ok (BeamcCore.Opt.ssa_sym.sym.Node.Sub a b)
          else ok (BeamcCore.Opt.ssa_sym.sym.Node.Add a b)
        ssa_sym.sym.Arena.intern ar n)) = ok (r, ar') := h
  split at h
  · obtain ⟨⟨i, self1, t'⟩, hreb, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine rebuild_noKid hfr nk ?_ hreb
    intro t ht
    split at hfb
    · obtain ⟨⟨ok2, terms2, k2⟩, hf2, hfb⟩ := (bind_eq_ok _ _ _).mp hfb
      have e2 := Result.ok_injective hfb
      simp only [Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl, rfl⟩ := e2
      rcases BeamcProofs.CertCheck.AddReach.flatten_reach ar b neg _ _ _ hf2 t ht with m | m
      · rcases fa t m with m' | m'
        · simp [alloc.vec.Vec.new] at m'
        · exact reaches_ne_of_noKid nk ha m'
      · exact reaches_ne_of_noKid nk hb m
    · have e2 := Result.ok_injective hfb
      simp only [Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl, rfl⟩ := e2
      rcases fa t ht with m' | m'
      · simp [alloc.vec.Vec.new] at m'
      · exact reaches_ne_of_noKid nk ha m'
  · obtain ⟨n, hn', h⟩ := (bind_eq_ok _ _ _).mp h
    refine ⟨BeamcProofs.CertCheck.AddSound.intern_grows h, ?_, ?_⟩
    · intro ho
      have ho0 := BeamcProofs.CertCheck.ArenaOk.intern_overflow h ho
      refine intern_noKid h (nk_of_eq nk ho0) ?_
      split at hn'
      · ok_inj hn'; subst hn'; intro ch hch
        simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch
        rcases hch with rfl | rfl <;> assumption
      · ok_inj hn'; subst hn'; intro ch hch
        simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch
        rcases hch with rfl | rfl <;> assumption
    · intro ho
      refine intern_ne_fresh h ho hfr ?_
      split at hn'
      · ok_inj hn'; subst hn'; intro k hk; cases hk
      · ok_inj hn'; subst hn'; intro k hk; cases hk
  where nk_of_eq {x : Nat} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (h : NoKid x ar) (_ : ar.overflow = false) := h

theorem alu_noKid {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {op : beamc_core.mach.AluOp} {a b r : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (nk : NoKid x ar)
    (ha : a.val ≠ x) (hb : b.val ≠ x)
    (h : ssa_sym.sym.Arena.alu ar op a b = ok (r, ar')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar') ∧ (ar'.overflow = false → r.val ≠ x) := by
  have pick : ∀ u v : U32, (if a <= b then ok (a, b) else ok (b, a) : Result _) = ok (u, v) →
      u.val ≠ x ∧ v.val ≠ x := by
    intro u v e
    rcases BeamcProofs.CertCheck.AddSound.order_pair e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
  have inb : ∀ (n : BeamcCore.Opt.ssa_sym.sym.Node),
      (∀ ch ∈ kidsW (ofExtractedLeaf n), ch.val ≠ x) → (∀ k, n ≠ .Fresh k) →
      ssa_sym.sym.Arena.intern ar n = ok (r, ar') →
      Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar') ∧ (ar'.overflow = false → r.val ≠ x) :=
    fun n hk hn hi =>
      ⟨BeamcProofs.CertCheck.AddSound.intern_grows hi,
        fun _ => intern_noKid hi nk hk,
        fun ho => intern_ne_fresh hi ho hfr hn⟩
  have imm' : ∀ c, ssa_sym.sym.Arena.imm ar c = ok (r, ar') →
      Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar') ∧ (ar'.overflow = false → r.val ≠ x) :=
    fun c hi =>
      ⟨BeamcProofs.CertCheck.AddSound.intern_grows hi,
        fun _ => imm_noKid hi nk,
        fun ho => imm_ne_fresh hi ho hfr⟩
  unfold ssa_sym.sym.Arena.alu at h
  obtain ⟨ca, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cb, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases op
  case Add => exact add_noKid hfr nk ha hb h
  case Sub => exact add_noKid hfr nk ha hb h
  case And =>
    have go : ∀ u v : U32, (if a <= b then ok (a, b) else ok (b, a) : Result _) = ok (u, v) →
        (if u = v then ok (u, ar) else ssa_sym.sym.Arena.intern ar (.And u v)) = ok (r, ar') →
        Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar') ∧ (ar'.overflow = false → r.val ≠ x) := by
      intro u v huv hb'
      obtain ⟨hu, hv⟩ := pick u v huv
      split at hb'
      · ok_inj hb'; obtain ⟨rfl, rfl⟩ := hb'
        exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => nk, fun _ => hu⟩
      · exact inb (.And u v) (by intro ch hch; simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch; rcases hch with rfl | rfl <;> assumption)
          (by intro k hk; cases hk) hb'
    cases ca
    · obtain ⟨⟨u, v⟩, huv, h⟩ := (bind_eq_ok _ _ _).mp h; exact go u v huv h
    · cases cb
      · obtain ⟨⟨u, v⟩, huv, h⟩ := (bind_eq_ok _ _ _).mp h; exact go u v huv h
      · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h; exact imm' i h
  case Or =>
    have go : ∀ u v : U32, (if a <= b then ok (a, b) else ok (b, a) : Result _) = ok (u, v) →
        (if u = v then ok (u, ar) else ssa_sym.sym.Arena.intern ar (.Or u v)) = ok (r, ar') →
        Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar') ∧ (ar'.overflow = false → r.val ≠ x) := by
      intro u v huv hb'
      obtain ⟨hu, hv⟩ := pick u v huv
      split at hb'
      · ok_inj hb'; obtain ⟨rfl, rfl⟩ := hb'
        exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => nk, fun _ => hu⟩
      · exact inb (.Or u v) (by intro ch hch; simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch; rcases hch with rfl | rfl <;> assumption)
          (by intro k hk; cases hk) hb'
    cases ca
    · obtain ⟨⟨u, v⟩, huv, h⟩ := (bind_eq_ok _ _ _).mp h; exact go u v huv h
    · cases cb
      · obtain ⟨⟨u, v⟩, huv, h⟩ := (bind_eq_ok _ _ _).mp h; exact go u v huv h
      · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h; exact imm' i h
  case Xor =>
    have go : (if a = b then ssa_sym.sym.Arena.imm ar 0#u64 else (do
          let (u, v) ← (if a <= b then ok (a, b) else ok (b, a) : Result _)
          ssa_sym.sym.Arena.intern ar (.Xor u v))) = ok (r, ar') →
        Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar') ∧ (ar'.overflow = false → r.val ≠ x) := by
      intro hb'
      split at hb'
      · exact imm' 0#u64 hb'
      · obtain ⟨⟨u, v⟩, huv, hb'⟩ := (bind_eq_ok _ _ _).mp hb'
        obtain ⟨hu, hv⟩ := pick u v huv
        exact inb (.Xor u v) (by intro ch hch; simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch; rcases hch with rfl | rfl <;> assumption)
          (by intro k hk; cases hk) hb'
    cases ca
    · exact go h
    · cases cb
      · exact go h
      · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h; exact imm' i h
  case Mul =>
    cases ca
    · obtain ⟨⟨u, v⟩, huv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hu, hv⟩ := pick u v huv
      exact inb (.Mul u v) (by intro ch hch; simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch; rcases hch with rfl | rfl <;> assumption)
        (by intro k hk; cases hk) h
    · cases cb
      · obtain ⟨⟨u, v⟩, huv, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨hu, hv⟩ := pick u v huv
        exact inb (.Mul u v) (by intro ch hch; simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch; rcases hch with rfl | rfl <;> assumption)
          (by intro k hk; cases hk) h
      · obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h; exact imm' i h

theorem mem_read_noKid {x : Nat} {kf : U32} {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {addr : U32} {wd : U8} {x1 : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (ha : addr.val ≠ x)
    (h : certcheck_mach.mem_read ar st addr wd = ok (x1, ar1)) :
    Grows ar ar1 ∧ (ar1.overflow = false → NoKid x ar1) ∧ (ar1.overflow = false → x1.val ≠ x) := by
  unfold certcheck_mach.mem_read at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · ok_inj h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => nk, fun _ heq => hnn heq.symm⟩
  obtain ⟨rl, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · ok_inj h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => nk, fun _ heq => hnn heq.symm⟩
  obtain ⟨out, dn, hloop, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
  have post := BeamcProofs.CertCheck.MemRead.mem_read_loop_spec hloop
  split at h
  · rename_i hdn
    ok_inj h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => nk, fun _ heq => ?_⟩
    by_cases hne : out = ssa_sym.sym.NONE
    · exact hnn (heq.symm.trans (congrArg UScalar.val hne))
    · obtain ⟨k, hk, hv, -, -⟩ := post.1 (by simpa using hdn) hne
      exact nst (.inl (.inr (.inl ⟨st.mem.val[k], List.getElem_mem hk, .inr (by rw [hv]; exact heq)⟩)))
  · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨e, ar2, himm, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
    have gi := BeamcProofs.CertCheck.AddSound.intern_grows himm
    split at h
    · have gn := BeamcProofs.CertCheck.AddSound.intern_grows h
      refine ⟨⟨gi.1.trans gn.1, fun e => gn.2 (gi.2 e)⟩, ?_, ?_⟩
      · intro ho
        have _ := BeamcProofs.CertCheck.ArenaOk.intern_overflow h ho
        exact intern_noKid h (imm_noKid himm nk) (by
          intro ch hch; simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch; subst hch; exact ha)
      · intro ho
        exact intern_ne_fresh h ho (prefix_getElem? gi.1 hfr) (by intro k hk; cases hk)
    · obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have gn := BeamcProofs.CertCheck.AddSound.intern_grows h
      refine ⟨⟨gi.1.trans gn.1, fun e => gn.2 (gi.2 e)⟩, ?_, ?_⟩
      · intro ho
        have ho2 := BeamcProofs.CertCheck.ArenaOk.intern_overflow h ho
        exact intern_noKid h (imm_noKid himm nk) (by
          intro ch hch
          obtain ⟨-, ks⟩ := BeamcProofs.CertCheck.LiveRebuild.opaque_leaf i3 addr e
          rcases ks ch hch with rfl | rfl
          · exact ha
          · exact imm_ne_fresh himm ho2 hfr)
      · intro ho
        exact intern_ne_fresh h ho (prefix_getElem? gi.1 hfr) (by intro k hk; cases hk)

/-! ## `NoKid` across `reg_get`, `certcheck_mach.rebuild`, `subst`, and `subst_flags` -/

theorem fresh_ne_of_lt {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {id : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar'))
    (noOvf : ar'.overflow = false) :
    id.val ≠ x := by
  have hxlt : x < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hfr).1
  unfold ssa_sym.sym.Arena.impl.fresh at h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hi2
  have hi2' := (Result.ok_injective hi2).symm
  subst hi2'
  try dsimp only at h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    simp at noOvf
  · obtain ⟨idv, hid, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ns, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have e1 : UScalar.cast .U32 (alloc.vec.Vec.len ar.nodes) = idv := by
      first | exact Result.ok_injective hid | (simp only [lift] at hid; exact Result.ok_injective hid)
    have eid : idv.val = ar.nodes.val.length := by
      rw [← e1, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
      simp [alloc.vec.Vec.len]
    omega

theorem fresh_grows {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {id : U32}
    (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar')) : Grows ar ar' := by
  unfold ssa_sym.sym.Arena.impl.fresh at h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hi2
  have hi2' := (Result.ok_injective hi2).symm
  subst hi2'
  try dsimp only at h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨List.prefix_refl _, fun _ => rfl⟩
  · obtain ⟨idv, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ns, hpush, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨⟨[BeamcCore.Opt.ssa_sym.sym.Node.Fresh i1], by rw [BeamcProofs.CertCheck.ArenaOk.vec_push_val hpush]⟩, _root_.id⟩

theorem reg_get_noKid {x : Nat} {kf : U32} {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st1 : certcheck_mach.MState} {r id : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (h : certcheck_mach.reg_get ar st r = ok (id, ar1, st1)) :
    Grows ar ar1 ∧ (ar1.overflow = false → NoKid x ar1 ∧ ¬ StateNodeF st1 x ∧ id.val ≠ x) := by
  have hfresh : ∀ (i : Usize), (do
      let (idv, ar1') ← ssa_sym.sym.Arena.impl.fresh ar
      let v ← certcheck_word.insert_pair st.regs i (r, idv)
      ok (idv, ar1', { st with regs := v })) = ok (id, ar1, st1) →
      Grows ar ar1 ∧ (ar1.overflow = false → NoKid x ar1 ∧ ¬ StateNodeF st1 x ∧ id.val ≠ x) := by
    intro i hf
    obtain ⟨⟨idv, ar1'⟩, hfr1, hf⟩ := (bind_eq_ok _ _ _).mp hf
    obtain ⟨v, hv, hf⟩ := (bind_eq_ok _ _ _).mp hf
    have e := Result.ok_injective hf
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have g := fresh_grows hfr1
    refine ⟨g, fun ho => ⟨fresh_noKid hfr1 nk, ?_, fresh_ne_of_lt hfr hfr1 ho⟩⟩
    intro hs
    have hne := fresh_ne_of_lt hfr hfr1 ho
    rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hf, hx⟩)
    · rcases BeamcProofs.CertCheck.SubstMemo.insert_pair_mem hv e he with he' | rfl
      · exact nst (.inl (.inl ⟨e, he', rfl⟩))
      · exact hne rfl
    · exact nst (.inl (.inr (.inl ⟨e, he, hx⟩)))
    · exact nst (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
    · exact nst (.inl (.inr (.inr (.inr (.inl ⟨e, he, rfl⟩)))))
    · exact nst (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
    · exact nst (.inr ⟨hf, hx⟩)
  unfold certcheck_mach.reg_get at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨⟨i2, i3⟩, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if i2 = r then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨hi_lt, hval⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi
      have hmem : (i2, i3) ∈ st.regs.val := hval ▸ List.getElem_mem hi_lt
      exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _,
        fun _ => ⟨nk, nst, fun heq => nst (.inl (.inl ⟨(i2, i3), hmem, heq⟩))⟩⟩
    · exact hfresh i h
  · exact hfresh i h

/-- Helper: `mem_m` gives `i.val ≠ x` from the memo invariant when `c.val ≠ x`. -/
theorem memo_m_ne {x : Nat} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {memo : Slice (U32 × U32)}
    {c i : U32}
    (hgood : ∀ p ∈ memo.val, p.1.val ≠ x → ar.overflow = false → p.2.val ≠ x)
    (hm : certcheck_mach.m memo c = ok i)
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (ho : ar.overflow = false)
    (hc : c.val ≠ x) : i.val ≠ x := by
  unfold certcheck_mach.m at hm
  split at hm
  · have e := Result.ok_injective hm
    subst e
    exact fun heq => hnn heq.symm
  · by_cases hvn : i = ssa_sym.sym.NONE
    · rw [hvn]; exact fun heq => hnn heq.symm
    · exact hgood (c, i) (BeamcProofs.CertCheck.SubstMemo.memo_get_mem hm hvn) hc ho

set_option maxHeartbeats 3000000 in
theorem rebuild_mach_noKid {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {memo : Slice (U32 × U32)} {top r : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (hoa : ar.overflow = false)
    (htop : top.val ≠ x)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hgood : ∀ p ∈ memo.val, p.1.val ≠ x → ar.overflow = false → p.2.val ≠ x)
    (h : certcheck_mach.rebuild ar st memo top = ok (r, ar', st')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x ∧ r.val ≠ x) := by
  have triv : (ok (top, ar, st) : Result _) = ok (r, ar', st') →
      Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x ∧ r.val ≠ x) := by
    intro e
    have e' := Result.ok_injective e
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl, rfl⟩ := e'
    exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst, htop⟩⟩
  have trivNone : (ok (ssa_sym.sym.NONE, ar, st) : Result _) = ok (r, ar', st') →
      Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x ∧ r.val ≠ x) := by
    intro e
    have e' := Result.ok_injective e
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl, rfl⟩ := e'
    exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst, fun heq => hnn heq.symm⟩⟩
  unfold certcheck_mach.rebuild at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  have kid_ne : ∀ (c : U32), decodeLeaf n = none → c ∈ kidsW (ofExtracted n) → c.val ≠ x :=
    fun c hd hc => nk top.val (ofExtracted n) (BeamcProofs.CertCheck.Rebuild.w_plain hn' hd) c hc
  cases o with
  | some l =>
    cases l with
    | Reg rg =>
      exact reg_get_noKid hfr nk nst h
    | Flags =>
      try dsimp only at h
      split at h
      · obtain ⟨⟨x1, ar1⟩, hfr1, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        refine ⟨fresh_grows hfr1, fun ho' => ?_⟩
        have hne := fresh_ne_of_lt hfr hfr1 ho'
        refine ⟨fresh_noKid hfr1 nk, fun hs => ?_, hne⟩
        rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨_, hx⟩)
        · exact nst (.inl (.inl ⟨e, he, rfl⟩))
        · exact nst (.inl (.inr (.inl ⟨e, he, hx⟩)))
        · exact nst (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
        · exact nst (.inl (.inr (.inr (.inr (.inl ⟨e, he, rfl⟩)))))
        · exact nst (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
        · exact hne hx.symm
      · rename_i hfne
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _,
          fun _ => ⟨nk, nst, fun heq => nst (.inr ⟨hfne, heq.symm⟩)⟩⟩
    | Mem a wd =>
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have dec := BeamcProofs.CertCheck.LeafDecode.leaf_decode ho
      have ha_ne : a.val ≠ x := by
        have hw : (wArena ar)[top.val]? = some (BeamcProofs.CertCheck.LeafDecode.leafW (.Mem a wd)) := by
          rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hn']
          simp [ofExtractedLeaf, dec]
        exact nk top.val _ hw a (by simp [BeamcProofs.CertCheck.LeafDecode.leafW, kidsW])
      obtain ⟨g, hnk, hne⟩ := mem_read_noKid hfr hnn nk nst (memo_m_ne hgood hi hnn hoa ha_ne) hm
      exact ⟨g, fun ho' => ⟨hnk ho', nst, hne ho'⟩⟩
  | none =>
    cases n with
    | Val _ => exact triv h
    | Int _ => exact triv h
    | AtomC _ => exact triv h
    | NilC => exact triv h
    | FloatC _ => exact triv h
    | LitC _ => exact triv h
    | I64C _ => exact triv h
    | BoolC _ => exact triv h
    | F64C _ => exact triv h
    | Op _ _ _ => exact trivNone h
    | Fails _ _ _ => exact trivNone h
    | Imm _ => exact triv h
    | Fresh _ => exact triv h
    | SpEntry => exact triv h
    | Ctx => exact triv h
    | Csr _ => exact triv h
    | CallRet _ _ => exact triv h
    | CallExc _ => exact triv h
    | Literal _ => exact triv h
    | XEntry _ => exact triv h
    | XRet => exact triv h
    | PrimDesc _ => exact triv h
    | Add a b =>
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ha : a.val ≠ x := kid_ne a (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      have hb : b.val ≠ x := kid_ne b (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      obtain ⟨g, hnk, hne⟩ := add_noKid hfr nk (memo_m_ne hgood hi hnn hoa ha) (memo_m_ne hgood hi1 hnn hoa hb) hop
      exact ⟨g, fun ho' => ⟨hnk ho', nst, hne ho'⟩⟩
    | Sub a b =>
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ha : a.val ≠ x := kid_ne a (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      have hb : b.val ≠ x := kid_ne b (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      obtain ⟨g, hnk, hne⟩ := add_noKid hfr nk (memo_m_ne hgood hi hnn hoa ha) (memo_m_ne hgood hi1 hnn hoa hb) hop
      exact ⟨g, fun ho' => ⟨hnk ho', nst, hne ho'⟩⟩
    | And a b =>
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ha : a.val ≠ x := kid_ne a (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      have hb : b.val ≠ x := kid_ne b (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      obtain ⟨g, hnk, hne⟩ := alu_noKid hfr nk (memo_m_ne hgood hi hnn hoa ha) (memo_m_ne hgood hi1 hnn hoa hb) hop
      exact ⟨g, fun ho' => ⟨hnk ho', nst, hne ho'⟩⟩
    | Or a b =>
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ha : a.val ≠ x := kid_ne a (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      have hb : b.val ≠ x := kid_ne b (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      obtain ⟨g, hnk, hne⟩ := alu_noKid hfr nk (memo_m_ne hgood hi hnn hoa ha) (memo_m_ne hgood hi1 hnn hoa hb) hop
      exact ⟨g, fun ho' => ⟨hnk ho', nst, hne ho'⟩⟩
    | Xor a b =>
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ha : a.val ≠ x := kid_ne a (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      have hb : b.val ≠ x := kid_ne b (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      obtain ⟨g, hnk, hne⟩ := alu_noKid hfr nk (memo_m_ne hgood hi hnn hoa ha) (memo_m_ne hgood hi1 hnn hoa hb) hop
      exact ⟨g, fun ho' => ⟨hnk ho', nst, hne ho'⟩⟩
    | Mul a b =>
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ha : a.val ≠ x := kid_ne a (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      have hb : b.val ≠ x := kid_ne b (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      obtain ⟨g, hnk, hne⟩ := alu_noKid hfr nk (memo_m_ne hgood hi hnn hoa ha) (memo_m_ne hgood hi1 hnn hoa hb) hop
      exact ⟨g, fun ho' => ⟨hnk ho', nst, hne ho'⟩⟩
    | Shift sc a k =>
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ha : a.val ≠ x := kid_ne a (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      have hi_ne : i.val ≠ x := memo_m_ne hgood hi hnn hoa ha
      refine ⟨BeamcProofs.CertCheck.AddSound.intern_grows hint, fun ho' => ⟨?_, nst, ?_⟩⟩
      · exact intern_noKid hint nk (by intro c hc; simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hc; subst hc; exact hi_ne)
      · exact intern_ne_fresh hint ho' hfr (by intro k' hk'; cases hk')
    | SetCC c a b =>
      obtain ⟨n1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
      rw [BeamcProofs.CertCheck.Rebuild.in_flags_eq] at hn2
      have e2 := Result.ok_injective hn2
      subst e2
      obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨fa, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨fl, hfl, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨n3, hn3, h⟩ := (bind_eq_ok _ _ _).mp h
        have hn3' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn3
        have ha : a.val ≠ x := kid_ne a (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
        have hfl_ne : fl.val ≠ x := memo_m_ne hgood hfl hnn hoa ha
        by_cases hsub : ∃ p q, n3 = .Sub p q
        · obtain ⟨p, q, rfl⟩ := hsub
          try dsimp only at h
          by_cases hc : c ≤ 11#u8
          · rw [if_pos hc] at h
            obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            have hp_ne : p.val ≠ x := nk fl.val _ (BeamcProofs.CertCheck.Rebuild.w_plain hn3' (by simp [decodeLeaf])) p (by simp [ofExtracted, kidsW])
            have hq_ne : q.val ≠ x := nk fl.val _ (BeamcProofs.CertCheck.Rebuild.w_plain hn3' (by simp [decodeLeaf])) q (by simp [ofExtracted, kidsW])
            refine ⟨BeamcProofs.CertCheck.AddSound.intern_grows hint, fun ho' => ⟨?_, nst, ?_⟩⟩
            · exact intern_noKid hint nk (by intro ch hch; simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch; rcases hch with rfl | rfl <;> assumption)
            · exact intern_ne_fresh hint ho' hfr (by intro k' hk'; cases hk')
          · rw [if_neg hc] at h
            obtain ⟨ci0, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨ci, ar1, himm, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
            obtain ⟨x1, ar2, hint, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
            have e := Result.ok_injective h
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            have gi := BeamcProofs.CertCheck.AddSound.intern_grows himm
            have gn := BeamcProofs.CertCheck.AddSound.intern_grows hint
            refine ⟨⟨gi.1.trans gn.1, fun e => gn.2 (gi.2 e)⟩, fun ho' => ⟨?_, nst, ?_⟩⟩
            · have ho1 := BeamcProofs.CertCheck.ArenaOk.intern_overflow hint ho'
              exact intern_noKid hint (imm_noKid himm nk) (by
                intro ch hch
                obtain ⟨-, ks⟩ := BeamcProofs.CertCheck.LiveRebuild.opaque_leaf certcheck_mach.OPQ_FLAGS_COND ci fl
                rcases ks ch hch with rfl | rfl
                · exact imm_ne_fresh himm ho1 hfr
                · exact hfl_ne)
            · exact intern_ne_fresh hint ho' (prefix_getElem? gi.1 hfr) (by intro k' hk'; cases hk')
        · split at h
          all_goals first
            | (exfalso; exact hsub ⟨_, _, by assumption⟩)
            | (exfalso; exact hsub ⟨_, _, rfl⟩)
            | (try dsimp only at h
               obtain ⟨ci0, -, h⟩ := (bind_eq_ok _ _ _).mp h
               obtain ⟨ci, ar1, himm, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
               obtain ⟨x1, ar2, hint, h⟩ := BeamcProofs.CertCheck.Rebuild.bind2 h
               have e := Result.ok_injective h
               simp only [Prod.mk.injEq] at e
               obtain ⟨rfl, rfl, rfl⟩ := e
               have gi := BeamcProofs.CertCheck.AddSound.intern_grows himm
               have gn := BeamcProofs.CertCheck.AddSound.intern_grows hint
               refine ⟨⟨gi.1.trans gn.1, fun e => gn.2 (gi.2 e)⟩, fun ho' => ⟨?_, nst, ?_⟩⟩
               · have ho1 := BeamcProofs.CertCheck.ArenaOk.intern_overflow hint ho'
                 exact intern_noKid hint (imm_noKid himm nk) (by
                   intro ch hch
                   obtain ⟨-, ks⟩ := BeamcProofs.CertCheck.LiveRebuild.opaque_leaf certcheck_mach.OPQ_FLAGS_COND ci fl
                   rcases ks ch hch with rfl | rfl
                   · exact imm_ne_fresh himm ho1 hfr
                   · exact hfl_ne)
               · exact intern_ne_fresh hint ho' (prefix_getElem? gi.1 hfr) (by intro k' hk'; cases hk'))
      · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have ha : a.val ≠ x := kid_ne a (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
        have hb : b.val ≠ x := kid_ne b (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
        have hi_ne : i.val ≠ x := memo_m_ne hgood hi hnn hoa ha
        have hi1_ne : i1.val ≠ x := memo_m_ne hgood hi1 hnn hoa hb
        refine ⟨BeamcProofs.CertCheck.AddSound.intern_grows hint, fun ho' => ⟨?_, nst, ?_⟩⟩
        · exact intern_noKid hint nk (by intro ch hch; simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hch; rcases hch with rfl | rfl <;> assumption)
        · exact intern_ne_fresh hint ho' hfr (by intro k' hk'; cases hk')
    | Opaque o1 a b =>
      obtain ⟨o2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have hdec : decodeLeaf (.Opaque o1 a b) = none := by
        have := BeamcProofs.CertCheck.LeafDecode.leaf_decode ho
        simpa using this
      have ha : a.val ≠ x := kid_ne a hdec (by simp [ofExtracted, kidsW])
      have hb : b.val ≠ x := kid_ne b hdec (by simp [ofExtracted, kidsW])
      try dsimp only at h
      split at h
      · split at h
        · exact trivNone h
        · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · exact trivNone h
          · obtain ⟨n1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨i5, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨i6, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨i7, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨k, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Result.ok_injective h
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl⟩ := e
            have h8 := memo_m_ne hgood hi8 hnn hoa ha
            have h9 := memo_m_ne hgood hi9 hnn hoa hb
            refine ⟨BeamcProofs.CertCheck.AddSound.intern_grows hint, fun ho' => ⟨?_, nst, ?_⟩⟩
            · exact intern_noKid hint nk (by
                intro ch hch
                obtain ⟨-, ks⟩ := BeamcProofs.CertCheck.LiveRebuild.opaque_leaf k i8 i9
                rcases ks ch hch with rfl | rfl <;> assumption)
            · exact intern_ne_fresh hint ho' hfr (by intro k' hk'; cases hk')
      · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have hi_ne := memo_m_ne hgood hi hnn hoa ha
        have hi1_ne := memo_m_ne hgood hi1 hnn hoa hb
        refine ⟨BeamcProofs.CertCheck.AddSound.intern_grows hint, fun ho' => ⟨?_, nst, ?_⟩⟩
        · exact intern_noKid hint nk (by
            intro ch hch
            obtain ⟨-, ks⟩ := BeamcProofs.CertCheck.LiveRebuild.opaque_leaf o1 i i1
            rcases ks ch hch with rfl | rfl <;> assumption)
        · exact intern_ne_fresh hint ho' hfr (by intro k' hk'; cases hk')
    | Load a e =>
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨x1, ar1⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
      have e' := Result.ok_injective h
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl, rfl⟩ := e'
      have ha : a.val ≠ x := kid_ne a (by simp [decodeLeaf]) (by simp [ofExtracted, kidsW])
      have hi_ne : i.val ≠ x := memo_m_ne hgood hi hnn hoa ha
      refine ⟨BeamcProofs.CertCheck.AddSound.intern_grows hint, fun ho' => ⟨?_, nst, ?_⟩⟩
      · exact intern_noKid hint nk (by intro c hc; simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW] at hc; subst hc; exact hi_ne)
      · exact intern_ne_fresh hint ho' hfr (by intro k' hk'; cases hk')

theorem children_ne_of_noKid {x : Nat} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {top : U32} {n : BeamcCore.Opt.ssa_sym.sym.Node} {kids : Array U32 3#usize}
    (nk : NoKid x ar)
    (hn : ar.nodes.val[top.val]? = some n)
    (hk : certcheck_mach.children n = ok kids) :
    ∀ c ∈ kids.val, c = ssa_sym.sym.NONE ∨ c.val ≠ x := by
  have hw := BeamcProofs.CertCheck.PathValBridge.w_of hn
  have hmem : ∀ c ∈ kids.val, c = ssa_sym.sym.NONE ∨ c ∈ kidsW (ofExtractedLeaf n) := by
    have none3 : kids = Array.make 3#usize [ssa_sym.sym.NONE, ssa_sym.sym.NONE, ssa_sym.sym.NONE] →
        ∀ c ∈ kids.val, c = ssa_sym.sym.NONE ∨ c ∈ kidsW (ofExtractedLeaf n) := by
      intro e c hc; subst e; simp [Array.make] at hc; exact .inl hc
    cases n <;> simp only [certcheck_mach.children] at hk
    all_goals
      first
        | exact none3 (Result.ok_injective hk).symm
        | (have e := Result.ok_injective hk; subst e; intro c hc
           simp [Array.make] at hc
           rcases hc with rfl | rfl | rfl <;>
             first
               | (exact .inl rfl)
               | (by_cases hcn : c = ssa_sym.sym.NONE
                  · exact .inl hcn
                  · right; simp only [ofExtractedLeaf, decodeLeaf, Option.getD_none]
                    (try split_ifs) <;>
                      first
                        | (simp [ofExtracted, kidsW]; done)
                        | (exfalso; exact hcn (UScalar.eq_of_val_eq (by rw [BeamcProofs.CertCheck.Coh.none_val]; simp_all)))))
  intro c hc
  rcases hmem c hc with rfl | hm
  · exact .inl rfl
  · exact .inr (nk top.val _ hw c hm)

theorem kids_loop_ne {x : Nat} {memo : alloc.vec.Vec (U32 × U32)} {kids : Array U32 3#usize}
    {stack stack' : alloc.vec.Vec U32} {len len' : Usize} {pending : Bool}
    (hkne : ∀ c ∈ kids.val, c = ssa_sym.sym.NONE ∨ c.val ≠ x)
    (hstk : ∀ u ∈ stack.val, u.val ≠ x)
    (h : certcheck_mach.subst_loop0_loop0 memo stack len kids false 0#usize = ok (stack', len', pending)) :
    ∀ u ∈ stack'.val, u.val ≠ x := by
  unfold certcheck_mach.subst_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (s : alloc.vec.Vec U32 × Usize × Bool × Usize) => ∀ u ∈ s.1.val, u.val ≠ x)
    (fun (y : alloc.vec.Vec U32 × Usize × Bool) => ∀ u ∈ y.1.val, u.val ≠ x) ?_ ?_ _ _ hstk h
  · rintro ⟨s, l, p, k⟩ ⟨s', l', p', k'⟩ inv step
    unfold certcheck_mach.subst_loop0_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨c, hc, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨s2, l2, p2⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨k1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, -, -, -⟩ := e
      have hc_mem : c ∈ kids.val := by
        unfold Array.index_usize at hc
        split at hc
        · simp at hc
        · rename_i y hy
          have := Result.ok_injective hc
          subst this
          rw [Array.getElem?_Usize_eq] at hy
          exact List.mem_of_getElem? hy
      split at hbr
      · rename_i hcne
        obtain ⟨i, -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        try dsimp only at hbr
        split at hbr
        · obtain ⟨s3, hs3, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨_, -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          have e' := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e'
          obtain ⟨rfl, -, -⟩ := e'
          have hc_ne : c.val ≠ x := (hkne c hc_mem).resolve_left (by simp_all)
          intro u hu
          split at hs3
          · obtain ⟨⟨_, bk⟩, hbk, hs3⟩ := (bind_eq_ok _ _ _).mp hs3
            have e'' := Result.ok_injective hs3
            subst e''
            rw [(BeamcProofs.CertCheck.SubstMemo.vec_index_mut_ok hbk).2 c] at hu
            rcases BeamcProofs.CertCheck.SubstMemo.mem_set_or hu with hu' | rfl
            · exact inv u hu'
            · exact hc_ne
          · rw [BeamcProofs.Ssa.push_ok _ _ _ hs3] at hu
            rcases List.mem_append.mp hu with hu' | hu'
            · exact inv u hu'
            · simp at hu'; subst hu'; exact hc_ne
        · have e' := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e'
          obtain ⟨rfl, -, -⟩ := e'
          exact inv
      · have e' := Result.ok_injective hbr
        simp only [Prod.mk.injEq] at e'
        obtain ⟨rfl, -, -⟩ := e'
        exact inv
    · simp at step
  · rintro ⟨s, l, p, k⟩ y inv step
    unfold certcheck_mach.subst_loop0_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, -, -⟩ := e
      exact inv

/-- `subst` preserves `NoKid x` and `¬ StateNodeF st x`, and returns `r.val ≠ x` (when `ar'.overflow = false`). -/
theorem subst_noKid (R : Reads) {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {n r : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hn_ne : n.val ≠ x)
    (h : certcheck_mach.subst ar st n = ok (r, ar', st')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x ∧ r.val ≠ x) := by
  unfold certcheck_mach.subst at h
  split at h
  · rename_i hne
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst, fun heq => hnn heq.symm⟩⟩
  · obtain ⟨stack0, hs0, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨ar1, st1, memo, bad⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have inv_stack : ∀ u ∈ stack0.val, u.val ≠ x := by
      have hp := BeamcProofs.Ssa.push_ok _ _ _ hs0
      intro u hu
      have he : stack0.val = [n] := by
        unfold alloc.vec.Vec.new at hs0; simpa using hp
      rw [he] at hu; simp at hu; subst hu; exact hn_ne
    let Inv := fun (s : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
        alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × Usize × Bool × Usize) =>
      Grows ar s.1 ∧
        (s.1.overflow = false → NoKid x s.1 ∧ ¬ StateNodeF s.2.1 x) ∧
        (∀ p ∈ s.2.2.1.val, p.1.val ≠ x → s.1.overflow = false → p.2.val ≠ x) ∧
        (s.1.overflow = false → ∀ u ∈ s.2.2.2.1.val, u.val ≠ x)
    let Post := fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState ×
        alloc.vec.Vec (U32 × U32) × Bool) =>
      Grows ar y.1 ∧
        (y.1.overflow = false → NoKid x y.1 ∧ ¬ StateNodeF y.2.1 x) ∧
        (∀ p ∈ y.2.2.1.val, p.1.val ≠ x → y.1.overflow = false → p.2.val ≠ x)
    have hpost : Post (ar1, st1, memo, bad) := by
      unfold certcheck_mach.subst_loop0 at hloop
      refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ _ _
        ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst⟩,
          fun p hp => by simp [alloc.vec.Vec.new] at hp, fun _ => inv_stack⟩ hloop
      · rintro ⟨a0, s0, m0, st0, l0, b0, v0⟩ ⟨a1, s1, m1, st1', l1, b1, v1⟩ ⟨hg, hok, hm, hst⟩ step
        unfold certcheck_mach.subst_loop0.body at step
        try dsimp only at step
        split at step
        · split at step
          · simp at step
          · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨top, htop, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨vis1, -, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · have e := Result.ok_injective step
              simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
              exact ⟨hg, hok, hm, hst⟩
            · obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
              split at step
              · have e := Result.ok_injective step
                simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
                exact ⟨hg, hok, hm, hst⟩
              · obtain ⟨nd, hnd, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨kids, hkids, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨⟨sk1, l1', pd⟩, hinner, step⟩ := (bind_eq_ok _ _ _).mp step
                have hnd' := BeamcProofs.CertCheck.ArenaFacts.get_ok hnd
                cases pd with
                | true =>
                  have e := Result.ok_injective step
                  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
                  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
                  refine ⟨hg, hok, hm, fun ho0 => ?_⟩
                  exact kids_loop_ne (children_ne_of_noKid (hok ho0).1 hnd' hkids) (hst ho0) hinner
                | false =>
                  obtain ⟨⟨r', a', s'⟩, hreb, step⟩ := (bind_eq_ok _ _ _).mp step
                  have htop_ne : a0.overflow = false → top.val ≠ x := fun ho0 => by
                    obtain ⟨ht_lt, ht_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ htop
                    exact hst ho0 top (ht_eq ▸ List.getElem_mem ht_lt)
                  have hreb_res : Grows a0 a' ∧ (a'.overflow = false → NoKid x a' ∧ ¬ StateNodeF s' x ∧ r'.val ≠ x) := by
                    by_cases ho0 : a0.overflow = false
                    · exact rebuild_mach_noKid (prefix_getElem? hg.1 hfr) hnn ho0 (htop_ne ho0)
                        (hok ho0).1 (hok ho0).2
                        (fun p hp hp1 _ => hm p (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hp) hp1 ho0)
                        hreb
                    · have ho0t : a0.overflow = true := by cases h1 : a0.overflow <;> simp_all
                      have gr := (BeamcProofs.CertCheck.Rebuild.rebuild_sound R
                        (BeamcProofs.CertCheck.MemLeaf.memLeafOK R) a0 s0 _ top r' a' s' hreb).1.1
                      have ho't : a'.overflow = true := gr.2 ho0t
                      exact ⟨gr, fun hf => by rw [ho't] at hf; cases hf⟩
                  obtain ⟨gr, hrok⟩ := hreb_res
                  have hg' : Grows ar a' := ⟨hg.1.trans gr.1, fun e => gr.2 (hg.2 e)⟩
                  replace step : (if r' = ssa_sym.sym.NONE then
                      ok (ControlFlow.cont (a', s', m0, sk1, l1', true, vis1))
                    else do
                      let memo1 ← certcheck_mach.memo_put m0 top r'
                      let len2 ← l1' - 1#usize
                      ok (ControlFlow.cont (a', s', memo1, sk1, len2, b0, vis1))) = _ := step
                  split at step
                  · have e := Result.ok_injective step
                    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
                    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
                    refine ⟨hg', fun ho' => ⟨(hrok ho').1, (hrok ho').2.1⟩,
                      fun p hp hp1 ho' => hm p hp hp1 (by cases h1 : a0.overflow; rfl; rw [gr.2 h1] at ho'; cases ho'),
                      fun ho' => ?_⟩
                    have ho0 : a0.overflow = false := by cases h1 : a0.overflow; rfl; rw [gr.2 h1] at ho'; cases ho'
                    exact kids_loop_ne (children_ne_of_noKid (hok ho0).1 hnd' hkids) (hst ho0) hinner
                  · obtain ⟨m', hm', step⟩ := (bind_eq_ok _ _ _).mp step
                    obtain ⟨l2, -, step⟩ := (bind_eq_ok _ _ _).mp step
                    have e := Result.ok_injective step
                    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
                    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
                    refine ⟨hg', fun ho' => ⟨(hrok ho').1, (hrok ho').2.1⟩, ?_, fun ho' => ?_⟩
                    · intro p hp hp1 ho'
                      rcases BeamcProofs.CertCheck.SubstMemo.memo_put_adds hm' p hp with hm0 | rfl
                      · exact hm p hm0 hp1 (by cases h1 : a0.overflow; rfl; rw [gr.2 h1] at ho'; cases ho')
                      · exact (hrok ho').2.2
                    · have ho0 : a0.overflow = false := by cases h1 : a0.overflow; rfl; rw [gr.2 h1] at ho'; cases ho'
                      exact kids_loop_ne (children_ne_of_noKid (hok ho0).1 hnd' hkids) (hst ho0) hinner
        · simp at step
      · rintro ⟨a0, s0, m0, st0, l0, b0, v0⟩ y ⟨hg, hok, hm, -⟩ step
        unfold certcheck_mach.subst_loop0.body at step
        try dsimp only at step
        split at step
        · split at step
          · have e := Result.ok_injective step
            simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl, rfl, rfl⟩ := e
            exact ⟨hg, hok, hm⟩
          · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            split at step
            · simp at step
            · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
              split at step
              · simp at step
              · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨⟨_, _, pd⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
                cases pd
                · obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
                  replace step : (if _ then _ else _) = _ := step
                  split at step
                  · simp at step
                  · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                    obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
                    simp at step
                · simp at step
        · have e := Result.ok_injective step
          simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e
          exact ⟨hg, hok, hm⟩
    obtain ⟨hg, hok, hm⟩ := hpost
    cases bad with
    | true =>
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨hg, fun ho => ⟨(hok ho).1, (hok ho).2, fun heq => hnn heq.symm⟩⟩
    | false =>
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨hg, fun ho => ⟨(hok ho).1, (hok ho).2, ?_⟩⟩
      by_cases hne : i = ssa_sym.sym.NONE
      · exact fun heq => hnn (by rw [← heq, hne])
      · exact hm (n, i) (by simpa [alloc.vec.Vec.deref, Slice.from_val] using
          BeamcProofs.CertCheck.SubstMemo.memo_get_mem hi hne) hn_ne ho

/-- `subst_flags` preserves `NoKid x` and `¬ StateNodeF st x`, and returns `v.val ≠ x` (when `ar'.overflow = false`). -/
theorem subst_flags_noKid (R : Reads) {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {n v : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hn_ne : n.val ≠ x)
    (h : certcheck_mach.subst_flags ar st n = ok (v, ar', st')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x ∧ v.val ≠ x) := by
  have two : ∀ (a b : U32) (mk : U32 → U32 → BeamcCore.Opt.ssa_sym.sym.Node),
      (∀ u w, decodeLeaf (mk u w) = none ∧ kidsW (ofExtracted (mk u w)) = [u, w] ∧ ∀ k, mk u w ≠ .Fresh k) →
      ar.nodes.val[n.val]? = some (mk a b) →
      (do
        let (u, ar1, st1) ← certcheck_mach.subst ar st a
        let (w, ar2, st2) ← certcheck_mach.subst ar1 st1 b
        if u = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, ar2, st2)
        else if w = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, ar2, st2)
        else
          let (i, ar3) ← ssa_sym.sym.Arena.intern ar2 (mk u w)
          ok (i, ar3, st2)) = ok (v, ar', st') →
      Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x ∧ v.val ≠ x) := by
    intro a b mk hmk hn hb
    obtain ⟨⟨u, ar1, st1⟩, h1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨⟨w, ar2, st2⟩, h2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    have ha : a.val ≠ x := nk n.val _ (BeamcProofs.CertCheck.Rebuild.w_plain hn (hmk a b).1) a (by rw [(hmk a b).2.1]; simp)
    have hb_ne : b.val ≠ x := nk n.val _ (BeamcProofs.CertCheck.Rebuild.w_plain hn (hmk a b).1) b (by rw [(hmk a b).2.1]; simp)
    obtain ⟨g1, r1⟩ := subst_noKid R hfr hnn nk nst ha h1
    by_cases ho1 : ar1.overflow = false
    · obtain ⟨nk1, nst1, hu⟩ := r1 ho1
      obtain ⟨g2, r2⟩ := subst_noKid R (prefix_getElem? g1.1 hfr) hnn nk1 nst1 hb_ne h2
      have g12 : Grows ar ar2 := ⟨g1.1.trans g2.1, fun e => g2.2 (g1.2 e)⟩
      change (if u = ssa_sym.sym.NONE then _ else if w = ssa_sym.sym.NONE then _ else _) = _ at hb
      split at hb
      · have e := Result.ok_injective hb; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨g12, fun ho2 => ⟨(r2 ho2).1, (r2 ho2).2.1, fun heq => hnn heq.symm⟩⟩
      · replace hb : (if w = ssa_sym.sym.NONE then _ else _) = _ := hb
        split at hb
        · have e := Result.ok_injective hb; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
          exact ⟨g12, fun ho2 => ⟨(r2 ho2).1, (r2 ho2).2.1, fun heq => hnn heq.symm⟩⟩
        · obtain ⟨⟨i, ar3⟩, hint, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have e := Result.ok_injective hb; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
          have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
          refine ⟨⟨g12.1.trans g3.1, fun e => g3.2 (g12.2 e)⟩, fun ho3 => ?_⟩
          have ho2 := BeamcProofs.CertCheck.ArenaOk.intern_overflow hint ho3
          obtain ⟨nk2, nst2, hw⟩ := r2 ho2
          refine ⟨intern_noKid hint nk2 ?_, nst2, intern_ne_fresh hint ho3 (prefix_getElem? g12.1 hfr) (hmk u w).2.2⟩
          intro ch hch
          simp only [ofExtractedLeaf, (hmk u w).1, Option.getD_none, (hmk u w).2.1, List.mem_cons,
            List.mem_singleton, List.not_mem_nil, or_false] at hch
          rcases hch with rfl | rfl <;> assumption
    · have ho1t : ar1.overflow = true := by cases h' : ar1.overflow <;> simp_all
      have g2 : Grows ar1 ar2 := (BeamcProofs.CertCheck.SubstState.substS R h2).1.1.1
      have ho2t : ar2.overflow = true := g2.2 ho1t
      have g12 : Grows ar ar2 := ⟨g1.1.trans g2.1, fun e => g2.2 (g1.2 e)⟩
      replace hb : (if u = ssa_sym.sym.NONE then _ else if w = ssa_sym.sym.NONE then _ else _) = _ := hb
      split at hb
      · have e := Result.ok_injective hb; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨g12, fun hf => by rw [ho2t] at hf; cases hf⟩
      · replace hb : (if w = ssa_sym.sym.NONE then _ else _) = _ := hb
        split at hb
        · have e := Result.ok_injective hb; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
          exact ⟨g12, fun hf => by rw [ho2t] at hf; cases hf⟩
        · obtain ⟨⟨i, ar3⟩, hint, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have e := Result.ok_injective hb; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
          have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
          have ho3t : ar3.overflow = true := g3.2 ho2t
          exact ⟨⟨g12.1.trans g3.1, fun e => g3.2 (g12.2 e)⟩, fun hf => by rw [ho3t] at hf; cases hf⟩
  unfold certcheck_mach.subst_flags at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn1' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn1
  cases n1 with
  | Add a b => exact two a b .Add (fun _ _ => ⟨by simp [decodeLeaf], by simp [ofExtracted, kidsW], by intro k hk; cases hk⟩) hn1' h
  | Sub a b => exact two a b .Sub (fun _ _ => ⟨by simp [decodeLeaf], by simp [ofExtracted, kidsW], by intro k hk; cases hk⟩) hn1' h
  | Mul a b => exact two a b .Mul (fun _ _ => ⟨by simp [decodeLeaf], by simp [ofExtracted, kidsW], by intro k hk; cases hk⟩) hn1' h
  | _ => exact subst_noKid R hfr hnn nk nst hn_ne h

/-! ## `NoKid` across `write_val`, `write_addr`, `apply_writes`, and `branch_facts` -/

theorem write_val_noKid (R : Reads) {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {w : opt_verify.seg.Write} {v : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hw : w.val.val ≠ x)
    (h : certcheck_mach.write_val ar st w = ok (v, ar', st')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x ∧ v.val ≠ x) := by
  unfold certcheck_mach.write_val at h
  by_cases hn : w.val = ssa_sym.sym.NONE
  · rw [if_pos hn] at h
    obtain ⟨⟨i, ar1⟩, hfr1, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨fresh_grows hfr1, fun ho => ⟨fresh_noKid hfr1 nk, nst, fresh_ne_of_lt hfr hfr1 ho⟩⟩
  · rw [if_neg hn] at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · exact subst_flags_noKid R hfr hnn nk nst hw h
    · exact subst_noKid R hfr hnn nk nst hw h

theorem write_addr_noKid (R : Reads) {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {w : opt_verify.seg.Write} {a : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (ha : ∀ an wd, w.loc = .Mem an wd → an.val ≠ x)
    (h : certcheck_mach.write_addr ar st w = ok (a, ar', st')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x ∧ (∀ an wd, w.loc = .Mem an wd → a.val ≠ x)) := by
  unfold certcheck_mach.write_addr at h
  cases hl : w.loc with
  | Reg _ =>
    rw [hl] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst, fun _ _ he => by cases he⟩⟩
  | Flags =>
    rw [hl] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst, fun _ _ he => by cases he⟩⟩
  | Mem addr wd =>
    rw [hl] at h
    obtain ⟨g, hp⟩ := subst_noKid R hfr hnn nk nst (ha addr wd hl) h
    exact ⟨g, fun ho => ⟨(hp ho).1, (hp ho).2.1, fun _ _ _ => (hp ho).2.2⟩⟩

set_option maxHeartbeats 3000000 in
theorem applyWrites_loop0_noKid (R : Reads) {x : Nat} {kf : U32} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {ws : Slice opt_verify.seg.Write}
    {y : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hws : ∀ k (hk : k < ws.val.length), ws.val[k].val.val ≠ x ∧ ∀ an wd, ws.val[k].loc = .Mem an wd → an.val ≠ x)
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) true 0#usize = ok y) :
    Grows ar y.1 ∧ (y.1.overflow = false →
      NoKid x y.1 ∧ ¬ StateNodeF y.2.1 x ∧
        (∀ v ∈ y.2.2.1.val, v.val ≠ x) ∧
        (∀ (k : Nat) a w an wd, y.2.2.2.1.val[k]? = some a → ws.val[k]? = some w → w.loc = .Mem an wd → a.val ≠ x)) := by
  let Inv := fun (s : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize) =>
    Grows ar s.1 ∧ s.2.2.1.val.length = s.2.2.2.2.2.val ∧ s.2.2.2.1.val.length = s.2.2.2.2.2.val ∧
      (s.1.overflow = false →
        NoKid x s.1 ∧ ¬ StateNodeF s.2.1 x ∧
        (∀ v ∈ s.2.2.1.val, v.val ≠ x) ∧
        (∀ (k : Nat) a w an wd, s.2.2.2.1.val[k]? = some a → ws.val[k]? = some w → w.loc = .Mem an wd → a.val ≠ x))
  let Post := fun (z : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) =>
    Grows ar z.1 ∧ (z.1.overflow = false →
      NoKid x z.1 ∧ ¬ StateNodeF z.2.1 x ∧
        (∀ v ∈ z.2.2.1.val, v.val ≠ x) ∧
        (∀ (k : Nat) a w an wd, z.2.2.2.1.val[k]? = some a → ws.val[k]? = some w → w.loc = .Mem an wd → a.val ≠ x))
  unfold certcheck_mach.apply_writes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ _ _
    ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
      fun _ => ⟨nk, nst, fun v hv => by simp [alloc.vec.Vec.new] at hv, fun _ _ _ _ _ ha => by simp [alloc.vec.Vec.new] at ha⟩⟩ h
  · rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' ⟨hg, hlv, hla, hok⟩ hb
    dsimp only at hg hlv hla hok
    unfold certcheck_mach.apply_writes_loop0.body at hb
    dsimp only at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok1 : ok1 = true
      · rw [if_pos hok1] at hb
        obtain ⟨w, hw, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨hiw, hwe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw
        rw [hwe] at hb
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨vals1, hv1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨addrs1, ha1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb; subst hb
        have hst : ar3 = ar2 ∧ st3 = st2 := by
          split at hok2
          · have e := Result.ok_injective hok2; cases e; exact ⟨rfl, rfl⟩
          · split at hok2
            · have e := Result.ok_injective hok2; cases e; exact ⟨rfl, rfl⟩
            · obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              have e := Result.ok_injective hok2; cases e
              split at hb1
              · have e1 := Result.ok_injective hb1; cases e1; exact ⟨rfl, rfl⟩
              · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                split at hb1
                · have e1 := Result.ok_injective hb1; cases e1; exact ⟨rfl, rfl⟩
                · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  have e1 := Result.ok_injective hb1; cases e1; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := hst
        have hv1' := BeamcProofs.Ssa.push_ok _ _ _ hv1
        have ha1' := BeamcProofs.Ssa.push_ok _ _ _ ha1
        have hi2v := BeamcProofs.Ssa.add1_ok _ _ hi2
        have hg_of_wv : Grows arC ar1 := by
          unfold certcheck_mach.write_val at hv
          by_cases hn : ws.val[i.val].val = ssa_sym.sym.NONE
          · rw [if_pos hn] at hv
            obtain ⟨⟨_, _⟩, hf, hv⟩ := (bind_eq_ok _ _ _).mp hv
            have e := Result.ok_injective hv; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e
            exact fresh_grows hf
          · rw [if_neg hn] at hv
            obtain ⟨b, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
            split at hv
            · obtain ⟨n1, -, hv⟩ := (bind_eq_ok _ _ _).mp hv
              cases n1 with
              | Add x1 x2 =>
                obtain ⟨⟨u, a1, s1⟩, hu, hv⟩ := (bind_eq_ok _ _ _).mp hv
                try dsimp only at hv
                obtain ⟨⟨w1, a2, s2⟩, hw1, hv⟩ := (bind_eq_ok _ _ _).mp hv
                try dsimp only at hv
                have g1 := (BeamcProofs.CertCheck.SubstState.substS R hu).1.1.1
                have g2 := (BeamcProofs.CertCheck.SubstState.substS R hw1).1.1.1
                have g12 : Grows arC a2 := ⟨g1.1.trans g2.1, fun e => g2.2 (g1.2 e)⟩
                replace hv : (if u = ssa_sym.sym.NONE then _ else if w1 = ssa_sym.sym.NONE then _ else _) = _ := hv
                split at hv
                · have e := Result.ok_injective hv; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e; exact g12
                · replace hv : (if w1 = ssa_sym.sym.NONE then _ else _) = _ := hv
                  split at hv
                  · have e := Result.ok_injective hv; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e; exact g12
                  · obtain ⟨⟨_, _⟩, hi, hv⟩ := (bind_eq_ok _ _ _).mp hv
                    have e := Result.ok_injective hv; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e
                    have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hi
                    exact ⟨g12.1.trans g3.1, fun e => g3.2 (g12.2 e)⟩
              | Sub x1 x2 =>
                obtain ⟨⟨u, a1, s1⟩, hu, hv⟩ := (bind_eq_ok _ _ _).mp hv
                try dsimp only at hv
                obtain ⟨⟨w1, a2, s2⟩, hw1, hv⟩ := (bind_eq_ok _ _ _).mp hv
                try dsimp only at hv
                have g1 := (BeamcProofs.CertCheck.SubstState.substS R hu).1.1.1
                have g2 := (BeamcProofs.CertCheck.SubstState.substS R hw1).1.1.1
                have g12 : Grows arC a2 := ⟨g1.1.trans g2.1, fun e => g2.2 (g1.2 e)⟩
                replace hv : (if u = ssa_sym.sym.NONE then _ else if w1 = ssa_sym.sym.NONE then _ else _) = _ := hv
                split at hv
                · have e := Result.ok_injective hv; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e; exact g12
                · replace hv : (if w1 = ssa_sym.sym.NONE then _ else _) = _ := hv
                  split at hv
                  · have e := Result.ok_injective hv; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e; exact g12
                  · obtain ⟨⟨_, _⟩, hi, hv⟩ := (bind_eq_ok _ _ _).mp hv
                    have e := Result.ok_injective hv; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e
                    have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hi
                    exact ⟨g12.1.trans g3.1, fun e => g3.2 (g12.2 e)⟩
              | Mul x1 x2 =>
                obtain ⟨⟨u, a1, s1⟩, hu, hv⟩ := (bind_eq_ok _ _ _).mp hv
                try dsimp only at hv
                obtain ⟨⟨w1, a2, s2⟩, hw1, hv⟩ := (bind_eq_ok _ _ _).mp hv
                try dsimp only at hv
                have g1 := (BeamcProofs.CertCheck.SubstState.substS R hu).1.1.1
                have g2 := (BeamcProofs.CertCheck.SubstState.substS R hw1).1.1.1
                have g12 : Grows arC a2 := ⟨g1.1.trans g2.1, fun e => g2.2 (g1.2 e)⟩
                replace hv : (if u = ssa_sym.sym.NONE then _ else if w1 = ssa_sym.sym.NONE then _ else _) = _ := hv
                split at hv
                · have e := Result.ok_injective hv; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e; exact g12
                · replace hv : (if w1 = ssa_sym.sym.NONE then _ else _) = _ := hv
                  split at hv
                  · have e := Result.ok_injective hv; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e; exact g12
                  · obtain ⟨⟨_, _⟩, hi, hv⟩ := (bind_eq_ok _ _ _).mp hv
                    have e := Result.ok_injective hv; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e
                    have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hi
                    exact ⟨g12.1.trans g3.1, fun e => g3.2 (g12.2 e)⟩
              | _ => exact (BeamcProofs.CertCheck.SubstState.substS R hv).1.1.1
            · exact (BeamcProofs.CertCheck.SubstState.substS R hv).1.1.1
        have hg_of_wa : Grows ar1 ar3 := by
          unfold certcheck_mach.write_addr at ha
          cases hl : ws.val[i.val].loc <;> rw [hl] at ha
          · have e := Result.ok_injective ha; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e; exact BeamcProofs.CertCheck.AddSound.grows_refl _
          · exact (BeamcProofs.CertCheck.SubstState.substS R ha).1.1.1
          · have e := Result.ok_injective ha; simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl, -⟩ := e; exact BeamcProofs.CertCheck.AddSound.grows_refl _
        have g12 : Grows arC ar3 := ⟨hg_of_wv.1.trans hg_of_wa.1, fun e => hg_of_wa.2 (hg_of_wv.2 e)⟩
        refine ⟨⟨hg.1.trans g12.1, fun e => g12.2 (hg.2 e)⟩,
          by show vals1.val.length = i2.val; rw [hv1', hi2v]; simp [hlv],
          by show addrs1.val.length = i2.val; rw [ha1', hi2v]; simp [hla],
          fun ho2 => ?_⟩
        have ho1 : ar1.overflow = false := by cases h1 : ar1.overflow; rfl; rw [hg_of_wa.2 h1] at ho2; cases ho2
        have hoC : arC.overflow = false := by cases h1 : arC.overflow; rfl; rw [hg_of_wv.2 h1] at ho1; cases ho1
        obtain ⟨nkC, nstC, hvsC, hasC⟩ := hok hoC
        obtain ⟨_, r1⟩ := write_val_noKid R (prefix_getElem? hg.1 hfr) hnn nkC nstC (hws i.val hiw).1 hv
        obtain ⟨nk1, nst1, hv_ne⟩ := r1 ho1
        obtain ⟨_, r2⟩ := write_addr_noKid R (prefix_getElem? (hg.1.trans hg_of_wv.1) hfr) hnn nk1 nst1 (hws i.val hiw).2 ha
        obtain ⟨nk2, nst2, ha_ne⟩ := r2 ho2
        refine ⟨nk2, nst2, ?_, ?_⟩
        · intro v' hv'
          rw [hv1'] at hv'
          rcases List.mem_append.mp hv' with hv' | hv'
          · exact hvsC v' hv'
          · simp at hv'; subst hv'; exact hv_ne
        · intro k a' w' an wd hk hwk hl
          rw [ha1'] at hk
          rcases BeamcProofs.CertCheck.LiveWalk.getElem?_snoc hk with hk' | ⟨hki, rfl⟩
          · exact hasC k a' w' an wd hk' hwk hl
          · rw [hki, hla, List.getElem?_eq_getElem hiw] at hwk
            have e := Option.some.inj hwk; subst e
            exact ha_ne an wd hl
      · rw [if_neg hok1] at hb; ok_inj hb
    · rw [if_neg hlt] at hb; ok_inj hb
  · rintro ⟨arC, stC, vals, addrs, ok1, i⟩ z ⟨hg, -, -, hok⟩ hb
    unfold certcheck_mach.apply_writes_loop0.body at hb
    dsimp only at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok1 : ok1 = true
      · rw [if_pos hok1] at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · rw [if_neg hok1] at hb; ok_inj hb; subst hb; exact ⟨hg, hok⟩
    · rw [if_neg hlt] at hb; ok_inj hb; subst hb; exact ⟨hg, hok⟩

theorem applyWrites_noKid (R : Reads) {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {ws : Slice opt_verify.seg.Write}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (ba : BeamcProofs.CertCheck.SubstState.Below (ar, st))
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hws : ∀ k (hk : k < ws.val.length), ws.val[k].val.val ≠ x ∧ ∀ an wd, ws.val[k].loc = .Mem an wd → an.val ≠ x)
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x) := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  obtain ⟨hg, hok⟩ := applyWrites_loop0_noKid R hfr hnn nk nst hws h0
  refine ⟨hg, fun ho => ?_⟩
  obtain ⟨nk1, nst1, hvs, has⟩ := hok ho
  obtain ⟨s01, hpost⟩ := BeamcProofs.CertCheck.ApplyWrites.loop0_spec R ba h0
  have hs1 : BeamcProofs.CertCheck.RegFile.Sorted st1.regs.val := (s01.2 ba ho).1.1
  have hlen := hpost rfl
  obtain ⟨-, ⟨-, rs⟩, -, hmem, hreg, hfl⟩ :=
    BeamcProofs.CertCheck.ApplyWrites.loop1_spec hs1 hlen.1 hlen.2.1 h1
  obtain ⟨-, -, e3, e4, -, -, -, e8, -⟩ := rs
  refine ⟨nk1, fun hs => ?_⟩
  rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
  · rcases hreg e.1.val e.2.val ⟨e, he, rfl, rfl⟩ with ⟨k, hk, -, hx⟩ | ⟨-, ⟨e', he', -, hx'⟩⟩
    · exact hvs _ (List.getElem_mem hk) hx.symm
    · exact nst1 (.inl (.inl ⟨e', he', hx'⟩))
  · rw [hmem, List.take_length, List.take_of_length_le (le_of_eq hlen.1),
      List.take_of_length_le (le_of_eq hlen.2.1)] at he
    rcases List.mem_append.mp he with he | he
    · exact nst1 (.inl (.inr (.inl ⟨e, he, hx⟩)))
    · obtain ⟨k, hw, hv, ha, an, wd, hl, rfl⟩ := BeamcProofs.CertCheck.LiveWalk.mem_memList he
      rcases hx with rfl | rfl
      · exact has k _ _ an wd (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hw) hl rfl
      · exact hvs _ (List.getElem_mem hv) rfl
  · rw [e4] at he; exact nst1 (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
  · rw [e8] at he; exact nst1 (.inl (.inr (.inr (.inr (.inl ⟨e, he, rfl⟩)))))
  · rw [e3] at ht; exact nst1 (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
  · rcases hfl with ⟨k, hk, -, hf⟩ | ⟨-, hf⟩
    · exact hvs _ (List.getElem_mem hk) (congrArg UScalar.val hf.symm)
    · rw [hf] at hne; exact nst1 (.inr ⟨hne, congrArg UScalar.val hf⟩)

theorem branchFacts_noKid {x : Nat} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {c : U32} {taken : Bool}
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hc : c.val ≠ x)
    (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st')) :
    ar' = ar ∧ NoKid x ar' ∧ ¬ StateNodeF st' x := by
  obtain ⟨rfl, er, ef, em, ee, et, htag⟩ := BeamcProofs.CertCheck.LiveWalk.branchFacts_tags h
  refine ⟨rfl, nk, fun hs => ?_⟩
  rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
  · rw [er] at he; exact nst (.inl (.inl ⟨e, he, rfl⟩))
  · rw [em] at he; exact nst (.inl (.inr (.inl ⟨e, he, hx⟩)))
  · rcases htag e he with he' | hr
    · exact nst (.inl (.inr (.inr (.inl ⟨e, he', rfl⟩))))
    · exact reaches_ne_of_noKid nk hc hr rfl
  · rw [ee] at he; exact nst (.inl (.inr (.inr (.inr (.inl ⟨e, he, rfl⟩)))))
  · rcases et t ht with ht' | hr
    · exact nst (.inl (.inr (.inr (.inr (.inr ⟨t, ht', rfl⟩)))))
    · exact reaches_ne_of_noKid nk hc hr rfl
  · rw [ef] at hne; exact nst (.inr ⟨hne, congrArg UScalar.val ef⟩)

theorem resolveAll_noKid (R : Reads) {x : Nat} {kf : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {xs : Slice U32} {out : alloc.vec.Vec U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hxs : ∀ u ∈ xs.val, u.val ≠ x)
    (h : certcheck_mach.resolve_all ar st xs = ok (out, ar', st')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x ∧ ∀ u ∈ out.val, u.val ≠ x) := by
  unfold certcheck_mach.resolve_all certcheck_mach.resolve_all_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (z : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × alloc.vec.Vec U32 × Usize) =>
      certcheck_mach.resolve_all_loop.body xs z.1 z.2.1 z.2.2.1 z.2.2.2)
    (fun z => Grows ar z.1 ∧ (z.1.overflow = false → NoKid x z.1 ∧ ¬ StateNodeF z.2.1 x ∧ ∀ u ∈ z.2.2.1.val, u.val ≠ x))
    (fun y => Grows ar y.2.1 ∧ (y.2.1.overflow = false → NoKid x y.2.1 ∧ ¬ StateNodeF y.2.2 x ∧ ∀ u ∈ y.1.val, u.val ≠ x))
    ?_ ?_ _ _ ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst, by simp [alloc.vec.Vec.new]⟩⟩ h
  · rintro ⟨ar1, st1, out1, i⟩ ⟨ar2, st2, out2, i2⟩ ⟨hg, hok⟩ step
    dsimp only at hg hok ⊢
    unfold certcheck_mach.resolve_all_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨y, hy, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hyl, hye⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
      obtain ⟨⟨r, ar3, st3⟩, hs, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hy_ne : y.val ≠ x := hxs y (hye ▸ List.getElem_mem hyl)
      have gs : Grows ar1 ar3 := (BeamcProofs.CertCheck.SubstState.substS R hs).1.1.1
      have g13 : Grows ar ar3 := ⟨hg.1.trans gs.1, fun e => gs.2 (hg.2 e)⟩
      refine ⟨g13, fun ho3 => ?_⟩
      have ho1 : ar1.overflow = false := by cases h1 : ar1.overflow; rfl; rw [gs.2 h1] at ho3; cases ho3
      obtain ⟨nk1, nst1, ho1v⟩ := hok ho1
      obtain ⟨_, hsok'⟩ := subst_noKid R (prefix_getElem? hg.1 hfr) hnn nk1 nst1 hy_ne hs
      obtain ⟨nk3, nst3, hr_ne⟩ := hsok' ho3
      refine ⟨nk3, nst3, fun u hu => ?_⟩
      rw [BeamcProofs.Ssa.push_ok _ _ _ ho] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact ho1v u hu
      · simp at hu; subst hu; exact hr_ne
    · have e := Result.ok_injective step; simp at e
  · rintro ⟨ar1, st1, out1, i⟩ ⟨o, ar2, st2⟩ ⟨hg, hok⟩ step
    dsimp only at hg hok ⊢
    unfold certcheck_mach.resolve_all_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; simp at e
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨hg, hok⟩

set_option maxHeartbeats 3000000 in
theorem gcBoundary_loop0_noKid (R : Reads) {x : Nat} {kf : U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {ep : U32} {rs : alloc.vec.Vec (U32 × U8)}
    {ok0 ok' : Bool} {carry carry' unc unc' : alloc.vec.Vec (U32 × U8 × U32)} {i0 : Usize}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hcarry : ∀ e ∈ carry.val, e.1.val ≠ x ∧ e.2.2.val ≠ x)
    (hunc : ∀ e ∈ unc.val, e.1.val ≠ x ∧ e.2.2.val ≠ x)
    (hrs : ∀ p ∈ rs.val, p.1.val ≠ x)
    (h : certcheck_mach.gc_boundary_loop0 ar st ep ok0 carry unc rs i0 = ok (ar', st', ok', carry', unc')) :
    Grows ar ar' ∧ (ar'.overflow = false →
      NoKid x ar' ∧ ¬ StateNodeF st' x ∧
      (∀ e ∈ carry'.val, e.1.val ≠ x ∧ e.2.2.val ≠ x) ∧
      (∀ e ∈ unc'.val, e.1.val ≠ x ∧ e.2.2.val ≠ x)) := by
  unfold certcheck_mach.gc_boundary_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (z : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × alloc.vec.Vec (U32 × U8 × U32) × Usize) =>
      certcheck_mach.gc_boundary_loop0.body ep rs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (fun z => Grows ar z.1 ∧ (z.1.overflow = false →
      NoKid x z.1 ∧ ¬ StateNodeF z.2.1 x ∧
      (∀ e ∈ z.2.2.2.1.val, e.1.val ≠ x ∧ e.2.2.val ≠ x) ∧
      (∀ e ∈ z.2.2.2.2.1.val, e.1.val ≠ x ∧ e.2.2.val ≠ x)))
    (fun y => Grows ar y.1 ∧ (y.1.overflow = false →
      NoKid x y.1 ∧ ¬ StateNodeF y.2.1 x ∧
      (∀ e ∈ y.2.2.2.1.val, e.1.val ≠ x ∧ e.2.2.val ≠ x) ∧
      (∀ e ∈ y.2.2.2.2.val, e.1.val ≠ x ∧ e.2.2.val ≠ x)))
    ?_ ?_ _ _ ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst, hcarry, hunc⟩⟩ h
  · rintro ⟨arC, stC, o, car, u, i⟩ z' ⟨hg, hok⟩ step
    dsimp only at hg hok ⊢
    unfold certcheck_mach.gc_boundary_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨⟨addr, w⟩, hix, step⟩ := (bind_eq_ok (α := U32 × U8) _ _ _).mp step
        try simp only [bind_ok] at step
        obtain ⟨hix', hixe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hix
        have had_ne : addr.val ≠ x := hrs (addr, w) (hixe ▸ List.getElem_mem hix')
        obtain ⟨⟨a, ar1, st1⟩, hs, step⟩ := (bind_eq_ok (α := U32 × BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState) _ _ _).mp step
        try simp only [bind_ok] at step
        obtain ⟨⟨ar2, st2, ok2, c1, u1⟩, hm, step⟩ :=
          (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp step
        try simp only [bind_ok] at step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
        have e0 := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e0
        obtain rfl : z' = (ar2, st2, ok2, c1, u1, i2) := by
          rcases z' with ⟨a', b', c', d', u', e'⟩
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e0; rfl
        have gs : Grows arC ar1 := (BeamcProofs.CertCheck.SubstState.substS R hs).1.1.1
        split at hm
        · have e := Result.ok_injective hm
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
          refine ⟨⟨hg.1.trans gs.1, fun e => gs.2 (hg.2 e)⟩, fun ho1 => ?_⟩
          have hoC : arC.overflow = false := by cases h1 : arC.overflow; rfl; rw [gs.2 h1] at ho1; cases ho1
          obtain ⟨nkC, nstC, hcarC⟩ := hok hoC
          obtain ⟨_, hsok⟩ := subst_noKid R (prefix_getElem? hg.1 hfr) hnn nkC nstC had_ne hs
          obtain ⟨nk1, nst1, -⟩ := hsok ho1
          exact ⟨nk1, nst1, hcarC⟩
        · obtain ⟨b, hb, hm⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hm
          obtain ⟨⟨a1, b1, v, vu⟩, hab, hm⟩ :=
            (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × Bool × alloc.vec.Vec (U32 × U8 × U32) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hm
          try simp only [bind_ok] at hm
          have e := Result.ok_injective hm
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hab
            have e1 := Result.ok_injective hab
            simp only [Prod.mk.injEq] at e1
            obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
            refine ⟨⟨hg.1.trans gs.1, fun e => gs.2 (hg.2 e)⟩, fun ho1 => ?_⟩
            have hoC : arC.overflow = false := by cases h1 : arC.overflow; rfl; rw [gs.2 h1] at ho1; cases ho1
            obtain ⟨nkC, nstC, hcarC⟩ := hok hoC
            obtain ⟨_, hsok⟩ := subst_noKid R (prefix_getElem? hg.1 hfr) hnn nkC nstC had_ne hs
            obtain ⟨nk1, nst1, -⟩ := hsok ho1
            exact ⟨nk1, nst1, hcarC⟩
          · simp only [↓reduceIte] at hab
            obtain ⟨b2, -, hab⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hab
            cases b2
            · simp only [Bool.false_eq_true, ↓reduceIte] at hab
              have e1 := Result.ok_injective hab
              simp only [Prod.mk.injEq] at e1
              obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
              refine ⟨⟨hg.1.trans gs.1, fun e => gs.2 (hg.2 e)⟩, fun ho1 => ?_⟩
              have hoC : arC.overflow = false := by cases h1 : arC.overflow; rfl; rw [gs.2 h1] at ho1; cases ho1
              obtain ⟨nkC, nstC, hcarC⟩ := hok hoC
              obtain ⟨_, hsok⟩ := subst_noKid R (prefix_getElem? hg.1 hfr) hnn nkC nstC had_ne hs
              obtain ⟨nk1, nst1, -⟩ := hsok ho1
              exact ⟨nk1, nst1, hcarC⟩
            · simp only [↓reduceIte] at hab
              obtain ⟨⟨v1, ar3⟩, hr, hab⟩ := (bind_eq_ok (α := U32 × BeamcCore.Opt.ssa_sym.sym.Arena) _ _ _).mp hab
              try simp only [bind_ok] at hab
              obtain ⟨⟨b3, v2, vu2⟩, hbv, hab⟩ :=
                (bind_eq_ok (α := Bool × alloc.vec.Vec (U32 × U8 × U32) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hab
              try simp only [bind_ok] at hab
              have e1 := Result.ok_injective hab
              simp only [Prod.mk.injEq] at e1
              obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
              have gr : Grows ar1 ar3 := BeamcProofs.CertCheck.ApplyGcMem.mem_read_grows hr
              have g13 : Grows arC ar3 := ⟨gs.1.trans gr.1, fun e => gr.2 (gs.2 e)⟩
              refine ⟨⟨hg.1.trans g13.1, fun e => g13.2 (hg.2 e)⟩, fun ho3 => ?_⟩
              have ho1 : ar1.overflow = false := by cases h1 : ar1.overflow; rfl; rw [gr.2 h1] at ho3; cases ho3
              have hoC : arC.overflow = false := by cases h1 : arC.overflow; rfl; rw [gs.2 h1] at ho1; cases ho1
              obtain ⟨nkC, nstC, hcarC⟩ := hok hoC
              obtain ⟨_, hsok⟩ := subst_noKid R (prefix_getElem? hg.1 hfr) hnn nkC nstC had_ne hs
              obtain ⟨nk1, nst1, ha_ne⟩ := hsok ho1
              obtain ⟨_, hnr, hv1_ne⟩ := mem_read_noKid (prefix_getElem? (hg.1.trans gs.1) hfr) hnn nk1 nst1 ha_ne hr
              refine ⟨hnr ho3, nst1, ?_⟩
              split at hbv
              · have e2 := Result.ok_injective hbv; simp only [Prod.mk.injEq] at e2; obtain ⟨-, rfl, rfl⟩ := e2; exact hcarC
              · obtain ⟨b4, -, hbv⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hbv
                obtain ⟨⟨v3, vu3⟩, hv3, hbv⟩ :=
                  (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hbv
                have e2 := Result.ok_injective hbv; simp only [Prod.mk.injEq] at e2; obtain ⟨-, rfl, rfl⟩ := e2
                split at hv3
                · obtain ⟨v3', hv3', hv3eq⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hv3
                  have e3 := Result.ok_injective hv3eq; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl⟩ := e3
                  refine ⟨?_, hcarC.2⟩
                  intro e he
                  rw [BeamcProofs.Ssa.push_ok _ _ _ hv3'] at he
                  rcases List.mem_append.mp he with he | he
                  · exact hcarC.1 e he
                  · simp at he; subst he; exact ⟨ha_ne, hv1_ne ho3⟩
                · obtain ⟨vu3', hvu3', hv3eq⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hv3
                  have e3 := Result.ok_injective hv3eq; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl⟩ := e3
                  refine ⟨hcarC.1, ?_⟩
                  split at hvu3'
                  · obtain ⟨i2, -, hvu3'⟩ := (bind_eq_ok (α := U32) _ _ _).mp hvu3'
                    split at hvu3'
                    · intro e he
                      rw [BeamcProofs.Ssa.push_ok _ _ _ hvu3'] at he
                      rcases List.mem_append.mp he with he | he
                      · exact hcarC.2 e he
                      · simp at he; subst he; exact ⟨ha_ne, hv1_ne ho3⟩
                    · have e := Result.ok_injective hvu3'; subst e; exact hcarC.2
                  · have e := Result.ok_injective hvu3'; subst e; exact hcarC.2
      · have e := Result.ok_injective step; simp at e
    · have e := Result.ok_injective step; simp at e
  · rintro ⟨arC, stC, o, car, u, i⟩ y ⟨hg, hok⟩ step
    dsimp only at hg hok ⊢
    unfold certcheck_mach.gc_boundary_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok (α := U32 × U8) _ _ _).mp step
        try simp only [bind_ok] at step
        obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        try simp only [bind_ok] at step
        obtain ⟨⟨_, _, _, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        try simp only [bind_ok] at step
        obtain ⟨_, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
        have e := Result.ok_injective step; simp at e
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
        exact ⟨hg, hok⟩
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      exact ⟨hg, hok⟩

set_option maxHeartbeats 3000000 in
theorem gcBoundary_loop1_noKid (R : Reads) {x : Nat} {kf : U32} {st : certcheck_mach.MState}
    {en : Bool} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {carry carry1 : alloc.vec.Vec (U32 × U8 × U32)}
    {v : alloc.vec.Vec (U32 × U32)} {i : U32} {v1 : alloc.vec.Vec (U32 × U8 × U32)} {i1 : U32}
    {v2 : alloc.vec.Vec (U32 × U32)} {i2 i3 : I64} {v3 : alloc.vec.Vec U32} {v4 rv : alloc.vec.Vec Bool}
    {v5 : alloc.vec.Vec (U32 × U64)} {v6 : alloc.vec.Vec (U32 × I64)} {i4 i5 : U32} {i6 : I64}
    {v7 : alloc.vec.Vec (U32 × U32)} {i7 : Usize} {mvd : alloc.vec.Vec (U32 × U32 × U32)}
    {pst : alloc.vec.Vec certcheck_mach.Past} {cs : alloc.vec.Vec U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hcsr : ∀ p ∈ st.csr_homes.val, p.2.val ≠ x)
    (hcarry : ∀ e ∈ carry.val, e.1.val ≠ x ∧ e.2.2.val ≠ x)
    (h : certcheck_mach.gc_boundary_loop1 ar st en carry 0#usize =
      ok (ar2, v, i, v1, i1, v2, i2, i3, v3, v4, rv, v5, v6, i4, i5, i6, v7, i7, mvd, pst, cs, crb, carry1)) :
    Grows ar ar2 ∧ (ar2.overflow = false →
      NoKid x ar2 ∧ ∀ e ∈ carry1.val, e.1.val ≠ x ∧ e.2.2.val ≠ x) := by
  unfold certcheck_mach.gc_boundary_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success (BeamcProofs.CertCheck.ApplyGcMem.body1 st en)
    (fun z => Grows ar z.1 ∧ (z.1.overflow = false →
      NoKid x z.1 ∧ ∀ e ∈ z.2.1.val, e.1.val ≠ x ∧ e.2.2.val ≠ x))
    (fun y => Grows ar y.1 ∧ (y.1.overflow = false →
      NoKid x y.1 ∧ ∀ e ∈ y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val, e.1.val ≠ x ∧ e.2.2.val ≠ x))
    ?_ ?_ _ _ ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, hcarry⟩⟩ h
  · rintro ⟨arC, car, idx⟩ z' ⟨hg, hok⟩ step
    dsimp only at hg hok ⊢
    unfold BeamcProofs.CertCheck.ApplyGcMem.body1 certcheck_mach.gc_boundary_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨r, xx⟩, -, step⟩ := (bind_eq_ok (α := U32 × U32) _ _ _).mp step
      try simp only [bind_ok] at step
      obtain ⟨a, ha, step⟩ := (bind_eq_ok (α := U32) _ _ _).mp step
      obtain ⟨⟨ar1, c1⟩, hb, step⟩ := (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp step
      try simp only [bind_ok] at step
      obtain ⟨idx1, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
      have e0 := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e0
      obtain rfl : z' = (ar1, c1, idx1) := by
        rcases z' with ⟨a', b', c'⟩; obtain ⟨rfl, rfl, rfl⟩ := e0; rfl
      split at hb
      · rename_i hane
        have hane' : a ≠ ssa_sym.sym.NONE := by simpa using hane
        obtain ⟨r', hr'⟩ := BeamcProofs.CertCheck.ApplyGc.csr_home_slot_mem ha hane'
        have ha_ne : a.val ≠ x := hcsr (r', a) hr'
        obtain ⟨⟨vv, ar2'⟩, hr, hb⟩ := (bind_eq_ok (α := U32 × BeamcCore.Opt.ssa_sym.sym.Arena) _ _ _).mp hb
        try simp only [bind_ok] at hb
        obtain ⟨i1', -, hb⟩ := (bind_eq_ok (α := U8) _ _ _).mp hb
        obtain ⟨⟨cc, ar3'⟩, hin, hb⟩ := (bind_eq_ok (α := U32 × BeamcCore.Opt.ssa_sym.sym.Arena) _ _ _).mp hb
        try simp only [bind_ok] at hb
        obtain ⟨v1', hv1', hb⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hb
        have e1 := Result.ok_injective hb; simp only [Prod.mk.injEq] at e1; obtain ⟨rfl, rfl⟩ := e1
        have g2 := BeamcProofs.CertCheck.ApplyGcMem.mem_read_grows hr
        have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hin
        have g23 : Grows arC ar3' := ⟨g2.1.trans g3.1, fun e => g3.2 (g2.2 e)⟩
        refine ⟨⟨hg.1.trans g23.1, fun e => g23.2 (hg.2 e)⟩, fun ho3 => ?_⟩
        have ho2 : ar2'.overflow = false := by cases h1 : ar2'.overflow; rfl; rw [g3.2 h1] at ho3; cases ho3
        have hoC : arC.overflow = false := by cases h1 : arC.overflow; rfl; rw [g2.2 h1] at ho2; cases ho2
        obtain ⟨nkC, hcarC⟩ := hok hoC
        obtain ⟨_, hnr2, -⟩ := mem_read_noKid (prefix_getElem? hg.1 hfr) hnn nkC nst ha_ne hr
        have hnk3 := intern_noKid hin (hnr2 ho2) (by intro ch hch; simp [ofExtractedLeaf, ofExtracted, decodeLeaf, kidsW] at hch)
        have hcc_ne : cc.val ≠ x := intern_ne_fresh hin ho3 (prefix_getElem? (hg.1.trans g2.1) hfr) (by intro k hk; cases hk)
        refine ⟨hnk3, ?_⟩
        split at hv1'
        · intro e he
          rw [BeamcProofs.Ssa.push_ok _ _ _ hv1'] at he
          rcases List.mem_append.mp he with he | he
          · exact hcarC e he
          · simp at he; subst he; exact ⟨ha_ne, hcc_ne⟩
        · have e2 := Result.ok_injective hv1'; subst e2; exact hcarC
      · have e1 := Result.ok_injective hb; simp only [Prod.mk.injEq] at e1; obtain ⟨rfl, rfl⟩ := e1
        exact ⟨hg, hok⟩
    · have e := Result.ok_injective step; simp at e
  · rintro ⟨arC, car, idx⟩ y ⟨hg, hok⟩ step
    dsimp only at hg hok ⊢
    unfold BeamcProofs.CertCheck.ApplyGcMem.body1 certcheck_mach.gc_boundary_loop1.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok (α := U32 × U32) _ _ _).mp step
      try simp only [bind_ok] at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok (α := U32) _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp step
      try simp only [bind_ok] at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
      have e := Result.ok_injective step; simp at e
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact ⟨hg, hok⟩

private theorem fresh_spec {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {k : U32}
    (h : ssa_sym.sym.Arena.impl.fresh ar = ok (k, ar')) :
    ar'.overflow = false → ∃ i1, k.val = ar.nodes.val.length ∧
      ar'.nodes.val = ar.nodes.val ++ [BeamcCore.Opt.ssa_sym.sym.Node.Fresh i1] := by
  unfold ssa_sym.sym.Arena.impl.fresh at h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hi2
  have hi2' := (Result.ok_injective hi2).symm
  subst hi2'
  try dsimp only at h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    intro ho; cases ho
  · obtain ⟨idv, hid, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ns, hpush, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    intro _
    have e1 : UScalar.cast .U32 (alloc.vec.Vec.len ar.nodes) = idv := by
      first | exact Result.ok_injective hid | (simp only [lift] at hid; exact Result.ok_injective hid)
    have eid : idv.val = ar.nodes.val.length := by
      rw [← e1, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
      simp [alloc.vec.Vec.len]
    exact ⟨i1, eid, BeamcProofs.CertCheck.ArenaOk.vec_push_val hpush⟩

private theorem carryMovedRootSlots_noKid {x : Nat} {kf : U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {ep : U32} {unc : Slice (U32 × U8 × U32)} {carry carry' : alloc.vec.Vec (U32 × U8 × U32)}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hcarry : ∀ e ∈ carry.val, e.1.val ≠ x ∧ e.2.2.val ≠ x)
    (hunc : ∀ e ∈ unc.val, e.1.val ≠ x ∧ e.2.2.val ≠ x)
    (h : certcheck_mach.carry_moved_root_slots ar st ep unc carry = ok (ar', st', carry')) :
    Grows ar ar' ∧ (ar'.overflow = false →
      NoKid x ar' ∧ ¬ StateNodeF st' x ∧ ∀ e ∈ carry'.val, e.1.val ≠ x ∧ e.2.2.val ≠ x) := by
  unfold certcheck_mach.carry_moved_root_slots certcheck_mach.carry_moved_root_slots_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun z => Grows ar z.1 ∧ (z.1.overflow = false →
      NoKid x z.1 ∧ ¬ StateNodeF z.2.1 x ∧ ∀ e ∈ z.2.2.1.val, e.1.val ≠ x ∧ e.2.2.val ≠ x))
    (fun y => Grows ar y.1 ∧ (y.1.overflow = false →
      NoKid x y.1 ∧ ¬ StateNodeF y.2.1 x ∧ ∀ e ∈ y.2.2.val, e.1.val ≠ x ∧ e.2.2.val ≠ x))
    ?_ ?_ _ _ ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst, hcarry⟩⟩ h
  · rintro ⟨arC, stC, car, i⟩ z' ⟨hg, hok⟩ step
    dsimp only at hg hok ⊢
    unfold certcheck_mach.carry_moved_root_slots_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨a, w, v⟩, hix, step⟩ := (bind_eq_ok (α := U32 × U8 × U32) _ _ _).mp step
      obtain ⟨hix', hixe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hix
      have haw_ne : a.val ≠ x := (hunc (a, w, v) (hixe ▸ List.getElem_mem hix')).1
      obtain ⟨⟨k, ar1⟩, hfresh, step⟩ := (bind_eq_ok (α := U32 × BeamcCore.Opt.ssa_sym.sym.Arena) _ _ _).mp step
      obtain ⟨⟨ar2, st1, car1⟩, hbr, step⟩ := (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
      have e0 := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e0
      obtain rfl : z' = (ar2, st1, car1, i2) := by
        rcases z' with ⟨a', b', c', d'⟩; obtain ⟨rfl, rfl, rfl, rfl⟩ := e0; rfl
      have hfrC : arC.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? hg.1 hfr
      have hx_lt : x < arC.nodes.val.length := (List.getElem?_eq_some_iff.mp hfrC).1
      have gfr : Grows arC ar1 := fresh_grows hfresh
      split at hbr
      · obtain ⟨⟨m, v1⟩, hmv, hbr⟩ := (bind_eq_ok (α := certcheck_mach.MState × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hbr
        have e1 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl, rfl⟩ := e1
        refine ⟨⟨hg.1.trans gfr.1, fun e => gfr.2 (hg.2 e)⟩, fun ho1 => ?_⟩
        have hoC : arC.overflow = false := by cases h1 : arC.overflow; rfl; rw [gfr.2 h1] at ho1; cases ho1
        obtain ⟨nkC, nstC, hcarC⟩ := hok hoC
        obtain ⟨i1, hk_eq, hnodes⟩ := fresh_spec hfresh ho1
        have hnk1 : NoKid x ar1 := by
          intro idx nd hnd ch hch
          by_cases hlt : idx < arC.nodes.val.length
          · have hndC : (wArena arC)[idx]? = some nd := by
              have hlw : (wArena arC).length = arC.nodes.val.length := by simp [wArena]
              have hltw : idx < (wArena arC).length := hlw.symm ▸ hlt
              have hp := prefix_getElem? (wArena_prefix gfr.1) (List.getElem?_eq_getElem hltw)
              rw [hp] at hnd; injection hnd with heq; subst heq; exact List.getElem?_eq_getElem hltw
            exact nkC idx nd hndC ch hch
          · have hlw : (wArena ar1).length = ar1.nodes.val.length := by simp [wArena]
            have hlt1 : idx < ar1.nodes.val.length := hlw ▸ (List.getElem?_eq_some_iff.mp hnd).1
            have hidx : idx = arC.nodes.val.length := by rw [hnodes] at hlt1; simp at hlt1; omega
            subst hidx
            have hw1 : (wArena ar1)[arC.nodes.val.length]? = some (.Fresh i1) := by
              rw [BeamcProofs.CertCheck.SegStep.wArena_plain (n := .Fresh i1) (by rw [hnodes]; simp) (by simp [decodeLeaf])]
              rfl
            rw [hw1] at hnd; injection hnd with heq; subst heq; simp [kidsW] at hch
        split at hmv
        · obtain ⟨i3, -, hmv⟩ := (bind_eq_ok (α := U32) _ _ _).mp hmv
          obtain ⟨v2, -, hmv⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U32 × U32)) _ _ _).mp hmv
          obtain ⟨car2, hcar2, hmv⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp hmv
          have e2 := Result.ok_injective hmv; simp only [Prod.mk.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2
          have hk_ne : k.val ≠ x := by rw [hk_eq]; omega
          refine ⟨hnk1, fun hs => nstC (by
            rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
            · exact .inl (.inl ⟨e, he, rfl⟩)
            · exact .inl (.inr (.inl ⟨e, he, hx⟩))
            · exact .inl (.inr (.inr (.inl ⟨e, he, rfl⟩)))
            · exact .inl (.inr (.inr (.inr (.inl ⟨e, he, rfl⟩))))
            · exact .inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩))))
            · exact .inr ⟨hne, rfl⟩), fun e he => ?_⟩
          rw [BeamcProofs.Ssa.push_ok _ _ _ hcar2] at he
          rcases List.mem_append.mp he with he | he
          · exact hcarC e he
          · simp at he; subst he; exact ⟨haw_ne, hk_ne⟩
        · have e2 := Result.ok_injective hmv; simp only [Prod.mk.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2
          exact ⟨hnk1, nstC, hcarC⟩
      · have e1 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl, rfl⟩ := e1
        refine ⟨⟨hg.1.trans gfr.1, fun e => gfr.2 (hg.2 e)⟩, fun ho1 => ?_⟩
        have hoC : arC.overflow = false := by cases h1 : arC.overflow; rfl; rw [gfr.2 h1] at ho1; cases ho1
        obtain ⟨nkC, nstC, hcarC⟩ := hok hoC
        obtain ⟨i1, -, hnodes⟩ := fresh_spec hfresh ho1
        have hnk1 : NoKid x ar1 := by
          intro idx nd hnd ch hch
          by_cases hlt : idx < arC.nodes.val.length
          · have hndC : (wArena arC)[idx]? = some nd := by
              have hlw : (wArena arC).length = arC.nodes.val.length := by simp [wArena]
              have hltw : idx < (wArena arC).length := hlw.symm ▸ hlt
              have hp := prefix_getElem? (wArena_prefix gfr.1) (List.getElem?_eq_getElem hltw)
              rw [hp] at hnd; injection hnd with heq; subst heq; exact List.getElem?_eq_getElem hltw
            exact nkC idx nd hndC ch hch
          · have hlw : (wArena ar1).length = ar1.nodes.val.length := by simp [wArena]
            have hlt1 : idx < ar1.nodes.val.length := hlw ▸ (List.getElem?_eq_some_iff.mp hnd).1
            have hidx : idx = arC.nodes.val.length := by rw [hnodes] at hlt1; simp at hlt1; omega
            subst hidx
            have hw1 : (wArena ar1)[arC.nodes.val.length]? = some (.Fresh i1) := by
              rw [BeamcProofs.CertCheck.SegStep.wArena_plain (n := .Fresh i1) (by rw [hnodes]; simp) (by simp [decodeLeaf])]
              rfl
            rw [hw1] at hnd; injection hnd with heq; subst heq; simp [kidsW] at hch
        exact ⟨hnk1, nstC, hcarC⟩
    · have e := Result.ok_injective step
      cases e
  · rintro ⟨arC, stC, car, i⟩ y ⟨hg, hok⟩ step
    dsimp only at hg hok ⊢
    unfold certcheck_mach.carry_moved_root_slots_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step; simp at e
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨hg, hok⟩

set_option maxHeartbeats 3000000 in
theorem gcBoundary_noKid (R : Reads) {x : Nat} {kf : U32}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {roots saved : Slice opt_verify.seg.Loc} {en : Bool}
    {o : Option (alloc.vec.Vec (U32 × U8 × U32))}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hcsr : ∀ p ∈ st.csr_homes.val, p.2.val ≠ x)
    (hroots : ∀ a wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (h : certcheck_mach.gc_boundary ar st roots saved en = ok (o, ar2, st2)) :
    Grows ar ar2 ∧ (ar2.overflow = false →
      NoKid x ar2 ∧ ¬ StateNodeF st2 x ∧
      ∀ c, o = some c → ∀ e ∈ c.val, e.1.val ≠ x ∧ e.2.2.val ≠ x) := by
  unfold certcheck_mach.gc_boundary at h
  obtain ⟨bm, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst, fun _ hc => by cases hc⟩⟩
  obtain ⟨known, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rs, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar1, st1, ok1, carry, uncarried⟩, h0, h⟩ :=
    (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × Bool × alloc.vec.Vec (U32 × U8 × U32) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨⟨ar2', v, i, v1, i1, v2, i2, i3, v3, v4, rv, v5, v6, i4, i5, i6, v7, i7, mvd, pst, cs, crb, carry1⟩, h1, h⟩ :=
    (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec (U32 × U32) × U32 × alloc.vec.Vec (U32 × U8 × U32) × U32 × alloc.vec.Vec (U32 × U32) × I64 × I64 × alloc.vec.Vec U32 × alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (U32 × U64) × alloc.vec.Vec (U32 × I64) × U32 × U32 × I64 × alloc.vec.Vec (U32 × U32) × Usize × alloc.vec.Vec (U32 × U32 × U32) × alloc.vec.Vec certcheck_mach.Past × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32 × U64) × alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  dsimp only at h
  obtain ⟨carry2, hcx, h⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp h
  obtain ⟨cl, hcl, h⟩ := (bind_eq_ok (α := certcheck_mach.Past) _ _ _).mp h
  obtain ⟨old, hold, h⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨⟨ar3, v8⟩, h2, h⟩ := (bind_eq_ok (α := BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec (U32 × U32)) _ _ _).mp h
  obtain ⟨stM, hf, h⟩ := (bind_eq_ok (α := certcheck_mach.MState) _ _ _).mp h
  obtain ⟨stF, hrm, h⟩ := (bind_eq_ok (α := certcheck_mach.MState) _ _ _).mp h
  obtain ⟨stFK, hckm, h⟩ := (bind_eq_ok (α := certcheck_mach.MState) _ _ _).mp h
  have hrs_ne : ∀ p ∈ rs.val, p.1.val ≠ x := fun p hp =>
    hroots p.1 p.2 (BeamcProofs.CertCheck.ApplyGcMem.memLocs_spec hrs p hp)
  obtain ⟨g0, r0⟩ := gcBoundary_loop0_noKid R hfr hnn nk nst (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) hrs_ne h0
  obtain ⟨ch0, -⟩ := BeamcProofs.CertCheck.ApplyGcMem.loop0_spec (lits := certcheck_word.Lits.mk (alloc.vec.Vec.new _)) R
    (BeamcProofs.CertCheck.ApplyGcMem.memLocs_spec hrs) h0
  have hep1 : st1.epoch = st.epoch := ch0.1.2.2.2.2.1
  have hcsr1 : ∀ p ∈ st1.csr_homes.val, p.2.val ≠ x := by
    have eh : st1.csr_homes = st.csr_homes := BeamcProofs.CertCheck.ApplyGcMem.Step.homes ch0.1
    rw [eh]; exact hcsr
  have g1_all := BeamcProofs.CertCheck.ApplyGcMem.loop1_spec R h1
  obtain ⟨g1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := g1_all
  rw [← hep1] at h2
  obtain ⟨fg, hlen, hreg⟩ := BeamcProofs.CertCheck.ApplyGc.loop2_spec h2
  have g2 : Grows ar2' ar3 := ⟨fg.1, fg.2.1⟩
  have g01 : Grows ar ar2' := ⟨g0.1.trans g1.1, fun e => g1.2 (g0.2 e)⟩
  have g012 : Grows ar ar3 := ⟨g01.1.trans g2.1, fun e => g2.2 (g01.2 e)⟩
  unfold certcheck_mach.gc_filter_facts at hf
  obtain ⟨G, hG, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨T, hT, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨Z, hZ, hf⟩ := (bind_eq_ok _ _ _).mp hf
  obtain ⟨CS, hCS, hf⟩ := (bind_eq_ok _ _ _).mp hf
  have fG := BeamcProofs.CertCheck.ApplyGc.filter_tags hG (by simp)
  have fT := BeamcProofs.CertCheck.ApplyGc.filter_terms hT (by simp)
  have e_hf := Result.ok_injective hf
  subst e_hf
  obtain ⟨Mv, Pa, rfl, recd⟩ := BeamcProofs.CertCheck.ApplyGcSpec.record_moved_spec (st1 := st1) hrm
    (BeamcProofs.CertCheck.ApplyGcSpec.closed_epoch_spec hcl)
    (BeamcProofs.CertCheck.ApplyGcSpec.clone_val hold) rfl rfl rfl
  obtain ⟨Tk, Gk, Zk, rfl, hckT, hckG, -⟩ := BeamcProofs.CertCheck.ApplyGcSpec.carry_known_moved_spec hckm
  have hMv_fresh : ∀ {ep' w t}, ar3.overflow = false → ep'.val = st1.epoch.val + 1 →
      (ep', w, t) ∈ Mv.val → ar2'.nodes.val.length ≤ t.val := by
    intro ep' w t ho3 hep' hm
    obtain ⟨-, nw, hnw, hall⟩ := recd
    rw [hnw] at hm
    rcases List.mem_append.mp hm with hold | hnew
    · have hm_eq : st1.moved = st.moved := (BeamcProofs.CertCheck.TagsWalk.step_facts ch0.1).2.1
      have hle := hMv (ep', w, t) (by rw [← hm_eq]; exact hold)
      dsimp only at hle
      rw [hep1] at hep'; omega
    · rcases hall (ep', w, t) hnew with hnm | hsm
      · obtain ⟨-, hne, j, hj, hj', h1, h2, -⟩ := hnm
        rcases (hreg j hj hj').2 with ⟨heq, -⟩ | hr2
        · exfalso; exact hne (h1.symm.trans (heq.symm.trans h2))
        · dsimp only at h2; rw [← h2]; exact (hr2 ho3).1
      · cases hsm
  have ho : (o = none ∧ ar2 = ar3 ∧
      st2 = { st1 with regs := v8, terms := Tk, tags := Gk, sizes := Zk, ctx_slots := CS, moved := Mv, past := Pa, ctx_rem_bounds := alloc.vec.Vec.new _ }) ∨
      (∃ ar4 st4 c3, ok1 = true ∧
        certcheck_mach.carry_moved_root_slots ar3
          { st1 with regs := v8, terms := Tk, tags := Gk, sizes := Zk, ctx_slots := CS, moved := Mv, past := Pa, ctx_rem_bounds := alloc.vec.Vec.new _ }
          st.epoch (alloc.vec.Vec.deref uncarried) carry2 = ok (ar4, st4, c3) ∧
        o = some c3 ∧ ar2 = ar4 ∧ st2 = st4) := by
    split at h
    · rename_i hk
      obtain ⟨⟨ar4, st4, c3⟩, hcm, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      exact .inr ⟨ar4, st4, c3, hk, hcm, e.1.symm, e.2.1.symm, e.2.2.symm⟩
    · rename_i hk
      have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e
      exact .inl ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩
  rcases ho with ⟨ho1, rfl, rfl⟩ | ⟨ar4, st4, c3, hk, hcm, ho1, rfl, rfl⟩
  · refine ⟨g012, fun ho3 => ?_⟩
    have ho2 : ar2'.overflow = false := by cases h' : ar2'.overflow; rfl; rw [g2.2 h'] at ho3; cases ho3
    have ho1' : ar1.overflow = false := by cases h' : ar1.overflow; rfl; rw [g1.2 h'] at ho2; cases ho2
    obtain ⟨nk1, nst1, hcar0, _⟩ := r0 ho1'
    obtain ⟨_, r1⟩ := gcBoundary_loop1_noKid R (prefix_getElem? g0.1 hfr) hnn nk1 nst1 hcsr1 hcar0 h1
    obtain ⟨nk2, _⟩ := r1 ho2
    have hfr2 : ar2'.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? g01.1 hfr
    have hx_lt2 : x < ar2'.nodes.val.length := (List.getElem?_eq_some_iff.mp hfr2).1
    have nk3 : NoKid x ar2 := by
      intro idx nd hnd ch hch
      by_cases hlt : idx < ar2'.nodes.val.length
      · have hnd2 : (wArena ar2')[idx]? = some nd := by
          have hlen_w : (wArena ar2').length = ar2'.nodes.val.length := by simp [wArena]
          have hltw : idx < (wArena ar2').length := hlen_w.symm ▸ hlt
          have hp := prefix_getElem? (wArena_prefix g2.1) (List.getElem?_eq_getElem hltw)
          rw [hp] at hnd; injection hnd with heq; subst heq; exact List.getElem?_eq_getElem hltw
        exact nk2 idx nd hnd2 ch hch
      · have hge : ar2'.nodes.val.length ≤ idx := Nat.le_of_not_lt hlt
        have hlen_w : (wArena ar2).length = ar2.nodes.val.length := by simp [wArena]
        have hlt3 : idx < ar2.nodes.val.length := hlen_w ▸ (List.getElem?_eq_some_iff.mp hnd).1
        obtain ⟨k', hk'⟩ := fg.2.2 ho3 idx hge ar2.nodes.val[idx] (List.getElem?_eq_getElem hlt3)
        have hw' : (wArena ar2)[idx]? = some (.Fresh k') := by
          rw [BeamcProofs.CertCheck.SegStep.wArena_plain (by rw [List.getElem?_eq_getElem hlt3, hk']) (by simp [decodeLeaf])]
          rfl
        rw [hw'] at hnd; injection hnd with heq; subst heq; simp [kidsW] at hch
    refine ⟨nk3, fun hs => ?_, fun c hc => by rw [ho1] at hc; cases hc⟩
    rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hj1 : j < st1.regs.val.length := hlen ▸ hj
      rcases (hreg j hj1 hj).2 with ⟨heq, -⟩ | hnew
      · exact nst1 (.inl (.inl ⟨st1.regs.val[j], List.getElem_mem hj1, congrArg UScalar.val heq.symm⟩))
      · obtain ⟨hle, -, -⟩ := hnew ho3; exact Nat.not_lt_of_ge hle hx_lt2
    · exact nst1 (.inl (.inr (.inl ⟨e, he, hx⟩)))
    · rcases hckG e he with he | ⟨ep', w, sz, hep', hm, -, -⟩
      · have he' : e ∈ st1.tags.val := (fG e (by simpa [BeamcProofs.Ssa.deref_val] using he)).1
        exact nst1 (.inl (.inr (.inr (.inl ⟨e, he', rfl⟩))))
      · exact Nat.not_lt_of_ge (hMv_fresh ho3 hep' hm) hx_lt2
    · exact nst1 (.inl (.inr (.inr (.inr (.inl ⟨e, he, rfl⟩)))))
    · rcases hckT t ht with ht | ⟨ep', w, tag, sz, hep', hm, -⟩
      · have ht' : t ∈ st1.terms.val := (fT t (by simpa [BeamcProofs.Ssa.deref_val] using ht)).1
        exact nst1 (.inl (.inr (.inr (.inr (.inr ⟨t, ht', rfl⟩)))))
      · exact Nat.not_lt_of_ge (hMv_fresh ho3 hep' hm) hx_lt2
    · exact nst1 (.inr ⟨hne, rfl⟩)
  · have gcm : Grows ar3 ar2 := by
      unfold certcheck_mach.carry_moved_root_slots certcheck_mach.carry_moved_root_slots_loop at hcm
      refine BeamcProofs.Opt.Escape.loop_success _ (fun z => Grows ar3 z.1) (fun y => Grows ar3 y.1)
        ?_ ?_ _ _ (BeamcProofs.CertCheck.AddSound.grows_refl _) hcm
      · rintro ⟨arC, stC, car, i⟩ z' hg step
        unfold certcheck_mach.carry_moved_root_slots_loop.body at step
        try dsimp only at step
        split at step
        · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, ar1⟩, hfresh, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨ar2, _, _⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          have e0 := Result.ok_injective step; simp only [ControlFlow.cont.injEq] at e0
          have har2 : ar2 = ar1 := by
            split at hbr
            · obtain ⟨_, -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              exact (Result.ok_injective hbr |> congrArg (·.1)).symm
            · exact (Result.ok_injective hbr |> congrArg (·.1)).symm
          have gfr := fresh_grows hfresh
          have hz : z'.1 = ar2 := (congrArg (·.1) e0).symm
          rw [hz, har2]
          exact ⟨hg.1.trans gfr.1, fun e => gfr.2 (hg.2 e)⟩
        · have e := Result.ok_injective step; simp at e
      · rintro ⟨arC, stC, car, i⟩ y hg step
        unfold certcheck_mach.carry_moved_root_slots_loop.body at step
        try dsimp only at step
        split at step
        · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step; simp at e
        · have e := Result.ok_injective step; simp only [ControlFlow.done.injEq] at e
          rw [← e]; exact hg
    refine ⟨⟨g012.1.trans gcm.1, fun e => gcm.2 (g012.2 e)⟩, fun ho4 => ?_⟩
    have ho3 : ar3.overflow = false := by cases h' : ar3.overflow; rfl; rw [gcm.2 h'] at ho4; cases ho4
    have ho2 : ar2'.overflow = false := by cases h' : ar2'.overflow; rfl; rw [g2.2 h'] at ho3; cases ho3
    have ho1' : ar1.overflow = false := by cases h' : ar1.overflow; rfl; rw [g1.2 h'] at ho2; cases ho2
    obtain ⟨nk1, nst1, hcar0, hunc0⟩ := r0 ho1'
    obtain ⟨_, r1⟩ := gcBoundary_loop1_noKid R (prefix_getElem? g0.1 hfr) hnn nk1 nst1 hcsr1 hcar0 h1
    obtain ⟨nk2, hcar1⟩ := r1 ho2
    have hfr2 : ar2'.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? g01.1 hfr
    have hx_lt2 : x < ar2'.nodes.val.length := (List.getElem?_eq_some_iff.mp hfr2).1
    have nk3 : NoKid x ar3 := by
      intro idx nd hnd ch hch
      by_cases hlt : idx < ar2'.nodes.val.length
      · have hnd2 : (wArena ar2')[idx]? = some nd := by
          have hlen_w : (wArena ar2').length = ar2'.nodes.val.length := by simp [wArena]
          have hltw : idx < (wArena ar2').length := hlen_w.symm ▸ hlt
          have hp := prefix_getElem? (wArena_prefix g2.1) (List.getElem?_eq_getElem hltw)
          rw [hp] at hnd; injection hnd with heq; subst heq; exact List.getElem?_eq_getElem hltw
        exact nk2 idx nd hnd2 ch hch
      · have hge : ar2'.nodes.val.length ≤ idx := Nat.le_of_not_lt hlt
        have hlen_w : (wArena ar3).length = ar3.nodes.val.length := by simp [wArena]
        have hlt3 : idx < ar3.nodes.val.length := hlen_w ▸ (List.getElem?_eq_some_iff.mp hnd).1
        obtain ⟨k', hk'⟩ := fg.2.2 ho3 idx hge ar3.nodes.val[idx] (List.getElem?_eq_getElem hlt3)
        have hw' : (wArena ar3)[idx]? = some (.Fresh k') := by
          rw [BeamcProofs.CertCheck.SegStep.wArena_plain (by rw [List.getElem?_eq_getElem hlt3, hk']) (by simp [decodeLeaf])]
          rfl
        rw [hw'] at hnd; injection hnd with heq; subst heq; simp [kidsW] at hch
    have nst3 : ¬ StateNodeF { st1 with regs := v8, terms := Tk, tags := Gk, sizes := Zk, ctx_slots := CS, moved := Mv, past := Pa, ctx_rem_bounds := alloc.vec.Vec.new _ } x := by
      intro hs
      rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        have hj1 : j < st1.regs.val.length := hlen ▸ hj
        rcases (hreg j hj1 hj).2 with ⟨heq, -⟩ | hnew
        · exact nst1 (.inl (.inl ⟨st1.regs.val[j], List.getElem_mem hj1, congrArg UScalar.val heq.symm⟩))
        · obtain ⟨hle, -, -⟩ := hnew ho3; exact Nat.not_lt_of_ge hle hx_lt2
      · exact nst1 (.inl (.inr (.inl ⟨e, he, hx⟩)))
      · rcases hckG e he with he | ⟨ep', w, sz, hep', hm, -, -⟩
        · have he' : e ∈ st1.tags.val := (fG e (by simpa [BeamcProofs.Ssa.deref_val] using he)).1
          exact nst1 (.inl (.inr (.inr (.inl ⟨e, he', rfl⟩))))
        · exact Nat.not_lt_of_ge (hMv_fresh ho3 hep' hm) hx_lt2
      · exact nst1 (.inl (.inr (.inr (.inr (.inl ⟨e, he, rfl⟩)))))
      · rcases hckT t ht with ht | ⟨ep', w, tag, sz, hep', hm, -⟩
        · have ht' : t ∈ st1.terms.val := (fT t (by simpa [BeamcProofs.Ssa.deref_val] using ht)).1
          exact nst1 (.inl (.inr (.inr (.inr (.inr ⟨t, ht', rfl⟩)))))
        · exact Nat.not_lt_of_ge (hMv_fresh ho3 hep' hm) hx_lt2
      · exact nst1 (.inr ⟨hne, rfl⟩)
    have hcar2 : ∀ e ∈ carry2.val, e.1.val ≠ x ∧ e.2.2.val ≠ x := by
      split at hcx
      · have e := Result.ok_injective hcx; subst e; exact hcar1
      · unfold certcheck_mach.carry_ctx_x_slots certcheck_mach.carry_ctx_x_slots_loop at hcx
        refine BeamcProofs.Opt.Escape.loop_success _
          (fun z => ∀ e ∈ z.1.val, e.1.val ≠ x ∧ e.2.2.val ≠ x)
          (fun y => ∀ e ∈ y.val, e.1.val ≠ x ∧ e.2.2.val ≠ x) ?_ ?_ _ _ hcar1 hcx
        · rintro ⟨carC, j⟩ z' hI step
          unfold certcheck_mach.carry_ctx_x_slots_loop.body at step
          try dsimp only at step
          split at step
          · obtain ⟨⟨a, w, v⟩, hix, step⟩ := (bind_eq_ok (α := U32 × U8 × U32) _ _ _).mp step
            obtain ⟨hix', hixe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hix
            have hmem : (a, w, v) ∈ st1.mem.val := hixe ▸ List.getElem_mem hix'
            have hav : a.val ≠ x ∧ v.val ≠ x :=
              ⟨fun hax => nst1 (.inl (.inr (.inl ⟨(a, w, v), hmem, .inl hax⟩))),
               fun hvx => nst1 (.inl (.inr (.inl ⟨(a, w, v), hmem, .inr hvx⟩)))⟩
            obtain ⟨car1', hbr, step⟩ := (bind_eq_ok (α := alloc.vec.Vec (U32 × U8 × U32)) _ _ _).mp step
            obtain ⟨j1, -, step⟩ := (bind_eq_ok (α := Usize) _ _ _).mp step
            have e0 := Result.ok_injective step; simp only [ControlFlow.cont.injEq] at e0
            have hzc : z'.1 = car1' := (congrArg (·.1) e0).symm
            rw [hzc]
            split at hbr
            · obtain ⟨b, -, hbr⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hbr
              split at hbr
              · obtain ⟨b1, -, hbr⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hbr
                split at hbr
                · obtain ⟨b2, -, hbr⟩ := (bind_eq_ok (α := Bool) _ _ _).mp hbr
                  split at hbr
                  · intro e he
                    rw [BeamcProofs.Ssa.push_ok _ _ _ hbr] at he
                    rcases List.mem_append.mp he with he | he
                    · exact hI e he
                    · simp at he; subst he; exact hav
                  · have e := Result.ok_injective hbr; subst e; exact hI
                · have e := Result.ok_injective hbr; subst e; exact hI
              · have e := Result.ok_injective hbr; subst e; exact hI
            · have e := Result.ok_injective hbr; subst e; exact hI
          · have e := Result.ok_injective step; simp at e
        · rintro ⟨carC, j⟩ y hI step
          unfold certcheck_mach.carry_ctx_x_slots_loop.body at step
          try dsimp only at step
          split at step
          · obtain ⟨⟨_, _, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
            have e := Result.ok_injective step; simp at e
          · have e := Result.ok_injective step; simp only [ControlFlow.done.injEq] at e
            rw [← e]; exact hI
    have hfr3 : ar3.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? g012.1 hfr
    obtain ⟨_, hres⟩ := carryMovedRootSlots_noKid hfr3 nk3 nst3 hcar2 (by simpa [BeamcProofs.Ssa.deref_val] using hunc0) hcm
    obtain ⟨nk4, nst4, hcar3⟩ := hres ho4
    exact ⟨nk4, nst4, fun c hc => by rw [ho1] at hc; injection hc with heq; subst heq; exact hcar3⟩

theorem barrierGc_noKid (R : Reads) {x : Nat} {kf : U32}
    {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st1 : certcheck_mach.MState}
    {kind : opt_verify.seg.StepKind} {ws : Slice opt_verify.seg.Write}
    {c : alloc.vec.Vec (U32 × U8 × U32)}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hcsr : ∀ p ∈ st.csr_homes.val, p.2.val ≠ x)
    (hroots : ∀ op imm args roots, kind = .Barrier op imm args roots →
      ∀ a wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar1, st1)) :
    Grows ar ar1 ∧ (ar1.overflow = false →
      NoKid x ar1 ∧ ¬ StateNodeF st1 x ∧ ∀ e ∈ c.val, e.2.2.val ≠ x) := by
  have col : (∀ op imm args roots, kind = .Barrier op imm args roots →
        certcheck_mach.barrier_collects op = ok true) ∨
      ∀ op imm args roots, kind = .Barrier op imm args roots →
        certcheck_mach.barrier_collects op = ok false := by
    have h' := h
    unfold certcheck_mach.barrier_gc_step at h'
    cases kind with
    | Barrier op imm args roots =>
      obtain ⟨b, hb, -⟩ := (bind_eq_ok _ _ _).mp h'
      cases b
      · exact .inr fun _ _ _ _ e => by cases e; exact hb
      · exact .inl fun _ _ _ _ e => by cases e; exact hb
    | _ => exact .inl fun _ _ _ _ e => by cases e
  rcases col with hc | hc
  · obtain ⟨op, imm, args, roots, sv, hk, -, hgb⟩ :=
      BeamcProofs.CertCheck.FinishBarrierCollect.barrierGc_c h hc
    obtain ⟨hg, hok⟩ := gcBoundary_noKid (roots := alloc.vec.Vec.deref roots) R hfr hnn nk nst hcsr
      (fun a wd hm => hroots op imm args roots hk a wd (by simpa [BeamcProofs.Ssa.deref_val] using hm)) hMv hgb
    exact ⟨hg, fun ho => by
      obtain ⟨nk1, nst1, hcar⟩ := hok ho
      exact ⟨nk1, nst1, fun e he => (hcar c rfl e he).2⟩⟩
  · obtain ⟨hsub, rfl, rfl⟩ := BeamcProofs.CertCheck.BarResPin.barrierGc_nc h hc
    exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ =>
      ⟨nk, nst, fun e he => fun heq => nst (.inl (.inr (.inl ⟨e, hsub e he, .inr heq⟩)))⟩⟩

theorem noKid_of_eq {ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st1 st2 : certcheck_mach.MState} {α : Type}
    {u v : α} (h : (ok (u, ar1, st1) : Result (α × BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState)) = ok (v, ar2, st2)) :
    ar2 = ar1 ∧ st2 = st1 := by
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  exact ⟨e.2.1.symm, e.2.2.symm⟩

set_option maxHeartbeats 2000000 in
theorem resolveEnd_noKid (R : Reads) {x : Nat} {kf : U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {e : opt_verify.seg.SegEnd} {o : Option opt_verify.seg.SegEnd}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (he : match e with
      | .Edge _ args => ∀ u ∈ args.val, u.val ≠ x
      | .Return vals => ∀ u ∈ vals.val, u.val ≠ x
      | .TailCall callee _ args =>
          (match callee with | .Ind q => q.val ≠ x | _ => True) ∧ ∀ u ∈ args.val, u.val ≠ x
      | .Raise cl rs => cl.val ≠ x ∧ rs.val ≠ x
      | .Unreachable => True)
    (h : certcheck_mach.resolve_end ar st e = ok (o, ar', st')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x) := by
  unfold certcheck_mach.resolve_end at h
  cases e
  case Edge blk args =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨g1, r1⟩ := resolveAll_noKid (xs := alloc.vec.Vec.deref args) R hfr hnn nk nst
      (fun u hu => he u (by simpa [BeamcProofs.Ssa.deref_val] using hu)) hr
    split at h
    · obtain ⟨rfl, rfl⟩ := noKid_of_eq h; exact ⟨g1, fun ho => ⟨(r1 ho).1, (r1 ho).2.1⟩⟩
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h <;> (obtain ⟨rfl, rfl⟩ := noKid_of_eq h; exact ⟨g1, fun ho => ⟨(r1 ho).1, (r1 ho).2.1⟩⟩)
  case Return vals =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨g1, r1⟩ := resolveAll_noKid (xs := alloc.vec.Vec.deref vals) R hfr hnn nk nst
      (fun u hu => he u (by simpa [BeamcProofs.Ssa.deref_val] using hu)) hr
    split at h <;> (obtain ⟨rfl, rfl⟩ := noKid_of_eq h; exact ⟨g1, fun ho => ⟨(r1 ho).1, (r1 ho).2.1⟩⟩)
  case TailCall callee imm args =>
    obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨g1, r1⟩ := resolveAll_noKid (xs := alloc.vec.Vec.deref args) R hfr hnn nk nst
      (fun u hu => he.2 u (by simpa [BeamcProofs.Ssa.deref_val] using hu)) hr
    obtain ⟨⟨ar2, st2, cl⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
    have hm_nk : Grows ar1 ar2 ∧ (ar2.overflow = false → NoKid x ar2 ∧ ¬ StateNodeF st2 x) := by
      split at hm
      · obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        have eq := Result.ok_injective hm; simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl, -⟩ := eq
        exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun ho2 => ⟨(r1 ho2).1, (r1 ho2).2.1⟩⟩
      · obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        have eq := Result.ok_injective hm; simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl, -⟩ := eq
        exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun ho2 => ⟨(r1 ho2).1, (r1 ho2).2.1⟩⟩
      · rename_i q _
        obtain ⟨⟨xx, ar3, st3⟩, hs, hm⟩ := (bind_eq_ok _ _ _).mp hm
        have eq := Result.ok_injective hm; simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl, -⟩ := eq
        have gs : Grows ar1 ar3 := (BeamcProofs.CertCheck.SubstState.substS R hs).1.1.1
        refine ⟨gs, fun ho3 => ?_⟩
        have ho1 : ar1.overflow = false := by cases h1 : ar1.overflow; rfl; rw [gs.2 h1] at ho3; cases ho3
        obtain ⟨nk1, nst1, -⟩ := r1 ho1
        obtain ⟨_, r3⟩ := subst_noKid R (prefix_getElem? g1.1 hfr) hnn nk1 nst1 he.1 hs
        exact ⟨(r3 ho3).1, (r3 ho3).2.1⟩
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have g12 : Grows ar ar2 := ⟨g1.1.trans hm_nk.1.1, fun e => hm_nk.1.2 (g1.2 e)⟩
    split at h
    · obtain ⟨rfl, rfl⟩ := noKid_of_eq h; exact ⟨g12, hm_nk.2⟩
    · split at h
      · obtain ⟨rfl, rfl⟩ := noKid_of_eq h; exact ⟨g12, hm_nk.2⟩
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨rfl, rfl⟩ := noKid_of_eq h; exact ⟨g12, hm_nk.2⟩
  case Raise cl rs =>
    obtain ⟨⟨c, ar1, st1⟩, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, ar2, st2⟩, hs2, h⟩ := (bind_eq_ok _ _ _).mp h
    have g1 : Grows ar ar1 := (BeamcProofs.CertCheck.SubstState.substS R hs1).1.1.1
    have g2 : Grows ar1 ar2 := (BeamcProofs.CertCheck.SubstState.substS R hs2).1.1.1
    have g12 : Grows ar ar2 := ⟨g1.1.trans g2.1, fun e => g2.2 (g1.2 e)⟩
    have res : Grows ar ar2 ∧ (ar2.overflow = false → NoKid x ar2 ∧ ¬ StateNodeF st2 x) := by
      refine ⟨g12, fun ho2 => ?_⟩
      have ho1 : ar1.overflow = false := by cases h1 : ar1.overflow; rfl; rw [g2.2 h1] at ho2; cases ho2
      obtain ⟨_, r1⟩ := subst_noKid R hfr hnn nk nst he.1 hs1
      obtain ⟨nk1, nst1, -⟩ := r1 ho1
      obtain ⟨_, r2⟩ := subst_noKid R (prefix_getElem? g1.1 hfr) hnn nk1 nst1 he.2 hs2
      obtain ⟨nk2, nst2, -⟩ := r2 ho2
      exact ⟨nk2, nst2⟩
    split at h
    · change ok (none, ar2, st2) = ok (o, ar', st') at h
      obtain ⟨rfl, rfl⟩ := noKid_of_eq h; exact res
    · by_cases hr : r = ssa_sym.sym.NONE <;>
      · simp [hr] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact res
  case Unreachable =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := noKid_of_eq h
    exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ => ⟨nk, nst⟩⟩

/-- **A running walk iteration** (`Float`, `Stutter`, `Join`) preserves `NoKid x` and
`¬ StateNodeF st x` when the step's writes and fails flag never name `x`. -/
theorem iter_run_noKid (R : Reads) {x : Nat} {kf : U32}
    (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev}
    (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', true)))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (ho' : ar'.overflow = false)
    (ba : BeamcProofs.CertCheck.SubstState.Below (ar, st))
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hfails : stp.fails.val ≠ x)
    (hws : ∀ k (hk : k < stp.writes.val.length),
      stp.writes.val[k].val.val ≠ x ∧ ∀ an wd, stp.writes.val[k].loc = .Mem an wd → an.val ≠ x) :
    NoKid x ar' ∧ ¬ StateNodeF st' x := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · have e := Result.ok_injective h; simp at e
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨stp', hidx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  have hws' : ∀ k (hk : k < (alloc.vec.Vec.deref stp.writes).val.length),
      (alloc.vec.Vec.deref stp.writes).val[k].val.val ≠ x ∧
      ∀ an wd, (alloc.vec.Vec.deref stp.writes).val[k].loc = .Mem an wd → an.val ≠ x := by
    intro k hk; simpa [BeamcProofs.Ssa.deref_val] using hws k (by simpa [BeamcProofs.Ssa.deref_val] using hk)
  split at h
  case h_1 hk =>
    split at h
    · split at h
      · have e := Result.ok_injective h; simp at e
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp at e
      obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
      split at h
      · have e := Result.ok_injective h; simp at e
      have ss := (BeamcProofs.CertCheck.SubstState.substS R hs).1
      have hss_g : Grows ar ar1 := ss.1.1
      have hsub := subst_noKid R hfr hnn nk nst hfails hs
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        exact ⟨(hsub.2 ho').1, (hsub.2 ho').2.1⟩
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
        split at h
        · have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          obtain rfl : b = true := by assumption
          have ho1 : ar1.overflow = false :=
            BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw) ho'
          obtain ⟨nk1, nst1, -⟩ := hsub.2 ho1
          have ba1 : BeamcProofs.CertCheck.SubstState.Below (ar1, st1) := (ss.2 ba ho1).1
          exact (applyWrites_noKid R (prefix_getElem? hss_g.1 hfr) hnn ba1 nk1 nst1 hws' hw).2 ho'
        · have e := Result.ok_injective h; simp at e
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain rfl : b = true := by assumption
        exact (applyWrites_noKid R hfr hnn ba nk nst hws' hw).2 ho'
      · have e := Result.ok_injective h; simp at e
  case h_2 hk =>
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact (applyWrites_noKid R hfr hnn ba nk nst hws' hw).2 ho'
    · have e := Result.ok_injective h; simp at e
  case h_3 =>
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp at e
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · have e := Result.ok_injective h; simp at e
      obtain ⟨⟨b1, ar2, st2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if b1 = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
      split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h; simp at e
      · have e := Result.ok_injective h; simp at e
    · obtain ⟨⟨a, ar1, st1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp at e
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp at e
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h; simp at e
  case h_4 =>
    obtain ⟨⟨b, ar1, st1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = _ at h
    split at h <;> (have e := Result.ok_injective h; simp at e)
  case h_5 =>
    split at h
    · have e := Result.ok_injective h; simp at e
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp at e
    obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp at e
    obtain ⟨⟨ar2, st2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      (have e := Result.ok_injective h; simp at e)
  case h_6 hk =>
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact (applyWrites_noKid R hfr hnn ba nk nst hws' hw).2 ho'
    · have e := Result.ok_injective h; simp at e
  case h_7 =>
    obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp at e
    obtain ⟨⟨o1, ar1, st1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = _ at h
    split at h
    · have e := Result.ok_injective h; simp at e
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp at e
    have e := Result.ok_injective h; simp at e

/-- `finish_barrier` preserves `NoKid x` and `¬ StateNodeF st x` when `results`, `terms`,
memory-write addresses, `st.csr_homes`, and GC roots all avoid `x`. -/
theorem finishBarrier_noKid (R : Reads) {x : Nat} {kf : U32}
    {s : opt_verify.seg.Segment} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {step : U32}
    {results terms : Slice U32} {cur cur' : certcheck_mach.Cursor}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hcsr : ∀ q ∈ st.csr_homes.val, q.2.val ≠ x)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (hres : ∀ r ∈ results.val, r.val ≠ x)
    (htms : ∀ t ∈ terms.val, t.val ≠ x)
    (haddr : ∀ stp, s.steps.val[step.val]? = some stp →
      ∀ j (hj : j < stp.writes.val.length) a wd, stp.writes.val[j].loc = .Mem a wd → a.val ≠ x)
    (hroots : ∀ op imm args roots,
      (∃ stp, s.steps.val[step.val]? = some stp ∧ stp.kind = .Barrier op imm args roots) →
      ∀ a wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x)
    (sorted : ∀ stp c ar1 st1 ws, s.steps.val[step.val]? = some stp →
      certcheck_mach.barrier_gc_step ar st stp.kind ws = ok (some c, ar1, st1) →
        BeamcProofs.CertCheck.RegFile.Sorted st1.regs.val)
    (h : certcheck_mach.finish_barrier ar s st step results terms cur = ok (true, ar', st', cur')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x) := by
  obtain ⟨stp, ws, c, ar1, st1, st2, v, st3, hstp, hgb, ⟨Tnk, hTnk, hst2⟩, hv, wi, ⟨v1, hv1, rfl⟩, hlen_ws, hall, hmem⟩ :=
    BeamcProofs.CertCheck.FinishBarrier.finish_barrier_spec h sorted
  have hgb_both : Grows ar ar1 ∧ (ar1.overflow = false →
      NoKid x ar1 ∧ ¬ StateNodeF st1 x ∧ ∀ e ∈ c.val, e.1.val ≠ x ∧ e.2.2.val ≠ x) := by
    have col : (∀ op imm args roots, stp.kind = .Barrier op imm args roots →
          certcheck_mach.barrier_collects op = ok true) ∨
        ∀ op imm args roots, stp.kind = .Barrier op imm args roots →
          certcheck_mach.barrier_collects op = ok false := by
      have h' := hgb
      unfold certcheck_mach.barrier_gc_step at h'
      cases hk : stp.kind with
      | Barrier op imm args roots =>
        rw [hk] at h'
        obtain ⟨b, hb, -⟩ := (bind_eq_ok _ _ _).mp h'
        cases b
        · exact .inr fun _ _ _ _ e => by cases e; exact hb
        · exact .inl fun _ _ _ _ e => by cases e; exact hb
      | _ => exact .inl fun _ _ _ _ e => by cases e
    rcases col with hc | hc
    · obtain ⟨op, imm, args, roots, sv, hk, -, hgc⟩ :=
        BeamcProofs.CertCheck.FinishBarrierCollect.barrierGc_c hgb hc
      obtain ⟨hg, hok⟩ := gcBoundary_noKid (roots := alloc.vec.Vec.deref roots) R hfr hnn nk nst hcsr
        (fun a wd hm => hroots op imm args roots ⟨stp, hstp, hk⟩ a wd
          (by simpa [BeamcProofs.Ssa.deref_val] using hm)) hMv hgc
      exact ⟨hg, fun ho => by
        obtain ⟨nk1, nst1, hcar⟩ := hok ho
        exact ⟨nk1, nst1, hcar c rfl⟩⟩
    · obtain ⟨hsub, rfl, rfl⟩ := BeamcProofs.CertCheck.BarResPin.barrierGc_nc hgb hc
      exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, fun _ =>
        ⟨nk, nst, fun e he => ⟨fun he1 => nst (.inl (.inr (.inl ⟨e, hsub e he, .inl he1⟩))),
          fun he2 => nst (.inl (.inr (.inl ⟨e, hsub e he, .inr he2⟩)))⟩⟩⟩
  obtain ⟨ggb, rgbs⟩ := hgb_both
  have g12 : Grows ar ar' := ⟨ggb.1.trans wi.1.1, fun e => wi.1.2.1 (ggb.2 e)⟩
  refine ⟨g12, fun ho' => ?_⟩
  have ho1 : ar1.overflow = false :=
    BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨wi.1.1, wi.1.2.1⟩ ho'
  obtain ⟨nk1, nst1, hcb⟩ := rgbs ho1
  have nk' : NoKid x ar' := by
    intro idx nd hnd' ch hch
    by_cases hlt : idx < ar1.nodes.val.length
    · have hlen_w : (wArena ar1).length = ar1.nodes.val.length := by simp [wArena]
      have hltw : idx < (wArena ar1).length := hlen_w.symm ▸ hlt
      have hp := prefix_getElem? (wArena_prefix wi.1.1) (List.getElem?_eq_getElem hltw)
      rw [hp] at hnd'; injection hnd' with heq; subst heq
      exact nk1 idx _ (List.getElem?_eq_getElem hltw) ch hch
    · have hge : ar1.nodes.val.length ≤ idx := Nat.le_of_not_lt hlt
      have hlen_w : (wArena ar').length = ar'.nodes.val.length := by simp [wArena]
      have hlt' : idx < ar'.nodes.val.length := hlen_w ▸ (List.getElem?_eq_some_iff.mp hnd').1
      obtain ⟨k', hk'⟩ := wi.1.2.2 ho' idx hge ar'.nodes.val[idx] (List.getElem?_eq_getElem hlt')
      have hw' : (wArena ar')[idx]? = some (.Fresh k') := by
        rw [BeamcProofs.CertCheck.SegStep.wArena_plain (by rw [List.getElem?_eq_getElem hlt', hk'])
          (by simp [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf])]
        rfl
      rw [hw'] at hnd'; injection hnd' with heq; subst heq
      simp [BeamcProofs.CertCheck.EvalStable.kidsW] at hch
  have hlt1 : x < ar1.nodes.val.length :=
    (List.getElem?_eq_some_iff.mp (prefix_getElem? ggb.1 hfr)).1
  obtain ⟨ie, ve, -, -, est2⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
  refine ⟨nk', fun hs => ?_⟩
  rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
  · rcases wi.2.2.2.2 e.1.val e.2.val ⟨e, he, rfl, rfl⟩ with ⟨hr0, -⟩ | ⟨j', -, hj', -, hv'⟩
    · obtain ⟨e0, he0, -, hx0⟩ := hr0
      exact nst1 (.inl (.inl ⟨e0, by rw [est2] at he0; exact he0, hx0⟩))
    · rcases hv' with ⟨hne', hy'⟩ | ⟨-, hy'⟩
      · have hlt_stp : j' < stp.writes.val.length := hlen_ws ▸ hj'
        exact hres ws.val[j'].val ((hall j' hj' hlt_stp).2.2 hne') hy'.symm
      · rcases hy' with hle | hov
        · exact Nat.not_lt_of_ge hle hlt1
        · rw [ho'] at hov; cases hov
  · rw [hmem] at he
    rcases List.mem_append.mp he with hec | hem
    · rcases hx with h1 | h2
      · exact (hcb e hec).1 h1
      · exact (hcb e hec).2 h2
    · obtain ⟨j', hj', hl', hv'⟩ := BeamcProofs.CertCheck.FinishBarrier.mem_memWrites.mp hem
      have hlt_stp : j' < stp.writes.val.length := hlen_ws ▸ hj'
      rcases hx with h1 | h2
      · have hloc_stp : stp.writes.val[j'].loc = .Mem e.1 e.2.1 := by
          rw [← (hall j' hj' hlt_stp).1]; exact hl'
        exact haddr stp hstp j' hlt_stp e.1 e.2.1 hloc_stp h1
      · have hne' : ws.val[j'].val ≠ ssa_sym.sym.NONE := by
          intro hz; rw [hz] at hv'; exact hnn (by rw [← h2, ← hv'])
        exact hres ws.val[j'].val ((hall j' hj' hlt_stp).2.2 hne') (by rw [hv']; exact h2)
  · dsimp only at he
    have et : st3.tags = st1.tags := by rw [congrArg certcheck_mach.MState.tags wi.2.1, est2]
    rw [et] at he; exact nst1 (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
  · dsimp only at he
    rw [hv1] at he
    rcases wi.2.2.2.2 e.1.val e.2.val ⟨e, he, rfl, rfl⟩ with ⟨hr0, -⟩ | ⟨j', -, hj', -, hv'⟩
    · obtain ⟨e0, he0, -, hx0⟩ := hr0
      exact nst1 (.inl (.inl ⟨e0, by rw [est2] at he0; exact he0, hx0⟩))
    · rcases hv' with ⟨hne', hy'⟩ | ⟨-, hy'⟩
      · have hlt_stp : j' < stp.writes.val.length := hlen_ws ▸ hj'
        exact hres ws.val[j'].val ((hall j' hj' hlt_stp).2.2 hne') hy'.symm
      · rcases hy' with hle | hov
        · exact Nat.not_lt_of_ge hle hlt1
        · rw [ho'] at hov; cases hov
  · dsimp only at ht
    have etm : st3.terms = v := congrArg certcheck_mach.MState.terms wi.2.1
    rw [etm, hv] at ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · rw [est2] at ht1
      dsimp only at ht1
      rcases hTnk t ht1 with ht1 | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact nst1 (.inl (.inr (.inr (.inr (.inr ⟨t, ht1, rfl⟩)))))
      · exact nst1 (.inl (.inl ⟨e, he, rfl⟩))
      · exact nst1 (.inl (.inr (.inl ⟨e, he, .inr rfl⟩)))
    · exact htms t ht2 rfl
  · dsimp only at hne
    have ef : st3.flags = ssa_sym.sym.NONE := congrArg certcheck_mach.MState.flags wi.2.1
    exact hne ef

/-- An accepted `tgt_event` on a `.Barrier` preserves `NoKid x` and `¬ StateNodeF st x`
when `ps.bar_res` at `step` avoids `x` and the step's memory addresses/roots and `st.csr_homes` avoid `x`. -/
theorem tgtEvent_barrier_noKid (R : Reads) (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows) {x : Nat} {kf : U32}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (ho2 : ar2.overflow = false)
    (hsrt : BeamcProofs.CertCheck.RegFile.Sorted st.regs.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hcsr : ∀ q ∈ st.csr_homes.val, q.2.val ≠ x)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (hbr : ∀ e ∈ ps.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, t.val ≠ x)
    (haddr : ∀ stp, seg.steps.val[step.val]? = some stp →
      ∀ j (hj : j < stp.writes.val.length) a wd, stp.writes.val[j].loc = .Mem a wd → a.val ≠ x)
    (hroots : ∀ op' imm' args' roots,
      (∃ stp, seg.steps.val[step.val]? = some stp ∧ stp.kind = .Barrier op' imm' args' roots) →
      ∀ a wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x)
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    NoKid x ar2 ∧ ¬ StateNodeF st2 x := by
  obtain ⟨vals, ar1, res, terms, arB, stB, psMid, psAsp, ⟨hvals, hl1, htms_sub, hfb, -⟩, hpw0, hasp⟩ :=
    BeamcProofs.CertCheck.EventBarrier.barParts_of h
  obtain ⟨hpreB2, hovB2, ⟨_, _, _, hst2A⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  obtain ⟨st1, hfb, cs, rfl⟩ := hfb
  have gB2 : Grows arB ar2 := ⟨hpreB2, hovB2⟩
  have hfb_g : Grows ar1 arB := BeamcProofs.CertCheck.CutWalk.barGrows gcG _ _ _ _ _ _ _ _ _ _ hfb
  have hoB : arB.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gB2 ho2
  have ho1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hfb_g hoB
  have hfr1 : ar1.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? hl1.1 hfr
  have hx_lt : x < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hfr).1
  have nk1 : NoKid x ar1 := by
    intro idx nd hnd' ch hch
    by_cases hlt : idx < ar.nodes.val.length
    · have hlen_w : (wArena ar).length = ar.nodes.val.length := by simp [wArena]
      have hltw : idx < (wArena ar).length := hlen_w.symm ▸ hlt
      have hp := prefix_getElem? (wArena_prefix hl1.1) (List.getElem?_eq_getElem hltw)
      rw [hp] at hnd'; injection hnd' with heq; subst heq
      exact nk idx _ (List.getElem?_eq_getElem hltw) ch hch
    · have hge : ar.nodes.val.length ≤ idx := Nat.le_of_not_lt hlt
      have hlen_w : (wArena ar1).length = ar1.nodes.val.length := by simp [wArena]
      have hlt1 : idx < ar1.nodes.val.length := hlen_w ▸ (List.getElem?_eq_some_iff.mp hnd').1
      obtain ⟨k', hk'⟩ := hl1.2.2.1 ho1 idx ar1.nodes.val[idx] hge (List.getElem?_eq_getElem hlt1)
      have hw' : (wArena ar1)[idx]? = some (.Fresh k') := by
        rw [BeamcProofs.CertCheck.SegStep.wArena_plain (by rw [List.getElem?_eq_getElem hlt1, hk'])
          (by simp [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf])]
        rfl
      rw [hw'] at hnd'; injection hnd' with heq; subst heq
      simp [BeamcProofs.CertCheck.EvalStable.kidsW] at hch
  have hres : ∀ r ∈ (alloc.vec.Vec.deref res).val, r.val ≠ x := by
    intro r hr
    rw [BeamcProofs.Ssa.deref_val] at hr
    rcases hl1.2.2.2 r hr with hrv | hnew
    · rcases hvals with hemp | ⟨e, he, hstep, rfl⟩
      · rw [hemp] at hrv; cases hrv
      · exact hbr e he hstep r hrv
    · obtain ⟨hle, -⟩ := hnew ho1
      exact Nat.ne_of_gt (lt_of_lt_of_le hx_lt hle)
  have htms : ∀ t ∈ (alloc.vec.Vec.deref terms).val, t.val ≠ x :=
    fun t ht => hres t (htms_sub t ht)
  have hres_nk := (finishBarrier_noKid R hfr1 hnn nk1 nst hcsr hMv hres htms haddr hroots
    (fun stp c ar1' st1' ws _ hgb => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R hgb hsrt)
    hfb).2 hoB
  have hfrB : arB.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? (grows_trans ⟨hl1.1, hl1.2.1⟩ hfb_g).1 hfr
  exact apply_src_projs_noKid hfrB hres_nk.1 hres_nk.2 hpw0 ho2 hasp

private theorem apply_src_projs_noKid {x : Nat} {kf : U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {ps ps' : certcheck_mach.path_check.P} {at_ : U32}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hpw0 : ps.src_proj_words.val = [])
    (ho' : ar'.overflow = false)
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar', st', ps')) :
    NoKid x ar' ∧ ¬ StateNodeF st' x := by
  have hterm_ne : ∀ {a : Arena} {ts : Slice U32} {v w : U32},
      (∀ t ∈ ts.val, t.val ≠ x) →
      certcheck_mach.path_check.term_val_lookup a ts v = ok w → w.val ≠ x := by
    intro a ts v w hts hw
    unfold certcheck_mach.path_check.term_val_lookup certcheck_mach.path_check.term_val_lookup_loop at hw
    refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
      (fun r => r = ssa_sym.sym.NONE ∨ r ∈ ts.val) ?_ ?_ _ _ trivial hw |> fun h => ?_
    · rcases h with rfl | hm
      · exfalso
        have h1 := (List.getElem?_eq_some_iff.mp hfr).1
        exact absurd rfl (by omega)
      · exact hts w hm
    · intro i i' _ step
      unfold certcheck_mach.path_check.term_val_lookup_loop.body at step
      dsimp only at step
      split at step
      · peel_bind step as x1; peel_bind step as n; peel_bind step as b
        change (if b then _ else _) = ok (cont i') at step
        split at step
        · cases Result.ok_injective step
        · trivial
      · cases Result.ok_injective step
    · intro i r _ step
      unfold certcheck_mach.path_check.term_val_lookup_loop.body at step
      dsimp only at step
      split at step
      · peel_bind step as x1 with hx1; peel_bind step as n; peel_bind step as b
        change (if b then _ else _) = ok (done r) at step
        split at step
        · obtain ⟨rfl⟩ := ControlFlow.done.inj (Result.ok_injective step)
          right
          obtain ⟨hlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx1
          rw [hget]; exact List.getElem_mem hlt
        · cases Result.ok_injective step
      · obtain ⟨rfl⟩ := ControlFlow.done.inj (Result.ok_injective step); left; rfl
  have hpw_ne : ∀ {ws : Slice (U32 × U32)} {v w : U32},
      (∀ p ∈ ws.val, p.2.val ≠ x) →
      certcheck_mach.path_check.proj_word_lookup ws v = ok w → w.val ≠ x := by
    intro ws v w hws hw
    unfold certcheck_mach.path_check.proj_word_lookup certcheck_mach.path_check.proj_word_lookup_loop at hw
    refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
      (fun r => r = ssa_sym.sym.NONE ∨ ∃ p ∈ ws.val, p.2 = r) ?_ ?_ _ _ trivial hw |> fun h => ?_
    · rcases h with rfl | ⟨p, hp, rfl⟩
      · exfalso
        have h1 := (List.getElem?_eq_some_iff.mp hfr).1
        exact absurd rfl (by omega)
      · exact hws p hp
    · intro i i' _ step
      unfold certcheck_mach.path_check.proj_word_lookup_loop.body at step
      dsimp only at step
      split at step
      · peel_bind step as p; peel_bind step as b
        change (if b then _ else _) = ok (cont i') at step
        split at step
        · cases Result.ok_injective step
        · trivial
      · cases Result.ok_injective step
    · intro i r _ step
      unfold certcheck_mach.path_check.proj_word_lookup_loop.body at step
      dsimp only at step
      split at step
      · peel_bind step as p with hp; peel_bind step as b
        change (if b then _ else _) = ok (done r) at step
        split at step
        · obtain ⟨rfl⟩ := ControlFlow.done.inj (Result.ok_injective step)
          right
          obtain ⟨hlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
          exact ⟨p, by rw [hget]; exact List.getElem_mem hlt, rfl⟩
        · cases Result.ok_injective step
      · obtain ⟨rfl⟩ := ControlFlow.done.inj (Result.ok_injective step); left; rfl
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨a', s', w'⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  have hInv0 : (Grows ar ar ∧ (ar.overflow = false → NoKid x ar)) ∧
      ¬ StateNodeF st x ∧ (∀ p ∈ ps.src_proj_words.val, p.2.val ≠ x) :=
    ⟨⟨⟨List.prefix_refl _, id⟩, fun _ => nk⟩, nst, fun p hp => by rw [hpw0] at hp; cases hp⟩
  have hres := BeamcProofs.Opt.Escape.loop_success _
    (fun y => (Grows ar y.1 ∧ (y.1.overflow = false → NoKid x y.1)) ∧
      ¬ StateNodeF y.2.1 x ∧ (∀ p ∈ y.2.2.1.val, p.2.val ≠ x))
    (fun y => (Grows ar y.1 ∧ (y.1.overflow = false → NoKid x y.1)) ∧
      ¬ StateNodeF y.2.1 x ∧ (∀ p ∈ y.2.2.val, p.2.val ≠ x)) ?_ ?_ _ _ hInv0 hl
  · exact ⟨hres.1.2 ho', hres.2.1⟩
  · rintro ⟨a, s, ws, kl, i⟩ y ⟨⟨ga, hnk⟩, hns, hws⟩ step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as p; peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr; peel_bind step as i1
      ok_inj step; subst step
      split at hbr
      · peel_bind hbr as bk; peel_bind hbr as ⟨s2, w1⟩ with hw1
        have hw1_res : s2 = s ∧ (w1 = ssa_sym.sym.NONE ∨ w1.val ≠ x) := by
          split at hw1
          · ok_inj hw1; exact ⟨hw1.1.symm, .inl hw1.2.symm⟩
          · peel_bind hw1 as w_p with hwp
            split at hw1
            · peel_bind hw1 as w2 with hw2
              ok_inj hw1
              exact ⟨hw1.1.symm, .inr (hw1.2 ▸ hterm_ne (fun t ht => hns.1 t ht) hw2)⟩
            · ok_inj hw1
              exact ⟨hw1.1.symm, .inr (hw1.2 ▸ hpw_ne hws hwp)⟩
        obtain ⟨rfl, hw1_ne⟩ := hw1_res
        change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
        split at hbr
        · rename_i hne_b
          have hw_ne : w1.val ≠ x := by
            rcases hw1_ne with rfl | hne
            · simp at hne_b
            · exact hne
          peel_bind hbr as b1; peel_bind hbr as v3 with hv3
          peel_bind hbr as b2; peel_bind hbr as v4 with hv4
          peel_bind hbr as v5 with hv5
          peel_bind hbr as i1'
          peel_bind hbr as ⟨k, a2⟩ with himm
          peel_bind hbr as ⟨ad, a3⟩ with hadd
          peel_bind hbr as ⟨ll, a4⟩ with hint
          peel_bind hbr as v6 with hv6
          ok_inj hbr; obtain ⟨rfl, rfl, rfl, -⟩ := hbr
          have hfra : a.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? ga.1 hfr
          have gim : Grows a a2 := BeamcProofs.CertCheck.AddSound.imm_grows himm
          have gad : Grows a2 a3 :=
            let g := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
            ⟨g.1, g.2.1⟩
          have gin : Grows a3 a4 := BeamcProofs.CertCheck.AddSound.intern_grows hint
          have g04 : Grows a a4 := grows_trans gim (grows_trans gad gin)
          refine ⟨⟨grows_trans ga g04, fun ho4 => ?_⟩, ?_, ?_⟩
          · have ho3 := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gin ho4
            have ho2 := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gad ho3
            have ho0 := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gim ho2
            have nk0 := hnk ho0
            have nk2 := imm_noKid himm nk0
            have hk_ne : k.val ≠ x := by
              intro hkeq
              have hkc := BeamcProofs.CertCheck.AddSound.imm_node himm ho2
              rw [hkeq] at hkc
              rw [prefix_getElem? gim.1 hfra] at hkc; cases hkc
            have hfra2 : a2.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? gim.1 hfra
            obtain ⟨-, hnk3, had_ne⟩ := add_noKid hfra2 nk2 hw_ne hk_ne hadd
            have hnk3' := hnk3 ho3
            have had_ne' := had_ne ho3
            exact intern_noKid hint hnk3' (by
              simp [ofExtractedLeaf, decodeLeaf, ofExtracted, BeamcProofs.CertCheck.EvalStable.kidsW]
              exact had_ne')
          · have hv3_ne : ∀ t ∈ v3.val, t.val ≠ x := by
              split at hv3
              · ok_inj hv3; subst hv3; exact hns.1
              · rw [BeamcProofs.Ssa.push_ok _ _ _ hv3]; intro t ht
                rcases List.mem_append.mp ht with ht | ht
                · exact hns.1 t ht
                · simp at ht; rw [ht]; exact hw_ne
            have hv4_ne : ∀ t ∈ v4.val, t.val ≠ x := by
              split at hv4
              · ok_inj hv4; subst hv4; exact hns.2.1
              · rw [BeamcProofs.Ssa.push_ok _ _ _ hv4]; intro t ht
                rcases List.mem_append.mp ht with ht | ht
                · exact hns.2.1 t ht
                · simp at ht; rw [ht]; exact hw_ne
            have hv5_ne : ∀ t ∈ v5.val, t.val ≠ x := by
              split at hv5
              · peel_bind hv5 as i1_s
                split at hv5
                · rw [BeamcProofs.Ssa.push_ok _ _ _ hv5]; intro t ht
                  rcases List.mem_append.mp ht with ht | ht
                  · exact hns.2.2.1 t ht
                  · simp at ht; rw [ht]; exact hw_ne
                · ok_inj hv5; subst hv5; exact hns.2.2.1
              · ok_inj hv5; subst hv5; exact hns.2.2.1
            exact ⟨hv3_ne, hv4_ne, hv5_ne, hns.2.2.2⟩
          · rw [BeamcProofs.Ssa.push_ok _ _ _ hv6]
            intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact hws q hq
            · simp only [List.mem_singleton] at hq; rw [hq]
              intro hlx
              have hll := BeamcProofs.CertCheck.AddSound.intern_node hint ho4
              rw [hlx] at hll
              rw [prefix_getElem? g04.1 hfra] at hll; cases hll
        · peel_bind hbr as kl2; ok_inj hbr; obtain ⟨rfl, rfl, rfl, -⟩ := hbr
          exact ⟨⟨ga, hnk⟩, hns, hws⟩
      · ok_inj hbr; obtain ⟨rfl, rfl, rfl, -⟩ := hbr
        exact ⟨⟨ga, hnk⟩, hns, hws⟩
    · simp at step
  · rintro ⟨a, s, ws, kl, i⟩ y hI step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
    dsimp only at step
    split at step
    · peel_bind step as p; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as i1; simp at step
    · ok_inj step; subst step; exact hI

/-- An accepted `tgt_event` on any `Ev` preserves `NoKid x` and `¬ StateNodeF st x`
(only `.Barrier` modifies `ar` or `st`; all other events leave both unchanged). -/
theorem tgtEvent_noKid (R : Reads) (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows) {x : Nat} {kf : U32}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (ho2 : ar2.overflow = false)
    (hsrt : BeamcProofs.CertCheck.RegFile.Sorted st.regs.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hcsr : ∀ q ∈ st.csr_homes.val, q.2.val ≠ x)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (hbr : ∀ step op imm args, ev = .Barrier step op imm args →
      ∀ e ∈ ps.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, t.val ≠ x)
    (haddr : ∀ (step : U32) (stp : opt_verify.seg.SymStep), seg.steps.val[step.val]? = some stp →
      ∀ j (hj : j < stp.writes.val.length) (a : U32) wd, stp.writes.val[j].loc = .Mem a wd → a.val ≠ x)
    (hroots : ∀ (step : U32) op' imm' args' (roots : alloc.vec.Vec opt_verify.seg.Loc),
      (∃ (stp : opt_verify.seg.SymStep), seg.steps.val[step.val]? = some stp ∧ stp.kind = .Barrier op' imm' args' roots) →
      ∀ (a : U32) wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x)
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    NoKid x ar2 ∧ ¬ StateNodeF st2 x := by
  cases ev with
  | Barrier step op imm args =>
    exact tgtEvent_barrier_noKid R gcG hfr hnn ho2 hsrt nk nst hcsr hMv
      (hbr step op imm args rfl) (haddr step) (hroots step) h
  | Branch step cond taken =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -, -⟩ := e
    exact ⟨nk, nst⟩
  | Fails step fails failed =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h <;>
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, -, -⟩ := e
      exact ⟨nk, nst⟩
  | Gc _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    try simp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -, -⟩ := e
    exact ⟨nk, nst⟩
  | End _ _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -, -⟩ := e
    exact ⟨nk, nst⟩
  | Bad _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -, -⟩ := e
    exact ⟨nk, nst⟩

/-- `apply_gc` preserves `NoKid x` and `¬ StateNodeF st x`. -/
theorem applyGc_noKid (R : Reads) {x : Nat} {kf : U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {entered : Bool}
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hcsr : ∀ p ∈ st.csr_homes.val, p.2.val ≠ x)
    (hroots : ∀ a wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (h : certcheck_mach.apply_gc ar st roots kept room entered = ok (true, ar', st')) :
    Grows ar ar' ∧ (ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x) := by
  unfold certcheck_mach.apply_gc at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨saved, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨o, ar1, st1⟩, hgb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none => simp at h
    | some c =>
      obtain ⟨ggb, hok⟩ := gcBoundary_noKid R hfr hnn nk nst hcsr hroots hMv hgb
      obtain ⟨st2, hst2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨ie, ve, -, hve, est2⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
      split at h
      · split at h
        · obtain ⟨⟨i1, ar2, st3⟩, hrg, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl⟩ := e
          have hr_g : Grows ar1 ar2 := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hrg).1.1
          refine ⟨⟨ggb.1.trans hr_g.1, fun eo => hr_g.2 (ggb.2 eo)⟩, fun ho2 => ?_⟩
          have ho1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hr_g ho2
          obtain ⟨nk1, nst1, hcar⟩ := hok ho1
          have nst2' : ¬ StateNodeF ({ st2 with mem := c, mem_facts := alloc.vec.Vec.len c }) x := by
            rw [est2]
            intro hs
            rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
            · dsimp only at he; exact nst1 (.inl (.inl ⟨e, he, rfl⟩))
            · dsimp only at he; rcases hx with h1 | h2
              · exact (hcar c rfl e he).1 h1
              · exact (hcar c rfl e he).2 h2
            · dsimp only at he; exact nst1 (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
            · dsimp only at he; rw [hve] at he; exact nst1 (.inl (.inl ⟨e, he, rfl⟩))
            · dsimp only at ht; exact nst1 (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
            · dsimp only at hne; exact hne rfl
          obtain ⟨_, rrg⟩ := reg_get_noKid (prefix_getElem? ggb.1 hfr) nk1 nst2' hrg
          exact ⟨(rrg ho2).1, (rrg ho2).2.1⟩
        · have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl⟩ := e
          exact ⟨ggb, fun ho1 => by
            obtain ⟨nk1, nst1, hcar⟩ := hok ho1
            refine ⟨nk1, fun hs => ?_⟩
            rw [est2] at hs
            rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
            · dsimp only at he; exact nst1 (.inl (.inl ⟨e, he, rfl⟩))
            · dsimp only at he; rcases hx with h1 | h2
              · exact (hcar c rfl e he).1 h1
              · exact (hcar c rfl e he).2 h2
            · dsimp only at he; exact nst1 (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
            · dsimp only at he; rw [hve] at he; exact nst1 (.inl (.inl ⟨e, he, rfl⟩))
            · dsimp only at ht; exact nst1 (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
            · dsimp only at hne; exact hne rfl⟩
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        exact ⟨ggb, fun ho1 => by
          obtain ⟨nk1, nst1, hcar⟩ := hok ho1
          refine ⟨nk1, fun hs => ?_⟩
          rw [est2] at hs
          rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
          · dsimp only at he; exact nst1 (.inl (.inl ⟨e, he, rfl⟩))
          · dsimp only at he; rcases hx with h1 | h2
            · exact (hcar c rfl e he).1 h1
            · exact (hcar c rfl e he).2 h2
          · dsimp only at he; exact nst1 (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
          · dsimp only at he; rw [hve] at he; exact nst1 (.inl (.inl ⟨e, he, rfl⟩))
          · dsimp only at ht; exact nst1 (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
          · dsimp only at hne; exact hne rfl⟩
  · simp at h

/-- **Any walk iteration** (running or stopping with no non-`VALID` `Bad` code) preserves
`NoKid x` and `¬ StateNodeF st x` when the step avoids `x` and `st.csr_homes` avoids `x`. -/
theorem iter_noKid (R : Reads) (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows) {x : Nat} {kf : U32}
    (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev} {run' : Bool}
    (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (ho' : ar'.overflow = false)
    (ba : BeamcProofs.CertCheck.SubstState.Below (ar, st))
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (hcsr : ∀ q ∈ st.csr_homes.val, q.2.val ≠ x)
    (hMv : ∀ m ∈ st.moved.val, m.1.val ≤ st.epoch.val)
    (nobad : run' = false → ∀ k, ev' = .Bad k → k = opt_verify.VALID)
    (hfails : stp.fails.val ≠ x)
    (hws : ∀ k (hk : k < stp.writes.val.length),
      stp.writes.val[k].val.val ≠ x ∧ ∀ an wd, stp.writes.val[k].loc = .Mem an wd → an.val ≠ x)
    (hkind : match stp.kind with
      | .Branch cond _ _ => cond.val ≠ x
      | .Barrier _ _ args _ => ∀ u ∈ args.val, u.val ≠ x
      | .Gc _ roots _ _ => ∀ a wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x
      | _ => True)
    (hne_end : ∀ step e, ev' ≠ .End step e) :
    NoKid x ar' ∧ ¬ StateNodeF st' x := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
  split at h
  · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
  obtain ⟨stp', hidx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  have hws' : ∀ k (hk : k < (alloc.vec.Vec.deref stp.writes).val.length),
      (alloc.vec.Vec.deref stp.writes).val[k].val.val ≠ x ∧
      ∀ an wd, (alloc.vec.Vec.deref stp.writes).val[k].loc = .Mem an wd → an.val ≠ x := by
    intro k hk; simpa [BeamcProofs.Ssa.deref_val] using hws k (by simpa [BeamcProofs.Ssa.deref_val] using hk)
  split at h
  case h_1 hk =>
    split at h
    · split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
      obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
      have ss := (BeamcProofs.CertCheck.SubstState.substS R hs).1
      have hss_g : Grows ar ar1 := ss.1.1
      have hsub := subst_noKid R hfr hnn nk nst hfails hs
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        exact ⟨(hsub.2 ho').1, (hsub.2 ho').2.1⟩
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
        split at h
        · have e := Result.ok_injective h
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -, -, -⟩ := e
          obtain rfl : b = true := by assumption
          have ho1 : ar1.overflow = false :=
            BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw) ho'
          obtain ⟨nk1, nst1, -⟩ := hsub.2 ho1
          have ba1 : BeamcProofs.CertCheck.SubstState.Below (ar1, st1) := (ss.2 ba ho1).1
          exact (applyWrites_noKid R (prefix_getElem? hss_g.1 hfr) hnn ba1 nk1 nst1 hws' hw).2 ho'
        · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain rfl : b = true := by assumption
        exact (applyWrites_noKid R hfr hnn ba nk nst hws' hw).2 ho'
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
  case h_2 hk =>
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact (applyWrites_noKid R hfr hnn ba nk nst hws' hw).2 ho'
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
  case h_3 op imm args roots hk =>
    rw [hk] at hkind
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
      obtain ⟨⟨b1, ar2, st2⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if b1 = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
      split at h
      · obtain ⟨carry, hcarry, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨st3, hst3, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨st4, hst4, h⟩ := (bind_eq_ok _ _ _).mp h
        have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain rfl : b1 = true := by assumption
        have hres := resolveAll_noKid (xs := alloc.vec.Vec.deref args) R hfr hnn nk nst
          (fun u hu => hkind u (by simpa [BeamcProofs.Ssa.deref_val] using hu)) hr
        have ho1 : ar1.overflow = false :=
          BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Walk.applyWrites_grows R hw) ho'
        obtain ⟨nk1, nst1, -⟩ := hres.2 ho1
        have ss1 := BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hr
        have ba1 : BeamcProofs.CertCheck.SubstState.Below (ar1, st1) := (ss1.2 ba ho1).1
        obtain ⟨nk2, nst2⟩ := (applyWrites_noKid R (prefix_getElem? hres.1.1 hfr) hnn ba1 nk1 nst1 hws' hw).2 ho'
        obtain ⟨T', hT', hst3_s⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hst3
        obtain ⟨_, v, -, hv, hst4_eq⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst4
        refine ⟨nk2, fun hs => ?_⟩
        rw [hst4_eq, hst3_s] at hs
        rcases hs with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
        · dsimp only at he; exact nst2 (.inl (.inl ⟨e, he, rfl⟩))
        · dsimp only at he
          obtain ⟨k, hk, hke, -⟩ := BeamcProofs.CertCheck.BifCmpWalk.frameCarry_spec hcarry e he
          exact nst2 (.inl (.inr (.inl ⟨e, hke ▸ List.getElem_mem hk, hx⟩)))
        · dsimp only at he; exact nst2 (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
        · rw [hv, hst3_s] at he; dsimp only at he; exact nst2 (.inl (.inl ⟨e, he, rfl⟩))
        · dsimp only at ht
          rcases hT' t ht with ht1 | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
          · exact nst2 (.inl (.inr (.inr (.inr (.inr ⟨t, ht1, rfl⟩)))))
          · exact nst2 (.inl (.inl ⟨e, he, rfl⟩))
          · exact nst2 (.inl (.inr (.inl ⟨e, he, .inr rfl⟩)))
        · dsimp only at hne; exact hne rfl
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, opt_verify.VALID])
    · obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      have hres := resolveAll_noKid (xs := alloc.vec.Vec.deref args) R hfr hnn nk nst
        (fun u hu => hkind u (by simpa [BeamcProofs.Ssa.deref_val] using hu)) hr
      exact ⟨(hres.2 ho').1, (hres.2 ho').2.1⟩
  case h_4 k ro ke rm hk =>
    rw [hk] at hkind
    obtain ⟨⟨b, ar1, st1⟩, hgb, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      have hgc := applyGc_noKid R hfr hnn nk nst hcsr
        (fun a wd hm => hkind a wd (by simpa [BeamcProofs.Ssa.deref_val] using hm)) hMv hgb
      exact ⟨(hgc.2 ho').1, (hgc.2 ho').2⟩
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
  case h_5 cond th el hk =>
    rw [hk] at hkind
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
    obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨cc, ar1, st1⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if cc = ssa_sym.sym.NONE then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
    obtain ⟨⟨ar2, st2⟩, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    have fin : ar' = ar2 ∧ st' = st2 := by
      by_cases h80 : i8 = 0#u32 <;> simp only [h80, ↓reduceIte] at h <;>
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.1.symm⟩
    obtain ⟨rfl, rfl⟩ := fin
    have hsub := subst_noKid R hfr hnn nk nst hkind hs
    obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.LiveWalk.branchFacts_tags hb
    obtain ⟨nk1, nst1, hc1⟩ := hsub.2 ho'
    obtain ⟨-, nk2, nst2⟩ := branchFacts_noKid nk1 nst1 hc1 hb
    exact ⟨nk2, nst2⟩
  case h_6 hk =>
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact (applyWrites_noKid R hfr hnn ba nk nst hws' hw).2 ho'
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
  case h_7 hk =>
    obtain ⟨o, ho_ex, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
    obtain ⟨⟨o1, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    change (match o1 with | none => _ | some r => _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      exact absurd (nobad e.2.2.2.2.symm _ e.2.2.2.1.symm) (by simp [certcheck_mach.CM_ALIAS, certcheck_mach.CM_CHOICE, certcheck_mach.CM_SEGMENT, opt_verify.VALID])
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    exact absurd e.2.2.2.1.symm (hne_end _ _)

/-- `apply_src_projs` preserves `NoKid x` and `¬ StateNodeF st x` when `x` is a `Fresh` node in `ar`
not already in `st.terms` or `ps.src_proj_words`. -/
theorem apply_src_projs_noKid {x : Nat} {kf : U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {ps ps' : certcheck_mach.path_check.P} {at_ : U32}
    (h : certcheck_mach.path_check.apply_src_projs ar st ps at_ = ok (ar', st', ps'))
    (hfr : ar.nodes.val[x]? = some (.Fresh kf))
    (nk : NoKid x ar)
    (nst : ¬ StateNodeF st x)
    (ht : ∀ t ∈ st.terms.val, t.val ≠ x)
    (hw : ∀ q ∈ ps.src_proj_words.val, q.2.val ≠ x) :
    ar'.overflow = false → NoKid x ar' ∧ ¬ StateNodeF st' x := by
  intro ho'
  have heq_f : ∀ {s1 s2 : certcheck_mach.MState}
      (ts : alloc.vec.Vec U32) (tg : alloc.vec.Vec (U32 × U64)) (sz : alloc.vec.Vec (U32 × I64)),
      s2 = { s1 with terms := ts, tags := tg, sizes := sz } →
      (∀ t ∈ ts.val, t ∈ s1.terms.val ∨ t.val ≠ x) →
      (∀ e ∈ tg.val, e ∈ s1.tags.val ∨ e.1.val ≠ x) →
      ¬ StateNodeF s1 x → ¬ StateNodeF s2 x := by
    intro s1 s2 ts tg sz hs2 hts htg hns hx
    subst hs2
    apply hns
    rcases hx with h | h
    · left
      rcases h with h | h | ⟨e, he, hv⟩ | h | ⟨e, he, hv⟩
      · exact .inl h
      · exact .inr (.inl h)
      · rcases htg e he with h1 | hne
        · exact .inr (.inr (.inl ⟨e, h1, hv⟩))
        · exact absurd hv hne
      · exact .inr (.inr (.inr (.inl h)))
      · rcases hts e he with h1 | hne
        · exact .inr (.inr (.inr (.inr ⟨e, h1, hv⟩)))
        · exact absurd hv hne
    · exact .inr h
  unfold certcheck_mach.path_check.apply_src_projs at h
  obtain ⟨⟨a', s', w'⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  suffices Grows ar a' ∧ (a'.overflow = false →
      NoKid x a' ∧ ¬ StateNodeF s' x ∧
      (∀ t ∈ s'.terms.val, t.val ≠ x) ∧ (∀ q ∈ w'.val, q.2.val ≠ x)) by
    have := this.2 ho'; exact ⟨this.1, this.2.1⟩
  unfold certcheck_mach.path_check.apply_src_projs_loop at hl
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × alloc.vec.Vec (U32 × U32) × alloc.vec.Vec U32 × Usize) =>
      Grows ar y.1 ∧ (y.1.overflow = false →
        NoKid x y.1 ∧ ¬ StateNodeF y.2.1 x ∧
        (∀ t ∈ y.2.1.terms.val, t.val ≠ x) ∧ (∀ q ∈ y.2.2.1.val, q.2.val ≠ x)))
    (fun (r : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × alloc.vec.Vec (U32 × U32)) =>
      Grows ar r.1 ∧ (r.1.overflow = false →
        NoKid x r.1 ∧ ¬ StateNodeF r.2.1 x ∧
        (∀ t ∈ r.2.1.terms.val, t.val ≠ x) ∧ (∀ q ∈ r.2.2.1.val, q.2.val ≠ x)))
    ?_ ?_ (ar, st, ps.src_proj_words, alloc.vec.Vec.new U32, 0#usize) _
    ⟨⟨List.prefix_refl _, id⟩, fun _ => ⟨nk, nst, ht, hw⟩⟩ hl
  · rintro ⟨a, s, ws, kl, j⟩ ⟨a1, s1, ws1, kl1, j1⟩ ⟨gr, hinv⟩ step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a2, s2, ws2, kl2⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      split at hbr
      · obtain ⟨bk, -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        obtain ⟨⟨s0, w1⟩, hw1, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        have es0 : s0 = s := by
          split at hw1
          · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
          · obtain ⟨w, -, hw1⟩ := (bind_eq_ok _ _ _).mp hw1
            split at hw1
            · obtain ⟨w2, -, hw1⟩ := (bind_eq_ok _ _ _).mp hw1
              exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
        have hw1_src : w1 = ssa_sym.sym.NONE ∨
            (∃ q ∈ ws.val, q.2 = w1) ∨
            (w1 ∈ s.terms.val) := by
          split at hw1
          · exact .inl (Prod.mk.inj (Result.ok_injective hw1)).2.symm
          · obtain ⟨w, hpwl, hw1⟩ := (bind_eq_ok _ _ _).mp hw1
            split at hw1
            · rename_i hwn
              obtain ⟨w2, htvl, hw1⟩ := (bind_eq_ok _ _ _).mp hw1
              have e2 := (Prod.mk.inj (Result.ok_injective hw1)).2.symm
              rw [e2]
              by_cases h2 : w2 = ssa_sym.sym.NONE
              · exact .inl h2
              · exact .inr (.inr (by
                  have htv := BeamcProofs.CertCheck.ApplySrcProjs.term_val_lookup_mem htvl h2
                  rw [BeamcProofs.Ssa.deref_val] at htv
                  exact htv.1))
            · rename_i hwn
              have e2 := (Prod.mk.inj (Result.ok_injective hw1)).2.symm
              rw [e2]
              exact .inr (.inl ⟨(p.obj, w), by
                have hpv := BeamcProofs.CertCheck.ApplySrcProjs.proj_word_lookup_mem hpwl hwn
                rw [BeamcProofs.Ssa.deref_val] at hpv
                exact hpv, rfl⟩)
        change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a2, s2, ws2, kl2) at hbr
        split at hbr
        · rename_i hneB
          have hne : w1 ≠ ssa_sym.sym.NONE := by simpa using hneB
          obtain ⟨b', -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨v3, hv3, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨b1', -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨v4, hv4, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨v5, hv5, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨i1', -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨k, a3⟩, himm, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨ad, a4⟩, hadd, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨⟨l, a5⟩, hint, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨v6, hv6, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
          have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
          have g2 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
          have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
          have g13 : Grows a a5 := ⟨g1.1.trans (g2.1.trans g3.1), fun h => g3.2 (g2.2.1 (g1.2 h))⟩
          refine ⟨⟨gr.1.trans g13.1, fun h => g13.2 (gr.2 h)⟩, fun ho5 => ?_⟩
          have ha_o : a.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g13 ho5
          have ha3_o : a3.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows ⟨g2.1.trans g3.1, fun h => g3.2 (g2.2.1 h)⟩ ho5
          have ha4_o : a4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g3 ho5
          obtain ⟨nka, nsta, hta, hwa⟩ := hinv ha_o
          have hfra : a.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? gr.1 hfr
          have hw1_ne : w1.val ≠ x := by
            rcases hw1_src with rfl | ⟨q, hq, rfl⟩ | hm
            · exact absurd rfl hne
            · exact hwa q hq
            · exact hta w1 hm
          have nka3 := imm_noKid himm nka
          have hkne : k.val ≠ x := imm_ne_fresh himm ha3_o hfra
          have hfra3 : a3.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? g1.1 hfra
          obtain ⟨-, hnka4, hadne⟩ := add_noKid hfra3 nka3 hw1_ne hkne hadd
          have nka4 := hnka4 ha4_o
          have hfra4 : a4.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? (g1.1.trans g2.1) hfra
          have hlne : l.val ≠ x := intern_ne_fresh hint ho5 hfra4 (by intro _ hc; cases hc)
          have nka5 := intern_noKid hint nka4 (by
            intro ch hch
            simp [ofExtractedLeaf, decodeLeaf, BeamcProofs.SsaSym.W.ofExtracted, kidsW] at hch
            subst hch; exact hadne ha4_o)
          have hv3_sub : ∀ t ∈ v3.val, t ∈ s.terms.val ∨ t = w1 := by
            intro t ht
            split at hv3
            · rw [es0] at hv3; exact .inl (by rw [← Result.ok_injective hv3] at ht; exact ht)
            · have hpv3 := BeamcProofs.Ssa.push_ok _ _ _ hv3
              rw [es0] at hpv3; rw [hpv3] at ht
              rcases List.mem_append.mp ht with h1 | h2
              · exact .inl h1
              · exact .inr (by simpa using h2)
          have hv4_sub : ∀ e ∈ v4.val, e ∈ s.tags.val ∨ e.1 = w1 := by
            intro e he
            split at hv4
            · rw [es0] at hv4; exact .inl (by rw [← Result.ok_injective hv4] at he; exact he)
            · have hpv4 := BeamcProofs.Ssa.push_ok _ _ _ hv4
              rw [es0] at hpv4; rw [hpv4] at he
              rcases List.mem_append.mp he with h1 | h2
              · exact .inl h1
              · exact .inr (by simp only [List.mem_singleton] at h2; rw [h2])
          have hv6_eq : v6.val = ws.val ++ [(p.dst, l)] := BeamcProofs.Ssa.push_ok _ _ _ hv6
          refine ⟨nka5,
            heq_f v3 v4 v5 (by rw [es0])
              (fun t ht => (hv3_sub t ht).imp id (fun h => by rw [h]; exact hw1_ne))
              (fun e he => (hv4_sub e he).imp id (fun h => by rw [h]; exact hw1_ne))
              nsta,
            fun t ht => (hv3_sub t ht).elim (hta t) (fun h => by rw [h]; exact hw1_ne),
            fun q hq => by
              rw [hv6_eq] at hq
              rcases List.mem_append.mp hq with h1 | h2
              · exact hwa q h1
              · simp only [List.mem_singleton] at h2; subst h2; exact hlne⟩
        · obtain ⟨kl', -, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          have e2 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e2; rw [es0]
          exact ⟨gr, hinv⟩
      · have e2 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
        exact ⟨gr, hinv⟩
    · simp at step
  · rintro ⟨a, s, ws, kl, j⟩ ⟨a1, s1, ws1⟩ ⟨gr, hinv⟩ step
    unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
    split at step
    · obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a2, s2, ws2, kl2⟩, hbr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨gr, hinv⟩

/-- `NoKid x` and `¬ StateNodeF st x` are preserved along an entire `WalkRun` whose final arena
does not overflow, given segment avoidance, state `Below`/`Sorted`/`csr_homes` along the walk, and
that no barrier event processed along the run reads `x` from `bar_res`. -/
theorem walkRun_noKid (R : Reads) (gcG : BeamcProofs.CertCheck.CutWalk.GcGrows) {x : Nat} {kf : U32}
    {s : opt_verify.seg.Segment} {choices : Slice U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (w : BeamcProofs.CertCheck.CutWalk.WalkRun s choices x0 ps0 n y ps)
    (hy : y.2.2.2.2 = true ∨ ((∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) ∧ ∀ stp e, y.2.2.2.1 ≠ .End stp e))
    (ho : y.1.overflow = false)
    (hfr0 : x0.1.nodes.val[x]? = some (.Fresh kf))
    (hnn : x ≠ ssa_sym.sym.NONE.val)
    (nk0 : NoKid x x0.1)
    (nst0 : ¬ StateNodeF x0.2.1 x)
    (hba : ∀ m z psz, BeamcProofs.CertCheck.CutWalk.WalkRun s choices x0 ps0 m z psz →
      BeamcProofs.CertCheck.Walk.Grow (z.1, z.2.1) (y.1, y.2.1) →
      z.2.2.2.2 = true → z.1.overflow = false →
      BeamcProofs.CertCheck.SubstState.Below (z.1, z.2.1))
    (hsrt : ∀ m z psz, BeamcProofs.CertCheck.CutWalk.WalkRun s choices x0 ps0 m z psz →
      BeamcProofs.CertCheck.Walk.Grow (z.1, z.2.1) (y.1, y.2.1) →
      (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
      z.1.overflow = false → BeamcProofs.CertCheck.RegFile.Sorted z.2.1.regs.val)
    (hcsr : ∀ m z psz, BeamcProofs.CertCheck.CutWalk.WalkRun s choices x0 ps0 m z psz →
      (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
      ∀ q ∈ z.2.1.csr_homes.val, q.2.val ≠ x)
    (hMv : ∀ m z psz, BeamcProofs.CertCheck.CutWalk.WalkRun s choices x0 ps0 m z psz →
      (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
      ∀ mv ∈ z.2.1.moved.val, mv.1.val ≤ z.2.1.epoch.val)
    (hseg : ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
      stp.fails.val ≠ x ∧
      (∀ k (hk : k < stp.writes.val.length),
        stp.writes.val[k].val.val ≠ x ∧ ∀ an wd, stp.writes.val[k].loc = .Mem an wd → an.val ≠ x) ∧
      (match stp.kind with
        | .Branch cond _ _ => cond.val ≠ x
        | .Barrier _ _ args _ => ∀ u ∈ args.val, u.val ≠ x
        | .Gc _ roots _ _ => ∀ a wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x
        | _ => True) ∧
      (∀ op imm args (roots : alloc.vec.Vec opt_verify.seg.Loc),
        stp.kind = .Barrier op imm args roots →
        ∀ (a : U32) wd, opt_verify.seg.Loc.Mem a wd ∈ roots.val → a.val ≠ x))
    (hbr : ∀ m ar st cur step op imm args psz ar2 st2 ps1 cur2,
      BeamcProofs.CertCheck.CutWalk.WalkRun s choices x0 ps0 m
        (ar, st, cur, .Barrier step op imm args, false) psz →
      certcheck_mach.path_check.tgt_event ar s st psz cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2) →
      (∀ b ∈ ps1.bars.val, b ∈ ps.bars.val) →
      ∀ e ∈ psz.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, t.val ≠ x) :
    NoKid x y.1 ∧ ¬ StateNodeF y.2.1 x := by
  induction w with
  | refl => exact ⟨nk0, nst0⟩
  | @iter m y0 z psz hw hi ih =>
    have hrun0 : y0.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have hgz : BeamcProofs.CertCheck.Walk.Grow (y0.1, y0.2.1) (z.1, z.2.1) := by
      rcases y0 with ⟨ar, st, cur, ev, run⟩
      rcases z with ⟨ar', st', cur', ev', run'⟩
      simp only at hrun0
      subst hrun0
      unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
      rcases hs : s.steps.val[cur.step.val]? with _ | stp
      · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
        exact ⟨List.prefix_refl _, id⟩
      · exact BeamcProofs.CertCheck.Walk.iter_grows_v R s choices stp hi hs
          (fun hf k hk => by
            rcases hy with hy | ⟨hy, -⟩
            · simp only at hy; rw [hy] at hf; cases hf
            · exact hy k hk)
          (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
    have ho0 : y0.1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hgz ho
    obtain ⟨nky, nsty⟩ := ih (.inl hrun0) ho0
      (fun m' z' psz' hw' hgr' => hba m' z' psz' hw' (BeamcProofs.CertCheck.Walk.grow_trans hgr' hgz))
      (fun m' z' psz' hw' hgr' => hsrt m' z' psz' hw' (BeamcProofs.CertCheck.Walk.grow_trans hgr' hgz))
      hbr
    have g0 : BeamcProofs.CertCheck.Walk.Grow (x0.1, x0.2.1) (y0.1, y0.2.1) :=
      BeamcProofs.CertCheck.CutWalk.walkRun_grow R gcG (BeamcProofs.CertCheck.CutWalk.barGrows gcG) hw (.inl hrun0)
    have hfr_y : y0.1.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? g0.1 hfr0
    rcases y0 with ⟨ar, st, cur, ev, run⟩
    rcases z with ⟨ar', st', cur', ev', run'⟩
    simp only at hrun0
    subst hrun0
    rcases hy with hrun' | ⟨hbad', hne_end⟩
    · simp only at hrun'
      subst hrun'
      unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
      rcases hs : s.steps.val[cur.step.val]? with _ | stp
      · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
        exact ⟨nky, nsty⟩
      · obtain ⟨hfails, hws, -⟩ := hseg cur.step.val stp hs
        exact iter_run_noKid R s choices stp hi hs hfr_y hnn ho (hba m _ psz hw hgz rfl ho0) nky nsty hfails hws
    · unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
      rcases hs : s.steps.val[cur.step.val]? with _ | stp
      · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs
        exact ⟨nky, nsty⟩
      · obtain ⟨hfails, hws, hkind, -⟩ := hseg cur.step.val stp hs
        exact iter_noKid R gcG s choices stp hi hs hfr_y hnn ho (hba m _ psz hw hgz rfl ho0) nky nsty
          (hcsr m _ psz hw (.inl rfl)) (hMv m _ psz hw (.inl rfl)) (fun _ k hk => hbad' k hk) hfails hws hkind hne_end
  | @event m ar st cur ev psz ar2 st2 ps1 cur2 hw ht ih =>
    have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk; subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      have e := Result.ok_injective ht
      simp only [Prod.mk.injEq] at e
      exact e.1.1
    have hne_end : ∀ stp e, ev ≠ .End stp e := by
      intro stp e hk; subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      simp only at ht
      have e := Result.ok_injective ht
      simp only [Prod.mk.injEq] at e
      cases e.1.2
    have hge : BeamcProofs.CertCheck.Walk.Grow (ar, st) (ar2, st2) :=
      BeamcProofs.CertCheck.CutWalk.tgt_event_grow (BeamcProofs.CertCheck.CutWalk.barGrows gcG) ht
    have ho0 : ar.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows hge ho
    obtain ⟨nky, nsty⟩ := ih (.inr ⟨hb, hne_end⟩) ho0
      (fun m' z' psz' hw' hgr' => hba m' z' psz' hw' (BeamcProofs.CertCheck.Walk.grow_trans hgr' hge))
      (fun m' z' psz' hw' hgr' => hsrt m' z' psz' hw' (BeamcProofs.CertCheck.Walk.grow_trans hgr' hge))
      (fun m' ar' st' cur' step' op' imm' args' psz' ar2' st2' ps1' cur2' hw' ht' hbu' =>
        hbr m' ar' st' cur' step' op' imm' args' psz' ar2' st2' ps1' cur2' hw' ht'
          (fun b hb' => BeamcProofs.CertCheck.RetWord.tgtEvent_barsUp ht b (hbu' b hb')))
    have g0 : BeamcProofs.CertCheck.Walk.Grow (x0.1, x0.2.1) (ar, st) :=
      BeamcProofs.CertCheck.CutWalk.walkRun_grow R gcG (BeamcProofs.CertCheck.CutWalk.barGrows gcG) hw (.inr hb)
    have hfr_y : ar.nodes.val[x]? = some (.Fresh kf) := prefix_getElem? g0.1 hfr0
    exact tgtEvent_noKid R gcG hfr_y hnn ho (hsrt m _ psz hw hge (.inr hb) ho0) nky nsty
      (hcsr m _ psz hw (.inr hb)) (hMv m _ psz hw (.inr hb))
      (fun step op imm args hev => hbr m ar st cur step op imm args psz ar2 st2 ps1 cur2 (hev ▸ hw) (hev ▸ ht) (fun _ hb' => hb'))
      (fun step stp hstp => fun j hj a wd hl => ((hseg step.val stp hstp).2.1 j hj).2 a wd hl)
      (fun step op' imm' args' roots ⟨stp, hstp, hk⟩ a wd hm =>
        (hseg step.val stp hstp).2.2.2 op' imm' args' roots hk a wd hm)
      ht

end BeamcProofs.CertCheck.PendFresh
