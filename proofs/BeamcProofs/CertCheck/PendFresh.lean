import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.CertCheck.PairedVal
import BeamcProofs.CertCheck.LiveWalk
import BeamcProofs.CertCheck.CutInv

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
    peel_bind h as send
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; exact OnlyLeavesAdded.refl ar
    · peel_bind h as o1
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
              simp only [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW, List.mem_cons,
                List.not_mem_nil, or_false] at hch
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
            refine ⟨BeamcProofs.CertCheck.AddSound.imm_grows himm, ?_, ?_⟩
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
            simp only [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW, List.mem_cons,
              List.not_mem_nil, or_false] at hch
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
    (BeamcProofs.CertCheck.AddReach.cancel_allP (P := fun u => u.val ≠ x) ht1 hp) hlive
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
  · have ho2 : self2.overflow = true := by
      have g3 := (BeamcProofs.CertCheck.AddReach.fold3_reach
        (C := fun _ => True) (G := fun _ _ => True)
        ⟨fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
        (fun _ _ _ _ _ _ => trivial) (.inl rfl) hf3).1
      exact g3.2 ho1
    have ho' : ar'.overflow = true := by
      split at h
      · obtain ⟨⟨acc2, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; obtain ⟨-, rfl, -⟩ := h
        exact (BeamcProofs.CertCheck.AddSound.imm_grows himm).2 ho2
      · split at h
        · ok_inj h; obtain ⟨-, rfl, -⟩ := h; exact ho2
        · obtain ⟨⟨c, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨acc2, self4⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
          ok_inj h; obtain ⟨-, rfl, -⟩ := h
          exact (BeamcProofs.CertCheck.AddSound.intern_grows hint).2
            ((BeamcProofs.CertCheck.AddSound.imm_grows himm).2 ho2)
    have g3 := (BeamcProofs.CertCheck.AddReach.fold3_reach
      (C := fun _ => True) (G := fun _ _ => True)
      ⟨fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
      (fun _ _ _ _ _ _ => trivial) (.inl rfl) hf3).1
    have gf : Grows self2 ar' := by
      split at h
      · obtain ⟨⟨acc2, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; obtain ⟨-, rfl, -⟩ := h
        exact BeamcProofs.CertCheck.AddSound.imm_grows himm
      · split at h
        · ok_inj h; obtain ⟨-, rfl, -⟩ := h; exact BeamcProofs.CertCheck.AddSound.grows_refl _
        · obtain ⟨⟨c, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨acc2, self4⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
          ok_inj h; obtain ⟨-, rfl, -⟩ := h
          have gi := BeamcProofs.CertCheck.AddSound.imm_grows himm
          have gn := BeamcProofs.CertCheck.AddSound.intern_grows hint
          exact ⟨gi.1.trans gn.1, fun e => gn.2 (gi.2 e)⟩
    exact ⟨⟨(g2.1.trans g3.1).trans gf.1, fun e => gf.2 (g3.2 (g2.2 e))⟩,
      fun ho => by rw [ho'] at ho; cases ho,
      fun ho => by rw [ho'] at ho; cases ho⟩
  · have hno1 : self1.overflow = false := by cases h1 : self1.overflow <;> simp_all
    obtain ⟨g3, nk3, a3⟩ := fold3_noKid (prefix_getElem? g2.1 hfr) (nk2 hno1) hm (a2 hno1) hf3
    have g23 : Grows ar self2 := ⟨g2.1.trans g3.1, fun e => g3.2 (g2.2 e)⟩
    split at h
    · obtain ⟨⟨acc2, self3⟩, himm, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      have gi := BeamcProofs.CertCheck.AddSound.imm_grows himm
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
        have gi := BeamcProofs.CertCheck.AddSound.imm_grows himm
        have gn := BeamcProofs.CertCheck.AddSound.intern_grows hint
        refine ⟨⟨(g23.1.trans gi.1).trans gn.1, fun e => gn.2 (gi.2 (g23.2 e))⟩, ?_, ?_⟩
        · intro ho
          have hself3 := BeamcProofs.CertCheck.ArenaOk.intern_overflow hint ho
          have hself2 := BeamcProofs.CertCheck.ArenaOk.intern_overflow himm hself3
          exact intern_noKid hint (imm_noKid himm (nk3 hself2)) (by
            intro ch hch
            simp only [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW, List.mem_cons,
              List.not_mem_nil, or_false] at hch
            rcases hch with rfl | rfl
            · exact (a3 hself2).resolve_left hn
            · exact imm_ne_fresh himm hself3 (prefix_getElem? g23.1 hfr))
        · intro ho
          exact intern_ne_fresh hint ho (prefix_getElem? (g23.1.trans gi.1) hfr) (by intro k h; cases h)

end BeamcProofs.CertCheck.PendFresh
