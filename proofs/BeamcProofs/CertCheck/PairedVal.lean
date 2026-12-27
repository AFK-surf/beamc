import BeamcProofs.CertCheck.CutStartOb
import BeamcProofs.CertCheck.LoopSamples
import BeamcProofs.CertCheck.ArenaOk

/-! # Paired results are fresh `Val` leaves (CUT-PAIR-STALE, `paired_results`)

`paired_results` seeds its `seen` set with the values the start contract names (`start_named` of
`readable`) and interns `Val(dst)` only for a `dst` not yet seen. So on an accepted path every
paired result is a `Val k` leaf of the arena after it, with `k` no value the start contract names
(`readable[k]` is not `true`). Used by `pendFree_start` (`pf0`), BAR-RES-NEW and ResVal's start. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.PairedVal

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows)

private theorem grows_tr {a b c : BeamcCore.Opt.ssa_sym.sym.Arena} (h1 : Grows a b)
    (h2 : Grows b c) : Grows a c := ⟨h1.1.trans h2.1, fun e => h2.2 (h1.2 e)⟩

private theorem usize_succ {a b : Usize} (h : a + 1#usize = ok b) : b.val = a.val + 1 := by
  have := UScalar.add_equiv a 1#usize
  rw [h] at this; simp at this; omega

/-- `t` is a `Val k` leaf of `ar` with `k` not in `seen0`, or a new `Fresh` node (`t ≥ n0`), or `ar` overflowed. -/
def FreshVal (seen0 : List Std.U32) (n0 : Nat) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (t : Std.U32) : Prop :=
  ar.overflow = true ∨ (∃ k, ar.nodes.val[t.val]? = some (.Val k) ∧ k ∉ seen0) ∨
    ∃ j, ar.nodes.val[t.val]? = some (.Fresh j) ∧ n0 ≤ t.val

theorem FreshVal.mono {seen0 : List Std.U32} {n0 : Nat} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {t : Std.U32} (g : Grows ar ar') (h : FreshVal seen0 n0 ar t) : FreshVal seen0 n0 ar' t := by
  rcases h with h | ⟨k, hk, hn⟩ | ⟨j, hj, hge⟩
  · exact .inl (g.2 h)
  · exact .inr (.inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hk, hn⟩)
  · exact .inr (.inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hj, hge⟩)

theorem FreshVal.le_mono {seen0 : List Std.U32} {n0 n1 : Nat} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {t : Std.U32} (hle : n0 ≤ n1) (h : FreshVal seen0 n1 ar t) : FreshVal seen0 n0 ar t := by
  rcases h with h | h | ⟨j, hj, hge⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨j, hj, Nat.le_trans hle hge⟩)

/-- `contains_u32` answering `false`: `x` is not in `xs`. -/
theorem contains_u32_false {xs : Slice Std.U32} {x : Std.U32}
    (h : certcheck_mach.path_check.contains_u32 xs x = ok false) : x ∉ xs.val := by
  unfold certcheck_mach.path_check.contains_u32 certcheck_mach.path_check.contains_u32_loop at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (p : Bool × Std.Usize) => certcheck_mach.path_check.contains_u32_loop.body xs x p.1 p.2)
    (fun p => p.1 = false → ∀ j, j < p.2.val → xs.val[j]? ≠ some x)
    (fun b => b = false → x ∉ xs.val) ?_ ?_ (false, 0#usize) false
    (by intro _ j hj; simp at hj) h
  · exact post rfl
  · rintro ⟨found, i⟩ ⟨found', i'⟩ inv step
    unfold certcheck_mach.path_check.contains_u32_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · split at step
      · simp at step
      · rename_i hf
        have hf' : found = false := by simpa using hf
        obtain ⟨v, hv, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨hlt, rfl⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hv
        obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl⟩ := step
        have e3 := usize_succ hi3
        intro hne j hj
        rw [e3] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact inv hf' j hj
        · rw [List.getElem?_eq_getElem hlt]
          intro heq
          simp only [Option.some.injEq] at heq
          simp [heq] at hne
    · simp at step
  · rintro ⟨found, i⟩ b inv step
    unfold certcheck_mach.path_check.contains_u32_loop.body at step
    dsimp only at step inv
    split at step
    · rename_i hlt
      split at step
      · rename_i hf
        simp only [Result.ok.injEq, ControlFlow.done.injEq] at step
        subst step
        intro hb; rw [hb] at hf; cases hf
      · obtain ⟨v, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp at step
    · rename_i hge
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at step
      subst step
      intro hb hx
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
      have hge' : ¬ i.val < xs.val.length := by simpa [Slice.len] using hge
      have hj' : j < i.val := by omega
      exact inv hb j hj' (by rw [List.getElem?_eq_getElem hj, hjx])

/-- `start_named` lists every value `readable` marks. -/
theorem start_named_mem {rd : Slice Bool} {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.start_named rd = ok out) :
    ∀ k : Std.U32, rd.val[k.val]? = some true → k ∈ out.val := by
  unfold certcheck_mach.path_check.start_named certcheck_mach.path_check.start_named_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (p : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.start_named_loop.body rd p.1 p.2)
    (fun p => ∀ k : Std.U32, k.val < p.2.val → rd.val[k.val]? = some true → k ∈ p.1.val)
    (fun o => ∀ k : Std.U32, rd.val[k.val]? = some true → k ∈ o.val) ?_ ?_ _ _
    (by intro k hk; simp at hk) h
  · rintro ⟨o, u⟩ ⟨o', u'⟩ inv step
    unfold certcheck_mach.path_check.start_named_loop.body at step
    dsimp only at step inv ⊢
    split at step
    · obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨hlt, rfl⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hb
      obtain ⟨o1, ho1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨u1, hu1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      have e1 := usize_succ hu1
      -- `o` stays inside `o1`
      have sub : ∀ k, k ∈ o.val → k ∈ o1.val := by
        intro k hk
        split at ho1
        · obtain ⟨i1, -, ho1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
          rw [BeamcProofs.Ssa.push_ok _ _ _ ho1]
          exact List.mem_append_left _ hk
        · rw [← Result.ok_injective ho1]; exact hk
      intro k hk hr
      rw [e1] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · exact sub k (inv k hk hr)
      · rw [hk, List.getElem?_eq_getElem hlt] at hr
        simp only [Option.some.injEq] at hr
        split at ho1
        · obtain ⟨i1, hi1, ho1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
          rw [BeamcProofs.Ssa.push_ok _ _ _ ho1]
          have hb32 : u.val < 2 ^ 32 := by scalar_tac
          have ei : i1.val = u.val := by
            have e := Result.ok_injective hi1
            rw [← e]
            exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
          have : i1 = k := UScalar.eq_of_val_eq (by omega)
          subst this
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · rename_i hfalse; exact absurd hr hfalse
    · simp at step
  · rintro ⟨o, u⟩ o' inv step
    unfold certcheck_mach.path_check.start_named_loop.body at step
    dsimp only at step inv
    split at step
    · obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨u1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      simp at step
    · rename_i hge
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at step
      subst step
      intro k hr
      have hk : k.val < rd.val.length := (List.getElem?_eq_some_iff.mp hr).1
      have hge' : ¬ u.val < rd.val.length := by simpa [Slice.len] using hge
      exact inv k (by omega) hr

set_option maxHeartbeats 2000000 in
/-- **`pair_results`' loop**: each result it pushes is a fresh `Val` leaf (its `dst` was not in
`seen`, which contains `seen0`). -/
theorem pair_results_loop_fresh {seen0 : List Std.U32} {n0 : Nat} {defs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seen vs : alloc.vec.Vec Std.U32} {dup : Bool}
    {d : Std.Usize} {r}
    (h : certcheck_mach.path_check.pair_results_loop ar seen defs vs dup d = ok r)
    (hs : ∀ u ∈ seen0, u ∈ seen.val) (hv : ∀ t ∈ vs.val, FreshVal seen0 n0 ar t) :
    Grows ar r.1 ∧ (∀ u ∈ seen0, u ∈ r.2.1.val) ∧ ∀ t ∈ r.2.2.1.val, FreshVal seen0 n0 r.1 t := by
  unfold certcheck_mach.path_check.pair_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => Grows ar x.1 ∧ (∀ u ∈ seen0, u ∈ x.2.1.val) ∧ ∀ t ∈ x.2.2.1.val, FreshVal seen0 n0 x.1 t)
    (fun y => Grows ar y.1 ∧ (∀ u ∈ seen0, u ∈ y.2.1.val) ∧ ∀ t ∈ y.2.2.1.val, FreshVal seen0 n0 y.1 t)
    ?_ ?_ _ _ ⟨grows_refl ar, hs, hv⟩ h
  · rintro ⟨a, sn, v, dp, k⟩ x' ⟨hg, hsn, hvs⟩ step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · simp at step
      · peel_bind step as vi
        peel_bind step as b with hb
        peel_bind step as ⟨a1, sn1, v1, dp1⟩ with hm
        peel_bind step as k1
        ok_inj step; subst step
        rw [ite_eq_iff] at hm
        rcases hm with ⟨-, hm⟩ | ⟨hbf, hm⟩
        · ok_inj hm; obtain ⟨rfl, rfl, rfl, -⟩ := hm; exact ⟨hg, hsn, hvs⟩
        · peel_bind hm as sn2 with hsn2
          peel_bind hm as ⟨i1, a2⟩ with hval
          peel_bind hm as vs2 with hvs2
          ok_inj hm
          obtain ⟨rfl, rfl, rfl, -⟩ := hm
          have hbf' : b = false := by simpa using hbf
          rw [hbf'] at hb
          have hni0 := contains_u32_false hb
          have hni : vi ∉ sn.val := by simpa [alloc.vec.Vec.deref] using hni0
          have gi : Grows a a2 := intern_grows hval
          obtain ⟨-, hnode, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hval
          refine ⟨grows_tr hg gi, fun u hu => ?_, fun t ht => ?_⟩
          · rw [BeamcProofs.Ssa.push_ok _ _ _ hsn2]
            exact List.mem_append_left _ (hsn u hu)
          · rw [BeamcProofs.Ssa.push_ok _ _ _ hvs2] at ht
            rcases List.mem_append.mp ht with ht | ht
            · exact (hvs t ht).mono gi
            · simp only [List.mem_singleton] at ht
              subst ht
              rcases hnode with ho | hn
              · exact .inl ho
              · exact .inr (.inl ⟨vi, hn, fun hm0 => hni (hsn vi hm0)⟩)
    · simp at step
  · rintro ⟨a, sn, v, dp, k⟩ y hI step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · ok_inj step; subst step; exact hI
      · peel_bind step as vi
        peel_bind step as b
        peel_bind step as ⟨a1, sn1, v1, dp1⟩
        peel_bind step as k1
        simp at step
    · ok_inj step; subst step; exact hI

set_option maxHeartbeats 2000000 in
/-- **`pair_results`**: an `Ok (some vs)` answer's results are fresh `Val` leaves; `seen` keeps
`seen0`. -/
theorem pair_results_fresh {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32}
    {seen0 : List Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r)
    (hs : ∀ u ∈ seen0, u ∈ seen.val) :
    Grows ar r.2.1 ∧ (∀ u ∈ seen0, u ∈ r.2.2.val) ∧
      ∀ vs, r.1 = core.result.Result.Ok (some vs) → ∀ t ∈ vs.val, FreshVal seen0 ar.nodes.val.length r.2.1 t := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o
  rcases o with _ | ⟨b, k, left⟩
  · ok_inj h; subst h; exact ⟨grows_refl ar, hs, by intro vs hv; simp at hv⟩
  · change (Std.bind _ _) = _ at h
    peel_bind h as sb
    peel_bind h as row
    peel_bind h as send
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; exact ⟨grows_refl ar, hs, by intro vs hv; simp at hv⟩
    · peel_bind h as o1
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · ok_inj h; subst h; exact ⟨grows_refl ar, hs, by intro vs hv; simp at hv⟩
      · rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · -- the row raised: no value is paired
          ok_inj h; subst h
          refine ⟨grows_refl ar, hs, ?_⟩
          intro vs' hv t ht
          simp at hv
          subst hv
          simp [alloc.vec.Vec.new] at ht
        peel_bind h as defs
        peel_bind h as b2
        peel_bind h as ⟨ar0, vs0⟩ with hf
        have g0 : Grows ar ar0 ∧ ∀ t ∈ vs0.val, FreshVal seen0 ar.nodes.val.length ar0 t := by
          rw [ite_eq_iff] at hf
          rcases hf with ⟨-, hf⟩ | ⟨-, hf⟩
          · peel_bind hf as ⟨i, ar2⟩ with hfr
            peel_bind hf as vs1 with hpush1
            ok_inj hf
            obtain ⟨rfl, rfl⟩ := hf
            unfold ssa_sym.sym.Arena.impl.fresh at hfr
            peel_bind hfr as i1
            peel_bind hfr as i2 with hi2
            rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hi2
            have hi2' := (Result.ok_injective hi2).symm
            subst hi2'
            try dsimp only at hfr
            split at hfr
            · ok_inj hfr
              obtain ⟨-, rfl⟩ := hfr
              exact ⟨⟨List.prefix_refl _, fun _ => rfl⟩, fun _ _ => .inl rfl⟩
            · peel_bind hfr as id with hid
              peel_bind hfr as ns with hpush
              ok_inj hfr
              obtain ⟨rfl, rfl⟩ := hfr
              have hnp : ns.val = ar.nodes.val ++ [.Fresh i1] := by
                unfold alloc.vec.Vec.push at hpush; dsimp only at hpush
                split at hpush
                · rw [← Result.ok_injective hpush]; simp
                · simp at hpush
              have hvp : vs1.val = [id] := by
                unfold alloc.vec.Vec.push at hpush1; dsimp only at hpush1
                split at hpush1
                · rw [← Result.ok_injective hpush1]; simp [alloc.vec.Vec.new]
                · simp at hpush1
              have eid : id.val = ar.nodes.val.length := by
                have e := Result.ok_injective hid
                rw [← e]
                exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
              refine ⟨⟨⟨[.Fresh i1], hnp.symm⟩, fun ho => ho⟩, fun t ht => ?_⟩
              rw [hvp, List.mem_singleton] at ht
              subst ht
              exact .inr (.inr ⟨i1, by rw [hnp, eid]; simp, by rw [eid]⟩)
          · ok_inj hf
            obtain ⟨rfl, rfl⟩ := hf
            exact ⟨grows_refl ar, by intro t ht; simp [alloc.vec.Vec.new] at ht⟩
        peel_bind h as ⟨ar1, seen1, vs, dup⟩ with hl
        obtain ⟨g, hs1, hv1⟩ := pair_results_loop_fresh hl hs g0.2
        have g := grows_tr g0.1 g
        change (ite _ _ _) = _ at h
        rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · ok_inj h; subst h; exact ⟨g, hs1, by intro vs' hv; simp at hv⟩
        · ok_inj h; subst h
          refine ⟨g, hs1, ?_⟩
          intro vs' hv
          simp at hv
          subst hv
          exact hv1

set_option maxHeartbeats 3000000 in
/-- **`paired_results`** (CUT-PAIR-STALE): on an accepted answer the arena only grows and every
paired result is a `Val k` leaf (or the arena overflowed) whose `k` the start contract does not
name (`readable[k]` is not `true`). -/
theorem paired_results_fresh {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar')) :
    Grows ar ar' ∧ ∀ e ∈ out.val, ∀ t ∈ e.2.val, ar'.overflow = true ∨
      (∃ k, ar'.nodes.val[t.val]? = some (.Val k) ∧ rd.val[k.val]? ≠ some true) ∨
      ∃ j, ar'.nodes.val[t.val]? = some (.Fresh j) ∧ ar.nodes.val.length ≤ t.val := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have named := start_named_mem hsn
  have inv : Grows ar ar1 ∧ ∀ e ∈ out1.val, ∀ t ∈ e.2.val, FreshVal seen0.val ar.nodes.val.length ar1 t := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => Grows ar x.1 ∧ (∀ u ∈ seen0.val, u ∈ x.2.2.1.val) ∧
        ∀ e ∈ x.2.1.val, ∀ t ∈ e.2.val, FreshVal seen0.val ar.nodes.val.length x.1 t)
      (fun y => Grows ar y.1 ∧ ∀ e ∈ y.2.1.val, ∀ t ∈ e.2.val, FreshVal seen0.val ar.nodes.val.length y.1 t)
      ?_ ?_ _ _ ⟨grows_refl ar, fun u hu => hu, by intro e he; simp [alloc.vec.Vec.new] at he⟩ hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' ⟨hg, hsn', hou⟩ step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          obtain ⟨g1, hs1, hv1⟩ := pair_results_fresh hp hsn'
          simp only at g1 hs1 hv1
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            refine ⟨grows_tr hg g1, hs1, ?_⟩
            rcases o with _ | vs
            · ok_inj hpush; subst hpush
              intro e he t ht; exact (hou e he t ht).mono g1
            · rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
              intro e he t ht
              rcases List.mem_append.mp he with he | he
              · exact (hou e he t ht).mono g1
              · simp only [List.mem_singleton] at he
                subst he
                exact (hv1 vs rfl t ht).le_mono hg.1.length_le
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact ⟨grows_tr hg g1, hs1, fun e he t ht => (hou e he t ht).mono g1⟩
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y ⟨hg, -, hou⟩ step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step; exact ⟨hg, hou⟩
      · ok_inj step; subst step; exact ⟨hg, hou⟩
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨inv.1, fun e he t ht => ?_⟩
    rcases inv.2 e he t ht with ho | ⟨k, hk, hn⟩ | ⟨j, hj, hge⟩
    · exact .inl ho
    · exact .inr (.inl ⟨k, hk, fun hr => hn (named k hr)⟩)
    · exact .inr (.inr ⟨j, hj, hge⟩)
  · ok_inj h; simp at h

/-! ## Paired results are distinct (RES-NODUP, BAR-RES-NEW `resOne`)

`pair_results` interns `Val(dst)` only for a `dst` not yet in `seen` and then adds it to `seen`; a
node index names one node, so two results with one index have one `dst`. Hence each entry's results
are distinct (without overflow). -/

/-- The distinctness invariant of `pair_results`' loop. -/
def NInv (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (seen vs : List Std.U32) : Prop :=
  ar.overflow = false → vs.Nodup ∧
    ∀ t ∈ vs, (∃ j, ar.nodes.val[t.val]? = some (.Fresh j)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Val k) ∧ k ∈ seen

set_option maxHeartbeats 2000000 in
theorem pair_results_loop_nodup {defs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seen vs : alloc.vec.Vec Std.U32} {dup : Bool}
    {d : Std.Usize} {r}
    (h : certcheck_mach.path_check.pair_results_loop ar seen defs vs dup d = ok r)
    (hv : NInv ar seen.val vs.val) : NInv r.1 r.2.1.val r.2.2.1.val := by
  unfold certcheck_mach.path_check.pair_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => NInv x.1 x.2.1.val x.2.2.1.val)
    (fun y => NInv y.1 y.2.1.val y.2.2.1.val)
    ?_ ?_ _ _ hv h
  · rintro ⟨a, sn, v, dp, k⟩ x' I step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · simp at step
      · peel_bind step as vi
        peel_bind step as b with hb
        peel_bind step as ⟨a1, sn1, v1, dp1⟩ with hm
        peel_bind step as k1
        ok_inj step; subst step
        rw [ite_eq_iff] at hm
        rcases hm with ⟨-, hm⟩ | ⟨hbf, hm⟩
        · ok_inj hm; obtain ⟨rfl, rfl, rfl, -⟩ := hm; exact I
        · peel_bind hm as sn2 with hsn2
          peel_bind hm as ⟨i1, a2⟩ with hval
          peel_bind hm as vs2 with hvs2
          ok_inj hm
          obtain ⟨rfl, rfl, rfl, -⟩ := hm
          have hbf' : b = false := by simpa using hbf
          rw [hbf'] at hb
          have hni0 := contains_u32_false hb
          have hni : vi ∉ sn.val := by simpa [alloc.vec.Vec.deref] using hni0
          have gi : Grows a a2 := intern_grows hval
          obtain ⟨-, hnode, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hval
          intro ho2
          have ho : a.overflow = false := by
            cases hh : a.overflow
            · rfl
            · rw [gi.2 hh] at ho2; cases ho2
          obtain ⟨nd, hm⟩ := I ho
          rcases hnode with hh | hn
          · rw [hh] at ho2; cases ho2
          have hnotin : i1 ∉ v.val := fun hin => by
            rcases hm i1 hin with ⟨j0, hj0⟩ | ⟨k0, hk0, hks⟩
            · have := BeamcProofs.CertCheck.AddSound.prefix_getElem? gi.1 hj0
              rw [hn] at this; cases this
            · have := BeamcProofs.CertCheck.AddSound.prefix_getElem? gi.1 hk0
              rw [hn] at this
              simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at this
              subst this
              exact hni hks
          rw [BeamcProofs.Ssa.push_ok _ _ _ hvs2, BeamcProofs.Ssa.push_ok _ _ _ hsn2]
          refine ⟨List.nodup_append.mpr ⟨nd, List.nodup_singleton _, ?_⟩, fun t ht => ?_⟩
          · intro x hx y hy
            simp only [List.mem_singleton] at hy
            subst hy
            intro e
            exact hnotin (e ▸ hx)
          · rcases List.mem_append.mp ht with ht | ht
            · rcases hm t ht with ⟨j0, hj0⟩ | ⟨k0, hk0, hks⟩
              · exact .inl ⟨j0, BeamcProofs.CertCheck.AddSound.prefix_getElem? gi.1 hj0⟩
              · exact .inr ⟨k0, BeamcProofs.CertCheck.AddSound.prefix_getElem? gi.1 hk0,
                  List.mem_append_left _ hks⟩
            · simp only [List.mem_singleton] at ht
              subst ht
              exact .inr ⟨vi, hn, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · simp at step
  · rintro ⟨a, sn, v, dp, k⟩ y hI step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · ok_inj step; subst step; exact hI
      · peel_bind step as vi
        peel_bind step as b
        peel_bind step as ⟨a1, sn1, v1, dp1⟩
        peel_bind step as k1
        simp at step
    · ok_inj step; subst step; exact hI

set_option maxHeartbeats 2000000 in
/-- **`pair_results`' results are distinct** (no overflow). -/
theorem pair_results_nodup {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r) :
    ∀ vs, r.1 = core.result.Result.Ok (some vs) → r.2.1.overflow = false → vs.val.Nodup := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o
  rcases o with _ | ⟨b, k, left⟩
  · ok_inj h; subst h; intro vs hv; simp at hv
  · change (Std.bind _ _) = _ at h
    peel_bind h as sb
    peel_bind h as row
    peel_bind h as send
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; intro vs hv; simp at hv
    · peel_bind h as o1
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · ok_inj h; subst h; intro vs hv; simp at hv
      · rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · -- the row raised: no value is paired
          ok_inj h; subst h
          intro vs' hv _
          simp at hv
          subst hv
          simp [alloc.vec.Vec.new]
        peel_bind h as defs
        peel_bind h as b2
        peel_bind h as ⟨ar0, vs0⟩ with hf
        have h0 : NInv ar0 seen.val vs0.val := by
          rw [ite_eq_iff] at hf
          rcases hf with ⟨-, hf⟩ | ⟨-, hf⟩
          · peel_bind hf as ⟨i, ar2⟩ with hfr
            peel_bind hf as vs1 with hpush1
            ok_inj hf
            obtain ⟨rfl, rfl⟩ := hf
            intro ho0
            unfold ssa_sym.sym.Arena.impl.fresh at hfr
            peel_bind hfr as i1
            peel_bind hfr as i2 with hi2
            rw [BeamcProofs.CertCheck.ArenaFacts.max_nodes_eq] at hi2
            have hi2' := (Result.ok_injective hi2).symm
            subst hi2'
            try dsimp only at hfr
            split at hfr
            · ok_inj hfr; obtain ⟨-, rfl⟩ := hfr; cases ho0
            · peel_bind hfr as id with hid
              peel_bind hfr as ns with hpush
              ok_inj hfr; obtain ⟨rfl, rfl⟩ := hfr
              have hnp : ns.val = ar.nodes.val ++ [.Fresh i1] := by
                unfold alloc.vec.Vec.push at hpush; dsimp only at hpush
                split at hpush
                · rw [← Result.ok_injective hpush]; simp
                · simp at hpush
              have hvp : vs1.val = [id] := by
                unfold alloc.vec.Vec.push at hpush1; dsimp only at hpush1
                split at hpush1
                · rw [← Result.ok_injective hpush1]; simp [alloc.vec.Vec.new]
                · simp at hpush1
              have eid : id.val = ar.nodes.val.length := by
                have e := Result.ok_injective hid
                rw [← e]
                exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
              refine ⟨by rw [hvp]; exact List.nodup_singleton _, fun t ht => ?_⟩
              rw [hvp, List.mem_singleton] at ht; subst ht
              exact .inl ⟨i1, by rw [hnp, eid]; simp⟩
          · ok_inj hf; obtain ⟨rfl, rfl⟩ := hf
            exact fun _ => ⟨by simp [alloc.vec.Vec.new], by intro t ht; simp [alloc.vec.Vec.new] at ht⟩
        peel_bind h as ⟨ar1, seen1, vs, dup⟩ with hl
        have N := pair_results_loop_nodup hl h0
        change (ite _ _ _) = _ at h
        rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · ok_inj h; subst h; intro vs' hv; simp at hv
        · ok_inj h; subst h
          intro vs' hv ho
          simp at hv
          subst hv
          exact (N ho).1

set_option maxHeartbeats 3000000 in
/-- **`paired_results`' entries are distinct lists** (no overflow at the end). -/
theorem paired_results_nodup {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar'))
    (ho : ar'.overflow = false) : ∀ e ∈ out.val, e.2.val.Nodup := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : ar1.overflow = false → ∀ e ∈ out1.val, e.2.val.Nodup := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.1.overflow = false → ∀ e ∈ x.2.1.val, e.2.val.Nodup)
      (fun y => y.1.overflow = false → ∀ e ∈ y.2.1.val, e.2.val.Nodup)
      ?_ ?_ _ _ (fun _ e he => by simp [alloc.vec.Vec.new] at he) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          obtain ⟨g1, -, -⟩ := pair_results_fresh (seen0 := []) hp (by simp)
          have nd1 := pair_results_nodup hp
          simp only at g1 nd1
          have back : a1.overflow = false → a.overflow = false := fun h1 => by
            cases hh : a.overflow
            · rfl
            · rw [g1.2 hh] at h1; cases h1
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            intro h1
            rcases o with _ | vs
            · ok_inj hpush; subst hpush
              exact hou (back h1)
            · rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
              intro e he
              rcases List.mem_append.mp he with he | he
              · exact hou (back h1) e he
              · simp only [List.mem_singleton] at he
                subst he
                exact nd1 vs rfl h1
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact fun h1 => hou (back h1)
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step; exact hou
      · ok_inj step; subst step; exact hou
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact inv ho
  · ok_inj h; simp at h

end BeamcProofs.CertCheck.PairedVal
