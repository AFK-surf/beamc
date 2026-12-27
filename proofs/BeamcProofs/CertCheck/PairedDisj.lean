import BeamcProofs.CertCheck.PairedVal

/-! # Paired results of two barriers are distinct (EVENT-STEP; LV)

`paired_results` keeps one `seen` set over all the barriers of a path, so no node is a result of two
of its entries (`paired_results_disj`): `PairedVal.paired_results_nodup` with the entries joined. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.PairedVal

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows)

theorem NInv.left {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seen U vs : List Std.U32}
    (h : NInv ar seen (U ++ vs)) : NInv ar seen U := fun no => by
  obtain ⟨nd, hm⟩ := h no
  exact ⟨(List.nodup_append.mp nd).1, fun t ht => hm t (List.mem_append_left _ ht)⟩

set_option maxHeartbeats 2000000 in
/-- `pair_results`' loop, with the results `U` of the entries before. -/
theorem pair_results_loop_disj {defs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seen vs : alloc.vec.Vec Std.U32} {dup : Bool}
    {d : Std.Usize} {r} {U : List Std.U32}
    (h : certcheck_mach.path_check.pair_results_loop ar seen defs vs dup d = ok r)
    (hv : NInv ar seen.val (U ++ vs.val)) : NInv r.1 r.2.1.val (U ++ r.2.2.1.val) := by
  unfold certcheck_mach.path_check.pair_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => NInv x.1 x.2.1.val (U ++ x.2.2.1.val))
    (fun y => NInv y.1 y.2.1.val (U ++ y.2.2.1.val))
    ?_ ?_ _ _ hv h
  · rintro ⟨a, sn, v, dp, k⟩ x' I step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step I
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
          have hnotin : i1 ∉ U ++ v.val := fun hin => by
            rcases hm i1 hin with ⟨j0, hj0⟩ | ⟨k0, hk0, hks⟩
            · have := BeamcProofs.CertCheck.AddSound.prefix_getElem? gi.1 hj0
              rw [hn] at this; cases this
            · have := BeamcProofs.CertCheck.AddSound.prefix_getElem? gi.1 hk0
              rw [hn] at this
              simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at this
              subst this
              exact hni hks
          dsimp only
          rw [BeamcProofs.Ssa.push_ok _ _ _ hvs2, BeamcProofs.Ssa.push_ok _ _ _ hsn2,
            ← List.append_assoc]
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
/-- **`pair_results`' results are new** against the results `U` of the entries before. -/
theorem pair_results_disj {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    {U : List Std.U32}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r) (hU : NInv ar seen.val U) :
    NInv r.2.1 r.2.2.val U ∧
      ∀ vs, r.1 = core.result.Result.Ok (some vs) → NInv r.2.1 r.2.2.val (U ++ vs.val) := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o
  rcases o with _ | ⟨b, k, left⟩
  · ok_inj h; subst h; exact ⟨hU, by intro vs hv; simp at hv⟩
  · change (Std.bind _ _) = _ at h
    peel_bind h as sb
    peel_bind h as row
    peel_bind h as send
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; exact ⟨hU, by intro vs hv; simp at hv⟩
    · peel_bind h as o1
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · ok_inj h; subst h; exact ⟨hU, by intro vs hv; simp at hv⟩
      · rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · -- the row raised: no value is paired
          ok_inj h; subst h
          refine ⟨hU, ?_⟩
          intro vs' hv
          simp at hv
          subst hv
          simpa [alloc.vec.Vec.new] using hU
        peel_bind h as defs
        peel_bind h as b2
        peel_bind h as ⟨ar0, vs0⟩ with hf
        have h0 : NInv ar0 seen.val (U ++ vs0.val) := by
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
              obtain ⟨ndU, hmU⟩ := hU ho0
              have hpre : ar.nodes.val <+: ns.val := ⟨[.Fresh i1], hnp.symm⟩
              have hnotin : id ∉ U := fun hin => by
                rcases hmU id hin with ⟨_, h⟩ | ⟨_, h, _⟩
                · have := (List.getElem?_eq_some_iff.mp h).1; omega
                · have := (List.getElem?_eq_some_iff.mp h).1; omega
              rw [hvp]
              refine ⟨List.nodup_append.mpr ⟨ndU, List.nodup_singleton _, fun x hx y hy e => ?_⟩, fun t ht => ?_⟩
              · rw [List.mem_singleton] at hy; subst hy; exact hnotin (e ▸ hx)
              · rcases List.mem_append.mp ht with ht | ht
                · rcases hmU t ht with ⟨j0, hj0⟩ | ⟨k0, hk0, hks⟩
                  · exact .inl ⟨j0, BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hj0⟩
                  · exact .inr ⟨k0, BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre hk0, hks⟩
                · rw [List.mem_singleton] at ht; subst ht
                  exact .inl ⟨i1, by rw [hnp, eid]; simp⟩
          · ok_inj hf; obtain ⟨rfl, rfl⟩ := hf
            simpa [alloc.vec.Vec.new] using hU
        peel_bind h as ⟨ar1, seen1, vs, dup⟩ with hl
        have N := pair_results_loop_disj (U := U) hl h0
        change (ite _ _ _) = _ at h
        rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · ok_inj h; subst h; exact ⟨N.left, by intro vs' hv; simp at hv⟩
        · ok_inj h; subst h
          refine ⟨N.left, ?_⟩
          intro vs' hv
          simp at hv
          subst hv
          exact N

/-- Two elements of a list whose images are disjoint parts of a list without repetition, sharing a
member, are the same. -/
theorem eq_of_flatMap_nodup {α β : Type} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → ∀ {x : β}, x ∈ f a → x ∈ f b →
      a = b
  | [], _, _, _, ha, _, _, _, _ => by cases ha
  | c :: t, nd, a, b, ha, hb, x, xa, xb => by
    rw [List.flatMap_cons] at nd
    obtain ⟨-, nt, dj⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
    · rw [ea, eb]
    · rw [ea] at xa; exact absurd rfl (dj x xa x (List.mem_flatMap.mpr ⟨b, hb', xb⟩))
    · rw [eb] at xb; exact absurd rfl (dj x xb x (List.mem_flatMap.mpr ⟨a, ha', xa⟩))
    · exact eq_of_flatMap_nodup nt ha' hb' xa xb

set_option maxHeartbeats 3000000 in
/-- **No node is a paired result of two entries** (no overflow at the end). -/
theorem paired_results_disj {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar'))
    (ho : ar'.overflow = false) :
    ∀ e ∈ out.val, ∀ e' ∈ out.val, ∀ v ∈ e.2.val, v ∈ e'.2.val → e = e' := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : ∃ sn, NInv ar1 sn (out1.val.flatMap fun e => e.2.val) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => NInv x.1 x.2.2.1.val (x.2.1.val.flatMap fun e => e.2.val))
      (fun y => ∃ sn, NInv y.1 sn (y.2.1.val.flatMap fun e => e.2.val))
      ?_ ?_ _ _ (fun _ => by simp [alloc.vec.Vec.new]) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step hou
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
          obtain ⟨n1, n2⟩ := pair_results_disj hp hou
          simp only at n1 n2
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            rcases o with _ | vs
            · ok_inj hpush; subst hpush
              exact n1
            · dsimp only
              rw [BeamcProofs.Ssa.push_ok _ _ _ hpush, List.flatMap_append]
              simpa using n2 vs rfl
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact n1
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
        · ok_inj step; subst step; exact ⟨_, hou⟩
      · ok_inj step; subst step; exact ⟨_, hou⟩
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨sn, N⟩ := inv
    exact fun e he e' he' v hv hv' => eq_of_flatMap_nodup (N ho).1 he he' hv hv'
  · ok_inj h; simp at h

end BeamcProofs.CertCheck.PairedVal
