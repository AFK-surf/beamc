import BeamcProofs.RouteB.Derive.ValRows

/-! # `derive_sound`: the DERIVE replay concludes only true value facts (B3)

`certcheck_derive.derive_replay_range` replays a certificate's steps over `Γ` (`apply_step`, the
closed `match` on the row id). Under a model `ρ` of the replay's final arena `T` (`Sem`), true
literals (`LitsTrue`) and true value premises (`σ`, every `(cond, b)` of `Γ.vals`), the state
invariant `Inv` holds after every step, so `concludes st cond holds = true` gives `σ cond holds`.

The word rows are proved in `DeriveDom` / `DeriveLit` / `DeriveFwd` / `DeriveBwd` / `DeriveRowLit`;
the value rows are the fields of `ValRows`, proved in `ValRows.lean`. The arena grows during the
replay: `ρ` models the final arena `T`, and every intermediate arena is one `T` grows from
(`DeriveFrame`), so an invariant is carried guarded by `Grows ar T`.
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim (boolWord)
open BeamcProofs.RouteB.Cut
open BeamcProofs.RouteB.Checker.JustifiesFrame

/-- **The value rows keep `Inv`.** -/
structure ValRows (ρ : Nat → BitVec 64) (σ : Nat → Bool → Prop) (g : certcheck_derive.Gamma)
    (T : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop where
  type : RowOk ρ σ g T certcheck_derive.row_type
  type_inv : RowOk ρ σ g T certcheck_derive.row_type_inv
  hdr : RowOk ρ σ g T certcheck_derive.row_hdr
  cmp : RowOk ρ σ g T certcheck_derive.row_cmp

/-! ## The word rows on `Inv` -/

section
variable {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
  {g : certcheck_derive.Gamma} {st st' : certcheck_derive.St}

theorem fwd_inv {n : U32} (ws : WordSem ρ ar) (hI : Inv ρ σ st)
    (h : certcheck_derive.row_w_fwd ar st n = ok st') : Inv ρ σ st' := by
  obtain ⟨⟨hd, hx, hr⟩, hv, hb⟩ := hI
  obtain ⟨D, X, -, e2, e3, e4⟩ := row_w_fwd_ok ws hd hx h
  refine ⟨⟨D, X, ?_⟩, ?_, ?_⟩
  · unfold RelOk; rw [e2]; exact hr
  · rw [e3]; exact hv
  · rw [e4]; exact hb

theorem bwd_inv {n : U32} (ws : WordSem ρ ar) (hI : Inv ρ σ st)
    (h : certcheck_derive.row_w_bwd ar st n = ok st') : Inv ρ σ st' := by
  obtain ⟨⟨hd, hx, hr⟩, hv, hb⟩ := hI
  obtain ⟨D, X, -, e2, e3, e4⟩ := row_w_bwd_ok ws hd hx h
  refine ⟨⟨D, X, ?_⟩, ?_, ?_⟩
  · unfold RelOk; rw [e2]; exact hr
  · rw [e3]; exact hv
  · rw [e4]; exact hb

theorem lit_inv {i : U32} (hs : Sem ρ ar) (hl : LitsTrue ρ g) (hI : Inv ρ σ st)
    (h : certcheck_derive.row_lit ar g st i = ok st') : Inv ρ σ st' := by
  obtain ⟨L, hv, hb⟩ := hI
  obtain ⟨L', e1, e2⟩ := row_lit_ok hs.ws hs.ss hl L h
  exact ⟨L', by rw [e1]; exact hv, by rw [e2]; exact hb⟩

theorem seed_inv (hs : Sem ρ ar) (hl : LitsTrue ρ g) (hI : Inv ρ σ st)
    (h : certcheck_derive.row_seed ar g st = ok st') : Inv ρ σ st' := by
  obtain ⟨L, hv, hb⟩ := hI
  obtain ⟨L', e1, e2⟩ := row_seed_ok hs.ws hs.ss hl L h
  exact ⟨L', by rw [e1]; exact hv, by rw [e2]; exact hb⟩

end

/-! ## `AX_SATURATE` -/

/-- One round: `row_w_fwd` then `row_w_bwd` on every node with a transfer. -/
theorem sat_round_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (ws : WordSem ρ ar) {nodes : alloc.vec.Vec U32}
    {st st' : certcheck_derive.St} {w w' : U64} {j : Usize} (hI : Inv ρ σ st)
    (h : certcheck_derive.row_saturate_loop1_loop0 ar st w nodes j = ok (st', w')) :
    Inv ρ σ st' := by
  unfold certcheck_derive.row_saturate_loop1_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : certcheck_derive.St × U64 × Usize) => Inv ρ σ q.1)
    (fun (r : certcheck_derive.St × U64) => Inv ρ σ r.1) ?_ ?_ _ _ hI h
  · rintro ⟨s1, w1, j1⟩ ⟨s2, w2, j2⟩ I hb
    unfold certcheck_derive.row_saturate_loop1_loop0.body at hb
    dsimp only at hb I ⊢
    hsplit hb
    · hsplit hb
      · simp at hb
      hsplit hb
      · simp at hb
      peel_bind hb as i1
      peel_bind hb as b
      peel_bind hb as ⟨st1, work1⟩ with hs
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as j1'
      ok_inj hb
      obtain ⟨rfl, rfl, rfl⟩ := hb
      hsplit hs
      · peel_bind hs as w2'
        peel_bind hs as st2 with h2
        peel_bind hs as st3 with h3
        ok_inj hs; obtain ⟨rfl, rfl⟩ := hs
        exact bwd_inv ws (fwd_inv ws I h2) h3
      · ok_inj hs; obtain ⟨rfl, rfl⟩ := hs; exact I
    · simp at hb
  · rintro ⟨s1, w1, j1⟩ ⟨s2, w2⟩ I hb
    unfold certcheck_derive.row_saturate_loop1_loop0.body at hb
    dsimp only at hb I ⊢
    hsplit hb
    · hsplit hb
      · ok_inj hb; obtain ⟨rfl, rfl⟩ := hb; exact I
      hsplit hb
      · ok_inj hb; obtain ⟨rfl, rfl⟩ := hb; exact I
      peel_bind hb as i1
      peel_bind hb as b
      peel_bind hb as ⟨st1, work1⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as j1'
      simp at hb
    · ok_inj hb; obtain ⟨rfl, rfl⟩ := hb; exact I

/-- The bounded fixed-point rounds keep `Inv`. -/
theorem sat_rounds_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (ws : WordSem ρ ar) {nodes : alloc.vec.Vec U32}
    {st st' : certcheck_derive.St} {w w' limit rounds : U64} {changed changed' : Bool}
    (hI : Inv ρ σ st)
    (h : certcheck_derive.row_saturate_loop1 ar st w nodes limit rounds changed = ok (st', w', changed')) :
    Inv ρ σ st' := by
  unfold certcheck_derive.row_saturate_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : certcheck_derive.St × U64 × U64 × Bool) => Inv ρ σ q.1)
    (fun (r : certcheck_derive.St × U64 × Bool) => Inv ρ σ r.1) ?_ ?_ _ _ hI h
  · rintro ⟨s1, w1, r1, c1⟩ ⟨s2, w2, r2, c2⟩ I hb
    unfold certcheck_derive.row_saturate_loop1.body at hb
    dsimp only at hb I ⊢
    hsplit hb
    · hsplit hb
      · hsplit hb
        · simp at hb
        hsplit hb
        · simp at hb
        peel_bind hb as before
        peel_bind hb as ⟨st1, work1⟩ with hs
        try simp only [uncurry_apply_pair] at hb
        peel_bind hb as b
        peel_bind hb as changed1
        peel_bind hb as rounds1
        ok_inj hb
        obtain ⟨rfl, -⟩ := hb
        exact sat_round_ok ws I hs
      · simp at hb
    · simp at hb
  · rintro ⟨s1, w1, r1, c1⟩ ⟨s2, w2, c2⟩ I hb
    unfold certcheck_derive.row_saturate_loop1.body at hb
    dsimp only at hb I ⊢
    hsplit hb
    · hsplit hb
      · hsplit hb
        · ok_inj hb; obtain ⟨rfl, -⟩ := hb; exact I
        hsplit hb
        · ok_inj hb; obtain ⟨rfl, -⟩ := hb; exact I
        peel_bind hb as before
        peel_bind hb as ⟨st1, work1⟩
        try simp only [uncurry_apply_pair] at hb
        peel_bind hb as b
        peel_bind hb as changed1
        peel_bind hb as rounds1
        simp at hb
      · ok_inj hb; obtain ⟨rfl, -⟩ := hb; exact I
    · ok_inj hb; obtain ⟨rfl, -⟩ := hb; exact I

set_option maxHeartbeats 1000000 in
/-- The inverse-bridging pass over `Γ`'s value facts (after a fixed point) keeps `Inv`. -/
theorem sat_vals_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_derive.St} {w w' : U64} {j : Usize}
    (h : certcheck_derive.row_saturate_loop3 ar g.epoch g.floor g.lits g.vals g.unborn g.alive
      g.goal st w j = ok (ar', st', w'))
    (gr : Wexpand.Grows ar' T) (hI : Inv ρ σ st) : Inv ρ σ st' := by
  unfold certcheck_derive.row_saturate_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_derive.St × U64 × Usize) =>
      Wexpand.Grows q.1 T → Inv ρ σ q.2.1)
    (fun (q : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_derive.St × U64) =>
      Wexpand.Grows q.1 T → Inv ρ σ q.2.1) ?_ ?_
    _ _ (fun _ => hI) h gr
  · rintro ⟨a1, s1, w1, j1⟩ ⟨a2, s2, w2, j2⟩ I hb
    unfold certcheck_derive.row_saturate_loop3.body at hb
    dsimp only at hb I ⊢
    hsplit hb
    · hsplit hb
      · simp at hb
      hsplit hb
      · simp at hb
      pb hb as ⟨c, bc⟩
      try simp only [uncurry_apply_pair] at hb
      pb hb as ⟨ar1, v4, v5, v6, v7, b1, b2, work1⟩ with hif
      try simp only [uncurry_apply_pair] at hb
      pb hb as v8
      ok_inj hb
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
      intro ga2
      hsplit hif
      · pb hif as n
        pb hif as ⟨ar2, st1, work2⟩ with hm
        try simp only [uncurry_apply_pair] at hif
        pb hif as b3
        ok_inj hif
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hif
        cases n with
        | Op op _ _ =>
          dsimp only at hm
          hsplit hm
          · pb hm as i3
            hsplit hm
            · have g1 : Wexpand.Grows a1 ar2 :=
                Word.grows_of_gtw (g := fun x => x.1) gtw_row_type_inv hm
              exact Inv.bad (VR.type_inv _ _ _ _ _ _ _ hm ga2 (I (g1.trans ga2))) _
            · ok_inj hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact Inv.bad (I ga2) _
          · ok_inj hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact Inv.bad (I ga2) _
        | _ => dsimp only at hm; ok_inj hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact Inv.bad (I ga2) _
      · ok_inj hif
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hif
        exact I ga2
    · simp at hb
  · rintro ⟨a1, s1, w1, j1⟩ q I hb
    unfold certcheck_derive.row_saturate_loop3.body at hb
    dsimp only at hb I ⊢
    hsplit hb
    · hsplit hb
      · ok_inj hb; subst hb; exact I
      hsplit hb
      · ok_inj hb; subst hb; exact I
      pb hb as ⟨c, bc⟩
      try simp only [uncurry_apply_pair] at hb
      pb hb as ⟨ar1, v4, v5, v6, v7, b1, b2, work1⟩
      try simp only [uncurry_apply_pair] at hb
      pb hb as v8
      simp at hb
    · ok_inj hb; subst hb; exact I

/-- **`AX_SATURATE`** keeps `Inv`. Its copy of the bridging pass after `⊥` is never reached. -/
theorem sat_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hT : Sem ρ T)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_derive.St}
    {w w' : U64} (h : certcheck_derive.row_saturate ar g st w = ok (ar', st', w'))
    (gr : Wexpand.Grows ar' T) (hI : Inv ρ σ st) : Inv ρ σ st' := by
  unfold certcheck_derive.row_saturate at h
  pb h as nodes
  pb h as ⟨ar1, work1, nodes1⟩
  try simp only [uncurry_apply_pair] at h
  pb h as nodes2
  pb h as i
  pb h as i2
  pb h as i3
  pb h as limit
  pb h as ⟨st1, work2, changed⟩ with hl
  try simp only [uncurry_apply_pair] at h
  have W : Wexpand.Grows ar1 T → Inv ρ σ st1 := fun g1 => sat_rounds_ok (hT.mono g1.1).ws hI hl
  hsplit h
  · hsplit h
    · rename_i hbot
      pb h as ⟨ar2, v, v1, v2, v3, b, b1, work3⟩ with h2
      try simp only [uncurry_apply_pair] at h
      ok_inj h; obtain ⟨rfl, rfl, rfl⟩ := h
      have g2 : Wexpand.Grows ar1 ar2 :=
        Word.grows_of_gtw (g := fun x => x.1) gtw_row_saturate_loop2 h2
      have hb0 := (W (g2.trans gr)).2.2
      rw [hb0] at hbot; cases hbot
    · ok_inj h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact Inv.bad (W gr) true
  · have g3 : Wexpand.Grows ar1 ar' :=
      Word.grows_of_gtw (g := fun x => x.1) gtw_row_saturate_loop3 h
    exact sat_vals_ok VR h gr (W (g3.trans gr))

/-! ## One step -/

theorem step_st_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop}
    {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_derive.St} {w w' : U64}
    {x : Result certcheck_derive.St} (hT : Sem ρ T)
    (h : (do let st1 ← x; ok (ar, st1, w)) = ok (ar', st', w')) (gr : Wexpand.Grows ar' T)
    (k : ∀ st1, x = ok st1 → Sem ρ ar → Inv ρ σ st1) : Inv ρ σ st' := by
  pb h as st1 with h1
  ok_inj h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact k _ h1 (hT.mono gr.1)

/-- Closes the row `match` of `apply_step`: one `split`, then each arm by its own lemma
(all candidate lemmas tried at reducible transparency, so a wrong one fails without unfolding row bodies). -/
scoped macro "step_match" VR:term "," hT:term "," hl:term "," gr:term "," hI:term "," h:ident : tactic =>
  `(tactic| (split at $h:ident <;> first
      | exact bad_row $hI $h:ident
      | with_reducible exact ($VR).type _ _ _ _ _ _ _ $h:ident $gr $hI
      | with_reducible exact ($VR).type_inv _ _ _ _ _ _ _ $h:ident $gr $hI
      | with_reducible exact ($VR).hdr _ _ _ _ _ _ _ $h:ident $gr $hI
      | with_reducible exact ($VR).cmp _ _ _ _ _ _ _ $h:ident $gr $hI
      | with_reducible exact sat_ok $VR $hT $h:ident $gr $hI
      | with_reducible exact step_st_ok $hT $h:ident $gr (fun _ h1 hs => seed_inv hs $hl $hI h1)
      | with_reducible exact step_st_ok $hT $h:ident $gr (fun _ h1 hs => lit_inv hs $hl $hI h1)
      | with_reducible exact step_st_ok $hT $h:ident $gr (fun _ h1 hs => fwd_inv hs.ws $hI h1)
      | with_reducible exact step_st_ok $hT $h:ident $gr (fun _ h1 hs => bwd_inv hs.ws $hI h1)))

set_option maxHeartbeats 1000000 in
/-- **One step** (`apply_step`, the closed `match` on the row id) keeps `Inv`. -/
theorem step_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hT : Sem ρ T) (hl : LitsTrue ρ g)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_derive.St}
    {s : BeamcCore.Opt.certcheck_derive.Step} {w w' : U64}
    (h : certcheck_derive.apply_step ar g st s w = ok (ar', st', w'))
    (gr : Wexpand.Grows ar' T) (hI : Inv ρ σ st) : Inv ρ σ st' := by
  unfold certcheck_derive.apply_step at h
  pb h as ⟨g1, i⟩ with hg
  try simp only [uncurry_apply_pair] at h
  have eg : g1 = g := by hsplit hg <;> (ok_inj hg; exact hg.1.symm)
  rw [eg] at h
  pb h as needs_a
  hsplit h
  · hsplit h
    · exact bad_row hI h
    pb h as b
    hsplit h
    · pb h as b1
      hsplit h
      · pb h as b2
        hsplit h
        · pb h as b3
          hsplit h
          · step_match VR, hT, hl, gr, hI, h
          · exact bad_row hI h
        · exact bad_row hI h
      · exact bad_row hI h
    · exact bad_row hI h
  · pb h as b
    hsplit h
    · pb h as b1
      hsplit h
      · pb h as b2
        hsplit h
        · step_match VR, hT, hl, gr, hI, h
        · exact bad_row hI h
      · exact bad_row hI h
    · exact bad_row hI h

/-! ## The replay -/

/-- The copy of `Γ.vals` into the start state (and `Γ`'s fields, returned unchanged). -/
theorem replay_vals_ok {g : certcheck_derive.Gamma} {v : alloc.vec.Vec (U32 × Bool)} {i : Usize}
    {e fl : U32} {l : certcheck_word.Lits} {gv : alloc.vec.Vec (U32 × Bool)}
    {ub al : alloc.vec.Vec U32} {goal : U32}
    {v3 : alloc.vec.Vec (U32 × Bool)} (hv : ∀ p ∈ v.val, p ∈ g.vals.val)
    (h : certcheck_derive.derive_replay_range_loop0 g v i = ok (e, fl, l, gv, ub, al, goal, v3)) :
    e = g.epoch ∧ fl = g.floor ∧ l = g.lits ∧ gv = g.vals ∧ ub = g.unborn ∧ al = g.alive ∧
      goal = g.goal ∧ ∀ p ∈ v3.val, p ∈ g.vals.val := by
  unfold certcheck_derive.derive_replay_range_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : alloc.vec.Vec (U32 × Bool) × Usize) => ∀ p ∈ q.1.val, p ∈ g.vals.val)
    (fun (r : U32 × U32 × certcheck_word.Lits × alloc.vec.Vec (U32 × Bool) × alloc.vec.Vec U32 ×
        alloc.vec.Vec U32 × U32 × alloc.vec.Vec (U32 × Bool)) =>
      r.1 = g.epoch ∧ r.2.1 = g.floor ∧ r.2.2.1 = g.lits ∧ r.2.2.2.1 = g.vals ∧
        r.2.2.2.2.1 = g.unborn ∧ r.2.2.2.2.2.1 = g.alive ∧ r.2.2.2.2.2.2.1 = g.goal ∧
        ∀ p ∈ r.2.2.2.2.2.2.2.val, p ∈ g.vals.val)
    ?_ ?_ _ _ hv h
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ inv hb
    unfold certcheck_derive.derive_replay_range_loop0.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · pb hb as p with hp
      pb hb as v1' with hpush
      pb hb as i3
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      intro q hq
      rw [BeamcProofs.Ssa.push_ok _ _ _ hpush] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact inv q hq
      · rw [List.mem_singleton] at hq; subst hq
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
        rw [he]; exact List.getElem_mem hlt
    · simp at hb
  · rintro ⟨v1, i1⟩ r inv hb
    unfold certcheck_derive.derive_replay_range_loop0.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · pb hb as p
      pb hb as v1'
      pb hb as i3
      simp at hb
    · ok_inj hb; subst hb; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv⟩

/-- The step loop. -/
theorem replay_steps_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hl : LitsTrue ρ g) (hT : Sem ρ T)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {steps : Slice BeamcCore.Opt.certcheck_derive.Step}
    {e s : Usize} {w w' : U64} {st st' : certcheck_derive.St} (hI : Inv ρ σ st)
    (h : certcheck_derive.derive_replay_range_loop1 ar g.epoch g.floor g.lits g.vals g.unborn
      g.alive g.goal steps e w st s = ok (ar', w', st'))
    (gr : Wexpand.Grows ar' T) : Inv ρ σ st' := by
  unfold certcheck_derive.derive_replay_range_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : BeamcCore.Opt.ssa_sym.sym.Arena × U64 × certcheck_derive.St × Usize) =>
      Wexpand.Grows q.1 T → Inv ρ σ q.2.2.1)
    (fun (r : BeamcCore.Opt.ssa_sym.sym.Arena × U64 × certcheck_derive.St) =>
      Wexpand.Grows r.1 T → Inv ρ σ r.2.2) ?_ ?_ _ _ (fun _ => hI) h gr
  · rintro ⟨a1, w1, s1, j1⟩ ⟨a2, w2, s2, j2⟩ I hb
    unfold certcheck_derive.derive_replay_range_loop1.body at hb
    dsimp only at hb I ⊢
    hsplit hb
    · hsplit hb
      · simp at hb
      hsplit hb
      · simp at hb
      hsplit hb
      · simp at hb
      pb hb as work1
      pb hb as s1'
      pb hb as ⟨ar1, st1, work2⟩ with hs
      try simp only [uncurry_apply_pair] at hb
      pb hb as s2'
      ok_inj hb; obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
      intro ga
      have g1 : Wexpand.Grows a1 ar1 := Word.grows_of_gtw (g := fun x => x.1) gtw_apply_step hs
      exact step_ok VR hT hl hs ga (I (g1.trans ga))
    · simp at hb
  · rintro ⟨a1, w1, s1, j1⟩ r I hb
    unfold certcheck_derive.derive_replay_range_loop1.body at hb
    dsimp only at hb I ⊢
    hsplit hb
    · hsplit hb
      · ok_inj hb; subst hb; exact I
      hsplit hb
      · ok_inj hb; subst hb; exact I
      hsplit hb
      · ok_inj hb; subst hb; exact I
      pb hb as work1
      pb hb as s1'
      pb hb as ⟨ar1, st1, work2⟩
      try simp only [uncurry_apply_pair] at hb
      pb hb as s2'
      simp at hb
    · ok_inj hb; subst hb; exact I

/-- **`derive_inv`.** The replay's final state keeps `Inv`: it never derives `⊥`, and every value
fact it records is true under `σ`. -/
theorem derive_inv {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hl : LitsTrue ρ g)
    (hv : ∀ p ∈ g.vals.val, σ p.1.val p.2)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (hT : Sem ρ T)
    {steps : Slice BeamcCore.Opt.certcheck_derive.Step}
    {first e : Usize} {w w' : U64} {st : certcheck_derive.St}
    (h : certcheck_derive.derive_replay_range ar g steps first e w = ok (st, T, w')) :
    Inv ρ σ st := by
  unfold certcheck_derive.derive_replay_range at h
  pb h as ⟨i, i1, l, v, v1, v2, i2, v3⟩ with h0
  try simp only [uncurry_apply_pair] at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, hv3⟩ := replay_vals_ok (by intro p hp; simp at hp) h0
  clear h0
  subst e0 e1 e2 e3 e4 e5 e6
  pb h as b
  pb h as b1
  pb h as ⟨ar1, work1, st1⟩ with h1
  try simp only [uncurry_apply_pair] at h
  have hT1 : ar1 = T := by hsplit h <;> (ok_inj h; exact h.2.1)
  have I1 : Inv ρ σ st1 := replay_steps_ok VR hl hT ⟨⟨fun p hp => by simp at hp,
    fun p hp => by simp at hp, fun t ht => by simp at ht⟩, fun p hp => hv p (hv3 p hp), rfl⟩ h1
    (by rw [hT1]; exact Wexpand.Grows.refl _)
  hsplit h <;> (ok_inj h; obtain ⟨e6, -⟩ := h) <;>
    (rw [← e6]; first | exact I1 | exact Inv.bad I1 true)

/-- **`derive_sound`.** Under the premises of `derive_inv`, a replay that `concludes`
`cond = holds` has `σ cond holds`. -/
theorem derive_sound {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hl : LitsTrue ρ g)
    (hv : ∀ p ∈ g.vals.val, σ p.1.val p.2)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (hT : Sem ρ T)
    {steps : Slice BeamcCore.Opt.certcheck_derive.Step}
    {first e : Usize} {w w' : U64} {st : certcheck_derive.St}
    (h : certcheck_derive.derive_replay_range ar g steps first e w = ok (st, T, w'))
    {cond : U32} {holds : Bool} (hc : certcheck_derive.concludes st cond holds = ok true) :
    σ cond.val holds := by
  have I := derive_inv VR hl hv hT h
  unfold certcheck_derive.concludes at hc
  hsplit hc
  · simp at hc
  hsplit hc
  · rename_i hb; rw [I.2.2] at hb; cases hb
  have hm := has_val_mem (v := alloc.vec.Vec.deref st.vals) (by exact hc)
  rw [deref_vals] at hm
  exact I.2.1 _ hm

end BeamcProofs.RouteB.Derive
