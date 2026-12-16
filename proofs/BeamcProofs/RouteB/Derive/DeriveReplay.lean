import BeamcProofs.RouteB.Derive.DeriveBwd
import BeamcProofs.RouteB.Derive.DeriveRowLit

/-! # `derive_sound`: the DERIVE replay concludes only true value facts (B3)

`certcheck_derive.derive_replay_range` replays a certificate's steps over `Γ` (`apply_step`,
the closed `match` on the row id). Under a model `ρ` of the replay's final arena `T` (`Sem`:
word nodes and compares, `WordSem` / `SetSem`), true literals (`LitsTrue`) and true value
premises (`σ`, every `(cond, b)` of `Γ.vals`), the state invariant `Inv` (`DomsOk` / `ExOk` /
`RelOk`, every recorded value fact true under `σ`, `bottom = false`) holds after every step, so
`concludes st cond holds = true` gives `σ cond holds`.

The word rows (`AX_SEED`, `AX_LIT`, `AX_W_FWD`, `AX_W_BWD`, and `AX_SATURATE`'s fixed-point
rounds) are proved here and in `DeriveDom` / `DeriveLit` / `DeriveFwd` / `DeriveBwd` /
`DeriveRowLit`. The value rows (`AX_LIT_TAG`, `AX_TYPE(_INV)`, `AX_HDR(_INV)`, the `row_cmp`
rows, `AX_PRIM`) and `word`'s arena growth are the named premise `ValRows` (one field per row:
it keeps `Inv` and only extends the arena), discharged row by row by their owners.

The arena grows during the replay (value rows and `word` intern nodes). `ρ` models the final
arena `T`; every intermediate arena is a prefix of `T`, so the invariants are carried guarded by
`ar <+: T` (`Sem.mono`).
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim (boolWord)

/-- `ρ` models the word nodes and compares of the arena `T`. -/
structure Sem (ρ : Nat → BitVec 64) (T : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop where
  ws : WordSem ρ T
  ss : SetSem ρ T

theorem Sem.mono {ρ : Nat → BitVec 64} {ar T : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : Sem ρ T) (p : ar.nodes.val <+: T.nodes.val) : Sem ρ ar where
  ws :=
    { imm := fun m k e => h.ws.imm m k (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      add := fun i a b e => h.ws.add i a b (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      sub := fun i a b e => h.ws.sub i a b (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      band := fun i a b e => h.ws.band i a b (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      bor := fun i a b e => h.ws.bor i a b (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      bxor := fun i a b e => h.ws.bxor i a b (BeamcProofs.RouteB.Cut.Word.prefix_get p e)
      shift := fun i s a k op e => h.ws.shift i s a k op (BeamcProofs.RouteB.Cut.Word.prefix_get p e) }
  ss := fun i c a b cond r e => h.ss i c a b cond r (BeamcProofs.RouteB.Cut.Word.prefix_get p e)

/-- Every literal of `Γ` is true under `ρ`. -/
def LitsTrue (ρ : Nat → BitVec 64) (g : certcheck_derive.Gamma) : Prop :=
  ∀ p ∈ g.lits.v.val, ρ p.1.val = boolWord p.2

/-- The replay state invariant. -/
def Inv (ρ : Nat → BitVec 64) (σ : Nat → Bool → Prop) (st : certcheck_derive.St) : Prop :=
  LitInv ρ st ∧ (∀ p ∈ st.vals.val, σ p.1.val p.2) ∧ st.bottom = false

theorem Inv.bad {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {st : certcheck_derive.St}
    (h : Inv ρ σ st) (b : Bool) : Inv ρ σ { st with bad := b } := h

/-- A value row, run on an arena whose output is a prefix of the replay's final arena `T`, only
extends the arena and keeps `Inv` (under a model of its output arena). Restricting to arenas below
`T` is what lets `σ` read node indices of `T` (Fable 12-16 14:53, #1799 P1). -/
abbrev RowOk (ρ : Nat → BitVec 64) (σ : Nat → Bool → Prop) (g : certcheck_derive.Gamma)
    (T : BeamcCore.Opt.ssa_sym.sym.Arena)
    (f : BeamcCore.Opt.ssa_sym.sym.Arena → certcheck_derive.Gamma → certcheck_derive.St →
      certcheck_derive.Step → U64 → Result (BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_derive.St × U64)) :
    Prop :=
  ∀ ar st s w ar' st' w', f ar g st s w = ok (ar', st', w') → ar'.nodes.val <+: T.nodes.val →
    ar.nodes.val <+: ar'.nodes.val ∧ (Sem ρ ar' → Inv ρ σ st → Inv ρ σ st')

/-- **Named premise: the value rows** (`AX_LIT_TAG`, `AX_TYPE`, `AX_TYPE_INV`, `AX_HDR`,
`AX_HDR_INV`, the `row_cmp` rows `AX_WEQ` / `AX_IMM_NE` / `AX_TAG_NE` / `AX_IMM_ARITH` /
`AX_SMALL_ORD` / `AX_TERMCMP`, `AX_PRIM`) keep `Inv`, and `word` only extends the arena. -/
structure ValRows (ρ : Nat → BitVec 64) (σ : Nat → Bool → Prop) (g : certcheck_derive.Gamma)
    (T : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop where
  lit_tag : ∀ ar st w st', certcheck_derive.row_lit_tag ar g st w = ok st' →
    ar.nodes.val <+: T.nodes.val → Sem ρ ar → Inv ρ σ st → Inv ρ σ st'
  type : RowOk ρ σ g T certcheck_derive.row_type
  type_inv : RowOk ρ σ g T certcheck_derive.row_type_inv
  hdr : RowOk ρ σ g T certcheck_derive.row_hdr
  hdr_inv : RowOk ρ σ g T certcheck_derive.row_hdr_inv
  cmp : RowOk ρ σ g T certcheck_derive.row_cmp
  prim : RowOk ρ σ g T certcheck_derive.row_prim
  word : ∀ ar v w x ar' w', certcheck_derive.word ar g v w = ok (x, ar', w') →
    ar'.nodes.val <+: T.nodes.val → ar.nodes.val <+: ar'.nodes.val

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

/-- The trivial result of a row that changes nothing. -/
theorem row_refl {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop}
    {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_derive.St} :
    ar.nodes.val <+: T.nodes.val →
    ar.nodes.val <+: ar.nodes.val ∧ (Sem ρ ar → Inv ρ σ st → Inv ρ σ st) :=
  fun _ => ⟨List.prefix_refl _, fun _ h => h⟩

set_option maxHeartbeats 400000 in
/-- The inverse-bridging pass over `vals` (after a fixed point): keeps `Inv`, extends the arena. -/
theorem sat_vals_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_derive.St} {w w' : U64} {j : Usize}
    {d : alloc.vec.Vec (U32 × certcheck_derive.Dom)} {x : alloc.vec.Vec (U32 × U64)}
    {r : alloc.vec.Vec (U8 × U32 × U32)} {v : alloc.vec.Vec (U32 × Bool)} {b bd : Bool}
    (h : certcheck_derive.row_saturate_loop3 ar g.epoch g.lits g.vals g.lit_kinds g.unborn g.alive g.goal
      st w j = ok (ar', d, x, r, v, b, bd, w')) :
    ar'.nodes.val <+: T.nodes.val →
    ar.nodes.val <+: ar'.nodes.val ∧ (Sem ρ ar' → Inv ρ σ st → Inv ρ σ ⟨d, x, r, v, b, bd⟩) := by
  unfold certcheck_derive.row_saturate_loop3 at h
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun (q : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_derive.St × U64 × Usize) =>
      q.1.nodes.val <+: T.nodes.val → ar.nodes.val <+: q.1.nodes.val ∧
        (Sem ρ ar' → Inv ρ σ st → q.1.nodes.val <+: ar'.nodes.val → Inv ρ σ q.2.1))
    (fun (q : BeamcCore.Opt.ssa_sym.sym.Arena × (alloc.vec.Vec (U32 × certcheck_derive.Dom)) ×
        (alloc.vec.Vec (U32 × U64)) × (alloc.vec.Vec (U8 × U32 × U32)) × (alloc.vec.Vec (U32 × Bool)) ×
        Bool × Bool × U64) =>
      q.1.nodes.val <+: T.nodes.val →
      ar.nodes.val <+: q.1.nodes.val ∧ (Sem ρ ar' → Inv ρ σ st → q.1.nodes.val <+: ar'.nodes.val →
        Inv ρ σ ⟨q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1⟩)) ?_ ?_
    _ _ (fun _ => ⟨List.prefix_refl _, fun _ hI _ => hI⟩) h
  · intro pT
    exact ⟨(key pT).1, fun hS hI => (key pT).2 hS hI (List.prefix_refl _)⟩
  · rintro ⟨a1, s1, w1, j1⟩ ⟨a2, s2, w2, j2⟩ PI hb
    unfold certcheck_derive.row_saturate_loop3.body at hb
    dsimp only at hb ⊢
    hsplit hb
    · hsplit hb
      · simp at hb
      hsplit hb
      · simp at hb
      peel_bind hb as ⟨c, bc⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as ⟨ar1, v4, v5, v6, v7, b1, b2, work1⟩ with hif
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as v8
      ok_inj hb
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
      intro pa2
      have step : a1.nodes.val <+: ar1.nodes.val ∧
          (Sem ρ ar1 → Inv ρ σ s1 → Inv ρ σ ⟨v4, v5, v6, v7, b1, b2⟩) := by
        hsplit hif
        · peel_bind hif as n
          peel_bind hif as ⟨ar2, st1, work2⟩ with hm
          try simp only [uncurry_apply_pair] at hif
          peel_bind hif as b3
          ok_inj hif
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hif
          have hm' : ar2.nodes.val <+: T.nodes.val →
              a1.nodes.val <+: ar2.nodes.val ∧ (Sem ρ ar2 → Inv ρ σ s1 → Inv ρ σ st1) := by
            cases n with
            | Op op _ _ =>
              dsimp only at hm
              hsplit hm
              · peel_bind hm as i3
                hsplit hm
                · exact VR.type_inv _ _ _ _ _ _ _ hm
                hsplit hm
                · exact VR.hdr_inv _ _ _ _ _ _ _ hm
                hsplit hm
                · exact VR.hdr_inv _ _ _ _ _ _ _ hm
                · ok_inj hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact row_refl
              · hsplit hm
                · exact VR.hdr_inv _ _ _ _ _ _ _ hm
                hsplit hm
                · exact VR.hdr_inv _ _ _ _ _ _ _ hm
                · ok_inj hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact row_refl
            | _ => dsimp only at hm; ok_inj hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact row_refl
          exact hm' pa2
        · ok_inj hif
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hif
          exact ⟨List.prefix_refl _, fun _ hi => hi⟩
      obtain ⟨P1, I1⟩ := PI (step.1.trans pa2)
      refine ⟨P1.trans step.1, fun hS hI pT => ?_⟩
      exact step.2 (hS.mono pT) (I1 hS hI (step.1.trans pT))
    · simp at hb
  · rintro ⟨a1, s1, w1, j1⟩ q PI hb
    unfold certcheck_derive.row_saturate_loop3.body at hb
    dsimp only at hb ⊢
    hsplit hb
    · hsplit hb
      · ok_inj hb; subst hb; exact PI
      hsplit hb
      · ok_inj hb; subst hb; exact PI
      peel_bind hb as ⟨c, bc⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as ⟨ar1, v4, v5, v6, v7, b1, b2, work1⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as v8
      simp at hb
    · ok_inj hb; subst hb; exact PI

set_option maxHeartbeats 400000 in
/-- The same pass in its other extracted copy (after `⊥`, unreachable under `Inv`): arena growth. -/
theorem sat_vals2_mono {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {w w' : U64} {j : Usize}
    {d d' : alloc.vec.Vec (U32 × certcheck_derive.Dom)} {x x' : alloc.vec.Vec (U32 × U64)}
    {r r' : alloc.vec.Vec (U8 × U32 × U32)} {v v' : alloc.vec.Vec (U32 × Bool)} {b bd b' bd' : Bool}
    (h : certcheck_derive.row_saturate_loop2 ar g.epoch g.lits g.vals g.lit_kinds g.unborn g.alive g.goal
      d x r v b bd w j = ok (ar', d', x', r', v', b', bd', w')) :
    ar'.nodes.val <+: T.nodes.val → ar.nodes.val <+: ar'.nodes.val := by
  unfold certcheck_derive.row_saturate_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : BeamcCore.Opt.ssa_sym.sym.Arena × (alloc.vec.Vec (U32 × certcheck_derive.Dom)) ×
        (alloc.vec.Vec (U32 × U64)) × (alloc.vec.Vec (U8 × U32 × U32)) × (alloc.vec.Vec (U32 × Bool)) ×
        Bool × Bool × U64 × Usize) => q.1.nodes.val <+: T.nodes.val → ar.nodes.val <+: q.1.nodes.val)
    (fun (q : BeamcCore.Opt.ssa_sym.sym.Arena × (alloc.vec.Vec (U32 × certcheck_derive.Dom)) ×
        (alloc.vec.Vec (U32 × U64)) × (alloc.vec.Vec (U8 × U32 × U32)) × (alloc.vec.Vec (U32 × Bool)) ×
        Bool × Bool × U64) => q.1.nodes.val <+: T.nodes.val → ar.nodes.val <+: q.1.nodes.val) ?_ ?_ _ _
    (fun _ => List.prefix_refl _) h
  · rintro ⟨a1, d1, x1, r1, v1, b1, bd1, w1, j1⟩ ⟨a2, d2, x2, r2, v2, b2, bd2, w2, j2⟩ P1 hb
    unfold certcheck_derive.row_saturate_loop2.body at hb
    dsimp only at hb P1 ⊢
    hsplit hb
    · hsplit hb
      · simp at hb
      hsplit hb
      · simp at hb
      peel_bind hb as ⟨c, bc⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as ⟨ar1, v4, v5, v6, v7, b4, b5, work1⟩ with hif
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as v8
      ok_inj hb
      obtain ⟨rfl, -⟩ := hb
      intro pa2
      suffices m : a1.nodes.val <+: ar1.nodes.val from (P1 (m.trans pa2)).trans m
      hsplit hif
      · peel_bind hif as n
        peel_bind hif as ⟨ar2, st1, work2⟩ with hm
        try simp only [uncurry_apply_pair] at hif
        peel_bind hif as b3
        ok_inj hif
        obtain ⟨rfl, -⟩ := hif
        cases n with
        | Op op _ _ =>
          dsimp only at hm
          hsplit hm
          · peel_bind hm as i3
            hsplit hm
            · exact (VR.type_inv _ _ _ _ _ _ _ hm pa2).1
            hsplit hm
            · exact (VR.hdr_inv _ _ _ _ _ _ _ hm pa2).1
            hsplit hm
            · exact (VR.hdr_inv _ _ _ _ _ _ _ hm pa2).1
            · ok_inj hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact List.prefix_refl _
          · hsplit hm
            · exact (VR.hdr_inv _ _ _ _ _ _ _ hm pa2).1
            hsplit hm
            · exact (VR.hdr_inv _ _ _ _ _ _ _ hm pa2).1
            · ok_inj hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact List.prefix_refl _
        | _ => dsimp only at hm; ok_inj hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact List.prefix_refl _
      · ok_inj hif
        obtain ⟨rfl, -⟩ := hif
        exact List.prefix_refl _
    · simp at hb
  · rintro ⟨a1, d1, x1, r1, v1, b1, bd1, w1, j1⟩ q P1 hb
    unfold certcheck_derive.row_saturate_loop2.body at hb
    dsimp only at hb P1 ⊢
    hsplit hb
    · hsplit hb
      · ok_inj hb; subst hb; exact P1
      hsplit hb
      · ok_inj hb; subst hb; exact P1
      peel_bind hb as ⟨c, bc⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as ⟨ar1, v4, v5, v6, v7, b4, b5, work1⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as v8
      simp at hb
    · ok_inj hb; subst hb; exact P1

/-- **`AX_SATURATE`** keeps `Inv` and extends the arena. -/
theorem sat_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_derive.St}
    {w w' : U64} (h : certcheck_derive.row_saturate ar g st w = ok (ar', st', w')) :
    ar'.nodes.val <+: T.nodes.val →
    ar.nodes.val <+: ar'.nodes.val ∧ (Sem ρ ar' → Inv ρ σ st → Inv ρ σ st') := by
  intro pT
  unfold certcheck_derive.row_saturate at h
  peel_bind h as nodes
  peel_bind h as ⟨ar1, work1, nodes1⟩ with h1
  try simp only [uncurry_apply_pair] at h
  have m1 : ar1.nodes.val <+: T.nodes.val → ar.nodes.val <+: ar1.nodes.val := by
    intro p1
    hsplit h1
    · peel_bind h1 as n
      peel_bind h1 as ⟨x, y⟩
      try simp only [uncurry_apply_pair] at h1
      peel_bind h1 as ⟨wx, ar2, work2⟩ with hw1
      try simp only [uncurry_apply_pair] at h1
      peel_bind h1 as ⟨wy, ar3, work3⟩ with hw2
      try simp only [uncurry_apply_pair] at h1
      peel_bind h1 as nodes2
      peel_bind h1 as nodes3
      ok_inj h1; obtain ⟨rfl, -⟩ := h1
      have m23 := VR.word _ _ _ _ _ _ hw2 p1
      exact (VR.word _ _ _ _ _ _ hw1 (m23.trans p1)).trans m23
    · ok_inj h1; obtain ⟨rfl, -⟩ := h1; exact List.prefix_refl _
  peel_bind h as nodes2
  peel_bind h as i
  peel_bind h as i2
  peel_bind h as i3
  peel_bind h as limit
  peel_bind h as ⟨st1, work2, changed⟩ with hl
  try simp only [uncurry_apply_pair] at h
  have W : WordSem ρ ar1 → Inv ρ σ st → Inv ρ σ st1 := fun ws hI => sat_rounds_ok ws hI hl
  hsplit h
  · hsplit h
    · rename_i hbot
      peel_bind h as ⟨ar2, v, v1, v2, v3, b, b1, work3⟩ with h2
      try simp only [uncurry_apply_pair] at h
      ok_inj h; obtain ⟨rfl, rfl, rfl⟩ := h
      have m2 := sat_vals2_mono VR h2 pT
      refine ⟨(m1 (m2.trans pT)).trans m2, fun hs hI => ?_⟩
      have hb0 := (W (hs.mono m2).ws hI).2.2
      rw [hb0] at hbot; cases hbot
    · ok_inj h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨m1 pT, fun hs hI => Inv.bad (W hs.ws hI) true⟩
  · peel_bind h as ⟨ar2, v, v1, v2, v3, b, b1, work3⟩ with h3
    try simp only [uncurry_apply_pair] at h
    ok_inj h; obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨m3, k3⟩ := sat_vals_ok VR h3 pT
    exact ⟨(m1 (m3.trans pT)).trans m3, fun hs hI => k3 hs (W (hs.mono m3).ws hI)⟩

/-! ## One step -/

/-- Closes a `{ st with bad := true }` exit of `apply_step`. -/
theorem step_bad_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop}
    {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_derive.St} {w w' : U64}
    (h : ok (ar, { st with bad := true }, w) = ok (ar', st', w')) :
    ar'.nodes.val <+: T.nodes.val →
    ar.nodes.val <+: ar'.nodes.val ∧ (Sem ρ ar' → Inv ρ σ st → Inv ρ σ st') := by
  intro _
  ok_inj h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨List.prefix_refl _, fun _ hI => Inv.bad hI true⟩

theorem step_st_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop}
    {ar ar' T : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_derive.St} {w w' : U64}
    {x : Result certcheck_derive.St}
    (h : (do let st1 ← x; ok (ar, st1, w)) = ok (ar', st', w'))
    (k : ∀ st1, x = ok st1 → ar.nodes.val <+: T.nodes.val → Sem ρ ar → Inv ρ σ st → Inv ρ σ st1) :
    ar'.nodes.val <+: T.nodes.val →
    ar.nodes.val <+: ar'.nodes.val ∧ (Sem ρ ar' → Inv ρ σ st → Inv ρ σ st') := by
  intro pT
  peel_bind h as st1 with h1
  ok_inj h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨List.prefix_refl _, fun hs hI => k _ h1 pT hs hI⟩

macro "step_bad" h:ident : tactic => `(tactic| exact step_bad_ok $h:ident)

/-- Closes the row `match` of `apply_step`: one `split`, then each arm by its own lemma
(all candidate lemmas tried at reducible transparency, so a wrong one fails without unfolding row bodies). -/
macro "step_match" VR:term "," hl:term "," h:ident : tactic =>
  `(tactic| (split at $h:ident <;> first
      | step_bad $h:ident
      | with_reducible exact ($VR).type _ _ _ _ _ _ _ $h:ident
      | with_reducible exact ($VR).type_inv _ _ _ _ _ _ _ $h:ident
      | with_reducible exact ($VR).hdr _ _ _ _ _ _ _ $h:ident
      | with_reducible exact ($VR).hdr_inv _ _ _ _ _ _ _ $h:ident
      | with_reducible exact ($VR).cmp _ _ _ _ _ _ _ $h:ident
      | with_reducible exact ($VR).prim _ _ _ _ _ _ _ $h:ident
      | with_reducible exact sat_ok $VR $h:ident
      | with_reducible exact step_st_ok $h:ident (fun _ h1 _ hs hI => seed_inv hs $hl hI h1)
      | with_reducible exact step_st_ok $h:ident (fun _ h1 _ hs hI => lit_inv hs $hl hI h1)
      | with_reducible exact step_st_ok $h:ident (fun _ h1 _ hs hI => fwd_inv hs.ws hI h1)
      | with_reducible exact step_st_ok $h:ident (fun _ h1 _ hs hI => bwd_inv hs.ws hI h1)
      | with_reducible exact step_st_ok $h:ident (fun _ h1 pT hs hI => ($VR).lit_tag _ _ _ _ h1 pT hs hI)))

set_option maxHeartbeats 400000 in
/-- **One step** (`apply_step`, the closed `match` on the row id) keeps `Inv`, extends the arena. -/
theorem step_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hl : LitsTrue ρ g) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_derive.St} {s : certcheck_derive.Step} {w w' : U64}
    (h : certcheck_derive.apply_step ar g st s w = ok (ar', st', w')) :
    ar'.nodes.val <+: T.nodes.val →
    ar.nodes.val <+: ar'.nodes.val ∧ (Sem ρ ar' → Inv ρ σ st → Inv ρ σ st') := by
  unfold certcheck_derive.apply_step at h
  peel_bind h as ⟨g1, i⟩ with hg
  try simp only [uncurry_apply_pair] at h
  have eg : g1 = g := by hsplit hg <;> (ok_inj hg; exact hg.1.symm)
  rw [eg] at h
  peel_bind h as needs_a
  hsplit h
  · hsplit h
    · step_bad h
    peel_bind h as b
    hsplit h
    · peel_bind h as b1
      hsplit h
      · peel_bind h as b2
        hsplit h
        · peel_bind h as b3
          hsplit h
          · step_match VR, hl, h
          · step_bad h
        · step_bad h
      · step_bad h
    · step_bad h
  · peel_bind h as b
    hsplit h
    · peel_bind h as b1
      hsplit h
      · peel_bind h as b2
        hsplit h
        · step_match VR, hl, h
        · step_bad h
      · step_bad h
    · step_bad h

/-! ## The replay -/

theorem has_val_mem {v : Slice (U32 × Bool)} {cond : U32} {b : Bool}
    (h : certcheck_derive.has_val v cond b = ok true) : (cond, b) ∈ v.val := by
  unfold certcheck_derive.has_val certcheck_derive.has_val_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : Bool × Usize) => q.1 = true → (cond, b) ∈ v.val)
    (fun (r : Bool) => r = true → (cond, b) ∈ v.val) ?_ ?_ _ _ (by intro e; cases e) h rfl
  · rintro ⟨f, i⟩ ⟨f', i'⟩ inv hb
    unfold certcheck_derive.has_val_loop.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · hsplit hb
      · simp at hb
      peel_bind hb as ⟨i2, b1⟩ with hx
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as found1 with hf
      peel_bind hb as i3
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      intro e
      obtain ⟨hlt, he⟩ := BeamcCore.Opt.InterfProofs.sidx_ok _ _ _ hx
      hsplit hf
      · ok_inj hf; subst hf
        have hc : i2 = cond := by assumption
        have hb' : b1 = b := by simpa using e
        subst hc; subst hb'
        rw [he]; exact List.getElem_mem hlt
      · ok_inj hf; subst hf; cases e
    · simp at hb
  · rintro ⟨f, i⟩ r inv hb
    unfold certcheck_derive.has_val_loop.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · hsplit hb
      · ok_inj hb; subst hb; exact inv
      peel_bind hb as ⟨i2, b1⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as found1
      peel_bind hb as i3
      simp at hb
    · ok_inj hb; subst hb; exact inv

theorem vec_push_ok' {α} {v : alloc.vec.Vec α} {x : α} {w : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] :=
  BeamcProofs.Ssa.push_ok _ _ _ h

/-- The copy of `Γ.vals` into the start state (and `Γ`'s fields, returned unchanged). -/
theorem replay_vals_ok {g : certcheck_derive.Gamma} {v : alloc.vec.Vec (U32 × Bool)} {i : Usize}
    {e : U32} {l : certcheck_word.Lits} {gv : alloc.vec.Vec (U32 × Bool)}
    {lk : alloc.vec.Vec (U32 × U64)} {ub al : alloc.vec.Vec U32} {goal : U32}
    {v3 : alloc.vec.Vec (U32 × Bool)} (hv : ∀ p ∈ v.val, p ∈ g.vals.val)
    (h : certcheck_derive.derive_replay_range_loop0 g v i = ok (e, l, gv, lk, ub, al, goal, v3)) :
    e = g.epoch ∧ l = g.lits ∧ gv = g.vals ∧ lk = g.lit_kinds ∧ ub = g.unborn ∧ al = g.alive ∧
      goal = g.goal ∧
      ∀ p ∈ v3.val, p ∈ g.vals.val := by
  unfold certcheck_derive.derive_replay_range_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : alloc.vec.Vec (U32 × Bool) × Usize) => ∀ p ∈ q.1.val, p ∈ g.vals.val)
    (fun (r : U32 × certcheck_word.Lits × alloc.vec.Vec (U32 × Bool) × alloc.vec.Vec (U32 × U64) ×
        alloc.vec.Vec U32 × alloc.vec.Vec U32 × U32 × alloc.vec.Vec (U32 × Bool)) =>
      r.1 = g.epoch ∧ r.2.1 = g.lits ∧ r.2.2.1 = g.vals ∧ r.2.2.2.1 = g.lit_kinds ∧
        r.2.2.2.2.1 = g.unborn ∧ r.2.2.2.2.2.1 = g.alive ∧ r.2.2.2.2.2.2.1 = g.goal ∧
        ∀ p ∈ r.2.2.2.2.2.2.2.val, p ∈ g.vals.val)
    ?_ ?_ _ _ hv h
  · rintro ⟨v1, i1⟩ ⟨v2, i2⟩ inv hb
    unfold certcheck_derive.derive_replay_range_loop0.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · peel_bind hb as p with hp
      peel_bind hb as v1' with hpush
      peel_bind hb as i3
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      intro q hq
      rw [vec_push_ok' hpush] at hq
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
    · peel_bind hb as p
      peel_bind hb as v1'
      peel_bind hb as i3
      simp at hb
    · ok_inj hb; subst hb; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv⟩

/-- The step loop: `Inv` guarded by the current arena being a prefix of `T`. -/
theorem replay_steps_ok {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hl : LitsTrue ρ g) (hT : Sem ρ T)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {steps : Slice certcheck_derive.Step} {e s : Usize}
    {w w' : U64} {st st' : certcheck_derive.St}
    (hI : ar.nodes.val <+: T.nodes.val → Inv ρ σ st)
    (h : certcheck_derive.derive_replay_range_loop1 ar g.epoch g.lits g.vals g.lit_kinds g.unborn
      g.alive g.goal steps e w st s = ok (ar', w', st')) :
    ar'.nodes.val <+: T.nodes.val → Inv ρ σ st' := by
  unfold certcheck_derive.derive_replay_range_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : BeamcCore.Opt.ssa_sym.sym.Arena × U64 × certcheck_derive.St × Usize) =>
      q.1.nodes.val <+: T.nodes.val → Inv ρ σ q.2.2.1)
    (fun (r : BeamcCore.Opt.ssa_sym.sym.Arena × U64 × certcheck_derive.St) =>
      r.1.nodes.val <+: T.nodes.val → Inv ρ σ r.2.2) ?_ ?_ _ _ hI h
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
      peel_bind hb as work1
      peel_bind hb as s1'
      peel_bind hb as ⟨ar1, st1, work2⟩ with hs
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as s2'
      ok_inj hb; obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
      intro pT
      obtain ⟨m, k⟩ := step_ok VR hl hs pT
      exact k (hT.mono pT) (I (m.trans pT))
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
      peel_bind hb as work1
      peel_bind hb as s1'
      peel_bind hb as ⟨ar1, st1, work2⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as s2'
      simp at hb
    · ok_inj hb; subst hb; exact I

/-- The step loop only appends to the arena. -/
theorem replay_steps_prefix {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hl : LitsTrue ρ g)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {steps : Slice certcheck_derive.Step} {e s : Usize}
    {w w' : U64} {st st' : certcheck_derive.St}
    (h : certcheck_derive.derive_replay_range_loop1 ar g.epoch g.lits g.vals g.lit_kinds g.unborn
      g.alive g.goal steps e w st s = ok (ar', w', st')) :
    ar'.nodes.val <+: T.nodes.val → ar.nodes.val <+: ar'.nodes.val := by
  unfold certcheck_derive.derive_replay_range_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : BeamcCore.Opt.ssa_sym.sym.Arena × U64 × certcheck_derive.St × Usize) =>
      q.1.nodes.val <+: T.nodes.val → ar.nodes.val <+: q.1.nodes.val)
    (fun (r : BeamcCore.Opt.ssa_sym.sym.Arena × U64 × certcheck_derive.St) =>
      r.1.nodes.val <+: T.nodes.val → ar.nodes.val <+: r.1.nodes.val) ?_ ?_ _ _
    (fun _ => List.prefix_refl _) h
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
      peel_bind hb as work1
      peel_bind hb as s1'
      peel_bind hb as ⟨ar1, st1, work2⟩ with hs
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as s2'
      ok_inj hb; obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
      intro pa2
      have m := (step_ok VR hl hs pa2).1
      exact (I (m.trans pa2)).trans m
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
      peel_bind hb as work1
      peel_bind hb as s1'
      peel_bind hb as ⟨ar1, st1, work2⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as s2'
      simp at hb
    · ok_inj hb; subst hb; exact I

/-- **`derive_prefix`.** The replay only appends to the arena. -/
theorem derive_prefix {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hl : LitsTrue ρ g)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {steps : Slice certcheck_derive.Step}
    {first e : Usize} {w w' : U64} {st : certcheck_derive.St}
    (h : certcheck_derive.derive_replay_range ar g steps first e w = ok (st, T, w')) :
    ar.nodes.val <+: T.nodes.val := by
  unfold certcheck_derive.derive_replay_range at h
  obtain ⟨⟨i, l, v, v1, v2, va, i1, v3⟩, h0, h2⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  try simp only [uncurry_apply_pair] at h2
  obtain ⟨e0, e1, e2, e3, e4, e6, e5, -⟩ := replay_vals_ok (by intro p hp; simp at hp) h0
  clear h0
  subst e0 e1 e2 e3 e4 e6 e5
  obtain ⟨b, -, h3⟩ := (bind_eq_ok _ _ _).mp h2
  clear h2
  obtain ⟨b1, -, h4⟩ := (bind_eq_ok _ _ _).mp h3
  clear h3
  obtain ⟨⟨ar1, work1, st1⟩, h1, h5⟩ := (bind_eq_ok _ _ _).mp h4
  clear h4
  try simp only [uncurry_apply_pair] at h5
  have hT1 : ar1 = T := by hsplit h5 <;> (ok_inj h5; exact h5.2.1)
  subst hT1
  exact replay_steps_prefix VR hl h1 (List.prefix_refl _)

/-- **`derive_inv`.** Under a model `ρ` of the replay's final arena `T` (`Sem`), true literals
(`LitsTrue`), true value premises (`Γ.vals` under `σ`) and the value rows' soundness (`ValRows`),
the replay's final state keeps `Inv`: in particular it never derives `⊥` (`bottom = false`) and
every value fact it records is true under `σ`. -/
theorem derive_inv {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hl : LitsTrue ρ g) (hv : ∀ p ∈ g.vals.val, σ p.1.val p.2)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (hT : Sem ρ T) {steps : Slice certcheck_derive.Step}
    {first e : Usize} {w w' : U64} {st : certcheck_derive.St}
    (h : certcheck_derive.derive_replay_range ar g steps first e w = ok (st, T, w')) :
    Inv ρ σ st := by
  unfold certcheck_derive.derive_replay_range at h
  obtain ⟨⟨i, l, v, v1, v2, va, i1, v3⟩, h0, h2⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  try simp only [uncurry_apply_pair] at h2
  obtain ⟨e0, e1, e2, e3, e4, e6, e5, hv3⟩ := replay_vals_ok (by intro p hp; simp at hp) h0
  clear h0
  subst e0 e1 e2 e3 e4 e6 e5
  obtain ⟨b, -, h3⟩ := (bind_eq_ok _ _ _).mp h2
  clear h2
  obtain ⟨b1, -, h4⟩ := (bind_eq_ok _ _ _).mp h3
  clear h3
  obtain ⟨⟨ar1, work1, st1⟩, h1, h5⟩ := (bind_eq_ok _ _ _).mp h4
  clear h4
  try simp only [uncurry_apply_pair] at h5
  have I1 := replay_steps_ok VR hl hT (fun _ => ⟨⟨fun p hp => by simp at hp,
    fun p hp => by simp at hp, fun t ht => by simp at ht⟩, fun p hp => hv p (hv3 p hp), rfl⟩) h1
  have hT1 : ar1 = T := by hsplit h5 <;> (ok_inj h5; exact h5.2.1)
  have I' := I1 (by rw [hT1])
  hsplit h5 <;> (ok_inj h5; obtain ⟨e6, -⟩ := h5) <;> (rw [← e6]; first | exact I' | exact Inv.bad I' true)

/-- **`derive_sound`.** Under the premises of `derive_inv`, a replay that `concludes`
`cond = holds` has `σ cond holds`. -/
theorem derive_sound {ρ : Nat → BitVec 64} {σ : Nat → Bool → Prop} {g : certcheck_derive.Gamma}
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (VR : ValRows ρ σ g T) (hl : LitsTrue ρ g) (hv : ∀ p ∈ g.vals.val, σ p.1.val p.2)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} (hT : Sem ρ T) {steps : Slice certcheck_derive.Step}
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
  have hm := has_val_mem (v := st.vals.deref) (by exact hc)
  have dv : (alloc.vec.Vec.deref st.vals).val = st.vals.val := by
    show (Slice.from st.vals.val st.vals.property).val = st.vals.val
    rw [Slice.from_val]
  rw [dv] at hm
  exact I.2.1 _ hm

end BeamcProofs.RouteB.Derive
