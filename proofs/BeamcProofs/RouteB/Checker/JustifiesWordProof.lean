import BeamcProofs.RouteB.Checker.JustifiesWord
import BeamcProofs.RouteB.Derive.DerivePathVal
import BeamcProofs.SsaSym.SrcWalk

/-! # `JustifiesWord` (rule 9, word layer): the proof (B3)

`Const` and `FromTgtWord` are the lemmas of `JustifiesWord.lean`; `Derive` is `derive_sound` with
`σ := CondTrue V ar' ρ` on the Γ that `derive_run` builds (the epoch's `lit_at` literals; `vals` =
`ps.decided`). The value rows' soundness stays the named premise `ValRows`. -/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Derive (ValRows derive_sound derive_prefix sem_of_pathVal vec_push_ok')
open BeamcProofs.Ssa (bind_eq_ok)

/-- `lit_ep_of ps step` reads an entry `(step, lit, pol, ep)` of `ps.lit_at`. -/
theorem lit_ep_of_mem {ps : certcheck_mach.path_check.P} {step : Std.U32}
    {x : Std.U32 × Bool × Std.U32}
    (h : certcheck_mach.path_check.lit_ep_of ps step = ok (some x)) :
    ∃ e ∈ ps.lit_at.val, e.2.1 = x.1 ∧ e.2.2.1 = x.2.1 ∧ e.2.2.2 = x.2.2 := by
  unfold certcheck_mach.path_check.lit_ep_of certcheck_mach.path_check.lit_ep_of_loop at h
  let P : Option (Std.U32 × Bool × Std.U32) → Prop := fun o =>
    ∀ x, o = some x → ∃ e ∈ ps.lit_at.val, e.2.1 = x.1 ∧ e.2.2.1 = x.2.1 ∧ e.2.2.2 = x.2.2
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun (q : Option (Std.U32 × Bool × Std.U32) × Std.Usize) => P q.1) P ?_ ?_ _ _
    (by intro x hx; cases hx) h
  · exact key x rfl
  · rintro ⟨o1, i1⟩ ⟨o2, i2⟩ I hb
    unfold certcheck_mach.path_check.lit_ep_of_loop.body at hb
    dsimp only at hb I ⊢
    hsplit hb
    · peel_bind hb as ⟨s0, l0, b0, e0⟩ with hx
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as o3 with ho
      peel_bind hb as i3
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      intro y hy
      hsplit ho
      · ok_inj ho; subst ho
        cases hy
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        exact ⟨_, he ▸ List.getElem_mem hlt, rfl, rfl, rfl⟩
      · ok_inj ho; subst ho; exact I y hy
    · simp at hb
  · rintro ⟨o1, i1⟩ r I hb
    unfold certcheck_mach.path_check.lit_ep_of_loop.body at hb
    dsimp only at hb I ⊢
    hsplit hb
    · peel_bind hb as ⟨s0, l0, b0, e0⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as o3
      peel_bind hb as i3
      simp at hb
    · ok_inj hb; subst hb; exact I

/-- `derive_run`'s literal loop: it returns `ps.decided` / `ps.alive` unchanged, and every literal it
collects is an entry of `ps.lit_at` of epoch `ep`. -/
theorem run_loop0_ok {ps : certcheck_mach.path_check.P} {ep : Std.U32} {l : certcheck_word.Lits}
    {i : Std.Usize} {env rd lits la bars nb np nd stp epc bifs mem hp hp0 br dec al l2}
    (h : certcheck_mach.path_check.derive_run_loop0 ps ep l i =
      ok (env, rd, lits, la, bars, nb, np, nd, stp, epc, bifs, mem, hp, hp0, br, dec, al, l2)) :
    dec = ps.decided ∧ al = ps.alive ∧
      ∀ p ∈ (l2 : certcheck_word.Lits).v.val, p ∈ l.v.val ∨
        ∃ e ∈ ps.lit_at.val, e.2.2.2 = ep ∧ p = (e.2.1, e.2.2.1) := by
  unfold certcheck_mach.path_check.derive_run_loop0 at h
  let I : certcheck_word.Lits → Prop := fun l' =>
    ∀ p ∈ l'.v.val, p ∈ l.v.val ∨ ∃ e ∈ ps.lit_at.val, e.2.2.2 = ep ∧ p = (e.2.1, e.2.2.1)
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun (q : certcheck_word.Lits × Std.Usize) => I q.1)
    (fun r => match r with
      | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, dec', al', l') =>
        dec' = ps.decided ∧ al' = ps.alive ∧ I l') ?_ ?_ _ _
    (fun p hp => .inl hp) h
  · exact key
  · rintro ⟨l1, i1⟩ ⟨l3, i3⟩ J hb
    unfold certcheck_mach.path_check.derive_run_loop0.body at hb
    dsimp only at hb J ⊢
    hsplit hb
    · peel_bind hb as ⟨s0, n0, b0, e0⟩ with hx
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as l4 with hl4
      peel_bind hb as i4
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      intro p hp
      hsplit hl4
      · rename_i hep
        unfold certcheck_word.Lits.push at hl4
        peel_bind hl4 as v with hv
        ok_inj hl4; subst hl4
        rw [vec_push_ok' hv] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact J p hp
        · rw [List.mem_singleton] at hp; subst hp
          obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
          exact .inr ⟨_, he ▸ List.getElem_mem hlt, hep, rfl⟩
      · ok_inj hl4; subst hl4; exact J p hp
    · simp at hb
  · rintro ⟨l1, i1⟩ r J hb
    unfold certcheck_mach.path_check.derive_run_loop0.body at hb
    dsimp only at hb J ⊢
    hsplit hb
    · peel_bind hb as ⟨s0, n0, b0, e0⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as l4
      peel_bind hb as i4
      simp at hb
    · ok_inj hb; subst hb; exact ⟨rfl, rfl, J⟩

/-- `derive_run`'s copy loops (decided, then facts): every entry is from the source or the start. -/
theorem run_loop1_ok {v v1 out : alloc.vec.Vec (Std.U32 × Bool)} {j : Std.Usize}
    (h : certcheck_mach.path_check.derive_run_loop1 v v1 j = ok out) :
    ∀ p ∈ out.val, p ∈ v1.val ∨ p ∈ v.val := by
  unfold certcheck_mach.path_check.derive_run_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : alloc.vec.Vec (Std.U32 × Bool) × Std.Usize) => ∀ p ∈ q.1.val, p ∈ v1.val ∨ p ∈ v.val)
    (fun (r : alloc.vec.Vec (Std.U32 × Bool)) => ∀ p ∈ r.val, p ∈ v1.val ∨ p ∈ v.val) ?_ ?_ _ _
    (fun p hp => .inl hp) h
  · rintro ⟨a, i1⟩ ⟨a2, i2⟩ J hb
    unfold certcheck_mach.path_check.derive_run_loop1.body at hb
    dsimp only at hb J ⊢
    hsplit hb
    · peel_bind hb as p0 with hx
      peel_bind hb as a3 with hpush
      peel_bind hb as i3
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      intro p hp
      rw [vec_push_ok' hpush] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact J p hp
      · rw [List.mem_singleton] at hp; subst hp
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        exact .inr (he ▸ List.getElem_mem hlt)
    · simp at hb
  · rintro ⟨a, i1⟩ r J hb
    unfold certcheck_mach.path_check.derive_run_loop1.body at hb
    dsimp only at hb J ⊢
    hsplit hb
    · peel_bind hb as p0
      peel_bind hb as a3
      peel_bind hb as i3
      simp at hb
    · ok_inj hb; subst hb; exact J

private theorem clone_u32' (v : alloc.vec.Vec Std.U32) :
    alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := core.clone.CloneU32.clone) (fun x _ => rfl))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone core.clone.CloneU32.clone v.slice) _ = _
  rw [copied, Std.bind_ok]

/-- `alive_at ps ep` (WORD-ALIVE) returns the leaves of an entry of `ps.alive` for `ep`. -/
theorem alive_at_mem {ps : certcheck_mach.path_check.P} {ep : Std.U32} {v : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.alive_at ps ep = ok v) :
    ∀ x ∈ v.val, PAlive ps ep x.val := by
  unfold certcheck_mach.path_check.alive_at certcheck_mach.path_check.alive_at_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : alloc.vec.Vec Std.U32 × Std.Usize) => ∀ x ∈ q.1.val, PAlive ps ep x.val)
    (fun (r : alloc.vec.Vec Std.U32) => ∀ x ∈ r.val, PAlive ps ep x.val) ?_ ?_ _ _
    (by intro x hx; simp at hx) h
  · rintro ⟨o1, i1⟩ ⟨o2, i2⟩ J hb
    unfold certcheck_mach.path_check.alive_at_loop.body at hb
    dsimp only at hb J ⊢
    hsplit hb
    · peel_bind hb as ⟨e0, l0⟩ with hx
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as o3 with ho
      peel_bind hb as i3
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      intro y hy
      hsplit ho
      · rename_i hep
        rw [clone_u32'] at ho
        ok_inj ho; subst ho
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        exact ⟨_, he ▸ List.getElem_mem hlt, hep, y, hy, rfl⟩
      · ok_inj ho; subst ho; exact J y hy
    · simp at hb
  · rintro ⟨o1, i1⟩ r J hb
    unfold certcheck_mach.path_check.alive_at_loop.body at hb
    dsimp only at hb J ⊢
    hsplit hb
    · peel_bind hb as ⟨e0, l0⟩
      try simp only [uncurry_apply_pair] at hb
      peel_bind hb as o3
      peel_bind hb as i3
      simp at hb
    · ok_inj hb; subst hb; exact J

/-- **`justifiesWord_fromTgtWord`** (lead 16:31: U1-NV (a) through R3's restriction of `exc_decide`
to `FromTgtWord` decisions): `JustifiesWord` for a `FromTgtWord` decision, with **no** value-row
premise. On a word node only the transitional `W_LIT_SAME` accepts, and the condition is then the
decision literal itself, so the literal premise gives its word; the arena is unchanged. -/
theorem justifiesWord_fromTgtWord
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P} {px : certfmt.PathExt}
    {step first count : Std.U32} {rule : Std.U16} {node : Std.U32} {holds : Bool} {w : Std.U64}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {w' : Std.U64}
    (h : certcheck_mach.path_check.justifies ar ps px (.FromTgtWord step rule first count) node holds w
      = ok (true, ar', w'))
    (hw : IsWordNode ar node.val) (ρ : Nat → BitVec 64) (ep : Std.U32)
    (hep : DecisionEpoch ps (.FromTgtWord step rule first count) ep)
    (hlit : ∀ e ∈ ps.lit_at.val, e.2.2.2 = ep → LitTrue ρ e.2.1.val e.2.2.1) :
    ar.nodes.val <+: ar'.nodes.val ∧ ρ node.val = BeamcProofs.Sim.boolWord holds := by
  obtain ⟨rfl, ep', hlep⟩ := justifies_fromTgtWord_word h hw
  obtain ⟨l0, pol0, hep⟩ := hep
  rw [hep] at hlep
  have hx := Result.ok_injective hlep
  simp only [Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  obtain ⟨e, he, e1, e2, e3⟩ := lit_ep_of_mem hep
  refine ⟨List.prefix_refl _, ?_⟩
  have := hlit e he e3
  unfold LitTrue at this
  rw [e1, e2] at this; exact this

/-- **Named premise `ValRowsWord f V`** (row `DERIVE-VALROWS`, RULES §DERIVE.10): the value rows,
run on arenas below the final arena `T` of an accepted replay, keep `CondTrue V T ρ`, for every
valuation `(Ew, ρ)` coherent over `T` (`PathVal`) in epoch `ep` with `ValSem f V T Ew`, and for the
Γ `derive_run` builds: its literals true under `ρ` and no literal-pool kinds (`lit_kinds = []`,
`certcheck_mach.rs` `derive_run`; Fable 16:03 P1-1). Expected to
hold because `PathVal` + `ValSem` tie `ρ` on every live value node of the epoch to the word of `V`'s
value (wexpand), which is exactly what a row moving a fact between the layers needs, and the
arena-prefix restriction keeps every row's node indices those of `T`. -/
def ValRowsWord (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) : Prop :=
  ∀ (T : BeamcCore.Opt.ssa_sym.sym.Arena) (Ew : WEnv) (ρ : Nat → BitVec 64) (ep : Std.U32)
    (g : certcheck_derive.Gamma),
    PathVal (wArena T) Ew ρ → Ew.epoch = ep.val → ValSem f V T Ew →
    (∀ x ∈ g.alive.val, Ew.live x.val) → g.epoch = ep →
    (∀ p ∈ g.lits.v.val, ρ p.1.val = BeamcProofs.Sim.boolWord p.2) → g.lit_kinds.val = [] →
    ValRows ρ (CondTrue V T ρ) g T

/-- **`justifiesWord`** (rule 9, word layer). Named premise: `ValRowsWord` (the value rows). -/
theorem justifiesWord {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    (VR : ValRowsWord f V) :
    JustifiesWord f V := by
  intro ar ps px d node holds w ar' w' h nov hw Ew ρ ep hep pv hEw vs hal hlit hdec
  cases d with
  | Const => exact absurd hw (justifies_const_not_word h)
  | FromTgtWord step rule first count =>
    obtain ⟨rfl, ep', hlep⟩ := justifies_fromTgtWord_word h hw
    obtain ⟨l0, pol0, hep⟩ := hep
    rw [hep] at hlep
    have hx := Result.ok_injective hlep
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    obtain ⟨e, he, e1, e2, e3⟩ := lit_ep_of_mem hep
    refine ⟨List.prefix_refl _, ?_⟩
    have := hlit e he e3
    unfold LitTrue at this
    rw [e1, e2] at this; exact this
  | Derive step first count =>
    unfold certcheck_mach.path_check.justifies at h
    unfold certcheck_mach.path_check.derive_decision at h
    obtain ⟨⟨o, ar1, work1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    try simp only [uncurry_apply_pair] at h
    cases o with
    | none => simp at h
    | some st =>
      obtain ⟨b, hc, h⟩ := (bind_eq_ok _ _ _).mp h
      ok_inj h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold certcheck_mach.path_check.derive_run at hr
      obtain ⟨o, ho, hr⟩ := (bind_eq_ok _ _ _).mp hr
      cases o with
      | none => simp at hr
      | some x =>
        obtain ⟨lit, pol, ep0⟩ := x
        try dsimp only at hr
        obtain ⟨l0', pol0', hep'⟩ := hep
        rw [hep'] at ho
        have hx := Result.ok_injective ho
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨-, -, rfl⟩ := hx
        peel_bind hr as i0
        peel_bind hr as i1
        peel_bind hr as iend
        hsplit hr
        · simp at hr
        peel_bind hr as lnew with hnew
        peel_bind hr as av with hav
        peel_bind hr as ⟨env, rd, lits, la, bars, nb, np, nd, stp, epc, bifs, mem, hp, hp0, br,
          dec, al, l2⟩ with h0
        try simp only [uncurry_apply_pair] at hr
        peel_bind hr as v10 with h1
        peel_bind hr as v11
        peel_bind hr as i10
        peel_bind hr as ⟨st', ar2, work2⟩ with hrep
        try simp only [uncurry_apply_pair] at hr
        hsplit hr
        · simp at hr
        ok_inj hr
        simp only [Option.some.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        unfold certcheck_word.Lits.new at hnew
        ok_inj hnew; subst hnew
        obtain ⟨rfl, rfl, hl2⟩ := run_loop0_ok h0
        have hl : ∀ p ∈ l2.v.val, ρ p.1.val = BeamcProofs.Sim.boolWord p.2 := by
          intro p hp
          rcases hl2 p hp with hp | ⟨e, he, e3, rfl⟩
          · simp at hp
          · have := hlit e he e3
            unfold LitTrue at this; exact this
        have hv : ∀ p ∈ v10.val, CondTrue V ar2 ρ p.1.val p.2 := by
          intro p hp
          rcases run_loop1_ok h1 p hp with hp | hp
          · simp at hp
          · exact hdec p hp
        have galive : ∀ x ∈ av.val, Ew.live x.val := fun x hx => hal _ (alive_at_mem hav x hx)
        have hT := sem_of_pathVal pv
        have hs := derive_sound (VR ar2 Ew ρ ep _ pv hEw vs (by exact galive) (by rfl) (by exact hl) (by rfl)) (by exact hl) (by exact hv) hT hrep hc
        have hpre := derive_prefix (VR ar2 Ew ρ ep _ pv hEw vs (by exact galive) (by rfl) (by exact hl) (by rfl)) (by exact hl) hrep
        refine ⟨hpre, ?_⟩
        obtain ⟨n, wd, hn, ha⟩ := hw
        have hw' : IsWordNode ar2 node.val := ⟨n, wd, getElem?_of_prefix hpre hn, ha⟩
        rcases hs with ⟨hnw, -⟩ | ⟨-, hρ⟩
        · exact absurd hw' hnw
        · exact hρ
  | _ =>
    exfalso
    unfold certcheck_mach.path_check.justifies at h
    simp at h

/-- **Link** (Fable 12-17 01:54 P2-1): rule 8's walk invariant `DecidedTrue` gives the value-layer
disjunct of rule 9's `CondTrue` for every decided entry on a non-word node, so one fact about
`decided` serves both `JustifiesFails` and `JustifiesWord`. -/
theorem condTrue_of_decidedTrue {E : BeamcProofs.SsaSym.Env} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} (ρ : Nat → BitVec 64)
    (h : BeamcProofs.SsaSym.Ext.DecidedTrue E (BeamcProofs.SsaSym.Ext.absArena ar) ps) :
    ∀ p ∈ ps.decided.val, ¬ IsWordNode ar p.1.val → CondTrue E ar ρ p.1.val p.2 := by
  intro p hp hnw
  refine .inl ⟨hnw, h p hp ?_⟩
  rintro ⟨w, hw⟩
  apply hnw
  simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, Option.map_eq_some_iff] at hw
  obtain ⟨n, hn, hw⟩ := hw
  exact ⟨n, w, hn, hw⟩

end BeamcProofs.RouteB.Cut.Word
