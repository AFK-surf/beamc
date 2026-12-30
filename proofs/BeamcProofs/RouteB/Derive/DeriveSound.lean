import BeamcProofs.RouteB.Checker.WordRuleRun
import BeamcProofs.RouteB.Derive.DeriveReplay

/-! # The `Derive` branch of a decision (DECIDE-SOUND (b); B3)

`derive_decision` builds `Γ` from the walk's records (the epoch's target literals, the src decisions
made, the last collection, the alive leaves), replays the certificate's steps and accepts when they
conclude the condition. Everything `Γ` holds is true of the run, so what the replay concludes is
(`derive_sound`), and the condition has a value: `DeriveSoundThm`.
-/

namespace BeamcProofs.RouteB.Derive

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.SsaSym.W (WEnv)
open BeamcProofs.RouteB.Cut
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)

/-- `Γ.lits`: literals `ps.lit_at` records at the epoch. -/
theorem run_lits_ok {v : alloc.vec.Vec (U32 × U32 × Bool × U32)} {ep : U32} {l l' : certcheck_word.Lits}
    {i : Usize} (h0 : ∀ p ∈ l.v.val, ∃ step, (step, p.1, p.2, ep) ∈ v.val)
    (h : certcheck_mach.path_check.derive_run_loop0 v ep l i = ok l') :
    ∀ p ∈ l'.v.val, ∃ step, (step, p.1, p.2, ep) ∈ v.val := by
  unfold certcheck_mach.path_check.derive_run_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : certcheck_word.Lits × Usize) => ∀ p ∈ q.1.v.val, ∃ step, (step, p.1, p.2, ep) ∈ v.val)
    (fun (r : certcheck_word.Lits) => ∀ p ∈ r.v.val, ∃ step, (step, p.1, p.2, ep) ∈ v.val)
    ?_ ?_ _ _ h0 h
  · rintro ⟨l1, i1⟩ ⟨l2, i2⟩ inv hb
    unfold certcheck_mach.path_check.derive_run_loop0.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · pb hb as ⟨stp, n, b, e⟩ with hx
      try simp only [uncurry_apply_pair] at hb
      pb hb as l3 with hl
      pb hb as i4
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      hsplit hl
      · rename_i he
        unfold certcheck_word.Lits.push at hl
        pb hl as v' with hv
        ok_inj hl
        intro p hp
        have hp' : p ∈ v'.val := by rw [← hl] at hp; exact hp
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv] at hp'
        rcases List.mem_append.mp hp' with hp' | hp'
        · exact inv p hp'
        · rw [List.mem_singleton] at hp'
          obtain ⟨hlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
          refine ⟨stp, ?_⟩
          rw [hp', ← he, hget]; exact List.getElem_mem hlt
      · ok_inj hl; subst hl; exact inv
    · simp at hb
  · rintro ⟨l1, i1⟩ r inv hb
    unfold certcheck_mach.path_check.derive_run_loop0.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · pb hb as ⟨stp, n, b, e⟩
      try simp only [uncurry_apply_pair] at hb
      pb hb as l3
      pb hb as i4
      simp at hb
    · ok_inj hb; subst hb; exact inv

/-- `Γ.vals`: the src decisions recorded. -/
theorem run_vals_ok {v v1 v2 : alloc.vec.Vec (U32 × Bool)} {j : Usize}
    (h0 : ∀ p ∈ v1.val, p ∈ v.val)
    (h : certcheck_mach.path_check.derive_run_loop1 v v1 j = ok v2) : ∀ p ∈ v2.val, p ∈ v.val := by
  unfold certcheck_mach.path_check.derive_run_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (q : alloc.vec.Vec (U32 × Bool) × Usize) => ∀ p ∈ q.1.val, p ∈ v.val)
    (fun (r : alloc.vec.Vec (U32 × Bool)) => ∀ p ∈ r.val, p ∈ v.val) ?_ ?_ _ _ h0 h
  · rintro ⟨w1, i1⟩ ⟨w2, i2⟩ inv hb
    unfold certcheck_mach.path_check.derive_run_loop1.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · pb hb as p with hp
      pb hb as w3 with hpush
      pb hb as j1
      ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
      intro q hq
      rw [BeamcProofs.Ssa.push_ok _ _ _ hpush] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact inv q hq
      · rw [List.mem_singleton] at hq; subst hq
        obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
        rw [he]; exact List.getElem_mem hlt
    · simp at hb
  · rintro ⟨w1, i1⟩ r inv hb
    unfold certcheck_mach.path_check.derive_run_loop1.body at hb
    dsimp only at hb inv ⊢
    hsplit hb
    · pb hb as p
      pb hb as w3
      pb hb as j1
      simp at hb
    · ok_inj hb; subst hb; exact inv

/-- **What an accepted `derive_decision` replayed**: the `Γ` it built, and the state that concludes. -/
theorem derive_decision_spec {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {step first count cond : U32} {holds : Bool} {work work' : U64}
    {lit ep : U32} {pol : Bool}
    (h : certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work
      = ok (true, T, work'))
    (hlit : certcheck_mach.path_check.lit_ep_of ps step = ok (some (lit, pol, ep))) :
    ∃ (g : certcheck_derive.Gamma) (steps : Slice BeamcCore.Opt.certcheck_derive.Step)
      (i e : Usize) (st : certcheck_derive.St),
      certcheck_derive.derive_replay_range ar g steps i e work = ok (st, T, work') ∧
      certcheck_derive.concludes st cond holds = ok true ∧ g.epoch = ep ∧
      certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref ps.gc_epochs) ep = ok g.floor ∧
      certcheck_mach.path_check.alive_at ps ep = ok g.alive ∧
      (∀ p ∈ g.lits.v.val, ∃ step, (step, p.1, p.2, ep) ∈ ps.lit_at.val) ∧
      ∀ p ∈ g.vals.val, p ∈ ps.decided.val := by
  unfold certcheck_mach.path_check.derive_decision at h
  pb h as ⟨o, ar1, work1⟩ with hr
  try simp only [uncurry_apply_pair] at h
  cases o with
  | none => ok_inj h; exact absurd h.1 (by simp)
  | some st =>
  try dsimp only at h
  pb h as b with hc
  ok_inj h
  obtain ⟨rfl, rfl, rfl⟩ := h
  unfold certcheck_mach.path_check.derive_run at hr
  pb hr as o with ho
  rw [hlit] at ho
  ok_inj ho
  subst ho
  first | simp only [uncurry_apply_pair] at hr | dsimp only at hr | skip
  pb hr as b with hb
  hsplit hr
  swap
  · ok_inj hr; exact absurd hr.1 (by simp)
  pb hr as i with hi
  pb hr as i1 with hi1
  pb hr as e with he
  hsplit hr
  · ok_inj hr; exact absurd hr.1 (by simp)
  pb hr as floor with hfloor
  pb hr as l with hl
  pb hr as alv with halv
  pb hr as l1 with hl1
  pb hr as v1 with hv1
  pb hr as v2 with hv2
  pb hr as i3 with hi3
  pb hr as ⟨st1, ar2, work2⟩ with hd
  try simp only [uncurry_apply_pair] at hr
  hsplit hr
  · ok_inj hr; exact absurd hr.1 (by simp)
  ok_inj hr
  obtain ⟨e1, e2, e3⟩ := hr
  first | subst e1 | (have e1' := Option.some.inj e1; subst e1')
  subst e2
  subst e3
  refine ⟨_, _, _, _, _, hd, hc, rfl, hfloor, halv, ?_, ?_⟩
  · refine run_lits_ok ?_ hl1
    unfold certcheck_word.Lits.new at hl
    ok_inj hl
    subst hl
    intro p hp; simp at hp
  · exact run_vals_ok (by intro p hp; simp at hp) hv1

/-- **`DeriveSoundThm`**: an accepted DERIVE decision is the condition's value. -/
theorem derive_decision_sound {Side : Word.SideT} (hwx : Word.WexpandSoundThm Side) :
    Word.DeriveSoundThm Side := by
  intro ar ps px step first count cond holds work T work' lit pol ep f V E ρ h hov hlit hp hep vs ent
    wf hsome dec facts
  obtain ⟨g, steps, i, e, st, hd, hc, rfl, hfloor, halv, hlits, hvals⟩ := derive_decision_spec h hlit
  obtain ⟨tl, -, side⟩ := ent g.lits hlits
  obtain ⟨lo, top, hyo, hol⟩ := facts.view
  have c : RowCtx Side f V E ρ T g :=
    { hp := hp
      hov := hov
      hep := hep
      vs := vs
      lits := tl
      wf := wf
      side := side _
      live := Word.alive_deref (facts.alive _ halv)
      view := Wexpand.viewAgreesAll_of hyo hol
      cmp := fun j k a b en n x hr hn hk hx hen hnn h1 h2 => by
        obtain ⟨p, hpm, hreach⟩ := hr
        obtain ⟨s, hs⟩ := hlits p hpm
        exact facts.cmp _ hfloor p.1 j k a b en n x ⟨s, p.2, hs⟩ hreach hn hk hx hen hnn h1 h2
      vals := fun p hpm => dec p (hvals p hpm) }
  have VR : ValRows ρ (ValTrue V T) g T :=
    ⟨row_type_ok hwx c, row_type_inv_ok hwx c, row_hdr_ok hwx c, row_cmp_ok hwx c⟩
  have key : ValTrue V T cond.val holds :=
    derive_sound VR tl (fun p hpm => (c.vals p hpm).true) (sem_of_pathVal hp) hd hc
  obtain ⟨⟨t, v⟩, hv⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨rfl, hF, hD⟩ := vs.sem _ _ _ hv
  refine Word.condIs_of hv ?_
  by_cases hn : ∃ o a b, T.nodes.val[cond.val]? = some (.Fails o a b)
  · obtain ⟨b, rfl, hb⟩ := hF hn
    rw [key.2.1 b hb]
  · exact key.1 v ((hD hn).resolve_right (key.2.2 _ _))

end BeamcProofs.RouteB.Derive
