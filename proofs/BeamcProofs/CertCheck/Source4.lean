import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.RouteB.Checker.WexpandLoop
import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.CertCheck.Tactics

/-! # `source4_facts` (DERIVE source 4) only grows the arena and adds src facts

R3's `source4_facts` (`certcheck_mach.rs`, `207ee2fa`) runs in the walk preamble after
`mark_readable`: for every readable, unbound `Term`-lane value it interns `Val u` and pushes the
type / arity tests `vals[u]` states onto `P.facts`. What the preamble's users need of it
(`CutContract.StartRun`): the arena grows (`ar0` stays a prefix, `overflow` is kept, LV 12-16 08:45)
and the rest of `P` is unchanged.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.Source4

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Cut.Wexpand (Grows)

private theorem intern_grows' {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) : Grows ar ar' := by
  obtain ⟨p, -, o⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
  exact ⟨p, o⟩

/-- One iteration's arena work: the arena grows. -/
private theorem step_grows {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals : Slice BeamcCore.Opt.witness.ValFact} {a : BeamcCore.Opt.ssa_sym.sym.Arena}
    {p : certcheck_mach.path_check.P} {u : Usize} {x' : BeamcCore.Opt.ssa_sym.sym.Arena ×
      certcheck_mach.path_check.P × Usize}
    (step : certcheck_mach.path_check.source4_facts_loop.body f vals a p u = ok (cont x')) :
    Grows a x'.1 ∧ ∃ fs, x'.2.1 = { p with facts := fs } := by
  unfold certcheck_mach.path_check.source4_facts_loop.body at step
  try dsimp only at step
  split at step
  case isFalse => ok_inj step
  split at step
  case isFalse => ok_inj step
  split at step
  case isFalse => ok_inj step
  split at step
  case isFalse => ok_inj step
  obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨⟨ar1, v⟩, hbig, step⟩ := (bind_eq_ok _ _ _).mp step
  try dsimp only at step
  obtain ⟨u1, -, step⟩ := (bind_eq_ok _ _ _).mp step
  ok_inj step
  subst step
  refine ⟨?_, _, rfl⟩
  dsimp only
  split at hbig
  case isFalse => ok_inj hbig; obtain ⟨rfl, -⟩ := hbig; exact Grows.refl _
  obtain ⟨i4, -, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
  split at hbig
  case isFalse => ok_inj hbig; obtain ⟨rfl, -⟩ := hbig; exact Grows.refl _
  obtain ⟨vt, -, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
  obtain ⟨b1, -, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
  split at hbig
  case isFalse => ok_inj hbig; obtain ⟨rfl, -⟩ := hbig; exact Grows.refl _
  obtain ⟨i5, -, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
  obtain ⟨⟨v1, ar2⟩, hv, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
  try dsimp only at hbig
  have g2 : Grows a ar2 := intern_grows' (by simpa [ssa_sym.sym.Arena.val] using hv)
  obtain ⟨vf, -, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
  obtain ⟨code, -, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
  obtain ⟨⟨ar3, v2⟩, h3, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
  try dsimp only at hbig
  have g3 : Grows ar2 ar3 := by
    split at h3
    · obtain ⟨i6, -, h3⟩ := (bind_eq_ok _ _ _).mp h3
      obtain ⟨⟨c, ar4⟩, hc, h3⟩ := (bind_eq_ok _ _ _).mp h3
      try dsimp only at h3
      obtain ⟨v3, -, h3⟩ := (bind_eq_ok _ _ _).mp h3
      ok_inj h3
      obtain ⟨rfl, -⟩ := h3
      exact intern_grows' hc
    · ok_inj h3
      obtain ⟨rfl, -⟩ := h3
      exact Grows.refl _
  obtain ⟨n, -, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
  split at hbig
  · obtain ⟨i6, -, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
    obtain ⟨⟨i7, ar4⟩, h4, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
    try dsimp only at hbig
    obtain ⟨⟨c, ar5⟩, h5, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
    try dsimp only at hbig
    obtain ⟨v3, -, hbig⟩ := (bind_eq_ok _ _ _).mp hbig
    ok_inj hbig
    obtain ⟨rfl, -⟩ := hbig
    exact (g2.trans g3).trans ((intern_grows' h4).trans (intern_grows' h5))
  · ok_inj hbig
    obtain ⟨rfl, -⟩ := hbig
    exact g2.trans g3

/-- **`source4_facts`**: the arena grows (prefix, `overflow` kept) and only `P.facts` changes. -/
theorem source4_facts_spec {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {ps ps' : certcheck_mach.path_check.P}
    (h : certcheck_mach.path_check.source4_facts ar f vals ps = ok (ar', ps')) :
    Grows ar ar' ∧ ∃ fs, ps' = { ps with facts := fs } := by
  unfold certcheck_mach.path_check.source4_facts certcheck_mach.path_check.source4_facts_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => Grows ar x.1 ∧ ∃ fs, x.2.1 = { ps with facts := fs })
    (fun y => Grows ar y.1 ∧ ∃ fs, y.2 = { ps with facts := fs }) ?_ ?_ _ _
    ⟨Grows.refl _, _, rfl⟩ h
  · rintro ⟨a, p, u⟩ x' ⟨g, fs, hp⟩ step
    obtain ⟨g', fs', hp'⟩ := step_grows step
    dsimp only at hp
    subst hp
    exact ⟨g.trans g', fs', hp'⟩
  · rintro ⟨a, p, u⟩ y hgp step
    obtain ⟨g, hp⟩ := hgp
    have hy : y = (a, p) := by
      unfold certcheck_mach.path_check.source4_facts_loop.body at step
      try dsimp only at step
      split at step
      · split at step
        · split at step
          · split at step
            · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
              obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
              ok_inj step
            · ok_inj step; exact step.symm
          · ok_inj step; exact step.symm
        · ok_inj step; exact step.symm
      · ok_inj step; exact step.symm
    subst hy
    exact ⟨g, hp⟩

end BeamcProofs.CertCheck.Source4
