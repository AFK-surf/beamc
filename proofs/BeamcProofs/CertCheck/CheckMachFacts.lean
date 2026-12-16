import BeamcProofs.CertCheck.ArenaFactsOk

/-!
# `check_mach` = VALID gives the run arena's `Facts` inputs

`check_mach` accepts (returns `VALID`) only when `check_mach_listed` returned `VALID` (so its arena
did not overflow) and `arena_facts_ok` accepted that same arena. With `arena_facts_ok_sound` this
gives every conjunct of `Facts` for the arena `check_mach` returns.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CheckMachFacts

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

theorem format_ne : certcheck.CC_FORMAT ≠ opt_verify.VALID := by
  unfold certcheck.CC_FORMAT opt_verify.VALID; decide
theorem entry_ne : certcheck.CC_ENTRY ≠ opt_verify.VALID := by
  unfold certcheck.CC_ENTRY opt_verify.VALID; decide
theorem size_ne : opt_verify.REJECT_SIZE ≠ opt_verify.VALID := by
  unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide

theorem ok_ne {α : Type} {c : Std.U8} {a b : α} (hc : c ≠ opt_verify.VALID) :
    (ok (c, a) : Result (Std.U8 × α)) ≠ ok (opt_verify.VALID, b) := by
  intro e; exact hc (congrArg Prod.fst (Result.ok_injective e))

/-! Each step below peels one `if` off the hypothesis by unification against the outermost `ite`
(no `split`/`simp` pass over the whole checker body). -/

theorem skipL {α : Type} {c : Prop} {d : Decidable c} {x : Std.U8} {a b : α}
    {e : Result (Std.U8 × α)} (hx : x ≠ opt_verify.VALID)
    (h : @ite _ c d (ok (x, a)) e = ok (opt_verify.VALID, b)) :
    ¬c ∧ e = ok (opt_verify.VALID, b) := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact absurd h (ok_ne hx)
  · rw [if_neg hc] at h; exact ⟨hc, h⟩

theorem skipR {α : Type} {c : Prop} {d : Decidable c} {x : Std.U8} {a b : α}
    {t : Result (Std.U8 × α)} (hx : x ≠ opt_verify.VALID)
    (h : @ite _ c d t (ok (x, a)) = ok (opt_verify.VALID, b)) :
    c ∧ t = ok (opt_verify.VALID, b) := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact ⟨hc, h⟩
  · rw [if_neg hc] at h; exact absurd h (ok_ne hx)

theorem skipCode {α : Type} {code : Std.U8} {a b : α} {e : Result (Std.U8 × α)}
    (h : (if (code != opt_verify.VALID) = true then ok (code, a) else e) =
      ok (opt_verify.VALID, b)) :
    code = opt_verify.VALID ∧ e = ok (opt_verify.VALID, b) := by
  by_cases hc : (code != opt_verify.VALID) = true
  · rw [if_pos hc] at h; exact absurd h (ok_ne (bne_iff_ne.mp hc))
  · rw [if_neg hc] at h
    exact ⟨by by_contra hne; exact hc (bne_iff_ne.mpr hne), h⟩

/-- **`check_mach_listed` returns `VALID` only with an arena that did not overflow.** Every early
return carries a non-`VALID` code; the last one returns `VALID` only when `overflow` is false. -/
theorem listed_valid_no_overflow {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.check_mach_listed ar f vals segs cert abi =
      ok (opt_verify.VALID, ar1)) :
    ar1.overflow = false := by
  unfold certcheck_mach.path_check.check_mach_listed at h
  have h := (skipL format_ne h).2
  have h := (skipL format_ne h).2
  have h := (skipL format_ne h).2
  have h := (skipL format_ne h).2
  have h := (skipL format_ne h).2
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := (skipL format_ne h).2
  have h := (skipL format_ne h).2
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := (skipCode h).2
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := (skipL entry_ne h).2
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := (skipL entry_ne h).2
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := (skipR entry_ne h).2
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, code1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hov, h⟩ := skipL size_ne h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  simpa using hov

/-- **`check_mach` = VALID**: `arena_facts_ok` accepted the returned arena, and it did not
overflow. -/
theorem check_mach_valid {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.check_mach ar f vals segs cert abi =
      ok (opt_verify.VALID, ar1)) :
    certcheck_mach.arena_facts_ok ar1 = ok true ∧ ar1.overflow = false := by
  unfold certcheck_mach.path_check.check_mach at h
  obtain ⟨⟨c0, a0⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hc0, h1⟩ := skipCode h
  obtain ⟨b, hb, h2⟩ := (bind_eq_ok _ _ _).mp h1
  obtain ⟨hbt, h3⟩ := skipR size_ne h2
  obtain ⟨c1, -, h4⟩ := (bind_eq_ok _ _ _).mp h3
  have e := Result.ok_injective h4
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  rw [hc0] at h0
  rw [hbt] at hb
  exact ⟨hb, listed_valid_no_overflow h0⟩

/-- **The run arena's `Facts` inputs from `check_mach` = VALID** (`arena_facts_ok_sound` plus
the overflow flag). -/
theorem check_mach_valid_facts {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.check_mach ar f vals segs cert abi =
      ok (opt_verify.VALID, ar1)) :
    BeamcProofs.SsaSym.W.Arena.WF (BeamcProofs.RouteB.Checker.MachInv.wArena ar1) ∧
    BeamcProofs.CertCheck.Extend.FreshUnique (BeamcProofs.RouteB.Checker.MachInv.wArena ar1) ∧
    ar1.overflow = false ∧ ar1.nodes.val.length ≤ 1048576 := by
  obtain ⟨hok, hov⟩ := check_mach_valid h
  obtain ⟨wf, fu, len⟩ := BeamcProofs.CertCheck.ArenaFactsOk.arena_facts_ok_sound hok
  exact ⟨wf, fu, hov, len⟩

end BeamcProofs.CertCheck.CheckMachFacts
