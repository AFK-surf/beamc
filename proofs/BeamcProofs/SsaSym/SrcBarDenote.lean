import BeamcProofs.SsaSym.SrcRowBarrier

/-!
# The src environment after a paired barrier (EVENT-STEP's src side; LV)

`envDenote_bar`: when the row that pairs a barrier has returned, with its value `v` written to the row's
destination, the walk's environment at the next row denotes the registers. The row defines at most one
value (`bar_row_dests`); the walk binds it to the barrier's result, a node that denotes `v`.
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)

theorem recipe_effect_dests {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat}
    {ds : List ssa.ValId} (h : recipe f ins args = .effect ds) :
    verifierDestinations ins = ds ∧ ds.length ≤ 1 ∧ ∀ d n, baseRecipe f ins [] ≠ .pure d (.leaf n) := by
  cases ins <;> simp only [recipe, extRecipe, baseRecipe] at h <;> (repeat' split at h) <;>
    first
      | (exfalso; simp_all; done)
      | (simp only [Recipe.effect.injEq] at h
         subst h
         refine ⟨by simp_all [verifierDestinations], ?_, fun d n => ?_⟩
         · first | (simp; done) | (simp_all; done) | (simp_all; omega)
         · simp only [baseRecipe]; (repeat' split) <;> simp)

theorem recipe_raising_dests {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {args : List Nat} {d t u}
    (h : recipe f ins args = .raising d t u) :
    verifierDestinations ins = [d] ∧ ∀ d' n, baseRecipe f ins [] ≠ .pure d' (.leaf n) := by
  obtain ⟨lhs, rhs, rfl | rfl | rfl, -⟩ := recipe_raising_arith h <;>
    refine ⟨by simp [verifierDestinations], fun d' n => ?_⟩ <;>
    simp only [baseRecipe] <;> (repeat' split) <;> simp

/-- **A row that pairs a barrier defines at most one value**, the one the walk binds, and is no constant. An `Add` /
`Sub` grows its nodes, every other such row none. -/
theorem bar_row_dests {ar1 ar2 : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {s3 : ssa_sym.ssa.InstrSym} {key}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2))
    (nov : ar2.overflow = false) (bound : (absArena ar2).length < NONE)
    (hk : s3.kind = .Raising ∨ s3.kind = .Effect)
    (hkey : BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key)) :
    s3.defs.val.map (·.1) = verifierDestinations ins ∧ (verifierDestinations ins).length ≤ 1 ∧
      absArena ar1 <+: absArena ar2 ∧ ∀ d n, baseRecipe f ins [] ≠ .pure d (.leaf n) := by
  have rel := instr_sym_realizes h nov bound
  have RR := rel.2.resolve_left (by rcases hk with hk | hk <;> simp [absInstrSym, absKind, hk])
  cases hrc : recipe f ins (args.val.map (·.val)) <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case effect ds =>
    obtain ⟨h1, h2, h3⟩ := recipe_effect_dests hrc
    refine ⟨?_, by rw [h1]; exact h2, rel.1, h3⟩
    have e2 := congrArg InstrSym.defs RR.2
    simp only [absInstrSym] at e2
    have e3 := congrArg (List.map Prod.fst) e2
    simp only [List.map_map] at e3
    rw [h1]
    simpa [Function.comp_def] using e3
  case raising d t u =>
    obtain ⟨h1, h3⟩ := recipe_raising_dests hrc
    obtain ⟨_, i, _, -, -, e⟩ := RR
    refine ⟨?_, by rw [h1]; simp, rel.1, h3⟩
    have e2 := congrArg InstrSym.defs e
    simp only [absInstrSym] at e2
    have e3 := congrArg (List.map Prod.fst) e2
    simp only [List.map_map] at e3
    rw [h1]
    simpa [Function.comp_def] using e3
  case effectExit d x =>
    -- a `CallBif` with an exception edge (U1)
    obtain ⟨m, fn, xs, rfl⟩ := recipe_effectExit hrc
    refine ⟨?_, by simp [verifierDestinations], rel.1, fun d' n h => by simp [baseRecipe] at h⟩
    have e2 := congrArg InstrSym.defs RR.2
    simp only [absInstrSym] at e2
    have e3 := congrArg (List.map Prod.fst) e2
    simp only [List.map_map] at e3
    simpa [Function.comp_def, verifierDestinations] using e3
  all_goals (exfalso; rcases hk with hk | hk <;> simp_all [absInstrSym, absKind, InstrSym.other])

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **`EnvDenote` after a paired barrier's row**, whose results the walk bound to the row's
destinations (`Binds`): the destination's register holds the value the barrier's result denotes. -/
theorem envDenote_bar {ar ar' : Arena} {E : Env} {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {ps ps1 ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {regs regs' : RegFile} {b k : Nat}
    {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} {rs : List U32}
    (env : EnvDenote ar E f entry ps regs (b, k)) (pre : ar <+: ar')
    (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some ins) (uniq : UniqueDefs f)
    (one : (verifierDestinations ins).length ≤ 1) (len : (verifierDestinations ins).length = rs.length)
    (nc : ∀ d n, baseRecipe f ins [] ≠ .pure d (.leaf n))
    (same : envOf ps1 = envOf ps ∧ ps1.readable = ps.readable)
    (bind : Binds ps1 ps' (verifierDestinations ins) rs)
    -- the row's one value, if it has one: its node, its register
    (val : ∀ d r, verifierDestinations ins = [d] → rs = [r] → ∃ v, r.val < ar'.length ∧ r.val ≠ NONE ∧
      denote ar' E r.val = some v ∧ (laneOf f ar' r.val).map valTypeCode = (valType f d).map valTypeCode ∧
      regs' = regs.write (slot entry d) v)
    (none' : verifierDestinations ins = [] → regs' = regs) :
    EnvDenote ar' E f entry ps' regs' (b, k + 1) := by
  obtain ⟨b1, b2⟩ := bind
  have hread : ps'.readable = ps.readable := by rw [b2]; exact same.2
  rcases hd : verifierDestinations ins with _ | ⟨d, _ | ⟨d2, t⟩⟩
  · rw [none' hd]
    refine envDenote_skip env pre hb hk hd ?_ hread
    rw [b1, hd]; simpa using same.1
  · rw [hd] at len
    obtain ⟨r, rfl⟩ : ∃ r, rs = [r] := List.length_eq_one_iff.mp (by simpa using len.symm)
    obtain ⟨v, h1, h2, h3, h4, rfl⟩ := val d r hd rfl
    refine envDenote_define env pre hb hk hd uniq h1 h3 h2 ?_ hread (fun n hn => absurd hn (nc d n)) h4
    rw [b1, hd]
    simp [same.1]
  · rw [hd] at one; simp at one

end BeamcProofs.SsaSym.Ext
