import BeamcProofs.Opt.Extracted.FactDefaults
import BeamcProofs.Opt.Extracted.FactExecutable

namespace BeamcProofs.Opt.Extracted.FactExecRows

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok vidx_ok)
open BeamcProofs.Opt.FullPassSound.Fold (ExecutableRun)
open FactDefaults (DefaultValues)
open FactDowngrade (downgrade_other other_row)

private abbrev Defs := alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)

/-- For an accepted function, the bitmap is the executable walk over its
current value claims and actual definition-site row. -/
def ExecutableRow (defs : Defs) (facts : opt.facts.Facts) (fi : Nat) (f : ssa.SsaFunction) : Prop :=
  ∃ sites, defs.val[fi]? = some sites ∧
  ∃ bits, facts.exec.val[fi]? = some bits ∧
    ((f.blocks.val.length = 0 ∧ ∀ b, bmem bits b = false) ∨
      ∃ vals, facts.vals.val[fi]? = some vals ∧
        ExecutableRun f sites.deref vals.deref (fun b => bmem bits b = true) [])

private def ExecutablePrefix (p : ssa.SsaProgram) (defs : Defs) (facts : opt.facts.Facts) (endIndex : Nat) : Prop :=
  ∀ fi f, fi < endIndex → p.functions.val[fi]? = some f → bmem facts.accepted fi = true →
    ExecutableRow defs facts fi f

def ExecutableRows (p : ssa.SsaProgram) (defs : Defs) (facts : opt.facts.Facts) : Prop :=
  ExecutablePrefix p defs facts p.functions.val.length

private theorem row_eq {defs : Defs} {before after : opt.facts.Facts} {fi : Nat} {f : ssa.SsaFunction}
    (vals : before.vals.val[fi]? = after.vals.val[fi]?)
    (exec : before.exec.val[fi]? = after.exec.val[fi]?)
    (row : ExecutableRow defs before fi f) : ExecutableRow defs after fi f := by
  simpa only [ExecutableRow, vals, exec] using row

theorem downgrade_preserves {p : ssa.SsaProgram} {defs : Defs} {before after : opt.facts.Facts}
    {target : Usize} (ran : opt.facts.Facts.downgrade before p target = ok after)
    (initial : DefaultValues before ∧ ExecutableRows p defs before) :
    DefaultValues after ∧ ExecutableRows p defs after := by
  obtain ⟨notAccepted, defaulted⟩ := FactDefaults.downgrade_defaults initial.1 ran
  refine ⟨defaulted, fun fi f inside found accepted => ?_⟩
  have other : target.val ≠ fi := by
    intro same
    rw [← same, notAccepted] at accepted
    contradiction
  obtain ⟨vals, _, exec, keep⟩ := downgrade_other ran other
  exact row_eq vals exec (initial.2 fi f inside found (keep.trans accepted))

theorem analyze_rows {p : ssa.SsaProgram} {defs : Defs}
    {initial final : opt.facts.Facts} (defaults : DefaultValues initial)
    (ran : opt.facts.check_loop2 p.atom_table p.functions p.exports p.literals p.on_load p.records
      p.functions.len 0#usize initial defs = ok final) :
    DefaultValues final ∧ ExecutableRows p defs final := by
  unfold opt.facts.check_loop2 at ran
  refine loop_partial _
    (fun s : Usize × opt.facts.Facts =>
      DefaultValues s.2 ∧ ExecutablePrefix p defs s.2 s.1.val)
    (fun result => DefaultValues result ∧ ExecutableRows p defs result)
    ?_ _ ⟨defaults, by intro fi f inside; simp at inside⟩ _ ran
  rintro ⟨cursor, facts⟩ ⟨allDefault, prefixRows⟩
  change ExecutablePrefix p defs facts cursor.val at prefixRows
  constructor
  · intro result stopped
    simp only [opt.facts.check_loop2.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have finished : p.functions.val.length ≤ cursor.val := by simpa using outside
      exact ⟨allDefault, fun fi f visible found accepted => prefixRows fi f (by omega) found accepted⟩
  · rintro ⟨next, after⟩ advanced
    simp only [opt.facts.check_loop2.body] at advanced
    split at advanced
    · obtain ⟨sites, sitesRead, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨mask, walked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, updated, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have nextVal := add1_ok _ _ moved
      obtain ⟨inDefs, sitesAt⟩ := vidx_ok _ _ _ sitesRead
      have hasSites : defs.val[cursor.val]? = some sites :=
        List.getElem?_eq_some_iff.mpr ⟨inDefs, sitesAt.symm⟩
      simp only [opt.facts.check_exec, contains_eq, bind_ok] at walked
      split at walked
      · obtain ⟨bits, visit, walked⟩ := (bind_eq_ok _ _ _).mp walked
        cases Result.ok_injective walked
        obtain ⟨⟨_, _⟩, wrote, updated⟩ := (bind_eq_ok _ _ _).mp updated
        cases Result.ok_injective updated
        obtain ⟨inTable, _, rfl⟩ := vidx_mut_ok _ _ _ _ wrote
        refine ⟨allDefault, fun fi f earlier found accepted => ?_⟩
        change fi < next.val at earlier
        by_cases same : fi = cursor.val
        · subst fi
          refine ⟨sites, hasSites, bits, ?_, FactExecutable.executable_run found visit⟩
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inTable]
        · refine row_eq (before := facts) (after := { facts with exec := facts.exec.set cursor bits }) rfl ?_
            (prefixRows fi f (by omega) found accepted)
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm same)]
      · rename_i rejected
        cases Result.ok_injective walked
        cases Result.ok_injective updated
        refine ⟨allDefault, fun fi f earlier found accepted => ?_⟩
        have notCursor : fi ≠ cursor.val := fun same => rejected (same ▸ accepted)
        change fi < next.val at earlier
        exact prefixRows fi f (by omega) found accepted
    · cases Result.ok_injective advanced

end BeamcProofs.Opt.Extracted.FactExecRows
