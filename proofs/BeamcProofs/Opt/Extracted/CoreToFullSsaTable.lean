import BeamcProofs.Opt.Extracted.CoreToFullSsaF0
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtAgree

/-! # The reference translations under a FunT index table (FUNINDEX-DEFAULT-DELETE, part (a))

`CoreToFullSsa.program` / `programExt` take the run's FunT index table (`some st.funIndex`,
`Top/FunIndexTop.lean`). The table is read only by `MakeFun` (`instr`'s closure-table lookup,
`Link.closureKey`, `Link.funs`); every other row translates the same under any table. These are the
table-carrying forms of the `REFERENCE-F0` and `programExt` agreement lemmas, for any table (empty or
not): the single source the lowered chain (C2), the composition layer (V5) and the lift-hop engine
(Front B) build on. -/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa.Internal (moduleLayout moduleCode placeFunctions)

/-- **`REFERENCE-F0` under a table.** A program all of whose functions the reference translation
accepts row by row under the program's link with the table `funIndex` is in the domain of
`CoreToFullSsa.program … funIndex`. -/
theorem program_some_with {p : ssa.SsaProgram} (external : Exports)
    (funIndex : Option FunIndexTable)
    (ok : ∀ f ∈ p.functions.val, RefFunction (programLink p funIndex) f) :
    ∃ std, program p external funIndex = some std := by
  have modules : ∀ m ∈ (p.functions.val.map (·.mod_atom.val)).eraseDups,
      (moduleCode p (programLink p funIndex) m).isSome := by
    intro m _
    obtain ⟨members, run⟩ := mapM_isSome (xs := moduleLayout p m)
      (g := fun fb => function fb.1 fb.2 (fun _ => none) (programLink p funIndex))
      (fun fb member => by
        obtain ⟨g, b⟩ := fb
        have inFiltered := placeFunctions_mem (fs := p.functions.val.filter
          (fun f => f.mod_atom.val == m)) (pc := 0) member
        exact function_isSome (ok g (List.mem_filter.mp inFiltered).1))
    simp [moduleCode, run]
  obtain ⟨code, run⟩ := mapM_isSome modules
  exact Option.isSome_iff_exists.mp (by simp [program, run])

/-- A row the translation accepts without a table it accepts under any table: without one the
closure table is empty, so no `MakeFun` is accepted, and no other row reads the table. -/
theorem refInstr_with_of_none {p : ssa.SsaProgram} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    (funIndex : Option FunIndexTable) (ok : RefInstr (programLink (funIndex := none) p) f ins) :
    RefInstr (programLink p funIndex) f ins := by
  cases ins
  case MakeFun d id free =>
    obtain ⟨_, _, _, _, funsAt, _⟩ := ok
    simp [programLink, CoreToFullSsa.Internal.closureEntries] at funsAt
  case CallFun d fn args fail => cases fail <;> exact ok
  case CallApply d m fn args fail => cases fail <;> exact ok
  case CallDirect dsts c args exc => cases exc <;> exact ok
  case CallBif d m n args fail => cases fail <;> exact ok
  case Add d l r fail => cases fail <;> exact ok
  case Sub d l r fail => cases fail <;> exact ok
  case Mul d l r fail => cases fail <;> exact ok
  all_goals exact ok

/-- A terminator reads no table. -/
theorem refTerm_with_iff {p : ssa.SsaProgram} {f : ssa.SsaFunction} {t : ssa.SsaTerm}
    (funIndex : Option FunIndexTable) :
    RefTerm (programLink p funIndex) f t ↔ RefTerm (programLink (funIndex := none) p) f t := by
  cases t <;> exact Iff.rfl

/-- **`programExt` agrees with the reference translation on its domain, under a table.** -/
theorem programExt_of_program_with {p : ssa.SsaProgram} {external : Exports}
    {funIndex : Option FunIndexTable} {code : Program}
    (h : program p external funIndex = some code) : programExt p external funIndex = some code := by
  unfold program at h
  cases hcode : ((p.functions.val.map (·.mod_atom.val)).eraseDups).mapM
      (moduleCode p (programLink p funIndex)) with
  | none => simp [hcode] at h
  | some rows =>
    simp only [hcode, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq] at h
    subst h
    have ext := mapM_mono (h := moduleCodeExt p (programLink p funIndex))
      (fun m c translated => moduleCodeExt_of_moduleCode translated) hcode
    simp only [programExt, ext, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq]
    congr 1

end BeamcProofs.Opt.Extracted.CoreToFullSsa
