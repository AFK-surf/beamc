import BeamcProofs.Opt.Extracted.SroaInstallRel
import BeamcProofs.Opt.Extracted.SinkPrograms
/-
  Which function a lowered PC belongs to.

  Every PC with code in a lowered program lies in the code interval of a
  function placed in its module, whose lowered array holds the block there
  (`program_code_owner`). Every direct callee the linker resolves is placed
  at the PC it resolves to (`callee_placed`). In the program with the worker
  appended, a placed function of the original's module starts before or at
  the original's base, or at or after its end (`AppliedOne.placement_base`),
  so the install relation pairs its entry with its moved entry
  (`AppliedOne.entry_rel`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

open Lean Elab Tactic in
local elab "unfold_callee" : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append `callee))
  evalTactic (← `(tactic| simp only [$decl:ident] at *))

open Lean Elab Tactic in
local elab "unfold_moduleCode" : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append `moduleCode))
  evalTactic (← `(tactic| simp only [$decl:ident] at *))

/-- **A PC with code belongs to a placed function.** -/
theorem program_code_owner {core : ssa.SsaProgram} {external : Exports} {program : Program}
    (built : CoreToFullSsa.program (funIndex := none) core external = some program) {m pc : Nat} {block : Block}
    (found : (program.blocks m)[pc]? = some block) :
    ∃ g base arr, (g, base) ∈ moduleLayout core m ∧ base ≤ pc ∧ pc < base + arr.size ∧
      CoreToFullSsa.function g base (fun _ => none) (programLink (funIndex := none) core) = some arr ∧
      arr[pc - base]? = some block := by
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  unfold CoreToFullSsa.program at built
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at built
  obtain ⟨runs, mapped, rfl⟩ := built
  simp only at found
  have lookups := CoreToFullSsa.moduleCode_lookup mapped m
  by_cases member : m ∈ modules
  · obtain ⟨code, codeAt, lookup⟩ := lookups.1 member
    rw [lookup] at found
    simp only [Option.getD_some] at found
    have codeAt' := codeAt
    unfold_moduleCode
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at codeAt'
    obtain ⟨arrs, arrsAt, _, rfl⟩ := codeAt'
    have props := CoreToFullSsa.placeFunctions_moduleCode_props (fs := (core.functions.val.filter
      fun f => f.mod_atom.val == m)) (link := programLink (funIndex := none) core) (pc0 := 0) #[] rfl arrsAt
    have inside : pc < (arrs.foldl (· ++ ·) #[]).size := (Array.getElem?_eq_some_iff.mp found).1
    obtain ⟨g, base, arr, low, high, placed, lowered, at_⟩ := props.2.2 pc (Nat.zero_le _) inside
    refine ⟨g, base, arr, placed, low, high, lowered, ?_⟩
    rw [Array.getElem?_eq_getElem (by omega)]
    rw [at_] at found
    exact found
  · rw [lookups.2 member] at found
    simp at found

/-- **A resolved direct callee is placed at its PC.** -/
theorem callee_placed {core : ssa.SsaProgram} {id : ssa.FuncId} {f : ssa.SsaFunction} {pc : Nat}
    (found : (programLink (funIndex := none) core).callee id = some (f, pc)) :
    ∃ h, (h, pc) ∈ moduleLayout core f.mod_atom.val := by
  change callee core id = some (f, pc) at found
  unfold_callee
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
  obtain ⟨g, _, rest⟩ := found
  split at rest
  · cases rest
  · cases entry : findEntry (moduleLayout core g.mod_atom.val) id with
    | none => simp [entry] at rest
    | some pc' =>
      simp only [entry] at rest
      obtain ⟨rfl, rfl⟩ := rest
      obtain ⟨h, placed, _⟩ := CoreToFullSsa.findEntry_some_mem entry
      exact ⟨h, placed⟩

section Install

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

theorem AppliedOne.wrapper_end : out.wrapperEnd = out.base + 4 := by
  simp only [AppliedOne.wrapperEnd, out.wrapperCode.blockShape, RowCompaction.blockPc_rowOffset,
    RowCompaction.rowOffset, List.length_cons, List.length_nil]
  simp [out.wrapperCode.instructionsShape]

theorem AppliedOne.base_lt_workerTarget : out.base < out.workerTarget := by
  have later := out.layout_after out.end_le_worker
  change out.layout out.original.mod_atom.val out.workerBase = _ at later
  change out.base < out.layout out.original.mod_atom.val out.workerBase
  rw [later, out.wrapper_end]
  omega

/-- Placed functions of the original's module start outside its interior. -/
theorem AppliedOne.placement_base {h : ssa.SsaFunction} {m x : Nat} (placed : (h, x) ∈ moduleLayout out.appendedProgram m)
    (inModule : m = out.module) : x ≤ out.base ∨ out.originalEnd ≤ x := by
  obtain ⟨target, _, paired⟩ := SinkLayout.forall₂_member (out.replacement.located_functions m) placed
  have hModule := (SinkLayout.moduleLayout_member placed).2
  cases paired with
  | otherModule other => exact absurd (hModule.trans inModule) other
  | before prior => exact .inl ((blockPc_ge h x _).trans prior)
  | after _ later => exact .inr later
  | selected => exact .inl le_rfl

theorem AppliedOne.not_original_of_placed {h : ssa.SsaFunction} {m x : Nat}
    (placed : (h, x) ∈ moduleLayout out.appendedProgram m) (notBase : ¬ (m = out.module ∧ x = out.base)) :
    ¬ out.InOriginal ⟨m, x⟩ := by
  rintro ⟨inModule, low, high⟩
  simp only at inModule low high
  rcases out.placement_base placed inModule with below | above
  · exact notBase ⟨inModule, by omega⟩
  · omega

/-- **A placed entry is related to its moved entry, unwrapped.** -/
theorem AppliedOne.entry_rel {h : ssa.SsaFunction} {m x : Nat} (placed : (h, x) ∈ moduleLayout out.appendedProgram m) :
    out.rel ⟨m, x⟩ ⟨m, out.layout m x⟩ ∧ out.inWrap ⟨m, x⟩ ⟨m, out.layout m x⟩ = false := by
  by_cases atBase : m = out.module ∧ x = out.base
  · obtain ⟨rfl, rfl⟩ := atBase
    have fixed : out.layout out.module out.base = out.base := out.layout_below _ out.base_lt_end
    refine ⟨⟨rfl, .inr (.inr ⟨rfl, rfl, fixed⟩)⟩, ?_⟩
    simp only [AppliedOne.inWrap, decide_eq_false_iff_not, not_and]
    intro _ ⟨_, low, _⟩
    simp only [fixed] at low
    have := out.base_lt_workerTarget
    omega
  · have outside := out.not_original_of_placed placed atBase
    refine ⟨⟨rfl, .inl ⟨outside, rfl⟩⟩, ?_⟩
    simp only [AppliedOne.inWrap, decide_eq_false_iff_not, not_and]
    exact fun inside => absurd inside outside

end Install

end BeamcProofs.Opt.Extracted.Sroa
