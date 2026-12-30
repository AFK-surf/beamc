import BeamcProofs.Opt.FullPassSound.Gvn.Coordinates

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

def DirectEntry (core : ssa.SsaProgram) (moduleAtom : Nat) : Block → Prop
  | .control (.callDirect pc ..) | .control (.callWorker pc ..) =>
    ReferenceEntry core ⟨moduleAtom, pc⟩
  | _ => True

local elab "bridgeHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

open Lean Elab Tactic in
local elab "unfoldBridge" helper:ident h:ident : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))
  evalTactic (← `(tactic| simp only [$decl:ident] at $h:ident))

private theorem option_bound {p : Option α} {next : α → Option β} {result : β} :
    (do let value ← p; next value : Option β) = some result ↔
      ∃ value, p = some value ∧ next value = some result := by
  cases p <;> simp

private theorem direct_call_entry {core : ssa.SsaProgram} {modAtom : Nat}
    {entry : List ssa.ValId} {id : ssa.FuncId} {args : List ssa.ValId}
    {mode : CallMode} {term : Term}
    (lowered : (bridgeHelper% directCall) modAtom entry (CoreToFullSsa.programLink (funIndex := none) core)
      id args mode = some term) :
    DirectEntry core modAtom (.control term) := by
  unfoldBridge directCall lowered
  rw [option_bound] at lowered
  obtain ⟨⟨callee, pc⟩, found, lowered⟩ := lowered
  have located := linked_reference_callee_location found
  simp only at lowered
  repeat' first
    | contradiction
    | rw [option_bound] at lowered
      obtain ⟨_, _, lowered⟩ := lowered
    | split at lowered
    | have same := Option.some.inj lowered
      clear lowered
      cases same
      first
      | exact True.intro
      | change ReferenceEntry core ⟨modAtom, pc⟩
        have sameModule : callee.mod_atom.val = modAtom := by
          first
          | assumption
          | exact not_ne_iff.mp (by assumption)
        exact sameModule ▸ located

private theorem instruction_direct_entry {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {instruction : ssa.SsaInstr} {block : Block}
    (decoded : CoreToFullSsa.instr f base entry instruction (CoreToFullSsa.programLink (funIndex := none) core) = some block) :
    DirectEntry core f.mod_atom.val block := by
  cases instruction
  case' CallDirect _ _ _ exit => cases exit
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  all_goals simp only [CoreToFullSsa.instr] at decoded
  all_goals
    repeat' first
      | contradiction
      | rw [option_bound] at decoded
        obtain ⟨_, _, decoded⟩ := decoded
      | rw [Option.map_eq_some_iff] at decoded
        obtain ⟨_, decoded, rfl⟩ := decoded
        first | exact direct_call_entry decoded | exact True.intro
      | unfoldBridge arith decoded
      | unfoldBridge divide decoded
      | split at decoded
      | have equal := Option.some.inj decoded
        cases equal
        exact True.intro

private theorem terminator_direct_entry {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {source : ssa.SsaTerm} {term : Term}
    (decoded : CoreToFullSsa.term f base entry (fun _ => none) source
      (CoreToFullSsa.programLink (funIndex := none) core) = some term) :
    DirectEntry core f.mod_atom.val (.control term) := by
  cases source
  all_goals simp only [CoreToFullSsa.term, Option.map_none] at decoded
  all_goals
    repeat' first
      | contradiction
      | exact direct_call_entry decoded
      | rw [option_bound] at decoded
        obtain ⟨_, _, decoded⟩ := decoded
      | split at decoded
      | have equal := Option.some.inj decoded
        cases equal
        exact True.intro

theorem ReferenceInstructionAt.direct_entry {core : ssa.SsaProgram} {program : Program}
    {f : ssa.SsaFunction} {base pc : Nat} {code : ReferenceFunctionCode program f base}
    {block : Block} (lookup : ReferenceInstructionAt code pc block)
    (linked : code.link = CoreToFullSsa.programLink (funIndex := none) core)
    (resolver : code.resolve = (fun _ => none)) :
    DirectEntry core f.mod_atom.val block := by
  cases lookup with
  | instruction row column b instruction block rowAt instrAt position lowered =>
    rw [linked] at lowered
    exact instruction_direct_entry lowered
  | terminator row b term rowAt position lowered =>
    rw [linked, resolver] at lowered
    exact terminator_direct_entry lowered

end BeamcProofs.Opt.FullPassSound.Gvn
