import BeamcProofs.Sim.BeamToSsa.LiftVertical

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas.Std BeamcCore.Opt Lean
open Spec FullMachine
open BeamcProofs.Opt.Extracted
open LiftSsaExt (Block)

local macro "coreLowering " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId)))

local macro "liftLowering " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId)))

private theorem fetch_member {p : ssa.SsaProgram}
    {functions : List ssa.SsaFunction} {base : Nat} {members : List (Array Block)}
    (compiled : List.Forall₂ (fun location body =>
      LiftSsaExt.function (.ofProgram p) location.1 location.2
        (CoreToFullSsa.programLink (funIndex := none) p) = some body)
      ((coreLowering placeFunctions) functions base) members)
    (initial : Array Block) (width : initial.size = base) {pc : Nat} {row : Block}
    (pastPrefix : base ≤ pc) (fetched : (members.foldl (· ++ ·) initial)[pc]? = some row) :
    ∃ f start body offset, (f, start) ∈ (coreLowering placeFunctions) functions base ∧
      LiftSsaExt.function (.ofProgram p) f start (CoreToFullSsa.programLink (funIndex := none) p) = some body ∧
      pc = start + offset ∧ body[offset]? = some row := by
  induction functions generalizing base members initial with
  | nil =>
    change List.Forall₂ _ [] members at compiled
    cases compiled
    have absent : initial[pc]? = none := Array.getElem?_eq_none (by omega)
    rw [List.foldl_nil, absent] at fetched
    cases fetched
  | cons f rest ih =>
    let next := CoreToFullSsa.blockPc f base f.blocks.val.length
    change List.Forall₂ _ ((f, base) :: (coreLowering placeFunctions) rest next) members
      at compiled
    cases compiled with
    | cons head tail =>
      rename_i body later
      have nextWidth : (initial ++ body).size = next := by
        rw [Array.size_append, width]
        exact (liftLowering function_width) head
      rw [List.foldl_cons] at fetched
      by_cases inside : pc < (initial ++ body).size
      · rw [(liftLowering append_keeps_prefix) later (initial ++ body) pc inside,
          Array.getElem?_append_right (by omega), width] at fetched
        exact ⟨f, base, body, pc - base, List.mem_cons_self .., head, by omega, fetched⟩
      · obtain ⟨g, start, code, offset, placed, built, atPC, read⟩ :=
          ih tail (initial ++ body) nextWidth (by omega) fetched
        exact ⟨g, start, code, offset, List.mem_cons_of_mem _ placed, built, atPC, read⟩

private theorem lookup_module_code {p : ssa.SsaProgram} {modules : List Nat}
    {rows : List (Nat × Array Block)} {m : Nat} {code : Array Block}
    (compiled : List.Forall₂ (fun modId row => (liftLowering moduleCode) p modId none = some row)
      modules rows) (found : rows.lookup m = some code) :
    (liftLowering moduleCode) p m none = some (m, code) := by
  induction compiled with
  | nil => cases found
  | @cons modId row _ _ translated _ ih =>
    obtain ⟨_, _, packed⟩ := Option.bind_eq_some_iff.mp translated
    have index : row.1 = modId := (congrArg Prod.fst (Option.some.inj packed)).symm
    rcases row with ⟨key, value⟩
    change key = modId at index
    subst key
    by_cases same : m = modId
    · subst m
      have eq : value = code := by simpa [List.lookup] using found
      simpa only [eq] using translated
    · exact ih (by simpa [List.lookup, beq_eq_false_iff_ne.mpr same] using found)

/-- Every fetched extended row comes from a function in the actual module
layout. The local offset and function base reconstruct the fetched PC. -/
theorem extended_fetch_function {p : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {blocks : Nat → Array Block} {point : Point} {row : Block}
    (linked : LiftSsaExt.program (funIndex := none) p external = some (.extended tables blocks))
    (fetched : (LiftSsaExt.Program.extended tables blocks).fetch point = some row) :
    ∃ f base code offset, f.mod_atom.val = point.modAtom ∧ CoreToFullSsa.ModuleFunctionAt p f base ∧
      LiftSsaExt.function (.ofProgram p) f base (CoreToFullSsa.programLink (funIndex := none) p) = some code ∧
      point.pc = base + offset ∧ code[offset]? = some row := by
  unfold LiftSsaExt.program at linked
  split at linked
  · cases linked
  obtain ⟨rows, translated, packed⟩ := Option.bind_eq_some_iff.mp linked
  have same := (LiftSsaExt.Program.extended.inj (Option.some.inj packed)).2
  change (blocks point.modAtom)[point.pc]? = some row at fetched
  rw [← same] at fetched
  cases lookup : rows.lookup point.modAtom with
  | none => simp [lookup] at fetched
  | some moduleRows =>
    have built := lookup_module_code (List.mapM_eq_some_iff_forall₂.mp translated) lookup
    obtain ⟨members, lowered, codeEq⟩ := Option.bind_eq_some_iff.mp built
    have code := congrArg Prod.snd (Option.some.inj codeEq)
    change members.foldl (· ++ ·) #[] = moduleRows at code
    have found : (members.foldl (· ++ ·) #[])[point.pc]? = some row := by
      rw [code]
      simpa only [lookup, Option.getD_some] using fetched
    obtain ⟨f, base, code, offset, placed, compiled, atPC, read⟩ :=
      fetch_member (List.mapM_eq_some_iff_forall₂.mp lowered) #[] rfl (Nat.zero_le _) found
    have member := (liftLowering placed_function_member) placed
    have moduleId : f.mod_atom.val = point.modAtom := beq_iff_eq.mp (List.mem_filter.mp member).2
    refine ⟨f, base, code, offset, moduleId, ?_, compiled, atPC, read⟩
    rw [CoreToFullSsa.ModuleFunctionAt, moduleId]
    exact placed

/-- Local coverage at the absolute PCs of the functions installed by the
extended linker. The function and its rows come from the production lowering. -/
def LinkedFunctionRows (p : ssa.SsaProgram) : Prop :=
  ∀ f base code, CoreToFullSsa.ModuleFunctionAt p f base →
    LiftSsaExt.function (.ofProgram p) f base (CoreToFullSsa.programLink (funIndex := none) p) = some code →
    ∀ offset row, code[offset]? = some row → (lowerBlock row (base + offset)).isSome

theorem representable_of_linked_function_rows {p : ssa.SsaProgram} {external : Exports}
    {program : LiftSsaExt.Program} (linked : LiftSsaExt.program (funIndex := none) p external = some program)
    (rows : LinkedFunctionRows p) : Representable program := by
  cases program with
  | reference code => exact reference_representable code
  | extended tables blocks =>
    intro point row fetched
    obtain ⟨f, base, code, offset, _, placed, compiled, atPC, read⟩ :=
      extended_fetch_function linked fetched
    rw [atPC]
    exact rows f base code placed compiled offset row read

/-- The global coverage condition is equivalent to function-local checks
for a successful extended link. -/
theorem extended_representable_iff {p : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {blocks : Nat → Array Block}
    (linked : LiftSsaExt.program (funIndex := none) p external = some (.extended tables blocks)) :
    Representable (.extended tables blocks) ↔ LinkedFunctionRows p := by
  refine ⟨?_, representable_of_linked_function_rows linked⟩
  intro coverage f base code placed compiled offset row read
  have member : f ∈ p.functions.val :=
    (List.mem_filter.mp ((liftLowering placed_function_member) placed)).1
  obtain ⟨other, translated, fetch⟩ := (liftLowering linked_function_at) linked member placed
  have same := Option.some.inj (translated.symm.trans compiled)
  subst other
  have inBounds := (Array.getElem?_eq_some_iff.mp read).1
  exact coverage ⟨f.mod_atom.val, base + offset⟩ row ((fetch offset inBounds).trans read)

/-- A dynamic, single-key exact switch supplies a local coverage row when
one edge falls through and neither edge assigns block parameters. The
targets and selector are those produced by the actual terminator lowering. -/
theorem single_exact_switch_row {f : ssa.SsaFunction} {base pc : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {selector : ssa.ValId} {key : ssa.SwitchKey}
    {cases : alloc.vec.Vec ssa.SwitchCase} {hit miss : ssa.BlockId}
    {hitArgs missArgs : alloc.vec.Vec ssa.ValId} {yes no : FullSsa.Edge}
    (one : cases.val = [⟨key, hit, hitArgs⟩])
    (hitEdge : CoreToFullSsa.edge f base entry hit hitArgs.val = some yes)
    (missEdge : CoreToFullSsa.edge f base entry miss missArgs.val = some no)
    (empty : yes.arguments = [] ∧ no.arguments = [])
    (next : yes.target = pc + 1 ∨ no.target = pc + 1) :
    ∃ row, LiftSsaExt.termBlock f base entry (.Switch selector .Exact cases miss missArgs) link =
      some row ∧ (lowerBlock row pc).isSome := by
  refine ⟨.select .Exact (CoreToFullSsa.operand entry selector)
    [(LiftSsaExt.switchKey key, yes)] no, ?_, ?_⟩
  · simp [LiftSsaExt.termBlock, one, hitEdge, missEdge]
  · rcases next with hitNext | missNext
    · simp [lowerBlock, CoreToFullSsa.operand, empty, hitNext]
    · by_cases hitNext : yes.target = pc + 1 <;>
        simp [lowerBlock, CoreToFullSsa.operand, empty, hitNext, missNext]

end BeamcProofs.Sim.BeamToSsa.LiftVertical
