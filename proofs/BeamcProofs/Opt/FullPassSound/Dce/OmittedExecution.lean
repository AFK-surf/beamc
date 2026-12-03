import BeamcProofs.Opt.FullPassSound.Dce.OperandFacts
import BeamcProofs.Opt.FullPassSound.Dce.Silent

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem spec_iff_ok)
open BeamcProofs.Ssa (push_ok)
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (Link slot)
open Gvn (verifierDestinations forgetRegisters projectDuplicateFrame reference_bind_success)

private theorem first_definition (value : ssa.ValId) :
    ∃ values, (alloc.vec.Vec.new ssa.ValId).push value = ok values := by
  obtain ⟨values, runs, _⟩ := (spec_iff_ok _ _).mp
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new ssa.ValId) value (by
      change 0 < Usize.max
      have limit := usize_max_ge
      rw [UScalar.max_USize_eq] at limit
      omega))
  exact ⟨values, runs⟩

private theorem pair_definitions (first second : ssa.ValId) :
    ∃ values, (do let seen ← (alloc.vec.Vec.new ssa.ValId).push first; seen.push second) = ok values := by
  obtain ⟨seen, stored⟩ := first_definition first
  have space : seen.val.length < Usize.max := by
    rw [push_ok _ _ _ stored]
    change 1 < Usize.max
    have limit := usize_max_ge
    rw [UScalar.max_USize_eq] at limit
    omega
  obtain ⟨values, appended, _⟩ := (spec_iff_ok _ _).mp (alloc.vec.Vec.push_spec seen second space)
  exact ⟨values, by rw [stored, bind_ok]; exact appended⟩

private theorem vector_definitions (args : alloc.vec.Vec ssa.ValId) :
    ∃ values, opt.ir.push_all args.deref (alloc.vec.Vec.new ssa.ValId) = ok values := by
  have fits := args.slice.property
  change args.val.length ≤ Usize.max at fits
  obtain ⟨values, runs, _⟩ := push_all_suffix args.deref (alloc.vec.Vec.new ssa.ValId) 0#usize
    (by simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, BeamcProofs.Ssa.deref_val,
      show (alloc.vec.Vec.new ssa.ValId).val.length = 0 from rfl, Nat.zero_add] using fits)
  exact ⟨values, runs⟩

/-- Collecting the definitions of one instruction succeeds from an empty
destination vector. -/
theorem production_definitions_exist (instruction : ssa.SsaInstr) :
    ∃ values, opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) = ok values := by
  cases instruction <;> simp only [opt.ir.instr_defs]
  all_goals first
    | exact first_definition _
    | exact vector_definitions _
    | exact pair_definitions _ _
    | exact ⟨_, rfl⟩

open Lean Elab Tactic in
local elab "unfoldReference" helper:ident " at " hypothesis:ident : tactic => do
  let mod := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let definition := mkIdent (Lean.mkPrivateNameCore mod (mod.append helper.getId))
  evalTactic (← `(tactic| simp only [$definition:ident] at $hypothesis:ident))

set_option maxHeartbeats 250000 in
/-- Every instruction omitted by the real bitset test lowers to a primitive
whose destination slots are exactly the optimizer's dead definitions. -/
private theorem omitted_primitive_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {instruction : ssa.SsaInstr} {actual : Block} {live : opt.util.BitSet}
    (lowered : Extracted.CoreToFullSsa.instr f base entry instruction link = some actual)
    (omitted : ¬ Extracted.InstDce.Required f.val_types.deref live instruction) :
    ∃ body, actual = .prim body ∧
      body.replacements = (verifierDestinations instruction).map (slot entry) := by
  cases instruction <;> simp only [Extracted.CoreToFullSsa.instr, verifierDestinations] at lowered ⊢
  case CallDirect | CallBif | CallApply | CallFun | RedsCheck =>
    apply False.elim
    apply omitted
    left
    simp [opt.rewrite.removable_with_types, opt.ir.is_pure]
  case' Prim dsts op args fail =>
    cases fail
    case some exit =>
      exact False.elim (omitted (.inl (by simp [opt.rewrite.removable_with_types, opt.ir.is_pure])))
    case' none => cases op
    case Bif intrinsic modAtom funAtom =>
      exact False.elim (omitted (.inl (by
        simp [opt.rewrite.removable_with_types, opt.ir.is_pure, opt.ir.is_pure_prim])))
    all_goals dsimp (config := {failIfUnchanged := false}) only at lowered
  all_goals
    try first
      | unfoldReference arith at lowered
      | unfoldReference divide at lowered
  all_goals
    repeat' first
      | rw [reference_bind_success] at lowered
        obtain ⟨_, _, lowered⟩ := lowered
      | obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
        exact ⟨_, rfl, rfl⟩
      | rw [Option.some.injEq] at lowered
        subst actual
        exact ⟨_, rfl, rfl⟩
      | split at lowered
      | cases lowered
  all_goals exact ⟨_, rfl, rfl⟩

theorem omitted_primitive {f g : ssa.SsaFunction} (selection : Selection f g)
    {base row column : Nat} {block : ssa.SsaBlock} {entry : List ssa.ValId}
    {link : Link} {instruction : ssa.SsaInstr} {actual : Block}
    (atRow : f.blocks.val[row]? = some block) (atInstr : block.instrs.val[column]? = some instruction)
    (lowered : Extracted.CoreToFullSsa.instr f base entry instruction link = some actual)
    (omitted : selection.keep row column = false) :
    ∃ body, actual = .prim body ∧
      ∀ index ∈ body.replacements, liveSlot selection.live entry index = false := by
  have notRequired : ¬ Extracted.InstDce.Required f.val_types.deref selection.live instruction := by
    intro required
    have needed := (selection.keep_at atRow atInstr).mpr required
    rw [omitted] at needed
    contradiction
  obtain ⟨body, actual, replacements⟩ := omitted_primitive_shape lowered notRequired
  obtain ⟨defs, computed⟩ := production_definitions_exist instruction
  refine ⟨body, actual, ?_⟩
  intro index written
  rw [replacements, ← production_destinations computed] at written
  obtain ⟨value, defined, rfl⟩ := List.mem_map.mp written
  rw [liveSlot_value]
  cases marked : bmem selection.live value.val
  · rfl
  · exact False.elim (notRequired (.inr ⟨defs, value, computed, defined, marked⟩))

/-- A removed primitive may be replayed when its reads and result binding
succeed with no events and with the same process. -/
def SilentPrimitive (runtime : Runtime World) (source : State World) (body : PrimBlock) : Prop :=
  ∃ args values registers,
    body.args.mapM (Operand.read source.frame.regs) = some args ∧
    body.op.eval runtime source.currentModule source.process args = .values values source.process [] ∧
    bindResults source.frame.regs body.replacements values = some registers

private theorem forget_dead_writes (mask : Nat → Bool) {slots : List Nat}
    (dead : ∀ slot ∈ slots, mask slot = true) (regs : RegFile) (values : List FullVal) :
    forgetRegisters mask ((slots.zip values).foldl (fun regs (slot, value) => regs.write slot value) regs) =
      forgetRegisters mask regs := by
  induction slots generalizing regs values with
  | nil => rfl
  | cons slot rest ih =>
    cases values with
    | nil => rfl
    | cons value values =>
      change forgetRegisters mask
        ((rest.zip values).foldl (fun regs (slot, value) => regs.write slot value) (regs.write slot value)) = _
      rw [ih (fun s member => dead s (List.mem_cons_of_mem _ member))]
      funext index
      by_cases same : slot = index
      · subst index
        simp [forgetRegisters, dead slot (List.mem_cons_self ..)]
      · simp [forgetRegisters, RegFile.write, same]

private theorem forget_primitive_results {mask : Nat → Bool} {destinations : List Nat}
    (dead : ∀ slot ∈ destinations, mask slot = true) {regs result : RegFile} {values : List FullVal}
    (bound : bindResults regs destinations values = some result) :
    forgetRegisters mask result = forgetRegisters mask regs := by
  unfold bindResults at bound
  split at bound
  · rw [← Option.some.inj bound]
    exact forget_dead_writes mask dead regs values
  · cases bound

theorem replay_silent_primitive (runtime : Runtime World) (state : State World) (body : PrimBlock)
    (keep : Nat → Nat → Bool) (mask : Nat → Bool)
    (omitted : keep state.currentModule state.frame.point.pc = false)
    (dead : ∀ slot ∈ body.replacements, mask slot = true)
    (silent : SilentPrimitive runtime state body) :
    ∃ regs,
      execPrim runtime state body = .next [] (state.advance.withRegs regs) ∧
        projectDuplicateFrame (fun m => Compaction.position (keep m)) mask (state.advance.withRegs regs) =
          projectDuplicateFrame (fun m => Compaction.position (keep m)) mask state := by
  obtain ⟨args, values, regs, read, runs, bound⟩ := silent
  refine ⟨regs, ?_, ?_⟩
  · simp only [execPrim, read, runs, bound]
  · change PcLayout.state (fun m => Compaction.position (keep m))
      (state.advance.withRegs (forgetRegisters mask regs)) =
        projectDuplicateFrame (fun m => Compaction.position (keep m)) mask state
    rw [forget_primitive_results dead bound]
    exact Compaction.omitted_advance keep (state.withRegs (forgetRegisters mask state.frame.regs)) omitted

end BeamcProofs.Opt.FullPassSound.Dce
