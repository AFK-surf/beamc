import BeamcProofs.Sim.BeamToSsa.LiftBoundsFields
import BeamcProofs.Sim.BeamToSsa.LiftFunction

/-! # The literals a lifted function pushed sit at its literal base in the program (`LINKED-PUSHED`)

`lift_function` starts from `lit_base = len lits` (`LiftFunction.initialState`) and no later pass
writes it (`LiftBoundsFields`, whose table carries the literal base), so the emitted literal base
is the length of the pool the function was lifted against (`emitted_lit_base`). The production
`lift_program` lifts each function against the pool before it and appends its pushed literals
unchanged (`LiftProgram.lift_program_functions_pooled`), so that pool followed by the pushed
literals is a prefix of the program's literal arena, and the pushed literals sit at the literal
base (`pushed_of_pool`): the `LinkedLift.pushed` field, which `linked_lift` / `linked_lift_entry`
prove from that prefix.

Only the sequential `lift_program` is covered (`RealLift.lifts`); the parallel
`lift_planned` / `lift_finish` path relocates the function's literals (`rebase_literals`) and is
not what the compiler runs. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftPushed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- The analysis passes keep `lift_function`'s initial literal base, the pool's length:
`split_blocks` only sets the block bounds and the label table, and the later passes keep the
`LiftBoundsFields` table. -/
theorem prepared_lit_base {input : LiftInput} {info : ssa.program.FuncInfo} {ready : FnLift}
    (prepared : LiftFunction.Prepared input info ready) :
    ready.lit_base = UScalar.cast .U32 (Slice.len input.lits) := by
  obtain ⟨labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun,
    prunedRun, handlerRun, liveRun⟩ := prepared
  have a : split.lit_base = (LiftFunction.initialState input info labels).lit_base := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, splitRun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp splitRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective splitRun)
    rfl
  have b := congrArg (fun x => x.2.2.2) (LiftBoundsFields.Worker.compute_layout _ _ _ layoutRun)
  have c := congrArg (fun x => x.2.2.2) (LiftBoundsFields.Worker.compute_effects _ _ _ effectsRun)
  have d := congrArg (fun x => x.2.2.2) (LiftBoundsFields.Worker.prune_guard_failures _ _ _ prunedRun)
  have e := congrArg (fun x => x.2.2.2) (LiftBoundsFields.Worker.handler_analysis _ _ _ handlerRun)
  have g := congrArg (fun x => x.2.2.2) (LiftBoundsFields.Worker.liveness _ _ liveRun)
  simp only [LiftBoundsFields.effectTable] at b c d e g
  rw [g, e, d, c, b, a]
  rfl

/-- The emitted literal base is the length of the pool the function was lifted against. -/
theorem emitted_lit_base {input : LiftInput} {info : ssa.program.FuncInfo} {ready emitted : FnLift}
    (prepared : LiftFunction.Prepared input info ready)
    (emission : FnLift.lift_all ready input = ok (.Ok (), emitted)) :
    emitted.lit_base = UScalar.cast .U32 (Slice.len input.lits) := by
  have kept := congrArg (fun x => x.2.2.2) (LiftBoundsFields.Worker.lift_all _ _ _ emission)
  simp only [LiftBoundsFields.effectTable] at kept
  exact kept.trans (prepared_lit_base prepared)

/-- **`LINKED-PUSHED`.** When the pool a function was lifted against, followed by its pushed
literals, is a prefix of the program's literal arena (`lift_program_functions_pooled`), the arena
holds the pushed literals at the emitted literal base. -/
theorem pushed_of_pool {core : ssa.SsaProgram} {input : LiftInput} {info : ssa.program.FuncInfo}
    {ready emitted : FnLift}
    (prepared : LiftFunction.Prepared input info ready)
    (emission : FnLift.lift_all ready input = ok (.Ok (), emitted))
    (fits : input.lits.val.length < 2 ^ 32)
    (inside : input.lits.val ++ emitted.new_lits.val <+: core.literals.val) :
    ∀ (k : Nat) (node : ssa.LitNode), emitted.new_lits.val[k]? = some node →
      core.literals.val[emitted.lit_base.val + k]? = some node := by
  intro k node atK
  have baseVal : emitted.lit_base.val = input.lits.val.length := by
    rw [emitted_lit_base prepared emission, UScalar.cast_val_eq, Slice.len_val]
    change input.lits.val.length % 2 ^ UScalarTy.U32.numBits = input.lits.val.length
    apply Nat.mod_eq_of_lt
    simpa [UScalarTy.numBits] using fits
  have within : k < emitted.new_lits.val.length := (List.getElem?_eq_some_iff.mp atK).1
  obtain ⟨rest, whole⟩ := inside
  rw [baseVal, ← whole, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left within]
  exact atK

end BeamcProofs.Sim.BeamToSsa.LiftPushed
