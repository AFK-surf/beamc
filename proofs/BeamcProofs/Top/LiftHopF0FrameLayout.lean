/-
**Frames switch (U1, F-A): the layout facts of an F0 function with a Y area.** With `allocate*`
admitted an F0 function may have Y registers, so the facts that came from `ny = 0`
(`LiftHopF0Layout.placement_no_y`) are restated through L1's any-Y layout lemmas
(`LayoutXOperand`): an F0 operand is a `LayoutArg`, a placement inside its block is in the
function's code range, and `call_ext_only`'s arity is inside the X bank by its implicit X count.
-/
import BeamcProofs.Top.LayoutXOperand
import BeamcProofs.Top.ImplicitX
import BeamcProofs.Top.LiftHopSharedFacts
import BeamcProofs.Top.LiftF0Sites

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- At a placement strictly inside its block, the bytecode index is in the function's code range
`[fi.start, fi.end)` of the prepared function. -/
theorem placement_in_range {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    site.lifted.ready.fi.start.val ≤ site.bytecode.val ∧ site.bytecode.val < site.lifted.ready.fi.end.val := by
  obtain ⟨info, prepared⟩ := site.lifted.prepared
  obtain ⟨-, -, startsLow, endsHigh⟩ := SharedRegisters.prepared_layout prepared
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, before, _, _⟩ := site.emission
  have bounds : LiftBoundsFields.effectTable site.state = LiftBoundsFields.effectTable site.lifted.start :=
    (LiftBoundsFields.emission_bounds before).trans
      ((LiftBoundsFields.block_start_bounds started).trans (LiftBoundsFields.function_bounds path))
  have startTables := site.lifted.startTables
  simp only [LiftMixed.analysisTables, Prod.mk.injEq] at startTables
  have pathBounds := LiftBoundsFields.function_bounds path
  simp only [LiftBoundsFields.effectTable, Prod.mk.injEq] at pathBounds bounds
  have blockInStarts : blockIn.bstart = site.lifted.ready.bstart := pathBounds.1.trans startTables.2.2.1
  have stateEnds : site.state.bend = site.lifted.ready.bend := bounds.2.1.trans startTables.2.2.2.1
  obtain ⟨_, label, _, _, _, labelAt, startIndex, _, _⟩ := LiftMixed.block_start_shape started
  have walked := SharedRegisters.emission_index_mono before
  rw [blockInStarts] at labelAt
  have low := startsLow _ _ labelAt
  rw [stateEnds] at stopAt
  have high := endsHigh _ _ stopAt
  have withinVal : site.bytecode.val < stop.val := within
  dsimp only at walked
  rw [prepared_ready_fi prepared]
  omega


/-- An F0 operand is one `compute_layout` reads without the F area (`LayoutXOperand.LayoutArg`). -/
theorem f0_layoutArg : ∀ ins, LiftAdmit.Admitted ins → ∀ a ∈ ins.args.val, LayoutXOperand.LayoutArg a := by
  intro ins h a mem
  have arg := LiftAdmit.Admitted.args h a mem
  cases a with
  | List l =>
    simp only [LiftF0Rows.F0Arg] at arg
    simp only [LayoutXOperand.LayoutArg]
    intro x hx
    have := arg x hx
    cases x <;> simp_all [LiftF0Rows.F0Leaf, LayoutXOperand.LayoutLeaf]
  | _ => revert arg; simp [LiftF0Rows.F0Arg, LiftF0Rows.F0Leaf, LayoutXOperand.LayoutArg, LayoutXOperand.LayoutLeaf]

/-- Every operand of every instruction of a placed function is a `LayoutArg` under `F0Only`. -/
theorem placement_layoutArgs {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : BeamcProofs.Spec.FullMachine.Frame}
    (setting : Setting runtime core real lifted folded) (f0 : F0Only real)
    (site : LiftMixed.FramePlacement core s t) :
    ∀ ins ∈ site.lifted.input.m.code.val, ∀ a ∈ ins.args.val, LayoutXOperand.LayoutArg a :=
  fun ins member => f0_layoutArg ins (f0 _ (placement_module_mem setting site) ins member)

/-- **`CALL-ARITY-BELOW` for any Y area.** A placed `call_ext_only Arity Import` inside its block has
its arity inside the X bank: `compute_layout` raises `nx` to every instruction's implicit X count,
which for `call_ext_only` is the arity (`implicit_x`). -/
theorem callArityBelow_frames : LiftF0Sites.CallArityBelow := by
  intro World runtime core _ real lifted folded s t ins n i stop setting f0 site atIns op operands small stopAt within
  obtain ⟨lo, hi⟩ := placement_in_range site stopAt within
  have op16 : ins.opcode = 78#u16 := UScalar.eq_of_val_eq (by simpa using op)
  have implicit : BeamcCore.Lift.ssa.lift.implicit_x ins = ok (UScalar.cast .U32 n) := by
    unfold BeamcCore.Lift.ssa.lift.implicit_x
    have ne : (alloc.vec.Vec.is_empty ins.args) = ok false := by
      simp [alloc.vec.Vec.is_empty, operands]
    have at0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamArg) ins.args 0#usize =
        ok (.Unsigned n) := by
      rw [alloc.vec.Vec.index_slice_index]
      unfold alloc.vec.Vec.index_usize
      have e : ins.args[(0#usize : Usize).val]? = ins.args.val[0]? := rfl
      rw [e, operands]; rfl
    simp [ne, at0, BeamcCore.Lift.ssa.lift.uval, op16]
  have castV : (UScalar.cast .U32 n).val = n.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
  have := LayoutXOperand.placement_implicit_x site (placement_layoutArgs setting f0 site) lo hi atIns implicit
    (by omega)
  omega

/-- **`X-ARGS-BELOW` for any Y area.** The collected X registers are at most the placed
instruction's implicit X count, which `compute_layout` puts inside the X bank. -/
theorem xArgsBelow_frames : LiftF0Sites.XArgsBelow := by
  intro World runtime core _ real lifted folded s t site n ids ins stop ix setting f0 found stopAt within
    implicit le le' _ small
  obtain ⟨lo, hi⟩ := placement_in_range site stopAt within
  have := LayoutXOperand.placement_implicit_x site (placement_layoutArgs setting f0 site) lo hi found implicit
    (by omega)
  omega

/-- **The closure register of a placed `call_fun Arity` is inside the X bank** (any Y area):
`compute_layout` raises `nx` past the implicit `Arity + 1`. -/
theorem placed_call_fun_bank {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : BeamcProofs.Spec.FullMachine.Frame}
    (setting : Setting runtime core real lifted folded) (f0 : F0Only real)
    (site : LiftMixed.FramePlacement core s t) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beamc_core.beam.BeamInstr} {n : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (op : ins.opcode = 75#u16)
    (args : ins.args.val = [.Unsigned n]) (byte : n.val ≤ 255) :
    n.val < site.state.lay.nx.val := by
  obtain ⟨lo, hi⟩ := placement_in_range site stopAt within
  obtain ⟨ix, implicit, ixv⟩ := ImplicitX.implicit_x_call_fun op (by simp [args]) byte
  have := LayoutXOperand.placement_implicit_x site (placement_layoutArgs setting f0 site) lo hi found implicit
    (by omega)
  omega

end BeamcProofs.Top.LiftHopGeneric
