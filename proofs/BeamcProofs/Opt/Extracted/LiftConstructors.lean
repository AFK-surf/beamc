import BeamcProofs.Opt.Extracted.LiftControl

namespace BeamcProofs.Opt.Extracted.LiftConstructors

open Aeneas Aeneas.Std BeamcCore.Opt Spec Result
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open LiftControl (result_primitive_spec)

private abbrev Arguments := alloc.vec.Vec ssa.ValId

theorem map_put_emission {dst : ssa.ValId} {args : Arguments} {fail : Option ssa.BlockId}
    {isExact : Bool} {emitted : ssa.SsaInstr}
    (run : ssa.lift.map_put_instr dst args fail isExact = ok emitted) :
    ∃ dsts, emitted = .Prim dsts (if isExact then .MapPutExact else .MapPutAssoc) args fail ∧
      dsts.val = [dst] := by
  cases isExact <;> exact result_primitive_spec (by simpa [ssa.lift.map_put_instr, bind_ok] using run)

theorem record_update_emission {dst : ssa.ValId} {args : Arguments} {size : U32}
    {indices : alloc.vec.Vec U32} {inplace : Bool} {emitted : ssa.SsaInstr}
    (run : ssa.lift.record_update_instr dst args size indices inplace = ok emitted) :
    ∃ dsts, emitted = .Prim dsts (.UpdateRecord size indices inplace) args none ∧ dsts.val = [dst] :=
  result_primitive_spec run

theorem bitstring_create_emission {dst : ssa.ValId} {args : Arguments} {fail : Option ssa.BlockId}
    {unit : U32} {segments : alloc.vec.Vec ssa.BsSegment} {emitted : ssa.SsaInstr}
    (run : ssa.lift.bitstring_create_instr dst args fail unit segments = ok emitted) :
    ∃ dsts, emitted = .Prim dsts (.BsCreateBin unit segments) args fail ∧ dsts.val = [dst] :=
  result_primitive_spec run

/-- The production try-case instruction binds class, reason, and stack in
the order used by the lifter when it replaces x0, x1, and x2. -/
theorem get_exception_emission {cls reason stack : ssa.ValId} {emitted : ssa.SsaInstr}
    (run : ssa.lift.get_exception_instr cls reason stack = ok emitted) :
    ∃ dsts, emitted = .Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none ∧
      dsts.val = [cls, reason, stack] := by
  unfold ssa.lift.get_exception_instr at run
  obtain ⟨dsts₁, push₁, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dsts₂, push₂, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨dsts₃, push₃, result⟩ := (bind_eq_ok _ _ _).mp rest
  refine ⟨dsts₃, (Result.ok_injective result).symm, ?_⟩
  rw [push_ok _ _ _ push₃, push_ok _ _ _ push₂, push_ok _ _ _ push₁]
  rfl

/-- Assoc and exact update keep their distinct reference primitives and the
destination chosen by the lifter. This projection covers the no-fail edge. -/
theorem map_put_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) {dst : ssa.ValId} {args : Arguments}
    {isExact : Bool} {emitted : ssa.SsaInstr}
    (run : ssa.lift.map_put_instr dst args none isExact = ok emitted) :
    CoreToFullSsa.instr f base entry emitted link = some (.prim
      ⟨if isExact then .putMapExact else .putMapAssoc,
        args.val.map (CoreToFullSsa.operand entry), [CoreToFullSsa.slot entry dst], none⟩) := by
  obtain ⟨dsts, rfl, outputs⟩ := map_put_emission run
  cases isExact
  · change some (FullSsa.Block.prim ⟨.putMapAssoc, args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), none⟩) = _
    simp [outputs]
  · change some (FullSsa.Block.prim ⟨.putMapExact, args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), none⟩) = _
    simp [outputs]

theorem record_update_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) {dst : ssa.ValId} {args : Arguments} {size : U32}
    {indices : alloc.vec.Vec U32} {inplace : Bool} {emitted : ssa.SsaInstr}
    (run : ssa.lift.record_update_instr dst args size indices inplace = ok emitted) :
    CoreToFullSsa.instr f base entry emitted link = some (.prim
      ⟨.updateRecord size.val (indices.val.map (·.val)),
        args.val.map (CoreToFullSsa.operand entry), [CoreToFullSsa.slot entry dst], none⟩) := by
  obtain ⟨dsts, rfl, outputs⟩ := record_update_emission run
  change some (FullSsa.Block.prim
    ⟨.updateRecord size.val (indices.val.map (·.val)), args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), none⟩) = _
  simp [outputs]

end BeamcProofs.Opt.Extracted.LiftConstructors
