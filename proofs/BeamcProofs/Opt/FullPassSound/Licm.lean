import BeamcProofs.Opt.Extracted.Licm
import BeamcProofs.Opt.FullPassSound.Motion

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

/-- The real LICM speculation check admits a tuple projection only
with an in-range tuple fact. A tuple satisfying that fact produces a
value silently in any process, including in the loop preheader. -/
theorem production_tuple_projection {core : ssa.SsaProgram} {fi : Std.Usize} {facts : opt.facts.Facts}
    {dst tuple : ssa.ValId} {index : Std.U32}
    (candidate : opt.licm.speculatable core fi facts (.TupleGet dst tuple index) = ok true)
    (fields : List FullVal)
    (realizesFact : ∀ arity, opt.facts.Facts.val facts fi tuple = ok (.Tuple arity) →
      fields.length = arity.val) :
    ∃ field, fields[index.val]? = some field ∧
      ∀ (runtime : Runtime World) (caller : Nat) (process : Process World),
        Prim.eval runtime caller process (.tupleGet index.val) [.tuple fields] =
          .values [field] process [] := by
  obtain ⟨arity, fact, within⟩ := Extracted.Licm.speculated_tuple_index candidate
  have bound : index.val < fields.length := by
    rw [realizesFact arity fact]
    exact within
  refine ⟨fields[index.val], List.getElem?_eq_getElem bound, ?_⟩
  intro runtime caller process
  simp [Prim.eval, List.getElem?_eq_getElem bound]

theorem production_tuple_projection_across_edge
    {core : ssa.SsaProgram} {fi : Std.Usize} {facts : opt.facts.Facts}
    {dst tuple : ssa.ValId} {index : Std.U32}
    (candidate : opt.licm.speculatable core fi facts (.TupleGet dst tuple index) = ok true)
    (runtime : Runtime World) (state : State World) (edge : Edge) (operand : Operand)
    (fields : List FullVal)
    (realizesFact : ∀ arity, opt.facts.Facts.val facts fi tuple = ok (.Tuple arity) →
      fields.length = arity.val)
    (reads : ([operand] : List Operand).mapM (Operand.read state.frame.regs) = some [.tuple fields])
    (keepsInput : ∀ slot ∈ ([operand] : List Operand).flatMap operandSlots,
      slot ∉ edge.arguments.map Prod.fst)
    (takes : execEdge runtime state edge = .next trace after) :
    ∃ field, fields[index.val]? = some field ∧
      ([operand] : List Operand).mapM (Operand.read after.frame.regs) = some [.tuple fields] ∧
      Prim.eval runtime after.currentModule after.process (.tupleGet index.val) [.tuple fields] =
        .values [field] after.process [] := by
  obtain ⟨field, lookup, evaluates⟩ := production_tuple_projection (World := World)
    candidate fields realizesFact
  exact ⟨field, lookup, replay_pure_after_edge runtime state edge (.tupleGet index.val) [operand]
    reads (evaluates runtime state.currentModule) keepsInput takes⟩

end BeamcProofs.Opt.FullPassSound.Licm
