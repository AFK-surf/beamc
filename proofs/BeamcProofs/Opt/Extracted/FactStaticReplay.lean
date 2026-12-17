import BeamcProofs.Opt.Extracted.FactStackRuntime

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open FullPassSound.Fold FullPassSound.Gvn

/-- The checker replay uses ordinary SSA transfers on this fragment. A
failing arithmetic instruction may remain if its destination is not a
tagged term. BIF calls and generic Float tests require separate contracts. -/
structure StaticReplayFunction (f : ssa.SsaFunction) : Prop where
  verified : ssa.verify.verify_code f = ok 0#u8
  edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32
  smallType : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId} {n : I64},
    f.blocks.val[row]? = some block → block.instrs.val[column]? = some (.ConstSmall dst n) →
    f.val_types.val[dst.val]? = some .Term ∨ f.val_types.val[dst.val]? = some .I64
  noCheckedTerm : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst lhs rhs : ssa.ValId}
    {op : I64Op} {exit : ssa.BlockId}, f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (arithmeticInstruction op dst lhs rhs (some exit)) →
    opt.facts.is_term f dst ≠ ok true
  tupleFits : ∀ {row column : Nat} {block : ssa.SsaBlock} {dst : ssa.ValId}
    {elements : alloc.vec.Vec ssa.ValId} {needsCheck : Bool}, f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.MakeTuple dst elements needsCheck) → elements.val.length < 2 ^ 32
  noBif : ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {intrinsic : ssa.InlineBif} {modAtom funAtom : U32} {fail : Option ssa.BlockId},
    f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.Prim dsts (.Bif intrinsic modAtom funAtom) args fail) → False
  noFloatTest : ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId}, f.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.Prim dsts (.TypeTest .Float) args fail) → False

structure StaticReplayProgram (p : ssa.SsaProgram) : Prop where
  functions : ∀ {fi : Usize} {f}, p.functions.val[fi.val]? = some f → StaticReplayFunction f
  literalFits : ∀ {id : Nat} {elements : alloc.vec.Vec U32},
    p.literals.val[id]? = some (.Tuple elements) → elements.val.length < 2 ^ 32

theorem StaticReplayProgram.runtimeInputs {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} {program : Program} (static : StaticReplayProgram p)
    (runtime : Runtime World) (notApply : Fold.CalleesNotApply runtime p) :
    FactSoundness.RuntimeReplayInputs p w facts runtime program where
  verified stored := (static.functions stored).verified
  calleesNotApply := notApply
  edges stored := (static.functions stored).edgesFit
  transfers stored := {
    small := (static.functions stored).smallType
    checked := fun atRow atInstruction term _ =>
      ((static.functions stored).noCheckedTerm atRow atInstruction term).elim
    tupleFits := (static.functions stored).tupleFits
    literalFits := static.literalFits }
  builtins stored := by
    intro row column block dsts args intrinsic modAtom funAtom fail dst atRow atInstruction
    exact ((static.functions stored).noBif atRow atInstruction).elim
  float _ stored _ := by
    intro row column block dsts args fail atRow atInstruction
    exact ((static.functions stored).noFloatTest atRow atInstruction).elim

end BeamcProofs.Opt.Extracted.UnboxScalar
