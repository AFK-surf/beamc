import BeamcProofs.Opt.Extracted.UnboxIntsVerified

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open FullPassSound.Fold FullPassSound.Gvn

/-- SSA and layout checks shared by the integer and float unbox stages. -/
structure VerifiedLayout (p : ssa.SsaProgram) (fi : Usize) (f : ssa.SsaFunction)
    (external : Exports) : Prop where
  entryArity : ∀ eb, f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length
  exportArity : ∀ m n a id, (CoreToFullSsa.programLink p).exportId m n a = some id →
    id.val = fi.val → a = f.param_types.val.length
  externalOutside : ∀ n a pc, external f.mod_atom.val n a ≠ .function pc
  valTypesBound : f.val_types.val.length < 2 ^ 31
  definitionsUnique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup
  instructionsFit : (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32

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
    (runtime : Runtime World) : FactSoundness.RuntimeReplayInputs p w facts runtime program where
  verified stored := (static.functions stored).verified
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

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted UnboxScalar

/-- Compose the stages of an actual full Unbox run using static replay
checks. The integer intermediate is determined by its extracted run, and
the three specialization checks certify that they preserve that intermediate. -/
theorem ProductionOptStage.ofUnboxStaticReplay {contract : ProgramPassContract}
    {p mid q : ssa.SsaProgram} {fi : Usize} {f middle : ssa.SsaFunction}
    {w : Slice witness.FuncFactsWitness} {facts midFacts next : opt.facts.Facts}
    {count intCount convCount sqrtCount truncCount : U32}
    {external : Exports} {source middleCode target : Program}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (selected : p.functions.val[fi.val]? = some f)
    (integerRun : opt.unbox.unbox_ints p fi facts = ok (intCount, mid, midFacts))
    (middleSelected : mid.functions.val[fi.val]? = some middle)
    (conversion : opt.unbox.unbox_float_conv mid fi midFacts = ok (convCount, mid, midFacts))
    (squareRoot : opt.unbox.unbox_sqrt mid fi midFacts = ok (sqrtCount, mid, midFacts))
    (truncation : opt.unbox.unbox_trunc mid fi midFacts = ok (truncCount, mid, midFacts))
    (before : CoreToFullSsa.program p external = some source)
    (loweredMiddle : CoreToFullSsa.program mid external = some middleCode)
    (after : CoreToFullSsa.program q external = some target)
    (initial : VerifiedLayout p fi f external) (intermediate : VerifiedLayout mid fi middle external)
    (middleVerified : ssa.verify.verify_code middle = ok 0#u8)
    (middleIndices : ∀ (i : Nat) (fn : ssa.SsaFunction), mid.functions.val[i]? = some fn → fn.id.val = i)
    (bounds : FactReadScope.IndexBounds p)
    (wellFormed : opt.wf.check_program p = ok (.Ok ()))
    (checkedFacts : opt.facts.check p w = ok facts)
    (entries : Fold.FoldExternalEntries p external)
    (static : StaticReplayProgram p) (noBitOrFix : NoBitOrFix f facts fi) :
    ProductionOptStage contract source target := by
  obtain ⟨stages⟩ := production run
  have integers := Result.ok_injective (stages.intRun.symm.trans integerRun)
  have intProgram : stages.ints = mid := congrArg (fun result => result.2.1) integers
  have intFacts : stages.intFacts = midFacts := congrArg (fun result => result.2.2) integers
  have convRun := stages.conversionRun
  rw [intProgram, intFacts] at convRun
  have conv := Result.ok_injective (convRun.symm.trans conversion)
  have convProgram : stages.converted = mid := congrArg (fun result => result.2.1) conv
  have convFacts : stages.conversionFacts = midFacts := congrArg (fun result => result.2.2) conv
  have sqrtRun := stages.squareRootRun
  rw [convProgram, convFacts] at sqrtRun
  have sqrt := Result.ok_injective (sqrtRun.symm.trans squareRoot)
  have sqrtProgram : stages.squareRoot = mid := congrArg (fun result => result.2.1) sqrt
  have sqrtFacts : stages.squareRootFacts = midFacts := congrArg (fun result => result.2.2) sqrt
  have truncRun := stages.truncRun
  rw [sqrtProgram, sqrtFacts] at truncRun
  have trunc := Result.ok_injective (truncRun.symm.trans truncation)
  have truncProgram : stages.truncated = mid := congrArg (fun result => result.2.1) trunc
  have truncFacts : stages.truncFacts = midFacts := congrArg (fun result => result.2.2) trunc
  have truncLowered : CoreToFullSsa.program stages.truncated external = some middleCode := by
    rw [truncProgram]
    exact loweredMiddle
  have cmp := float_cmp_unchanged (no_comparison_of_projection truncLowered) stages.comparisonRun
  have floatRun : opt.unbox.unbox_floats mid fi midFacts = ok (stages.nFloat, q, next) := by
    simpa only [cmp.2.1, cmp.2.2, truncProgram, truncFacts] using stages.floatRun
  have atSource {fn} (stored : p.functions.val[fi.val]? = some fn) : f = fn :=
    Option.some.inj (selected.symm.trans stored)
  have atMiddle {fn} (stored : mid.functions.val[fi.val]? = some fn) : middle = fn :=
    Option.some.inj (middleSelected.symm.trans stored)
  have intStage : ProductionOptStage contract source middleCode :=
    .ofUnboxIntsVerified integerRun before loweredMiddle
      (fun _ eb stored => atSource stored ▸ initial.entryArity eb)
      (fun m n a id exported arityMatch _ stored => atSource stored ▸ initial.exportArity m n a id exported arityMatch)
      (fun _ stored => atSource stored ▸ initial.externalOutside)
      (fun _ stored => atSource stored ▸ initial.valTypesBound)
      (fun _ stored => atSource stored ▸ initial.definitionsUnique)
      (fun _ stored => (static.functions stored).verified)
      (fun _ stored => atSource stored ▸ initial.instructionsFit)
      bounds wellFormed checkedFacts entries (fun runtime _ => static.runtimeInputs runtime)
      (fun _ stored => atSource stored ▸ noBitOrFix)
  have floatStage : ProductionOptStage contract middleCode target :=
    .ofUnboxFloatsVerified floatRun loweredMiddle after middleIndices
      (fun _ eb stored => atMiddle stored ▸ intermediate.entryArity eb)
      (fun m n a id exported arityMatch _ stored => atMiddle stored ▸ intermediate.exportArity m n a id exported arityMatch)
      (fun _ stored => atMiddle stored ▸ intermediate.externalOutside)
      (fun _ stored => atMiddle stored ▸ intermediate.valTypesBound)
      (fun _ stored => atMiddle stored ▸ intermediate.definitionsUnique)
      (fun _ stored => atMiddle stored ▸ middleVerified)
      (fun _ stored => atMiddle stored ▸ intermediate.instructionsFit)
  exact ⟨fun runtime valid =>
    (ProductionPipeline.single intStage |>.append (ProductionPipeline.single floatStage)).sound runtime valid⟩

end BeamcProofs.Opt.FullPassSound
