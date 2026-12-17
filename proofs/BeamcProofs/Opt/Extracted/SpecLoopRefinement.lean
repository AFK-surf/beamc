import BeamcProofs.Opt.Extracted.SpecLoopProduction
import BeamcProofs.Opt.Extracted.SpecLoopSequence
import BeamcProofs.Opt.Extracted.SpecLoopSimulation

namespace BeamcProofs.Opt.Extracted.SpecLoop

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ForwardRewrite ProgramSimulation

variable {World : Type}

structure InstructionAt (p : ssa.SsaProgram) (program : Program) (state : State World)
    (f : ssa.SsaFunction) (instruction : ssa.SsaInstr) (code : Block) where
  block : ssa.SsaBlock
  blockIndex : Nat
  index : Nat
  base : Nat
  entry : List ssa.ValId
  atBlock : f.blocks.val[blockIndex]? = some block
  atInstruction : block.instrs.val[index]? = some instruction
  pc : state.frame.point.pc = CoreToFullSsa.blockPc f base blockIndex + index
  translated : CoreToFullSsa.instr f base entry instruction (CoreToFullSsa.programLink (funIndex := none) p) = some code
  placed : CoreToFullSsa.codeAt program state = some code

structure RecoveryAt {prepared target : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    (version : Version prepared target fi h worker body preheader known updated)
    (program : Program) (state : State World) where
  block : ssa.SsaBlock
  fallback : block.id = version.failure ∨ block.id = version.deopt
  index : Nat
  row : version.recovered.function.blocks.val[index]? = some block
  base : Nat
  entry : List ssa.ValId
  args : Specret.Values
  tail : block.term = .TailCallDirect (UScalar.cast .U32 worker) args
  pc : state.frame.point.pc = CoreToFullSsa.blockPc version.recovered.function base index + block.instrs.val.length
  resumePC : Nat
  reps : List CallRep
  values : List FullVal
  translated : CoreToFullSsa.term version.recovered.function base entry (fun _ => none) block.term
    (CoreToFullSsa.programLink (funIndex := none) target) = some (.callWorker resumePC reps
      (args.val.map (CoreToFullSsa.operand entry)) .tail)
  placed : CoreToFullSsa.codeAt program state = some (.control (.callWorker resumePC reps
    (args.val.map (CoreToFullSsa.operand entry)) .tail))
  read : (args.val.map (CoreToFullSsa.operand entry)).mapM (Operand.read state.frame.regs) = some values
  accepted : CallRep.acceptsAll reps values = true

/-- The linked sites identify production rows, their FullSsa instructions
and the live values used at the step. The relation keeps the source at
iteration entry while the target is still able to restart that iteration. -/
inductive Site (runtime : Runtime World) (source target : Program)
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    (version : Version prepared optimized fi h worker body preheader known updated)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  | guard {raw input : ssa.ValId} {failure : ssa.BlockId} {operand : Operand} {dst slow : Nat} {n : Int} :
      (failure = version.failure ∨ failure = version.deopt) →
      InstructionAt optimized target t version.recovered.function (.UnboxI64 raw input failure)
        (.prim ⟨.unboxI64, [operand], [dst], some slow⟩) →
      operand.read t.frame.regs = some (.int n) → (fixMin ≤ n ∧ n ≤ fixMax) →
      related s (t.advance.withRegs (t.frame.regs.write dst (.i64 (Int64.ofInt n)))) →
      Site runtime source target version related s t
  | guardFailure {raw input : ssa.ValId} {failure : ssa.BlockId} {operand : Operand} {dst slow : Nat} {value : FullVal} :
      (failure = version.failure ∨ failure = version.deopt) →
      InstructionAt optimized target t version.recovered.function (.UnboxI64 raw input failure)
        (.prim ⟨.unboxI64, [operand], [dst], some slow⟩) →
      operand.read t.frame.regs = some value → DualAbi.failsIntegerGuard value →
      related s (recoveryState runtime t slow) → Site runtime source target version related s t
  | arithmetic {tag : U8} {raw left right : ssa.ValId} {operands : Operand × Operand} {dst : Nat}
      {failLabel : Option ssa.BlockId} {failPC : Option Nat} {a b : Int64} :
      InstructionAt optimized target t version.recovered.function (arithmeticRow tag raw left right failLabel)
        (.prim ⟨.checkedI64 (arithmeticOp tag), [operands.1, operands.2], [dst], failPC⟩) →
      operands.1.read t.frame.regs = some (.i64 a) → operands.2.read t.frame.regs = some (.i64 b) →
      (Int64.minValue.toInt ≤ (arithmeticOp tag).eval a.toInt b.toInt ∧
        (arithmeticOp tag).eval a.toInt b.toInt ≤ Int64.maxValue.toInt) →
      related s (t.advance.withRegs (t.frame.regs.write dst
        (.i64 (Int64.ofInt ((arithmeticOp tag).eval a.toInt b.toInt))))) →
      Site runtime source target version related s t
  | overflow {tag : U8} {raw left right : ssa.ValId} {operands : Operand × Operand} {dst deopt : Nat} {a b : Int64} :
      InstructionAt optimized target t version.recovered.function (arithmeticRow tag raw left right (some version.deopt))
        (.prim ⟨.checkedI64 (arithmeticOp tag), [operands.1, operands.2], [dst], some deopt⟩) →
      operands.1.read t.frame.regs = some (.i64 a) → operands.2.read t.frame.regs = some (.i64 b) →
      ¬ (Int64.minValue.toInt ≤ (arithmeticOp tag).eval a.toInt b.toInt ∧
        (arithmeticOp tag).eval a.toInt b.toInt ≤ Int64.maxValue.toInt) →
      related s (recoveryState runtime t deopt) → Site runtime source target version related s t
  | box {raw boxed : ssa.ValId} {operand : Operand} {dst : Nat} {value : Int64} :
      InstructionAt optimized target t version.recovered.function (.BoxI64 boxed raw)
        (.prim ⟨.boxI64, [operand], [dst], none⟩) →
      operand.read t.frame.regs = some (.i64 value) →
      related s (t.advance.withRegs (t.frame.regs.write dst (.int value.toInt))) →
      Site runtime source target version related s t
  | resume (atTail : RecoveryAt version target t) :
      related s (DualAbi.entered runtime t atTail.resumePC atTail.values .tail) →
      Site runtime source target version related s t
  | charge {cost : U32} :
      InstructionAt optimized target t version.recovered.function (.RedsCheck cost)
        (.control (.checkReductions cost.val)) →
      related s (t.charge runtime cost.val).2.advance → Site runtime source target version related s t
  | matchingCharge {cost : U32} :
      InstructionAt prepared source s version.source (.RedsCheck cost) (.control (.checkReductions cost.val)) →
      InstructionAt optimized target t version.recovered.function (.RedsCheck cost) (.control (.checkReductions cost.val)) →
      related (s.charge runtime cost.val).2.advance (t.charge runtime cost.val).2.advance →
      Site runtime source target version related s t
  | commit {next : State World} {cost : Nat} {replayed : State World} {costs : List Nat} :
      UnrollSimulation.Segment runtime source s costs replayed →
      LiftCfgSimulation.ControlStep runtime target t cost next →
      related replayed next → Site runtime source target version related s t
  | retained : MatchStep (step runtime source) related s (step runtime target t) →
      Site runtime source target version related s t

theorem Site.matches {runtime : Runtime World} {source target : Program}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : Version prepared optimized fi h worker body preheader known updated}
    {related : State World → State World → Prop} {s t : State World}
    (site : Site runtime source target version related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  cases site with
  | guard _ atCode read bounds joined => exact (entry_step atCode.placed read bounds).1.matches joined
  | guardFailure _ atCode read failed joined =>
    exact (DualAbi.slow_integer_edge atCode.placed read failed).matches joined
  | arithmetic atCode left right bounds joined => exact (checked_step atCode.placed left right bounds).matches joined
  | overflow atCode left right overflow joined => exact (overflow_step atCode.placed left right overflow).matches joined
  | box atCode read joined => exact (box_step atCode.placed read).matches joined
  | resume atTail joined => exact (resume_tail_step atTail.placed atTail.read atTail.accepted).matches joined
  | charge atCode joined =>
    exact (Specret.ReplayStep.control (UnrollSimulation.check_step runtime target t _ atCode.placed) rfl).matches joined
  | matchingCharge left right joined => exact match_reduction_check left.placed right.placed joined
  | commit path charged joined => exact path.match_boundary charged joined
  | retained matched => exact matched

structure Linked (runtime : Runtime World) (source target : Program) (s₀ t₀ : State World)
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    (version : Version prepared optimized fi h worker body preheader known updated) where
  external : Exports
  sourceProjection : CoreToFullSsa.program (funIndex := none) prepared external = some source
  targetProjection : CoreToFullSsa.program (funIndex := none) optimized external = some target
  related : State World → State World → Prop
  entry : related s₀ t₀
  cover : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → Site runtime source target version related s t

theorem Linked.refines {runtime : Runtime World} {source target : Program} {s₀ t₀ : State World}
    {prepared optimized : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    {version : Version prepared optimized fi h worker body preheader known updated}
    (linked : Linked runtime source target s₀ t₀ version) : Refines runtime source target s₀ t₀ := by
  have matching (s t) (reachable : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (agreement : linked.related s t) : MatchStep (step runtime source) linked.related s (step runtime target t) :=
    (linked.cover s t reachable agreement).matches
  exact ⟨observable_trace_refines_paired runtime source target linked.related s₀ t₀ linked.entry matching,
    fun _ _ _ done => NativeTco.matched_final_run matching ⟨[], [], .refl _, .refl _, rfl⟩ linked.entry done⟩

/-- Refine finite language traces and terminating results of the extracted
pass. The preheader certificate also applies when a later check rejects
versioning. Successful edits use a linked reachable-site certificate for
the frozen FullSsa projection and the iteration-entry invariant. -/
theorem semantic_refinement (runtime : Runtime World) {p q : ssa.SsaProgram}
    {fi : Usize} {facts updated : opt.facts.Facts} {excluded : opt.util.BitSet} {created : alloc.vec.Vec Usize}
    (run : opt.spec.spec_loops p fi facts excluded = ok (created, q, updated))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (prepares : ∀ {before prepared h known next}, Preparation before prepared fi h known next →
      Refines runtime (program before) (program prepared) (initial before) (initial prepared))
    (links : ∀ {prepared output h worker body preheader known next}
        (version : Version prepared output fi h worker body preheader known next),
      Nonempty (Linked runtime (program prepared) (program output) (initial prepared) (initial output) version)) :
    Refines runtime (program p) (program q) (initial p) (initial q) := by
  have identity (input : ssa.SsaProgram) :
      Refines runtime (program input) (program input) (initial input) (initial input) :=
    ⟨fun _ seen => seen, fun fuel events _ done => ⟨fuel, events, done, rfl⟩⟩
  have along {out : ssa.SsaProgram} {headers : alloc.vec.Vec U32} {i : Nat} {ids : List Usize}
      (sequence : Sequence fi headers p i out ids) :
      Refines runtime (program p) (program out) (initial p) (initial out) := by
    induction sequence with
    | initial => exact identity p
    | advance _ action prior =>
      obtain ⟨_, _, _, _, worker, rewritten, _⟩ := action
      cases production_attempt (result := worker) rewritten with
      | unchanged => exact prior
      | prepared prep => exact prior.trans (prepares prep)
      | versioned prep version =>
        obtain ⟨link⟩ := links version
        exact (prior.trans (prepares prep)).trans link.refines
  rcases production_sequence run with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, sequence⟩
  · exact identity _
  · exact along sequence

end BeamcProofs.Opt.Extracted.SpecLoop
