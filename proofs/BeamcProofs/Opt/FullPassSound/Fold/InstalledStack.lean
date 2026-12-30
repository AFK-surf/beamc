import BeamcProofs.Opt.FullPassSound.Fold.InstalledResume

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (slot)

variable {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
  {runtime : Runtime World}

/-- A suspended caller remembers the result row of the function it
called. A direct tail call composes the checked relation between result
rows before the next function replaces the active frame. -/
inductive InstalledStack (core : ssa.SsaProgram) (facts : opt.facts.Facts)
    (runtime : Runtime World) (program : Program) : Nat → List Continuation → Prop where
  | empty {current : Nat} : InstalledStack core facts runtime program current []
  | saved {current expected : Nat} {before : State World} {frame : Continuation}
      (caller : InstalledActivation core facts runtime program before)
      (earlier : InstalledStack core facts runtime program caller.fi.val before.stack)
      (returns : ∀ {values : List FullVal}, ReturnedFacts facts current values →
        ReturnedFacts facts expected values)
      (resume : ∀ {returning after : State World} {values : List FullVal} {trace : Trace},
        returning.stack = frame :: before.stack →
        returnValues returning values = .next trace after →
        ProgramReachable runtime program after →
        ReturnedFacts facts expected values →
        ∃ next : InstalledActivation core facts runtime program after, next.fi = caller.fi) :
      InstalledStack core facts runtime program current (frame :: before.stack)

theorem InstalledStack.tail {current callee : Nat} {stack : List Continuation}
    (pending : InstalledStack core facts runtime program current stack)
    (returns : ∀ {values : List FullVal}, ReturnedFacts facts callee values →
      ReturnedFacts facts current values) :
    InstalledStack core facts runtime program callee stack := by
  cases pending with
  | empty => exact .empty
  | saved caller earlier contract resume =>
    exact .saved caller earlier (fun {_} values => contract (returns values)) resume

theorem InstalledStack.return_values {current : Nat} {returning after : State World}
    {values : List FullVal} {trace : Trace}
    (pending : InstalledStack core facts runtime program current returning.stack)
    (takes : returnValues returning values = .next trace after)
    (afterReached : ProgramReachable runtime program after)
    (checked : ReturnedFacts facts current values) :
    ∃ resumed : InstalledActivation core facts runtime program after,
      InstalledStack core facts runtime program resumed.fi.val after.stack := by
  generalize exactStack : returning.stack = frames at pending
  cases pending with
  | empty =>
    simp only [returnValues, exactStack] at takes
    split at takes <;> cases takes
  | saved caller earlier contract resume =>
    obtain ⟨resumed, sameFn⟩ := resume exactStack takes afterReached (contract checked)
    have restored := (returnValues_register_effect returning values exactStack takes).2.1
    refine ⟨resumed, ?_⟩
    rw [sameFn, restored]
    exact earlier

/-- Saving a direct call constructs the caller's resume rule from the
actual continuation and the production comparison of return facts. -/
theorem InstalledStack.save_direct {before : State World}
    (caller : InstalledActivation core facts runtime program before)
    (pending : InstalledStack core facts runtime program caller.fi.val before.stack)
    {site : Licm.SourcePoint caller.fn} {term : Term}
    {destinations arguments : alloc.vec.Vec ssa.ValId} {id : ssa.FuncId} {failure : Option ssa.BlockId}
    (verified : ssa.verify.verify_code caller.fn = ok 0#u8)
    (fits : instructionCount caller.fn.blocks.val < 2 ^ 32) (rows : caller.fn.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments caller.fn = ok graph → graph.slist.val.length < 2 ^ 32)
    (reached : ProgramReachable runtime program before)
    (atPc : site.pc caller.base = before.frame.point.pc)
    (atCall : site.block.instrs.val[site.column]? = some (.CallDirect destinations id arguments failure))
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (mode : controlCallMode term = some (.keepMany (destinations.val.map (slot caller.code.entry.params.val))))
    (notBuiltin : NoBuiltinImport runtime program term) :
    InstalledStack core facts runtime program id.val
      (directCallStack before (.keepMany (destinations.val.map (slot caller.code.entry.params.val)))) := by
  refine .saved caller pending (fun {_} result => result) ?_
  intro returning after values trace stacked returns _ result
  obtain ⟨next, sameFn, _, _⟩ :=
    caller.resume_direct verified fits rows edgesFit reached atPc atCall read mode notBuiltin stacked returns result
  exact ⟨next, sameFn⟩

/-- Dynamic calls store the caller frame without relying on a callee
fact row. The opcode's own transfer covers its eventual write. -/
theorem InstalledStack.save_non_direct {before : State World}
    (caller : InstalledActivation core facts runtime program before)
    (pending : InstalledStack core facts runtime program caller.fi.val before.stack)
    {site : Licm.SourcePoint caller.fn} {opcode : ssa.SsaInstr} {term : Term} {mode : CallMode}
    {frame : Continuation} {callee : Nat}
    (verified : ssa.verify.verify_code caller.fn = ok 0#u8)
    (fits : instructionCount caller.fn.blocks.val < 2 ^ 32) (rows : caller.fn.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments caller.fn = ok graph → graph.slist.val.length < 2 ^ 32)
    (domain : ReferenceTransferInput caller.code runtime caller.fi core)
    (builtins : BifDestinationFacts caller.code runtime caller.fi)
    (float : ∀ {dsts args fail}, opcode = .Prim dsts (.TypeTest .Float) args fail →
      FloatTestOperandIsBoxed caller.code runtime site.row.val site.column args caller.table)
    (reached : ProgramReachable runtime program before)
    (atPc : site.pc caller.base = before.frame.point.pc)
    (atCall : site.block.instrs.val[site.column]? = some opcode)
    (nonDirect : ∀ dsts callee args fail, opcode ≠ .CallDirect dsts callee args fail)
    (read : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (callMode : controlCallMode term = some mode) (notBuiltin : NoBuiltinImport runtime program term)
    (savedFrame : frame.frame = before.advance.frame)
    (slots : callDestinations mode = some (frame.workerDsts.getD [frame.dst])) :
    InstalledStack core facts runtime program callee (frame :: before.stack) := by
  refine .saved caller pending (fun {_} result => result) ?_
  intro returning after values trace stacked returns afterReached _
  obtain ⟨next, sameFn, _, _⟩ :=
    caller.resume_non_direct verified fits rows edgesFit domain builtins float reached
      afterReached atPc atCall nonDirect read (call_mode_nonlocal callMode)
      (ReferenceBuiltinTransition.no_import read notBuiltin) savedFrame
      (call_continuation callMode slots _) stacked returns
  exact ⟨next, sameFn⟩

end BeamcProofs.Opt.FullPassSound.Fold
