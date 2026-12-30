import BeamcProofs.Sim.BeamToSsa.LiftSsaExt
import BeamcProofs.Spec.FullBeamSpec

/-!
# BIF calls with a fail label (`LIFT-LINK-BIF-FAIL`)

A `bif`/`gc_bif` with a fail label `{f,L}` whose call the type analysis does not prove total lifts
to `CallBif dst m n args (some trampoline)` (`ssa/lift.rs`, `lift_bif` and `fail_edge`): the
trampoline is a parameterless block that jumps to `L`, not a `try`/`catch` landing. Both
projections (`CoreToFullSsa.instrExt` and `LiftSsaExt.instr`) lower such a row to the BIF call
with an ordinary failure exit (`CoreToFullSsa.bifFailure`), at the same position and with the
same `blockPc`.

This file states what that row is and that it takes the step of the source instruction
`.exec (.callBif m f) srcs [dst] (some L)`: both call `Runtime.callBif` on the same values, write
the result on success, and on a raised outcome jump to the fail label and raise nothing.

The edge-free `CallBif` is lowered to `.control (.callImport …)`. That reaches the same
`Runtime.callBif` only when the export table resolves the key to `.builtin`, and charges one
reduction first. The failure row does neither: like the source, it calls the BIF directly.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftBifFailure

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted

/-! ## The row -/

/-- The fail-label row of a `CallBif`. -/
theorem bifFailure_callBif {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst : ssa.ValId} {m n : U32} {args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
    {edge : ssa.BlockId} {target : ssa.SsaBlock}
    (found : f.blocks.val[edge.val]? = some target) (empty : target.params.val = []) :
    CoreToFullSsa.bifFailure f base entry (.CallBif dst m n args fail) edge =
      some (.prim ⟨.callBif m.val n.val, args.val.map (CoreToFullSsa.operand entry),
        [CoreToFullSsa.slot entry dst], some (CoreToFullSsa.blockPc f base edge.val)⟩) := by
  simp [CoreToFullSsa.bifFailure, LiftSsaExt.continuation_some found empty]

/-- `instrExt` on a `CallBif` whose edge is not a handler block. -/
theorem instrExt_callBif_failure {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    {dst : ssa.ValId} {m n : U32} {args : alloc.vec.Vec ssa.ValId} {edge : ssa.BlockId}
    {target : ssa.SsaBlock}
    (notHandler : CoreToFullSsa.exceptionTarget f base edge = none)
    (found : f.blocks.val[edge.val]? = some target) (empty : target.params.val = []) :
    CoreToFullSsa.instrExt names f base entry (.CallBif dst m n args (some edge)) link resume =
      some (.prim ⟨.callBif m.val n.val, args.val.map (CoreToFullSsa.operand entry),
        [CoreToFullSsa.slot entry dst], some (CoreToFullSsa.blockPc f base edge.val)⟩) := by
  simp only [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, notHandler]
  exact bifFailure_callBif found empty

/-- `LiftSsaExt.instr` on the same row: the same block, as a reference row. -/
theorem instr_callBif_failure {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {dst : ssa.ValId} {m n : U32} {args : alloc.vec.Vec ssa.ValId} {edge : ssa.BlockId}
    {target : ssa.SsaBlock}
    (notHandler : CoreToFullSsa.exceptionTarget f base edge = none)
    (found : f.blocks.val[edge.val]? = some target) (empty : target.params.val = []) :
    LiftSsaExt.instr names f base entry (.CallBif dst m n args (some edge)) link =
      some (.reference (.prim ⟨.callBif m.val n.val, args.val.map (CoreToFullSsa.operand entry),
        [CoreToFullSsa.slot entry dst], some (CoreToFullSsa.blockPc f base edge.val)⟩)) := by
  simp only [LiftSsaExt.instr, CoreToFullSsa.callEdge, notHandler, bifFailure_callBif found empty,
    Option.map_some]

/-! ## The step: the source BIF instruction and the failure row agree -/

/-- What a BIF call with fail label `fail` does from `s` with result register `dst`, given the
outcome of `Runtime.callBif`: write the value and fall through, or jump to `fail` raising
nothing. -/
def bifFailureStep (runtime : Runtime World) (s : State World) (dst fail : Nat) :
    BifOutcome × Process World × Trace → TracedStep (State World)
  | (.returned value, process, trace) =>
    .next trace { s.advance.withRegs (s.frame.regs.write dst value) with process }
  | (.raised _, process, trace) => (jump runtime { s with process } fail).prepend trace

/-- The source instruction `.exec (.callBif m f) srcs [dst] (some L)`. -/
theorem source_bif_failure (runtime : Runtime World) (p : FullBeam.Program) (s : State World)
    {m f dst fail : Nat} {srcs : List FullBeam.Src} {values : List FullVal}
    (read : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values) :
    FullBeam.exec runtime p s (.exec (.callBif m f) srcs [dst] (some fail)) =
      bifFailureStep runtime s dst fail (runtime.callBif s.process s.currentModule m f values) := by
  rcases call : runtime.callBif s.process s.currentModule m f values with ⟨outcome, process, ev⟩
  cases outcome <;>
    simp [FullBeam.exec, read, Prim.eval, call, RegFile.writeMany, bifFailureStep]

/-- The failure row `.prim ⟨.callBif m f, operands, [dst], some L⟩`. -/
theorem target_bif_failure (runtime : Runtime World) (t : State World)
    {m f dst fail : Nat} {operands : List FullSsa.Operand} {values : List FullVal}
    (read : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values) :
    FullSsa.execPrim runtime t ⟨.callBif m f, operands, [dst], some fail⟩ =
      bifFailureStep runtime t dst fail (runtime.callBif t.process t.currentModule m f values) := by
  rcases call : runtime.callBif t.process t.currentModule m f values with ⟨outcome, process, ev⟩
  cases outcome <;>
    simp [FullSsa.execPrim, read, Prim.eval, call, FullSsa.bindResults, bifFailureStep] <;> rfl

/-- **The two sides call the same BIF.** From register files that read the same values, in the
same module and process, the source instruction and the failure row make the same call and take
the same branch: a raised outcome jumps to the fail label on both sides and raises nothing. -/
theorem bif_failure_agree (runtime : Runtime World) (p : FullBeam.Program) (s t : State World)
    {m f sourceDst targetDst sourceFail targetFail : Nat} {srcs : List FullBeam.Src}
    {operands : List FullSsa.Operand} {values : List FullVal}
    (sourceRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (targetRead : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values)
    (sameModule : t.currentModule = s.currentModule) (sameProcess : t.process = s.process) :
    ∃ outcome, runtime.callBif s.process s.currentModule m f values = outcome ∧
      FullBeam.exec runtime p s (.exec (.callBif m f) srcs [sourceDst] (some sourceFail)) =
        bifFailureStep runtime s sourceDst sourceFail outcome ∧
      FullSsa.execPrim runtime t ⟨.callBif m f, operands, [targetDst], some targetFail⟩ =
        bifFailureStep runtime t targetDst targetFail outcome := by
  refine ⟨_, rfl, source_bif_failure runtime p s sourceRead, ?_⟩
  rw [target_bif_failure runtime t targetRead, sameModule, sameProcess]

end BeamcProofs.Sim.BeamToSsa.LiftBifFailure
