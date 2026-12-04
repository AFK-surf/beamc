module
public import BeamcCore.Opt.StagesTypes
@[expose] public section

open Aeneas.Std

namespace BeamcCore.Opt

/-- Results of the Rust verification leaves used by the extracted optimizer.
Instantiate these fields with the production results to specialize the driver.
The structural verifier and the whole-program facts worklist remain extraction
boundaries until their Rust bodies can be translated. -/
structure OptimizerChecks where
  checkProgram : ssa.SsaProgram → Result (core.result.Result Unit CompileError)
  checkFacts : ssa.SsaProgram → Slice witness.FuncFactsWitness → Result opt.facts.Facts

def opt.wf.check_program (checks : OptimizerChecks) :
    ssa.SsaProgram → Result (core.result.Result Unit CompileError) :=
  checks.checkProgram

def opt.facts.check (checks : OptimizerChecks) :
    ssa.SsaProgram → Slice witness.FuncFactsWitness → Result opt.facts.Facts :=
  checks.checkFacts

def alloc.string.String.Insts.CoreCloneClone.clone (text : String) : Result String :=
  _root_.alloc.string.String.Insts.CoreCloneClone.clone text

end BeamcCore.Opt
