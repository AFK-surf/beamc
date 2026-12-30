import BeamcProofs.Opt.FullPassSound.Fold.InstalledActivation
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceCallSites

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)

variable {core : ssa.SsaProgram} {facts : opt.facts.Facts} {program : Program}
  {runtime : Runtime World} {state : State World}

inductive InstalledCallSite (active : InstalledActivation core facts runtime program state)
    (term : Term) (mode : CallMode) : Prop where
  | direct {site : Licm.SourcePoint active.fn} {dsts args : alloc.vec.Vec ssa.ValId}
      {id : ssa.FuncId} {failure : Option ssa.BlockId} :
      site.pc active.base = state.frame.point.pc →
      site.block.instrs.val[site.column]? = some (.CallDirect dsts id args failure) →
      CoreToFullSsa.instr active.fn active.base active.code.entry.params.val
        (.CallDirect dsts id args failure) active.code.link = some (.control term) →
      InstalledCallSite active term mode
  | saving {site : Licm.SourcePoint active.fn} {opcode : ssa.SsaInstr} {destinations : List Nat} :
      site.pc active.base = state.frame.point.pc →
      site.block.instrs.val[site.column]? = some opcode →
      (∀ dsts callee args fail, opcode ≠ .CallDirect dsts callee args fail) →
      callDestinations mode = some destinations →
      InstalledCallSite active term mode
  | directTail {site : Licm.SourcePoint active.fn} {id : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId} :
      site.pc active.base = state.frame.point.pc → site.column = site.block.instrs.val.length →
      site.block.term = .TailCallDirect id args →
      CoreToFullSsa.term active.fn active.base active.code.entry.params.val
        active.code.resolve site.block.term active.code.link = some term →
      mode = .tail →
      InstalledCallSite active term mode
  | dynamicTail {site : Licm.SourcePoint active.fn} :
      site.pc active.base = state.frame.point.pc → site.column = site.block.instrs.val.length →
      DynamicTailCall site.block.term →
      CoreToFullSsa.term active.fn active.base active.code.entry.params.val
        active.code.resolve site.block.term active.code.link = some term →
      mode = .tail →
      InstalledCallSite active term mode

/-- The physical call mode is recovered from the original checked source
coordinate, including mixed direct and dynamic call paths. -/
theorem InstalledActivation.call_site
    (active : InstalledActivation core facts runtime program state)
    {term : Term} {mode : CallMode} (rows : active.fn.blocks.val.length ≤ 2 ^ 32)
    (read : (program.blocks state.currentModule)[state.frame.point.pc]? = some (.control term))
    (modeAt : controlCallMode term = some mode) :
    InstalledCallSite active term mode := by
  obtain ⟨actual, loaded, coordinate⟩ := active.location
  cases Option.some.inj (loaded.symm.trans read)
  cases coordinate with
  | instruction row column block opcode _ atRow found pc compiled =>
    let index : U32 := UScalar.ofNatCore row (by
      have inside := (List.getElem?_eq_some_iff.mp atRow).1
      scalar_tac)
    let site : Licm.SourcePoint active.fn :=
      ⟨index, block, atRow, column, (List.getElem?_eq_some_iff.mp found).1.le⟩
    cases opcode
    case CallDirect dsts callee args fail => exact .direct (site := site) pc.symm found compiled
    all_goals
      obtain ⟨_, destinations⟩ := (instruction_control compiled).1.saving_mode modeAt
      exact .saving (site := site) pc.symm found (by intro _ _ _ _ impossible; cases impossible) destinations
  | terminator row block term atRow pc compiled =>
    let index : U32 := UScalar.ofNatCore row (by
      have inside := (List.getElem?_eq_some_iff.mp atRow).1
      scalar_tac)
    let site : Licm.SourcePoint active.fn :=
      ⟨index, block, atRow, block.instrs.val.length, Nat.le_refl _⟩
    have decoded := compiled
    rw [active.codeResolve] at decoded
    obtain ⟨tailMode, ⟨id, args, direct⟩ | dynamic⟩ := terminator_call decoded modeAt
    · exact .directTail (site := site) pc.symm rfl direct compiled tailMode
    · exact .dynamicTail (site := site) pc.symm rfl dynamic compiled tailMode

end BeamcProofs.Opt.FullPassSound.Fold
