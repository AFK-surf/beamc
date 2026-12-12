import BeamcProofs.Mach.SelectPeephole

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState)
open BeamcProofs.Spec.Mach (Star)

/-- Step the source frame teardown in its target ABI, then transport its
    return observation through a finite CFG simulation. -/
theorem CfgRefines.frameExit {target sp source final}
    (refines : CfgRefines target sp source final) {m last : MState} {frame : U32}
    (entry : m.pc = 0) (path : Star (functionLTS target sp source) m [] last)
    (bounded : frame ≤ mach.MAX_FRAME_BYTES)
    (atExit : source[last.pc]? = some (.FrameExit frame))
    (atRet : source[last.pc + 1]? = some .Ret) :
    let exited := (frameEffect target sp false frame last).adv
    ∃ finish, Star (functionLTS target sp final) m [] finish ∧
      final[finish.pc]? = some .Ret ∧ CfgExitAgreement target sp exited finish := by
  let exited := (frameEffect target sp false frame last).adv
  have step : FunctionStep target sp source last exited := .exitFrame bounded atExit
  have after : source[exited.pc]? = some .Ret := by
    change source[(frameEffect target sp false frame last).pc + 1]? = some .Ret
    rw [frameEffect_pc]
    exact atRet
  exact refines.run entry (path.trans (.single (e := none) ⟨rfl, step⟩)) .ret after

/-- The execution before peephole cleanup can already have a frameless return.
    Transport an ABI observation from that execution to the selected output. -/
theorem select_function_cfg_return_refines
    {p : lower_rt.LowProgram} {i : Usize} {target : Target}
    {ws : Slice witness.FuncRegAllocWitness} {nt : Slice Bool} {compact : Bool}
    {out : mach.PhysMachFunction} {m : MState} (entry : m.pc = 0)
    (run : mach.select_function p i target ws nt compact = ok (.Ok out))
    {ri : mach.RegInfo} (registers : mach.reg_info target = ok ri)
    {Q : MState → Prop}
    (visible : ∀ a b, CfgExitAgreement target ri.sp a b → Q a → Q b)
    (body : ∀ (s prologue selected : mach.Sel) growStart count live offsets merged safepoints,
      selectFunctionInit p i target ws nt compact = ok (s, live, offsets, safepoints) →
      mach.reg_info target = ok s.ri → s.prog = p → s.target = target →
      s.ops.val = [] → s.cold.val = [] → s.in_cold = false → s.frame ≤ mach.MAX_FRAME_BYTES →
      mach.emit_function_prologue s = ok (.Ok growStart, prologue) →
      mach.select_function_blocks prologue live offsets count = ok (.Ok selected) →
      mach.merge_function_ops s.frame growStart selected.ops selected.cold = ok merged →
      safepoints.len = count → FunctionPostprocess s selected merged safepoints out →
      ∃ framed last,
        finishSelectedFrame s out.saved_csr_mask merged = ok (out.frame_size, framed) ∧
        CfgRefines s.target s.ri.sp framed.val out.ops.val ∧
        Star (functionLTS s.target s.ri.sp framed.val) m [] last ∧
        framed.val[last.pc]? = some .Ret ∧ Q last) :
    ∃ finish, Star (functionLTS target ri.sp out.ops.val) m [] finish ∧
      out.ops.val[finish.pc]? = some .Ret ∧ Q finish := by
  obtain ⟨s, prologue, selected, start, count, live, offsets, merged, safepoints,
    init, actualRegs, prog, targetAt, empty, cold, hot, bound, prologueRun, blocksRun, mergeRun, points, post, -⟩ :=
    select_function_stages run
  obtain ⟨_, last, _, refines, trace, retAt, value⟩ :=
    body s prologue selected start count live offsets merged safepoints init actualRegs prog targetAt
      empty cold hot bound prologueRun blocksRun mergeRun points post
  obtain ⟨finish, executed, terminal, agreement⟩ := refines.run entry trace .ret retAt
  have riAt := Result.ok_injective (actualRegs.symm.trans registers)
  rw [targetAt, riAt] at executed agreement
  exact ⟨finish, executed, terminal, visible _ _ agreement value⟩

/-- Connect actual production selection to execution of the final code.
    The body obligation receives the actual merge and postprocess receipts.
    Its trace ends before frame teardown; the resulting observation is
    taken after teardown at the machine return. -/
theorem select_function_cfg_refines
    {p : lower_rt.LowProgram} {i : Usize} {target : Target}
    {ws : Slice witness.FuncRegAllocWitness} {nt : Slice Bool} {compact : Bool}
    {out : mach.PhysMachFunction} {m : MState} (entry : m.pc = 0)
    (run : mach.select_function p i target ws nt compact = ok (.Ok out))
    {ri : mach.RegInfo} (registers : mach.reg_info target = ok ri)
    {Q : MState → Prop}
    (visible : ∀ a b, CfgExitAgreement target ri.sp a b → Q a → Q b)
    (body : ∀ (s prologue selected : mach.Sel) growStart count live offsets merged safepoints,
      selectFunctionInit p i target ws nt compact = ok (s, live, offsets, safepoints) →
      mach.reg_info target = ok s.ri → s.prog = p → s.target = target → s.ops.val = [] → s.cold.val = [] → s.in_cold = false →
      s.frame ≤ mach.MAX_FRAME_BYTES →
      mach.emit_function_prologue s = ok (.Ok growStart, prologue) →
      mach.select_function_blocks prologue live offsets count = ok (.Ok selected) →
      mach.merge_function_ops s.frame growStart selected.ops selected.cold = ok merged →
      safepoints.len = count → FunctionPostprocess s selected merged safepoints out →
      ∃ last, CfgRefines s.target s.ri.sp merged.val out.ops.val ∧
        Star (functionLTS s.target s.ri.sp merged.val) m [] last ∧
        merged.val[last.pc]? = some (.FrameExit s.frame) ∧
        merged.val[last.pc + 1]? = some .Ret ∧
        Q (frameEffect s.target s.ri.sp false s.frame last).adv) :
    ∃ finish, Star (functionLTS target ri.sp out.ops.val) m [] finish ∧
      out.ops.val[finish.pc]? = some .Ret ∧ Q finish := by
  obtain ⟨s, prologue, selected, start, count, live, offsets, merged, safepoints,
    init, actualRegs, prog, targetAt, empty, cold, hot, bound, prologueRun, blocksRun, mergeRun, points, post, -⟩ :=
    select_function_stages run
  obtain ⟨last, refines, trace, exitAt, retAt, value⟩ :=
    body s prologue selected start count live offsets merged safepoints init actualRegs prog targetAt empty cold hot bound
      prologueRun blocksRun mergeRun points post
  obtain ⟨finish, executed, terminal, agreement⟩ := refines.frameExit entry trace bound exitAt retAt
  have riAt := Result.ok_injective (actualRegs.symm.trans registers)
  rw [targetAt, riAt] at executed agreement value
  exact ⟨finish, executed, terminal, visible _ _ agreement value⟩

end BeamcProofs.Mach.SelectRefinement
