import BeamcProofs.Mach.SelectFunction

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep LabelAt)
open BeamcProofs.Spec.Mach (Star)

/-- A retained instruction advances one place in the final stream.
    Peephole deletion may elide a label reached by fallthrough. Retained
    returns may be followed by an unreachable barrier. -/
inductive FinalOp (code : List mach.MachOp) (pc next : Nat) : mach.MachOp → Prop
  | keep {op} : code[pc]? = some op → next = pc + 1 → FinalOp code pc next op
  | omitLabel {label} : next = pc → FinalOp code pc next (.Label label)
  | keepJump {label} : code[pc]? = some (.Jmp label) → FinalOp code pc next (.Jmp label)
  | omitJump {label} : next = pc → FinalOp code pc next (.Jmp label)
  | tailDirect {callee} : code[pc]? = some (.TailJmpFunc callee) → FinalOp code pc next (.TailJmpFunc callee)
  | tailIndirect {reg} : code[pc]? = some (.TailJmpInd reg) → FinalOp code pc next (.TailJmpInd reg)
  | stop : code[pc]? = some .Ret → FinalOp code pc next .Ret

/-- The reindexing used to replay a postprocessed hot path. Branch targets
    must remain labels even when other labels are removed. -/
structure FinalLayout (merged final : List mach.MachOp) (pcMap : Nat → Nat) : Prop where
  entry : pcMap 0 = 0
  instruction : ∀ pc op, merged[pc]? = some op → FinalOp final (pcMap pc) (pcMap (pc + 1)) op
  target : ∀ (pc k : Nat) (label : U32),
    (merged[pc]? = some (mach.MachOp.Jmp label) ∨
      ∃ cc, merged[pc]? = some (mach.MachOp.Jcc cc label)) →
    LabelAt merged label k → LabelAt final label (pcMap k)
  omitted_jump : ∀ pc k label, merged[pc]? = some (.Jmp label) →
    pcMap (pc + 1) = pcMap pc → LabelAt merged label k → pcMap k = pcMap pc

private theorem jump_step_only {code : List mach.MachOp} {m next : MState} {label : U32}
    (atJump : code[m.pc]? = some (.Jmp label)) (step : MachStep code m next) :
    ∃ k, LabelAt code label k ∧ next = m.goto k := by
  cases step <;> simp_all
  exact ⟨_, by assumption, rfl⟩

private theorem mach_step_opcode {code : List mach.MachOp} {m next : MState}
    (step : MachStep code m next) : ∃ op, code[m.pc]? = some op ∧ op ≠ .Ret := by
  cases step <;> exact ⟨_, by assumption, by intro h; cases h⟩

private theorem label_step_only {code : List mach.MachOp} {m next : MState} {label : U32}
    (atLabel : code[m.pc]? = some (.Label label)) (step : MachStep code m next) :
    next = m.adv := by
  cases step <;> simp_all

private theorem final_layout_step {merged final : List mach.MachOp} {pcMap : Nat → Nat}
    {target : Target} {sp : U8} {m next : MState} (layout : FinalLayout merged final pcMap)
    (step : FunctionStep target sp merged m next) :
    Star (functionLTS target sp final) (m.goto (pcMap m.pc)) [] (next.goto (pcMap next.pc)) := by
  cases step with
  | localStep step =>
    obtain ⟨op, atOp, ordinary⟩ := mach_step_opcode step
    cases layout.instruction m.pc op atOp with
    | keep finalAt nextAt =>
      have mapped := remap_mach_step (pcMap := pcMap) (final := final)
        (fun read => by cases Option.some.inj (read.symm.trans atOp); exact finalAt)
        (layout.target _) nextAt step
      exact .single (e := none) ⟨rfl, .localStep mapped⟩
    | omitLabel nextAt =>
      rw [label_step_only atOp step]
      change Star (functionLTS target sp final) _ [] (m.adv.goto (pcMap (m.pc + 1)))
      rw [nextAt]
      exact .refl _
    | keepJump finalAt =>
      obtain ⟨k, labelAt, rfl⟩ := jump_step_only atOp step
      have target := layout.target m.pc k _ (.inl atOp) labelAt
      exact .single (e := none) ⟨rfl, .localStep (.jmp finalAt target)⟩
    | omitJump nextAt =>
      obtain ⟨k, labelAt, rfl⟩ := jump_step_only atOp step
      change Star (functionLTS target sp final) _ [] ((m.goto k).goto (pcMap k))
      rw [layout.omitted_jump _ _ _ atOp nextAt labelAt]
      exact .refl _
    | tailDirect _ => cases step <;> simp_all
    | tailIndirect _ => cases step <;> simp_all
    | stop _ => exact (ordinary rfl).elim
  | enterFrame allowed atOp =>
    rename_i frame
    cases layout.instruction _ _ atOp with
    | keep finalAt nextAt =>
      have h := FunctionStep.enterFrame (target := target) (sp := sp)
        (m := m.goto (pcMap m.pc)) allowed finalAt
      have same : (frameEffect target sp true frame (m.goto (pcMap m.pc))).adv =
          (frameEffect target sp true frame m).adv.goto (pcMap (m.pc + 1)) := by
        rw [nextAt]
        unfold frameEffect
        split <;> cases target <;> rfl
      rw [same] at h
      have pc : (frameEffect target sp true frame m).adv.pc = m.pc + 1 := by
        simp only [MState.adv, frameEffect_pc]
      rw [pc]
      exact .single (e := none) ⟨rfl, h⟩

  | exitFrame allowed atOp =>
    rename_i frame
    cases layout.instruction _ _ atOp with
    | keep finalAt nextAt =>
      have h := FunctionStep.exitFrame (target := target) (sp := sp)
        (m := m.goto (pcMap m.pc)) allowed finalAt
      have same : (frameEffect target sp false frame (m.goto (pcMap m.pc))).adv =
          (frameEffect target sp false frame m).adv.goto (pcMap (m.pc + 1)) := by
        rw [nextAt]
        unfold frameEffect
        split <;> cases target <;> rfl
      rw [same] at h
      have pc : (frameEffect target sp false frame m).adv.pc = m.pc + 1 := by
        simp only [MState.adv, frameEffect_pc]
      rw [pc]
      exact .single (e := none) ⟨rfl, h⟩

theorem final_layout_trace {merged final : List mach.MachOp} {pcMap : Nat → Nat}
    {target : Target} {sp : U8} {m finish : MState} {events}
    (layout : FinalLayout merged final pcMap)
    (trace : Star (functionLTS target sp merged) m events finish) :
    Star (functionLTS target sp final) (m.goto (pcMap m.pc)) events
      (finish.goto (pcMap finish.pc)) := by
  apply Spec.Mach.Star.rec (L := functionLTS target sp merged)
    (motive := fun before events after _ =>
      Star (functionLTS target sp final) (before.goto (pcMap before.pc)) events
        (after.goto (pcMap after.pc))) ?_ ?_ trace
  · exact fun _ => .refl _
  · intro a b c e events step rest ih
    obtain ⟨rfl, step⟩ := step
    exact (final_layout_step layout step).trans ih

/-- A local return trace from the selected function's entry is preserved
    through the actual final operation layout. -/
theorem final_layout_returns {merged final : List mach.MachOp} {pcMap : Nat → Nat}
    {target : Target} {sp : U8} {m last : MState} {frame : U32}
    (layout : FinalLayout merged final pcMap) (entry : m.pc = 0)
    (trace : Star (functionLTS target sp merged) m [] last)
    (atExit : merged[last.pc]? = some (.FrameExit frame))
    (atRet : merged[last.pc + 1]? = some .Ret) :
    let finish := last.goto (pcMap last.pc)
    Star (functionLTS target sp final) m [] finish ∧
      final[finish.pc]? = some (.FrameExit frame) ∧ final[finish.pc + 1]? = some .Ret ∧
      finish.regs = last.regs := by
  have entryState : m.goto (pcMap m.pc) = m := by
    rw [entry, layout.entry, ← entry]
    cases m
    rfl
  have replay := final_layout_trace layout trace
  rw [entryState] at replay
  cases layout.instruction _ _ atExit with
  | keep exitAt nextAt =>
    have retAt : final[pcMap last.pc + 1]? = some .Ret := by
      rw [← nextAt]
      cases layout.instruction _ _ atRet with
      | keep found _ => exact found
      | stop found => exact found
    exact ⟨replay, exitAt, retAt, rfl⟩

/-- Compose a successful top-level selector, verified execution of its merged
    body, and a mapping derived from its actual postprocessed output. -/
theorem select_function_final_refines
    {p : lower_rt.LowProgram} {i : Usize} {target : Target}
    {ws : Slice witness.FuncRegAllocWitness} {nt : Slice Bool} {compact : Bool}
    {out : mach.PhysMachFunction} {m : MState} (entry : m.pc = 0)
    (run : mach.select_function p i target ws nt compact = ok (.Ok out))
    {ri : mach.RegInfo} (registers : mach.reg_info target = ok ri)
    {Q : (Nat → BitVec 64) → Prop}
    (body : ∀ (s prologue selected : mach.Sel) growStart count live offsets merged safepoints,
      selectFunctionInit p i target ws nt compact = ok (s, live, offsets, safepoints) →
      s.prog = p → s.target = target → s.ops.val = [] → s.cold.val = [] → s.in_cold = false →
      s.frame ≤ mach.MAX_FRAME_BYTES →
      mach.emit_function_prologue s = ok (.Ok growStart, prologue) →
      mach.select_function_blocks prologue live offsets count = ok (.Ok selected) →
      mach.merge_function_ops s.frame growStart selected.ops selected.cold = ok merged →
      safepoints.len = count → FunctionPostprocess s selected merged safepoints out →
      ∃ pcMap last, FinalLayout merged.val out.ops.val pcMap ∧
        Star (functionLTS s.target s.ri.sp merged.val) m [] last ∧
        merged.val[last.pc]? = some (.FrameExit s.frame) ∧
        merged.val[last.pc + 1]? = some .Ret ∧ Q last.regs) :
    ∃ last, Star (functionLTS target ri.sp out.ops.val) m [] last ∧
      out.ops.val[last.pc]? = some (.FrameExit out.frame_size) ∧
      out.ops.val[last.pc + 1]? = some .Ret ∧ Q last.regs := by
  obtain ⟨s, prologue, selected, start, count, live, offsets, merged, safepoints,
    init, actualRegs, prog, targetAt, empty, cold, hot, bound, prologueRun, blocksRun, mergeRun, points, post⟩ :=
    select_function_stages run
  obtain ⟨pcMap, rawLast, layout, trace, exitAt, retAt, result⟩ :=
    body s prologue selected start count live offsets merged safepoints init prog targetAt empty cold hot bound
      prologueRun blocksRun mergeRun points post
  obtain ⟨replay, exitAt, retAt, regs⟩ := final_layout_returns layout entry trace exitAt retAt
  have riAt := Result.ok_injective (actualRegs.symm.trans registers)
  rw [targetAt, riAt] at replay
  refine ⟨rawLast.goto (pcMap rawLast.pc), replay, ?_, retAt, ?_⟩
  · simpa only [post.frame] using exitAt
  · exact regs ▸ result

end BeamcProofs.Mach.SelectRefinement
