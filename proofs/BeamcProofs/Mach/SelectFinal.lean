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
  | jump {label} : FinalOp code pc next (.Jmp label)
  | tailDirect {callee} : code[pc]? = some (.TailJmpFunc callee) → FinalOp code pc next (.TailJmpFunc callee)
  | tailIndirect {reg} : code[pc]? = some (.TailJmpInd reg) → FinalOp code pc next (.TailJmpInd reg)
  | stop : code[pc]? = some .Ret → FinalOp code pc next .Ret

/-- Every instruction in the half-open interval is a label. The endpoint
    itself is the next instruction to execute. -/
def LabelSpan (code : List mach.MachOp) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ ∀ i, lo ≤ i → i < hi → ∃ label, LabelAt code label i

theorem LabelSpan.refl (code : List mach.MachOp) (pc : Nat) : LabelSpan code pc pc :=
  ⟨Nat.le_refl _, fun _ h₁ h₂ => (Nat.not_lt_of_ge h₁ h₂).elim⟩

theorem LabelSpan.single {code : List mach.MachOp} {pc : Nat} {label : U32}
    (atLabel : LabelAt code label pc) : LabelSpan code pc (pc + 1) := by
  refine ⟨by omega, ?_⟩
  intro i lo hi
  obtain rfl : i = pc := by omega
  exact ⟨label, atLabel⟩

theorem LabelSpan.trans {code : List mach.MachOp} {a b c : Nat}
    (first : LabelSpan code a b) (second : LabelSpan code b c) : LabelSpan code a c := by
  refine ⟨first.1.trans second.1, ?_⟩
  intro i lo hi
  by_cases cut : i < b
  · exact first.2 i lo cut
  · exact second.2 i (Nat.le_of_not_gt cut) hi

theorem LabelSpan.map {source final : List mach.MachOp} {pcMap : Nat → Nat} {lo hi : Nat}
    (span : LabelSpan source lo hi)
    (row : ∀ pc label, LabelAt source label pc → LabelSpan final (pcMap pc) (pcMap (pc + 1))) :
    LabelSpan final (pcMap lo) (pcMap hi) := by
  induction hi with
  | zero =>
    obtain rfl : lo = 0 := by have := span.1; omega
    exact .refl _ _
  | succ hi ih =>
    by_cases done : lo = hi + 1
    · rw [done]
      exact .refl _ _
    · have lower : lo ≤ hi := by have := span.1; omega
      have preceding : LabelSpan source lo hi :=
        ⟨lower, fun i left right => span.2 i left (by omega)⟩
      obtain ⟨label, atLabel⟩ := span.2 hi lower (by omega)
      exact (ih preceding).trans (row hi label atLabel)

/-- Reindexing of a postprocessed path. Conditional jumps and retained
    unconditional jumps preserve their targets. Omitted jumps execute a
    silent sequence of labels up to the relocated destination. -/
structure FinalLayout (merged final : List mach.MachOp) (pcMap : Nat → Nat) : Prop where
  entry : pcMap 0 = 0
  instruction : ∀ pc op, merged[pc]? = some op → FinalOp final (pcMap pc) (pcMap (pc + 1)) op
  target : ∀ (pc k : Nat) (cc : mach.Cond) (label : U32),
    merged[pc]? = some (.Jcc cc label) → LabelAt merged label k → LabelAt final label (pcMap k)
  jump : ∀ pc label, merged[pc]? = some (.Jmp label) →
    (final[pcMap pc]? = some (.Jmp label) ∧
      ∀ k, LabelAt merged label k → LabelAt final label (pcMap k)) ∨
    (∀ k, LabelAt merged label k → LabelSpan final (pcMap pc) (pcMap k))

private theorem FinalLayout.labels {source final : List mach.MachOp} {pcMap : Nat → Nat}
    (layout : FinalLayout source final pcMap) {lo hi : Nat} (span : LabelSpan source lo hi) :
    LabelSpan final (pcMap lo) (pcMap hi) := by
  apply span.map
  intro i label atLabel
  cases layout.instruction i (.Label label) atLabel with
  | keep atFinal advance => rw [advance]; exact .single atFinal
  | omitLabel collapse => rw [collapse]; exact .refl _ _

/-- Compose reindexings even when the second pass deletes labels that the
    first pass traversed from an omitted jump. -/
theorem FinalLayout.trans {source middle final : List mach.MachOp} {f g : Nat → Nat}
    (first : FinalLayout source middle f) (second : FinalLayout middle final g) :
    FinalLayout source final (g ∘ f) := by
  refine ⟨by simp [first.entry, second.entry], ?_, ?_, ?_⟩
  · intro pc op atOp
    cases first.instruction pc op atOp with
    | keep atMiddle advance =>
      simpa only [Function.comp_apply, advance] using second.instruction (f pc) op atMiddle
    | omitLabel collapse =>
      exact .omitLabel (congrArg g collapse)
    | jump => exact .jump
    | tailDirect atMiddle =>
      cases second.instruction (f pc) _ atMiddle with
      | keep atFinal _ | tailDirect atFinal => exact .tailDirect atFinal
    | tailIndirect atMiddle =>
      cases second.instruction (f pc) _ atMiddle with
      | keep atFinal _ | tailIndirect atFinal => exact .tailIndirect atFinal
    | stop atMiddle =>
      cases second.instruction (f pc) _ atMiddle with
      | keep atFinal _ | stop atFinal => exact .stop atFinal
  · intro pc k cc label atOp atLabel
    cases first.instruction pc (.Jcc cc label) atOp with
    | keep atMiddle _ => exact second.target _ _ _ _ atMiddle (first.target _ _ _ _ atOp atLabel)
  · intro pc label atOp
    rcases first.jump pc label atOp with ⟨atMiddle, relocated⟩ | omitted
    · rcases second.jump (f pc) label atMiddle with ⟨atFinal, targets⟩ | omitted
      · exact .inl ⟨atFinal, fun k atLabel => targets (f k) (relocated k atLabel)⟩
      · exact .inr (fun k atLabel => omitted (f k) (relocated k atLabel))
    · exact .inr (fun k atLabel => second.labels (omitted k atLabel))

private theorem LabelSpan.trace {code : List mach.MachOp} {lo hi : Nat}
    {target : Target} {sp : U8} (span : LabelSpan code lo hi) (m : MState) :
    Star (functionLTS target sp code) (m.goto lo) [] (m.goto hi) := by
  induction hi with
  | zero =>
    obtain rfl : lo = 0 := by have := span.1; omega
    exact .refl _
  | succ hi ih =>
    by_cases done : lo = hi + 1
    · rw [done]
      exact .refl _
    · have lower : lo ≤ hi := by have := span.1; omega
      have preceding : LabelSpan code lo hi :=
        ⟨lower, fun i left right => span.2 i left (by omega)⟩
      obtain ⟨label, atLabel⟩ := span.2 hi lower (by omega)
      exact (ih preceding).trans (.single (e := none) ⟨rfl, .localStep (.label atLabel)⟩)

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
    by_cases isJump : ∃ label, op = mach.MachOp.Jmp label
    · obtain ⟨label, rfl⟩ := isJump
      obtain ⟨k, atLabel, rfl⟩ := jump_step_only atOp step
      rcases layout.jump m.pc label atOp with ⟨finalAt, labels⟩ | omitted
      · exact .single (e := none) ⟨rfl, .localStep (.jmp finalAt (labels k atLabel))⟩
      · exact (omitted k atLabel).trace m
    cases layout.instruction m.pc op atOp with
    | keep finalAt nextAt =>
      have mapped := remap_mach_step (pcMap := pcMap) (final := final)
        (fun read => by cases Option.some.inj (read.symm.trans atOp); exact finalAt)
        (fun k label branch atLabel => by
          rcases branch with jump | ⟨cc, conditional⟩
          · exact (isJump ⟨label, Option.some.inj (atOp.symm.trans jump)⟩).elim
          · exact layout.target _ k cc label conditional atLabel)
        nextAt step
      exact .single (e := none) ⟨rfl, .localStep mapped⟩
    | omitLabel nextAt =>
      rw [label_step_only atOp step]
      change Star (functionLTS target sp final) _ [] (m.adv.goto (pcMap (m.pc + 1)))
      rw [nextAt]
      exact .refl _
    | jump => exact (isJump ⟨_, rfl⟩).elim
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
      finish.regs = last.regs ∧ finish.mem = last.mem := by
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
    exact ⟨replay, exitAt, retAt, rfl, rfl⟩

/-- Compose a successful top-level selector, verified execution of its merged
    body, and a mapping derived from its actual postprocessed output. -/
theorem select_function_final_refines
    {p : lower_rt.LowProgram} {i : Usize} {target : Target}
    {ws : Slice witness.FuncRegAllocWitness} {nt : Slice Bool} {compact : Bool}
    {out : mach.PhysMachFunction} {m : MState} (entry : m.pc = 0)
    (run : mach.select_function p i target ws nt compact = ok (.Ok out))
    {ri : mach.RegInfo} (registers : mach.reg_info target = ok ri)
    {Q : (Nat → BitVec 64) → BeamcProofs.Sim.Memory → Prop}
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
        merged.val[last.pc + 1]? = some .Ret ∧ Q last.regs last.mem) :
    ∃ last, Star (functionLTS target ri.sp out.ops.val) m [] last ∧
      out.ops.val[last.pc]? = some (.FrameExit out.frame_size) ∧
      out.ops.val[last.pc + 1]? = some .Ret ∧ Q last.regs last.mem := by
  obtain ⟨s, prologue, selected, start, count, live, offsets, merged, safepoints,
    init, actualRegs, prog, targetAt, empty, cold, hot, bound, prologueRun, blocksRun, mergeRun, points, post⟩ :=
    select_function_stages run
  obtain ⟨pcMap, rawLast, layout, trace, exitAt, retAt, result⟩ :=
    body s prologue selected start count live offsets merged safepoints init prog targetAt empty cold hot bound
      prologueRun blocksRun mergeRun points post
  obtain ⟨replay, exitAt, retAt, regs, mem⟩ := final_layout_returns layout entry trace exitAt retAt
  have riAt := Result.ok_injective (actualRegs.symm.trans registers)
  rw [targetAt, riAt] at replay
  refine ⟨rawLast.goto (pcMap rawLast.pc), replay, ?_, retAt, ?_⟩
  · simpa only [post.frame] using exitAt
  · rw [regs, mem]
    exact result

end BeamcProofs.Mach.SelectRefinement
