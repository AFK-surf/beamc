import BeamcProofs.Opt.FullPassSound.ReachingDefs
import BeamcProofs.Opt.FullPassSound.Licm.Budget
import BeamcProofs.Opt.FullPassSound.Licm.HoistRun

namespace BeamcProofs.Opt.FullPassSound.Licm

open Spec FullMachine FullSsa

private theorem writeMany_exists (regs : RegFile) (slots : List Nat) (values : List FullVal)
    (width : slots.length = values.length) :
    ∃ written, regs.writeMany slots values = some written := by
  induction slots generalizing regs values with
  | nil =>
    cases values with
    | nil => exact ⟨regs, rfl⟩
    | cons value rest => simp at width
  | cons dst slots ih =>
    cases values with
    | nil => simp at width
    | cons head rest =>
      exact ih (regs.write dst head) rest (Nat.succ.inj width)

private theorem zip_left_mem {α β : Type} {xs : List α} {ys : List β}
    {x : α} {y : β} (paired : (x, y) ∈ xs.zip ys) : x ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at paired
  | cons head rest ih =>
    cases ys with
    | nil => simp at paired
    | cons value tail =>
      rw [List.zip_cons_cons, List.mem_cons] at paired
      rcases paired with equal | later
      · exact List.mem_cons.mpr (.inl (congrArg Prod.fst equal))
      · exact List.mem_cons_of_mem _ (ih later)

private theorem read_zip (regs : RegFile) (slots : List Nat) (values : List FullVal)
    (width : slots.length = values.length)
    (read : ∀ slot value, (slot, value) ∈ slots.zip values → regs slot = some value) :
    slots.mapM regs = some values := by
  induction slots generalizing values with
  | nil =>
    cases values with
    | nil => rfl
    | cons _ _ => simp at width
  | cons slot slots ih =>
    cases values with
    | nil => simp at width
    | cons head rest =>
      have readHead := read slot head List.mem_cons_self
      have readTail := ih rest (Nat.succ.inj width)
        (fun index value found => read index value (List.mem_cons_of_mem _ found))
      simp only [List.mapM_cons, readHead, readTail]
      rfl

/-- The two legs through an appended preheader use the same ordered
arguments as the original edge, with one temporary binding per argument. -/
theorem forwarded_arguments {regs : RegFile} {values : List FullVal} {fresh : List Nat}
    (width : fresh.length = values.length) (unique : fresh.Nodup) :
    ∃ via, regs.writeMany fresh values = some via ∧
      fresh.mapM via = some values ∧
      ∀ slot, slot ∉ fresh → via slot = regs slot := by
  obtain ⟨via, installed⟩ := writeMany_exists regs fresh values width
  exact ⟨via, installed, read_zip _ _ _ width
    (fun _ _ paired => writeMany_read_result installed unique paired),
    (RegisterEffect.writeMany installed).unchanged⟩

private theorem writeMany_agrees_except (source target : RegFile) (slots : List Nat)
    (values : List FullVal) (ignored : List Nat)
    {old new : RegFile}
    (same : ∀ slot, slot ∉ ignored → target slot = source slot)
    (written : source.writeMany slots values = some old)
    (rewritten : target.writeMany slots values = some new) :
    ∀ slot, slot ∉ ignored → new slot = old slot := by
  induction slots generalizing source target values with
  | nil =>
    cases values with
    | nil =>
      cases Option.some.inj written
      cases Option.some.inj rewritten
      exact same
    | cons _ _ => simp [RegFile.writeMany] at written
  | cons dst slots ih =>
    cases values with
    | nil => simp [RegFile.writeMany] at written
    | cons head tail =>
      exact ih (source.write dst head) (target.write dst head) tail
        (fun slot kept => by
          unfold RegFile.write
          split
          · rfl
          · exact same slot kept) written rewritten

/-- Forwarding the arguments through fresh slots preserves all old
registers at the header, including the original edge's parameter writes. -/
theorem forward_then_bind {regs : RegFile} {values : List FullVal} {fresh params : List Nat}
    {direct : RegFile} (freshWidth : fresh.length = values.length) (unique : fresh.Nodup)
    (paramWidth : params.length = values.length)
    (original : regs.writeMany params values = some direct) :
    ∃ atPreheader atHeader,
      regs.writeMany fresh values = some atPreheader ∧
      fresh.mapM atPreheader = some values ∧
      atPreheader.writeMany params values = some atHeader ∧
      ∀ slot, slot ∉ fresh → atHeader slot = direct slot := by
  obtain ⟨via, written, read, unchanged⟩ := forwarded_arguments freshWidth unique
  obtain ⟨atHeader, rebound⟩ := writeMany_exists via params values paramWidth
  exact ⟨via, atHeader, written, read, rebound,
    writeMany_agrees_except regs via params values fresh unchanged original rebound⟩


private theorem read_edge_zip (regs : RegFile) {slots : List Nat} {operands : List Operand}
    {values : List FullVal} (sameLength : slots.length = operands.length)
    (atOperands : operands.mapM (Operand.read regs) = some values) :
    (slots.zip operands).mapM (fun (dst, arg) => (arg.read regs).map (dst, ·)) =
      some (slots.zip values) := by
  induction slots generalizing operands values with
  | nil =>
    cases operands with
    | nil =>
      cases Option.some.inj atOperands
      rfl
    | cons _ _ => simp at sameLength
  | cons dst slots ih =>
    cases operands with
    | nil => simp at sameLength
    | cons operand rest =>
      cases head : operand.read regs with
      | none => simp [List.mapM_cons, head] at atOperands
      | some value =>
        cases tail : rest.mapM (Operand.read regs) with
        | none => simp [List.mapM_cons, head, tail] at atOperands
        | some tailValues =>
          have answer : value :: tailValues = values := by
            simpa [List.mapM_cons, head, tail] using atOperands
          subst values
          simp only [List.zip_cons_cons, List.mapM_cons, head, Option.map_some,
            ih (Nat.succ.inj sameLength) tail]
          rfl

private theorem write_edge_zip (regs : RegFile) {slots : List Nat} {values : List FullVal}
    {after : RegFile} (written : regs.writeMany slots values = some after) :
    (slots.zip values).foldl (fun state (dst, value) => state.write dst value) regs = after := by
  induction slots generalizing regs values with
  | nil =>
    cases values with
    | nil => exact Option.some.inj written
    | cons _ _ => simp [RegFile.writeMany] at written
  | cons dst slots ih =>
    cases values with
    | nil => simp [RegFile.writeMany] at written
    | cons head rest => exact ih (regs.write dst head) written

/-- The real edge evaluator reads all arguments before writing the
destination registers with the ordered binders supplied by the bridge. -/
theorem execEdge_bindings (runtime : Runtime World) (state : State World) (target : Nat)
    {slots : List Nat} {args : List Operand} {values : List FullVal} {regs : RegFile}
    (width : slots.length = args.length)
    (read : args.mapM (Operand.read state.frame.regs) = some values)
    (write : state.frame.regs.writeMany slots values = some regs) :
    execEdge runtime state ⟨target, slots.zip args⟩ = jump runtime (state.withRegs regs) target := by
  unfold execEdge
  rw [read_edge_zip state.frame.regs width read]
  change jump runtime (state.withRegs
    ((slots.zip values).foldl (fun state (dst, value) => state.write dst value) state.frame.regs)) target = _
  rw [write_edge_zip state.frame.regs write]

private theorem forward_reads (regs : RegFile) (fresh : List Nat) :
    (fresh.map (fun slot => Operand.param (slot + 1))).mapM (Operand.read regs) = fresh.mapM regs := by
  induction fresh with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons, List.mapM_cons, Operand.read, ih]

private theorem reads_width {regs : RegFile} {operands : List Operand} {values : List FullVal}
    (read : operands.mapM (Operand.read regs) = some values) : operands.length = values.length := by
  induction operands generalizing values with
  | nil =>
    cases Option.some.inj read
    rfl
  | cons item rest ih =>
    cases head : item.read regs with
    | none => simp [List.mapM_cons, head] at read
    | some value =>
      cases tail : rest.mapM (Operand.read regs) with
      | none => simp [List.mapM_cons, head, tail] at read
      | some tailValues =>
        have selected : value :: tailValues = values := by
          simpa [List.mapM_cons, head, tail] using read
        subst values
        simp only [List.length_cons, ih tail]

local elab "jump_frame" : term => do
  let enclosing := `BeamcProofs.Opt.Extracted.ProgramSimulation
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore enclosing (enclosing.append `jump_frame))

/-- Following a redirected edge and the forwarding jump evaluates the
original argument list once. Both hops may change scheduling budget.
Neither hop changes the process's other fields. -/
theorem forwarding_jump_steps (runtime : Runtime World) (source target : State World)
    (header targetHeader preheader : Nat)
    {params fresh : List Nat} {args : List Operand} {values : List FullVal}
    (oldWidth : params.length = args.length) (newWidth : fresh.length = args.length)
    (unique : fresh.Nodup)
    (before : args.mapM (Operand.read source.frame.regs) = some values)
    (after : args.mapM (Operand.read target.frame.regs) = some values)
    (agrees : ∀ slot, slot ∉ fresh → target.frame.regs slot = source.frame.regs slot) :
    ∃ one two three src dstMid dst,
      execEdge runtime source ⟨header, params.zip args⟩ = .next one src ∧
      execEdge runtime target ⟨preheader, fresh.zip args⟩ = .next two dstMid ∧
      execEdge runtime dstMid ⟨targetHeader, params.zip (fresh.map fun slot => .param (slot + 1))⟩ =
        .next three dst ∧
      eraseInternalEvents one = [] ∧ eraseInternalEvents two = [] ∧ eraseInternalEvents three = [] ∧
      (∀ slot, slot ∉ fresh → dst.frame.regs slot = src.frame.regs slot) := by
  have width := reads_width before
  obtain ⟨direct, normal⟩ := writeMany_exists source.frame.regs params values (oldWidth.trans width)
  obtain ⟨via, installed, readBack, _⟩ := forwarded_arguments (newWidth.trans width) unique
    (regs := target.frame.regs)
  obtain ⟨finished, forwarded⟩ := writeMany_exists via params values (oldWidth.trans width)
  have afterAgreement := writeMany_agrees_except source.frame.regs via params values fresh
    (fun slot excluded => ((RegisterEffect.writeMany installed).unchanged slot excluded).trans
      (agrees slot excluded)) normal forwarded
  have goesToHeader := execEdge_bindings runtime source header oldWidth before normal
  have goesToPreheader := execEdge_bindings runtime target preheader newWidth after installed
  obtain ⟨tr, middle, jumped, erased, frame, _, _⟩ := jump_frame runtime (target.withRegs via) preheader
  have afterRegisters : middle.frame.regs = via := congrArg Frame.regs frame
  have followWidth : params.length = (fresh.map (fun slot => Operand.param (slot + 1))).length := by
    rw [List.length_map, newWidth, oldWidth]
  have reads : (fresh.map (fun slot => Operand.param (slot + 1))).mapM (Operand.read middle.frame.regs) =
      some values := by
    rw [afterRegisters, forward_reads, readBack]
  have writes : middle.frame.regs.writeMany params values = some finished := by
    rw [afterRegisters]
    exact forwarded
  have forwards := execEdge_bindings runtime middle targetHeader followWidth reads writes
  obtain ⟨oldTrace, old, oldJump, eraseOld, frameOld, _, _⟩ := jump_frame runtime (source.withRegs direct) header
  obtain ⟨newTrace, new, newJump, eraseNew, frameNew, _, _⟩ :=
    jump_frame runtime (middle.withRegs finished) targetHeader
  refine ⟨oldTrace, tr, newTrace, old, middle, new, goesToHeader.trans oldJump, goesToPreheader.trans jumped,
    forwards.trans newJump, eraseOld, erased, eraseNew, ?_⟩
  intro slot kept
  rw [frameNew, frameOld]
  exact afterAgreement slot kept

/-- The target may execute the complete hoist list between its two legs.
The appended row forwards the original values and changes only its fresh
registers and the actual hoist destinations. -/
theorem forwarding_with_hoists (runtime : Runtime World) (targetProgram : Program)
    (source target : State World) (header targetHeader preheader : Nat)
    (bodies : List PrimBlock) {params fresh : List Nat}
    {args : List Operand} {values : List FullVal}
    (oldWidth : params.length = args.length) (newWidth : fresh.length = args.length)
    (unique : fresh.Nodup)
    (unchangedFresh : ∀ slot ∈ fresh, slot ∉ bodies.flatMap PrimBlock.replacements)
    (before : args.mapM (Operand.read source.frame.regs) = some values)
    (after : args.mapM (Operand.read target.frame.regs) = some values)
    (agrees : ∀ slot, slot ∉ fresh ++ bodies.flatMap PrimBlock.replacements →
      target.frame.regs slot = source.frame.regs slot)
    (reachable : ProgramReachable runtime targetProgram target)
    (redirect : FullSsa.step runtime targetProgram target =
      execEdge runtime target ⟨preheader, fresh.zip args⟩)
    (located : ∀ index body, bodies[index]? = some body →
      (targetProgram.blocks target.currentModule)[preheader + index]? = some (.prim body))
    (silent : SilentInsertion runtime targetProgram target.currentModule preheader bodies) :
    ∃ oldTrace firstTrace lastTrace originalPath middle inserted finish,
      execEdge runtime source ⟨header, params.zip args⟩ = .next oldTrace originalPath ∧
      FullSsa.step runtime targetProgram target = .next firstTrace middle ∧
      Segment (FullSsa.step runtime targetProgram) middle bodies.length [] inserted ∧
      execEdge runtime inserted ⟨targetHeader, params.zip (fresh.map fun slot => .param (slot + 1))⟩ =
        .next lastTrace finish ∧
      eraseInternalEvents oldTrace = [] ∧ eraseInternalEvents firstTrace = [] ∧
      eraseInternalEvents lastTrace = [] ∧ inserted.frame.point.pc = preheader + bodies.length ∧
      (∀ slot, slot ∉ fresh ++ bodies.flatMap PrimBlock.replacements →
        finish.frame.regs slot = originalPath.frame.regs slot) ∧
      InsertedEvaluations runtime bodies middle inserted ∧
      RegisterEffect target.frame.regs middle.frame.regs fresh ∧
      RegisterEffect inserted.frame.regs finish.frame.regs params := by
  have width := reads_width before
  obtain ⟨direct, normal⟩ := writeMany_exists source.frame.regs params values (oldWidth.trans width)
  obtain ⟨via, installed, _, untouched⟩ :=
    forwarded_arguments (regs := target.frame.regs) (newWidth.trans width) unique
  have starts := redirect.trans (execEdge_bindings runtime target preheader newWidth after installed)
  obtain ⟨firstTrace, middle, enter, eraseEnter, midFrame, _, _⟩ :=
    jump_frame runtime (target.withRegs via) preheader
  have takes := starts.trans enter
  have middlePc : middle.frame.point.pc = preheader := congrArg (fun f : Frame => f.point.pc) midFrame
  have middleModule : middle.currentModule = target.currentModule := by
    have modEq := congrArg (fun f : Frame => f.point.modAtom) midFrame
    exact modEq
  have middleRegs : middle.frame.regs = via := congrArg Frame.regs midFrame
  obtain ⟨inserted, execute, _, endedAt, _, _, _, _, preserves, evaluated⟩ :=
    execute_inserted_prefix runtime targetProgram bodies middle (.next reachable takes)
      (by rwa [middleModule, middlePc]) (by rwa [middleModule, middlePc])
  have retainsArgs : fresh.mapM inserted.frame.regs = some values :=
    read_zip _ _ _ (newWidth.trans width) (fun slot value paired => by
      have inFresh := zip_left_mem paired
      rw [preserves slot (unchangedFresh slot inFresh), middleRegs]
      exact writeMany_read_result installed unique paired)
  have forwardedReads :
      (fresh.map (fun slot => Operand.param (slot + 1))).mapM (Operand.read inserted.frame.regs) =
        some values := (forward_reads _ _).trans retainsArgs
  obtain ⟨finalFile, finalWrite⟩ :=
    writeMany_exists inserted.frame.regs params values (oldWidth.trans width)
  have forwardWidth : params.length = (fresh.map (fun slot => Operand.param (slot + 1))).length := by
    rw [List.length_map, newWidth, oldWidth]
  have follows := execEdge_bindings runtime inserted targetHeader forwardWidth forwardedReads finalWrite
  have original := execEdge_bindings runtime source header oldWidth before normal
  obtain ⟨oldTrace, old, originalJump, eraseOld, oldFrame, _, _⟩ :=
    jump_frame runtime (source.withRegs direct) header
  obtain ⟨lastTrace, finish, last, eraseLast, lastFrame, _, _⟩ :=
    jump_frame runtime (inserted.withRegs finalFile) targetHeader
  refine ⟨oldTrace, firstTrace, lastTrace, old, middle, inserted, finish,
    original.trans originalJump, takes, execute, follows.trans last, eraseOld, eraseEnter, eraseLast,
    by rwa [middlePc] at endedAt, ?_, evaluated, ?_, ?_⟩
  rotate_left
  · rw [middleRegs]
    exact RegisterEffect.writeMany installed
  · rw [lastFrame]
    exact RegisterEffect.writeMany finalWrite
  intro slot outside
  rw [lastFrame, oldFrame]
  apply writeMany_agrees_except source.frame.regs inserted.frame.regs params values _ ?_ normal finalWrite slot outside
  intro observed stable
  have notFresh : observed ∉ fresh := fun member => stable (List.mem_append_left _ member)
  have notHoisted : observed ∉ bodies.flatMap PrimBlock.replacements :=
    fun member => stable (List.mem_append_right _ member)
  rw [preserves observed notHoisted, middleRegs, untouched observed notFresh]
  exact agrees observed stable

private theorem read_edge_zip_none (regs : RegFile) {params : List Nat} {args : List Operand}
    (width : params.length = args.length) (read : args.mapM (Operand.read regs) = none) :
    (params.zip args).mapM (fun (dst, arg) => (arg.read regs).map (dst, ·)) = none := by
  induction params generalizing args with
  | nil =>
    cases args with
    | nil => cases read
    | cons arg rest => simp at width
  | cons dst rest ih =>
    cases args with
    | nil => simp at width
    | cons arg remaining =>
      cases head : arg.read regs with
      | none => simp [List.mapM_cons, head]
      | some value =>
        have tail : remaining.mapM (Operand.read regs) = none := by
          cases tailRead : remaining.mapM (Operand.read regs) with
          | none => rfl
          | some restValues => simp [List.mapM_cons, head, tailRead] at read
        simp only [List.zip_cons_cons, List.mapM_cons, head, Option.map_some,
          ih (Nat.succ.inj width) tail]
        rfl

/-- After the quiet prefix, the reused preheader takes the original
parameter bindings and changes only the cached hoist registers. -/
theorem reuse_with_hoists (runtime : Runtime World) (targetProgram : Program)
    (source target : State World) (sourceHeader targetHeader : Nat) (bodies : List PrimBlock)
    {params : List Nat} {args : List Operand}
    (width : params.length = args.length)
    (reads : ∀ arg ∈ args, arg.read target.frame.regs = arg.read source.frame.regs)
    (unmoved : ∀ arg ∈ args, ∀ slot ∈ operandSlots arg, slot ∉ bodies.flatMap PrimBlock.replacements)
    (beforeAgreement : ∀ slot, slot ∉ bodies.flatMap PrimBlock.replacements →
      target.frame.regs slot = source.frame.regs slot)
    (reachable : ProgramReachable runtime targetProgram target)
    (located : ∀ index body, bodies[index]? = some body →
      (targetProgram.blocks target.currentModule)[target.frame.point.pc + index]? = some (.prim body))
    (silent : SilentInsertion runtime targetProgram target.currentModule target.frame.point.pc bodies) :
    ∃ inserted,
      Segment (FullSsa.step runtime targetProgram) target bodies.length [] inserted ∧
      inserted.frame.point.pc = target.frame.point.pc + bodies.length ∧
      InsertedEvaluations runtime bodies target inserted ∧
      ∀ targetTrace result,
        execEdge runtime inserted ⟨targetHeader, params.zip args⟩ = .next targetTrace result →
        ∃ sourceTrace prior,
          execEdge runtime source ⟨sourceHeader, params.zip args⟩ = .next sourceTrace prior ∧
          eraseInternalEvents targetTrace = [] ∧ eraseInternalEvents sourceTrace = [] ∧
          (∀ slot, slot ∉ bodies.flatMap PrimBlock.replacements →
            result.frame.regs slot = prior.frame.regs slot) ∧
          RegisterEffect inserted.frame.regs result.frame.regs params := by
  obtain ⟨inserted, executed, _, stop, _, _, _, _, preserved, evaluated⟩ :=
    execute_inserted_prefix runtime targetProgram bodies target reachable located silent
  refine ⟨inserted, executed, stop, evaluated, ?_⟩
  intro targetTrace result targetStep
  have kept (arg : Operand) (read : arg ∈ args) :
      arg.read inserted.frame.regs = arg.read source.frame.regs := by
    rw [← reads arg read]
    cases arg with
    | constant => rfl
    | param index =>
      cases index with
      | zero => rfl
      | succ slot =>
        exact preserved slot (unmoved _ read slot (by simp [operandSlots]))
  have compared : args.mapM (Operand.read inserted.frame.regs) =
      args.mapM (Operand.read source.frame.regs) := by
    have matchReads := Gvn.mapM_read_agreement (rewrite := id) args kept
    simpa only [List.map_id] using matchReads
  cases original : args.mapM (Operand.read source.frame.regs) with
  | none =>
    have absent : args.mapM (Operand.read inserted.frame.regs) = none := by
      simpa only [original] using compared
    unfold execEdge at targetStep
    rw [read_edge_zip_none inserted.frame.regs width absent] at targetStep
    cases targetStep
  | some values =>
    have same : args.mapM (Operand.read inserted.frame.regs) = some values := by
      simpa only [original] using compared
    have bindingWidth := width.trans (reads_width original)
    obtain ⟨actual, written⟩ := writeMany_exists source.frame.regs params values bindingWidth
    obtain ⟨next, transferred⟩ := writeMany_exists inserted.frame.regs params values bindingWidth
    obtain ⟨sourceTrace, prior, sourceJump, erasedSource, sourceFrame, _, _⟩ :=
      jump_frame runtime (source.withRegs actual) sourceHeader
    obtain ⟨expected, finished, targetJump, erasedTarget, targetFrame, _, _⟩ :=
      jump_frame runtime (inserted.withRegs next) targetHeader
    have targetStep' := (execEdge_bindings runtime inserted targetHeader width same transferred).trans targetJump
    have equal := TracedStep.next.inj (targetStep.symm.trans targetStep')
    obtain ⟨sameTrace, sameState⟩ := equal
    subst targetTrace result
    refine ⟨sourceTrace, prior, (execEdge_bindings runtime source sourceHeader width original written).trans sourceJump,
      erasedTarget, erasedSource, ?_, ?_⟩
    · rw [targetFrame, sourceFrame]
      exact writeMany_agrees_except _ _ _ _ _ (fun slot outside =>
        (preserved slot outside).trans (beforeAgreement slot outside)) written transferred
    · rw [targetFrame]
      exact RegisterEffect.writeMany transferred

/-- Two branches with the same argument list read the same values, even
when the inserted preheader changes the destination register list. -/
theorem corresponding_branch (runtime : Runtime World) {old new : State World}
    {sourcePc targetPc : Nat} {oldSlots newSlots : List Nat} {args : List Operand}
    (widthSource : oldSlots.length = args.length) (widthTarget : newSlots.length = args.length)
    (reads : ∀ arg ∈ args, arg.read new.frame.regs = arg.read old.frame.regs) :
    (args.mapM (Operand.read old.frame.regs) = none ∧
      execEdge runtime old ⟨sourcePc, oldSlots.zip args⟩ = .stuck ∧
      execEdge runtime new ⟨targetPc, newSlots.zip args⟩ = .stuck) ∨
    ∃ values sourceTrace targetTrace sourceState targetState oldRegs newRegs,
      args.mapM (Operand.read old.frame.regs) = some values ∧
      args.mapM (Operand.read new.frame.regs) = some values ∧
      old.frame.regs.writeMany oldSlots values = some oldRegs ∧
      new.frame.regs.writeMany newSlots values = some newRegs ∧
      execEdge runtime old ⟨sourcePc, oldSlots.zip args⟩ = .next sourceTrace sourceState ∧
      execEdge runtime new ⟨targetPc, newSlots.zip args⟩ = .next targetTrace targetState ∧
      eraseInternalEvents sourceTrace = [] ∧ eraseInternalEvents targetTrace = [] ∧
      sourceState.frame = ((old.withRegs oldRegs).atPc sourcePc).frame ∧
      targetState.frame = ((new.withRegs newRegs).atPc targetPc).frame ∧
      sourceState.stack = old.stack ∧ targetState.stack = new.stack ∧
      withBudget sourceState 0 = withBudget ((old.withRegs oldRegs).atPc sourcePc) 0 ∧
      withBudget targetState 0 = withBudget ((new.withRegs newRegs).atPc targetPc) 0 := by
  have same : args.mapM (Operand.read new.frame.regs) = args.mapM (Operand.read old.frame.regs) := by
    simpa only [List.map_id] using (Gvn.mapM_read_agreement (rewrite := id) args reads)
  cases atSource : args.mapM (Operand.read old.frame.regs) with
  | none =>
    have atTarget := same.trans atSource
    refine .inl ⟨rfl, ?_, ?_⟩
    · unfold execEdge
      rw [read_edge_zip_none old.frame.regs widthSource atSource]
    · unfold execEdge
      rw [read_edge_zip_none new.frame.regs widthTarget atTarget]
  | some values =>
    have atTarget := same.trans atSource
    have length := reads_width atSource
    obtain ⟨oldRegs, installed⟩ := writeMany_exists old.frame.regs oldSlots values (widthSource.trans length)
    obtain ⟨newRegs, replaced⟩ := writeMany_exists new.frame.regs newSlots values (widthTarget.trans length)
    obtain ⟨sourceTrace, sourceState, jumpSource, eraseSource, sourceFrame, sourceStack, sourceProcess⟩ :=
      jump_frame runtime (old.withRegs oldRegs) sourcePc
    obtain ⟨targetTrace, targetState, jumpTarget, eraseTarget, targetFrame, targetStack, targetProcess⟩ :=
      jump_frame runtime (new.withRegs newRegs) targetPc
    refine .inr ⟨values, sourceTrace, targetTrace, sourceState, targetState, oldRegs, newRegs, rfl,
      atTarget, installed, replaced, (execEdge_bindings runtime old sourcePc widthSource atSource installed).trans jumpSource,
      (execEdge_bindings runtime new targetPc widthTarget atTarget replaced).trans jumpTarget,
      eraseSource, eraseTarget, sourceFrame, targetFrame, sourceStack, targetStack, ?_, ?_⟩
    · unfold withBudget
      rw [sourceFrame, sourceStack]
      exact congrArg (State.mk _ _) sourceProcess
    · unfold withBudget
      rw [targetFrame, targetStack]
      exact congrArg (State.mk _ _) targetProcess

/-- The real edge changes the PC and its explicit bindings. The
remaining process state agrees once the reduction counter is projected. -/
theorem execEdge_control (runtime : Runtime World) (state : State World) (edge : Edge)
    {trace : Trace} {after : State World}
    (taken : execEdge runtime state edge = .next trace after) :
    eraseInternalEvents trace = [] ∧
      withBudget after 0 = withBudget ((state.withRegs after.frame.regs).atPc edge.target) 0 := by
  unfold execEdge at taken
  cases args : edge.arguments.mapM (fun (dst, operand) =>
      (operand.read state.frame.regs).map (dst, ·)) with
  | none => simp [args] at taken
  | some values =>
    rw [args] at taken
    let regs := values.foldl (fun regs (dst, value) => regs.write dst value) state.frame.regs
    obtain ⟨effects, result, jump, erased, frame, stack, process⟩ :=
      jump_frame runtime (state.withRegs regs) edge.target
    obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic taken jump
    refine ⟨erased, ?_⟩
    unfold withBudget
    rw [frame, stack]
    exact congrArg (State.mk _ _) process

private theorem same_segment_end {step : StepFn S} {start finish other : S}
    {n : Nat} {trace otherTrace : Trace}
    (first : Segment step start n trace finish) (second : Segment step start n otherTrace other) :
    finish = other := by
  induction first generalizing other otherTrace with
  | nil => cases second; rfl
  | cons first tail ih =>
    cases second with
    | cons begins rest =>
      have same := (TracedStep.next_deterministic begins first).2
      subst same
      exact ih rest

/-- Running the complete insertion changes only its explicit results and
advances to the instruction immediately after the list. -/
theorem inserted_prefix_control (runtime : Runtime World) (program : Program)
    (bodies : List PrimBlock) {initial finish : State World}
    (reached : ProgramReachable runtime program initial)
    (located : ∀ index body, bodies[index]? = some body →
      (program.blocks initial.currentModule)[initial.frame.point.pc + index]? = some (.prim body))
    (silent : SilentInsertion runtime program initial.currentModule initial.frame.point.pc bodies)
    (takes : Segment (FullSsa.step runtime program) initial bodies.length [] finish) :
    finish = (initial.withRegs finish.frame.regs).atPc (initial.frame.point.pc + bodies.length) := by
  obtain ⟨result, actual, sameModule, pc, process, stack, handlers, caught, _, _⟩ :=
    execute_inserted_prefix runtime program bodies initial reached located silent
  have same := same_segment_end takes actual
  subst result
  cases finish with
  | mk frame saved proc =>
    cases frame with
    | mk point regs hs c =>
      cases point with
      | mk modAtom address =>
        change modAtom = initial.frame.point.modAtom at sameModule
        change address = initial.frame.point.pc + bodies.length at pc
        change proc = initial.process at process
        change saved = initial.stack at stack
        change hs = initial.frame.handlers at handlers
        change c = initial.frame.caught at caught
        subst modAtom address proc saved hs c
        rfl

/-- The second leg of an appended preheader binds the original arguments
after executing its actual quiet instructions. -/
theorem execute_forwarding_suffix (runtime : Runtime World) (program : Program)
    {first : State World} (bodies : List PrimBlock) (dest : Nat)
    {params fresh : List Nat} {values : List FullVal}
    (width : params.length = fresh.length)
    (arguments : fresh.mapM first.frame.regs = some values)
    (untouched : ∀ physical ∈ fresh, physical ∉ bodies.flatMap PrimBlock.replacements)
    (reached : ProgramReachable runtime program first)
    (located : ∀ index body, bodies[index]? = some body →
      (program.blocks first.currentModule)[first.frame.point.pc + index]? = some (.prim body))
    (silent : SilentInsertion runtime program first.currentModule first.frame.point.pc bodies)
    (exit : let next : Edge := ⟨dest, params.zip (fresh.map fun physical => .param (physical + 1))⟩
      (program.blocks first.currentModule)[first.frame.point.pc + bodies.length]? =
        some (.control (.condBr (.constant (.bool true)) next next))) :
    ∃ inserted finish trace,
      Segment (FullSsa.step runtime program) first (bodies.length + 1) trace finish ∧
      eraseInternalEvents trace = [] ∧ InsertedEvaluations runtime bodies first inserted ∧
      (∀ physical, physical ∉ bodies.flatMap PrimBlock.replacements →
        inserted.frame.regs physical = first.frame.regs physical) ∧
      inserted.frame.regs.writeMany params values = some finish.frame.regs ∧
      withBudget finish 0 = withBudget ((first.withRegs finish.frame.regs).atPc dest) 0 := by
  obtain ⟨inserted, prefixSteps, modAtom, pc, _, _, _, _, preserves, evaluated⟩ :=
    execute_inserted_prefix runtime program bodies first reached located silent
  have argsAgree : ∀ slots : List Nat, (∀ physical ∈ slots, inserted.frame.regs physical = first.frame.regs physical) →
      slots.mapM inserted.frame.regs = slots.mapM first.frame.regs := by
    intro slots
    induction slots with
    | nil => intro _; rfl
    | cons first rest ih =>
      intro same
      simp only [List.mapM_cons, same _ List.mem_cons_self, ih
        (fun slot member => same slot (List.mem_cons_of_mem _ member))]
  have reads : fresh.mapM inserted.frame.regs = some values :=
    (argsAgree fresh (fun physical member => preserves physical (untouched physical member))).trans arguments
  have operandReads : (fresh.map fun physical => Operand.param (physical + 1)).mapM
      (Operand.read inserted.frame.regs) = some values := (forward_reads _ _).trans reads
  have argsWidth : params.length = (fresh.map fun physical => Operand.param (physical + 1)).length :=
    by simpa only [List.length_map] using width
  obtain ⟨new, written⟩ := writeMany_exists inserted.frame.regs params values
    (argsWidth.trans (reads_width operandReads))
  let next : Edge := ⟨dest, params.zip (fresh.map fun physical => .param (physical + 1))⟩
  obtain ⟨trace, result, jump, erased, frame, _, _⟩ := jump_frame runtime (inserted.withRegs new) dest
  have edgeStep : execEdge runtime inserted next = .next trace result :=
    (execEdge_bindings runtime inserted dest argsWidth operandReads written).trans jump
  have last : FullSsa.step runtime program inserted = .next trace result := by
    rw [FullSsa.step, modAtom, pc, exit]
    exact edgeStep
  have eq := congrArg Frame.regs frame
  change result.frame.regs = new at eq
  have stepEq := (execEdge_control runtime inserted next edgeStep).2
  have prefixEq := inserted_prefix_control runtime program bodies reached located silent prefixSteps
  refine ⟨inserted, result, trace, ?_, erased, evaluated, preserves, eq.symm ▸ written, ?_⟩
  · simpa only [List.nil_append, List.append_nil] using
      prefixSteps.append (.cons last (.nil result))
  · rw [stepEq, prefixEq]
    rfl

end BeamcProofs.Opt.FullPassSound.Licm
