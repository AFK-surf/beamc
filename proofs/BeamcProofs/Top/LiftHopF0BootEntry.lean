import BeamcProofs.Top.LiftHopF0Entry

/-! **The boot placement (Front C, G2b).** A linked call of a lifted function enters at its base: the
synthetic entry row checks reductions and jumps, with the formal arguments, to the block of the label
after `func_info`. The landing frame is a pending block label for the source frame standing on that
label with the same arguments. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- The compactor's header is a run of runtime checks in front of the moved instructions. -/
theorem header_split (flag : Bool) (instrs : List ssa.SsaInstr) :
    ∃ header, LiftCompaction.headerInstructions flag instrs = header ++ instrs ∧
      ∀ i ∈ header, LiftSsaExt.isRuntimeCheck i = true := by
  unfold LiftCompaction.headerInstructions
  split
  · split
    · exact ⟨[], by simp, by simp⟩
    · exact ⟨[.RedsCheck 1#u32], rfl, by simp⟩
  · exact ⟨[], by simp, by simp⟩

/-- **The boot placement.** -/
theorem boot_pending {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {entry : U32} {initialized params : FnLift}
    {args : alloc.vec.Vec ssa.ValId} {before scheduled : FnLift} {total : U32}
    (allocated : LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized))
    (arguments : FnLift.lift_all_loop0 initialized (alloc.vec.Vec.with_capacity ssa.ValId
      (UScalar.cast .Usize initialized.fi.arity)) 0#u32 = ok (LiftLiteral.entryParameters params args))
    (installed : LiftLiteral.installEntryParams params entry args (alloc.vec.Vec.len lifted.ready.bstart) = ok before)
    (planned : LiftLiteral.entrySchedule before (alloc.vec.Vec.len lifted.ready.bstart) total 0#usize =
      ok (LiftLiteral.entryScheduleFields scheduled))
    (jump : LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start)
    (stopEq : lifted.stop = alloc.vec.Vec.len lifted.ready.bstart)
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {external : Exports} {program : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external = some program)
    {base : Nat} (linked : (CoreToFullSsa.programLink core).callee f.id = some (f, base))
    (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    {context : Frontend.Context} (sameModule : context.module = lifted.input.m)
    (functionMod : context.modAtom = f.mod_atom.val)
    (contextOrigin : ∀ src, ProgOf.prog core = some src →
      ∃ i, src.beam.modules.val[i]? = some lifted.input.m ∧
        Frontend.moduleContext src.link lifted.input.m (src.literals i) = some context)
    {spc : Nat} (labelPc : context.offsets[lifted.ready.fi.info_idx.val + 1]? = some spc)
    (nextPc : context.offsets[lifted.ready.fi.info_idx.val + 2]? = some (spc + 1))
    (entryBlock : ∀ label b, LiftLiteral.readEntryLabel lifted.input lifted.ready.fi.info_idx = ok label →
      LiftHandlerAnalysis.LabelBlock lifted.ready label b →
      ∃ index : Usize, lifted.ready.bstart.val[b.val]? = some index ∧
        index.val = lifted.ready.fi.info_idx.val + 1)
    (entryStack : ∀ label b, LiftLiteral.readEntryLabel lifted.input lifted.ready.fi.info_idx = ok label →
      LiftHandlerAnalysis.LabelBlock lifted.ready label b →
      ∃ st : LiftHandlerAnalysis.Stack, lifted.ready.entry_state.val[b.val]? = some (some st) ∧ st.val = [])
    (sized : ∀ blockIn b start, LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, b) →
      LiftLiteral.BlockStarts blockIn b start → LiftFrame.RegistersSized start.1)
    (passed : List FullVal) (enough : args.val.length ≤ passed.length) :
    ∃ reached, LandingPrefix program ⟨⟨f.mod_atom.val, base⟩, fun i => passed[i]?, [], none⟩ reached ∧
      PendingBlockLabel core ⟨⟨f.mod_atom.val, spc⟩, fun i => passed[i]?, [], none⟩ reached := by
  obtain ⟨info, prepared⟩ := lifted.prepared
  obtain ⟨_, _, _, _, blocksEmpty, numbersEmpty, _, _, _, readyFi⟩ := LiftF0Split.prepared_frame prepared
  obtain ⟨entryZero, startCur, freshIds, target, args', row, rowAt, rowInstrs, rowTerm,
    blocks', regs', cur', label, started, labelRun, targetRun, infoIdx, startNumbers, startLabels, blankRows⟩ :=
    LiftF0Rows.entry_row_start blocksEmpty numbersEmpty allocated arguments installed planned jump
  have tables := LiftStartTables.lift_all_start_tables allocated arguments installed planned jump
  simp only [LiftStartTables.tables, Prod.mk.injEq] at tables
  obtain ⟨_, _, sameStarts, _, sameLabels, sameEntries, sameLay⟩ := tables
  -- the block of the entry label
  obtain ⟨b, named, numbered, targetPresent, edge⟩ := LiftF0Rows.target_edge targetRun
  have namedReady : LiftHandlerAnalysis.LabelBlock lifted.ready label b := by
    obtain ⟨n, at', ne, eq⟩ := named
    refine ⟨n, ?_, ne, eq⟩
    change scheduled.label_block.val[label.val]? = some n at at'
    rw [← startLabels, sameLabels] at at'
    exact at'
  have labelReady : LiftLiteral.readEntryLabel lifted.input lifted.ready.fi.info_idx = ok label := by
    rw [← infoIdx]; exact labelRun
  obtain ⟨index, bstartAt, indexEq⟩ := entryBlock label b labelReady namedReady
  obtain ⟨st, stackAt, stackNil⟩ := entryStack label b labelReady namedReady
  have numberedStart : lifted.start.ssa_of.val[b.val]? = some target := by
    rw [startNumbers]; exact numbered
  have hi : b.val < lifted.stop.val := by
    rw [stopEq, alloc.vec.Vec.len_val]
    exact (List.getElem?_eq_some_iff.mp bstartAt).1
  obtain ⟨blockIn, cursor, path, blockStarted, emission⟩ :=
    lifted.emits_block hi ⟨target, numberedStart, targetPresent⟩
  obtain ⟨number, label', regs, hstack, numberAt, labelAt', cursorIndex, cursorShape, stackOf⟩ :=
    block_start_shape blockStarted
  have pathFrame := LiftEmissionEffects.function_emission_frame path
  have numberEq : number = target := by
    rw [pathFrame.numbers, numberedStart] at numberAt
    exact (Option.some.inj numberAt).symm
  subst numberEq
  have labelEq : label' = index := by
    rw [pathFrame.starts, sameStarts, bstartAt] at labelAt'
    exact (Option.some.inj labelAt').symm
  subst labelEq
  sorry

end BeamcProofs.Sim.BeamToSsa.LiftMixed
