import BeamcProofs.Opt.Extracted.SinkRefine
/-
  `BoxReadable` along the sink history.

  Every reachable state of the program with a sweep output is related to a
  reachable state of the program with its input (`target_paired`). A box of
  the output is either inserted, and reads what the box read at its original
  position (`inserted_reads`), or kept, and reads the registers its input
  copy reads once the input run has stepped over the removed boxes in front
  of it (`kept_ahead`). So `BoxReadable` passes from the input of a sweep to
  its output (`box_readable_after`), and along the actual history of
  `sink_boxes` it is needed only on the original function: every program of
  the history refines the original (`Sweeps.sound`, `sink_boxes_refines`).
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

section Rows

variable {g g' : ssa.SsaFunction} {moves : U32} (sweep : Sweep g g' moves)

/-- An output row has its prefix and the kept positions of its input row. -/
theorem Sweep.row_length {r : Nat} {blk installed : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk)
    (installedAt : g'.blocks.val[r]? = some installed) :
    installed.instrs.val.length = prefixLen sweep r + Compaction.position (sweep.keepOf r) blk.instrs.val.length := by
  obtain ⟨prefixRow, installed', _, installedAt', _, _, instrs, lengthIs⟩ := sweep.row rowAt
  cases Option.some.inj (installedAt.symm.trans installedAt')
  rw [instrs, List.length_append, ← lengthIs, Compaction.compact_length]

/-- A related output position lies in its row. -/
theorem rowRel_within {r k i : Nat} {blk installed : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk)
    (installedAt : g'.blocks.val[r]? = some installed) (within : k ≤ blk.instrs.val.length)
    (rowRel : RowRel sweep r k i) : i ≤ installed.instrs.val.length := by
  rw [sweep.row_length rowAt installedAt]
  have := position_mono (sweep.keepOf r) within
  rcases rowRel with ⟨_, small⟩ | rfl <;> omega

include sweep in
/-- The output row of an input row. -/
theorem Sweep.output_row {r : Nat} {blk : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk) :
    ∃ installed, g'.blocks.val[r]? = some installed := by
  obtain ⟨_, installed, _, installedAt, _⟩ := sweep.row rowAt
  exact ⟨installed, installedAt⟩

include sweep in
/-- The input row of an output row. -/
theorem Sweep.input_row {r : Nat} {installed : ssa.SsaBlock} (installedAt : g'.blocks.val[r]? = some installed) :
    ∃ blk, g.blocks.val[r]? = some blk := by
  have := sweep.sameRows.length
  exact ⟨_, List.getElem?_eq_getElem (by rw [← this]; exact (List.getElem?_eq_some_iff.mp installedAt).1)⟩

include sweep in
theorem Sweep.entry_params : entryParams g' = entryParams g := by
  have params := sweep.sameRows.params 0
  simp only [entryParams, List.head?_eq_getElem?]
  cases first : g.blocks.val[0]? <;> cases first' : g'.blocks.val[0]? <;> simp_all

end Rows

section Transport

variable {core : ssa.SsaProgram} {fi : Usize} {g g' : ssa.SsaFunction} {moves : U32}
  (sourceAt : core.functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
  {external : Exports} {source target : Program}
  (lowered : CoreToFullSsa.program (funIndex := none) core external = some source)
  (after : CoreToFullSsa.program (funIndex := none) (sweptProgram core fi g') external = some target)
  (entries : ReferenceExternalEntries core external)
  (codeS : ReferenceFunctionCode source g (sweepReplacement sourceAt sweep).referenceBase)
  (codeT : ReferenceFunctionCode target g' (sweepReplacement sourceAt sweep).referenceBase)
  (resolveS : codeS.resolve = fun _ => none) (resolveT : codeT.resolve = fun _ => none)
  (linkS : codeS.link = CoreToFullSsa.programLink (funIndex := none) core)
  (linkT : codeT.link = CoreToFullSsa.programLink (funIndex := none) (sweptProgram core fi g'))
  (bound : g.blocks.val.length < 2 ^ 32) (unique : UniqueDefs g) (inScope : Scoped g)

set_option quotPrecheck false in
local notation "β" => (sweepReplacement sourceAt sweep).referenceBase
set_option quotPrecheck false in
local notation "Rel" => SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase
set_option quotPrecheck false in
local notation "Live" => SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val

include lowered after entries resolveS resolveT linkS linkT bound unique inScope in
/-- **Every reachable output state has a related reachable input state.** -/
theorem target_paired (runtime : Runtime World)
    (readable : BoxReadable runtime source g β codeS.entry.params.val codeS.link) {t : State World}
    (reached : ProgramReachable runtime target t) :
    ∃ s, SinkLock.Paired Rel Live (ProgramReachable runtime source) s t := by
  have zero : ∃ blk, g.blocks.val[0]? = some blk := by
    have head := codeS.entryRead
    rw [List.head?_eq_getElem?] at head
    exact ⟨_, head⟩
  have tables := sweep_tables sourceAt sweep zero entries lowered after
  have cover := fun {s t : State World} (paired : SinkLock.Paired Rel Live (ProgramReachable runtime source) s t) =>
    (sweep_cover sourceAt sweep lowered after entries codeS codeT resolveS resolveT linkS linkT bound unique inScope
      runtime readable paired.1 paired.2).match (fun reached step => .next reached step)
      (fun reached step => .blocked reached step) paired.2
  induction reached with
  | entry call process point valid entryT =>
    have entryS : call.entry source = some point := by
      unfold ExportedCall.entry at entryT ⊢
      rw [tables.exports] at entryT
      exact entryT
    have validS : call.ValidFor source := by
      unfold ExportedCall.ValidFor at valid ⊢
      rw [tables.funs] at valid
      exact valid
    have entryRel : Rel point point := by
      unfold ExportedCall.entry at entryS
      split at entryS
      · split at entryS
        · rename_i pc found
          cases Option.some.inj entryS
          exact tables.exportsFixed _ _ _ _ found
        · cases entryS
      · cases entryS
    exact ⟨_, ⟨⟨entryRel, rfl, fun _ _ => rfl, rfl, rfl⟩, .nil, rfl, rfl, fun c member => by
      simp [State.initial] at member⟩, .entry call process point validS entryS⟩
  | next _ step ih =>
    obtain ⟨s, paired⟩ := ih
    have matched := cover paired
    rw [step] at matched
    obtain ⟨_, next, _, _, pairedNext⟩ := matched
    exact ⟨next, pairedNext⟩
  | blocked _ step ih =>
    obtain ⟨s, paired⟩ := ih
    have matched := cover paired
    rw [step] at matched
    obtain ⟨_, _, _, suspended, _, _, _, pairedNext⟩ := matched
    exact ⟨suspended, pairedNext⟩

omit after entries codeT resolveS resolveT linkS linkT bound unique inScope lowered in
/-- **The input run reaches the kept instruction an output position runs.**
Waiting at a removed box, the input run steps over it silently; the output
position it waits at is that of the next kept instruction. -/
theorem kept_ahead (runtime : Runtime World)
    (readable : BoxReadable runtime source g β codeS.entry.params.val codeS.link)
    {r : Nat} {blk installed : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk)
    (installedAt : g'.blocks.val[r]? = some installed) {t : State World} :
    ∀ (n k : Nat) (s : State World), blk.instrs.val.length - k = n → k ≤ blk.instrs.val.length →
      SinkLock.Related Rel Live s t → ProgramReachable runtime source s →
      s.frame.point = ⟨g.mod_atom.val, blockPc g β r + k⟩ →
      t.frame.point = ⟨g.mod_atom.val, blockPc g' β r + (prefixLen sweep r + Compaction.position (sweep.keepOf r) k)⟩ →
      prefixLen sweep r + Compaction.position (sweep.keepOf r) k < installed.instrs.val.length →
      ∃ s' k', SinkLock.Related Rel Live s' t ∧ ProgramReachable runtime source s' ∧
        s'.frame.point = ⟨g.mod_atom.val, blockPc g β r + k'⟩ ∧ k' < blk.instrs.val.length ∧
        sweep.keepOf r k' = true ∧ Compaction.position (sweep.keepOf r) k' = Compaction.position (sweep.keepOf r) k := by
  intro n
  induction n with
  | zero =>
    intro k s remaining within _ _ _ _ inside
    have atEnd : k = blk.instrs.val.length := by omega
    subst atEnd
    rw [sweep.row_length rowAt installedAt] at inside
    omega
  | succ n ih =>
    intro k s remaining within related reached sAt tAt inside
    have kAt : k < blk.instrs.val.length := by omega
    cases keeps : sweep.keepOf r k with
    | true => exact ⟨s, k, related, reached, sAt, kAt, keeps, rfl⟩
    | false =>
      obtain ⟨s', silent, related', s'At⟩ := cover_removed codeS runtime readable related reached rowAt kAt keeps sAt tAt
      have same : Compaction.position (sweep.keepOf r) (k + 1) = Compaction.position (sweep.keepOf r) k := by
        rw [Compaction.position_next, keeps]
        simp
      obtain ⟨s'', k'', result⟩ := ih (k + 1) s' (by omega) kAt related' (.next reached silent) s'At
        (by rw [tAt, same]) (by rw [same]; exact inside)
      exact ⟨s'', k'', result.1, result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2.1,
        result.2.2.2.2.2.trans same⟩

include lowered after entries resolveS resolveT linkS linkT bound unique inScope in
/-- **`BoxReadable` passes from the input of a sweep to its output.** -/
theorem box_readable_after (runtime : Runtime World)
    (readable : BoxReadable runtime source g β codeS.entry.params.val codeS.link) :
    BoxReadable runtime target g' β codeT.entry.params.val codeT.link := by
  intro t reached r installed k ins dst op installedAt insAt movable tAt loweredT
  obtain ⟨s, related, reachedS⟩ := target_paired sourceAt sweep lowered after entries codeS codeT resolveS resolveT
    linkS linkT bound unique inScope runtime readable reached
  have moduleG : g'.mod_atom.val = g.mod_atom.val := by rw [sweep.metadata]
  rw [moduleG] at tAt
  rw [entry_same codeS codeT]
  rw [entry_same codeS codeT] at loweredT
  obtain ⟨blk, rowAt⟩ := sweep.input_row installedAt
  have kAt := (List.getElem?_eq_some_iff.mp insAt).1
  obtain ⟨actualT, placedT, loweredA⟩ := codeT.instruction_at installedAt insAt
  rw [entry_same codeS codeT, loweredT] at loweredA
  cases loweredA
  obtain ⟨_, ⟨outside, samePc⟩ | ⟨_, r', blk', k', i, rowAt', within, sPc, tPc, rowRel⟩⟩ := related.frame.point
  · exfalso
    apply outside
    have range := position_range g' β installedAt (Nat.le_of_lt kAt)
    rw [sweep.width] at range
    refine ⟨?_, ?_, ?_⟩
    · rw [← related.frame.module, tAt]
    · rw [← samePc, tAt]; exact range.1
    · rw [← samePc, tAt]; exact range.2
  obtain ⟨installed', installedAt'⟩ := sweep.output_row rowAt'
  have iWithin := rowRel_within sweep rowAt' installedAt' within rowRel
  have tPc' : blockPc g' β r + k = blockPc g' β r' + i := by rw [← tPc, tAt]
  obtain ⟨rfl, rfl⟩ := pc_eq installedAt installedAt' (Nat.le_of_lt kAt) iWithin tPc'
  cases Option.some.inj (rowAt.symm.trans rowAt')
  have sModule : s.frame.point.modAtom = g.mod_atom.val := by rw [← related.frame.module, tAt]
  have sAt : s.frame.point = ⟨g.mod_atom.val, blockPc g β r + k'⟩ := by rw [← sModule, ← sPc]
  rcases rowRel with ⟨rfl, small⟩ | iIs
  · -- An inserted box reads what it read at its original position.
    obtain ⟨y, _, op', inputs, value, inserted, _, codeAtT, readT, readValueT, _⟩ :=
      inserted_reads codeS codeT lowered linkS linkT entries resolveS unique inScope runtime related reachedS rowAt
        (by rw [sAt]; rfl) tAt small
    have sameIns : ins = y := by
      obtain ⟨prefixRow, installed'', bucket, installedAt'', _, _, instrs, lengthIs⟩ := sweep.row rowAt
      cases Option.some.inj (installedAt.symm.trans installedAt'')
      obtain ⟨row, bucket', yAt⟩ := inserted
      cases Option.some.inj (bucket.symm.trans bucket')
      rw [instrs, List.getElem?_append_left (by rw [← lengthIs]; exact small), yAt] at insAt
      exact (Option.some.inj insAt).symm
    subst sameIns
    have codeAt : CoreToFullSsa.codeAt target t = some (.prim ⟨op, (movedOperands ins).map
        (CoreToFullSsa.operand codeS.entry.params.val), [CoreToFullSsa.slot codeS.entry.params.val dst], none⟩) := by
      change (target.blocks t.frame.point.modAtom)[t.frame.point.pc]? = _
      rw [tAt, ← moduleG]
      exact placedT
    rw [codeAt] at codeAtT
    simp only [Option.some.injEq, Block.prim.injEq] at codeAtT
    have opEq : op = op' := congrArg (fun body => body.op) codeAtT
    rw [opEq]
    exact ⟨inputs, value, readT, readValueT⟩
  · -- A kept box reads the registers its input copy reads.
    subst iIs
    obtain ⟨s'', k'', related'', reached'', s''At, k''At, keeps, samePos⟩ :=
      kept_ahead sourceAt sweep codeS runtime readable rowAt installedAt _ k' s rfl within related reachedS sAt tAt kAt
    have insAtS : blk.instrs.val[k'']? = some ins := by
      obtain ⟨prefixRow, installed'', bucket, installedAt'', _, _, instrs, lengthIs⟩ := sweep.row rowAt
      cases Option.some.inj (installedAt.symm.trans installedAt'')
      rw [← samePos, instrs, lengthIs, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        Compaction.compact_lookup _ _ _ keeps] at insAt
      exact insAt
    obtain ⟨actualS, _, loweredS⟩ := codeS.instruction_at rowAt insAtS
    have shape := target_instruction codeS codeT lowered linkS linkT ins
    rw [loweredS, entry_same codeS codeT, loweredT] at shape
    have actualIs : actualS = .prim ⟨op, (movedOperands ins).map (CoreToFullSsa.operand codeS.entry.params.val),
        [CoreToFullSsa.slot codeS.entry.params.val dst], none⟩ := by
      cases actualS with
      | prim body =>
        obtain ⟨op₀, args₀, dsts₀, fail₀⟩ := body
        cases fail₀ <;>
          simp [rewriteInstructionExits, rewriteBlock] at shape
        obtain ⟨rfl, rfl, rfl⟩ := shape
        rfl
      | control term =>
        simp [rewriteInstructionExits, rewriteBlock] at shape
      | ext body =>
        simp [rewriteInstructionExits, rewriteBlock] at shape
    subst actualIs
    obtain ⟨inputs, value, readS, readValueS⟩ :=
      readable s'' reached'' r blk k'' ins dst op rowAt insAtS movable s''At loweredS
    have tAt' : t.frame.point = ⟨g.mod_atom.val, blockPc g' β r +
        (prefixLen sweep r + Compaction.position (sweep.keepOf r) k'')⟩ := by
      rw [tAt, samePos]
    have liveOperand : ∀ v ∈ movedOperands ins,
        t.frame.regs (CoreToFullSsa.slot codeS.entry.params.val v) =
          s''.frame.regs (CoreToFullSsa.slot codeS.entry.params.val v) := by
      intro v member
      apply related''.frame.regs
      obtain ⟨w, slotEq, used⟩ := instruction_read_used sweep.uses rowAt insAtS loweredS
        (n := CoreToFullSsa.slot codeS.entry.params.val v)
        (List.mem_flatMap.mpr ⟨CoreToFullSsa.operand codeS.entry.params.val v, List.mem_map_of_mem member,
          by simp [operandSlots, CoreToFullSsa.operand]⟩)
      rw [slotEq]
      exact used_slot_live sweep bound installedAt (by rw [samePos]; exact Nat.le_of_lt kAt) tAt'
        (Nat.le_add_right _ _) used
    have sameHeap : t.process.heap = s''.process.heap := by
      have same := related''.process
      unfold ProgramSimulation.SameProcess at same
      simpa using (congrArg Process.heap same).symm
    exact ⟨inputs, value, (read_operands_same liveOperand).trans readS,
      readValueS.replay fun address ctx _ found => ⟨ctx, by rw [sameHeap]; exact found, rfl⟩⟩

end Transport

section History

variable {input : ssa.SsaProgram} {fi : Usize} {f : ssa.SsaFunction}

/-- The original function as a replacement of itself. -/
def historyReplacement (sourceAt : input.functions.val[fi.val]? = some f) :
    FunctionReplacement input (sweptProgram input fi f) fi where
  original := f
  updated := f
  sourceAt := sourceAt
  output := rfl
  header := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- The base of the swept function along the sink history. -/
abbrev historyBase (sourceAt : input.functions.val[fi.val]? = some f) : Nat :=
  (historyReplacement sourceAt).referenceBase

theorem Sweeps.mod_atom_eq {g : ssa.SsaFunction} {count : U32} (history : Sweeps f g count) :
    g.mod_atom = f.mod_atom := by
  induction history with
  | initial => rfl
  | next _ sweep _ ih => rw [sweep.metadata]; exact ih

theorem Sweeps.entry_params {g : ssa.SsaFunction} {count : U32} (history : Sweeps f g count) :
    entryParams g = entryParams f := by
  induction history with
  | initial => rfl
  | next _ sweep _ ih => rw [sweep.entry_params, ih]

/-- Every sweep of the history edits the function at its history base. -/
theorem sweep_base (original : input.functions.val[fi.val]? = some f) {g g' : ssa.SsaFunction} {moves : U32}
    (sourceAt : (sweptProgram input fi g).functions.val[fi.val]? = some g) (sweep : Sweep g g' moves)
    (module : g.mod_atom = f.mod_atom) :
    (sweepReplacement sourceAt sweep).referenceBase = historyBase original := by
  unfold historyBase FunctionReplacement.referenceBase
  simp only [sweepReplacement, historyReplacement, alloc.vec.Vec.set_val_eq, List.take_set_of_le (Nat.le_refl _),
    module]

/-- **The sink history refines.** Every program along the actual history of
sweeps lowers with the tables of the original, keeps `BoxReadable` when the
original has it, and then refines the finite observations of every exported
call of the original. -/
theorem Sweeps.sound (sourceAt : input.functions.val[fi.val]? = some f) {external : Exports}
    {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {g : ssa.SsaFunction} {count : U32} (history : Sweeps f g count) :
    ∃ current, CoreToFullSsa.program (funIndex := none) (sweptProgram input fi g) external = some current ∧
      current.exports = source.exports ∧ current.funs = source.funs ∧
      ∀ {World : Type} (runtime : Runtime World),
        BoxReadable runtime source f (historyBase sourceAt) (entryParams f) (CoreToFullSsa.programLink (funIndex := none) input) →
        BoxReadable runtime current g (historyBase sourceAt) (entryParams f)
            (CoreToFullSsa.programLink (funIndex := none) (sweptProgram input fi g)) ∧
          ∀ (call : ExportedCall) (process : Process World) {point : Point}, call.ValidFor source →
            call.entry source = some point →
            ObservableTraceRefines (executionTraces runtime current (State.initial point process call.args))
              (executionTraces runtime source (State.initial point process call.args)) := by
  obtain ⟨_, code, _, _⟩ := linked_reference_function lowered (List.mem_of_getElem? sourceAt)
  have startBound := accepted.blocks
  have startScoped := verified_scoped code accepted fits edgesFit
  have startUnique := verified_unique_destinations accepted fits
  induction history with
  | initial =>
    rw [swept_self sourceAt]
    exact ⟨source, lowered, rfl, rfl, fun _ readable => ⟨readable, fun _ _ _ _ _ _ member => member⟩⟩
  | @next before after _ _ _ past sweep sum ih =>
    obtain ⟨current, loweredB, exportsB, funsB, soundB⟩ := ih
    have entriesB := (past.lowered sourceAt lowered entries).2
    have at_ := swept_at sourceAt before
    obtain ⟨next, loweredA⟩ := sweep_program_lowering at_ sweep loweredB
    rw [swept_twice] at loweredA
    have loweredA' : CoreToFullSsa.program (funIndex := none) (sweptProgram (sweptProgram input fi before) fi after) external =
        some next := by
      rw [swept_twice]; exact loweredA
    let run := sweepReplacement at_ sweep
    obtain ⟨codeS, resolveS, linkS⟩ := linked_reference_function_at loweredB (List.mem_of_getElem? at_)
      run.selected_locations.1
    obtain ⟨codeT, resolveT, linkT⟩ := linked_reference_function_at loweredA' (List.mem_of_getElem? (swept_at at_ after))
      run.selected_locations.2
    obtain ⟨bound, inScope⟩ := past.scoped startBound startScoped
    have unique := past.uniqueDefs startUnique
    have zero : ∃ blk, before.blocks.val[0]? = some blk := by
      have head := codeS.entryRead
      rw [List.head?_eq_getElem?] at head
      exact ⟨_, head⟩
    have tables := sweep_tables at_ sweep zero entriesB loweredB loweredA'
    have baseEq : run.referenceBase = historyBase sourceAt := sweep_base sourceAt at_ sweep past.mod_atom_eq
    refine ⟨next, loweredA, tables.exports.trans exportsB, tables.funs.trans funsB, fun runtime readable => ?_⟩
    obtain ⟨readableB, refinesB⟩ := soundB runtime readable
    have readableB' : BoxReadable runtime current before run.referenceBase codeS.entry.params.val codeS.link := by
      have known := readableB
      rw [← baseEq, ← past.entry_params, ← code_entry_params codeS, ← linkS] at known
      exact known
    have readableA := box_readable_after at_ sweep loweredB loweredA' entriesB codeS codeT resolveS resolveT linkS linkT
      bound unique inScope runtime readableB'
    refine ⟨?_, fun call process point valid entry => ?_⟩
    · rw [code_entry_params codeT, linkT, baseEq, swept_twice, (Sweeps.next past sweep sum).entry_params] at readableA
      exact readableA
    · have entryB : call.entry current = some point := by
        unfold ExportedCall.entry at entry ⊢
        rw [exportsB]
        exact entry
      have entryA : call.entry next = some point := by
        unfold ExportedCall.entry at entry ⊢
        rw [tables.exports, exportsB]
        exact entry
      have validB : call.ValidFor current := by
        unfold ExportedCall.ValidFor at valid ⊢
        rw [funsB]
        exact valid
      exact TraceRefines.trans
        (sweep_refines at_ sweep loweredB loweredA' entriesB codeS codeT resolveS resolveT linkS linkT bound unique
          inScope runtime readableB' call process validB entryB entryA)
        (refinesB call process valid entry)

/-- **Production sink refines.** For a verified function of a lowered
program, the program with the actual `sink_boxes` output lowers and refines
the finite observations of every exported call, given `BoxReadable` on the
original function only. -/
theorem sink_boxes_refines {moves : U32} {out : ssa.SsaFunction} (run : opt.sink.sink_boxes f = ok (moves, out))
    (sourceAt : input.functions.val[fi.val]? = some f) {external : Exports}
    {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32) :
    ∃ target, CoreToFullSsa.program (funIndex := none) (sweptProgram input fi out) external = some target ∧
      ∀ {World : Type} (runtime : Runtime World),
        BoxReadable runtime source f (historyBase sourceAt) (entryParams f) (CoreToFullSsa.programLink (funIndex := none) input) →
        ∀ (call : ExportedCall) (process : Process World) {point point' : Point}, call.ValidFor source →
          call.entry source = some point → call.entry target = some point' →
          ObservableTraceRefines (executionTraces runtime target (State.initial point' process call.args))
            (executionTraces runtime source (State.initial point process call.args)) := by
  obtain ⟨target, loweredOut, exportsOut, _, sound⟩ :=
    (sweeps run).sound sourceAt lowered entries accepted fits edgesFit
  refine ⟨target, loweredOut, fun runtime readable call process point point' valid entry entryOut => ?_⟩
  have samePoint : point' = point := by
    unfold ExportedCall.entry at entry entryOut
    rw [exportsOut] at entryOut
    exact Option.some.inj (entryOut.symm.trans entry)
  subst samePoint
  exact (sound runtime readable).2 call process valid entry

end History

end BeamcProofs.Opt.Extracted.SinkLayout
