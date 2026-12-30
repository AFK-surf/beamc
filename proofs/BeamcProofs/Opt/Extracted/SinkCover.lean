import BeamcProofs.Opt.Extracted.SinkCoverSteps
/-
  The per-sweep cover of a sink sweep.

  `BoxReadable` is the one source-semantic premise (plan A): a reachable
  state at a box reads an operand of the right type. With it, a removed box
  steps silently in the first run (`cover_removed`), and every pair of
  related states is matched (`sweep_cover`): in lockstep outside the swept
  function and at kept code, after silent first-run steps over removed
  boxes, or by a silent second-run step over an inserted box.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

/-- **`BoxReadable`.** Every reachable state of a program at a box, float box
or position read of the function reads an operand of the right type. -/
def BoxReadable {World : Type} (runtime : Runtime World) (program : Program) (g : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : CoreToFullSsa.Link) : Prop :=
  ∀ s, ProgramReachable runtime program s → ∀ (r : Nat) (blk : ssa.SsaBlock) (k : Nat) (ins : ssa.SsaInstr)
    (dst : ssa.ValId) (op : Prim), g.blocks.val[r]? = some blk → blk.instrs.val[k]? = some ins → Movable ins dst →
    s.frame.point = ⟨g.mod_atom.val, blockPc g base r + k⟩ →
    CoreToFullSsa.instr g base entry ins link =
      some (.prim ⟨op, (movedOperands ins).map (CoreToFullSsa.operand entry), [CoreToFullSsa.slot entry dst], none⟩) →
    ∃ inputs value, ((movedOperands ins).map (CoreToFullSsa.operand entry)).mapM (Operand.read s.frame.regs) =
      some inputs ∧ SinkSimulation.ReadValue s.process op inputs value

section Removed

variable {core : ssa.SsaProgram} {fi : Usize} {g g' : ssa.SsaFunction} {moves : U32}
  {sourceAt : core.functions.val[fi.val]? = some g} {sweep : Sweep g g' moves}
  {source target : Program}
  (codeS : ReferenceFunctionCode source g (sweepReplacement sourceAt sweep).referenceBase)

set_option quotPrecheck false in
local notation "β" => (sweepReplacement sourceAt sweep).referenceBase
set_option quotPrecheck false in
local notation "Rel" => SweepRel sweep (sweepReplacement sourceAt sweep).referenceBase
set_option quotPrecheck false in
local notation "Live" => SweepLive sweep (sweepReplacement sourceAt sweep).referenceBase codeS.entry.params.val

/-- **A removed box steps silently.** The first run executes a box that the
sweep moved elsewhere; its result is not live in the second run here. -/
theorem cover_removed (runtime : Runtime World) (readable : BoxReadable runtime source g β codeS.entry.params.val codeS.link)
    {s t : State World} (related : SinkLock.Related Rel Live s t) (reached : ProgramReachable runtime source s)
    {r : Nat} {blk : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk)
    {k : Nat} (kAt : k < blk.instrs.val.length) (removed : sweep.keepOf r k = false)
    (sAt : s.frame.point = ⟨g.mod_atom.val, blockPc g β r + k⟩)
    (tAt : t.frame.point = ⟨g.mod_atom.val, blockPc g' β r +
      (prefixLen sweep r + Compaction.position (sweep.keepOf r) k)⟩) :
    ∃ s', FullSsa.step runtime source s = .next [] s' ∧ SinkLock.Related Rel Live s' t ∧
      s'.frame.point = ⟨g.mod_atom.val, blockPc g β r + (k + 1)⟩ := by
  obtain ⟨_, _, _, _, _, _, removedFacts⟩ := sweep.keepOf_spec rowAt
  obtain ⟨dst, u, row, movable, _, _, _, notHere, uBucket, inRow⟩ := removedFacts k kAt removed
  have insAt : blk.instrs.val[k]? = some blk.instrs.val[k] := List.getElem?_eq_getElem kAt
  obtain ⟨op, _, _, loweredS⟩ := movable.lowered g β codeS.entry.params.val codeS.link
  obtain ⟨inputs, value, readS, readValue⟩ := readable s reached r blk k _ dst op rowAt insAt movable sAt loweredS
  obtain ⟨actual, placedS, loweredS'⟩ := codeS.instruction_at rowAt insAt
  rw [loweredS] at loweredS'
  cases Option.some.inj loweredS'
  have codeAtS : CoreToFullSsa.codeAt source s = some (.prim ⟨op,
      (movedOperands blk.instrs.val[k]).map (CoreToFullSsa.operand codeS.entry.params.val),
      [CoreToFullSsa.slot codeS.entry.params.val dst], none⟩) := by
    change (source.blocks s.frame.point.modAtom)[s.frame.point.pc]? = _
    rw [sAt]
    exact placedS
  refine ⟨_, SinkSimulation.eval_step runtime source s readS readValue codeAtS, ?_, ?_⟩
  · -- The moved result is not live at the second run's point.
    obtain ⟨j, jAt⟩ := List.getElem?_of_mem inRow
    have inserted : Inserted sweep u.val j blk.instrs.val[k] := ⟨row, uBucket, jAt⟩
    refine ⟨⟨?_, by simp [State.advance, State.atPc, State.withRegs, sAt, tAt], fun x isLive => ?_,
      related.frame.handlers, related.frame.caught⟩, related.stack, related.process, related.handlers,
      related.saved⟩
    · refine ⟨by simp [State.advance, State.atPc, State.withRegs, sAt, tAt], .inr ⟨?_, r, blk, k + 1, _, rowAt, kAt,
        by simp [State.advance, State.atPc, State.withRegs, sAt, Nat.add_assoc], by rw [tAt], .inr ?_⟩⟩
      · have := position_range g β rowAt (i := k + 1) kAt
        simp only [State.advance, State.atPc, State.withRegs, sAt]
        exact ⟨rfl, by simp only; omega, by simp only; omega⟩
      · rw [Compaction.position_next, removed]
        simp
    · simp only [State.advance, State.atPc, State.withRegs, RegFile.write]
      split
      · rename_i written
        exfalso
        obtain ⟨prefixRow', installed', bucket', installedAt', _, _, instrs', lengthIs'⟩ := sweep.row rowAt
        have within : prefixLen sweep r + Compaction.position (sweep.keepOf r) k ≤ installed'.instrs.val.length := by
          rw [instrs', List.length_append, Compaction.compact_length, ← lengthIs']
          have := Compaction.position_mono (sweep.keepOf r) (Nat.le_of_lt kAt)
          omega
        have atPoint := isLive r installed' _ dst (by rw [tAt]) installedAt' within (by rw [tAt]) written
        rcases atPoint u.val j _ inserted movable with ⟨same, _⟩ | ⟨tooEarly, _⟩
        · exact notHere same.symm
        · omega
      · exact related.frame.regs x isLive
  · simp [State.advance, State.atPc, State.withRegs, sAt, Nat.add_assoc]

end Removed

section Cover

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

include lowered after entries resolveS resolveT linkS linkT bound in
/-- Along a row past its prefix: removed boxes step silently in the first
run, then a kept instruction or the terminator steps in lockstep. -/
theorem cover_along (runtime : Runtime World) (readable : BoxReadable runtime source g β codeS.entry.params.val codeS.link)
    {r : Nat} {blk : ssa.SsaBlock} (rowAt : g.blocks.val[r]? = some blk) {t : State World} :
    ∀ (n k : Nat) (s : State World), blk.instrs.val.length - k = n → k ≤ blk.instrs.val.length →
      SinkLock.Related Rel Live s t → ProgramReachable runtime source s →
      s.frame.point = ⟨g.mod_atom.val, blockPc g β r + k⟩ →
      t.frame.point = ⟨g.mod_atom.val, blockPc g' β r + (prefixLen sweep r + Compaction.position (sweep.keepOf r) k)⟩ →
      SinkLock.SinkSite Rel Live (prefixRank sweep β) runtime source target s t := by
  have zero : ∃ blk, g.blocks.val[0]? = some blk := by
    have head := codeS.entryRead
    rw [List.head?_eq_getElem?] at head
    exact ⟨_, head⟩
  intro n
  induction n with
  | zero =>
    intro k s remaining within related _ sAt tAt'
    have atEnd : k = blk.instrs.val.length := by omega
    subst atEnd
    exact .lock (cover_terminator codeS codeT lowered linkS linkT bound entries zero resolveS resolveT after runtime
      related rowAt sAt tAt')
  | succ n ih =>
    intro k s remaining within related reached sAt tAt'
    have kAt : k < blk.instrs.val.length := by omega
    cases keeps : sweep.keepOf r k with
    | true =>
      exact .lock (cover_kept codeS codeT lowered linkS linkT bound entries zero after rfl runtime related rowAt kAt
        keeps sAt tAt')
    | false =>
      obtain ⟨s', silent, related', s'At⟩ := cover_removed codeS runtime readable related reached rowAt kAt keeps sAt tAt'
      refine .removed silent related' (ih (k + 1) s' (by omega) kAt related' (.next reached silent) s'At ?_)
      rw [tAt', Compaction.position_next, keeps]
      simp

include lowered after entries resolveS resolveT linkS linkT bound unique inScope in
/-- **Every related pair of a sweep is covered.** Outside the swept function
the runs step in lockstep; inside it, an inserted box steps silently in the
second run, a removed box silently in the first, and kept code in lockstep. -/
theorem sweep_cover (runtime : Runtime World)
    (readable : BoxReadable runtime source g β codeS.entry.params.val codeS.link) {s t : State World}
    (related : SinkLock.Related Rel Live s t) (reached : ProgramReachable runtime source s) :
    SinkLock.SinkSite Rel Live (prefixRank sweep β) runtime source target s t := by
  have zero : ∃ blk, g.blocks.val[0]? = some blk := by
    have head := codeS.entryRead
    rw [List.head?_eq_getElem?] at head
    exact ⟨_, head⟩
  by_cases inRange : SweepRange (g := g) β s.frame.point
  · obtain ⟨sameModule, ⟨outside, _⟩ | ⟨_, r, blk, k, i, rowAt, within, sPc, tPc, rowRel⟩⟩ := related.frame.point
    · exact (outside inRange).elim
    have sAt : s.frame.point = ⟨g.mod_atom.val, blockPc g β r + k⟩ := by
      rw [← inRange.1, ← sPc]
    have tAt : t.frame.point = ⟨g.mod_atom.val, blockPc g' β r + i⟩ := by
      rw [← inRange.1, ← tPc, ← sameModule]
    rcases rowRel with ⟨rfl, small⟩ | iIs
    · obtain ⟨t', silent, related', drop⟩ := cover_inserted codeS codeT lowered linkS linkT entries resolveS unique inScope
        runtime related reached rowAt (by rw [sAt]; rfl) tAt small
      exact .inserted silent related' drop
    · subst iIs
      exact cover_along sourceAt sweep lowered after entries codeS codeT resolveS resolveT linkS linkT bound runtime
        readable rowAt _ k s rfl within related reached sAt tAt
  · exact .lock (sweep_outside_lock sourceAt sweep zero entries lowered after runtime related inRange)

end Cover

end BeamcProofs.Opt.Extracted.SinkLayout
