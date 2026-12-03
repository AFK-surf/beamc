import BeamcProofs.Opt.FullPassSound.Fold.PeepholeActivation
import BeamcProofs.Opt.FullPassSound.Gvn.StepAgreement
import BeamcProofs.Opt.FullPassSound.Stuttering

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open CoreToFullSsa (blockPc)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source : Program} {runtime : Runtime World}

/-- A boundary that has a target step is either an emitted instruction
or the original row's terminator. -/
def PeepholePairedColumn (coordinates : PeepholeCoordinates run)
    (row : Nat) (block : ssa.SsaBlock) (column : Nat) : Prop :=
  column = block.instrs.val.length ∨
    ∃ first rest, (coordinates.chunks row)[column]? = some (first :: rest)

/-- A zero-width chunk can only come from one of the production
round-trip or projection rules. -/
theorem PeepholeCoordinates.erased_source_opcode (coordinates : PeepholeCoordinates run)
    {row : U32} {column : Nat} {block : ssa.SsaBlock}
    (atRow : run.original.blocks.val[row.val]? = some block)
    (empty : (coordinates.chunks row.val)[column]? = some []) :
    ∃ instruction, block.instrs.val[column]? = some instruction ∧ PeepholeErasedOpcode instruction := by
  classical
  have geometry := coordinates.row atRow
  by_cases scanned : row ∈ run.cfg.rpo.val
  · obtain ⟨_, _, sites⟩ := geometry.visited row rfl scanned
    obtain ⟨instruction, before, after, atSource, _, ran, leading, ending⟩ := (sites empty).origin
    rw [List.append_nil, ← leading] at ending
    exact ⟨instruction, atSource, peephole_instruction_erased ran ending⟩
  · have unseen := geometry.unvisited (fun other same inRpo => scanned ((UScalar.eq_of_val_eq same) ▸ inRpo))
    rw [unseen, List.getElem?_map] at empty
    cases atSource : block.instrs.val[column]? <;> simp [atSource] at empty

/-- Erased original operations form a finite silent prefix inside one
actual production row. The target stays at the same relocated address. -/
theorem PeepholeCoordinates.skip_empty (coordinates : PeepholeCoordinates run)
    {row column : Nat} {block : ssa.SsaBlock} {state : State World}
    (invariant : State World → Prop)
    (found : run.original.blocks.val[row]? = some block)
    (inside : column ≤ block.instrs.val.length)
    (current : invariant state)
    (located : state.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    (silence : ∀ {pos : Nat} {before : State World}, invariant before →
      before.frame.point.pc = blockPc run.original run.replacement.referenceBase row + pos →
      (coordinates.chunks row)[pos]? = some [] →
      ∃ next, step runtime source before = .next [] next ∧
        next.currentModule = before.currentModule ∧ next.frame.point.pc = before.frame.point.pc + 1 ∧
        invariant next) :
    ∃ count next,
      column + count ≤ block.instrs.val.length ∧
      Segment (step runtime source) state count [] next ∧
      next.currentModule = state.currentModule ∧ invariant next ∧
      next.frame.point.pc = blockPc run.original run.replacement.referenceBase row + (column + count) ∧
      coordinates.layout run.original.mod_atom.val next.frame.point.pc =
        coordinates.layout run.original.mod_atom.val state.frame.point.pc ∧
      PeepholePairedColumn coordinates row block (column + count) := by
  generalize remainingEq : block.instrs.val.length - column = remaining
  induction remaining using Nat.strong_induction_on generalizing column state with
  | ind remaining ih =>
    by_cases atEnd : column = block.instrs.val.length
    · exact ⟨0, state, by simpa only [Nat.add_zero] using inside, .nil _, rfl, current,
        by simpa only [Nat.add_zero] using located, rfl, .inl (by simpa only [Nat.add_zero] using atEnd)⟩
    have beforeEnd : column < block.instrs.val.length := Nat.lt_of_le_of_ne inside atEnd
    have inChunks := beforeEnd
    rw [← (coordinates.row found).sourceWidth] at inChunks
    cases atChunk : (coordinates.chunks row)[column]? with
    | none =>
      have actual := List.getElem?_eq_getElem inChunks
      rw [atChunk] at actual
      cases actual
    | some chunk =>
      cases chunk with
      | cons first rest =>
        exact ⟨0, state, by simpa only [Nat.add_zero] using inside, .nil _, rfl, current,
          by simpa only [Nat.add_zero] using located, rfl,
          .inr ⟨first, rest, by simpa only [Nat.add_zero] using atChunk⟩⟩
      | nil =>
        obtain ⟨next, silent, sameModule, nextPc, continues⟩ := silence current located atChunk
        have advanced : next.frame.point.pc = blockPc run.original run.replacement.referenceBase row + (column + 1) := by
          rw [nextPc, located, Nat.add_assoc]
        obtain ⟨count, last, bound, suffix, lastModule, still, endPc, same, ready⟩ :=
          ih (block.instrs.val.length - (column + 1)) (by omega) beforeEnd continues advanced rfl
        refine ⟨count + 1, last, by omega, .cons silent suffix, lastModule.trans sameModule, still,
          ?_, ?_, ?_⟩
        · rwa [show column + (count + 1) = column + 1 + count by omega]
        · rw [same, nextPc, located, coordinates.next_address found atChunk]
          rfl
        · rwa [show column + (count + 1) = column + 1 + count by omega]

/-- A successful erased primitive changes only the omitted source register
and advances over a source column of zero relocated width. -/
theorem PeepholeCoordinates.erased_primitive_step (coordinates : PeepholeCoordinates run)
    {target : State World} {before : State World} {omitted : Nat → Bool}
    {masks : List (Nat → Bool)} {row column dst : Nat} {block : ssa.SsaBlock}
    {body : PrimBlock} {arguments : List FullVal} {value : FullVal}
    (rowAt : run.original.blocks.val[row]? = some block)
    (piece : (coordinates.chunks row)[column]? = some [])
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    (loaded : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body))
    (reads : body.args.mapM (Operand.read before.frame.regs) = some arguments)
    (eval : body.op.eval runtime before.currentModule before.process arguments = .values [value] before.process [])
    (writes : body.replacements = [dst])
    (hidden : omitted dst = true)
    (same : Gvn.StateAgreement coordinates.layout omitted masks before target) :
    let after := before.advance.withRegs (before.frame.regs.write dst value)
    step runtime source before = .next [] after ∧
      Gvn.StateAgreement coordinates.layout omitted masks after target := by
  dsimp only
  constructor
  · rw [step, loaded]
    simp only [exec, execPrim, reads, eval, bindResults, writes]
    rfl
  · have targetPc := congrArg Point.pc same.point
    change target.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc at targetPc
    have collapsed : coordinates.layout before.currentModule (before.frame.point.pc + 1) =
        target.frame.point.pc := by
      rw [targetPc, moduleAt, pc, coordinates.next_address rowAt piece]
      rfl
    have placed := same.atPc (before.frame.point.pc + 1)
    rw [collapsed] at placed
    have registers : Gvn.RegistersAgree omitted (before.frame.regs.write dst value) target.frame.regs := by
      intro slot kept
      have different : dst ≠ slot := by
        intro eq
        subst slot
        rw [hidden] at kept
        cases kept
      simpa only [RegFile.write, ite_eq_right different] using same.frame.registers slot kept
    exact placed.withRegs registers

end BeamcProofs.Opt.FullPassSound.Fold
