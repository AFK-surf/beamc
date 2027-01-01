import BeamcProofs.Top.LiftB0Select
import BeamcProofs.Top.LiftBitReadSites
import BeamcProofs.Top.LiftOpcodeStops

/-! # The selects, by opcode (G4 and G5 `select`)

`select_val` (59) and `select_tuple_arity` (60), for any subject the front end accepts: a register, which the lifter
reads without a row, or a literal, which it reads by one silent `move`. The keys are atoms and small integers
(`ProgramShape.selectKeys`), so the lifter always emits a table (`LiftB0Select.select_read_site`).

A select never ends a run: it jumps, or it is stuck on an operand without a value.
-/

namespace BeamcProofs.Top.LiftSelectFamily

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftOpcodeStops

set_option maxHeartbeats 2000000

/-! ## The decoded instruction -/

/-- A decoded select has the opcode 59 or 60. -/
theorem select_opcode {ctx : Frontend.Context} {ins : beam.BeamInstr} {select : LiftGuard.SourceSelect}
    (decoded : LiftGuard.decodeSelect ctx ins = some select) : ins.opcode.val = 59 ∨ ins.opcode.val = 60 := by
  by_contra other
  obtain ⟨notVal, notArity⟩ := not_or.mp other
  unfold LiftGuard.decodeSelect at decoded
  split at decoded <;> first | contradiction | simp at decoded

/-- A decoded select has a subject, a fail label and a list. -/
theorem select_args {ctx : Frontend.Context} {ins : beam.BeamInstr} {select : LiftGuard.SourceSelect}
    (decoded : LiftGuard.decodeSelect ctx ins = some select) :
    ∃ subject failArg list more, ins.args.val = subject :: failArg :: .List list :: more := by
  rcases select_opcode decoded with number | number <;> unfold LiftGuard.decodeSelect at decoded <;>
    rcases args : ins.args.val with _ | ⟨subject, _ | ⟨failArg, _ | ⟨entries, more⟩⟩⟩ <;>
    simp only [number, args] at decoded
  all_goals first
    | (cases entries with
       | List list => exact ⟨subject, failArg, list, more, rfl⟩
       | _ => simp at decoded)
    | simp at decoded

/-- A source instruction of the family `select` is a decoded select, alone in its lowering. -/
theorem select_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest)) (family : instrFamily first = .select) :
    ∃ select, first = .select select ∧ LiftGuard.decodeSelect ctx ins = some select := by
  cases first with
  | select x =>
    unfold LiftGuard.lowerSource at lowered
    split at lowered
    · rename_i is _
      exfalso
      cases is <;> cases Option.some.inj lowered
    · split at lowered
      · cases Option.some.inj lowered
      · split at lowered
        · cases Option.some.inj lowered
        · split at lowered
          · rename_i decoded
            obtain ⟨same, -⟩ := List.cons.inj (Option.some.inj lowered)
            obtain rfl := LiftGuard.SourceInstruction.select.inj same
            exact ⟨_, rfl, decoded⟩
          · split at lowered
            · cases Option.some.inj lowered
            · obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp lowered
              cases same
  | reference f =>
    exfalso
    cases f with
    | exec op a w fl => cases op <;> cases family
    | _ => cases family
  | _ => cases family

/-! ## The site -/

/-- **`select_val`** (59) and **`select_tuple_arity`** (60). -/
theorem select_opcodes {op : Nat} : OpcodeRuns .select op := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨select, rfl, decoded⟩ := select_lowered p.lowered family
  obtain ⟨subject, failArg, list, more, args⟩ := select_args decoded
  have opcode : p.ins.opcode = 59#u16 ∨ p.ins.opcode = 60#u16 := by
    rcases select_opcode decoded with h | h
    · exact .inl (UScalar.eq_of_val_eq (by rw [h]; rfl))
    · exact .inr (UScalar.eq_of_val_eq (by rw [h]; rfl))
  have named : p.ins.opcode = beamc_core.beam.opcodes.OP_SELECT_VAL ∨
      p.ins.opcode = beamc_core.beam.opcodes.OP_SELECT_TUPLE_ARITY := by
    have val : beamc_core.beam.opcodes.OP_SELECT_VAL = 59#u16 := by
      unfold beamc_core.beam.opcodes.OP_SELECT_VAL; rfl
    have arity : beamc_core.beam.opcodes.OP_SELECT_TUPLE_ARITY = 60#u16 := by
      unfold beamc_core.beam.opcodes.OP_SELECT_TUPLE_ARITY; rfl
    rw [val, arity]
    exact opcode
  have keys : LiftB0Select.SwitchKeys list.val := by
    intro k key even inside found
    have shaped := p.shape.selectKeys _ p.inModule _ p.inCode named list (by rw [args]; rfl) k inside even
    obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp found
    rw [same] at shaped
    cases key <;> exact shaped
  obtain ⟨value, subjectRead⟩ : ∃ value, select.operand.read s.frame.regs = some value := by
    cases read : select.operand.read s.frame.regs with
    | some value => exact ⟨value, rfl⟩
    | none =>
      refine absurd ?_ notStuck
      rw [LiftGuard.source_fetch_select runtime folded s p.fetched]
      simp only [LiftGuard.SourceSelect.step, read]
  obtain ⟨-, subjectDecoded, -, -⟩ := LiftB0Select.decode_select opcode args decoded
  refine LiftB0Select.select_read_site p.setting p.site p.setting.links (uniqueIds core real) p.site.lifted.rows
    p.stopAt p.within p.found opcode args keys decoded p.fetched subjectRead
    (fun id readState readRun readRow readAt later types lits => ?_) edgeArgsRead p.shape.codeFits
  obtain ⟨ready, events, setup, done, read, kept⟩ := LiftBitReadSites.context_reads p.setting p.site p.linked
    readRun (p.inRange (by simp [args])) subjectDecoded subjectRead readRow readAt later types lits
  refine ⟨ready, events, setup, done, ?_, kept⟩
  rw [show (LiftLiteral.oneValue id).val = [id] from rfl] at read
  simpa [Option.bind_eq_some_iff] using read

/-! ## The family -/

/-- **G4 for the `select` family.** -/
theorem select_family : FamilySites .select := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ fetched family agree moves
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched
      (.inr (.inr (.inr (.inl family)))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact select_opcodes.sites runtime core real lifted folded entry s t s' events instruction placed family moves
  · rw [family] at isBinary
    cases isBinary

/-- A select continues or is stuck. -/
theorem select_runs_on {World : Type} (runtime : Runtime World) (s : State World)
    (select : LiftGuard.SourceSelect) :
    select.step runtime s = .stuck ∨ ∃ events s', select.step runtime s = .next events s' := by
  unfold LiftGuard.SourceSelect.step
  split
  · exact .inr (jump_next runtime s _)
  · exact .inl rfl

/-- **G5 for the `select` family**: a select of a safe run always continues. -/
theorem select_stops : FamilyStops .select := by
  intro World runtime core _ real lifted folded entry linkedEntry _ _ _ _ _ safe _ s t instruction reached _
    fetched family _ noNext
  exfalso
  cases instruction with
  | select x =>
    have step := LiftGuard.source_fetch_select runtime folded s fetched
    rcases select_runs_on runtime s x with stuck | ⟨events, s', next⟩
    · exact LiftCleanEntry.resumed_not_stuck safe reached (step.trans stuck)
    · exact noNext events s' (step.trans next)
  | reference f =>
    cases f with
    | exec op a w fl => cases op <;> cases family
    | _ => cases family
  | _ => cases family

/-- **G4 for the `select` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem select_family_drain : FamilySitesDrain .select := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ notStuck fetched family agree moves
  rcases placed_or_piece_drain setting shape bifs clean exported safe reached notStuck agree fetched
      (.inr (.inr (.inr (.inl family)))) with ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · exact select_opcodes.sites runtime core real lifted folded entry s t s' events instruction placed family moves
  · rw [family] at isBinary
    cases isBinary

/-- **G5 for the `select` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem select_stops_drain : FamilyStopsDrain .select := by
  intro World runtime core _ real lifted folded entry linkedEntry _ _ _ _ _ _ _ s t instruction _ _ notStuck
    fetched family _ noNext
  exfalso
  cases instruction with
  | select x =>
    have step := LiftGuard.source_fetch_select runtime folded s fetched
    rcases select_runs_on runtime s x with stuck | ⟨events, s', next⟩
    · exact notStuck (step.trans stuck)
    · exact noNext events s' (step.trans next)
  | reference f =>
    cases f with
    | exec op a w fl => cases op <;> cases family
    | _ => cases family
  | _ => cases family

end BeamcProofs.Top.LiftSelectFamily
