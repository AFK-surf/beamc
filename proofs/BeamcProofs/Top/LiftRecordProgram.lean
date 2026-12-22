import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftRecordLiteral
import BeamcProofs.Top.LiftRecordOpcode
import BeamcProofs.Top.LiftHopF0Stops

/-! # The record instructions are continuing sites (G4 `record` family)

`record_family_sites`: from a clean entry of a `RecordProgram`, every state whose fetched source
instruction is in the `record` family and takes a continuing step is a continuing site. The sites of each
form are in `LiftRecordFamilySites` (atom ids) and `LiftRecordLiteral` (`{M, N}` ids).
-/

namespace BeamcProofs.Top.LiftRecordProgram

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftReadPrefix
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

open BeamcProofs.Top.LiftRecordFamilySites
open BeamcProofs.Top.LiftCleanEntry (CleanEntry)

open private lowerStructured lowerRecords from BeamcProofs.Frontend.DecodeInstructions

set_option maxHeartbeats 2000000

variable {World : Type}

/-! ## `FamilySites .record` -/

/-- The bytecode shapes of the record family: `get_record_field` with an atom or a `{M, N}` literal id
(191), `get_record_elements` (188), a local or a `{M, N}` `put_record` creation and a `put_record` update
(189), `update_record` (181). The front end accepts no other (`record_shape`). -/
inductive RecordShape (ins : beam.BeamInstr) : Prop
  | field {fail src field dst : beam.BeamArg} {i : U32} :
      ins.opcode.val = 191 → ins.args.val = [fail, src, .Atom i, field, dst] → RecordShape ins
  | fieldExternal {fail src field dst : beam.BeamArg} {i : U32} :
      ins.opcode.val = 191 → ins.args.val = [fail, src, .LiteralRef i, field, dst] → RecordShape ins
  | elements {fail record : beam.BeamArg} {fields : alloc.vec.Vec beam.BeamArg} :
      ins.opcode.val = 188 → ins.args.val = [fail, record, .List fields] → RecordShape ins
  | create {fail dst : beam.BeamArg} {i : U32} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg} :
      ins.opcode.val = 189 → ins.args.val = [fail, .Atom i, .Nil, dst, .Unsigned hint, .List fields] →
      RecordShape ins
  | createExternal {fail dst : beam.BeamArg} {i : U32} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg} :
      ins.opcode.val = 189 → ins.args.val = [fail, .LiteralRef i, .Nil, dst, .Unsigned hint, .List fields] →
      RecordShape ins
  | update {fail id record dst : beam.BeamArg} {hint : U64} {fields : alloc.vec.Vec beam.BeamArg} :
      ins.opcode.val = 189 → ins.args.val = [fail, id, record, dst, .Unsigned hint, .List fields] →
      record ≠ .Nil → RecordShape ins
  | updateRecord {i : U32} {size : U64} {record dst : beam.BeamArg} {updates : alloc.vec.Vec beam.BeamArg} :
      ins.opcode.val = 181 → ins.args.val = [.Atom i, .Unsigned size, record, dst, .List updates] →
      RecordShape ins

/-- **The front end accepts no other record instruction**: a lowered 181, 188, 189 or 191 has one of the
shapes above (`RECORD-SHAPES`). -/
theorem record_shape {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (low : Frontend.lowerInstruction ctx pc ins = some l)
    (op : ins.opcode.val = 181 ∨ ins.opcode.val = 188 ∨ ins.opcode.val = 189 ∨ ins.opcode.val = 191) :
    RecordShape ins := by
  by_cases field : ins.opcode.val = 191
  · obtain ⟨i, group, -⟩ := LiftRecordLiteral.lower_191 field low
    generalize hargs : ins.args.val = args at group
    unfold lowerRecords at group
    split at group
    · omega
    · rename_i fail src id fieldArg dst _
      cases id with
      | Atom a => exact .field field hargs
      | LiteralRef a => exact .fieldExternal field hargs
      | _ => exfalso; first | (cases group; done) | simp at group
    · cases group
  · obtain ⟨i, group, -⟩ := LiftRecordLiteral.lower_structured (by omega) low
    generalize hargs : ins.args.val = args at group
    generalize hop : ins.opcode.val = opv at group field op
    unfold lowerStructured at group
    split at group
    all_goals first
      | omega
      | (cases group; done)
      | exact .elements hop hargs
      | exact .updateRecord hop hargs
      | skip
    rename_i fail id record dst hint fields
    by_cases created : record = .Nil
    · subst created
      cases id with
      | Atom a => exact .create hop hargs
      | LiteralRef a => exact .createExternal hop hargs
      | _ =>
        exfalso
        obtain ⟨ps, -, group⟩ := Option.bind_eq_some_iff.mp group
        obtain ⟨keys, -, group⟩ := Option.bind_eq_some_iff.mp group
        obtain ⟨values, -, group⟩ := Option.bind_eq_some_iff.mp group
        obtain ⟨d, -, group⟩ := Option.bind_eq_some_iff.mp group
        obtain ⟨fl, -, group⟩ := Option.bind_eq_some_iff.mp group
        simp [Frontend.Context.recordLayout] at group
    · exact .update hop hargs created

/-- The destination operands of a record instruction (for 188, its whole field list). -/
def recordDsts (ins : beam.BeamInstr) : List beam.BeamArg :=
  match ins.opcode.val, ins.args.val with
  | 191, [_, _, _, _, dst] => [dst]
  | 189, [_, _, _, dst, _, _] => [dst]
  | 181, [_, _, _, dst, _] => [dst]
  | 188, [_, _, .List fields] => fields.val
  | _, _ => []

/-- What the record sites need of the program, beyond the bytecode conditions every family shares
(`LiftCleanEntry.PlainBytecode`). The clauses are about this program, not about every program: a
program that breaks one is outside the theorem and does not make it vacuous. -/
structure RecordProgram {core : ssa.SsaProgram} [ProgOf core] (real : RealLift core) : Prop
    extends LiftCleanEntry.PlainBytecode real.beam where
  /-- `DST-PLAIN`: the destinations are plain X / Y registers. -/
  plain : ∀ m ∈ real.beam.modules.val, ∀ ins ∈ m.code.val, ∀ r isY ty, .TypedReg r isY ty ∉ recordDsts ins
  /-- `RECORD-LAYOUT` at this program's placements. -/
  layouts : ∀ {s t : Frame} (site : FramePlacement core s t), RecordLayoutLinked site
  /-- `RECORD-LAYOUT` for `{M, N}` creations: the program's record table is the source's. -/
  external : ∀ {s t : Frame} (site : FramePlacement core s t), LiftRecordLiteral.ExternalLayoutLinked real site
  /-- `LABEL-NOT-TRY` for the failure labels of this program's record instructions. -/
  notTry : ∀ {s t : Frame} (site : FramePlacement core s t) (ins : beam.BeamInstr),
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → RecordShape ins →
    ∀ label : U32, ins.args.val.head? = some (.Label label) → label ≠ 0#u32 → LabelNotTry site label

/-- **The outcome of the record instructions**: on a `RecordProgram`, from a clean entry, at every reachable agreeing pair
whose source instruction is one of them and is not stuck, it continues or raises (`ExecOutcome`). -/
def RecordOutcomes : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World),
    Setting runtime core real lifted folded → RecordProgram real → LiftCleanEntry.CleanEntry entry →
    ∀ (s t : State World) (instruction : LiftGuard.SourceInstruction),
      Reachable (LiftGuard.sourceStep runtime folded) entry s →
      folded.fetch s.frame.point = some instruction →
      instrFamily instruction = .record →
      StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s ≠ .stuck →
      ExecOutcome runtime folded lifted core s t

/-- A `record` instruction is lowered by `lowerInstruction`: the other pieces of `lowerSource`
(guards, data, selects, raises, trims) are in other families. -/
theorem record_lowered {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {first : LiftGuard.SourceInstruction}
    {rest : List LiftGuard.SourceInstruction} {instruction : LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest))
    (image : SourceImage real point first instruction) (family : instrFamily instruction = .record) :
    ∃ l, Frontend.lowerInstruction ctx pc ins = some l ∧ first :: rest = l.map .reference := by
  unfold LiftGuard.lowerSource at lowered
  split at lowered
  · rename_i l hl
    exact ⟨l, hl, (Option.some.inj lowered).symm⟩
  · exfalso
    repeat' split at lowered
    all_goals
      first
      | (obtain ⟨rfl, -⟩ := List.cons.inj (Option.some.inj lowered))
      | (simp only [Option.map_eq_some_iff] at lowered
         obtain ⟨_, -, e⟩ := lowered
         obtain ⟨rfl, -⟩ := List.cons.inj e)
    all_goals
      simp only [SourceImage, LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      subst image
      simp [LiftIndirect.foldInstruction, instrFamily] at family

/-- The record instructions continue or raise, on both sides alike. -/
theorem record_family_outcomes : RecordOutcomes := by
  intro World runtime core _ real lifted folded entry setting fits clean s t instruction reached
    fetched family agree moves
  obtain ⟨op, a, w, fl, rfl, notBinary⟩ : ∃ op a w fl, instruction = .reference (.exec op a w fl) ∧
      primFamily op ≠ .binary := by
    cases instruction with
    | reference i =>
      cases i with
      | exec op a w fl =>
        refine ⟨op, a, w, fl, rfl, ?_⟩
        rw [show primFamily op = .record from family]
        decide
      | _ => cases family
    | _ => cases family
  obtain ⟨uncaught, active⟩ := LiftCleanEntry.placed_at_exec placementPieces setting
    (LiftCleanEntry.caughtInv_reachable setting clean reached) agree fetched notBinary
  rcases active with placed | label
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    have below := registersBelow runtime core real lifted folded s t ins setting site stop stopAt within found
    have linked := LiftCleanEntry.placed_immediates setting fits.recordFree site
    obtain ⟨inModule, xNarrow, -⟩ := LiftCleanEntry.placed_layout setting fits.toPlainBytecode site
    have codeFits : F0CodeFits real := fits.codeFits
    have covered := placement_atoms_covered setting site
    have process := agree.process
    obtain ⟨l, low, pieces⟩ := record_lowered lowered image family
    cases l with
    | nil => simp at pieces
    | cons f l' =>
      simp only [List.map_cons, List.cons.injEq] at pieces
      obtain ⟨rfl, rfl⟩ := pieces
      have head : (f :: l').head? = some f := rfl
      have nextOf : l' = [] → site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) :=
        fun single => inBlock runtime core real lifted folded s t ins (.reference f) setting site found
          (by subst single; simpa using lowered)
      have shape : RecordShape ins := record_shape low
        (LiftRecordOpcode.record_opcode low rfl (LiftRecordOpcode.image_record image family))
      have plain := fits.plain _ inModule ins (List.mem_of_getElem? found)
      have notTry := fits.notTry site ins found shape
      rcases shape with ⟨op, args⟩ | ⟨op, args⟩ | ⟨op, args⟩ | ⟨op, args⟩ | ⟨op, args⟩ | ⟨op, args, notNil⟩ | ⟨op, args⟩
      · obtain ⟨_, _, _, _, _, e, -⟩ := LiftRecordDecode.lower_get_record_field op args low
        exact get_record_field_decoded setting codeFits site uncaught linked stopAt within
          found op args below xNarrow
          (fun r isY ty e' => plain r isY ty (by simp [recordDsts, op, args, e']))
          (fun label e' nz => notTry label (by simp [args, e']) nz) low head image fetched
          (nextOf (List.cons.inj e).2) process moves
      · obtain ⟨_, _, _, _, _, _, -, -, -, -, -, e⟩ := LiftRecordLiteral.lower_get_record_field_external op args low
        exact LiftRecordLiteral.get_record_field_external_decoded setting codeFits site uncaught linked stopAt within
          found op args below xNarrow
          (fun r isY ty e' => plain r isY ty (by simp [recordDsts, op, args, e']))
          (fun label e' nz => notTry label (by simp [args, e']) nz) low head image fetched
          (nextOf (List.cons.inj e).2) process moves
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, e⟩ := LiftRecordDecode.lower_get_record_elements op args low
        exact get_record_elements_decoded setting codeFits site linked covered stopAt within found op args
          below xNarrow
          (fun r isY ty mem => plain r isY ty (by simp only [recordDsts, op, args]; exact mem))
          (fun label e' nz => notTry label (by simp [args, e']) nz)
          low head image fetched (nextOf (List.cons.inj e).2) process moves
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩ := LiftRecordDecode.lower_put_record_create op args low
        exact put_record_create_decoded setting codeFits site uncaught linked covered
          (fits.layouts site) stopAt within found op args below xNarrow
          (fun r isY ty e' => plain r isY ty (by simp [recordDsts, op, args, e']))
          (fun label e' nz => notTry label (by simp [args, e']) nz) low head image fetched
          (nextOf (List.cons.inj e).2) process moves
      · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, e⟩ := LiftRecordLiteral.lower_put_record_external op args low
        exact LiftRecordLiteral.put_record_external_decoded setting codeFits site uncaught linked covered
          (fits.external site) stopAt within found op args below xNarrow
          (fun r isY ty e' => plain r isY ty (by simp [recordDsts, op, args, e']))
          (fun label e' nz => notTry label (by simp [args, e']) nz) low head image fetched
          (nextOf (List.cons.inj e).2) process moves
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩ := LiftRecordDecode.lower_put_record_update op args notNil low
        exact put_record_update_decoded setting codeFits site uncaught linked covered
          stopAt within found op args notNil below xNarrow
          (fun r isY ty e' => plain r isY ty (by simp [recordDsts, op, args, e']))
          (fun label e' nz => notTry label (by simp [args, e']) nz) low head image fetched
          (nextOf (List.cons.inj e).2) process moves
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, e⟩ := LiftRecordDecode.lower_update_record op args low
        exact update_record_decoded setting codeFits site uncaught linked stopAt within found
          op args below xNarrow
          (fun r isY ty e' => plain r isY ty (by simp [recordDsts, op, args, e'])) low head image fetched
          (nextOf (List.cons.inj e).2) process moves
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily

/-- **G4 `record` family from a clean entry**: on a `RecordProgram`, every reachable agreeing pair
whose source instruction is in the `record` family and takes a continuing step is a continuing site.
`FamilySites .record` allows any agreeing entry pair, also one that already carries an unrelated
caught exception (`LiftCleanEntry`); the coverage of a booted call starts at `State.initial`. -/
def RecordSites : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World),
    Setting runtime core real lifted folded → RecordProgram real → LiftCleanEntry.CleanEntry entry →
    ∀ (s t s' : State World) (events : Trace) (instruction : LiftGuard.SourceInstruction),
      Reachable (LiftGuard.sourceStep runtime folded) entry s →
      folded.fetch s.frame.point = some instruction →
      instrFamily instruction = .record →
      StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, ContinuingSite runtime folded lifted core s t width

/-- A `record` instruction is lowered by `lowerInstruction`: the other pieces of `lowerSource`
(guards, data, selects, raises, trims) are in other families. -/
theorem record_lowered {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {first : LiftGuard.SourceInstruction}
    {rest : List LiftGuard.SourceInstruction} {instruction : LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest))
    (image : SourceImage real point first instruction) (family : instrFamily instruction = .record) :
    ∃ l, Frontend.lowerInstruction ctx pc ins = some l ∧ first :: rest = l.map .reference := by
  unfold LiftGuard.lowerSource at lowered
  split at lowered
  · rename_i l hl
    exact ⟨l, hl, (Option.some.inj lowered).symm⟩
  · exfalso
    repeat' split at lowered
    all_goals
      first
      | (obtain ⟨rfl, -⟩ := List.cons.inj (Option.some.inj lowered))
      | (simp only [Option.map_eq_some_iff] at lowered
         obtain ⟨_, -, e⟩ := lowered
         obtain ⟨rfl, -⟩ := List.cons.inj e)
    all_goals
      simp only [SourceImage, LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      subst image
      simp [LiftIndirect.foldInstruction, instrFamily] at family

/-- **The record instructions are continuing sites** (C3). -/
theorem record_family_sites : RecordSites := by
  intro World runtime core _ real lifted folded entry setting fits clean s t s' events instruction reached
    fetched source agree moves
  exact (record_family_outcomes runtime core real lifted folded entry setting fits clean s t instruction reached fetched source agree
    (ne_stuck_of_next moves)).continuing

/-- **The record instructions that end the run are stop sites** (G5): from a safe clean entry, the
`stops` clause of `LiftReverse.Coverage` at these instructions. -/
theorem record_family_stops {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World)
    (setting : Setting runtime core real lifted folded) (fits : RecordProgram real)
    (clean : CleanEntry entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (s t : State World) (instruction : LiftGuard.SourceInstruction)
    (reached : Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (fetched : folded.fetch s.frame.point = some instruction) (source : instrFamily instruction = .record)
    (agree : StatesAgree core lifted s t)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) :=
  (record_family_outcomes runtime core real lifted folded entry setting fits clean s t instruction reached fetched source agree
    (LiftF0Sites.safe_not_stuck safe reached)).stop agree noNext

end BeamcProofs.Top.LiftRecordProgram
