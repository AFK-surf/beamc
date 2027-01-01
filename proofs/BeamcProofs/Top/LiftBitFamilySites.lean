import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitFloatSite
import BeamcProofs.Top.LiftBitInitSite
import BeamcProofs.Top.LiftFloatFamilySites
import BeamcProofs.Top.PlacementFacts
import BeamcProofs.Top.LabelNotTryBlock
import BeamcProofs.Top.PlainBytecodeNarrow
import BeamcProofs.Top.LiftHopF0Stops

/-! # The F5 bit instructions are continuing sites (F5)

* `bit_family_sites`: from a clean entry, every state whose fetched source instruction is a UTF read or
  skip (138–143) or a float read (118) and takes a continuing step is a continuing site. These are part of
  the family `binary`, so this is not `FamilySites .binary`.
* `init_writable_sites`: the same for a placed `bs_init_writable` (133). Its source instruction is a
  `move` of an empty bitstring, which a `move` (64) can also lower to, so the statement names the placed
  opcode.

`bit_family_sites` asks for a `BitProgram` and a clean entry; `init_writable_sites` asks for neither, only
for the placement and the same process on both sides. The shared placement facts are theorems
(`PlacementFacts`).
`bit_family_stops` is the stop case of the reads; `bs_init_writable` never ends a run.
-/

namespace BeamcProofs.Top.LiftBitFamilySites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftCleanEntry
open BeamcProofs.Top.LiftBitReadDecode
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard

set_option maxHeartbeats 2000000

/-- The bit reads of F5. -/
def BitPrim : Prim → Prop
  | .bsGetUtf .. | .bsGetFloat .. => True
  | _ => False

def BitInstr : FullBeam.Instr → Prop
  | .exec op _ _ _ => BitPrim op
  | _ => False

/-- A source instruction that runs an F5 bit read. -/
def BitSource : LiftGuard.SourceInstruction → Prop
  | .reference i => BitInstr i
  | _ => False

/-- An F5 bit read is the image of itself. -/
theorem image_bit {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {first instruction : LiftGuard.SourceInstruction} (image : SourceImage real point first instruction)
    (bit : BitSource instruction) : ∃ f, first = .reference f ∧ BitInstr f ∧ instruction = .reference f := by
  unfold SourceImage at image
  cases first with
  | reference i =>
    cases i with
    | exec op a w fl =>
      cases op
      case makeFun f =>
        exfalso
        simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
        cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) with
        | none =>
          rw [h] at image
          subst image
          exact bit
        | some mapped =>
          rw [h] at image
          subst image
          cases f <;> simp only [LiftSourceNames.canonicalPrimitive, Option.map_eq_some_iff,
            Option.some.injEq] at h
          all_goals first
            | (subst h; exact bit)
            | (obtain ⟨_, _, rfl⟩ := h; exact bit)
      all_goals
        subst image
        first
          | exact ⟨_, rfl, bit, rfl⟩
          | exact False.elim bit
    | callFun fn args mode =>
      exfalso
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      subst image
      unfold LiftIndirect.foldInstruction at bit
      split at bit
      · split at bit <;> exact bit
      · exact bit
    | _ => subst image; exact False.elim bit
  | _ => subst image; exact False.elim bit

/-- The opcodes whose lowering starts with an F5 bit read. -/
theorem bit_opcode {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {f : FullBeam.Instr}
    {l : List FullBeam.Instr} (low : Frontend.lowerInstruction ctx pc ins = some (f :: l)) (bit : BitInstr f) :
    ins.opcode.val = 118 ∨ ∃ get kind, ins.opcode.val = utfOpcode get kind := by
  have origin := LiftOpcodeOrigin.lowered_origin low (first := f) rfl
  have range : ins.opcode.val = 118 ∨ (138 ≤ ins.opcode.val ∧ ins.opcode.val ≤ 143) := by
    cases f with
    | exec op _ _ _ => cases op <;> first | exact False.elim bit | exact origin
    | _ => exact False.elim bit
  rcases range with is118 | ⟨lo, hi⟩
  · exact .inl is118
  · right
    have six : ins.opcode.val = 138 ∨ ins.opcode.val = 139 ∨ ins.opcode.val = 140 ∨ ins.opcode.val = 141 ∨
        ins.opcode.val = 142 ∨ ins.opcode.val = 143 := by omega
    rcases six with h | h | h | h | h | h
    · exact ⟨true, .utf8, h⟩
    · exact ⟨false, .utf8, h⟩
    · exact ⟨true, .utf16, h⟩
    · exact ⟨false, .utf16, h⟩
    · exact ⟨true, .utf32, h⟩
    · exact ⟨false, .utf32, h⟩

/-- What `bit_family_sites` needs of the program: its size and literals (`PlainBytecode`), and that no
failure label names a `try` landing (`LABEL-NOT-TRY`). -/
structure BitProgram {core : ssa.SsaProgram} [ProgOf core] (real : RealLift core) : Prop
    extends PlainBytecode real.beam where
  /-- No failure label names a `try` landing (`module_labels_not_try`). -/
  tries : LabelNotTryBlock.TryLabels real.beam

/-- An accepted program meets every condition (`check_narrow`; none of its parts used here looks at an
opcode, but it still refuses the F5 opcodes today). -/
theorem bitProgram_of_narrow {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ())) : BitProgram real where
  toPlainBytecode := plain_of_narrow narrow
  tries := LabelNotTryBlock.tryLabels_of_narrow narrow

/-- **The outcome of the F5 bit reads**: on a `BitProgram`, from a clean entry, at every reachable agreeing pair
whose source instruction is one of them and is not stuck, it continues or raises (`ExecOutcome`). -/
def BitOutcomes : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World),
    Setting runtime core real lifted folded → BitProgram real → CleanEntry entry →
    ∀ (s t : State World) (instruction : LiftGuard.SourceInstruction),
      Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
      folded.fetch s.frame.point = some instruction →
      BitSource instruction →
      StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s ≠ .stuck →
      ExecOutcome runtime folded lifted core s t

/-- The F5 bit reads continue or raise, given only `CaughtInv` (works under both deterministic
`Reachable` and `Sync`-closed `ReachableSync`). -/
theorem bit_family_outcomes_inv {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (setting : Setting runtime core real lifted folded) (fits : BitProgram real)
    (s t : State World) (instruction : LiftGuard.SourceInstruction)
    (inv : LiftCaughtAtHead.CaughtInv folded s)
    (fetched : folded.fetch s.frame.point = some instruction)
    (bit : BitSource instruction)
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ExecOutcome runtime folded lifted core s t := by
  obtain ⟨op, a, w, fl, rfl, notPiece, binary⟩ : ∃ op a w fl, instruction = .reference (.exec op a w fl) ∧
      ¬ MatchPiecePrim op ∧ primFamily op = .binary := by
    cases instruction with
    | reference i =>
      cases i with
      | exec op a w fl =>
        refine ⟨op, a, w, fl, rfl, ?_, ?_⟩ <;> cases op <;> first
          | exact False.elim bit
          | exact fun h => h
          | rfl
      | _ => exact False.elim bit
    | _ => exact False.elim bit
  have family : instrFamily (.reference (.exec op a w fl)) = .binary := binary
  obtain ⟨-, active⟩ :=
    placed_at_other_exec placementPieces setting inv agree fetched notPiece
  rcases active with placed | label
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    have below := registersBelow runtime core real lifted folded s t ins setting site stop stopAt within found
    obtain ⟨inModule, xNarrow, -⟩ := placed_layout setting fits.toPlainBytecode site
    have linked := placed_immediates setting site
    obtain ⟨f, rfl, bitF, same⟩ := image_bit image bit
    obtain rfl := LiftGuard.SourceInstruction.reference.inj same
    obtain ⟨l, low, rfl⟩ := float_lowered lowered
    have nextOf : l = [] → site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) := fun single =>
      inBlock runtime core real lifted folded s t ins (.reference (.exec op a w fl)) setting site found
        (by subst single; simpa using lowered)
    have opcode := bit_opcode low bitF
    have others : ins.opcode.val ≠ 104 ∧ ins.opcode.val ≠ 61 := by
      rcases opcode with is118 | ⟨get, kind, isUtf⟩
      · omega
      · rw [isUtf]; cases get <;> cases kind <;> decide
    have notTry : ∀ label : U32, ins.args.val[0]? = some (.Label label) → label ≠ 0#u32 → LabelNotTry site label :=
      fun label first _ => LabelNotTryBlock.site_label_not_try setting fits.codeFits fits.tries site found others.1
        others.2 (List.mem_of_getElem? first)
    rcases opcode with is118 | ⟨get, kind, isUtf⟩
    · exact LiftBitFloatSite.get_float_decoded setting fits.codeFits site linked stopAt within found is118 below
        xNarrow (DecoderFacts.decoded_unit real inModule (List.mem_of_getElem? found) is118) notTry low fetched nextOf agree.process moves
    · cases get with
      | true =>
        exact LiftBitReadSites.get_utf_decoded setting fits.codeFits site linked stopAt within found kind isUtf below
          xNarrow notTry low fetched nextOf agree.process moves
      | false =>
        exact LiftBitReadSites.skip_utf_decoded setting fits.codeFits site linked stopAt within found kind isUtf below
          notTry low fetched nextOf agree.process moves
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily

/-- The F5 bit reads continue or raise, on both sides alike. -/
theorem bit_family_outcomes : BitOutcomes :=
  fun runtime core _ real lifted folded entry setting fits clean s t instruction reached fetched bit agree moves =>
    bit_family_outcomes_inv runtime core real lifted folded setting fits s t instruction
      (caughtInv_reachable setting clean reached) fetched bit agree moves

/-- **The statement for the F5 bit reads**, from a clean entry of a `BitProgram`. -/
def BitSites : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World),
    Setting runtime core real lifted folded → BitProgram real → CleanEntry entry →
    ∀ (s t s' : State World) (events : Trace) (instruction : LiftGuard.SourceInstruction),
      Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
      folded.fetch s.frame.point = some instruction →
      BitSource instruction →
      StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, ContinuingSite runtime folded lifted core s t width

/-- **The F5 bit reads are continuing sites**, given only `CaughtInv`. -/
theorem bit_family_sites_inv {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (setting : Setting runtime core real lifted folded) (fits : BitProgram real)
    (s t s' : State World) (events : Trace) (instruction : LiftGuard.SourceInstruction)
    (inv : LiftCaughtAtHead.CaughtInv folded s)
    (fetched : folded.fetch s.frame.point = some instruction) (source : BitSource instruction)
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width :=
  (bit_family_outcomes_inv runtime core real lifted folded setting fits s t instruction inv fetched source agree
    (ne_stuck_of_next moves)).continuing

/-- **The F5 bit reads that end the run are stop sites**, given only `CaughtInv` and
`sourceStep s ≠ .stuck`. -/
theorem bit_family_stops_inv {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (setting : Setting runtime core real lifted folded) (fits : BitProgram real)
    (s t : State World) (instruction : LiftGuard.SourceInstruction)
    (inv : LiftCaughtAtHead.CaughtInv folded s)
    (fetched : folded.fetch s.frame.point = some instruction) (source : BitSource instruction)
    (agree : StatesAgree core lifted s t)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) :=
  (bit_family_outcomes_inv runtime core real lifted folded setting fits s t instruction inv fetched source agree
    notStuck).stop agree noNext

/-- **The F5 bit reads are continuing sites** (C3). -/
theorem bit_family_sites : BitSites := by
  intro World runtime core _ real lifted folded entry setting fits clean s t s' events instruction reached
    fetched source agree moves
  exact (bit_family_outcomes runtime core real lifted folded entry setting fits clean s t instruction reached fetched source agree
    (ne_stuck_of_next moves)).continuing

/-- **The F5 bit reads that end the run are stop sites** (G5): from a safe clean entry, the
`stops` clause of `LiftReverse.Coverage` at these instructions. -/
theorem bit_family_stops {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World)
    (setting : Setting runtime core real lifted folded) (fits : BitProgram real)
    (clean : CleanEntry entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (s t : State World) (instruction : LiftGuard.SourceInstruction)
    (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (fetched : folded.fetch s.frame.point = some instruction) (source : BitSource instruction)
    (agree : StatesAgree core lifted s t)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) :=
  (bit_family_outcomes runtime core real lifted folded entry setting fits clean s t instruction reached fetched source agree
    (LiftCleanEntry.resumed_not_stuck safe reached)).stop agree noNext

/-- A placed `bs_init_writable` continues. -/
theorem init_writable_outcome
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 133) (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ExecOutcome runtime folded lifted core s t := by
  obtain ⟨ins', pieces, insAt, lowered, _, each⟩ := placementPieces runtime core real lifted folded s t setting site
  obtain rfl := Option.some.inj (found.symm.trans insAt)
  obtain ⟨f, l, low, rfl⟩ : ∃ f l, Frontend.lowerInstruction site.context s.frame.point.pc ins = some (f :: l) ∧
      pieces = .reference f :: l.map .reference := by
    unfold LiftGuard.lowerSource at lowered
    split at lowered
    · rename_i l hl
      obtain ⟨-, rfl⟩ := lower_init_writable op hl
      exact ⟨_, [], hl, (Option.some.inj lowered).symm⟩
    · rename_i refused
      exfalso
      simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, LiftGuard.decodeData, LiftGuard.decodeSelect,
        LiftGuard.decodeRaise, LiftGuard.decodeTrim, op] at lowered
  obtain ⟨-, e⟩ := lower_init_writable op low
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  obtain ⟨instruction, fetched, image⟩ := each 0 _ rfl
  obtain rfl : instruction = .reference (.exec .move [.lit (.bitstring ⟨[]⟩)] [0] none) := image
  obtain ⟨stop, stopAt, within⟩ := placementInsideAll runtime core real lifted folded s t _ setting site fetched (by decide)
  exact LiftBitInitSite.init_writable_decoded setting site stopAt within found op low fetched
    (fun _ => inBlock runtime core real lifted folded s t ins _ setting site found lowered) process

/-- **A placed `bs_init_writable` is a continuing site**; it never ends a run. -/
theorem init_writable_sites
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 133) (process : { s.process with reds := 0 } = { t.process with reds := 0 }) :
    ∃ width, ContinuingSite runtime folded lifted core s t width :=
  (init_writable_outcome setting site found op process).continuing

end BeamcProofs.Top.LiftBitFamilySites
