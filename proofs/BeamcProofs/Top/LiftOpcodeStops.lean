import BeamcProofs.Top.LiftOpcodeSites
import BeamcProofs.Top.LiftStopOfSite
import BeamcProofs.Top.LiftHopF0Closed
import BeamcProofs.Top.LiftHopF0Stops

/-! # The end of a run by opcode and by family (G5)

`FamilyStops fam` is the `stops` part of the coverage for one family, and `OpcodeStops fam op` for one opcode.
An opcode whose site is proved for every step that is not stuck (`LiftOpcodeSites.OpcodeRuns`) has both parts:
`OpcodeRuns.sites` and `OpcodeRuns.stops`, the second by `ContinuingSite.exec_stop`.
-/

namespace BeamcProofs.Top.LiftOpcodeStops

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCleanEntry (CleanEntry TabledEntry caughtInv_reachable placed_immediates resumed_extend)
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftOpcodeOrigin (InstrOrigin Origin lowered_origin)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

set_option maxHeartbeats 2000000

/-! ## The obligations -/

/-- **The G5 obligation of one family**: under the premises of `FamilySites`, a reachable state whose source
instruction is in the family and which has no continuing step is a stop site. A state that waits in a `receive` has
no continuing step either; that the two sides still agree once it resumes is not said here. -/
def FamilyStops (fam : Family) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry linkedEntry : State World),
    Setting runtime core real lifted folded → ProgramShape real.beam →
    LiftVisibleExports.BifFirstExactN real.link real.link.names → CleanEntry entry → TabledEntry folded entry →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    StatesAgree core lifted entry linkedEntry →
    ∀ (s t : State World) (instruction : LiftGuard.SourceInstruction),
      Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
      Reachable (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry t →
      folded.fetch s.frame.point = some instruction →
      instrFamily instruction = fam →
      StatesAgree core lifted s t →
      (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)

/-- `FamilyStops` generalized to `LiftCleanEntry.ReachableDrain` + `sourceStep s ≠ .stuck`
(works under both deterministic `Reachable` and `Sync`-closed `ReachableSync`). -/
def FamilyStopsDrain (fam : Family) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry linkedEntry : State World),
    Setting runtime core real lifted folded → ProgramShape real.beam →
    LiftVisibleExports.BifFirstExactN real.link real.link.names → CleanEntry entry → TabledEntry folded entry →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    StatesAgree core lifted entry linkedEntry →
    ∀ (s t : State World) (instruction : LiftGuard.SourceInstruction),
      LiftCleanEntry.ReachableDrain (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
      LiftCleanEntry.ReachableDrain (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry t →
      LiftGuard.sourceStep runtime folded s ≠ .stuck →
      folded.fetch s.frame.point = some instruction →
      instrFamily instruction = fam →
      StatesAgree core lifted s t →
      (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)

/-- **The G5 obligation of opcode `op` in family `fam`** (as `LiftOpcodeSites.OpcodeSites`). -/
def OpcodeStops (fam : Family) (op : Nat) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry s t : State World)
    (instruction : LiftGuard.SourceInstruction),
    PlacedAt runtime core real lifted folded entry s t op instruction →
    instrFamily instruction = fam →
    (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)

/-! ## The later pieces of a lowering -/

/-- **The later piece of a multi-piece lowering, where an `exec` ends the run**: a `bs_match` piece
(`MatchPiecePlacement.stops`). The later piece of `loop_rec_end` is a `jump`. -/
theorem pending_stop_inv {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {s t : State World} (setting : Setting runtime core real lifted folded) (_shape : ProgramShape real.beam)
    (inv : LiftCaughtAtHead.CaughtInv folded s)
    (agree : StatesAgree core lifted s t) {op : Prim} {a : List FullBeam.Src} {w : List Nat} {fl : Option Nat}
    (fetched : folded.fetch s.frame.point = some (.reference (.exec op a w fl)))
    {tr : Trace} {final : Final} (ends : LiftGuard.sourceStep runtime folded s = .done tr final)
    (pending : PendingPieces core s.frame t.frame) : LiftReverse.StopSite runtime lifted t (.done tr final) := by
  rcases pending with @⟨sourceStart, targetStart, bytecode, label, jumpTo, site, found, opcode, args,
    target, sourceEq, _⟩ | piece
  · exfalso
    obtain ⟨ins, lowered, insAt, lowerRun, _, each⟩ :=
      placementPieces runtime core real lifted folded ⟨sourceStart, s.stack, s.process⟩
        ⟨targetStart, t.stack, t.process⟩ setting site
    rw [found] at insAt
    obtain rfl := Option.some.inj insAt
    have lowering : LiftGuard.lowerSource site.context sourceStart.point.pc bytecode =
        some [.reference (.exec .recvNext [] []), .reference (.jump jumpTo)] := by
      unfold LiftGuard.lowerSource
      rw [Frontend.lower_loop_rec_end _ _ _ label (by rw [opcode]; rfl) args, target]
      rfl
    obtain rfl := Option.some.inj (lowerRun.symm.trans lowering)
    obtain ⟨other, fetchedNext, image⟩ := each 1 (.reference (.jump jumpTo)) rfl
    rw [sourceEq] at fetched
    obtain rfl := Option.some.inj (fetched.symm.trans fetchedNext)
    have wrong : LiftGuard.SourceInstruction.reference (.exec op a w fl) = .reference (.jump jumpTo) := image
    cases wrong
  · exact piece.stops placementPieces placementInsideAll uniqueIds placementFits registersBelow setting agree
      (placed_immediates setting piece.site) inv ends

theorem pending_stop {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry s t : State World} (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (clean : CleanEntry entry) (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (agree : StatesAgree core lifted s t) {op : Prim} {a : List FullBeam.Src} {w : List Nat} {fl : Option Nat}
    (fetched : folded.fetch s.frame.point = some (.reference (.exec op a w fl)))
    {tr : Trace} {final : Final} (ends : LiftGuard.sourceStep runtime folded s = .done tr final)
    (pending : PendingPieces core s.frame t.frame) : LiftReverse.StopSite runtime lifted t (.done tr final) :=
  pending_stop_inv setting shape (caughtInv_reachable setting clean reached) agree fetched ends pending

/-! ## The end of a run at one opcode -/

/-- The families whose instructions are primitives, type guards and data instructions: of these only a primitive
can end a run. -/
abbrev PrimFamily (fam : Family) : Prop := fam = .arith ∨ fam = .binary ∨ fam = .map ∨ fam = .bif

/-- An instruction of a `PrimFamily` is a primitive, a type guard or a data instruction. -/
theorem primitive_or_quiet {instruction : LiftGuard.SourceInstruction}
    (family : PrimFamily (instrFamily instruction)) :
    (∃ op a w fl, instruction = .reference (.exec op a w fl)) ∨ (∃ g, instruction = .guard g) ∨
      ∃ d, instruction = .data d := by
  cases instruction with
  | reference f =>
    cases f with
    | exec op a w fl => exact .inl ⟨op, a, w, fl, rfl⟩
    | _ => rcases family with h | h | h | h <;> cases h
  | guard g => exact .inr (.inl ⟨g, rfl⟩)
  | data d => exact .inr (.inr ⟨d, rfl⟩)
  | _ => rcases family with h | h | h | h <;> cases h

/-- A type guard continues or is stuck. -/
theorem guard_runs_on {World : Type} (runtime : Runtime World) (s : State World) (guard : LiftGuard.SourceGuard) :
    guard.step runtime s = .stuck ∨ ∃ events s', guard.step runtime s = .next events s' := by
  unfold LiftGuard.SourceGuard.step
  cases guard.subject.read s.frame.regs with
  | none => exact .inl rfl
  | some value =>
    dsimp only
    split
    · split
      · exact .inr ⟨_, _, rfl⟩
      · exact .inr (jump_next runtime s _)
    · exact .inl rfl

/-- A data instruction continues or is stuck. -/
theorem data_runs_on {World : Type} (s : State World) (data : LiftGuard.SourceData) :
    data.step s = .stuck ∨ ∃ events s', data.step s = .next events s' := by
  unfold LiftGuard.SourceData.step
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl rfl

/-- **Where an instruction of a `PrimFamily` has no continuing step, it is a primitive that ends the run.** -/
theorem placed_ends_notStuck {World : Type} {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {s : State World} {instruction : LiftGuard.SourceInstruction}
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck)
    (fetched : folded.fetch s.frame.point = some instruction)
    (family : PrimFamily (instrFamily instruction))
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    ∃ op a w fl tr final, instruction = .reference (.exec op a w fl) ∧
      LiftGuard.sourceStep runtime folded s = .done tr final := by
  rcases primitive_or_quiet family with ⟨op, a, w, fl, rfl⟩ | ⟨g, rfl⟩ | ⟨d, rfl⟩
  · obtain ⟨tr, final, ends⟩ := exec_ends fetched notStuck noNext
    exact ⟨op, a, w, fl, tr, final, rfl, ends⟩
  · exfalso
    have step := LiftGuard.source_fetch_guard runtime folded s fetched
    rcases guard_runs_on runtime s g with stuck | ⟨events, s', next⟩
    · exact notStuck (step.trans stuck)
    · exact noNext events s' (step.trans next)
  · exfalso
    have step := LiftGuard.source_fetch_data runtime folded s fetched
    rcases data_runs_on s d with stuck | ⟨events, s', next⟩
    · exact notStuck (step.trans stuck)
    · exact noNext events s' (step.trans next)

theorem placed_ends {World : Type} {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {entry s : State World} {instruction : LiftGuard.SourceInstruction}
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (fetched : folded.fetch s.frame.point = some instruction)
    (family : PrimFamily (instrFamily instruction))
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    ∃ op a w fl tr final, instruction = .reference (.exec op a w fl) ∧
      LiftGuard.sourceStep runtime folded s = .done tr final :=
  placed_ends_notStuck (LiftCleanEntry.resumed_not_stuck safe reached) fetched family noNext

/-- **An opcode whose site holds for every step that is not stuck stops as its source does.** -/
theorem _root_.BeamcProofs.Top.LiftOpcodeSites.OpcodeRuns.stops {fam : Family} {op : Nat}
    (runs : OpcodeRuns fam op) (known : PrimFamily fam) : OpcodeStops fam op := by
  intro World runtime core _ real lifted folded entry s t instruction p family noNext
  have notStuck := p.notStuck
  obtain ⟨width, site⟩ := runs runtime core real lifted folded entry s t instruction p family notStuck
  obtain ⟨prim, a, w, fl, tr, final, rfl, ends⟩ :=
    placed_ends_notStuck notStuck p.fetched (by rw [family]; exact known) noNext
  rw [ends]
  exact site.exec_stop p.agree p.fetched ends
    (pending_stop_inv p.setting p.shape (LiftCleanEntry.caughtInv_reachableDrain p.setting p.clean p.reached)
      p.agree p.fetched ends)

/-! ## The instructions that never raise -/

/-- The primitives of moves, tuples and lists never fail: they return or are stuck. -/
theorem quiet_never_fails {World : Type} (runtime : Runtime World) (module : Nat) (process : Process World)
    {op : Prim} (quiet : op = .move ∨ op = .makeTuple ∨ (∃ index, op = .tupleGet index) ∨ op = .consHead ∨
      op = .consTail) (values : List FullVal) (exc : Exception) (after : Process World) (tr : Trace) :
    op.eval runtime module process values ≠ .failed exc after tr := by
  intro ran
  rcases quiet with rfl | rfl | ⟨index, rfl⟩ | rfl | rfl
  · rcases values with _ | ⟨x, _ | ⟨y, more⟩⟩ <;> simp [Prim.eval] at ran
  · simp [Prim.eval] at ran
  · rcases values with _ | ⟨x, _ | ⟨y, more⟩⟩
    · simp [Prim.eval] at ran
    · cases x with
      | tuple fields => cases selected : fields[index]? <;> simp [Prim.eval, selected] at ran
      | _ => simp [Prim.eval] at ran
    · simp [Prim.eval] at ran
  · rcases values with _ | ⟨x, _ | ⟨y, more⟩⟩
    · simp [Prim.eval] at ran
    · cases x <;> simp [Prim.eval] at ran
    · simp [Prim.eval] at ran
  · rcases values with _ | ⟨x, _ | ⟨y, more⟩⟩
    · simp [Prim.eval] at ran
    · cases x <;> simp [Prim.eval] at ran
    · simp [Prim.eval] at ran

/-- **The moves, the term data, the type guards and the entry of `bs_match` never end a run.** -/
theorem quiet_opcodes {op : Nat}
    (quiet : op = 17 ∨ op = 48 ∨ op = 52 ∨ op = 56 ∨ op = 57 ∨ op = 58 ∨ op = 64 ∨ op = 65 ∨ op = 66 ∨ op = 69 ∨
      op = 133 ∨ op = 162 ∨ op = 163 ∨ op = 164 ∨ op = 169 ∨ op = 182) : OpcodeStops .arith op := by
  intro World runtime core _ real lifted folded entry s t instruction p family noNext
  exfalso
  have opcode := p.opcode
  obtain ⟨prim, a, w, fl, tr, final, rfl, ends⟩ :=
    placed_ends_notStuck p.notStuck p.fetched (.inl family) noNext
  obtain ⟨-, -, values, exc, after, left, -, failed⟩ := exec_exits runtime folded s p.fetched ends
  have silent : prim = .move ∨ prim = .makeTuple ∨ (∃ index, prim = .tupleGet index) ∨ prim = .consHead ∨
      prim = .consTail := by
    rcases arith_lowered p.lowered family with ⟨f, l, same, low, _, _⟩ | ⟨_, same, _⟩ | ⟨_, same, _⟩
    · obtain rfl := LiftGuard.SourceInstruction.reference.inj same
      have origin := lowered_origin low (first := .exec prim a w fl) rfl
      cases prim
      all_goals first
        | exact .inl rfl
        | exact .inr (.inl rfl)
        | exact .inr (.inr (.inl ⟨_, rfl⟩))
        | exact .inr (.inr (.inr (.inl rfl)))
        | exact .inr (.inr (.inr (.inr rfl)))
        | (exfalso; cases family; done)
        | exact False.elim origin
        | (exfalso; simp only [InstrOrigin, Origin] at origin; omega)
    · cases same
    · cases same
  exact quiet_never_fails runtime _ _ silent values exc after left failed

/-! ## The families from their opcodes -/

/-- **`FamilyStops .arith` from its opcodes.** -/
theorem arith_stops_of_opcodes (each : ∀ op ∈ arithOpcodes, OpcodeStops .arith op) : FamilyStops .arith := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ fetched family agree noNext
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched (.inl family) with
    ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · have inside := arith_opcode placed.lowered family
    rw [placed.opcode] at inside
    exact each op inside runtime core real lifted folded entry s t instruction placed family noNext
  · rw [family] at isBinary
    cases isBinary

/-- **`FamilyStops .binary` from its opcodes**; the pieces of `bs_match` stop by `pending_stop`. -/
theorem binary_stops_of_opcodes (each : ∀ op ∈ binaryOpcodes, OpcodeStops .binary op) : FamilyStops .binary := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ fetched family agree noNext
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched (.inr (.inl family)) with
    ⟨op, ⟨placed⟩⟩ | ⟨-, ⟨piece⟩⟩
  · obtain ⟨_, _, _, _, _, inside⟩ := binary_lowered placed.lowered family
    rw [placed.opcode] at inside
    exact each op inside runtime core real lifted folded entry s t instruction placed family noNext
  · obtain ⟨prim, a, w, fl, tr, final, rfl, ends⟩ := placed_ends safe reached fetched (.inr (.inl family)) noNext
    rw [ends]
    exact pending_stop setting shape clean reached agree fetched ends (.matchPiece piece)

/-- **G5 for the `record` family.** -/
theorem record_stops : FamilyStops .record := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape _ clean _ safe _ s t instruction
    reached _ fetched family agree noNext
  exact LiftRecordProgram.record_family_stops runtime core real lifted folded entry setting
    { toPlainBytecode := shape.toPlainBytecode, tabled := shape.tabled, tries := shape.tries } clean safe s t
    instruction reached fetched family agree noNext

/-- **G5 from its families**: the `stops` field of `LiftReverse.CoupledCoverage … e l` (as
`LiftFamilySites.continuing_of_families`, from any pair reached across suspensions). -/
theorem stops_of_families (families : ∀ fam, FamilyStops fam) {World : Type}
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry linkedEntry e l : State World}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) (clean : CleanEntry entry)
    (exported : TabledEntry folded entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (entryAgree : StatesAgree core lifted entry linkedEntry)
    (sourceFrom : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry e)
    (targetFrom : Reachable (resumeStep (LiftSsaExt.step runtime lifted)) linkedEntry l) :
    ∀ s t,
      Reachable (LiftGuard.sourceStep runtime folded) e s →
      Reachable (LiftSsaExt.step runtime lifted) l t →
      StatesAgree core lifted s t →
      (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) := by
  intro s t reached targetReached agree noNext
  cases fetched : folded.fetch s.frame.point with
  | none =>
    exact absurd (LiftF0Sites.stuck_of_fetch_none fetched)
      (LiftCleanEntry.resumed_not_stuck safe (resumed_extend sourceFrom reached))
  | some instruction =>
    exact families (instrFamily instruction) runtime core real lifted folded entry linkedEntry setting shape bifs
      clean exported safe entryAgree s t instruction (resumed_extend sourceFrom reached)
      (resumed_extend targetFrom targetReached) fetched rfl agree noNext

/-- **`FamilyStopsDrain .arith` from its opcodes.** -/
theorem arith_stops_of_opcodes_drain (each : ∀ op ∈ arithOpcodes, OpcodeStops .arith op) :
    FamilyStopsDrain .arith := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ notStuck fetched family agree noNext
  rcases placed_or_piece_drain setting shape bifs clean exported safe reached notStuck agree fetched (.inl family) with
    ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · have inside := arith_opcode placed.lowered family
    rw [placed.opcode] at inside
    exact each op inside runtime core real lifted folded entry s t instruction placed family noNext
  · rw [family] at isBinary
    cases isBinary

/-- **`FamilyStopsDrain .binary` from its opcodes.** -/
theorem binary_stops_of_opcodes_drain (each : ∀ op ∈ binaryOpcodes, OpcodeStops .binary op) :
    FamilyStopsDrain .binary := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ notStuck fetched family agree noNext
  rcases placed_or_piece_drain setting shape bifs clean exported safe reached notStuck agree fetched
      (.inr (.inl family)) with ⟨op, ⟨placed⟩⟩ | ⟨-, ⟨piece⟩⟩
  · obtain ⟨_, _, _, _, _, inside⟩ := binary_lowered placed.lowered family
    rw [placed.opcode] at inside
    exact each op inside runtime core real lifted folded entry s t instruction placed family noNext
  · obtain ⟨prim, a, w, fl, tr, final, rfl, ends⟩ :=
      placed_ends_notStuck notStuck fetched (.inr (.inl family)) noNext
    rw [ends]
    exact pending_stop_inv setting shape (LiftCleanEntry.caughtInv_reachableDrain setting clean reached)
      agree fetched ends (.matchPiece piece)

/-- **G5 for the `record` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem record_stops_drain : FamilyStopsDrain .record := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape _ clean _ _ _ s t instruction
    reached _ notStuck fetched family agree noNext
  exact LiftRecordProgram.record_family_stops_inv runtime core real lifted folded setting
    { toPlainBytecode := shape.toPlainBytecode, tabled := shape.tabled, tries := shape.tries } s t instruction
    (LiftCleanEntry.caughtInv_reachableDrain setting clean reached) fetched family agree notStuck noNext

end BeamcProofs.Top.LiftOpcodeStops
