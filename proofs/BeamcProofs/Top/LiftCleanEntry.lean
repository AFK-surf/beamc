import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.CaughtAtHeadReal
import BeamcProofs.Top.LiftHop.BsMatchSites
import BeamcProofs.Top.LayoutNarrowY
import BeamcProofs.Top.DecoderFacts
import BeamcProofs.Top.LiftLiteralSite
import BeamcProofs.Top.NarrowRegisters
import BeamcProofs.Refine.SyncCommutes

/-! # Placement at a primitive, from a clean entry (shared by the G4 families)

A family statement could take any agreeing entry pair. Such a pair may already carry a caught exception, at
handlers whose rows meet (`CaughtLanding`), without a run of the program that raised it. The family statements do not
need such an entry and claim nothing from it. A booted call starts clean (`cleanEntry_initial`), and from a clean
entry "the state is placed" is a theorem (`placed_at_exec`).
-/

namespace BeamcProofs.Top.LiftCleanEntry

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftReadPrefix (ImmediatesLinked)

set_option maxHeartbeats 2000000

variable {World : Type}

/-- An entry state of a booted call: no handler, nothing caught, no caller (`State.initial`). -/
structure CleanEntry (entry : State World) : Prop where
  handlers : entry.frame.handlers = []
  caught : entry.frame.caught = none
  stack : entry.stack = []

theorem cleanEntry_initial (point : Point) (process : Process World) (args : List FullVal) :
    CleanEntry (State.initial point process args) := ⟨rfl, rfl, rfl⟩

/-- The entry stands where a table of the program names a function: an exported function (a booted call) or a local
fun (a process started at a closure). A clean state can stand anywhere else, and then its registers need not have the
types the lifter found there. -/
def TabledEntry (folded : LiftGuard.SourceProgram) (entry : State World) : Prop :=
  (∃ f a, folded.tables.exports entry.frame.point.modAtom f a = .function entry.frame.point.pc) ∨
    ∃ i e, folded.tables.funs entry.frame.point.modAtom i = some e ∧ e.pc = entry.frame.point.pc

/-- A booted call (`SourceBoot`) starts at an exported function; folding closure tails keeps the exports. -/
theorem tabledEntry_boot {core : ssa.SsaProgram} (real : RealLift core) {modAtom funAtom pc : Nat}
    {process : Process World} {args : List FullVal}
    (exported : real.canonical.tables.exports modAtom funAtom args.length = .function pc) :
    TabledEntry real.folded (State.initial ⟨modAtom, pc⟩ process args) :=
  .inl ⟨funAtom, args.length, exported⟩

/-- A process started at a local fun of the program starts at an entry of the fun table. -/
theorem tabledEntry_local {folded : LiftGuard.SourceProgram} {modAtom index : Nat} {e : LocalFunEntry}
    {process : Process World} {args : List FullVal} (found : folded.tables.funs modAtom index = some e) :
    TabledEntry folded (State.initial ⟨modAtom, e.pc⟩ process args) := .inr ⟨index, e, found, rfl⟩

/-- `CAUGHT-AT-HEAD` holds at a clean entry. -/
theorem CleanEntry.caughtInv {entry : State World} (clean : CleanEntry entry)
    (program : LiftGuard.SourceProgram) : LiftCaughtAtHead.CaughtInv program entry := by
  refine ⟨fun h member => ?_, fun h e caught => ?_, fun k member => ?_⟩
  · rw [clean.handlers] at member; cases member
  · rw [clean.caught] at caught; cases caught
  · rw [clean.stack] at member; cases member

/-! ## Runs across a suspension

`resumeStep` takes a blocked state's next step at once, so a run of it goes on where a `receive` waited. -/

/-- A run across suspensions goes on with a run that has none. -/
theorem resumed_extend {step : State World → TracedStep (State World)} {a b c : State World}
    (first : ProgramSimulation.Reachable (resumeStep step) a b) (rest : ProgramSimulation.Reachable step b c) :
    ProgramSimulation.Reachable (resumeStep step) a c := by
  obtain ⟨trace, run⟩ := rest
  have lifted : ProgramSimulation.Steps (resumeStep step) b trace c := by
    clear first
    induction run with
    | refl => exact .refl _
    | next here _ ih => exact .next (resumeStep_next here) ih
  exact first.extend lifted

/-- A run across suspensions goes on through the next suspension. -/
theorem resumed_blocked {step : State World → TracedStep (State World)} {a b c : State World} {trace : Trace}
    (first : ProgramSimulation.Reachable (resumeStep step) a b) (blocked : step b = .blocked trace c) :
    ProgramSimulation.Reachable (resumeStep step) a c :=
  first.extend (.next (resumeStep_blocked blocked) (.refl c))

/-- A safe start never reaches a stuck state, across suspensions too (`LiftF0Sites.safe_not_stuck` has none). -/
theorem resumed_not_stuck {step : State World → TracedStep (State World)} {entry s : State World}
    (safe : SafeFrom step entry) (reached : ProgramSimulation.Reachable (resumeStep step) entry s) :
    step s ≠ .stuck := by
  obtain ⟨trace, steps⟩ := reached
  have segment : ∃ n, BeamcProofs.Opt.FullPassSound.Segment (resumeStep step) entry n trace s := by
    clear safe
    induction steps with
    | refl => exact ⟨0, .nil _⟩
    | next first _ ih =>
      obtain ⟨n, rest⟩ := ih
      exact ⟨n + 1, .cons first rest⟩
  obtain ⟨n, segment⟩ := segment
  exact safe n trace s segment

/-- `CAUGHT-AT-HEAD` is kept by every source run, across suspensions too. -/
theorem caughtInv_of_steps {runtime : Runtime World} {program : LiftGuard.SourceProgram}
    (pushes : LiftCaughtAtHead.PushesHeaded program) {s t : State World} {trace : Trace}
    (run : ProgramSimulation.Steps (resumeStep (LiftGuard.sourceStep runtime program)) s trace t) :
    LiftCaughtAtHead.CaughtInv program s → LiftCaughtAtHead.CaughtInv program t := by
  induction run with
  | refl => exact fun inv => inv
  | next step _ ih =>
    intro inv
    have result := LiftCaughtAtHead.step_inv runtime pushes _ inv
    rcases resumeStep_cases step with ⟨_, _, same, raw | raw⟩ | ⟨_, _, same, _⟩ | ⟨same, _⟩
    · cases same
      rw [raw] at result
      exact ih result
    · cases same
      rw [raw] at result
      exact ih result
    · cases same
    · cases same

/-- Reachability under `step` extended with silent `drainState` transitions (`world`/`mailbox` only).
Both deterministic `Reachable` and `Sync`-closed `ReachableSync` embed directly, without threading
`commutes`/`drainPrefix` through the `Lift*` family hierarchy. -/
inductive ReachableDrain {World : Type} (step : BeamcProofs.Opt.FullPassSound.StepFn (State World))
    (entry : State World) : State World → Prop where
  | refl : ReachableDrain step entry entry
  | step {s s' : State World} {tr : Trace} :
      ReachableDrain step entry s → step s = .next tr s' → ReachableDrain step entry s'
  | drain {s : State World} {pending : List (Bool × FullVal)} {w' : World} :
      ReachableDrain step entry s → ReachableDrain step entry (BeamcProofs.Top.drainState s pending w')

/-- Deterministic `Reachable` embeds directly into `ReachableDrain`. -/
theorem reachableDrain_of_reachable {step : BeamcProofs.Opt.FullPassSound.StepFn (State World)}
    {entry s : State World} (reached : ProgramSimulation.Reachable step entry s) :
    ReachableDrain step entry s := by
  obtain ⟨_, run⟩ := reached
  have go : ∀ {a b : State World} {tr : Trace},
      ReachableDrain step entry a → ProgramSimulation.Steps step a tr b →
      ReachableDrain step entry b := by
    intro a b tr ha hs
    induction hs with
    | refl => exact ha
    | next hd _ ih => exact ih (.step ha hd)
  exact go .refl run

/-- From a clean entry of a real program's folded source, every `ReachableDrain` state keeps
`CAUGHT-AT-HEAD`. -/
theorem caughtInv_reachableDrain
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {entry s : State World} (clean : CleanEntry entry)
    (reached : ReachableDrain (resumeStep (LiftGuard.sourceStep runtime folded)) entry s) :
    LiftCaughtAtHead.CaughtInv folded s := by
  have pushes : LiftCaughtAtHead.PushesHeaded folded := by
    rw [setting.fold]
    exact pushesHeaded_real real
  induction reached with
  | refl => exact clean.caughtInv folded
  | @step x y tr _ hstep ih =>
    have result := LiftCaughtAtHead.step_inv runtime pushes x ih
    rcases resumeStep_cases hstep with ⟨_, _, same, raw | raw⟩ | ⟨_, _, same, _⟩ | ⟨same, _⟩
    · cases same; rw [raw] at result; exact result
    · cases same; rw [raw] at result; exact result
    · cases same
    · cases same
  | @drain x pending w' _ ih =>
    exact ⟨ih.1, ih.2, ih.3⟩

/-- From a clean entry of a real program's folded source, every reachable state keeps `CAUGHT-AT-HEAD`. -/
theorem caughtInv_reachable
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {entry s : State World} (clean : CleanEntry entry)
    (reached : ProgramSimulation.Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s) :
    LiftCaughtAtHead.CaughtInv folded s := by
  have pushes : LiftCaughtAtHead.PushesHeaded folded := by
    rw [setting.fold]
    exact pushesHeaded_real real
  obtain ⟨_, run⟩ := reached
  exact caughtInv_of_steps pushes run (clean.caughtInv folded)

/-- The primitives a `bs_match` command lowers to. The other `binary` primitives (UTF and float reads,
the whole-tail read, construction) are instructions of their own. -/
def MatchPiecePrim : Prim → Prop
  | .bsEnsure .. | .bsGetBinary .. | .bsGetInteger .. | .bsSkip .. | .bsGetTail | .bsMatchBits .. => True
  | _ => False

theorem MatchPiecePrim.binary {op : Prim} (piece : MatchPiecePrim op) : primFamily op = .binary := by
  cases op <;> first | rfl | exact False.elim piece

open private MatchCommand MatchCommand.ensure MatchCommand.get MatchCommand.skip MatchCommand.tail
  MatchCommand.equal lowerMatchCommand from BeamcProofs.Frontend.DecodeInstructions in
/-- Every `bs_match` command lowers to a match-piece primitive. -/
theorem bsMatchPiece_binary {ctx : Frontend.Context} {fail : Option Nat} {c : Frontend.BsMatchCommand}
    {lowered : FullBeam.Instr} (run : Frontend.bsMatchPiece ctx fail c = some lowered) :
    ∃ op args dsts fail', lowered = .exec op args dsts fail' ∧ MatchPiecePrim op := by
  unfold Frontend.bsMatchPiece at run
  cases c <;> simp only [lowerMatchCommand, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at run
  all_goals first
    | (obtain rfl := run; exact ⟨_, _, _, _, rfl, trivial⟩)
    | (obtain ⟨_, _, _, _, rfl⟩ := run; exact ⟨_, _, _, _, rfl, trivial⟩)
    | (obtain ⟨_, _, _, _, _, _, rfl⟩ := run; exact ⟨_, _, _, _, rfl, by split <;> trivial⟩)
    | (obtain ⟨_, _, rfl⟩ := run; exact ⟨_, _, _, _, rfl, trivial⟩)

/-- The source image of a `binary` primitive is itself. -/
theorem image_binary {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {op : Prim} {a : List FullBeam.Src} {w : List Nat} {fl : Option Nat} {instruction : LiftGuard.SourceInstruction}
    (binary : primFamily op = .binary)
    (image : SourceImage real point (.reference (.exec op a w fl)) instruction) :
    instruction = .reference (.exec op a w fl) := by
  unfold SourceImage at image
  cases op <;> first
    | exact image
    | (cases binary; done)

/-- **An agreeing pair where nothing is caught is a frame placement, a pending block label or a later piece of a
`bs_match`**, unless its instruction is a `jump`: the later piece of `loop_rec_end` is one. -/
theorem uncaught_placed_or_piece (piecesDecode : PlacementPieces)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : State World}
    (uncaught : s.frame.caught = none) (agree : StatesAgree core lifted s t)
    {instruction : LiftGuard.SourceInstruction}
    (fetched : folded.fetch s.frame.point = some instruction)
    (notJump : ∀ pc, instruction ≠ .reference (.jump pc)) :
    FrameSite core s.frame t.frame ∨ PendingBlockLabel core s.frame t.frame ∨
      (Nonempty (MatchPiecePlacement core s.frame t.frame) ∧ ∃ op a w fl,
        instruction = .reference (.exec op a w fl) ∧ MatchPiecePrim op) := by
  rcases agree.active with placed | landing | label | pieces
  · exact .inl placed
  · obtain ⟨_, _, _, caughtAt, _⟩ := landing.1
    rw [uncaught] at caughtAt
    cases caughtAt
  · exact .inr (.inl label)
  · refine .inr (.inr ?_)
    rcases pieces with @⟨sourceStart, targetStart, bytecode, label, jumpTo, site, found, opcode, args,
      target, sourceEq, _⟩ | piece
    · exfalso
      obtain ⟨ins, lowered, insAt, lowerRun, _, each⟩ :=
        piecesDecode runtime core real lifted folded ⟨sourceStart, s.stack, s.process⟩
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
      exact notJump jumpTo image
    · obtain ⟨fail, c, _, lowered, other, _, _, lowerRun, fetchedPiece, image⟩ :=
        piece.source_command piecesDecode setting
      obtain rfl := Option.some.inj (fetched.symm.trans fetchedPiece)
      obtain ⟨op', _, _, _, rfl, matchPiece⟩ := bsMatchPiece_binary lowerRun
      exact ⟨⟨piece⟩, op', _, _, _, image_binary matchPiece.binary image, matchPiece⟩

/-- **A reachable agreeing pair is a frame placement, a pending block label or a later piece of a `bs_match`**,
and nothing is caught there, unless its instruction is a `jump`, a `try_case` or a `catch_end`.
`CAUGHT-AT-HEAD` rules out a handler landing; the later piece of `loop_rec_end` is a `jump`. -/
theorem placed_or_piece (piecesDecode : PlacementPieces)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : State World}
    (inv : LiftCaughtAtHead.CaughtInv folded s) (agree : StatesAgree core lifted s t)
    {instruction : LiftGuard.SourceInstruction}
    (fetched : folded.fetch s.frame.point = some instruction)
    (notJump : ∀ pc, instruction ≠ .reference (.jump pc))
    (notLanding : ∀ slot, instruction ≠ .reference (.tryCase slot) ∧
      instruction ≠ .reference (.catchEnd slot)) :
    s.frame.caught = none ∧ (FrameSite core s.frame t.frame ∨ PendingBlockLabel core s.frame t.frame ∨
      (Nonempty (MatchPiecePlacement core s.frame t.frame) ∧ ∃ op a w fl,
        instruction = .reference (.exec op a w fl) ∧ MatchPiecePrim op)) := by
  have uncaught : s.frame.caught = none :=
    LiftCaughtAtHead.uncaught_of_fetch inv fetched notJump notLanding
  exact ⟨uncaught, uncaught_placed_or_piece piecesDecode setting uncaught agree fetched notJump⟩

/-- **A reachable agreeing pair at a primitive that no `bs_match` command lowers to is a frame
placement or a pending block label**, and nothing is caught there (`placed_or_piece`). -/
theorem placed_at_other_exec (piecesDecode : PlacementPieces)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : State World}
    (inv : LiftCaughtAtHead.CaughtInv folded s) (agree : StatesAgree core lifted s t)
    {op : Prim} {a : List FullBeam.Src} {w : List Nat} {fl : Option Nat}
    (fetched : folded.fetch s.frame.point = some (.reference (.exec op a w fl)))
    (notPiece : ¬ MatchPiecePrim op) :
    s.frame.caught = none ∧ (FrameSite core s.frame t.frame ∨ PendingBlockLabel core s.frame t.frame) := by
  obtain ⟨uncaught, placed | label | ⟨-, op', _, _, _, same, piece⟩⟩ :=
    placed_or_piece piecesDecode setting inv agree fetched (fun _ same => by cases same)
      (fun _ => ⟨fun same => (by cases same), fun same => (by cases same)⟩)
  · exact ⟨uncaught, .inl placed⟩
  · exact ⟨uncaught, .inr label⟩
  · cases same
    exact absurd piece notPiece

/-- `placed_at_other_exec` outside the `binary` family. -/
theorem placed_at_exec (piecesDecode : PlacementPieces)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : State World}
    (inv : LiftCaughtAtHead.CaughtInv folded s) (agree : StatesAgree core lifted s t)
    {op : Prim} {a : List FullBeam.Src} {w : List Nat} {fl : Option Nat}
    (fetched : folded.fetch s.frame.point = some (.reference (.exec op a w fl)))
    (notBinary : primFamily op ≠ .binary) :
    s.frame.caught = none ∧ (FrameSite core s.frame t.frame ∨ PendingBlockLabel core s.frame t.frame) :=
  placed_at_other_exec piecesDecode setting inv agree fetched fun piece => notBinary piece.binary

/-! ## The program's side conditions, read off its bytecode -/

/-- What the placement facts need of the program: its size. The rest is given by the
decoder (`DecoderFacts`: registers, implicit X counts, frames). -/
structure PlainBytecode (prog : BeamcCore.Lift.beam.BeamProgram) : Prop where
  /-- At most `u32::MAX` modules, each with at most `u32::MAX` instructions. -/
  modulesFit : prog.modules.val.length ≤ 2 ^ 32 - 1
  codeFits : ∀ m ∈ prog.modules.val, m.code.val.length ≤ U32.max

/-- The immediates of a placed function are linked. -/
theorem placed_immediates
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t : Frame} (site : FramePlacement core s t) :
    ImmediatesLinked core site.context site.lifted.input site.lifted.emitted :=
  ⟨fun _ _ mapped => LiftAtomSite.placement_atoms setting site mapped,
    fun _ _ _ mapped resolved => LiftLiteralSite.placement_literals setting site mapped resolved,
    site.lifted.pushed⟩

/-- The register areas of a placed function are inside the register files. -/
theorem placed_layout
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    {s t : Frame} (site : FramePlacement core s t) :
    site.lifted.input.m ∈ real.beam.modules.val ∧
      site.state.lay.nx.val ≤ 1024 ∧ site.state.lay.ny.val ≤ 1025 := by
  obtain ⟨plan, info, prepared, infoMem, atM, -, readyFi⟩ := site.lifted.origin _ setting.prog
  have inModule := List.mem_of_getElem? atM
  obtain ⟨mi, m', rows, f, hf, atM', moduleIs, scanned, startIs, infoIs, -, -, localName, operands⟩ :=
    LiftFuncRows.prepared_rows prepared info infoMem
  have few := fits.modulesFit
  have miSmall : mi < real.beam.modules.val.length := (List.getElem?_eq_some_iff.mp atM').1
  have sameIndex : info.module.val = mi := by rw [moduleIs]; exact Nat.mod_eq_of_lt (by omega)
  rw [sameIndex] at atM
  obtain rfl := Option.some.inj (atM'.symm.trans atM)
  have marker := LiftScan.scanned_function_marker scanned (List.getElem_mem hf)
  rw [← infoIs] at marker
  have opcode : ∃ ins, site.lifted.input.m.code.val[info.info_idx.val]? = some ins ∧
      ins.opcode = beamc_core.beam.opcodes.OP_FUNC_INFO := by
    unfold LiftScan.opcodeAt at marker
    cases hc : site.lifted.input.m.code.val[info.info_idx.val]? with
    | none => rw [hc] at marker; cases marker
    | some ins => rw [hc] at marker; exact ⟨ins, rfl, Option.some.inj marker⟩
  have arity := NarrowRegisters.arity_le_of_implicit operands opcode fun _ member =>
    DecoderFacts.decoded_implicit real inModule member
  refine ⟨inModule, LayoutNarrow.placement_nx_le site (by rw [readyFi]; exact arity) ?_, ?_⟩
  · intro _ ins _ _ atJ
    have member := List.mem_of_getElem? atJ
    exact ⟨fun a arg => (DecoderFacts.decoded_keeps real inModule member a arg).1,
      DecoderFacts.decoded_implicit real inModule member⟩
  · have := LayoutNarrow.placement_ny_le site fun _ ins atJ =>
      ⟨fun a arg => (DecoderFacts.decoded_keeps real inModule (List.mem_of_getElem? atJ) a arg).2,
        DecoderFacts.decoded_alloc real inModule (List.mem_of_getElem? atJ)⟩
    omega

end BeamcProofs.Top.LiftCleanEntry
