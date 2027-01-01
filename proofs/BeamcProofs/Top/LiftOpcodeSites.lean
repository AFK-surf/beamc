import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftFamilySites
import BeamcProofs.Top.LiftTupleSetFamily

/-! # The families `arith` and `binary` from their opcodes (G4)

`OpcodeSites fam op` is the obligation of one opcode of a family: a placed instruction with that opcode, whose
source instruction is in the family, is a continuing site. `PlacedAt` is what such a proof may use.
`PieceSites` is the obligation of the later pieces of a `bs_match`, which stand at no placement.

`arith_of_opcodes` and `binary_of_opcodes` give `FamilySites` from these obligations: a source instruction of
the family is at a frame placement or is a `bs_match` piece (`placed_or_piece`), and the placed bytecode has one
of the opcodes of `arithOpcodes` / `binaryOpcodes` (`arith_lowered`, `binary_lowered`).
-/

namespace BeamcProofs.Top.LiftOpcodeSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCleanEntry (CleanEntry TabledEntry MatchPiecePrim caughtInv_reachable placed_immediates
  placed_layout)
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Top.LiftOpcodeOrigin (InstrOrigin Origin lowered_origin)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard

set_option maxHeartbeats 2000000

/-- The families whose instructions are their own source image and are fetched at a placement, or, for `binary`,
at a later piece of a `bs_match`. -/
abbrev PlacedFamily (fam : Family) : Prop :=
  fam = .arith ∨ fam = .binary ∨ fam = .map ∨ fam = .select ∨ fam = .bif

/-- The source image of an instruction of a `PlacedFamily` is itself. -/
theorem image_same {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {first instruction : LiftGuard.SourceInstruction} (image : SourceImage real point first instruction)
    (family : PlacedFamily (instrFamily instruction)) : first = instruction := by
  have notCall : instrFamily instruction ≠ .call := by
    rcases family with h | h | h | h | h <;> rw [h] <;> decide
  unfold SourceImage at image
  cases first with
  | reference i =>
    cases i with
    | exec op a w fl =>
      cases op
      case makeFun f =>
        exfalso
        apply notCall
        simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
        cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) with
        | none => rw [h] at image; subst image; rfl
        | some mapped =>
          rw [h] at image
          subst image
          cases f <;> simp only [LiftSourceNames.canonicalPrimitive, Option.map_eq_some_iff,
            Option.some.injEq] at h
          all_goals first
            | (subst h; rfl)
            | (obtain ⟨_, _, rfl⟩ := h; rfl)
      all_goals first
        | exact image.symm
        | (exfalso; subst image; rcases family with h | h | h | h | h <;> cases h)
    | callFun fn args mode =>
      exfalso
      apply notCall
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      subst image
      unfold LiftIndirect.foldInstruction
      split
      · split <;> rfl
      · rfl
    | _ => exact image.symm
  | _ => exact image.symm

/-! ## One opcode's obligation -/

/-- **A placed instruction with opcode `op`**, reached from a safe clean entry: the program's shape, the
placement inside its block, the bytecode instruction and the source pieces it lowers to. -/
structure PlacedAt {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry s t : State World) (op : Nat) (instruction : LiftGuard.SourceInstruction) where
  setting : Setting runtime core real lifted folded
  shape : ProgramShape real.beam
  /-- The runtime's BIF table (TCB row `R-RT-BIFTABLE`). -/
  bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names
  clean : CleanEntry entry
  exported : TabledEntry folded entry
  safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry
  reached : LiftCleanEntry.ReachableDrain (resumeStep (LiftGuard.sourceStep runtime folded)) entry s
  notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck
  agree : StatesAgree core lifted s t
  uncaught : s.frame.caught = none
  site : FramePlacement core s.frame t.frame
  stop : Usize
  stopAt : site.state.bend.val[site.block.val]? = some stop
  within : site.bytecode < stop
  ins : beam.BeamInstr
  found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins
  opcode : ins.opcode.val = op
  rest : List LiftGuard.SourceInstruction
  lowered : LiftGuard.lowerSource site.context s.frame.point.pc ins = some (instruction :: rest)
  fetched : folded.fetch s.frame.point = some instruction

/-- **The obligation of opcode `op` in family `fam`**: every continuing step of a placed instruction with this
opcode, whose source instruction is in the family, is a continuing site. -/
def OpcodeSites (fam : Family) (op : Nat) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry s t s' : State World)
    (events : Trace) (instruction : LiftGuard.SourceInstruction),
    PlacedAt runtime core real lifted folded entry s t op instruction →
    instrFamily instruction = fam →
    LiftGuard.sourceStep runtime folded s = .next events s' →
    ∃ width, ContinuingSite runtime folded lifted core s t width

/-- **The stronger form of `OpcodeSites`**: every placed instruction with this opcode that is not stuck, whether
its step continues or ends the run. It gives the continuing steps (`OpcodeRuns.sites`) and the end of the run
(`LiftOpcodeStops.OpcodeRuns.stops`). -/
def OpcodeRuns (fam : Family) (op : Nat) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry s t : State World)
    (instruction : LiftGuard.SourceInstruction),
    PlacedAt runtime core real lifted folded entry s t op instruction →
    instrFamily instruction = fam →
    LiftGuard.sourceStep runtime folded s ≠ .stuck →
    ∃ width, ContinuingSite runtime folded lifted core s t width

theorem OpcodeRuns.sites {fam : Family} {op : Nat} (runs : OpcodeRuns fam op) : OpcodeSites fam op := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  exact runs runtime core real lifted folded entry s t instruction p family (by rw [moves]; intro h; cases h)

/-- **The obligation of the later pieces of a `bs_match` (182)**: they run between two placements
(`MatchPiecePlacement`). -/
def PieceSites : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry s t s' : State World)
    (events : Trace) (instruction : LiftGuard.SourceInstruction),
    Setting runtime core real lifted folded → ProgramShape real.beam →
    LiftVisibleExports.BifFirstExactN real.link real.link.names → CleanEntry entry →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s →
    folded.fetch s.frame.point = some instruction →
    instrFamily instruction = .binary →
    StatesAgree core lifted s t →
    MatchPiecePlacement core s.frame t.frame →
    LiftGuard.sourceStep runtime folded s = .next events s' →
    ∃ width, ContinuingSite runtime folded lifted core s t width

/-! ## What a placed instruction gives -/

namespace PlacedAt

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

theorem next (p : PlacedAt runtime core real lifted folded entry s t op instruction) (single : p.rest = []) :
    p.site.context.offsets[p.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) := by
  have lowered := p.lowered
  rw [single] at lowered
  exact inBlock runtime core real lifted folded s t p.ins instruction p.setting p.site p.found lowered

theorem below (p : PlacedAt runtime core real lifted folded entry s t op instruction) :
    ∀ arg ∈ p.ins.args.val, RegisterBelow p.site.state.lay arg :=
  registersBelow runtime core real lifted folded s t p.ins p.setting p.site p.stop p.stopAt p.within p.found

theorem inRange (p : PlacedAt runtime core real lifted folded entry s t op instruction) {arg : beam.BeamArg}
    (member : arg ∈ p.ins.args.val) : LiftReadPrefix.ArgInRange p.site.state arg :=
  argInRange_of_registerBelow (p.below arg member)

theorem linked (p : PlacedAt runtime core real lifted folded entry s t op instruction) :
    LiftReadPrefix.ImmediatesLinked core p.site.context p.site.lifted.input p.site.lifted.emitted :=
  placed_immediates p.setting p.site

theorem inModule (p : PlacedAt runtime core real lifted folded entry s t op instruction) :
    p.site.lifted.input.m ∈ real.beam.modules.val :=
  (placed_layout p.setting p.shape.toPlainBytecode p.site).1

theorem inCode (p : PlacedAt runtime core real lifted folded entry s t op instruction) :
    p.ins ∈ p.site.lifted.input.m.code.val := List.mem_of_getElem? p.found

/-- The linkage's names are the program's atom table. -/
theorem linkNames (p : PlacedAt runtime core real lifted folded entry s t op instruction) :
    p.site.context.link.names = (CoreToFullSsa.ExtCtx.ofProgram core).names := by
  obtain ⟨_, -, ctxOf⟩ := p.site.contextOrigin _ p.setting.prog
  rw [(LiftAtomSite.moduleContext_fields ctxOf).1]
  exact real.linkNames

/-- The front end's module atom is the lifter's. -/
theorem modAtom (p : PlacedAt runtime core real lifted folded entry s t op instruction) :
    p.site.context.modAtom = p.site.lifted.input.mc.mod_atom.val := by
  obtain ⟨plan, info, prepared, _, _, atCtx, -⟩ := p.site.lifted.origin _ p.setting.prog
  have first := NarrowFacts.prepared_mod_atoms (d := false)
    (by unfold BeamcCore.Lift.ssa.program.lift_prepare at prepared; exact prepared) _
    (List.mem_of_getElem? atCtx)
  have linkedMod := LiftAtomSite.placement_atoms p.setting p.site first
  obtain ⟨k, -, ctxOf⟩ := p.site.contextOrigin _ p.setting.prog
  obtain ⟨sameLink, sameMod⟩ := LiftAtomSite.moduleContext_fields ctxOf
  rw [sameLink, sameMod] at linkedMod
  unfold Frontend.moduleContext at ctxOf
  rw [linkedMod] at ctxOf
  exact (congrArg (·.modAtom) (Option.some.inj ctxOf)).symm

end PlacedAt

/-! ## The opcodes of a family -/

/-- The opcodes that lower to a reference instruction of the family `arith`. -/
def arithReferenceOpcodes : List Nat :=
  [11, 17, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 55, 64, 66, 67, 77, 96, 97, 98, 99, 100, 101, 102,
    114, 115, 125, 129, 133, 159, 162, 163, 164, 182, 186, 187, 190]

/-- The opcodes that lower to an instruction of the family `arith`: the reference ones, the decoded type
guards and the decoded data instructions. -/
def arithOpcodes : List Nat := arithReferenceOpcodes ++ [48, 52, 56, 57, 58] ++ [65, 69, 169]

/-- The opcodes whose lowering starts with an instruction of the family `binary`. -/
def binaryOpcodes : List Nat :=
  [10, 117, 118, 119, 120, 121, 124, 131, 132, 138, 139, 140, 141, 142, 143, 165, 166, 167, 168, 170, 177]

/-- The opcodes of the decoded type guards. -/
theorem guard_opcode {ctx : Frontend.Context} {ins : beam.BeamInstr} {guard : LiftGuard.SourceGuard}
    (decoded : LiftGuard.decodeTypeGuard ctx ins = some guard) :
    ins.opcode.val = 48 ∨ ins.opcode.val = 52 ∨ ins.opcode.val = 56 ∨ ins.opcode.val = 57 ∨
      ins.opcode.val = 58 := by
  unfold LiftGuard.decodeTypeGuard at decoded
  obtain ⟨_, kind, -⟩ := Option.bind_eq_some_iff.mp decoded
  unfold decodeTypeGuardKind at kind
  split at kind <;> first | omega | cases kind

/-- The opcodes of the decoded data instructions. -/
theorem data_opcode {ctx : Frontend.Context} {ins : beam.BeamInstr} {data : LiftGuard.SourceData}
    (decoded : LiftGuard.decodeData ctx ins = some data) :
    ins.opcode.val = 65 ∨ ins.opcode.val = 69 ∨ ins.opcode.val = 169 := by
  unfold LiftGuard.decodeData at decoded
  split at decoded <;> first | omega | cases decoded

/-- **How a placed instruction of the family `arith` lowered**: from the reference front end, from the type
guards or from the data instructions, with the opcodes of each. -/
theorem arith_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest)) (family : instrFamily first = .arith) :
    (∃ f l, first = .reference f ∧ Frontend.lowerInstruction ctx pc ins = some (f :: l) ∧
      rest = l.map .reference ∧ ins.opcode.val ∈ arithReferenceOpcodes) ∨
    (∃ g, first = .guard g ∧ LiftGuard.decodeTypeGuard ctx ins = some g ∧ rest = []) ∨
    (∃ d, first = .data d ∧ LiftGuard.decodeData ctx ins = some d ∧ rest = []) := by
  cases first with
  | reference f =>
    obtain ⟨l, low, rfl⟩ := float_lowered lowered
    refine .inl ⟨f, l, rfl, low, rfl, ?_⟩
    have origin := lowered_origin low (first := f) rfl
    cases f with
    | exec op a w fl =>
      cases op
      all_goals first
        | (exfalso; cases family; done)
        | exact False.elim origin
        | (simp only [InstrOrigin, Origin] at origin
           simp only [arithReferenceOpcodes, List.mem_cons, List.not_mem_nil, or_false]
           omega)
    | _ => cases family
  | guard g =>
    unfold LiftGuard.lowerSource at lowered
    split at lowered
    · rename_i is _
      exfalso
      cases is <;> cases Option.some.inj lowered
    · split at lowered
      · rename_i decoded
        obtain ⟨e, rfl⟩ := List.cons.inj (Option.some.inj lowered)
        obtain rfl := LiftGuard.SourceInstruction.guard.inj e
        exact .inr (.inl ⟨_, rfl, decoded, rfl⟩)
      · exfalso
        repeat' split at lowered
        all_goals first
          | cases Option.some.inj lowered
          | (simp at lowered)
  | data d =>
    unfold LiftGuard.lowerSource at lowered
    split at lowered
    · rename_i is _
      exfalso
      cases is <;> cases Option.some.inj lowered
    · split at lowered
      · cases Option.some.inj lowered
      · split at lowered
        · rename_i decoded
          obtain ⟨e, rfl⟩ := List.cons.inj (Option.some.inj lowered)
          obtain rfl := LiftGuard.SourceInstruction.data.inj e
          exact .inr (.inr ⟨_, rfl, decoded, rfl⟩)
        · exfalso
          repeat' split at lowered
          all_goals first
            | cases Option.some.inj lowered
            | (simp at lowered)
  | _ => cases family

theorem arith_opcode {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest)) (family : instrFamily first = .arith) :
    ins.opcode.val ∈ arithOpcodes := by
  unfold arithOpcodes
  rcases arith_lowered lowered family with ⟨_, _, _, _, _, inside⟩ | ⟨_, _, decoded, _⟩ | ⟨_, _, decoded, _⟩
  · exact List.mem_append_left _ (List.mem_append_left _ inside)
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rcases guard_opcode decoded with h | h | h | h | h <;> rw [h] <;> decide
  · refine List.mem_append_right _ ?_
    rcases data_opcode decoded with h | h | h <;> rw [h] <;> decide

/-- **How a placed instruction of the family `binary` lowered**: from the reference front end. -/
theorem binary_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest)) (family : instrFamily first = .binary) :
    ∃ f l, first = .reference f ∧ Frontend.lowerInstruction ctx pc ins = some (f :: l) ∧
      rest = l.map .reference ∧ ins.opcode.val ∈ binaryOpcodes := by
  cases first with
  | reference f =>
    obtain ⟨l, low, rfl⟩ := float_lowered lowered
    refine ⟨f, l, rfl, low, rfl, ?_⟩
    have origin := lowered_origin low (first := f) rfl
    cases f with
    | exec op a w fl =>
      cases op
      all_goals first
        | (exfalso; cases family; done)
        | exact False.elim origin
        | (simp only [InstrOrigin, Origin] at origin
           simp only [binaryOpcodes, List.mem_cons, List.not_mem_nil, or_false]
           omega)
    | _ => cases family
  | _ => cases family

/-! ## The families from their opcodes -/

/-- **A reachable instruction of a `PlacedFamily` is placed, or is a later piece of a `bs_match`** (then it is in
`binary`), generalized to `LiftCleanEntry.ReachableDrain` + `sourceStep s ≠ .stuck`. -/
theorem placed_or_piece_drain {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry s t : State World} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) (clean : CleanEntry entry)
    (exported : TabledEntry folded entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (reached : LiftCleanEntry.ReachableDrain (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck)
    (agree : StatesAgree core lifted s t) (fetched : folded.fetch s.frame.point = some instruction)
    (family : PlacedFamily (instrFamily instruction)) :
    (∃ op, Nonempty (PlacedAt runtime core real lifted folded entry s t op instruction)) ∨
      (instrFamily instruction = .binary ∧ Nonempty (MatchPiecePlacement core s.frame t.frame)) := by
  obtain ⟨uncaught, placed | label | ⟨piece, op, _, _, _, rfl, isPiece⟩⟩ :=
    LiftCleanEntry.placed_or_piece placementPieces setting
      (LiftCleanEntry.caughtInv_reachableDrain setting clean reached) agree fetched
      (by rintro _ rfl; rcases family with h | h | h | h | h <;> cases h)
      (fun _ => ⟨(by rintro rfl; rcases family with h | h | h | h | h <;> cases h),
        (by rintro rfl; rcases family with h | h | h | h | h <;> cases h)⟩)
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched
        (by rcases family with h | h | h | h | h <;> rw [h] <;> decide)
    obtain rfl := image_same image family
    exact .inl ⟨_, ⟨⟨setting, shape, bifs, clean, exported, safe, reached, notStuck, agree, uncaught, site,
      stop, stopAt, within, ins, found, rfl, rest, lowered, fetched⟩⟩⟩
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rcases family with h | h | h | h | h <;> rw [h] at jumpFamily <;> cases jumpFamily
  · exact .inr ⟨isPiece.binary, piece⟩

theorem placed_or_piece {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry s t : State World} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) (clean : CleanEntry entry)
    (exported : TabledEntry folded entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (agree : StatesAgree core lifted s t) (fetched : folded.fetch s.frame.point = some instruction)
    (family : PlacedFamily (instrFamily instruction)) :
    (∃ op, Nonempty (PlacedAt runtime core real lifted folded entry s t op instruction)) ∨
      (instrFamily instruction = .binary ∧ Nonempty (MatchPiecePlacement core s.frame t.frame)) :=
  placed_or_piece_drain setting shape bifs clean exported safe
    (LiftCleanEntry.reachableDrain_of_reachable reached)
    (LiftCleanEntry.resumed_not_stuck safe reached) agree fetched family

/-- **`FamilySites .arith` from its opcodes.** -/
theorem arith_of_opcodes (each : ∀ op ∈ arithOpcodes, OpcodeSites .arith op) : FamilySites .arith := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ fetched family agree moves
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched (.inl family) with
    ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · have inside := arith_opcode placed.lowered family
    rw [placed.opcode] at inside
    exact each op inside runtime core real lifted folded entry s t s' events instruction placed family moves
  · rw [family] at isBinary
    cases isBinary

/-- **`FamilySites .binary` from its opcodes and the pieces of `bs_match`.** -/
theorem binary_of_opcodes (each : ∀ op ∈ binaryOpcodes, OpcodeSites .binary op) (pieces : PieceSites) :
    FamilySites .binary := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ fetched family agree moves
  rcases placed_or_piece setting shape bifs clean exported safe reached agree fetched (.inr (.inl family)) with
    ⟨op, ⟨placed⟩⟩ | ⟨-, ⟨piece⟩⟩
  · obtain ⟨_, _, _, _, _, inside⟩ := binary_lowered placed.lowered family
    rw [placed.opcode] at inside
    exact each op inside runtime core real lifted folded entry s t s' events instruction placed family moves
  · exact pieces runtime core real lifted folded entry s t s' events instruction setting shape bifs clean safe
      reached fetched family agree piece moves

/-- **`FamilySitesDrain .arith` from its opcodes.** -/
theorem arith_of_opcodes_drain (each : ∀ op ∈ arithOpcodes, OpcodeSites .arith op) : FamilySitesDrain .arith := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ notStuck fetched family agree moves
  rcases placed_or_piece_drain setting shape bifs clean exported safe reached notStuck agree fetched (.inl family) with
    ⟨op, ⟨placed⟩⟩ | ⟨isBinary, -⟩
  · have inside := arith_opcode placed.lowered family
    rw [placed.opcode] at inside
    exact each op inside runtime core real lifted folded entry s t s' events instruction placed family moves
  · rw [family] at isBinary
    cases isBinary

/-- **`FamilySitesDrain .binary` from its opcodes and `inv`-based pieces of `bs_match`.** -/
theorem binary_of_opcodes_drain (each : ∀ op ∈ binaryOpcodes, OpcodeSites .binary op)
    (pieces : ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
      (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
      (s t : State World), Setting runtime core real lifted folded → ProgramShape real.beam →
      LiftCaughtAtHead.CaughtInv folded s → StatesAgree core lifted s t →
      MatchPiecePlacement core s.frame t.frame →
      ∃ width, ContinuingSite runtime folded lifted core s t width) :
    FamilySitesDrain .binary := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ notStuck fetched family agree moves
  rcases placed_or_piece_drain setting shape bifs clean exported safe reached notStuck agree fetched
      (.inr (.inl family)) with ⟨op, ⟨placed⟩⟩ | ⟨-, ⟨piece⟩⟩
  · obtain ⟨_, _, _, _, _, inside⟩ := binary_lowered placed.lowered family
    rw [placed.opcode] at inside
    exact each op inside runtime core real lifted folded entry s t s' events instruction placed family moves
  · exact pieces runtime core real lifted folded s t setting shape
      (LiftCleanEntry.caughtInv_reachableDrain setting clean reached) agree piece

end BeamcProofs.Top.LiftOpcodeSites
