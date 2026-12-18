/-
**G3b: the shared placement facts of G4 (workstream D, Front C).** Each definition below is one
statement about every frame placement of every real lifter output (`Setting`); the G4 families take
them as premises until the theorem of exactly that type lands here. The statements are those the
families already use, moved here verbatim (G4-try `Top/LiftHop/TrySites.lean`,
`Sim/BeamToSsa/LiftTryLandingSites.lean`; G4-bsmatch `Top/LiftHop/BsMatchSites.lean`), except
`InBlock`, which gains the single-piece premise it needs to be true (`InBlockWidth` is the general
form).

`PlacementDecodes` and `PendingDecodes` stay in `Top/LiftHopGeneric.lean` (G0);
`placementDecodes_of_pieces` derives the first from `PlacementPieces`.
-/
import BeamcProofs.Top.LiftHopGeneric
import BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa

namespace LiftHopGeneric

/-- **Per-piece decode (G4-bsmatch).** At any frame placement, the bytecode instruction at the
placement's index lowers to the nonempty `pieces`, and the folded source at `pc + k` is the image of piece `k`.
`k = 0` is `PlacementDecodes` (`placementDecodes_of_pieces`). -/
def PlacementPieces : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    ∃ ins pieces, site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧
      LiftGuard.lowerSource site.context s.frame.point.pc ins = some pieces ∧ pieces ≠ [] ∧
      ∀ k piece, pieces[k]? = some piece →
        ∃ instruction, folded.fetch { s.frame.point with pc := s.frame.point.pc + k } = some instruction ∧
          SourceImage real { s.frame.point with pc := s.frame.point.pc + k } piece instruction

/-- A placement whose source instruction is not in the `jump` family is strictly inside its BEAM
block: the cursor is not at the block's closing label. -/
def PlacementInside {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {source target : Frame}
    (instruction : LiftGuard.SourceInstruction) (site : LiftMixed.FramePlacement core source target) : Prop :=
  instrFamily instruction ≠ .jump →
    ∃ stop, site.state.bend.val[site.block.val]? = some stop ∧ site.bytecode < stop

/-- **`placement_inside` (C3 ruling 12-11 16:01).** Every placement of a real lifter output is
inside its block unless it fetches a `jump` (`split_blocks`: a block ends at the next label,
which lowers to the jump to the next row). -/
def PlacementInsideAll : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (instruction : LiftGuard.SourceInstruction),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    folded.fetch s.frame.point = some instruction →
    PlacementInside instruction site

/-- **`FramePlacement.inBlock`, general form.** The source PC of the next bytecode index is the
placement's PC plus the number of pieces the instruction lowers to (`Context.offsets`). -/
def InBlockWidth : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    ∃ ins pieces, site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧
      LiftGuard.lowerSource site.context s.frame.point.pc ins = some pieces ∧
      site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + pieces.length)

/-- **`FramePlacement.inBlock`, single piece (G4-try).** An instruction that lowers to one piece
advances the source PC by one. -/
def InBlock : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beamc_core.beam.BeamInstr) (first : LiftGuard.SourceInstruction),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    LiftGuard.lowerSource site.context s.frame.point.pc ins = some [first] →
    site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)

/-- **`FramePlacement.validated` (G4-try).** The placement's module passed the decoder's operand
checks (`decode_module`, `check_instr_operands`) for some defined-label table. -/
def PlacementValidated : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    ∃ dv, ∀ ins ∈ site.lifted.input.m.code.val,
      beamc_core.beam.validate.check_instr_operands site.lifted.input.m dv ins = ok (.Ok ())

/-- A register operand is inside the function's layout (`compute_layout`): an X register below
`nx`, a Y register below `ny`, a float register below `nf`. Other operands carry no register. -/
def RegisterItemBelow (lay : BeamcCore.Lift.ssa.lift.Layout) : beamc_core.beam.BeamArg → Prop
  | .XReg r => r.val < lay.nx.val
  | .YReg r => r.val < lay.ny.val
  | .FReg r => r.val < lay.nf.val
  | .TypedReg r isY _ => if isY then r.val < lay.ny.val else r.val < lay.nx.val
  | _ => True

/-- An operand's registers are inside the function's layout (`compute_layout`): a register operand
as `RegisterItemBelow`, and every item of an operand list (`init_yregs`'s Y registers, which
`max_reg_in` scans too). -/
def RegisterBelow (lay : BeamcCore.Lift.ssa.lift.Layout) : beamc_core.beam.BeamArg → Prop
  | .XReg r => r.val < lay.nx.val
  | .YReg r => r.val < lay.ny.val
  | .FReg r => r.val < lay.nf.val
  | .TypedReg r isY _ => if isY then r.val < lay.ny.val else r.val < lay.nx.val
  | .List items => ∀ b ∈ items.val, RegisterItemBelow lay b
  | _ => True

/-- **`FramePlacement.registersBelow` (F-A `read_prefix`).** Every register operand of an
instruction strictly inside the placement's block (the cursor before the block's end, as in
`PlacementInside`), and every item of an operand list, is inside the layout, so `rid` of an X operand never reaches the Y area. At the
block's end the cursor can be `fi.end`, past the range `compute_layout` scans. -/
def RegistersBelow : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beamc_core.beam.BeamInstr),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    ∀ stop, site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    ∀ arg ∈ ins.args.val, RegisterBelow site.state.lay arg

/-- **`FramePlacement.layoutWide`.** The layout has at least the three X registers a raise or a
catch landing writes (`compute_layout` starts `mx` at 3). -/
def LayoutWide : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s t) →
    3 ≤ site.state.lay.nx.val

/-- **`FramePlacement.layoutBelow` (G4-bsmatch).** The X area has at most `MAX_REG + 2 = 1026`
slots (the cap of `compute_layout`) and the Y area at most 1024: validated Y operands are below
`MAX_REG` and `allocate*` sizes at most `MAX_REG` (`validate.rs:244-251`). So the reference
snapshot slot 2048 = 1024 + 1024 is never a mapped X or Y register. -/
def LayoutBelow : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s t) →
    site.state.lay.nx.val ≤ 1026 ∧ site.state.lay.ny.val ≤ 1024

/-- **`RealLift.uniqueIds` (G4-try).** The functions of a real lifter output have distinct ids. -/
def UniqueIds : Prop :=
  ∀ (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core], RealLift core → (core.functions.val.map (·.id.val)).Nodup

/-- **`Setting.placementFits` (G4-try).** The emitted rows of a placed function fit below the
`NONE` sentinel. -/
def PlacementFits : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s t) →
    site.lifted.emitted.blocks.val.length < BeamcCore.Opt.ssa.verify.NONE.val

/-- **The caught-edge handler kind at a placed dispatch (G4-try; proof owner Front C,
switch-gate row PLACEMENT-CAUGHT-KIND).** Every instruction the dispatch emits with an exception
edge lands, after compaction, on a parameterless block that is a handler of the active source
handler's kind. -/
def CaughtKindAt {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    (after : BeamcCore.Lift.ssa.lift.FnLift) : Prop :=
  ∀ (handler : Handler) (outer : List Handler), s.handlers = handler :: outer →
    ∀ (k : Nat) (dsts : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (op : BeamcCore.Opt.ssa.PrimOp)
      (args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (edge : BeamcCore.Opt.ssa.BlockId),
      site.row.instrs.val[site.offset + k]? = some (.Prim dsts op args (some edge)) →
      (∃ r, after.blocks.val[site.current.val]? = some r ∧
        site.prefixRow.instrs.val.length + k < r.instrs.val.length) →
      ∃ (target : LiftSsaExt.ExceptionTarget) (landing : BeamcCore.Opt.ssa.SsaBlock),
        site.fn.blocks.val[edge.val]? = some landing ∧ landing.params.val = [] ∧
        LiftSsaExt.exceptionTarget site.fn site.base edge = some target ∧ handler.kind = target.kind

/-- **`FramePlacement.caughtKind` (G4-try).** An exception edge a placed dispatch emits lands on a
handler of the active source handler's kind. -/
def PlacementCaughtKind : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s t) →
    ∀ {skip : Usize} {after : BeamcCore.Lift.ssa.lift.FnLift},
      BeamcCore.Lift.ssa.lift.FnLift.lift_instr site.state site.lifted.input site.bytecode site.block =
        ok (.Ok skip, after) →
      CaughtKindAt site after

/-- **`production_try_case_successor`, generalized (G4-try).** `try_case` (opcode 106) on any Y
operand, inside its block, with a caught source frame: the lifter's next state reads the
exception into three fresh, increasing values in X0–X2, clears the try slot and the caught mark,
and keeps the layout; `3 ≤ nx` (`LayoutWide`) is part of the conclusion. -/
def TryCaseSuccessor : Prop :=
  ∀ {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {after : BeamcCore.Lift.ssa.lift.FnLift}
    {ins : beamc_core.beam.BeamInstr} {a : beamc_core.beam.BeamArg} {y : U32} {handler : Handler}
    {exc : Exception} {stop : Usize},
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode = 106#u16 →
    ins.args.val[0]? = some a → (a = .YReg y ∨ ∃ t, a = .TypedReg y true t) →
    BeamcCore.Lift.ssa.lift.FnLift.lift_instr site.state site.lifted.input site.bytecode site.block =
      ok (.Ok 0#usize, after) →
    site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    s.caught = some (handler, exc) →
    3 ≤ site.state.lay.nx.val ∧
    ∃ (next : Usize) (dsts : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (cls reason trace : BeamcCore.Opt.ssa.ValId)
      (prefixRow : BeamcCore.Opt.ssa.SsaBlock) (regs : alloc.vec.Vec (Option BeamcCore.Opt.ssa.ValId))
      (clearedSlot : U32),
      clearedSlot.val = site.state.lay.nx.val + y.val ∧
      next.val = site.bytecode.val + 1 ∧ site.lifted.emitsIn site.block next after ∧
      dsts.val = [cls, reason, trace] ∧
      after.blocks.val[site.current.val]? = some prefixRow ∧
      prefixRow.instrs.val = site.prefixRow.instrs.val ++
        [.Prim dsts .GetException (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) none] ∧
      after.regs = ((regs.set 0#usize (some cls)).set 1#usize (some reason)).set 2#usize (some trace) ∧
      (∀ i < site.state.lay.nx.val, regs.val[i]? = some none) ∧
      after.lay = site.state.lay ∧
      regs.val.length = site.state.regs.val.length ∧
      after.regs.val.length = site.state.regs.val.length ∧
      (∀ i, site.state.lay.nx.val ≤ i →
        regs.val[i]? = (site.state.regs.val.set clearedSlot.val none)[i]?) ∧
      (∀ i, 3 ≤ i → site.state.lay.nx.val ≤ i →
        after.regs.val[i]? = (site.state.regs.val.set clearedSlot.val none)[i]?) ∧
      LiftMixed.FrameHandlersAgree site.context after { s with caught := none } { t with caught := none } ∧
      after.cur = some site.current ∧
      LiftEmissionGrowth.count site.state ≤ cls.val ∧ cls.val < reason.val ∧ reason.val < trace.val

/-- `k = 0` of the per-piece decode is the decode of the first piece. -/
theorem placementDecodes_of_pieces (pieces : PlacementPieces) : PlacementDecodes := by
  intro World runtime core _ real lifted folded s t instruction setting site fetched
  obtain ⟨ins, lowered, code, lowers, nonempty, each⟩ := pieces runtime core real lifted folded s t setting site
  cases lowered with
  | nil => exact absurd rfl nonempty
  | cons first rest =>
    obtain ⟨found, fetchedK, image⟩ := each 0 first rfl
    have : { s.frame.point with pc := s.frame.point.pc + 0 } = s.frame.point := rfl
    rw [this] at fetchedK image
    rw [fetched] at fetchedK
    cases fetchedK
    exact ⟨ins, first, rest, code, lowers, image⟩

/-- An instruction that lowers to one piece advances the source PC by one. -/
theorem inBlock_of_width (width : InBlockWidth) : InBlock := by
  intro World runtime core _ real lifted folded s t ins first setting site code lowers
  obtain ⟨ins', pieces, code', lowers', next⟩ := width runtime core real lifted folded s t setting site
  rw [code] at code'
  cases code'
  rw [lowers] at lowers'
  cases lowers'
  simpa using next

end LiftHopGeneric

end BeamcProofs.Top
