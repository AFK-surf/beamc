/-
**The narrow lift hop (workstream D, Front C; C3 ruling 12-12).** The first closure accepts only
programs whose every instruction is in the F0 fragment (`LiftF0Rows.F0Instr`: `label` 1,
`func_info` 2, `int_code_end` 3, `return` 19, `move` 64 from an F0 source, `call_ext_only` 78,
`line` 153), the certified build's fail-closed allowlist (E1). Under that premise (`F0Only`) each
family proves `FamilySitesF0 fam`, the family's site totality restricted to such programs; a family
none of those instructions lowers to closes vacuously. `continuing_of_familiesF0` is the narrow
`continuing_of_families`.
-/
import BeamcProofs.Top.LiftHopShared
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

namespace LiftHopGeneric

/-- **The allowlist (E1).** Every instruction of every module of the real program is in the F0
fragment. -/
def F0Only {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ m ∈ real.beam.modules.val, ∀ ins ∈ m.code.val, LiftF0Rows.F0Instr ins

/-- **No `apply` fallback (E1, C3 ruling 12-12).** The linked lifted program of the real output
has no `callApply` row: every `call_ext_only` resolves at link time to a local export or a builtin.
The narrow certified build refuses, fail-closed, a program with an `Apply` resolution. -/
def F0NoApply {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ lifted, LiftSsaExt.program core (linkExternal real.link) = some lifted →
    ∀ point modOp funOp operands mode, ¬ LiftMixed.ApplyFetch lifted point modOp funOp operands mode

/-- **No fallthrough into a label (`NO-FALLTHROUGH`, E1 #1368; C3 ruling 12-12).** In every module of
the real program, the instruction right before a label is `func_info` (2), `return` (19) or
`call_ext_only` (78): no F0 block runs into the next label. The narrow certified build refuses,
fail-closed, a module with any other instruction there. -/
def F0NoFallthrough {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ m ∈ real.beam.modules.val, ∀ k : Nat,
    LiftF0Split.opAt m.code (k + 1) = some beamc_core.beam.opcodes.OP_LABEL →
    ∃ ins, m.code.val[k]? = some ins ∧ (ins.opcode = 2#u16 ∨ ins.opcode = 19#u16 ∨ ins.opcode = 78#u16)

/-- **Tail calls go to BIFs (E1 #1368 `CompileSpec.tailBifOnly` / `CompileSpec.noApplyBif`, with
the runtime's BIF table `R-RT-BIFTABLE`).** No block ends in a direct or a fallback-`apply` tail
call, no BIF tail call names `erlang:apply/2,3`, and the runtime registers every name the
compiler resolves BIF first. -/
structure F0TailBif {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop where
  table : LiftVisibleExports.OtpBifTable real.link (alloc.vec.Vec.deref core.atom_table)
  tailBif : ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val,
    (∀ c args, b.term ≠ .TailCallDirect c args) ∧ ∀ m f args, b.term ≠ .TailCallApply m f args
  noApplyBif : ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ m fn args, b.term = .TailCallBif m fn args →
    ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
       (alloc.vec.Vec.deref core.atom_table).val[fn.val]? = some "apply" ∧
       (args.val.length = 2 ∨ args.val.length = 3))

/-- **Code fits `u32` (E1 #1368, fail-closed).** Every module of the real program has at most
`u32::MAX` instructions, so the lifter's `u32` block and label numbers do not wrap. -/
def F0CodeFits {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ m ∈ real.beam.modules.val, m.code.val.length ≤ U32.max

/-- **`F0Only` at a placement (G3b, Front C).** Under the allowlist, the bytecode instruction at
any frame placement of the real program is in the F0 fragment (the placement's module is one of
`real.beam`'s). -/
def F0Placed : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame)
    (ins : beamc_core.beam.BeamInstr),
    Setting runtime core real lifted folded → F0Only real →
    (site : LiftMixed.FramePlacement core s t) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    LiftF0Rows.F0Instr ins

/-- **`PLACEMENT-DECODES` on F0 programs.** `PlacementDecodes` with `F0Only real`: what the F0
families use (proved by `placementDecodesF0`, `Top/LiftHopF0Decodes.lean`). -/
def PlacementDecodesF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (instruction : LiftGuard.SourceInstruction),
    Setting runtime core real lifted folded → F0Only real →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    folded.fetch s.frame.point = some instruction →
    ∃ ins first rest, site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧
      LiftGuard.lowerSource site.context s.frame.point.pc ins = some (first :: rest) ∧
      SourceImage real s.frame.point first instruction

/-- The full statement implies the F0 one. -/
theorem PlacementDecodes.f0 (bridge : PlacementDecodes) : PlacementDecodesF0 :=
  fun runtime core _ real lifted folded s t instruction setting _ site fetched =>
    bridge runtime core real lifted folded s t instruction setting site fetched

/-- **`PENDING-DECODES` on F0 programs.** `PendingDecodes` with `F0Only real` (proved by
`pendingDecodesF0`, `Top/LiftHopF0Decodes.lean`). -/
def PendingDecodesF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded → F0Only real →
    LiftMixed.PendingBlockLabel core s.frame t.frame →
    folded.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1)))

/-- `pendingBlockLabel_family` on F0 programs. -/
theorem pendingBlockLabel_familyF0 (pending : PendingDecodesF0) {World : Type} {runtime : Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : State World} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (label : LiftMixed.PendingBlockLabel core s.frame t.frame)
    (fetched : folded.fetch s.frame.point = some instruction) :
    instrFamily instruction = .jump := by
  rw [pending runtime core real lifted folded s t setting allowed label] at fetched
  cases fetched
  rfl

/-- **Site totality of one family on F0 programs.** `FamilySites fam` with the allowlist
`F0Only real`, no `apply` fallback (`F0NoApply real`) and a handler-free entry with an empty stack (`SourceBoot` gives both) as more premises. -/
def FamilySitesF0 (fam : Family) : Prop :=
  PlacementDecodesF0 → PendingDecodesF0 →
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry linkedEntry : State World),
    Setting runtime core real lifted folded → F0Only real → F0NoApply real → F0NoFallthrough real →
    F0TailBif real →
    entry.frame.handlers = [] → entry.frame.caught = none → entry.stack = [] →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    LiftMixed.StatesAgree core lifted entry linkedEntry →
    ∀ (s t s' : State World) (events : Trace) (instruction : LiftGuard.SourceInstruction),
      Reachable (LiftGuard.sourceStep runtime folded) entry s →
      Reachable (LiftSsaExt.step runtime lifted) linkedEntry t →
      folded.fetch s.frame.point = some instruction →
      instrFamily instruction = fam →
      LiftMixed.StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

/-- **Only placed or pending-label states on F0 programs (Front C, for C3's `arith_f0` /
`call_f0` and G4-try).** F0 programs push no handler and have no multi-piece lowering, so from a
handler-free entry every reachable agreeing pair is a frame placement or a pending block label:
neither `PendingLanding` nor `PendingPieces` arises. -/
def F0PlacedOrLabel : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry linkedEntry : State World),
    Setting runtime core real lifted folded → F0Only real →
    entry.frame.handlers = [] → entry.frame.caught = none → entry.stack = [] →
    LiftMixed.StatesAgree core lifted entry linkedEntry →
    ∀ (s t : State World),
      Reachable (LiftGuard.sourceStep runtime folded) entry s →
      LiftMixed.StatesAgree core lifted s t →
      LiftMixed.FrameSite core s.frame t.frame ∨ LiftMixed.PendingBlockLabel core s.frame t.frame

/-- A family proved for every program is proved for F0 programs. -/
theorem FamilySites.f0 {fam : Family} (bridge : PlacementDecodes) (pending : PendingDecodes)
    (sites : FamilySites fam) : FamilySitesF0 fam := by
  intro _ _ World runtime core _ real lifted folded entry linkedEntry setting _ _ _ _ _ _ _
  exact sites bridge pending runtime core real lifted folded entry linkedEntry setting

/-- **The narrow `continuing_of_families`.** -/
theorem continuing_of_familiesF0 (bridge : PlacementDecodesF0) (pending : PendingDecodesF0)
    (families : ∀ fam, FamilySitesF0 fam)
    {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {entry linkedEntry : State World}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real) (noApply : F0NoApply real)
    (noFall : F0NoFallthrough real) (tailBif : F0TailBif real) (noHandlers : entry.frame.handlers = []) (uncaught : entry.frame.caught = none)
    (empty : entry.stack = [])
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (entryAgree : LiftMixed.StatesAgree core lifted entry linkedEntry) :
    ∀ s t s' events,
      Reachable (LiftGuard.sourceStep runtime folded) entry s →
      LiftReverse.CoverageTarget runtime lifted (some linkedEntry) t →
      LiftMixed.StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width := by
  intro s t s' events reached targetReached agree moves
  obtain ⟨instruction, fetched⟩ := fetch_of_next moves
  exact families (instrFamily instruction) bridge pending runtime core real lifted folded entry
    linkedEntry setting allowed noApply noFall tailBif noHandlers uncaught empty safe entryAgree s t s' events instruction reached targetReached fetched rfl agree
    moves

end LiftHopGeneric

end BeamcProofs.Top
