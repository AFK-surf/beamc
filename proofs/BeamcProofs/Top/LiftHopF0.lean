/-
**The narrow lift hop (workstream D, Front C; C3 ruling 12-12).** The first closure accepts only
programs whose every instruction is admitted (`LiftAdmit.Admitted`, the admission table: `label` 1,
`func_info` 2, `int_code_end` 3, `return` 19, `move` 64 from an F0 source, `call_ext_only` 78,
`line` 153), the certified build's fail-closed allowlist (E1). Under that premise (`F0Only`) each
family proves `FamilySitesF0 fam`, the family's site totality restricted to such programs; a family
none of those instructions lowers to closes vacuously. `continuing_of_familiesF0` is the narrow
`continuing_of_families`.
-/
import BeamcProofs.Top.LiftHopShared
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Sim.BeamToSsa.LiftLiteralValue

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

namespace LiftHopGeneric

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- **The allowlist (E1).** Every instruction of every module of the real program is in the F0
fragment. -/
def F0Only {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ m ∈ real.beam.modules.val, ∀ ins ∈ m.code.val, LiftAdmit.Admitted ins

/-- The `width` field of the admission table: an instruction of `spec`'s opcode is one PC wide. -/
def WidthOk (spec : LiftAdmit.OpSpec) : Prop :=
  ∀ (m : beamc_core.beam.BeamModule) (ins : beamc_core.beam.BeamInstr), ins.opcode.val = spec.opcode →
    Frontend.instructionWidth m ins = 1

/-- **The `width` field of every entry** (an opcode-only fact, one tactic for every entry). -/
theorem width_all : ∀ spec ∈ LiftAdmit.admittedSpecs, WidthOk spec := by
  refine LiftAdmit.forall_spec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · intro m ins op
    simp only [LiftAdmit.specLabel, LiftAdmit.specFuncInfo, LiftAdmit.specIntCodeEnd, LiftAdmit.specCall,
      LiftAdmit.specCallLast, LiftAdmit.specCallOnly, LiftAdmit.specReturn, LiftAdmit.specMove,
      LiftAdmit.specCallExtOnly, LiftAdmit.specLine, LiftAdmit.specTestHeap,
      LiftAdmit.specCallFun, LiftAdmit.specMakeFun,
      LiftAdmit.specCallFun2, LiftAdmit.specJump, LiftAdmit.specAllocate, LiftAdmit.specAllocateHeap,
      LiftAdmit.specDeallocate, LiftAdmit.specInitYregs, LiftAdmit.specSwap, LiftAdmit.specUpdateRecord] at op
    unfold Frontend.instructionWidth
    split <;> omega

/-- An admitted instruction is one PC wide. -/
theorem _root_.BeamcProofs.Sim.BeamToSsa.LiftAdmit.Admitted.width {ins : beamc_core.beam.BeamInstr}
    (h : LiftAdmit.Admitted ins) (m : beamc_core.beam.BeamModule) : Frontend.instructionWidth m ins = 1 := by
  obtain ⟨spec, mem, op, _⟩ := h
  exact width_all spec mem m ins op

/-- **No `apply` fallback (E1, C3 ruling 12-12).** The linked lifted program of the real output
has no `callApply` row: every `call_ext_only` resolves at link time to a local export or a builtin.
The narrow certified build refuses, fail-closed, a program with an `Apply` resolution. -/
def F0NoApply {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ lifted, LiftSsaExt.program core (linkExternal real.link) real.funTable = some lifted →
    ∀ point modOp funOp operands mode, ¬ LiftMixed.ApplyFetch lifted point modOp funOp operands mode

/-- **Code fits `u32` (E1 #1368, fail-closed).** Every module of the real program has at most
`u32::MAX` instructions, so the lifter's `u32` block and label numbers do not wrap. -/
def F0CodeFits {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ m ∈ real.beam.modules.val, m.code.val.length ≤ U32.max

/-- **Direct imports are the link's exports (E1, `program_tables`' fail-closed
`direct_imports_exported`).** Every import the lifter resolves to a function of the program
(`Callee::Direct fid`) names, through its module's atom map, an export the link's first-match
`exportId` resolves to that same function. -/
def DirectImportsExported {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ (k : Nat) (m : beamc_core.beam.BeamModule) (mc : BeamcCore.Opt.ssa.program.ModCtx),
    real.beam.modules.val[k]? = some m → real.plan.ctx.mods.val[k]? = some mc →
    ∀ (t : Nat) (fid : BeamcCore.Opt.ssa.FuncId), mc.imports.val[t]? = some (.Direct fid) →
      ∃ (e : beamc_core.beam.ImportEntry) (mg fg : U32), m.imports.val[t]? = some e ∧
        mc.atom_map.val[e.mod_atom.val]? = some mg ∧ mc.atom_map.val[e.fun_atom.val]? = some fg ∧
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId mg.val fg.val e.arity.val =
          some fid

/-- **The narrow build's tail calls (E1 #1368 `CompileSpec.noApplyBif`, the narrow check's
`noTailApply` and `direct_imports_exported`, with the runtime's BIF table `R-RT-BIFTABLE`).** No
block ends in a fallback-`apply` tail call, no BIF tail call names `erlang:apply/2,3`, the runtime
registers every name the compiler resolves BIF first and no name the program exports, and a direct
import is the link's export. In-program direct tail calls, across modules too, are kept. -/
structure F0TailBif {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop where
  table : LiftVisibleExports.OtpBifTable real.link (alloc.vec.Vec.deref core.atom_table)
  noTailApply : ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ m f args, b.term ≠ .TailCallApply m f args
  noApplyBif : ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ m fn args, b.term = .TailCallBif m fn args →
    ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
       (alloc.vec.Vec.deref core.atom_table).val[fn.val]? = some "apply" ∧
       (args.val.length = 2 ∨ args.val.length = 3))
  directExported : DirectImportsExported real
  exportsNotBuiltin : ∀ m n a id,
    (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id →
      real.link.builtin m n a = false
  /-- The callee of a direct tail call enters a function whose code fits `u32` (`F0CodeFits`). -/
  codeFits : F0CodeFits real
  /-- The narrow certified build accepted the program (the source of every fact above; the closure
  cases read its tables, `TablesNarrow`, and literal scan from it). -/
  narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ())
  /-- No module literal holds a native record (the narrow check's literal scan): a placed
  `move {literal, i}` reads the reference value of literal `i` (`LiftB0Literal.move_literal_ref`). -/
  recordFree : BeamcProofs.Sim.BeamToSsa.LiftLiteralValue.RecordFreeLiterals real.beam
  /-- `NO-ERLANG-MODULE` (`NarrowFacts.noErlang_of_narrow`): no module of the program is named
  `erlang`, so no export of it is `erlang:apply/2,3`, which the runtime unwraps first. -/
  noErlang : ∀ (k : Nat) (mc : BeamcCore.Opt.ssa.program.ModCtx), real.plan.ctx.mods.val[k]? = some mc →
    (alloc.vec.Vec.deref core.atom_table).val[mc.mod_atom.val]? ≠ some "erlang"
  /-- `CALL-NO-APPLY-BIF` (`NarrowFacts.noApplyCall_of_narrow`): no builtin call, tail or not, is
  `erlang:apply/2,3`. -/
  noApplyCall : ∀ f ∈ core.functions.val, ∀ b ∈ f.blocks.val, ∀ d m fn args exc,
    BeamcCore.Opt.ssa.SsaInstr.CallBif d m fn args exc ∈ b.instrs.val →
    ¬ ((alloc.vec.Vec.deref core.atom_table).val[m.val]? = some "erlang" ∧
       (alloc.vec.Vec.deref core.atom_table).val[fn.val]? = some "apply" ∧
       (args.val.length = 2 ∨ args.val.length = 3))
  /-- Every instruction passes the narrow build's per-instruction check (`first_wide_module`):
  its opcode is in `CERTIFIED_OPCODES`. -/
  narrowCode : ∀ m ∈ real.beam.modules.val, ∀ ins ∈ m.code.val,
    BeamcCore.Lift.ssa.program.narrow_instr ins = ok true
  /-- `READ-IMM-LINK`, literals (`LiftLiteralSite.constLiterals` with the narrow check's
  record-free literals): the lifter's literal map is the context's literal table. -/
  literals : ∀ [LiftMixed.ProgOf core] {World : Type} (runtime : Runtime World) (lifted : LiftSsaExt.Program)
    (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded → (site : LiftMixed.FramePlacement core s t) →
    ∀ (i : Nat) (id : Aeneas.Std.U32) (v : FullVal), site.lifted.input.mc.lit_map.val[i]? = some id →
      site.context.literals[i]? = some (some v) →
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v
  /-- `M1-X-NARROW` (`NarrowRegisters.xNarrow_of_narrow`): the X area at a placement is at most
  `MAX_REG`. -/
  xNarrow : ∀ [LiftMixed.ProgOf core] {World : Type} (runtime : Runtime World) (lifted : LiftSsaExt.Program)
    (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded → (site : LiftMixed.FramePlacement core s t) →
    site.state.lay.nx.val ≤ 1024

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
    LiftAdmit.Admitted ins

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
    Setting runtime core real lifted folded → F0Only real → F0NoApply real →
    F0TailBif real → F0CodeFits real →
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
    (tailBif : F0TailBif real) (codeFits : F0CodeFits real) (noHandlers : entry.frame.handlers = []) (uncaught : entry.frame.caught = none)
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
    linkedEntry setting allowed noApply tailBif codeFits noHandlers uncaught empty safe entryAgree s t s' events instruction reached targetReached fetched rfl agree
    moves

end LiftHopGeneric

end BeamcProofs.Top
