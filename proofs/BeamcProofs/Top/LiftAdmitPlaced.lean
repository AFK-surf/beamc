import BeamcProofs.Top.LiftHopF0FuncInfo
import BeamcProofs.Top.LiftB0Heap
import BeamcProofs.Top.LiftHopF0Jump
import BeamcProofs.Top.LiftF0Import
import BeamcProofs.Top.LiftB0Resolve
import BeamcProofs.Top.LiftB0Literal
import BeamcProofs.Top.LiftEdgeLabelLanding
import BeamcProofs.Sim.BeamToSsa.LiftJumpEdges
import BeamcProofs.Top.LiftHopF0EntryRow
import BeamcProofs.Top.LiftB0Frame
import BeamcProofs.Top.NarrowRegisters

/-! **The `placed` field of the admission table (C3 design 12-15, Level 0, D r1).** At a frame
placement whose bytecode is an admitted instruction, the pair is a continuing site when the source
continues and a stop site when it does not (`PlacedOutcome`). The site depends on what the lifter
emits for the opcode, not only on the source kind it lowers to (`move` and `test_heap` both lower
to `exec`), so the field is per opcode. Each case is the opcode's existing site lemma (continue)
and its arm of the old `STOPS-F0` split (stop). -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

/-- What a placed admitted instruction gives the hop: a continuing site if the source continues,
a stop site if it does not. -/
def PlacedOutcome {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World) : Prop :=
  (∀ events s', LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, ContinuingSite runtime folded lifted core s t width) ∧
    ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s))

/-- **`MAKE-FUN-LINK` at a placement** (`LiftMakeFunLink.makeFun_linked` on a real lift the narrow
check accepts): the lifted `MakeFun` of a placed `make_fun3` whose FunT entry is `fe` translates,
under the run's FunT index table, to the closure of `fe`'s index in the placed module. -/
def MakeFunLinkedF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded → F0Only real → F0TailBif real → (site : FramePlacement core s t) →
    ∀ (ins : beam.BeamInstr) (i : U64) (dst : beam.BeamArg) (items : alloc.vec.Vec beam.BeamArg)
      (fe : beam.FunEntry) (callee : ssa.FuncId) (d : ssa.ValId) (vs : alloc.vec.Vec ssa.ValId),
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 171 →
    ins.args.val = [.Unsigned i, dst, .List items] →
    site.lifted.input.m.funs.val[(UScalar.cast .Usize i).val]? = some fe →
    BeamcCore.Lift.ssa.lift.FnLift.local_callee site.state site.lifted.input fe.label site.bytecode =
      ok (.Ok callee) →
    vs.val.length = items.val.length →
    CoreToFullSsa.instr site.fn site.base site.entry.params.val (.MakeFun d callee vs)
        (CoreToFullSsa.programLink core real.funTable) =
      some (.prim ⟨.makeFun (.local site.context.modAtom fe.index.val (fe.arity.val - fe.num_free.val)),
        vs.val.map (CoreToFullSsa.operand site.entry.params.val),
        [CoreToFullSsa.slot site.entry.params.val d], none⟩)

/-- **`READ-IMM-LINK` on the narrow build** (`PlacementImmediates` given the narrow check, which
`F0TailBif.narrow` carries): the atom and literal maps of every placement agree with the link. -/
def ImmediatesF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded → F0TailBif real →
    (site : FramePlacement core s.frame t.frame) →
    (∀ (i : Nat) (g : U32), site.lifted.input.mc.atom_map.val[i]? = some g →
      Frontend.atomId site.context.link site.context.module i = some g.val) ∧
    (∀ (i : Nat) (id : U32) (v : FullVal), site.lifted.input.mc.lit_map.val[i]? = some id →
      site.context.literals[i]? = some (some v) → (CoreToFullSsa.programLink (funIndex := none) core).literal id.val = some v)

/-- **`CALL-RESOLVES` tables on the narrow build**: the folded source's closure table and the
lifted program's agree on signatures in both directions (the last conjunct, SAFEFROM-ORACLE-STUCK C4:
a closure the lifted program resolves, the source resolves with the same signature, so the two
raise `unresolvedLocalExc` on the same calls), the lifted closure table is the reference link's (under the
run's FunT index table), and the two export tables classify every key alike
(`LiftB0Resolve.resolution_transfer`'s premises). -/
def ClosureTablesF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram),
    Setting runtime core real lifted folded → F0Only real → F0TailBif real →
    (∀ m index e, folded.tables.funs m index = some e →
      ∃ e', lifted.tables.funs m index = some e' ∧ e'.signature = e.signature) ∧
    (∀ m index e, lifted.tables.funs m index = some e →
      (CoreToFullSsa.programLink core real.funTable).funs m index = some e) ∧
    (∀ m f a, LiftB0Resolve.classify lifted.tables.exports m f a =
      LiftB0Resolve.classify folded.tables.exports m f a) ∧
    (∀ (m index spc arity free : Nat), folded.tables.funs m index = some ⟨spc, ⟨arity, free⟩⟩ →
      ∀ (k : Nat) (mod : beamc_core.beam.BeamModule) (ctx : Frontend.Context),
      real.beam.modules.val[k]? = some mod →
      Frontend.moduleContext real.link mod (moduleLiterals real.link real.beam.modules.val k) = some ctx →
      ctx.modAtom = m → ∃ fe ∈ mod.funs.val, fe.index.val = index ∧ ctx.pc fe.label.val = some spc ∧
        arity = fe.arity.val - fe.num_free.val ∧ free = fe.num_free.val) ∧
    (∀ (k : Nat) (mod : beamc_core.beam.BeamModule), real.beam.modules.val[k]? = some mod →
      Frontend.TablesInBounds mod) ∧
    (∀ m index e', lifted.tables.funs m index = some e' →
      ∃ e, folded.tables.funs m index = some e ∧ e.signature = e'.signature)

/-- **The placed `nif_start` site (NIFSTART-ADMIT).** At a placed `nif_start` (179) the stub the
reference lowering reads (`Frontend.lowerNifStart`: the module's own atom, the nearest earlier
`func_info`'s name and arity) is the lifter's (`mc.mod_atom`, `fi.fun_atom`, `fi.arity`); the arity is
below `CTX_X_MAX_ARGS` (the validator bounds every `func_info` arity by 255); and the query's four
values and two rows fit `u32` (`ids_fit_u32`). NIFSTART-ADMIT; a `PlacedInputs` field once 179 is
admitted. -/
def NifStartSiteF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame)
    (ins : beam.BeamInstr) (m f : Nat) (args : List FullBeam.Src),
    Setting runtime core real lifted folded → F0Only real → F0TailBif real →
    (site : FramePlacement core s t) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 179 → ins.args.val = [] →
    Frontend.lowerInstruction site.context s.point.pc ins = some [.nifStart m f args] →
    ∀ stop, site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    site.state.hstack.val = [] →
    m = site.lifted.input.mc.mod_atom.val ∧ f = site.state.fi.fun_atom.val ∧
      args.length = site.state.fi.arity.val ∧ site.state.fi.arity.val < 256 ∧
      site.state.val_types.val.length + 4 < 2 ^ 32 ∧ site.state.blocks.val.length + 2 < 2 ^ 32

/-- The named inputs the placed cases draw on (assembled in `LiftHopF0Closed`). -/
structure PlacedInputs : Prop where
  inputs : F0Inputs
  consts : ConstInputs
  bridge : PlacementDecodesF0
  jumps : JumpPlacedF0
  funcInfo : FuncInfoStopF0
  immediates : ImmediatesF0
  makeFuns : MakeFunLinkedF0
  closureTables : ClosureTablesF0
  exportEntry : ExportEntryF0

/-- **`nif_start` with a NIF loaded.** At a placed `nif_start` (179) whose stub `M:F/A` has a NIF
loaded, the pair continues or stops: both sides run the loaded NIF's call on the stub's arguments
(`LiftNifLoaded.nifStartLoadedF0`, NIFSTART-PLACED (c)). `placed_nifStart` proves the unloaded
branch. Not a `PlacedInputs` field: it is proved. -/
def NifStartLoadedF0 : Prop :=
  PlacedInputs → ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry : State World),
    Setting runtime core real lifted folded → F0Only real → F0NoApply real → F0TailBif real →
    entry.frame.handlers = [] → entry.frame.caught = none → entry.stack = [] →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    ∀ (s t : State World), ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    StatesAgree core lifted s t →
    ∀ (site : FramePlacement core s.frame t.frame) (ins : beam.BeamInstr) (m f : Nat)
      (args : List FullBeam.Src),
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    ins.opcode.val = 179 → ins.args.val = [] →
    Frontend.lowerInstruction site.context s.frame.point.pc ins = some [.nifStart m f args] →
    folded.fetch s.frame.point = some (.reference (.nifStart m f args)) →
    nifLoadedAt runtime s.process.world (.atom m) (.atom f) (.int args.length) = true →
    PlacedOutcome runtime core lifted folded s t

/-- **The `placed` field**: a frame placement at an instruction of `spec`'s opcode and shape, on a
reachable agreeing pair of an admitted program from a handler-free entry, is a continuing site or
a stop site. -/
def PlacedOk (spec : LiftAdmit.OpSpec) : Prop :=
  PlacedInputs →
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry : State World),
    Setting runtime core real lifted folded → F0Only real → F0NoApply real → F0TailBif real →
    entry.frame.handlers = [] → entry.frame.caught = none → entry.stack = [] →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    ∀ (s t : State World), ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    StatesAgree core lifted s t →
    ∀ (site : FramePlacement core s.frame t.frame) (ins : beam.BeamInstr)
      (first : LiftGuard.SourceInstruction) (rest : List LiftGuard.SourceInstruction)
      (instruction : LiftGuard.SourceInstruction),
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    ins.opcode.val = spec.opcode → spec.shape ins →
    LiftGuard.lowerSource site.context s.frame.point.pc ins = some (first :: rest) →
    SourceImage real s.frame.point first instruction →
    folded.fetch s.frame.point = some instruction →
    PlacedOutcome runtime core lifted folded s t


/-- The continuing half of `PlacedOk`. -/
def PlacedCont (spec : LiftAdmit.OpSpec) : Prop :=
  PlacedInputs →
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry : State World),
    Setting runtime core real lifted folded → F0Only real → F0NoApply real → F0TailBif real →
    entry.frame.handlers = [] → entry.frame.caught = none → entry.stack = [] →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    ∀ (s t : State World), ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    StatesAgree core lifted s t →
    ∀ (site : FramePlacement core s.frame t.frame) (ins : beam.BeamInstr)
      (first : LiftGuard.SourceInstruction) (rest : List LiftGuard.SourceInstruction)
      (instruction : LiftGuard.SourceInstruction),
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    ins.opcode.val = spec.opcode → spec.shape ins →
    LiftGuard.lowerSource site.context s.frame.point.pc ins = some (first :: rest) →
    SourceImage real s.frame.point first instruction →
    folded.fetch s.frame.point = some instruction →
    ∀ events s', LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, ContinuingSite runtime folded lifted core s t width

/-- The stop half of `PlacedOk`. -/
def PlacedStop (spec : LiftAdmit.OpSpec) : Prop :=
  PlacedInputs →
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry : State World),
    Setting runtime core real lifted folded → F0Only real → F0NoApply real → F0TailBif real →
    entry.frame.handlers = [] → entry.frame.caught = none → entry.stack = [] →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    ∀ (s t : State World), ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    StatesAgree core lifted s t →
    ∀ (site : FramePlacement core s.frame t.frame) (ins : beam.BeamInstr)
      (first : LiftGuard.SourceInstruction) (rest : List LiftGuard.SourceInstruction)
      (instruction : LiftGuard.SourceInstruction),
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins →
    ins.opcode.val = spec.opcode → spec.shape ins →
    LiftGuard.lowerSource site.context s.frame.point.pc ins = some (first :: rest) →
    SourceImage real s.frame.point first instruction →
    folded.fetch s.frame.point = some instruction →
    (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)

theorem PlacedOk.of_parts {spec : LiftAdmit.OpSpec} (cont : PlacedCont spec) (stop : PlacedStop spec) :
    PlacedOk spec := by
  intro pi World runtime core _inst real lifted folded entry setting allowed noApply tailBif noHandlers uncaught
    empty safe s t reached agree site ins first rest instruction found op shape lowered image fetched
  exact ⟨cont pi runtime core real lifted folded entry setting allowed noApply tailBif noHandlers uncaught empty
      safe s t reached agree site ins first rest instruction found op shape lowered image fetched,
    stop pi runtime core real lifted folded entry setting allowed noApply tailBif noHandlers uncaught empty
      safe s t reached agree site ins first rest instruction found op shape lowered image fetched⟩

set_option hygiene false in
/-- Open a `placed` case: the reference lowering `ref` of `ins`, `op` its opcode's value, the
handler-free state (`clear`, `stackClear`) and safety (`notStuck`). -/
scoped macro "placed_start " mem:term : tactic => `(tactic| (
  intro pi World runtime core _inst real lifted folded entry setting allowed noApply tailBif noHandlers uncaught empty
    safe s t reached agree site ins first rest instruction found op shape lowered image fetched
  simp only [LiftAdmit.specLabel, LiftAdmit.specFuncInfo, LiftAdmit.specIntCodeEnd, LiftAdmit.specCall,
    LiftAdmit.specCallLast, LiftAdmit.specCallOnly, LiftAdmit.specReturn, LiftAdmit.specMove,
    LiftAdmit.specCallExtOnly, LiftAdmit.specLine, LiftAdmit.specTestHeap,
      LiftAdmit.specCallFun, LiftAdmit.specMakeFun,
      LiftAdmit.specCallFun2, LiftAdmit.specJump, LiftAdmit.specAllocate, LiftAdmit.specAllocateHeap,
      LiftAdmit.specDeallocate, LiftAdmit.specInitYregs, LiftAdmit.specGetHd, LiftAdmit.specEqExact, LiftAdmit.specSelectVal] at op shape
  obtain ⟨is, ref, pieces⟩ := f0_lowered_reference (List.mem_map.mpr ⟨_, $mem, op.symm⟩)
    (by simp [LiftAdmit.dataOpcodes, op]) lowered
  obtain ⟨clear, stackClear⟩ :=
    f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached
  have notStuck := safe_not_stuck safe reached))

/-- `move`: the register or constant move site; a `move` never stops (it continues or is stuck). -/
theorem placed_move : PlacedOk LiftAdmit.specMove := by
  placed_start LiftAdmit.mem_move
  obtain ⟨a, b, src, dst, args, srcOk, dstOk, rfl⟩ := lowered_move op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have isMove := image_move image
  subst isMove
  refine ⟨fun events s' moves => ?_, fun noNext => ?_⟩
  · have family : instrFamily (.reference (.exec .move [src] [dst])) = .arith := by
      simp [instrFamily, primFamily]
    have f0src : LiftF0Rows.F0Src a := shape.1 a (by simp [args])
    have xNarrow := NarrowRegisters.xNarrow_of_narrow setting tailBif.narrow site
    by_cases register : ∃ slot, Frontend.register a = some slot
    · -- a register move, X or Y on either side (`LiftB0Frame.move_register_site`)
      obtain ⟨slot, srcReg⟩ := register
      have srcEq : src = .reg slot := by
        simp [Frontend.Context.src, Frontend.source, srcReg] at srcOk
        exact srcOk.symm
      subst srcEq
      have opcode16 : ins.opcode = 64#u16 := UScalar.eq_of_val_eq (by simpa using op)
      have plainA : ∀ r isY ty, a ≠ .TypedReg r isY ty := by
        intro r isY ty same
        rw [same] at f0src
        exact f0src
      have plainB : ∀ r isY ty, b ≠ .TypedReg r isY ty := fun r isY ty =>
        pi.inputs.dstPlain runtime core real lifted folded s.frame t.frame ins _ _ setting allowed site found op args
          r isY ty
      obtain ⟨srcR, rfl, rfl, _⟩ := LiftB0Frame.register_of_decoded srcReg plainA
      obtain ⟨dstR, rfl, rfl, dstSmall⟩ := LiftB0Frame.register_of_decoded dstOk plainB
      obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
        (by rw [opcode16]; with_unfolding_all decide)
      have regs := pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
      have srcRange : srcR.inRange site.state := by
        cases srcR with
        | x r => exact regs (.XReg r) (by simp [args, LiftFrame.Register.operand])
        | y r => exact regs (.YReg r) (by simp [args, LiftFrame.Register.operand])
      have dstRange : dstR.inRange site.state := by
        cases dstR with
        | x r => exact regs (.XReg r) (by simp [args, LiftFrame.Register.operand])
        | y r => exact regs (.YReg r) (by simp [args, LiftFrame.Register.operand])
      have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
      obtain ⟨value, sourceRead⟩ := move_read fetched moves
      exact LiftB0Frame.move_register_site site found op args fetched
        (by simpa [FullBeam.Src.read] using sourceRead) srcRange dstRange dstSmall xNarrow stopAt within offset
    · -- an immediate: no register decodes, so `a` is neither an X nor a Y register
      have immediate : ∀ r, a ≠ .XReg r := by
        intro r same
        subst same
        by_cases small : r.val < 1024
        · exact register ⟨r.val, by simp [Frontend.register, small]⟩
        · simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, small] at srcOk
      have immediateY : ∀ r, a ≠ .YReg r := by
        intro r same
        subst same
        by_cases small : r.val < 1024
        · exact register ⟨1024 + r.val, by simp [Frontend.register, small]⟩
        · simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, small] at srcOk
      by_cases literal : ∃ i, a = .LiteralRef i
      · -- a module literal (the literal-move switch; only into an x register)
        obtain ⟨i, rfl⟩ := literal
        have dstX : ∀ r, b ≠ .YReg r := by
          intro r same
          obtain ⟨r', hr⟩ := shape.2 _ b args
          rcases hr with hx | ⟨_, notLit⟩
          · rw [same] at hx; cases hx
          · exact notLit i rfl
        exact LiftB0Literal.move_literal_ref_f0 pi.inputs pi.consts setting allowed tailBif.recordFree site
          fetched found op args srcOk dstOk dstX lowered rfl
      · exact move_literal_f0 pi.inputs pi.consts setting allowed site fetched family moves found op args f0src
          immediate immediateY (fun i same => literal ⟨i, same⟩) xNarrow srcOk dstOk lowered rfl
  · -- a `move` continues or is stuck
    exfalso
    cases r : FullBeam.Src.read s.frame.regs src with
    | none =>
      cases hstep : LiftGuard.sourceStep runtime folded s with
      | next e s' => exact noNext e s' hstep
      | stuck => exact notStuck hstep
      | done e fin =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, r] at hstep
      | blocked e s' =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, r] at hstep
    | some v =>
      cases hstep : LiftGuard.sourceStep runtime folded s with
      | next e s' => exact noNext e s' hstep
      | stuck => exact notStuck hstep
      | done e fin =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, r, Prim.eval] at hstep
        split at hstep <;> simp_all
      | blocked e s' =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, r, Prim.eval] at hstep
        split at hstep <;> simp_all

/-- `test_heap`: the GC safepoint site (`LiftB0Heap.testHeap_site`); it never stops. -/
theorem placed_testHeap : PlacedOk LiftAdmit.specTestHeap := by
  placed_start LiftAdmit.mem_testHeap
  obtain ⟨heap, live, w, args, need, rfl⟩ := lowered_test_heap op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [LiftHopGeneric.image_gcSafepoint image] at fetched
  refine ⟨fun events s' _ => ?_, fun noNext => ?_⟩
  · have opcode16 : ins.opcode = 16#u16 := UScalar.eq_of_val_eq (by simpa using op)
    obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rw [opcode16]; with_unfolding_all decide)
    have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    exact LiftB0Heap.testHeap_site site setting.links (pi.inputs.uniqueIds core real)
      (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) found opcode16 args need
      fetched stopAt within offset
  · -- the GC safepoint continues
    exfalso
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec] at hstep
      repeat' split at hstep
      all_goals simp_all [Prim.eval]
    | blocked e s' =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec] at hstep
      repeat' split at hstep
      all_goals simp_all [Prim.eval]

/-- `return`: the return site (`return_f0`); on an empty stack it stops (`StopSite.return_exit`). -/
theorem placed_return : PlacedOk LiftAdmit.specReturn := by
  placed_start LiftAdmit.mem_return
  obtain ⟨_, rfl⟩ := lowered_return op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_ret image] at fetched
  refine ⟨fun events s' step => return_f0 pi.inputs setting site fetched step found op, fun noNext => ?_⟩
  have opcode16 : ins.opcode = 19#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨id, binding, targetAt⟩ := return_target site setting.links (pi.inputs.uniqueIds core real)
    (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) found opcode16 stopAt within
    dispatch
  have wide := pi.inputs.wide runtime core real lifted folded s.frame t.frame setting site
  cases read : s.frame.regs 0 with
  | none =>
    exact (notStuck (by
      rw [LiftGuard.source_fetch_reference runtime folded s fetched]
      simp [FullBeam.exec, FullBeam.Src.read, read])).elim
  | some value =>
    cases stack : s.stack with
    | cons caller callers =>
      exfalso
      cases hstep : LiftGuard.sourceStep runtime folded s with
      | next e s' => exact noNext e s' hstep
      | stuck => exact notStuck hstep
      | done e fin =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, FullBeam.Src.read, read, returnValue, returnValues, stack] at hstep
        split at hstep <;> simp_all
      | blocked e s' =>
        rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
        simp [FullBeam.exec, FullBeam.Src.read, read, returnValue, returnValues, stack] at hstep
        split at hstep <;> simp_all
    | nil =>
      have targetRead : (CoreToFullSsa.operand site.entry.params.val id).read t.frame.regs = some value :=
        (site.registers.1 0 (by omega) id binding).symm.trans read
      obtain ⟨ran, stopped⟩ := LiftReverse.StopSite.return_exit agree
        (LiftBranchTrace.Prefix.refl runtime lifted t) fetched (by simpa [FullBeam.Src.read] using read)
        targetAt targetRead stack
      rw [ran]
      exact stopped

set_option hygiene false in
/-- A jump-shaped source step (`jump`, a step `simp` reduces to `next`) neither finishes nor
blocks: the stop branch of `label` / `int_code_end` / `line`. -/
scoped macro "jump_never_stops" : tactic => `(tactic| (
  exfalso
  cases hstep : LiftGuard.sourceStep runtime folded s with
  | next e s' => exact noNext e s' hstep
  | stuck => exact notStuck hstep
  | done e fin =>
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
    simp [FullBeam.exec, jump] at hstep <;> (try split at hstep) <;> simp_all
  | blocked e s' =>
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
    simp [FullBeam.exec, jump] at hstep <;> (try split at hstep) <;> simp_all))

set_option hygiene false in
/-- The common body of the three inert opcodes: the jump site (`JumpPlacedF0`) or no stop. -/
local macro "jump_case" : tactic => `(tactic| (
  have isJump : ins.opcode.val ∈ [1, 3, 153] := by simp [op]
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  obtain rfl := sourceImage_jump image
  refine ⟨fun _ _ _ => pi.jumps runtime core real lifted folded s t ins setting allowed tailBif.codeFits site
    found isJump fetched agree, fun noNext => ?_⟩
  jump_never_stops))

/-- `label`: the jump site; it never stops. -/
theorem placed_label : PlacedOk LiftAdmit.specLabel := by
  placed_start LiftAdmit.mem_label
  obtain rfl := lowered_label (.inl op) ref
  jump_case

/-- `int_code_end`: the jump site; it never stops. -/
theorem placed_intCodeEnd : PlacedOk LiftAdmit.specIntCodeEnd := by
  placed_start LiftAdmit.mem_intCodeEnd
  obtain rfl := lowered_label (.inr (.inl op)) ref
  jump_case

/-- `line`: the jump site; it never stops. -/
theorem placed_line : PlacedOk LiftAdmit.specLine := by
  placed_start LiftAdmit.mem_line
  obtain rfl := lowered_label (.inr (.inr op)) ref
  jump_case

/-- `func_info`: the `function_clause` raise never continues on a handler-free state; it stops
(`FuncInfoStopF0`). -/
theorem placed_funcInfo : PlacedOk LiftAdmit.specFuncInfo := by
  placed_start LiftAdmit.mem_funcInfo
  obtain rfl := lowered_func_info op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_self (.inr (.inl ⟨_, _, _, rfl⟩)) image] at fetched
  refine ⟨fun events s' step => ?_, fun _ => pi.funcInfo runtime core real lifted folded s t ins setting allowed
    site found op fetched clear stackClear agree⟩
  have beam : LiftGuard.sourceStep runtime folded s = s.raise ⟨.error, .atom atomFunctionClause, .nil⟩ := by
    rw [LiftGuard.source_fetch_reference runtime folded s fetched]
    simp [FullBeam.exec, FullBeam.Src.read]
  rw [beam] at step
  exact (raise_exits clear stackClear step).elim

set_option hygiene false in
/-- A local call enters the callee or is stuck: it never stops. -/
local macro "call_never_stops" : tactic => `(tactic| (
  exfalso
  cases hstep : LiftGuard.sourceStep runtime folded s with
  | next e s' => exact noNext e s' hstep
  | stuck => exact notStuck hstep
  | done e fin =>
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
    simp only [FullBeam.exec] at hstep
    split at hstep <;> simp [FullMachine.callLocal, FullMachine.enterCall, TracedStep.prepend] at hstep
  | blocked e s' =>
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
    simp only [FullBeam.exec] at hstep
    split at hstep <;> simp [FullMachine.callLocal, FullMachine.enterCall, TracedStep.prepend] at hstep))

/-- `call`: the local call site (`LocalCallSiteF0`); it never stops. -/
theorem placed_call : PlacedOk LiftAdmit.specCall := by
  placed_start LiftAdmit.mem_call
  obtain ⟨n, lab, spc, args, decoded, byte, rfl⟩ := lowered_call_nontail op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_callLocal image] at fetched
  refine ⟨fun events s' step => pi.inputs.localCall runtime core real lifted folded entry s t s' events site ins n
    lab spc setting allowed tailBif.codeFits noHandlers uncaught empty reached found op args decoded byte lowered
    fetched step, fun noNext => ?_⟩
  call_never_stops

/-- `call_last`: the local tail call site; it never stops. -/
theorem placed_callLast : PlacedOk LiftAdmit.specCallLast := by
  placed_start LiftAdmit.mem_callLast
  obtain ⟨n, lab, spc, args, decoded, byte, rfl⟩ := lowered_call_local (.inl op) ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_callLocal image] at fetched
  refine ⟨fun events s' step => local_tail_f0 pi.inputs setting allowed tailBif.codeFits site found (.inl op)
    args decoded byte fetched step, fun noNext => ?_⟩
  call_never_stops

/-- `call_only`: the local tail call site; it never stops. -/
theorem placed_callOnly : PlacedOk LiftAdmit.specCallOnly := by
  placed_start LiftAdmit.mem_callOnly
  obtain ⟨n, lab, spc, args, decoded, byte, rfl⟩ := lowered_call_local (.inr op) ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_callLocal image] at fetched
  refine ⟨fun events s' step => local_tail_f0 pi.inputs setting allowed tailBif.codeFits site found (.inr op)
    args decoded byte fetched step, fun noNext => ?_⟩
  call_never_stops

/-- `call_ext_only`: the imported tail call site (`call_ext_f0`); it stops when a builtin returns to
an empty stack or raises, or the import is undefined. -/
theorem placed_callExtOnly : PlacedOk LiftAdmit.specCallExtOnly := by
  placed_start LiftAdmit.mem_callExtOnly
  obtain ⟨n, i, m, f, args, imports, byte, rfl⟩ := lowered_call_ext_only op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_callExt image] at fetched
  refine ⟨fun events s' step => call_ext_f0 pi.inputs setting allowed tailBif site
    (applyCallees_of_noApply setting noApply entry) reached agree found op args imports byte fetched clear stackClear
    step, fun noNext => ?_⟩
  have inputs := pi.inputs
  have fetchedAt := fetched
  have opcode16 : ins.opcode = 78#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t setting site ins found (by rw [opcode16]; with_unfolding_all decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  cases sourceRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) with
  | none =>
    exact (notStuck (by
      rw [LiftGuard.source_fetch_reference runtime folded s fetchedAt]
      simp [FullBeam.exec, sourceRead])).elim
  | some values =>
  have beam := import_tail_source (runtime := runtime) fetchedAt sourceRead
  have width : values.length = n.val := by
    rw [mapM_some_length sourceRead]
    simp
  have arity := inputs.arity runtime core real lifted folded s.frame t.frame ins n i stop setting allowed site
    found op args byte stopAt within
  have sameModule : s.currentModule = t.currentModule :=
    site.sourceMod.trans (site.functionMod.trans (congrArg Point.modAtom site.targetPc).symm)
  have unique := inputs.uniqueIds core real
  have fitsRows := inputs.fits runtime core real lifted folded s.frame t.frame setting site
  have targetClear : t.frame.handlers = [] := site.handlers.2.1
  rcases inputs.importResolves runtime core real lifted folded s.frame t.frame site ins n i m f stop setting allowed
      tailBif found op args stopAt within imports byte with
    ⟨ma, fa, imported, rfl, rfl, sourceBuiltin, targetBuiltin, notApply⟩ |
      ⟨callee, spc, tpc, imported, resolves, notApplyFn⟩ |
      ⟨ma, fa, imported, -, -⟩
  rotate_left
  · -- a function of the program: the source enters it, so it continues
    exfalso
    obtain ⟨_, _, sourceExport, _⟩ := resolves
    rw [← width] at sourceExport notApplyFn
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck =>
      rw [beam] at hstep
      simp [invokeExport_of_not_apply _ _ _ _ _ notApplyFn, invokeResolved, sourceExport, enterCall,
        TracedStep.prepend] at hstep
    | done e fin =>
      rw [beam] at hstep
      simp [invokeExport_of_not_apply _ _ _ _ _ notApplyFn, invokeResolved, sourceExport, enterCall,
        TracedStep.prepend] at hstep
    | blocked e s' =>
      rw [beam] at hstep
      simp [invokeExport_of_not_apply _ _ _ _ _ notApplyFn, invokeResolved, sourceExport, enterCall,
        TracedStep.prepend] at hstep
  · -- `apply`: the row would end in `TailCallApply`, which the narrow build has none of
    exfalso
    obtain ⟨_, _, _, _, finished, closedAt⟩ := LiftF0Import.call_ext_only_closes_apply found opcode16 args
      imported dispatch site.active site.prefixAt
    obtain ⟨fn, fnMem, rowMem⟩ := LiftF0Import.row_mem site
    exact tailBif.noTailApply fn fnMem site.row rowMem _ _ _
      (LiftF0Import.row_term_of_closed site fitsRows stopAt within dispatch finished closedAt (fun _ => rfl))
  have exports : (folded.tables.exports ma.val fa.val n.val = .builtin ∧
      lifted.tables.exports ma.val fa.val n.val = .builtin) ∨
      (folded.tables.exports ma.val fa.val n.val = .undefined ∧
        lifted.tables.exports ma.val fa.val n.val = .undefined) := .inl ⟨sourceBuiltin, targetBuiltin⟩
  obtain ⟨ids, readArgs, finished, closedAt⟩ := call_ext_only_closes found opcode16 args imported
    (fun _ _ => nofun) dispatch site.active site.prefixAt
  obtain ⟨tail, lowered, targetAt⟩ :=
    closed_target site setting.links unique fitsRows stopAt within dispatch finished closedAt (fun _ => rfl)
  have tailShape : tail = .reference (.control
      (.callImport ma.val fa.val (ids.val.map (CoreToFullSsa.operand site.entry.params.val)) .tail)) := by
    simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term] at lowered
    exact lowered.symm
  rw [tailShape] at targetAt
  have targetRead := (LiftReachableFrames.collected_reads (LiftReachableFrames.collected_args readArgs)
    site.registers byte arity).trans sourceRead
  rcases exports with ⟨sourceBuiltin, targetBuiltin⟩ | ⟨sourceUndefined, targetUndefined⟩
  · rw [← width] at sourceBuiltin targetBuiltin notApply
    cases invoked : runtime.bifStep s.process.world s.currentModule ma.val fa.val values with
    | mk outcome rest =>
      obtain ⟨world, trace⟩ := rest
      cases outcome with
      | returned value =>
        cases stack : s.stack with
        | nil =>
          exact LiftReverse.StopSite.import_tail_return fetchedAt sourceRead targetAt targetRead
            sourceBuiltin targetBuiltin notApply invoked agree sameModule stack
        | cons caller callers =>
          exfalso
          have callResult : runtime.callBif (s.charge runtime 1).2.process (s.charge runtime 1).2.currentModule
              ma.val fa.val values =
              (.returned value, { (s.charge runtime 1).2.process with world }, trace) := by
            have w : (s.charge runtime 1).2.process.world = s.process.world := by
              simp only [State.charge]
            have cm : (s.charge runtime 1).2.currentModule = s.currentModule := by
              simp only [State.charge, State.currentModule]
            apply Runtime.callBif_of_bifStep
            rw [w, cm]; exact invoked
          have chargedStack : (s.charge runtime 1).2.stack = s.stack := by
            simp only [State.charge]
          cases hstep : LiftGuard.sourceStep runtime folded s with
          | next e s' => exact noNext e s' hstep
          | stuck => exact notStuck hstep
          | done e fin =>
            rw [beam] at hstep
            cases writes : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) [value] <;>
              simp [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, sourceBuiltin, callResult, returnCall, returnValue, returnValues, chargedStack,
                stack, writes, TracedStep.prepend] at hstep
          | blocked e s' =>
            rw [beam] at hstep
            cases writes : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) [value] <;>
              simp [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, sourceBuiltin, callResult, returnCall, returnValue, returnValues, chargedStack,
                stack, writes, TracedStep.prepend] at hstep
      | raised exc =>
        obtain ⟨events, final, exits⟩ :=
          unwind_done { (s.charge runtime 1).2.process with world } exc s.stack s.frame clear stackClear
        exact LiftReverse.StopSite.import_tail_raise fetchedAt sourceRead targetAt targetRead
          sourceBuiltin targetBuiltin notApply invoked agree sameModule clear targetClear exits
  · rw [← width] at sourceUndefined targetUndefined notApply
    obtain ⟨events, final, exits⟩ :=
      unwind_done (s.charge runtime 1).2.process ⟨.error, .atom atomUndef, .nil⟩ s.stack s.frame clear
        stackClear
    exact LiftReverse.StopSite.import_tail_undefined fetchedAt sourceRead targetAt targetRead
      sourceUndefined targetUndefined notApply agree clear targetClear exits

/-- The dispatch of an admitted `jump Label` that closed nothing in error resolved the label. -/
theorem jump_resolved {state after : BeamcCore.Lift.ssa.lift.FnLift} {input : BeamcCore.Lift.ssa.lift.LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {l : U32}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 61#u16)
    (argsL : ins.args.val = [.Label l])
    (run : BeamcCore.Lift.ssa.lift.FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ dest args, BeamcCore.Lift.ssa.lift.FnLift.target state input l index = ok (.Ok (dest, args)) := by
  unfold BeamcCore.Lift.ssa.lift.FnLift.lift_instr at run
  obtain ⟨ins', indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, insEq⟩ := vidx_ok _ _ _ indexed
  obtain rfl : ins = ins' := Option.some.inj (found.symm.trans (by rw [insEq]; exact List.getElem?_eq_getElem inside))
  rw [opcode] at run
  reduce_at run
  obtain ⟨ba, baRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨lab, labRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, rRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, baEq⟩ := vidx_ok _ _ _ baRun
  have baIs : ba = .Label l := by
    have : ins.args.val[0]? = some (.Label l) := by rw [argsL]; rfl
    rw [List.getElem?_eq_getElem (by rw [argsL]; simp)] at this
    exact baEq.trans (Option.some.inj this)
  subst baIs
  simp only [BeamcCore.Lift.ssa.lift.label_of] at labRun
  obtain rfl := Result.ok_injective labRun
  cases r with
  | Ok val => exact ⟨val.1, val.2, rRun⟩
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

/-- A lifted `jump Label` resolves the label's target and closes the active row with the jump. -/
private theorem jump_terminates {state after : BeamcCore.Lift.ssa.lift.FnLift}
    {input : BeamcCore.Lift.ssa.lift.LiftInput} {index block skip : Usize} {ins : beam.BeamInstr} {l : U32}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 61#u16)
    (operand : ins.args.val = [.Label l])
    (run : BeamcCore.Lift.ssa.lift.FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ target args, BeamcCore.Lift.ssa.lift.FnLift.target state input l index = ok (.Ok (target, args)) ∧
      BeamcCore.Lift.ssa.lift.FnLift.terminate state (.Jump target args) = ok after := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [BeamcCore.Lift.ssa.lift.FnLift.lift_instr, indexed, bind_ok, opcode] at run
  obtain ⟨arg, argAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨status, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, argEq⟩ := vidx_ok _ _ _ argAt
  have argIs : arg = .Label l := by
    have : ins.args.val[0]? = some (.Label l) := by rw [operand]; rfl
    rw [List.getElem?_eq_getElem (by rw [operand]; simp)] at this
    exact argEq.trans (Option.some.inj this)
  subst argIs
  simp only [BeamcCore.Lift.ssa.lift.label_of] at decoded
  obtain rfl := Result.ok_injective decoded
  cases status with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok edge =>
    obtain ⟨target, args⟩ := edge
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, alloc.vec.Vec.deref_mut,
      ssa.lift.finish_jump, uncurry_apply_pair] at run
    obtain ⟨⟨out, cur⟩, closed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨target, args, resolved, ?_⟩
    simp only [BeamcCore.Lift.ssa.lift.FnLift.terminate, lift, bind_ok, alloc.vec.Vec.deref_mut,
      uncurry_apply_pair]
    rw [closed, bind_ok]
    rfl

/-- `jump Label`: the placed row ends in a `Jump` to the label's block, and source and lifted land
at the label (`EDGE-LABEL-LANDING`, as the fall-through edge does); any label, the `func_info` one
included (`REFERENCE-F0-RAISE`). A jump never stops. -/
theorem placed_jump : PlacedOk LiftAdmit.specJump := by
  placed_start LiftAdmit.mem_jump
  obtain ⟨arg, pcT, argsEq, jt, rfl⟩ := lowered_jump op ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  obtain rfl := sourceImage_jump image
  obtain ⟨l, argsL⟩ := shape
  have argIs : arg = .Label l := by
    rw [argsL] at argsEq
    exact (List.cons.inj argsEq).1.symm
  subst argIs
  refine ⟨fun _ _ _ => ?_, fun noNext => by jump_never_stops⟩
  have opcode16 : ins.opcode = 61#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨id, arguments, resolved⟩ := jump_resolved found opcode16 argsL dispatch
  have rowInside : site.current.val < site.state.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp site.prefixAt).1
  obtain ⟨after', output, dispatched, finished, closedAt, termIs⟩ :=
    LiftRegisters.jump_dispatch site.state site.lifted.input site.bytecode site.block found opcode16
      (by rw [argsL]; rfl) site.active rowInside resolved
  obtain rfl : after' = after := by
    have h := dispatched.symm.trans dispatch
    exact (Prod.mk.inj (Result.ok_injective h)).2
  have fits := pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.rMax, U32.numBits] at this
    omega
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [finished]; nofun) (List.getElem?_eq_some_iff.mp closedAt).1 bounded
  -- the jump closes the active row: the prefix row with the jump
  obtain ⟨id', arguments', resolved', terminated⟩ := jump_terminates found opcode16 argsL dispatch
  rw [resolved] at resolved'
  cases Result.ok_injective resolved'
  obtain ⟨rowOut, _, _, _⟩ := LiftMixed.terminate_row terminated site.active site.prefixAt
  rw [← final, site.originalAt] at rowOut
  have shapeEq : site.original = { site.prefixRow with term := .Jump id arguments } := Option.some.inj rowOut
  obtain ⟨b, named, idAt, present, edge⟩ := LiftF0Rows.target_edge resolved
  obtain ⟨destination, destRow, destReached⟩ := site.jump_target_reached shapeEq idAt present
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := pi.inputs.uniqueIds core real
  have located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base :=
    LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨dest', finalDest, moved, header, rankEq, finalDestRow, params, finalInstrs, movedLen, arity,
    targetAt⟩ := site.stop_fetch_landing setting.links located fits shapeEq destRow destReached
  have edgeAt : (LiftMixed.termEdges site.original.term)[0]? = some (id, arguments) := by
    simp [shapeEq, LiftMixed.termEdges]
  have listed : ∀ (st : BeamcCore.Lift.ssa.lift.FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      BeamcCore.Lift.ssa.lift.FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → l ∈ e0.edges.val :=
    fun _ _ run => LiftJumpEdges.jump_edges found opcode16 run (a := .Label l) (by rw [argsL]; rfl)
      (by simp [BeamcCore.Lift.ssa.lift.label_of])
  obtain ⟨pc, destination', final, dense, writes, pcAt, destRow', _, rankD, finalRow, _, _, readOk, path,
      pending⟩ :=
    LiftHopGeneric.edge_label_landing LiftHopGeneric.edgeArgsRead LiftHopGeneric.placementEntered setting
      tailBif.codeFits site stopAt within found (by rw [opcode16]; decide) (by rw [opcode16]; decide) named
      idAt present edge listed edgeAt t.frame.regs (fun _ _ => rfl)
  obtain rfl := Option.some.inj (destRow.symm.trans destRow')
  have denseEq : dense = dest' := UScalar.eq_of_val_eq (by rw [rankD, rankEq])
  subst denseEq
  obtain rfl := Option.some.inj (finalRow.symm.trans finalDestRow)
  have pcEq : pc = pcT := by
    have : site.context.jumpTarget (.Label l) = some pc := by
      simp only [Frontend.Context.jumpTarget]
      split
      · rename_i zero
        exfalso
        simp [Frontend.Context.jumpTarget, zero] at jt
      · exact pcAt
    exact Option.some.inj (this.symm.trans jt)
  subst pcEq
  have startAt : (((t.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) t.frame.regs)).atPc
      (CoreToFullSsa.blockPc site.fn site.base dense.val)).frame).point =
        ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ := by
    simp only [State.atPc, State.withRegs]
    rw [site.targetPc]
  have destination'' : LiftMixed.PendingBlockLabel core (s.atPc pc).frame _ := pending
  refine ⟨some ((final.instrs.val.length - destination.instrs.val.length) + 1), .placed site
    (.jumpToLabel (count := final.instrs.val.length - destination.instrs.val.length) fetched targetAt readOk ?_
      (Or.inr destination''))⟩
  convert path _ startAt using 2
  all_goals simp only [State.atPc, State.withRegs]

end BeamcProofs.Top.LiftF0Sites
