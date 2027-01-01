import BeamcProofs.Top.LiftBitSizeSite
import BeamcProofs.Top.LiftHopF0FrameLayout
import BeamcProofs.Top.LiftMarkedBif

/-! # A marked size call returns (G4 `binary`, opcodes 10 and 124)

`placed_marked`: at a placed instruction whose row the lifter marks (`bif_total`), the source's primitive does not
fail. The placement and the typed registers of the source (`LiftTypedStep.typed_reachable`) speak of one row
(`Spot.row_of`), so the registers have the types the lifter found before it dropped the edge.

`total_size_returns` is `LiftBitSizeSite.TotalSizeReturns` from it. -/

set_option maxHeartbeats 3000000

namespace BeamcProofs.Top.LiftTotalSize

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed (ProgOf FramePlacement)
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames (GuardEffect)
open BeamcProofs.Top.LiftExecOutcome (ne_stuck_of_next)
open BeamcProofs.Top.LiftHopGeneric (RealLift Setting)
open BeamcProofs.Top.LiftMarkedBif
open BeamcProofs.Top.LiftOpcodeSites (PlacedAt)
open BeamcProofs.Top.LiftTypedFunction (Flow)
open BeamcProofs.Top.LiftTypedModule
open BeamcProofs.Top.LiftTypedRegs
open BeamcProofs.Top.LiftTypedRun
open BeamcProofs.Top.LiftTypedStep

open private scanl_strict width_pos from BeamcProofs.Top.DecodeProj

variable {World : Type}

/-! ## One row -/

/-- A later instruction starts at a later offset. -/
theorem offsets_lt {m : beam.BeamModule} {j i u v : Nat} (lt : j < i)
    (atJ : (Frontend.instructionOffsets m)[j]? = some u) (atI : (Frontend.instructionOffsets m)[i]? = some v) :
    u < v := by
  have first : (m.code.val.scanl (fun pc ins => pc + Frontend.instructionWidth m ins) 0)[j]? = some u := by
    rw [← atJ]; simp only [Frontend.instructionOffsets, List.getElem?_toArray]
  have second : (m.code.val.scanl (fun pc ins => pc + Frontend.instructionWidth m ins) 0)[i]? = some v := by
    rw [← atI]; simp only [Frontend.instructionOffsets, List.getElem?_toArray]
  exact scanl_strict (Frontend.instructionWidth m) (width_pos m) m.code.val 0 j i u v lt first second

/-- A point that is the start of instruction `i` is the first piece of row `i`. -/
theorem Spot.row_of {program : ssa.SsaProgram} {real : RealLift program} {point : Point} {P : Place}
    (spot : Spot real point P) {i : Nat} (start : P.ctx.offsets[i]? = some point.pc) : P.i = i ∧ P.k = 0 := by
  have low := spot.row.start
  have high := spot.row.next
  have inside := spot.inside
  have pc := spot.pc
  rw [spot.module.offsets] at start low high
  have notBefore : ¬ i < P.i := fun lt => by
    have := offsets_lt lt start low
    omega
  have notAfter : ¬ P.i < i := fun lt => by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt) with later | same
    · have := offsets_lt later high start
      omega
    · have at' : P.i + 1 = i := same
      rw [at'] at high
      have := Option.some.inj (high.symm.trans start)
      omega
  have same : P.i = i := by omega
  rw [same] at low
  have base := Option.some.inj (low.symm.trans start)
  exact ⟨same, by omega⟩

/-! ## The placement's module -/

section
variable {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}

/-- The placement's module is a module of the program, under the placement's context. -/
theorem site_module {s t : Frame} (site : FramePlacement core s t)
    (prog : ProgOf.prog core = some real.source) :
    ∃ mi pieces, ModuleAt real mi site.lifted.input.m site.context pieces := by
  obtain ⟨mi, at', context⟩ := site.contextOrigin _ prog
  have at' : real.beam.modules.val[mi]? = some site.lifted.input.m := at'
  have context : Frontend.moduleContext real.link site.lifted.input.m
      (moduleLiterals real.link real.beam.modules.val mi) = some site.context := context
  obtain ⟨m, _, ctx, pieces, _, here, _⟩ := module_at real (List.getElem?_eq_some_iff.mp at').1
  have modules : m = site.lifted.input.m := Option.some.inj (here.at'.symm.trans at')
  subst modules
  have contexts : ctx = site.context := Option.some.inj (here.context.symm.trans context)
  subst contexts
  exact ⟨mi, pieces, here⟩

/-- Two indices of one module are one index. -/
theorem module_index {i j : Nat} {m : beam.BeamModule} {ctx : Frontend.Context}
    {pieces : List (List LiftGuard.SourceInstruction)} (here : ModuleAt real i m ctx pieces)
    (there : real.beam.modules.val[j]? = some m) : i = j := by
  have run := here.context
  unfold Frontend.moduleContext at run
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
  obtain ⟨_, named, _⟩ := run
  exact LiftHopGeneric.projected_atoms_distinct real.projects
    (by rw [plan_program real]; exact here.at') (by rw [plan_program real]; exact there) named named

/-- The placement's function, with its analyses. -/
theorem site_function (fits : Fits real) {s t : Frame} (site : FramePlacement core s t)
    (prog : ProgOf.prog core = some real.source) {mi : Nat} {ctx : Frontend.Context}
    {pieces : List (List LiftGuard.SourceInstruction)} (here : ModuleAt real mi site.lifted.input.m ctx pieces) :
    ∃ F : Analyses, FnAt real mi site.lifted.input.m F ∧ F.ready = site.lifted.ready := by
  obtain ⟨info, prepared, origin⟩ := site.lifted.preparedRow
  obtain ⟨plan, plans, member, moduleAt, _, _⟩ := origin _ prog
  have plans : ssa.program.lift_prepare real.beam = ok (.Ok plan) := plans
  have planIs : plan = real.plan :=
    Aeneas.Std.core.result.Result.Ok.inj (Result.ok_injective (plans.symm.trans real.prepares))
  subst planIs
  have index : mi = info.module.val := module_index here moduleAt
  obtain ⟨F, _, _, ready, fn⟩ := fn_at (input := site.lifted.input) fits here.at' member index.symm rfl prepared
  exact ⟨F, fn, ready⟩

end

/-! ## The marked call -/

variable {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- **A placed instruction that the lifter marks does not fail**, given `StateHeld` directly
(works under both deterministic `Reachable` and `Sync`-closed `ReachableSync`). -/
theorem placed_marked_held (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (marked : MarkedReturns runtime real) (notLabel : op ≠ 1) (notEnd : op ≠ 3) {prim : Prim}
    {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    (is : instruction = .reference (.exec prim srcs dsts fail)) {values : List FullVal}
    (read : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values) {effect : GuardEffect}
    (row : FnLift.eff p.site.state p.site.bytecode = ok effect) (total : effect.bif_total = true)
    (held : LiftHeldRegs.StateHeld (Held real) s)
    (exc : Exception) (process' : Process World) (trace : Trace) :
    prim.eval runtime s.currentModule s.process values ≠ .failed exc process' trace := by
  have fold := p.setting.fold
  subst fold
  have fits : Fits real := ⟨p.shape.toPlainBytecode, p.shape.ranges⟩
  have fetched : real.folded.fetch s.frame.point = some (.reference (.exec prim srcs dsts fail)) := by
    rw [p.fetched, is]
  obtain ⟨P, spot, good⟩ := held.regs (by rw [fetched]; exact Option.some_ne_none _)
  -- the placement is at `P`
  obtain ⟨mi, pieces, here⟩ := site_module p.site p.setting.prog
  obtain ⟨_, moduleIs, contextIs, _⟩ := module_unique spot.module here (spot.atom.trans p.site.sourceMod)
  obtain ⟨rowIs, first⟩ := Spot.row_of spot (i := p.site.bytecode.val) (by rw [contextIs]; exact p.site.sourcePc)
  have insIs : P.ins = p.ins := by
    have code := spot.code
    rw [moduleIs, rowIs] at code
    exact Option.some.inj (code.symm.trans p.found)
  -- its function
  have hereP : ModuleAt real P.mi p.site.lifted.input.m P.ctx P.pieces := by
    rw [← moduleIs]
    exact spot.module
  obtain ⟨F, fn, readyIs⟩ := site_function fits p.site p.setting.prog hereP
  rw [← moduleIs] at fn
  have range := LiftHopGeneric.placement_in_range p.site p.stopAt p.within
  have covers : Covers F P.i := by
    rw [← readyIs, fn.passes.readyFi, ← rowIs] at range
    exact range
  -- its row
  have tables := (LiftEdgeProduction.site_tables p.site.lifted p.site.emission).trans p.site.lifted.startTables
  rw [← readyIs] at tables
  have starts : p.site.state.fi.start = F.pruned.fi.start := by
    have same : p.site.state.fi.start = F.ready.fi.start := congrArg (fun x => x.1) tables
    rw [same, fn.passes.readyFi, fn.passes.prunedFi, fn.passes.baseFi]
  have effects : p.site.state.effs = F.pruned.effs := by
    have same : p.site.state.effs = F.ready.effs := congrArg (fun x => x.2.1) tables
    rw [same, fn.passes.readyEffs]
  have pruned : FnLift.eff F.pruned p.site.bytecode = ok effect := by
    rw [← row]
    unfold FnLift.eff
    rw [starts, effects]
  -- the types there
  rcases good with ⟨_, last⟩ | ⟨_, all⟩
  · rw [insIs, p.opcode] at last
    omega
  obtain ⟨types, flow, _, whole⟩ := all F fn covers
  obtain ⟨u, e, e0, atU, readE, run, _, _, _, mark⟩ := fn.passes.visit flow
  have sameU : u = p.site.bytecode := UScalar.eq_of_val_eq (atU.trans rowIs)
  rw [sameU] at readE run
  have sameE : e = effect := Result.ok_injective (readE.symm.trans pruned)
  rw [sameE] at mark
  obtain ⟨r, ty, x, typeIs, typeAt, has⟩ := mark total
  exact marked s.frame.point P F p.site.bytecode effect e0 r ty prim srcs dsts fail spot fn covers rowIs.symm pruned
    run total typeIs fetched s.process s.frame.regs values read
    (fun k slot v on slotIs readV => whole first r.val k ⟨x, typeAt, has k on⟩ (fun none' => none') slot slotIs v
      readV) exc process' trace

/-- **A placed instruction that the lifter marks does not fail.** -/
theorem placed_marked (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (marked : MarkedReturns runtime real) (notLabel : op ≠ 1) (notEnd : op ≠ 3) {prim : Prim}
    {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    (is : instruction = .reference (.exec prim srcs dsts fail)) {values : List FullVal}
    (read : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values) {effect : GuardEffect}
    (row : FnLift.eff p.site.state p.site.bytecode = ok effect) (total : effect.bif_total = true)
    (exc : Exception) (process' : Process World) (trace : Trace) :
    prim.eval runtime s.currentModule s.process values ≠ .failed exc process' trace := by
  have fold := p.setting.fold
  have fits : Fits real := ⟨p.shape.toPlainBytecode, p.shape.ranges⟩
  exact placed_marked_held p marked notLabel notEnd is read row total
    (typed_reachable fits marked p.clean (fold ▸ p.exported) (fold ▸ p.reached)) exc process' trace

/-- **`TotalSizeReturns`.** -/
theorem total_size_returns (gc : Bool) : LiftBitSizeSite.TotalSizeReturns gc := by
  intro World runtime core _ real lifted folded entry s t instruction p m n src dsts fail x effect is read row total
    exc raised
  have marked : MarkedReturns runtime real :=
    marked_returns p.setting.atoms.names
  have fetched : folded.fetch s.frame.point = some (.reference (.exec (.callSizeBif m n) [src] dsts fail)) := by
    rw [p.fetched, is]
  have runs := LiftBitSizeSite.runs_as_call fetched read (LiftCleanEntry.resumed_not_stuck p.safe p.reached)
  have never := placed_marked p marked (by cases gc <;> decide) (by cases gc <;> decide) is
    (values := [x]) (by simp [read]) row total exc
  rcases invoked : runtime.bifCall s.process s.currentModule m n [x] with ⟨outcome, world, trace⟩
  rw [invoked] at raised
  have raised : outcome = .raised exc := raised
  rw [raised] at invoked
  refine never { s.process with world } trace ?_
  rw [runs]
  simp only [Prim.eval, Runtime.callBif_of_bifStep invoked]

end BeamcProofs.Top.LiftTotalSize
