import BeamcProofs.Top.ApplyCallees
import BeamcProofs.Top.LiftB0FunCalls
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftHopF0EntryLift

/-! # PR-D: the BEAM `apply` (112) and `apply_last` (113) sites on F0 (`SwitchPending.opsFree`)

A placed `apply` / `apply_last` of a reachable unhandled state that continues reads two atoms (a
non-atom raises `badarg` and exits, `apply_op_continues`), and is a continuing site
(`LocalStepSite.applyOp`) from the lift-level sites `LiftB0FunCalls.apply_op_site` /
`apply_last_op_site`, given:

* the narrow rows' fit (`UniqueIds`, `PlacementFits`, `EntryTypesF0`);
* the one named input for where a dynamic call goes, `APPLY-CALLEE-AGREE` at the agreeing pairs
  (`LiftF0Sites.ApplyCallees`, its `op` field; owner V5, `ApplyCalleeF0`).

The two statements are the named inputs the switch that admits 112 / 113 (E1 #1604) consumes at its
dispatch, discharged here (`applySiteF0_of`, `applyLastSiteF0_of`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {World : Type}

/-- **A continuing `apply` reads two atoms and its arguments** on a state without handlers or
protected continuations: a non-atom module or function raises `badarg`, which exits. -/
theorem apply_op_continues {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s s' : State World} {events : Trace} {a b : Nat} {args : List FullBeam.Src} {mode : CallMode}
    (fetched : source.fetch s.frame.point = some (.reference (.apply (.reg a) (.reg b) args mode)))
    (clear : s.frame.handlers = []) (stackClear : ∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = [])
    (step : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ m f values, s.frame.regs a = some (.atom m) ∧ s.frame.regs b = some (.atom f) ∧
      args.mapM (FullBeam.Src.read s.frame.regs) = some values := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at step
  cases ha : s.frame.regs a with
  | none => simp [FullBeam.exec, FullBeam.Src.read, ha] at step
  | some mv =>
    cases hb : s.frame.regs b with
    | none => simp [FullBeam.exec, FullBeam.Src.read, ha, hb] at step
    | some fv =>
      cases hv : args.mapM (FullBeam.Src.read s.frame.regs) with
      | none => simp [FullBeam.exec, FullBeam.Src.read, ha, hb, hv] at step
      | some values =>
        simp only [FullBeam.exec, FullBeam.Src.read, ha, hb, hv, FullMachine.apply] at step
        obtain ⟨_, step⟩ := LiftF0Sites.prepend_next step
        split at step
        · exact ⟨_, _, values, rfl, rfl, rfl⟩
        · exact (LiftF0Sites.raise_exits (s := (s.charge runtime 1).2) clear stackClear step).elim

/-- **Named input (PR-D, consumed by the switch that admits `apply`):** a placed `apply` (112) of a
reachable unhandled agreeing pair that continues is a continuing site. -/
def ApplySiteF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry s t s' : State World) (events : Trace) (site : FramePlacement core s.frame t.frame)
    (ins : beam.BeamInstr) (n : U64) (stop : Usize),
    Setting runtime core real lifted folded →
    LiftF0Sites.ApplyCallees runtime core lifted folded entry →
    BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    StatesAgree core lifted s t →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode = 112#u16 →
    ins.args.val = [.Unsigned n] → n.val ≤ 255 → n.val + 1 < site.state.lay.nx.val →
    site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    folded.fetch s.frame.point = some (.reference
      (.apply (.reg n.val) (.reg (n.val + 1)) ((List.range n.val).map FullBeam.Src.reg) (.keep 0))) →
    s.frame.handlers = [] → s.frame.caught = none →
    (∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = []) →
    LiftGuard.sourceStep runtime folded s = .next events s' →
    ∃ width, ContinuingSite runtime folded lifted core s t width

/-- **Named input (PR-D):** a placed `apply_last` (113) of a reachable unhandled agreeing pair that
continues is a continuing site. -/
def ApplyLastSiteF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry s t s' : State World) (events : Trace) (site : FramePlacement core s.frame t.frame)
    (ins : beam.BeamInstr) (n frameSize : U64) (stop : Usize),
    Setting runtime core real lifted folded →
    LiftF0Sites.ApplyCallees runtime core lifted folded entry →
    BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s →
    StatesAgree core lifted s t →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode = 113#u16 →
    ins.args.val = [.Unsigned n, .Unsigned frameSize] → n.val ≤ 255 → n.val + 1 < site.state.lay.nx.val →
    site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    folded.fetch s.frame.point = some (.reference
      (.apply (.reg n.val) (.reg (n.val + 1)) ((List.range n.val).map FullBeam.Src.reg) .tail)) →
    s.frame.handlers = [] →
    (∀ c ∈ s.stack, c.callHandler = none ∧ c.frame.handlers = []) →
    LiftGuard.sourceStep runtime folded s = .next events s' →
    ∃ width, ContinuingSite runtime folded lifted core s t width

/-- The values of an `apply` (112) placement fit `u32` with one to spare: the dispatch allocates
its result and keeps the placement's values, and the linked lift's values fit (`EntryTypesF0`). -/
theorem apply_values_fit (types : EntryTypesF0) {core : ssa.SsaProgram} [ProgOf core]
    {s t : Frame} (site : FramePlacement core s t) {ins : beam.BeamInstr} {stop : Usize}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 112#u16)
    (fitsRows : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    site.state.val_types.val.length + 1 < 2 ^ 32 := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have grown := LiftB0FunCalls.apply_values_grow site found opcode fitsRows dispatch
  obtain ⟨_, _, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have kept := (site.lifted.emitsIn_kept emission).1.length_le
  have total := types site.lifted
  have hmax : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  rw [hmax] at total
  omega

/-- **`ApplySiteF0`, proved.** -/
theorem applySiteF0_of (unique : UniqueIds) (fits : PlacementFits) (types : EntryTypesF0) : ApplySiteF0 := by
  intro World runtime core _ real lifted folded entry s t s' events site ins n stop setting callees reached
    agree found opcode args byte xBank stopAt within fetched clear uncaught stackClear step
  obtain ⟨m, f, values, mRead, fRead, valuesRead⟩ := apply_op_continues fetched clear stackClear step
  exact LiftB0FunCalls.apply_op_site site setting.links (unique core real)
    (fits runtime core real lifted folded s.frame t.frame setting site) (apply_values_fit types site found opcode (fits runtime core real lifted folded s.frame t.frame setting site) stopAt within)
    stopAt within found opcode args byte xBank fetched clear uncaught mRead fRead valuesRead agree
    (fun modOp funOp operands targetMode targetAt targetRead modRead funRead =>
      callees.op s t t m f n.val (n.val + 1) _ (.keep 0) values modOp funOp operands targetMode reached agree
        (LiftBranchTrace.Prefix.refl runtime lifted t) fetched mRead fRead valuesRead targetAt targetRead modRead
        funRead)

/-- **`ApplyLastSiteF0`, proved.** -/
theorem applyLastSiteF0_of (unique : UniqueIds) (fits : PlacementFits) : ApplyLastSiteF0 := by
  intro World runtime core _ real lifted folded entry s t s' events site ins n frameSize stop setting callees
    reached agree found opcode args byte xBank stopAt within fetched clear stackClear step
  obtain ⟨m, f, values, mRead, fRead, valuesRead⟩ := apply_op_continues fetched clear stackClear step
  exact LiftB0FunCalls.apply_last_op_site site setting.links (unique core real)
    (fits runtime core real lifted folded s.frame t.frame setting site)
    stopAt within found opcode args byte xBank fetched mRead fRead valuesRead agree
    (fun modOp funOp operands targetMode targetAt targetRead modRead funRead =>
      callees.op s t t m f n.val (n.val + 1) _ .tail values modOp funOp operands targetMode reached agree
        (LiftBranchTrace.Prefix.refl runtime lifted t) fetched mRead fRead valuesRead targetAt targetRead modRead
        funRead)

end BeamcProofs.Top.LiftHopGeneric
