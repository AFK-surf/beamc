import BeamcProofs.Sim.BeamToSsa.LiftEdgeProduction
import BeamcProofs.Sim.BeamToSsa.LiftPushEdges

/-! The entry stack of a handler block, from the production handler analysis:
a `try` or `catch` cursor records its stack after the push at its handler
label's block. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftPushLandings

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open LiftHandlerAnalysis (Stack Recorded LabelBlock)
open LiftEdgeProduction (site_analysis handlers_tables label_tables)
open Spec FullMachine BeamcProofs.Opt.Extracted LiftMixed

/-- At a `try` or `catch` cursor, the schedule start's entry table holds, at
the handler label's block, the cursor's stack after its effect. -/
theorem push_entry_production {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : FramePlacement core s t)
    (width : site.state.bstart.val.length ≤ U32.max)
    {st0 : Stack} {stop : Usize} (entered : Recorded site.state site.block.val st0)
    (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {siteIns : beam.BeamInstr} (siteRead : site.lifted.input.m.code.val[site.bytecode.val]? = some siteIns)
    (isPush : siteIns.opcode = 104#u16 ∨ siteIns.opcode = 62#u16)
    {a : beam.BeamArg} {handler : U32} (labelArg : siteIns.args.val[1]? = some a)
    (labelOf : ssa.lift.label_of a = ok handler)
    {target : Usize} (named : LabelBlock site.state handler target) :
    ∃ (e : BeamcCore.Lift.ssa.lift.Eff) (st' : Stack), FnLift.eff site.state site.bytecode = ok e ∧
      FnLift.apply_stack site.state.hstack e = ok (true, st') ∧
      site.lifted.start.entry_state.val[target.val]? = some (some st') := by
  obtain ⟨fin, layout, _, analysed, same, rows, recorded, finStart, finStop, labelPlain, continues⟩ :=
    site_analysis site width entered sourceStop inside.le
  have startSame : analysisTables site.lifted.start = analysisTables fin :=
    (LiftEdgeProduction.site_tables site.lifted site.emission).symm.trans same
  have sitePush : ∀ e, FnLift.eff fin site.bytecode = ok e → ∃ y isCatch, e.push = some (y, handler, isCatch) := by
    intro e read
    obtain ⟨e0, run0, _, push0, _⟩ := rows site.bytecode e read
    obtain ⟨y, isCatch, pushed⟩ := LiftPushEdges.push_label siteRead isPush run0 labelArg labelOf
    exact ⟨y, isCatch, push0.trans pushed⟩
  have open' : site.state.cur ≠ none := by rw [site.active]; exact Option.some_ne_none _
  obtain ⟨e, st', read, apply, entry⟩ := LiftHandlerEntry.entry_stack_of_push site.lifted site.emission open'
    analysed (handlers_tables startSame).symm (congrArg (fun x => x.2.2.2.2.2.1) startSame)
    (congrArg (fun x => x.2.2.1) startSame) recorded finStart finStop labelPlain continues inside sitePush
    (label_tables same named)
  have effEq : FnLift.eff site.state site.bytecode = FnLift.eff fin site.bytecode := by
    have start : site.state.fi.start = fin.fi.start := congrArg (fun x => x.1) same
    have effs : site.state.effs = fin.effs := congrArg (fun x => x.2.1) same
    unfold FnLift.eff
    rw [start, effs]
  exact ⟨e, st', effEq.trans read, apply, entry⟩

end BeamcProofs.Sim.BeamToSsa.LiftPushLandings
