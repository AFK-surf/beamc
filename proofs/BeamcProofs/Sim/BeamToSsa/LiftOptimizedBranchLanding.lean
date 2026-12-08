import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchNative
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Sim.BeamToSsa.LiftStopSites
import BeamcProofs.Sim.BeamToSsa.LiftHandlerEntry
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranchAnalysis

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch

open Spec FullMachine LiftGuard LiftReverse LiftOptimized
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Branch
open LiftOptimizedBranchNative (argument answer)

def link : Frontend.Linkage := ⟨echoAtoms, fun _ _ _ => false⟩
def external : Exports := fun _ _ _ => .undefined
def runtime : Runtime Unit where
  atoms := ⟨25, 33⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩
def call (hit : Bool) : ExportedCall := ⟨31, 32, [argument hit]⟩
def sourceSelect : SourceSelect := ⟨.Exact, .reg 0, [(.lit (.int 0), 7)], 4⟩
def labelPc (hit : Bool) : Nat := if hit then 7 else 4
def writePc (hit : Bool) : Nat := if hit then 5 else 3
def writeSlot (hit : Bool) : Nat := if hit then 5 else 4

def sourceInstruction : Nat → SourceInstruction
  | 2 => .reference (.jump 3)
  | 3 => .select sourceSelect
  | 4 => .reference (.jump 5)
  | 5 => .reference (.exec .move [.lit (.int 9)] [0])
  | 7 => .reference (.jump 8)
  | 8 => .reference (.exec .move [.lit (.int 7)] [0])
  | _ => .reference (.ret (.reg 0))

def SourceRows (source : SourceProgram) : Prop :=
  ∀ i, 2 ≤ i → i ≤ 9 → source.fetch ⟨31, i⟩ = some (sourceInstruction i)

theorem rawProjection (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (modules : plan.prog.modules.val = [beamModule])
    (ctx : plan.ctx.mods.val = [mc]) (named : mc.mod_atom.val = 31) :
    ∃ raw ids, LiftSourceNames.projectModules link plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧ SourceRows raw := by
  have map : LiftIndirect.closureNames beamModule mc = [] := by with_unfolding_all rfl
  have row : LiftSourceNames.preparedModule link plan (fun _ => []) 0 =
      (LiftGuard.projectSource link beamModule []).map fun source => (31, source, []) := by
    unfold LiftSourceNames.preparedModule
    rw [modules, ctx]
    simp [named, map, show Frontend.atomId link beamModule 0 = some 31 from by with_unfolding_all rfl]
    cases projectSource link beamModule [] <;> rfl
  have rawModule : (LiftGuard.projectSource link beamModule []).isSome = true := by
    with_unfolding_all rfl
  have run : ∃ out, LiftSourceNames.projectModules link plan (fun _ => []) = some out := by
    unfold LiftSourceNames.projectModules
    rw [modules]
    obtain ⟨_, witness⟩ := Option.isSome_iff_exists.mp rawModule
    have okRow := row.trans (congrArg _ witness)
    simp [List.range_one, List.mapM, List.mapM.loop, okRow]
  obtain ⟨⟨raw, ids⟩, projected⟩ := run
  let source := (LiftGuard.projectSource link beamModule []).get rawModule
  have sourceProjected : LiftGuard.projectSource link beamModule [] = some source :=
    (Option.some_get _).symm
  obtain ⟨_, exports, _, fetched⟩ := LiftSourceNames.project_module_at projected
    (i := 0) (m := beamModule) (mc := mc) (source := source)
    (by rw [modules]; rfl) (by rw [ctx]; rfl)
    (by rw [named]; with_unfolding_all rfl) sourceProjected
    (by simp [map]) (by simp [map])
  rw [named] at exports fetched
  refine ⟨raw, ids, projected, ?_, ?_⟩
  · rw [exports]
    with_unfolding_all rfl
  · intro i lower upper
    interval_cases i <;> exact (fetched _).trans (by with_unfolding_all rfl)

def folded (raw : SourceProgram) (names : LiftSourceNames.ModuleNames) :=
  LiftIndirect.foldClosureTails (fun _ => false) (LiftSourceNames.canonicalModules names raw)

theorem foldedRows {raw : SourceProgram} (rows : SourceRows raw)
    (names : LiftSourceNames.ModuleNames) : SourceRows (folded raw names) := by
  intro i lower upper
  have canonical : (LiftSourceNames.canonicalModules names raw).fetch ⟨31, i⟩ =
      some (sourceInstruction i) := by
    rw [LiftSourceNames.canonical_fetch, rows i lower upper]
    interval_cases i <;> rfl
  have fetched := LiftIndirect.folded_fetch (selected := fun _ => false) canonical
  interval_cases i <;> exact fetched

def sourceInitial (hit : Bool) (pc : Nat) : State Unit :=
  State.initial ⟨31, pc⟩ process [argument hit]

def sourceMove (hit : Bool) : State Unit := sourceInitial hit (labelPc hit + 1)

def beamState (hit : Bool) : Nat → State Unit
  | 0 => sourceInitial hit 2
  | 1 => sourceInitial hit 3
  | 2 => sourceInitial hit (labelPc hit)
  | 3 => sourceMove hit
  | _ => (sourceMove hit).advance.withRegs ((sourceMove hit).frame.regs.write 0 (.int (answer hit)))

def ssaStart (hit : Bool) : State Unit := State.initial ⟨31, 0⟩ process [argument hit]
def checked (hit : Bool) : State Unit := ((ssaStart hit).charge runtime 1).2.advance
def entered (hit : Bool) : State Unit :=
  ((checked hit).withRegs ((checked hit).frame.regs.write 2 (argument hit))).atPc 2
def chosen (hit : Bool) : State Unit := (entered hit).atPc (writePc hit)
def written (hit : Bool) : State Unit :=
  (chosen hit).advance.withRegs ((chosen hit).frame.regs.write (writeSlot hit) (.int (answer hit)))

def ssaState (hit : Bool) : Nat → State Unit
  | 0 => ssaStart hit
  | 1 => checked hit
  | 2 => entered hit
  | 3 => chosen hit
  | _ => written hit

theorem sourceFetch {source : SourceProgram} (rows : SourceRows source) (hit : Bool) (i : Nat)
    (inside : i ≤ 4) :
    source.fetch (beamState hit i).frame.point = some (sourceInstruction (beamState hit i).frame.point.pc) := by
  cases hit <;> interval_cases i <;> exact rows _ (by decide) (by decide)

theorem sourceSteps {source : SourceProgram} (rows : SourceRows source) (hit : Bool) :
    (∀ i < 4, sourceStep runtime source (beamState hit i) = .next [] (beamState hit (i + 1))) ∧
      sourceStep runtime source (beamState hit 4) =
        .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) := by
  constructor
  · intro i inside
    have fetched := sourceFetch rows hit i (by omega)
    interval_cases i
    · rw [source_fetch_reference runtime source _ fetched]
      rfl
    · rw [source_fetch_select runtime source _ fetched]
      cases hit <;> with_unfolding_all rfl
    · cases hit <;> rw [source_fetch_reference runtime source _ fetched] <;> rfl
    · cases hit <;> rw [source_fetch_reference runtime source _ fetched] <;> with_unfolding_all rfl
  · have fetched := sourceFetch rows hit 4 (by decide)
    cases hit <;> rw [source_fetch_reference runtime source _ fetched] <;> with_unfolding_all rfl

theorem targetExists (atoms : alloc.vec.Vec String) :
    (LiftSsaExt.program (core atoms) external).isSome = true := by
  with_unfolding_all rfl

def target (atoms : alloc.vec.Vec String) : LiftSsaExt.Program :=
  (LiftSsaExt.program (core atoms) external).get (targetExists atoms)

theorem targetProjected (atoms : alloc.vec.Vec String) :
    LiftSsaExt.program (core atoms) external = some (target atoms) :=
  (Option.some_get _).symm

def selectRows : List (FullVal × FullSsa.Edge) := [(.int 0, ⟨5, []⟩)]
def defaultEdge : FullSsa.Edge := ⟨3, []⟩

def targetRows : Array LiftSsaExt.Block :=
  let entry : FullSsa.Edge := ⟨2, [(2, .param 1)]⟩
  #[.reference (.control (.checkReductions 1)),
    .reference (.control (.condBr (.constant (.bool true)) entry entry)),
    .select .Exact (.param 3) selectRows defaultEdge,
    .reference (.prim ⟨.move, [.constant (.int 9)], [4], none⟩),
    .reference (.control (.retMany [.param 5])),
    .reference (.prim ⟨.move, [.constant (.int 7)], [5], none⟩),
    .reference (.control (.retMany [.param 6]))]

theorem targetFetch (atoms : alloc.vec.Vec String) (m pc : Nat) :
    (target atoms).fetch ⟨m, pc⟩ = (if m = 31 then targetRows else #[])[pc]? := by
  change ((List.lookup m [(31, targetRows)]).getD #[])[pc]? = _
  by_cases same : m = 31
  · subst m
    rfl
  · have different : (m == 31) = false := beq_eq_false_iff_ne.mpr same
    simp [List.lookup, different, same]

theorem targetSteps (atoms : alloc.vec.Vec String) (hit : Bool) :
    (∀ i < 4, LiftSsaExt.step runtime (target atoms) (ssaState hit i) = .next [] (ssaState hit (i + 1))) ∧
      LiftSsaExt.step runtime (target atoms) (ssaState hit 4) =
        .done [.evReturn (.int (answer hit))] (.returned (.int (answer hit))) := by
  constructor
  · intro i inside
    cases hit <;> interval_cases i <;> with_unfolding_all rfl
  · cases hit <;> with_unfolding_all rfl

theorem representable (atoms : alloc.vec.Vec String) : LiftVertical.Representable (target atoms) := by
  rintro ⟨m, pc⟩ row fetched
  rw [targetFetch] at fetched
  by_cases same : m = 31
  · rw [ite_eq_left same] at fetched
    have within := (Array.getElem?_eq_some_iff.mp fetched).1
    change pc < 7 at within
    interval_cases pc <;> obtain rfl := Option.some.inj fetched.symm <;> rfl
  · rw [ite_eq_right same] at fetched
    cases fetched

def tagStates (hit : Bool) : Site → State Unit × State Unit
  | .branch => (beamState hit 1, ssaState hit 2)
  | .defaultMove => (beamState false 3, ssaState false 3)
  | .defaultRet => (beamState false 4, ssaState false 4)
  | .hitMove => (beamState true 3, ssaState true 3)
  | .hitRet => (beamState true 4, ssaState true 4)

def context : Frontend.Context :=
  (Frontend.moduleContext link beamModule []).get (by with_unfolding_all rfl)

theorem placement (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (hit : Bool) (tag : Site) :
    ∃ site : LiftMixed.FramePlacement (core plan.ctx.atoms.names)
      (tagStates hit tag).1.frame (tagStates hit tag).2.frame,
      site.state = tag.frameState plan mc ∧ site.block = tag.block ∧ site.bytecode = tag.index ∧
        site.context = context ∧ site.lifted.input.m = beamModule ∧
        site.fn = function ∧ site.visited = visited ∧ site.base = 0 ∧ site.entry = function.blocks.val[0] ∧
        site.lifted.emitted.blocks = blocks ∧
        site.lifted.input = ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc,
          alloc.vec.Vec.deref plan.literals⟩ ∧
        ∀ other : Site, site.lifted.emitsIn other.block other.index (other.frameState plan mc) := by
  obtain ⟨lifted, inputEq, emittedEq, emission⟩ := emitted_sites plan mc literals
  refine ⟨{
    fn := function
    lifted := lifted
    context := context
    block := tag.block
    bytecode := tag.index
    state := tag.frameState plan mc
    base := 0
    offset := tag.offset
    current := tag.current
    dense := tag.dense
    original := tag.original
    prefixRow := tag.prefixRow
    row := tag.finalRow
    entry := function.blocks.val[0]
    visited := visited
    sameModule := by rw [inputEq]; with_unfolding_all rfl
    sourcePc := by cases tag <;> with_unfolding_all rfl
    emission := emission tag
    active := by cases tag <;> rfl
    prefixAt := by cases tag <;> rfl
    originalAt := by rw [emittedEq]; cases tag <;> rfl
    reachable := by
      rw [emittedEq, ← visitedRows]
      cases tag
      · change 1#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
      · change 3#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
      · change 3#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
      · change 2#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
      · change 2#u32 ≠ ssa.verify.NONE
        with_unfolding_all decide
    visitedWidth := by rw [emittedEq]; rfl
    visitedRows := by rw [emittedEq]; exact visitedRows
    rank := by cases tag <;> with_unfolding_all rfl
    sourceMod := by cases tag <;> with_unfolding_all rfl
    functionMod := by with_unfolding_all rfl
    linked := by with_unfolding_all rfl
    rowAt := by cases tag <;> rfl
    entryAt := rfl
    instructionPrefix := by cases tag <;> first | exact List.nil_prefix | exact List.prefix_rfl
    widthLower := by cases tag <;> decide
    widthUpper := by cases tag <;> decide
    offsetEq := by cases tag <;> rfl
    targetPc := by cases tag <;> with_unfolding_all rfl
    registers := ?_
    registerWidth := by cases tag <;> exact ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩
    handlers := by cases tag <;> exact ⟨.nil, rfl, rfl⟩ }, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
      emittedEq, inputEq, emission⟩
  swap
  · rw [inputEq]
  constructor
  · intro i range id binding
    have inside : i < 3 := by cases tag <;> exact range
    interval_cases i
    · cases tag
      all_goals
        first
        | obtain rfl := Option.some.inj (Option.some.inj binding.symm)
          cases hit <;> with_unfolding_all rfl
        | cases binding
    · cases tag <;> cases binding
    · cases tag <;> cases binding
  · intro i range
    have : i < 0 := by cases tag <;> exact range
    omega

open scoped LiftOptimizedEcho.Fixture.Evaluation in
/-- The select's production edge lands on its destination label. The
destination block start and live registers come from the generic
`FramePlacement.edge_label`, and the destination's entry stack from the
handler analysis through `edge_label_analysed`. The fixture supplies the
concrete rows and the analysis run. -/
theorem pendingLabel (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (literals : plan.literals.val = []) (hit : Bool) :
    LiftMixed.PendingBlockLabel (core plan.ctx.atoms.names) (beamState hit 2).frame (ssaState hit 3).frame := by
  obtain ⟨site, st, blockEq, indexEq, ctx, m, fn, vis, base, entry, emittedEq, inputEq, emission⟩ :=
    placement plan mc literals hit .branch
  have fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val := by
    rw [emittedEq]; with_unfolding_all decide
  have edge (dest : Usize) (inside : dest = 2#usize ∨ dest = 3#usize) :
      BeamcCore.Lift.ssa.lift.FnLift.edge_args site.state site.lifted.input dest none 3#usize =
      ok (Aeneas.Std.core.result.Result.Ok (vec [])) := by
    rw [st, inputEq]
    rcases System.Platform.numBits_eq with bits | bits <;> rcases inside with rfl | rfl
    all_goals finish_lift_reduction
  -- The handler analysis, run from the cursor's tables with an empty entry
  -- table, records the cursor's entry table.
  have run : BeamcCore.Lift.ssa.lift.FnLift.handler_analysis { site.state with entry_state := alloc.vec.Vec.new _ }
      site.lifted.input = ok (.Ok (), site.state) := by
    rw [st, inputEq]
    exact selectAnalysis plan mc
  have analysed := (LiftHandlerAnalysis.analysis_facts rfl
    (by rw [st]; change 4 ≤ U32.max; scalar_tac) run).2
  have labelPlain : LiftHandlerEntry.Plain site.state 2#usize := by
    refine ⟨echoEffect, ?_, rfl, rfl⟩
    rw [st]
    exact labelEffect plan mc
  -- The select directly follows the label: no instruction lies between.
  have continues : ∀ (j : Usize) (e : BeamcCore.Lift.ssa.lift.Eff) (ins : beam.BeamInstr),
      (2#usize).val < j.val → j.val < site.bytecode.val → BeamcCore.Lift.ssa.lift.FnLift.eff site.state j = ok e →
      site.lifted.input.m.code.val[j.val]? = some ins →
      LiftCloseFields.terminatorOpcode ins.opcode = false → e.terminator = false := by
    intro j _ _ lo hi
    rw [indexEq] at hi
    change 2 < j.val at lo
    change j.val < 3 at hi
    omega
  have selected : BeamcCore.Lift.ssa.lift.FnLift.eff site.state site.bytecode =
      ok { echoEffect with uses := vec [0#u32], edges := vec [4#u32, 3#u32], terminator := true } := by
    rw [st, indexEq]
    exact selectEffect plan mc
  cases hit
  · refine LiftHandlerEntry.edge_label_analysed site (dest := 2#usize) (label := 4#usize) (id := 3#u32)
      (before := Site.defaultMove.prefixRow) (original := Site.defaultMove.original)
      (instruction := ⟨1#u16, vec [.Unsigned 4#u64]⟩) (writes := []) fits (edge 2#usize (.inl rfl)) (emission .defaultMove) (by rfl) rfl (by rfl) (by rfl) rfl
      (by rw [emittedEq]; rfl) ?_ analysed rfl rfl rfl (st0 := vec []) (sourceLabel := 2#usize) (stop := 4#usize)
      (by rw [blockEq, st]; rfl) (by rw [blockEq, st]; rfl) (by rw [blockEq, st]; rfl) labelPlain continues
      (by rw [indexEq]; change 3 < 4; omega) selected rfl (k := 0) rfl
      ⟨2#u32, by rw [st]; rfl, by with_unfolding_all decide, rfl⟩ ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩ (by decide) rfl
      (by rfl) (by rw [ctx]; with_unfolding_all rfl) (by rw [ctx]; with_unfolding_all rfl) (by rw [m]; rfl) rfl
      rfl rfl ?_ rfl rfl
    · rw [emittedEq, ← visitedRows]
      change 3#u32 ≠ ssa.verify.NONE
      with_unfolding_all decide
    · intro dense final rank row
      rw [vis] at rank
      obtain rfl : dense = 2#u32 := UScalar.eq_of_val_eq (by rw [rank]; with_unfolding_all rfl)
      rw [fn] at row
      obtain rfl := Option.some.inj (row.symm.trans rfl)
      rw [fn, base]
      with_unfolding_all rfl
  · refine LiftHandlerEntry.edge_label_analysed site (dest := 3#usize) (label := 7#usize) (id := 4#u32)
      (before := Site.hitMove.prefixRow) (original := Site.hitMove.original)
      (instruction := ⟨1#u16, vec [.Unsigned 3#u64]⟩) (writes := []) fits (edge 3#usize (.inr rfl)) (emission .hitMove) (by rfl) rfl (by rfl) (by rfl) rfl
      (by rw [emittedEq]; rfl) ?_ analysed rfl rfl rfl (st0 := vec []) (sourceLabel := 2#usize) (stop := 4#usize)
      (by rw [blockEq, st]; rfl) (by rw [blockEq, st]; rfl) (by rw [blockEq, st]; rfl) labelPlain continues
      (by rw [indexEq]; change 3 < 4; omega) selected rfl (k := 1) rfl
      ⟨3#u32, by rw [st]; rfl, by with_unfolding_all decide, rfl⟩ ⟨rfl, by change 3 ≤ U32.max; scalar_tac⟩ (by decide) rfl
      (by rfl) (by rw [ctx]; with_unfolding_all rfl) (by rw [ctx]; with_unfolding_all rfl) (by rw [m]; rfl) rfl
      rfl rfl ?_ rfl rfl
    · rw [emittedEq, ← visitedRows]
      change 2#u32 ≠ ssa.verify.NONE
      with_unfolding_all decide
    · intro dense final rank row
      rw [vis] at rank
      obtain rfl : dense = 3#u32 := UScalar.eq_of_val_eq (by rw [rank]; with_unfolding_all rfl)
      rw [fn] at row
      obtain rfl := Option.some.inj (row.symm.trans rfl)
      rw [fn, base]
      with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedBranch
