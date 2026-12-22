import BeamcProofs.Top.LiftB0Test
import BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
import BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftBoundsFields
import BeamcProofs.Top.LiftEdgeLabelLanding

/-! Both arms of a placed test (`guard_arms`), and the fail arm's site side: the facts the shared label landing
(`EDGE-LABEL-LANDING`, Front C) takes from the test's dispatch.

* `target_label_edge`: `FnLift.target` (the fail label's edge `branch_on` closes the row with) names
  the label's block (`LabelBlock`), its SSA number and the production edge arguments `edge_args`;
* `comparison_edges` / `is_map_edges`: the instruction's effect (`effect_of`) lists the fail label,
  so the handler analysis records the stack at the label's block. -/

namespace BeamcProofs.Top.LiftB0Arms

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput Eff)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Ssa (bind_eq_ok)

/-- **The fail label's edge.** `FnLift.target` resolves the label to its block, reads the block's
SSA number (not `NONE`) and builds the production edge arguments. -/
theorem target_label_edge {st : FnLift} {input : LiftInput} {label : U32} {index : Usize}
    {failure : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (run : FnLift.target st input label index = ok (.Ok (failure, args))) :
    ∃ dest : Usize, LiftHandlerAnalysis.LabelBlock st label dest ∧ st.ssa_of.val[dest.val]? = some failure ∧
      failure ≠ BeamcCore.Lift.ssa.program.NONE ∧
      FnLift.edge_args st input dest none index = ok (.Ok args) := by
  unfold FnLift.target at run
  obtain ⟨r, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok dest =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨i, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · rename_i named
      obtain ⟨r1, edgeRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok a =>
        simp [core.result.Result.Insts.CoreOpsTry.branch] at run
        obtain ⟨rfl, rfl⟩ := run
        obtain ⟨inside, value⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ indexed
        refine ⟨dest, (LiftHandlerAnalysis.block_of_label_ok blockRun).1, ?_, named, edgeRun⟩
        rw [List.getElem?_eq_getElem inside, value]

/-- `use_arg` records a use and keeps the edges. -/
theorem use_arg_edges {self : FnLift} {e e' : Eff} {a : beam.BeamArg}
    (run : FnLift.use_arg self e a = ok e') : e'.edges = e.edges := by
  unfold FnLift.use_arg at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none => obtain rfl := Result.ok_injective run; rfl
  | some r =>
    obtain ⟨v, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    rfl

/-- A loop step's result keeps the edges of the effect it started from. -/
def EdgesKept (e : Eff) : ControlFlow (Eff × Usize) Eff → Prop
  | cont y => y.1.edges = e.edges
  | done y => y.edges = e.edges

/-- A loop whose every step keeps the edges keeps them. -/
theorem loop_edges {body : Eff × Usize → Result (ControlFlow (Eff × Usize) Eff)}
    (step : ∀ x r, body x = ok r → EdgesKept x.1 r)
    {x : Eff × Usize} {y : Eff} (run : loop body x = ok y) : y.edges = x.1.edges := by
  refine BeamcProofs.Opt.Escape.loop_success body (fun z => z.1.edges = x.1.edges)
    (fun w => w.edges = x.1.edges) ?_ ?_ x y rfl run
  · intro z z' hz h
    have kept : z'.1.edges = z.1.edges := step z (cont z') h
    exact kept.trans hz
  · intro z w hz h
    have kept : w.edges = z.1.edges := step z (done w) h
    exact kept.trans hz

/-- One step of the operand-use loops of `effect_of` keeps the edges. -/
theorem use_step_edges {self : FnLift} {args : alloc.vec.Vec beam.BeamArg} {e : Eff} {k : Usize}
    {r : ControlFlow (Eff × Usize) Eff}
    (run : (if k < alloc.vec.Vec.len args then do
        let ba ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) args k
        let e1 ← FnLift.use_arg self e ba
        let k1 ← k + 1#usize
        ok (cont (e1, k1))
      else ok (done e) : Result (ControlFlow (Eff × Usize) Eff)) = ok r) :
    EdgesKept e r := by
  split at run
  · obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, used, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨k1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    exact use_arg_edges used
  · obtain rfl := Result.ok_injective run
    rfl

/-- The pushed fail label survives the operand loop. -/
theorem pushed_label {ins : beam.BeamInstr} {e e1 : Eff} {a0 a : beam.BeamArg} {target label : U32}
    {v : alloc.vec.Vec U32}
    (a0At : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 0#usize = ok a0)
    (targetRun : ssa.lift.label_of a0 = ok target) (push : alloc.vec.Vec.push e.edges target = ok v)
    (kept : e1.edges = v)
    (failArg : ins.args.val[0]? = some a) (labelOf : ssa.lift.label_of a = ok label) :
    label ∈ e1.edges.val := by
  have same : a = a0 := by
    obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    have h : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
    change ins.args.val[0]? = some a0 at h
    rw [h] at failArg
    exact (Option.some.inj failArg).symm
  subst same
  obtain rfl := Result.ok_injective (labelOf.symm.trans targetRun)
  rw [kept, BeamcProofs.Ssa.push_ok _ _ _ push]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **A term comparison's effect lists its fail label** (39–44). -/
theorem comparison_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    {kind : ssa.CmpOp} (atIndex : input.m.code.val[j.val]? = some ins)
    (opcode : ins.opcode.val = LiftCompare.comparisonOpcode kind)
    {e0 : Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (failArg : ins.args.val[0]? = some a)
    (labelOf : ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  have equal : ins.opcode = (match kind with
      | .Lt => 39#u16 | .Ge => 40#u16 | .Eq => 41#u16 | .Ne => 42#u16 | .EqExact => 43#u16
      | .NeExact => 44#u16) := by
    apply UScalar.eq_of_val_eq
    cases kind <;> exact opcode
  cases kind <;>
  · dsimp only at equal
    rw [equal] at run
    reduce_at run
    obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    refine pushed_label a0At targetRun push ?_ failArg labelOf
    first
      | (unfold FnLift.effect_of_loop15 at loopRun
         exact loop_edges (fun ⟨_, _⟩ _ h => use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop15.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop16 at loopRun
         exact loop_edges (fun ⟨_, _⟩ _ h => use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop16.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop17 at loopRun
         exact loop_edges (fun ⟨_, _⟩ _ h => use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop17.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop18 at loopRun
         exact loop_edges (fun ⟨_, _⟩ _ h => use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop18.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop19 at loopRun
         exact loop_edges (fun ⟨_, _⟩ _ h => use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop19.body at h; exact h)) loopRun)
      | (unfold FnLift.effect_of_loop20 at loopRun
         exact loop_edges (fun ⟨_, _⟩ _ h => use_step_edges (by dsimp only at h; unfold FnLift.effect_of_loop20.body at h; exact h)) loopRun)


/-- `edge_args` reads only the register bindings and the block parameter registers. -/
theorem edge_args_congr {st st' : FnLift} {input : LiftInput} {b index : Usize}
    {args : alloc.vec.Vec ssa.ValId} (regs : st'.regs = st.regs) (params : st'.param_regs = st.param_regs)
    (run : FnLift.edge_args st' input b none index = ok (.Ok args)) :
    FnLift.edge_args st input b none index = ok (.Ok args) := by
  unfold FnLift.edge_args at run ⊢
  dsimp only at run ⊢
  rw [regs, params] at run
  obtain ⟨v, vAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [vAt, bind_ok]
  obtain ⟨o, oRun, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [oRun, bind_ok]
  cases o with
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  | some a => exact run

/-- **The fail arm of a placed comparison, site side** (the facts `EDGE-LABEL-LANDING` takes): the
fail label names a block of the placement state with an SSA number, the production edge arguments
from the placement state, the instruction's effect lists the label, and the dispatch closes the row
with the branch whose fail edge is that number and those arguments. -/
theorem comparison_fail_edge {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Spec.FullMachine.Frame}
    (site : LiftMixed.FramePlacement core s t)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {kind : ssa.CmpOp} {failArg lhsArg rhsArg : beam.BeamArg} {label : U32}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode.val = LiftCompare.comparisonOpcode kind)
    (args : ins.args.val = [failArg, lhsArg, rhsArg]) (labelOf : ssa.lift.label_of failArg = ok label)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after)) :
    ∃ (dest : Usize) (failure : ssa.BlockId) (arguments : alloc.vec.Vec ssa.ValId) (cond : ssa.ValId)
      (cont : U32) (row : ssa.SsaBlock) (instrs : alloc.vec.Vec ssa.SsaInstr),
      LiftHandlerAnalysis.LabelBlock site.state label dest ∧ site.state.ssa_of.val[dest.val]? = some failure ∧
      failure ≠ BeamcCore.Lift.ssa.program.NONE ∧
      FnLift.edge_args site.state site.lifted.input dest none site.bytecode = ok (.Ok arguments) ∧
      (∀ (st : FnLift) (e0 : Eff), FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
        label ∈ e0.edges.val) ∧
      after.blocks.val[site.current.val]? = some ({ row with
          instrs := instrs
          term := .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failure arguments } : ssa.SsaBlock) := by
  obtain ⟨rowsFit, _, _, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  obtain ⟨_, _, failArg', lhsState, rhsState, _, _, cond, allocated, compare, emitted, label', _, _,
    failAt, readL, readR, fresh, _, emit, labelAt, branch, _⟩ :=
    LiftGuard.comparison_dispatch_parts found opcode dispatch
  have failIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok failArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (failAt.symm.trans failIs)
  obtain rfl := Result.ok_injective (labelAt.symm.trans labelOf)
  have first := LiftReadPrefix.read_mono readL site.active
  have lhsActive : lhsState.cur = some site.current := first.fields.2.2.1.trans site.active
  have second := LiftReadPrefix.read_mono readR lhsActive
  have rhsActive : rhsState.cur = some site.current := second.fields.2.2.1.trans lhsActive
  obtain ⟨lhsRow, lhsRowAt, _⟩ := first.row _ site.prefixAt
  obtain ⟨rhsRow, rhsRowAt, _⟩ := second.row _ lhsRowAt
  obtain ⟨instrs, cont, failure, arguments, _, _, _, _, _, _, closedAt, targeted, regsKept, _, _, _⟩ :=
    LiftB0Test.compare_shape fresh emit branch valuesFit rowsFit rhsActive rhsRowAt
  obtain ⟨dest, named, numbered, notNone, edge⟩ := target_label_edge targeted
  obtain ⟨_, _, _, paramsAfter, labelsAfter, numbersAfter, _, _⟩ := LiftB0Test.branch_on_fields branch
  have grown := LiftEmissionGrowth.lift_instr_grows dispatch
  have bounds := congrArg (fun table : LiftBoundsFields.EffectTable => table.2.2.1)
    (LiftBoundsFields.lift_instr_bounds dispatch)
  simp only [LiftBoundsFields.effectTable] at bounds
  have labels : emitted.label_block = site.state.label_block := labelsAfter.symm.trans bounds
  have params : emitted.param_regs = site.state.param_regs := paramsAfter.symm.trans grown.params
  have numbers : emitted.ssa_of = site.state.ssa_of := numbersAfter.symm.trans grown.numbers
  have regs : emitted.regs = site.state.regs := regsKept.trans (second.fields.1.trans first.fields.1)
  refine ⟨dest, failure, arguments, cond, cont, rhsRow, instrs, ?_, ?_, notNone,
    edge_args_congr regs params edge, ?_, closedAt⟩
  · obtain ⟨number, at_, ne, eq⟩ := named
    exact ⟨number, by rw [← labels]; exact at_, ne, eq⟩
  · rw [← numbers]; exact numbered
  · intro st e0 run
    exact comparison_edges found opcode run (by simp [args]) labelOf

open BeamcProofs.Top
open Spec FullMachine
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open private caughtPayload from BeamcProofs.Sim.BeamToSsa.LiftMixed

variable {World : Type}

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- A row known to be an extended primitive, as the row shape `guard_arms` takes. -/
theorem extended_row {lowered : LiftSsaExt.Block → Prop} {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand}
    {writes : List Nat} (row : ∀ body, lowered body → body = .primitive op inputs writes none) :
    ∀ body, lowered body → LiftSsaExt.PrimitiveBlock op inputs writes none body := by
  intro body is
  rw [row body is]
  exact .extended _ _ _ _

/-- **The fail arm of a placed test.** The dispatch at the placement read its operands up to the read point `ready`
(`ReadDone`, silent target prefix `setup`), appended one test row `instruction` into the fresh boolean `cond` and
closed the row with `Branch cond cont [] failure failureArgs`, `cont` a fresh row (it may hold further rows of the same
instruction). When the linked test row answers `false` and the source jumps to the label, the target enters the fail
label's block (`EDGE-LABEL-LANDING`, from the fail-label facts `named` … `listed`). -/
theorem guard_fail_arm {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    -- the fail label
    {label : U32} {failure : Nat} {dest : Usize} {failureB : ssa.BlockId}
    {failureArgs : alloc.vec.Vec ssa.ValId}
    (named : LiftHandlerAnalysis.LabelBlock site.state label dest)
    (numbered : site.state.ssa_of.val[dest.val]? = some failureB)
    (present : failureB ≠ BeamcCore.Lift.ssa.program.NONE)
    (edgeS : FnLift.edge_args site.state site.lifted.input dest none site.bytecode = ok (.Ok failureArgs))
    (listed : ∀ (st : FnLift) (e0 : Eff), FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
      label ∈ e0.edges.val)
    (failPc : site.context.pc label.val = some failure)
    -- the read point
    {readState : FnLift} {readRow : ssa.SsaBlock} {ready : State World} {events : Trace}
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (done : LiftReadPrefix.ReadDone site readState readRow ready)
    (readKept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (typesGrow : site.state.val_types.val.length ≤ readState.val_types.val.length)
    -- the test row and the branch
    {cond : ssa.ValId} (condNum : cond.val = readState.val_types.val.length)
    {instruction : ssa.SsaInstr} {instrs : alloc.vec.Vec ssa.SsaInstr} {cont : U32}
    (appended : instrs.val = readRow.instrs.val ++ [instruction])
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (closedAt : after.blocks.val[site.current.val]? = some ({ readRow with
      instrs := instrs,
      term := .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failureB failureArgs } : ssa.SsaBlock))
    (contVal : cont.val = readState.blocks.val.length) (moved : after.cur = some cont)
    {contRow : ssa.SsaBlock} (contAt : after.blocks.val[cont.val]? = some contRow)
    -- the linked test and the source step
    {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand} {terms : List FullVal}
    {targetProcess : Process World}
    (lowers : ∀ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      LiftSsaExt.PrimitiveBlock op inputs [CoreToFullSsa.slot site.entry.params.val cond] none body)
    (targetRead : inputs.mapM (FullSsa.Operand.read ready.frame.regs) = some terms)
    (eval : op.eval runtime ready.currentModule ready.process terms = .values [.bool false] targetProcess [])
    (sourceStep : LiftGuard.sourceStep runtime source s = jump runtime s failure)
    (processes : ({ s.process with reds := 0 } : Process World) = { t.process with reds := 0 } →
      ({ s.process with reds := 0 } : Process World) = { targetProcess with reds := 0 }) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have freshRow : cont ≠ site.current := by
    intro same
    have := (List.getElem?_eq_some_iff.mp done.rowAt).1
    rw [same] at contVal
    omega
  obtain ⟨body, yes, no, _, lowered, testAt, branchAt, rawTerm, ⟨newYes, newYesRank, yesShape⟩, newNo,
    noRank, noEdge⟩ :=
    LiftB0Test.guard_target site projected unique fits stopAt within dispatch moved freshRow
      done.grows closedAt appended noEdge contAt
  have shape := lowers body lowered
  have testReady : program.fetch ready.frame.point = some body := by
    rw [done.point]; exact testAt
  have branchReady : program.fetch ready.advance.frame.point = some (.reference (.control
      (.condBr (CoreToFullSsa.operand site.entry.params.val cond) yes no))) := by
    show program.fetch { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
    rw [done.point]; exact branchAt
  -- the fail arm: the shared label landing (`EDGE-LABEL-LANDING`)
  let dst := CoreToFullSsa.slot site.entry.params.val cond
  let regsW := ready.frame.regs.write dst (.bool false)
  have keptRegs : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      regsW (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := by
    intro a small
    have away : dst ≠ CoreToFullSsa.slot site.entry.params.val a := by
      intro same
      have eq := CoreToFullSsa.slot_injective _ same
      rw [← eq, condNum] at small
      omega
    show (ready.frame.regs.write dst (.bool false)) _ = _
    unfold RegFile.write
    rw [if_neg away, readKept a small]
  obtain ⟨pc, destination, final, dense, writes, pcAt, destRow, reached, denseRank, finalAt, finalParams, _,
    writesRead, landingAll, pending⟩ :=
    LiftHopGeneric.edge_label_landing argsRead LiftHopGeneric.placementEntered setting codeFits site stopAt
      within found siteOther siteBif named numbered present edgeS listed (k := 1) (by rw [rawTerm]; rfl)
      regsW keptRegs
  have newNoEq : newNo.val = dense.val := (noRank _ destRow reached).trans denseRank.symm
  have noShape : no = ⟨CoreToFullSsa.blockPc site.fn site.base dense.val,
      (final.params.val.zip failureArgs.val).map (fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a))⟩ := by
    unfold CoreToFullSsa.edge at noEdge
    obtain ⟨b, bAt, h⟩ := Option.bind_eq_some_iff.mp noEdge
    rw [newNoEq, finalAt] at bAt
    obtain rfl := Option.some.inj bAt
    split at h
    · obtain rfl := Option.some.inj h
      rw [newNoEq]
    · cases h
  have readEdge : (if false then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (ready.frame.regs.write dst (.bool false))).map (slot, ·)) = some writes := by
    simp only [Bool.false_eq_true, ite_false]
    rw [noShape]
    rw [finalParams]
    exact writesRead
  have pcEq : pc = failure := Option.some.inj (pcAt.symm.trans failPc)
  subst pcEq
  obtain ⟨readHandlers, readCaught⟩ := done.handlersTarget
  have start : ((ready.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v) regsW)).atPc
      (if false then yes else no).target).frame.point =
      ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ := by
    simp only [Bool.false_eq_true, ite_false, State.atPc, State.withRegs]
    rw [noShape, done.point, site.targetPc]
  have path := landingAll _ start
  have destination' : PendingBlockLabel core (s.atPc pc).frame
      { ((ready.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v) regsW)).atPc
          (if false then yes else no).target).frame with
        point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
          (final.instrs.val.length - destination.instrs.val.length)⟩ } := by
    have sourceEq : (s.atPc pc).frame = { s.frame with point := ⟨s.frame.point.modAtom, pc⟩ } := rfl
    rw [sourceEq]
    convert pending using 2
    all_goals first | exact readHandlers | exact readCaught | rfl
  exact LiftB0Test.guard_site_process (passes := false) (sourceProcess := s.process) site setup
    (sourceStep.trans (if_neg Bool.false_ne_true).symm) testReady shape branchReady
    targetRead eval readEdge path (.inr destination') processes

/-- **Both arms of a placed test, closed** (the shared tail of every test-and-branch site). The
dispatch at the placement read its operands up to the read point `ready` (`ReadDone`, silent target
prefix `setup`), appended one test row `instruction` into the fresh boolean `cond` and closed the
row with `Branch cond cont [] failure failureArgs`, `cont` a fresh empty row. The linked test row is
the primitive `op` on `inputs`, deciding `passes` as the source step does. The pass arm enters the
continuation row (`fresh_row`), the fail arm the fail label's block (`EDGE-LABEL-LANDING`, from the
fail-label facts `named` … `listed`). The test may update the process when it holds (`sourceProcess`,
`targetProcess`), the two sides equal up to `reds` (`processes`). -/
theorem guard_arms_process {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    -- the fail label
    {label : U32} {failure : Nat} {dest : Usize} {failureB : ssa.BlockId}
    {failureArgs : alloc.vec.Vec ssa.ValId}
    (named : LiftHandlerAnalysis.LabelBlock site.state label dest)
    (numbered : site.state.ssa_of.val[dest.val]? = some failureB)
    (present : failureB ≠ BeamcCore.Lift.ssa.program.NONE)
    (edgeS : FnLift.edge_args site.state site.lifted.input dest none site.bytecode = ok (.Ok failureArgs))
    (listed : ∀ (st : FnLift) (e0 : Eff), FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
      label ∈ e0.edges.val)
    (failPc : site.context.pc label.val = some failure)
    -- the read point
    {readState : FnLift} {readRow : ssa.SsaBlock} {ready : State World} {events : Trace}
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (done : LiftReadPrefix.ReadDone site readState readRow ready)
    (readKept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (typesGrow : site.state.val_types.val.length ≤ readState.val_types.val.length)
    -- the test row and the branch
    {cond : ssa.ValId} (condNum : cond.val = readState.val_types.val.length)
    {instruction : ssa.SsaInstr} {instrs : alloc.vec.Vec ssa.SsaInstr} {cont : U32}
    (appended : instrs.val = readRow.instrs.val ++ [instruction])
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (closedAt : after.blocks.val[site.current.val]? = some ({ readRow with
      instrs := instrs,
      term := .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failureB failureArgs } : ssa.SsaBlock))
    (contVal : cont.val = readState.blocks.val.length) (moved : after.cur = some cont)
    {contRow : ssa.SsaBlock} (contAt : after.blocks.val[cont.val]? = some contRow)
    (contEmpty : contRow.instrs.val = [])
    (afterRegs : after.regs = site.state.regs) (afterHstack : after.hstack = site.state.hstack)
    -- the linked test and the source step
    {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand} {terms : List FullVal} {passes : Bool}
    {sourceProcess targetProcess : Process World}
    (lowers : ∀ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      LiftSsaExt.PrimitiveBlock op inputs [CoreToFullSsa.slot site.entry.params.val cond] none body)
    (targetRead : inputs.mapM (FullSsa.Operand.read ready.frame.regs) = some terms)
    (eval : op.eval runtime ready.currentModule ready.process terms = .values [.bool passes] targetProcess [])
    (sourceStep : LiftGuard.sourceStep runtime source s =
      if passes then .next [] { s.advance with process := sourceProcess } else jump runtime s failure)
    (processes : ({ s.process with reds := 0 } : Process World) = { t.process with reds := 0 } →
      ({ (if passes then sourceProcess else s.process) with reds := 0 } : Process World) =
        { targetProcess with reds := 0 }) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have freshRow : cont ≠ site.current := by
    intro same
    have := (List.getElem?_eq_some_iff.mp done.rowAt).1
    rw [same] at contVal
    omega
  obtain ⟨body, yes, no, _, lowered, testAt, branchAt, rawTerm, ⟨newYes, newYesRank, yesShape⟩, _⟩ :=
    LiftB0Test.guard_target site projected unique fits stopAt within dispatch moved freshRow
      done.grows closedAt appended noEdge contAt
  have shape := lowers body lowered
  have testReady : program.fetch ready.frame.point = some body := by
    rw [done.point]; exact testAt
  have branchReady : program.fetch ready.advance.frame.point = some (.reference (.control
      (.condBr (CoreToFullSsa.operand site.entry.params.val cond) yes no))) := by
    show program.fetch { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
    rw [done.point]; exact branchAt
  obtain ⟨_, readRegs, readLay, _, readHstack, _⟩ := done.frame
  cases passes with
  | false =>
    -- the fail arm: the shared label landing (`EDGE-LABEL-LANDING`)
    exact guard_fail_arm site projected unique fits stopAt within found siteOther siteBif dispatch argsRead setting
      codeFits named numbered present edgeS listed failPc setup done readKept typesGrow condNum appended noEdge
      closedAt contVal moved contAt lowers targetRead eval (sourceStep.trans (if_neg Bool.false_ne_true)) processes
  | true =>
    -- the pass arm: the fresh continuation row (`fresh_row`)
    let dst := CoreToFullSsa.slot site.entry.params.val cond
    let u : Frame := (ready.withRegs (ready.frame.regs.write dst (.bool true))).frame
    have afterLay : after.lay = site.state.lay := (LiftEmissionGrowth.lift_instr_grows dispatch).lay
    have registers : LiftFrame.RegistersAgree after site.entry.params.val
        (s.atPc (s.frame.point.pc + 1)).frame.regs u.regs := by
      have base := done.registers.transport (b := site.state) (by rw [readRegs]) readLay.symm
      have below := done.below
      unfold LiftReadPrefix.RegistersBelow at below
      rw [readRegs] at below
      apply LiftFrame.RegistersAgree.transport (a := site.state) (regs := by rw [afterRegs]) (lay := afterLay)
      have away : ∀ (j : Nat) (id : ssa.ValId), site.state.regs.val[j]? = some (some id) →
          CoreToFullSsa.slot site.entry.params.val id ≠ dst := by
        intro j id bound same
        have equal := CoreToFullSsa.slot_injective _ same
        have small := below j id bound
        rw [equal, condNum] at small
        exact Nat.lt_irrefl _ small
      refine ⟨fun i hi id bound => ?_, fun i hi id bound => ?_,
        fun i hi id bound => base.x_defined i hi id bound, fun i hi id bound => base.y_defined i hi id bound,
        fun i hi id bound => ?_, fun i hi id bound => base.f_defined i hi id bound⟩
      · show s.frame.regs i = (ready.frame.regs.write dst (.bool true)) (CoreToFullSsa.slot site.entry.params.val id)
        rw [base.1 i hi id bound]
        unfold RegFile.write
        rw [if_neg (Ne.symm (away _ id bound))]
      · show s.frame.regs (1024 + i) =
          (ready.frame.regs.write dst (.bool true)) (CoreToFullSsa.slot site.entry.params.val id)
        rw [base.2 i hi id bound]
        unfold RegFile.write
        rw [if_neg (Ne.symm (away _ id bound))]
      · show s.frame.regs (2049 + i) =
          (ready.frame.regs.write dst (.bool true)) (CoreToFullSsa.slot site.entry.params.val id)
        rw [base.f_agree i hi id bound]
        unfold RegFile.write
        rw [if_neg (Ne.symm (away _ id bound))]
    have sized : LiftFrame.RegistersSized after := by
      have w := site.registerWidth
      unfold LiftFrame.RegistersSized at w ⊢
      rw [afterRegs, afterLay]
      exact w
    have handlers : FrameHandlersAgree site.context after (s.atPc (s.frame.point.pc + 1)).frame u := by
      have h := site.handlers
      obtain ⟨readHandlers, readCaught⟩ := done.handlersTarget
      unfold FrameHandlersAgree at h ⊢
      rw [afterHstack]
      refine ⟨h.1, ?_, ?_⟩
      · show ready.frame.handlers = []
        rw [readHandlers]; exact h.2.1
      · have h3 := h.2.2
        simp only [caughtPayload] at h3 ⊢
        simp only [u, State.withRegs, State.atPc, readCaught]
        exact h3
    obtain ⟨dense, final, count, denseRank, finalAt, path, destination⟩ :=
      site.fresh_row projected unique fits stopAt within dispatch moved contAt contEmpty rawTerm
        (s' := (s.atPc (s.frame.point.pc + 1)).frame) (u := u)
        (fun next step => by rw [step, skipZero]; simpa [State.atPc] using nextPc) site.sourceMod registers sized handlers
    have sameNumber : newYes.val = dense.val := newYesRank.trans denseRank.symm
    have readEdge : (if true then yes else no).arguments.mapM (fun (slot, operand) =>
        (operand.read (ready.frame.regs.write dst (.bool true))).map (slot, ·)) = some [] := by
      rw [yesShape]; rfl
    have landingFrame : ((ready.withRegs (([] : List (Nat × FullVal)).foldl (fun rs (slot, v) => rs.write slot v)
        (ready.frame.regs.write dst (.bool true)))).atPc (if true then yes else no).target).frame =
        { u with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ } := by
      rw [yesShape, ← sameNumber]
      have point := done.point
      have tPoint := site.targetPc
      simp only [State.atPc, State.withRegs, List.foldl_nil, ite_true, u]
      rw [point, tPoint]
    exact LiftB0Test.guard_site_process site setup sourceStep testReady shape branchReady
      targetRead eval readEdge (by rw [landingFrame]; exact path) (.inl (by simpa using destination)) processes

/-- `guard_arms_process` for a test that keeps the process. -/
theorem guard_arms {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (siteOther : LiftEffectFields.handlerOpcode ins.opcode = false)
    (siteBif : LiftBifFields.bifOpcode ins.opcode = false)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    -- the fail label
    {label : U32} {failure : Nat} {dest : Usize} {failureB : ssa.BlockId}
    {failureArgs : alloc.vec.Vec ssa.ValId}
    (named : LiftHandlerAnalysis.LabelBlock site.state label dest)
    (numbered : site.state.ssa_of.val[dest.val]? = some failureB)
    (present : failureB ≠ BeamcCore.Lift.ssa.program.NONE)
    (edgeS : FnLift.edge_args site.state site.lifted.input dest none site.bytecode = ok (.Ok failureArgs))
    (listed : ∀ (st : FnLift) (e0 : Eff), FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
      label ∈ e0.edges.val)
    (failPc : site.context.pc label.val = some failure)
    -- the read point
    {readState : FnLift} {readRow : ssa.SsaBlock} {ready : State World} {events : Trace}
    (setup : LiftBranchTrace.Prefix runtime program t ready events)
    (done : LiftReadPrefix.ReadDone site readState readRow ready)
    (readKept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (typesGrow : site.state.val_types.val.length ≤ readState.val_types.val.length)
    -- the test row and the branch
    {cond : ssa.ValId} (condNum : cond.val = readState.val_types.val.length)
    {instruction : ssa.SsaInstr} {instrs : alloc.vec.Vec ssa.SsaInstr} {cont : U32}
    (appended : instrs.val = readRow.instrs.val ++ [instruction])
    (noEdge : ssa.verify.instr_edge instruction = ok none)
    (closedAt : after.blocks.val[site.current.val]? = some ({ readRow with
      instrs := instrs,
      term := .Branch cond cont (alloc.vec.Vec.new ssa.ValId) failureB failureArgs } : ssa.SsaBlock))
    (contVal : cont.val = readState.blocks.val.length) (moved : after.cur = some cont)
    {contRow : ssa.SsaBlock} (contAt : after.blocks.val[cont.val]? = some contRow)
    (contEmpty : contRow.instrs.val = [])
    (afterRegs : after.regs = site.state.regs) (afterHstack : after.hstack = site.state.hstack)
    -- the linked test and the source step
    {op : LiftSsaExt.Primitive} {inputs : List FullSsa.Operand} {terms : List FullVal} {passes : Bool}
    (lowers : ∀ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val instruction
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      LiftSsaExt.PrimitiveBlock op inputs [CoreToFullSsa.slot site.entry.params.val cond] none body)
    (targetRead : inputs.mapM (FullSsa.Operand.read ready.frame.regs) = some terms)
    (eval : op.eval runtime ready.currentModule ready.process terms = .values [.bool passes] ready.process [])
    (sourceStep : LiftGuard.sourceStep runtime source s =
      if passes then .next [] s.advance else jump runtime s failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have keeps : ({ s.process with reds := 0 } : Process World) = { t.process with reds := 0 } →
      ({ (if passes then s.process else s.process) with reds := 0 } : Process World) =
        { ready.process with reds := 0 } := by
    intro same
    have readySame : ({ s.process with reds := 0 } : Process World) = { ready.process with reds := 0 } := by
      rw [same, setup.process]
    cases passes <;> exact readySame
  exact guard_arms_process (sourceProcess := s.process) (targetProcess := ready.process) site projected unique fits
    stopAt within found siteOther siteBif dispatch skipZero nextPc argsRead setting codeFits named numbered present
    edgeS listed failPc setup done readKept typesGrow condNum appended noEdge closedAt contVal moved contAt contEmpty
    afterRegs afterHstack lowers targetRead eval sourceStep keeps

/-- **L6, closed: a term comparison guard (opcodes 39–44; `is_eq_exact` is 43) at a frame placement.** The
lifter reads both operands (`read_step`: a register emits nothing, an immediate one silent `move`),
then emits the comparison into a fresh boolean and closes the row with `branch_on`. The source
compares the two operands (`source_comparison_guard`), the target runs the operand prefix, the
linked comparison row and its branch; both arms close through `guard_arms`. -/
theorem comparison_site {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {external : Exports}
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {kind : ssa.CmpOp} {failArg lhsArg rhsArg : beam.BeamArg}
    {lhsSrc rhsSrc : FullBeam.Src} {x y : FullVal} {passes : Bool} {failure : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode.val = LiftCompare.comparisonOpcode kind)
    (args : ins.args.val = [failArg, lhsArg, rhsArg])
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (lhsRange : LiftReadPrefix.ArgInRange site.state lhsArg)
    (rhsRange : LiftReadPrefix.ArgInRange site.state rhsArg)
    (lhsDecoded : site.context.src lhsArg = some lhsSrc) (rhsDecoded : site.context.src rhsArg = some rhsSrc)
    (lhsValue : lhsSrc.read s.frame.regs = some x) (rhsValue : rhsSrc.read s.frame.regs = some y)
    (fetched : source.fetch s.frame.point = some (.reference
      (.exec (LiftCompare.comparisonPrim (CoreToFullSsa.ExtCtx.ofProgram core).names kind) [lhsSrc, rhsSrc] []
        (some failure))))
    (decides : LiftCompare.comparisonResult (CoreToFullSsa.ExtCtx.ofProgram core).names x y kind = some passes)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (argsRead : LiftHopGeneric.EdgeArgsRead)
    {real : LiftHopGeneric.RealLift core} (setting : LiftHopGeneric.Setting runtime core real program source)
    (codeFits : LiftHopGeneric.F0CodeFits real)
    {label : U32} (labelOf : ssa.lift.label_of failArg = ok label)
    (failPc : site.context.pc label.val = some failure) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  obtain ⟨lhsArg', rhsArg', failArg', lhsState, rhsState, lhs, rhs, cond, allocated, compare, emitted, label',
    lhsAt, rhsAt, failAt, readL, readR, fresh, make, emit, labelAt, branch, skipZero⟩ :=
    LiftGuard.comparison_dispatch_parts found opcode dispatch
  have lhsIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok lhsArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have rhsIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 2#usize = ok rhsArg := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (lhsAt.symm.trans lhsIs)
  obtain rfl := Result.ok_injective (rhsAt.symm.trans rhsIs)
  -- the two reads keep the frame and only grow the active row
  have first := LiftReadPrefix.read_mono readL site.active
  have lhsActive : lhsState.cur = some site.current := first.fields.2.2.1.trans site.active
  have second := LiftReadPrefix.read_mono readR lhsActive
  have rhsActive : rhsState.cur = some site.current := second.fields.2.2.1.trans lhsActive
  obtain ⟨lhsRow, lhsRowAt, lhsGrown⟩ := first.row _ site.prefixAt
  obtain ⟨rhsRow, rhsRowAt, rhsGrown⟩ := second.row _ lhsRowAt
  -- the comparison and the branch
  obtain ⟨instrs, cont, failureB, failureArgs, appended, condNum, contVal, moved, afterTypes, afterLits, closedAt,
    targeted, regsKept, hstackKept, _, contRowV, contAt, contEmpty⟩ :=
    LiftB0Test.compare_shape fresh emit branch valuesFit rowsFit rhsActive rhsRowAt
  have noEdge : ssa.verify.instr_edge compare = ok none := by
    obtain ⟨_, _, rfl, _, _⟩ := LiftCompare.comparison_emission make
    rfl
  -- the read side conditions, from the final state
  have rhsTypes : rhsState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact List.prefix_append _ _
  have rhsLits : rhsState.new_lits.val <+: site.lifted.emitted.new_lits.val := by
    rw [← afterLits]; exact litsKept
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by
      rw [moved]; intro same
      have := (List.getElem?_eq_some_iff.mp rhsRowAt).1
      rw [Option.some.inj same] at contVal
      omega)
    (List.getElem?_eq_some_iff.mp closedAt).1 (by
      have := fits
      rw [BeamcProofs.Ssa.none_val] at this
      simp [U32.max, U32.numBits] at this
      omega)
  have rawAt := closedAt
  rw [← final, site.originalAt] at rawAt
  have rhsLater : rhsRow.instrs.val <+: site.original.instrs.val := by
    rw [Option.some.inj rawAt]; show rhsRow.instrs.val <+: instrs.val
    rw [appended]; exact List.prefix_append _ _
  have valuesBelow : ∀ st : FnLift, st.val_types.val <+: after.val_types.val →
      st.val_types.val.length < 2 ^ 32 := fun st kept => by
    have := kept.length_le
    omega
  -- the operand prefix
  obtain ⟨middle, leftRun, leftDone, leftRead, leftGrows⟩ :=
    LiftReadPrefix.read_step site projected unique fits (LiftReadPrefix.ReadDone.start site) readL lhsDecoded
      lhsValue lhsRange linked (second.lits.trans rhsLits) lhsRowAt (rhsGrown.trans rhsLater)
      (LiftMixed.types_kept_of_prefix ((second.types.trans rhsTypes).trans typesKept)) site.lifted.fits.2
      (valuesBelow _ ((first.types.trans second.types).trans rhsTypes))
  obtain ⟨ready, rightRun, rightDone, rightRead, rightGrows⟩ :=
    LiftReadPrefix.read_step site projected unique fits leftDone readR rhsDecoded rhsValue
      (LiftB0Test.argInRange_of_lay first.fields.2.1 rhsRange) linked rhsLits rhsRowAt rhsLater
      (LiftMixed.types_kept_of_prefix (rhsTypes.trans typesKept)) site.lifted.fits.2
      (valuesBelow _ (second.types.trans rhsTypes))
  have lhsReady : (CoreToFullSsa.operand site.entry.params.val lhs).read ready.frame.regs = some x := by
    show ready.frame.regs (CoreToFullSsa.slot site.entry.params.val lhs) = some x
    rw [rightGrows.kept lhs leftGrows.named]
    exact leftRead
  -- the fail label (`comparison_fail_edge`) against the branch the dispatch closed
  obtain ⟨dest, failure', arguments', cond', cont', row', instrs', named, numbered, present, edgeS, listed,
    closed'⟩ := comparison_fail_edge site fits stopAt within found opcode args labelOf dispatch
  have sameRow := Option.some.inj (closed'.symm.trans closedAt)
  have sameTerm := congrArg ssa.SsaBlock.term sameRow
  simp only [ssa.SsaTerm.Branch.injEq] at sameTerm
  obtain ⟨_, _, _, failureSame, argumentsSame⟩ := sameTerm
  rw [failureSame] at numbered present
  rw [argumentsSame] at edgeS
  have equal : ins.opcode = (match kind with
      | .Lt => 39#u16 | .Ge => 40#u16 | .Eq => 41#u16 | .Ne => 42#u16 | .EqExact => 43#u16
      | .NeExact => 44#u16) := by
    apply UScalar.eq_of_val_eq
    cases kind <;> exact opcode
  have siteOther : LiftEffectFields.handlerOpcode ins.opcode = false := by
    rw [equal]; cases kind <;> decide
  have siteBif : LiftBifFields.bifOpcode ins.opcode = false := by
    rw [equal]; cases kind <;> decide
  -- the register facts of the final state
  obtain ⟨_, _, regsAfter, _, _, _, hstackAfter, _⟩ := LiftB0Test.branch_on_fields branch
  have afterRegs : after.regs = site.state.regs :=
    regsAfter.trans (regsKept.trans (second.fields.1.trans first.fields.1))
  have afterHstack : after.hstack = site.state.hstack :=
    hstackAfter.trans (hstackKept.trans (second.fields.2.2.2.2.1.trans first.fields.2.2.2.2.1))
  have readKept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := by
    intro a small
    have lhsSmall : a.val < lhsState.val_types.val.length := by
      have := first.types.length_le; omega
    rw [rightGrows.kept a lhsSmall, leftGrows.kept a small]
  have typesGrow : site.state.val_types.val.length ≤ rhsState.val_types.val.length :=
    (first.types.trans second.types).length_le
  have condType : site.fn.val_types.val[cond.val]? = some .Bool :=
    LiftMixed.types_kept_of_prefix typesKept cond .Bool (by rw [afterTypes, condNum]; simp)
  have lowers : ∀ body, program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val compare
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body →
      body = .primitive (.comparison (CoreToFullSsa.ExtCtx.ofProgram core).names kind)
        [CoreToFullSsa.operand site.entry.params.val lhs, CoreToFullSsa.operand site.entry.params.val rhs]
        [CoreToFullSsa.slot site.entry.params.val cond] none := by
    intro body lowered
    cases program with
    | reference old =>
      exfalso
      obtain ⟨_, _, rfl, _, _⟩ := LiftCompare.comparison_emission make
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp only [LiftSsaExt.Program.lowerInstr] at lowered
      rw [LiftSsaExt.comparison_instruction make condType] at lowered
      exact (Option.some.inj lowered).symm
  have targetRead : [CoreToFullSsa.operand site.entry.params.val lhs,
      CoreToFullSsa.operand site.entry.params.val rhs].mapM (FullSsa.Operand.read ready.frame.regs) =
      some [x, y] := by
    simp [lhsReady, rightRead]
  have eval : (LiftSsaExt.Primitive.comparison (CoreToFullSsa.ExtCtx.ofProgram core).names kind).eval runtime
      ready.currentModule ready.process [x, y] = .values [.bool passes] ready.process [] := by
    simp [LiftSsaExt.Primitive.eval, decides]
  exact guard_arms site projected unique fits stopAt within found siteOther siteBif dispatch skipZero nextPc
    argsRead setting codeFits named numbered present edgeS listed failPc (leftRun.append rightRun) rightDone
    readKept typesGrow condNum appended noEdge closedAt contVal moved contAt contEmpty afterRegs afterHstack
    (extended_row lowers) targetRead eval
    (LiftMixed.source_comparison_guard runtime source s fetched lhsValue rhsValue decides)


end BeamcProofs.Top.LiftB0Arms
