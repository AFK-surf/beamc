import BeamcProofs.Sim.BeamToSsa.LiftEchoCompile
import BeamcProofs.Sim.BeamToSsa.LiftEchoRows
import BeamcProofs.Sim.BeamToSsa.LiftBranchPrepare
import BeamcProofs.Sim.BeamToSsa.LiftTailCallCompile
import BeamcProofs.Sim.BeamToSsa.LiftTailLoopCompile
import BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program


open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

def echoLiftInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, fixture, mc,
    alloc.vec.Vec.deref (vec [])⟩

private def echoInfo : ssa.program.FuncInfo :=
  ⟨0#u32, 0#usize, 1#usize, 4#usize, 32#u32, 1#u32⟩

private def echoLabels : alloc.vec.Vec U32 :=
  vec [BeamcCore.Lift.ssa.program.NONE, 0#u32, 1#u32]

private def echoSplit (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l echoInfo echoLabels with
    lit_base := 0#u32, bstart := vec [0#usize, 2#usize], bend := vec [2#usize, 4#usize] }

private def echoLayoutState (l : LiftInput) : FnLift :=
  { echoSplit l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

def echoEffects (l : LiftInput) : FnLift :=
  { echoLayoutState l with effs := vec [echoEffect, { echoEffect with terminator := true },
    echoEffect, { echoEffect with uses := vec [0#u32], terminator := true }] }

private def echoHandlers (l : LiftInput) : FnLift :=
  { echoEffects l with entry_state := vec [some (vec []), some (vec [])] }

private def echoAnalyzed (l : LiftInput) : FnLift :=
  { echoHandlers l with live := vec [0#u64, 1#u64] }

/-- The parameter rows that the echo, tail-call and non-tail schedules start
from. -/
theorem echoScheduledRowsNamed {state : FnLift}
    (blocks : state.blocks = vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore] := by rfl)
    (types : state.val_types = vec [.Term, .Term] := by rfl) : LiftLiteral.ParamsBelow state := by
  unfold LiftLiteral.ParamsBelow
  rw [blocks, types]
  with_unfolding_all decide

/-- Rows of block parameter registers listed without repetition. -/
theorem slotsDistinct {state : FnLift} (rows : alloc.vec.Vec (alloc.vec.Vec U32))
    (atRows : state.param_regs = rows := by rfl)
    (distinct : ∀ row ∈ rows.val, row.val.Nodup := by with_unfolding_all decide) :
    ∀ row ∈ state.param_regs.val, row.val.Nodup := by
  rw [atRows]
  exact distinct

/-- The two-block start rows: an empty entry row and one register. -/
theorem twoRowsDistinct :
    ∀ row ∈ (vec [vec [], vec [0#u32]] : alloc.vec.Vec (alloc.vec.Vec U32)).val, row.val.Nodup := by
  with_unfolding_all decide

/-- The four-block start rows of the branch example. -/
theorem fourRowsDistinct :
    ∀ row ∈ (vec [vec [], vec [0#u32], vec [], vec []] : alloc.vec.Vec (alloc.vec.Vec U32)).val,
      row.val.Nodup := by
  with_unfolding_all decide

private def echoScheduled (l : LiftInput) : FnLift :=
  { echoAnalyzed l with
    blocks := vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := vec [some 0#u32, none, none] }

private def echoAfterInfo (l : LiftInput) : FnLift :=
  { echoScheduled l with
    blocks := vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

def echoReturnCursor (l : LiftInput) : FnLift :=
  { echoAfterInfo l with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

private def echoEmitted (l : LiftInput) : FnLift :=
  { echoReturnCursor l with blocks := vec [echoRawEntry, echoRawDead, echoRawReturn], cur := none }

private theorem echoAnalysis (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (echoLiftInput plan mc) echoInfo (echoAnalyzed (echoLiftInput plan mc)) := by
  let l := echoLiftInput plan mc
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨vec (List.replicate 3 BeamcCore.Lift.ssa.program.NONE), echoSplit l, echoLayoutState l,
      echoEffects l, echoEffects l, echoHandlers l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem echoFirstBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (echoScheduled (echoLiftInput plan mc)) (echoLiftInput plan mc) 0#usize =
      ok (.Ok (), echoAfterInfo (echoLiftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem echoReturnBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (echoAfterInfo (echoLiftInput plan mc)) (echoLiftInput plan mc) 1#usize =
      ok (.Ok (), echoEmitted (echoLiftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem echoEmitAll (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_all (echoAnalyzed (echoLiftInput plan mc)) (echoLiftInput plan mc) =
      ok (.Ok (), echoEmitted (echoLiftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

def echoRawBlocks : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead, echoRawReturn]

private theorem echoCompact :
    ssa.verify.compact_and_mark_loops_core echoRawBlocks = ok (.Ok echoFn.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem echoStarted (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftLiteral.BlockStarts (echoAfterInfo (echoLiftInput plan mc)) 1#usize
      (echoReturnCursor (echoLiftInput plan mc), 3#usize) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨vec [none, none, none], ?_, ?_⟩
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

private theorem echoReturnSteps (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := echoLiftInput plan mc
    LiftCfgSim.EmissionSteps l 1#usize (echoReturnCursor l, 3#usize) (echoEmitted l, 4#usize) := by
  dsimp only
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem echoReturnDone (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := echoLiftInput plan mc
    LiftCfgSim.blockBody l 1#usize (echoEmitted l, 4#usize) = ok (.done (.Ok (), echoEmitted l)) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- The return cursor is reinstated from the production schedule before
its row is renumbered by compaction. -/
theorem echoReturnEmission (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (emptyLiterals : plan.literals.val = []) :
    ∃ linked : LiftMixed.LinkedLift (echoCore plan.ctx.atoms.names) echoFn,
      linked.input =
        ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, fixture, mc,
          alloc.vec.Vec.deref plan.literals⟩ ∧
      linked.emitted.blocks = echoRawBlocks ∧
      linked.emitsIn 1#usize 3#usize (echoReturnCursor (echoLiftInput plan mc)) := by
  let l := echoLiftInput plan mc
  have first := echoFirstBlock plan mc
  have last := echoReturnBlock plan mc
  have schedule : LiftCfgSim.FunctionEmissionSteps l (echoScheduled l, 0#usize)
      (echoAfterInfo l, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ first rfl
  let linked : LiftMixed.LinkedLift (echoCore plan.ctx.atoms.names) echoFn :=
    ⟨l, echoAnalyzed l, echoEmitted l, by simp [echoCore, vec], ⟨echoInfo, echoAnalysis plan mc⟩,
      echoEmitAll plan mc, echoCompact, echoScheduled l, rfl, 2#usize,
      .emit schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ last rfl, echoScheduledRowsNamed,
      slotsDistinct _ rfl twoRowsDistinct, rfl⟩
  have literals : plan.literals = vec [] :=
    (alloc.vec.Vec.eq_iff _ _).mpr emptyLiterals
  have inputEq : linked.input =
      ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, fixture, mc,
        alloc.vec.Vec.deref plan.literals⟩ := by rw [literals]; rfl
  exact ⟨linked, inputEq, rfl, 2#usize, echoAfterInfo l, echoEmitted l,
    (echoReturnCursor l, 3#usize), (echoEmitted l, 4#usize), schedule, last, rfl, .refl,
    echoStarted plan mc, .refl, echoReturnSteps plan mc, echoReturnDone plan mc⟩

theorem echoEntrySuccessors :
    ssa.verify.block_succs echoRawEntry (alloc.vec.Vec.new U32) = ok (vec [2#u32]) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem echoReturnSuccessors :
    ssa.verify.block_succs echoRawReturn (alloc.vec.Vec.new U32) = ok (vec []) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl


namespace Branch
private def liftInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc, alloc.vec.Vec.deref (vec [])⟩

private def labels : alloc.vec.Vec U32 :=
  vec [BeamcCore.Lift.ssa.program.NONE, 0#u32, 1#u32, 3#u32, 2#u32]

private def split (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l info labels with
    lit_base := 0#u32
    bstart := vec [0#usize, 2#usize, 4#usize, 7#usize]
    bend := vec [2#usize, 4#usize, 7#usize, 10#usize] }

private def layout (l : LiftInput) : FnLift :=
  { split l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

private def selected : BeamcCore.Lift.ssa.lift.Eff :=
  { echoEffect with uses := vec [0#u32], edges := vec [4#u32, 3#u32], terminator := true }

private def moved : BeamcCore.Lift.ssa.lift.Eff :=
  { echoEffect with defs := vec [0#u32] }

private def returned : BeamcCore.Lift.ssa.lift.Eff :=
  { echoEffect with uses := vec [0#u32], terminator := true }

private def effects (l : LiftInput) : FnLift :=
  { layout l with effs := vec [echoEffect, { echoEffect with terminator := true }, echoEffect,
    selected, echoEffect, moved, returned, echoEffect, moved, returned] }

private def handlers (l : LiftInput) : FnLift :=
  { effects l with entry_state := vec [some (vec []), some (vec []), some (vec []), some (vec [])] }

private def analyzed (l : LiftInput) : FnLift :=
  { handlers l with live := vec [0#u64, 1#u64, 0#u64, 0#u64] }

private def blank (id : U32) (args : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, args, vec [], .Unreachable⟩

private def rawEntry : ssa.SsaBlock := entryRow 2#u32
private def rawSwitch : ssa.SsaBlock := switchRow 2#u32 4#u32 3#u32
private def rawDefault : ssa.SsaBlock := returnRow 3#u32 3#u32 9#i64
private def rawHit : ssa.SsaBlock := returnRow 4#u32 4#u32 7#i64

def blocks : alloc.vec.Vec ssa.SsaBlock :=
  vec [rawEntry, echoRawDead, rawSwitch, rawDefault, rawHit]

private def scheduled (l : LiftInput) : FnLift :=
  { analyzed l with
    blocks := vec [rawEntry, blank 1#u32, blank 2#u32 (vec [1#u32]), blank 3#u32, blank 4#u32]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32]
    param_regs := vec [vec [], vec [0#u32], vec [], vec []]
    regs := vec [some 0#u32, none, none] }

private theorem scheduledNamed (l : LiftInput) : LiftLiteral.ParamsBelow (scheduled l) := by
  unfold LiftLiteral.ParamsBelow
  change ∀ row ∈ (vec [rawEntry, blank 1#u32, blank 2#u32 (vec [1#u32]), blank 3#u32, blank 4#u32] :
      alloc.vec.Vec ssa.SsaBlock).val, ∀ id ∈ row.params.val,
    id.val < (vec [ssa.ValType.Term, .Term] : alloc.vec.Vec ssa.ValType).val.length
  with_unfolding_all decide

private def afterInfo (l : LiftInput) : FnLift :=
  { scheduled l with
    blocks := vec [rawEntry, echoRawDead, blank 2#u32 (vec [1#u32]), blank 3#u32, blank 4#u32]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

private def beforeSelect (l : LiftInput) : FnLift :=
  { afterInfo l with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

private def afterSelect (l : LiftInput) : FnLift :=
  { beforeSelect l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, blank 3#u32, blank 4#u32],
    cur := none }

private def beforeDefault (l : LiftInput) : FnLift :=
  { afterSelect l with regs := vec [none, none, none], cur := some 3#u32 }

private def defaultReturn (l : LiftInput) : FnLift :=
  { beforeDefault l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, { rawDefault with term := .Unreachable }, blank 4#u32]
    regs := vec [some 3#u32, none, none]
    val_types := vec [.Term, .Term, .Term, .Term] }

private def afterDefault (l : LiftInput) : FnLift :=
  { defaultReturn l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, rawDefault, blank 4#u32],
    cur := none }

private def beforeHit (l : LiftInput) : FnLift :=
  { afterDefault l with regs := vec [none, none, none], cur := some 4#u32 }

private def hitReturn (l : LiftInput) : FnLift :=
  { beforeHit l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, rawDefault, { rawHit with term := .Unreachable }]
    regs := vec [some 4#u32, none, none]
    val_types := vec [.Term, .Term, .Term, .Term, .Term] }

private def emitted (l : LiftInput) : FnLift :=
  { hitReturn l with blocks, cur := none }

private theorem analysis (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (liftInput plan mc) info (analyzed (liftInput plan mc)) := by
  let l := liftInput plan mc
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨vec (List.replicate 5 BeamcCore.Lift.ssa.program.NONE), split l, layout l,
      effects l, effects l, handlers l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

private theorem dispatchSelect (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeSelect (liftInput plan mc)) (liftInput plan mc) 3#usize 1#usize =
      ok (.Ok 0#usize, afterSelect (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem dispatchDefault (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeDefault (liftInput plan mc)) (liftInput plan mc) 5#usize 2#usize =
      ok (.Ok 0#usize, defaultReturn (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem dispatchHit (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeHit (liftInput plan mc)) (liftInput plan mc) 8#usize 3#usize =
      ok (.Ok 0#usize, hitReturn (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction


/-- Live cursors for the source instructions with emitted SSA rows. -/
inductive Site where
  | branch | defaultMove | defaultRet | hitMove | hitRet

def Site.index : Site → Usize
  | .branch => 3#usize
  | .defaultMove => 5#usize
  | .defaultRet => 6#usize
  | .hitMove => 8#usize
  | .hitRet => 9#usize

def Site.block : Site → Usize
  | .branch => 1#usize
  | .defaultMove | .defaultRet => 2#usize
  | .hitMove | .hitRet => 3#usize

def Site.current : Site → U32
  | .branch => 2#u32
  | .defaultMove | .defaultRet => 3#u32
  | .hitMove | .hitRet => 4#u32

def Site.dense : Site → U32
  | .branch => 1#u32
  | .defaultMove | .defaultRet => 2#u32
  | .hitMove | .hitRet => 3#u32

def Site.targetPc : Site → Nat
  | .branch => 2
  | .defaultMove => 3
  | .defaultRet => 4
  | .hitMove => 5
  | .hitRet => 6

def Site.offset : Site → Nat
  | .defaultRet | .hitRet => 1
  | _ => 0

def Site.frameState (plan : LiftPlan) (mc : ssa.program.ModCtx) (site : Site) : FnLift :=
  let l := liftInput plan mc
  match site with
  | .branch => beforeSelect l
  | .defaultMove => beforeDefault l
  | .defaultRet => defaultReturn l
  | .hitMove => beforeHit l
  | .hitRet => hitReturn l

def Site.original : Site → ssa.SsaBlock
  | .branch => rawSwitch
  | .defaultMove | .defaultRet => rawDefault
  | .hitMove | .hitRet => rawHit

def Site.prefixRow : Site → ssa.SsaBlock
  | .branch => blank 2#u32 (vec [1#u32])
  | .defaultMove => blank 3#u32
  | .defaultRet => { rawDefault with term := .Unreachable }
  | .hitMove => blank 4#u32
  | .hitRet => { rawHit with term := .Unreachable }

def Site.finalRow : Site → ssa.SsaBlock
  | .branch => switchRow 1#u32 3#u32 2#u32
  | .defaultMove | .defaultRet => returnRow 2#u32 3#u32 9#i64
  | .hitMove | .hitRet => returnRow 3#u32 4#u32 7#i64

private theorem dispatchReturnDefault (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (defaultReturn (liftInput plan mc)) (liftInput plan mc) 6#usize 2#usize =
      ok (.Ok 0#usize, afterDefault (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem dispatchReturnHit (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (hitReturn (liftInput plan mc)) (liftInput plan mc) 9#usize 3#usize =
      ok (.Ok 0#usize, emitted (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

attribute [local cbv_eval] dispatchSelect dispatchDefault dispatchHit dispatchReturnDefault dispatchReturnHit

private theorem emitBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    FnLift.lift_block (scheduled l) l 0#usize = ok (.Ok (), afterInfo l) ∧
    FnLift.lift_block (afterInfo l) l 1#usize = ok (.Ok (), afterSelect l) ∧
    FnLift.lift_block (afterSelect l) l 2#usize = ok (.Ok (), afterDefault l) ∧
    FnLift.lift_block (afterDefault l) l 3#usize = ok (.Ok (), emitted l) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem emitAll (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    FnLift.lift_all (analyzed l) l = ok (.Ok (), emitted l) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem compact :
    ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok function.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem blockStart (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftLiteral.BlockStarts (afterInfo l) 1#usize (beforeSelect l, 3#usize) ∧
    LiftLiteral.BlockStarts (afterSelect l) 2#usize (beforeDefault l, 5#usize) ∧
    LiftLiteral.BlockStarts (afterDefault l) 3#usize (beforeHit l, 8#usize) := by
  dsimp only
  unfold LiftLiteral.BlockStarts
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨⟨vec [none, none, none], ?_, ?_⟩, ⟨vec [none, none, none], ?_, ?_⟩,
      ⟨vec [none, none, none], ?_, ?_⟩⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem cursorSteps (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftCfgSim.EmissionSteps l 1#usize (beforeSelect l, 3#usize) (afterSelect l, 4#usize) ∧
    LiftCfgSim.EmissionSteps l 2#usize (beforeDefault l, 5#usize) (defaultReturn l, 6#usize) ∧
    LiftCfgSim.EmissionSteps l 2#usize (defaultReturn l, 6#usize) (afterDefault l, 7#usize) ∧
    LiftCfgSim.EmissionSteps l 3#usize (beforeHit l, 8#usize) (hitReturn l, 9#usize) ∧
    LiftCfgSim.EmissionSteps l 3#usize (hitReturn l, 9#usize) (emitted l, 10#usize) := by
  dsimp only
  refine ⟨.next .refl ?_ (dispatchSelect plan mc) rfl, .next .refl ?_ (dispatchDefault plan mc) rfl,
    .next .refl ?_ (dispatchReturnDefault plan mc) rfl, .next .refl ?_ (dispatchHit plan mc) rfl,
    .next .refl ?_ (dispatchReturnHit plan mc) rfl⟩
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem blockDone (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftCfgSim.blockBody l 1#usize (afterSelect l, 4#usize) = ok (.done (.Ok (), afterSelect l)) ∧
    LiftCfgSim.blockBody l 2#usize (afterDefault l, 7#usize) = ok (.done (.Ok (), afterDefault l)) ∧
    LiftCfgSim.blockBody l 3#usize (emitted l, 10#usize) = ok (.done (.Ok (), emitted l)) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem append_emission {l : LiftInput} {b : Usize} {first mid last : FnLift × Usize}
    (prefixRun : LiftCfgSim.EmissionSteps l b first mid) (suffix : LiftCfgSim.EmissionSteps l b mid last) :
    LiftCfgSim.EmissionSteps l b first last := by
  induction suffix with
  | refl => exact prefixRun
  | next _ step dispatch width ih => exact .next ih step dispatch width

theorem emitted_sites (plan : LiftPlan) (mc : ssa.program.ModCtx) (emptyLiterals : plan.literals.val = []) :
    ∃ linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) function,
      linked.input =
        ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc,
          alloc.vec.Vec.deref plan.literals⟩ ∧
      linked.emitted.blocks = blocks ∧
      ∀ tag : Site, linked.emitsIn tag.block tag.index (tag.frameState plan mc) := by
  let l := liftInput plan mc
  obtain ⟨info, select, default, hit⟩ := emitBlock plan mc
  obtain ⟨startSelect, startDefault, startHit⟩ := blockStart plan mc
  obtain ⟨selectStep, defaultMove, defaultRet, hitMove, hitRet⟩ := cursorSteps plan mc
  obtain ⟨doneSelect, doneDefault, doneHit⟩ := blockDone plan mc
  have infoSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterInfo l, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ info rfl
  have selectSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterSelect l, 2#usize) :=
    .emit infoSchedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ select rfl
  have defaultSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterDefault l, 3#usize) :=
    .emit selectSchedule ⟨3#u32, rfl, by with_unfolding_all decide⟩ default rfl
  let linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) function :=
    ⟨l, analyzed l, emitted l, by simp [core, vec], ⟨_, analysis plan mc⟩, emitAll plan mc, compact,
      scheduled l, rfl, 4#usize, .emit defaultSchedule ⟨4#u32, rfl, by with_unfolding_all decide⟩ hit rfl,
      scheduledNamed l, slotsDistinct _ rfl fourRowsDistinct, rfl⟩
  have literals : plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr emptyLiterals
  refine ⟨linked, ?_, rfl, ?_⟩
  · rw [literals]
    rfl
  · intro tag
    have hitSchedule : LiftCfgSim.FunctionEmissionSteps l (afterDefault l, 3#usize) (emitted l, 4#usize) :=
      .emit .refl ⟨4#u32, rfl, by with_unfolding_all decide⟩ hit rfl
    have suffixSelect :
        LiftCfgSim.FunctionEmissionSteps l (afterSelect l, 2#usize) (emitted l, 4#usize) :=
      .emit (.emit .refl ⟨3#u32, rfl, by with_unfolding_all decide⟩ default rfl)
        ⟨4#u32, rfl, by with_unfolding_all decide⟩ hit rfl
    cases tag
    · exact ⟨2#usize, afterInfo l, afterSelect l, (beforeSelect l, 3#usize), (afterSelect l, 4#usize),
        infoSchedule, select, rfl, suffixSelect, startSelect, .refl, selectStep, doneSelect⟩
    · exact ⟨3#usize, afterSelect l, afterDefault l, (beforeDefault l, 5#usize), (afterDefault l, 7#usize),
        selectSchedule, default, rfl, hitSchedule, startDefault, .refl, append_emission defaultMove defaultRet, doneDefault⟩
    · exact ⟨3#usize, afterSelect l, afterDefault l, (beforeDefault l, 5#usize), (afterDefault l, 7#usize),
        selectSchedule, default, rfl, hitSchedule, startDefault, defaultMove, defaultRet, doneDefault⟩
    · exact ⟨4#usize, afterDefault l, emitted l, (beforeHit l, 8#usize), (emitted l, 10#usize),
        defaultSchedule, hit, rfl, .refl, startHit, .refl, append_emission hitMove hitRet, doneHit⟩
    · exact ⟨4#usize, afterDefault l, emitted l, (beforeHit l, 8#usize), (emitted l, 10#usize),
        defaultSchedule, hit, rfl, .refl, startHit, hitMove, hitRet, doneHit⟩

private def discoverySeed : alloc.vec.Vec U32 :=
  vec [0#u32, ssa.verify.NONE, ssa.verify.NONE, ssa.verify.NONE, ssa.verify.NONE]

def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32, 3#u32, 2#u32]

private theorem discover :
    ssa.verify.compact_and_mark_loops_core_loop0 blocks blocks.len discoverySeed (vec [0#u32]) 0#usize false =
      ok (visited, false) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem visitedRows (i : Nat) :
    BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable blocks i := by
  have onlyFirst : ∀ j, BeamcProofs.Ssa.marked discoverySeed.val j → j = 0 := by
    intro j seen
    cases j with
    | zero => rfl
    | succ j =>
      rcases j with _ | _ | _ | _ | j
      all_goals
        exact (seen (by with_unfolding_all rfl)).elim
  have fits : blocks.val.length < ssa.verify.NONE.val := by
    rw [BeamcProofs.Ssa.none_val]
    change 5 < U32.max
    scalar_tac
  exact (LiftReachability.visit_reachable fits rfl rfl onlyFirst rfl discover).2.2 i

private theorem verify :
    ssa.verify.verify_function function = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv)

private theorem plannedBranch (prep : PreparedBranch) :
    lift_planned prep.plan 0#usize = ok (.Ok (function, vec [])) := by
  have modules : prep.plan.prog.modules = vec [beamModule] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.modules
  have contexts : prep.plan.ctx.mods = vec [prep.context] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.contexts
  have infos : prep.plan.ctx.funcs = vec [info] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.functions
  have literals : prep.plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr prep.literals
  have fnId : UScalar.cast .U32 (0#usize) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    simp
  have offset : UScalar.cast .Usize (0#u32) = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp
  have params : alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term
      (UScalar.cast .Usize info.arity) = ok (vec [.Term]) := by
    rw [replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [vec, alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl
  have infoRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.ctx.funcs (UScalar.cast .Usize (0#u32)) = ok info := by
    rw [infos, offset]
    with_unfolding_all rfl
  have moduleRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.prog.modules (UScalar.cast .Usize info.module) = ok beamModule := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [modules, offset]
    with_unfolding_all rfl
  have contextRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.ctx.mods (UScalar.cast .Usize info.module) = ok prep.context := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [contexts, offset]
    with_unfolding_all rfl
  have compiled := LiftFunction.lift_function_of_emission infoRun moduleRun contextRun
    (analysis prep.plan prep.context) (emitAll prep.plan prep.context) compact params
  have named : prep.context.mod_atom = 31#u32 := UScalar.eq_of_val_eq prep.named
  rw [named] at compiled
  have lifted : BeamcCore.Lift.ssa.lift.lift_function prep.plan.prog prep.plan.ctx
      (alloc.vec.Vec.deref prep.plan.literals) 0#u32 = ok (.Ok (function, vec [])) := by
    rw [literals]
    exact compiled
  simp only [lift_planned, lift, bind_ok, fnId, lifted, core.result.Result.Insts.CoreOpsTry.branch]
  change Aeneas.Std.bind (ssa.verify.verify_function function) _ = _
  simp only [verify, bind_ok]

def Compilation : Prop :=
  ∃ (plan : LiftPlan) (mc : ssa.program.ModCtx),
    lift_prepare beamProgram = ok (.Ok plan) ∧
    lift_planned plan 0#usize = ok (.Ok (function, vec [])) ∧
    lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names)) ∧
    plan.prog.modules.val = [beamModule] ∧ plan.ctx.mods.val = [mc] ∧ mc.mod_atom.val = 31 ∧
    plan.ctx.atoms.names.val = echoAtoms ∧ plan.literals.val = []

theorem compiles : Compilation := by
  rcases System.Platform.numBits_eq with bits | bits
  · let prep := prepareBranch32 bits
    refine ⟨prep.plan, prep.context, prep.prepared, plannedBranch prep, ?_, prep.modules, prep.contexts,
      prep.named, prep.atoms, prep.literals⟩
    conv_lhs => cbv
    with_unfolding_all rfl
  · let prep := prepareBranch64 bits
    refine ⟨prep.plan, prep.context, prep.prepared, plannedBranch prep, ?_, prep.modules, prep.contexts,
      prep.named, prep.atoms, prep.literals⟩
    conv_lhs => cbv
    with_unfolding_all rfl

attribute [local cbv_eval] BeamcProofs.Opt.FullPassSound.Fold.clone_terminator

private def branchFacts : opt.facts.Facts :=
  ⟨vec [vec [.Any, .Any, .Any, .Any, .Any]], vec [vec [.Any]], vec [⟨vec [15#u64]⟩], ⟨vec [0#u64]⟩⟩

private theorem useCounts :
    opt.cfg.use_counts function = ok (vec [1#u32, 1#u32, 0#u32, 1#u32, 1#u32]) := by
  rcases System.Platform.numBits_eq with bits | bits <;>
    (conv_lhs => cbv) <;> with_unfolding_all rfl

-- None of these terminators is a conditional branch on a comparison
-- value, so the production loop leaves both accumulators unchanged.
private theorem canonLoop (facts : opt.facts.Facts) (uses : alloc.vec.Vec U32) :
    opt.fold.canon_cmps_loop0 0#usize facts uses function.blocks 0#u32 function.blocks.len 0#usize =
      ok (facts, function.blocks, 0#u32) := by
  rcases System.Platform.numBits_eq with bits | bits <;>
    (conv_lhs => cbv) <;> with_unfolding_all rfl

theorem canon (atoms : alloc.vec.Vec String) :
    ∃ facts next, opt.facts.Facts.all_any (core atoms) = ok facts ∧
      opt.fold.canon_cmps (core atoms) 0#usize facts = ok (0#u32, core atoms, next) := by
  refine ⟨branchFacts, branchFacts, ?_, ?_⟩
  · rcases System.Platform.numBits_eq with bits | bits <;>
      (conv_lhs => cbv) <;> with_unfolding_all rfl
  · have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) (core atoms).functions 0#usize =
        ok function := by with_unfolding_all rfl
    have write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) (core atoms).functions 0#usize =
        ok (function, (core atoms).functions.set 0#usize) := by
      rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
        ← alloc.vec.Vec.index_slice_index, read]
      change Aeneas.Std.bind (ok function) _ = _
      rw [bind_ok]
    unfold opt.fold.canon_cmps
    rw [read, bind_ok, useCounts, bind_ok, write, bind_ok]
    change Aeneas.Std.bind (opt.fold.canon_cmps_loop0 0#usize branchFacts
      (vec [1#u32, 1#u32, 0#u32, 1#u32, 1#u32]) function.blocks 0#u32 function.blocks.len 0#usize) _ = _
    simp only [canonLoop, bind_ok]
    with_unfolding_all rfl

/-- The actual entry passes its incoming value to the block containing
SELECT_VAL. Block merging substitutes that parameter into the switch. -/
private def branchTerm (onMatch onDefault : U32) : ssa.SsaTerm :=
  .Switch 0#u32 .Exact (vec [⟨.Small 0#i64, onMatch, vec []⟩]) onDefault (vec [])

def merged : ssa.SsaFunction :=
  { function with blocks := vec [
    ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], branchTerm 3#u32 2#u32⟩,
    ⟨1#u32, vec [], vec [], .Unreachable⟩, function.blocks.val[2], function.blocks.val[3]] }

def compacted : ssa.SsaFunction :=
  { function with blocks := vec [
    ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], branchTerm 2#u32 1#u32⟩,
    { function.blocks.val[2] with id := 1#u32 }, { function.blocks.val[3] with id := 2#u32 }] }

set_option maxHeartbeats 2000000 in
theorem mergeProduction : opt.rewrite.merge_blocks function = ok (1#u32, merged) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

set_option maxHeartbeats 2000000 in
theorem compactProduction : opt.rewrite.remove_unreachable merged = ok compacted := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end Branch

namespace TailCall

private def calleeInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc, alloc.vec.Vec.deref (vec [])⟩

private def calleeInfo : ssa.program.FuncInfo :=
  ⟨0#u32, 4#usize, 5#usize, 8#usize, 33#u32, 1#u32⟩

private def calleeSplit (l : LiftInput) : FnLift :=
  let none := BeamcCore.Lift.ssa.program.NONE
  { LiftFunction.initialState l calleeInfo (vec [none, none, none, 0#u32, 1#u32]) with
    lit_base := 0#u32, bstart := vec [4#usize, 6#usize], bend := vec [6#usize, 8#usize] }

private def calleeLayout (l : LiftInput) : FnLift :=
  { calleeSplit l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

private def calleeEffects (l : LiftInput) : FnLift :=
  { calleeLayout l with effs := vec [echoEffect, { echoEffect with terminator := true },
    echoEffect, { echoEffect with uses := vec [0#u32], terminator := true }] }

private def calleeHandlers (l : LiftInput) : FnLift :=
  { calleeEffects l with entry_state := vec [some (vec []), some (vec [])] }

private def calleeAnalyzed (l : LiftInput) : FnLift :=
  { calleeHandlers l with live := vec [0#u64, 1#u64] }

private def calleeScheduled (l : LiftInput) : FnLift :=
  { calleeAnalyzed l with
    blocks := vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := vec [some 0#u32, none, none] }

private def calleeAfterInfo (l : LiftInput) : FnLift :=
  { calleeScheduled l with
    blocks := vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

def returnCursor (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { calleeAfterInfo (calleeInput plan mc) with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

private def calleeEmitted (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { returnCursor plan mc with blocks := echoRawBlocks, cur := none }

private theorem calleeAnalysis (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (calleeInput plan mc) calleeInfo (calleeAnalyzed (calleeInput plan mc)) := by
  let l := calleeInput plan mc
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨vec (List.replicate 5 BeamcCore.Lift.ssa.program.NONE), calleeSplit l, calleeLayout l,
      calleeEffects l, calleeEffects l, calleeHandlers l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem calleeFirstBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (calleeScheduled (calleeInput plan mc)) (calleeInput plan mc) 0#usize =
      ok (.Ok (), calleeAfterInfo (calleeInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem calleeReturnBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (calleeAfterInfo (calleeInput plan mc)) (calleeInput plan mc) 1#usize =
      ok (.Ok (), calleeEmitted plan mc) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem calleeEmitAll (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_all (calleeAnalyzed (calleeInput plan mc)) (calleeInput plan mc) =
      ok (.Ok (), calleeEmitted plan mc) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem calleeStarted (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftLiteral.BlockStarts (calleeAfterInfo (calleeInput plan mc)) 1#usize
      (returnCursor plan mc, 7#usize) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨vec [none, none, none], ?_, ?_⟩
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

private theorem calleeReturnSteps (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.EmissionSteps (calleeInput plan mc) 1#usize
      (returnCursor plan mc, 7#usize) (calleeEmitted plan mc, 8#usize) := by
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem calleeReturnDone (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.blockBody (calleeInput plan mc) 1#usize (calleeEmitted plan mc, 8#usize) =
      ok (.done (.Ok (), calleeEmitted plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- The real callee's return cursor, with its label skipped by the production
block scheduler and its return row numbered by the production compactor. -/
theorem returnEmitted (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    ∃ linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) callee,
      linked.input.m = beamModule ∧ linked.emitted.blocks = echoRawBlocks ∧
      linked.emitsIn 1#usize 7#usize (returnCursor plan mc) := by
  let l := calleeInput plan mc
  have first := calleeFirstBlock plan mc
  have last := calleeReturnBlock plan mc
  have schedule : LiftCfgSim.FunctionEmissionSteps l (calleeScheduled l, 0#usize)
      (calleeAfterInfo l, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ first rfl
  let linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) callee :=
    ⟨l, calleeAnalyzed l, calleeEmitted plan mc, by simp [core, vec], ⟨calleeInfo, calleeAnalysis plan mc⟩,
      calleeEmitAll plan mc, echoCompact, calleeScheduled l, rfl, 2#usize,
      .emit schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ last rfl, echoScheduledRowsNamed,
      slotsDistinct _ rfl twoRowsDistinct, rfl⟩
  exact ⟨linked, rfl, rfl, 2#usize, calleeAfterInfo l, calleeEmitted plan mc,
    (returnCursor plan mc, 7#usize), (calleeEmitted plan mc, 8#usize), schedule, last, rfl, .refl,
    calleeStarted plan mc, .refl, calleeReturnSteps plan mc, calleeReturnDone plan mc⟩


end TailCall


namespace TailCursor

inductive CallFixture where
  | transfer
  | loop

def CallFixture.beam : CallFixture → beam.BeamModule
  | .transfer => TailCall.beamModule
  | .loop => TailLoop.beamModule

def CallFixture.id : CallFixture → U32
  | .transfer => 1#u32
  | .loop => 0#u32

def CallFixture.fn : CallFixture → ssa.SsaFunction
  | .transfer => TailCall.caller
  | .loop => TailLoop.fn

def CallFixture.core : CallFixture → alloc.vec.Vec String → ssa.SsaProgram
  | .transfer => TailCall.core
  | .loop => TailLoop.core

def CallFixture.labelMap : CallFixture → alloc.vec.Vec U32
  | .transfer => vec [ssa.program.NONE, ssa.program.NONE, 0#u32, ssa.program.NONE, 1#u32]
  | .loop => TailLoop.labels

def bodyRow (f : CallFixture) : ssa.SsaBlock :=
  { echoRawBefore with term := .TailCallDirect f.id (vec [1#u32]) }

def rawRows (f : CallFixture) : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead, bodyRow f]

private def input (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, f.beam,
    { mc with label_func := f.labelMap }, alloc.vec.Vec.deref (vec [])⟩

private def blockLabels : CallFixture → alloc.vec.Vec U32
  | .transfer => vec [ssa.program.NONE, 0#u32, 1#u32, ssa.program.NONE, ssa.program.NONE]
  | .loop => echoLabels

private def split (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoSplit l with label_block := blockLabels f }

private def layout (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoLayoutState l with label_block := blockLabels f }

private def effects (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoEffects l with label_block := blockLabels f }

private def handlers (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoHandlers l with label_block := blockLabels f }

private def analyzed (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { echoAnalyzed (input f plan mc) with label_block := blockLabels f }

private def scheduled (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { echoScheduled (input f plan mc) with label_block := blockLabels f }

private def afterInfo (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { echoAfterInfo (input f plan mc) with label_block := blockLabels f }

def cursor (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { afterInfo f plan mc with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

private def emitted (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { cursor f plan mc with blocks := rawRows f, cur := none }

private theorem analysis (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (input f plan mc) echoInfo (analyzed f plan mc) := by
  let initial := vec (List.replicate f.beam.label_count.val ssa.program.NONE)
  let l := input f plan mc
  refine ⟨initial, split f l, layout f l, effects f l, effects f l, handlers f l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

private theorem firstBlock (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (scheduled f plan mc) (input f plan mc) 0#usize =
      ok (.Ok (), afterInfo f plan mc) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem lastBlock (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (afterInfo f plan mc) (input f plan mc) 1#usize =
      ok (.Ok (), emitted f plan mc) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem fullEmission (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_all (analyzed f plan mc) (input f plan mc) = ok (.Ok (), emitted f plan mc) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem started (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftLiteral.BlockStarts (afterInfo f plan mc) 1#usize (cursor f plan mc, 3#usize) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨vec [none, none, none], ?_, ?_⟩
  all_goals
    cases f <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

private theorem tailSteps (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.EmissionSteps (input f plan mc) 1#usize
      (cursor f plan mc, 3#usize) (emitted f plan mc, 4#usize) := by
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    cases f <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem tailDone (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.blockBody (input f plan mc) 1#usize (emitted f plan mc, 4#usize) =
      ok (.done (.Ok (), emitted f plan mc)) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem body_successors (f : CallFixture) :
    ssa.verify.block_succs (bodyRow f) (alloc.vec.Vec.new U32) = ok (vec []) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem compact (f : CallFixture) :
    ssa.verify.compact_and_mark_loops_core (rawRows f) = ok (.Ok f.fn.blocks) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- Both the cross-function call and the self call use the actual emitted
terminator, including the production label lookup and compacted row. -/
theorem emitted_call (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (labels : mc.label_func = f.labelMap) :
    ∃ linked : LiftMixed.LinkedLift (f.core plan.ctx.atoms.names) f.fn,
      linked.input.m = f.beam ∧ linked.input.mc = mc ∧ linked.emitted.blocks = rawRows f ∧
      linked.emitsIn 1#usize 3#usize (cursor f plan mc) := by
  let l := input f plan mc
  have first := firstBlock f plan mc
  have last := lastBlock f plan mc
  have member : f.fn ∈ (f.core plan.ctx.atoms.names).functions.val := by
    cases f <;> exact List.mem_cons_self ..
  have schedule : LiftCfgSim.FunctionEmissionSteps l (scheduled f plan mc, 0#usize)
      (afterInfo f plan mc, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ first rfl
  let linked : LiftMixed.LinkedLift (f.core plan.ctx.atoms.names) f.fn :=
    ⟨l, analyzed f plan mc, emitted f plan mc, member, ⟨echoInfo, analysis f plan mc⟩,
      fullEmission f plan mc, compact f, scheduled f plan mc, rfl, 2#usize,
      .emit schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ last rfl, echoScheduledRowsNamed,
      slotsDistinct _ rfl twoRowsDistinct, rfl⟩
  have same : l.mc = mc := by
    change { mc with label_func := f.labelMap } = mc
    rw [← labels]
  exact ⟨linked, rfl, same, rfl, 2#usize, afterInfo f plan mc, emitted f plan mc,
    (cursor f plan mc, 3#usize), (emitted f plan mc, 4#usize), schedule, last, rfl, .refl,
    started f plan mc, .refl, tailSteps f plan mc, tailDone f plan mc⟩

theorem transfer_labels (prep : TailCall.Prepared) :
    prep.context.label_func = CallFixture.transfer.labelMap := by
  have fromPrepared (checked : TailCall.Prepared)
      (known : checked.context.label_func = CallFixture.transfer.labelMap) :
      prep.context.label_func = CallFixture.transfer.labelMap := by
    have same := core.result.Result.Ok.inj (Result.ok_injective (prep.ready.symm.trans checked.ready))
    have rows := congrArg (fun p : LiftPlan => p.ctx.mods.val) same
    have ctx := (List.cons.inj (prep.contextAt.symm.trans (rows.trans checked.contextAt))).1
    exact (congrArg ssa.program.ModCtx.label_func ctx).trans known
  rcases System.Platform.numBits_eq with bits | bits
  · exact fromPrepared (TailCall.prepared32 bits) (by with_unfolding_all rfl)
  · exact fromPrepared (TailCall.prepared64 bits) (by with_unfolding_all rfl)

end TailCursor

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
