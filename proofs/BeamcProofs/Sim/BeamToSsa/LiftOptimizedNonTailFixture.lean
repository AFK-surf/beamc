import BeamcProofs.Sim.BeamToSsa.LiftOptimizedEchoFixture
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailData

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

def mergedCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { core atoms with functions := vec [caller, TailCall.mergedCallee] }

def compactedCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { core atoms with functions := vec [caller, TailCall.compactedCallee] }

def input (prep : Prepared) : LiftInput :=
  ⟨alloc.vec.Vec.deref atomVector, extraAtoms, beamModule,
    { prep.context with label_func := labelFunctions, atom_map := atomMap },
    alloc.vec.Vec.deref (vec [])⟩

private theorem checkedInput (prep : Prepared) :
    input prep = ⟨alloc.vec.Vec.deref prep.plan.ctx.atoms.names, prep.plan.ctx.extra, beamModule,
      prep.context, alloc.vec.Vec.deref prep.plan.literals⟩ := by
  have atomTable : prep.plan.ctx.atoms.names = atomVector :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.atomNames
  have context : { prep.context with label_func := labelFunctions, atom_map := atomMap } = prep.context := by
    rw [← prep.labelFuncs, ← prep.atomMapAt]
  have literals : prep.plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr prep.noLiterals
  unfold input
  rw [context, literals, atomTable, prep.extraAt]

private def functionInfo (isCaller : Bool) : ssa.program.FuncInfo :=
  if isCaller then ⟨0#u32, 0#usize, 1#usize, 10#usize, 32#u32, 1#u32⟩
  else ⟨0#u32, 10#usize, 11#usize, 14#usize, 33#u32, 1#u32⟩

private def localLabels (isCaller : Bool) : alloc.vec.Vec U32 :=
  let none := ssa.program.NONE
  if isCaller then vec [none, 0#u32, 1#u32, none, none]
  else vec [none, none, none, 0#u32, 1#u32]

private def split (isCaller : Bool) (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l (functionInfo isCaller) (localLabels isCaller) with
    lit_base := 0#u32
    bstart := if isCaller then vec [0#usize, 2#usize] else vec [10#usize, 12#usize]
    bend := if isCaller then vec [2#usize, 10#usize] else vec [12#usize, 14#usize] }

private def layout (isCaller : Bool) (l : LiftInput) : FnLift :=
  { split isCaller l with lay := ⟨3#u32, if isCaller then 1#u32 else 0#u32, 0#u32⟩ }

private def effects (isCaller : Bool) (l : LiftInput) : FnLift :=
  let returned := { echoEffect with uses := vec [0#u32], terminator := true }
  let head := [echoEffect, { echoEffect with terminator := true }, echoEffect]
  let reset := { echoEffect with kill_y := true }
  let body := [reset, { echoEffect with uses := vec [0#u32], defs := vec [3#u32] },
    { echoEffect with defs := vec [0#u32] },
    { echoEffect with uses := vec [0#u32], defs := vec [0#u32], kill_x := true, raises := true },
    { echoEffect with uses := vec [3#u32, 0#u32], defs := vec [0#u32], raises := true }, reset]
  { layout isCaller l with effs := vec (head ++ (if isCaller then body else []) ++ [returned]) (by
      cases isCaller <;> scalar_tac) }

private def handlers (isCaller : Bool) (l : LiftInput) : FnLift :=
  { effects isCaller l with entry_state := vec [some (vec []), some (vec [])] }

private def analyzed (isCaller : Bool) (l : LiftInput) : FnLift :=
  { handlers isCaller l with live := vec [0#u64, 1#u64] }

private def fn (isCaller : Bool) : ssa.SsaFunction := if isCaller then caller else callee

def original (isCaller : Bool) : ssa.SsaBlock :=
  if isCaller then { row with id := 2#u32 } else echoRawReturn

def rawRows (isCaller : Bool) : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead, original isCaller]

private def initialRegisters (isCaller : Bool) (val : Option U32) :
    alloc.vec.Vec (Option ssa.ValId) :=
  if isCaller then vec [val, none, none, none] else vec [val, none, none]

private def scheduled (isCaller : Bool) (l : LiftInput) : FnLift :=
  { analyzed isCaller l with
    blocks := vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := initialRegisters isCaller (some 0#u32) }

private def afterInfo (isCaller : Bool) (l : LiftInput) : FnLift :=
  { scheduled isCaller l with
    blocks := vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := vec [.Term, .Term, .Term]
    regs := initialRegisters isCaller none }

private def beforeBody (isCaller : Bool) (l : LiftInput) : FnLift :=
  { afterInfo isCaller l with regs := initialRegisters isCaller (some 1#u32), cur := some 2#u32 }

inductive CallerSite where
  | allocate | save | argument | call | combine | deallocate | returning

def CallerSite.index : CallerSite → Usize
  | .allocate => 3#usize
  | .save => 4#usize
  | .argument => 5#usize
  | .call => 6#usize
  | .combine => 7#usize
  | .deallocate => 8#usize
  | .returning => 9#usize

def CallerSite.prefixRow : CallerSite → ssa.SsaBlock
  | .allocate | .save | .argument => echoRawBefore
  | .call => { echoRawBefore with instrs := vec [.ConstSmall 3#u32 27#i64] }
  | .combine => { echoRawBefore with instrs := vec [.ConstSmall 3#u32 27#i64, callInstr] }
  | .deallocate | .returning => { echoRawBefore with instrs := row.instrs }

def CallerSite.cursor (site : CallerSite) (l : LiftInput) : FnLift :=
  let before := beforeBody true l
  match site with
  | .allocate | .save => before
  | .argument => { before with regs := vec [some 1#u32, none, none, some 1#u32] }
  | .call =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := vec [.Term, .Term, .Term, .Term]
      regs := vec [some 3#u32, none, none, some 1#u32] }
  | .combine =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := vec [.Term, .Term, .Term, .Term, .Term]
      regs := vec [some 4#u32, none, none, some 1#u32] }
  | .deallocate =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := caller.val_types
      regs := vec [some 5#u32, none, none, some 1#u32] }
  | .returning =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := caller.val_types
      regs := vec [some 5#u32, none, none, none] }

def calleeCursor (l : LiftInput) : FnLift := beforeBody false l

private def emitted (isCaller : Bool) (l : LiftInput) : FnLift :=
  { (if isCaller then CallerSite.returning.cursor l else calleeCursor l) with
    blocks := rawRows isCaller
    cur := none }

private theorem analysis (isCaller : Bool) (prep : Prepared) :
    LiftFunction.Prepared (input prep) (functionInfo isCaller) (analyzed isCaller (input prep)) := by
  let l := input prep
  refine ⟨vec (List.replicate 5 ssa.program.NONE), split isCaller l, layout isCaller l,
    effects isCaller l, effects isCaller l, handlers isCaller l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

private theorem firstBlock (isCaller : Bool) (prep : Prepared) :
    FnLift.lift_block (scheduled isCaller (input prep)) (input prep) 0#usize =
      ok (.Ok (), afterInfo isCaller (input prep)) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem lastBlock (isCaller : Bool) (prep : Prepared) :
    FnLift.lift_block (afterInfo isCaller (input prep)) (input prep) 1#usize =
      ok (.Ok (), emitted isCaller (input prep)) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem emitAll (isCaller : Bool) (prep : Prepared) :
    FnLift.lift_all (analyzed isCaller (input prep)) (input prep) = ok (.Ok (), emitted isCaller (input prep)) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem compact (isCaller : Bool) :
    ssa.verify.compact_and_mark_loops_core (rawRows isCaller) = ok (.Ok (fn isCaller).blocks) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem body_successors (isCaller : Bool) :
    ssa.verify.block_succs (original isCaller) (alloc.vec.Vec.new U32) = ok (vec []) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private def firstIndex (isCaller : Bool) : Usize :=
  if isCaller then 3#usize else 13#usize

private def stopIndex (isCaller : Bool) : Usize :=
  if isCaller then 10#usize else 14#usize

private theorem started (isCaller : Bool) (prep : Prepared) :
    LiftLiteral.BlockStarts (afterInfo isCaller (input prep)) 1#usize
      (beforeBody isCaller (input prep), firstIndex isCaller) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨initialRegisters isCaller none, ?_, ?_⟩
  all_goals cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem done (isCaller : Bool) (prep : Prepared) :
    LiftCfgSim.blockBody (input prep) 1#usize (emitted isCaller (input prep), stopIndex isCaller) =
      ok (.done (.Ok (), emitted isCaller (input prep))) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private def CallerSite.next : CallerSite → Option CallerSite
  | .allocate => some .save
  | .save => some .argument
  | .argument => some .call
  | .call => some .combine
  | .combine => some .deallocate
  | .deallocate => some .returning
  | .returning => none

private theorem dispatch (prep : Prepared) (site : CallerSite) :
    let after := (site.next.map (fun next => next.cursor (input prep))).getD (emitted true (input prep))
    FnLift.lift_instr (site.cursor (input prep)) (input prep) site.index 1#usize = ok (.Ok 0#usize, after) := by
  cases site <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    dsimp only
    conv_lhs => cbv
    finish_lift_reduction

private theorem callerCursorSteps (prep : Prepared) (site : CallerSite) :
    let l := input prep
    let after := (site.next.map (fun next => (next.cursor l, next.index))).getD (emitted true l, 10#usize)
    LiftCfgSim.EmissionSteps l 1#usize (site.cursor l, site.index) after := by
  have lifted := dispatch prep site
  cases site
  all_goals
    refine .next (skip := 0#usize) .refl ?_ lifted rfl
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem calleeSteps (prep : Prepared) :
    LiftCfgSim.EmissionSteps (input prep) 1#usize (calleeCursor (input prep), 13#usize)
      (emitted false (input prep), 14#usize) := by
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem callerSuffix (prep : Prepared) (site : CallerSite) :
    LiftCfgSim.EmissionSteps (input prep) 1#usize (site.cursor (input prep), site.index)
      (emitted true (input prep), 10#usize) := by
  have returning := callerCursorSteps prep .returning
  have deallocated := Branch.append_emission (callerCursorSteps prep .deallocate) returning
  have restored := Branch.append_emission (callerCursorSteps prep .combine) deallocated
  have called := Branch.append_emission (callerCursorSteps prep .call) restored
  have argument := Branch.append_emission (callerCursorSteps prep .argument) called
  have saved := Branch.append_emission (callerCursorSteps prep .save) argument
  cases site
  · exact Branch.append_emission (callerCursorSteps prep .allocate) saved
  · exact saved
  · exact argument
  · exact called
  · exact restored
  · exact deallocated
  · exact returning

private theorem callerPrefix (prep : Prepared) (site : CallerSite) :
    LiftCfgSim.EmissionSteps (input prep) 1#usize (beforeBody true (input prep), 3#usize)
      (site.cursor (input prep), site.index) := by
  have first := callerCursorSteps prep .allocate
  have saved := Branch.append_emission first (callerCursorSteps prep .save)
  have argument := Branch.append_emission saved (callerCursorSteps prep .argument)
  have called := Branch.append_emission argument (callerCursorSteps prep .call)
  have restored := Branch.append_emission called (callerCursorSteps prep .combine)
  have deallocated := Branch.append_emission restored (callerCursorSteps prep .deallocate)
  cases site
  · exact .refl
  · exact first
  · exact saved
  · exact argument
  · exact called
  · exact restored
  · exact deallocated

private theorem infoSchedule (isCaller : Bool) (prep : Prepared) :
    LiftCfgSim.FunctionEmissionSteps (input prep) (scheduled isCaller (input prep), 0#usize)
      (afterInfo isCaller (input prep), 1#usize) := by
  exact .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ (firstBlock isCaller prep) rfl

private def linked (isCaller : Bool) (prep : Prepared) :
    LiftMixed.LinkedLift (core prep.plan.ctx.atoms.names) (fn isCaller) :=
  ⟨input prep, analyzed isCaller (input prep), emitted isCaller (input prep),
    by cases isCaller <;> simp [fn, core, functions, vec],
    ⟨functionInfo isCaller, analysis isCaller prep⟩, emitAll isCaller prep, compact isCaller,
    scheduled isCaller (input prep), rfl, 2#usize,
    .emit (infoSchedule isCaller prep) ⟨2#u32, rfl, by with_unfolding_all decide⟩ (lastBlock isCaller prep) rfl⟩

theorem caller_sites (prep : Prepared) :
    ∃ lifted : LiftMixed.LinkedLift (core prep.plan.ctx.atoms.names) caller,
      lifted.input = ⟨alloc.vec.Vec.deref prep.plan.ctx.atoms.names, prep.plan.ctx.extra, beamModule,
        prep.context, alloc.vec.Vec.deref prep.plan.literals⟩ ∧ lifted.emitted.blocks = rawRows true ∧
      (∀ site : CallerSite, lifted.emitsIn 1#usize site.index (site.cursor (input prep))) ∧
      LiftLiteral.ParamsBelow lifted.start := by
  refine ⟨linked true prep, checkedInput prep, rfl, fun site => ?_, ?_⟩
  rotate_left
  · change ∀ row ∈ (vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore] :
        alloc.vec.Vec ssa.SsaBlock).val, ∀ id ∈ row.params.val,
        id.val < (vec [ssa.ValType.Term, .Term] : alloc.vec.Vec ssa.ValType).val.length
    with_unfolding_all decide
  exact ⟨2#usize, afterInfo true (input prep), emitted true (input prep),
    (beforeBody true (input prep), 3#usize), (emitted true (input prep), 10#usize),
    infoSchedule true prep, lastBlock true prep, rfl, .refl, started true prep,
    callerPrefix prep site, callerSuffix prep site, done true prep⟩

theorem callee_site (prep : Prepared) :
    ∃ lifted : LiftMixed.LinkedLift (core prep.plan.ctx.atoms.names) callee,
      lifted.input = ⟨alloc.vec.Vec.deref prep.plan.ctx.atoms.names, prep.plan.ctx.extra, beamModule,
        prep.context, alloc.vec.Vec.deref prep.plan.literals⟩ ∧ lifted.emitted.blocks = rawRows false ∧
      lifted.emitsIn 1#usize 13#usize (calleeCursor (input prep)) := by
  refine ⟨linked false prep, checkedInput prep, rfl, ?_⟩
  exact ⟨2#usize, afterInfo false (input prep), emitted false (input prep),
    (calleeCursor (input prep), 13#usize), (emitted false (input prep), 14#usize),
    infoSchedule false prep, lastBlock false prep, rfl, .refl, started false prep, .refl,
    calleeSteps prep, done false prep⟩

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
