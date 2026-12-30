import BeamcProofs.Top.LiftTrampolineLanding
import BeamcProofs.Sim.BeamToSsa.LiftJumpEdges

/-! # A row that ends in a jump to a label

Two bytecodes end the placed row with `Jump` to the block of a label they name: `jump` (61) and `loop_rec_end` (24),
the second after its `RecvNext`. `label_jump_landing` is the target's side of both: the program holds the jump right
after the row's instructions, its arguments are defined, and it lands, silently, at the label (`PendingBlockLabel`).

* `jump_label_site`: a placed `jump` is a continuing site.
* `recv_end_site`: so is the second piece of a placed `loop_rec_end` (`PendingPieces.recvEnd`), where the source stands
  on `jump L` and the target on the row's `Jump`.
-/

namespace BeamcProofs.Top.LiftLabelJump

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

set_option maxHeartbeats 1000000

/-! ## The two dispatches -/

/-- A lifted `jump Label` resolves the label's target and closes the active row with the jump. -/
theorem jump_terminates {state after : FnLift} {input : LiftInput} {index block skip : Usize} {ins : beam.BeamInstr}
    {l : U32} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 61#u16)
    (operand : ins.args.val = [.Label l])
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ target args, FnLift.target state input l index = ok (.Ok (target, args)) ∧
      FnLift.terminate state (.Jump target args) = ok after := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [FnLift.lift_instr, indexed, bind_ok, opcode] at run
  obtain ⟨arg, argAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨status, resolved, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, argEq⟩ := vidx_ok _ _ _ argAt
  have argIs : arg = .Label l := by
    have : ins.args.val[0]? = some (.Label l) := by rw [operand]; rfl
    rw [List.getElem?_eq_getElem (by rw [operand]; simp)] at this
    exact argEq.trans (Option.some.inj this)
  subst argIs
  simp only [ssa.lift.label_of] at decoded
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
    simp only [FnLift.terminate, lift, bind_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    rw [closed, bind_ok]
    rfl

/-- A lifted `loop_rec_end Label` emits one instruction, then resolves the label's target and closes the row with the
jump. -/
theorem recv_end_terminates {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {l : U32} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 24#u16)
    (operand : ins.args.val = [.Label l])
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ instruction mid target args, FnLift.emit state instruction = ok mid ∧
      FnLift.target mid input l index = ok (.Ok (target, args)) ∧
      FnLift.terminate mid (.Jump target args) = ok after := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  rw [FnLift.lift_instr, indexed, bind_ok, opcode] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, received, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.lift_receive at received
  reduce_at received
  obtain ⟨mid, emitRun, received⟩ := (bind_eq_ok _ _ _).mp received
  obtain ⟨arg, argAt, received⟩ := (bind_eq_ok _ _ _).mp received
  obtain ⟨label, decoded, received⟩ := (bind_eq_ok _ _ _).mp received
  obtain ⟨status, resolved, received⟩ := (bind_eq_ok _ _ _).mp received
  have argIs : arg = .Label l := by
    obtain ⟨inside, argEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ argAt
    have h : ins.args.deref.val[(0#usize).val]? = some arg := by rw [List.getElem?_eq_getElem inside, argEq]
    rw [BeamcProofs.Ssa.deref_val, operand] at h
    exact (Option.some.inj h).symm
  subst argIs
  simp only [ssa.lift.label_of] at decoded
  obtain rfl := Result.ok_injective decoded
  unfold FnLift.prim0 at emitRun
  obtain ⟨instruction, -, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
  cases status with
  | Err err =>
    exfalso
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at received
    obtain ⟨rfl, rfl⟩ := received
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok edge =>
    obtain ⟨target, args⟩ := edge
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at received
    obtain ⟨done, closed, received⟩ := (bind_eq_ok _ _ _).mp received
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective received)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry_apply_pair] at run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨instruction, mid, target, args, emitRun, resolved, closed⟩

/-- The `effect_of` of a `loop_rec_end` lists its label (as `LiftJumpEdges.jump_edges`). -/
theorem recv_end_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {l : U32}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 24#u16) (operand : ins.args.val = [.Label l])
    {e0 : ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0)) : l ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [opcode] at run
  reduce_at run
  obtain ⟨arg, argAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, decoded, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  have argIs : arg = .Label l := by
    obtain ⟨inside, argEq⟩ := vidx_ok _ _ _ argAt
    have h : ins.args.val[(0#usize).val]? = some arg := by rw [List.getElem?_eq_getElem inside, argEq]
    rw [operand] at h
    exact (Option.some.inj h).symm
  subst argIs
  simp only [ssa.lift.label_of] at decoded
  obtain rfl := Result.ok_injective decoded
  change l ∈ v.val
  rw [BeamcProofs.Ssa.push_ok _ _ _ push]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-! ## The landing -/

/-- **The jump that ends a placed row, to a label its bytecode names.** The program holds it right after the row's
instructions; its arguments are read from the placement's registers; it lands at the label. -/
theorem label_jump_landing {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real) {s t : Frame}
    (site : FramePlacement core s t) {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop) {ins : beam.BeamInstr}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (notHandler : LiftEffectFields.handlerOpcode ins.opcode = false)
    (notBif : LiftBifFields.bifOpcode ins.opcode = false) {l id : U32} {block index : Usize}
    {arguments : alloc.vec.Vec ssa.ValId} (named : LiftHandlerAnalysis.LabelBlock site.state l block)
    (idAt : site.state.ssa_of.val[block.val]? = some id) (present : id ≠ BeamcCore.Lift.ssa.program.NONE)
    (edge : FnLift.edge_args site.state site.lifted.input block none index = ok (.Ok arguments))
    (listed : ∀ (st : FnLift) (e0 : ssa.lift.Eff),
      FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) → l ∈ e0.edges.val)
    (term : site.original.term = .Jump id arguments) {pc : Nat}
    (target : site.context.jumpTarget (.Label l) = some pc) :
    ∃ (jump : FullSsa.Edge) (writes : List (Nat × FullVal)) (landing count : Nat),
      lifted.fetch ⟨t.point.modAtom,
          CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.row.instrs.val.length⟩ =
        some (.reference (.control (.condBr (.constant (.bool true)) jump jump))) ∧
      jump.arguments.mapM (fun (slot, value) => (value.read t.regs).map (slot, ·)) = some writes ∧
      LandingPrefixAt lifted
        { t with
          point := ⟨t.point.modAtom, jump.target⟩
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) t.regs }
        { t with
          point := ⟨t.point.modAtom, landing⟩
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) t.regs } count ∧
      PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩ }
        { t with
          point := ⟨t.point.modAtom, landing⟩
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) t.regs } := by
  have targetMod : t.point.modAtom = site.fn.mod_atom.val := by rw [site.targetPc]
  have edgeAt : (termEdges site.original.term)[0]? = some (id, arguments) := by simp [term, termEdges]
  obtain ⟨pc', destination, final, dense, writes, pcAt, destRow, destReached, rankD, finalRow, _, _, readOk, path,
      pending⟩ :=
    edge_label_landing edgeArgsRead placementEntered setting codeFits site stopAt within found notHandler notBif named
      idAt present edge listed edgeAt t.regs (fun _ _ => rfl)
  have located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base :=
    LiftSsaExt.module_function_at_of_callee (uniqueIds core real) site.linked
  obtain ⟨denseRow, dest, finalSite, _, _, rankSite, siteRow, _, _, _, _, rankDest, fetched⟩ :=
    site.row_jump_fetch setting.links located site.lifted.rows site.originalAt site.reachable term destRow destReached
  have denseEq : denseRow = site.dense := UScalar.eq_of_val_eq (by rw [rankSite, site.rank])
  subst denseEq
  obtain rfl := Option.some.inj (siteRow.symm.trans site.rowAt)
  have destEq : dense = dest := UScalar.eq_of_val_eq (by rw [rankD, rankDest])
  subst destEq
  have pcEq : pc' = pc := by
    simp only [Frontend.Context.jumpTarget] at target
    split at target
    · cases target
    · exact Option.some.inj (pcAt.symm.trans target)
  subst pcEq
  rw [targetMod]
  exact ⟨_, writes, _, _, fetched, readOk, path _ rfl, pending⟩

/-- A resolved target is a target of the state before an emission too: `emit` changes only the rows. -/
theorem target_edge_before {state mid : FnLift} {instruction : ssa.SsaInstr} {input : LiftInput} {l id : U32}
    {index : Usize} {arguments : alloc.vec.Vec ssa.ValId} (emitted : FnLift.emit state instruction = ok mid)
    (resolved : FnLift.target mid input l index = ok (.Ok (id, arguments))) :
    ∃ block, LiftHandlerAnalysis.LabelBlock state l block ∧ state.ssa_of.val[block.val]? = some id ∧
      id ≠ BeamcCore.Lift.ssa.program.NONE ∧ FnLift.edge_args state input block none index = ok (.Ok arguments) := by
  obtain ⟨block, named, idAt, present, edge⟩ := LiftF0Rows.target_edge resolved
  have same := (LiftLiteral.emit_fields emitted).1
  have labels : mid.label_block = state.label_block := by rw [same]
  have numbers : mid.ssa_of = state.ssa_of := by rw [same]
  have regs : mid.regs = state.regs := by rw [same]
  have params : mid.param_regs = state.param_regs := by rw [same]
  refine ⟨block, ?_, numbers ▸ idAt, present, edge_args_congr regs params edge⟩
  unfold LiftHandlerAnalysis.LabelBlock at named ⊢
  rw [← labels]
  exact named

/-! ## The sites -/

/-- **A placed `jump` is a continuing site.** -/
theorem jump_label_site {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : State World}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame) {ins : beam.BeamInstr} {l : U32} {pc : Nat}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode = 61#u16)
    (operand : ins.args.val = [.Label l]) (target : site.context.jumpTarget (.Label l) = some pc)
    (fetched : folded.fetch s.frame.point = some (.reference (.jump pc))) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨stop, stopAt⟩ := site.stop_exists
  have within := site.before_stop_of_not_label stopAt found (by rw [opcode]; with_unfolding_all decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨id, arguments, resolved, terminated⟩ := jump_terminates found opcode operand dispatch
  obtain ⟨rowOut, closed, _, _⟩ := terminate_row terminated site.active site.prefixAt
  have rows := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [closed]; nofun) (List.getElem?_eq_some_iff.mp rowOut).1 (by omega)
  have shape : site.original = { site.prefixRow with term := .Jump id arguments } :=
    Option.some.inj ((site.originalAt.symm.trans final).trans rowOut)
  obtain ⟨block, named, idAt, present, edge⟩ := LiftF0Rows.target_edge resolved
  obtain ⟨jump, writes, landing, count, targetAt, readOk, path, pending⟩ :=
    label_jump_landing setting codeFits site stopAt within found (by rw [opcode]; decide) (by rw [opcode]; decide) named
      idAt present edge
      (fun _ _ run => LiftJumpEdges.jump_edges found opcode run (a := .Label l) (by rw [operand]; rfl)
        (by simp [ssa.lift.label_of]))
      (by rw [shape]) target
  have here : t.frame.point = ⟨t.frame.point.modAtom,
      CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.row.instrs.val.length⟩ := by
    have lower := site.widthLower
    have instrs : site.original.instrs = site.prefixRow.instrs := by rw [shape]
    rw [instrs] at lower
    have offset : site.offset = site.row.instrs.val.length := by
      rw [site.offsetEq, instrs]
      omega
    have point := site.targetPc
    rw [offset] at point
    rw [point]
  rw [← here] at targetAt
  exact ⟨some (count + 1), .placed site (.jumpToLabel fetched targetAt readOk path (.inr pending))⟩

/-- **The second piece of a placed `loop_rec_end` is a continuing site.** Both sides have done the receive step; the
source jumps to the label, the target runs the jump that ends the row. -/
theorem recv_end_site {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : State World}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (agree : StatesAgree core lifted s t)
    {sourceStart targetStart : Frame} (site : FramePlacement core sourceStart targetStart) {ins : beam.BeamInstr}
    {label : beam.BeamArg} {pc : Nat} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 24#u16) (operand : ins.args.val = [label]) (target : site.context.jumpTarget label = some pc)
    (sourceEq : s.frame = { sourceStart with point := { sourceStart.point with pc := sourceStart.point.pc + 1 } })
    (targetEq : t.frame = { targetStart with point := { targetStart.point with pc := targetStart.point.pc + 1 } })
    (fetched : folded.fetch s.frame.point = some (.reference (.jump pc))) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨l, rfl⟩ : ∃ l, label = .Label l := by
    cases label with
    | Label l => exact ⟨l, rfl⟩
    | _ => simp [Frontend.Context.jumpTarget] at target
  obtain ⟨stop, stopAt⟩ := site.stop_exists
  have within := site.before_stop_of_not_label stopAt found (by rw [opcode]; with_unfolding_all decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨instruction, mid, id, arguments, emitted, resolved, terminated⟩ :=
    recv_end_terminates found opcode operand dispatch
  obtain ⟨midEq, blocks⟩ := LiftLiteral.emit_fields emitted
  rw [site.active] at blocks
  obtain ⟨row, instrs, rowAt, updated, appended⟩ := blocks
  obtain rfl := Option.some.inj (rowAt.symm.trans site.prefixAt)
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have midRow : mid.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [updated]
    simp [inside]
  have midActive : mid.cur = some site.current := by rw [midEq]; exact site.active
  obtain ⟨rowOut, closed, _, _⟩ := terminate_row terminated midActive midRow
  have rows := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have final := LiftClosedRows.closed_row_final site.lifted site.emission site.active stopAt within dispatch
    (by rw [closed]; nofun) (List.getElem?_eq_some_iff.mp rowOut).1 (by omega)
  have shape : site.original = { site.prefixRow with instrs, term := .Jump id arguments } :=
    Option.some.inj ((site.originalAt.symm.trans final).trans rowOut)
  obtain ⟨block, named, idAt, present, edge⟩ := target_edge_before emitted resolved
  obtain ⟨jump, writes, landing, count, targetAt, readOk, path, pending⟩ :=
    label_jump_landing setting codeFits site stopAt within found (by rw [opcode]; decide) (by rw [opcode]; decide) named
      idAt present edge (fun _ _ run => recv_end_edges found opcode operand run) (by rw [shape]) target
  have here : t.frame.point = ⟨targetStart.point.modAtom,
      CoreToFullSsa.blockPc site.fn site.base site.dense.val + site.row.instrs.val.length⟩ := by
    have lower := site.widthLower
    have width : site.original.instrs.val.length = site.prefixRow.instrs.val.length + 1 := by
      rw [shape]
      simp [appended]
    have offset : site.offset + 1 = site.row.instrs.val.length := by
      rw [site.offsetEq]
      omega
    have point := site.targetPc
    rw [targetEq, point, ← offset, ← Nat.add_assoc]
  have regsEq : t.frame.regs = targetStart.regs := by rw [targetEq]
  have landingOf (W : RegFile) (dst : Nat) :
      ((t.withRegs W).atPc dst).frame = { targetStart with point := ⟨targetStart.point.modAtom, dst⟩, regs := W } := by
    simp only [State.atPc, State.withRegs, targetEq]
  have sourceOf : (s.atPc pc).frame = { sourceStart with point := ⟨sourceStart.point.modAtom, pc⟩ } := by
    simp only [State.atPc, sourceEq]
  refine ⟨some (count + 1), .piece (.recvEnd site found opcode operand target sourceEq targetEq)
    fun trace s' step => ?_⟩
  obtain ⟨left, right, next, t', ran, observed, span, agrees, segment⟩ :=
    matched_jump_landing (runtime := runtime) (count := count) (landing := _) fetched (here ▸ targetAt)
      (by rw [regsEq]; exact readOk) (by rw [regsEq, landingOf]; exact path)
      (.inr (by rw [sourceOf]; exact pending)) agree
  rw [ran] at step
  cases step
  exact ⟨right, t', observed, .emitted span, agrees, segment⟩

end BeamcProofs.Top.LiftLabelJump
