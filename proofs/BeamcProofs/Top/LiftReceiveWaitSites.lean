import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.ExcEdgeLanding
import BeamcProofs.Top.LiftB0Arms
import BeamcProofs.Top.LiftB0BifCaught
import BeamcProofs.Top.LiftB0MapSite
import BeamcProofs.Top.LiftBitReadSites
import BeamcProofs.Top.LiftCoverageRest
import BeamcProofs.Top.LiftFloatSites
import BeamcProofs.Top.LiftReceiveLook
import BeamcProofs.Top.LiftReceiveSend
import BeamcProofs.Top.LiftReceiveSites
import BeamcProofs.Top.LiftReceiveWait
import BeamcProofs.Top.LiftTestDecode

/-! # The family `receive`: `wait` (25), `wait_timeout` (26), and the pairs that wait

A placed `wait` or `wait_timeout` reaches, silently, a state whose next step answers the source's (`PlacedAnswer`):
the pair of `LiftReceiveWait.WaitPair`, or the check of a timeout that is none, which raises on both sides.

* `forever_answer`: `wait`. The row holds `recvWait` and ends in the jump to the label.
* `timed_answer`: `wait_timeout`. The row reads the timeout, checks it (the check carries the exception edge of an
  active handler), holds `recvWait` with an edge to a fresh row, and ends in the jump to the label. The fresh row is
  where the next bytecode goes on.
* `receive_family`, `receive_stops`: the family's `FamilySites` and `FamilyStops`.
* `waits_all`: `WaitsAll`, with `WaitPair` as the relation of the pairs that wait.
-/

namespace BeamcProofs.Top.LiftReceiveWaitSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (oneValue)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftCleanEntry (CleanEntry TabledEntry)
open BeamcProofs.Top.LiftCoverageRest (WaitsAll WaitsCovered)
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftOpcodeStops
open BeamcProofs.Top.LiftReceiveSites
open BeamcProofs.Top.LiftReceiveWait
open BeamcProofs.Top.LiftRecordFamilySites (arg_at)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions
open private messageBody lowerReceiveJump lowerTimedWait from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg
open private exception_edge_fields from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

set_option maxHeartbeats 3000000

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- **The target reaches, silently, a state that answers the source's step.** -/
def PlacedAnswer (runtime : Runtime World) (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    (core : ssa.SsaProgram) [ProgOf core] (s t : State World) : Prop :=
  ∃ r events, Steps (LiftSsaExt.step runtime program) t events r ∧ eraseInternalEvents events = [] ∧
    Answer runtime source program core s r

/-! ## The bytecode -/

theorem wait_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 25 args = some i) :
    ∃ resume target, args = [resume] ∧ ctx.jumpTarget resume = some target ∧ i = .wait target := by
  match args, at_ with
  | [resume], at_ =>
    obtain ⟨target, ht, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.jumpTarget resume).bind (fun target =>
      some (FullBeam.Instr.wait target)) = some i from at_)
    exact ⟨resume, target, rfl, ht, (Option.some.inj at_).symm⟩
  | [], at_ => cases at_
  | _ :: _ :: _, at_ => cases at_

theorem timed_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 26 args = some i) :
    ∃ resume duration target src, args = [resume, duration] ∧ ctx.jumpTarget resume = some target ∧
      ctx.src duration = some src ∧ i = .waitTimeout target src := by
  match args, at_ with
  | [resume, duration], at_ =>
    obtain ⟨target, ht, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.jumpTarget resume).bind (fun target =>
      (ctx.src duration).bind fun src => some (FullBeam.Instr.waitTimeout target src)) = some i from at_)
    obtain ⟨src, hs, at_⟩ := Option.bind_eq_some_iff.mp at_
    exact ⟨resume, duration, target, src, rfl, ht, hs, (Option.some.inj at_).symm⟩
  | [], at_ => cases at_
  | [_], at_ => cases at_
  | _ :: _ :: _ :: _, at_ => cases at_

/-- The effect of a `wait` lists its label. -/
theorem wait_edges {state : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {a : beam.BeamArg}
    {label : U32} (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 25#u16)
    (resumeArg : ins.args.val[0]? = some a) (labelOf : BeamcCore.Lift.ssa.lift.label_of a = ok label)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of state input j = ok (.Ok e0)) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [opcode] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  exact LiftB0Arms.pushed_label a0At targetRun push rfl resumeArg labelOf

/-- The effect of a `wait_timeout` lists its label. -/
theorem timed_edges {state : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {a : beam.BeamArg}
    {label : U32} (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 26#u16)
    (resumeArg : ins.args.val[0]? = some a) (labelOf : BeamcCore.Lift.ssa.lift.label_of a = ok label)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of state input j = ok (.Ok e0)) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [opcode] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, used, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  exact LiftB0Arms.pushed_label a0At targetRun push (LiftB0Arms.use_arg_edges used) resumeArg labelOf

/-! ## The lifter's side -/

/-- A closed row leaves the other rows and fields as they were. -/
theorem terminate_parts {state out : FnLift} {term : ssa.SsaTerm} (run : FnLift.terminate state term = ok out) :
    out = { state with blocks := out.blocks, cur := none } ∧
      LiftEmissionGrowth.RowsGrow state.blocks.val out.blocks.val ∧
      ∀ c : U32, state.cur ≠ some c → out.blocks.val[c.val]? = state.blocks.val[c.val]? := by
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨rows, closed⟩, step, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨grown, _, kept, rfl⟩ := LiftEmissionGrowth.Finish.terminate_block _ _ _ _ step
  obtain rfl := Result.ok_injective run
  exact ⟨rfl, grown, kept⟩

theorem new_block_longer {before fresh : FnLift} {c : U32} (run : FnLift.new_block before = ok (c, fresh)) :
    fresh.blocks.val.length = before.blocks.val.length + 1 := by
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨blocks, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  show blocks.val.length = _
  rw [BeamcProofs.Ssa.push_ok _ _ _ pushed]
  simp

theorem forever_parts {state after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    (run : messageBody (.receiveJump true) state input operands index = ok (.Ok (), after)) :
    ∃ emitted resume label target args, FnLift.emit state (.RecvWait none none) = ok emitted ∧
      Slice.index_usize operands 0#usize = ok resume ∧ BeamcCore.Lift.ssa.lift.label_of resume = ok label ∧
      FnLift.target emitted input label index = ok (.Ok (target, args)) ∧
      FnLift.terminate emitted (.Jump target args) = ok after := by
  simp only [messageBody] at run
  unfold lowerReceiveJump at run
  simp only [ite_true, ssa.lift.receive_wait_instr, bind_ok] at run
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨resume, resumeAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, labelled, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, args, closed, resolved, terminated, same⟩ := jump_parts run
  have same : after = closed := same
  subst same
  exact ⟨emitted, resume, label, target, args, emitRun, resumeAt, labelled, resolved, terminated⟩

theorem timed_parts {state after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    (run : messageBody .timedWait state input operands index = ok (.Ok (), after)) :
    ∃ duration v loaded edge edged validated cont allocated emitted resume label target args closed,
      Slice.index_usize operands 1#usize = ok duration ∧
      FnLift.read state input duration index = ok (.Ok v, loaded) ∧
      FnLift.exc_edge loaded input index = ok (.Ok edge, edged) ∧
      FnLift.emit edged (.Prim (alloc.vec.Vec.new ssa.ValId) .CheckTimeout (oneValue v) edge) = ok validated ∧
      FnLift.new_block validated = ok (cont, allocated) ∧
      FnLift.emit allocated (.RecvWait (some v) (some cont)) = ok emitted ∧
      Slice.index_usize operands 0#usize = ok resume ∧ BeamcCore.Lift.ssa.lift.label_of resume = ok label ∧
      FnLift.target emitted input label index = ok (.Ok (target, args)) ∧
      FnLift.terminate emitted (.Jump target args) = ok closed ∧ after = { closed with cur := some cont } := by
  simp only [messageBody] at run
  unfold lowerTimedWait at run
  obtain ⟨duration, durationAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, loaded, readRun, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨edge, edged, excRun, run⟩ := LiftLiteral.lift_continue_success run
  simp only [lift, bind_ok] at run
  obtain ⟨validated, checkRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨cont, allocated⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [ssa.lift.receive_wait_instr, bind_ok] at run
  obtain ⟨emitted, waitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨resume, resumeAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, labelled, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, args, closed, resolved, terminated, same⟩ := jump_parts run
  unfold FnLift.prim0 at checkRun
  simp only [ssa.lift.effect_primitive, bind_ok] at checkRun
  exact ⟨duration, v, loaded, edge, edged, validated, cont, allocated, emitted, resume, label, target, args, closed,
    durationAt, readRun, excRun, checkRun, newRun, waitRun, resumeAt, labelled, resolved, terminated, same⟩

/-! ## The linked rows -/

theorem lower_forever {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.RecvWait none none) link = some body) :
    body = .recvWaitForever := by
  cases program with
  | reference old => simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr] at lowered
    exact (Option.some.inj lowered).symm

theorem lower_wait {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {duration : ssa.ValId} {timedOut : U32}
    {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.RecvWait (some duration) (some timedOut)) link = some body) :
    body = .recvWait (CoreToFullSsa.operand entry duration) (CoreToFullSsa.blockPc f base timedOut.val) := by
  cases program with
  | reference old => simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr] at lowered
    obtain ⟨edge, edgeAt, same⟩ := Option.bind_eq_some_iff.mp lowered
    obtain rfl := (Option.some.inj same).symm
    unfold CoreToFullSsa.edge at edgeAt
    obtain ⟨row, _, edgeAt⟩ := Option.bind_eq_some_iff.mp edgeAt
    split at edgeAt
    · obtain rfl := Option.some.inj edgeAt
      rfl
    · cases edgeAt

/-- The check of a timeout without an edge, and on an edge to a handler. -/
theorem lower_check {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Option CoreToFullSsa.FunIndexTable} {dsts args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts .CheckTimeout args fail)
      (CoreToFullSsa.programLink core link) = some body) :
    (fail = none → LiftSsaExt.PrimitiveBlock .checkTimeout (args.val.map (CoreToFullSsa.operand entry))
      (dsts.val.map (CoreToFullSsa.slot entry)) none body) ∧
    (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget f base edge = some handler →
      body = .caughtPrimitive .checkTimeout (args.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  cases program with
  | reference old =>
    exfalso
    cases fail <;> simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    refine ⟨fun hf => ?_, fun edge handler hf caught => ?_⟩
    · subst hf
      simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
        CoreToFullSsa.Internal.continuation, primitiveBlock] at lowered
      subst lowered
      exact .extended _ _ _ _
    · subst hf
      unfold LiftSsaExt.instr at lowered
      simp [LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, LiftSsaExt.prim,
        LiftSsaExt.primitiveWithOperands, primitiveBlock, caught] at lowered
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp lowered
      exact (Option.some.inj h).symm

/-- Compaction renumbers the edge of a wait. -/
theorem set_instr_edge_wait {duration : Option ssa.ValId} {old new : U32} {map : Slice U32}
    {updated : ssa.SsaInstr}
    (step : ssa.verify.set_instr_edge (.RecvWait duration (some old)) map = ok updated)
    (newAt : map.val[old.val]? = some new) : updated = .RecvWait duration (some new) := by
  simp only [ssa.verify.set_instr_edge, lift, bind_ok] at step
  obtain ⟨n, found, step⟩ := (bind_eq_ok _ _ _).mp step
  obtain ⟨inside, value⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ found
  have h : map.val[(UScalar.cast .Usize old).val]? = some n := by
    rw [List.getElem?_eq_getElem inside, value]
  rw [BeamcProofs.Ssa.cast_usize, newAt] at h
  obtain rfl := Option.some.inj h
  exact (Result.ok_injective step).symm

/-! ## The jump that ends the row -/

/-- **The jump of a placed row to a label its bytecode names**, run from a later frame `u` of the same row: `u` keeps
the values bound before the instruction (as `LiftLabelJump.label_jump_landing`, whose `u` is the placement's own). -/
theorem jump_row_landing (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (notHandler : LiftEffectFields.handlerOpcode p.ins.opcode = false)
    (notBif : LiftBifFields.bifOpcode p.ins.opcode = false) {l id : U32} {block index : Usize}
    {arguments : alloc.vec.Vec ssa.ValId} (named : LiftHandlerAnalysis.LabelBlock p.site.state l block)
    (idAt : p.site.state.ssa_of.val[block.val]? = some id) (present : id ≠ BeamcCore.Lift.ssa.program.NONE)
    (edge : FnLift.edge_args p.site.state p.site.lifted.input block none index = ok (.Ok arguments))
    (listed : ∀ (st : FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      FnLift.effect_of st p.site.lifted.input p.site.bytecode = ok (.Ok e0) → l ∈ e0.edges.val)
    (term : p.site.original.term = .Jump id arguments) {pc k : Nat} (target : p.site.context.pc l.val = some pc)
    (width : p.site.original.instrs.val.length = p.site.prefixRow.instrs.val.length + k) {u : Frame}
    (sameMod : u.point.modAtom = t.frame.point.modAtom) (sameHandlers : u.handlers = t.frame.handlers)
    (sameCaught : u.caught = t.frame.caught)
    (kept : ∀ a : ssa.ValId, a.val < p.site.state.val_types.val.length →
      u.regs (CoreToFullSsa.slot p.site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot p.site.entry.params.val a)) :
    ∃ (jump : FullSsa.Edge) (writes : List (Nat × FullVal)) (landing : Frame) (count : Nat),
      lifted.fetch { t.frame.point with pc := t.frame.point.pc + k } =
        some (.reference (.control (.condBr (.constant (.bool true)) jump jump))) ∧
      jump.arguments.mapM (fun (slot, value) => (value.read u.regs).map (slot, ·)) = some writes ∧
      LandingPrefixAt lifted
        { u with
          point := { u.point with pc := jump.target }
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) u.regs } landing count ∧
      PendingBlockLabel core (s.atPc pc).frame landing := by
  have edgeAt : (termEdges p.site.original.term)[0]? = some (id, arguments) := by simp [term, termEdges]
  obtain ⟨pc', destination, final, dense, writes, pcAt, destRow, destReached, rankD, finalRow, _, _, readOk, path,
      pending⟩ :=
    edge_label_landing edgeArgsRead placementEntered p.setting p.shape.codeFits p.site p.stopAt p.within p.found
      notHandler notBif named idAt present edge listed edgeAt u.regs kept
  obtain rfl := Option.some.inj (pcAt.symm.trans target)
  have located : CoreToFullSsa.ModuleFunctionAt core p.site.fn p.site.base :=
    LiftSsaExt.module_function_at_of_callee (uniqueIds core real) p.site.linked
  obtain ⟨denseRow, dest, finalSite, _, _, rankSite, siteRow, _, _, _, _, rankDest, fetched⟩ :=
    p.site.row_jump_fetch p.setting.links located p.site.lifted.rows p.site.originalAt p.site.reachable term destRow
      destReached
  have denseEq : denseRow = p.site.dense := UScalar.eq_of_val_eq (by rw [rankSite, p.site.rank])
  subst denseEq
  obtain rfl := Option.some.inj (siteRow.symm.trans p.site.rowAt)
  have destEq : dense = dest := UScalar.eq_of_val_eq (by rw [rankD, rankDest])
  subst destEq
  have here : ({ t.frame.point with pc := t.frame.point.pc + k } : Point) = ⟨p.site.fn.mod_atom.val,
      CoreToFullSsa.blockPc p.site.fn p.site.base p.site.dense.val + p.site.row.instrs.val.length⟩ := by
    have lower := p.site.widthLower
    have offset : p.site.offset + k = p.site.row.instrs.val.length := by
      rw [p.site.offsetEq]
      omega
    rw [p.site.targetPc, ← offset, ← Nat.add_assoc]
  have targetMod : u.point.modAtom = p.site.fn.mod_atom.val := by rw [sameMod, p.site.targetPc]
  obtain ⟨⟨m, upc⟩, regs, handlers, caught⟩ := u
  dsimp only at sameHandlers sameCaught targetMod readOk
  subst sameHandlers sameCaught targetMod
  rw [here]
  exact ⟨_, writes, _, _, fetched, readOk, path _ rfl, pending⟩

/-! ## `wait` -/

theorem forever_answer (p : PlacedAt runtime core real lifted folded entry s t 25 instruction)
    (family : instrFamily instruction = .receive) : PlacedAnswer runtime folded lifted core s t := by
  obtain ⟨i, same, single, at_⟩ := placed_single p family (by decide)
  obtain ⟨resumeArg, pc, args, resumeDec, rfl⟩ := wait_decoded at_
  have fetched := p.fetched.trans (congrArg some same)
  obtain ⟨l, rfl, labelPc⟩ := LiftTestDecode.jumpTarget_label resumeDec
  have opcode : p.ins.opcode = 25#u16 := UScalar.eq_of_val_eq p.opcode
  obtain ⟨skip, after, dispatch, _, run⟩ := message_run p (.receiveJump true) rfl
  obtain ⟨emitted, resume, label, id, arguments, emitRun, resumeAt, labelled, resolved, terminated⟩ :=
    forever_parts run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 0#usize) (x := .Label l) (by simp [args])).symm.trans resumeAt)
  obtain rfl : l = label := Result.ok_injective labelled
  obtain ⟨instrs, shape, emittedAt, holds⟩ := emit_at emitRun p.site.active p.site.prefixAt
  obtain ⟨nextAt, closed, _, _⟩ := terminate_row terminated (by rw [shape]; exact p.site.active) emittedAt
  obtain ⟨body, lowered, code⟩ := first_row p dispatch nextAt holds rfl
  obtain rfl := lower_forever lowered
  -- the row is final
  have rows := p.site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  have final := LiftClosedRows.closed_row_final p.site.lifted p.site.emission p.site.active p.stopAt p.within dispatch
    (by rw [closed]; nofun) (List.getElem?_eq_some_iff.mp nextAt).1 (by omega)
  have whole : p.site.original = { p.site.prefixRow with instrs, term := .Jump id arguments } :=
    Option.some.inj ((p.site.originalAt.symm.trans final).trans nextAt)
  -- the jump
  obtain ⟨dest, named, numbered, present, edge⟩ := LiftB0Arms.target_label_edge resolved
  have named' : LiftHandlerAnalysis.LabelBlock p.site.state l dest := by
    obtain ⟨number, numberAt, ne, eq⟩ := named
    exact ⟨number, by rw [shape] at numberAt; exact numberAt, ne, eq⟩
  obtain ⟨jump, writes, landing, count, jumpAt, readEdge, path, arrives⟩ :=
    jump_row_landing p (by rw [opcode]; decide) (by rw [opcode]; decide) named'
      (by rw [shape] at numbered; exact numbered) present
      (LiftB0Arms.edge_args_congr (by rw [shape]) (by rw [shape]) edge)
      (fun _ _ ran => wait_edges p.found opcode (by simp [args]) labelled ran) (by rw [whole]) (k := 1) labelPc
      (by rw [whole]; simp [holds]) (u := t.frame) rfl rfl rfl (fun _ _ => rfl)
  refine ⟨t, [], .refl _, rfl, WaitPair.answer (.intro (value := .atom runtime.infinityAtom) (duration := none)
    (timedOut := none) (resume := pc) (fun q => ?_) (fun q => ?_) ?_ jumpAt readEdge path arrives
    (fun finite => absurd rfl finite) p.agree.saved p.agree.process (.inl code))⟩
  · rw [LiftGuard.source_fetch_reference runtime folded { s with process := q } fetched]
    rfl
  · rw [LiftSsaExt.step_of_fetch runtime lifted { t with process := q } code]
    rfl
  · simp [timeoutValue]

/-! ## `wait_timeout` -/

theorem prepend_nil (run : TracedStep (State World)) : run.prepend [] = run := by cases run <;> rfl

theorem timed_answer (p : PlacedAt runtime core real lifted folded entry s t 26 instruction)
    (family : instrFamily instruction = .receive) : PlacedAnswer runtime folded lifted core s t := by
  obtain ⟨i, same, single, at_⟩ := placed_single p family (by decide)
  obtain ⟨resumeArg, durationArg, pc, src, args, resumeDec, durationDec, rfl⟩ := timed_decoded at_
  have fetched := p.fetched.trans (congrArg some same)
  obtain ⟨l, rfl, labelPc⟩ := LiftTestDecode.jumpTarget_label resumeDec
  have opcode : p.ins.opcode = 26#u16 := UScalar.eq_of_val_eq p.opcode
  -- the source reads its timeout
  have sourceStep (q : Process World) : LiftGuard.sourceStep runtime folded { s with process := q } =
      match src.read s.frame.regs with
      | some value => waitTimeout runtime { s with process := q } pc value
      | none => .stuck := by
    rw [LiftGuard.source_fetch_reference runtime folded { s with process := q } fetched]
    rfl
  obtain ⟨value, valueRead⟩ : ∃ value, src.read s.frame.regs = some value := by
    cases h : src.read s.frame.regs with
    | some value => exact ⟨value, rfl⟩
    | none =>
      refine absurd ?_ p.notStuck
      have := sourceStep s.process
      rw [h] at this
      exact this
  have sourceRuns (q : Process World) : LiftGuard.sourceStep runtime folded { s with process := q } =
      waitTimeout runtime { s with process := q } pc value := by
    rw [sourceStep q, valueRead]
  -- the dispatch
  obtain ⟨skip, after, dispatch, skipZero, run⟩ := message_run p .timedWait rfl
  obtain ⟨durationArg', v, loaded, edge, edged, validated, cont, allocated, emitted, resume, label, id, arguments,
    closed, durationAt, readRun, excRun, checkRun, newRun, waitRun, resumeAt, labelled, resolved, terminated,
    afterEq⟩ := timed_parts run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 0#usize) (x := .Label l) (by simp [args])).symm.trans resumeAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 1#usize) (x := durationArg) (by simp [args])).symm.trans durationAt)
  obtain rfl : l = label := Result.ok_injective labelled
  have rows := p.site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  obtain ⟨rowsFit, typesKept, litsKept, _⟩ := LiftB0Test.dispatch_bounds p.site rows p.stopAt p.within dispatch
  -- growth through the dispatch
  have growsRead : LiftEmissionGrowth.Grows p.site.state loaded :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1
  have growsExc : LiftEmissionGrowth.Grows loaded edged :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.exc_edge _ _ _ held _ excRun).1
  have growsCheck : LiftEmissionGrowth.Grows edged validated :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.emit _ _ held _ checkRun).1
  have growsNew : LiftEmissionGrowth.Grows validated allocated :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.new_block _ held _ newRun).1
  have growsWait : LiftEmissionGrowth.Grows allocated emitted :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.emit _ _ held _ waitRun).1
  obtain ⟨closedShape, closedRows, closedKept⟩ := terminate_parts terminated
  have validatedFit : validated.blocks.val.length < 2 ^ 32 := by
    have longer := new_block_longer newRun
    have r1 := growsWait.rows.length_le
    have r2 := closedRows.length_le
    have r3 : after.blocks.val.length = closed.blocks.val.length := by rw [afterEq]
    omega
  have loadedFit : loaded.blocks.val.length < 2 ^ 32 := by
    have r1 := growsExc.rows.length_le
    have r2 := growsCheck.rows.length_le
    omega
  -- the operand
  have mono := read_mono readRun p.site.active
  obtain ⟨regsR, layR, curR, _, hstackR, _⟩ := mono.fields
  have labelsR : loaded.label_block = p.site.state.label_block :=
    congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun)
  have loadedActive : loaded.cur = some p.site.current := curR.trans p.site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ p.site.prefixAt
  have grown := grownF.length_le
  -- the exception edge and the check
  obtain ⟨edgedShape, _, _, rowsKept, noneIff⟩ := exception_edge_fields excRun loadedFit
  have edgedActive : edged.cur = some p.site.current := by rw [edgedShape]; exact loadedActive
  obtain ⟨instrsC, validatedShape, validatedAt, holdsC⟩ := emit_at checkRun edgedActive (rowsKept _ _ rowAtF)
  have validatedActive : validated.cur = some p.site.current := by rw [validatedShape]; exact edgedActive
  have currentInside : p.site.current.val < validated.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp validatedAt).1
  -- the fresh row and the wait
  obtain ⟨allocatedShape, contVal, allocatedBlocks⟩ := LiftExcEdge.new_block_row newRun validatedFit
  have allocatedActive : allocated.cur = some p.site.current := by rw [allocatedShape]; exact validatedActive
  have allocatedAt : allocated.blocks.val[p.site.current.val]? = some { rowF with instrs := instrsC } := by
    rw [allocatedBlocks, List.getElem?_append_left currentInside]; exact validatedAt
  have contAllocated : allocated.blocks.val[cont.val]? = some (LiftExcEdge.newRow cont) := by
    rw [allocatedBlocks, contVal, List.getElem?_append_right (le_refl _)]; simp
  obtain ⟨instrsW, emittedShape, emittedAt, holdsW⟩ := emit_at waitRun allocatedActive allocatedAt
  have emittedActive : emitted.cur = some p.site.current := by rw [emittedShape]; exact allocatedActive
  have contEmitted : emitted.blocks.val[cont.val]? = some (LiftExcEdge.newRow cont) := by
    obtain ⟨_, blocks⟩ := LiftLiteral.emit_fields waitRun
    rw [allocatedActive] at blocks
    obtain ⟨_, _, _, updated, _⟩ := blocks
    rw [updated, List.getElem?_set_ne (by omega)]
    exact contAllocated
  have freshRow : cont ≠ p.site.current := by
    intro equal
    rw [equal] at contVal
    omega
  -- the closed row
  obtain ⟨closedAt, _, _, _⟩ := terminate_row terminated emittedActive emittedAt
  have contClosed : closed.blocks.val[cont.val]? = some (LiftExcEdge.newRow cont) := by
    rw [closedKept cont (by rw [emittedActive]; intro h; exact freshRow (Option.some.inj h).symm)]
    exact contEmitted
  have moved : after.cur = some cont := by rw [afterEq]
  have nextAt : after.blocks.val[p.site.current.val]? =
      some { rowF with instrs := instrsW, term := .Jump id arguments } := by rw [afterEq]; exact closedAt
  have contAfter : after.blocks.val[cont.val]? = some (LiftExcEdge.newRow cont) := by rw [afterEq]; exact contClosed
  have final := LiftClosedRows.closed_row_final p.site.lifted p.site.emission p.site.active p.stopAt p.within dispatch
    (by rw [moved]; intro h; exact freshRow (Option.some.inj h)) (List.getElem?_eq_some_iff.mp nextAt).1 (by omega)
  have whole : p.site.original = { rowF with instrs := instrsW, term := .Jump id arguments } :=
    Option.some.inj ((p.site.originalAt.symm.trans final).trans nextAt)
  have instrsAll : p.site.original.instrs.val = rowF.instrs.val ++
      [.Prim (alloc.vec.Vec.new ssa.ValId) .CheckTimeout (oneValue v) edge, .RecvWait (some v) (some cont)] := by
    rw [whole]
    show instrsW.val = _
    rw [holdsW]
    show instrsC.val ++ _ = _
    rw [holdsC, List.append_assoc]
    rfl
  have checkAt : p.site.original.instrs.val[p.site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - p.site.prefixRow.instrs.val.length)]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) .CheckTimeout (oneValue v) edge) := by
    rw [Nat.add_sub_cancel' grown, instrsAll, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have waitAt : p.site.original.instrs.val[p.site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - p.site.prefixRow.instrs.val.length + 1)]? =
      some (.RecvWait (some v) (some cont)) := by
    rw [← Nat.add_assoc, Nat.add_sub_cancel' grown, instrsAll, List.getElem?_append_right (Nat.le_add_right _ 1),
      Nat.add_sub_cancel_left]
    rfl
  -- the fields after the dispatch
  have regsA : after.regs = loaded.regs := by
    rw [afterEq]; change closed.regs = _
    rw [closedShape]; change emitted.regs = _
    rw [emittedShape]; change allocated.regs = _
    rw [allocatedShape]; change validated.regs = _
    rw [validatedShape]; change edged.regs = _
    rw [edgedShape]
  have layA : after.lay = loaded.lay := by
    rw [afterEq]; change closed.lay = _
    rw [closedShape]; change emitted.lay = _
    rw [emittedShape]; change allocated.lay = _
    rw [allocatedShape]; change validated.lay = _
    rw [validatedShape]; change edged.lay = _
    rw [edgedShape]
  have stackA : after.hstack = p.site.state.hstack := by
    rw [afterEq]; change closed.hstack = _
    rw [closedShape]; change emitted.hstack = _
    rw [emittedShape]; change allocated.hstack = _
    rw [allocatedShape]; change validated.hstack = _
    rw [validatedShape]; change edged.hstack = _
    rw [edgedShape]; exact hstackR
  have typesA : after.val_types = emitted.val_types := by
    rw [afterEq]; change closed.val_types = _
    rw [closedShape]
  have litsA : after.new_lits = emitted.new_lits := by
    rw [afterEq]; change closed.new_lits = _
    rw [closedShape]
  have growsRow : LiftEmissionGrowth.Grows edged emitted := (growsCheck.trans growsNew).trans growsWait
  have growsLoaded : LiftEmissionGrowth.Grows loaded emitted := growsExc.trans growsRow
  have regsE : emitted.regs = p.site.state.regs := by
    rw [emittedShape]; change allocated.regs = _
    rw [allocatedShape]; change validated.regs = _
    rw [validatedShape]; change edged.regs = _
    rw [edgedShape]; exact regsR
  have labelsE : emitted.label_block = p.site.state.label_block := by
    rw [emittedShape]; change allocated.label_block = _
    rw [allocatedShape]; change validated.label_block = _
    rw [validatedShape]; change edged.label_block = _
    rw [edgedShape]; exact labelsR
  have numbersE : emitted.ssa_of = p.site.state.ssa_of := growsLoaded.numbers.trans growsRead.numbers
  have paramsE : emitted.param_regs = p.site.state.param_regs := growsLoaded.params.trans growsRead.params
  -- the target reads the timeout
  have typesF : loaded.val_types.val <+: p.site.fn.val_types.val := by
    rw [typesA] at typesKept; exact growsLoaded.types.trans typesKept
  have litsF : loaded.new_lits.val <+: p.site.lifted.emitted.new_lits.val := by
    rw [litsA] at litsKept; exact growsLoaded.lits.trans litsKept
  obtain ⟨ready, events, setup, done, targetRead, kept⟩ := LiftBitReadSites.context_reads p.setting p.site p.linked
    readRun (p.inRange (by simp [args])) durationDec valueRead rowF rowAtF
    (by rw [instrsAll]; exact List.prefix_append _ _) typesF litsF
  have located := LiftSsaExt.module_function_at_of_callee (uniqueIds core real) p.site.linked
  obtain ⟨ids, updated, checkBody, step, keptPrim, checkLowered, checkCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at p.site p.setting.links located rows checkAt
  rw [← done.point] at checkCode
  have clear : ready.frame.handlers = [] := setup.handlers.trans p.site.handlers.2.1
  have worlds : ({ s.process with reds := 0 } : Process World) = { ready.process with reds := 0 } := by
    rw [p.agree.process, setup.process]
  have saved : List.Forall₂ (SavedFramesAgree core lifted) s.stack ready.stack := by
    rw [setup.stack]; exact p.agree.saved
  -- the shape of the check: a handler decides the edge
  obtain ⟨next, nextIdx, emission⟩ :=
    p.site.lifted.emitsIn_successor p.site.emission p.site.active p.stopAt p.within dispatch
  have checkShape :
      (s.frame.handlers = [] ∧ LiftSsaExt.PrimitiveBlock .checkTimeout
        ((oneValue v).val.map (CoreToFullSsa.operand p.site.entry.params.val)) [] none checkBody) ∨
      ∃ (handler : Handler) (outer : List Handler) (target : LiftSsaExt.ExceptionTarget),
        s.frame.handlers = handler :: outer ∧
        HandlersMeet core lifted handler outer target.handler s.frame ready.frame ∧
        checkBody = .caughtPrimitive .checkTimeout
          ((oneValue v).val.map (CoreToFullSsa.operand p.site.entry.params.val)) [] target := by
    cases edge with
    | none =>
      obtain rfl := LiftFloatSites.set_instr_edge_prim_none step
      refine .inl ⟨?_, (lower_check checkLowered).1 rfl⟩
      have emptyStack : p.site.state.hstack.val = [] := by rw [← hstackR]; exact noneIff.mp rfl
      have h := p.site.handlers.1
      rw [p.uncaught, emptyStack] at h
      simpa using h
    | some old =>
      obtain ⟨handler, outer, sourceHandler⟩ : ∃ handler outer, s.frame.handlers = handler :: outer := by
        cases hs : s.frame.handlers with
        | cons handler outer => exact ⟨handler, outer, rfl⟩
        | nil =>
          exfalso
          have h := p.site.handlers.1
          rw [p.uncaught, hs] at h
          have empty : p.site.state.hstack.val = [] := by
            simpa using (List.forall₂_nil_left_iff.mp h)
          exact absurd (noneIff.mpr (by rw [hstackR]; exact empty)) (by simp)
      obtain ⟨new, rfl⟩ := LiftFloatSites.set_instr_edge_prim_some step
      have growsTail : LiftEmissionGrowth.Grows edged after := LiftEmissionGrowth.grows_of_keeps fun _ held => by
        have k1 := (LiftEmissionGrowth.Worker.emit _ _ held _ checkRun).1
        have k2 := (LiftEmissionGrowth.Worker.new_block _ k1 _ newRun).1
        have k3 := (LiftEmissionGrowth.Worker.emit _ _ k2 _ waitRun).1
        have k4 := LiftEmissionGrowth.keeps_finish_fresh (blocks := closed.blocks) (current := some cont) k3 closedRows
          closedKept rfl (.inr (by
            rw [contVal]
            exact growsCheck.rows.length_le))
        rw [afterEq, closedShape]
        exact k4
      have checkAtJ : p.site.original.instrs.val[rowF.instrs.val.length]? =
          some (.Prim (alloc.vec.Vec.new ssa.ValId) .CheckTimeout (oneValue v) (some old)) := by
        rw [← Nat.add_sub_cancel' grown]; exact checkAt
      have excOp : ExcEdgeOp p.site
          (p.site.offset + (rowF.instrs.val.length - p.site.prefixRow.instrs.val.length)) :=
        ⟨loaded, edged, after, p.site.bytecode, p.site.block, next, old, rowF.instrs.val.length, _, excRun,
          growsRead, regsR, hstackR, labelsR, loadedActive, growsTail, emission, checkAtJ, rfl, by
            rw [p.site.offsetEq]; omega⟩
      obtain ⟨target, caught, -, meet⟩ := exc_edge_row_meets p.setting p.shape.codeFits p.site excOp
        keptPrim (edge := new) rfl sourceHandler (tgt := ready.frame)
        (by have moved := congrArg Point.modAtom done.point; exact moved) done.startRegisters
      exact .inr ⟨handler, outer, target, sourceHandler, meet, (lower_check checkLowered).2 new target rfl caught⟩
  cases valid : timeoutValue runtime value with
  | none =>
    -- the timeout is none: both sides raise
    have eval : LiftSsaExt.Primitive.checkTimeout.eval runtime ready.currentModule ready.process [value] =
        .failed ⟨.error, .atom runtime.timeoutValueAtom, .nil⟩
          { ready.process with mailbox := ready.process.mailbox.reset } := by
      simp [LiftSsaExt.Primitive.eval, valid]
    refine ⟨ready, events, setup.steps, setup.silent, raise_answer
      (p := { s.process with mailbox := s.process.mailbox.reset })
      (q := { ready.process with mailbox := ready.process.mailbox.reset })
      (exc := ⟨.error, .atom runtime.timeoutValueAtom, .nil⟩) ?_ ?_ clear saved ?_⟩
    · refine (sourceRuns s.process).trans ?_
      unfold waitTimeout
      rw [valid]
    · rcases checkShape with ⟨sourceClear, shape⟩ | ⟨handler, outer, target, active, meet, rfl⟩
      · exact .inl ⟨sourceClear, (LiftSsaExt.unhandled_primitive_step runtime lifted ready checkCode shape targetRead
          eval).trans (prepend_nil _)⟩
      · exact .inr ⟨handler, outer, target, active, meet, (LiftSsaExt.caught_primitive_step runtime lifted ready
          checkCode targetRead eval).trans (prepend_nil _)⟩
    · have boxes : ready.process.mailbox = s.process.mailbox := (congrArg Process.mailbox worlds).symm
      rw [boxes]
      exact congrArg (fun q : Process World => { q with mailbox := s.process.mailbox.reset }) worlds
  | some duration =>
    have eval : LiftSsaExt.Primitive.checkTimeout.eval runtime ready.currentModule ready.process [value] =
        .values [] ready.process [] := by
      simp [LiftSsaExt.Primitive.eval, valid]
    have checked : LiftSsaExt.step runtime lifted ready = .next [] ready.advance := by
      rcases checkShape with ⟨_, shape⟩ | ⟨_, _, target, _, _, rfl⟩
      · exact LiftSsaExt.primitive_success_step checkCode shape targetRead eval (by simp [FullSsa.bindResults])
      · exact LiftSsaExt.caught_primitive_success_step checkCode targetRead eval (by simp [FullSsa.bindResults])
    -- the wait and its edge
    have successor := p.site.instr_edge_successor waitAt rfl
    have reached : LiftReachability.Reachable p.site.lifted.emitted.blocks cont.val := .edge p.site.reachable successor
    obtain ⟨contFinal, contFinalAt, _, _⟩ := (p.site.lifted.emitsIn_retained emission).1 _ _ contAfter
    obtain ⟨ids', updated', new, waitBody, step', newAt, newRank, waitLowered, waitCode⟩ :=
      p.site.fetch_edge_instruction p.setting.links located rows waitAt contFinalAt reached
    obtain rfl := set_instr_edge_wait step' (by rw [BeamcProofs.Ssa.deref_val]; exact newAt)
    obtain rfl := lower_wait waitLowered
    have waitPoint : ready.advance.frame.point = { t.frame.point with
        pc := t.frame.point.pc + (rowF.instrs.val.length - p.site.prefixRow.instrs.val.length + 1) } := by
      show ({ ready.frame.point with pc := ready.frame.point.pc + 1 } : Point) = _
      rw [done.point]
      simp only [Nat.add_assoc]
    rw [← waitPoint] at waitCode
    have targetRead' : (CoreToFullSsa.operand p.site.entry.params.val v).read ready.frame.regs = some value := by
      have h : [(CoreToFullSsa.operand p.site.entry.params.val v)].mapM (FullSsa.Operand.read ready.frame.regs) =
        some [value] := targetRead
      cases r : (CoreToFullSsa.operand p.site.entry.params.val v).read ready.frame.regs with
      | none => simp [r] at h
      | some x => simpa [r] using h
    have targetMod : ready.advance.frame.point.modAtom = t.frame.point.modAtom := by rw [waitPoint]
    -- the jump to the label
    obtain ⟨dest, named, numbered, present, edgeArgs⟩ := LiftB0Arms.target_label_edge resolved
    have named' : LiftHandlerAnalysis.LabelBlock p.site.state l dest := by
      obtain ⟨number, numberAt, ne, eq⟩ := named
      exact ⟨number, by rw [← labelsE]; exact numberAt, ne, eq⟩
    obtain ⟨jump, writes, landing, count, jumpAt, readEdge, path, arrives⟩ :=
      jump_row_landing p (by rw [opcode]; decide) (by rw [opcode]; decide) named' (by rw [← numbersE]; exact numbered)
        present (LiftB0Arms.edge_args_congr regsE paramsE edgeArgs)
        (fun _ _ ran => timed_edges p.found opcode (by simp [args]) labelled ran) (by rw [whole])
        (k := rowF.instrs.val.length - p.site.prefixRow.instrs.val.length + 2) labelPc
        (by rw [instrsAll]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        (u := ready.advance.frame) targetMod setup.handlers setup.caught kept
    have jumpPoint : ready.advance.advance.frame.point = { t.frame.point with
        pc := t.frame.point.pc + (rowF.instrs.val.length - p.site.prefixRow.instrs.val.length + 2) } := by
      show ({ ready.advance.frame.point with pc := ready.advance.frame.point.pc + 1 } : Point) = _
      rw [waitPoint]
      simp only [Nat.add_assoc]
    rw [← jumpPoint] at jumpAt
    -- the fresh row, where the next bytecode goes on
    have sizedA : LiftFrame.RegistersSized after := by
      have w := p.site.registerWidth
      unfold LiftFrame.RegistersSized at w ⊢
      rw [regsA, layA, regsR, layR]; exact w
    have handlersReady : FrameHandlersAgree p.site.context p.site.state s.frame ready.frame :=
      LiftB0MapSite.handlers_of_same p.site.handlers done.handlersTarget.1 done.handlersTarget.2
    obtain ⟨dense, _, after', denseRank, _, freshPath, placed⟩ :=
      p.site.fresh_row_reached p.setting.links (uniqueIds core real) rows p.stopAt p.within dispatch moved contAfter
        rfl reached (s' := s.advance.frame) (u := ready.advance.frame)
        (fun next step => by rw [step, skipZero]; simpa [State.advance, State.atPc] using p.next single)
        p.site.sourceMod (done.registers.transport (by rw [regsA]) layA) sizedA
        (LiftPrimDispatchSites.handlers_advance (sourceRegs := s.frame.regs) (targetRegs := ready.frame.regs)
          handlersReady stackA)
    have expiresAt : (ready.advance.atPc (CoreToFullSsa.blockPc p.site.fn p.site.base new.val)).frame =
        { ready.advance.frame with
          point := ⟨p.site.fn.mod_atom.val, CoreToFullSsa.blockPc p.site.fn p.site.base dense.val⟩ } := by
      have sameNumber : new.val = dense.val := newRank.trans denseRank.symm
      have mod : ready.advance.frame.point.modAtom = p.site.fn.mod_atom.val := by rw [targetMod, p.site.targetPc]
      show ({ ready.advance.frame with point := ⟨ready.advance.frame.point.modAtom, _⟩ } : Frame) = _
      rw [sameNumber, mod]
    refine ⟨ready.advance, events ++ ([] ++ []), setup.steps.append (.next checked (.refl _)), by
      simpa using setup.silent, WaitPair.answer (.intro (value := value) (duration := duration)
        (timedOut := some (CoreToFullSsa.blockPc p.site.fn p.site.base new.val)) (resume := pc) sourceRuns
        (fun q => ?_) valid jumpAt readEdge path arrives
        (fun _ => ⟨_, _, after', rfl, by rw [expiresAt]; exact freshPath, placed⟩) saved worlds (.inr ⟨_, _, waitCode⟩))⟩
    rw [LiftSsaExt.step_of_fetch runtime lifted { ready.advance with process := q } waitCode]
    show (match (CoreToFullSsa.operand p.site.entry.params.val v).read ready.frame.regs with
      | some value => LiftSsaExt.execWait runtime lifted { ready.advance with process := q }
          (FullSsa.waitValue runtime value) _
      | none => .stuck) = _
    simp only [targetRead', FullSsa.waitValue_of_valid valid]

/-! ## The sites and the stops -/

/-- A placed instruction that may wait is `wait` or `wait_timeout`, and it answers. -/
theorem waiting_answer (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (family : instrFamily instruction = .receive) (waits : op = 25 ∨ op = 26) :
    PlacedAnswer runtime folded lifted core s t := by
  rcases waits with rfl | rfl
  · exact forever_answer p family
  · exact timed_answer p family

/-- The instruction of the two opcodes. -/
theorem waiting_instruction (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (family : instrFamily instruction = .receive) (waits : op = 25 ∨ op = 26) :
    ∃ i, folded.fetch s.frame.point = some (.reference i) ∧
      ((∃ pc, i = .wait pc) ∨ ∃ pc arg, i = .waitTimeout pc arg) := by
  rcases waits with rfl | rfl
  · obtain ⟨i, same, _, at_⟩ := placed_single p family (by decide)
    obtain ⟨_, pc, _, _, rfl⟩ := wait_decoded at_
    exact ⟨_, p.fetched.trans (congrArg some same), .inl ⟨pc, rfl⟩⟩
  · obtain ⟨i, same, _, at_⟩ := placed_single p family (by decide)
    obtain ⟨_, _, pc, src, _, _, _, rfl⟩ := timed_decoded at_
    exact ⟨_, p.fetched.trans (congrArg some same), .inr ⟨pc, src, rfl⟩⟩

/-- **`wait` (25) and `wait_timeout` (26) continue alike.** -/
theorem waiting_opcode (waits : op = 25 ∨ op = 26) : OpcodeRuns .receive op := by
  intro World runtime core _ real lifted folded entry s t instruction p family _
  obtain ⟨i, fetched, shape⟩ := waiting_instruction p family waits
  obtain ⟨r, setup, prelude, quiet, answer⟩ := waiting_answer p family waits
  refine ⟨none, .received (.inr shape) fetched fun trace s' step => ?_⟩
  obtain ⟨raw, t', steps, same, span, agrees⟩ := answer.next trace s' step
  refine ⟨setup ++ raw, t', .ordinary ?_ (prelude.append steps) ?_, .before prelude quiet span, agrees⟩
  · simpa only [List.append_nil] using Steps.next step (.refl _)
  · rw [eraseInternalEvents_append, quiet, List.nil_append]; exact same

/-- What answers the source's step stops as it does. -/
theorem answer_stops {r : State World} {setup : Trace}
    (prelude : Steps (LiftSsaExt.step runtime lifted) t setup r) (quiet : eraseInternalEvents setup = [])
    (answer : Answer runtime folded lifted core s r)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) := by
  cases ran : LiftGuard.sourceStep runtime folded s with
  | next events s' => exact absurd ran (noNext _ _)
  | done events final => exact .done prelude quiet (answer.done _ _ ran) rfl
  | blocked events w =>
    obtain ⟨w', last, _⟩ := answer.blocked _ _ ran
    exact .blocked prelude quiet last rfl
  | stuck => exact absurd ran answer.unstuck

/-- **`wait` (25) and `wait_timeout` (26) stop alike.** -/
theorem waiting_stops (waits : op = 25 ∨ op = 26) : OpcodeStops .receive op := by
  intro World runtime core _ real lifted folded entry s t instruction p family noNext
  obtain ⟨r, setup, prelude, quiet, answer⟩ := waiting_answer p family waits
  exact answer_stops prelude quiet answer noNext

/-! ## The family -/

theorem receive_runs (op : Nat) (inside : op ∈ receiveOpcodes) : OpcodeRuns .receive op := by
  simp only [receiveOpcodes, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LiftReceiveSend.send_opcode
  · exact remove_opcode
  · exact timeout_opcode
  · exact LiftReceiveLook.look_opcode
  · exact next_opcode
  · exact waiting_opcode (.inl rfl)
  · exact waiting_opcode (.inr rfl)
  · exact marker_bind_opcode
  · exact marker_update_opcode false
  · exact marker_reserve_opcode
  · exact marker_update_opcode true

theorem receive_opcode_stops (op : Nat) (inside : op ∈ receiveOpcodes) : OpcodeStops .receive op := by
  by_cases waits : op = 25 ∨ op = 26
  · exact waiting_stops waits
  · exact exec_stops (receive_runs op inside) (by simpa using waits)

/-- **`FamilySites .receive`** (G4). -/
theorem receive_family : FamilySites .receive := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ fetched family agree moves
  obtain ⟨op, ⟨placed⟩⟩ := placed_receive setting shape bifs clean exported safe reached agree fetched family
  have inside := receive_opcode placed.lowered family
  rw [placed.opcode] at inside
  exact receive_runs op inside runtime core real lifted folded entry s t instruction placed family
    (by rw [moves]; intro other; cases other)

/-- **`FamilyStops .receive`** (G5). -/
theorem receive_stops : FamilyStops .receive := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ fetched family agree noNext
  obtain ⟨op, ⟨placed⟩⟩ := placed_receive setting shape bifs clean exported safe reached agree fetched family
  have inside := receive_opcode placed.lowered family
  rw [placed.opcode] at inside
  exact receive_opcode_stops op inside runtime core real lifted folded entry s t instruction placed family noNext

/-- **`FamilySitesDrain .receive`** (G4, generalized to `ReachableDrain` + `notStuck`). -/
theorem receive_family_drain : FamilySitesDrain .receive := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ notStuck fetched family agree moves
  obtain ⟨op, ⟨placed⟩⟩ :=
    placed_receive_drain setting shape bifs clean exported safe reached notStuck agree fetched family
  have inside := receive_opcode placed.lowered family
  rw [placed.opcode] at inside
  exact receive_runs op inside runtime core real lifted folded entry s t instruction placed family
    (by rw [moves]; intro other; cases other)

/-- **`FamilyStopsDrain .receive`** (G5, generalized to `ReachableDrain` + `notStuck`). -/
theorem receive_stops_drain : FamilyStopsDrain .receive := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ notStuck fetched family agree noNext
  obtain ⟨op, ⟨placed⟩⟩ :=
    placed_receive_drain setting shape bifs clean exported safe reached notStuck agree fetched family
  have inside := receive_opcode placed.lowered family
  rw [placed.opcode] at inside
  exact receive_opcode_stops op inside runtime core real lifted folded entry s t instruction placed family noNext

/-! ## The pairs that wait -/

/-- A suspension of the source leaves the target of its answer at the same suspension. -/
theorem answer_suspends {r atEnd resumed w : State World} {setup rest raw events : Trace}
    (prelude : Steps (LiftSsaExt.step runtime lifted) t setup r) (answer : Answer runtime folded lifted core s r)
    (suspends : LiftGuard.sourceStep runtime folded s = .blocked events w)
    (runs : Steps (LiftSsaExt.step runtime lifted) t rest atEnd)
    (last : LiftSsaExt.step runtime lifted atEnd = .blocked raw resumed) :
    WaitPair runtime folded lifted core w resumed := by
  obtain ⟨w', here, pair⟩ := answer.blocked _ _ suspends
  obtain ⟨_, onward⟩ := LiftCoverageRest.steps_rest prelude runs
    (fun _ _ continues => by rw [last] at continues; cases continues)
  cases onward with
  | refl =>
    obtain ⟨_, rfl⟩ := TracedStep.blocked.inj (here.symm.trans last)
    exact pair
  | next ran _ =>
    rw [here] at ran
    cases ran

/-- **`WaitsAll`** (G6): the pairs that wait are those of `WaitPair`. -/
theorem waits_all : WaitsAll := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _
  refine ⟨WaitPair runtime folded lifted core, ⟨?_, ?_, ?_⟩⟩
  · intro s t sourceWait atEnd resumed events setup raw reached _ related suspends runs last
    rcases related with agree | pair
    · obtain ⟨i, fetched, shapes⟩ := blocked_waits suspends
      have family : instrFamily (.reference i) = .receive := by
        rcases shapes with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      obtain ⟨op, ⟨placed⟩⟩ :=
        placed_receive setting shape bifs clean exported safe reached agree fetched family
      have waits : op = 25 ∨ op = 26 := by
        have opcode := placed.opcode
        obtain ⟨f, same, ⟨_, rfl, _⟩ | ⟨origin, _, _⟩⟩ := receive_lowered placed.lowered family
        · obtain rfl := LiftGuard.SourceInstruction.reference.inj same
          rcases shapes with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
        · obtain rfl := LiftGuard.SourceInstruction.reference.inj same
          rcases shapes with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
            simp only [LiftReceiveOrigin.ReceiveOrigin] at origin <;> omega
      obtain ⟨r, _, prelude, _, answer⟩ := waiting_answer placed family waits
      exact answer_suspends prelude answer suspends runs last
    · exact answer_suspends (.refl _) pair.answer suspends runs last
  · intro s t s' events _ _ pair moves
    obtain ⟨raw, t', steps, same, span, agrees⟩ := pair.answer.next _ _ moves
    refine ⟨raw, t', .ordinary ?_ steps same, .emitted span, agrees⟩
    simpa only [List.append_nil] using Steps.next moves (.refl _)
  · intro s t _ _ pair noNext
    exact answer_stops (.refl _) rfl pair.answer noNext

/-- **`WaitsAll` generalized to `LiftCleanEntry.ReachableDrain` + `sourceStep s ≠ .stuck`**
(works under both deterministic `Reachable` and `Sync`-closed `ReachableSync`). -/
theorem waits_suspends_drain {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry s t sourceWait atEnd resumed : State World} {events setup raw : Trace}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    (clean : CleanEntry entry) (exported : TabledEntry folded entry)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (reached : LiftCleanEntry.ReachableDrain (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck)
    (related : StatesAgree core lifted s t ∨ WaitPair runtime folded lifted core s t)
    (suspends : LiftGuard.sourceStep runtime folded s = .blocked events sourceWait)
    (runs : Steps (LiftSsaExt.step runtime lifted) t setup atEnd)
    (last : LiftSsaExt.step runtime lifted atEnd = .blocked raw resumed) :
    WaitPair runtime folded lifted core sourceWait resumed := by
  rcases related with agree | pair
  · obtain ⟨i, fetched, shapes⟩ := blocked_waits suspends
    have family : instrFamily (.reference i) = .receive := by
      rcases shapes with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    obtain ⟨op, ⟨placed⟩⟩ :=
      placed_receive_drain setting shape bifs clean exported safe reached notStuck agree fetched family
    have waits : op = 25 ∨ op = 26 := by
      have opcode := placed.opcode
      obtain ⟨f, same, ⟨_, rfl, _⟩ | ⟨origin, _, _⟩⟩ := receive_lowered placed.lowered family
      · obtain rfl := LiftGuard.SourceInstruction.reference.inj same
        rcases shapes with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      · obtain rfl := LiftGuard.SourceInstruction.reference.inj same
        rcases shapes with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
          simp only [LiftReceiveOrigin.ReceiveOrigin] at origin <;> omega
    obtain ⟨r, _, prelude, _, answer⟩ := waiting_answer placed family waits
    exact answer_suspends prelude answer suspends runs last
  · exact answer_suspends (.refl _) pair.answer suspends runs last

theorem waits_continuing_drain {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {s t s' : State World} {events : Trace}
    (pair : WaitPair runtime folded lifted core s t)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ raw t', ObservedSteps core runtime folded lifted s t events raw s' t' ∧
      LocalSpan folded (LiftSsaExt.step runtime lifted) s s' t raw t' ∧
      StatesAgree core lifted s' t' := by
  obtain ⟨raw, t', steps, same, span, agrees⟩ := pair.answer.next _ _ moves
  refine ⟨raw, t', .ordinary ?_ steps same, .emitted span, agrees⟩
  simpa only [List.append_nil] using Steps.next moves (.refl _)

theorem waits_stops_drain {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {s t : State World}
    (pair : WaitPair runtime folded lifted core s t)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) :=
  answer_stops (.refl _) rfl pair.answer noNext

end BeamcProofs.Top.LiftReceiveWaitSites
