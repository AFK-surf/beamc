import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftB0Arms
import BeamcProofs.Top.LiftB0MapSite
import BeamcProofs.Top.LiftReceiveSites
import BeamcProofs.Top.LiftTestDecode

/-! # `loop_rec` (23), the look at the mailbox

The source has one step: with a message it writes the message and goes on, without one it jumps to the label. The
target has two: `recvPeek` writes the message and a flag, then the branch on the flag closes the row. Both sides fetch
the same arrivals at the look (`look_reds`), so they see the same message.

* with a message, the target enters the fresh row that follows the branch, and the destination register is bound to
  the slot `recvPeek` wrote;
* without one, it enters the label's block.
-/

namespace BeamcProofs.Top.LiftReceiveLook

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (RegistersAgree RegistersSized)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftReceiveSites
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions
open private messageBody lowerPeek from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg
open private advance_jump from BeamcProofs.Sim.BeamToSsa.LiftMixed

set_option maxHeartbeats 2000000

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-! ## The two machines at a look -/

/-- A look does not read the reduction count. -/
theorem look_reds {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 }) :
    (runtime.lookIn q).mailbox = (runtime.lookIn p).mailbox ∧
      ({ runtime.lookIn p with reds := 0 } : Process World) = { runtime.lookIn q with reds := 0 } := by
  obtain ⟨r, rfl⟩ : ∃ r, q = { p with reds := r } :=
    ⟨q.reds, (congrArg (fun x : Process World => { x with reds := q.reds }) same).symm⟩
  unfold Runtime.lookIn
  dsimp only
  cases runtime.look p.world p.pid <;> exact ⟨rfl, rfl⟩

/-- The process after a look that found `peeked`. -/
def looked (runtime : Runtime World) (p : Process World) (peeked : Option Message) : Process World :=
  { runtime.lookIn p with mailbox := (runtime.lookIn p).mailbox.setPeeked peeked }

theorem looked_reds {p q : Process World} (peeked : Option Message)
    (same : { p with reds := 0 } = { q with reds := 0 }) :
    ({ looked runtime p peeked with reds := 0 } : Process World) = { looked runtime q peeked with reds := 0 } := by
  obtain ⟨box, rest⟩ := look_reds (runtime := runtime) same
  unfold looked
  rw [box]
  exact congrArg (fun x : Process World =>
    { x with mailbox := (runtime.lookIn p).mailbox.setPeeked peeked }) rest

/-- The registers `recvPeek` leaves. -/
def peekRegs (regs : RegFile) (msg flag : Nat) (peeked : Option Message) : RegFile :=
  RegFile.write (fun slot => if msg = slot then peeked.map (·.value) else regs slot) flag (.bool peeked.isSome)

theorem peekRegs_other {regs : RegFile} {msg flag slot : Nat} {peeked : Option Message} (notMsg : msg ≠ slot)
    (notFlag : flag ≠ slot) : peekRegs regs msg flag peeked slot = regs slot := by
  unfold peekRegs RegFile.write
  rw [if_neg notFlag]
  exact if_neg notMsg

theorem peekRegs_msg {regs : RegFile} {msg flag : Nat} {peeked : Option Message} (apart : flag ≠ msg) :
    peekRegs regs msg flag peeked msg = peeked.map (·.value) := by
  unfold peekRegs RegFile.write
  rw [if_neg apart]
  exact if_pos rfl

/-- **The target's look**: the peek, the branch on its flag and the landing. -/
theorem peek_run {program : LiftSsaExt.Program} {t : State World} {msg flag count : Nat} {yes no : FullSsa.Edge}
    {values : List (Nat × FullVal)} {landing : Frame} {peeked : Option Message}
    (peekAt : program.fetch t.frame.point = some (.recvPeek msg flag))
    (branchAt : program.fetch t.advance.frame.point =
      some (.reference (.control (.condBr (.param (flag + 1)) yes no))))
    (found : (runtime.lookIn t.process).mailbox.peek = peeked)
    (readEdge : (if peeked.isSome then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (peekRegs t.frame.regs msg flag peeked)).map (slot, ·)) = some values)
    (path : LandingPrefixAt program
      { t.frame with
        point := { t.frame.point with pc := (if peeked.isSome then yes else no).target }
        regs := values.foldl (fun rs (slot, value) => rs.write slot value) (peekRegs t.frame.regs msg flag peeked) }
      landing count) :
    ∃ raw t', Steps (LiftSsaExt.step runtime program) t raw t' ∧ eraseInternalEvents raw = [] ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw t' ∧ t'.frame = landing ∧ t'.stack = t.stack ∧
      ({ t'.process with reds := 0 } : Process World) = { looked runtime t.process peeked with reds := 0 } := by
  let after : State World :=
    { t.advance.withRegs (peekRegs t.frame.regs msg flag peeked) with process := looked runtime t.process peeked }
  have first : LiftSsaExt.step runtime program t = .next [] after := by
    rw [LiftSsaExt.step_of_fetch runtime program t peekAt]
    subst found
    rfl
  have tested : (FullSsa.Operand.param (flag + 1)).read after.frame.regs = some (.bool peeked.isSome) := by
    simp [FullSsa.Operand.read, after, State.withRegs, peekRegs, RegFile.write]
  have transfer := LiftBranchTrace.branch_execution (runtime := runtime) (s := after) branchAt tested
  obtain ⟨events, next, moved, frame, _⟩ :=
    LiftBranchTrace.edge_execution (s := after) (writes := values) readEdge transfer
  obtain ⟨tail, finish, whole, frameAt, _, _⟩ := prefix_landing moved (by rw [frame]; exact path)
  refine ⟨[] ++ (events ++ tail), finish, .next first whole.steps, whole.silent, .emit first whole.steps whole.silent,
    frameAt, whole.stack, ?_⟩
  rw [whole.process]

/-- **The source's look.** -/
theorem look_step {source : LiftGuard.SourceProgram} {d target : Nat} {peeked : Option Message}
    (fetched : source.fetch s.frame.point = some (.reference (.exec .loopRec [] [d] (some target))))
    (found : (runtime.lookIn s.process).mailbox.peek = peeked) :
    LiftGuard.sourceStep runtime source s = match peeked with
      | some m => .next [] { s.advance.withRegs (s.frame.regs.write d m.value) with
          process := looked runtime s.process (some m) }
      | none => jump runtime { s with process := looked runtime s.process none } target := by
  have nilPrepend : ∀ x : TracedStep (State World), x.prepend [] = x := fun x => by cases x <;> rfl
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  cases peeked <;>
    simp [FullBeam.exec, Prim.eval, found, looked, RegFile.writeMany, nilPrepend]

/-- **The two machines after a look**, from the arm's landing. The step is one source step and a silent target run. -/
theorem look_received {d target msg flag count : Nat} {yes no : FullSsa.Edge} {values : List (Nat × FullVal)}
    {landing : Frame} {peeked : Option Message} {program : LiftSsaExt.Program} {source : LiftGuard.SourceProgram}
    (agree : StatesAgree core program s t)
    (fetched : source.fetch s.frame.point = some (.reference (.exec .loopRec [] [d] (some target))))
    (found : (runtime.lookIn s.process).mailbox.peek = peeked)
    (peekAt : program.fetch t.frame.point = some (.recvPeek msg flag))
    (branchAt : program.fetch t.advance.frame.point =
      some (.reference (.control (.condBr (.param (flag + 1)) yes no))))
    (readEdge : (if peeked.isSome then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (peekRegs t.frame.regs msg flag peeked)).map (slot, ·)) = some values)
    (path : LandingPrefixAt program
      { t.frame with
        point := { t.frame.point with pc := (if peeked.isSome then yes else no).target }
        regs := values.foldl (fun rs (slot, value) => rs.write slot value) (peekRegs t.frame.regs msg flag peeked) }
      landing count)
    (arrives : match peeked with
      | some m => FrameSite core (s.advance.withRegs (s.frame.regs.write d m.value)).frame landing
      | none => PendingBlockLabel core (s.atPc target).frame landing) :
    ContinuingSite runtime source program core s t none := by
  refine .received (.inl ⟨d, target, rfl⟩) fetched fun trace s' step => ?_
  have foundT : (runtime.lookIn t.process).mailbox.peek = peeked := by
    rw [(look_reds agree.process).1]; exact found
  obtain ⟨raw, t', ran, silent, span, frame, stack, process⟩ :=
    peek_run (runtime := runtime) peekAt branchAt foundT readEdge path
  have sourceRan : Steps (LiftGuard.sourceStep runtime source) s trace s' := by
    simpa only [List.append_nil] using Steps.next step (.refl _)
  have worlds := looked_reds (runtime := runtime) peeked agree.process
  rw [look_step fetched found] at step
  cases peeked with
  | some m =>
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj step
    exact ⟨raw, t', .ordinary sourceRan ran silent.symm, span,
      ⟨.inl (by rw [frame]; exact arrives), by rw [stack]; exact agree.saved, worlds.trans process.symm⟩⟩
  | none =>
    obtain ⟨events, next, jumped, erased, frameS, stackS, processS⟩ :=
      advance_jump runtime { s with process := looked runtime s.process none } target
    obtain ⟨rfl, rfl⟩ := TracedStep.next.inj (jumped.symm.trans step)
    refine ⟨raw, t', .ordinary sourceRan ran (erased.trans silent.symm), span,
      ⟨.inr (.inr (.inl ?_)), ?_, ?_⟩⟩
    · rw [frameS, frame]; exact arrives
    · rw [stackS, stack]; exact agree.saved
    · rw [processS]; exact worlds.trans process.symm

/-! ## The lifter's side -/

theorem look_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 23 args = some i) :
    ∃ fail dst d target, args = [fail, dst] ∧ Frontend.register dst = some d ∧ ctx.jumpTarget fail = some target ∧
      i = .exec .loopRec [] [d] (some target) := by
  match args, at_ with
  | [fail, dst], at_ =>
    obtain ⟨d, hd, at_⟩ := Option.bind_eq_some_iff.mp (show (Frontend.register dst).bind (fun d =>
      (ctx.jumpTarget fail).bind fun target =>
        some (FullBeam.Instr.exec .loopRec [] [d] (some target))) = some i from at_)
    obtain ⟨target, ht, at_⟩ := Option.bind_eq_some_iff.mp at_
    exact ⟨fail, dst, d, target, rfl, hd, ht, (Option.some.inj at_).symm⟩
  | [], at_ => cases at_
  | [_], at_ => cases at_
  | _ :: _ :: _ :: _, at_ => cases at_

theorem look_parts {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg} {index : Usize}
    (run : messageBody .peek state input args index = ok (.Ok (), after)) :
    ∃ msg allocated flag typed emitted failArg label branched dstArg,
      FnLift.new_val state .Term = ok (msg, allocated) ∧ FnLift.new_val allocated .Bool = ok (flag, typed) ∧
      FnLift.emit typed (.RecvPeek msg flag) = ok emitted ∧ Slice.index_usize args 0#usize = ok failArg ∧
      BeamcCore.Lift.ssa.lift.label_of failArg = ok label ∧
      FnLift.branch_on emitted input flag label index = ok (.Ok (), branched) ∧
      Slice.index_usize args 1#usize = ok dstArg ∧
      FnLift.write branched input dstArg msg index = ok (.Ok (), after) := by
  simp only [messageBody] at run
  unfold lowerPeek at run
  obtain ⟨⟨msg, allocated⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨flag, typed⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨row, made, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl : row = .RecvPeek msg flag := (Result.ok_injective made).symm
  obtain ⟨emitted, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨failArg, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, labelled, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨⟩, branched, branchRun, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨dstArg, dstAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨⟩, written, writeRun, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨msg, allocated, flag, typed, emitted, failArg, label, branched, dstArg, first, second, emitRun, failAt,
    labelled, branchRun, dstAt, writeRun⟩

/-- The effect of a `loop_rec` lists its label. -/
theorem look_edges {state : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {a : beam.BeamArg}
    {label : U32} (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 23#u16)
    (failArg : ins.args.val[0]? = some a) (labelOf : BeamcCore.Lift.ssa.lift.label_of a = ok label)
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
  obtain ⟨e1, defined, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  refine LiftB0Arms.pushed_label a0At targetRun push ?_ failArg labelOf
  unfold FnLift.def_arg at defined
  obtain ⟨o, _, defined⟩ := (bind_eq_ok _ _ _).mp defined
  cases o with
  | none =>
    obtain rfl := Result.ok_injective defined
    rfl
  | some r =>
    obtain ⟨w, _, defined⟩ := (bind_eq_ok _ _ _).mp defined
    obtain rfl := Result.ok_injective defined
    rfl

/-- The linked form of the row `RecvPeek`. -/
theorem lower_peek {program : LiftSsaExt.Program} {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {msg flag : ssa.ValId} {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr names f base entry (.RecvPeek msg flag) link = some body) :
    body = .recvPeek (CoreToFullSsa.slot entry msg) (CoreToFullSsa.slot entry flag) := by
  cases program with
  | reference old => simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.callEdge, CoreToFullSsa.instr]
      at lowered
    split at lowered
    · exact (Option.some.inj lowered).symm
    · cases lowered

/-- Register agreement reads the target only at the bound names. -/
theorem registers_retarget {state : FnLift} {names : List ssa.ValId} {source target target' : RegFile}
    (agree : RegistersAgree state names source target)
    (same : ∀ (j : Nat) id, state.regs.val[j]? = some (some id) →
      target' (CoreToFullSsa.slot names id) = target (CoreToFullSsa.slot names id)) :
    RegistersAgree state names source target' := by
  obtain ⟨xs, ys, dxs, dys, fs, dfs⟩ := agree
  exact ⟨fun i h id b => (xs i h id b).trans (same _ id b).symm, fun i h id b => (ys i h id b).trans (same _ id b).symm,
    dxs, dys, fun i h id b => (fs i h id b).trans (same _ id b).symm, dfs⟩

/-! ## The site -/

/-- **`loop_rec`** (23). -/
theorem look_opcode : OpcodeRuns .receive 23 := by
  intro World runtime core _ real lifted folded entry s t instruction p family _
  obtain ⟨i, same, single, at_⟩ := placed_single p family (by decide)
  obtain ⟨fail, dstArg, d, target, args, dDec, failDec, rfl⟩ := look_decoded at_
  have fetched := p.fetched.trans (congrArg some same)
  obtain ⟨l, rfl, failPc⟩ := LiftTestDecode.jumpTarget_label failDec
  obtain ⟨-, xNarrow, -⟩ := LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec xNarrow (p.below dstArg (by simp [args]))
  have opcode : p.ins.opcode = 23#u16 := UScalar.eq_of_val_eq p.opcode
  obtain ⟨skip, after, dispatch, skipZero, run⟩ := message_run p .peek rfl
  obtain ⟨msg, allocated, flag, typed, emitted, failArg, label, branched, dstArg', msgNew, flagNew, emitRun, failAt,
    labelled, branchRun, dstAt, writeRun⟩ := look_parts run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 0#usize) (x := .Label l) (by simp [args])).symm.trans failAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 1#usize) (x := dstArg) (by simp [args])).symm.trans dstAt)
  obtain rfl : l = label := Result.ok_injective labelled
  -- the emission's fields
  have rows := p.site.lifted.rows
  obtain ⟨rowsFit, _, _, valuesFit⟩ := LiftB0Test.dispatch_bounds p.site rows p.stopAt p.within dispatch
  have afterShape := LiftFreeSite.write_shape writeRun
  have afterBlocks : after.blocks = branched.blocks := by rw [afterShape]
  have afterTypes : after.val_types = branched.val_types := by rw [afterShape]
  have afterCur : after.cur = branched.cur := by rw [afterShape]
  have afterStack : after.hstack = branched.hstack := by rw [afterShape]
  obtain ⟨branchTypes, _, branchRegs, branchParams, branchLabels, branchNumbers, branchStack, branchLay⟩ :=
    LiftB0Test.branch_on_fields branchRun
  have allocatedShape := LiftRegisters.value_allocation_shape msgNew
  have typedShape := LiftRegisters.value_allocation_shape flagNew
  have msgTypes := LiftB0Test.new_val_types msgNew
  have flagTypes := LiftB0Test.new_val_types flagNew
  have typedActive : typed.cur = some p.site.current := by
    rw [typedShape, allocatedShape]; exact p.site.active
  have typedRow : typed.blocks.val[p.site.current.val]? = some p.site.prefixRow := by
    rw [typedShape, allocatedShape]; exact p.site.prefixAt
  obtain ⟨instrs, emittedShape, rowAt, appended⟩ := emit_at emitRun typedActive typedRow
  have emittedTypes : emitted.val_types = typed.val_types := by rw [emittedShape]
  have total : after.val_types.val.length = p.site.state.val_types.val.length + 2 := by
    rw [afterTypes, branchTypes, emittedTypes, flagTypes, msgTypes]; simp
  have msgNum : msg.val = p.site.state.val_types.val.length :=
    (new_val_shape msgNew (by omega)).2.2
  have allocatedLen : allocated.val_types.val.length = p.site.state.val_types.val.length + 1 := by
    rw [msgTypes]; simp
  have flagNum : flag.val = p.site.state.val_types.val.length + 1 :=
    (new_val_shape flagNew (by omega)).2.2.trans allocatedLen
  have regs : emitted.regs = p.site.state.regs := by rw [emittedShape, typedShape, allocatedShape]
  have params : emitted.param_regs = p.site.state.param_regs := by rw [emittedShape, typedShape, allocatedShape]
  have labels : emitted.label_block = p.site.state.label_block := by rw [emittedShape, typedShape, allocatedShape]
  have numbers : emitted.ssa_of = p.site.state.ssa_of := by rw [emittedShape, typedShape, allocatedShape]
  have lay : emitted.lay = p.site.state.lay := by rw [emittedShape, typedShape, allocatedShape]
  have hstack : emitted.hstack = p.site.state.hstack := by rw [emittedShape, typedShape, allocatedShape]
  have emittedActive : emitted.cur = some p.site.current := by rw [emittedShape]; exact typedActive
  -- the branch that closes the row
  obtain ⟨cont, failure, failureArgs, targeted, contVal, moved, closedAt, contRow, contAt, contEmpty⟩ :=
    LiftB0Test.branch_on_shape branchRun (by rw [← afterBlocks]; exact rowsFit) emittedActive rowAt
  rw [← afterBlocks] at closedAt contAt
  rw [← afterCur] at moved
  have freshRow : cont ≠ p.site.current := by
    intro equal
    have := (List.getElem?_eq_some_iff.mp rowAt).1
    rw [equal] at contVal
    omega
  obtain ⟨body, yes, no, _, lowered, peekAt, branchAt, rawTerm, ⟨newYes, newYesRank, yesShape⟩, newNo, noRank,
      noEdge⟩ :=
    LiftB0Test.guard_target p.site p.setting.links (uniqueIds core real) rows p.stopAt p.within dispatch moved
      freshRow (row := p.site.prefixRow) (instruction := .RecvPeek msg flag) List.prefix_rfl closedAt appended rfl
      contAt
  obtain rfl := lower_peek lowered
  simp only [Nat.sub_self, Nat.add_zero] at peekAt branchAt
  obtain ⟨peeked, found⟩ : ∃ peeked, (runtime.lookIn s.process).mailbox.peek = peeked := ⟨_, rfl⟩
  -- the names bound before the look keep their values
  have apart : CoreToFullSsa.slot p.site.entry.params.val flag ≠ CoreToFullSsa.slot p.site.entry.params.val msg := by
    intro equal
    have := CoreToFullSsa.slot_injective _ equal
    rw [this] at flagNum
    omega
  have kept : ∀ a : ssa.ValId, a.val < p.site.state.val_types.val.length →
      peekRegs t.frame.regs (CoreToFullSsa.slot p.site.entry.params.val msg)
          (CoreToFullSsa.slot p.site.entry.params.val flag) peeked (CoreToFullSsa.slot p.site.entry.params.val a) =
        t.frame.regs (CoreToFullSsa.slot p.site.entry.params.val a) := by
    intro a small
    refine peekRegs_other ?_ ?_ <;> intro equal <;> have := CoreToFullSsa.slot_injective _ equal <;> subst this <;>
      omega
  have targetMod : t.frame.point.modAtom = p.site.fn.mod_atom.val := by rw [p.site.targetPc]
  cases peeked with
  | none =>
    obtain ⟨dest, named, numbered, present, edge⟩ := LiftB0Arms.target_label_edge targeted
    have named' : LiftHandlerAnalysis.LabelBlock p.site.state l dest := by
      obtain ⟨number, numberAt, ne, eq⟩ := named
      exact ⟨number, by rw [← labels]; exact numberAt, ne, eq⟩
    obtain ⟨pc, destination, final, dense, writes, pcAt, destRow, reached, denseRank, finalAt, finalParams, _,
      writesRead, landingAll, pending⟩ :=
      edge_label_landing edgeArgsRead placementEntered p.setting p.shape.codeFits p.site p.stopAt p.within p.found
        (by rw [opcode]; decide) (by rw [opcode]; decide) named' (by rw [← numbers]; exact numbered) present
        (LiftB0Arms.edge_args_congr regs params edge)
        (fun _ _ ran => look_edges p.found opcode (by simp [args]) labelled ran) (k := 1) (by rw [rawTerm]; rfl)
        (peekRegs t.frame.regs (CoreToFullSsa.slot p.site.entry.params.val msg)
          (CoreToFullSsa.slot p.site.entry.params.val flag) none) kept
    obtain rfl := Option.some.inj (pcAt.symm.trans failPc)
    have newNoEq : newNo.val = dense.val := (noRank _ destRow reached).trans denseRank.symm
    have noShape : no = ⟨CoreToFullSsa.blockPc p.site.fn p.site.base dense.val,
        (final.params.val.zip failureArgs.val).map (fun (d, a) =>
          (CoreToFullSsa.slot p.site.entry.params.val d, CoreToFullSsa.operand p.site.entry.params.val a))⟩ := by
      unfold CoreToFullSsa.edge at noEdge
      obtain ⟨b, bAt, h⟩ := Option.bind_eq_some_iff.mp noEdge
      rw [newNoEq, finalAt] at bAt
      obtain rfl := Option.some.inj bAt
      split at h
      · obtain rfl := Option.some.inj h
        rw [newNoEq]
      · cases h
    refine ⟨none, look_received (peeked := none) (values := writes) p.agree fetched found peekAt branchAt ?_
      (landingAll _ ?_) ?_⟩
    · show no.arguments.mapM _ = some writes
      rw [noShape, finalParams]
      exact writesRead
    · show (⟨t.frame.point.modAtom, no.target⟩ : Point) = _
      rw [noShape, targetMod]
    · exact pending
  | some m =>
    let u : Frame := { t.frame with
      regs := peekRegs t.frame.regs (CoreToFullSsa.slot p.site.entry.params.val msg)
        (CoreToFullSsa.slot p.site.entry.params.val flag) (some m) }
    have layB : branched.lay = p.site.state.lay := branchLay.trans lay
    have regsB : branched.regs = p.site.state.regs := branchRegs.trans regs
    have rangeB := LiftDataSites.inRange_of_lay layB dstRange
    have sizedB : RegistersSized branched := LiftDataSites.sized_of_same p.site.registerWidth layB regsB
    obtain ⟨_, written, sizedA⟩ := LiftDataSites.write_named names rangeB sizedB writeRun
    have before : RegistersAgree branched p.site.entry.params.val s.frame.regs u.regs := by
      refine registers_retarget (p.site.registers.transport (by rw [regsB]) layB) fun j id bound => ?_
      rw [regsB] at bound
      exact kept id ((ReadDone.start p.site).below j id bound)
    have registers : RegistersAgree after p.site.entry.params.val (s.frame.regs.write dst.beamSlot m.value) u.regs :=
      LiftDataSites.registers_write_bound rangeB (LiftDataSites.unaliased_of_lay layB aliasFree)
        (by rw [afterShape]) written sizedB (peekRegs_msg (regs := t.frame.regs) (peeked := some m) apart) before
    have handlers : FrameHandlersAgree p.site.context after
        (s.advance.withRegs (s.frame.regs.write dst.beamSlot m.value)).frame u := by
      have h := LiftB0MapSite.handlers_of_same (target' := u) p.site.handlers rfl rfl
      unfold FrameHandlersAgree at h ⊢
      rw [afterStack, branchStack, hstack]
      exact h
    obtain ⟨dense, final, count, denseRank, finalAt, path, arrives⟩ :=
      p.site.fresh_row p.setting.links (uniqueIds core real) rows p.stopAt p.within dispatch moved contAt contEmpty
        rawTerm (s' := (s.advance.withRegs (s.frame.regs.write dst.beamSlot m.value)).frame) (u := u)
        (fun next step => by rw [step, skipZero]; simpa [State.advance, State.atPc, State.withRegs] using p.next single)
        p.site.sourceMod registers sizedA handlers
    have sameNumber : newYes.val = dense.val := newYesRank.trans denseRank.symm
    refine ⟨none, look_received (peeked := some m) (values := []) p.agree fetched found peekAt branchAt ?_
      (landing := { u with point := ⟨p.site.fn.mod_atom.val,
        CoreToFullSsa.blockPc p.site.fn p.site.base dense.val + count⟩ }) (count := count) ?_ arrives⟩
    · show yes.arguments.mapM _ = some []
      rw [yesShape]; rfl
    · have start : ({ t.frame.point with pc := yes.target } : Point) =
          ⟨p.site.fn.mod_atom.val, CoreToFullSsa.blockPc p.site.fn p.site.base dense.val⟩ := by
        show (⟨t.frame.point.modAtom, yes.target⟩ : Point) = _
        rw [yesShape, ← sameNumber, targetMod]
      show LandingPrefixAt lifted { u with point := { t.frame.point with pc := yes.target } } _ count
      rw [start]
      exact path

end BeamcProofs.Top.LiftReceiveLook
