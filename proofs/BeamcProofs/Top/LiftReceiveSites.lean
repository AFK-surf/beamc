import Batteries.Tactic.OpenPrivate
import BeamcProofs.Opt.FullPassSound.Licm.Budget
import BeamcProofs.Sim.BeamToSsa.LiftRelocMsg
import BeamcProofs.Top.LiftBitPositionSites
import BeamcProofs.Top.LiftDataOpcodes
import BeamcProofs.Top.LiftOpcodeStops
import BeamcProofs.Top.LiftReceiveOrigin

/-! # The `receive` instructions that neither look nor wait (G4 `receive`)

* `marker_bind_opcode`, `marker_update_opcode`, `marker_reserve_opcode`: the four receive markers (173–176);
* `remove_opcode`: `remove_message` (21);
* `next_opcode`: the first piece of `loop_rec_end` (24), its second piece being a jump (`LiftLabelJump.recv_end_site`);
* `timeout_opcode`: `timeout` (22), which puts the mailbox back to its start.

All of them are the source primitive again on the linked side, with the same operands.
-/

namespace BeamcProofs.Top.LiftReceiveSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (MessageOpcode messageOpcode oneValue twoValues)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftCleanEntry (CleanEntry TabledEntry caughtInv_reachable)
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftOpcodeStops
open BeamcProofs.Top.LiftReceiveOrigin
open BeamcProofs.Top.LiftBitReadSites (context_reads)
open BeamcProofs.Top.LiftBitFloatSite (two_reads argInRange_of_lay)
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at read_one)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

open private lowerSingle lowerComparison lowerBits lowerStructured lowerFloat lowerBitsExtra lowerRecords
  lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions
open private message_dispatch_parts messageBody lowerReceiveJump jumpToLabel writeMarker bindMarker alterMarker
  from BeamcProofs.Sim.BeamToSsa.LiftRelocMsg

set_option maxHeartbeats 2000000

/-! ## The family at a placement -/

/-- The source image of a `receive` instruction is itself. -/
theorem image_same {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {first instruction : LiftGuard.SourceInstruction} (image : SourceImage real point first instruction)
    (family : instrFamily instruction = .receive) : first = instruction := by
  have notCall : instrFamily instruction ≠ .call := by rw [family]; decide
  unfold SourceImage at image
  cases first with
  | reference i =>
    cases i with
    | exec op a w fl =>
      cases op
      case makeFun f =>
        exfalso
        apply notCall
        simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
        cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) with
        | none => rw [h] at image; subst image; rfl
        | some mapped =>
          rw [h] at image
          subst image
          cases f <;> simp only [LiftSourceNames.canonicalPrimitive, Option.map_eq_some_iff,
            Option.some.injEq] at h
          all_goals first
            | (subst h; rfl)
            | (obtain ⟨_, _, rfl⟩ := h; rfl)
      all_goals first
        | exact image.symm
        | (exfalso; subst image; cases family)
    | callFun fn args mode =>
      exfalso
      apply notCall
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      subst image
      unfold LiftIndirect.foldInstruction
      split
      · split <;> rfl
      · rfl
    | _ => exact image.symm
  | _ => exact image.symm

/-- **A `ReachableDrain` `receive` instruction is placed.** -/
theorem placed_receive_drain {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry s t : State World} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) (clean : CleanEntry entry)
    (exported : TabledEntry folded entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (reached : LiftCleanEntry.ReachableDrain (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck)
    (agree : StatesAgree core lifted s t) (fetched : folded.fetch s.frame.point = some instruction)
    (family : instrFamily instruction = .receive) :
    ∃ op, Nonempty (PlacedAt runtime core real lifted folded entry s t op instruction) := by
  obtain ⟨uncaught, placed | label | ⟨_, op, _, _, _, rfl, isPiece⟩⟩ :=
    LiftCleanEntry.placed_or_piece placementPieces setting
      (LiftCleanEntry.caughtInv_reachableDrain setting clean reached) agree fetched
      (by rintro _ rfl; cases family) (fun _ => ⟨(by rintro _ rfl; cases family), (by rintro _ rfl; cases family)⟩)
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    obtain rfl := image_same image family
    exact ⟨_, ⟨⟨setting, shape, bifs, clean, exported, safe, reached, notStuck, agree, uncaught, site,
      stop, stopAt, within, ins, found, rfl, rest, lowered, fetched⟩⟩⟩
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily
  · have receives : primFamily op = .receive := family
    cases receives.symm.trans isPiece.binary

/-- **A reachable `receive` instruction is placed.** -/
theorem placed_receive {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry s t : State World} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) (clean : CleanEntry entry)
    (exported : TabledEntry folded entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (agree : StatesAgree core lifted s t) (fetched : folded.fetch s.frame.point = some instruction)
    (family : instrFamily instruction = .receive) :
    ∃ op, Nonempty (PlacedAt runtime core real lifted folded entry s t op instruction) := by
  obtain ⟨uncaught, placed | label | ⟨piece, op, _, _, _, rfl, isPiece⟩⟩ :=
    LiftCleanEntry.placed_or_piece placementPieces setting (caughtInv_reachable setting clean reached) agree fetched
      (by rintro _ rfl; cases family) (fun _ => ⟨(by rintro rfl; cases family), (by rintro rfl; cases family)⟩)
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    obtain rfl := image_same image family
    exact ⟨_, ⟨⟨setting, shape, bifs, clean, exported, safe,
      LiftCleanEntry.reachableDrain_of_reachable reached,
      LiftCleanEntry.resumed_not_stuck safe reached, agree, uncaught, site, stop, stopAt,
      within, ins, found, rfl, rest, lowered, fetched⟩⟩⟩
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily
  · have receives : primFamily op = .receive := family
    cases receives.symm.trans isPiece.binary

/-- The opcodes whose source instruction is in the family `receive`. -/
def receiveOpcodes : List Nat := [20, 21, 22, 23, 24, 25, 26, 173, 174, 175, 176]

/-- How a placed `receive` instruction lowered. -/
theorem receive_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest)) (family : instrFamily first = .receive) :
    ∃ f, first = .reference f ∧
      ((ins.opcode.val = 24 ∧ f = .exec .recvNext [] [] ∧ ∃ label target, ins.args.val = [label] ∧
        ctx.jumpTarget label = some target) ∨
        (ReceiveOrigin ins.opcode.val f ∧ rest = [] ∧ lowerSingle ctx pc ins.opcode.val ins.args.val = some f)) := by
  cases first with
  | reference f =>
    obtain ⟨l, low, rfl⟩ := LiftFloatFamilySites.float_lowered lowered
    refine ⟨f, rfl, ?_⟩
    rcases received_lowering low family with ⟨is, next, label, target, args, at_, _⟩ | ⟨origin, rfl, single⟩
    · exact .inl ⟨is, next, label, target, args, at_⟩
    · exact .inr ⟨origin, rfl, single⟩
  | _ => cases family

theorem receive_opcode {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest)) (family : instrFamily first = .receive) :
    ins.opcode.val ∈ receiveOpcodes := by
  obtain ⟨f, rfl, ⟨is, _⟩ | ⟨origin, _, _⟩⟩ := receive_lowered lowered family
  · rw [is]; decide
  · simp only [receiveOpcodes, List.mem_cons, List.not_mem_nil, or_false]
    cases f with
    | exec op a w fl =>
      cases op
      all_goals first
        | (exfalso; cases family; done)
        | exact False.elim origin
        | (simp only [ReceiveOrigin, PrimOrigin] at origin; omega)
    | wait _ => simp only [ReceiveOrigin] at origin; omega
    | waitTimeout _ _ => simp only [ReceiveOrigin] at origin; omega
    | _ => cases family

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- A placed `receive` instruction other than `loop_rec_end` is one reference instruction. -/
theorem placed_single (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (family : instrFamily instruction = .receive) (not24 : op ≠ 24) :
    ∃ i, instruction = .reference i ∧ p.rest = [] ∧
      lowerSingle p.site.context s.frame.point.pc op p.ins.args.val = some i := by
  have opcode := p.opcode
  obtain ⟨f, same, ⟨is, _⟩ | ⟨_, restEq, single⟩⟩ := receive_lowered p.lowered family
  · omega
  · exact ⟨f, same, restEq, by rw [opcode] at single; exact single⟩

/-- The lifter's dispatch of a placed `receive` instruction. -/
theorem message_run (p : PlacedAt runtime core real lifted folded entry s t op instruction) (kind : MessageOpcode)
    (is : (messageOpcode kind).val = op) :
    ∃ skip after, FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
        ok (.Ok skip, after) ∧ skip = 0#usize ∧
      messageBody kind p.site.state p.site.lifted.input p.ins.args.deref p.site.bytecode = ok (.Ok (), after) := by
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  have opcode : p.ins.opcode = messageOpcode kind := UScalar.eq_of_val_eq (p.opcode.trans is.symm)
  obtain ⟨run, zero⟩ := message_dispatch_parts p.found opcode dispatch
  exact ⟨skip, after, dispatch, zero, run⟩

/-! ## The primitives -/

/-- A primitive that returns does so in every process that differs in the reduction count only, with the same trace. -/
theorem eval_reds {op : Prim} {caller : Nat} {p p' q : Process World} {args vs : List FullVal} {left : Trace}
    (ran : op.eval runtime caller p args = .values vs p' left)
    (same : { p with reds := 0 } = { q with reds := 0 }) :
    ∃ q', op.eval runtime caller q args = .values vs q' left ∧
      ({ p' with reds := 0 } : Process World) = { q' with reds := 0 } := by
  have shape : q = { p with reds := q.reds } :=
    (congrArg (fun r : Process World => { r with reds := q.reds }) same).symm
  refine ⟨{ p' with reds := q.reds }, ?_, rfl⟩
  refine (congrArg (fun r => op.eval runtime caller r args) shape).trans ?_
  refine (Opt.FullPassSound.Licm.primitive_budget runtime caller p q.reds op args).trans ?_
  simp only [ran, Opt.FullPassSound.Licm.outcomeBudget]

/-- As `eval_reds`, for a primitive that fails. -/
theorem fail_reds {op : Prim} {caller : Nat} {p p' q : Process World} {args : List FullVal} {exc : Exception}
    {left : Trace} (ran : op.eval runtime caller p args = .failed exc p' left)
    (same : { p with reds := 0 } = { q with reds := 0 }) :
    ∃ q', op.eval runtime caller q args = .failed exc q' left ∧
      ({ p' with reds := 0 } : Process World) = { q' with reds := 0 } := by
  have shape : q = { p with reds := q.reds } :=
    (congrArg (fun r : Process World => { r with reds := q.reds }) same).symm
  refine ⟨{ p' with reds := q.reds }, ?_, rfl⟩
  refine (congrArg (fun r => op.eval runtime caller r args) shape).trans ?_
  refine (Opt.FullPassSound.Licm.primitive_budget runtime caller p q.reds op args).trans ?_
  simp only [ran, Opt.FullPassSound.Licm.outcomeBudget]

theorem marker_bind_values (caller : Nat) (process : Process World) (marker ref : FullVal) :
    ∃ after, Prim.recvMarkerBind.eval runtime caller process [marker, ref] = .values [] after [] := by
  cases marker <;> cases ref <;> exact ⟨_, rfl⟩

theorem marker_update_values (use : Bool) (caller : Nat) (process : Process World) (ref : FullVal) :
    ∃ after, (if use then Prim.recvMarkerUse else .recvMarkerClear).eval runtime caller process [ref] =
      .values [] after [] := by
  cases use <;> cases ref <;> exact ⟨_, rfl⟩

theorem marker_reserve_values (caller : Nat) (process : Process World) :
    ∃ value after, Prim.recvMarkerReserve.eval runtime caller process [] = .values [value] after [] :=
  ⟨_, _, rfl⟩

theorem remove_values {caller : Nat} {process : Process World}
    (safe : Prim.removeMessage.eval runtime caller process [] ≠ .malformed) :
    ∃ after left, Prim.removeMessage.eval runtime caller process [] = .values [] after left := by
  have shape : Prim.removeMessage.eval runtime caller process [] =
      match process.mailbox.remove with
      | some (msg, mailbox) => .values [] { process with mailbox } [.evRecv process.pid msg]
      | none => .malformed := rfl
  rw [shape] at safe ⊢
  cases found : process.mailbox.remove with
  | none => rw [found] at safe; exact absurd rfl safe
  | some pair =>
    obtain ⟨msg, mailbox⟩ := pair
    exact ⟨_, _, rfl⟩

/-! ## The markers -/

theorem marker_bind_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 173 args = some i) :
    ∃ a b sa sb, args = [a, b] ∧ ctx.src a = some sa ∧ ctx.src b = some sb ∧
      i = .exec .recvMarkerBind [sa, sb] [] := by
  match args, at_ with
  | [a, b], at_ =>
    obtain ⟨sa, ha, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.src a).bind (fun sa =>
      (ctx.src b).bind fun sb => some (FullBeam.Instr.exec .recvMarkerBind [sa, sb] [])) = some i from at_)
    obtain ⟨sb, hb, at_⟩ := Option.bind_eq_some_iff.mp at_
    exact ⟨a, b, sa, sb, rfl, ha, hb, (Option.some.inj at_).symm⟩
  | [], at_ => cases at_
  | [_], at_ => cases at_
  | _ :: _ :: _ :: _, at_ => cases at_

theorem marker_update_decoded (use : Bool) {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg}
    {i : FullBeam.Instr} (at_ : lowerSingle ctx pc (if use then 176 else 174) args = some i) :
    ∃ a src, args = [a] ∧ ctx.src a = some src ∧
      i = .exec (if use then .recvMarkerUse else .recvMarkerClear) [src] [] := by
  match args, at_ with
  | [a], at_ =>
    obtain ⟨src, ha, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.src a).bind (fun src =>
      some (FullBeam.Instr.exec (if use then .recvMarkerUse else .recvMarkerClear) [src] [])) = some i by
        cases use <;> exact at_)
    exact ⟨a, src, rfl, ha, (Option.some.inj at_).symm⟩
  | [], at_ => cases use <;> cases at_
  | _ :: _ :: _, at_ => cases use <;> cases at_

theorem marker_reserve_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 175 args = some i) :
    ∃ b d, args = [b] ∧ Frontend.register b = some d ∧ i = .exec .recvMarkerReserve [] [d] := by
  match args, at_ with
  | [b], at_ =>
    obtain ⟨d, hb, at_⟩ := Option.bind_eq_some_iff.mp (show (Frontend.register b).bind (fun d =>
      some (FullBeam.Instr.exec .recvMarkerReserve [] [d])) = some i from at_)
    exact ⟨b, d, rfl, hb, (Option.some.inj at_).symm⟩
  | [], at_ => cases at_
  | _ :: _ :: _, at_ => cases at_

theorem marker_bind_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    (run : messageBody .markerBind st input operands index = ok (.Ok (), after)) :
    ∃ (a b : beam.BeamArg) (v w : ssa.ValId) (mid ready : FnLift),
      Slice.index_usize operands 0#usize = ok a ∧ Slice.index_usize operands 1#usize = ok b ∧
      FnLift.read st input a index = ok (.Ok v, mid) ∧ FnLift.read mid input b index = ok (.Ok w, ready) ∧
      FnLift.prim0 ready .RecvMarkerBind (twoValues v w) none = ok after := by
  simp only [messageBody] at run
  unfold bindMarker at run
  obtain ⟨a, aAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, mid, readA, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨b, bAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨w, ready, readB, run⟩ := LiftLiteral.lift_continue_success run
  simp only [lift, bind_ok] at run
  obtain ⟨final, primRun, finished⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact ⟨a, b, v, w, mid, ready, aAt, bAt, readA, readB, primRun⟩

theorem marker_update_parts {use : Bool} {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg}
    {index : Usize} (run : messageBody (.markerUpdate use) st input operands index = ok (.Ok (), after)) :
    ∃ (a : beam.BeamArg) (v : ssa.ValId) (ready : FnLift),
      Slice.index_usize operands 0#usize = ok a ∧ FnLift.read st input a index = ok (.Ok v, ready) ∧
      FnLift.prim0 ready (if use then .RecvMarkerUse else .RecvMarkerClear) (oneValue v) none = ok after := by
  simp only [messageBody] at run
  unfold alterMarker at run
  obtain ⟨a, aAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, ready, readA, run⟩ := LiftLiteral.lift_continue_success run
  simp only [lift, bind_ok] at run
  obtain ⟨final, primRun, finished⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact ⟨a, v, ready, aAt, readA, primRun⟩

/-- **`recv_marker_bind`** (173). -/
theorem marker_bind_opcode : OpcodeRuns .receive 173 := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨i, same, single, at_⟩ := placed_single p family (by decide)
  obtain ⟨a, b, sa, sb, args, aDec, bDec, rfl⟩ := marker_bind_decoded at_
  have fetched := p.fetched.trans (congrArg some same)
  obtain ⟨x, y, xRead, yRead, srcsRead⟩ := LiftTestOpcodes.two_run fetched notStuck
  obtain ⟨p', eval⟩ := marker_bind_values (runtime := runtime) s.currentModule s.process x y
  obtain ⟨skip, after, dispatch, skipZero, run⟩ := message_run p .markerBind rfl
  obtain ⟨a', b', v, w, mid, readState, aAt, bAt, readA, readB, body⟩ := marker_bind_parts run
  obtain rfl := Result.ok_injective ((arg_at (ins := p.ins) (k := 0#usize) (x := a) (by simp [args])).symm.trans aAt)
  obtain rfl := Result.ok_injective ((arg_at (ins := p.ins) (k := 1#usize) (x := b) (by simp [args])).symm.trans bAt)
  have firstMono := read_mono readA p.site.active
  have secondMono := read_mono readB (firstMono.fields.2.2.1.trans p.site.active)
  refine (LiftFreeSite.free_effect_site p.setting p.site p.stopAt p.within dispatch skipZero
    (firstMono.trans secondMono) body (fun dsts => LiftSsaExt.Program.lower_reference rfl rfl) fetched srcsRead eval
    (fun q same => eval_reds eval same) (fun row at_ later types lits => ?_) (p.next single)
    p.agree.process).continuing
  obtain ⟨ready, events, setup, done, read, _⟩ := two_reads p.setting p.site p.linked readA readB
    (p.inRange (by simp [args])) (argInRange_of_lay firstMono.fields.2.1 (p.inRange (by simp [args]))) aDec xRead
    bDec yRead row at_ later types lits
  exact ⟨ready, events, setup, done, read⟩

/-- **`recv_marker_clear`** (174) and **`recv_marker_use`** (176). -/
theorem marker_update_opcode (use : Bool) : OpcodeRuns .receive (if use then 176 else 174) := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨i, same, single, at_⟩ := placed_single p family (by cases use <;> decide)
  obtain ⟨a, src, args, aDec, rfl⟩ := marker_update_decoded use at_
  have fetched := p.fetched.trans (congrArg some same)
  obtain ⟨x, xRead⟩ := read_one fetched notStuck
  have srcsRead : [src].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    rw [List.mapM_cons, xRead]; rfl
  obtain ⟨p', eval⟩ := marker_update_values (runtime := runtime) use s.currentModule s.process x
  obtain ⟨skip, after, dispatch, skipZero, run⟩ := message_run p (.markerUpdate use) (by cases use <;> rfl)
  obtain ⟨a', v, readState, aAt, readA, body⟩ := marker_update_parts run
  obtain rfl := Result.ok_injective ((arg_at (ins := p.ins) (k := 0#usize) (x := a) (by simp [args])).symm.trans aAt)
  refine (LiftFreeSite.free_effect_site p.setting p.site p.stopAt p.within dispatch skipZero
    (read_mono readA p.site.active) body (fun dsts => ?_) fetched srcsRead eval
    (fun q same => eval_reds eval same) (fun row at_ later types lits => ?_) (p.next single) p.agree.process).continuing
  · cases use <;> exact LiftSsaExt.Program.lower_reference rfl rfl
  · obtain ⟨ready, events, setup, done, read, _⟩ := context_reads p.setting p.site p.linked readA
      (p.inRange (by simp [args])) aDec xRead row at_ later types lits
    exact ⟨ready, events, setup, done, read⟩

/-- **`recv_marker_reserve`** (175). -/
theorem marker_reserve_opcode : OpcodeRuns .receive 175 := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨i, same, single, at_⟩ := placed_single p family (by decide)
  obtain ⟨dstArg, d, args, dDec, rfl⟩ := marker_reserve_decoded at_
  have fetched := p.fetched.trans (congrArg some same)
  obtain ⟨-, xNarrow, -⟩ := LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec xNarrow (p.below dstArg (by simp [args]))
  obtain ⟨value, p', eval⟩ := marker_reserve_values (runtime := runtime) s.currentModule s.process
  obtain ⟨skip, after, dispatch, skipZero, run⟩ := message_run p .markerReserve rfl
  have body : LiftLiteral.primitiveWrite p.site.state p.site.lifted.input p.ins.args.deref 0#usize .RecvMarkerReserve
      (alloc.vec.Vec.new ssa.ValId) none p.site.bytecode = ok (.Ok (), after) := run
  refine (LiftFreeSite.free_prim_site p.setting p.site p.stopAt p.within dispatch skipZero (Mono.refl _ _)
    (arg_at (ins := p.ins) (k := 0#usize) (x := dstArg) (by simp [args])) names body dstRange aliasFree
    (fun dsts => LiftSsaExt.Program.lower_reference rfl rfl) fetched (srcs := []) (values := []) rfl eval
    (fun q same => eval_reds eval same) (fun row at_ _ _ _ => ?_) (p.next single) p.agree.process).continuing
  obtain rfl := Option.some.inj (at_.symm.trans p.site.prefixAt)
  exact ⟨t, [], .refl _ _ _, ReadDone.start p.site, rfl⟩

/-! ## A row without operands -/

/-- What `emit` does to the active row. -/
theorem emit_at {state mid : FnLift} {row : ssa.SsaInstr} {current : U32} {prefixRow : ssa.SsaBlock}
    (emitted : FnLift.emit state row = ok mid) (active : state.cur = some current)
    (rowAt : state.blocks.val[current.val]? = some prefixRow) :
    ∃ instrs, mid = { state with blocks := mid.blocks } ∧
      mid.blocks.val[current.val]? = some { prefixRow with instrs } ∧
      instrs.val = prefixRow.instrs.val ++ [row] := by
  obtain ⟨shape, blocks⟩ := LiftLiteral.emit_fields emitted
  rw [active] at blocks
  obtain ⟨original, instrs, originalAt, updated, appended⟩ := blocks
  obtain rfl := Option.some.inj (originalAt.symm.trans rowAt)
  have inside := (List.getElem?_eq_some_iff.mp rowAt).1
  exact ⟨instrs, shape, by rw [updated, List.getElem?_set_self inside], appended⟩

/-- **The row a placed instruction adds is in the retained function**, `i` places after the target's position. `nextRow`
is the active row when the dispatch ends. -/
theorem original_row (p : PlacedAt runtime core real lifted folded entry s t op instruction) {skip : Usize}
    {after : FnLift}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block = ok (.Ok skip, after))
    {row : ssa.SsaInstr} {added : List ssa.SsaInstr} {nextRow : ssa.SsaBlock} {i : Nat}
    (nextAt : after.blocks.val[p.site.current.val]? = some nextRow)
    (holds : nextRow.instrs.val = p.site.prefixRow.instrs.val ++ added) (at_ : added[i]? = some row) :
    p.site.original.instrs.val[p.site.prefixRow.instrs.val.length + i]? = some row := by
  obtain ⟨next, nextIdx, emission⟩ :=
    p.site.lifted.emitsIn_successor p.site.emission p.site.active p.stopAt p.within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (p.site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (p.site.originalAt.symm.trans atFinal)
  obtain ⟨suffix, complete⟩ := finalBody
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  rw [← complete, holds, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left inside]
  exact at_

/-- **What the target runs for that row**, when the row has no exception edge. -/
theorem fetched_row (p : PlacedAt runtime core real lifted folded entry s t op instruction) {skip : Usize}
    {after : FnLift}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block = ok (.Ok skip, after))
    {row : ssa.SsaInstr} {added : List ssa.SsaInstr} {nextRow : ssa.SsaBlock} {i : Nat}
    (nextAt : after.blocks.val[p.site.current.val]? = some nextRow)
    (holds : nextRow.instrs.val = p.site.prefixRow.instrs.val ++ added) (at_ : added[i]? = some row)
    (noEdge : ssa.verify.instr_edge row = ok none) :
    ∃ body, lifted.lowerInstr (.ofProgram core) p.site.fn p.site.base p.site.entry.params.val row
        (CoreToFullSsa.programLink core real.funTable) = some body ∧
      lifted.fetch { t.frame.point with pc := t.frame.point.pc + i } = some body :=
  p.site.fetch_data_instruction p.setting.links
    (LiftSsaExt.module_function_at_of_callee (uniqueIds core real) p.site.linked) p.site.lifted.rows
    (original_row p dispatch nextAt holds at_) noEdge

/-- `fetched_row` for the first row, at the target's own position. -/
theorem first_row (p : PlacedAt runtime core real lifted folded entry s t op instruction) {skip : Usize}
    {after : FnLift}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block = ok (.Ok skip, after))
    {row : ssa.SsaInstr} {more : List ssa.SsaInstr} {nextRow : ssa.SsaBlock}
    (nextAt : after.blocks.val[p.site.current.val]? = some nextRow)
    (holds : nextRow.instrs.val = p.site.prefixRow.instrs.val ++ row :: more)
    (noEdge : ssa.verify.instr_edge row = ok none) :
    ∃ body, lifted.lowerInstr (.ofProgram core) p.site.fn p.site.base p.site.entry.params.val row
        (CoreToFullSsa.programLink core real.funTable) = some body ∧
      lifted.fetch t.frame.point = some body := by
  obtain ⟨body, lowered, code⟩ := fetched_row p dispatch (i := 0) nextAt holds rfl noEdge
  exact ⟨body, lowered, by simpa only [Nat.add_zero] using code⟩

/-- **`remove_message`** (21). -/
theorem remove_opcode : OpcodeRuns .receive 21 := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨i, same, single, at_⟩ := placed_single p family (by decide)
  obtain rfl : i = .exec .removeMessage [] [] := by
    generalize p.ins.args.val = args at at_
    match args, at_ with
    | [], at_ => exact (Option.some.inj at_).symm
    | _ :: _, at_ => cases at_
  have fetched := p.fetched.trans (congrArg some same)
  have srcsRead : ([] : List FullBeam.Src).mapM (FullBeam.Src.read s.frame.regs) = some [] := rfl
  obtain ⟨p', left, eval⟩ := remove_values (LiftRecordFamily.not_malformed_of_step_at fetched srcsRead notStuck)
  obtain ⟨skip, after, dispatch, skipZero, run⟩ := message_run p .remove rfl
  simp only [messageBody] at run
  obtain ⟨final, emitted, finished⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  obtain ⟨instrs, shape, nextAt, holds⟩ := emit_at emitted p.site.active p.site.prefixAt
  obtain ⟨body, lowered, code⟩ := first_row p dispatch nextAt holds rfl
  have lower : lifted.lowerInstr (.ofProgram core) p.site.fn p.site.base p.site.entry.params.val .RecvRemove
      (CoreToFullSsa.programLink core real.funTable) = some (.reference (.prim ⟨.removeMessage, [], [], none⟩)) :=
    LiftSsaExt.Program.lower_reference rfl rfl
  obtain rfl := Option.some.inj (lowered.symm.trans lower)
  obtain ⟨q', evalT, sameT⟩ := eval_reds eval p.agree.process
  have sameModule : s.currentModule = t.currentModule := by
    show s.frame.point.modAtom = t.frame.point.modAtom
    rw [p.site.sourceMod, p.site.functionMod, p.site.targetPc]
  have evalT' : (LiftSsaExt.Primitive.reference .removeMessage).eval runtime t.currentModule t.process [] =
      .values [] q' left := by
    simp only [LiftSsaExt.Primitive.eval]
    rw [← sameModule]; exact evalT
  obtain ⟨next, nextIdx, emission⟩ :=
    p.site.lifted.emitsIn_successor p.site.emission p.site.active p.stopAt p.within dispatch
  have active : final.cur = some p.site.current := by rw [shape]; exact p.site.active
  have regsA : final.regs = p.site.state.regs := by rw [shape]
  have layA : final.lay = p.site.state.lay := by rw [shape]
  have stackA : final.hstack = p.site.state.hstack := by rw [shape]
  have sizedA : LiftFrame.RegistersSized final := by
    have w := p.site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [regsA, layA]; exact w
  have targetPcA : t.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (instrs.val.length - p.site.prefixRow.instrs.val.length) } := by
    show { t.frame.point with pc := t.frame.point.pc + 1 } = _
    rw [holds]
    simp
  have resume : FrameSite core (s.advance.withRegs s.frame.regs).frame (t.advance.withRegs t.frame.regs).frame :=
    ⟨p.site.advance p.stopAt p.within dispatch nextIdx active nextAt
      (by rw [nextIdx, skipZero]; exact p.next single) rfl targetPcA
      (p.site.registers.transport (by rw [regsA]) layA) sizedA
      (LiftPrimDispatchSites.handlers_advance p.site.handlers stackA)⟩
  exact (ExecOutcome.ofValues fetched srcsRead eval rfl ⟨_, .placed p.site (.fallibleValues fetched srcsRead eval rfl
    (LiftBranchTrace.Prefix.refl runtime lifted t) code (.inl ⟨none, .reference _ _ _ _⟩)
    (show ([] : List FullSsa.Operand).mapM _ = some [] from rfl) evalT' rfl sameT
    (by simp [FullSsa.bindResults]) resume)⟩).continuing

/-- The parts of a jump to a label at the end of a dispatch. -/
theorem jump_parts {state after : FnLift} {input : LiftInput} {label : U32} {index : Usize} {continuation : Option U32}
    (run : jumpToLabel state input label index continuation = ok (.Ok (), after)) :
    ∃ target args closed, FnLift.target state input label index = ok (.Ok (target, args)) ∧
      FnLift.terminate state (.Jump target args) = ok closed ∧
      after = match continuation with
        | none => closed
        | some block => { closed with cur := some block } := by
  unfold jumpToLabel at run
  obtain ⟨⟨target, args⟩, ready, stepped, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at stepped
  obtain ⟨status, resolved, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective stepped)
  dsimp only at run
  obtain ⟨closed, terminated, run⟩ := (bind_eq_ok _ _ _).mp run
  refine ⟨target, args, closed, resolved, terminated, ?_⟩
  cases continuation with
  | none => exact (Prod.mk.inj (Result.ok_injective run)).2.symm
  | some block => exact (Prod.mk.inj (Result.ok_injective run)).2.symm

/-- **`loop_rec_end`** (24), its first piece: the mailbox moves on, and the jump is the next piece. -/
theorem next_opcode : OpcodeRuns .receive 24 := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  have opcode := p.opcode
  obtain ⟨f, same, ⟨_, rfl, label, jumpTo, args, target⟩ | ⟨origin, _, _⟩⟩ := receive_lowered p.lowered family
  swap
  · exfalso
    rw [same] at family
    rw [opcode] at origin
    cases f with
    | exec op a w fl =>
      cases op
      all_goals first
        | (cases family; done)
        | exact False.elim origin
        | (simp only [ReceiveOrigin, PrimOrigin] at origin; omega)
    | wait _ => simp only [ReceiveOrigin] at origin; omega
    | waitTimeout _ _ => simp only [ReceiveOrigin] at origin; omega
    | _ => cases family
  have fetched := p.fetched.trans (congrArg some same)
  have srcsRead : ([] : List FullBeam.Src).mapM (FullBeam.Src.read s.frame.regs) = some [] := rfl
  have eval : Prim.recvNext.eval runtime s.currentModule s.process [] =
      .values [] { s.process with mailbox := s.process.mailbox.advance } [] := rfl
  obtain ⟨skip, after, dispatch, _, run⟩ := message_run p (.receiveJump false) rfl
  simp only [messageBody] at run
  unfold lowerReceiveJump at run
  simp only [Bool.false_eq_true, ite_false] at run
  obtain ⟨mid, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨arg, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨l, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨id, arguments, closed, _, terminated, rfl⟩ := jump_parts run
  unfold FnLift.prim0 at primRun
  simp only [ssa.lift.effect_primitive, bind_ok] at primRun
  obtain ⟨instrs, shape, midAt, holds⟩ := emit_at primRun p.site.active p.site.prefixAt
  obtain ⟨nextAt, _, _, _⟩ := terminate_row terminated (by rw [shape]; exact p.site.active) midAt
  obtain ⟨body, lowered, code⟩ := first_row p dispatch nextAt holds rfl
  have lower : lifted.lowerInstr (.ofProgram core) p.site.fn p.site.base p.site.entry.params.val
      (.Prim (alloc.vec.Vec.new ssa.ValId) .RecvNext (alloc.vec.Vec.new ssa.ValId) none)
      (CoreToFullSsa.programLink core real.funTable) = some (.reference (.prim ⟨.recvNext, [], [], none⟩)) :=
    LiftSsaExt.Program.lower_reference rfl rfl
  obtain rfl := Option.some.inj (lowered.symm.trans lower)
  obtain ⟨q', evalT, sameT⟩ := eval_reds eval p.agree.process
  have sameModule : s.currentModule = t.currentModule := by
    show s.frame.point.modAtom = t.frame.point.modAtom
    rw [p.site.sourceMod, p.site.functionMod, p.site.targetPc]
  have evalT' : (LiftSsaExt.Primitive.reference .recvNext).eval runtime t.currentModule t.process [] =
      .values [] q' [] := by
    simp only [LiftSsaExt.Primitive.eval]
    rw [← sameModule]; exact evalT
  exact ⟨_, .placed p.site (.valuesPiece fetched srcsRead eval rfl (LiftBranchTrace.Prefix.refl runtime lifted t) code
    (.reference _ _ _ _) (show ([] : List FullSsa.Operand).mapM _ = some [] from rfl) evalT' rfl sameT
    (by simp [FullSsa.bindResults])
    (PendingPieces.recvEnd_start p.site p.found (UScalar.eq_of_val_eq opcode) args target))⟩

/-- `timeout` has no operands. Its case is in the last group of the decoder, so the groups before it are ruled out. -/
theorem timeout_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 22 args = some i) : i = .exec .recvTimeout [] [] := by
  have none_left : ∀ x : Option FullBeam.Instr, (none <|> x) = x := fun _ => rfl
  have cmp : lowerComparison ctx 22 args = none := by
    unfold lowerComparison
    split <;> rfl
  have bits : lowerBits ctx 22 args = none := by
    unfold lowerBits
    split <;> first | rfl | omega
  have structured : lowerStructured ctx 22 args = none := by
    unfold lowerStructured
    split <;> first | rfl | omega
  have float : lowerFloat ctx 22 args = none := by
    unfold lowerFloat
    split <;> first | rfl | omega
  have extra : lowerBitsExtra ctx 22 args = none := by
    unfold lowerBitsExtra
    split <;> first | rfl | omega
  have records : lowerRecords ctx 22 args = none := by
    unfold lowerRecords
    split <;> first | rfl | omega
  have groups : lowerSingle ctx pc 22 args = (lowerComparison ctx 22 args <|> lowerBits ctx 22 args <|>
      lowerStructured ctx 22 args <|> lowerFloat ctx 22 args <|> lowerBitsExtra ctx 22 args <|>
      lowerRecords ctx 22 args <|> lowerFrameAndTypes ctx 22 args) := rfl
  rw [groups, cmp, bits, structured, float, extra, records] at at_
  simp only [none_left] at at_
  cases args with
  | nil => exact (Option.some.inj at_).symm
  | cons a rest =>
    have frame : lowerFrameAndTypes ctx 22 (a :: rest) = none := by
      unfold lowerFrameAndTypes
      split <;> first | rfl | omega | simp_all
    rw [frame] at at_
    cases at_

/-- **`timeout`** (22): the row `RecvTimeout`, which puts the mailbox back to its start on both sides. -/
theorem timeout_opcode : OpcodeRuns .receive 22 := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨i, same, single, at_⟩ := placed_single p family (by decide)
  obtain rfl := timeout_decoded at_
  have fetched := p.fetched.trans (congrArg some same)
  have eval : Prim.recvTimeout.eval runtime s.currentModule s.process [] =
      .values [] { s.process with mailbox := s.process.mailbox.reset } [] := rfl
  obtain ⟨skip, after, dispatch, skipZero, run⟩ := message_run p .timeout rfl
  simp only [messageBody] at run
  obtain ⟨final, body, finished⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  refine (LiftFreeSite.free_effect_site p.setting p.site p.stopAt p.within dispatch skipZero (Mono.refl _ _) body
    (fun dsts => LiftSsaExt.Program.lower_reference rfl rfl) fetched (srcs := []) (values := []) rfl eval
    (fun q same => eval_reds eval same) (fun row at_ _ _ _ => ?_) (p.next single) p.agree.process).continuing
  obtain rfl := Option.some.inj (at_.symm.trans p.site.prefixAt)
  exact ⟨t, [], .refl _ _ _, ReadDone.start p.site, rfl⟩

/-! ## The end of a run -/

/-- **A `receive` opcode that is one primitive, and whose site holds for every step that is not stuck, stops as its
source does.** -/
theorem exec_stops {op : Nat} (runs : OpcodeRuns .receive op) (primitive : op ∉ [25, 26]) :
    OpcodeStops .receive op := by
  intro World runtime core _ real lifted folded entry s t instruction p family noNext
  have notStuck := p.notStuck
  have opcode := p.opcode
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at primitive
  obtain ⟨width, site⟩ := runs runtime core real lifted folded entry s t instruction p family notStuck
  obtain ⟨prim, a, w, fl, rfl⟩ : ∃ prim a w fl, instruction = .reference (.exec prim a w fl) := by
    obtain ⟨f, same, ⟨_, rfl, _⟩ | ⟨origin, _, _⟩⟩ := receive_lowered p.lowered family
    · exact ⟨_, _, _, _, same⟩
    · rw [same] at family
      cases f with
      | exec op a w fl => exact ⟨_, _, _, _, same⟩
      | wait _ => simp only [ReceiveOrigin] at origin; omega
      | waitTimeout _ _ => simp only [ReceiveOrigin] at origin; omega
      | _ => cases family
  obtain ⟨tr, final, ends⟩ := exec_ends p.fetched notStuck noNext
  rw [ends]
  exact site.exec_stop p.agree p.fetched ends
    (pending_stop_inv p.setting p.shape (LiftCleanEntry.caughtInv_reachableDrain p.setting p.clean p.reached)
      p.agree p.fetched ends)

end BeamcProofs.Top.LiftReceiveSites
