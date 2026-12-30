import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftRaiseSites
import BeamcProofs.Top.LiftBitInitSite
import BeamcProofs.Top.LiftRecordFamily

/-! # `build_stacktrace` and `raw_raise` at a placed site (F-family `try`)

`build_stacktrace` (160) turns the raw stack trace in `x0` into a term; it never fails. `raw_raise` (161) raises the
class, reason and raw stack trace of `x0`, `x1` and `x2`; for a class that is not an atom of the three classes it
writes `badarg` to `x0` and goes on. -/

namespace BeamcProofs.Top.LiftStacktraceSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.LiftOpcodeSites (PlacedAt)
open BeamcProofs.Top.LiftExecOutcome (ExecOutcome)
open BeamcProofs.Top.LiftFrameFamily (single_of_lowered)
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions
open private miscBody miscUnit misc_dispatch_eq from BeamcProofs.Sim.BeamToSsa.LiftRelocMisc
open private runtime_raise_dispatch_body runtimeRaiseBody rawRaiseBody from BeamcProofs.Sim.BeamToSsa.LiftRelocMore
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private exceptionClass from BeamcProofs.Spec.FullPrim

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}

set_option maxHeartbeats 1600000

/-! ## `build_stacktrace` -/

/-- `build_stacktrace` reads and writes `x0`. -/
theorem single_build_stacktrace {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (single : lowerSingle ctx pc 160 args = some i) : i = .exec .buildStacktrace [.reg 0] [0] none := by
  simp only [lowerSingle] at single
  split at single
  · exact (Option.some.inj single).symm
  · cases single

/-- The `BuildStacktrace` row keeps its operand and its result. -/
theorem lower_build_stacktrace {funIndex : Option CoreToFullSsa.FunIndexTable} {program : LiftSsaExt.Program}
    {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {args dsts : alloc.vec.Vec ssa.ValId} {rowBody : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts .BuildStacktrace args none)
      (CoreToFullSsa.programLink core funIndex) = some rowBody) :
    rowBody = .reference (.prim ⟨.buildStacktrace, args.val.map (CoreToFullSsa.operand entry),
      dsts.val.map (CoreToFullSsa.slot entry), none⟩) := by
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim,
      CoreToFullSsa.Internal.continuation] at lowered
    exact lowered.symm
  | extended tables code =>
    simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim, CoreToFullSsa.Internal.continuation, primitiveBlock,
      LiftSsaExt.rawFailure, LiftSsaExt.callEdge] at lowered
    exact lowered.symm

/-- **`build_stacktrace`.** -/
theorem build_stacktrace {i : FullBeam.Instr}
    (p : PlacedAt runtime core real lifted folded entry s t 160 (.reference i))
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) : ExecOutcome runtime folded lifted core s t := by
  have opcode := p.opcode
  obtain ⟨more, low, rest⟩ := float_lowered p.lowered
  obtain ⟨rfl, single⟩ := single_of_lowered (by omega) low
  rw [opcode] at single
  obtain rfl := single_build_stacktrace single
  obtain ⟨x, value⟩ := LiftRecordFamilySites.read_one p.fetched notStuck
  have opcode16 : p.ins.opcode = LiftLiteral.miscOpcode .buildStacktrace :=
    UScalar.eq_of_val_eq (by rw [opcode]; rfl)
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  have run := dispatch
  rw [misc_dispatch_eq .buildStacktrace p.site.state p.site.lifted.input p.found opcode16 (fun h => by cases h)] at run
  simp only [miscBody, miscUnit] at run
  obtain ⟨⟨⟩, final, body, finished⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨skipEq, finalEq⟩ := Prod.mk.inj (Result.ok_injective finished)
  subst final
  have skipZero : skip = 0#usize := by cases skipEq; rfl
  have wide := (SharedRegisters.placement_layout p.site).1
  refine LiftBitInitSite.rewrite_x0_site p.setting p.site p.stopAt p.within dispatch skipZero body
    (top := .buildStacktrace) (tops := fun v => [CoreToFullSsa.operand p.site.entry.params.val v])
    (fun v dsts rowBody lowered => lower_build_stacktrace lowered) p.fetched (values := [x]) (by simp [value])
    (value := (unpackStacktrace x).2) rfl (fun v bound => ⟨[x], ?_, rfl⟩) (p.next (by simpa using rest))
    p.agree.process
  have read : (CoreToFullSsa.operand p.site.entry.params.val v).read t.frame.regs = some x := by
    show t.frame.regs (CoreToFullSsa.slot p.site.entry.params.val v) = some x
    rw [← p.site.registers.1 0 (by omega) v bound]
    exact value
  simp [read]

/-! ## `raw_raise` -/

/-- `raw_raise` reads the first three X registers. -/
theorem single_raw_raise {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (single : lowerSingle ctx pc 161 args = some i) : i = .exec .rawRaise [.reg 0, .reg 1, .reg 2] [0] none := by
  simp only [lowerSingle] at single
  split at single
  · exact (Option.some.inj single).symm
  · cases single

/-- A write to `x0` binds the first register. -/
theorem write_x0 {state : FnLift} {input : LiftInput} {value : ssa.ValId} {index : Usize}
    (inside : 0 < state.regs.val.length) :
    FnLift.write state input (.XReg 0#u32) value index =
      ok (.Ok (), { state with regs := state.regs.set 0#usize (some value) }) := by
  obtain ⟨actual, done, rows⟩ :=
    BeamcProofs.Opt.Extracted.LiftEmission.write_register_binding state.regs.slice 0#u32 value inside
  unfold FnLift.write FnLift.rid
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok, uncurry_apply_pair]
  rw [done, bind_ok]
  have same : alloc.slice.Slice.into_vec actual = state.regs.set 0#usize (some value) := by
    apply alloc.vec.Vec.ext
    rw [alloc.vec.Vec.set_val_eq]
    exact rows
  exact congrArg (fun regs => ok (core.result.Result.Ok (), { state with regs := regs })) same

/-- The dispatch of `raw_raise` as a primitive on an exception edge whose result goes to `x0`. -/
theorem raw_raise_dispatch {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 161#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ ∃ args, FnLift.x_args state input 3#u32 index = ok (.Ok args) ∧
      LiftLiteral.continueLift (FnLift.fail_edge state input (.Label 0#u32) index)
        (fun edge ready => LiftLiteral.primitiveWrite ready input
          (Std.Array.to_slice (Array.make 1#usize [beam.BeamArg.XReg 0#u32])) 0#usize .RawRaise args edge index) =
        ok (.Ok (), after) := by
  obtain ⟨raised, skipZero⟩ := runtime_raise_dispatch_body (raw := true) found opcode run
  refine ⟨skipZero, ?_⟩
  simp only [runtimeRaiseBody, ite_true, rawRaiseBody] at raised
  obtain ⟨status, collected, raised⟩ := (bind_eq_ok _ _ _).mp raised
  obtain ⟨args, initial, read, raised⟩ := LiftLiteral.lift_continue_success raised
  obtain ⟨⟨rfl⟩, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
  obtain ⟨edge, ready, resolved, raised⟩ := LiftLiteral.lift_continue_success raised
  obtain ⟨⟨dst, emitted⟩, primitive, raised⟩ := (bind_eq_ok _ _ _).mp raised
  obtain ⟨⟨_, put⟩, writable, raised⟩ := (bind_eq_ok _ _ _).mp raised
  obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ writable
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective raised)
  refine ⟨args, collected, ?_⟩
  have edgeRun : FnLift.fail_edge state input (.Label 0#u32) index = ok (.Ok edge, ready) := resolved
  have destination : Slice.index_usize (Std.Array.to_slice (Array.make 1#usize [beam.BeamArg.XReg 0#u32])) 0#usize =
      ok (.XReg 0#u32) := LiftB0Tuple.index_usize_of_getElem _ _ _ (by simp [Std.Array.to_slice, Array.make])
  have written := write_x0 (state := emitted) (input := input) (value := dst) (index := index)
    (show 0 < emitted.regs.val.length from inside)
  rw [edgeRun]
  simp only [LiftLiteral.continueLift, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
  unfold LiftLiteral.primitiveWrite LiftLiteral.writeResult LiftLiteral.writeOperand
  rw [primitive, bind_ok]
  simp only [destination, bind_ok, uncurry_apply_pair, written, LiftLiteral.continueLift,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- What `raw_raise` gives: `badarg` for a value that is no class, the exception otherwise. -/
theorem raw_raise_eval (module : Nat) (q : Process World) (c r x : FullVal) :
    Prim.rawRaise.eval runtime module q [c, r, x] =
      match exceptionClass c with
      | some cls => .failed ⟨cls, r, (unpackStacktrace x).2⟩ q []
      | none => .values [.atom atomBadarg] q [] := rfl

/-- **`raw_raise`.** -/
theorem raw_raise {i : FullBeam.Instr}
    (p : PlacedAt runtime core real lifted folded entry s t 161 (.reference i))
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) : ExecOutcome runtime folded lifted core s t := by
  have opcode := p.opcode
  obtain ⟨more, low, rest⟩ := float_lowered p.lowered
  obtain ⟨rfl, single⟩ := single_of_lowered (by omega) low
  rw [opcode] at single
  obtain rfl := single_raw_raise single
  obtain ⟨values, valuesRead⟩ := LiftExecOutcome.exec_reads_run p.fetched notStuck
  obtain ⟨c, r, x, rfl⟩ : ∃ c r x, values = [c, r, x] := by
    have width : values.length = 3 := (List.mapM_eq_some_iff_forall₂.mp valuesRead).length_eq.symm
    match values, width with
    | [c, r, x], _ => exact ⟨c, r, x, rfl⟩
  have opcode16 : p.ins.opcode = 161#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨skipZero, args, xArgs, body⟩ := raw_raise_dispatch p.found opcode16 dispatch
  have wide := (SharedRegisters.placement_layout p.site).1
  have operands : (args.val.map (CoreToFullSsa.operand p.site.entry.params.val)).mapM
      (FullSsa.Operand.read t.frame.regs) = some [c, r, x] := by
    have count : (UScalar.cast .U32 3#u64 : U32) = 3#u32 := UScalar.eq_of_val_eq (by simp)
    have collected := LiftReachableFrames.collected_args xArgs
    rw [← count] at collected
    exact (LiftReachableFrames.collected_reads collected p.site.registers (by simp) (by simpa using wide)).trans valuesRead
  refine LiftRecordFamily.handler_prim_site p.setting p.shape.codeFits p.site p.uncaught p.stopAt p.within dispatch
    skipZero (.refl _ _) (LiftEmissionGrowth.grows_of_keeps fun _ held => held) rfl (dst := .x 0#u32)
    (LiftB0Tuple.index_usize_of_getElem _ _ _ (by simp [Std.Array.to_slice, Array.make])) (.x 0#u32) body
    (show (0#u32 : U32).val < p.site.state.lay.nx.val by simp; omega) (by simp [LiftFrame.Register.unaliased])
    (sop := .rawRaise)
    (fun dsts fail rowBody lowered => LiftRaiseTarget.lower_raise p.setting p.site .rawRaise dsts fail rowBody lowered)
    p.fetched valuesRead ?_ ?_ ?_ (p.next (by simpa using rest)) p.agree.process ?_
  · intro a b
    rw [raw_raise_eval, raw_raise_eval]
    cases exceptionClass c <;> rfl
  · rw [raw_raise_eval]
    cases exceptionClass c with
    | none => exact ⟨fun _ _ _ same => by cases same; exact ⟨_, rfl, rfl⟩, fun _ _ _ same => by cases same⟩
    | some cls => exact ⟨fun _ _ _ same => (by cases same), fun _ _ _ same => by cases same; rfl⟩
  · intro readRow rowAt _ _ _
    obtain rfl := Option.some.inj (p.site.prefixAt.symm.trans rowAt)
    exact ⟨t, [], .refl _ _ _, LiftReadPrefix.ReadDone.start p.site, operands⟩
  · rw [raw_raise_eval]
    cases exceptionClass c <;> simp

end BeamcProofs.Top.LiftStacktraceSites
