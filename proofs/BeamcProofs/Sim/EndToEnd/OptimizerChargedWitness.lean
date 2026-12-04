import BeamcProofs.Sim.EndToEnd.OptimizerCharged
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTcoWitnesses

/-! The fixtures call the extracted optimizer and evaluate the extracted
emitters on hand-written Mach operations, placement, and charge addresses
(4 on AArch64 and 5 on x86-64). The selection describes the first slice up
to the cold entry. It uses `stops := False`, and the source is a loop with
empty language observations after `eraseRuntimeEvents` erases scheduler
yields. Consequently the termination clause of `SelectedBeamRefinement`
is vacuous and its language trace clause observes only the empty trace.
The separate execution and trace claims establish the concrete debit and
`evYield`. -/

namespace BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.FullPassSound.EmittedIsaExamples (identityRuntime)
open BeamcProofs.Opt.FullPassSound.InlineAndTcoCbv
open BeamcProofs.Opt.FullPassSound.InlineAndTcoWitnesses
open BeamcProofs.Opt.FullPassSound.ProductionDriverStages (emptyProgramWitness)
open BeamToSsa.FullTrace (compile)

private def runtime : Runtime Unit :=
  { identityRuntime with atoms := ⟨27, 28⟩ }

private def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 0, #[], {}, ()⟩

private def call : ExportedCall := ⟨25, 26, [.int 0]⟩

private def sourceEntry : State Unit := State.initial ⟨25, 2⟩ process call.args
private def loopEntry : State Unit := State.initial ⟨25, 0⟩ process call.args

private theorem prelude (s : State Unit) (hm : s.currentModule = 25) (pc : s.frame.point.pc = 0) :
    FullSsa.step runtime tcoAfterFullSsa s = .next [] (s.atPc 1) := by
  have code : (tcoAfterFullSsa.blocks 25)[0]? =
      some (.control (.condBr (.constant (.bool true)) { target := 1 } { target := 1 })) := rfl
  unfold FullSsa.step
  rw [hm, pc, code]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge,
    State.withRegs, jump, pc, State.atPc]

private theorem check (s : State Unit) (hm : s.currentModule = 25) (pc : s.frame.point.pc = 1) :
    FullSsa.step runtime tcoAfterFullSsa s = .next (s.charge runtime 1).1 ((s.charge runtime 1).2.atPc 2) := by
  have code : (tcoAfterFullSsa.blocks 25)[1]? = some (.control (.checkReductions 1)) := rfl
  unfold FullSsa.step
  rw [hm, pc, code]
  simp [FullSsa.exec, FullSsa.execTerm, State.advance, State.atPc, State.charge, pc]

private theorem backedge (s : State Unit) (hm : s.currentModule = 25) (pc : s.frame.point.pc = 2) :
    FullSsa.step runtime tcoAfterFullSsa s = .next (s.charge runtime 1).1 ((s.charge runtime 1).2.atPc 1) := by
  have code : (tcoAfterFullSsa.blocks 25)[2]? =
      some (.control (.condBr (.constant (.bool true)) { target := 1 } { target := 1 })) := rfl
  unfold FullSsa.step
  rw [hm, pc, code]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge,
    State.withRegs, jump, pc, State.atPc]

private theorem never_finishes {step : State Unit → TracedStep (State Unit)} (valid : State Unit → Prop)
    (next : ∀ s, valid s → ∃ tr t, step s = .next tr t ∧ valid t)
    {s : State Unit} (entry : valid s) (fuel : Nat) :
    ∃ tr t, TracedStep.run step fuel s = (tr, some (.inr t)) := by
  induction fuel generalizing s with
  | zero => exact ⟨[], s, rfl⟩
  | succ n ih =>
    obtain ⟨first, t, stepped, validNext⟩ := next s entry
    obtain ⟨rest, last, ran⟩ := ih validNext
    exact ⟨first ++ rest, last, by simp only [TracedStep.run, stepped, ran]⟩

private theorem before_runs (fuel : Nat) :
    ∃ tr t, TracedStep.run (FullSsa.step runtime tcoBeforeFullSsa) fuel loopEntry = (tr, some (.inr t)) := by
  apply never_finishes (fun s => s.currentModule = 25 ∧ (s.frame.point.pc = 0 ∨ s.frame.point.pc = 1) ∧
      ∃ v, s.frame.regs 0 = some v) _ ⟨rfl, Or.inl rfl, .int 0, rfl⟩ fuel
  rintro s ⟨hm, h0 | h1, v, atArg⟩
  · have code : (tcoBeforeFullSsa.blocks 25)[0]? = some (.control (.checkReductions 1)) := rfl
    refine ⟨(s.charge runtime 1).1, (s.charge runtime 1).2.atPc 1, ?_,
      hm, Or.inr rfl, v, atArg⟩
    unfold FullSsa.step
    rw [hm, h0, code]
    simp [FullSsa.exec, FullSsa.execTerm, State.advance, State.atPc, State.charge, h0]
  · have code : (tcoBeforeFullSsa.blocks 25)[1]? = some (.control (.callDirect 0 [.param 1] .tail)) := rfl
    let t : State Unit := ⟨⟨⟨25, 0⟩, fun r => ([v] : List FullVal)[r]?, [], none⟩,
      s.stack, (s.charge runtime 1).2.process⟩
    refine ⟨(s.charge runtime 1).1, t, ?_, rfl, Or.inl rfl, v, rfl⟩
    unfold FullSsa.step
    rw [hm, h1, code]
    rcases charged : s.charge runtime 1 with ⟨events, state⟩
    have module : state.currentModule = 25 := by
      simp only [State.charge, Prod.mk.injEq] at charged
      exact charged.2.symm ▸ hm
    have stack : state.stack = s.stack := by
      simp only [State.charge, Prod.mk.injEq] at charged
      exact charged.2.symm ▸ rfl
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, atArg, callLocal,
      enterCall, TracedStep.prepend, module, stack, t, charged]

private theorem after_runs (fuel : Nat) :
    ∃ tr t, TracedStep.run (FullSsa.step runtime tcoAfterFullSsa) fuel loopEntry = (tr, some (.inr t)) := by
  apply never_finishes (fun s => s.currentModule = 25 ∧
    (s.frame.point.pc = 0 ∨ s.frame.point.pc = 1 ∨ s.frame.point.pc = 2)) _
    ⟨rfl, Or.inl rfl⟩ fuel
  rintro s ⟨hm, h0 | h1 | h2⟩
  · exact ⟨[], s.atPc 1, prelude s hm h0, hm, Or.inr (Or.inl rfl)⟩
  · exact ⟨_, _, check s hm h1, hm, Or.inr (Or.inr rfl)⟩
  · exact ⟨_, _, backedge s hm h2, hm, Or.inr (Or.inl rfl)⟩

private theorem verified :
    VerifiedOptimizerRun runtime tcoBeforeProg emptyProgramWitness tcoAfterProg
      (compile tcoFullBeam) tcoAfterFullSsa sourceEntry loopEntry := by
  have valid : ∀ program, call.ValidFor program := by
    intro program v member
    change v ∈ [.int 0] at member
    cases List.mem_singleton.mp member
    exact .int 0
  have originalEntry : call.entry (compile tcoFullBeam) = some ⟨25, 2⟩ := by cbv
  have beforeEntry : call.entry tcoBeforeFullSsa = some ⟨25, 0⟩ := rfl
  have afterEntry : call.entry tcoAfterFullSsa = some ⟨25, 0⟩ := rfl
  have frontend := (tcoPreStage.sound runtime trivial).finite
    (Or.inr ⟨rfl, rfl⟩) call process (valid _) beforeEntry originalEntry
  have optimized := (tcoDriverStage.sound runtime trivial).finite
    (Or.inr ⟨rfl, rfl⟩) call process (valid _) afterEntry beforeEntry
  refine ⟨.plain tcoOpt_eval, _, _, _, loopEntry, tcoBeforeProg_lower, tcoAfterProg_lower, ⟨frontend, ?_⟩,
    ⟨optimized, ?_⟩⟩
  · intro fuel tr final finished
    obtain ⟨_, _, advanced⟩ := before_runs fuel
    rw [advanced] at finished
    cases finished
  · intro fuel tr final finished
    obtain ⟨_, _, advanced⟩ := after_runs fuel
    rw [advanced] at finished
    cases finished

private theorem decoded : BeamToSsa.ByteProgram tcoLinkage tcoBeamBytes tcoFullBeam :=
  ⟨tcoBeamModule, tcoBeamBytes_decode, tcoBeamModule_representable⟩

/-- The decoded BEAM tail call also exhausts this slice. This example
compares the concrete yield events in addition to the general language trace theorem. -/
theorem source_yields :
    (TracedStep.run (FullBeam.step runtime tcoFullBeam) 2 sourceEntry).1 = [.evYield] := by
  rw [← BeamToSsa.FullTrace.run_simulates]
  have head : ((compile tcoFullBeam).blocks 25)[2]? = some (.control (.branch 3)) := by cbv
  have tail : ((compile tcoFullBeam).blocks 25)[3]? =
      some (.control (.callDirect 2 [.param 1] .tail)) := by cbv
  have entered : FullSsa.step runtime (compile tcoFullBeam) sourceEntry = .next [] (sourceEntry.atPc 3) := by
    change (match ((compile tcoFullBeam).blocks 25)[2]? with
      | none => TracedStep.stuck
      | some op => FullSsa.exec runtime (compile tcoFullBeam) sourceEntry op) = _
    rw [head]
    rfl
  have charged : ∃ entry,
      FullSsa.step runtime (compile tcoFullBeam) (sourceEntry.atPc 3) = .next [.evYield] entry := by
    change ∃ entry, (match ((compile tcoFullBeam).blocks 25)[3]? with
      | none => TracedStep.stuck
      | some op => FullSsa.exec runtime (compile tcoFullBeam) (sourceEntry.atPc 3) op) = _
    rw [tail]
    refine ⟨State.initial ⟨25, 2⟩ { process with reds := runtime.sliceReds - 1 } call.args, ?_⟩
    rfl
  obtain ⟨_, charged⟩ := charged
  simp only [TracedStep.run, entered, charged, List.nil_append, List.append_nil]

private def layout : SsaToMach.FullTrace.Placement :=
  { place := fun _ i => .gpr i
    slot := fun _ l => match l with | .gpr i => some i | _ => none
    recover := fun _ _ => rfl }

private def noHelpers (S : Type) : EventABI S Unit :=
  { definingModule := fun _ => 25
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun _ _ => False
    otherEvent := fun _ _ _ _ _ => False }

private def chargeAt (address pc : Nat) : Option Nat :=
  if pc = address then some 1 else none

private theorem chargeAt_pos (address pc cost : Nat) (found : chargeAt address pc = some cost) :
    1 ≤ cost := by
  by_cases atCheck : pc = address <;> simp [chargeAt, atCheck] at found
  subst cost
  exact Nat.le_refl 1

-- Observe the first slice until control reaches the cold entry.
private inductive FirstSlice {S : Type} (start debit cold : EventState S Unit) :
    EventState S Unit → Trace → EventState S Unit → Prop where
  | enter : FirstSlice start debit cold start [] debit
  | yield : FirstSlice start debit cold debit [.evYield] cold

private def firstSlice {isa : Mach.LTS} {reds : RedsBackend isa.St} {first debit cold : isa.St} {addr : Nat}
    (enter : isa.step first none debit) (entered : reds.pc debit = addr)
    (before : reds.pc first ≠ addr) (after : reds.pc cold ≠ addr)
    (different : reds.pc cold ≠ reds.pc first)
    (charged : reds.check debit 1 true cold) :
    TraceSelection isa (noHelpers isa.St) runtime reds (chargeAt addr)
      (SsaToMach.FullTrace.step runtime tcoAfterFullSsa layout) where
  represents s cpu :=
    (s = loopEntry ∧ cpu = ⟨first, ()⟩) ∨
    (s = loopEntry.atPc 1 ∧ cpu = ⟨debit, ()⟩) ∨
    (s = ((loopEntry.atPc 1).charge runtime 1).2.atPc 2 ∧ cpu = ⟨cold, ()⟩)
  group := FirstSlice ⟨first, ()⟩ ⟨debit, ()⟩ ⟨cold, ()⟩
  stops := fun _ _ _ => False
  groupPath := by
    intro _ _ _ group
    cases group with
    | enter => exact EventPath.step (EventEdge.instruction (ite_eq_right before) enter) (.refl _)
    | yield => exact EventPath.step (EventEdge.reduction (ite_eq_left entered) charged) (.refl _)
  stopPath := fun _ _ _ bad => bad.elim
  step := by
    intro s cpu tr next related group
    have advance : SsaToMach.FullTrace.step runtime tcoAfterFullSsa layout loopEntry =
        .next [] (loopEntry.atPc 1) := by
      rw [SsaToMach.FullTrace.step_correct]
      exact prelude loopEntry rfl rfl
    have transfer : SsaToMach.FullTrace.step runtime tcoAfterFullSsa layout (loopEntry.atPc 1) =
        .next [.evYield] (((loopEntry.atPc 1).charge runtime 1).2.atPc 2) := by
      rw [SsaToMach.FullTrace.step_correct]
      exact check (loopEntry.atPc 1) rfl rfl
    cases group with
    | enter =>
      rcases related with ⟨rfl, _⟩ | ⟨_, wrong⟩ | ⟨_, wrong⟩
      · exact ⟨_, _, advance, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
      · exact (before ((congrArg (fun cpu => reds.pc cpu.cpu) wrong).trans entered)).elim
      · exact (different (congrArg (fun cpu => reds.pc cpu.cpu) wrong).symm).elim
    | yield =>
      rcases related with ⟨_, wrong⟩ | ⟨rfl, _⟩ | ⟨_, wrong⟩
      · exact (before ((congrArg (fun cpu => reds.pc cpu.cpu) wrong).symm.trans entered)).elim
      · exact ⟨_, _, transfer, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl⟩
      · exact (after ((congrArg (fun cpu => reds.pc cpu.cpu) wrong).symm.trans entered)).elim
  finish := fun _ _ _ _ _ bad => bad.elim

private def a64Ops : Slice mach.MachOp :=
  Slice.from [.Jmp 0#u32, .Label 0#u32, .AluRI .Sub 27#u8 1#i32,
    .Jcc .Le 1#u32, .Jmp 0#u32, .Label 1#u32] (by scalar_tac)

private def a64Code : List U8 :=
  [0x01#u8, 0x00#u8, 0x00#u8, 0x14#u8, 0x7B#u8, 0x07#u8, 0x00#u8, 0xF1#u8,
   0x4D#u8, 0x00#u8, 0x00#u8, 0x54#u8, 0xFE#u8, 0xFF#u8, 0xFF#u8, 0x17#u8]

private def x86Ops : Slice mach.MachOp :=
  Slice.from [.Jmp 0#u32, .Label 0#u32, .AluRI .Sub 14#u8 1#i32,
    .Jcc .Le 1#u32, .Jmp 0#u32, .Label 1#u32] (by scalar_tac)

private def x86EntryBytes : List U8 := [0xE9#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8]
private def x86SubBytes : List U8 := [0x49#u8, 0x83#u8, 0xEE#u8, 0x01#u8]
private def x86SlowBytes : List U8 := [0x0F#u8, 0x8E#u8, 0x05#u8, 0x00#u8, 0x00#u8, 0x00#u8]
private def x86BackBytes : List U8 := [0xE9#u8, 0xF1#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8]
private def x86Code : List U8 := x86EntryBytes ++ x86SubBytes ++ x86SlowBytes ++ x86BackBytes

section EmitterEvaluation

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail
attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

open Lean Meta in
local cbv_simproc ↓ resolvePlatformBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolvePlatformBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max

@[local cbv_eval] private theorem emitPureEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem emitUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem emitU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem emitScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem emitScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem emitIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem emitIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 600000 in
private theorem a64_emits :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ a64Ops 2#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, a64Code) := by
  rcases System.Platform.numBits_eq with bits | bits <;> cbv

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option cbv.maxSteps 600000 in
private theorem x86_emits :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ x86Ops 2#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, x86Code) := by
  rcases System.Platform.numBits_eq with bits | bits <;> cbv

end EmitterEvaluation

private def a64Start : A64St :=
  { pc := 0, x := fun _ => 0#64, sp := 0#64, nzcv := ⟨false, false, false, false⟩ }

private def a64Debit : A64St := { a64Start with pc := 4 }

private def a64Cold : A64St :=
  { a64Debit with
    pc := 16
    x := Function.update a64Debit.x 27 (0#64 - 1#64)
    nzcv := subFlags 0#64 1#64 }

private theorem a64_enter : (a64LTS a64Code).step a64Start none a64Debit :=
  a64_step (show fetch32 a64Code 0 = some 0x14000001#32 by decide)
    (show BeamcProofs.A64.decodeA64 0x14000001#32 = some (.branch false 1#26) by decide)
    (ExecA64.branch (s := a64Start) (imm26 := 1#26) (by decide))

private theorem a64_charged : A64Reduction a64Code a64Debit 1 true a64Cold := by
  refine ⟨1#12, 2#19, 0xF100077B#32, 0x5400004D#32, rfl, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  let afterSub : A64St := { a64Cold with pc := 8 }
  exact ExecA64.bcondTaken (s := afterSub) (cond := 13) (imm19 := 2#19) (t := 16)
    (by decide) (by decide)

private def x86Start : X86St :=
  { pc := 0, r := fun _ => 0#64, flags := x86SubFlags 0#64 0#64 }

private def x86Debit : X86St := { x86Start with pc := 5 }
private def x86AfterSub : X86St := (x86Debit.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4
private def x86Cold : X86St := { x86AfterSub with pc := 20 }

private theorem x86_enter : (x86LTS x86Code).step x86Start none x86Debit := by
  have fetched : X86BytesAt x86Code 0 x86EntryBytes :=
    ⟨[], x86SubBytes ++ x86SlowBytes ++ x86BackBytes, rfl, rfl⟩
  exact x86_step fetched
    (show BeamcProofs.X86.decodeX86 (x86EntryBytes.map (·.bv)) =
      some ⟨0, false, [0xE9#8], 0, none, [0#8, 0#8, 0#8, 0#8]⟩ by decide)
    (ExecX86.jmp (n := 5) (s := x86Start) (a := 0#8) (b := 0#8) (c := 0#8) (d := 0#8) (by decide))

private theorem x86_charged : X86Reduction x86Code x86Debit 1 true x86Cold := by
  have sub : X86BytesAt x86Code 5 x86SubBytes :=
    ⟨x86EntryBytes, x86SlowBytes ++ x86BackBytes, rfl, rfl⟩
  have slow : X86BytesAt x86Code 9 x86SlowBytes :=
    ⟨x86EntryBytes ++ x86SubBytes, x86BackBytes, rfl, rfl⟩
  refine ⟨x86SubBytes, x86SlowBytes, 0x83#8, [1#8], 5#8, 0#8, 0#8, 0#8, by decide,
    by decide, sub, by decide, slow, by decide, by decide, ?_⟩
  exact ExecX86.jccTaken (n := 6) (s := x86AfterSub) (cc := 14#8) (t := 20)
    (a := 5#8) (b := 0#8) (c := 0#8) (d := 0#8) (by decide) (by decide) (by decide)

/-- A real preemption prefix from the exported entry ends at the cold
boundary. The ordinary entry branch and the two check instructions
account for all three instructions in that prefix. -/
private theorem firstSlice_observed {isa : Mach.LTS} {reds : RedsBackend isa.St}
    {first debit cold : isa.St} {addr : Nat} {enter : isa.step first none debit}
    {entered : reds.pc debit = addr} {before : reds.pc first ≠ addr} {after : reds.pc cold ≠ addr}
    {different : reds.pc cold ≠ reds.pc first} {charged : reds.check debit 1 true cold} :
    let selected := firstSlice enter entered before after different charged
    SelectedTrace selected.group selected.stops ⟨first, ()⟩ [.evYield] := by
  dsimp only
  exact .step FirstSlice.enter (.step FirstSlice.yield (.empty _))

/-- The extracted AArch64 emitter encodes the fixture's Mach operations.
The first slice executes the entry branch and the reduction check, debits
`x27` from 0 to -1, and yields at the cold entry. -/
theorem charged_a64_witness :
    OptimizerResult tcoBeforeProg emptyProgramWitness tcoAfterProg ∧
    tcoAfterProg ≠ tcoBeforeProg ∧
    ∃ out e,
      ∃ selected : TraceSelection (a64LTS e.buf.val) (noHelpers A64St) runtime
          (a64RedsBackend e.buf.val) (chargeAt 4) (SsaToMach.FullTrace.step runtime tcoAfterFullSsa layout),
        encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ a64Ops 2#u32 0#usize 0#u32 = ok (out, e) ∧
        out.bad = false ∧ e.buf.val = a64Code ∧
        SelectedBeamRefinement selected ⟨a64Start, ()⟩ tcoLinkage tcoBeamBytes tcoFullBeam sourceEntry ∧
        SelectedTrace selected.group selected.stops ⟨a64Start, ()⟩ [.evYield] ∧
        EventReductionRun (a64RedsBackend e.buf.val) (chargeAt 4) 1 a64Debit [.evYield] a64Cold ∧
        InstructionRun (a64LTS e.buf.val) 3 a64Start a64Cold ∧
        a64Debit.x 27 = 0#64 ∧ a64Cold.x 27 = -1#64 ∧ a64Cold.pc = 16 ∧
        (∀ {n tr last}, EventReductionRun (a64RedsBackend e.buf.val) (chargeAt 4) n a64Debit tr last →
          Event.evYield ∉ tr → n = 0) ∧
        ∀ {rankBound}, Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine (chargeAt 4)) rankBound →
          BoundedPreemption (a64LTS e.buf.val) (a64RedsBackend e.buf.val) (chargeAt 4) rankBound := by
  obtain ⟨⟨out, e⟩, emitted, output⟩ := (bind_eq_ok _ _ _).mp a64_emits
  have fields := Prod.mk.inj (ok_injective output)
  have enter : (a64LTS e.buf.val).step a64Start none a64Debit := by rw [fields.2]; exact a64_enter
  have charged : A64Reduction e.buf.val a64Debit 1 true a64Cold := by rw [fields.2]; exact a64_charged
  let selected := firstSlice (reds := a64RedsBackend e.buf.val) enter rfl
    (by decide : a64Start.pc ≠ 4) (by decide : a64Cold.pc ≠ 4) (by decide : a64Cold.pc ≠ a64Start.pc) charged
  have initial : selected.represents loopEntry ⟨a64Start, ()⟩ := .inl ⟨rfl, rfl⟩
  obtain ⟨sound, bounded⟩ :=
    beam_opt_to_a64_charged_refines decoded verified selected initial (chargeAt_pos 4)
  obtain ⟨mid, debit, branch⟩ := a64_reduction_steps charged
  have run : EventReductionRun (a64RedsBackend e.buf.val) (chargeAt 4) 1 a64Debit [.evYield] a64Cold :=
    .cons (RedsStep.check (taken := true) (by rfl) charged) (.nil _)
  exact ⟨verified.run, tcoAfterProg_ne_tcoBeforeProg, out, e, selected, emitted, fields.1, fields.2,
    sound, firstSlice_observed (enter := enter), run, .step enter (.step debit (.step branch (.zero _))),
    rfl, by decide, rfl, fun path quiet => exhausted_check_quiet_length path quiet
      (chargeAt_pos 4) rfl rfl, fun rank => bounded rank⟩

/-- The extracted x86-64 emitter encodes the fixture's Mach operations.
The first slice executes the entry jump and the reduction check, debits
`r14` from 0 to -1, and yields at the cold entry. -/
theorem charged_x86_witness :
    OptimizerResult tcoBeforeProg emptyProgramWitness tcoAfterProg ∧
    tcoAfterProg ≠ tcoBeforeProg ∧
    ∃ out e,
      ∃ selected : TraceSelection (x86LTS e.buf.val) (noHelpers X86St) runtime
          (x86RedsBackend e.buf.val) (chargeAt 5) (SsaToMach.FullTrace.step runtime tcoAfterFullSsa layout),
        encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ x86Ops 2#u32 0#usize 0#u32 = ok (out, e) ∧
        out.bad = false ∧ e.buf.val = x86Code ∧
        SelectedBeamRefinement selected ⟨x86Start, ()⟩ tcoLinkage tcoBeamBytes tcoFullBeam sourceEntry ∧
        SelectedTrace selected.group selected.stops ⟨x86Start, ()⟩ [.evYield] ∧
        EventReductionRun (x86RedsBackend e.buf.val) (chargeAt 5) 1 x86Debit [.evYield] x86Cold ∧
        InstructionRun (x86LTS e.buf.val) 3 x86Start x86Cold ∧
        x86Debit.r 14 = 0#64 ∧ x86Cold.r 14 = -1#64 ∧ x86Cold.pc = 20 ∧
        (∀ {n tr last}, EventReductionRun (x86RedsBackend e.buf.val) (chargeAt 5) n x86Debit tr last →
          Event.evYield ∉ tr → n = 0) ∧
        ∀ {rankBound}, Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine (chargeAt 5)) rankBound →
          BoundedPreemption (x86LTS e.buf.val) (x86RedsBackend e.buf.val) (chargeAt 5) rankBound := by
  obtain ⟨⟨out, e⟩, emitted, output⟩ := (bind_eq_ok _ _ _).mp x86_emits
  have fields := Prod.mk.inj (ok_injective output)
  have enter : (x86LTS e.buf.val).step x86Start none x86Debit := by rw [fields.2]; exact x86_enter
  have charged : X86Reduction e.buf.val x86Debit 1 true x86Cold := by rw [fields.2]; exact x86_charged
  let selected := firstSlice (reds := x86RedsBackend e.buf.val) enter rfl
    (by decide : x86Start.pc ≠ 5) (by decide : x86Cold.pc ≠ 5) (by decide : x86Cold.pc ≠ x86Start.pc) charged
  have initial : selected.represents loopEntry ⟨x86Start, ()⟩ := .inl ⟨rfl, rfl⟩
  obtain ⟨sound, bounded⟩ :=
    beam_opt_to_x86_charged_refines decoded verified selected initial (chargeAt_pos 5)
  obtain ⟨mid, debit, branch⟩ := x86_reduction_steps charged
  have run : EventReductionRun (x86RedsBackend e.buf.val) (chargeAt 5) 1 x86Debit [.evYield] x86Cold :=
    .cons (RedsStep.check (taken := true) (by rfl) charged) (.nil _)
  exact ⟨verified.run, tcoAfterProg_ne_tcoBeforeProg, out, e, selected, emitted, fields.1, fields.2,
    sound, firstSlice_observed (enter := enter), run, .step enter (.step debit (.step branch (.zero _))),
    rfl, by decide, rfl, fun path quiet => exhausted_check_quiet_length path quiet
      (chargeAt_pos 5) rfl rfl, fun rank => bounded rank⟩

end BeamcProofs.Sim.EndToEnd.OptimizerChargedWitness
