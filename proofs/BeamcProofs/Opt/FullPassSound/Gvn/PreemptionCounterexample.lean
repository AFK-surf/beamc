import BeamcProofs.Opt.FullPassSound.Gvn.ScopedExecution
import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Opt.FullPassSound.Gvn

/-!
The source writes the duplicate comparison result directly before a reduction
check. Between charges, two fixed destination registers cannot satisfy the
four-phase send oracle, which requires three different destinations. GVN
redirects a send to the earlier comparison result. A forged handler stack
can then keep updating that result and bypass the check for eight steps per
four handlers. Neither linked program installs handlers.

The executable checks exercise the actual extraction and verify the lowered
target instruction array. The rank and arbitrary-depth argument are Lean
proofs over the respective reference machines.
-/

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted

private def listVec (values : List α) (size : values.length ≤ 4294967295 := by decide) :
    alloc.vec.Vec α :=
  alloc.vec.Vec.from values (by
    have bound := usize_max_ge
    rw [UScalar.max_USize_eq] at bound
    exact size.trans bound)

private def fixtureEntry : ssa.SsaBlock := {
  id := 0#u32
  params := listVec [0#u32]
  instrs := listVec [
    .ConstSmall 1#u32 0#i64,
    .ConstSmall 2#u32 1#i64,
    .ConstAtom 3#u32 2#u32,
    .ConstNil 4#u32
  ]
  term := .Branch 0#u32 1#u32 (listVec []) 2#u32 (listVec [])
}

private def fixtureJump (id arg : ssa.ValId) : ssa.SsaBlock := {
  id := id
  params := listVec []
  instrs := listVec []
  term := .Jump 3#u32 (listVec [arg] (by simp))
}

private def fixtureBody : ssa.SsaBlock := {
  id := 3#u32
  params := listVec [5#u32]
  instrs := listVec [
    .CmpEq 6#u32 5#u32 1#u32,
    .Send 7#u32 3#u32 4#u32 false,
    .CmpEq 8#u32 5#u32 1#u32,
    .RedsCheck 1#u32,
    .Send 9#u32 8#u32 4#u32 false
  ]
  term := .Return (listVec [9#u32])
}

private def fixtureFunction : ssa.SsaFunction := {
  id := 0#u32
  mod_atom := 0#u32
  fun_atom := 1#u32
  arity := 1#u16
  conv := .Boxed
  param_types := listVec [.Bool]
  ret_types := listVec [.Term]
  blocks := listVec [fixtureEntry, fixtureJump 1#u32 1#u32, fixtureJump 2#u32 2#u32, fixtureBody]
  val_types := listVec [.Bool, .I64, .I64, .Term, .Term, .I64, .Bool, .Term, .Bool, .Term]
}

private def fixtureProgram : ssa.SsaProgram := {
  functions := listVec [fixtureFunction]
  atom_table := listVec []
  exports := listVec [(0#u32, 1#u32, 1#u32, 0#u32)]
  literals := listVec []
  on_load := listVec []
  records := listVec []
}

private def external : Exports := fun _ _ _ => .undefined

private def color : FullVal → Nat
  | .atom 2 => 0
  | .bool true => 1
  | .bool false => 2
  | _ => 3

private def requested (phase : Fin 4) : Nat :=
  if phase.val = 1 then 1 else if phase.val = 3 then 2 else 0

private def phaseNext (phase : Fin 4) : Fin 4 :=
  ⟨(phase.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

private def fixtureRuntime : Runtime (Fin 4) := {
  atoms := ⟨0, 1⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  sliceReds := 1
  invokeBif := fun world _ => (.returned .nil, world)
  send := fun world _ destination message =>
    if color destination = requested world then (.raised badarg, phaseNext world)
    else (.returned message, world)
  wait := fun world _ _ => (.blocked, world)
}

private def fakeHandler (pc : Nat) : Handler := ⟨0, pc, .tryHandler⟩

private def handlerStack : Nat → List Handler
  | 0 => []
  | n + 1 => fakeHandler 10 :: fakeHandler 6 :: fakeHandler 10 :: fakeHandler 5 :: handlerStack n

private def startingState (rounds : Nat) : State (Fin 4) :=
  ⟨⟨⟨0, 5⟩, (fun
      | 0 => some (.bool true)
      | 2 => some (.i64 0)
      | 3 => some (.i64 1)
      | 4 => some (.atom 2)
      | 5 => some .nil
      | 6 => some (.i64 1)
      | 7 => some (.bool false)
      | _ => none), handlerStack rounds,
      some (fakeHandler 5, badarg)⟩,
    [], ⟨⟨0, 0, 0, 0⟩, 0, #[], {}, 0⟩⟩

open Sim.BeamToSsa.FullTrace (schedulerObs reductionMachine)
open Mach (QuietRun)

private def instructions (optimized : Bool) : Array Block :=
  let advance (pc param : Nat) :=
    let edge : Edge := ⟨pc, [(6, .param param)]⟩
    Block.control (.condBr (.constant (.bool true)) edge edge)
  let headCode := #[
    .prim ⟨.move, [.constant (.i64 0)], [2], none⟩,
    .prim ⟨.move, [.constant (.i64 1)], [3], none⟩,
    .prim ⟨.move, [.constant (.atom 2)], [4], none⟩,
    .prim ⟨.move, [.constant .nil], [5], none⟩,
    .control (.condBr (.param 1) ⟨5, []⟩ ⟨6, []⟩),
    advance 7 3, advance 7 4,
    .prim ⟨.cmpI64Eq, [.param 7, .param 3], [7], none⟩,
    .prim ⟨.send, [.param 5, .param 6], [8], none⟩]
  let extra : Array Block := if optimized then #[] else
    #[.prim ⟨.cmpI64Eq, [.param 7, .param 3], [9], none⟩]
  headCode ++ extra ++ #[
    .control (.checkReductions 1),
    .prim ⟨.send, [.param (if optimized then 8 else 10), .param 6], [10], none⟩,
    .control (.retMany [.param 11])]

private def reference (optimized : Bool) : Program :=
  { blocks := fun moduleId => if moduleId = 0 then instructions optimized else #[]
    exports := fun m n a => if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined }

private def actualSource : Program :=
  (CoreToFullSsa.program (funIndex := none) fixtureProgram external).getD (reference false)

private theorem source_lowered : CoreToFullSsa.program (funIndex := none) fixtureProgram external = some actualSource := by
  rfl

private theorem source_blocks (m : Nat) : actualSource.blocks m = (reference false).blocks m := by
  cases m <;> rfl

private def maybeColor (value : Option FullVal) : Nat :=
  (value.map color).getD 3

private def missingPhase (control second : Nat) : Fin 4 :=
  if control ≠ 0 ∧ second ≠ 0 then 0 else
  if control ≠ 1 ∧ second ≠ 1 then 1 else 3

private theorem missing_avoids (control second : Nat) :
    requested (missingPhase control second) ≠ control ∧
    requested (missingPhase control second) ≠ second := by
  unfold missingPhase
  split
  · rename_i avoid
    exact ⟨Ne.symm avoid.1, Ne.symm avoid.2⟩
  · split
    · rename_i avoid
      exact ⟨Ne.symm avoid.1, Ne.symm avoid.2⟩
    · push Not at *
      have zero : control = 0 ∨ second = 0 := by tauto
      have one : control = 1 ∨ second = 1 := by tauto
      change 2 ≠ control ∧ 2 ≠ second
      omega

private def phaseDistance (control second : Nat) (world : Fin 4) : Nat :=
  ((missingPhase control second).val + 4 - world.val) % 4

private theorem phaseDistance_lt (control second : Nat) (world : Fin 4) :
    phaseDistance control second world < 4 :=
  Nat.mod_lt _ (by decide)

private theorem phaseDistance_decreases {control second : Nat} {world : Fin 4}
    (raises : requested world = control ∨ requested world = second) :
    phaseDistance control second (phaseNext world) < phaseDistance control second world := by
  have current : world ≠ missingPhase control second := by
    intro same
    subst world
    exact raises.elim (missing_avoids _ _).1 (missing_avoids _ _).2
  generalize same : missingPhase control second = goal at current ⊢
  unfold phaseDistance
  rw [same]
  fin_cases goal <;> fin_cases world <;> first | contradiction | decide

private def pcRemaining (pc : Nat) : Nat :=
  if pc = 10 then 0 else 13 - pc

private def scheduleRank (state : State (Fin 4)) : Nat :=
  let control := maybeColor (state.frame.regs 4)
  let second := maybeColor (state.frame.regs 9)
  let pc := pcRemaining state.frame.point.pc
  if pc = 0 then 0 else
    (if control = 0 then 0 else 56) + 14 * phaseDistance control second state.process.world + pc

private theorem scheduleRank_bounded (state : State (Fin 4)) : scheduleRank state ≤ 111 := by
  unfold scheduleRank
  dsimp only
  have phase := phaseDistance_lt (maybeColor (state.frame.regs 4)) (maybeColor (state.frame.regs 9)) state.process.world
  have pc : pcRemaining state.frame.point.pc ≤ 13 := by unfold pcRemaining; split <;> omega
  split
  · omega
  · split <;> omega

private theorem scheduleRank_forward {before after : State (Fin 4)}
    (forward : before.frame.point.pc < after.frame.point.pc)
    (notGate : before.frame.point.pc ≠ 10) (inside : before.frame.point.pc < 13)
    (sameWorld : after.process.world = before.process.world)
    (sameControl : after.frame.regs 4 = before.frame.regs 4 ∨ after.frame.regs 4 = some (.atom 2))
    (sameSecond : after.frame.regs 9 = before.frame.regs 9 ∨ after.frame.point.pc = 10) :
    scheduleRank after < scheduleRank before := by
  have oldPc : pcRemaining before.frame.point.pc = 13 - before.frame.point.pc := by
    simp only [pcRemaining, ite_eq_right notGate]
  have pcDrop : pcRemaining after.frame.point.pc < pcRemaining before.frame.point.pc := by
    rw [oldPc]
    unfold pcRemaining
    split <;> omega
  have beforeNonzero : pcRemaining before.frame.point.pc ≠ 0 := by omega
  unfold scheduleRank
  dsimp only
  rw [ite_eq_right beforeNonzero]
  by_cases terminal : pcRemaining after.frame.point.pc = 0
  · rw [ite_eq_left terminal]
    omega
  rw [ite_eq_right terminal, sameWorld]
  have keepSecond : after.frame.regs 9 = before.frame.regs 9 := by
    rcases sameSecond with eq | gate
    · exact eq
    · exact (terminal (by simp [pcRemaining, gate])).elim
  rw [keepSecond]
  rcases sameControl with equal | installed
  · rw [equal]
    omega
  rw [installed]
  change
    (if 0 = 0 then 0 else 56) + 14 * phaseDistance 0 (maybeColor (before.frame.regs 9)) before.process.world
      + pcRemaining after.frame.point.pc < _
  simp only [ite_true]
  by_cases old : maybeColor (before.frame.regs 4) = 0
  · rw [old]
    simp only [ite_true]
    omega
  · rw [ite_eq_right old]
    have phase := phaseDistance_lt 0 (maybeColor (before.frame.regs 9)) before.process.world
    omega

private theorem scheduleRank_raise {before after : State (Fin 4)}
    (notGate : before.frame.point.pc ≠ 10) (inside : before.frame.point.pc < 13)
    (world : after.process.world = phaseNext before.process.world)
    (control : after.frame.regs 4 = before.frame.regs 4)
    (second : after.frame.regs 9 = before.frame.regs 9)
    (matched : requested before.process.world = maybeColor (before.frame.regs 4) ∨
      requested before.process.world = maybeColor (before.frame.regs 9)) :
    scheduleRank after < scheduleRank before := by
  have beforePositive : 0 < pcRemaining before.frame.point.pc := by
    simp only [pcRemaining, ite_eq_right notGate]
    omega
  have afterBound : pcRemaining after.frame.point.pc ≤ 13 := by unfold pcRemaining; split <;> omega
  have phase := phaseDistance_decreases matched
  unfold scheduleRank
  dsimp only
  rw [ite_eq_right (by omega : pcRemaining before.frame.point.pc ≠ 0)]
  by_cases terminal : pcRemaining after.frame.point.pc = 0
  · rw [ite_eq_left terminal]
    omega
  rw [ite_eq_right terminal, world, control, second]
  omega

private theorem raise_keeps_process {raised after : State (Fin 4)} {trace : Trace}
    (run : raised.raise badarg = .next trace after) (stack : after.stack = raised.stack) :
    after.process = raised.process ∧ after.frame.regs = raised.frame.regs := by
  obtain ⟨handler, active, _, _⟩ := raise_local_effect raised badarg run stack
  cases handlers : raised.frame.handlers with
  | nil => simp [handlers] at active
  | cons hd rest =>
    cases callers : raised.stack <;>
      simp only [State.raise, unwind, handlers, callers, TracedStep.next.injEq] at run <;>
      obtain ⟨_, rfl⟩ := run <;> exact ⟨rfl, rfl⟩

private theorem fixtureSend_progress {before after : State (Fin 4)} {trace : Trace} {dest out : Nat}
    (atPc : before.frame.point.pc < 13 ∧ before.frame.point.pc ≠ 10)
    (reads : dest = 4 ∨ dest = 9) (written : out ≠ 4 ∧ out ≠ 9)
    (takes : execPrim fixtureRuntime before ⟨.send, [.param (dest + 1), .param 6], [out], none⟩ =
      .next trace after)
    (sameStack : before.stack = after.stack) :
    after.process.reds = before.process.reds ∧ scheduleRank after < scheduleRank before := by
  let inputs := ([.param (dest + 1), .param 6] : List Operand).mapM (Operand.read before.frame.regs)
  unfold FullSsa.execPrim at takes
  cases found : before.frame.regs dest with
  | none =>
    have noOperands : inputs = none := by simp [inputs, Operand.read, found]
    rw [show ([.param (dest + 1), .param 6] : List Operand).mapM (Operand.read before.frame.regs) =
      none from noOperands] at takes
    cases takes
  | some receiver =>
    cases sent : before.frame.regs 5 with
    | none =>
      have noOperands : inputs = none := by simp [inputs, Operand.read, found, sent]
      rw [show ([.param (dest + 1), .param 6] : List Operand).mapM (Operand.read before.frame.regs) =
      none from noOperands] at takes
      cases takes
    | some message =>
      have operands : inputs = some [receiver, message] := by simp [inputs, Operand.read, found, sent]
      rw [show ([.param (dest + 1), .param 6] : List Operand).mapM (Operand.read before.frame.regs) =
        some [receiver, message] from operands] at takes
      have evaluated :
          Prim.eval fixtureRuntime before.currentModule before.process .send [receiver, message] =
            if color receiver = requested before.process.world then
              .failed badarg { before.process with world := phaseNext before.process.world }
            else .values [message] before.process [.evSend before.process.pid receiver message] := by
        by_cases expected : color receiver = requested before.process.world <;>
          simp [Prim.eval, fixtureRuntime, expected]
      simp only at takes
      rw [evaluated] at takes
      by_cases expected : color receiver = requested before.process.world
      · simp only [ite_eq_left expected] at takes
        let raised := { before with process := { before.process with world := phaseNext before.process.world } }
        have taken : raised.raise badarg = .next trace after := by
          change (raised.raise badarg).prepend [] = .next trace after at takes
          cases known : raised.raise badarg <;> simp [known, TracedStep.prepend] at takes ⊢; exact takes
        obtain ⟨world, regs⟩ := raise_keeps_process taken sameStack.symm
        have matched : requested before.process.world = maybeColor (before.frame.regs 4) ∨
            requested before.process.world = maybeColor (before.frame.regs 9) := by
          rcases reads with rfl | rfl
          · exact .inl (by simpa [found, maybeColor] using expected.symm)
          · exact .inr (by simpa [found, maybeColor] using expected.symm)
        have reds : after.process.reds = before.process.reds := by rw [world]
        have phase : after.process.world = phaseNext before.process.world := by rw [world]
        exact ⟨reds, scheduleRank_raise atPc.2 atPc.1 phase (congrFun regs 4) (congrFun regs 9) matched⟩
      · rw [ite_eq_right expected] at takes
        change TracedStep.next [.evSend before.process.pid receiver message]
          (before.advance.withRegs (before.frame.regs.write out message)) = .next trace after at takes
        obtain ⟨_, rfl⟩ := TracedStep.next.inj takes
        exact ⟨rfl, scheduleRank_forward (after := before.advance.withRegs (before.frame.regs.write out message))
          (by simp [State.advance, State.atPc, State.withRegs]) atPc.2 atPc.1 rfl
          (.inl (by simp [State.withRegs, RegFile.write, written.1]))
          (.inl (by simp [State.withRegs, RegFile.write, written.2]))⟩

private theorem ordinaryAdvance {before : State (Fin 4)} {regs : RegFile}
    (atPc : before.frame.point.pc < 13 ∧ before.frame.point.pc ≠ 10)
    (control : regs 4 = before.frame.regs 4 ∨ regs 4 = some (.atom 2))
    (second : regs 9 = before.frame.regs 9 ∨ before.frame.point.pc + 1 = 10) :
    scheduleRank (before.advance.withRegs regs) < scheduleRank before := by
  apply scheduleRank_forward (after := before.advance.withRegs regs) (by simp [State.advance, State.atPc, State.withRegs]) atPc.2 atPc.1 rfl control
  exact second

private theorem cmp_result (s : State (Fin 4)) (a b : FullVal) :
    Prim.eval fixtureRuntime s.currentModule s.process .cmpI64Eq [a, b] =
      match a, b with
      | .i64 x, .i64 y => .values [.bool (x == y)] s.process
      | _, _ => .malformed := by
  cases a <;> try rfl
  cases b <;> rfl

private theorem fixtureCmp_progress {before after : State (Fin 4)} {trace : Trace} {dst : Nat}
    (atPc : before.frame.point.pc < 13 ∧ before.frame.point.pc ≠ 10)
    (control : dst ≠ 4) (second : dst ≠ 9 ∨ before.frame.point.pc + 1 = 10)
    (step : execPrim fixtureRuntime before ⟨.cmpI64Eq, [.param 7, .param 3], [dst], none⟩ =
      .next trace after) :
    after.process.reds = before.process.reds ∧ scheduleRank after < scheduleRank before := by
  cases atLeft : before.frame.regs 6 with
  | none => simp [execPrim, Operand.read, atLeft] at step
  | some left =>
    cases atRight : before.frame.regs 2 with
    | none => simp [execPrim, Operand.read, atLeft, atRight] at step
    | some right =>
      have computed : ([.param 7, .param 3] : List Operand).mapM (Operand.read before.frame.regs) =
          some [left, right] := by simp [Operand.read, atLeft, atRight]
      simp only [execPrim] at step
      rw [computed] at step
      simp only at step
      rw [cmp_result] at step
      cases left <;> try contradiction
      rename_i a
      cases right <;> try contradiction
      rename_i b
      change TracedStep.next [] (before.advance.withRegs (before.frame.regs.write dst (.bool (a == b)))) =
        .next trace after at step
      obtain ⟨_, rfl⟩ := TracedStep.next.inj step
      refine ⟨rfl, ordinaryAdvance (before := before) atPc (.inl (by simp [RegFile.write, control])) ?_⟩
      rcases second with different | gate
      · exact .inl (by simp [RegFile.write, different])
      · exact .inr gate

set_option maxHeartbeats 1200000 in
private theorem fixtureSource_progress {before after : State (Fin 4)} {trace : Trace}
    (step : ssaLocalStep fixtureRuntime actualSource before = .next trace after)
    (quiet : schedulerObs trace = none) :
    after.process.reds ≤ before.process.reds ∧
      (after.process.reds = before.process.reds → scheduleRank after < scheduleRank before) := by
  obtain ⟨full, localAt, sameStack, _⟩ := scopedStep_next.mp step
  have atModule : before.currentModule = 0 := by
    by_contra outside
    simp [FullSsa.step, source_blocks, reference, outside] at full
  have within : before.frame.point.pc < 13 := by
    by_contra outside
    have empty : ((reference false).blocks before.currentModule)[before.frame.point.pc]? = none := by
      rw [Array.getElem?_eq_none_iff]
      simpa [reference, atModule, instructions] using Nat.le_of_not_gt outside
    simp only [FullSsa.step, source_blocks, empty] at full
    cases full
  generalize atPc : before.frame.point.pc = pc at within
  have values : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 ∨ pc = 11 ∨ pc = 12 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [FullSsa.step, source_blocks, reference, atModule, ite_true, atPc, instructions] at full
  all_goals
    first
    | have move := fixtureSend_progress (dest := 4) (out := 8)
        (by omega) (.inl rfl) (by decide) full sameStack
      exact ⟨move.1.le, fun _ => move.2⟩
    | have move := fixtureSend_progress (dest := 9) (out := 10)
        (by omega) (.inr rfl) (by decide) full sameStack
      exact ⟨move.1.le, fun _ => move.2⟩
    | simp [ssaLocalPoint, source_blocks, reference, atModule, atPc, instructions, ssaLocalBlock, Spec.FullSsa.Block.isLocal] at localAt
  all_goals
    first
    | have here : before.frame.point.pc = 4 := atPc
      cases condition : before.frame.regs 0 with
      | none => simp [FullSsa.exec, execTerm, Operand.read, condition] at full
      | some value =>
        cases value <;> simp [FullSsa.exec, execTerm, Operand.read, condition] at full
        rename_i bit
        cases bit <;>
          simp [execEdge, FullMachine.jump, State.withRegs, Operand.read, here] at full
        all_goals
          obtain ⟨_, rfl⟩ := full
          exact ⟨le_rfl, fun _ => scheduleRank_forward (by simp [State.atPc, here]) (by omega) (by omega)
            rfl (.inl rfl) (.inl rfl)⟩
    | have here : before.frame.point.pc = 5 := atPc
      cases forwarded : before.frame.regs 2 with
      | none => simp [FullSsa.exec, execTerm, execEdge, Operand.read, forwarded] at full
      | some value =>
        simp [FullSsa.exec, execTerm, execEdge, FullMachine.jump, State.withRegs, Operand.read, forwarded,
          here] at full
        obtain ⟨_, rfl⟩ := full
        exact ⟨le_rfl, fun _ => scheduleRank_forward (by simp [State.atPc, here]) (by omega) (by omega)
          rfl (.inl rfl) (.inl rfl)⟩
    | have here : before.frame.point.pc = 6 := atPc
      cases forwarded : before.frame.regs 3 with
      | none => simp [FullSsa.exec, execTerm, execEdge, Operand.read, forwarded] at full
      | some value =>
        simp [FullSsa.exec, execTerm, execEdge, FullMachine.jump, State.withRegs, Operand.read, forwarded,
          here] at full
        obtain ⟨_, rfl⟩ := full
        exact ⟨le_rfl, fun _ => scheduleRank_forward (by simp [State.atPc, here]) (by omega) (by omega)
          rfl (.inl rfl) (.inl rfl)⟩
    | have here : before.frame.point.pc = 10 := atPc
      by_cases exhausted : before.process.reds = 0
      · simp [FullSsa.exec, execTerm, State.charge, Spec.charge, yieldTrace, fixtureRuntime, exhausted] at full
        obtain ⟨same, _⟩ := full
        rw [← same] at quiet
        cases quiet
      · simp [FullSsa.exec, execTerm, State.charge, Spec.charge, exhausted] at full
        obtain ⟨_, rfl⟩ := full
        change before.process.reds - 1 ≤ before.process.reds ∧
          (before.process.reds - 1 = before.process.reds → _)
        omega
    | have move := fixtureCmp_progress (dst := 7) (by omega) (by decide) (.inl (by decide)) full
      exact ⟨move.1.le, fun _ => move.2⟩
    | have move := fixtureCmp_progress (dst := 9) (by omega) (by decide) (.inr (by omega)) full
      exact ⟨move.1.le, fun _ => move.2⟩
    | simp [FullSsa.exec, execPrim, Operand.read, Prim.eval, bindResults] at full
      obtain ⟨_, rfl⟩ := full
      refine ⟨le_rfl, fun _ => ordinaryAdvance (before := before) (by omega) ?_ ?_⟩
      · first | exact .inr rfl | exact .inl rfl
      · exact .inl rfl

private noncomputable def fixtureSourceCertificate : PreemptionCertificate (ssaLocalStep fixtureRuntime actualSource) :=
  PreemptionCertificate.ofBoundedRank scheduleRank 111 scheduleRank_bounded fixtureSource_progress

private def deliver (state : State (Fin 4)) (pc : Nat) : State (Fin 4) :=
  let moved := state.atPc pc
  let frame := { moved.frame with
    handlers := state.frame.handlers.drop 1
    caught := some (fakeHandler pc, badarg) }
  { moved with frame, process := { state.process with world := phaseNext state.process.world } }

private def roundStates (rounds : Nat) : Array (State (Fin 4)) :=
  let s0 := startingState (rounds + 1)
  let s1 := (s0.atPc 7).withRegs (s0.frame.regs.write 6 (.i64 0))
  let s2 := s1.advance.withRegs (s1.frame.regs.write 7 (.bool true))
  let s3 := deliver s2 10
  let s4 := deliver s3 6
  let s5 := (s4.atPc 7).withRegs (s4.frame.regs.write 6 (.i64 1))
  let s6 := s5.advance.withRegs (s5.frame.regs.write 7 (.bool false))
  let s7 := deliver s6 10
  let s8 := deliver s7 5
  #[s0, s1, s2, s3, s4, s5, s6, s7, s8]

private def roundState (rounds i : Nat) : State (Fin 4) :=
  (roundStates rounds)[i]?.getD (startingState rounds)

private theorem deliver_event {state : State (Fin 4)} {pc : Nat} {handlers : List Handler}
    (active : state.frame.handlers = fakeHandler pc :: handlers)
    (noCallers : state.stack = []) :
    ({ state with process := { state.process with world := phaseNext state.process.world } }.raise badarg).prepend [] =
      .next [] (deliver state pc) := by
  simp [State.raise, FullMachine.unwind, noCallers, active, TracedStep.prepend, deliver, fakeHandler, State.atPc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem cycle_step (rounds : Nat) (i : Fin 8) :
    ssaLocalStep fixtureRuntime (reference true)
      (roundState rounds i.val) =
      .next [] (roundState rounds (i.val + 1)) := by
  fin_cases i <;>
    apply scopedStep_next.mpr <;>
    refine ⟨?_, rfl, rfl, rfl⟩
  all_goals first
    | rfl
    | exact deliver_event (state := roundState rounds 2) (pc := 10) rfl rfl
    | exact deliver_event (state := roundState rounds 3) (pc := 6) rfl rfl
    | exact deliver_event (state := roundState rounds 6) (pc := 10) rfl rfl
    | exact deliver_event (state := roundState rounds 7) (pc := 5) rfl rfl

private theorem cycle_result (rounds : Nat) :
    (roundState rounds 8) = startingState rounds := by
  have registers : (roundState rounds 8).frame.regs = (startingState rounds).frame.regs := by
    funext slot
    change ((((startingState rounds).frame.regs.write 6 (.i64 0)).write 7 (.bool true)).write 6
      (.i64 1)).write 7 (.bool false) slot = (startingState rounds).frame.regs slot
    unfold RegFile.write
    by_cases first : 6 = slot
    · subst slot
      rfl
    by_cases second : 7 = slot
    · subst slot
      rfl
    simp only [ite_eq_right first, ite_eq_right second]
  have same : (roundState rounds 8) =
      (startingState rounds).withRegs (roundState rounds 8).frame.regs := by
    simp [roundState, roundStates, deliver, startingState, State.atPc, State.withRegs,
      State.advance, phaseNext, handlerStack]
  rw [same, registers]
  rfl

private theorem extending_cycle (cert : PreemptionCertificate (ssaLocalStep fixtureRuntime (reference true)))
    (rounds count : Nat) :
    QuietRun (reductionMachine (ssaLocalStep fixtureRuntime (reference true)) cert.pointId cert.edges cert.checks)
      count (startingState rounds) (startingState 0) →
    QuietRun (reductionMachine (ssaLocalStep fixtureRuntime (reference true)) cert.pointId cert.edges cert.checks)
      (count + 8) (startingState (rounds + 1)) (startingState 0) := by
  intro tail
  rw [← cycle_result rounds] at tail
  exact .succ ⟨[], cycle_step rounds 0, rfl⟩
    (.succ ⟨[], cycle_step rounds 1, rfl⟩
      (.succ ⟨[], cycle_step rounds 2, rfl⟩
        (.succ ⟨[], cycle_step rounds 3, rfl⟩
          (.succ ⟨[], cycle_step rounds 4, rfl⟩
            (.succ ⟨[], cycle_step rounds 5, rfl⟩
              (.succ ⟨[], cycle_step rounds 6, rfl⟩
                (.succ ⟨[], cycle_step rounds 7, rfl⟩ tail)))))))

private theorem fixture_target_has_no_preemption_certificate :
    ¬ Nonempty (PreemptionCertificate (ssaLocalStep fixtureRuntime (reference true))) := by
  rintro ⟨cert⟩
  have cycles (rounds : Nat) :
      QuietRun (reductionMachine (ssaLocalStep fixtureRuntime (reference true)) cert.pointId cert.edges cert.checks)
        (8 * rounds) (startingState rounds) (startingState 0) := by
    induction rounds with
    | zero => exact .zero _
    | succ rounds ih => simpa only [Nat.mul_succ] using extending_cycle cert rounds (8 * rounds) ih
  have bounded := cert.bounded (cycles (cert.rankBound + 1))
  change 8 * (cert.rankBound + 1) ≤ 0 * (cert.rankBound + 1) + cert.rankBound at bounded
  omega

/-- The old whole-state preemption contract accepts the source of this
regression and rejects the compacted reference code. The target witness
uses a preloaded handler stack of arbitrary depth. Neither program has
an instruction that installs those handlers. -/
theorem all_state_preemption_counterexample :
    ∃ (runtime : Runtime (Fin 4)) (source target : Program),
      CoreToFullSsa.program (funIndex := none) fixtureProgram external = some source ∧
      Nonempty (PreemptionCertificate (ssaLocalStep runtime source)) ∧
      ¬ Nonempty (PreemptionCertificate (ssaLocalStep runtime target)) :=
  ⟨fixtureRuntime, actualSource, reference true, source_lowered,
    ⟨fixtureSourceCertificate⟩, fixture_target_has_no_preemption_certificate⟩

end BeamcProofs.Opt.FullPassSound.Gvn
