import BeamcProofs.Mach.SelectWitness.Switch.Blocks
import BeamcProofs.Mach.SelectFunctionCfg

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

open WitnessFixture SwitchFixture
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation BeamcProofs.Mach.SelectRefinement.WitnessFixture

open BeamcProofs.Sim (MState MachStep LabelAt machLTS cmpCond aluVal aluFlags effOp)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects (applyMoveOps MoveExecutable)

private theorem switchRawLabels {label : U32} {pc : Nat}
    (atLabel : LabelAt switchRawCode label pc) :
    (pc = 1 ∧ label = 0#u32) ∨ (pc = 9 ∧ label = 1#u32) ∨
    (pc = 12 ∧ label = 2#u32) ∨ (pc = 15 ∧ label = 3#u32) ∨ (pc = 18 ∧ label = 4#u32) := by
  have bounded := BeamcProofs.Sim.getSome_lt atLabel
  change pc < 21 at bounded
  interval_cases pc <;> simp [LabelAt, switchRawLiteral] at atLabel ⊢ <;>
    exact atLabel.symm

private theorem switchRawDestinations (label : U32)
    (h : label = 4#u32 ∨ label ∈ switchArms.map Prod.snd) :
    ∃ pc, LabelAt switchRawCode label pc := by
  simp only [switchArms, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨18, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨12, rfl⟩
  · exact ⟨15, rfl⟩

/-- The three encoded small integers and the default arrive at distinct labels
    of the same selected Mach stream. -/
theorem switch_dispatch_fixture (m : MState) (entry : m.pc = 2) :
    ∃ next, Star (machLTS switchRawCode) m [] next ∧ next.regs = m.regs ∧
      LabelAt switchRawCode
        (if m.regs 0 = 31#64 then 1#u32 else if m.regs 0 = 47#64 then 2#u32
         else if m.regs 0 = 63#64 then 3#u32 else 4#u32) next.pc := by
  obtain ⟨next, trace, preserved, _, atLabel⟩ :=
    switchExecuted (tail := switchReturnTail) entry switchRawDestinations
  exact ⟨next, trace, preserved, atLabel⟩

def switchFixtureValue (tagged : BitVec 64) : BitVec 64 :=
  if tagged = 31#64 then 175#64 else if tagged = 47#64 then 335#64
  else if tagged = 63#64 then 495#64 else 655#64

private theorem switchRawReturn (m : MState) (entry : m.pc = 0) :
    ∃ finish, Star (functionLTS .LinuxX86_64 4#u8 switchRawCode) m [] finish ∧
      switchRawCode[finish.pc]? = some .Ret ∧ finish.regs 0 = switchFixtureValue (m.regs 7) := by
  let copied := (m.set 0 (m.regs 7)).adv
  have copy : MachStep switchRawCode m copied := by
    have read : switchRawCode[m.pc]? = some (.MovRR 0#u8 7#u8) := by rw [entry]; rfl
    exact .movRR read (by unfold Sim.IsGpr; decide) (by unfold Sim.IsGpr; decide)
  have atEntryLabel : copied.pc = 1 := by simp [copied, MState.adv, MState.set, entry]
  have enterBlock : MachStep switchRawCode copied copied.adv :=
    .label (by rw [atEntryLabel]; rfl)
  have atDispatch : copied.adv.pc = 2 := by simp [MState.adv, atEntryLabel]
  obtain ⟨next, dispatched, _, atLabel⟩ := switch_dispatch_fixture copied.adv atDispatch
  let sink := if copied.adv.regs 0 = 31#64 then 1#u32 else if copied.adv.regs 0 = 47#64 then 2#u32
    else if copied.adv.regs 0 = 63#64 then 3#u32 else 4#u32
  change LabelAt switchRawCode sink next.pc at atLabel
  have sinkNotEntry : sink ≠ 0#u32 := by
    unfold sink
    split
    · decide
    · split
      · decide
      · split <;> decide
  have runLabel : MachStep switchRawCode next next.adv := .label atLabel
  have exitRows : switchRawCode[next.pc + 1]? = some (.MovRI 0#u8 (switchRetImm sink)) ∧
      switchRawCode[next.pc + 1 + 1]? = some .Ret := by
    rcases switchRawLabels atLabel with ⟨_, zero⟩ | ⟨pc, label⟩ | ⟨pc, label⟩ |
      ⟨pc, label⟩ | ⟨pc, label⟩
    · exact (sinkNotEntry zero).elim
    all_goals rw [pc, label]; exact ⟨rfl, rfl⟩
  let finish := (next.adv.set 0 (switchRetImm sink).bv).adv
  have write : MachStep switchRawCode next.adv finish :=
    MachStep.movRI (m := next.adv) exitRows.1 (by unfold Sim.IsGpr; decide)
  refine ⟨finish, .step (e := none) ⟨rfl, .localStep copy⟩
    (.step (e := none) ⟨rfl, .localStep enterBlock⟩
      ((local_function_trace dispatched).trans (.step (e := none) ⟨rfl, .localStep runLabel⟩
        (.single (e := none) ⟨rfl, .localStep write⟩)))), exitRows.2, ?_⟩
  have keyAt : copied.adv.regs 0 = m.regs 7 := by simp [copied, MState.adv, MState.set]
  change (switchRetImm sink).bv = switchFixtureValue (m.regs 7)
  unfold sink switchFixtureValue
  rw [keyAt]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

private def switchFinalCode : List mach.MachOp :=
  [.MovRR 0#u8 7#u8,
   .CmpRI 0#u8 31#i32, .Jcc .Eq 1#u32, .CmpRI 0#u8 47#i32, .Jcc .Eq 2#u32,
   .CmpRI 0#u8 63#i32, .Jcc .Eq 3#u32, .Jmp 4#u32,
   .Label 1#u32, .MovRI 0#u8 175#u64, .Ret, .Trap,
   .Label 2#u32, .MovRI 0#u8 335#u64, .Ret, .Trap,
   .Label 3#u32, .MovRI 0#u8 495#u64, .Ret, .Trap,
   .Label 4#u32, .MovRI 0#u8 655#u64, .Ret, .Trap]

private def switchFinalPC (pc : Nat) : Nat :=
  [0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 22][pc]?.getD 24

private theorem switchLayout : FinalLayout switchRawCode switchFinalCode switchFinalPC := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro pc op read
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    change pc < 21 at inside
    interval_cases pc <;>
      simp only [switchRawLiteral, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at read <;> subst op <;>
      first | exact .keep rfl rfl | exact .omitLabel rfl | exact .stop rfl
  · intro pc k cc label branch atLabel
    rcases switchRawLabels atLabel with ⟨_, zero⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · subst label
      have inside : pc < 21 := (List.getElem?_eq_some_iff.mp branch).choose
      interval_cases pc <;> simp [switchRawLiteral] at branch
    all_goals rfl
  · intro pc label read
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    change pc < 21 at inside
    interval_cases pc <;> simp [switchRawLiteral] at read
    subst label
    refine .inl ⟨rfl, ?_⟩
    intro k atLabel
    rcases switchRawLabels atLabel with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · rfl

private def switchFrameless : alloc.vec.Vec mach.MachOp :=
  fixtureVec switchRawCode (by change 21 ≤ Usize.max; scalar_tac)

private theorem switchPrepared :
    (do
      let merged ← switchMergeRun
      finishSelectedFrame switchStart 0#u8 merged) = ok (0#u32, switchFrameless) := by
  rcases System.Platform.numBits_eq with h | h <;> (conv_lhs => cbv) <;> conv_rhs => cbv

/-- The physical record of the production case split on three tagged values. -/
def switchMach : mach.PhysMachFunction :=
  { id := 0#u32, mod_atom := 0#u32, fun_atom := 1#u32, arity := 1#u16
    nparams := 1#u32, nrets := 1#u32, frame_size := 0#u32, saved_csr_mask := 0#u8, num_labels := 8#u32
    ops := fixtureVec switchFinalCode (by change 24 ≤ Usize.max; scalar_tac)
    jump_tables := alloc.vec.Vec.new _, safepoints := alloc.vec.Vec.new _
    safepoint_owners := alloc.vec.Vec.new _
    regalloc := switchAssignment, regalloc_source := .Witness, prims := alloc.vec.Vec.new _ }

section

attribute [local cbv_opaque] mach.emit_function_prologue mach.select_function_blocks

private theorem switchChosen : switchRun = ok (.Ok switchMach) := by
  simp only [switchRun, mach.select_function, mach.select_function_with_match_ctx,
    switchAtFunction, bind_ok, switchLiveRun, switchWebsRun,
    allocateSwitch, core.result.Result.Insts.CoreOpsTry.branch]
  change Std.bind (mach.make_plan switchFunc webs _ .LinuxX86_64 switchProgram.literals.deref false) _ = _
  rw [switchPlanRun, bind_ok]
  rcases System.Platform.numBits_eq with h | h
  all_goals
    have prologue := switchPrologueChosen
    have blocks := switchBlocksChosen
    conv_lhs at prologue => cbv
    conv_lhs at blocks => cbv
    conv_lhs => cbv
    simp only [prologue, bind_ok]
    conv_lhs => cbv
    simp only [blocks, bind_ok]
    (conv_lhs => cbv) <;> (first | rfl | (conv_rhs => cbv))

end

/-- Start at PC zero in the actual selected function. Its three matching
    tagged values and its default reach their respective return sequences
    and produce the encoded result specified by the source case split. -/
theorem switch_selected_from_entry (m : MState) (entry : m.pc = 0) :
    mach.select_function switchProgram 0#usize .LinuxX86_64 switchWitnesses
      (Slice.from [true] (by scalar_tac)) false = ok (.Ok switchMach) ∧
    ∃ finish, Star (functionLTS .LinuxX86_64 4#u8 switchMach.ops.val) m [] finish ∧
      switchMach.ops.val[finish.pc]? = some .Ret ∧
      finish.regs 0 = switchFixtureValue (m.regs 7) := by
  have regInfo : mach.reg_info .LinuxX86_64 = ok mach.X86_REGS := rfl
  have sp : mach.X86_REGS.sp = 4#u8 := by simp [mach.X86_REGS]
  refine ⟨switchChosen, ?_⟩
  rw [← sp]
  apply select_function_cfg_return_refines entry switchChosen regInfo
    (Q := fun last => last.regs 0 = switchFixtureValue (m.regs 7))
  · intro a b agree value
    exact (agree.2 0 (AbiExitRegister.firstReturn _ _)).trans value
  · intro s prologue selected grow count live offsets merged mapped init _ _ _ _ _ _ _
      prologueRun blocksRun mergeRun points _
    have initEq := Prod.mk.inj (Result.ok_injective (init.symm.trans switchInitRun))
    have inputsEq := Prod.mk.inj initEq.2
    have metadataEq := Prod.mk.inj inputsEq.2
    rw [initEq.1] at prologueRun mergeRun ⊢
    rw [inputsEq.1, metadataEq.1] at blocksRun
    rw [metadataEq.2] at points
    have countEq : count = 0#usize := points.symm
    have prologueEq := Prod.mk.inj (Result.ok_injective (prologueRun.symm.trans switchPrologueChosen))
    have growEq := core.result.Result.Ok.inj prologueEq.1
    rw [prologueEq.2, countEq] at blocksRun
    have selectedEq :=
      core.result.Result.Ok.inj (Result.ok_injective (blocksRun.symm.trans switchBlocksChosen))
    rw [growEq, selectedEq] at mergeRun
    have prepared : finishSelectedFrame switchStart switchMach.saved_csr_mask merged =
        ok (switchMach.frame_size, switchFrameless) := by
      change switchMergeRun = ok merged at mergeRun
      change finishSelectedFrame switchStart 0#u8 merged = ok (0#u32, switchFrameless)
      simpa only [mergeRun, bind_ok] using switchPrepared
    obtain ⟨last, trace, atRet, value⟩ := switchRawReturn m entry
    have bodyTarget : switchStart.target = .LinuxX86_64 := rfl
    have bodyStack : switchStart.ri.sp = 4#u8 := sp
    refine ⟨switchFrameless, last, prepared, ?_, ?_, atRet, value⟩
    · rw [bodyTarget, bodyStack]
      exact switchLayout.toCfgRefines
    · rw [bodyTarget, bodyStack]
      exact trace

end BeamcProofs.Mach.SelectRefinement
