import BeamcProofs.Mach.SelectWitness.Switch.Inputs
import BeamcProofs.Mach.SelectWitness.Fixtures
import BeamcProofs.Mach.SelectSwitch
import BeamcProofs.Mach.SelectPostprocess
import BeamcProofs.Mach.SelectFunctionCfg

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

open WitnessFixture
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation BeamcProofs.Mach.SelectRefinement.WitnessFixture

open BeamcProofs.Sim (MState MachStep LabelAt machLTS cmpCond aluVal aluFlags effOp)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects (applyMoveOps MoveExecutable)

private def switchPrefix : List mach.MachOp :=
  [.MovRR 0#u8 7#u8, .Label 0#u32]

private def switchInput : mach.Sel :=
  { answerBlockSel with
    prog := switchProgram, f := switchFunc, locs := locations, ops := fixtureVec switchPrefix (by simp [switchPrefix]; scalar_tac)
    plan := { answerBlockSel.plan with consts := fixtureVec [none] } }

private def switchLinear : mach.Sel :=
  let ops : List mach.MachOp := switchPrefix ++ switchTests 0#u8 switchArms
  have bounded : ops.length ≤ Usize.max := by
    change 8 ≤ Usize.max
    scalar_tac
  { switchInput with ops := fixtureVec ops bounded }

private def switchEmitted : mach.Sel :=
  let ops : List mach.MachOp := switchPrefix ++ switchTests 0#u8 switchArms ++ [.Jmp 4#u32]
  have bounded : ops.length ≤ Usize.max := by
    change 9 ≤ Usize.max
    scalar_tac
  { switchLinear with ops := fixtureVec ops bounded }

private theorem switchDecodedArms :
    ∀ (i : Nat) arm row, switchCases.val[i]? = some arm → switchArms[i]? = some row →
      DirectSwitchArm arm row := by
  intro i arm row atArm atRow
  have bounded := (List.getElem?_eq_some_iff.mp atArm).choose
  change i < 3 at bounded
  interval_cases i <;>
    simp only [switchCases, switchArms, alloc.vec.Vec.from_val, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq] at atArm atRow <;>
    subst arm <;> subst row
  · refine ⟨rfl, rfl, 31#u64, ?_, ?_, rfl⟩ <;> (conv_lhs => cbv) <;> rfl
  · refine ⟨rfl, rfl, 47#u64, ?_, ?_, rfl⟩ <;> (conv_lhs => cbv) <;> rfl
  · refine ⟨rfl, rfl, 63#u64, ?_, ?_, rfl⟩ <;> (conv_lhs => cbv) <;> rfl

theorem switchExecuted {m : MState} {tail : List mach.MachOp}
    (entry : m.pc = switchPrefix.length)
    (labels : ∀ label, label = 4#u32 ∨ label ∈ switchArms.map Prod.snd →
      ∃ pc, LabelAt (switchEmitted.ops.val ++ tail) label pc) :
    ∃ next, Star (machLTS (switchEmitted.ops.val ++ tail)) m [] next ∧
      next.regs = m.regs ∧ next.mem = m.mem ∧
      LabelAt (switchEmitted.ops.val ++ tail) (switchDestination (m.regs 0) 4#u32 switchArms) next.pc := by
  have term : mach.vtype switchInput 0#u32 = ok .Term := by fixture_run
  have get : mach.get switchInput 0#u32 switchInput.ri.s1 = ok (.Ok 0#u8, switchInput) := by
    fixture_run
  have fallback : mach.switch_opt.select switchInput 0#u8 .Exact switchCases.deref 4#u32
      (alloc.vec.Vec.new ssa.ValId).deref = ok (.Ok false, switchInput) := by
    fixture_run
  have lowered : mach.switch_opt.emit_linear_cases switchInput .Exact 0#u8 switchInput.ri.s0
      switchCases.deref = ok (.Ok (), switchLinear) := by fixture_run
  have defaultEdge : mach.edge_moves switchLinear 4#u32 (alloc.vec.Vec.new ssa.ValId).deref =
      ok (.Ok (), switchLinear) := by fixture_run
  have picked : mach.sel_term switchInput switchTerm = ok (.Ok (), switchEmitted) := by
    fixture_run
  exact sel_term_switch_direct rfl term get fallback lowered defaultEdge picked rfl
    switchDecodedArms entry (by unfold Sim.IsGpr; decide) labels

def switchReturnTail : List mach.MachOp :=
  [.Label 1#u32, .MovRI 0#u8 175#u64, .Ret,
   .Label 2#u32, .MovRI 0#u8 335#u64, .Ret,
   .Label 3#u32, .MovRI 0#u8 495#u64, .Ret,
   .Label 4#u32, .MovRI 0#u8 655#u64, .Ret]

def switchRawCode := switchEmitted.ops.val ++ switchReturnTail

theorem switchRawLiteral : switchRawCode =
    [.MovRR 0#u8 7#u8, .Label 0#u32,
     .CmpRI 0#u8 31#i32, .Jcc .Eq 1#u32, .CmpRI 0#u8 47#i32, .Jcc .Eq 2#u32,
     .CmpRI 0#u8 63#i32, .Jcc .Eq 3#u32, .Jmp 4#u32,
     .Label 1#u32, .MovRI 0#u8 175#u64, .Ret,
     .Label 2#u32, .MovRI 0#u8 335#u64, .Ret,
     .Label 3#u32, .MovRI 0#u8 495#u64, .Ret,
     .Label 4#u32, .MovRI 0#u8 655#u64, .Ret] := rfl

def switchRetImm (label : U32) : U64 :=
  if label = 1#u32 then 175#u64 else if label = 2#u32 then 335#u64
  else if label = 3#u32 then 495#u64 else 655#u64

private def switchSelectedHot : List mach.MachOp :=
  switchGrowHot ++ [.FrameEnter 8#u32] ++ switchEmitted.ops.val ++
    ([1#u32, 2#u32, 3#u32, 4#u32] : List U32).flatMap fun label =>
      [.Label label, .MovRI 0#u8 (switchRetImm label), .FrameExit 8#u32, .Ret]

private def switchSelected : mach.Sel :=
  { switchPrologue with
    ops := fixtureVec switchSelectedHot (by change 31 ≤ Usize.max; scalar_tac)
    det := ⟨1#usize, fixtureVec [0#u32, 1#u32, 1#u32], fixtureVec [4#u32],
      fixtureVec [0#u32, 1#u32], fixtureVec [4#u32], fixtureVec [0#u32, 0#u32], fixtureVec []⟩
    cur_b := 4#usize
    cur_k := 1#usize }

theorem switchBlocksChosen :
    mach.select_function_blocks switchPrologue switchLive switchOffsets 0#usize =
      ok (.Ok switchSelected) := by fixture_run

def switchMergeRun :=
  mach.merge_function_ops switchStart.frame 0#usize switchSelected.ops switchSelected.cold

end BeamcProofs.Mach.SelectRefinement
