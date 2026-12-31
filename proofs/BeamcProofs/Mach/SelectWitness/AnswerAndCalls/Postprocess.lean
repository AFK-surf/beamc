import BeamcProofs.Mach.SelectWitness.Fixtures
import BeamcProofs.Mach.SelectPostprocess

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cbv.maxSteps 2000000

open WitnessFixture
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

open BeamcProofs.Sim (LabelAt)

open scoped BeamcProofs.Mach.SelectRefinement.WitnessFixture

/-- A real x86 target-barrier run appends Trap after Ret. -/
theorem select_x86_barrier_fixture :
    ∃ pcMap, FinalLayout [.FrameExit 8#u32, .Ret] [.FrameExit 8#u32, .Ret, .Trap] pcMap := by
  let input := fixtureVec [mach.MachOp.FrameExit 8#u32, .Ret]
  let output := fixtureVec [mach.MachOp.FrameExit 8#u32, .Ret, .Trap]
  have run : mach.target_barriers .LinuxX86_64 input = ok output := by
    dsimp only [input, output]
    fixture_run
  exact target_barriers_layout run

/-- Production jump elision passes over both labels before the return. -/
theorem select_elided_jump_fixture :
    ∃ pcMap, FinalLayout [.Jmp 9#u32, .Label 8#u32, .Label 9#u32, .Ret]
      [.Label 8#u32, .Label 9#u32, .Ret] pcMap := by
  let input := Slice.from [mach.MachOp.Jmp 9#u32, .Label 8#u32, .Label 9#u32, .Ret] (by scalar_tac)
  let output := fixtureVec [mach.MachOp.Label 8#u32, .Label 9#u32, .Ret]
  have run : mach.peephole.elide_fallthrough_jmps input = ok output := by
    dsimp only [input, output]
    fixture_run
  apply elide_fallthrough_jmps_layout (ops := input) ?_ run
  intro label i j first second
  have inFirst := BeamcProofs.Sim.getSome_lt first
  have inSecond := BeamcProofs.Sim.getSome_lt second
  change i < 4 at inFirst
  change j < 4 at inSecond
  interval_cases i <;> interval_cases j <;> simp [LabelAt, input] at first second ⊢ <;>
    subst label <;> contradiction

private def cleanupInput : alloc.vec.Vec mach.MachOp :=
  fixtureVec [.Jmp 9#u32, .Label 8#u32, .Label 9#u32, .FrameExit 8#u32, .Ret]

private def cleanupPruned : alloc.vec.Vec mach.MachOp :=
  fixtureVec [.Label 8#u32, .Label 9#u32, .FrameExit 8#u32, .Ret]

private def cleanupFinal : mach.PhysMachFunction :=
  { answerMach with
    ops := fixtureVec [.FrameExit 8#u32, .Ret, .Trap]
    frame_size := 8#u32
    num_labels := 10#u32 }

private def cleanupSelector : mach.Sel :=
  { answerBlockSel with next_label := 10#u32, web_base := 8#u32 }

private def cleanupRemove (l : U32) : Bool := decide (l = 8#u32 ∨ l = 9#u32)

/-- The function postprocessor removes a jump over one label, erases both
    dead labels, and appends an x86 barrier after the return. -/
theorem select_composed_postprocess_fixture :
    FunctionPostprocess cleanupSelector cleanupSelector cleanupInput (fixtureVec []) cleanupFinal ∧
    ∃ map, FinalLayout cleanupInput.val cleanupFinal.ops.val map := by
  let pruned := cleanupPruned
  let cleaned := fixtureVec [mach.MachOp.FrameExit 8#u32, .Ret]
  have getRet : cleanupSelector.ri.rets.index_usize 0#usize = ok 0#u8 := by fixture_run
  have propagate : mach.append_propagation cleanupInput cleanupSelector.propagate_used
      cleanupSelector.propagate 0#u8 cleanupSelector.frame = ok cleanupInput := rfl
  have renumber : mach.omit_safepoints cleanupInput.deref_mut.1 (fixtureVec [])
      cleanupSelector.skipped_safepoints.deref = ok (cleanupInput.deref, cleanupFinal.safepoints) := by
    fixture_run
  have elide : mach.peephole.elide_fallthrough_jmps
      (cleanupInput.deref_mut.2 cleanupInput.deref).deref = ok pruned := by
    dsimp only [pruned]
    fixture_run
  have forward : mach.forward_spill_loads pruned.deref cleanupSelector.ri cleanupSelector.rejoin.deref
      cleanupSelector.next_label cleanupSelector.jump_tables.deref = ok pruned := by
    dsimp only [pruned]
    fixture_run
  have clean : mach.peephole.run pruned.deref cleanupSelector.jump_tables.deref_mut.1
      cleanupSelector.next_label cleanupSelector.ri cleanupSelector.target =
        ok (cleaned, cleanupSelector.jump_tables.deref, 10#u32) := by
    dsimp only [pruned, cleaned]
    apply peepholeStable
    all_goals fixture_run
  have barrier : mach.target_barriers cleanupSelector.target cleaned = ok cleanupFinal.ops := by
    dsimp only [cleaned]
    fixture_run
  have frame : finishSelectedFrame cleanupSelector cleanupFinal.saved_csr_mask cleanupInput =
      ok (cleanupFinal.frame_size, cleanupInput) := by
    unfold finishSelectedFrame
    fixture_run
  have saved : mach.saved_csr_mask_for_locs cleanupSelector.target cleanupSelector.locs =
      ok cleanupFinal.saved_csr_mask := by fixture_run
  have post : FunctionPostprocess cleanupSelector cleanupSelector cleanupInput (fixtureVec []) cleanupFinal :=
    ⟨saved, 0#u8, cleanupInput, cleanupInput.deref, cleanupInput, pruned, pruned, cleaned,
      cleanupSelector.jump_tables.deref, 10#u32, getRet, propagate, renumber,
      frame, elide, forward, clean, barrier, rfl, rfl⟩
  refine ⟨post, ?_⟩
  apply post.layout_of_label_cleanup (remove := cleanupRemove) rfl rfl frame
    (elision := elide) (forwarding := forward) (spill := rfl) (peephole := clean)
  · intro l i j first second
    have left := BeamcProofs.Sim.getSome_lt first
    have right := BeamcProofs.Sim.getSome_lt second
    change i < 5 at left
    change j < 5 at right
    interval_cases i <;> interval_cases j <;> simp [LabelAt, cleanupInput, fixtureVec] at first second ⊢ <;>
      subst l <;> contradiction
  · rfl
  · intro _ _ pc
    constructor
    · intro atOp
      have bounded := BeamcProofs.Sim.getSome_lt atOp
      change pc < 4 at bounded
      interval_cases pc <;> cases atOp
    · intro cc atOp
      have bounded := BeamcProofs.Sim.getSome_lt atOp
      change pc < 4 at bounded
      interval_cases pc <;> cases atOp


/-- The extracted CFG pass drops two unused labels before a framed return. -/
theorem select_simplify_cfg_fixture :
    ∃ out, mach.peephole.simplify_cfg cleanupPruned.deref cleanupSelector.jump_tables.deref 10#u32 =
      ok (out, true) ∧ out.val = [.FrameExit 8#u32, .Ret] ∧
      ∃ map, FinalLayout cleanupPruned.val out.val map := by
  let cleaned := fixtureVec [mach.MachOp.FrameExit 8#u32, .Ret]
  let empty := fixtureVec (List.replicate 10 false) (by simp; scalar_tac)
  have run : mach.peephole.simplify_cfg cleanupPruned.deref cleanupSelector.jump_tables.deref 10#u32 =
      ok (cleaned, true) := by
    dsimp only [cleaned]
    fixture_run
  have built : cfgLayoutTables cleanupPruned.deref cleanupSelector.jump_tables.deref 10#u32 =
      ok (empty, empty, empty) := by
    dsimp only [empty]
    fixture_run
  have noJmp (pc : Nat) (l : U32) : cleanupPruned.val[pc]? ≠ some (.Jmp l) := by
    intro branch
    have bound := BeamcProofs.Sim.getSome_lt branch
    change pc < 4 at bound
    interval_cases pc <;> cases branch
  have noJcc (pc : Nat) (cc : mach.Cond) (l : U32) : cleanupPruned.val[pc]? ≠ some (.Jcc cc l) := by
    intro branch
    have bound := BeamcProofs.Sim.getSome_lt branch
    change pc < 4 at bound
    interval_cases pc <;> cases branch
  refine ⟨cleaned, run, rfl, simplify_cfg_layout ?_ run⟩
  intro referenced returns traps computed
  cases Result.ok_injective (computed.symm.trans built)
  constructor
  · intro label i j first second
    have left := BeamcProofs.Sim.getSome_lt first
    have right := BeamcProofs.Sim.getSome_lt second
    change i < 4 at left
    change j < 4 at right
    change LabelAt cleanupPruned.val label i at first
    change LabelAt cleanupPruned.val label j at second
    interval_cases i <;> simp [LabelAt, cleanupPruned, fixtureVec] at first
    all_goals subst label
    all_goals interval_cases j <;> simp [LabelAt, cleanupPruned, fixtureVec] at second ⊢
  · intro pc l jmp _
    exact (noJmp pc l jmp).elim
  · intro pc cc yes _ branch
    exact (noJcc pc cc yes branch).elim
  · intro i j op read inc transfer
    have bound := BeamcProofs.Sim.getSome_lt read
    change i.val < 4 at bound
    have atJ : j.val = i.val + 1 := mergeIndexNext inc
    have casesI : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases casesI with value | value | value | value <;> rw [value] at read atJ
    · cases Option.some.inj read
      change ok false = ok true at transfer
      exact (Bool.noConfusion (Result.ok_injective transfer))
    · cases Option.some.inj read
      change ok false = ok true at transfer
      exact (Bool.noConfusion (Result.ok_injective transfer))
    · cases Option.some.inj read
      change ok false = ok true at transfer
      exact (Bool.noConfusion (Result.ok_injective transfer))
    · have endAt : j = 4#usize := UScalar.eq_of_val_eq atJ
      subst j
      dsimp only [empty]
      fixture_run

/-- A used propagation exit appends a cold tail while preserving the input PC map. -/
theorem select_append_propagation_fixture :
    ∃ out, mach.append_propagation cleanupPruned true 10#u32 0#u8 8#u32 = ok out ∧
      out.val = cleanupPruned.val ++ [.Label 10#u32, .MovRI 0#u8 abi.TERM_THE_NON_VALUE,
        .FrameExit 8#u32, .Ret] ∧ FinalLayout cleanupPruned.val out.val id := by
  let out : alloc.vec.Vec mach.MachOp := fixtureVec [.Label 8#u32, .Label 9#u32, .FrameExit 8#u32, .Ret,
    .Label 10#u32, .MovRI 0#u8 abi.TERM_THE_NON_VALUE, .FrameExit 8#u32, .Ret]
  have run : mach.append_propagation cleanupPruned true 10#u32 0#u8 8#u32 = ok out := by
    dsimp only [out]
    fixture_run
  exact ⟨out, run, rfl, append_propagation_layout run⟩

end BeamcProofs.Mach.SelectRefinement
