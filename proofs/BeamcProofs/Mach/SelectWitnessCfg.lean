import BeamcProofs.Mach.SelectPeephole
import BeamcProofs.Mach.SelectWitnessCfgEval

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep IsGpr LabelAt)
open BeamcProofs.Spec.Mach (Star)

open CfgWitness (fixtureVec sourceRows finalRows tables cfg_peephole_output)

private abbrev inputStep := FunctionStep .LinuxX86_64 mach.X86_REGS.sp sourceRows

private theorem source_cmp {m next : MState} (pc : m.pc = 0) (step : inputStep m next) :
    next = (m.setFlags (some (m.regs 0, 0#64))).adv := by
  cases step with
  | localStep localRun =>
    cases localRun <;> simp_all [sourceRows]
    rename_i operands _
    obtain ⟨rfl, rfl⟩ := operands
    rfl
  | enterFrame _ read | exitFrame _ read => simp [sourceRows, pc] at read

private theorem source_branch {m next : MState} (pc : m.pc = 1) (step : inputStep m next) :
    (m.condition .Eq = some true ∧ next = m.goto 3) ∨
      (m.condition .Eq = some false ∧ next = m.adv) := by
  have yesUnique : ∀ k, LabelAt sourceRows 1#u32 k → k = 3 := by
    intro k label
    have bound := BeamcProofs.Sim.getSome_lt label
    change k < 14 at bound
    interval_cases k <;> simp [LabelAt, sourceRows] at label ⊢
  cases step with
  | localStep localRun =>
    cases localRun <;> simp_all [sourceRows]
    exact congrArg m.goto (yesUnique _ (by assumption))
  | enterFrame _ read | exitFrame _ read => simp [sourceRows, pc] at read

private theorem source_jmp {m next : MState} {l : U32} {k : Nat}
    (read : sourceRows[m.pc]? = some (.Jmp l))
    (unique : ∀ j, LabelAt sourceRows l j → j = k)
    (step : inputStep m next) : next = m.goto k := by
  cases step with
  | localStep localRun =>
    cases localRun <;> simp_all
    congr 1
    exact unique _ (by assumption)
  | enterFrame _ found | exitFrame _ found => simp_all

private theorem source_label {m next : MState} {l : U32}
    (read : LabelAt sourceRows l m.pc) (step : inputStep m next) :
    next = m.adv := by
  change sourceRows[m.pc]? = some (.Label l) at read
  cases step with
  | localStep localRun => cases localRun <;> simp_all
  | enterFrame _ found | exitFrame _ found => simp_all

private theorem source_move {m next : MState} {imm : U64}
    (read : sourceRows[m.pc]? = some (.MovRI 0#u8 imm))
    (step : inputStep m next) : next = (m.set 0 imm.bv).adv := by
  cases step with
  | localStep localRun => cases localRun <;> simp_all
  | enterFrame _ found | exitFrame _ found => simp_all

private theorem source_stops {m next : MState} {op : mach.MachOp}
    (terminal : CfgExit op) (read : sourceRows[m.pc]? = some op) (step : inputStep m next) :
    False := by
  cases terminal <;> cases step
  all_goals try solve | simp_all
  all_goals rename_i localRun; cases localRun <;> simp_all

private theorem source_label_index {l : U32} {k : Nat}
    (expected : l = 2#u32 ∧ k = 7 ∨ l = 3#u32 ∧ k = 10 ∨ l = 4#u32 ∧ k = 12) :
    ∀ j, LabelAt sourceRows l j → j = k := by
  rcases expected with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    intro j label <;> have bound := BeamcProofs.Sim.getSome_lt label <;>
    change j < 14 at bound <;> interval_cases j <;> simp [LabelAt, sourceRows] at label ⊢

-- The unreferenced write at source PC 6 has no partner. The removed source
-- jump and label PCs map to the same target state as their destination.
private def fixturePC : Nat → Option Nat
  | 0 => some 0
  | 1 => some 1
  | 2 | 7 => some 4
  | 3 | 4 => some 2
  | 5 | 10 | 11 => some 3
  | 8 => some 5
  | 9 | 12 | 13 => some 6
  | _ => none

private def fixtureRel (m n : MState) : Prop :=
  fixturePC m.pc = some n.pc ∧ n = m.goto n.pc

private theorem fixture_pc_bound {m n : MState} (link : fixturePC m.pc = some n.pc) :
    m.pc < 14 := by
  by_contra outside
  obtain ⟨k, h⟩ : ∃ k, m.pc = k + 14 := ⟨m.pc - 14, by omega⟩
  rw [h] at link
  change none = some n.pc at link
  cases link

private theorem gprZero : IsGpr 0#u8 := by change (0 : Nat) < 32; decide

private theorem invertEq : mach.peephole.cond_invertible .Eq = ok true := by
  simp only [mach.peephole.cond_invertible, bind_ok]
  rfl

private theorem cfg_witness_refines :
    CfgRefines .LinuxX86_64 mach.X86_REGS.sp sourceRows finalRows := by
  refine ⟨fixtureRel, ?_, ?_, ?_⟩
  · intro m pc
    exact ⟨by simp [fixturePC, pc], by cases m; rfl⟩
  · intro m n next ⟨link, same⟩ step
    have bound := fixture_pc_bound link
    interval_cases pc : m.pc
    · have mapped : n.pc = 0 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      rw [mapped] at same
      rw [source_cmp pc step, same]
      refine ⟨(m.setFlags (some (m.regs 0, 0#64))).goto 1, ?_, ?_⟩
      · exact .single (e := none) ⟨rfl, .localStep (.cmpRI (a := 0#u8) (imm := 0#i32) rfl gprZero)⟩
      · exact ⟨by simp [MState.adv, MState.setFlags, MState.goto, pc, fixturePC], rfl⟩
    · have mapped : n.pc = 1 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      rw [mapped] at same
      rcases source_branch pc step with ⟨test, rfl⟩ | ⟨test, rfl⟩
      · rw [same]
        refine ⟨m.goto 2, .single (e := none) ⟨rfl, .localStep (.jccNot rfl ?_)⟩, ⟨rfl, rfl⟩⟩
        exact condition_negated (cc := .Eq) (neg := .Ne) (m := m) (b := true) invertEq rfl test
      · rw [same]
        refine ⟨m.goto 4, .single (e := none) ⟨rfl, .localStep (.jccTaken rfl ?_ rfl)⟩, ?_⟩
        · exact condition_negated (cc := .Eq) (neg := .Ne) (m := m) (b := false) invertEq rfl test
        · exact ⟨by simp [MState.adv, MState.goto, pc, fixturePC], rfl⟩
    · have outPc : n.pc = 4 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      have read : sourceRows[m.pc]? = some (.Jmp 2#u32) := by rw [pc]; rfl
      rw [source_jmp read (source_label_index (Or.inl ⟨rfl, rfl⟩)) step]
      exact ⟨n, .refl _, by rw [outPc]; rfl, same⟩
    · have outPc : n.pc = 2 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      have read : LabelAt sourceRows 1#u32 m.pc := by rw [pc]; rfl
      rw [source_label read step]
      exact ⟨n, .refl _, by simp [pc, outPc, MState.adv, fixturePC], same⟩
    · have outPc : n.pc = 2 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      have read : sourceRows[m.pc]? = some (.MovRI 0#u8 42#u64) := by rw [pc]; rfl
      rw [source_move read step]
      refine ⟨(n.set 0 42#64).adv, .single (e := none) ⟨rfl, .localStep (.movRI (d := 0#u8) (imm := 42#u64) ?_ gprZero)⟩, ?_⟩
      · rw [outPc]; rfl
      · refine ⟨by simp [MState.set, MState.adv, outPc, pc, fixturePC], ?_⟩
        rw [same]
        rfl
    · have outPc : n.pc = 3 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      have read : sourceRows[m.pc]? = some (.Jmp 3#u32) := by rw [pc]; rfl
      rw [source_jmp read (source_label_index (Or.inr (Or.inl ⟨rfl, rfl⟩))) step]
      exact ⟨n, .refl _, by rw [outPc]; rfl, same⟩
    · simp [fixturePC] at link
    · have outPc : n.pc = 4 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      have read : LabelAt sourceRows 2#u32 m.pc := by rw [pc]; rfl
      rw [source_label read step]
      refine ⟨n.adv, .single (e := none) ⟨rfl, .localStep (.label (l := 2#u32) ?_)⟩, ?_⟩
      · rw [outPc]; rfl
      · refine ⟨by simp [MState.adv, outPc, pc, fixturePC], ?_⟩
        rw [same]
        rfl
    · have outPc : n.pc = 5 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      have read : sourceRows[m.pc]? = some (.MovRI 0#u8 7#u64) := by rw [pc]; rfl
      rw [source_move read step]
      refine ⟨(n.set 0 7#64).adv, .single (e := none) ⟨rfl, .localStep (.movRI (d := 0#u8) (imm := 7#u64) ?_ gprZero)⟩, ?_⟩
      · rw [outPc]; rfl
      · refine ⟨by simp [MState.set, MState.adv, outPc, pc, fixturePC], ?_⟩
        rw [same]
        rfl
    · have outPc : n.pc = 6 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      have read : sourceRows[m.pc]? = some (.Jmp 4#u32) := by rw [pc]; rfl
      rw [source_jmp read (source_label_index (Or.inr (Or.inr ⟨rfl, rfl⟩))) step]
      exact ⟨n, .refl _, by rw [outPc]; rfl, same⟩
    · have outPc : n.pc = 3 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      have read : LabelAt sourceRows 3#u32 m.pc := by rw [pc]; rfl
      rw [source_label read step]
      exact ⟨n, .refl _, by simp [pc, outPc, MState.adv, fixturePC], same⟩
    · exact (source_stops .ret (by rw [pc]; rfl) step).elim
    · have outPc : n.pc = 6 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      have read : LabelAt sourceRows 4#u32 m.pc := by rw [pc]; rfl
      rw [source_label read step]
      exact ⟨n, .refl _, by simp [pc, outPc, MState.adv, fixturePC], same⟩
    · exact (source_stops .trap (by rw [pc]; rfl) step).elim
  · intro m n op ⟨link, same⟩ exit read
    have bound := fixture_pc_bound link
    have agree : CfgExitAgreement .LinuxX86_64 mach.X86_REGS.sp m n := by
      rw [same]
      exact ⟨rfl, fun _ _ => rfl⟩
    refine ⟨n, .refl _, ?_, agree⟩
    cases exit <;> interval_cases pc : m.pc <;> simp [sourceRows] at read
    · have outPc : n.pc = 3 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      rw [outPc]
      rfl
    · have outPc : n.pc = 6 := (Option.some.inj (by simpa [pc, fixturePC] using link)).symm
      rw [outPc]
      rfl

/-- The entire production peephole run inverts the branch, folds jumps
    into both kinds of terminal opcode, and removes the unreachable write.
    Its input and output simulate all finite runs from entry. -/
theorem select_cfg_reachable_witness :
    ∃ out, mach.peephole.run (fixtureVec sourceRows (by unfold sourceRows; scalar_tac)).deref
      tables 5#u32 mach.X86_REGS .LinuxX86_64 = ok (out, tables, 5#u32) ∧
      out.val = finalRows ∧
      CfgRefines .LinuxX86_64 mach.X86_REGS.sp sourceRows out.val :=
  let out := fixtureVec finalRows (by unfold finalRows; scalar_tac)
  have rows : out.val = finalRows := rfl
  ⟨out, cfg_peephole_output, rows, rows ▸ cfg_witness_refines⟩

private theorem quiet {m next : MState} (edge : MachStep sourceRows m next) :
    Star (functionLTS .LinuxX86_64 mach.X86_REGS.sp sourceRows) m [] next :=
  .single (e := none) ⟨rfl, .localStep edge⟩

/-- Both outcomes execute from PC zero on the actual production output.
    The compare distinguishes arbitrary incoming register values. The
    deleted write to register zero cannot change either observation. -/
theorem select_cfg_from_entry (m : MState) (entry : m.pc = 0) :
    ∃ out finish, mach.peephole.run (fixtureVec sourceRows (by unfold sourceRows; scalar_tac)).deref
      tables 5#u32 mach.X86_REGS .LinuxX86_64 = ok (out, tables, 5#u32) ∧
      Star (functionLTS .LinuxX86_64 mach.X86_REGS.sp out.val) m [] finish ∧
      finish.mem = m.mem ∧
      if m.regs 0 = 0#64 then out.val[finish.pc]? = some .Ret ∧ finish.regs 0 = 42#64
      else out.val[finish.pc]? = some .Trap ∧ finish.regs 0 = 7#64 := by
  obtain ⟨out, production, _, simulation⟩ := select_cfg_reachable_witness
  let test := (m.setFlags (some (m.regs 0, 0#64))).adv
  have testPC : test.pc = 1 := by simp [test, MState.adv, MState.setFlags, entry]
  have cmp : MachStep sourceRows m test :=
    .cmpRI (a := 0#u8) (imm := 0#i32) (by rw [entry]; rfl) gprZero
  have atBranch : sourceRows[test.pc]? = some (.Jcc .Eq 1#u32) := by rw [testPC]; rfl
  by_cases zero : m.regs 0 = 0#64
  · have taken : test.condition .Eq = some true := by
      simp [test, MState.adv, MState.setFlags, MState.condition, BeamcProofs.Sim.cmpCond, zero]
    let arm := test.goto 3
    let write := ((arm.adv).set 0 42#64).adv
    let last := (write.goto 10).adv
    have branch : MachStep sourceRows test arm := .jccTaken atBranch taken (by rfl)
    have label : MachStep sourceRows arm arm.adv := .label (l := 1#u32) (by rfl)
    have moved : MachStep sourceRows arm.adv write :=
      .movRI (d := 0#u8) (imm := 42#u64) (by rfl) gprZero
    have jump : MachStep sourceRows write (write.goto 10) := .jmp (l := 3#u32) (by rfl) (by rfl)
    have arrive : MachStep sourceRows (write.goto 10) last := .label (l := 3#u32) (by rfl)
    have path := (quiet cmp).trans ((quiet branch).trans
      ((quiet label).trans ((quiet moved).trans ((quiet jump).trans (quiet arrive)))))
    obtain ⟨finish, executed, terminal, same⟩ := simulation.run entry path .ret (by rfl)
    refine ⟨out, finish, production, executed, ?_, ?_⟩
    · exact same.1
    · simp only [zero, ite_true]
      refine ⟨terminal, ?_⟩
      rw [same.2 0 (AbiExitRegister.firstReturn _ _)]
      simp [last, write, arm, test, MState.adv, MState.set, MState.goto, MState.setFlags]
  · have skips : test.condition .Eq = some false := by
      simp [test, MState.adv, MState.setFlags, MState.condition, BeamcProofs.Sim.cmpCond, zero]
    let arm := test.goto 7
    let write := ((arm.adv).set 0 7#64).adv
    let last := (write.goto 12).adv
    have branch : MachStep sourceRows test test.adv := .jccNot atBranch skips
    have toArm : MachStep sourceRows test.adv arm :=
      .jmp (l := 2#u32) (by change sourceRows[test.pc + 1]? = _; rw [testPC]; rfl) (by rfl)
    have label : MachStep sourceRows arm arm.adv := .label (l := 2#u32) (by rfl)
    have moved : MachStep sourceRows arm.adv write :=
      .movRI (d := 0#u8) (imm := 7#u64) (by rfl) gprZero
    have jump : MachStep sourceRows write (write.goto 12) := .jmp (l := 4#u32) (by rfl) (by rfl)
    have arrive : MachStep sourceRows (write.goto 12) last := .label (l := 4#u32) (by rfl)
    have path := (quiet cmp).trans ((quiet branch).trans ((quiet toArm).trans
      ((quiet label).trans ((quiet moved).trans ((quiet jump).trans (quiet arrive))))))
    obtain ⟨finish, executed, terminal, same⟩ := simulation.run entry path .trap (by rfl)
    refine ⟨out, finish, production, executed, ?_, ?_⟩
    · exact same.1
    · simp only [zero, ite_false]
      refine ⟨terminal, ?_⟩
      rw [same.2 0 (AbiExitRegister.firstReturn _ _)]
      simp [last, write, arm, test, MState.adv, MState.set, MState.goto, MState.setFlags]

end BeamcProofs.Mach.SelectRefinement
