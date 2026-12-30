/-
R10 witness for `MState.divDefined` on a real compiled function: `divmod` (F6 of the backend test
program, `crates/beamc-driver/tests/backend_tests.rs`: `IntDiv` and `IntRem` of two I64 params,
unboxed worker) through `lower_program_par` and `select_program_par` (empty regalloc witness,
baseline allocation), on x86-64 and AArch64. The ops below are that function's final selected ops
(`PhysMachFunction.ops`, what the encoder consumes). The Rust test
`divguard_run_lean_ops_match_selection` (`backend_tests.rs`) selects the function again and fails
unless both literals below are, token for token, its ops rendered as the extracted constructors
applied to their fields in declaration order; a selector change that alters them turns it red. The
scratch registers in the guards (x86-64 `11`, AArch64 `15`) are the ABI's `S1` (`x86_div_config_abi`
/ `a64_div_config_abi`). Each of the two `DivRem`s on each ISA is reached (`divrem_pre_at`) by a
`MachStep` run that starts at its guard's first op, not at the function's entry, from operands `7 /
2`, in a state meeting its premise.
-/
import BeamcProofs.Sim.MachToIsa.DivGuard

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core

/-- x86-64 final ops of `divmod` (`FuncId 6`). -/
def divmodOpsX86 : List mach.MachOp :=
  [.MovRR 0#u8 7#u8,
   .MovRR 1#u8 6#u8,
   .MovRR 10#u8 0#u8,
   .MovRR 11#u8 1#u8,
   .CmpRI 11#u8 0#i32,
   .Jcc mach.Cond.Eq 1#u32,
   .CmpRI 11#u8 (-1)#i32,
   .Jcc mach.Cond.Ne 5#u32,
   .MovRI 11#u8 0#u64,
   .AluRR mach.AluOp.Sub 11#u8 10#u8,
   .Jcc mach.Cond.Ovf 1#u32,
   .MovRR 10#u8 11#u8,
   .Jmp 6#u32,
   .Label 5#u32,
   .DivRem false,
   .Label 6#u32,
   .MovRR 2#u8 10#u8,
   .MovRR 10#u8 0#u8,
   .MovRR 11#u8 1#u8,
   .CmpRI 11#u8 0#i32,
   .Jcc mach.Cond.Eq 1#u32,
   .CmpRI 11#u8 (-1)#i32,
   .Jcc mach.Cond.Ne 7#u32,
   .MovRI 10#u8 0#u64,
   .Jmp 8#u32,
   .Label 7#u32,
   .DivRem true,
   .Label 8#u32,
   .MovRR 0#u8 10#u8,
   .MovRR 11#u8 0#u8,
   .MovRR 0#u8 2#u8,
   .MovRR 2#u8 11#u8,
   .Ret,
   .Trap,
   .Label 1#u32,
   .MovRI 0#u8 395#u64,
   .MovRR 2#u8 0#u8,
   .MovRR 7#u8 15#u8,
   .MovRI 6#u8 2#u64,
   .CallRt mach.RtSym.Raise 0#u32,
   .MovRI 0#u8 19#u64,
   .Ret,
   .Trap]

/-- AArch64 final ops of `divmod` (`FuncId 6`). -/
def divmodOpsA64 : List mach.MachOp :=
  [.FrameEnter 16#u32,
   .MovRR 17#u8 0#u8,
   .MovRR 15#u8 1#u8,
   .CmpRI 15#u8 0#i32,
   .Jcc mach.Cond.Eq 1#u32,
   .CmpRI 15#u8 (-1)#i32,
   .Jcc mach.Cond.Ne 5#u32,
   .MovRI 15#u8 0#u64,
   .AluRR mach.AluOp.Sub 15#u8 17#u8,
   .Jcc mach.Cond.Ovf 1#u32,
   .MovRR 17#u8 15#u8,
   .Jmp 6#u32,
   .Label 5#u32,
   .DivRem false,
   .Label 6#u32,
   .MovRR 2#u8 17#u8,
   .MovRR 17#u8 0#u8,
   .MovRR 15#u8 1#u8,
   .CmpRI 15#u8 0#i32,
   .Jcc mach.Cond.Eq 1#u32,
   .CmpRI 15#u8 (-1)#i32,
   .Jcc mach.Cond.Ne 7#u32,
   .MovRI 17#u8 0#u64,
   .Jmp 8#u32,
   .Label 7#u32,
   .DivRem true,
   .Label 8#u32,
   .MovRR 1#u8 17#u8,
   .MovRR 0#u8 2#u8,
   .FrameExit 16#u32,
   .Ret,
   .Label 1#u32,
   .MovRI 0#u8 395#u64,
   .MovRR 2#u8 0#u8,
   .MovRR 0#u8 28#u8,
   .MovRI 1#u8 2#u64,
   .CallRt mach.RtSym.Raise 0#u32,
   .MovRI 0#u8 19#u64,
   .FrameExit 16#u32,
   .Ret]

/-- `divmodOpsX86`'s `IntDiv` (guard at op 4, `Label 5` at op 13): the `DivRem` at op 14 is
reached by a run from the guard's first op (op 4, not the function's entry) in a `divDefined`
state. -/
theorem x86_divmod_div_pre_witness :
    ∃ m0 m : MState, m0.pc = 4 ∧ m0.env.div = some ⟨10, 11, true⟩ ∧
      Relation.ReflTransGen (MachStep divmodOpsX86) m0 m ∧
      m.pc = 14 ∧ divmodOpsX86[m.pc]? = some (.DivRem false) ∧
      EffPre (.DivRem false) m ∧ m.env.div = some ⟨10, 11, true⟩ := by
  obtain ⟨m0, m, h0, he0, hr, h1, h2, h3, h4⟩ :=
    divrem_pre_at (ops := divmodOpsX86) (j := 4) (k := 13)
    (s1 := 11#u8) (fail := 1#u32) (ldiv := 5#u32) (rem := false)
    { div := some ⟨10, 11, true⟩ } rfl (by decide) (by simp only [IsGpr]; decide)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by decide) (by rfl)
  exact ⟨m0, m, h0, by simp [he0], hr, h1, h2, h3, by simp [h4]⟩

/-- `divmodOpsX86`'s `IntRem` (guard at op 19, `Label 7` at op 25): the `DivRem` at op 26 is
reached by a run from the guard's first op (op 19, not the function's entry) in a `divDefined`
state. -/
theorem x86_divmod_rem_pre_witness :
    ∃ m0 m : MState, m0.pc = 19 ∧ m0.env.div = some ⟨10, 11, true⟩ ∧
      Relation.ReflTransGen (MachStep divmodOpsX86) m0 m ∧
      m.pc = 26 ∧ divmodOpsX86[m.pc]? = some (.DivRem true) ∧
      EffPre (.DivRem true) m ∧ m.env.div = some ⟨10, 11, true⟩ := by
  obtain ⟨m0, m, h0, he0, hr, h1, h2, h3, h4⟩ :=
    divrem_pre_at (ops := divmodOpsX86) (j := 19) (k := 25)
    (s1 := 11#u8) (fail := 1#u32) (ldiv := 7#u32) (rem := true)
    { div := some ⟨10, 11, true⟩ } rfl (by decide) (by simp only [IsGpr]; decide)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by decide) (by rfl)
  exact ⟨m0, m, h0, by simp [he0], hr, h1, h2, h3, by simp [h4]⟩

/-- `divmodOpsA64`'s `IntDiv` (guard at op 3, `Label 5` at op 12): the `DivRem` at op 13 is
reached by a run from the guard's first op (op 3, not the function's entry) in a `divDefined`
state. -/
theorem a64_divmod_div_pre_witness :
    ∃ m0 m : MState, m0.pc = 3 ∧ m0.env.div = some ⟨17, 15, false⟩ ∧
      Relation.ReflTransGen (MachStep divmodOpsA64) m0 m ∧
      m.pc = 13 ∧ divmodOpsA64[m.pc]? = some (.DivRem false) ∧
      EffPre (.DivRem false) m ∧ m.env.div = some ⟨17, 15, false⟩ := by
  obtain ⟨m0, m, h0, he0, hr, h1, h2, h3, h4⟩ :=
    divrem_pre_at (ops := divmodOpsA64) (j := 3) (k := 12)
    (s1 := 15#u8) (fail := 1#u32) (ldiv := 5#u32) (rem := false)
    { div := some ⟨17, 15, false⟩ } rfl (by decide) (by simp only [IsGpr]; decide)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by decide) (by rfl)
  exact ⟨m0, m, h0, by simp [he0], hr, h1, h2, h3, by simp [h4]⟩

/-- `divmodOpsA64`'s `IntRem` (guard at op 18, `Label 7` at op 24): the `DivRem` at op 25 is
reached by a run from the guard's first op (op 18, not the function's entry) in a `divDefined`
state. -/
theorem a64_divmod_rem_pre_witness :
    ∃ m0 m : MState, m0.pc = 18 ∧ m0.env.div = some ⟨17, 15, false⟩ ∧
      Relation.ReflTransGen (MachStep divmodOpsA64) m0 m ∧
      m.pc = 25 ∧ divmodOpsA64[m.pc]? = some (.DivRem true) ∧
      EffPre (.DivRem true) m ∧ m.env.div = some ⟨17, 15, false⟩ := by
  obtain ⟨m0, m, h0, he0, hr, h1, h2, h3, h4⟩ :=
    divrem_pre_at (ops := divmodOpsA64) (j := 18) (k := 24)
    (s1 := 15#u8) (fail := 1#u32) (ldiv := 7#u32) (rem := true)
    { div := some ⟨17, 15, false⟩ } rfl (by decide) (by simp only [IsGpr]; decide)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by decide) (by rfl)
  exact ⟨m0, m, h0, by simp [he0], hr, h1, h2, h3, by simp [h4]⟩

end BeamcProofs.Sim
