/-
R10 witness for `MState.divDefined`, the premise of the `DivRem` blocks (`x86_divrem_block`,
`a64_divrem_block`): the selector's own guard establishes it.

`sel_divrem` (`crates/beamc-core/src/mach.rs`, I64 arm) emits, with `S0`/`S1` the target's scratch
pair (`RegInfo.s0` / `s1`),

    CmpRI S1, 0; Jcc Eq fail; CmpRI S1, -1; Jcc Ne ldiv; <MIN / -1 path>; Jmp ldone;
    Label ldiv; DivRem rem; Label ldone

`divDefined_of_guard` proves that a run through the four guard ops that falls through the first
branch and takes the second (the only way into `Label ldiv` from the guard) is in a state where
`divDefined` holds, and stays so at the `DivRem` after the label. `x86_div_config_abi` /
`a64_div_config_abi` tie the `DivConfig` the blocks assume to the ABI's `X86_REGS` / `A64_REGS`
(the extracted constants). `divrem_pre_at` runs any op list with the guard at `j` from operands
`7 / 2` to the `DivRem` after `Label ldiv`, meeting its premise; `DivGuardRun.lean` applies it to a
real compiled function's final ops on both ISAs (the R10 witness).

Not shown here: that the final ops of every compiled function keep this guard in front of each
`DivRem` (selector output through `emit_with_propagation`, peephole and layout), and that no other
jump targets `ldiv`. That is a per-program fact, not a premise of the block lemmas.
-/
import BeamcCore.Abi.Funs
import BeamcProofs.Sim.MachToIsa.Effects

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core

private theorem step_cmpRI {ops : List mach.MachOp} {m m' : MState} {a : Std.U8} {imm : Std.I32}
    (hc : ops[m.pc]? = some (.CmpRI a imm)) (h : MachStep ops m m') :
    m' = (m.setFlags (some (m.regs a.val, imm.bv.signExtend 64))).adv := by
  cases h <;> simp_all

private theorem step_jcc {ops : List mach.MachOp} {m m' : MState} {c : mach.Cond} {l : Std.U32}
    (hc : ops[m.pc]? = some (.Jcc c l)) (h : MachStep ops m m') :
    (m.condition c = some true ∧ ∃ k, LabelAt ops l k ∧ m' = m.goto k) ∨
      (m.condition c = some false ∧ m' = m.adv) := by
  cases h with
  | jccTaken hj hcond ht =>
    rw [hc] at hj; cases hj
    exact .inl ⟨hcond, _, ht, rfl⟩
  | jccNot hj hcond =>
    rw [hc] at hj; cases hj
    exact .inr ⟨hcond, rfl⟩
  | _ => simp_all

private theorem step_label {ops : List mach.MachOp} {m m' : MState} {l : Std.U32}
    (hc : ops[m.pc]? = some (.Label l)) (h : MachStep ops m m') : m' = m.adv := by
  cases h <;> simp_all

/-- **The selector's guard establishes `divDefined`.** From the first guard op, a run that falls
through `Jcc Eq fail` and takes `Jcc Ne ldiv` ends at `Label ldiv` with `S1 ≠ 0` and `S1 ≠ -1`;
the label step keeps it, so the `DivRem` after the label starts in a `divDefined` state. -/
theorem divDefined_of_guard {ops : List mach.MachOp} {j : Nat} {s1 : Std.U8}
    {fail ldiv : Std.U32} {c : DivConfig}
    (h0 : ops[j]? = some (.CmpRI s1 0#i32)) (h1 : ops[j + 1]? = some (.Jcc .Eq fail))
    (h2 : ops[j + 2]? = some (.CmpRI s1 ((-1)#i32))) (h3 : ops[j + 3]? = some (.Jcc .Ne ldiv))
    {m m1 m2 m3 m4 : MState} (hpc : m.pc = j) (henv : m.env.div = some c) (hs1 : c.s1 = s1.val)
    (st1 : MachStep ops m m1) (st2 : MachStep ops m1 m2) (st3 : MachStep ops m2 m3)
    (st4 : MachStep ops m3 m4) (hm2 : m2.pc = j + 2) (hm4 : m4.pc ≠ j + 4) :
    ops[m4.pc]? = some (.Label ldiv) ∧ m4.divDefined ∧ m4.adv.divDefined := by
  have e1 := step_cmpRI (by rw [hpc]; exact h0) st1
  subst e1
  rcases step_jcc (m := (m.setFlags _).adv) (c := .Eq) (l := fail)
      (by simp [MState.adv, MState.setFlags, hpc, h1]) st2 with
    ⟨-, k, hk, e2⟩ | ⟨hc1, e2⟩
  · subst e2
    simp only [MState.goto] at hm2
    simp [LabelAt, hm2, h2] at hk
  subst e2
  have e3 := step_cmpRI (m := ((m.setFlags _).adv).adv) (a := s1) (imm := (-1)#i32)
    (by simp [MState.adv, MState.setFlags, hpc, h2]) st3
  subst e3
  rcases step_jcc (c := .Ne) (l := ldiv) (by simp [MState.adv, MState.setFlags, hpc, h3]) st4 with
    ⟨hc2, k, hk, e4⟩ | ⟨-, e4⟩
  · subst e4
    have hne0 : m.regs s1.val ≠ 0 := by
      simpa [MState.condition, MState.adv, MState.setFlags, cmpCond] using hc1
    have hne1 : m.regs s1.val ≠ -1 := by
      have := hc2
      simp [MState.condition, MState.adv, MState.setFlags, cmpCond] at this
      simpa using this
    have hdef : ∀ m' : MState, m'.env = m.env → m'.regs = m.regs → m'.divDefined := by
      intro m' he hr
      simp only [MState.divDefined, MState.divCfg, he, hr, henv, Option.isSome_some,
        Option.getD_some, hs1, true_and]
      exact ⟨hne0, .inr hne1⟩
    refine ⟨hk, hdef _ rfl rfl, hdef _ rfl rfl⟩
  · subst e4
    simp [MState.adv, MState.setFlags, hpc] at hm4

/-- The `DivConfig` the x86-64 `DivRem` block assumes is the ABI's scratch pair with `save`.
`save` has no extracted constant: it records the encoder's expansion (`encode/x86_64.rs` `emit_op`'s
`DivRem` arm pushes RAX and RDX), which `x86_divrem_block`'s bytes are. -/
theorem x86_div_config_abi :
    (⟨10, 11, true⟩ : DivConfig) =
      ⟨mach.X86_REGS.s0.val, mach.X86_REGS.s1.val, true⟩ := by
  simp only [mach.X86_REGS, DivConfig.mk.injEq]; decide

/-- The `DivConfig` the AArch64 `DivRem` block assumes is the ABI's scratch pair without `save`
(`encode/aarch64.rs` `emit_op`'s `DivRem` arm, `sdiv` then `msub` / `mov`, touches no stack;
no extracted constant, as on x86-64). -/
theorem a64_div_config_abi :
    (⟨17, 15, false⟩ : DivConfig) =
      ⟨mach.A64_REGS.s0.val, mach.A64_REGS.s1.val, false⟩ := by
  simp only [mach.A64_REGS, DivConfig.mk.injEq]; decide

/-- **Reaching the `DivRem` through the guard.** If `ops` has the selector's guard at `j`, the
`Label ldiv` it branches to at `k` (not the op after the guard) and `DivRem rem` right after the
label, then from operands `7 / 2` (`S1 = 2`, every other register `7`) in a function whose
constants `env` configure `DivRem` with `S1` as the divisor, the run from the guard's first op
(`m0.pc = j`: the run starts at the guard, not at the function's entry) through four `MachStep`s
and the label step reaches the `DivRem` in a state meeting its premise (`EffPre`, i.e.
`divDefined`). -/
theorem divrem_pre_at {ops : List mach.MachOp} {j k : Nat} {s1 : Std.U8} {fail ldiv : Std.U32}
    {rem : Bool} {c : DivConfig} (env : MachConsts) (henv : env.div = some c)
    (hs1 : c.s1 = s1.val) (hg : IsGpr s1)
    (h0 : ops[j]? = some (.CmpRI s1 0#i32)) (h1 : ops[j + 1]? = some (.Jcc .Eq fail))
    (h2 : ops[j + 2]? = some (.CmpRI s1 ((-1)#i32))) (h3 : ops[j + 3]? = some (.Jcc .Ne ldiv))
    (hk : LabelAt ops ldiv k) (hkj : k ≠ j + 4) (hd : ops[k + 1]? = some (.DivRem rem)) :
    ∃ m0 m : MState, m0.pc = j ∧ m0.env = env ∧ Relation.ReflTransGen (MachStep ops) m0 m ∧
      m.pc = k + 1 ∧ ops[m.pc]? = some (.DivRem rem) ∧ EffPre (.DivRem rem) m ∧
      m.env = env := by
  let m0 : MState :=
    { pc := j, regs := fun r => if r = s1.val then 2 else 7, flags := none, env := env }
  have st1 : MachStep ops m0 (m0.setFlags (some (m0.regs s1.val, (0#i32).bv.signExtend 64))).adv :=
    .cmpRI h0 hg
  generalize hm1 : (m0.setFlags (some (m0.regs s1.val, (0#i32).bv.signExtend 64))).adv = m1
    at st1
  have st2 : MachStep ops m1 m1.adv :=
    .jccNot (c := .Eq) (l := fail) (by subst hm1; simpa [m0, MState.adv, MState.setFlags] using h1)
      (by subst hm1; simp [m0, MState.condition, MState.adv, MState.setFlags, cmpCond])
  have st3 : MachStep ops m1.adv
      (m1.adv.setFlags (some (m1.adv.regs s1.val, ((-1)#i32).bv.signExtend 64))).adv :=
    .cmpRI (by subst hm1; simpa [m0, MState.adv, MState.setFlags] using h2) hg
  generalize hm3 :
    (m1.adv.setFlags (some (m1.adv.regs s1.val, ((-1)#i32).bv.signExtend 64))).adv = m3 at st3
  have st4 : MachStep ops m3 (m3.goto k) :=
    .jccTaken (c := .Ne) (l := ldiv)
      (by subst hm3 hm1; simpa [m0, MState.adv, MState.setFlags] using h3)
      (by subst hm3 hm1; simp [m0, MState.condition, MState.adv, MState.setFlags, cmpCond]) hk
  have hm2 : m1.adv.pc = j + 2 := by subst hm1; simp [m0, MState.adv, MState.setFlags]
  have hm4 : (m3.goto k).pc ≠ j + 4 := by simpa [MState.goto] using hkj
  have he : m3.env = env := by subst hm3 hm1; simp [m0, MState.adv, MState.setFlags]
  obtain ⟨hl, -, hdef⟩ := divDefined_of_guard h0 h1 h2 h3 (m := m0) rfl henv hs1 st1 st2 st3 st4
    hm2 hm4
  have st5 : MachStep ops (m3.goto k) (m3.goto k).adv := .label hl
  have run : Relation.ReflTransGen (MachStep ops) m0 (m3.goto k).adv :=
    ((((Relation.ReflTransGen.single st1).tail st2).tail st3).tail st4).tail st5
  exact ⟨m0, (m3.goto k).adv, rfl, rfl, run, by simp [MState.adv, MState.goto],
    by simpa [MState.adv, MState.goto] using hd, hdef, by simp [MState.adv, MState.goto, he]⟩

end BeamcProofs.Sim
