/-
# The x-entry stub's argument registers (MACHEV-XENTRY-ARGS)

`MachEv.XEntryPost` loads the first `nparams` BEAM arguments into `Arch.cArgs` and shifts the rest
down the `ctx` x registers. This file ties `cArgs` to the Rust tables the stub is emitted from
(`mach::X86_ARGS` / `A64_ARGS`, `crates/beamc-core/src/mach.rs`, extracted in
`BeamcCore/Abi/Funs.lean`), and shows the post-state exists whenever `nparams ≤ cArgs.length` (the
registers are distinct; nothing to shift).
-/
import BeamcProofs.Sim.MachEv
import BeamcCore.Abi.Funs

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.MachEv

open beamc_core

/-- x86-64: `cArgs` is `mach::X86_ARGS` (`rdi rsi rdx rcx r8 r9`). -/
theorem x86_cArgs_rust : Arch.x86.cArgs = mach.X86_ARGS.val.map (·.val) := by
  unfold mach.X86_ARGS; rfl

/-- AArch64: `cArgs` is `mach::A64_ARGS` (`x0..x7`). -/
theorem a64_cArgs_rust : Arch.a64.cArgs = mach.A64_ARGS.val.map (·.val) := by
  unfold mach.A64_ARGS; rfl

theorem x86_cArgs_nodup : Arch.x86.cArgs.Nodup := by decide
theorem a64_cArgs_nodup : Arch.a64.cArgs.Nodup := by decide

/-- The stub's post-state: the argument registers loaded, everything else as before. -/
def xentryState (arch : Arch) (xWords : Nat → BitVec 64) (n : Nat) (m : MState) : MState :=
  { m with regs := fun r =>
      if r ∈ arch.cArgs.take n then xWords ((arch.cArgs.take n).idxOf r) else m.regs r }

/-- With every parameter in an argument register, the stub shifts nothing. -/
theorem xentryMem_of_le {arch : Arch} {abi : Abi} {ctxA xeA : BitVec 64}
    {xWords : Nat → BitVec 64} {n : Nat} (hn : n ≤ arch.cArgs.length) (mem : Memory) :
    xentryMem arch abi ctxA xeA xWords n mem = mem := by
  simp [xentryMem, Nat.sub_eq_zero_of_le hn]

/-- **The x-entry post-state exists** when the function's parameters fit the argument registers. -/
theorem xentryPost_exists (arch : Arch) (abi : Abi) (ctxA : BitVec 64) {xeA : BitVec 64}
    (nodup : arch.cArgs.Nodup) (xWords : Nat → BitVec 64) {n : Nat} (hn : n ≤ arch.cArgs.length)
    (hx : n ≤ abi.xRegs) (m : MState) :
    XEntryPost arch abi ctxA xeA xWords n m (xentryState arch xWords n m) := by
  refine ⟨Nat.le_trans hx abi.xRegs_le, ?_, ?_, rfl, (xentryMem_of_le hn m.mem).symm, rfl, rfl, rfl, rfl⟩
  · intro i r hi hr
    have hnd : (arch.cArgs.take n).Nodup := nodup.sublist (List.take_sublist _ _)
    have hlt : i < (arch.cArgs.take n).length := by
      have := (List.getElem?_eq_some_iff.mp hr).1
      simp only [List.length_take]; omega
    have he : (arch.cArgs.take n)[i] = r := by
      have h2 := (List.getElem?_eq_some_iff.mp hr).2
      simp only [List.getElem_take]; exact h2
    have hmem : r ∈ arch.cArgs.take n := he ▸ List.getElem_mem hlt
    show (if r ∈ arch.cArgs.take n then xWords ((arch.cArgs.take n).idxOf r) else m.regs r) = _
    rw [if_pos hmem, ← he, List.Nodup.idxOf_getElem hnd]
  · intro r hr _ _
    show (if r ∈ arch.cArgs.take n then xWords ((arch.cArgs.take n).idxOf r) else m.regs r) = _
    rw [if_neg hr]

/-- The stub's post-state for any `n ≤ xMax`: the argument registers loaded (`xentryState`) and the
memory after the shift (`xentryMem`); the scratch registers keep their values (`XEntryPost` lets
them change, so this is one of its post-states). -/
def xentryStateMem (arch : Arch) (abi : Abi) (ctxA xeA : BitVec 64) (xWords : Nat → BitVec 64)
    (n : Nat) (m : MState) : MState :=
  { xentryState arch xWords n m with mem := xentryMem arch abi ctxA xeA xWords n m.mem }

/-- **The x-entry post-state exists for every `n ≤ xMax`** (`CTX_X_MAX_ARGS`): arguments past
`cArgs` are shifted in memory (`xentryMem`). -/
theorem xentryPost_exists_le (arch : Arch) (abi : Abi) (ctxA xeA : BitVec 64)
    (nodup : arch.cArgs.Nodup) (xWords : Nat → BitVec 64) {n : Nat} (hx : n ≤ abi.xMax)
    (m : MState) :
    XEntryPost arch abi ctxA xeA xWords n m (xentryStateMem arch abi ctxA xeA xWords n m) := by
  refine ⟨hx, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i r hi hr
    have hnd : (arch.cArgs.take n).Nodup := nodup.sublist (List.take_sublist _ _)
    have hlt : i < (arch.cArgs.take n).length := by
      have := (List.getElem?_eq_some_iff.mp hr).1
      simp only [List.length_take]; omega
    have he : (arch.cArgs.take n)[i] = r := by
      have h2 := (List.getElem?_eq_some_iff.mp hr).2
      simp only [List.getElem_take]; exact h2
    have hmem : r ∈ arch.cArgs.take n := he ▸ List.getElem_mem hlt
    show (if r ∈ arch.cArgs.take n then xWords ((arch.cArgs.take n).idxOf r) else m.regs r) = _
    rw [if_pos hmem, ← he, List.Nodup.idxOf_getElem hnd]
  · intro r hr _ _
    show (if r ∈ arch.cArgs.take n then xWords ((arch.cArgs.take n).idxOf r) else m.regs r) = _
    rw [if_neg hr]

/-- With `n ≤ |cArgs|` the two post-states agree. -/
theorem xentryStateMem_of_le {arch : Arch} {abi : Abi} {ctxA xeA : BitVec 64}
    {xWords : Nat → BitVec 64} {n : Nat} (hn : n ≤ arch.cArgs.length) (m : MState) :
    xentryStateMem arch abi ctxA xeA xWords n m = xentryState arch xWords n m := by
  simp only [xentryStateMem, xentryMem_of_le hn]; rfl

end BeamcProofs.Sim.MachEv
