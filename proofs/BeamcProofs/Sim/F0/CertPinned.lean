/-
# `PINNED-SAFE` from the checker's reason 62

`check_func_cert`'s local check 62 (`pinned_safe_ok`, mirrored by `pinnedSafeB`) says of every op
of a function: it is not a `DivRem` / `FloatNeg` (`writesConfig`), and the register it writes
(`localDst`) is not pinned. This file turns that into the semantic fact `PinnedSafe` of
`Top/NativeFrameDepth.lean` states: **a local step (`MachStep`) keeps every pinned register**.

`MachStep` writes a register only through `MState.set` of the op's own destination (`localDst`);
`DivRem` and `FloatNeg` are the only steps that also write other registers (the quotient /
remainder pair, the sign-mask scratch), and 62 excludes them. Every other step keeps all
registers but `localDst`.
-/
import BeamcProofs.Sim.F0.CertLocal

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertCheck

open beamc_core
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 MachEv MachRel

/-! ## Register effects of the `MState` updates -/

theorem MState.set_regs_ne (m : MState) {d r : Nat} (v : BitVec 64) (h : r ≠ d) :
    (m.set d v).regs r = m.regs r := by
  simp only [MState.set, Function.update_apply, if_neg h]

theorem MState.alu_regs (m : MState) (op : mach.AluOp) (d : Nat) (a b : BitVec 64) :
    (m.alu op d a b).regs = (m.set d (aluVal op a b)).regs := by
  cases op <;> simp only [MState.alu] <;> (try split) <;> rfl

theorem MState.shift_regs (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) :
    (m.shift op d n amt).regs = (m.set d (shiftVal op (m.regs n) (amt.val % 64))).regs := by
  simp only [MState.shift]; split <;> rfl

/-- **A local step whose op passes 62 keeps every register the op does not name as its
destination**, in particular every pinned one. -/
theorem machStep_keeps {ops : List mach.MachOp} {P : List Nat}
    (ok : ∀ (k : Nat) op, ops[k]? = some op →
      writesConfig op = false ∧ ∀ d, localDst op = some d → d ∉ P)
    {m m' : MState} (st : MachStep ops m m') : ∀ r ∈ P, m'.regs r = m.regs r := by
  intro r hr
  -- The destination of the op at `pc` is not `r`.
  have ne : ∀ op d, ops[m.pc]? = some op → localDst op = some d → r ≠ d := by
    intro op d hop hd e
    exact (ok _ _ hop).2 d hd (e ▸ hr)
  have noCfg : ∀ op, ops[m.pc]? = some op → writesConfig op = false := fun op hop =>
    (ok _ _ hop).1
  cases st with
  | label _ => rfl
  | movRR hop _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | movFF hop _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | movFG hop _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | movGF hop _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | movRI hop _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | load hop _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | store _ _ _ => rfl
  | loadF hop _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | storeF _ _ _ => rfl
  | lea hop _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | aluRR hop _ _ =>
    show (MState.alu _ _ _ _ _).regs r = _
    rw [MState.alu_regs]; exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | aluRI hop _ =>
    show (MState.alu _ _ _ _ _).regs r = _
    rw [MState.alu_regs]; exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | mulOvf hop _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | shift hop _ =>
    show (MState.shift _ _ _ _ _).regs r = _
    rw [MState.shift_regs]; exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | bswap hop _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | rorRI hop _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | loadIdx hop _ _ _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | floatNeg hop _ _ _ => exact absurd (noCfg _ hop) (by simp [writesConfig])
  | divRem hop _ => exact absurd (noCfg _ hop) (by simp [writesConfig])
  | leaSym hop _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | primDesc hop _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | floatCmp _ _ _ => rfl
  | floatBin hop _ _ _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | floatSqrt hop _ _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | intToFloat hop _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | floatToInt hop _ _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | cmpRR _ _ _ => rfl
  | cmpRI _ _ => rfl
  | setCC hop _ _ => exact MState.set_regs_ne _ _ (ne _ _ hop rfl)
  | jmp _ _ => rfl
  | jccTaken _ _ _ => rfl
  | jccNot _ _ => rfl

/-- 62 on a function's ops: every local step of it keeps the pinned registers of `fx.arch`. -/
theorem machStep_keeps_pinned {fx : Fx} (h : pinnedSafeB fx = true)
    {m m' : MState} (st : MachStep fx.ops m m') : ∀ r ∈ pinned fx.arch, m'.regs r = m.regs r :=
  machStep_keeps (fun _ _ hk => pinnedSafe_at h hk) st

/-- The cert's pinned set on x86-64 is `Top`'s `pinnedX86` (`rsp`, `r13`, `r15`). -/
theorem pinned_x86_iff (r : Nat) : r ∈ pinned Arch.x86 ↔ r ∈ [4, 13, 15] := by
  simp only [pinned, Arch.x86, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    Option.toList]
  omega

/-- On AArch64 it is `pinnedA64` (`x26`, `x28`, `x30`, `sp`). -/
theorem pinned_a64_iff (r : Nat) : r ∈ pinned Arch.a64 ↔ r ∈ [26, 28, 30, 31] := by
  simp only [pinned, Arch.a64, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    Option.toList]
  omega

/-- **`PINNED-SAFE` on x86-64** in the shape of `Top`'s `PinnedSafe pinnedX86 prog` (stated
literally here: `Top/NativeFrameDepth.lean` sits above this file): when every function of the
program has a checked `Fx` on x86-64 passing 62, every local step of every function keeps
`rsp`, `r13` and `r15`. -/
theorem pinnedSafe_x86 {prog : Prog}
    (checked : ∀ (f : Nat) ops, prog.funcs[f]? = some ops →
      ∃ fx : Fx, fx.ops = ops ∧ fx.arch = Arch.x86 ∧ pinnedSafeB fx = true) :
    ∀ (f : Nat) ops (m m' : MState), prog.funcs[f]? = some ops → MachStep ops m m' →
      ∀ r ∈ [4, 13, 15], m'.regs r = m.regs r := by
  intro f ops m m' fn st r hr
  obtain ⟨fx, hops, harch, h⟩ := checked f ops fn
  subst hops
  exact machStep_keeps_pinned h st r (by rw [harch, pinned_x86_iff]; exact hr)

/-- The same on AArch64 (`Top`'s `pinnedA64`: `x26`, `x28`, `x30`, `sp`). -/
theorem pinnedSafe_a64 {prog : Prog}
    (checked : ∀ (f : Nat) ops, prog.funcs[f]? = some ops →
      ∃ fx : Fx, fx.ops = ops ∧ fx.arch = Arch.a64 ∧ pinnedSafeB fx = true) :
    ∀ (f : Nat) ops (m m' : MState), prog.funcs[f]? = some ops → MachStep ops m m' →
      ∀ r ∈ [26, 28, 30, 31], m'.regs r = m.regs r := by
  intro f ops m m' fn st r hr
  obtain ⟨fx, hops, harch, h⟩ := checked f ops fn
  subst hops
  exact machStep_keeps_pinned h st r (by rw [harch, pinned_a64_iff]; exact hr)

end BeamcProofs.Sim.F0.CertCheck
