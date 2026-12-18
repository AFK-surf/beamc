/-
# The shift loop as machine ops (`encode_xentry`'s blocks)

`shiftOps` lists the `Load` / `Store` ops `encode_xentry` emits for the shift loop
(`encode/x86_64.rs:1494-1510`, `encode/aarch64.rs:1804-1820`), one block each; folding their
effects (`effOp`) is `shiftRun` (`shiftOps_fold`). The stub lanes (x86-64 / AArch64) run these
blocks (`blocks_run`) and get `XEntryPost` from `xentryPost_of_shift`.
-/
import BeamcProofs.Sim.MachEvXShift
import BeamcProofs.Sim.MachToIsa.Effects

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.MachEv

open beamc_core

/-- The ops of one step `x[i] → x[i - nreg]`, with the registers as `U8`s. -/
def stepOps (c : ShiftCfg) (b s0 s1 : Std.U8) (i : Nat) : List mach.MachOp :=
  (if i < c.xRegs then [.Load s0 b (c.offX i)]
    else [.Load s1 b c.offXE, .Load s0 s1 (c.offE (i - c.xRegs))]) ++
  (if i - c.nreg < c.xRegs then [.Store s0 b (c.offX (i - c.nreg))]
    else [.Load s1 b c.offXE, .Store s0 s1 (c.offE (i - c.nreg - c.xRegs))])

/-- The ops of the first `k` steps. -/
def shiftOps (c : ShiftCfg) (b s0 s1 : Std.U8) (k : Nat) : List mach.MachOp :=
  (List.range k).flatMap (fun t => stepOps c b s0 s1 (c.nreg + t))

theorem stepOps_fold (c : ShiftCfg) {b s0 s1 : Std.U8} (hb : b.val = c.b) (h0 : s0.val = c.s0)
    (h1 : s1.val = c.s1) (i : Nat) (m : MState) :
    (stepOps c b s0 s1 i).foldl (fun m op => effOp op m) m = shiftStep c i m := by
  unfold stepOps shiftStep
  by_cases hi : i < c.xRegs <;> by_cases hj : i - c.nreg < c.xRegs <;>
    simp [hi, hj, List.foldl_append, effOp, hb, h0, h1]

theorem shiftOps_fold (c : ShiftCfg) {b s0 s1 : Std.U8} (hb : b.val = c.b) (h0 : s0.val = c.s0)
    (h1 : s1.val = c.s1) : ∀ k (m : MState),
    (shiftOps c b s0 s1 k).foldl (fun m op => effOp op m) m = shiftRun c k m
  | 0, m => rfl
  | k + 1, m => by
    rw [show shiftOps c b s0 s1 (k + 1) = shiftOps c b s0 s1 k ++ stepOps c b s0 s1 (c.nreg + k) by
      simp [shiftOps, List.range_succ, List.flatMap_append]]
    rw [List.foldl_append, shiftOps_fold c hb h0 h1 k m, stepOps_fold c hb h0 h1]
    simp [shiftRun, List.range_succ, List.foldl_append]

end BeamcProofs.Sim.MachEv
