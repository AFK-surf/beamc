import BeamcProofs.CertCheck.Walk
import BeamcProofs.Sim.MachEv

/-!
# The run's constants from the machine (`EFF-ENV-FIXED`, cut side; LV)

`Walk.Syms` of a compiled function: the symbol and descriptor words are the function's machine
constants (`MachConsts`: what `LeaSym` / `PrimDesc` write, total tables, so no default word), and the
comparison is the runtime's. No uninterpreted operation has a meaning: `check_segment`'s `mach_tree_ok`
refuses a write of an `Opaque` node other than a term comparison (P1), so no accepted step needs one.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.MachSyms

open BeamcCore.CertCheck
open BeamcProofs.Sim
open BeamcProofs.CertCheck.Walk (Syms)

/-- The `u32` with `n`'s low 32 bits: node indices are `u32`, so `n` itself on every node. -/
def ofNat32 (n : Nat) : U32 := ⟨BitVec.ofNat _ n⟩

theorem ofNat32_val (n : U32) : ofNat32 n.val = n := by
  unfold ofNat32
  cases n with
  | mk bv => simp [UScalar.val]

/-- **The run's constants** of a function with machine constants `c`, under the comparison `tc`. -/
def machSyms (c : MachConsts)
    (tc : BeamcProofs.Sim.HeapView → BitVec 64 → BeamcProofs.Sim.Memory → BitVec 64 → BitVec 64 → BitVec 64) : Syms where
  termCmpWord := tc
  opaqueOp := fun _ _ _ => none
  xret := c.syms .XRet
  literal := fun n => c.syms (.Literal (ofNat32 n))
  xentry := fun n => c.syms (.XEntry (ofNat32 n))
  primDesc := fun n => c.prims (ofNat32 n)

/-- The engine's reserved codes are free. -/
theorem opqFree_of_machSyms {c tc} {E : BeamcProofs.SsaSym.W.WEnv} (h : (machSyms c tc).Of E) :
    BeamcProofs.CertCheck.Extend.OpqFree E := by
  intro k a b _
  rw [h.2.1]
  rfl

end BeamcProofs.CertCheck.MachSyms
