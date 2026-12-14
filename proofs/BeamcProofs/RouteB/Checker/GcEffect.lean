import BeamcProofs.RouteB.Checker.ExitEffect
import BeamcProofs.RouteB.Checker.MachStepEffect

/-!
# The heap check, the machine side (E2 T6, L1 12-14)

`mach.rs` lowers `HeapCheck { words }` to

```
Lea   s0, [heap + 8·words]
Load  s1, [ctx + CTX_OFF_HEAP_LIMIT]
CmpRR s0, s1
Jcc   Ugt, slow          ; cold stub: GcAlloc row, then back
back:
```

On the **hot path** (`Jcc` not taken) no runtime edge runs and the segment's `Gc` step is the
identity collection (`Relocated.refl`); what the check gives is E2-ROOM: the new heap top fits
below the limit (`heapCheck_hot`). The **cold path** is the stub's `GcAlloc` row (`row_step`).
-/

namespace BeamcProofs.RouteB.Checker.GcEffect

open Aeneas.Std
open BeamcProofs.Sim
open BeamcProofs.RouteB.Checker.MachStepEffect

/-- **T6, the hot path of a heap check**: after `Lea s0, [heap + off]`, `Load s1, [ctx + loff]`,
`CmpRR s0, s1` and a not-taken `Jcc Ugt`, the address `heap + off` is at most the loaded limit
(unsigned); the heap register, `ctx`, the memory and the environment are as before, and the machine
is at the op after the `Jcc`. -/
theorem heapCheck_hot {ops : List beamc_core.mach.MachOp} {m0 m1 m2 m3 m4 : MState}
    {s0 s1 heap ctx : U8} {off loff : I32} {l : U32}
    (h0 : ops[m0.pc]? = some (.Lea s0 heap off)) (st0 : MachStep ops m0 m1)
    (h1 : ops[m1.pc]? = some (.Load s1 ctx loff)) (st1 : MachStep ops m1 m2)
    (h2 : ops[m2.pc]? = some (.CmpRR s0 s1)) (st2 : MachStep ops m2 m3)
    (h3 : ops[m3.pc]? = some (.Jcc .Ugt l)) (st3 : MachStep ops m3 m4)
    (hot : m3.condition .Ugt = some false)
    (s0s1 : s0.val ≠ s1.val) (s0heap : s0.val ≠ heap.val) (s1heap : s1.val ≠ heap.val)
    (s0ctx : s0.val ≠ ctx.val) (s1ctx : s1.val ≠ ctx.val) :
    (m0.addr heap.val off).toNat ≤ (m0.mem.read64 (m0.addr ctx.val loff)).toNat ∧
      m4.regs heap.val = m0.regs heap.val ∧ m4.regs ctx.val = m0.regs ctx.val ∧
      m4.mem = m0.mem ∧ m4.env = m0.env ∧ m4.pc = m0.pc + 4 := by
  obtain rfl := lea_post h0 st0
  obtain rfl := load_post h1 st1
  obtain rfl := cmpRR_post h2 st2
  rcases jcc_post h3 st3 with ⟨taken, -⟩ | ⟨-, rfl⟩
  · rw [hot] at taken; cases taken
  · simp only [MState.condition, MState.adv, MState.setFlags, cmpCond, Option.some.injEq,
      MState.load64, MState.set, MState.addr, Function.update_apply, BitVec.ult] at hot ⊢
    simp only [s0s1, Ne.symm s0s1, s0ctx, Ne.symm s0ctx, s0heap, Ne.symm s0heap, s1heap,
      Ne.symm s1heap, s1ctx, Ne.symm s1ctx, if_false, decide_eq_false_iff_not, Nat.not_lt] at hot ⊢
    refine ⟨hot, ?_⟩
    and_intros
    all_goals first | rfl | trivial | omega | simp_all

/-- **T6, E2-ROOM**: on the hot path the heap top plus the allocation (`off`, sign-extended)
fits below the limit, given that the sum does not wrap (`noWrap`: the walk's heap-bound invariant,
the heap top far below `2^64`). -/
theorem heapCheck_room {ops : List beamc_core.mach.MachOp} {m0 m1 m2 m3 m4 : MState}
    {s0 s1 heap ctx : U8} {off loff : I32} {l : U32}
    (h0 : ops[m0.pc]? = some (.Lea s0 heap off)) (st0 : MachStep ops m0 m1)
    (h1 : ops[m1.pc]? = some (.Load s1 ctx loff)) (st1 : MachStep ops m1 m2)
    (h2 : ops[m2.pc]? = some (.CmpRR s0 s1)) (st2 : MachStep ops m2 m3)
    (h3 : ops[m3.pc]? = some (.Jcc .Ugt l)) (st3 : MachStep ops m3 m4)
    (hot : m3.condition .Ugt = some false)
    (s0s1 : s0.val ≠ s1.val) (s0heap : s0.val ≠ heap.val) (s1heap : s1.val ≠ heap.val)
    (s0ctx : s0.val ≠ ctx.val) (s1ctx : s1.val ≠ ctx.val)
    (noWrap : (m0.regs heap.val).toNat + (off.bv.signExtend 64).toNat < 2 ^ 64) :
    (m4.regs heap.val).toNat + (off.bv.signExtend 64).toNat ≤
      (m4.mem.read64 (m4.regs ctx.val + loff.bv.signExtend 64)).toNat := by
  obtain ⟨le, heapKept, ctxKept, memKept, -⟩ :=
    heapCheck_hot h0 st0 h1 st1 h2 st2 h3 st3 hot s0s1 s0heap s1heap s0ctx s1ctx
  rw [heapKept, ctxKept, memKept]
  simp only [MState.addr, BitVec.toNat_add] at le
  rwa [Nat.mod_eq_of_lt noWrap] at le

/-- `heapCheck_room` as `RoomAfter` of a `MachEv` state whose machine is the hot path's end, the
heap register and the limit word being the check's (`ctxWord .heapLimit` reads `[ctx + loff]`). -/
theorem roomAfter_of {W : Type} {abi : MachEv.Abi} {arch : MachEv.Arch} {s : MachEv.State W}
    {m4 : MState} {heap ctx : U8} {loff : I32} {room : Nat} (hm : s.m = m4)
    (hheap : arch.heapReg = heap.val)
    (hlimit : MachEv.ctxWord abi s .heapLimit = m4.mem.read64 (m4.regs ctx.val + loff.bv.signExtend 64))
    (fits : (m4.regs heap.val).toNat + room ≤
      (m4.mem.read64 (m4.regs ctx.val + loff.bv.signExtend 64)).toNat) :
    SegEnds.RoomAfter abi arch room s := by
  unfold SegEnds.RoomAfter
  rw [hlimit, hm, hheap]
  exact fits

end BeamcProofs.RouteB.Checker.GcEffect
