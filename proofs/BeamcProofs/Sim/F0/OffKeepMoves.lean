/-
# MACHEV-OFF-IN-MEM on the F0 moves: the covered stores satisfy `LocalWritesKeep`

`Sim/OffKeep.lean` keeps `OffInMem ∧ OffSeparated` across every non-runtime `MachEv` edge whose
writes satisfy `StepWritesKeep`. This file discharges the local-store clause for the stores the
F0 linear checker covers (`Moves.lean` `MoveOk`): a `Store` to a frame slot off SP (`SlotIn`) or
to a `ctx` x register (`XOff`). Both are writable words: the slot lies in the process stack
(`MoveEnv.lo` / `room`), the x register is a real `ctx` word apart from `heap_limit`
(`AbiOk.apart`), and `Separated` / `OffSeparated` keep both away from the `off` words.
-/
import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Sim.OffKeep

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec MachEv

variable {W : Type}

/-- Two `ctx` words at offsets 8 apart (both below `2 ^ 31`) from one base, each not wrapping as a
word, are apart as numbers, whether or not the base addition wraps. -/
private theorem ctx_apart {c : BitVec 64} {o o' : Nat} (ho : o + 8 ≤ 2 ^ 31) (ho' : o' + 8 ≤ 2 ^ 31)
    (h : o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (nw : (c + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64)
    (nw' : (c + BitVec.ofNat 64 o').toNat + 8 ≤ 2 ^ 64) :
    (c + BitVec.ofNat 64 o).toNat + 8 ≤ (c + BitVec.ofNat 64 o').toNat ∨
      (c + BitVec.ofNat 64 o').toNat + 8 ≤ (c + BitVec.ofNat 64 o).toNat := by
  have hc := c.isLt
  have key : ∀ q : Nat, q + 8 ≤ 2 ^ 31 → (c + BitVec.ofNat 64 q).toNat =
      if c.toNat + q < 2 ^ 64 then c.toNat + q else c.toNat + q - 2 ^ 64 := by
    intro q hq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := q) (by omega)]
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [key o ho] at nw ⊢
  rw [key o' ho'] at nw' ⊢
  split_ifs at nw nw' ⊢ <;> omega

/-- **A covered store writes a writable word**: a `MoveOk` `Store` (frame slot off SP or `ctx` x
register) satisfies `WordKeeps`, under the run's `MoveEnv` and the state's `Separated` /
`OffSeparated` / `BinsSeparated`. -/
theorem moveOk_store_wordKeeps {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}
    {lim : Nat} (abiOk : AbiOk abi) (env : MoveEnv arch abi prog s lim)
    (hs : Separated arch abi s) (os : OffSeparated abi prog s) (bsep : BinsSeparated abi s)
    {r b : Std.U8} {off : Std.I32} (ok : MoveOk arch abi prog s.func (.Store r b off)) :
    WordKeeps abi prog s (s.m.addr b.val off) := by
  obtain ⟨-, -, addr⟩ := ok
  unfold MState.addr
  rcases addr with ⟨hb, slot⟩ | ⟨hb, i, hi, ho⟩
  · rw [hb]
    have stackLt := s.stackTop.isLt
    have room := env.room
    have e := slot_toNat (sp := s.m.regs arch.spReg) slot (by omega)
    unfold SlotIn at slot
    exact wordKeeps_stack hs os bsep (by have := env.lo; omega) (by omega)
  · rw [hb, env.ctx, xoff_word abiOk ho]
    have hf : CtxReal abi (.xReg i) := hi
    have hl : CtxReal abi .heapLimit := trivial
    refine wordKeeps_ctx hs os bsep hf ?_
    have ap := abiOk.apart (.xReg i) .heapLimit (by intro h; cases h) hf hl
    exact ctx_apart (abiOk.small _ hf) (abiOk.small _ hl) ap (hs.2.2 _ hf).1 (hs.2.2 _ hl).1

/-- **The local-store clause of `StepWritesKeep` at a covered move**: when the op at the current
pc is a `MoveOk` move, `LocalWritesKeep` holds (a covered move is never `DivRem`). -/
theorem moveOk_localWritesKeep {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}
    {lim : Nat} (abiOk : AbiOk abi) (env : MoveEnv arch abi prog s lim)
    (hs : Separated arch abi s) (os : OffSeparated abi prog s) (bsep : BinsSeparated abi s) {op : mach.MachOp}
    (hop : prog.opAt s.func s.m.pc = some op) (ok : MoveOk arch abi prog s.func op) :
    LocalWritesKeep abi prog s := by
  refine ⟨fun r b off h => ?_, fun rem h _ => ?_⟩
  · rw [hop] at h
    cases h
    exact moveOk_store_wordKeeps abiOk env hs os bsep ok
  · rw [hop] at h
    cases h
    exact absurd ok (by simp [MoveOk])

end BeamcProofs.Sim.F0
