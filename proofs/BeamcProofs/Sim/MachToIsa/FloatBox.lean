/- Float object allocation and the tag/header checks before payload reload. -/
import BeamcProofs.Abi
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

open Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core

/-- The precise tag/header checks used by `sel_float_unbox`. A failed check
selects the runtime primitive; its exception transfer is a runtime boundary. -/
def unboxFloat (mem : Memory) (term : BitVec 64) : Option (BitVec 64) :=
  if term &&& abi.TAG_PRIMARY_MASK.bv = abi.TAG_PRIMARY_BOXED.bv then
    let base := term - abi.TAG_PRIMARY_BOXED.bv
    if mem.read64 base &&& abi.HDR_SUBTAG_MASK.bv = 24#64 then some (mem.read64 (base + 8)) else none
  else none

/-- Floating box allocation stores the raw binary64 payload, writes its
one-word header, and hands back the tagged pointer. -/
def boxFloat (mem : Memory) (heap bits : BitVec 64) : Memory × BitVec 64 × BitVec 64 :=
  ((mem.write64 (heap + 8) bits).write64 heap 88, heap + abi.TAG_PRIMARY_BOXED.bv, heap + 16)

theorem float_header : abi.HDR_FLOAT = ok 24#u64 ∧ abi.make_header 24#u64 1#u64 = ok 88#u64 := by
  constructor
  · simp (disch := decide) only [abi.HDR_FLOAT, BeamcProofs.ushl_lit]
    rfl
  · simp (disch := decide) only [abi.make_header, abi.HDR_ARITY_SHIFT, abi.HDR_SUBTAG_MASK,
      abi.TAG_PRIMARY_HEADER, BeamcProofs.ushl_u_ok, lift, bind_ok]
    rfl

theorem unbox_bad_primary (mem : Memory) (term : BitVec 64)
    (bad : term &&& abi.TAG_PRIMARY_MASK.bv ≠ abi.TAG_PRIMARY_BOXED.bv) :
    unboxFloat mem term = none := by simp [unboxFloat, bad]

theorem unbox_bad_header (mem : Memory) (term : BitVec 64)
    (tag : term &&& abi.TAG_PRIMARY_MASK.bv = abi.TAG_PRIMARY_BOXED.bv)
    (bad : mem.read64 (term - abi.TAG_PRIMARY_BOXED.bv) &&& abi.HDR_SUBTAG_MASK.bv ≠ 24#64) :
    unboxFloat mem term = none := by simp only [unboxFloat, tag, ite_true, ite_eq_right bad]

private theorem Memory.read64_write64_next (mem : Memory) (base header : BitVec 64) :
    (mem.write64 base header).read64 (base + 8) = mem.read64 (base + 8) := by
  have different (i j : Nat) (hi : i < 8) (hj : j < 8) :
      base + 8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro eq
    rw [add_assoc, add_left_cancel_iff] at eq
    have values := congrArg BitVec.toNat eq
    norm_num [BitVec.toNat_add, BitVec.toNat_ofNat] at values
    omega
  have keep (i : Nat) (hi : i < 8) :
      (mem.write64 base header) (base + 8 + BitVec.ofNat 64 i) = mem (base + 8 + BitVec.ofNat 64 i) := by
    simp only [Memory.write64, List.range_succ, List.range_zero, List.foldl_append, List.foldl_nil,
      List.foldl_cons, Function.update_of_ne (different i 0 hi (by decide)),
      Function.update_of_ne (different i 1 hi (by decide)), Function.update_of_ne (different i 2 hi (by decide)),
      Function.update_of_ne (different i 3 hi (by decide)), Function.update_of_ne (different i 4 hi (by decide)),
      Function.update_of_ne (different i 5 hi (by decide)), Function.update_of_ne (different i 6 hi (by decide)),
      Function.update_of_ne (different i 7 hi (by decide))]
  have first : (mem.write64 base header) (base + 8) = mem (base + 8) := by
    have atZero := keep 0 (by decide)
    change (mem.write64 base header) (base + 8 + 0) = mem (base + 8 + 0) at atZero
    simpa only [add_zero] using atZero
  have b1 : (mem.write64 base header) (base + 8 + 1) = mem (base + 8 + 1) := keep 1 (by decide)
  have b2 : (mem.write64 base header) (base + 8 + 2) = mem (base + 8 + 2) := keep 2 (by decide)
  have b3 : (mem.write64 base header) (base + 8 + 3) = mem (base + 8 + 3) := keep 3 (by decide)
  have b4 : (mem.write64 base header) (base + 8 + 4) = mem (base + 8 + 4) := keep 4 (by decide)
  have b5 : (mem.write64 base header) (base + 8 + 5) = mem (base + 8 + 5) := keep 5 (by decide)
  have b6 : (mem.write64 base header) (base + 8 + 6) = mem (base + 8 + 6) := keep 6 (by decide)
  have b7 : (mem.write64 base header) (base + 8 + 7) = mem (base + 8 + 7) := keep 7 (by decide)
  simp only [Memory.read64, first, b1, b2, b3, b4, b5, b6, b7]

/-- Both backends' word-level stores and reload preserve the payload bits,
with the primary tag derived from four-byte heap alignment. -/
theorem box_unbox_float (mem : Memory) (heap bits : BitVec 64)
    (aligned : heap &&& abi.TAG_PRIMARY_MASK.bv = 0) :
    unboxFloat (boxFloat mem heap bits).1 (boxFloat mem heap bits).2.1 = some bits := by
  have tag : (heap + abi.TAG_PRIMARY_BOXED.bv) &&& abi.TAG_PRIMARY_MASK.bv = abi.TAG_PRIMARY_BOXED.bv := by
    apply BitVec.eq_of_toNat_eq
    have h := congrArg BitVec.toNat aligned
    simp only [abi.TAG_PRIMARY_MASK, abi.TAG_PRIMARY_BOXED, U64.bv_toNat] at h ⊢
    change (heap.toNat &&& 3) = 0 at h
    change ((heap + 2).toNat &&& 3) = 2
    rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h ⊢
    norm_num [BitVec.toNat_add]
    omega
  simp only [unboxFloat, boxFloat, tag, ite_true, add_sub_cancel_right,
    Memory.read64_write64_same, Memory.read64_write64_next]
  simp [abi.HDR_SUBTAG_MASK]

end BeamcProofs.Sim
