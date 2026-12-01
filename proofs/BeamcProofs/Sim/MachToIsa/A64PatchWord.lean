/- Byte-level facts about the AArch64 local-branch fixup. -/
import BeamcProofs.Sim.MachToIsa.A64EmitBranch
import BeamcProofs.Sim.MachToIsa.ByteLayout

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64

/-- In-place replacement of a branch word as in the encoder's second pass. -/
def a64PatchedWord (c : Option mach.Cond) (d : BitVec 32) : BitVec 32 :=
  match c with
  | none => (a64Placeholder none &&& 0xFC000000#32) ||| (d &&& 0x03FFFFFF#32)
  | some cc => (a64Placeholder (some cc) &&& 0xFF00001F#32) ||| ((d &&& 0x0007FFFF#32) <<< 5)

private theorem decode_b_word (w : BitVec 32) (hw : w &&& 0xFC000000#32 = 0x14000000#32) :
    decodeA64 w = some (.branch false (w.extractLsb' 0 26)) := by
  rw [decode_fixed (M := 0xFC000000#32) (P := 0x14000000#32)
    (fun w hM => by unfold decodeA64; decode_with hM; rfl) hw]
  have : w.getLsbD 31 = false := by
    have := congrArg (fun x : BitVec 32 => x.getLsbD 31) hw
    simpa using this
  rw [this]

private theorem decode_bcond_word (w : BitVec 32) (hw : w &&& 0xFF000010#32 = 0x54000000#32) :
    decodeA64 w = some (.bcond (w.extractLsb' 0 4) (w.extractLsb' 5 19)) := by
  rw [decode_fixed (M := 0xFF000010#32) (P := 0x54000000#32)
    (fun w hM => by unfold decodeA64; decode_with hM; rfl) hw]

theorem decode_patched_b (d : BitVec 32) :
    decodeA64 (a64PatchedWord none d) = some (.branch false (d.setWidth 26)) := by
  rw [decode_b_word _ (by simp only [a64PatchedWord, a64Placeholder]; bitblast)]
  congr 2
  simp only [a64PatchedWord, a64Placeholder]
  bitblast

theorem decode_patched_bcond (c : mach.Cond) (d : BitVec 32) :
    decodeA64 (a64PatchedWord (some c) d) = some (.bcond (condBits c) (d.setWidth 19)) := by
  rw [decode_bcond_word _ (by simp only [a64PatchedWord, a64Placeholder]; bitblast)]
  simp only [a64PatchedWord, a64Placeholder, Option.some.injEq, Inst.bcond.injEq]
  exact ⟨by bitblast, by bitblast⟩

/-- Byte image at an address, expressed using indexed reads. -/
theorem codeAt_single_bytes {code p w} (h : CodeAt code p [w]) :
    p + 4 ≤ code.length ∧ ∀ n, n < 4 → code[p + n]? = some (Patch.byteOf w n) := by
  have h' : BytesAt code p (le32 w) := h
  obtain ⟨hlen, hb⟩ := h'.indexed
  refine ⟨hlen, fun n hn => (hb n hn).trans (le32_get w n hn)⟩

/-- The patch overwrites four bytes, preserving the buffer length and all other offsets. -/
theorem a64_patch (e : encode.aarch64.A64Emitter) (pos : Std.U32) (w : Std.U32)
    (h : pos.val + 4 ≤ e.buf.val.length) :
    ∃ e', e.patch pos w = ok e' ∧ e'.buf.val.length = e.buf.val.length ∧
      ∀ j, e'.buf.val[j]? = if pos.val ≤ j ∧ j < pos.val + 4
        then some (Patch.byteOf w.bv (j - pos.val)) else e.buf.val[j]? := by
  let p := UScalar.cast .Usize pos
  have vp : p.val = pos.val := U32.cast_Usize_val_eq _
  have hp : p.val + 4 ≤ e.buf.slice.length := by rw [vp]; exact h
  obtain ⟨b, hb, hlen, hread⟩ := Patch.patch_u32_spec e.buf.slice p w hp
  refine ⟨{ buf := { slice := b } }, ?_, hlen, ?_⟩
  · unfold encode.aarch64.A64Emitter.patch
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok]
    change (encode.patch_u32 e.buf.slice p w >>= fun s =>
      ok ({ buf := { slice := s } } : encode.aarch64.A64Emitter)) = _
    exact (congrArg (fun r => Aeneas.Std.bind r (fun s =>
      ok ({ buf := { slice := s } } : encode.aarch64.A64Emitter))) hb).trans (bind_ok b _)
  · intro j
    change b.val[j]? = _
    rw [hread]
    simp only [vp]
    rfl

theorem a64_read (e : encode.aarch64.A64Emitter) (pos : Std.U32) (w : BitVec 32)
    (h : CodeAt e.buf.val pos.val [w]) : e.read pos = ok ⟨w⟩ := by
  obtain ⟨hlen, hbytes⟩ := codeAt_single_bytes h
  unfold encode.aarch64.A64Emitter.read
  simp only [lift, bind_ok]
  apply Patch.read_u32_spec
  · simpa only [U32.cast_Usize_val_eq, alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.val, Slice.from_val] using hlen
  · simpa only [U32.cast_Usize_val_eq, alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.val, Slice.from_val] using hbytes

theorem codeAt_single_of_bytes {code p w} (hlen : p + 4 ≤ code.length)
    (hb : ∀ n, n < 4 → code[p + n]? = some (Patch.byteOf w n)) : CodeAt code p [w] := by
  show BytesAt code p (le32 w)
  apply BytesAt.of_indexed hlen
  intro n hn
  rw [hb n hn, le32_get _ _ hn]

end BeamcProofs.Sim
