/- Reconstructing little-endian words from decoded bytes. -/
import BeamcProofs.EncodeX86

namespace BeamcProofs.X86

theorem le32val_le32 (w : BitVec 32) :
    le32val (w.setWidth 8) ((w >>> 8).setWidth 8) ((w >>> 16).setWidth 8)
      ((w >>> 24).setWidth 8) = w := by
  unfold le32val
  rw [BitVec.setWidth_eq_extractLsb' (x := w) (by decide : 8 ≤ 32)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat' rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

end BeamcProofs.X86
