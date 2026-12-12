/-
**Word offsets of `FullRepr` against the extracted layout constants.** `FullRepr` (`Sim/FullRepr.lean`)
writes the word offsets of boxed objects as numerals (`p + 8`, `p + 16`, `p + 24`); the headers are
tied to the extracted `abi.HDR_*` by `binary_headers_match_abi` (`Spec/ValueAbi.lean`). This file ties
the offsets and the map meta encoding to `beamc_core::abi_names::term_layout` (`term_layout.rs`), the
single source of truth the selector and beamrt share. Word index `i` of an object at `p` is the
address `p + 8 * i`.
-/
import BeamcProofs.Sim.FullRepr
import BeamcCore.Mach.Funs

namespace BeamcProofs.Sim

open Aeneas Aeneas.Std
open BeamcCore.Mach

/-- The binary offsets `FullRepr` uses:
* sub-binary `[hdr][size][offset][orig]`: size at `p + 8`, offset at `p + 16`, orig at `p + 24`
  (`SUB_BIN_SIZE = 1`, `SUB_BIN_OFFSET = 2`, `SUB_BIN_ORIG = 3`);
* heap binary `[hdr][bit size][data..]`: data from `p + 16` (`HEAP_BIN_DATA = 2`);
* ProcBin `[hdr][byte size][RcBinary address]`: the address at `p + 16` (`REFC_BIN_BLOB = 2`). -/
theorem binary_offsets_match_abi :
    abi_names.term_layout.SUB_BIN_SIZE.val = 1 ∧ abi_names.term_layout.SUB_BIN_OFFSET.val = 2 ∧
      abi_names.term_layout.SUB_BIN_ORIG.val = 3 ∧ abi_names.term_layout.HEAP_BIN_DATA.val = 2 ∧
      abi_names.term_layout.REFC_BIN_BLOB.val = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [abi_names.term_layout.SUB_BIN_SIZE, abi_names.term_layout.SUB_BIN_OFFSET,
      abi_names.term_layout.SUB_BIN_ORIG, abi_names.term_layout.HEAP_BIN_DATA,
      abi_names.term_layout.REFC_BIN_BLOB] <;> rfl

/-- The map layout `FullRepr.flat` / `FullRepr.hamt` use: the meta word at `p + 8`
(`MAP_META = 1`), `mapMeta x kind = encodeSmall (x * 4 + kind)` with `4 = 2 ^ MAP_KIND_SHIFT`, kind
`0` a flatmap (`MAP_KIND_FLAT`) and kind `2` a HAMT root (`MAP_KIND_ROOT`). -/
theorem map_layout_match_abi :
    abi_names.term_layout.MAP_META.val = 1 ∧ 2 ^ abi_names.term_layout.MAP_KIND_SHIFT.val = 4 ∧
      abi_names.term_layout.MAP_KIND_FLAT.val = 0 ∧ abi_names.term_layout.MAP_KIND_ROOT.val = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [abi_names.term_layout.MAP_META, abi_names.term_layout.MAP_KIND_SHIFT,
      abi_names.term_layout.MAP_KIND_FLAT, abi_names.term_layout.MAP_KIND_ROOT] <;>
    rfl

end BeamcProofs.Sim
