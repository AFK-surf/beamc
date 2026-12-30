/-
Ties the hand-written term encoding of `Spec/Value.lean` (pure Lean, no Aeneas) to the
extracted `beamc_core::abi` constants and encoders (`BeamcCore/Abi`). `Spec/Value.lean` stays
dependency-free so the spec files check in seconds; this file is the mechanical guard against the
two drifting apart: if `abi.rs` changes a tag, shift, header subtag, well-known atom or exception
code and the Abi slice is re-extracted, a theorem here stops building.

What it covers, item by item (`Spec/Value.lean` name → `beamc_core::abi` item):
* immediates: `encodeSmall` ↔ `encode_small` (and `fixMin` / `fixMax` ↔ its range),
  `encodeAtom` ↔ `encode_atom`, `encodePid` ↔ `IMMED2_SHIFT` / `TAG_PID` (the encoder,
  `Eterm::from_pid`, lives in `beamrt` and is `(id << IMMED2_SHIFT) | TAG_PID`), `termNil` ↔
  `TERM_NIL`, `termTheNonValue` ↔ `TERM_THE_NON_VALUE`;
* boxed: `makeHeader` ↔ `make_header` below arity `2 ^ 58`, `hdrTuple` … `hdrMap` ↔ `HDR_*`,
  the list / boxed pointer tags of `RefinesVal.cons` / `.tuple` ↔ `TAG_PRIMARY_LIST` /
  `TAG_PRIMARY_BOXED`;
* `atomFalse` … `atomCaseClause` ↔ `ATOM_*`, `ExcClass.code` ↔ `EXC_*`.
-/
import BeamcProofs.Abi
import BeamcProofs.Spec.Value

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Spec

open beamc_core

/-- Immediate tags, shifts and the well-known words. -/
theorem value_immediates_match_abi :
    abi.SMALL_SHIFT.val = 4 ∧ abi.TAG_SMALL.val = 15 ∧
    abi.IMMED2_SHIFT.val = 6 ∧ abi.TAG_ATOM.val = 0x0B ∧ abi.TAG_PID.val = 0x3 ∧
    termNil.toNat = abi.TERM_NIL.val ∧ termTheNonValue.toNat = abi.TERM_THE_NON_VALUE.val ∧
    abi.TAG_PRIMARY_LIST.val = 1 ∧ abi.TAG_PRIMARY_BOXED.val = 2 ∧
    abi.HDR_ARITY_SHIFT.val = 6 := by
  simp only [abi.SMALL_SHIFT, abi.TAG_SMALL, abi.IMMED2_SHIFT, abi.TAG_ATOM, abi.TAG_PID,
    abi.TERM_NIL, abi.TERM_THE_NON_VALUE, abi.TAG_PRIMARY_LIST, abi.TAG_PRIMARY_BOXED,
    abi.HDR_ARITY_SHIFT, termNil, termTheNonValue]
  decide

/-- `encodePid n = (n << IMMED2_SHIFT) | TAG_PID`, read off the extracted constants. -/
theorem encodePid_eq_abi (n : Nat) :
    encodePid n = UInt64.ofNat (n * 2 ^ abi.IMMED2_SHIFT.val + abi.TAG_PID.val) := by
  have h1 : abi.IMMED2_SHIFT.val = 6 := value_immediates_match_abi.2.2.1
  have h2 : abi.TAG_PID.val = 3 := value_immediates_match_abi.2.2.2.2.1
  rw [h1, h2]
  rfl

/-- `encodeAtom` is `abi::encode_atom`. -/
theorem encodeAtom_eq_abi (id : Std.U32) :
    ∃ t, abi.encode_atom id = ok t ∧ (encodeAtom id.val).toNat = t.val := by
  obtain ⟨t, e, -, hv, -⟩ := BeamcProofs.Abi.encode_atom_spec id
  refine ⟨t, e, ?_⟩
  rw [encodeAtom_toNat _ (by scalar_tac), hv]

/-- `abi::encode_small` unfolded (the same computation as `BeamcProofs.Abi`'s private prefix
lemma, repeated here so this guard does not touch the widely imported `Abi.lean`). -/
private theorem encode_small_unfold (v : Std.I64) :
    abi.encode_small v =
      if v < (-576460752303423488)#i64 then ok none
      else if v > 576460752303423487#i64 then ok none
      else ok (some ⟨(v.bv.signExtend 64 <<< 4) ||| 15#64⟩) := by
  have e1 : (1#i64 <<< 59#i32 : Result Std.I64) = ok 576460752303423488#i64 := rfl
  have e2 : (-. (576460752303423488#i64) : Result Std.I64) = ok (-576460752303423488)#i64 := rfl
  have e3 : (576460752303423488#i64 - 1#i64 : Result Std.I64) = ok 576460752303423487#i64 := rfl
  unfold abi.encode_small
  simp (disch := decide) only [e1, e2, e3, bind_ok, abi.SMALL_SHIFT, abi.TAG_SMALL, ushl_u_ok,
    lift]
  rfl

/-- `encodeSmall` is `abi::encode_small` on its range, and the ranges agree. -/
theorem encodeSmall_eq_abi (v : Std.I64) (h : IsFixnum v.val) :
    ∃ t, abi.encode_small v = ok (some t) ∧ (encodeSmall v.val).toNat = t.val := by
  have hvb : v.val = v.bv.toInt := rfl
  have lo : ¬ v < (-576460752303423488)#i64 := by
    intro c
    have : v.val < -576460752303423488 := c
    have := h.1; simp only [fixMin] at this; omega
  have hi : ¬ v > 576460752303423487#i64 := by
    intro c
    have : 576460752303423487 < v.val := c
    have := h.2; simp only [fixMax] at this; omega
  rw [encode_small_unfold]
  simp only [lo, hi, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  show _ = ((v.bv.signExtend 64 <<< 4) ||| 15#64).toNat
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.signExtend_eq, Nat.shiftLeft_eq]
  have e : (v.bv.toNat * 2 ^ 4) % 2 ^ 64 = 2 ^ 4 * ((v.bv.toNat * 16 % 2 ^ 64) / 16) := by omega
  rw [e, ← Nat.two_pow_add_eq_or_of_lt (by decide : (15#64).toNat < 2 ^ 4)]
  simp only [BitVec.toNat_ofNat]
  unfold encodeSmall UInt64.ofInt
  rw [hvb, UInt64.toNat_ofNat', BitVec.toInt_eq_toNat_cond]
  have := v.bv.isLt
  split <;> omega

/-- The header subtags `RefinesVal` uses are the extracted `HDR_*`. -/
theorem value_headers_match_abi :
    abi.HDR_TUPLE = ok ⟨BitVec.ofNat 64 hdrTuple⟩ ∧
    abi.HDR_BIGNUM_POS = ok ⟨BitVec.ofNat 64 hdrBignumPos⟩ ∧
    abi.HDR_BIGNUM_NEG = ok ⟨BitVec.ofNat 64 hdrBignumNeg⟩ ∧
    abi.HDR_FUN = ok ⟨BitVec.ofNat 64 hdrFun⟩ ∧
    abi.HDR_FLOAT = ok ⟨BitVec.ofNat 64 hdrFloat⟩ ∧
    abi.HDR_HEAP_BIN = ok ⟨BitVec.ofNat 64 hdrHeapBin⟩ ∧
    abi.HDR_MAP = ok ⟨BitVec.ofNat 64 hdrMap⟩ := by
  simp only [abi.HDR_TUPLE, abi.HDR_BIGNUM_POS, abi.HDR_BIGNUM_NEG, abi.HDR_FUN, abi.HDR_FLOAT,
    abi.HDR_HEAP_BIN, abi.HDR_MAP, hdrTuple, hdrBignumPos, hdrBignumNeg, hdrFun, hdrFloat,
    hdrHeapBin, hdrMap]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The local-reference header subtag `EntityAt.ref2` / `ref4` use is the extracted `HDR_REF`. -/
theorem ref_header_matches_abi : abi.HDR_REF = ok ⟨BitVec.ofNat 64 hdrRef⟩ := by
  simp only [abi.HDR_REF, hdrRef]
  rfl

/-- The header subtags of the other identities `FullRepr.entity` reads (resources, external pids,
ports and references) are the extracted `HDR_RESOURCE_BIN` / `HDR_EXT_PID` / `HDR_EXT_PORT` /
`HDR_EXT_REF`. -/
theorem entity_headers_match_abi :
    abi.HDR_RESOURCE_BIN = ok ⟨BitVec.ofNat 64 hdrResourceBin⟩ ∧
    abi.HDR_EXT_PID = ok ⟨BitVec.ofNat 64 hdrExtPid⟩ ∧
    abi.HDR_EXT_PORT = ok ⟨BitVec.ofNat 64 hdrExtPort⟩ ∧
    abi.HDR_EXT_REF = ok ⟨BitVec.ofNat 64 hdrExtRef⟩ := by
  simp only [abi.HDR_RESOURCE_BIN, abi.HDR_EXT_PID, abi.HDR_EXT_PORT, abi.HDR_EXT_REF,
    hdrResourceBin, hdrExtPid, hdrExtPort, hdrExtRef]
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- `encodePort n = (n << IMMED2_SHIFT) | TAG_PORT` (`Eterm::from_port`): the port tag `FullRepr.port`
uses is the extracted `TAG_PORT`. -/
theorem port_tag_matches_abi : abi.TAG_PORT.val = 0x7 := by
  simp only [abi.TAG_PORT]
  decide

/-- The export-fun header subtag `FullRepr.exportFun` uses is the extracted `HDR_EXPORT`. -/
theorem export_header_matches_abi : abi.HDR_EXPORT = ok ⟨BitVec.ofNat 64 hdrExport⟩ := by
  simp only [abi.HDR_EXPORT, hdrExport]
  rfl

/-- The binary header subtags `FullRepr` uses (`binary`, `subBinary`) are the extracted
`HDR_REFC_BIN` / `HDR_HEAP_BIN` / `HDR_SUB_BIN`. -/
theorem binary_headers_match_abi :
    abi.HDR_REFC_BIN = ok ⟨BitVec.ofNat 64 hdrRefcBin⟩ ∧
    abi.HDR_HEAP_BIN = ok ⟨BitVec.ofNat 64 hdrHeapBin⟩ ∧
    abi.HDR_SUB_BIN = ok ⟨BitVec.ofNat 64 hdrSubBin⟩ := by
  simp only [abi.HDR_REFC_BIN, abi.HDR_HEAP_BIN, abi.HDR_SUB_BIN, hdrRefcBin, hdrHeapBin,
    hdrSubBin]
  refine ⟨rfl, rfl, rfl⟩

/-- `makeHeader` is `abi::make_header` for every `HDR_*` subtag (`k << 2`, `k < 16`) and every
arity the refinement admits. -/
theorem makeHeader_eq_abi (k : Nat) (hk : k < 16) (arity : Std.U64) (ha : arity.val < 2 ^ 58) :
    ∃ h, abi.make_header ⟨BitVec.ofNat 64 (k * 4)⟩ arity = ok h ∧
      (makeHeader (k * 4) arity.val).toNat = h.val := by
  obtain ⟨h, e, -, hs, ha'⟩ := BeamcProofs.Abi.make_header_spec ⟨BitVec.ofNat 64 (k * 4)⟩ arity ha
  have sv : (⟨BitVec.ofNat 64 (k * 4)⟩ : Std.U64).val = k * 4 := by
    show (BitVec.ofNat 64 (k * 4)).toNat = _
    rw [BitVec.toNat_ofNat]
    omega
  rw [sv] at hs
  refine ⟨h, e, ?_⟩
  rw [makeHeader_toNat _ _ (by omega) ha]
  omega

/-- Well-known atoms and exception codes. -/
theorem value_atoms_exc_match_abi :
    atomFalse = abi.ATOM_FALSE.val ∧ atomTrue = abi.ATOM_TRUE.val ∧
    atomBadarg = abi.ATOM_BADARG.val ∧ atomBadarith = abi.ATOM_BADARITH.val ∧
    atomBadmatch = abi.ATOM_BADMATCH.val ∧
    atomFunctionClause = abi.ATOM_FUNCTION_CLAUSE.val ∧
    atomCaseClause = abi.ATOM_CASE_CLAUSE.val ∧
    ExcClass.throw.code = abi.EXC_THROW.val ∧ ExcClass.error.code = abi.EXC_ERROR.val ∧
    ExcClass.exit.code = abi.EXC_EXIT.val := by
  simp only [abi.ATOM_FALSE, abi.ATOM_TRUE, abi.ATOM_BADARG, abi.ATOM_BADARITH,
    abi.ATOM_BADMATCH, abi.ATOM_FUNCTION_CLAUSE, abi.ATOM_CASE_CLAUSE, abi.EXC_THROW,
    abi.EXC_ERROR, abi.EXC_EXIT, atomFalse, atomTrue, atomBadarg, atomBadarith, atomBadmatch,
    atomFunctionClause, atomCaseClause, ExcClass.code]
  decide

end BeamcProofs.Spec
