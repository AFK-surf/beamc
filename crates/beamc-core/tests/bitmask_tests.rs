//! Logical-immediate encoder vs. the straight-line Arm `DecodeBitMasks` model.
use beamc_core::encode::aarch64::{decode_bitmask, encode_bitmask};

/// The pre-validation search (Phase 1 `encode_bitmask`), kept verbatim as the reference.
fn reference_encode(imm: u64) -> Option<u32> {
    fn is_mask(y: u64) -> bool {
        y != 0 && (y.wrapping_add(1) & y) == 0
    }
    fn is_shifted_mask(x: u64) -> bool {
        x != 0 && is_mask((x.wrapping_sub(1)) | x)
    }
    if imm == 0 || imm == u64::MAX {
        return None;
    }
    let mut size: u32 = 64;
    while size > 2 {
        let half = size / 2;
        let mask = (1u64 << half) - 1;
        if (imm & mask) != ((imm >> half) & mask) {
            break;
        }
        size = half;
    }
    let mask: u64 = if size == 64 { u64::MAX } else { (1u64 << size) - 1 };
    let mut elt = imm & mask;
    let (i, ones);
    if is_shifted_mask(elt) {
        i = elt.trailing_zeros();
        ones = (elt >> i).trailing_ones();
    } else {
        elt |= !mask;
        if !is_shifted_mask(!elt) {
            return None;
        }
        let lead = elt.leading_ones();
        i = 64 - lead;
        ones = lead + elt.trailing_ones() - (64 - size);
    }
    let immr = (size - i) & (size - 1);
    let nimms = ((!(size - 1)) << 1) | (ones - 1);
    let n = ((nimms >> 6) & 1) ^ 1;
    Some((n << 12) | (immr << 6) | (nimms & 0x3F))
}

/// On every logical immediate (all values denoted by a non-reserved encoding) the validated
/// encoder returns exactly what the reference search returns, and it decodes back.
#[test]
fn encode_matches_reference_on_all_logical_immediates() {
    let mut values = Vec::new();
    for bm in 0u32..(1 << 13) {
        if let Some(v) = decode_bitmask(bm) {
            values.push(v);
        }
    }
    values.sort_unstable();
    values.dedup();
    // 5334 = number of distinct 64-bit logical immediates.
    assert_eq!(values.len(), 5334);
    for v in values {
        let bm = encode_bitmask(v);
        assert_eq!(bm, reference_encode(v), "value {v:#x}");
        assert_eq!(decode_bitmask(bm.unwrap()), Some(v), "value {v:#x}");
    }
}

/// Pseudo-random values: same answer as the reference search.
#[test]
fn encode_matches_reference_on_random_values() {
    let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
    for _ in 0..200_000 {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        assert_eq!(encode_bitmask(x), reference_encode(x), "value {x:#x}");
    }
}

/// Values that are not logical immediates are rejected.
#[test]
fn encode_rejects_non_immediates() {
    for v in [0u64, u64::MAX, 0x1234_5678_9abc_def0, 5, 0x8000_0000_0000_0001u64 | 0x10] {
        if let Some(bm) = encode_bitmask(v) {
            assert_eq!(decode_bitmask(bm), Some(v));
        }
    }
    assert_eq!(encode_bitmask(0), None);
    assert_eq!(encode_bitmask(u64::MAX), None);
    assert_eq!(encode_bitmask(5), None);
}

/// Arm ARM `DecodeBitMasks(immN, imms, immr, immediate = TRUE)` for `M = 64`, written directly
/// from the pseudocode (HighestSetBit, Ones, ROR, Replicate) with loops, as an oracle.
fn arm_decode_bit_masks(bm: u32) -> Option<u64> {
    let n = (bm >> 12) & 1;
    let immr = (bm >> 6) & 63;
    let imms = bm & 63;
    let combined = (n << 6) | (!imms & 63); // immN:NOT(imms), 7 bits
    if combined == 0 {
        return None;
    }
    let len = 31 - combined.leading_zeros(); // HighestSetBit
    if len < 1 {
        return None;
    }
    let esize = 1u32 << len;
    let levels = esize - 1;
    let s = imms & levels;
    let r = immr & levels;
    if s == levels {
        return None;
    }
    // welem = ZeroExtend(Ones(S + 1), esize); elem = ROR(welem, R)
    let mut elem: u64 = 0;
    for k in 0..esize {
        let src = (k + r) % esize;
        if src <= s {
            elem |= 1u64 << k;
        }
    }
    // Replicate(elem, 64 / esize)
    let mut v: u64 = 0;
    let mut k = 0;
    while k < 64 {
        v |= elem << k;
        k += esize;
    }
    Some(v)
}

#[test]
fn decode_bitmask_matches_arm_pseudocode_exhaustively() {
    for bm in 0u32..(1 << 13) {
        assert_eq!(decode_bitmask(bm), arm_decode_bit_masks(bm), "bm {bm:#x}");
    }
}

#[test]
fn decode_bitmask_edge_cases() {
    // N = 1, imms = 0, immr = 0: a single one in a 64-bit element.
    assert_eq!(decode_bitmask(0x1000), Some(1));
    // N = 1, immr = 1: rotated right by one.
    assert_eq!(decode_bitmask(0x1000 | (1 << 6)), Some(0x8000_0000_0000_0000));
    // N = 1, imms = 63: all ones is reserved.
    assert_eq!(decode_bitmask(0x1000 | 63), None);
    // N = 0, imms = 0b11110x: element size would be 1 (reserved).
    assert_eq!(decode_bitmask(0x3E), None);
    assert_eq!(decode_bitmask(0x3F), None);
    // 2-bit elements `01`: 0x5555...
    assert_eq!(decode_bitmask(0x3C), Some(0x5555_5555_5555_5555));
    // 16-bit elements with 8 ones: 0x00FF00FF...
    assert_eq!(decode_bitmask(0x27), Some(0x00FF_00FF_00FF_00FF));
    // 32-bit element, 31 ones: reserved only when S = levels (here S = 30).
    assert_eq!(decode_bitmask(0x1E), Some(0x7FFF_FFFF_7FFF_FFFF));
    // all-0 and all-1 values have no encoding
    assert_eq!(encode_bitmask(0), None);
    assert_eq!(encode_bitmask(u64::MAX), None);
}
