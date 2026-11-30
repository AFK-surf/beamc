//! Per-function IRC-witness CAS primitives.
//!
//! The IRC regalloc Neon flagged as purely function-local (`parallel::allocate_all`) is
//! cached under `(target, canonical_func_bytes)`. The key format and the witness codec
//! are kept here so the hash and the serialization are tested side by side; both are
//! stable across workspace members that depend on `beamc-driver`.

use beamc_core::ssa::{FuncId, SsaFunction, ValId};
use beamc_core::witness::{FuncRegAllocWitness, PhysLoc};
use beamc_core::Target;

use crate::cas::{self, CacheKey, Sha256};

/// Bump when the canonical form or the witness codec changes.
pub const IRC_CAS_SCHEMA: &str = "beamc-irc-cas-v2";

fn target_tag(t: Target) -> &'static str {
    match t {
        Target::LinuxX86_64 => "linux-x86_64",
        Target::LinuxAArch64 => "linux-aarch64",
        Target::MacOSAArch64 => "macos-aarch64",
    }
}

/// Opaque wrapper for cross-crate hashing (exposes `canonical_bytes_into`).
pub struct SsaFunctionHashInput<'a>(pub &'a SsaFunction);

/// CAS key for `allocate_function(f, target)` — content-addressed on the function body's
/// canonical bytes. `FuncId` is zeroed out so two programs that differ only in function
/// ordering still hit each other's cache entries.
pub fn func_regalloc_key(target: Target, f: &SsaFunction) -> CacheKey {
    let mut h = Sha256::new();
    let tag = IRC_CAS_SCHEMA.as_bytes();
    h.update(&(tag.len() as u64).to_le_bytes());
    h.update(tag);
    let ver = env!("CARGO_PKG_VERSION").as_bytes();
    h.update(&(ver.len() as u64).to_le_bytes());
    h.update(ver);
    let tt = target_tag(target).as_bytes();
    h.update(&(tt.len() as u64).to_le_bytes());
    h.update(tt);
    // The function is canonicalized by its derived `Debug` impl (stable across runs — no
    // address printing, no HashMap iteration), streamed straight into the hasher: no
    // per-function `String` (Track 7C; v1 formatted the whole body into one allocation).
    // `FuncId` identity is not part of the text.
    struct HashWriter<'a>(&'a mut Sha256);
    impl core::fmt::Write for HashWriter<'_> {
        fn write_str(&mut self, s: &str) -> core::fmt::Result {
            self.0.update(s.as_bytes());
            Ok(())
        }
    }
    use core::fmt::Write as _;
    let _ = write!(
        HashWriter(&mut h),
        "arity={} params={:?} rets={:?} vals={:?} blocks={:?}",
        f.param_types.len(),
        f.param_types,
        f.ret_types,
        f.val_types,
        f.blocks,
    );
    CacheKey(h.finish())
}

// ---------------------------------------------------------------------------------------------
// FuncRegAllocWitness codec (little-endian, bump IRC_CAS_SCHEMA on any layout change).
// ---------------------------------------------------------------------------------------------

/// Encode a witness to a byte slice. The `func: FuncId` is intentionally NOT written — it
/// is rebuilt from the slot index on retrieval (function-local positional identity).
pub fn encode_regalloc_witness(w: &FuncRegAllocWitness) -> Vec<u8> {
    let mut out = Vec::with_capacity(16 + w.assignments.len() * 8);
    out.extend_from_slice(IRC_CAS_SCHEMA.as_bytes());
    out.extend_from_slice(&[0u8]); // schema terminator
    out.extend_from_slice(&w.frame_size.to_le_bytes());
    out.extend_from_slice(&(w.assignments.len() as u32).to_le_bytes());
    for (v, loc) in &w.assignments {
        out.extend_from_slice(&v.0.to_le_bytes());
        match loc {
            PhysLoc::Reg(r) => {
                out.push(0);
                out.push(*r);
                out.push(0);
                out.push(0);
                out.extend_from_slice(&0i32.to_le_bytes());
            }
            PhysLoc::SpillSlot(off) => {
                out.push(1);
                out.push(0);
                out.push(0);
                out.push(0);
                out.extend_from_slice(&off.to_le_bytes());
            }
        }
    }
    out
}

/// Decode; returns `None` on schema mismatch or truncation. On success the witness's
/// `func` field is set to `func` (positional identity rebuilt from the caller).
pub fn decode_regalloc_witness(bytes: &[u8], func: FuncId) -> Option<FuncRegAllocWitness> {
    let header = IRC_CAS_SCHEMA.as_bytes();
    if bytes.len() < header.len() + 1 + 4 + 4 {
        return None;
    }
    if &bytes[..header.len()] != header {
        return None;
    }
    if bytes[header.len()] != 0 {
        return None;
    }
    let mut at = header.len() + 1;
    let frame_size = u32::from_le_bytes([
        bytes[at],
        bytes[at + 1],
        bytes[at + 2],
        bytes[at + 3],
    ]);
    at += 4;
    let count = u32::from_le_bytes([
        bytes[at],
        bytes[at + 1],
        bytes[at + 2],
        bytes[at + 3],
    ]) as usize;
    at += 4;
    let need = count * 12;
    if bytes.len() < at + need {
        return None;
    }
    let mut assignments: Vec<(ValId, PhysLoc)> = Vec::with_capacity(count);
    for _ in 0..count {
        let v = u32::from_le_bytes([
            bytes[at],
            bytes[at + 1],
            bytes[at + 2],
            bytes[at + 3],
        ]);
        at += 4;
        let tag = bytes[at];
        let r = bytes[at + 1];
        at += 4;
        let off = i32::from_le_bytes([
            bytes[at],
            bytes[at + 1],
            bytes[at + 2],
            bytes[at + 3],
        ]);
        at += 4;
        let loc = match tag {
            0 => PhysLoc::Reg(r),
            1 => PhysLoc::SpillSlot(off),
            _ => return None,
        };
        assignments.push((ValId(v), loc));
    }
    Some(FuncRegAllocWitness {
        func,
        frame_size,
        assignments,
    })
}

// alloc is already linked through beamc-driver's workspace; we go through std collections
// since beamc-driver has full std.
extern crate alloc;

// Re-export the `Cas` type so the wrapping module re-exports stay tidy.
pub use cas::Cas;

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::witness::{FuncRegAllocWitness, PhysLoc};

    #[test]
    fn witness_codec_round_trips() {
        let w = FuncRegAllocWitness {
            func: FuncId(42),
            frame_size: 48,
            assignments: vec![
                (ValId(0), PhysLoc::Reg(5)),
                (ValId(7), PhysLoc::SpillSlot(-16)),
                (ValId(255), PhysLoc::Reg(0)),
            ],
        };
        let enc = encode_regalloc_witness(&w);
        let dec = decode_regalloc_witness(&enc, FuncId(42)).unwrap();
        assert_eq!(dec, w);
    }

    #[test]
    fn func_regalloc_key_is_stable_across_funcid_shifts() {
        use beamc_core::ssa::{SsaBlock, SsaInstr, SsaTerm, ValType};
        let make = |id: u32| SsaFunction {
            id: FuncId(id),
            mod_atom: 0,
            fun_atom: 0,
            arity: 0,
            conv: beamc_core::ssa::CallConv::Boxed,
            param_types: vec![],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term],
            blocks: vec![SsaBlock {
                id: beamc_core::ssa::BlockId(0),
                params: vec![],
                instrs: vec![SsaInstr::ConstNil { dst: ValId(0) }],
                term: SsaTerm::Return(vec![ValId(0)]),
            }],
        };
        let a = func_regalloc_key(Target::LinuxX86_64, &make(1));
        let b = func_regalloc_key(Target::LinuxX86_64, &make(42));
        assert_eq!(a, b, "FuncId should not affect the CAS key");
    }
}
