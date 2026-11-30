//! OTP `Type` chunk decoder (`beam_types:decode_ext/1` wire format), used only as an
//! untrusted *seed*: integer bounds become widening thresholds and per-register hints
//! can seed the analysis, but nothing here is ever trusted by `beamc-core`.
//!
//! Layout: `<<Version:32, Count:32, Entries/binary>>`; each entry is
//! `<<TypeBits:16, [Min:64/signed], [Max:64/signed], [Unit:8]>>` where the optional
//! fields are present when the `HAS_LOWER_BOUND` / `HAS_UPPER_BOUND` / `HAS_UNIT` bits are
//! set. Versions 1..=3 (OTP 25..29) share this layout.

use beamc_core::witness::ValFact;

pub const BEAM_TYPE_ATOM: u16 = 1 << 0;
pub const BEAM_TYPE_BITSTRING: u16 = 1 << 1;
pub const BEAM_TYPE_BS_MATCHSTATE: u16 = 1 << 2;
pub const BEAM_TYPE_CONS: u16 = 1 << 3;
pub const BEAM_TYPE_FLOAT: u16 = 1 << 4;
pub const BEAM_TYPE_FUN: u16 = 1 << 5;
pub const BEAM_TYPE_INTEGER: u16 = 1 << 6;
pub const BEAM_TYPE_MAP: u16 = 1 << 7;
pub const BEAM_TYPE_NIL: u16 = 1 << 8;
pub const BEAM_TYPE_PID: u16 = 1 << 9;
pub const BEAM_TYPE_PORT: u16 = 1 << 10;
pub const BEAM_TYPE_REFERENCE: u16 = 1 << 11;
pub const BEAM_TYPE_TUPLE: u16 = 1 << 12;
pub const BEAM_TYPE_HAS_LOWER_BOUND: u16 = 1 << 13;
pub const BEAM_TYPE_HAS_UPPER_BOUND: u16 = 1 << 14;
pub const BEAM_TYPE_HAS_UNIT: u16 = 1 << 15;
const KIND_MASK: u16 = (1 << 13) - 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BeamType {
    pub kinds: u16,
    pub min: Option<i64>,
    pub max: Option<i64>,
    pub unit: Option<u8>,
}

impl BeamType {
    /// Lattice seed for this type (untrusted).
    pub fn to_fact(&self) -> ValFact {
        let k = self.kinds & KIND_MASK;
        if k == BEAM_TYPE_INTEGER {
            let lo = self.min.unwrap_or(beamc_core::opt::facts::FIX_MIN);
            let hi = self.max.unwrap_or(beamc_core::opt::facts::FIX_MAX);
            if lo >= beamc_core::opt::facts::FIX_MIN && hi <= beamc_core::opt::facts::FIX_MAX && lo <= hi {
                return ValFact::SmallInt { lo, hi };
            }
            return ValFact::Any;
        }
        match k {
            BEAM_TYPE_NIL => ValFact::Nil,
            BEAM_TYPE_FLOAT => ValFact::Float,
            _ => ValFact::Any,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TypeTable {
    pub version: u32,
    pub entries: Vec<BeamType>,
}

impl TypeTable {
    /// Integer bounds mentioned anywhere (widening thresholds).
    pub fn int_bounds(&self) -> Vec<i64> {
        let mut out = Vec::new();
        for e in &self.entries {
            if e.kinds & BEAM_TYPE_INTEGER != 0 {
                if let Some(m) = e.min {
                    out.push(m);
                }
                if let Some(m) = e.max {
                    out.push(m);
                }
            }
        }
        out
    }
}

fn be_u32(b: &[u8], at: usize) -> Option<u32> {
    b.get(at..at + 4).map(|s| u32::from_be_bytes([s[0], s[1], s[2], s[3]]))
}

fn be_i64(b: &[u8], at: usize) -> Option<i64> {
    b.get(at..at + 8).map(|s| i64::from_be_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
}

/// Decode a `Type` chunk payload. Malformed input yields `None` (the hint is dropped).
pub fn parse(chunk: &[u8]) -> Option<TypeTable> {
    if chunk.is_empty() {
        return Some(TypeTable::default());
    }
    let version = be_u32(chunk, 0)?;
    if !(1..=3).contains(&version) {
        return None;
    }
    let count = be_u32(chunk, 4)? as usize;
    if count > chunk.len() {
        return None;
    }
    let mut at = 8;
    let mut entries = Vec::with_capacity(count);
    for _ in 0..count {
        let bits = u16::from_be_bytes([*chunk.get(at)?, *chunk.get(at + 1)?]);
        at += 2;
        let min = if bits & BEAM_TYPE_HAS_LOWER_BOUND != 0 {
            let v = be_i64(chunk, at)?;
            at += 8;
            Some(v)
        } else {
            None
        };
        let max = if bits & BEAM_TYPE_HAS_UPPER_BOUND != 0 {
            let v = be_i64(chunk, at)?;
            at += 8;
            Some(v)
        } else {
            None
        };
        let unit = if bits & BEAM_TYPE_HAS_UNIT != 0 {
            let u = *chunk.get(at)?;
            at += 1;
            Some(u.wrapping_add(1))
        } else {
            None
        };
        if let (Some(a), Some(b)) = (min, max) {
            if a > b {
                return None;
            }
        }
        entries.push(BeamType { kinds: bits, min, max, unit });
    }
    if at != chunk.len() {
        return None;
    }
    Some(TypeTable { version, entries })
}

/// Encoder (tests / fixtures): inverse of `parse`.
pub fn encode(t: &TypeTable) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&t.version.to_be_bytes());
    out.extend_from_slice(&(t.entries.len() as u32).to_be_bytes());
    for e in &t.entries {
        let mut bits = e.kinds & KIND_MASK;
        if e.min.is_some() {
            bits |= BEAM_TYPE_HAS_LOWER_BOUND;
        }
        if e.max.is_some() {
            bits |= BEAM_TYPE_HAS_UPPER_BOUND;
        }
        if e.unit.is_some() {
            bits |= BEAM_TYPE_HAS_UNIT;
        }
        out.extend_from_slice(&bits.to_be_bytes());
        if let Some(m) = e.min {
            out.extend_from_slice(&m.to_be_bytes());
        }
        if let Some(m) = e.max {
            out.extend_from_slice(&m.to_be_bytes());
        }
        if let Some(u) = e.unit {
            out.push(u.wrapping_sub(1));
        }
    }
    out
}
