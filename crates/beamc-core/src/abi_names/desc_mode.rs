//! How the runtime reads the stack-map and line tables for a program descriptor: the single
//! source for `beamrt::program::register` / `read_native_code` and for the encode validator's
//! object check (`encode::verify::objtab::verify_object_tables`). Written in the Aeneas subset
//! (extracted with the validator): boolean results are written `if c { true } else { false }`,
//! which Aeneas translates as `Bool` rather than `Prop`.
#![allow(clippy::needless_bool)]

use super::tables::{
    COMPACT_PCLN, COMPACT_STACK_MAPS, PACKED_PCLN, PACKED_STACK_MAPS, PAGED_PCLN,
    PROGRAM_DESC_MAGIC_COMPACT_METADATA, PROGRAM_DESC_MAGIC_COMPACT_STACK_MAPS, PROGRAM_DESC_MAGIC_DELTA_PCLN,
    PROGRAM_DESC_MAGIC_PACKED_STACK_MAPS, PROGRAM_DESC_MAGIC_PACKED_STARTUP, PROGRAM_DESC_MAGIC_PAGED_PCLN,
};
use super::{PROGRAM_DESC_MAGIC, PROGRAM_DESC_MAGIC_PAGED_STACK_MAPS};

/// The table features a descriptor magic (feature flags masked off) enables.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DescMode {
    pub delta_pcln: bool,
    pub compact_stack_maps: bool,
    pub compact_metadata: bool,
    pub packed_startup: bool,
    pub paged_pcln: bool,
}

/// `None`: a magic the runtime does not know (it refuses to register the program).
pub fn desc_mode(magic: u64) -> Option<DescMode> {
    let known = if magic == PROGRAM_DESC_MAGIC
        || magic == PROGRAM_DESC_MAGIC_PAGED_STACK_MAPS
        || magic == PROGRAM_DESC_MAGIC_PAGED_PCLN
        || magic == PROGRAM_DESC_MAGIC_PACKED_STARTUP
        || magic == PROGRAM_DESC_MAGIC_PACKED_STACK_MAPS
        || magic == PROGRAM_DESC_MAGIC_DELTA_PCLN
        || magic == PROGRAM_DESC_MAGIC_COMPACT_METADATA
        || magic == PROGRAM_DESC_MAGIC_COMPACT_STACK_MAPS
    {
        true
    } else {
        false
    };
    if !known {
        return None;
    }
    let delta_pcln = if magic == PROGRAM_DESC_MAGIC_DELTA_PCLN { true } else { false };
    let compact_stack_maps = if magic == PROGRAM_DESC_MAGIC_COMPACT_STACK_MAPS { true } else { false };
    let compact_metadata =
        if magic == PROGRAM_DESC_MAGIC_COMPACT_METADATA || compact_stack_maps { true } else { false };
    let packed_startup = if compact_metadata
        || delta_pcln
        || magic == PROGRAM_DESC_MAGIC_PACKED_STACK_MAPS
        || magic == PROGRAM_DESC_MAGIC_PACKED_STARTUP
    {
        true
    } else {
        false
    };
    let paged_pcln = if packed_startup || magic == PROGRAM_DESC_MAGIC_PAGED_PCLN { true } else { false };
    Some(DescMode { delta_pcln, compact_stack_maps, compact_metadata, packed_startup, paged_pcln })
}

/// The stack-map table is read packed (block-indexed byte stream), given its header `extra`.
pub fn packed_stack_maps(magic: u64, m: &DescMode, extra: u32) -> bool {
    if magic == PROGRAM_DESC_MAGIC_PACKED_STACK_MAPS
        || ((m.delta_pcln || m.compact_metadata)
            && extra & (COMPACT_STACK_MAPS | PACKED_STACK_MAPS) == PACKED_STACK_MAPS)
    {
        true
    } else {
        false
    }
}

/// How the line table is read, from its header `extra`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PclnForm {
    /// Packed blocks (`crate::pcln::read_packed`); delta blocks allowed when `delta`.
    Packed { delta: bool },
    /// Compact rows (`read_compact`), paged when `paged`.
    Compact { paged: bool },
    /// Flat `PclnTableEntry` rows.
    Flat,
}

/// `None`: the line table does not match the descriptor (the runtime refuses it).
pub fn pcln_form(m: &DescMode, extra: u32) -> Option<PclnForm> {
    let line_flags = COMPACT_PCLN | PAGED_PCLN;
    let flags = extra & line_flags;
    let has_paged = if flags == line_flags { true } else { false };
    let packed = if m.paged_pcln && flags == PACKED_PCLN { true } else { false };
    // Wide line numbers keep a non-paged COMPACT_PCLN table under compact metadata.
    let non_paged_compact = if m.compact_metadata && flags == COMPACT_PCLN { true } else { false };
    if !packed && !non_paged_compact && (m.delta_pcln || m.paged_pcln != has_paged) {
        return None;
    }
    if packed {
        let delta = if m.delta_pcln || m.compact_metadata { true } else { false };
        Some(PclnForm::Packed { delta })
    } else if extra & COMPACT_PCLN != 0 {
        Some(PclnForm::Compact { paged: has_paged })
    } else {
        Some(PclnForm::Flat)
    }
}
