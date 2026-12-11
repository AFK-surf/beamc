//! The relocation types the object writers (`beamc-driver` `obj_elf` / `obj_macho`) give each
//! `encode::RelocKind`: the single source for the writers and for the encode validator's object
//! check (`encode::verify::objcode`), which reads them back. Written in the Aeneas subset.

use crate::encode::RelocKind;
use crate::Target;

pub const R_X86_64_64: u32 = 1;
pub const R_X86_64_PC32: u32 = 2;
pub const R_X86_64_PLT32: u32 = 4;
pub const R_AARCH64_ABS64: u32 = 257;
pub const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
pub const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
pub const R_AARCH64_CALL26: u32 = 283;

pub const ARM64_RELOC_UNSIGNED: u32 = 0;
pub const ARM64_RELOC_BRANCH26: u32 = 2;
pub const ARM64_RELOC_PAGE21: u32 = 3;
pub const ARM64_RELOC_PAGEOFF12: u32 = 4;

/// The ELF relocation type of `kind` on `target` (`None`: not valid there).
pub fn elf_type(target: Target, kind: RelocKind) -> Option<u32> {
    match target {
        Target::LinuxX86_64 => match kind {
            RelocKind::X86PcRel32 => Some(R_X86_64_PLT32),
            RelocKind::Abs64 => Some(R_X86_64_64),
            RelocKind::X86Pc32 => Some(R_X86_64_PC32),
            _ => None,
        },
        Target::LinuxAArch64 => match kind {
            RelocKind::AArch64Call26 => Some(R_AARCH64_CALL26),
            RelocKind::AArch64AdrpPage21 => Some(R_AARCH64_ADR_PREL_PG_HI21),
            RelocKind::AArch64AddLo12 => Some(R_AARCH64_ADD_ABS_LO12_NC),
            RelocKind::Abs64 => Some(R_AARCH64_ABS64),
            _ => None,
        },
        Target::MacOSAArch64 => None,
    }
}

/// The Mach-O arm64 relocation of `kind`: `(type, pc-relative, log2 length)` (`None`: not valid).
pub fn macho_type(kind: RelocKind) -> Option<(u32, bool, u32)> {
    match kind {
        RelocKind::AArch64Call26 => Some((ARM64_RELOC_BRANCH26, true, 2)),
        RelocKind::AArch64AdrpPage21 => Some((ARM64_RELOC_PAGE21, true, 2)),
        RelocKind::AArch64AddLo12 => Some((ARM64_RELOC_PAGEOFF12, false, 2)),
        RelocKind::Abs64 => Some((ARM64_RELOC_UNSIGNED, false, 3)),
        _ => None,
    }
}

/// The object writers pad `.text` with no-ops to a multiple of `1 << TEXT_ALIGN_LOG2` bytes.
pub const TEXT_ALIGN_LOG2: u32 = 6;
