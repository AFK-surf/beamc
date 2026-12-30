//! Fixed-width records in the little-endian compiled-program tables.

use alloc::vec::Vec;
use core::mem::{offset_of, size_of};

// Declare each field once for the encoder and the runtime's table views.
// Spell out padding as wire fields so it is emitted as zero.
macro_rules! table_record {
    ($name:ident, $size:literal, { $($field:ident: $ty:ty = $offset:literal),+ $(,)? }) => {
        #[derive(Debug)]
        #[repr(C)]
        pub struct $name {
            $(pub $field: $ty),+
        }

        impl $name {
            pub fn write_to(self, bytes: &mut Vec<u8>) {
                $(bytes.extend_from_slice(&self.$field.to_le_bytes());)+
            }
        }

        const _: () = {
            assert!(size_of::<$name>() == $size);
            $(assert!(offset_of!($name, $field) == $offset);)+
            assert!(size_of::<$name>() == 0 $(+ size_of::<$ty>())+);
        };
    };
}

table_record!(TableHeader, 8, {
    count: u32 = 0,
    extra: u32 = 4,
});

/// Descriptor flag: one more word follows the BIF family table address, the address of a
/// [`BundleDesc`]. It is the single extension point of the program descriptor: what a
/// closed-world executable carries besides compiled code (linked static NIF libraries, the
/// applications compiled in, its read-only file tree and which modules are Islands') is described
/// there.
pub const PROGRAM_DESC_FLAG_BUNDLE: u64 = 1 << 51;
/// Descriptor flag: the executable is a certified build (`beamc --certified --emit exe`, the
/// only writer: `beamc_driver::append_entry_glue_with_bundle`). No word follows it. The
/// runtime then runs only the builtins and NIFs of `mach_verify::linear::table::ADMITTED` and
/// the calls `ARG_ADMITTED` admits, and fail-stops at any other (R-RT-BIF-GATE).
pub const PROGRAM_DESC_FLAG_CERTIFIED: u64 = 1 << 52;
/// Every feature flag of the descriptor's magic. The rest of the magic is its version:
/// whoever compares or rewrites the version takes the flags out with this mask, so a new
/// flag cannot be forgotten in one of those places.
pub const PROGRAM_DESC_FLAG_MASK: u64 =
    super::PROGRAM_DESC_FLAG_BIF_FAMILIES | PROGRAM_DESC_FLAG_BUNDLE | PROGRAM_DESC_FLAG_CERTIFIED;
pub const BUNDLE_VERSION: u32 = 3;
/// Linker symbol of the [`BundleDesc`] block.
pub const BUNDLE_SYMBOL: &str = "beamc_bundle";
/// Linker symbol of the bundle's read-only data payload.
pub const BUNDLE_DATA_SYMBOL: &str = "beamc_bundle_data";
/// Linker symbol of the read-only literal area in `.rodata`.
pub const PURE_LITERALS_SYMBOL: &str = "beamc_pure_literals";
/// Linker symbol of the unpacked literal storage in `.bss`.
pub const LITERAL_STORAGE_SYMBOL: &str = "beamc_literal_storage";
/// The one virtual root of everything a bundle embeds, laid out like an OTP release
/// (`lib/<app>/{ebin,priv}`, `releases/`).
pub const BUNDLE_ROOT: &str = "/__beamrt__";

// Addresses are 64-bit words the linker relocates; lengths count records (or bytes, for names).
table_record!(BundleDesc, 88, {
    version: u32 = 0,
    flags: u32 = 4,
    static_nifs: u64 = 8,
    static_nifs_len: u64 = 16,
    apps: u64 = 24,
    apps_len: u64 = 32,
    files: u64 = 40,
    files_len: u64 = 48,
    boot_args: u64 = 56,
    boot_args_len: u64 = 64,
    islands: u64 = 72,
    islands_len: u64 = 80,
});

/// Byte offsets of each record array inside a [`BUNDLE_SYMBOL`] block, following [`BundleDesc`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BundleLayout {
    pub static_nifs_at: usize,
    pub static_nifs_len: usize,
    pub apps_at: usize,
    pub apps_len: usize,
    pub files_at: usize,
    pub files_len: usize,
    pub boot_args_at: usize,
    pub boot_args_len: usize,
    pub islands_at: usize,
    pub islands_len: usize,
    pub end: usize,
}

impl BundleLayout {
    pub const fn new(
        static_nifs: usize,
        apps: usize,
        files: usize,
        boot_args: usize,
        islands: usize,
    ) -> Self {
        let static_nifs_at = size_of::<BundleDesc>();
        let apps_at = static_nifs_at + static_nifs * size_of::<StaticNifEntry>();
        let files_at = apps_at + apps * size_of::<EmbeddedAppEntry>();
        let boot_args_at = files_at + files * size_of::<EmbeddedFileEntry>();
        let islands_at = boot_args_at + boot_args * size_of::<BootArgEntry>();
        let end = islands_at + islands * size_of::<IslandEntry>();
        Self {
            static_nifs_at,
            static_nifs_len: static_nifs,
            apps_at,
            apps_len: apps,
            files_at,
            files_len: files,
            boot_args_at,
            boot_args_len: boot_args,
            islands_at,
            islands_len: islands,
            end,
        }
    }

    /// Header with zeroed pointer fields (the caller relocates each non-empty array).
    pub const fn header(&self) -> BundleDesc {
        BundleDesc {
            version: BUNDLE_VERSION,
            flags: 0,
            static_nifs: 0,
            static_nifs_len: self.static_nifs_len as u64,
            apps: 0,
            apps_len: self.apps_len as u64,
            files: 0,
            files_len: self.files_len as u64,
            boot_args: 0,
            boot_args_len: self.boot_args_len as u64,
            islands: 0,
            islands_len: self.islands_len as u64,
        }
    }

    /// `(BundleDesc field offset, array offset inside beamc_bundle, element count)` for
    /// each record array in wire order.
    pub const fn sections(&self) -> [(usize, usize, usize); 5] {
        [
            (offset_of!(BundleDesc, static_nifs), self.static_nifs_at, self.static_nifs_len),
            (offset_of!(BundleDesc, apps), self.apps_at, self.apps_len),
            (offset_of!(BundleDesc, files), self.files_at, self.files_len),
            (offset_of!(BundleDesc, boot_args), self.boot_args_at, self.boot_args_len),
            (offset_of!(BundleDesc, islands), self.islands_at, self.islands_len),
        ]
    }
}

// A module that only the processes of a scope of its Island run, by its atom; `island` is not 0.
// The records are sorted. Every other module of the program is the Mainland's.
table_record!(IslandEntry, 8, {
    mod_atom: u32 = 0,
    island: u32 = 4,
});

// `init` is the library's `<name>_nif_init`; it is not called before `erlang:load_nif/2`.
table_record!(StaticNifEntry, 24, {
    name: u64 = 0,
    name_len: u64 = 8,
    init: u64 = 16,
});

table_record!(EmbeddedAppEntry, 16, {
    name: u64 = 0,
    name_len: u64 = 8,
});

// An argument OTP's `init` is given before the command line's own (`--boot-arg`), for an
// executable whose entry is `init:boot/1`.
table_record!(BootArgEntry, 16, {
    arg: u64 = 0,
    arg_len: u64 = 8,
});

// A read-only file of the bundle's tree: `path` is relative to `BUNDLE_ROOT`
// (`lib/<app>/priv/...`, `/`-separated, no `.` or `..`), records are sorted by path bytes
// and a directory exists where a path has it as a prefix. The bytes live in `.rodata`.
table_record!(EmbeddedFileEntry, 32, {
    path: u64 = 0,
    path_len: u64 = 8,
    data: u64 = 16,
    data_len: u64 = 24,
});

table_record!(AtomTableEntry, 8, {
    offset: u32 = 0,
    len: u32 = 4,
});

/// A packed atom header is followed by a variable-length directory and a raw name pool.
pub const PACKED_ATOMS: u32 = 1;
/// Same as [`PACKED_ATOMS`], with a `u32` uncompressed directory length and a zlib-deflated
/// directory stream preceding the raw name pool (dropped immediately after startup registration).
pub const PACKED_ATOMS_DEFLATED_DIR: u32 = 2;
table_record!(PackedAtomHeader, 8, {
    directory_len: u32 = 0,
    name_bytes: u32 = 4,
});

table_record!(StackMapTableEntry, 16, {
    pc_offset: u32 = 0,
    frame_size: u16 = 4,
    root_count: u16 = 6,
    first_root: u32 = 8,
    reserved: u32 = 12,
});

table_record!(StackMapTableRoot, 4, {
    loc_kind: u8 = 0,
    root_kind: u8 = 1,
    reg_or_slot: i16 = 2,
});

/// The high bit of the stack map header's root count selects the paged format.
pub const COMPACT_STACK_MAPS: u32 = 1 << 31;
pub const STACK_MAP_PAGE_SHIFT: u32 = 12;
pub const STACK_MAP_PC_MASK: u32 = (1 << STACK_MAP_PAGE_SHIFT) - 1;
pub const STACK_MAP_DESCRIPTOR_BITS: u32 = u32::BITS - STACK_MAP_PAGE_SHIFT;
pub const STACK_MAP_DESCRIPTOR_MASK: u32 = (1 << STACK_MAP_DESCRIPTOR_BITS) - 1;

// Followed by `page_count + 1` row indices, `count` packed rows, descriptors,
// and the root array. Page indices include empty pages and a terminal sentinel.
table_record!(StackMapIndexHeader, 8, {
    page_count: u32 = 0,
    descriptor_count: u32 = 4,
});

/// The root-count flag used by a program descriptor with packed stack maps.
pub const PACKED_STACK_MAPS: u32 = 1 << 30;
pub const PACKED_STACK_MAP_WORD_PCS: u32 = 1 << 31;
pub const PACKED_STACK_MAP_BLOCK_ROWS: usize = 64;

// A u32 block directory has one entry per code page and a terminal sentinel.
// Blocks follow it, then the byte stream (padded to four bytes), descriptors,
// and the root array.
table_record!(PackedStackMapHeader, 16, {
    page_count: u32 = 0,
    block_count: u32 = 4,
    stream_bytes: u32 = 8,
    descriptor_count: u32 = 12,
});

// The high bit of the header's block count selects four-byte PC units.
// Each row encodes a ULEB128 PC delta and a descriptor-change bit, followed
// when changed by the new ULEB128 descriptor index. The first delta is zero.
table_record!(PackedStackMapBlock, 8, {
    offset: u32 = 0,
    first_pc: u16 = 4,
    rows: u16 = 6,
});

table_record!(StackMapDescriptor, 8, {
    first_root: u32 = 0,
    frame_size: u16 = 4,
    root_count: u16 = 6,
});

/// The tagged-term byte range precedes the binary-match-base byte range (v1 scaled roots).
pub const SCALED_STACK_MAP_BINARY_BASE: u8 = 192;
/// V2 1-byte scaled root layout (enabled by `COMPACT_STACK_MAP_V2_SCALED`):
/// - `0..96`:    `StackSlot` `TaggedTerm` (`slot = b * 8`, up to 760B)
/// - `96..112`:  `StackSlot` `BinaryMatchBase` (`slot = (b - 96) * 8`, up to 120B)
/// - `112..120`: `PhysReg` `TaggedTerm` (`reg = b - 112`, 0..=7)
/// - `120..128`: `PhysReg` `BinaryMatchBase` (`reg = b - 120`, 0..=7)
/// - `128..255`: `SavedCsrMask` (`mask = (b - 128) + 1`, 1..=127, covering all x86-64 & AArch64 masks)
/// - `255` (`0xff`): reserved (never emitted by encoders; readers decode `b >= 128` as `(b - 128) + 1`)
pub const SCALED_V2_BINARY_BASE: u8 = 96;
pub const SCALED_V2_REG_TERM_BASE: u8 = 112;
pub const SCALED_V2_REG_BINARY_BASE: u8 = 120;
pub const SCALED_V2_CSR_MASK_BASE: u8 = 128;
pub const STACK_MAP_SLOT_SCALE: u16 = 8;
pub const COMPACT_STACK_MAP_BLOCK_ROWS: usize = 128;
pub const STACK_MAP_WIDE_ROOT: u32 = 1 << 31;

/// Flag in `CompactStackMapHeader::reserved`: the LEB128 PC/descriptor stream is stored
/// as lazy ~16 KiB block-aligned deflated `ReflectionBlock` chunks while `CompactFrames`
/// stays uncompressed in file-backed `.rodata`.
pub const COMPACT_STACK_MAP_DEFLATED: u32 = 1;
/// Flag in `CompactStackMapHeader::reserved`: `scaled_roots` uses the V2 1-byte encoding
/// supporting `StackSlot`, `PhysReg`, and `SavedCsrMask` (1..=127).
pub const COMPACT_STACK_MAP_V2_SCALED: u32 = 2;

// Follows PackedStackMapHeader in the compact format. After the stream are
// compact descriptors, overflow descriptors, wide roots, and scaled roots.
// TableHeader's root count describes the wide roots.
table_record!(CompactStackMapHeader, 16, {
    overflow_descriptors: u32 = 0,
    scaled_roots: u32 = 4,
    frame_scale: u32 = 8,
    reserved: u32 = 12,
});

// The first 19 bits index the selected root array. The next bit selects
// wide roots, then five bits count roots and seven bits store frame units.
// All ones in the frame field selects an indexed full-size descriptor.
table_record!(CompactStackMapDescriptor, 4, {
    bits: u32 = 0,
});

impl CompactStackMapDescriptor {
    const ROOT_BITS: u32 = 19;
    const ROOT_MASK: u32 = (1 << Self::ROOT_BITS) - 1;
    const WIDE: u32 = 1 << Self::ROOT_BITS;
    const COUNT_SHIFT: u32 = Self::ROOT_BITS + 1;
    const COUNT_MASK: u32 = 31;
    const FRAME_SHIFT: u32 = Self::COUNT_SHIFT + 5;
    const FRAME_ESCAPE: u32 = u32::MAX >> Self::FRAME_SHIFT;
    const ESCAPE_BITS: u32 = Self::FRAME_ESCAPE << Self::FRAME_SHIFT;

    pub fn encode(desc: &StackMapDescriptor, frame_scale: u16) -> Option<Self> {
        let frame = u32::from(desc.frame_size.checked_div(frame_scale)?);
        let count = u32::from(desc.root_count);
        let first = desc.first_root & !STACK_MAP_WIDE_ROOT;
        if !desc.frame_size.is_multiple_of(frame_scale)
            || frame >= Self::FRAME_ESCAPE
            || count > Self::COUNT_MASK
            || first > Self::ROOT_MASK
        {
            return None;
        }
        let wide = (desc.first_root >> 31) << Self::ROOT_BITS;
        Some(Self {
            bits: first | wide | (count << Self::COUNT_SHIFT) | (frame << Self::FRAME_SHIFT),
        })
    }

    pub fn escape(index: u32) -> Option<Self> {
        if index >= 1 << Self::FRAME_SHIFT {
            return None;
        }
        Some(Self {
            bits: Self::ESCAPE_BITS | index,
        })
    }

    pub fn overflow_index(&self) -> Option<usize> {
        if self.bits >= Self::ESCAPE_BITS {
            Some((self.bits & !Self::ESCAPE_BITS) as usize)
        } else {
            None
        }
    }

    /// Read an ordinary descriptor after checking for an overflow index.
    pub fn decode(&self, frame_scale: u16) -> StackMapDescriptor {
        let wide = (self.bits & Self::WIDE) << (31 - Self::ROOT_BITS);
        StackMapDescriptor {
            first_root: (self.bits & Self::ROOT_MASK) | wide,
            frame_size: (self.bits >> Self::FRAME_SHIFT) as u16 * frame_scale,
            root_count: ((self.bits >> Self::COUNT_SHIFT) & Self::COUNT_MASK) as u16,
        }
    }
}

table_record!(PclnTableEntry, 24, {
    pc_offset: u32 = 0,
    mod_atom: u32 = 4,
    fun_atom: u32 = 8,
    arity: u16 = 12,
    reserved: u16 = 14,
    line: u32 = 16,
    inline_parent: i32 = 20,
});

/// High bit of the pcln header's module count. Older objects have flat PclnTableEntry rows.
pub const COMPACT_PCLN: u32 = 1 << 31;

/// The startup descriptor layout with paged line rows. Runtimes that do not
/// support those rows reject this magic before registering the program.
pub const PROGRAM_DESC_MAGIC_PAGED_PCLN: u64 = u64::from_le_bytes(*b"beamc\0\0\x03");

/// Paged line rows with support for a packed atom directory and module reflection.
pub const PROGRAM_DESC_MAGIC_PACKED_STARTUP: u64 = u64::from_le_bytes(*b"beamc\0\0\x04");

/// Packed startup metadata with a block-indexed stack-map byte stream.
pub const PROGRAM_DESC_MAGIC_PACKED_STACK_MAPS: u64 = u64::from_le_bytes(*b"beamc\0\0\x05");

/// Packed startup metadata with support for delta-encoded line-table blocks.
pub const PROGRAM_DESC_MAGIC_DELTA_PCLN: u64 = u64::from_le_bytes(*b"beamc\0\0\x06");

/// Startup metadata supporting compact exports and byte-column literals.
pub const PROGRAM_DESC_MAGIC_COMPACT_METADATA: u64 = u64::from_le_bytes(*b"beamc\0\0\x07");

/// Compact metadata and directly decoded stack-map descriptors and roots.
pub const PROGRAM_DESC_MAGIC_COMPACT_STACK_MAPS: u64 = u64::from_le_bytes(*b"beamc\0\0\x08");

/// In a paged descriptor this flag accompanies `COMPACT_PCLN`.
pub const PAGED_PCLN: u32 = 1 << 30;
pub const PCLN_PAGE_SHIFT: u32 = 12;
pub const PCLN_PC_MASK: u32 = (1 << PCLN_PAGE_SHIFT) - 1;
pub const PCLN_LINE_BITS: u32 = u32::BITS - PCLN_PAGE_SHIFT;
pub const PCLN_LINE_MASK: u32 = (1 << PCLN_LINE_BITS) - 1;

table_record!(PclnIndexHeader, 8, {
    function_count: u32 = 0,
    parent_count: u32 = 4,
});

// Follows PclnIndexHeader in the paged format. The directory has page_count + 1
// row indices, including empty pages and the terminal index. It is followed by
// count u32 rows with the page-local PC above the source line bits.
table_record!(PclnPageHeader, 4, {
    page_count: u32 = 0,
});

table_record!(PclnLine, 8, {
    pc_offset: u32 = 0,
    line: u32 = 4,
});

table_record!(PclnFunction, 16, {
    first_row: u32 = 0,
    mod_atom: u32 = 4,
    fun_atom: u32 = 8,
    arity: u16 = 12,
    reserved: u16 = 14,
});

table_record!(PclnParent, 8, {
    row: u32 = 0,
    parent: i32 = 4,
});

table_record!(ExportTableEntry, 40, {
    mod_atom: u32 = 0,
    fun_atom: u32 = 4,
    arity: u32 = 8,
    flags: u32 = 12,
    code: u64 = 16,
    cabi: u64 = 24,
    xentry: u64 = 32,
});

/// Export tables and legacy on-load tables containing offsets relative to `beamc_code_start`.
pub const CODE_OFFSET_TABLE: u32 = 1;

/// If set in the export header's extra word, the other bits are the byte
/// displacement from that header to the linked module reflection table.
pub const CODE_EXPORT_REFLECTION: u32 = 1 << 31;
/// The reflection displacement is 8-byte aligned. Bit zero marks an aligned
/// local fun table following the reflection ETF blob.
pub const CODE_EXPORT_LOCAL_FUNS: u32 = 1;

/// The reflection blob is block-compressed. The displacement is still 8-byte aligned.
pub const CODE_EXPORT_PACKED_REFLECTION: u32 = 1 << 1;
/// The export rows use the standalone module directory and compact entries.
pub const CODE_EXPORT_COMPACT_ENTRIES: u32 = 1 << 2;
pub const CODE_EXPORT_FLAGS: u32 = CODE_EXPORT_REFLECTION
    | CODE_EXPORT_LOCAL_FUNS
    | CODE_EXPORT_PACKED_REFLECTION
    | CODE_EXPORT_COMPACT_ENTRIES;

/// Flag in `CompactExportHeader::reserved`: the `CompactExportEntry` rows are stored in
/// lazy 8 KiB block-deflated `ReflectionBlock` chunks (`u32 block_count`, blocks, payload).
pub const COMPACT_EXPORT_DEFLATED_ENTRIES: u32 = 1;
/// Uncompressed chunk size for deflated `CompactExportEntry` rows (8 KiB = 1,024 entries).
pub const COMPACT_EXPORT_BLOCK_BYTES: usize = 8 * 1024;
/// Uncompressed chunk size for deflated `beamc_prim_table` entry/blob chunks (16 KiB).
pub const PACKED_PRIM_BLOCK_BYTES: usize = 16 * 1024;
/// Uncompressed chunk size for deflated `beamc_stackmap_table` stream chunks (16 KiB).
pub const STACK_MAP_STREAM_BLOCK_BYTES: usize = 16 * 1024;

// After TableHeader: this header, the module directory, then the export rows.
// The main header counts export rows. Each module owns the rows up to the
// next module's first index, or the total row count for the final module.
table_record!(CompactExportHeader, 8, {
    module_count: u32 = 0,
    reserved: u32 = 4,
});
table_record!(CompactExportModule, 8, {
    mod_atom: u32 = 0,
    first: u32 = 4,
});
table_record!(CompactExportEntry, 8, {
    packed_key: u32 = 0,
    xentry: u32 = 4,
});

impl CompactExportEntry {
    pub fn pack_key(fun_atom: u32, arity: u32) -> Option<u32> {
        if fun_atom > u32::MAX >> 8 || arity > u8::MAX as u32 {
            return None;
        }
        Some((fun_atom << 8) | arity)
    }

    pub fn key(&self) -> (u32, u32) {
        (self.packed_key >> 8, self.packed_key & u8::MAX as u32)
    }
}

pub const REFLECTION_BLOCK_BYTES: usize = 64 * 1024;
pub const REFLECTION_RAW_BLOCK: u32 = 1 << 31;
table_record!(ReflectionBlock, 12, {
    raw_len: u32 = 0,
    offset: u32 = 4,
    len: u32 = 8,
});

/// Rows sorted by module atom, followed by concatenated Attr and CInf ETF data.
/// The header's extra word is the length of the blob following the rows.
#[derive(Debug)]
#[repr(C)]
pub struct ModuleReflectionEntry {
    pub mod_atom: u32,
    pub offset: u32,
    pub attributes_len: u32,
    pub compile_len: u32,
    pub md5: [u8; 16],
}

impl ModuleReflectionEntry {
    pub fn write_to(&self, bytes: &mut Vec<u8>) {
        bytes.extend_from_slice(&self.mod_atom.to_le_bytes());
        bytes.extend_from_slice(&self.offset.to_le_bytes());
        bytes.extend_from_slice(&self.attributes_len.to_le_bytes());
        bytes.extend_from_slice(&self.compile_len.to_le_bytes());
        bytes.extend_from_slice(&self.md5);
    }
}

const _: () = {
    assert!(size_of::<ModuleReflectionEntry>() == 32);
    assert!(offset_of!(ModuleReflectionEntry, mod_atom) == 0);
    assert!(offset_of!(ModuleReflectionEntry, offset) == 4);
    assert!(offset_of!(ModuleReflectionEntry, attributes_len) == 8);
    assert!(offset_of!(ModuleReflectionEntry, compile_len) == 12);
    assert!(offset_of!(ModuleReflectionEntry, md5) == 16);
};

// Identities of linked closures, sorted by (x-entry offset, free variable count).
table_record!(LocalFunEntry, 28, {
    xentry: u32 = 0,
    num_free: u32 = 4,
    mod_atom: u32 = 8,
    fun_atom: u32 = 12,
    old_index: u32 = 16,
    new_index: u32 = 20,
    old_uniq: u32 = 24,
});

impl LocalFunEntry {
    pub fn key(&self) -> (u32, u32) {
        (self.xentry, self.num_free)
    }
}

table_record!(CodeExportEntry, 24, {
    mod_atom: u32 = 0,
    fun_atom: u32 = 4,
    arity: u32 = 8,
    code: u32 = 12,
    cabi: u32 = 16,
    xentry: u32 = 20,
});

impl CodeExportEntry {
    pub fn key(&self) -> (u32, u32, u32) {
        (self.mod_atom, self.fun_atom, self.arity)
    }
}

/// On-load callbacks keyed by their linked module, with a code-relative offset.
pub const ON_LOAD_MODULE_TABLE: u32 = 2;
table_record!(OnLoadEntry, 8, {
    mod_atom: u32 = 0,
    xentry: u32 = 4,
});

/// Module-aware callbacks followed by one SHA-256 digest per linked original object.
pub const ON_LOAD_OTP_BOOT_TABLE: u32 = 3;
pub const ON_LOAD_DIGEST_LEN: usize = 32;

table_record!(RecordTableEntry, 24, {
    mod_atom: u32 = 0,
    name_atom: u32 = 4,
    exported: u32 = 8,
    field_count: u32 = 12,
    first_field: u32 = 16,
    reserved: u32 = 20,
});

table_record!(RecordTableField, 16, {
    atom: u32 = 0,
    has_default: u32 = 4,
    default: u64 = 8,
});

/// Record table format using immediate or literal-relative default values.
pub const LITERAL_OFFSET_TABLE: u32 = 1;
pub const RECORD_DEFAULT_IMMEDIATE: u32 = 1;
pub const RECORD_DEFAULT_RELRO: u32 = 2;
pub const RECORD_DEFAULT_RODATA: u32 = 3;

table_record!(LiteralAreaHeader, 16, {
    ro_base: u64 = 0,
    ro_len: u32 = 8,
    relro_len: u32 = 12,
});

table_record!(PrimTableEntry, 16, {
    opcode: u32 = 0,
    payload_offset: u32 = 4,
    payload_len: u32 = 8,
    reserved: u32 = 12,
});

/// Record defaults refer to the read-only leaf area or the materialized literal area.
pub const PACKED_LITERAL_OFFSET_TABLE: u32 = 2;
/// Packed pointer-word flag. Heap object offsets are 8-byte aligned and term tags use
/// only their bottom two bits. The third bit selects the read-only leaf area.
pub const PACKED_LITERAL_READONLY: u32 = 4;

// The packed stream follows the leaf bytes at `ro_base + ro_len`. Each group
// starts with a 64-bit pointer bitmap followed by its words in order. Pointer
// words use 32 bits and all other words use 64 bits.
table_record!(PackedLiteralAreaHeader, 32, {
    ro_base: u64 = 0,
    storage_base: u64 = 8,
    ro_len: u32 = 16,
    storage_len: u32 = 20,
    encoded_len: u32 = 24,
    reserved: u32 = 28,
});

/// The same packed words in one zlib-wrapped DEFLATE stream. The packed
/// header's encoded length counts the compressed bytes.
pub const PACKED_LITERAL_DEFLATE_TABLE: u32 = 3;

/// One zlib stream of fixed-size word blocks (the last may be short).
/// Each block has all its pointer bitmaps, then immediate byte columns 1–7,
/// pointer byte columns 1–3, and finally the low bytes in original word order.
pub const PACKED_LITERAL_COLUMN_DEFLATE_TABLE: u32 = 4;
pub const PACKED_LITERAL_COLUMN_WORDS: usize = 128 * 1024;

/// With the paged program descriptor, the previously unused flag combination
/// `PAGED_PCLN` without `COMPACT_PCLN` denotes the compressed line table.
pub const PACKED_PCLN: u32 = PAGED_PCLN;
pub const PCLN_BLOCK_BYTES: usize = 64 * 1024;
pub const PCLN_INLINE_LIMIT: usize = 32;

// After TableHeader: this header, module atoms, owner runs, and block records.
// The payload offset is relative to TableHeader. Blocks store the paged
// directory, rows, functions and parents in that order, each array starting
// with a new zlib stream. Block records within an array are in row order.
table_record!(PackedPclnHeader, 24, {
    payload_offset: u32 = 0,
    payload_len: u32 = 4,
    page_count: u32 = 8,
    function_count: u32 = 12,
    parent_count: u32 = 16,
    owner_count: u32 = 20,
});

table_record!(PclnOwner, 8, {
    pc: u32 = 0,
    mod_atom: u32 = 4,
});

table_record!(PclnBlock, 12, {
    offset: u32 = 0,
    len: u32 = 4,
    first_row: u32 = 8,
});

/// High bit of `PclnBlock::len` for a DEFLATE stream of column-major ULEB128s.
/// A row block stores modular page-local PC deltas, then absolute source lines.
/// A function block stores zigzag deltas for the first three u32 columns,
/// then the absolute arity and reserved word. Predictors start at zero per block.
pub const PCLN_DELTA_BLOCK: u32 = 1 << 31;

/// Flag in `beamc_prim_table`'s `TableHeader::extra`: entries and payload blobs are stored
/// as lazy block-deflated `ReflectionBlock` tables (aligned to entry / payload boundaries).
pub const PACKED_PRIM_TABLE: u32 = 1;
table_record!(PackedPrimHeader, 16, {
    entry_blocks: u32 = 0,
    blob_blocks: u32 = 4,
    total_entry_bytes: u32 = 8,
    total_blob_bytes: u32 = 12,
});
