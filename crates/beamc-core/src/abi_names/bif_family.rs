//! Optional runtime BIF and preloaded NIF families for standalone executables.
//!
//! A program reaches a BIF of module `M` only through `M`'s atom: a static call names it,
//! and a dynamic `apply` or external fun needs it as a term. So `M`'s family is needed
//! exactly when `M` is among the atoms the program holds -- its atom table and the atoms of
//! its embedded module reflection (`Attr`/`CInf`, returned by `module_info/1`) -- unless the
//! program can obtain other atoms, through one of the [`ATOM_SOURCES`], in which case every
//! family is linked. Runtime reflection (`code:all_loaded/0`, `erlang:module_loaded/1`) only reports
//! the families that are linked, so it never leaks a missing module's atom.
//!
//! The executable's `beamc_bif_families` table is `u64 count` followed by `count` absolute
//! addresses of the linked families' `beamrt::bif::BifFamily` statics.

pub struct FamilySpec {
    pub module: &'static str,
    pub symbol: &'static str,
    pub preloaded_nif: bool,
}

pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        module: "re",
        symbol: "beamrt_bif_family_re",
        preloaded_nif: false,
    },
    FamilySpec {
        module: "ets",
        symbol: "beamrt_bif_family_ets",
        preloaded_nif: false,
    },
    FamilySpec {
        module: "prim_file",
        symbol: "beamrt_bif_family_prim_file",
        preloaded_nif: true,
    },
    FamilySpec {
        module: "prim_buffer",
        symbol: "beamrt_bif_family_prim_buffer",
        preloaded_nif: true,
    },
    FamilySpec {
        module: "zlib",
        symbol: "beamrt_bif_family_zlib",
        preloaded_nif: true,
    },
];

/// The optional `erlang:load_nif/2` family. Its loader keeps the full C NIF API linked.
pub const LOAD_NIF_FAMILY_SYMBOL: &str = "beamrt_bif_family_load_nif";

/// Functions whose results can hold atoms the program does not contain: atom and ETF
/// decoding, distribution, NIF libraries (`enif_make_atom`, `enif_binary_to_term`) and
/// `erts_debug`'s external-format decoder. An existing-atom conversion can retrieve
/// a name interned by the runtime's BIF registry, including `load_nif` itself.
pub const ATOM_SOURCES: &[&str] = &[
    "list_to_atom",
    "list_to_existing_atom",
    "binary_to_atom",
    "binary_to_existing_atom",
    "binary_to_term",
    "dist_ctrl_put_data",
    "setnode",
    "load_nif",
    "dist_ext_to_term",
];

/// Symbol of the program's family table (emitted by `beamc-driver` with the descriptor).
pub const TABLE_SYMBOL: &str = "beamc_bif_families";
