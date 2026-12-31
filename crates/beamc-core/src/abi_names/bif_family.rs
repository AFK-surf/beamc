//! Optional runtime BIF and preloaded NIF families for standalone executables.
//!
//! A program reaches a BIF of module `M` only through `M`'s atom: a static call names it,
//! and a dynamic `apply` or external fun needs it as a term. So `M`'s family is needed
//! exactly when `M` is among the atoms the program holds -- its atom table and the atoms of
//! its embedded module reflection (`Attr`/`CInf`, returned by `module_info/1`) -- unless the
//! program can obtain other atoms, through one of the [`ATOM_SOURCES`], in which case every
//! family of a module of OTP is linked. Runtime reflection (`code:all_loaded/0`, `erlang:module_loaded/1`) only reports
//! the families that are linked, so it never leaks a missing module's atom.
//!
//! The executable's `beamc_bif_families` table is `u64 count` followed by `count` absolute
//! addresses of the linked families' `beamrt::bif::BifFamily` statics.

pub struct FamilySpec {
    pub module: &'static str,
    pub symbol: &'static str,
    pub preloaded_nif: bool,
    /// The module is beamc's own, not one of OTP: only its library modules call it, and they
    /// name it. A name made at run time is not enough to link the family.
    pub internal: bool,
}

pub const FAMILIES: &[FamilySpec] = &[
    FamilySpec {
        module: "re",
        symbol: "beamrt_bif_family_re",
        preloaded_nif: false,
        internal: false,
    },
    FamilySpec {
        module: "ets",
        symbol: "beamrt_bif_family_ets",
        preloaded_nif: false,
        internal: false,
    },
    FamilySpec {
        module: "prim_file",
        symbol: "beamrt_bif_family_prim_file",
        preloaded_nif: true,
        internal: false,
    },
    FamilySpec {
        module: "prim_buffer",
        symbol: "beamrt_bif_family_prim_buffer",
        preloaded_nif: true,
        internal: false,
    },
    FamilySpec {
        module: "zlib",
        symbol: "beamrt_bif_family_zlib",
        preloaded_nif: true,
        internal: false,
    },
    FamilySpec {
        module: "erts_debug",
        symbol: "beamrt_bif_family_erts_debug",
        preloaded_nif: false,
        internal: false,
    },
    FamilySpec {
        module: "beamc_rt",
        symbol: "beamrt_bif_family_scope",
        preloaded_nif: false,
        internal: true,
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

/// Control BIFs share modules with always-linked BIFs. Their function names select
/// their families; the driver and runtime consume the same MFA list.
#[macro_export]
macro_rules! control_bif_families {
    ($declare:ident, $runtime:ident) => {
        $declare! {
            DIST_CONTROL_FAMILY, "beamrt_bif_family_dist_control";
            "erlang":"nodes"/0 => $runtime::dist::control::nodes,
            "erlang":"nodes"/1 => $runtime::dist::control::nodes,
            "erlang":"nodes"/2 => $runtime::dist::control::nodes,
            "erlang":"setnode"/2 => $runtime::dist::control::setnode,
            "erlang":"dist_get_stat"/1 => $runtime::dist::control::get_stat,
            "erlang":"dist_ctrl_get_data"/1 => $runtime::dist::control::get_data,
            "erlang":"dist_ctrl_get_data_notification"/1 => $runtime::dist::control::get_data_notification,
            "erlang":"dist_ctrl_get_opt"/2 => $runtime::dist::control::get_opt,
            "erlang":"dist_ctrl_input_handler"/2 => $runtime::dist::control::input_handler,
            "erlang":"dist_ctrl_put_data"/2 => $runtime::dist::control::put_data,
            "erlang":"dist_ctrl_set_opt"/3 => $runtime::dist::control::set_opt,
            "erts_internal":"abort_pending_connection"/2 => $runtime::dist::control::abort_pending,
            "erts_internal":"create_dist_channel"/3 => $runtime::dist::control::create_channel,
            "erts_internal":"dist_spawn_request"/4 => $runtime::dist::control::spawn_request,
            "erts_internal":"get_creation"/0 => $runtime::dist::control::get_creation,
            "erts_internal":"get_dflags"/0 => $runtime::dist::control::get_dflags,
            "erts_internal":"new_connection"/1 => $runtime::dist::control::new_connection,
            ;
            TRACE_CONTROL_FAMILY, "beamrt_bif_family_trace_control";
            "erlang":"trace_delivered"/1 => $runtime::trace::delivered,
            "erlang":"trace_info"/2 => $runtime::trace::trace_info,
            "erlang":"seq_trace"/2 => $runtime::trace::seq_trace,
            "erlang":"seq_trace_info"/1 => $runtime::trace::seq_trace_info,
            "erlang":"seq_trace_print"/1 => $runtime::trace::seq_trace_print,
            "erlang":"seq_trace_print"/2 => $runtime::trace::seq_trace_print,
            "erlang":"dt_get_tag"/0 => $runtime::trace::dt_get_tag,
            "erlang":"dt_get_tag_data"/0 => $runtime::trace::dt_get_tag,
            "erlang":"dt_put_tag"/1 => $runtime::trace::dt_get_tag,
            "erlang":"dt_restore_tag"/1 => $runtime::trace::dt_restore_tag,
            "erlang":"dt_spread_tag"/1 => $runtime::trace::dt_spread_tag,
            "erlang":"dt_append_vm_tag_data"/1 => $runtime::trace::dt_tag_data,
            "erlang":"dt_prepend_vm_tag_data"/1 => $runtime::trace::dt_tag_data,
            "erlang":"system_monitor"/0 => $runtime::trace::legacy_system_monitor,
            "erlang":"system_monitor"/1 => $runtime::trace::legacy_system_monitor,
            "erlang":"system_monitor"/2 => $runtime::trace::legacy_system_monitor,
            "erlang":"system_profile"/0 => $runtime::trace::system_profile,
            "erlang":"system_profile"/2 => $runtime::trace::system_profile,
            "erts_internal":"trace"/3 => $runtime::trace::trace,
            "erts_internal":"trace"/4 => $runtime::trace::trace,
            "erts_internal":"trace_info"/3 => $runtime::trace::session_info,
            "erts_internal":"trace_pattern"/3 => $runtime::trace::trace_pattern,
            "erts_internal":"trace_pattern"/4 => $runtime::trace::trace_pattern,
            "erts_internal":"trace_session_create"/3 => $runtime::trace::session_create,
            "erts_internal":"trace_session_destroy"/1 => $runtime::trace::session_destroy,
            "erts_internal":"system_monitor"/1 => $runtime::trace::system_monitor,
            "erts_internal":"system_monitor"/3 => $runtime::trace::system_monitor,
            "erts_trace_cleaner":"check"/0 => $runtime::trace::cleaner_check,
        }
    };
}
