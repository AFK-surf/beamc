//! Static link metadata outside the Charon/Aeneas slices.

use crate::abi;

#[derive(Clone, Copy)]
pub(crate) struct AtomName {
    pub(crate) name: &'static str,
}

macro_rules! well_known_atoms {
    ($(($id:path, $name:literal),)+) => {
        /// Names of the frozen well-known atoms, indexed by their ABI ids.
        pub const WELL_KNOWN_ATOM_NAMES: [&str; abi::WELL_KNOWN_ATOM_COUNT as usize] = [$($name),+];
        pub(crate) const WELL_KNOWN_ATOMS: [AtomName; abi::WELL_KNOWN_ATOM_COUNT as usize] =
            [$(AtomName { name: $name }),+];
        const _: () = {
            let mut next = 0;
            $(assert!($id as usize == next); next += 1;)+
            assert!(next == abi::WELL_KNOWN_ATOM_COUNT as usize);
        };
    };
}

well_known_atoms! {
    (abi::ATOM_FALSE, "false"),
    (abi::ATOM_TRUE, "true"),
    (abi::ATOM_OK, "ok"),
    (abi::ATOM_ERROR, "error"),
    (abi::ATOM_UNDEFINED, "undefined"),
    (abi::ATOM_BADARG, "badarg"),
    (abi::ATOM_BADARITH, "badarith"),
    (abi::ATOM_BADMATCH, "badmatch"),
    (abi::ATOM_FUNCTION_CLAUSE, "function_clause"),
    (abi::ATOM_CASE_CLAUSE, "case_clause"),
    (abi::ATOM_IF_CLAUSE, "if_clause"),
    (abi::ATOM_UNDEF, "undef"),
    (abi::ATOM_BADARITY, "badarity"),
    (abi::ATOM_BADFUN, "badfun"),
    (abi::ATOM_BADMAP, "badmap"),
    (abi::ATOM_BADKEY, "badkey"),
    (abi::ATOM_BADRECORD, "badrecord"),
    (abi::ATOM_SYSTEM_LIMIT, "system_limit"),
    (abi::ATOM_NORMAL, "normal"),
    (abi::ATOM_KILL, "kill"),
    (abi::ATOM_KILLED, "killed"),
    (abi::ATOM_EXIT, "exit"),
    (abi::ATOM_THROW, "throw"),
    (abi::ATOM_NIL, "nil"),
    (abi::ATOM_DYNAMIC_CODE_DISABLED, "dynamic_code_loading_disabled"),
}

/// Program descriptor symbol handed to `beamrt_entry_main` by the generated `main`.
pub const PROGRAM_DESC_SYMBOL: &str = "beamc_program_desc";
/// Little-endian magic for the v1 program descriptor (`beamc\0\0\x01`).
pub const PROGRAM_DESC_MAGIC: u64 = u64::from_le_bytes(*b"beamc\0\0\x01");

/// The `on_load/0` calls of OTP 29.1.2's `erl_init:start/2` (`erts/preloaded/src/erl_init.erl`,
/// lines 37-48 at tag `OTP-29.1.2`; compare when moving to another OTP release), in its order.
/// The first [`ERL_INIT_UNCONDITIONAL`] are unconditional; the network pair runs only when
/// `prim_socket` is loaded. The driver requires `erl_init` and the unconditional ones among
/// the inputs of an OTP boot; beamrt calls the linked ones for a program that does not boot
/// OTP.
pub const ERL_INIT_ON_LOADS: [&str; 6] =
    ["zlib", "erl_tracer", "prim_buffer", "prim_file", "prim_socket", "prim_net"];
/// How many of [`ERL_INIT_ON_LOADS`] `erl_init:start/2` calls whatever is loaded.
pub const ERL_INIT_UNCONDITIONAL: usize = 4;

/// Version bit for the family table after `entry_arity` (see [`bif_family`]).
/// Older descriptors omit the debug and control families.
pub const PROGRAM_DESC_FLAG_BIF_FAMILIES: u64 = 1 << 50;

/// The calls `resolve_call` sends to the program's own export before the BIF index while the
/// OTP boot's `on_load` gate is enabled: `init` and `code` define them in Erlang, and the boot
/// must run that definition, not a runtime builtin of the same name. One list for the runtime's
/// check and the proofs' model of it (P1, override names).
pub const BOOT_EXPORT_FIRST: &[(&str, &str, u8)] = &[
    ("init", "get_argument", 1),
    ("init", "get_arguments", 0),
    ("init", "get_plain_arguments", 0),
    ("code", "get_mode", 0),
];

pub mod bif_family;
pub mod tables;
pub mod desc_mode;
pub mod term_layout;
pub mod native_thunk;
pub mod direct_bif;
pub mod nif;

/// High bit of the primitive argument-count word. A failed match goes to a
/// regular CFG edge without materializing an exception.
pub const PRIM_BRANCH_ONLY: u64 = 1 << 32;


// These OTP entry points must use the runtime implementation even when their
// Erlang definitions are linked into a closed-world program.
// Share the overridden MFAs between the compiler and the runtime registry.
#[doc(hidden)]
#[macro_export]
macro_rules! closed_world_overrides {
    ($expand:ident, $($other:tt)*) => {
        $expand! {
            "code":"load_binary"/3 => b_load_binary,
            "code":"is_loaded"/1 => code_reg::is_loaded,
            "code":"ensure_loaded"/1 => code_reg::ensure_loaded,
            "code":"get_mode"/0 => code_reg::get_mode,
            "code":"get_path"/0 => code_reg::get_path,
            "code":"which"/1 => code_reg::which,
            "erlang":"garbage_collect"/1 => process_request::garbage_collect,
            "erlang":"garbage_collect"/2 => process_request::garbage_collect,
            "code":"lib_dir"/1 => code_reg::lib_dir,
            "code":"priv_dir"/1 => code_reg::priv_dir,
            "code":"purge"/1 => closed_world_bifs::no_old_code,
            "init":"get_arguments"/0 => bif_apps::init_get_arguments,
            "init":"get_argument"/1 => bif_apps::init_get_argument,
            "init":"get_plain_arguments"/0 => b_plain_arguments,
            // The ERTS loader rewrites hibernate/0's recursive BEAM stub.
            "erlang":"hibernate"/0 => exports::hibernate_wait,
            // A built-in runtime fallback for the preloaded module's NIF stub.
            "prim_tty":"isatty"/1 => bif_apps::isatty,
            // All callers must use the same runtime representation of a counter.
            "counters":"add"/3 => bif_ext::counters_add,
            "counters":"get"/2 => bif_ext::counters_get,
            "counters":"info"/1 => bif_ext::counters_info,
            "counters":"new"/2 => b_counters_new,
            "counters":"put"/3 => bif_ext::counters_put,
            "counters":"sub"/3 => bif_ext::counters_sub,
            "init":"fetch_loaded"/0 => code_reg::fetch_loaded,
            "prim_inet":"send"/2 => net::prim_inet::bif_send2,
            "prim_inet":"send"/3 => net::prim_inet::bif_send3;
            $($other)*
        }
    };
}

/// The closed-world overrides whose own export a program may carry in the certified build: the
/// lifter drops the export (`ssa::program::visible_exports` through `ssa::bifs::export_shadowed`) and
/// the reference semantics resolves the name as outside the program (`LiftSourceNames.bifShadowed`,
/// the same extracted function), as beamrt does. Criterion: beamrt never resolves these names to the
/// program's export, on neither of its two export fallbacks: (a) a builtin's `Exc::fallback()`
/// (`exports.rs` `run_bif_xregs`; only `net/prim_inet.rs` builds one) and (b) the OTP boot's
/// export-first names (`BOOT_EXPORT_FIRST`, `init` / `code` only) or `code:ensure_loaded/1`
/// (`exports.rs` `resolve_call`). `erlang:garbage_collect/1,2` (`process_request::garbage_collect`),
/// `erlang:hibernate/0` (`exports::hibernate_wait`) and `prim_tty:isatty/1` (`bif_apps::isatty`) meet
/// it; the tests `override_shadowed_*` (here) and `beamrt` `override_shadowed_never_fall_back` check
/// the criterion for every entry. Every other override name still refuses its module
/// (`exports_override`). OTP runs the first three as `erlang.erl` code and `prim_tty:isatty/1` as
/// `prim_tty`'s NIF (its Erlang body is the `nif_error` stub); beamc runs its builtin on both sides
/// (TCB `META-LOAD`).
pub const OVERRIDE_SHADOWED: [(&str, &str, u32); 4] = [
    ("erlang", "garbage_collect", 1),
    ("erlang", "garbage_collect", 2),
    ("erlang", "hibernate", 0),
    ("prim_tty", "isatty", 1),
];

/// `m:f/a` is in `OVERRIDE_SHADOWED`. Read through `is_closed_world_override`, so that the set is a
/// subset of the overrides by construction (the proofs read that off this function). The module is
/// compared first (`erlang`, then `prim_tty`): for any other module the answer does not unfold
/// `is_closed_world_override`, which the proofs' kernel evaluation of concrete programs (`cbv`)
/// cannot unfold.
pub fn is_override_shadowed(module: &str, function: &str, arity: u32) -> bool {
    if module == "erlang" {
        if is_closed_world_override(module, function, arity) {
            erlang_override_shadowed(function, arity)
        } else {
            false
        }
    } else if module == "prim_tty" {
        if is_closed_world_override(module, function, arity) {
            prim_tty_override_shadowed(function, arity)
        } else {
            false
        }
    } else {
        false
    }
}

/// The `erlang` entries of `OVERRIDE_SHADOWED`, by function and arity. A function of its own so that
/// `is_override_shadowed` holds no `match` on the arity (Lean's equation generator, which the proofs'
/// `cbv` of concrete programs needs, fails on two such matches in one body).
fn erlang_override_shadowed(function: &str, arity: u32) -> bool {
    matches!((function, arity), ("garbage_collect", 1) | ("garbage_collect", 2) | ("hibernate", 0))
}

/// The `prim_tty` entry of `OVERRIDE_SHADOWED`, by function and arity (see `erlang_override_shadowed`).
fn prim_tty_override_shadowed(function: &str, arity: u32) -> bool {
    matches!((function, arity), ("isatty", 1))
}

pub fn is_closed_world_override(module: &str, function: &str, arity: u32) -> bool {
    macro_rules! matches_override {
        ($( $m:literal : $f:literal / $a:literal => $implementation:path ),*; ) => {
            matches!((module, function, arity), $( ($m, $f, $a) )|*)
        };
    }
    crate::closed_world_overrides!(matches_override,)
}

/// The same startup descriptor layout, with paged stack maps. Older runtimes
/// reject this magic before reading a table they cannot interpret.
pub const PROGRAM_DESC_MAGIC_PAGED_STACK_MAPS: u64 = u64::from_le_bytes(*b"beamc\0\0\x02");

#[cfg(test)]
mod override_shadowed_tests {
    use super::*;

    /// The table and the predicate name the same entries, each a closed-world override.
    #[test]
    fn override_shadowed_table_is_the_predicate() {
        for &(m, f, a) in OVERRIDE_SHADOWED.iter() {
            assert!(is_override_shadowed(m, f, a), "{m}:{f}/{a}");
            assert!(is_closed_world_override(m, f, a), "{m}:{f}/{a}");
        }
        let mut n = 0;
        macro_rules! count {
            ($( $m:literal : $f:literal / $a:literal => $implementation:path ),*; ) => {
                $( if is_override_shadowed($m, $f, $a) { n += 1; } )*
            };
        }
        crate::closed_world_overrides!(count,);
        assert_eq!(n, OVERRIDE_SHADOWED.len());
        assert!(!is_override_shadowed("erlang", "hibernate", 3));
        assert!(!is_override_shadowed("prim_inet", "send", 2));
        assert!(!is_override_shadowed("prim_tty", "isatty", 2));
        assert!(!is_override_shadowed("erlang", "isatty", 1));
    }

    /// Fallback (b): no entry is an OTP boot export-first name, nor `code:ensure_loaded/1`, nor in
    /// module `init` / `code` (the only modules `resolve_call`'s export-first branch reads).
    #[test]
    fn override_shadowed_not_boot_export_first() {
        for &(m, f, a) in OVERRIDE_SHADOWED.iter() {
            assert!(m != "init" && m != "code", "{m}:{f}/{a}");
            assert!(!BOOT_EXPORT_FIRST.iter().any(|&(bm, bf, ba)| bm == m && bf == f && u32::from(ba) == a));
        }
    }
}
