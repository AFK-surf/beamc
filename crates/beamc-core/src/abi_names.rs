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
/// The preloaded terminal NIF, loaded separately from `erl_init:start/2`.
pub const PRIM_TTY_NIF_MODULE: &str = "prim_tty";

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
            "code":"load_binary"/3 => root b_load_binary,
            "code":"is_loaded"/1 => any code_reg::is_loaded,
            "code":"ensure_loaded"/1 => any code_reg::ensure_loaded,
            "code":"get_mode"/0 => any code_reg::get_mode,
            "code":"get_path"/0 => root code_reg::get_path,
            "code":"which"/1 => root code_reg::which,
            "erlang":"garbage_collect"/1 => any process_request::garbage_collect,
            "erlang":"garbage_collect"/2 => any process_request::garbage_collect,
            "code":"lib_dir"/1 => root code_reg::lib_dir,
            "code":"priv_dir"/1 => root code_reg::priv_dir,
            "code":"purge"/1 => root closed_world_bifs::no_old_code,
            "init":"get_arguments"/0 => root bif_apps::init_get_arguments,
            "init":"get_argument"/1 => root bif_apps::init_get_argument,
            "init":"get_plain_arguments"/0 => root b_plain_arguments,
            // The ERTS loader rewrites hibernate/0's recursive BEAM stub.
            "erlang":"hibernate"/0 => any exports::hibernate_wait,
            // A built-in runtime fallback for the preloaded module's NIF stub.
            "prim_tty":"isatty"/1 => root bif_apps::isatty,
            // All callers must use the same runtime representation of a counter.
            "counters":"add"/3 => any bif_ext::counters_add,
            "counters":"get"/2 => any bif_ext::counters_get,
            "counters":"info"/1 => any bif_ext::counters_info,
            "counters":"new"/2 => any b_counters_new,
            "counters":"put"/3 => any bif_ext::counters_put,
            "counters":"sub"/3 => any bif_ext::counters_sub,
            "init":"fetch_loaded"/0 => root code_reg::fetch_loaded,
            "prim_inet":"send"/2 => root net::prim_inet::bif_send2,
            "prim_inet":"send"/3 => root net::prim_inet::bif_send3;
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
/// export-first names (`BOOT_EXPORT_FIRST`, the exact list `resolve_call`'s `boot_export_first`
/// reads) or `code:ensure_loaded/1` (`exports.rs` `resolve_call`). Every closed-world override
/// except those (`prim_inet:send/2,3`, the four `BOOT_EXPORT_FIRST` names, `code:ensure_loaded/1`)
/// meets it; the tests `override_shadowed_*` (here) and `beamrt` `override_shadowed_never_fall_back`
/// check the criterion for every entry. Of the others, the `BOOT_EXPORT_FIRST` names keep their
/// export (the boot runs it, `is_boot_export_first`) and `prim_inet:send/2,3` and
/// `code:ensure_loaded/1` still refuse their module (`exports_override`). OTP runs the `erlang`
/// entries as `erlang.erl` code, `prim_tty:isatty/1` as `prim_tty`'s NIF (its Erlang body is the
/// `nif_error` stub) and the `code` / `init` / `counters` entries as their modules' Erlang code;
/// beamc runs its builtin on both sides (TCB `META-LOAD`).
pub const OVERRIDE_SHADOWED: [(&str, &str, u32); 18] = [
    ("erlang", "garbage_collect", 1),
    ("erlang", "garbage_collect", 2),
    ("erlang", "hibernate", 0),
    ("prim_tty", "isatty", 1),
    ("code", "load_binary", 3),
    ("code", "is_loaded", 1),
    ("code", "get_path", 0),
    ("code", "which", 1),
    ("code", "lib_dir", 1),
    ("code", "priv_dir", 1),
    ("code", "purge", 1),
    ("init", "fetch_loaded", 0),
    ("counters", "add", 3),
    ("counters", "get", 2),
    ("counters", "info", 1),
    ("counters", "new", 2),
    ("counters", "put", 3),
    ("counters", "sub", 3),
];

/// `m:f/a` is in `OVERRIDE_SHADOWED`. Read through `is_closed_world_override`, so that the set is a
/// subset of the overrides by construction (the proofs read that off this function). The module is
/// compared first (`is_shadow_module`): for any other module the answer does not unfold
/// `is_closed_world_override`, which the proofs' kernel evaluation of concrete programs (`cbv`)
/// cannot unfold. No `match` on the arity in this body: Lean's equation generator, which that `cbv`
/// needs, fails on such matches here.
#[allow(clippy::if_same_then_else, clippy::needless_bool)] pub fn is_override_shadowed(module: &str, function: &str, arity: u32) -> bool {
    if is_shadow_module(module) {
        if is_closed_world_override(module, function, arity) {
            override_shadowed_entry(module, function)
        } else {
            false
        }
    } else {
        false
    }
}

/// The modules with an `OVERRIDE_SHADOWED` entry.
#[allow(clippy::if_same_then_else, clippy::needless_bool)] fn is_shadow_module(module: &str) -> bool {
    if module == "erlang" {
        true
    } else if module == "prim_tty" {
        true
    } else if module == "code" {
        true
    } else if module == "init" {
        true
    } else if module == "counters" {
        true
    } else {
        false
    }
}

/// Of the closed-world overrides of a module of `is_shadow_module`, the `OVERRIDE_SHADOWED` ones: all
/// but `code:get_mode/0` and the `init` boot export-first names (`BOOT_EXPORT_FIRST`) and
/// `code:ensure_loaded/1` (the only `code` / `init` overrides of that name, so the arity is not
/// read).
#[allow(clippy::if_same_then_else, clippy::needless_bool)] fn override_shadowed_entry(module: &str, function: &str) -> bool {
    if module == "code" {
        if function == "get_mode" {
            false
        } else if function == "ensure_loaded" {
            false
        } else {
            true
        }
    } else if module == "init" {
        if function == "fetch_loaded" {
            true
        } else {
            false
        }
    } else {
        true
    }
}

/// `m:f/a` is in `BOOT_EXPORT_FIRST`: while the OTP boot's `on_load` gate is enabled `resolve_call`
/// runs the program's export of it before the BIF index (beamrt `boot_export_first`). A module of the
/// certified build may export these (`exports_override` does not refuse them): the export stays
/// visible and the linkage reads the name as not a builtin (`BifFirstExactN`, TCB `R-RT-BIFTABLE`).
#[allow(clippy::if_same_then_else, clippy::needless_bool)] pub fn is_boot_export_first(module: &str, function: &str, arity: u32) -> bool {
    if module == "init" {
        if function == "get_argument" {
            arity == 1
        } else if function == "get_arguments" {
            arity == 0
        } else if function == "get_plain_arguments" {
            arity == 0
        } else {
            false
        }
    } else if module == "code" {
        if function == "get_mode" {
            arity == 0
        } else {
            false
        }
    } else {
        false
    }
}

/// The closed-world overrides the certified build also shadows (`ssa::bifs::export_shadowed_mode`):
/// those neither in `OVERRIDE_SHADOWED` nor OTP boot export-first, today `prim_inet:send/2,3` (its
/// builtin's `Exc::fallback()` would reach the export, but no override builtin is admitted, so the
/// certified gate stops the call first, `R-RT-BIF-GATE`) and `code:ensure_loaded/1` (its
/// export-first branch needs a module whose `on_load` is pending, and the certified build refuses
/// every `on_load` module, `certified_no_on_load`). Derived, not listed: the tests
/// `certified_shadowed_*` check that none is admitted and name the two.
#[allow(clippy::if_same_then_else, clippy::needless_bool)] pub fn is_certified_shadowed(module: &str, function: &str, arity: u32) -> bool {
    if is_certified_shadow_module(module) {
        if is_closed_world_override(module, function, arity) {
            if is_override_shadowed(module, function, arity) {
                false
            } else if is_boot_export_first(module, function, arity) {
                false
            } else {
                true
            }
        } else {
            false
        }
    } else {
        false
    }
}

/// The modules with a closed-world override neither in `OVERRIDE_SHADOWED` nor boot export-first
/// (`is_certified_shadowed` compares the module first, so that for any other module the answer does
/// not unfold `is_closed_world_override`, as `is_override_shadowed` does; the test
/// `certified_shadowed_is_derived_and_not_admitted` checks no override of another module is left).
#[allow(clippy::if_same_then_else, clippy::needless_bool)] fn is_certified_shadow_module(module: &str) -> bool {
    if module == "prim_inet" {
        true
    } else if module == "code" {
        true
    } else {
        false
    }
}

pub fn is_closed_world_override(module: &str, function: &str, arity: u32) -> bool {
    macro_rules! matches_override {
        ($( $m:literal : $f:literal / $a:literal => $right:ident $implementation:path ),*; ) => {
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
            ($( $m:literal : $f:literal / $a:literal => $right:ident $implementation:path ),*; ) => {
                $( if is_override_shadowed($m, $f, $a) { n += 1; } )*
            };
        }
        crate::closed_world_overrides!(count,);
        assert_eq!(n, OVERRIDE_SHADOWED.len());
        assert!(!is_override_shadowed("erlang", "hibernate", 3));
        assert!(!is_override_shadowed("prim_inet", "send", 2));
        assert!(!is_override_shadowed("prim_tty", "isatty", 2));
        assert!(!is_override_shadowed("erlang", "isatty", 1));
        assert!(!is_override_shadowed("code", "get_mode", 0));
        assert!(!is_override_shadowed("code", "ensure_loaded", 1));
        assert!(!is_override_shadowed("init", "get_argument", 1));
        assert!(!is_override_shadowed("code", "which", 2));
    }

    /// Fallback (b): no entry is an OTP boot export-first name nor `code:ensure_loaded/1` (the
    /// only names `resolve_call`'s export-first branch reads), and fallback (a): none is in
    /// `prim_inet`.
    #[test]
    fn override_shadowed_not_boot_export_first() {
        for &(m, f, a) in OVERRIDE_SHADOWED.iter() {
            assert!(!(m == "code" && f == "ensure_loaded"), "{m}:{f}/{a}");
            assert!(m != "prim_inet", "{m}:{f}/{a}");
            assert!(!BOOT_EXPORT_FIRST.iter().any(|&(bm, bf, ba)| bm == m && bf == f && u32::from(ba) == a));
            assert!(!is_boot_export_first(m, f, a), "{m}:{f}/{a}");
        }
    }

    /// `is_boot_export_first` is `BOOT_EXPORT_FIRST`, and every entry is a closed-world override
    /// that `resolves_to_bif` does not take (so its export row stays visible).
    #[test]
    fn boot_export_first_is_the_list() {
        for &(m, f, a) in BOOT_EXPORT_FIRST.iter() {
            assert!(is_boot_export_first(m, f, u32::from(a)), "{m}:{f}/{a}");
            assert!(is_closed_world_override(m, f, u32::from(a)), "{m}:{f}/{a}");
            assert!(!crate::ssa::bifs::resolves_to_bif(m, f, u32::from(a)), "{m}:{f}/{a}");
            assert!(!is_override_shadowed(m, f, u32::from(a)), "{m}:{f}/{a}");
        }
        let mut n = 0;
        macro_rules! count {
            ($( $m:literal : $f:literal / $a:literal => $right:ident $implementation:path ),*; ) => {
                $( if is_boot_export_first($m, $f, $a) { n += 1; } )*
            };
        }
        crate::closed_world_overrides!(count,);
        assert_eq!(n, BOOT_EXPORT_FIRST.len());
        assert!(!is_boot_export_first("init", "get_argument", 0));
        assert!(!is_boot_export_first("code", "get_mode", 1));
    }

    /// No `BOOT_EXPORT_FIRST` name is an admitted builtin (`ADMITTED`, `R-RT-BIF-GATE`). The linkage
    /// reads them as no builtins (`BifFirstExactN`'s boot clause); where beamrt reaches their builtin
    /// anyway (no OTP boot mark, or no export), the certified gate stops it before it runs. Admitting
    /// one would run it instead: that needs a `boot` argument to `BifFirstExactN` first (V5 12-20).
    /// No name the source side replaces by beamc's builtin while OTP runs Erlang code (or a NIF) is
    /// admitted: the `OVERRIDE_SHADOWED` entries, the `DIRECT_FAST_BIFS` and the three
    /// `erlang:system_monitor/0,1,2` wrappers (TCB `META-LOAD`, "no certified program reaches one").
    /// In a certified image a call of one stops at the gate (`R-RT-BIF-GATE`); admitting one first
    /// needs the statement that its builtin behaves as OTP's code for it (V5 12-20).
    #[test]
    fn builtins_standing_in_for_otp_code_are_not_admitted() {
        use crate::mach_verify::linear::table::f0_builtin;
        for &(m, f, a) in OVERRIDE_SHADOWED.iter() {
            assert!(!f0_builtin(m, f, a as usize), "{m}:{f}/{a}");
        }
        for e in crate::ssa::bifs::DIRECT_FAST_BIFS.iter() {
            assert!(!f0_builtin(e.module, e.function, e.arity as usize), "{}:{}/{}", e.module, e.function, e.arity);
        }
        for a in 0..3 {
            assert!(!f0_builtin("erlang", "system_monitor", a), "erlang:system_monitor/{a}");
        }
    }

    /// `is_certified_shadowed` is exactly `prim_inet:send/2,3` and `code:ensure_loaded/1` today, and
    /// none of its names is admitted (the gate stops them in a certified image, `R-RT-BIF-GATE`):
    /// admitting one takes it out of the certified shadow set only together with a statement of its
    /// fallback (V5 12-20).
    #[test]
    fn certified_shadowed_is_derived_and_not_admitted() {
        let mut names = alloc::vec::Vec::new();
        macro_rules! collect {
            ($( $m:literal : $f:literal / $a:literal => $right:ident $implementation:path ),*; ) => {
                $( if is_certified_shadowed($m, $f, $a) { names.push(($m, $f, $a)); } )*
            };
        }
        crate::closed_world_overrides!(collect,);
        names.sort();
        assert_eq!(names, alloc::vec![("code", "ensure_loaded", 1), ("prim_inet", "send", 2), ("prim_inet", "send", 3)]);
        for &(m, f, a) in names.iter() {
            assert!(!crate::mach_verify::linear::table::f0_builtin(m, f, a as usize), "{m}:{f}/{a}");
            assert!(crate::ssa::bifs::export_shadowed_mode(crate::build_mode::CERTIFIED_BUILD, m, f, a));
            assert!(!crate::ssa::bifs::export_shadowed_mode(0, m, f, a));
        }
        assert!(!is_certified_shadowed("init", "get_argument", 1));
        assert!(!is_certified_shadowed("code", "which", 1));
        assert!(!is_certified_shadowed("lists", "reverse", 2));
    }

    #[test]
    fn boot_export_first_names_are_not_admitted() {
        for &(m, f, a) in BOOT_EXPORT_FIRST.iter() {
            assert!(!crate::mach_verify::linear::table::f0_builtin(m, f, a as usize), "{m}:{f}/{a}");
        }
    }
}
