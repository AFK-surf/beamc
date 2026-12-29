//! Dump the two builtin tables a dynamic call `M:F/A` is resolved against, for the three-way
//! comparison with OTP 29.1.2 (`scripts/bif-resolution/compare.py`). Measurement only.
//!
//! * `R <module> <function> <arity> <family> <bif_first>`: every builtin beamrt registers with
//!   every family linked (`bif::link_all_bif_families`, a superset of any image's), and whether
//!   the resolver takes it ahead of an export (`ssa::bifs::bif_first`, what `exports.rs`
//!   `choose_target` reads). A registered name that is not `bif_first` is reached only when the
//!   program exports no such function (the fallback class).
//! * `C <table> <module> <function> <arity>`: the compiler's rows: `bifs` (`ssa::bifs::BIFS`, OTP's
//!   `erlang:is_builtin/3` set), `direct_fast` (`DIRECT_FAST_BIFS`), `override`
//!   (`abi_names::closed_world_overrides!`), `admitted` (`mach_verify::linear::table::ADMITTED`,
//!   the builtins certified code may call) and `wrapper` (`beamrt::bif_apps::OTP_ERLANG_WRAPPERS`:
//!   rows of `BIFS` that OTP 29 defines in Erlang, for which beamrt's `erlang:is_builtin/3` answers
//!   `false` as OTP does while running the builtin).
//!
//! Names are written as hex of their UTF-8 bytes (module and function).
//! usage: bif-resolution-dump > tables.tsv
use beamc_core::ssa::bifs;

fn hex(s: &str) -> String {
    s.bytes().map(|b| format!("{b:02x}")).collect()
}

macro_rules! override_names {
    ($( $m:literal : $f:literal / $a:literal => $right:ident $implementation:path ),*; ) => {
        [$( ($m, $f, $a) ),*]
    };
}

fn main() {
    beamrt::bif::link_all_bif_families();
    for e in beamrt::bif::registered() {
        let first = bifs::bif_first(e.module, e.name, u32::from(e.arity));
        println!(
            "R\t{}\t{}\t{}\t{}\t{}",
            hex(e.module),
            hex(e.name),
            e.arity,
            u8::from(e.family),
            u8::from(first)
        );
    }
    for (m, f, a) in bifs::BIFS {
        println!("C\tbifs\t{}\t{}\t{a}", hex(m), hex(f));
    }
    for e in bifs::DIRECT_FAST_BIFS {
        println!("C\tdirect_fast\t{}\t{}\t{}", hex(e.module), hex(e.function), e.arity);
    }
    let overrides: &[(&str, &str, u32)] = &beamc_core::closed_world_overrides!(override_names,);
    for &(m, f, a) in overrides {
        println!("C\toverride\t{}\t{}\t{a}", hex(m), hex(f));
    }
    for (m, f, a) in beamrt::bif_apps::OTP_ERLANG_WRAPPERS {
        println!("C\twrapper\t{}\t{}\t{a}", hex(m), hex(f));
    }
    for e in beamc_core::mach_verify::linear::table::ADMITTED {
        println!("C\tadmitted\t{}\t{}\t{}", hex(e.module), hex(e.function), e.arity);
    }
}
