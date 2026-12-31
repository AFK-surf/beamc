//! `OtpBifTable` (`proofs/BeamcProofs/Sim/BeamToSsa/LiftVisibleExports.lean`, README
//! `R-RT-BIFTABLE`): every name `beamc_core::ssa::bifs::resolves_to_bif` accepts, the rows of
//! `BIFS` and `DIRECT_FAST_BIFS`, is registered by the runtime's BIF registry. The compiler keeps
//! such a name out of the program's exports, so a dynamic call (`apply`, `spawn`, `fun M:F/A`) of
//! it must find the BIF. The one exception is `erlang:apply/2,3`: the resolver unwraps them
//! itself (`exports.rs` `resolve_call`, `is_apply`) before it reads the registry or the exports.

use std::collections::BTreeSet;

fn unwrapped_by_resolver(module: &str, function: &str, arity: u8) -> bool {
    module == "erlang" && function == "apply" && (arity == 2 || arity == 3)
}

#[test]
fn every_bif_first_name_is_registered() {
    beamrt::bif::link_all_bif_families();
    let mut missing = Vec::new();
    let rows = beamc_core::ssa::bifs::BIFS.iter().copied().chain(
        beamc_core::ssa::bifs::DIRECT_FAST_BIFS
            .iter()
            .map(|entry| (entry.module, entry.function, entry.arity)),
    );
    for (module, function, arity) in rows {
        assert!(beamc_core::ssa::bifs::resolves_to_bif(module, function, u32::from(arity)));
        let registered = beamrt::bif::lookup(
            beamrt::atom::atom(module),
            beamrt::atom::atom(function),
            usize::from(arity),
        )
        .is_some();
        if !registered && !unwrapped_by_resolver(module, function, arity) {
            missing.push(format!("{module}:{function}/{arity}"));
        }
    }
    assert!(missing.is_empty(), "BIF-first names the runtime does not register: {missing:?}");
}

#[test]
fn every_registered_builtin_has_exactly_one_type_declaration() {
    use beamc_core::ssa::bifs::ROWS;

    beamrt::bif::link_all_bif_families();
    let mut registered: BTreeSet<_> = beamrt::bif::registered()
        .iter()
        .map(|entry| (entry.module, entry.name, entry.arity))
        .collect();
    // The runtime checks the Wasm registry against this same list at compile time.
    registered.extend(
        beamc_wasm_abi::WASM_CRYPTO_BIFS.iter().map(|&(name, arity)| ("crypto", name, arity)),
    );

    let mut names = BTreeSet::new();
    let mut declared = BTreeSet::new();
    for row in ROWS {
        let mfa = (row.module, row.function, row.arity);
        assert!(names.insert(mfa), "duplicate type declaration: {mfa:?}");
        if row.runtime {
            declared.insert(mfa);
        }
    }
    declared.retain(|&(m, f, a)| !unwrapped_by_resolver(m, f, a));
    let missing: Vec<_> = registered.difference(&declared).collect();
    let stale: Vec<_> = declared.difference(&registered).collect();
    assert!(missing.is_empty() && stale.is_empty(), "missing type declarations: {missing:?}; stale type declarations: {stale:?}");
}

macro_rules! override_names {
    ($( $m:literal : $f:literal / $a:literal => $right:ident $implementation:path ),*; ) => {
        [$( ($m, $f, $a) ),*]
    };
}

/// The closed-world overrides are `bif_first` (`beamc_core::ssa::bifs::bif_first`) and registered:
/// the compiler sends a call of one through the runtime resolver (`Callee::Apply`), which takes
/// the builtin ahead of any export, as it does for a dynamic call.
#[test]
fn every_closed_world_override_is_registered_and_bif_first() {
    beamrt::bif::link_all_bif_families();
    let names: &[(&str, &str, u32)] = &beamc_core::closed_world_overrides!(override_names,);
    let mut missing = Vec::new();
    for &(module, function, arity) in names {
        assert!(beamc_core::ssa::bifs::bif_first(module, function, arity), "{module}:{function}/{arity}");
        let registered = beamrt::bif::lookup(
            beamrt::atom::atom(module),
            beamrt::atom::atom(function),
            arity as usize,
        )
        .is_some();
        if !registered {
            missing.push(format!("{module}:{function}/{arity}"));
        }
    }
    assert!(missing.is_empty(), "closed-world overrides the runtime does not register: {missing:?}");
}
