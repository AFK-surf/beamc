//! `beamc_core::safety` against code no compiler of Erlang makes, and against an oracle that lies.

use beamc_core::beam::{self, BeamProgram};
use beamc_core::safety::bifs::Bifs;
use beamc_core::safety::flow::Calls;
use beamc_core::safety::ty::{Types, ANY};
use beamc_core::safety::{self};
use beamc_core::ssa::{self, SsaProgram};
use beamc_oracle::safety::{prove, solve};

fn lifted(code: &[u8]) -> SsaProgram {
    let m = beam::decode_module(code).expect("decode");
    ssa::lift_program(&BeamProgram { modules: vec![m] }).expect("lift")
}

fn hostile() -> SsaProgram {
    lifted(include_bytes!("safety_fixtures/hostile.code"))
}

fn name(p: &SsaProgram, f: usize) -> &str {
    &p.atom_table[p.functions[f].fun_atom as usize]
}

/// Every function the check refuses.
fn refused(p: &SsaProgram, claims: &[Calls], types: &Types) -> Vec<String> {
    let (bifs, root) = (Bifs::new(p), safety::roots(p));
    let mut types = types.clone();
    let mut out = Vec::new();
    for f in 0..p.functions.len() {
        if safety::check(p, &bifs, &root, claims, &mut types, f, f + 1).is_err() {
            out.push(name(p, f).to_string());
        }
    }
    out
}

#[test]
fn exactly_the_unsafe_functions_are_refused() {
    let p = hostile();
    let found = solve(&p, &Bifs::new(&p), &safety::roots(&p));
    let bad: Vec<_> =
        (0..p.functions.len()).map(|f| name(&p, f)).filter(|n| n.split('_').any(|w| w == "bad")).collect();
    assert_eq!(bad.len(), 31);
    assert_eq!(refused(&p, &found.claims, &found.types), bad);
}

#[test]
fn the_error_names_the_first_unsafe_function() {
    let e = prove(&hostile(), 4).unwrap_err();
    assert!(e.message.starts_with("hostile:bad_element_of_anything/1 is not memory safe"), "{}", e.message);
    assert!(e.message.ends_with("it is `any`"), "{}", e.message);
}

/// The claims are checked where they are used and where they are made: whatever the oracle says
/// of a private function, that function or a caller of it is refused.
#[test]
fn a_lying_oracle_is_not_believed() {
    let p = hostile();
    let found = solve(&p, &Bifs::new(&p), &safety::roots(&p));
    let at = |n: &str| (0..p.functions.len()).find(|f| name(&p, *f) == n).unwrap();
    let (callee, caller) = (at("private_bad_second_of_pair"), at("calls_second_of_pair"));

    // That it is only called with pairs.
    let mut types = found.types.clone();
    let pair = types.tuple(vec![ANY, ANY]);
    let mut claims = found.claims.clone();
    claims[callee].general.as_mut().unwrap().params = vec![pair];
    let now = refused(&p, &claims, &types);
    assert!(!now.contains(&name(&p, callee).to_string()));
    assert!(now.contains(&name(&p, caller).to_string()));

    // That it is never called.
    claims[callee] = Calls::default();
    assert!(refused(&p, &claims, &types).contains(&name(&p, caller).to_string()));

    // That an exported function is never called.
    claims[caller] = Calls::default();
    assert!(refused(&p, &claims, &types).contains(&name(&p, caller).to_string()));

    // That a function returns only pairs.
    let maybe = at("private_ok_maybe_pair");
    let mut claims = found.claims.clone();
    for a in &mut claims[maybe].general.as_mut().unwrap().answers {
        a.ret = pair;
    }
    let now = refused(&p, &claims, &types);
    assert!(now.contains(&name(&p, maybe).to_string()));
}

/// What is known of a function by its name has to be shown of the code there is by that name.
#[test]
fn a_false_lists_module_is_not_believed() {
    let p = lifted(include_bytes!("safety_fixtures/lists.code"));
    let bifs = Bifs::new(&p);
    let mut found = solve(&p, &bifs, &safety::roots(&p));
    let rows = safety::proved_rows(&p, &bifs, &found.claims, &mut found.types);
    assert_eq!(p.functions.iter().map(|f| f.arity).collect::<Vec<_>>(), [2]);
    assert_eq!(rows, [u32::MAX]);
}
