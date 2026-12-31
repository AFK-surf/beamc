//! `facts::safe` against code no compiler of Erlang makes, and against an oracle that lies.

use beamc_core::beam::{self, BeamProgram};
use beamc_core::opt::facts::bifs::{Bifs, Called};
use beamc_core::opt::facts::fine::{self, Calls, Claims, Shape};
use beamc_core::opt::facts::safe::{self, Proof, Safety};
use beamc_core::opt::facts::types::{Types, ANY, NONE};
use beamc_core::opt::facts::{self, Facts};
use beamc_core::ssa::{self, SsaProgram};
use beamc_oracle::type_infer::fine::{prove, solve};

/// A program, and what the optimizer knows of it.
fn lifted(code: &[u8]) -> (SsaProgram, Facts) {
    let beam = BeamProgram { modules: vec![beam::decode_module(code).expect("decode")] };
    let p = ssa::lift_program(&beam).expect("lift");
    let facts = facts::check(&p, &beamc_oracle::infer_values(&beam, &p).1);
    (p, facts)
}

fn hostile() -> (SsaProgram, Facts) {
    lifted(include_bytes!("safety_fixtures/hostile.code"))
}

/// Modules that call themselves what they are not.
fn lists() -> (SsaProgram, Facts) {
    lifted(include_bytes!("safety_fixtures/lists.code"))
}

fn maps() -> (SsaProgram, Facts) {
    lifted(include_bytes!("safety_fixtures/maps.code"))
}

fn name(p: &SsaProgram, f: usize) -> &str {
    &p.atom_table[p.functions[f].fun_atom as usize]
}

/// Every function the check refuses.
fn refused(p: &SsaProgram, facts: &Facts, claims: &[Calls], types: &Types) -> Vec<String> {
    let (bifs, root) = (Bifs::new(p), safe::roots(p));
    let mut types = types.clone();
    let found = Safety { types: types.clone(), claims: claims.to_vec() };
    let proof = Proof::new(p, &bifs, facts, &root, &found);
    let mut out = Vec::new();
    for f in 0..p.functions.len() {
        if proof.check(&mut types, f, f + 1).is_err() {
            out.push(name(p, f).to_string());
        }
    }
    out
}

#[test]
fn exactly_the_unsafe_functions_are_refused() {
    let (mut bad, mut found_bad) = (Vec::new(), Vec::new());
    for (p, facts) in [hostile(), lists(), maps()] {
        let found = solve(&p, &Bifs::new(&p), &facts, &safe::roots(&p));
        bad.extend(
            (0..p.functions.len()).map(|f| name(&p, f).to_string()).filter(|n| n.split('_').any(|w| w == "bad")),
        );
        found_bad.extend(refused(&p, &facts, &found.claims, &found.types));
    }
    assert_eq!(bad.len(), 40);
    assert_eq!(found_bad, bad);
}

/// What a test told of a value holds whatever was known of the value when the solver first came to
/// the test, and however often it had to come back.
#[test]
fn the_order_things_are_learned_in_does_not_matter() {
    let (p, facts) = lifted(include_bytes!("safety_fixtures/grows.code"));
    let found = solve(&p, &Bifs::new(&p), &facts, &safe::roots(&p));
    assert!(found.claims.iter().all(|c| c.general.is_some()), "not every function is called");
    assert_eq!(refused(&p, &facts, &found.claims, &found.types), Vec::<String>::new());
}

#[test]
fn the_error_names_the_first_unsafe_function() {
    let (p, facts) = hostile();
    let e = prove(&p, &facts, 4).unwrap_err();
    assert!(e.message.starts_with("hostile:bad_element_of_anything/1 is not memory safe"), "{}", e.message);
    assert!(e.message.ends_with("it is `any`"), "{}", e.message);
}

/// The claims are checked where they are used and where they are made: whatever the oracle says
/// of a private function, that function or a caller of it is refused.
#[test]
fn a_lying_oracle_is_not_believed() {
    let (p, facts) = hostile();
    let found = solve(&p, &Bifs::new(&p), &facts, &safe::roots(&p));
    let at = |n: &str| (0..p.functions.len()).find(|f| name(&p, *f) == n).unwrap();
    let (callee, caller) = (at("private_bad_second_of_pair"), at("calls_second_of_pair"));

    // That it is only called with pairs.
    let mut types = found.types.clone();
    let pair = types.tuple(vec![ANY, ANY]);
    let mut claims = found.claims.clone();
    let lie = claims[callee].general.as_mut().unwrap();
    lie.params = vec![pair];
    lie.local.vals[p.functions[callee].blocks[0].params[0].0 as usize] = pair;
    let now = refused(&p, &facts, &claims, &types);
    assert!(!now.contains(&name(&p, callee).to_string()));
    assert!(now.contains(&name(&p, caller).to_string()));

    // That it is never called.
    claims[callee] = Calls::default();
    assert!(refused(&p, &facts, &claims, &types).contains(&name(&p, caller).to_string()));

    // That an exported function is never called.
    claims[caller] = Calls::default();
    assert!(refused(&p, &facts, &claims, &types).contains(&name(&p, caller).to_string()));

    // That a function returns only pairs.
    let maybe = at("private_ok_maybe_pair");
    let mut claims = found.claims.clone();
    for a in &mut claims[maybe].general.as_mut().unwrap().answers {
        a.ret = pair;
    }
    let now = refused(&p, &facts, &claims, &types);
    assert!(now.contains(&name(&p, maybe).to_string()));
}

/// Whatever is left out of what is claimed inside a function is missed.
#[test]
fn a_certificate_says_no_less_than_is_true() {
    let (p, facts) = hostile();
    let (bifs, root) = (Bifs::new(&p), safe::roots(&p));
    let found = solve(&p, &bifs, &facts, &root);
    let proof = Proof::new(&p, &bifs, &facts, &root, &found);
    let program = proof.program();
    let (t, lits) = (&mut found.types.clone(), &mut Vec::new());
    let mut lies = 0;
    for f in 0..p.functions.len() {
        let Some(claims) = &found.claims[f].general else { continue };
        let shape = Shape::new(&p.functions[f]);
        if fine::check(&program, t, lits, f, &shape, claims).violation.is_some() {
            continue;
        }
        let mut missed = |lie: &Claims, what: String| {
            lies += 1;
            assert!(fine::check(&program, t, lits, f, &shape, lie).violation.is_some(), "{} {what}", name(&p, f));
        };
        for v in 0..claims.local.vals.len() {
            if claims.local.vals[v] != NONE {
                let mut lie = claims.clone();
                lie.local.vals[v] = NONE;
                missed(&lie, format!("value {v}"));
            }
        }
        for b in 0..claims.local.known.len() {
            let Some(known) = &claims.local.known[b] else { continue };
            let mut lie = claims.clone();
            lie.local.known[b] = None;
            missed(&lie, format!("block {b}"));
            for k in 0..known.len() {
                let mut lie = claims.clone();
                lie.local.known[b].as_mut().unwrap()[k].1 = NONE;
                missed(&lie, format!("block {b}, known {k}"));
                lie.local.known[b].as_mut().unwrap()[k].0 = u32::MAX;
                missed(&lie, format!("block {b}, known {k} of no value"));
            }
        }
    }
    assert!(lies > 200, "{lies}");
}

/// What is known of a function by its name has to be shown of the code there is by that name.
#[test]
fn a_false_module_is_not_believed() {
    for ((p, facts), proved) in [(lists(), "append"), (maps(), "filter")] {
        let bifs = Bifs::new(&p);
        let mut found = solve(&p, &bifs, &facts, &safe::roots(&p));
        let rows = safe::proved_rows(&p, &bifs, &found.claims, &mut found.types);
        let proved_of: Vec<_> = (0..rows.len()).filter(|&f| rows[f] != u32::MAX).map(|f| name(&p, f)).collect();
        assert_eq!(proved_of, [proved]);
    }
}

#[test]
fn a_library_summary_does_not_supply_an_absent_runtime_function() {
    let (mut p, _) = hostile();
    let mut atom = |value: &str| {
        if let Some(at) = p.atom_table.iter().position(|name| name == value) {
            return at as u32;
        }
        let at = p.atom_table.len() as u32;
        p.atom_table.push(value.into());
        at
    };
    let lists = atom("lists");
    let map = atom("map");
    let hostile = atom("hostile");
    let tty = atom("prim_tty");
    let erlang = atom("erlang");
    let is_builtin = atom("is_builtin");
    let bifs = Bifs::new(&p);
    assert_eq!(bifs.built_in(lists, map, 2), None);
    assert_eq!(bifs.called(lists, map, 2), Called::Missing);
    assert_eq!(bifs.called(hostile, map, 2), Called::Unknown);
    assert_eq!(bifs.called(tty, map, 2), Called::Unknown);
    assert_ne!(bifs.called(erlang, is_builtin, 3), Called::Missing);
}

/// The same of more functions that no compiler makes (`safety_fixtures/audit.S`).
#[test]
fn exactly_the_unsafe_of_more_functions_are_refused() {
    let (p, facts) = lifted(include_bytes!("safety_fixtures/audit.code"));
    let found = solve(&p, &Bifs::new(&p), &facts, &safe::roots(&p));
    let bad: Vec<_> = (0..p.functions.len()).map(|f| name(&p, f).to_string()).filter(|n| n.starts_with("bad_")).collect();
    assert_eq!(refused(&p, &facts, &found.claims, &found.types), bad);
}

/// `opt::wf` lets a function jump to its own entry: its parameters are then not always what it was
/// called with, and say nothing of the caller's arguments.
#[test]
fn what_a_function_that_jumps_to_its_entry_says_of_its_arguments() {
    let (mut p, _) = lifted(include_bytes!("safety_fixtures/audit.code"));
    let f = (0..p.functions.len()).find(|f| name(&p, *f) == "private_ok_calls_itself").unwrap();
    let me = p.functions[f].id;
    let mut jumps = 0;
    for block in &mut p.functions[f].blocks {
        if let ssa::SsaTerm::TailCallDirect { callee, args } = &block.term {
            assert_eq!(*callee, me);
            block.term = ssa::SsaTerm::Jump { target: ssa::BlockId(0), args: args.clone() };
            jumps += 1;
        }
    }
    assert_eq!(jumps, 1);
    beamc_core::opt::wf::check_function(&p, f).expect("well-formed");
    let facts = Facts::all_any(&p);
    let found = solve(&p, &Bifs::new(&p), &facts, &safe::roots(&p));
    let refused = refused(&p, &facts, &found.claims, &found.types);
    assert!(refused.contains(&"bad_argument_of_one_that_calls_itself".to_string()), "{refused:?}");
}
