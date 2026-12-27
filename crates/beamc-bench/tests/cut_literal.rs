//! A literal's address on the cut route (`CUT_LITERAL_LEA`): compiled functions that take one are
//! accepted (including an exported fun of arity below 256), and refused once the literal holds an
//! exported fun of arity 256 or more, a native record, or is not the source's.
use beamc_bench::headline::{selected_program, Selected};
use beamc_core::certcheck::CC_END;
use beamc_core::certcheck_mach::{check_program_cut, CUT_LITERAL_LEA};
use beamc_core::certfmt::Cert;
use beamc_core::mach::{MachOp, SymRef};
use beamc_core::mach_verify::cert::literal_leas;
use beamc_core::opt_verify::VALID;
use beamc_core::ssa::LitNode;
use beamc_core::witness::ValFact;
use beamc_core::Target;

const T: Target = Target::LinuxX86_64;

/// `fixtures/cut_literal.erl`, compiled.
const BEAM: &[u8] = include_bytes!("fixtures/cut_literal.beam");

fn select() -> Selected {
    selected_program(&[BEAM], T, |b, c| beamc_oracle::analyze_program_for(b, c, T)).unwrap()
}

fn sigs(s: &Selected) -> Vec<(u32, u32)> {
    s.mach.functions.iter().map(|m| (m.nparams, m.nrets)).collect()
}

fn certs(s: &Selected) -> Vec<Cert> {
    let sigs = sigs(s);
    let one = |i: usize| {
        let vals = vec![ValFact::Any; s.low.functions[i].ssa.val_types.len()];
        beamc_oracle::cut_cert::cert_for(&s.low, i, &s.mach.functions[i], &sigs, &vals).unwrap()
    };
    (0..sigs.len()).map(one).collect()
}

fn id(s: &Selected, name: &str) -> usize {
    let is = |i: &usize| s.low.atom_table[s.low.functions[*i].ssa.fun_atom as usize] == name;
    (0..s.low.functions.len()).find(is).unwrap()
}

#[test]
fn a_covered_literals_address_is_accepted() {
    let mut s = select();
    let c = certs(&s);
    for name in ["t", "n"] {
        assert_eq!(literal_leas(&s.mach.functions[id(&s, name)]).len(), 1, "{name}");
    }
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &c), (c.len(), VALID));
    // An exported fun of arity below 256 is accepted; arity 256 or more and a native record are
    // refused.
    let t = id(&s, "t");
    let lit = literal_leas(&s.mach.functions[t])[0] as usize;
    let LitNode::Tuple(ids) = &s.low.literals[lit] else { panic!("{:?}", s.low.literals[lit]) };
    let child = ids[0] as usize;
    s.low.literals[child] = LitNode::ExternalFun { mod_atom: 0, fun_atom: 0, arity: 0 };
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &c), (c.len(), VALID));
    s.low.literals[child] = LitNode::ExternalFun { mod_atom: 0, fun_atom: 0, arity: 256 };
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &c), (t, CUT_LITERAL_LEA));
    s.low.literals[child] = LitNode::NativeRecord {
        mod_atom: 0,
        name_atom: 0,
        exported: false,
        field_atoms: vec![],
        values: vec![],
    };
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &c), (t, CUT_LITERAL_LEA));
}

/// The code of `t` with the address of another covered literal is not `t`'s code.
#[test]
fn another_literals_address_is_refused() {
    let mut s = select();
    let (t, n) = (id(&s, "t"), id(&s, "n"));
    let (own, other) = (literal_leas(&s.mach.functions[t])[0], literal_leas(&s.mach.functions[n])[0]);
    assert_ne!(own, other);
    let c = certs(&s);
    for op in &mut s.mach.functions[t].ops {
        if let MachOp::LeaSym { sym: SymRef::Literal(l), .. } = op {
            *l = other;
        }
    }
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &c), (t, CC_END));
}
