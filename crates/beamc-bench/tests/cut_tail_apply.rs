//! A dynamic tail apply through the certificate checker on compiled code: `M:F(A)` is taken with a
//! certificate, and refused once the source calls another name or passes another argument. With two
//! arguments the target may be `erlang:apply/2`, which the resolver unwraps. `sum` also adds terms on the way, so its paths are
//! matched by the barriers they run.
use beamc_bench::headline::{selected_program, Selected};
use beamc_core::certcheck::CC_SYNC;
use beamc_core::certcheck_mach::{check_function_cut, check_program_cut};
use beamc_core::certfmt::Cert;
use beamc_core::mach::{MachOp, RtSym};
use beamc_core::opt_verify::VALID;
use beamc_core::ssa::{SsaTerm, ValId};
use beamc_core::witness::ValFact;
use beamc_core::Target;

const T: Target = Target::LinuxX86_64;
/// `fixtures/tail_apply.erl`, compiled.
const APPLY: &[u8] = include_bytes!("fixtures/tail_apply.beam");
/// `fixtures/tail_apply_two.erl`, compiled: two arguments.
const TWO: &[u8] = include_bytes!("fixtures/tail_apply_two.beam");

fn select(beam: &[u8]) -> Selected {
    selected_program(&[beam], T, |b, c| beamc_oracle::analyze_program_for(b, c, T)).unwrap()
}

fn sigs(s: &Selected) -> Vec<(u32, u32)> {
    s.mach.functions.iter().map(|m| (m.nparams, m.nrets)).collect()
}

fn cert(s: &Selected, i: usize) -> Option<Cert> {
    let vals = vec![ValFact::Any; s.low.functions[i].ssa.val_types.len()];
    beamc_oracle::cut_cert::cert_for(&s.low, i, &s.mach.functions[i], &sigs(s), &vals).ok()
}

fn id(s: &Selected, name: &str) -> usize {
    let is = |i: &usize| s.low.atom_table[s.low.functions[*i].ssa.fun_atom as usize] == name;
    (0..s.low.functions.len()).find(is).unwrap()
}

fn applies(s: &Selected, f: usize) -> bool {
    s.mach.functions[f].ops.iter().any(|o| matches!(o, MachOp::CallRt { sym: RtSym::ApplyMfa, .. }))
}

/// Change the operands of `f`'s one tail apply.
fn edit(s: &mut Selected, f: usize, change: impl Fn(&mut ValId, &mut ValId, &mut Vec<ValId>)) {
    let mut n = 0;
    for b in &mut s.low.functions[f].ssa.blocks {
        if let SsaTerm::TailCallApply { mod_val, fun_val, args } = &mut b.term {
            change(mod_val, fun_val, args);
            n += 1;
        }
    }
    assert_eq!(n, 1);
}

#[test]
fn a_tail_apply_is_certified_with_its_own_operands_only() {
    let s = select(APPLY);
    let n = s.mach.functions.len();
    let certs: Vec<Cert> = (0..n).map(|i| cert(&s, i).unwrap()).collect();
    for name in ["one", "none", "four", "sum"] {
        assert!(applies(&s, id(&s, name)), "{name}");
    }
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &certs), (n, VALID));

    let refused = |name: &str, change: &dyn Fn(&mut ValId, &mut ValId, &mut Vec<ValId>)| {
        let mut m = select(APPLY);
        let f = id(&m, name);
        edit(&mut m, f, change);
        assert_eq!(check_function_cut(&m.low, T, &m.mach, &certs, &sigs(&m), f), CC_SYNC, "{name}");
        assert_eq!(check_program_cut(&m.low, T, &m.mach, &certs), (f, CC_SYNC), "{name}");
    };
    // The module and the function swapped.
    for name in ["one", "none", "four", "sum"] {
        refused(name, &|m, f, _| std::mem::swap(m, f));
    }
    // Another argument, two arguments swapped, one fewer.
    refused("one", &|m, _, args| args[0] = *m);
    refused("four", &|_, _, args| args.swap(1, 2));
    refused("four", &|_, _, args| {
        args.pop();
    });
}

#[test]
fn a_tail_apply_with_two_arguments_is_certified() {
    let mut s = select(TWO);
    let f = id(&s, "two");
    assert!(applies(&s, f));
    let certs: Vec<Cert> = (0..s.mach.functions.len()).map(|i| cert(&s, i).unwrap()).collect();
    assert_eq!(check_function_cut(&s.low, T, &s.mach, &certs, &sigs(&s), f), VALID);
    edit(&mut s, f, |_, _, args| args.swap(0, 1));
    assert_eq!(check_function_cut(&s.low, T, &s.mach, &certs, &sigs(&s), f), CC_SYNC);
}
