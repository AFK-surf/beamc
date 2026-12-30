//! Exceptions caught in the function that raised them, on compiled programs: a builtin raises, the
//! handler lands on `GetException` (`try`), and `ReRaise` sends on what no clause takes. An
//! old-style `catch` (`CatchValue`) is refused: its value holds the stack trace the model erases.
use beamc_bench::headline::{selected_program, Selected};
use beamc_core::abi::CTX_OFF_X_REGS;
use beamc_core::certcheck_mach::{check_function_cut, check_program_cut};
use beamc_core::certfmt::Cert;
use beamc_core::mach::{MachOp, RtSym};
use beamc_core::mach_verify::segprod::calls_checked;
use beamc_core::opt_verify::VALID;
use beamc_core::ssa::{PrimOp, SsaInstr};
use beamc_core::witness::ValFact;
use beamc_core::Target;

/// The cut certificate covers this target alone.
const T: Target = Target::LinuxX86_64;

/// `fixtures/exc_land.erl`, compiled.
const LAND: &[u8] = include_bytes!("fixtures/exc_land.beam");

/// `fixtures/exc_whole.erl`, compiled: `t` and `r` of `exc_land`, without its old-style `catch`.
const WHOLE: &[u8] = include_bytes!("fixtures/exc_whole.beam");

fn select_from(beam: &[u8]) -> Selected {
    selected_program(&[beam], T, |b, c| beamc_oracle::analyze_program_for(b, c, T)).unwrap()
}

fn select() -> Selected {
    select_from(LAND)
}

fn sigs(s: &Selected) -> Vec<(u32, u32)> {
    s.mach.functions.iter().map(|m| (m.nparams, m.nrets)).collect()
}

fn index(s: &Selected, name: &str) -> usize {
    s.low.functions.iter().position(|f| s.low.atom_table[f.ssa.fun_atom as usize] == name).unwrap()
}

/// A certificate the search finds for function `i` of `s`.
fn cert(s: &Selected, i: usize) -> Option<Cert> {
    let vals = vec![ValFact::Any; s.low.functions[i].ssa.val_types.len()];
    beamc_oracle::cut_cert::cert_for(&s.low, i, &s.mach.functions[i], &sigs(s), &vals).ok()
}

/// The verdict on function `i` of `s` with certificate `c`.
fn verdict(s: &Selected, i: usize, c: &Cert) -> u8 {
    let certs = vec![c.clone(); s.mach.functions.len()];
    check_function_cut(&s.low, T, &s.mach, &certs, &sigs(s), i)
}

/// The exception primitives of function `i` of `s`, in order.
fn prims(s: &Selected, i: usize) -> Vec<PrimOp> {
    let rows = s.low.functions[i].ssa.blocks.iter().flat_map(|b| b.instrs.iter());
    rows.filter_map(|r| match r {
        SsaInstr::Prim { op: op @ (PrimOp::GetException | PrimOp::CatchValue | PrimOp::ReRaise), .. } => Some(op.clone()),
        _ => None,
    })
    .collect()
}

#[test]
fn a_raise_caught_in_its_own_function_is_certified() {
    let s = select();
    let want = [("t", vec![PrimOp::GetException]), ("r", vec![PrimOp::GetException, PrimOp::ReRaise])];
    for (name, ops) in want {
        let i = index(&s, name);
        assert_eq!(prims(&s, i), ops, "{name}");
        let c = cert(&s, i).unwrap_or_else(|| panic!("no certificate for {name}"));
        assert_eq!(verdict(&s, i, &c), VALID, "{name}");
    }
    let c = index(&s, "c");
    assert_eq!(prims(&s, c), vec![PrimOp::CatchValue]);
    assert!(cert(&s, c).is_none());
}

/// A whole program with both primitives passes every check, CALL-PROP-CHECK's last one included. Without the
/// check after a primitive it does not.
#[test]
fn a_whole_program_that_catches_is_certified() {
    let mut s = select_from(WHOLE);
    let n = s.mach.functions.len();
    let certs: Vec<Cert> = (0..n).map(|i| cert(&s, i).unwrap_or_else(|| panic!("no certificate for function {i}"))).collect();
    assert_eq!(prims(&s, index(&s, "t")), vec![PrimOp::GetException]);
    let r = index(&s, "r");
    assert_eq!(prims(&s, r), vec![PrimOp::GetException, PrimOp::ReRaise]);
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &certs), (n, VALID));
    let ops = &mut s.mach.functions[r].ops;
    let call = ops.iter().rposition(|o| matches!(o, MachOp::CallRt { sym: RtSym::Prim, .. })).unwrap();
    ops.drain(call + 1..call + 3);
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &certs).0, r);
}

/// CALL-PROP-CHECK takes the check of a primitive's own failure, which compares with 0: the whole program
/// but for the old-style `catch` passes, and the first function whose check is gone is named.
#[test]
fn the_failure_of_a_primitive_leaves_its_function() {
    let s = select();
    let any = cert(&s, index(&s, "t")).unwrap();
    let certs: Vec<Cert> = (0..s.mach.functions.len()).map(|i| cert(&s, i).unwrap_or_else(|| any.clone())).collect();
    let checked = |m: &Selected| calls_checked(&m.low, &m.mach, T);
    assert_eq!(checked(&s), s.mach.functions.len());
    assert_eq!(check_program_cut(&s.low, T, &s.mach, &certs).0, index(&s, "c"));
    for name in ["t", "r"] {
        let i = index(&s, name);
        let mut m = select();
        let ops = &mut m.mach.functions[i].ops;
        let call = ops.iter().rposition(|o| matches!(o, MachOp::CallRt { sym: RtSym::Prim, .. })).unwrap();
        ops.drain(call + 1..call + 3);
        assert_eq!(checked(&m), i, "{name}");
    }
}

/// The source and the code run the same other primitive in place of an admitted one: refused with the
/// certificate that fits everything else, and the search finds no other.
#[test]
fn another_primitive_in_its_place_is_refused() {
    let s = select();
    let i = index(&s, "r");
    let c = cert(&s, i).unwrap();
    for (from, to) in [
        (PrimOp::GetException, PrimOp::CatchValue),
        (PrimOp::GetException, PrimOp::RawRaise),
        (PrimOp::ReRaise, PrimOp::RawRaise),
        (PrimOp::ReRaise, PrimOp::BuildStacktrace),
        (PrimOp::ReRaise, PrimOp::IsFunctionArity),
    ] {
        let mut m = select();
        let mut changed = 0;
        for b in &mut m.low.functions[i].ssa.blocks {
            for r in &mut b.instrs {
                if let SsaInstr::Prim { op, .. } = r {
                    if *op == from {
                        *op = to.clone();
                        changed += 1;
                    }
                }
            }
        }
        for op in &mut m.mach.functions[i].prims {
            if *op == from {
                *op = to.clone();
                changed += 1;
            }
        }
        assert_eq!(changed, 2, "{from:?}");
        assert_ne!(verdict(&m, i, &c), VALID, "{from:?} -> {to:?}");
        assert!(cert(&m, i).is_none(), "{from:?} -> {to:?}, certified again");
    }
}

/// Wrong code after the primitive: refused with the old certificate, and the search finds no other.
#[test]
fn a_landing_that_misreads_the_exception_is_refused() {
    let s = select();
    // The x registers whose value the function uses (`t` also reads the class and the stacktrace, and
    // drops them).
    for (name, used) in [("t", vec![1]), ("r", vec![0, 1, 2])] {
        let i = index(&s, name);
        let c = cert(&s, i).unwrap();
        let refused = |what: &str, ops: Vec<MachOp>| {
            let mut m = select();
            m.mach.functions[i].ops = ops;
            assert_ne!(verdict(&m, i, &c), VALID, "{name}: {what}");
            assert!(cert(&m, i).is_none(), "{name}: {what}, certified again");
        };
        let ops = &s.mach.functions[i].ops;
        let call = ops.iter().position(|o| matches!(o, MachOp::CallRt { sym: RtSym::Prim, .. })).unwrap();
        // The primitive's own failure is not checked.
        let mut unchecked = ops.clone();
        assert!(matches!(unchecked[call + 1..call + 3], [MachOp::CmpRI { .. }, MachOp::Jcc { .. }]));
        unchecked.drain(call + 1..call + 3);
        refused("no check", unchecked);
        for x in used {
            let at = CTX_OFF_X_REGS + 8 * x;
            let k = (call..ops.len()).find(|&k| matches!(&ops[k], MachOp::Load { base: 15, off, .. } if *off == at)).unwrap();
            let mut off_by_one = ops.clone();
            if let MachOp::Load { off, .. } = &mut off_by_one[k] {
                *off += 8;
            }
            refused("another x register", off_by_one);
        }
    }
}
