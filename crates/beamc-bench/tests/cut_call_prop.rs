//! CALL-PROP-CHECK on compiled programs: `check_program_cut` takes the compiler's code and refuses it,
//! as `CUT_CALL_PROP`, once a call that may raise has lost its exception check. Each mutant is
//! certified again, so every other check still takes it and only this one can refuse it.
use beamc_bench::headline::{selected_program, Selected};
use beamc_core::certcheck::{CC_SYNC, CC_UNDEF};
use beamc_core::certcheck_mach::{check_function_cut, check_program_cut, CUT_CALL_PROP};
use beamc_core::certcheck_word::W_LIT_SAME;
use beamc_core::certfmt::{Cert, Decision};
use beamc_core::mach::{MachOp, RtSym};
use beamc_core::opt_verify::VALID;
use beamc_core::ssa::{BlockId, SsaBlock, SsaInstr, SsaTerm, SwitchKind};
use beamc_core::witness::ValFact;
use beamc_core::Target;

const T: Target = Target::LinuxX86_64;

/// `fixtures/call_prop.erl`, `fixtures/call_try.erl` and `fixtures/call_exc.erl`, compiled.
const PROP: &[u8] = include_bytes!("fixtures/call_prop.beam");
const TRY: &[u8] = include_bytes!("fixtures/call_try.beam");
const EXC: &[u8] = include_bytes!("fixtures/call_exc.beam");
/// `fixtures/cut_keys.erl`, compiled.
const KEYS: &[u8] = include_bytes!("fixtures/cut_keys.beam");

fn select(beam: &[u8]) -> Selected {
    selected_program(&[beam], T, |b, c| beamc_oracle::analyze_program_for(b, c, T)).unwrap()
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

fn verdict(s: &Selected) -> (usize, u8) {
    let c = certs(s);
    let sigs = sigs(s);
    for i in 0..c.len() {
        assert_eq!(check_function_cut(&s.low, T, &s.mach, &c, &sigs, i), VALID, "function {i}");
    }
    check_program_cut(&s.low, T, &s.mach, &c)
}

fn id(s: &Selected, name: &str) -> usize {
    let is = |i: &usize| s.low.atom_table[s.low.functions[*i].ssa.fun_atom as usize] == name;
    (0..s.low.functions.len()).find(is).unwrap()
}

/// Delete the check (`CmpRI; Jcc`) after the call `is` of function `f`.
fn unchecked(s: &mut Selected, f: usize, is: impl Fn(&MachOp) -> bool) {
    let ops = &mut s.mach.functions[f].ops;
    let at = ops.iter().position(is).expect("the call");
    assert!(matches!(ops[at + 1], MachOp::CmpRI { .. }) && matches!(ops[at + 2], MachOp::Jcc { .. }));
    ops.drain(at + 1..at + 3);
}

#[test]
fn a_deleted_check_is_refused() {
    let s = select(PROP);
    let n = s.mach.functions.len();
    // As compiled: `q`'s call has no check (`c` cannot raise), `b` returns the BIF's answer.
    assert_eq!(verdict(&s), (n, VALID));
    let ops = &s.mach.functions[id(&s, "b")].ops;
    let as_is = |w: &[MachOp]| matches!(w, [MachOp::CallFunc { func, .. }, MachOp::FrameExit { .. }, MachOp::Ret] if *func as usize >= n);
    assert!(ops.windows(3).any(as_is), "{ops:?}");
    // `h` raises only through its tail call to `g`.
    for (caller, callee) in [("f", "g"), ("k", "h")] {
        let mut m = select(PROP);
        let (f, g) = (id(&m, caller), id(&m, callee) as u32);
        unchecked(&mut m, f, |o| matches!(o, MachOp::CallFunc { func, .. } if *func == g));
        assert_eq!(verdict(&m), (f, CUT_CALL_PROP), "{caller}");
    }
    let mut m = select(PROP);
    let f = id(&m, "s");
    unchecked(&mut m, f, |o| matches!(o, MachOp::CallRt { sym: RtSym::Send, .. }));
    assert_eq!(verdict(&m), (f, CUT_CALL_PROP));
}

/// Code whose exception check leads out of the function is refused for a call with a handler: what the
/// rule rests on (an exception must leave the function only where no `try` catches it). The source walk
/// refuses the row of a compiled call; a BIF's row has another barrier key (U1-EXC-KEY). A BIF's answer
/// returned as it is comes from `TailCallBif`, which has no handler.
#[test]
fn a_call_with_a_handler_is_refused_at_the_source() {
    let s = select(PROP);
    let (c, sg) = (certs(&s), sigs(&s));
    for (name, code) in [("f", CC_UNDEF), ("d", CC_SYNC)] {
        let i = id(&s, name);
        let mut low = s.low.clone();
        let mut set = 0;
        for b in &mut low.functions[i].ssa.blocks {
            for ins in &mut b.instrs {
                if let SsaInstr::CallDirect { exc, .. } | SsaInstr::CallBif { exc, .. } = ins {
                    *exc = Some(BlockId(0));
                    set += 1;
                }
            }
        }
        assert_eq!(set, 1, "{name}");
        assert_eq!(check_function_cut(&s.low, T, &s.mach, &c, &sg, i), VALID, "{name}");
        assert_eq!(check_function_cut(&low, T, &s.mach, &c, &sg, i), code, "{name}");
    }
    let b = id(&s, "b");
    let row = &s.low.functions[b].ssa.blocks;
    assert!(row.iter().any(|x| matches!(x.term, SsaTerm::TailCallBif { .. })));
    // `!` in a `try` is a BIF call with a handler, not a `Send` (which has none).
    let t = select(TRY);
    let i = id(&t, "t");
    let ins: Vec<&SsaInstr> = t.low.functions[i].ssa.blocks.iter().flat_map(|b| &b.instrs).collect();
    assert!(!ins.iter().any(|x| matches!(x, SsaInstr::Send { .. })));
    assert!(ins.iter().any(|x| matches!(x, SsaInstr::CallBif { exc: Some(_), .. })));
    let vals = vec![ValFact::Any; t.low.functions[i].ssa.val_types.len()];
    assert!(beamc_oracle::cut_cert::cert_for(&t.low, i, &t.mach.functions[i], &sigs(&t), &vals).is_err());
}

/// A BIF call in a `try` (`fixtures/call_exc.erl`): its certificate decides whether the call raised by
/// the literal of the call's own exception check, on each side of it, and the checker takes the
/// program, `s`'s switch on a tuple's arity included. Without the check there is no certificate.
#[test]
fn a_bif_call_with_a_handler_is_certified() {
    let mut s = select(EXC);
    let f = id(&s, "b");
    let n = s.mach.functions.len();
    let ins: Vec<&SsaInstr> = s.low.functions[f].ssa.blocks.iter().flat_map(|b| &b.instrs).collect();
    assert!(ins.iter().any(|x| matches!(x, SsaInstr::CallBif { exc: Some(_), .. })));
    let arity = |b: &SsaBlock| matches!(b.term, SsaTerm::Switch { kind: SwitchKind::TupleArity, .. });
    assert!(s.low.functions[id(&s, "s")].ssa.blocks.iter().any(arity));
    assert_eq!(verdict(&s), (n, VALID));
    let decides = |d: &Decision| matches!(d, Decision::FromTgtWord { rule: W_LIT_SAME, .. });
    let c = certs(&s);
    assert_eq!(c[f].paths.iter().filter(|p| p.decisions.iter().any(decides)).count(), 2);
    unchecked(&mut s, f, |o| matches!(o, MachOp::CallFunc { func, .. } if *func as usize >= n));
    let vals = vec![ValFact::Any; s.low.functions[f].ssa.val_types.len()];
    assert!(beamc_oracle::cut_cert::cert_for(&s.low, f, &s.mach.functions[f], &sigs(&s), &vals).is_err());
}

/// A path with seven decisions, each on another literal of the target path: too many combinations to
/// try, so the certificate is found only by settling the decisions one after the other.
#[test]
fn a_path_with_many_decisions_is_certified() {
    let s = select(KEYS);
    let c = certs(&s);
    assert_eq!(c[id(&s, "k")].paths.iter().map(|p| p.decisions.len()).max(), Some(7));
    assert_eq!(verdict(&s), (c.len(), VALID));
}
