//! Lowering-domain harness (Front K, 2026-12-10): mirrors `CoreToFullSsa.program` (base) and
//! `CoreToFullSsaExt.programExt` (ext) row by row and reports the fraction of functions,
//! single-module programs and whole programs whose every row lowers. Approximations: the
//! edge/continuation side conditions (parameterless failure targets, handler-block shapes,
//! link checks, smallValue ranges) are assumed to hold, so the numbers are upper bounds.
//! Further approximations, all in the same direction (upper bounds): `Raise` is counted
//! for any tag although `exceptionClass` accepts only tags 1-3; a `BsCreateBin` String
//! segment is counted without its length / unit condition; an inline `Bif` call is counted
//! whatever its shape (destination count, exception edge).
//! Usage: LISTS="name=path/to/list ..." (one .beam path per line, relative to the repo root).
use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::ssa::{BsKind, FloatOp, PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaTerm, TypeTest, ValType};
use std::collections::BTreeMap;

fn ty(f: &SsaFunction, v: beamc_core::ssa::ValId) -> ValType { f.val_types[v.0 as usize] }

fn base_prim(op: &PrimOp) -> bool {
    matches!(op, PrimOp::TypeTest(TypeTest::Float) | PrimOp::FloatBox | PrimOp::FloatUnbox | PrimOp::FloatFromTerm
        | PrimOp::MapGetElements | PrimOp::MapPutAssoc | PrimOp::MapPutExact | PrimOp::UpdateRecord { .. }
        | PrimOp::GetRecordElements { .. } | PrimOp::BuildStacktrace | PrimOp::RawRaise | PrimOp::ReRaise
        | PrimOp::BsStartMatch | PrimOp::BsGetPosition | PrimOp::BsEnsureAtLeast { .. } | PrimOp::BsSetPosition
        | PrimOp::BsGetTail | PrimOp::RecvNext | PrimOp::RecvMarkerReserve | PrimOp::RecvMarkerBind
        | PrimOp::RecvMarkerUse | PrimOp::RecvMarkerClear)
}

fn ext_prim(op: &PrimOp, dsts: usize, args: usize, fail: bool) -> bool {
    base_prim(op)
        || matches!(op, PrimOp::Cmp(_) | PrimOp::TypeTest(TypeTest::Atom | TypeTest::Tuple | TypeTest::Map | TypeTest::NonEmptyList | TypeTest::Nil)
            | PrimOp::TestArity(_) | PrimOp::BsGet { kind: BsKind::Integer | BsKind::Binary, .. }
            | PrimOp::BsSkip { kind: BsKind::Integer, .. } | PrimOp::BsTestTail { .. } | PrimOp::BsEnsureExactly { .. }
            | PrimOp::BsTestUnit { .. } | PrimOp::BsCreateBin { .. } | PrimOp::CheckTimeout | PrimOp::Raise { .. }
            | PrimOp::BsInitWritable | PrimOp::HasMapFields | PrimOp::BsMatchString { .. } | PrimOp::BsEqual { .. }
            | PrimOp::TypeTest(TypeTest::Integer | TypeTest::Number | TypeTest::Pid | TypeTest::Reference
                | TypeTest::Port | TypeTest::Binary | TypeTest::Bitstring | TypeTest::List | TypeTest::Function
                | TypeTest::Boolean | TypeTest::AnyNativeRecord)
            | PrimOp::IsTaggedTuple { .. } | PrimOp::IsFunctionArity | PrimOp::IsNativeRecord(_)
            | PrimOp::IsRecordAccessible(_) | PrimOp::GetRecordField { .. })
        // A creation needs a named record; a `Local` one also its declaration (assumed present).
        || matches!(op, PrimOp::PutRecord { create: false, .. } | PrimOp::PutRecord { record: beamc_core::ssa::RecordRef::Local(_) | beamc_core::ssa::RecordRef::External(_), .. })
        || matches!(op, PrimOp::FloatArith(FloatOp::Add | FloatOp::Sub | FloatOp::Mul | FloatOp::Div | FloatOp::Neg)
            | PrimOp::BsGet { kind: BsKind::Utf8 | BsKind::Utf16 | BsKind::Utf32, .. }
            | PrimOp::BsSkip { kind: BsKind::Utf8 | BsKind::Utf16 | BsKind::Utf32, .. } | PrimOp::TupleSetElement { .. })
        || matches!(op, PrimOp::BsGet { kind: BsKind::Float, flags, .. } if flags & beamc_core::ssa::BS_FLAG_DEFAULT_SIZE == 0)
        || (matches!(op, PrimOp::GetException | PrimOp::CatchValue) && args == 0 && !fail)
        || (matches!(op, PrimOp::NifStart) && args == 0 && dsts == 0 && !fail)
}

fn base_instr(f: &SsaFunction, i: &SsaInstr) -> Result<(), String> {
    use SsaInstr::*;
    match i {
        ConstLiteral { dst, .. } if ty(f, *dst) != ValType::Term => Err("ConstLiteral non-Term".into()),
        CmpEq { lhs, rhs, .. } | CmpLt { lhs, rhs, .. } if !(ty(f, *lhs) == ValType::I64 && ty(f, *rhs) == ValType::I64) => Err("Cmp* on Term".into()),
        Prim { op: PrimOp::Bif { .. }, dsts, fail, .. } => if fail.is_none() && dsts.len() == 1 { Ok(()) } else { Err("Bif fail/multi".into()) },
        Prim { op, .. } => if base_prim(op) { Ok(()) } else { Err(format!("prim {}", prim_name(op))) },
        CallDirect { exc: Some(_), .. } | CallBif { exc: Some(_), .. } | CallApply { exc: Some(_), .. } | CallFun { exc: Some(_), .. } => Err("call+exc".into()),
        MakeCons { .. } => Err("MakeCons".into()),
        RecvPeek { .. } | RecvWait { .. } => Err("Recv".into()),
        _ => Ok(()),
    }
}

fn ext_instr(f: &SsaFunction, i: &SsaInstr) -> Result<(), String> {
    use SsaInstr::*;
    match i {
        CallDirect { exc: Some(_), .. } | CallBif { exc: Some(_), .. } | CallApply { exc: Some(_), .. } | CallFun { exc: Some(_), .. } => Ok(()),
        Prim { op: PrimOp::Bif { .. }, .. } => Ok(()),
        Prim { op, dsts, args, fail } => if ext_prim(op, dsts.len(), args.len(), fail.is_some()) { Ok(()) } else { Err(format!("prim {}", prim_name(op))) },
        MakeCons { .. } => Ok(()),
        RecvPeek { dst, has_msg } => if ty(f, *dst) == ValType::Term && ty(f, *has_msg) == ValType::Bool { Ok(()) } else { Err("RecvPeek types".into()) },
        RecvWait { timeout, timeout_bb } => if timeout.is_some() == timeout_bb.is_some() { Ok(()) } else { Err("RecvWait shape".into()) },
        _ => base_instr(f, i),
    }
}

fn prim_name(op: &PrimOp) -> String { let s = format!("{op:?}"); s.split(['(', ' ', '{']).next().unwrap().to_string() }

fn term_ok(t: &SsaTerm, ext: bool) -> Result<(), String> {
    match t {
        SsaTerm::Raise { .. } if !ext => Err("term Raise".into()),
        SsaTerm::Switch { .. } if !ext => Err("term Switch".into()),
        _ => Ok(()),
    }
}

fn fun_ok(f: &SsaFunction, ext: bool) -> Result<(), String> {
    for b in &f.blocks {
        for i in &b.instrs { if ext { ext_instr(f, i)? } else { base_instr(f, i)? } }
        term_ok(&b.term, ext)?;
    }
    Ok(())
}

fn report(name: &str, progs: &[(String, SsaProgram)], ext: bool, whole: &SsaProgram) {
    let (mut fok, mut ftot, mut mok) = (0, 0, 0);
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    for (_, p) in progs {
        let mut all = true;
        for f in &p.functions { ftot += 1; match fun_ok(f, ext) { Ok(()) => fok += 1, Err(r) => { all = false; *reasons.entry(r).or_default() += 1 } } }
        if all { mok += 1 }
    }
    let whole_ok = whole.functions.iter().all(|f| fun_ok(f, ext).is_ok());
    let mut rs: Vec<_> = reasons.into_iter().collect(); rs.sort_by_key(|a| std::cmp::Reverse(a.1));
    eprintln!("{name} [{}]: functions {fok}/{ftot} ({:.1}%), single-module programs {mok}/{}, whole program {}; first-failure reasons {:?}",
        if ext { "programExt" } else { "program" }, 100.0 * fok as f64 / ftot.max(1) as f64, progs.len(), if whole_ok { "lowers" } else { "does not lower" }, &rs[..rs.len().min(12)]);
}

#[test]
#[ignore = "corpus run: LISTS=\"name=path/to/list ...\" cargo test -p beamc-driver --test lowerable -- --ignored --nocapture"]
fn lowerable() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for spec in std::env::var("LISTS").unwrap().split_whitespace() {
        let (name, path) = spec.split_once('=').unwrap();
        let mut mods = Vec::new();
        for l in std::fs::read_to_string(path).unwrap().lines() {
            let p = root.join(l.trim());
            let Ok(b) = std::fs::read(&p) else { continue };
            let Ok(m) = decode_module(&b) else { continue };
            mods.push(m);
        }
        let mut seen = std::collections::BTreeSet::new();
        mods.retain(|m| seen.insert(m.name.clone()));
        let progs: Vec<(String, SsaProgram)> = mods.iter().filter_map(|m| beamc_core::ssa::lift_program(&BeamProgram { modules: vec![m.clone()] }).ok().map(|p| (m.name.clone(), p))).collect();
        let Ok(whole) = beamc_core::ssa::lift_program(&BeamProgram { modules: mods }) else { eprintln!("{name}: whole program does not lift"); continue };
        report(name, &progs, false, &whole);
        report(name, &progs, true, &whole);
    }
}
