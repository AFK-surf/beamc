//! Per-function backend CAS (Track 9B): V5 instruction selection and V6 encoding of a function
//! are skipped when everything they read is unchanged since a cached build.
//!
//! # What V5 / V6 read, per function `i`
//!
//! `mach::select_function(low, i, target, regalloc, nothrow)` reads
//! * `low.functions[i]` (the lowered function: its SSA and safepoints),
//! * for every function `c` the lowered function mentions (`FuncId(c)`: calls, tail calls,
//!   `MakeFun`, …): whether `c` exists, its signature (parameter / return types) and
//!   `nothrow[c]`,
//! * for every `ConstLiteral { lit }`: whether `lit` exists and the root node
//!   `low.literals[lit]` (small / atom / nil become immediates),
//! * the IRC witness `find_witness(regalloc, f.id)` and the target;
//!
//! `encode::encode_function_code(prog, ctx, i, target)` reads the selected function, its
//! export flag and primitive-descriptor base (`ctx`), and the symbol names of itself and of
//! the x-entries it references (module / function atom names, arity, `FuncId`, export flag of
//! those functions).
//!
//! The *selection key* `K_i` hashes exactly those inputs (functions and literals are found by
//! scanning the lowered function's canonical `Debug` text for `FuncId(n)` and ` lit: n`, so
//! every variant that names a function or a literal is covered whatever its shape) plus the
//! compiler build, and maps to the function's primitive-descriptor count; the *code key*
//! `C_i = H(K_i, prim_base_i)` maps to the encoded function (`FuncCode`) and the fields of the
//! selected function that `encode::assemble_program` reads (id, atoms, arity, parameter /
//! return counts, frame size, label count, primitive descriptors, the literals its code
//! materializes). V4 (`lower_rt`) and the
//! whole-program `compute_nothrow` always run: they are the inputs of the keys.
//!
//! A warm build therefore produces the same object as a cold one (pinned by
//! `warm_backend_cache_is_byte_identical_to_cold` in `tests/corpus_tests.rs`, for a body edit
//! and for a function added to the last module, on every target). Functions whose inputs
//! changed, and every function after a change of the primitive-descriptor count (their base
//! moves; the separable-relocation follow-up removes that dependency), are selected and
//! encoded again.

use std::collections::HashMap;
use std::sync::OnceLock;

use beamc_core::abi::{GcLocKind, GcRootKind, PclnEntry, StackMapEntry, StackMapRoot};
use beamc_core::encode::{
    assemble_program, encode_context, encode_function_code, CompiledProgram, FuncCode, FuncFixup,
    FuncLayout, FuncMeta, RelocKind, Relocation,
};
use beamc_core::lower_rt::LowProgram;
use beamc_core::mach::{MachOp, PhysMachFunction, PhysMachProgram, RegAllocSource, SymRef};
use beamc_core::ssa::{
    BsKind, BsSegment, CmpOp, FloatOp, FuncId, InlineBif, PrimOp, RecordRef, SsaProgram, TypeTest,
};
use beamc_core::witness::{FuncRegAllocWitness, ProgramWitness};
use beamc_core::{CompileError, Target};

use crate::cas::{CacheKey, Cas, Pack, Sha256};
use crate::pipeline::{par_map, Timings};

/// Bump when the key derivation or the entry codec changes.
pub const BACKEND_CAS_SCHEMA: &str = "beamc-backend-cas-v1";
/// Pack namespace: selection key -> primitive-descriptor count.
pub const SEL_PACK: &str = "bk-sel";
/// Pack namespace: code key -> encoded function.
pub const CODE_PACK: &str = "bk-code";

/// Identity of the running compiler build: its executable's path, size and modification
/// time. Cached machine code is only valid for the compiler that produced it (the crate
/// version never changes between commits), and any rebuild relinks the executable.
pub fn build_id() -> &'static [u8; 32] {
    static ID: OnceLock<[u8; 32]> = OnceLock::new();
    ID.get_or_init(|| {
        let mut h = Sha256::new();
        h.update(b"beamc-build-id-v1");
        h.update(env!("CARGO_PKG_VERSION").as_bytes());
        match std::env::current_exe().and_then(|p| {
            let m = std::fs::metadata(&p)?;
            Ok((p, m))
        }) {
            Ok((p, m)) => {
                h.update(p.to_string_lossy().as_bytes());
                h.update(&m.len().to_le_bytes());
                let t = m
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                    .map(|d| d.as_nanos())
                    .unwrap_or(0);
                h.update(&t.to_le_bytes());
            }
            Err(_) => {
                // No identity: never share entries across processes.
                h.update(&std::process::id().to_le_bytes());
                let t = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_nanos())
                    .unwrap_or(0);
                h.update(&t.to_le_bytes());
            }
        }
        h.finish()
    })
}

// ---------------------------------------------------------------------------------------------
// Keys.
// ---------------------------------------------------------------------------------------------

fn put_part(h: &mut Sha256, b: &[u8]) {
    h.update(&(b.len() as u64).to_le_bytes());
    h.update(b);
}

/// Streams `Debug` text into the hasher and collects the `FuncId(n)` and ` lit: n` it names.
struct ScanWriter<'a> {
    h: &'a mut Sha256,
    win: u64,
    /// 0: scanning; 1: digits of a `FuncId(`; 2: digits of a ` lit: `.
    mode: u8,
    num: u64,
    digits: bool,
    funcs: Vec<u64>,
    lits: Vec<u64>,
}

const PAT_FUNC: u64 = u64::from_be_bytes([0, b'F', b'u', b'n', b'c', b'I', b'd', b'(']);
const PAT_LIT: u64 = u64::from_be_bytes([0, 0, b' ', b'l', b'i', b't', b':', b' ']);

impl ScanWriter<'_> {
    fn byte(&mut self, b: u8) {
        if self.mode != 0 {
            if b.is_ascii_digit() {
                self.num = self
                    .num
                    .saturating_mul(10)
                    .saturating_add((b - b'0') as u64);
                self.digits = true;
                return;
            }
            if self.digits {
                if self.mode == 1 {
                    self.funcs.push(self.num);
                } else {
                    self.lits.push(self.num);
                }
            }
            self.mode = 0;
        }
        self.win = (self.win << 8) | b as u64;
        if self.win & 0x00FF_FFFF_FFFF_FFFF == PAT_FUNC {
            self.mode = 1;
        } else if self.win & 0x0000_FFFF_FFFF_FFFF == PAT_LIT {
            self.mode = 2;
        }
        if self.mode != 0 {
            self.num = 0;
            self.digits = false;
        }
    }

    fn end(&mut self) {
        self.byte(b'\n');
    }
}

impl std::fmt::Write for ScanWriter<'_> {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.h.update(s.as_bytes());
        for &b in s.as_bytes() {
            self.byte(b);
        }
        Ok(())
    }
}

/// Whole-program inputs of the per-function keys.
struct KeyCtx<'a> {
    target: Target,
    low: &'a LowProgram,
    nothrow: &'a [bool],
    exported: Vec<bool>,
    regalloc: &'a [FuncRegAllocWitness],
    /// `FuncId` -> index of the witness `mach::find_witness` picks.
    witness_of: HashMap<u32, usize>,
}

fn atom_name(low: &LowProgram, a: u32) -> Option<&str> {
    low.atom_table.get(a as usize).map(|s| s.as_str())
}

impl KeyCtx<'_> {
    /// `K_i`: everything `select_function` and `encode_function_code` read for function `i`
    /// except its primitive-descriptor base.
    fn selection_key(&self, i: usize) -> CacheKey {
        use std::fmt::Write as _;
        let low = self.low;
        let lf = &low.functions[i];
        let f = &lf.ssa;
        let mut h = Sha256::new();
        put_part(&mut h, BACKEND_CAS_SCHEMA.as_bytes());
        put_part(&mut h, build_id());
        put_part(&mut h, format!("{:?}", self.target).as_bytes());
        let (funcs, lits) = {
            let mut w = ScanWriter {
                h: &mut h,
                win: 0,
                mode: 0,
                num: 0,
                digits: false,
                funcs: Vec::new(),
                lits: Vec::new(),
            };
            let _ = write!(w, "{lf:?}");
            w.end();
            (w.funcs, w.lits)
        };
        let mut funcs = funcs;
        funcs.push(i as u64);
        funcs.sort_unstable();
        funcs.dedup();
        let mut lits = lits;
        lits.sort_unstable();
        lits.dedup();
        let mut s = String::new();
        let _ = write!(
            s,
            "|self {i} nothrow={:?} exported={:?} mod={:?} fun={:?}",
            self.nothrow.get(i),
            self.exported.get(i),
            atom_name(low, f.mod_atom),
            atom_name(low, f.fun_atom),
        );
        match self.witness_of.get(&f.id.0) {
            Some(&w) => {
                let _ = write!(s, " witness={:?}", self.regalloc[w]);
            }
            None => s.push_str(" witness=none"),
        }
        for &c in &funcs {
            match usize::try_from(c)
                .ok()
                .and_then(|c| low.functions.get(c).map(|g| (c, g)))
            {
                Some((c, g)) => {
                    let g = &g.ssa;
                    let _ = write!(
                        s,
                        "|fn {c} id={:?} mod={:?}:{:?} fun={:?}:{:?} arity={} conv={:?} params={:?} rets={:?} nothrow={:?} exported={:?}",
                        g.id,
                        g.mod_atom,
                        atom_name(low, g.mod_atom),
                        g.fun_atom,
                        atom_name(low, g.fun_atom),
                        g.arity,
                        g.conv,
                        g.param_types,
                        g.ret_types,
                        self.nothrow.get(c),
                        self.exported.get(c),
                    );
                }
                None => {
                    let _ = write!(s, "|fn {c} missing");
                }
            }
        }
        for &l in &lits {
            match usize::try_from(l).ok().and_then(|l| low.literals.get(l)) {
                Some(n) => {
                    let _ = write!(s, "|lit {l} {n:?}");
                }
                None => {
                    let _ = write!(s, "|lit {l} missing");
                }
            }
        }
        put_part(&mut h, s.as_bytes());
        CacheKey(h.finish())
    }
}

/// `C_i = H(K_i, prim_base_i)`.
fn code_key(k: &CacheKey, prim_base: u32) -> CacheKey {
    let mut h = Sha256::new();
    put_part(&mut h, BACKEND_CAS_SCHEMA.as_bytes());
    put_part(&mut h, b"code");
    put_part(&mut h, &k.0);
    put_part(&mut h, &prim_base.to_le_bytes());
    CacheKey(h.finish())
}

// ---------------------------------------------------------------------------------------------
// Entry codec (little-endian; exhaustive matches, so new variants / fields fail to compile).
// ---------------------------------------------------------------------------------------------

#[derive(Default)]
struct W(Vec<u8>);

impl W {
    fn u8(&mut self, v: u8) {
        self.0.push(v);
    }
    fn u16(&mut self, v: u16) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn u32(&mut self, v: u32) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn u64(&mut self, v: u64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn i16(&mut self, v: i16) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn i32(&mut self, v: i32) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn i64(&mut self, v: i64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn bool(&mut self, v: bool) {
        self.u8(v as u8);
    }
    fn bytes(&mut self, v: &[u8]) {
        self.u32(v.len() as u32);
        self.0.extend_from_slice(v);
    }
    fn u32s(&mut self, v: &[u32]) {
        self.u32(v.len() as u32);
        for &x in v {
            self.u32(x);
        }
    }
}

struct R<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> R<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let s = self.b.get(self.at..end)?;
        self.at = end;
        Some(s)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.take(2)?.try_into().ok()?))
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn i16(&mut self) -> Option<i16> {
        Some(i16::from_le_bytes(self.take(2)?.try_into().ok()?))
    }
    fn i32(&mut self) -> Option<i32> {
        Some(i32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn i64(&mut self) -> Option<i64> {
        Some(i64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn bool(&mut self) -> Option<bool> {
        match self.u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
    fn len(&mut self) -> Option<usize> {
        let n = self.u32()? as usize;
        // Every element takes at least one byte: reject absurd counts before allocating.
        (n <= self.b.len() - self.at).then_some(n)
    }
    fn bytes(&mut self) -> Option<Vec<u8>> {
        let n = self.len()?;
        Some(self.take(n)?.to_vec())
    }
    fn string(&mut self) -> Option<String> {
        String::from_utf8(self.bytes()?).ok()
    }
    fn u32s(&mut self) -> Option<Vec<u32>> {
        let n = self.len()?;
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(self.u32()?);
        }
        Some(v)
    }
}

fn put_type_test(w: &mut W, t: TypeTest) {
    w.u8(match t {
        TypeTest::Integer => 0,
        TypeTest::Float => 1,
        TypeTest::Number => 2,
        TypeTest::Atom => 3,
        TypeTest::Pid => 4,
        TypeTest::Reference => 5,
        TypeTest::Port => 6,
        TypeTest::Nil => 7,
        TypeTest::Binary => 8,
        TypeTest::Bitstring => 9,
        TypeTest::List => 10,
        TypeTest::NonEmptyList => 11,
        TypeTest::Tuple => 12,
        TypeTest::Map => 13,
        TypeTest::Function => 14,
        TypeTest::Boolean => 15,
        TypeTest::AnyNativeRecord => 16,
    });
}

fn get_type_test(r: &mut R) -> Option<TypeTest> {
    Some(match r.u8()? {
        0 => TypeTest::Integer,
        1 => TypeTest::Float,
        2 => TypeTest::Number,
        3 => TypeTest::Atom,
        4 => TypeTest::Pid,
        5 => TypeTest::Reference,
        6 => TypeTest::Port,
        7 => TypeTest::Nil,
        8 => TypeTest::Binary,
        9 => TypeTest::Bitstring,
        10 => TypeTest::List,
        11 => TypeTest::NonEmptyList,
        12 => TypeTest::Tuple,
        13 => TypeTest::Map,
        14 => TypeTest::Function,
        15 => TypeTest::Boolean,
        16 => TypeTest::AnyNativeRecord,
        _ => return None,
    })
}

fn put_cmp(w: &mut W, c: CmpOp) {
    w.u8(match c {
        CmpOp::EqExact => 0,
        CmpOp::NeExact => 1,
        CmpOp::Eq => 2,
        CmpOp::Ne => 3,
        CmpOp::Lt => 4,
        CmpOp::Ge => 5,
    });
}

fn get_cmp(r: &mut R) -> Option<CmpOp> {
    Some(match r.u8()? {
        0 => CmpOp::EqExact,
        1 => CmpOp::NeExact,
        2 => CmpOp::Eq,
        3 => CmpOp::Ne,
        4 => CmpOp::Lt,
        5 => CmpOp::Ge,
        _ => return None,
    })
}

fn put_float_op(w: &mut W, o: FloatOp) {
    w.u8(match o {
        FloatOp::Add => 0,
        FloatOp::Sub => 1,
        FloatOp::Mul => 2,
        FloatOp::Div => 3,
        FloatOp::Neg => 4,
        FloatOp::Sqrt => 5,
    });
}

fn get_float_op(r: &mut R) -> Option<FloatOp> {
    Some(match r.u8()? {
        0 => FloatOp::Add,
        1 => FloatOp::Sub,
        2 => FloatOp::Mul,
        3 => FloatOp::Div,
        4 => FloatOp::Neg,
        5 => FloatOp::Sqrt,
        _ => return None,
    })
}

fn put_bs_kind(w: &mut W, k: BsKind) {
    w.u8(match k {
        BsKind::Integer => 0,
        BsKind::Float => 1,
        BsKind::Binary => 2,
        BsKind::Utf8 => 3,
        BsKind::Utf16 => 4,
        BsKind::Utf32 => 5,
        BsKind::String => 6,
        BsKind::Append => 7,
        BsKind::PrivateAppend => 8,
    });
}

fn get_bs_kind(r: &mut R) -> Option<BsKind> {
    Some(match r.u8()? {
        0 => BsKind::Integer,
        1 => BsKind::Float,
        2 => BsKind::Binary,
        3 => BsKind::Utf8,
        4 => BsKind::Utf16,
        5 => BsKind::Utf32,
        6 => BsKind::String,
        7 => BsKind::Append,
        8 => BsKind::PrivateAppend,
        _ => return None,
    })
}

fn put_record_ref(w: &mut W, r: &RecordRef) {
    w.u32(r.mod_atom);
    w.u32(r.name_atom);
}

fn get_record_ref(r: &mut R) -> Option<RecordRef> {
    Some(RecordRef {
        mod_atom: r.u32()?,
        name_atom: r.u32()?,
    })
}

fn put_opt_record(w: &mut W, r: &Option<RecordRef>) {
    match r {
        None => w.u8(0),
        Some(x) => {
            w.u8(1);
            put_record_ref(w, x);
        }
    }
}

fn get_opt_record(r: &mut R) -> Option<Option<RecordRef>> {
    match r.u8()? {
        0 => Some(None),
        1 => Some(Some(get_record_ref(r)?)),
        _ => None,
    }
}

fn put_prim(w: &mut W, p: &PrimOp) {
    match p {
        PrimOp::TypeTest(t) => {
            w.u8(0);
            put_type_test(w, *t);
        }
        PrimOp::IsFunctionArity => w.u8(1),
        PrimOp::TestArity(n) => {
            w.u8(2);
            w.u32(*n);
        }
        PrimOp::IsTaggedTuple { arity, tag_atom } => {
            w.u8(3);
            w.u32(*arity);
            w.u32(*tag_atom);
        }
        PrimOp::IsNativeRecord(r) => {
            w.u8(4);
            put_record_ref(w, r);
        }
        PrimOp::IsRecordAccessible => w.u8(5),
        PrimOp::Cmp(c) => {
            w.u8(6);
            put_cmp(w, *c);
        }
        PrimOp::HasMapFields => w.u8(7),
        PrimOp::TupleSetElement { idx } => {
            w.u8(8);
            w.u32(*idx);
        }
        PrimOp::UpdateRecord {
            size,
            idxs,
            inplace,
        } => {
            w.u8(9);
            w.u32(*size);
            w.u32s(idxs);
            w.bool(*inplace);
        }
        PrimOp::MapGetElements => w.u8(10),
        PrimOp::MapPutAssoc => w.u8(11),
        PrimOp::MapPutExact => w.u8(12),
        PrimOp::PutRecord {
            record,
            create,
            keys,
        } => {
            w.u8(13);
            put_opt_record(w, record);
            w.bool(*create);
            w.u32s(keys);
        }
        PrimOp::GetRecordElements { keys } => {
            w.u8(14);
            w.u32s(keys);
        }
        PrimOp::GetRecordField { record, field } => {
            w.u8(15);
            put_opt_record(w, record);
            w.u32(*field);
        }
        PrimOp::GetException => w.u8(16),
        PrimOp::CatchValue => w.u8(17),
        PrimOp::BuildStacktrace => w.u8(18),
        PrimOp::RawRaise => w.u8(19),
        PrimOp::ReRaise => w.u8(20),
        PrimOp::Raise { class } => {
            w.u8(21);
            w.u64(*class);
        }
        PrimOp::FloatFromTerm => w.u8(22),
        PrimOp::FloatUnbox => w.u8(23),
        PrimOp::FloatBox => w.u8(24),
        PrimOp::FloatArith(o) => {
            w.u8(25);
            put_float_op(w, *o);
        }
        PrimOp::FloatArithUnchecked(o) => {
            w.u8(51);
            put_float_op(w, *o);
        }
        PrimOp::FloatCmp(c) => {
            w.u8(49);
            put_cmp(w, *c);
        }
        PrimOp::FloatTrunc { mod_atom, fun_atom } => {
            w.u8(50);
            w.u32(*mod_atom);
            w.u32(*fun_atom);
        }
        PrimOp::CheckTimeout => w.u8(26),
        PrimOp::RecvNext => w.u8(27),
        PrimOp::RecvTimeout => w.u8(28),
        PrimOp::RecvMarkerReserve => w.u8(29),
        PrimOp::RecvMarkerBind => w.u8(30),
        PrimOp::RecvMarkerUse => w.u8(31),
        PrimOp::RecvMarkerClear => w.u8(32),
        PrimOp::BsStartMatch => w.u8(33),
        PrimOp::BsGetPosition => w.u8(34),
        PrimOp::BsSetPosition => w.u8(35),
        PrimOp::BsGetTail => w.u8(36),
        PrimOp::BsTestTail { bits } => {
            w.u8(37);
            w.u64(*bits);
        }
        PrimOp::BsTestUnit { unit } => {
            w.u8(38);
            w.u32(*unit);
        }
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            w.u8(39);
            w.u64(*bits);
            w.u32(*unit);
        }
        PrimOp::BsEnsureExactly { bits } => {
            w.u8(40);
            w.u64(*bits);
        }
        PrimOp::BsMatchString { bits, bytes } => {
            w.u8(41);
            w.u64(*bits);
            w.bytes(bytes);
        }
        PrimOp::BsEqual { bits, value } => {
            w.u8(42);
            w.u32(*bits);
            w.u64(*value);
        }
        PrimOp::BsGet { kind, unit, flags } => {
            w.u8(43);
            put_bs_kind(w, *kind);
            w.u32(*unit);
            w.u32(*flags);
        }
        PrimOp::BsSkip { kind, unit, flags } => {
            w.u8(44);
            put_bs_kind(w, *kind);
            w.u32(*unit);
            w.u32(*flags);
        }
        PrimOp::BsInitWritable => w.u8(45),
        PrimOp::BsCreateBin { unit, segments } => {
            w.u8(46);
            w.u32(*unit);
            w.u32(segments.len() as u32);
            for s in segments {
                let BsSegment {
                    kind,
                    unit,
                    flags,
                    bytes,
                } = s;
                put_bs_kind(w, *kind);
                w.u32(*unit);
                w.u32(*flags);
                w.bytes(bytes);
            }
        }
        PrimOp::NifStart => w.u8(47),
        PrimOp::Bif {
            bif,
            mod_atom,
            fun_atom,
        } => {
            w.u8(48);
            w.u8(match bif {
                InlineBif::Element => 0,
                InlineBif::TupleSize => 1,
                InlineBif::Hd => 2,
                InlineBif::Tl => 3,
                InlineBif::ByteSize => 4,
                InlineBif::BitSize => 5,
                InlineBif::MathSqrt => 6,
                InlineBif::Trunc => 7,
                InlineBif::Rem => 8,
                InlineBif::Div => 9,
                InlineBif::Band => 10,
                InlineBif::Bor => 11,
                InlineBif::Bxor => 12,
                InlineBif::Bsl => 13,
                InlineBif::Bsr => 14,
                InlineBif::Bnot => 15,
            });
            w.u32(*mod_atom);
            w.u32(*fun_atom);
        }
    }
}

fn get_prim(r: &mut R) -> Option<PrimOp> {
    Some(match r.u8()? {
        0 => PrimOp::TypeTest(get_type_test(r)?),
        1 => PrimOp::IsFunctionArity,
        2 => PrimOp::TestArity(r.u32()?),
        3 => PrimOp::IsTaggedTuple {
            arity: r.u32()?,
            tag_atom: r.u32()?,
        },
        4 => PrimOp::IsNativeRecord(get_record_ref(r)?),
        5 => PrimOp::IsRecordAccessible,
        6 => PrimOp::Cmp(get_cmp(r)?),
        7 => PrimOp::HasMapFields,
        8 => PrimOp::TupleSetElement { idx: r.u32()? },
        9 => PrimOp::UpdateRecord {
            size: r.u32()?,
            idxs: r.u32s()?,
            inplace: r.bool()?,
        },
        10 => PrimOp::MapGetElements,
        11 => PrimOp::MapPutAssoc,
        12 => PrimOp::MapPutExact,
        13 => PrimOp::PutRecord {
            record: get_opt_record(r)?,
            create: r.bool()?,
            keys: r.u32s()?,
        },
        14 => PrimOp::GetRecordElements { keys: r.u32s()? },
        15 => PrimOp::GetRecordField {
            record: get_opt_record(r)?,
            field: r.u32()?,
        },
        16 => PrimOp::GetException,
        17 => PrimOp::CatchValue,
        18 => PrimOp::BuildStacktrace,
        19 => PrimOp::RawRaise,
        20 => PrimOp::ReRaise,
        21 => PrimOp::Raise { class: r.u64()? },
        22 => PrimOp::FloatFromTerm,
        23 => PrimOp::FloatUnbox,
        24 => PrimOp::FloatBox,
        25 => PrimOp::FloatArith(get_float_op(r)?),
        51 => PrimOp::FloatArithUnchecked(get_float_op(r)?),
        26 => PrimOp::CheckTimeout,
        27 => PrimOp::RecvNext,
        28 => PrimOp::RecvTimeout,
        29 => PrimOp::RecvMarkerReserve,
        30 => PrimOp::RecvMarkerBind,
        31 => PrimOp::RecvMarkerUse,
        32 => PrimOp::RecvMarkerClear,
        33 => PrimOp::BsStartMatch,
        34 => PrimOp::BsGetPosition,
        35 => PrimOp::BsSetPosition,
        36 => PrimOp::BsGetTail,
        37 => PrimOp::BsTestTail { bits: r.u64()? },
        38 => PrimOp::BsTestUnit { unit: r.u32()? },
        39 => PrimOp::BsEnsureAtLeast {
            bits: r.u64()?,
            unit: r.u32()?,
        },
        40 => PrimOp::BsEnsureExactly { bits: r.u64()? },
        41 => PrimOp::BsMatchString {
            bits: r.u64()?,
            bytes: r.bytes()?,
        },
        42 => PrimOp::BsEqual {
            bits: r.u32()?,
            value: r.u64()?,
        },
        43 => PrimOp::BsGet {
            kind: get_bs_kind(r)?,
            unit: r.u32()?,
            flags: r.u32()?,
        },
        44 => PrimOp::BsSkip {
            kind: get_bs_kind(r)?,
            unit: r.u32()?,
            flags: r.u32()?,
        },
        45 => PrimOp::BsInitWritable,
        46 => {
            let unit = r.u32()?;
            let n = r.len()?;
            let mut segments = Vec::with_capacity(n);
            for _ in 0..n {
                segments.push(BsSegment {
                    kind: get_bs_kind(r)?,
                    unit: r.u32()?,
                    flags: r.u32()?,
                    bytes: r.bytes()?,
                });
            }
            PrimOp::BsCreateBin { unit, segments }
        }
        47 => PrimOp::NifStart,
        49 => PrimOp::FloatCmp(get_cmp(r)?),
        50 => PrimOp::FloatTrunc {
            mod_atom: r.u32()?,
            fun_atom: r.u32()?,
        },
        48 => PrimOp::Bif {
            bif: match r.u8()? {
                0 => InlineBif::Element,
                1 => InlineBif::TupleSize,
                2 => InlineBif::Hd,
                3 => InlineBif::Tl,
                4 => InlineBif::ByteSize,
                5 => InlineBif::BitSize,
                6 => InlineBif::MathSqrt,
                7 => InlineBif::Trunc,
                8 => InlineBif::Rem,
                9 => InlineBif::Div,
                10 => InlineBif::Band,
                11 => InlineBif::Bor,
                12 => InlineBif::Bxor,
                13 => InlineBif::Bsl,
                14 => InlineBif::Bsr,
                15 => InlineBif::Bnot,
                _ => return None,
            },
            mod_atom: r.u32()?,
            fun_atom: r.u32()?,
        },
        _ => return None,
    })
}

fn put_reloc_kind(w: &mut W, k: RelocKind) {
    w.u8(match k {
        RelocKind::X86PcRel32 => 0,
        RelocKind::X86Pc32 => 1,
        RelocKind::AArch64Call26 => 2,
        RelocKind::AArch64AdrpPage21 => 3,
        RelocKind::AArch64AddLo12 => 4,
        RelocKind::Abs64 => 5,
    });
}

fn get_reloc_kind(r: &mut R) -> Option<RelocKind> {
    Some(match r.u8()? {
        0 => RelocKind::X86PcRel32,
        1 => RelocKind::X86Pc32,
        2 => RelocKind::AArch64Call26,
        3 => RelocKind::AArch64AdrpPage21,
        4 => RelocKind::AArch64AddLo12,
        5 => RelocKind::Abs64,
        _ => return None,
    })
}

fn put_sym_ref(w: &mut W, s: SymRef) {
    match s {
        SymRef::Literal(n) => {
            w.u8(0);
            w.u32(n);
        }
        SymRef::XEntry(f) => {
            w.u8(1);
            w.u32(f);
        }
        SymRef::XRet => w.u8(2),
    }
}

fn get_sym_ref(r: &mut R) -> Option<SymRef> {
    Some(match r.u8()? {
        0 => SymRef::Literal(r.u32()?),
        1 => SymRef::XEntry(r.u32()?),
        2 => SymRef::XRet,
        _ => return None,
    })
}

fn put_root(w: &mut W, x: &StackMapRoot) {
    let StackMapRoot {
        loc_kind,
        root_kind,
        reg_or_slot,
    } = x;
    w.u8(match loc_kind {
        GcLocKind::PhysReg => 0,
        GcLocKind::StackSlot => 1,
    });
    w.u8(match root_kind {
        GcRootKind::TaggedTerm => 0,
        GcRootKind::RawHeapPtr => 1,
        GcRootKind::BinaryMatchBase => 2,
    });
    w.i16(*reg_or_slot);
}

fn get_root(r: &mut R) -> Option<StackMapRoot> {
    Some(StackMapRoot {
        loc_kind: match r.u8()? {
            0 => GcLocKind::PhysReg,
            1 => GcLocKind::StackSlot,
            _ => return None,
        },
        root_kind: match r.u8()? {
            0 => GcRootKind::TaggedTerm,
            1 => GcRootKind::RawHeapPtr,
            2 => GcRootKind::BinaryMatchBase,
            _ => return None,
        },
        reg_or_slot: r.i16()?,
    })
}

fn put_regalloc_source(w: &mut W, s: RegAllocSource) {
    w.u8(match s {
        RegAllocSource::Witness => 0,
        RegAllocSource::Baseline => 1,
        RegAllocSource::BaselineAfterRejectedWitness => 2,
    });
}

fn get_regalloc_source(r: &mut R) -> Option<RegAllocSource> {
    Some(match r.u8()? {
        0 => RegAllocSource::Witness,
        1 => RegAllocSource::Baseline,
        2 => RegAllocSource::BaselineAfterRejectedWitness,
        _ => return None,
    })
}

const ENTRY_MAGIC: &[u8] = b"bk1\0";

/// A cached function: the parts of its `PhysMachFunction` assembly reads (scalars, primitive
/// descriptors, and its literal `LeaSym`s as the only ops), and its code.
struct CachedFunc {
    stub: PhysMachFunction,
    code: FuncCode,
}

fn encode_entry(f: &PhysMachFunction, c: &FuncCode) -> Vec<u8> {
    let mut w = W::default();
    w.0.extend_from_slice(ENTRY_MAGIC);
    // Selected function (scalars + primitive descriptors; ops, safepoints and the register
    // assignment are consumed by the encoder only).
    w.u32(f.id.0);
    w.u32(f.mod_atom);
    w.u32(f.fun_atom);
    w.u16(f.arity);
    w.u32(f.nparams);
    w.u32(f.nrets);
    w.u32(f.frame_size);
    w.u32(f.num_labels);
    put_regalloc_source(&mut w, f.regalloc_source);
    w.u32(f.prims.len() as u32);
    for p in &f.prims {
        put_prim(&mut w, p);
    }
    // Literals the code materializes (`LeaSym` of a literal): assembly emits a root symbol for
    // each of them, and is the only reader of the selected ops besides the encoder.
    let mut lits: Vec<u32> = f
        .ops
        .iter()
        .filter_map(|op| match op {
            MachOp::LeaSym {
                sym: SymRef::Literal(n),
                ..
            } => Some(*n),
            _ => None,
        })
        .collect();
    lits.sort_unstable();
    lits.dedup();
    w.u32s(&lits);
    // Code.
    let FuncCode {
        text,
        relocs,
        func_fixups,
        sym_fixups,
        layout,
        meta,
    } = c;
    w.bytes(text);
    w.u32(relocs.len() as u32);
    for Relocation {
        offset,
        symbol,
        kind,
        addend,
    } in relocs
    {
        w.u32(*offset);
        w.bytes(symbol.as_bytes());
        put_reloc_kind(&mut w, *kind);
        w.i64(*addend);
    }
    w.u32(func_fixups.len() as u32);
    for FuncFixup { pos, func } in func_fixups {
        w.u32(*pos);
        w.u32(*func);
    }
    w.u32(sym_fixups.len() as u32);
    for (pos, s) in sym_fixups {
        w.u32(*pos);
        put_sym_ref(&mut w, *s);
    }
    let FuncLayout {
        start,
        len,
        safepoint_pcs,
    } = layout;
    w.u32(*start);
    w.u32(*len);
    w.u32s(safepoint_pcs);
    let FuncMeta {
        symbol,
        stack_maps,
        pcln,
        missing_safepoint,
    } = meta;
    w.bytes(symbol.as_bytes());
    w.u32(stack_maps.len() as u32);
    for StackMapEntry {
        pc_offset,
        frame_size,
        roots,
    } in stack_maps
    {
        w.u32(*pc_offset);
        w.u16(*frame_size);
        w.u32(roots.len() as u32);
        for x in roots {
            put_root(&mut w, x);
        }
    }
    w.u32(pcln.len() as u32);
    for PclnEntry {
        pc_offset,
        mod_atom,
        fun_atom,
        arity,
        line,
        inline_parent,
    } in pcln
    {
        w.u32(*pc_offset);
        w.u32(*mod_atom);
        w.u32(*fun_atom);
        w.u16(*arity);
        w.u32(*line);
        w.i32(*inline_parent);
    }
    w.bool(*missing_safepoint);
    w.0
}

fn decode_entry(b: &[u8]) -> Option<CachedFunc> {
    let mut r = R { b, at: 0 };
    if r.take(ENTRY_MAGIC.len())? != ENTRY_MAGIC {
        return None;
    }
    let id = FuncId(r.u32()?);
    let mod_atom = r.u32()?;
    let fun_atom = r.u32()?;
    let arity = r.u16()?;
    let nparams = r.u32()?;
    let nrets = r.u32()?;
    let frame_size = r.u32()?;
    let num_labels = r.u32()?;
    let regalloc_source = get_regalloc_source(&mut r)?;
    let n = r.len()?;
    let mut prims = Vec::with_capacity(n);
    for _ in 0..n {
        prims.push(get_prim(&mut r)?);
    }
    let lits = r.u32s()?;
    let stub = PhysMachFunction {
        id,
        mod_atom,
        fun_atom,
        arity,
        nparams,
        nrets,
        frame_size,
        num_labels,
        ops: lits
            .into_iter()
            .map(|n| MachOp::LeaSym {
                dst: 0,
                sym: SymRef::Literal(n),
            })
            .collect(),
        safepoints: Vec::new(),
        regalloc: FuncRegAllocWitness {
            func: id,
            frame_size: 0,
            assignments: Vec::new(),
        },
        regalloc_source,
        prims,
    };
    let text = r.bytes()?;
    let n = r.len()?;
    let mut relocs = Vec::with_capacity(n);
    for _ in 0..n {
        relocs.push(Relocation {
            offset: r.u32()?,
            symbol: r.string()?,
            kind: get_reloc_kind(&mut r)?,
            addend: r.i64()?,
        });
    }
    let n = r.len()?;
    let mut func_fixups = Vec::with_capacity(n);
    for _ in 0..n {
        func_fixups.push(FuncFixup {
            pos: r.u32()?,
            func: r.u32()?,
        });
    }
    let n = r.len()?;
    let mut sym_fixups = Vec::with_capacity(n);
    for _ in 0..n {
        sym_fixups.push((r.u32()?, get_sym_ref(&mut r)?));
    }
    let layout = FuncLayout {
        start: r.u32()?,
        len: r.u32()?,
        safepoint_pcs: r.u32s()?,
    };
    let symbol = r.string()?;
    let n = r.len()?;
    let mut stack_maps = Vec::with_capacity(n);
    for _ in 0..n {
        let pc_offset = r.u32()?;
        let frame_size = r.u16()?;
        let k = r.len()?;
        let mut roots = Vec::with_capacity(k);
        for _ in 0..k {
            roots.push(get_root(&mut r)?);
        }
        stack_maps.push(StackMapEntry {
            pc_offset,
            frame_size,
            roots,
        });
    }
    let n = r.len()?;
    let mut pcln = Vec::with_capacity(n);
    for _ in 0..n {
        pcln.push(PclnEntry {
            pc_offset: r.u32()?,
            mod_atom: r.u32()?,
            fun_atom: r.u32()?,
            arity: r.u16()?,
            line: r.u32()?,
            inline_parent: r.i32()?,
        });
    }
    let missing_safepoint = r.bool()?;
    if r.at != b.len() {
        return None;
    }
    Some(CachedFunc {
        stub,
        code: FuncCode {
            text,
            relocs,
            func_fixups,
            sym_fixups,
            layout,
            meta: FuncMeta {
                symbol,
                stack_maps,
                pcln,
                missing_safepoint,
            },
        },
    })
}

// ---------------------------------------------------------------------------------------------
// The cached backend.
// ---------------------------------------------------------------------------------------------

/// Hit / miss counts of one cached backend run.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct BackendCacheStats {
    pub functions: usize,
    /// Functions whose selection (V5) was skipped.
    pub select_hits: usize,
    /// Functions whose selection and encoding (V5 + V6) were both skipped.
    pub code_hits: usize,
}

/// `compile_ssa_timed` (V4 → V6) behind the per-function backend CAS: same object, with V5
/// and V6 skipped for every function whose inputs are unchanged (see the module docs).
pub fn compile_ssa_cached(
    prog: &SsaProgram,
    target: Target,
    witness: &ProgramWitness,
    cache: &Cas,
    t: &mut Timings,
) -> Result<(CompiledProgram, BackendCacheStats), CompileError> {
    use beamc_core::mach;
    let low = crate::pipeline::lower_program_par(prog)?;
    t.mark("V4.lower_rt");
    let n = low.functions.len();
    let nothrow = mach::compute_nothrow(&low);
    t.mark("V5.nothrow");
    let mut exported = vec![false; n];
    for e in &low.exports {
        if let Some(x) = exported.get_mut(e.3 .0 as usize) {
            *x = true;
        }
    }
    let mut witness_of = HashMap::with_capacity(witness.regalloc.len());
    for lf in &low.functions {
        if let Some(k) = beamc_core::mach::find_witness(&witness.regalloc, lf.ssa.id) {
            witness_of.insert(lf.ssa.id.0, k);
        }
    }
    let kc = KeyCtx {
        target,
        low: &low,
        nothrow: &nothrow,
        exported,
        regalloc: &witness.regalloc,
        witness_of,
    };
    let idx: Vec<usize> = (0..n).collect();
    let (keys, (sel_pack, code_pack)) = std::thread::scope(|s| {
        let packs = s.spawn(|| (Pack::load(cache, SEL_PACK), Pack::load(cache, CODE_PACK)));
        let keys = par_map(&idx, |_, &i| kc.selection_key(i));
        (keys, packs.join().expect("pack load panicked"))
    });
    t.mark("V5.keys");
    // V5 for every function without a cached primitive-descriptor count.
    let counts: Vec<Option<u32>> = keys
        .iter()
        .map(|k| {
            sel_pack
                .get(k)
                .and_then(|b| b.try_into().ok().map(u32::from_le_bytes))
        })
        .collect();
    let select = |i: usize| mach::select_function(&low, i, target, &witness.regalloc, &nothrow);
    let mut selected: Vec<Option<PhysMachFunction>> = Vec::with_capacity(n);
    for r in par_map(&idx, |_, &i| counts[i].is_none().then(|| select(i))) {
        selected.push(r.transpose()?);
    }
    let mut prim_base = Vec::with_capacity(n);
    let mut acc = 0u32;
    for i in 0..n {
        prim_base.push(acc);
        acc += match (&selected[i], counts[i]) {
            (Some(f), _) => f.prims.len() as u32,
            (None, Some(c)) => c,
            (None, None) => unreachable!("selected or counted"),
        };
    }
    let code_keys: Vec<CacheKey> = keys
        .iter()
        .zip(&prim_base)
        .map(|(k, &b)| code_key(k, b))
        .collect();
    let cached: Vec<Option<CachedFunc>> = par_map(&idx, |_, &i| {
        code_pack.get(&code_keys[i]).and_then(decode_entry)
    });
    // A selection hit whose code entry is missing (its primitive base moved) is selected now.
    let late: Vec<Option<Result<PhysMachFunction, CompileError>>> = par_map(&idx, |_, &i| {
        (cached[i].is_none() && selected[i].is_none()).then(|| select(i))
    });
    let mut stats = BackendCacheStats {
        functions: n,
        ..Default::default()
    };
    let mut functions = Vec::with_capacity(n);
    let mut codes: Vec<Option<FuncCode>> = Vec::with_capacity(n);
    for (i, ((sel, late), c)) in selected.into_iter().zip(late).zip(cached).enumerate() {
        if counts[i].is_some() {
            stats.select_hits += 1;
        }
        match (sel, late, c) {
            (Some(f), _, Some(c)) if c.stub.prims.len() == f.prims.len() => {
                // Selected (selection-count miss) but the code is cached: keep the fresh
                // function, reuse the code.
                functions.push(f);
                codes.push(Some(c.code));
                stats.code_hits += 1;
            }
            (Some(f), _, _) => {
                functions.push(f);
                codes.push(None);
            }
            (None, Some(f), _) => {
                functions.push(f?);
                codes.push(None);
            }
            (None, None, Some(c)) => {
                if c.stub.prims.len() as u32 != counts[i].unwrap_or(u32::MAX) {
                    return Err(CompileError {
                        stage: "V5",
                        message: "backend cache: inconsistent primitive count".into(),
                    });
                }
                functions.push(c.stub);
                codes.push(Some(c.code));
                stats.code_hits += 1;
            }
            (None, None, None) => unreachable!("selected, late-selected or cached"),
        }
    }
    let phys = PhysMachProgram {
        atom_table: low.atom_table.clone(),
        functions,
        exports: low.exports.clone(),
        literals: low.literals.clone(),
        on_load: low.on_load.clone(),
        records: low.records.clone(),
    };
    crate::drop_in_background(low);
    t.mark("V5.mach");
    let ctx = encode_context(&phys);
    if ctx.prim_bases != prim_base {
        return Err(CompileError {
            stage: "V6",
            message: "backend cache: primitive bases disagree".into(),
        });
    }
    let encoded: Vec<Option<Result<FuncCode, CompileError>>> = par_map(&idx, |_, &i| {
        codes[i]
            .is_none()
            .then(|| encode_function_code(&phys, &ctx, i, target))
    });
    let mut all = Vec::with_capacity(n);
    let mut new_entries: Vec<usize> = Vec::new();
    for (i, (c, e)) in codes.into_iter().zip(encoded).enumerate() {
        match (c, e) {
            (Some(c), _) => all.push(c),
            (None, Some(e)) => {
                all.push(e?);
                new_entries.push(i);
            }
            (None, None) => unreachable!("cached or encoded"),
        }
    }
    t.mark("V6.encode");
    // New entries: the selection count of every selection miss, the code of every function
    // encoded in this build.
    for (i, k) in keys.iter().enumerate() {
        if counts[i].is_none() {
            sel_pack.put(
                *k,
                (phys.functions[i].prims.len() as u32)
                    .to_le_bytes()
                    .to_vec(),
            );
        }
    }
    let blobs = par_map(&new_entries, |_, &i| {
        (code_keys[i], encode_entry(&phys.functions[i], &all[i]))
    });
    for (k, b) in blobs {
        code_pack.put(k, b);
    }
    let out = assemble_program(&phys, target, all)?;
    t.mark("V6.assemble");
    crate::drop_in_background(phys);
    // A failed cache write only costs future misses.
    let _ = sel_pack.flush();
    let _ = code_pack.flush();
    t.mark("cas.store");
    Ok((out, stats))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scan_writer_finds_func_ids_and_literals() {
        use std::fmt::Write as _;
        let mut h = Sha256::new();
        let mut w = ScanWriter {
            h: &mut h,
            win: 0,
            mode: 0,
            num: 0,
            digits: false,
            funcs: Vec::new(),
            lits: Vec::new(),
        };
        // Pieces split across writes, as `Debug` emits them.
        for piece in [
            "CallDirect { callee: Func",
            "Id(",
            "12",
            "3), x: FuncId(7) } ConstLiteral { dst: ValId(1),",
            " lit: 45 } split: 9 lit: 3 FuncId(x)",
        ] {
            w.write_str(piece).unwrap();
        }
        w.end();
        assert_eq!(w.funcs, vec![123, 7]);
        assert_eq!(w.lits, vec![45, 3]);
    }

    #[test]
    fn entry_codec_round_trips() {
        let f = PhysMachFunction {
            id: FuncId(9),
            mod_atom: 3,
            fun_atom: 4,
            arity: 2,
            nparams: 2,
            nrets: 1,
            frame_size: 48,
            num_labels: 7,
            ops: Vec::new(),
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness {
                func: FuncId(9),
                frame_size: 0,
                assignments: Vec::new(),
            },
            regalloc_source: RegAllocSource::Witness,
            prims: vec![
                PrimOp::TypeTest(TypeTest::Map),
                PrimOp::PutRecord {
                    record: Some(RecordRef {
                        mod_atom: 1,
                        name_atom: 2,
                    }),
                    create: true,
                    keys: vec![5, 6],
                },
                PrimOp::BsCreateBin {
                    unit: 8,
                    segments: vec![BsSegment {
                        kind: BsKind::String,
                        unit: 8,
                        flags: 0,
                        bytes: b"hi".to_vec(),
                    }],
                },
                PrimOp::FloatArith(FloatOp::Div),
                PrimOp::FloatArith(FloatOp::Sqrt),
                PrimOp::Bif {
                    bif: InlineBif::MathSqrt,
                    mod_atom: 7,
                    fun_atom: 8,
                },
                PrimOp::FloatArithUnchecked(FloatOp::Mul),
                PrimOp::FloatArithUnchecked(FloatOp::Sqrt),
                PrimOp::Bif {
                    bif: InlineBif::Band,
                    mod_atom: 7,
                    fun_atom: 9,
                },
                PrimOp::Bif {
                    bif: InlineBif::Bor,
                    mod_atom: 7,
                    fun_atom: 10,
                },
                PrimOp::Bif {
                    bif: InlineBif::Bxor,
                    mod_atom: 7,
                    fun_atom: 11,
                },
                PrimOp::Bif {
                    bif: InlineBif::Bsl,
                    mod_atom: 7,
                    fun_atom: 12,
                },
                PrimOp::Bif {
                    bif: InlineBif::Bsr,
                    mod_atom: 7,
                    fun_atom: 13,
                },
                PrimOp::Bif {
                    bif: InlineBif::Bnot,
                    mod_atom: 7,
                    fun_atom: 14,
                },
                PrimOp::NifStart,
            ],
        };
        let c = FuncCode {
            text: vec![0x90, 0xC3],
            relocs: vec![Relocation {
                offset: 1,
                symbol: "beamrt_x".into(),
                kind: RelocKind::X86PcRel32,
                addend: -4,
            }],
            func_fixups: vec![FuncFixup { pos: 3, func: 2 }],
            sym_fixups: vec![(5, SymRef::XEntry(4)), (9, SymRef::XRet)],
            layout: FuncLayout {
                start: 0,
                len: 2,
                safepoint_pcs: vec![1, u32::MAX],
            },
            meta: FuncMeta {
                symbol: "beam__m__f__2__f9".into(),
                stack_maps: vec![StackMapEntry {
                    pc_offset: 1,
                    frame_size: 48,
                    roots: vec![StackMapRoot {
                        loc_kind: GcLocKind::StackSlot,
                        root_kind: GcRootKind::TaggedTerm,
                        reg_or_slot: -8,
                    }],
                }],
                pcln: vec![PclnEntry {
                    pc_offset: 0,
                    mod_atom: 3,
                    fun_atom: 4,
                    arity: 2,
                    line: 17,
                    inline_parent: -1,
                }],
                missing_safepoint: false,
            },
        };
        let b = encode_entry(&f, &c);
        let d = decode_entry(&b).unwrap();
        assert_eq!(d.code, c);
        assert_eq!(d.stub.prims, f.prims);
        assert_eq!(
            (
                d.stub.id,
                d.stub.nparams,
                d.stub.frame_size,
                d.stub.num_labels
            ),
            (f.id, f.nparams, f.frame_size, f.num_labels)
        );
        // Truncated or extended entries are rejected.
        assert!(decode_entry(&b[..b.len() - 1]).is_none());
        let mut longer = b.clone();
        longer.push(0);
        assert!(decode_entry(&longer).is_none());
    }
}
