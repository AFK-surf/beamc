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
//! * the module and function names used to select static BIF calls and tail calls,
//! * the IRC witness `find_witness(regalloc, f.id)` and the target;
//!
//! `encode::encode_function_code(prog, ctx, i, target)` reads the selected function, its
//! export flag and primitive-ID instruction width, and the symbol names of itself and of
//! the x-entries it references (module / function atom names, arity, `FuncId`, export flag of
//! those functions).
//!
//! The *selection key* `K_i` hashes those inputs plus the compiler build. The summary
//! records function and literal references through the canonical IR encoder, and BIF atom
//! references from the lowered calls. The code pack uses that key directly, with a separate
//! key for wide AArch64 IDs. It stores the encoded function (`FuncCode`) and the fields of the
//! selected function that `encode::assemble_program` reads (id, atoms, arity, parameter /
//! return counts, frame size, label count, primitive descriptors, the literals its code
//! materializes). V4 (`lower_rt`) and the
//! whole-program `compute_nothrow` always run: they are the inputs of the keys.
//!
//! A warm build therefore produces the same object as a cold one (pinned by
//! `warm_backend_cache_is_byte_identical_to_cold` in `tests/corpus_tests.rs`, for a body edit
//! and for a function added to the last module, on every target). Functions whose inputs
//! changed are selected and encoded again. Global primitive IDs are assigned at assembly,
//! so changes to descriptor counts in other functions allow code reuse.

use std::sync::OnceLock;

use beamc_core::abi::{GcLocKind, GcRootKind, PclnEntry, StackMapEntry, StackMapRoot};
use beamc_core::encode::{
    encode_function_code, AssemblyOptions, CompiledProgram,
    EncodeCtx, FuncCode, FuncFixup, FuncLayout, FuncMeta, OutlineInfo, OutlinePatch, OutlineRun,
    PrimFixup, RelocKind, Relocation,
};
use beamc_core::lower_rt::{LowFunction, LowProgram};
use beamc_core::mach::{
    CompactColdSummary, JumpTable, MachOp, MatchCtxCallArg, MatchCtxSummary, NothrowSummary,
    PhysMachFunction, PhysMachProgram,
    RegAllocSource, SwitchTableKind, SwitchValKind, SymRef,
};
use beamc_core::ssa::{
    BsKind, BsSegment, CallConv, CmpOp, FloatOp, FuncId, InlineBif, PrimOp, RecordName, RecordRef, RecordScope,
    SsaFunction, SsaInstr, SsaProgram, SsaTerm, TypeTest, ValType,
};
use beamc_core::witness::{FuncRegAllocWitness, PhysLoc, ProgramWitness};
use beamc_core::{CompileError, Target};

use crate::cas::{CacheKey, Cas, Pack, Sha256};
use crate::pipeline::{par_map, Timings};
use crate::v3_cache::Enc;

/// Bump when the key derivation or the entry codec changes.
pub const BACKEND_CAS_SCHEMA: &str = "beamc-backend-cas-v20";
/// Pack namespace: code key -> encoded function.
pub const CODE_PACK: &str = "bk-code";

/// Identity of the running compiler build: the SHA-256 of its executable's bytes
/// (`compiler_id::compiler_digest`). Cached machine code is only valid for the compiler that
/// produced it (the crate version never changes between commits). Content, not path, size or
/// modification time: an installed copy that does not keep the mtime (a CI cache restore, a
/// fresh download) is the same compiler, and two different builds can share all three.
///
/// Without a content identity (`compiler_digest` is `None`) the id is unique to this process,
/// so no entry is shared across processes; the command line does not use its cache at all then.
pub fn build_id() -> &'static [u8; 32] {
    static ID: OnceLock<[u8; 32]> = OnceLock::new();
    ID.get_or_init(|| {
        let mut h = Sha256::new();
        h.update(b"beamc-build-id-v2");
        h.update(env!("CARGO_PKG_VERSION").as_bytes());
        match crate::compiler_id::compiler_digest() {
            Some(d) => h.update(d),
            None => {
                // No identity: never share entries across processes.
                h.update(b"process");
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

/// Pack namespace: lowering key -> `LowSummary` of the lowered function.
pub const LOW_PACK: &str = "bk-low";

fn target_tag(t: Target) -> u8 {
    match t {
        Target::LinuxX86_64 => 0,
        Target::LinuxAArch64 => 1,
        Target::MacOSAArch64 => 2,
    }
}

/// `L_i`: V4 lowers function `i` from its optimized SSA and the program's `all` atom id alone
/// (`lower_rt::lower_function_with_atom`), so the canonical bytes of both name the lowered
/// function.
fn lowering_key(f: &SsaFunction, all_atom: u32) -> CacheKey {
    let mut e = Enc::default();
    e.function(f);
    let mut h = Sha256::new();
    put_part(&mut h, BACKEND_CAS_SCHEMA.as_bytes());
    put_part(&mut h, b"low");
    put_part(&mut h, build_id());
    put_part(&mut h, &all_atom.to_le_bytes());
    put_part(&mut h, &e.out);
    CacheKey(h.finish())
}

/// What the backend reads of a lowered function outside its own selection: its header (the
/// signature its callers' selection reads), its `nothrow` summary, and the functions,
/// literal nodes and static BIF atoms its selection depends on.
#[derive(Debug, Clone, PartialEq, Eq)]
struct LowSummary {
    /// The lowered function without blocks or value types.
    header: SsaFunction,
    nothrow: NothrowSummary,
    compact_cold: CompactColdSummary,
    match_ctx: MatchCtxSummary,
    /// Sorted, deduplicated; includes the function itself.
    funcs: Vec<u32>,
    /// Sorted, deduplicated.
    lits: Vec<u32>,
    /// Module and function atoms of static BIF calls, sorted and deduplicated.
    bif_atoms: Vec<u32>,
}

fn header_of(f: &SsaFunction) -> SsaFunction {
    SsaFunction {
        id: f.id,
        mod_atom: f.mod_atom,
        fun_atom: f.fun_atom,
        arity: f.arity,
        conv: f.conv,
        param_types: f.param_types.clone(),
        ret_types: f.ret_types.clone(),
        blocks: Vec::new(),
        val_types: Vec::new(),
    }
}

fn summarize(lf: &LowFunction) -> LowSummary {
    let f = &lf.ssa;
    // The canonical encoder records every function and literal id the IR names (safepoints
    // name neither).
    let mut e = Enc::default();
    e.function(f);
    let mut funcs = e.funcs;
    funcs.push(f.id.0);
    funcs.sort_unstable();
    funcs.dedup();
    let mut lits = e.lits;
    lits.sort_unstable();
    lits.dedup();
    let mut bif_atoms = Vec::new();
    for block in &f.blocks {
        for instr in &block.instrs {
            if let SsaInstr::CallBif { mod_atom, fun_atom, .. } = instr {
                bif_atoms.extend([*mod_atom, *fun_atom]);
            }
        }
        if let SsaTerm::TailCallBif { mod_atom, fun_atom, .. } = &block.term {
            bif_atoms.extend([*mod_atom, *fun_atom]);
        }
    }
    bif_atoms.sort_unstable();
    bif_atoms.dedup();
    LowSummary {
        header: header_of(f),
        nothrow: beamc_core::mach::nothrow_summary(f),
        compact_cold: beamc_core::mach::compact_cold_summary(f),
        match_ctx: beamc_core::mach::match_ctx_summary(f),
        funcs,
        lits,
        bif_atoms,
    }
}

const SUMMARY_MAGIC: &[u8] = b"bkl4";

fn put_tys(w: &mut W, ts: &[ValType]) {
    w.u32(ts.len() as u32);
    for t in ts {
        w.u8(match t {
            ValType::Term => 0,
            ValType::I64 => 1,
            ValType::F64 => 2,
            ValType::Bool => 3,
            ValType::RawHeapPtr => 4,
        });
    }
}

fn get_tys(r: &mut R) -> Option<Vec<ValType>> {
    let n = r.len()?;
    let mut v = Vec::with_capacity(n);
    for _ in 0..n {
        v.push(match r.u8()? {
            0 => ValType::Term,
            1 => ValType::I64,
            2 => ValType::F64,
            3 => ValType::Bool,
            4 => ValType::RawHeapPtr,
            _ => return None,
        });
    }
    Some(v)
}

fn encode_summary(s: &LowSummary) -> Vec<u8> {
    let mut w = W::default();
    w.0.extend_from_slice(SUMMARY_MAGIC);
    let h = &s.header;
    w.u32(h.id.0);
    w.u32(h.mod_atom);
    w.u32(h.fun_atom);
    w.u16(h.arity);
    w.u8(match h.conv {
        CallConv::Boxed => 0,
        CallConv::UnboxedWorker => 1,
    });
    put_tys(&mut w, &h.param_types);
    put_tys(&mut w, &h.ret_types);
    w.bool(s.nothrow.local);
    w.u32s(&s.nothrow.callees);
    w.bool(s.compact_cold.small);
    w.bool(s.compact_cold.has_loop);
    w.u32s(&s.compact_cold.callees);
    w.u32s(&s.compact_cold.make_funs);
    w.u64(s.match_ctx.term_params);
    w.u32(s.match_ctx.call_args.len() as u32);
    for a in &s.match_ctx.call_args {
        w.u32(a.callee);
        w.u8(a.arg_idx);
        w.bool(a.unknown);
        w.u64(a.params);
    }
    w.u32s(&s.match_ctx.make_funs);
    w.u32s(&s.match_ctx.direct_callees);
    w.u32s(&s.funcs);
    w.u32s(&s.lits);
    w.u32s(&s.bif_atoms);
    w.0
}

fn decode_summary(b: &[u8]) -> Option<LowSummary> {
    let rest = b.strip_prefix(SUMMARY_MAGIC)?;
    let mut r = R { b: rest, at: 0 };
    let header = SsaFunction {
        id: FuncId(r.u32()?),
        mod_atom: r.u32()?,
        fun_atom: r.u32()?,
        arity: r.u16()?,
        conv: match r.u8()? {
            0 => CallConv::Boxed,
            1 => CallConv::UnboxedWorker,
            _ => return None,
        },
        param_types: get_tys(&mut r)?,
        ret_types: get_tys(&mut r)?,
        blocks: Vec::new(),
        val_types: Vec::new(),
    };
    let local = r.bool()?;
    let callees = r.u32s()?;
    let cc_small = r.bool()?;
    let cc_has_loop = r.bool()?;
    let cc_callees = r.u32s()?;
    let cc_make_funs = r.u32s()?;
    let mc_term_params = r.u64()?;
    let mc_n = r.u32()? as usize;
    let mut mc_call_args = Vec::with_capacity(mc_n);
    for _ in 0..mc_n {
        mc_call_args.push(MatchCtxCallArg {
            callee: r.u32()?,
            arg_idx: r.u8()?,
            unknown: r.bool()?,
            params: r.u64()?,
        });
    }
    let mc_make_funs = r.u32s()?;
    let mc_direct_callees = r.u32s()?;
    let funcs = r.u32s()?;
    let lits = r.u32s()?;
    let bif_atoms = r.u32s()?;
    if r.at != rest.len() {
        return None;
    }
    Some(LowSummary {
        header,
        nothrow: NothrowSummary { local, callees },
        compact_cold: CompactColdSummary {
            small: cc_small,
            has_loop: cc_has_loop,
            callees: cc_callees,
            make_funs: cc_make_funs,
        },
        match_ctx: MatchCtxSummary {
            term_params: mc_term_params,
            call_args: mc_call_args,
            make_funs: mc_make_funs,
            direct_callees: mc_direct_callees,
        },
        funcs,
        lits,
        bif_atoms,
    })
}

/// Whole-program inputs of the per-function selection keys.
struct KeyCtx<'a> {
    target: Target,
    prog: &'a SsaProgram,
    sums: &'a [LowSummary],
    nothrow: &'a [bool],
    compact_cold: &'a [bool],
    match_ctx_params: &'a [u64],
    exported: Vec<bool>,
    regalloc: &'a [FuncRegAllocWitness],
}

fn put_name(e: &mut Enc, prog: &SsaProgram, a: u32) {
    match prog.atom_table.get(a as usize) {
        Some(s) => {
            e.u8(1);
            e.bytes(s.as_bytes());
        }
        None => e.u8(0),
    }
}

impl KeyCtx<'_> {
    /// `K_i`: everything `select_function` and `encode_function_code` read for function `i`
    /// except its primitive-descriptor base: the lowered function (through `L_i`), its
    /// `nothrow` / export bits and symbol names, its IRC witness, the target, and for every
    /// referenced function, literal and BIF atom, what selection and encoding read of it.
    fn selection_key(&self, i: usize, lkey: &CacheKey) -> CacheKey {
        let s = &self.sums[i];
        let prog = self.prog;
        let mut e = Enc::default();
        e.u8(target_tag(self.target));
        e.out.extend_from_slice(&lkey.0);
        e.bool(self.nothrow[i]);
        e.bool(self.compact_cold[i]);
        e.u64(self.match_ctx_params[i]);
        e.bool(self.exported[i]);
        put_name(&mut e, prog, s.header.mod_atom);
        put_name(&mut e, prog, s.header.fun_atom);
        match beamc_core::mach::find_witness(self.regalloc, s.header.id) {
            Some(w) => {
                let w = &self.regalloc[w];
                e.u8(1);
                e.u32(w.func.0);
                e.u32(w.frame_size);
                e.len(w.assignments.len());
                for (v, loc) in &w.assignments {
                    e.u32(v.0);
                    match loc {
                        PhysLoc::Reg(r) => {
                            e.u8(0);
                            e.u8(*r);
                        }
                        PhysLoc::SpillSlot(o) => {
                            e.u8(1);
                            e.u32(*o as u32);
                        }
                    }
                }
            }
            None => e.u8(0),
        }
        e.len(s.funcs.len());
        for &c in &s.funcs {
            e.u32(c);
            match self.sums.get(c as usize) {
                Some(g) => {
                    let g = &g.header;
                    e.u8(1);
                    e.u32(g.id.0);
                    e.u32(g.mod_atom);
                    put_name(&mut e, prog, g.mod_atom);
                    e.u32(g.fun_atom);
                    put_name(&mut e, prog, g.fun_atom);
                    e.u16(g.arity);
                    e.u8(match g.conv {
                        CallConv::Boxed => 0,
                        CallConv::UnboxedWorker => 1,
                    });
                    e.tys(&g.param_types);
                    e.tys(&g.ret_types);
                    e.bool(self.nothrow[c as usize]);
                    e.bool(self.exported[c as usize]);
                }
                None => e.u8(0),
            }
        }
        e.len(s.lits.len());
        for &l in &s.lits {
            e.u32(l);
            match prog.literals.get(l as usize) {
                Some(n) => {
                    e.u8(1);
                    e.lit_node(n);
                }
                None => e.u8(0),
            }
        }
        e.len(s.bif_atoms.len());
        for &atom in &s.bif_atoms {
            put_name(&mut e, prog, atom);
        }
        let mut h = Sha256::new();
        put_part(&mut h, BACKEND_CAS_SCHEMA.as_bytes());
        put_part(&mut h, b"sel");
        put_part(&mut h, build_id());
        put_part(&mut h, &e.out);
        CacheKey(h.finish())
    }
}

fn code_key(k: &CacheKey, wide: bool) -> CacheKey {
    if !wide {
        return *k;
    }
    let mut h = Sha256::new();
    put_part(&mut h, BACKEND_CAS_SCHEMA.as_bytes());
    put_part(&mut h, b"wide-prim-code");
    put_part(&mut h, &k.0);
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

fn put_record_name(w: &mut W, r: &RecordName) {
    w.u32(r.mod_atom);
    w.u32(r.name_atom);
}

fn get_record_name(r: &mut R) -> Option<RecordName> {
    Some(RecordName {
        mod_atom: r.u32()?,
        name_atom: r.u32()?,
    })
}

fn put_record_ref(w: &mut W, r: &RecordRef) {
    match r {
        RecordRef::Any => w.u8(0),
        RecordRef::Local(x) => {
            w.u8(1);
            put_record_name(w, x);
        }
        RecordRef::External(x) => {
            w.u8(2);
            put_record_name(w, x);
        }
    }
}

fn get_record_ref(r: &mut R) -> Option<RecordRef> {
    match r.u8()? {
        0 => Some(RecordRef::Any),
        1 => Some(RecordRef::Local(get_record_name(r)?)),
        2 => Some(RecordRef::External(get_record_name(r)?)),
        _ => None,
    }
}

fn put_record_scope(w: &mut W, s: &RecordScope) {
    match s {
        RecordScope::External => w.u8(0),
        RecordScope::Module { mod_atom } => {
            w.u8(1);
            w.u32(*mod_atom);
        }
    }
}

fn get_record_scope(r: &mut R) -> Option<RecordScope> {
    match r.u8()? {
        0 => Some(RecordScope::External),
        1 => Some(RecordScope::Module {
            mod_atom: r.u32()?,
        }),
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
            put_record_name(w, r);
        }
        PrimOp::IsRecordAccessible(s) => {
            w.u8(5);
            put_record_scope(w, s);
        }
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
            put_record_ref(w, record);
            w.bool(*create);
            w.u32s(keys);
        }
        PrimOp::GetRecordElements { keys } => {
            w.u8(14);
            w.u32s(keys);
        }
        PrimOp::GetRecordField { record, field } => {
            w.u8(15);
            put_record_ref(w, record);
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
        PrimOp::IntBitOp(bop) => {
            w.u8(52);
            match bop {
                beamc_core::ssa::IntBitOp::Band => w.u8(0),
                beamc_core::ssa::IntBitOp::Bor => w.u8(1),
                beamc_core::ssa::IntBitOp::Bxor => w.u8(2),
                beamc_core::ssa::IntBitOp::Bnot => w.u8(3),
                beamc_core::ssa::IntBitOp::Shl(k) => {
                    w.u8(4);
                    w.u8(*k);
                }
                beamc_core::ssa::IntBitOp::Sar(k) => {
                    w.u8(5);
                    w.u8(*k);
                }
            }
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
        4 => PrimOp::IsNativeRecord(get_record_name(r)?),
        5 => PrimOp::IsRecordAccessible(get_record_scope(r)?),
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
            record: get_record_ref(r)?,
            create: r.bool()?,
            keys: r.u32s()?,
        },
        14 => PrimOp::GetRecordElements { keys: r.u32s()? },
        15 => PrimOp::GetRecordField {
            record: get_record_ref(r)?,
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
        52 => PrimOp::IntBitOp(match r.u8()? {
            0 => beamc_core::ssa::IntBitOp::Band,
            1 => beamc_core::ssa::IntBitOp::Bor,
            2 => beamc_core::ssa::IntBitOp::Bxor,
            3 => beamc_core::ssa::IntBitOp::Bnot,
            4 => beamc_core::ssa::IntBitOp::Shl(r.u8()?),
            5 => beamc_core::ssa::IntBitOp::Sar(r.u8()?),
            _ => return None,
        }),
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
        GcLocKind::SavedCsrMask => 2,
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
            2 => GcLocKind::SavedCsrMask,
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

const ENTRY_MAGIC: &[u8] = b"bk4\0";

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
    w.u32(f.jump_tables.len() as u32);
    for table in &f.jump_tables {
        w.u32(table.dispatch);
        let tag: u8 = match table.kind {
            SwitchTableKind::Dense => 0,
            SwitchTableKind::BSearch { signed: false } => 1,
            SwitchTableKind::BSearch { signed: true } => 2,
            SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::U32 } => 3,
            SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::I32 } => 4,
            SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::U64 } => 5,
            SwitchTableKind::Value { signed: true, val_kind: SwitchValKind::U32 } => 6,
            SwitchTableKind::Value { signed: true, val_kind: SwitchValKind::I32 } => 7,
            SwitchTableKind::Value { signed: true, val_kind: SwitchValKind::U64 } => 8,
        };
        w.u8(tag);
        w.u32s(&table.keys);
        w.u32(table.values.len() as u32);
        for &v in &table.values {
            w.u64(v);
        }
        w.u32s(&table.targets);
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
        prim_fixups,
        sym_fixups,
        layout,
        meta,
        align,
        outline,
        steps: _,
    } = c;
    w.u8(*align);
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
    w.u32(prim_fixups.len() as u32);
    for PrimFixup { pos, local } in prim_fixups {
        w.u32(*pos);
        w.u32(*local);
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
    w.u32(outline.runs.len() as u32);
    for OutlineRun {
        start,
        insn_ends,
        call_end_count,
        flags,
        rsp_disps,
    } in &outline.runs
    {
        w.u32(*start);
        w.u16(*call_end_count);
        w.u8(*flags);
        w.u32(insn_ends.len() as u32);
        for &end in insn_ends {
            w.u16(end);
        }
        w.u32(rsp_disps.len() as u32);
        for &(pos, width) in rsp_disps {
            w.u16(pos);
            w.u8(width);
        }
    }
    w.u32(outline.patches.len() as u32);
    for OutlinePatch {
        disp_pos,
        base_pc,
        target,
        width,
    } in &outline.patches
    {
        w.u32(*disp_pos);
        w.u32(*base_pc);
        w.u32(*target);
        w.u8(*width);
    }
    w.bool(outline.has_hot_loop);
    w.u32(outline.hot_fixup_count);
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
    let n = r.len()?;
    let mut jump_tables = Vec::with_capacity(n);
    for _ in 0..n {
        let dispatch = r.u32()?;
        let kind = match r.u8()? {
            0 => SwitchTableKind::Dense,
            1 => SwitchTableKind::BSearch { signed: false },
            2 => SwitchTableKind::BSearch { signed: true },
            3 => SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::U32 },
            4 => SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::I32 },
            5 => SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::U64 },
            6 => SwitchTableKind::Value { signed: true, val_kind: SwitchValKind::U32 },
            7 => SwitchTableKind::Value { signed: true, val_kind: SwitchValKind::I32 },
            8 => SwitchTableKind::Value { signed: true, val_kind: SwitchValKind::U64 },
            _ => return None,
        };
        let keys = r.u32s()?;
        let nvals = r.len()?;
        let mut values = Vec::with_capacity(nvals);
        for _ in 0..nvals {
            values.push(r.u64()?);
        }
        let targets = r.u32s()?;
        if dispatch >= num_labels || targets.is_empty() || targets.iter().any(|&label| label >= num_labels) {
            return None;
        }
        jump_tables.push(JumpTable {
            dispatch,
            kind,
            keys,
            values,
            targets,
        });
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
        saved_csr_mask: 0,
        num_labels,
        jump_tables,
        ops: lits
            .into_iter()
            .map(|n| MachOp::LeaSym {
                dst: 0,
                sym: SymRef::Literal(n),
            })
            .collect(),
        safepoints: Vec::new(),
        safepoint_owners: Vec::new(),
        regalloc: FuncRegAllocWitness {
            func: id,
            frame_size: 0,
            assignments: Vec::new(),
        },
        regalloc_source,
        prims,
    };
    let align = r.u8()?;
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
    let mut prim_fixups = Vec::with_capacity(n);
    for _ in 0..n {
        let pos = r.u32()?;
        let local = r.u32()?;
        if local as usize >= stub.prims.len() || pos as usize >= text.len() {
            return None;
        }
        prim_fixups.push(PrimFixup { pos, local });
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
    let n_runs = r.len()?;
    let mut runs = Vec::with_capacity(n_runs);
    for _ in 0..n_runs {
        let start = r.u32()?;
        let call_end_count = r.u16()?;
        let flags = r.u8()?;
        let n_ends = r.len()?;
        let mut insn_ends = Vec::with_capacity(n_ends);
        for _ in 0..n_ends {
            insn_ends.push(r.u16()?);
        }
        let n_rsps = r.len()?;
        let mut rsp_disps = Vec::with_capacity(n_rsps);
        for _ in 0..n_rsps {
            rsp_disps.push((r.u16()?, r.u8()?));
        }
        runs.push(OutlineRun {
            start,
            insn_ends,
            call_end_count,
            flags,
            rsp_disps,
        });
    }
    let n_patches = r.len()?;
    let mut patches = Vec::with_capacity(n_patches);
    for _ in 0..n_patches {
        patches.push(OutlinePatch {
            disp_pos: r.u32()?,
            base_pc: r.u32()?,
            target: r.u32()?,
            width: r.u8()?,
        });
    }
    let has_hot_loop = r.bool()?;
    let hot_fixup_count = r.u32()?;
    if r.at != b.len() {
        return None;
    }
    Some(CachedFunc {
        stub,
        code: FuncCode {
            text,
            relocs,
            func_fixups,
            prim_fixups,
            sym_fixups,
            layout,
            meta: FuncMeta {
                symbol,
                stack_maps,
                pcln,
                missing_safepoint,
            },
            align,
            outline: OutlineInfo {
                runs,
                patches,
                has_hot_loop,
                hot_fixup_count,
            },
            steps: Vec::new(),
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
    /// Functions whose lowering (V4) was skipped.
    pub lower_hits: usize,
}

/// The lowering and machine-code packs.
pub struct BackendPacks {
    low: Pack,
    code: Pack,
}

impl BackendPacks {
    /// Load the two packs concurrently.
    pub fn load(cache: &Cas) -> BackendPacks {
        std::thread::scope(|s| {
            let low = s.spawn(|| Pack::load(cache, LOW_PACK));
            let code = Pack::load(cache, CODE_PACK);
            BackendPacks {
                low: low.join().expect("pack load panicked"),
                code,
            }
        })
    }

    /// Write the entries recorded in this build (a failed write only costs future misses).
    pub fn flush(self) {
        std::thread::scope(|s| {
            let BackendPacks { low, code } = self;
            s.spawn(move || {
                let _ = low.flush();
            });
            let _ = code.flush();
        });
    }
}

/// `compile_ssa_timed` (V4 → V6) behind the per-function backend CAS: same object, with V4,
/// V5 and V6 skipped for every function whose inputs are unchanged (see the module docs).
pub fn compile_ssa_cached(
    prog: &SsaProgram,
    target: Target,
    witness: &ProgramWitness,
    cache: &Cas,
    t: &mut Timings,
) -> Result<(CompiledProgram, BackendCacheStats), CompileError> {
    let packs = BackendPacks::load(cache);
    let r = compile_ssa_with_packs(prog, target, witness, &packs, t);
    packs.flush();
    t.mark("cas.store");
    r
}

/// `compile_ssa_cached` with the packs loaded by the caller (who flushes them afterwards:
/// the entries of this build are recorded in them).
pub fn compile_ssa_with_packs(
    prog: &SsaProgram,
    target: Target,
    witness: &ProgramWitness,
    packs: &BackendPacks,
    t: &mut Timings,
) -> Result<(CompiledProgram, BackendCacheStats), CompileError> {
    compile_ssa_with_packs_and_options(prog, target, witness, packs, t, AssemblyOptions::default())
}

/// Deferred backend cache packs: `low` is joined right before `V4.lower_rt` and `code` is joined
/// right before `V5.mach`, so `code` (~400+ MiB at OTP scale) finishes loading in the background
/// during `prune_functions`, `prune_literals`, `regalloc`, `V4.keys`, `V4.lower_rt`, and `V5.keys`
/// without sitting on top of the V3 memory peak or stalling `V4.keys`.
pub(crate) struct DeferredBackendPacks {
    low: crate::JoinOnDrop<Pack>,
    code: crate::JoinOnDrop<Pack>,
}

impl DeferredBackendPacks {
    pub(crate) fn spawn(cache: &Cas) -> Self {
        let c1 = cache.clone();
        let c2 = cache.clone();
        Self {
            low: crate::JoinOnDrop::new(std::thread::spawn(move || Pack::load(&c1, LOW_PACK))),
            code: crate::JoinOnDrop::new(std::thread::spawn(move || Pack::load(&c2, CODE_PACK))),
        }
    }
}

struct DeferredPackState {
    low_handle: Option<crate::JoinOnDrop<Pack>>,
    code_handle: Option<crate::JoinOnDrop<Pack>>,
    low: Option<Pack>,
    code: Option<Pack>,
}

enum PackSource<'a> {
    Loaded(&'a BackendPacks),
    Deferred(Box<DeferredPackState>),
}

impl<'a> PackSource<'a> {
    fn from_deferred(d: DeferredBackendPacks) -> Self {
        Self::Deferred(Box::new(DeferredPackState {
            low_handle: Some(d.low),
            code_handle: Some(d.code),
            low: None,
            code: None,
        }))
    }

    fn low_pack(&mut self) -> &Pack {
        match self {
            Self::Loaded(p) => &p.low,
            Self::Deferred(state) => {
                if state.low.is_none() {
                    let h = state.low_handle.take().expect("low_pack handle present");
                    state.low = Some(h.join());
                }
                state.low.as_ref().expect("low_pack joined")
            }
        }
    }

    fn code_pack(&mut self) -> &Pack {
        match self {
            Self::Loaded(p) => &p.code,
            Self::Deferred(state) => {
                if state.code.is_none() {
                    let h = state.code_handle.take().expect("code_pack handle present");
                    state.code = Some(h.join());
                }
                state.code.as_ref().expect("code_pack joined")
            }
        }
    }

    fn packs(&self) -> (&Pack, &Pack) {
        match self {
            Self::Loaded(p) => (&p.low, &p.code),
            Self::Deferred(state) => (
                state.low.as_ref().expect("low_pack already joined in V4"),
                state.code.as_ref().expect("code_pack already joined in V5"),
            ),
        }
    }

    fn into_owned(self) -> Option<BackendPacks> {
        match self {
            Self::Loaded(_) => None,
            Self::Deferred(state) => Some(BackendPacks {
                low: state.low.expect("low_pack already joined in V4"),
                code: state.code.expect("code_pack already joined in V5"),
            }),
        }
    }
}

struct V5Output {
    n: usize,
    idx: Vec<usize>,
    lkeys: Vec<CacheKey>,
    keys: Vec<CacheKey>,
    new_low: Vec<usize>,
    sums: Vec<LowSummary>,
    low: LowProgram,
    functions: Vec<PhysMachFunction>,
    codes: Vec<Option<(FuncCode, bool)>>,
    ctx: EncodeCtx,
    wide: bool,
}

pub(crate) fn compile_ssa_with_packs_and_options(
    prog: &SsaProgram,
    target: Target,
    witness: &ProgramWitness,
    packs: &BackendPacks,
    t: &mut Timings,
    options: AssemblyOptions<'_>,
) -> Result<(CompiledProgram, BackendCacheStats), CompileError> {
    let (out, stats, _) = compile_ssa_with_packs_impl(
        crate::OwnedOrRef::Ref(prog),
        target,
        crate::OwnedOrRef::Ref(witness),
        PackSource::Loaded(packs),
        t,
        options,
    )?;
    Ok((out, stats))
}

/// Owned + deferred-pack variant of [`compile_ssa_with_packs_and_options`] that drops `prog` and
/// `witness` right after V5 instruction selection finishes (before `V6.encode` and `V6.assemble`)
/// and joins `low_pack` / `code_pack` lazily at `V4.lower_rt` / `V5.mach`.
pub(crate) fn compile_ssa_with_deferred_packs_owned(
    prog: SsaProgram,
    target: Target,
    witness: ProgramWitness,
    packs: DeferredBackendPacks,
    t: &mut Timings,
    options: AssemblyOptions<'_>,
) -> Result<(CompiledProgram, BackendCacheStats, BackendPacks), CompileError> {
    let (out, stats, joined) = compile_ssa_with_packs_impl(
        crate::OwnedOrRef::Owned(prog),
        target,
        crate::OwnedOrRef::Owned(witness),
        PackSource::from_deferred(packs),
        t,
        options,
    )?;
    Ok((
        out,
        stats,
        joined.expect("deferred backend packs always materialize"),
    ))
}

fn run_backend_v4_v5(
    prog: &SsaProgram,
    target: Target,
    witness: &ProgramWitness,
    packs: &mut PackSource<'_>,
    t: &mut Timings,
    reflection: Option<&[beamc_core::module_reflection::ModuleReflection]>,
) -> Result<V5Output, CompileError> {
    use beamc_core::lower_rt;
    use beamc_core::mach;
    let n = prog.functions.len();
    for (i, f) in prog.functions.iter().enumerate() {
        if f.id.0 as usize != i {
            return Err(CompileError {
                stage: "V4",
                message: "function id does not match its index".into(),
            });
        }
    }
    let all = lower_rt::program_all_atom_id(prog);
    let idx: Vec<usize> = (0..n).collect();
    let lkeys = par_map(&prog.functions, |_, f| lowering_key(f, all));
    t.mark("V4.keys");
    let low_pack = packs.low_pack();
    // V4 for every function without a cached summary (the first error in function order
    // wins, as in `lower_program_par`).
    let lower = |i: usize| lower_rt::lower_function_with_atom(&prog.functions[i], all);
    let lowered = par_map(&idx, |_, &i| {
        match low_pack
            .get(&lkeys[i])
            .and_then(decode_summary)
            .filter(|s| s.header.id.0 as usize == i)
        {
            Some(s) => Ok((None, s)),
            None => lower(i).map(|lf| {
                let s = summarize(&lf);
                (Some(lf), s)
            }),
        }
    });
    let mut fns: Vec<Option<LowFunction>> = Vec::with_capacity(n);
    let mut sums: Vec<LowSummary> = Vec::with_capacity(n);
    for r in lowered {
        let (lf, s) = r?;
        fns.push(lf);
        sums.push(s);
    }
    let new_low: Vec<usize> = (0..n).filter(|&i| fns[i].is_some()).collect();
    t.mark("V4.lower_rt");
    let nothrow = {
        // `compute_nothrow` from the summaries (the summaries move out and back).
        let nts: Vec<NothrowSummary> = sums
            .iter_mut()
            .map(|s| {
                std::mem::replace(
                    &mut s.nothrow,
                    NothrowSummary {
                        local: true,
                        callees: Vec::new(),
                    },
                )
            })
            .collect();
        let nt = mach::compute_nothrow_from_summaries(&nts);
        for (s, x) in sums.iter_mut().zip(nts) {
            s.nothrow = x;
        }
        nt
    };
    t.mark("V5.nothrow");
    let compact_cold = {
        let ccs: Vec<CompactColdSummary> = sums
            .iter_mut()
            .map(|s| {
                std::mem::replace(
                    &mut s.compact_cold,
                    CompactColdSummary {
                        small: false,
                        has_loop: false,
                        callees: Vec::new(),
                        make_funs: Vec::new(),
                    },
                )
            })
            .collect();
        let cc = mach::compute_compact_cold_from_summaries(&ccs);
        for (s, x) in sums.iter_mut().zip(ccs) {
            s.compact_cold = x;
        }
        cc
    };
    t.mark("V5.compact_cold");
    let match_ctx_params = {
        let mcs: Vec<MatchCtxSummary> = sums
            .iter_mut()
            .map(|s| {
                std::mem::replace(
                    &mut s.match_ctx,
                    MatchCtxSummary {
                        term_params: 0,
                        call_args: Vec::new(),
                        make_funs: Vec::new(),
                        direct_callees: Vec::new(),
                    },
                )
            })
            .collect();
        let extra_external = reflection
            .map(|r| beamc_core::module_reflection::reflected_fun_ids_for_ssa(prog, r))
            .unwrap_or_default();
        let mc = mach::compute_match_ctx_params_from_summaries(
            &mcs,
            &prog.exports,
            &prog.on_load,
            &extra_external,
        );
        for (s, x) in sums.iter_mut().zip(mcs) {
            s.match_ctx = x;
        }
        mc
    };
    t.mark("V5.match_ctx");
    let mut exported = vec![false; n];
    for e in &prog.exports {
        if let Some(x) = exported.get_mut(e.3 .0 as usize) {
            *x = true;
        }
    }
    let kc = KeyCtx {
        target,
        prog,
        sums: &sums,
        nothrow: &nothrow,
        compact_cold: &compact_cold,
        match_ctx_params: &match_ctx_params,
        exported,
        regalloc: &witness.regalloc,
    };
    let keys = par_map(&idx, |_, &i| kc.selection_key(i, &lkeys[i]));
    t.mark("V5.keys");
    let code_pack = packs.code_pack();
    // The lowered program: functions lowered in this build, and a header-only stub (all the
    // selection of other functions reads) for the others until they are needed.
    let mut low = LowProgram {
        atom_table: prog.atom_table.clone(),
        functions: fns
            .into_iter()
            .zip(&sums)
            .map(|(f, s)| {
                f.unwrap_or_else(|| LowFunction {
                    ssa: s.header.clone(),
                    safepoints: Vec::new(),
                })
            })
            .collect(),
        exports: prog.exports.clone(),
        literals: prog.literals.clone(),
        on_load: prog.on_load.clone(),
        records: prog.records.clone(),
    };
    let mut real: Vec<bool> = (0..n).map(|i| new_low.binary_search(&i).is_ok()).collect();
    let cached_code = |i: usize, wide: bool| {
        code_pack
            .get(&code_key(&keys[i], wide))
            .and_then(decode_entry)
    };
    // Either code width carries the selected function's assembly stub and
    // descriptors. Usually the compact entry is the only lookup.
    // With a fail-closed validator on, cached code is not reused (it was not validated in this
    // build): every function is selected, encoded and validated here; the cache is still written.
    let cached = if code_pack.is_empty() || crate::pipeline::fresh_build_required() {
        (0..n).map(|_| None).collect()
    } else {
        par_map(&idx, |_, &i| {
            cached_code(i, false).map(|c| (c, false)).or_else(|| {
                if target == Target::LinuxX86_64 {
                    None
                } else {
                    cached_code(i, true).map(|c| (c, true))
                }
            })
        })
    };
    let need: Vec<usize> = (0..n).filter(|&i| cached[i].is_none()).collect();
    ensure_lowered(&mut low, &mut real, &need, &lower)?;
    let select = |low: &LowProgram, i: usize| {
        let f = mach::select_function_with_match_ctx(
            low,
            i,
            target,
            &witness.regalloc,
            &nothrow,
            compact_cold[i],
            match_ctx_params[i],
        );
        crate::pipeline::gate_selected_function(low, i, target, f, &match_ctx_params)
    };
    let selected = par_map(&need, |_, &i| select(&low, i));
    let mut selected = selected.into_iter();
    let mut functions = Vec::with_capacity(n);
    let mut codes = Vec::with_capacity(n);
    for entry in cached {
        if let Some((cached, wide)) = entry {
            functions.push(cached.stub);
            codes.push(Some((cached.code, wide)));
        } else {
            functions.push(selected.next().expect("selected each cache miss")?);
            codes.push(None);
        }
    }
    t.mark("V5.mach");
    let ctx = EncodeCtx::from_parts(&functions, &low.exports)?;
    let wide = ctx.wide_prim_ids(target);
    let incompatible: Vec<usize> = (0..n)
        .filter(|&i| {
            codes[i]
                .as_ref()
                .is_some_and(|(_, width)| *width != (wide && !functions[i].prims.is_empty()))
        })
        .collect();
    // An AArch64 width transition only needs new native code for functions
    // whose template changed. Keep the previously cached width for other builds.
    let mut reselect = Vec::new();
    for (&i, replacement) in incompatible
        .iter()
        .zip(par_map(&incompatible, |_, &i| cached_code(i, wide)))
    {
        match replacement {
            Some(c) if c.stub.prims == functions[i].prims => codes[i] = Some((c.code, wide)),
            _ => {
                codes[i] = None;
                reselect.push(i);
            }
        }
    }
    ensure_lowered(&mut low, &mut real, &reselect, &lower)?;
    for (&i, result) in reselect
        .iter()
        .zip(par_map(&reselect, |_, &i| select(&low, i)))
    {
        let f = result?;
        if f.prims != functions[i].prims {
            return Err(CompileError {
                stage: "V6",
                message: "backend cache: primitive descriptors disagree".into(),
            });
        }
        functions[i] = f;
    }
    // Functions whose code is reused from the cache were neither selected nor checked here.
    if crate::pipeline::gate_report_enabled() {
        for (i, code) in codes.iter().enumerate() {
            if code.is_some() {
                crate::pipeline::gate_report_cached_function(&low, i, target);
            }
        }
    }
    Ok(V5Output {
        n,
        idx,
        lkeys,
        keys,
        new_low,
        sums,
        low,
        functions,
        codes,
        ctx,
        wide,
    })
}

fn compile_ssa_with_packs_impl(
    prog_holder: crate::OwnedOrRef<'_, SsaProgram>,
    target: Target,
    witness_holder: crate::OwnedOrRef<'_, ProgramWitness>,
    mut packs: PackSource<'_>,
    t: &mut Timings,
    options: AssemblyOptions<'_>,
) -> Result<(CompiledProgram, BackendCacheStats, Option<BackendPacks>), CompileError> {
    let V5Output {
        n,
        idx,
        lkeys,
        keys,
        new_low,
        sums,
        mut low,
        functions,
        codes,
        ctx,
        wide,
    } = run_backend_v4_v5(
        prog_holder.as_ref(),
        target,
        witness_holder.as_ref(),
        &mut packs,
        t,
        options.reflection,
    )?;
    // `prog` (~1.2+ GiB) and `witness` (~400+ MiB) are never read after V5 selection; release
    // them now so they are freed during `V6.encode` before `V6.assemble` allocates the output.
    prog_holder.drop_owned_in_background();
    witness_holder.drop_owned_in_background();
    let (low_pack, code_pack) = packs.packs();
    let hits = codes.iter().filter(|c| c.is_some()).count();
    let stats = BackendCacheStats {
        functions: n,
        lower_hits: n - new_low.len(),
        select_hits: hits,
        code_hits: hits,
    };
    let phys = PhysMachProgram {
        atom_table: std::mem::take(&mut low.atom_table),
        functions,
        exports: std::mem::take(&mut low.exports),
        literals: std::mem::take(&mut low.literals),
        on_load: std::mem::take(&mut low.on_load),
        records: std::mem::take(&mut low.records),
    };
    crate::drop_in_background(low);
    let encoded: Vec<Option<Result<FuncCode, CompileError>>> = par_map(&idx, |_, &i| {
        codes[i]
            .is_none()
            .then(|| encode_function_code(&phys, &ctx, i, target))
    });
    let mut all = Vec::with_capacity(n);
    let mut new_entries: Vec<usize> = Vec::new();
    for (i, (c, e)) in codes.into_iter().zip(encoded).enumerate() {
        match (c, e) {
            (Some((c, _)), _) => all.push(c),
            (None, Some(e)) => {
                all.push(e?);
                new_entries.push(i);
            }
            (None, None) => unreachable!("cached or encoded"),
        }
    }
    t.mark("V6.encode");
    // Record the newly lowered functions and the code encoded in this build.
    for &i in &new_low {
        low_pack.put(lkeys[i], encode_summary(&sums[i]));
    }
    let blobs = par_map(&new_entries, |_, &i| {
        let f = &phys.functions[i];
        (code_key(&keys[i], wide && !f.prims.is_empty()), encode_entry(f, &all[i]))
    });
    for (k, b) in blobs {
        code_pack.put(k, b);
    }
    let out = crate::pipeline::assemble_verified(&phys, ctx, target, all, options, t)?;
    crate::drop_in_background((phys, sums));
    Ok((out, stats, packs.into_owned()))
}

/// Replace the stubs of `need` in `low` by the lowered functions (on all cores).
fn ensure_lowered(
    low: &mut LowProgram,
    real: &mut [bool],
    need: &[usize],
    lower: &(dyn Fn(usize) -> Result<LowFunction, CompileError> + Sync),
) -> Result<(), CompileError> {
    let todo: Vec<usize> = need.iter().copied().filter(|&i| !real[i]).collect();
    for (i, lf) in todo.iter().zip(par_map(&todo, |_, &i| lower(i))) {
        low.functions[*i] = lf?;
        real[*i] = true;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::ssa::{BlockId, SsaBlock, ValId};

    #[test]
    fn static_bif_atom_names_invalidate_cached_selection() {
        let (module, function) = (3, 4);
        let input = ValId(0);
        let result = ValId(1);
        let functions = [false, true]
            .into_iter()
            .enumerate()
            .map(|(i, tail)| {
                let (instrs, term, val_types) = if tail {
                    (
                        vec![],
                        SsaTerm::TailCallBif {
                            mod_atom: module,
                            fun_atom: function,
                            args: vec![input],
                        },
                        vec![ValType::Term],
                    )
                } else {
                    (
                        vec![SsaInstr::CallBif {
                            dst: result,
                            mod_atom: module,
                            fun_atom: function,
                            args: vec![input],
                            exc: None,
                        }],
                        SsaTerm::Return(vec![result]),
                        vec![ValType::Term; 2],
                    )
                };
                SsaFunction {
                    id: FuncId(i as u32),
                    mod_atom: 0,
                    fun_atom: i as u32 + 1,
                    arity: 1,
                    conv: CallConv::Boxed,
                    param_types: vec![ValType::Term],
                    ret_types: vec![ValType::Term],
                    blocks: vec![SsaBlock {
                        id: BlockId(0),
                        params: vec![input],
                        instrs,
                        term,
                    }],
                    val_types,
                }
            })
            .collect();
        let before = SsaProgram {
            atom_table: ["fixture", "call", "tail", "erlang", "integer_to_binary"]
                .map(str::to_owned)
                .to_vec(),
            functions,
            ..Default::default()
        };
        let root =
            std::env::temp_dir().join(format!("beamc-static-bif-cache-{}", std::process::id()));
        let cache = Cas::open(&root).unwrap();
        let witness = ProgramWitness::default();
        let all = beamc_core::lower_rt::program_all_atom_id(&before);
        let lowered = before
            .functions
            .iter()
            .map(|f| summarize(&beamc_core::lower_rt::lower_function_with_atom(f, all).unwrap()))
            .collect::<Vec<_>>();

        for target in [
            Target::LinuxX86_64,
            Target::LinuxAArch64,
            Target::MacOSAArch64,
        ] {
            let cached = |p: &SsaProgram| {
                compile_ssa_cached(p, target, &witness, &cache, &mut Timings::default()).unwrap()
            };
            let key = |prog: &SsaProgram, i: usize| {
                KeyCtx {
                    target,
                    prog,
                    sums: &lowered,
                    nothrow: &[false; 2],
                    compact_cold: &[false; 2],
                    match_ctx_params: &[0; 2],
                    exported: vec![false; 2],
                    regalloc: &[],
                }
                .selection_key(i, &lowering_key(&before.functions[i], all))
            };
            let (seed, stats) = cached(&before);
            assert_eq!(stats.code_hits, 0);

            for (atom, new_name) in [(module, "other_module"), (function, "other_function")] {
                let mut after = before.clone();
                after.atom_table[atom as usize] = new_name.into();
                let cold = crate::compile_ssa(&after, target, &witness).unwrap();
                assert_ne!(seed.text, cold.text, "{target:?}, changed {new_name}");
                let (rebuilt, stats) = cached(&after);
                assert!(
                    crate::write_object(&rebuilt).unwrap() == crate::write_object(&cold).unwrap(),
                    "stale cached BIF code on {target:?}, changed {new_name}"
                );
                assert_eq!(stats.lower_hits, 2);
                assert_eq!(stats.code_hits, 0);
                for i in 0..2 {
                    assert!(key(&before, i) != key(&after, i));
                }
            }
            assert_eq!(cached(&before).1.code_hits, 2);
        }
        std::fs::remove_dir_all(root).unwrap();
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
            saved_csr_mask: 0,
            num_labels: 7,
            ops: Vec::new(),
            jump_tables: vec![JumpTable::dense(6, vec![1, 0, 4, 1])],
            safepoints: Vec::new(),
            safepoint_owners: Vec::new(),
            regalloc: FuncRegAllocWitness {
                func: FuncId(9),
                frame_size: 0,
                assignments: Vec::new(),
            },
            regalloc_source: RegAllocSource::Witness,
            prims: vec![
                PrimOp::TypeTest(TypeTest::Map),
                PrimOp::PutRecord {
                    record: RecordRef::External(RecordName {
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
            text: vec![0x90, 0xC3, 0, 0, 0, 0],
            relocs: vec![Relocation {
                offset: 1,
                symbol: "beamrt_x".into(),
                kind: RelocKind::X86PcRel32,
                addend: -4,
            }],
            func_fixups: vec![FuncFixup { pos: 3, func: 2 }],
            prim_fixups: vec![PrimFixup { pos: 2, local: 5 }],
            sym_fixups: vec![(5, SymRef::XEntry(4)), (9, SymRef::XRet)],
            layout: FuncLayout {
                start: 0,
                len: 6,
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
            align: 16,
            outline: OutlineInfo {
                runs: vec![OutlineRun {
                    start: 0,
                    insn_ends: vec![2, 6],
                    call_end_count: 1,
                    flags: 3,
                    rsp_disps: vec![(4, 1)],
                }],
                patches: vec![OutlinePatch {
                    disp_pos: 1,
                    base_pc: 2,
                    target: 6,
                    width: 1,
                }],
                has_hot_loop: true,
                hot_fixup_count: 1,
            },
            steps: Vec::new(),
        };
        let b = encode_entry(&f, &c);
        let d = decode_entry(&b).unwrap();
        assert_eq!(d.code, c);
        assert_eq!(d.stub.prims, f.prims);
        assert_eq!(d.stub.jump_tables, f.jump_tables);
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
