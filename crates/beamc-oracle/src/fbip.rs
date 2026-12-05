//! FBIP (functional-but-in-place) coverage: a side-effect-free census of the allocation
//! sites an in-place reuse could serve, and of what each would need to be proven sound.
//!
//! `beamc_core::opt::escape` verifies `InPlaceReuse { dead_src }` only when the dead source
//! is a fresh `MakeTuple` of the same arity earlier in the *same block*, read only before
//! the reuse. The verifier counts these witnesses without emitting destructive writes.
//! This census measures how much of a program that check reaches and what other
//! sites merit investigating:
//!
//! * the updates (`setelement`, record update, `maps:put`/`:=`, native record update) by
//!   where their source comes from and whether the update is its last use;
//! * cons cells built where a dead cons of the same function could be recycled (a list
//!   map/filter shape), as an upper bound.
//!
//! Nothing here feeds compilation: it reads the program and returns a report
//! (`BEAMC_FBIP_STATS=<file>` in the driver writes it as JSON).

use beamc_core::opt::cfg::{self, DefSite};
use beamc_core::opt::ir;
use beamc_core::ssa::{PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId};
use std::fmt::Write as _;

/// Where an update's source value comes from in the lifted SSA.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SrcClass {
    /// Syntactically produced by a constructor or update earlier in the same block.
    LocalSameBlock,
    /// Syntactically produced by a constructor or update in another block.
    LocalOther,
    /// A function parameter. Caller ownership is unknown.
    Param,
    /// A block parameter (a loop-carried or joined value).
    Phi,
    /// The result of a call or of a read (`element/2`, map get, ...): needs callee or
    /// container uniqueness.
    Other,
}

impl SrcClass {
    const ALL: [SrcClass; 5] = [
        SrcClass::LocalSameBlock,
        SrcClass::LocalOther,
        SrcClass::Param,
        SrcClass::Phi,
        SrcClass::Other,
    ];

    fn name(self) -> &'static str {
        match self {
            SrcClass::LocalSameBlock => "local_same_block",
            SrcClass::LocalOther => "local_other",
            SrcClass::Param => "param",
            SrcClass::Phi => "phi",
            SrcClass::Other => "other",
        }
    }
}

/// How the update relates to the source's other uses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Liveness {
    /// The update is the source's only use.
    SoleUse,
    /// Every other use is a read earlier in the update's block: the update is the last use.
    LastUse,
    /// Other uses prevent proving last use with this local analysis.
    Unproven,
}

impl Liveness {
    const ALL: [Liveness; 3] = [Liveness::SoleUse, Liveness::LastUse, Liveness::Unproven];

    fn name(self) -> &'static str {
        match self {
            Liveness::SoleUse => "sole_use",
            Liveness::LastUse => "last_use",
            Liveness::Unproven => "unproven",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum UpdateKind {
    SetElement,
    RecordUpdate,
    MapPut,
    NativeRecordUpdate,
}

impl UpdateKind {
    const ALL: [UpdateKind; 4] = [
        UpdateKind::SetElement,
        UpdateKind::RecordUpdate,
        UpdateKind::MapPut,
        UpdateKind::NativeRecordUpdate,
    ];

    fn name(self) -> &'static str {
        match self {
            UpdateKind::SetElement => "setelement",
            UpdateKind::RecordUpdate => "record_update",
            UpdateKind::MapPut => "map_put",
            UpdateKind::NativeRecordUpdate => "native_record_update",
        }
    }
}

/// One cell of the census: sites and, where the size is static, heap words.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Count {
    pub sites: u64,
    /// Words the update allocates, summed over the sites whose size is static.
    pub words: u64,
    /// Sites whose allocation size is not static (maps, unknown tuple arity).
    pub unsized_sites: u64,
}

impl Count {
    fn add(&mut self, words: Option<u64>) {
        self.sites += 1;
        match words {
            Some(w) => self.words += w,
            None => self.unsized_sites += 1,
        }
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct FbipReport {
    pub functions: u64,
    /// `[kind][src][liveness]`.
    pub updates: [[[Count; 3]; 5]; 4],
    /// Record updates the Erlang compiler itself marked `inplace` (its own destructive
    /// update analysis), and how many of those are a sole/last use here.
    pub otp_inplace_hints: u64,
    pub otp_inplace_hints_last_use: u64,
    /// `MakeTuple` sites, and those an existing `InPlaceReuse` witness targets
    /// (the verified contract, filled in by the caller from the escape statistics).
    pub make_tuple: Count,
    pub inplace_reuse_verified: u64,
    /// `MakeCons` sites, and those in a function that also takes apart a cons that is
    /// dead afterwards (all its uses are head/tail/type reads): an upper bound for
    /// list FBIP.
    pub make_cons: Count,
    pub make_cons_with_dead_cons: Count,
}

const CONS_WORDS: u64 = 2;

fn is_read(ins: &SsaInstr, v: ValId) -> bool {
    match ins {
        SsaInstr::TupleGet { .. }
        | SsaInstr::CmpEq { .. }
        | SsaInstr::CmpLt { .. }
        | SsaInstr::ConsHead { .. }
        | SsaInstr::ConsTail { .. } => true,
        SsaInstr::Prim { op, args, .. } => {
            matches!(
                op,
                PrimOp::TypeTest(_)
                    | PrimOp::TestArity(_)
                    | PrimOp::IsTaggedTuple { .. }
                    | PrimOp::IsNativeRecord(_)
                    | PrimOp::Cmp(_)
                    | PrimOp::HasMapFields
                    | PrimOp::MapGetElements
                    | PrimOp::GetRecordElements { .. }
                    | PrimOp::GetRecordField { .. }
            ) && args.first() == Some(&v)
                && !args[1..].contains(&v)
        }
        _ => false,
    }
}

fn allocates(ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::MakeTuple { .. } | SsaInstr::MakeCons { .. } => true,
        SsaInstr::Prim { op, .. } => matches!(
            op,
            PrimOp::TupleSetElement { .. }
                | PrimOp::UpdateRecord { .. }
                | PrimOp::MapPutAssoc
                | PrimOp::MapPutExact
                | PrimOp::PutRecord { .. }
        ),
        _ => false,
    }
}

/// Static size of a tuple value (words incl. header), when its definition shows it.
fn tuple_words(f: &SsaFunction, defs: &[DefSite], v: ValId) -> Option<u64> {
    let DefSite::Instr { block, idx } = defs.get(v.0 as usize)? else {
        return None;
    };
    match &f.blocks[*block as usize].instrs[*idx as usize] {
        SsaInstr::MakeTuple { elems, .. } => Some(elems.len() as u64 + 1),
        SsaInstr::Prim {
            op: PrimOp::UpdateRecord { size, .. },
            ..
        } => Some(u64::from(*size) + 1),
        _ => None,
    }
}

struct FnCtx<'a> {
    f: &'a SsaFunction,
    defs: Vec<DefSite>,
    uses: Vec<u32>,
}

impl FnCtx<'_> {
    fn src_class(&self, v: ValId, ub: usize, ui: usize) -> SrcClass {
        match self.defs.get(v.0 as usize) {
            Some(DefSite::Param { block: 0, .. }) => SrcClass::Param,
            Some(DefSite::Param { .. }) => SrcClass::Phi,
            Some(DefSite::Instr { block, idx }) => {
                let (db, di) = (*block as usize, *idx as usize);
                let blk = &self.f.blocks[db];
                if !allocates(&blk.instrs[di]) {
                    SrcClass::Other
                } else if db == ub && di < ui {
                    SrcClass::LocalSameBlock
                } else {
                    SrcClass::LocalOther
                }
            }
            _ => SrcClass::Other,
        }
    }

    fn liveness(&self, v: ValId, ub: usize, ui: usize) -> Liveness {
        let n = self.uses.get(v.0 as usize).copied().unwrap_or(0);
        if n <= 1 {
            return Liveness::SoleUse;
        }
        let blk = &self.f.blocks[ub];
        // Every use other than the update: an earlier read in this block.
        let mut earlier_reads = 0u32;
        let mut buf = Vec::new();
        for ins in &blk.instrs[..ui] {
            buf.clear();
            ir::instr_uses(ins, &mut buf);
            let k = buf.iter().filter(|u| **u == v).count() as u32;
            if k > 0 {
                if !is_read(ins, v) {
                    return Liveness::Unproven;
                }
                earlier_reads += k;
            }
        }
        buf.clear();
        if let Some(ins) = blk.instrs.get(ui) {
            ir::instr_uses(ins, &mut buf);
        } else {
            ir::term_uses(&blk.term, &mut buf);
        }
        let at_update = buf.iter().filter(|u| **u == v).count() as u32;
        if at_update == 1 && earlier_reads + 1 == n {
            Liveness::LastUse
        } else {
            Liveness::Unproven
        }
    }
}

/// Lists whose every use is a head/tail/type read: dead once taken apart.
fn has_dead_cons(cx: &FnCtx<'_>) -> bool {
    let mut buf = Vec::new();
    for blk in &cx.f.blocks {
        for ins in &blk.instrs {
            let list = match ins {
                SsaInstr::ConsHead { list, .. } | SsaInstr::ConsTail { list, .. } => *list,
                _ => continue,
            };
            if only_reads(cx.f, list, &mut buf) {
                return true;
            }
        }
    }
    false
}

fn only_reads(f: &SsaFunction, v: ValId, buf: &mut Vec<ValId>) -> bool {
    for blk in &f.blocks {
        for ins in &blk.instrs {
            buf.clear();
            ir::instr_uses(ins, buf);
            if buf.contains(&v) && !is_read(ins, v) {
                return false;
            }
        }
        buf.clear();
        ir::term_uses(&blk.term, buf);
        if buf.contains(&v) {
            return false;
        }
    }
    true
}

fn external_update(
    p: &SsaProgram,
    module: u32,
    function: u32,
    args: &[ValId],
) -> Option<(UpdateKind, ValId)> {
    let module = p.atom_table.get(module as usize)?.as_str();
    let function = p.atom_table.get(function as usize)?.as_str();
    match (module, function, args) {
        ("erlang", "setelement", [_, src, _]) => Some((UpdateKind::SetElement, *src)),
        ("maps", "put" | "update", [_, _, src]) => Some((UpdateKind::MapPut, *src)),
        _ => None,
    }
}

fn census_block(
    p: &SsaProgram,
    cx: &FnCtx<'_>,
    b: usize,
    blk: &SsaBlock,
    dead_cons: bool,
    r: &mut FbipReport,
) {
    for (i, ins) in blk.instrs.iter().enumerate() {
        match ins {
            SsaInstr::MakeTuple { elems, .. } => r.make_tuple.add(Some(elems.len() as u64 + 1)),
            SsaInstr::MakeCons { .. } => {
                r.make_cons.add(Some(CONS_WORDS));
                if dead_cons {
                    r.make_cons_with_dead_cons.add(Some(CONS_WORDS));
                }
            }
            SsaInstr::Prim { op, args, .. } => {
                let (kind, words, hint) = match op {
                    PrimOp::TupleSetElement { .. } => (
                        UpdateKind::SetElement,
                        args.first().and_then(|s| tuple_words(cx.f, &cx.defs, *s)),
                        false,
                    ),
                    PrimOp::UpdateRecord { size, inplace, .. } => (
                        UpdateKind::RecordUpdate,
                        Some(u64::from(*size) + 1),
                        *inplace,
                    ),
                    PrimOp::MapPutAssoc | PrimOp::MapPutExact => (UpdateKind::MapPut, None, false),
                    PrimOp::PutRecord { create: false, .. } => {
                        (UpdateKind::NativeRecordUpdate, None, false)
                    }
                    _ => continue,
                };
                let Some(&src) = args.first() else { continue };
                let class = cx.src_class(src, b, i);
                let live = cx.liveness(src, b, i);
                r.updates[kind as usize][class as usize][live as usize].add(words);
                if hint {
                    r.otp_inplace_hints += 1;
                    if live != Liveness::Unproven {
                        r.otp_inplace_hints_last_use += 1;
                    }
                }
            }
            SsaInstr::CallBif {
                mod_atom,
                fun_atom,
                args,
                ..
            } => {
                if let Some((kind, src)) = external_update(p, *mod_atom, *fun_atom, args) {
                    count_call(cx, b, i, r, kind, src);
                }
            }
            SsaInstr::CallDirect { callee, args, .. } => {
                if let Some(f) = p.functions.get(callee.0 as usize) {
                    if let Some((kind, src)) = external_update(p, f.mod_atom, f.fun_atom, args) {
                        count_call(cx, b, i, r, kind, src);
                    }
                }
            }
            _ => {}
        }
    }
    let target = match &blk.term {
        SsaTerm::TailCallBif {
            mod_atom,
            fun_atom,
            args,
        } => external_update(p, *mod_atom, *fun_atom, args),
        SsaTerm::TailCallDirect { callee, args } => p
            .functions
            .get(callee.0 as usize)
            .and_then(|f| external_update(p, f.mod_atom, f.fun_atom, args)),
        _ => None,
    };
    if let Some((kind, src)) = target {
        count_call(cx, b, blk.instrs.len(), r, kind, src);
    }
}

fn count_call(
    cx: &FnCtx<'_>,
    b: usize,
    i: usize,
    r: &mut FbipReport,
    kind: UpdateKind,
    src: ValId,
) {
    let words = if kind == UpdateKind::SetElement {
        tuple_words(cx.f, &cx.defs, src)
    } else {
        None
    };
    r.updates[kind as usize][cx.src_class(src, b, i) as usize][cx.liveness(src, b, i) as usize]
        .add(words);
}

/// The census of a program.
pub fn census(p: &SsaProgram) -> FbipReport {
    let mut r = FbipReport::default();
    for f in &p.functions {
        r.functions += 1;
        let cx = FnCtx {
            f,
            defs: cfg::def_sites(f),
            uses: cfg::use_counts(f),
        };
        let dead_cons = has_dead_cons(&cx);
        for (b, blk) in f.blocks.iter().enumerate() {
            census_block(p, &cx, b, blk, dead_cons, &mut r);
        }
    }
    r
}

fn count_json(c: &Count) -> String {
    format!(
        "{{\"sites\":{},\"words\":{},\"bytes\":{},\"unsized_sites\":{}}}",
        c.sites,
        c.words,
        c.words * 8,
        c.unsized_sites
    )
}

impl FbipReport {
    /// The report as one JSON object (stable key order).
    pub fn to_json(&self) -> String {
        let mut s = String::new();
        let _ = write!(s, "{{\"functions\":{},\"updates\":{{", self.functions);
        for (ki, kind) in UpdateKind::ALL.iter().enumerate() {
            if ki > 0 {
                s.push(',');
            }
            let _ = write!(s, "\"{}\":{{", kind.name());
            for (ci, class) in SrcClass::ALL.iter().enumerate() {
                if ci > 0 {
                    s.push(',');
                }
                let _ = write!(s, "\"{}\":{{", class.name());
                for (li, live) in Liveness::ALL.iter().enumerate() {
                    if li > 0 {
                        s.push(',');
                    }
                    let c = &self.updates[*kind as usize][*class as usize][*live as usize];
                    let _ = write!(s, "\"{}\":{}", live.name(), count_json(c));
                }
                s.push('}');
            }
            s.push('}');
        }
        let _ = write!(
            s,
            "}},\"otp_inplace_hints\":{},\"otp_inplace_hints_last_use\":{},\"make_tuple\":{},\"inplace_reuse_verified\":{},\"make_cons\":{},\"make_cons_with_dead_cons\":{}}}",
            self.otp_inplace_hints,
            self.otp_inplace_hints_last_use,
            count_json(&self.make_tuple),
            self.inplace_reuse_verified,
            count_json(&self.make_cons),
            count_json(&self.make_cons_with_dead_cons),
        );
        s
    }
}
