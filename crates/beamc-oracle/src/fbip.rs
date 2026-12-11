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
use beamc_core::ssa::{
    LitNode, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId,
};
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
    /// An immediate constant or a read-only literal from the program pool.
    Literal,
}

impl SrcClass {
    const ALL: [SrcClass; 6] = [
        SrcClass::LocalSameBlock,
        SrcClass::LocalOther,
        SrcClass::Param,
        SrcClass::Phi,
        SrcClass::Other,
        SrcClass::Literal,
    ];

    fn name(self) -> &'static str {
        match self {
            SrcClass::LocalSameBlock => "local_same_block",
            SrcClass::LocalOther => "local_other",
            SrcClass::Param => "param",
            SrcClass::Phi => "phi",
            SrcClass::Other => "other",
            SrcClass::Literal => "literal",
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
    /// Uses, loop membership, or an immutable source rule out a local reuse candidate.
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
    pub updates: [[[Count; 3]; 6]; 4],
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

#[derive(Clone, Copy)]
enum Reads {
    None,
    All,
    Operand(ValId),
}

impl Reads {
    fn includes(self, v: ValId) -> bool {
        match self {
            Self::None => false,
            Self::All => true,
            Self::Operand(operand) => v == operand,
        }
    }

    fn operand(args: &[ValId], i: usize) -> Self {
        match args.get(i) {
            Some(&value) if args.iter().filter(|&&v| v == value).count() == 1 => {
                Self::Operand(value)
            }
            _ => Self::None,
        }
    }
}

fn mfa(p: &SsaProgram, module: u32, function: u32) -> Option<(&str, &str)> {
    Some((
        p.atom_table.get(module as usize)?.as_str(),
        p.atom_table.get(function as usize)?.as_str(),
    ))
}

fn bif_reads(p: &SsaProgram, module: u32, function: u32, args: &[ValId]) -> Reads {
    match (mfa(p, module, function), args.len()) {
        (Some(("erlang", "tuple_size" | "map_size" | "hd" | "tl")), 1) => Reads::All,
        (Some(("erlang", "element" | "is_map_key")), 2) => Reads::operand(args, 1),
        _ => Reads::None,
    }
}

fn reads(p: &SsaProgram, ins: &SsaInstr) -> Reads {
    match ins {
        SsaInstr::TupleGet { .. }
        | SsaInstr::CmpEq { .. }
        | SsaInstr::CmpLt { .. }
        | SsaInstr::ConsHead { .. }
        | SsaInstr::ConsTail { .. } => Reads::All,
        SsaInstr::CallBif {
            mod_atom,
            fun_atom,
            args,
            ..
        } => bif_reads(p, *mod_atom, *fun_atom, args),
        SsaInstr::Prim { op, args, .. } => match op {
            PrimOp::Cmp(_) => Reads::All,
            PrimOp::TypeTest(_)
            | PrimOp::TestArity(_)
            | PrimOp::IsTaggedTuple { .. }
            | PrimOp::IsNativeRecord(_)
            | PrimOp::IsFunctionArity
            | PrimOp::IsRecordAccessible(_)
            | PrimOp::HasMapFields
            | PrimOp::MapGetElements
            | PrimOp::GetRecordElements { .. }
            | PrimOp::GetRecordField { .. } => Reads::operand(args, 0),
            PrimOp::Bif {
                mod_atom, fun_atom, ..
            } => bif_reads(p, *mod_atom, *fun_atom, args),
            _ => Reads::None,
        },
        _ => Reads::None,
    }
}

#[derive(Clone, Copy)]
struct Update {
    kind: UpdateKind,
    src: ValId,
    words: Option<u64>,
    hint: bool,
}

impl Update {
    fn new(kind: UpdateKind, src: ValId) -> Self {
        Self {
            kind,
            src,
            words: None,
            hint: false,
        }
    }
}

fn bif_update(p: &SsaProgram, module: u32, function: u32, args: &[ValId]) -> Option<Update> {
    let (kind, src) = match (mfa(p, module, function)?, args) {
        (("erlang", "setelement"), [_, src, _]) => (UpdateKind::SetElement, *src),
        (("maps", "put" | "update"), [_, _, src]) => (UpdateKind::MapPut, *src),
        _ => return None,
    };
    Some(Update::new(kind, src))
}

fn direct_update(
    p: &SsaProgram,
    callee: beamc_core::ssa::FuncId,
    args: &[ValId],
) -> Option<Update> {
    let f = p.functions.get(callee.0 as usize)?;
    bif_update(p, f.mod_atom, f.fun_atom, args)
}

fn instr_update(p: &SsaProgram, ins: &SsaInstr) -> Option<Update> {
    match ins {
        SsaInstr::Prim { op, args, .. } => {
            let &src = args.first()?;
            let kind = match op {
                PrimOp::TupleSetElement { .. } => UpdateKind::SetElement,
                PrimOp::UpdateRecord { size, inplace, .. } => {
                    return Some(Update {
                        kind: UpdateKind::RecordUpdate,
                        src,
                        words: Some(u64::from(*size) + 1),
                        hint: *inplace,
                    })
                }
                PrimOp::MapPutAssoc | PrimOp::MapPutExact => UpdateKind::MapPut,
                PrimOp::PutRecord { create: false, .. } => UpdateKind::NativeRecordUpdate,
                _ => return None,
            };
            Some(Update::new(kind, src))
        }
        SsaInstr::CallBif {
            mod_atom,
            fun_atom,
            args,
            ..
        } => bif_update(p, *mod_atom, *fun_atom, args),
        SsaInstr::CallDirect { callee, args, .. } => direct_update(p, *callee, args),
        _ => None,
    }
}

fn literal(ins: &SsaInstr) -> bool {
    matches!(
        ins,
        SsaInstr::ConstLiteral { .. }
            | SsaInstr::ConstNil { .. }
            | SsaInstr::ConstAtom { .. }
            | SsaInstr::ConstSmall { .. }
            | SsaInstr::ConstFloatBits { .. }
    )
}

fn definition<'a>(
    f: &'a SsaFunction,
    defs: &[DefSite],
    v: ValId,
) -> Option<(usize, usize, &'a SsaInstr)> {
    let DefSite::Instr { block, idx } = *defs.get(v.0 as usize)? else {
        return None;
    };
    let (b, i) = (block as usize, idx as usize);
    Some((b, i, &f.blocks[b].instrs[i]))
}

#[derive(Clone, Copy, Default)]
struct UseInfo {
    total: u32,
    non_read: bool,
    cons_input: bool,
}

fn uses(p: &SsaProgram, f: &SsaFunction) -> Vec<UseInfo> {
    let mut info = vec![UseInfo::default(); f.val_types.len()];
    let mut operands = Vec::new();
    for block in &f.blocks {
        for ins in &block.instrs {
            if let SsaInstr::ConsHead { list, .. } | SsaInstr::ConsTail { list, .. } = ins {
                info[list.0 as usize].cons_input = true;
            }
            operands.clear();
            ir::instr_uses(ins, &mut operands);
            let kind = reads(p, ins);
            for &v in &operands {
                let u = &mut info[v.0 as usize];
                u.total += 1;
                u.non_read |= !kind.includes(v);
            }
        }
        operands.clear();
        ir::term_uses(&block.term, &mut operands);
        for &v in &operands {
            let u = &mut info[v.0 as usize];
            u.total += 1;
            u.non_read = true;
        }
    }
    info
}

#[derive(Clone, Copy, Default)]
struct EarlierUses {
    // One-based, so the default does not name an actual block.
    block_stamp: usize,
    reads: u32,
    non_read: bool,
}

struct FnCtx<'a> {
    p: &'a SsaProgram,
    f: &'a SsaFunction,
    defs: Vec<DefSite>,
    uses: Vec<UseInfo>,
    earlier: Vec<EarlierUses>,
    loops: cfg::Loops,
    innermost: Vec<Option<usize>>,
    tuple_sizes: Vec<Option<Option<u64>>>,
    tuple_chain: Vec<ValId>,
}

impl<'a> FnCtx<'a> {
    fn new(p: &'a SsaProgram, f: &'a SsaFunction) -> Self {
        let loops = cfg::natural_loops(f, &cfg::build(f));
        let mut innermost = vec![None; f.blocks.len()];
        // Natural loop headers are in RPO; outer headers precede nested ones.
        for (i, body) in loops.bodies.iter().enumerate() {
            for (word, bits) in body.words.iter().copied().enumerate() {
                let mut bits = bits;
                while bits != 0 {
                    innermost[word * 64 + bits.trailing_zeros() as usize] = Some(i);
                    bits &= bits - 1;
                }
            }
        }
        Self {
            p,
            f,
            defs: cfg::def_sites(f),
            uses: uses(p, f),
            loops,
            innermost,
            earlier: vec![EarlierUses::default(); f.val_types.len()],
            tuple_sizes: vec![None; f.val_types.len()],
            tuple_chain: Vec::new(),
        }
    }

    fn src_class(&self, src: ValId, block: usize, index: usize) -> SrcClass {
        match self.defs[src.0 as usize] {
            DefSite::Param { block: 0, .. } => SrcClass::Param,
            DefSite::Param { .. } => SrcClass::Phi,
            _ => {
                let Some((db, di, ins)) = definition(self.f, &self.defs, src) else {
                    return SrcClass::Other;
                };
                if literal(ins) {
                    SrcClass::Literal
                } else if matches!(
                    ins,
                    SsaInstr::MakeTuple { .. }
                        | SsaInstr::MakeCons { .. }
                        | SsaInstr::Prim {
                            op: PrimOp::PutRecord { create: true, .. },
                            ..
                        }
                ) || instr_update(self.p, ins).is_some()
                {
                    if db == block && di < index {
                        SrcClass::LocalSameBlock
                    } else {
                        SrcClass::LocalOther
                    }
                } else {
                    SrcClass::Other
                }
            }
        }
    }

    fn liveness(&self, src: ValId, block: usize, class: SrcClass) -> Liveness {
        let i = src.0 as usize;
        let db = match self.defs[i] {
            DefSite::Param { block, .. } | DefSite::Instr { block, .. } => block as usize,
            _ => return Liveness::Unproven,
        };
        if class == SrcClass::Literal
            || self.innermost[block].is_some_and(|loop_id| !self.loops.bodies[loop_id].contains(db))
        {
            return Liveness::Unproven;
        }
        let total = self.uses[i].total;
        let earlier = self.earlier[i];
        if total == 1 {
            Liveness::SoleUse
        } else if earlier.block_stamp == block + 1
            && !earlier.non_read
            && earlier.reads + 1 == total
        {
            Liveness::LastUse
        } else {
            Liveness::Unproven
        }
    }

    fn observe(&mut self, block: usize, kind: Reads, operands: &[ValId]) {
        let stamp = block + 1;
        for &v in operands {
            let earlier = &mut self.earlier[v.0 as usize];
            if earlier.block_stamp != stamp {
                *earlier = EarlierUses {
                    block_stamp: stamp,
                    ..EarlierUses::default()
                };
            }
            if kind.includes(v) {
                earlier.reads += 1;
            } else {
                earlier.non_read = true;
            }
        }
    }

    fn tuple_words(&mut self, mut term: ValId) -> Option<u64> {
        let words = loop {
            let slot = &mut self.tuple_sizes[term.0 as usize];
            if let Some(words) = *slot {
                break words;
            }
            // A repeated definition would close a cycle. Fail conservatively.
            *slot = Some(None);
            self.tuple_chain.push(term);
            let Some((_, _, ins)) = definition(self.f, &self.defs, term) else {
                break None;
            };
            match ins {
                SsaInstr::MakeTuple { elems, .. } => break Some(elems.len() as u64 + 1),
                SsaInstr::ConstLiteral { lit, .. } => match self.p.literals.get(*lit as usize) {
                    Some(LitNode::Tuple(elems)) => break Some(elems.len() as u64 + 1),
                    _ => break None,
                },
                _ => match instr_update(self.p, ins) {
                    Some(Update {
                        kind: UpdateKind::SetElement,
                        src,
                        ..
                    }) => term = src,
                    Some(Update {
                        kind: UpdateKind::RecordUpdate,
                        words,
                        ..
                    }) => break words,
                    _ => break None,
                },
            }
        };
        for value in self.tuple_chain.drain(..) {
            self.tuple_sizes[value.0 as usize] = Some(words);
        }
        words
    }

    fn count(&mut self, update: Update, block: usize, index: usize, report: &mut FbipReport) {
        let Update {
            kind,
            src,
            words,
            hint,
        } = update;
        let class = self.src_class(src, block, index);
        let live = self.liveness(src, block, class);
        let words = if kind == UpdateKind::SetElement {
            self.tuple_words(src)
        } else {
            words
        };
        report.updates[kind as usize][class as usize][live as usize].add(words);
        if hint {
            report.otp_inplace_hints += 1;
            report.otp_inplace_hints_last_use += u64::from(live != Liveness::Unproven);
        }
    }
}

fn census_block(
    cx: &mut FnCtx<'_>,
    block: usize,
    blk: &SsaBlock,
    dead_cons: bool,
    report: &mut FbipReport,
    operands: &mut Vec<ValId>,
) {
    for (i, ins) in blk.instrs.iter().enumerate() {
        match ins {
            SsaInstr::MakeTuple { elems, .. } => {
                report.make_tuple.add(Some(elems.len() as u64 + 1))
            }
            SsaInstr::MakeCons { .. } => {
                report.make_cons.add(Some(CONS_WORDS));
                if dead_cons {
                    report.make_cons_with_dead_cons.add(Some(CONS_WORDS));
                }
            }
            _ => {
                if let Some(update) = instr_update(cx.p, ins) {
                    cx.count(update, block, i, report);
                }
            }
        }
        operands.clear();
        ir::instr_uses(ins, operands);
        cx.observe(block, reads(cx.p, ins), operands);
    }
    let update = match &blk.term {
        SsaTerm::TailCallBif {
            mod_atom,
            fun_atom,
            args,
        } => bif_update(cx.p, *mod_atom, *fun_atom, args),
        SsaTerm::TailCallDirect { callee, args } => direct_update(cx.p, *callee, args),
        _ => None,
    };
    if let Some(update) = update {
        cx.count(update, block, blk.instrs.len(), report);
    }
}

/// The census of a program.
pub fn census(p: &SsaProgram) -> FbipReport {
    let mut report = FbipReport::default();
    let mut operands = Vec::new();
    for f in &p.functions {
        report.functions += 1;
        let mut cx = FnCtx::new(p, f);
        let dead_cons = cx.uses.iter().enumerate().any(|(i, u)| {
            u.cons_input
                && !u.non_read
                && !definition(f, &cx.defs, ValId(i as u32)).is_some_and(|(_, _, ins)| literal(ins))
        });
        for (b, blk) in f.blocks.iter().enumerate() {
            census_block(&mut cx, b, blk, dead_cons, &mut report, &mut operands);
        }
    }
    report
}

fn count_json(out: &mut String, count: &Count) {
    let _ = write!(
        out,
        "{{\"sites\":{},\"words\":{},\"bytes\":{},\"unsized_sites\":{}}}",
        count.sites,
        count.words,
        count.words.saturating_mul(8),
        count.unsized_sites
    );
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
                    let _ = write!(s, "\"{}\":", live.name());
                    count_json(&mut s, c);
                }
                s.push('}');
            }
            s.push('}');
        }
        let _ = write!(
            s,
            "}},\"otp_inplace_hints\":{},\"otp_inplace_hints_last_use\":{},\"inplace_reuse_verified\":{},\"make_tuple\":",
            self.otp_inplace_hints, self.otp_inplace_hints_last_use, self.inplace_reuse_verified,
        );
        count_json(&mut s, &self.make_tuple);
        s.push_str(",\"make_cons\":");
        count_json(&mut s, &self.make_cons);
        s.push_str(",\"make_cons_with_dead_cons\":");
        count_json(&mut s, &self.make_cons_with_dead_cons);
        s.push('}');
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::ssa::{BlockId, CallConv, FuncId, ValType};

    fn block(id: u32, params: Vec<ValId>, instrs: Vec<SsaInstr>, term: SsaTerm) -> SsaBlock {
        SsaBlock {
            id: BlockId(id),
            params,
            instrs,
            term,
        }
    }

    fn program(blocks: Vec<SsaBlock>, values: usize, arity: u16) -> SsaProgram {
        SsaProgram {
            atom_table: ["m", "f", "maps", "put", "update"]
                .into_iter()
                .map(str::to_owned)
                .collect(),
            functions: vec![SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 1,
                arity,
                conv: CallConv::Boxed,
                param_types: vec![ValType::Term; arity.into()],
                ret_types: vec![ValType::Term],
                blocks,
                val_types: vec![ValType::Term; values],
            }],
            ..SsaProgram::default()
        }
    }

    fn update(dst: u32, op: PrimOp, args: &[u32]) -> SsaInstr {
        SsaInstr::Prim {
            dsts: vec![ValId(dst)],
            op,
            args: args.iter().copied().map(ValId).collect(),
            fail: None,
        }
    }

    fn count(r: &FbipReport, kind: UpdateKind, source: SrcClass, live: Liveness) -> Count {
        r.updates[kind as usize][source as usize][live as usize]
    }

    #[test]
    fn immutable_literals_are_never_reuse_candidates() {
        let mut p = program(
            vec![block(
                0,
                vec![ValId(0), ValId(1)],
                vec![
                    SsaInstr::ConstLiteral {
                        dst: ValId(2),
                        lit: 0,
                    },
                    update(3, PrimOp::MapPutAssoc, &[2, 0, 1]),
                    SsaInstr::ConstLiteral {
                        dst: ValId(4),
                        lit: 2,
                    },
                    update(
                        5,
                        PrimOp::UpdateRecord {
                            size: 1,
                            idxs: vec![0],
                            inplace: true,
                        },
                        &[4, 1],
                    ),
                ],
                SsaTerm::Return(vec![ValId(5)]),
            )],
            6,
            2,
        );
        p.literals = vec![
            LitNode::Map {
                keys: vec![],
                values: vec![],
            },
            LitNode::Nil,
            LitNode::Tuple(vec![1]),
        ];
        let r = census(&p);
        assert_eq!(
            count(
                &r,
                UpdateKind::MapPut,
                SrcClass::Literal,
                Liveness::Unproven
            )
            .sites,
            1
        );
        assert_eq!(
            count(
                &r,
                UpdateKind::RecordUpdate,
                SrcClass::Literal,
                Liveness::Unproven
            )
            .words,
            2
        );
        assert_eq!(r.otp_inplace_hints_last_use, 0);
        let json = r.to_json();
        assert!(json.contains("\"literal\":{\"sole_use\":{\"sites\":0"));
        assert!(json.contains("\"unproven\":{\"sites\":1,\"words\":2,\"bytes\":16"));
    }

    #[test]
    fn loop_reuses_a_preheader_definition_but_refreshes_its_parameter() {
        let p = program(
            vec![
                block(
                    0,
                    vec![ValId(0), ValId(1), ValId(2)],
                    vec![],
                    SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![ValId(2)],
                    },
                ),
                block(
                    1,
                    vec![ValId(3)],
                    vec![
                        update(4, PrimOp::TupleSetElement { idx: 0 }, &[0, 1]),
                        update(5, PrimOp::TupleSetElement { idx: 0 }, &[3, 1]),
                    ],
                    SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![ValId(5)],
                    },
                ),
            ],
            6,
            3,
        );
        let r = census(&p);
        assert_eq!(
            count(
                &r,
                UpdateKind::SetElement,
                SrcClass::Param,
                Liveness::Unproven
            )
            .sites,
            1
        );
        assert_eq!(
            count(&r, UpdateKind::SetElement, SrcClass::Phi, Liveness::SoleUse).sites,
            1
        );
    }

    #[test]
    fn chained_updates_use_local_sources_and_preserve_tuple_width() {
        let p = program(
            vec![block(
                0,
                vec![ValId(0), ValId(1), ValId(2)],
                vec![
                    SsaInstr::CallBif {
                        dst: ValId(3),
                        mod_atom: 2,
                        fun_atom: 3,
                        args: vec![ValId(0), ValId(1), ValId(2)],
                        exc: None,
                    },
                    SsaInstr::CallBif {
                        dst: ValId(4),
                        mod_atom: 2,
                        fun_atom: 4,
                        args: vec![ValId(0), ValId(1), ValId(3)],
                        exc: None,
                    },
                    SsaInstr::MakeTuple {
                        dst: ValId(5),
                        elems: vec![ValId(0), ValId(1)],
                        stack_alloc: false,
                    },
                    update(6, PrimOp::TupleSetElement { idx: 0 }, &[5, 2]),
                    update(7, PrimOp::TupleSetElement { idx: 1 }, &[6, 1]),
                ],
                SsaTerm::Return(vec![ValId(4), ValId(7)]),
            )],
            8,
            3,
        );
        let r = census(&p);
        assert_eq!(
            count(
                &r,
                UpdateKind::MapPut,
                SrcClass::LocalSameBlock,
                Liveness::SoleUse
            )
            .sites,
            1
        );
        assert_eq!(
            count(
                &r,
                UpdateKind::SetElement,
                SrcClass::LocalSameBlock,
                Liveness::SoleUse
            )
            .words,
            6
        );
    }
}
