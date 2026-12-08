//! Verify match facts on ordinary control-flow edges.

use super::super::*;
use crate::ssa::BsKind;

// The selector already has edge counts and the last predecessor, but does
// not retain a predecessor graph. Bound the work of a demand query so a
// large function with many joins cannot make instruction selection quadratic.
const CHECK_BUDGET: usize = 512;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Request {
    block: usize,
    end: usize,
    context: ValId,
    // None asks only for a heap match context.
    minimum: Option<u64>,
    true_cond: Option<ValId>,
}

enum Check {
    Proven,
    Unknown,
    Incoming(Request),
}

struct Verifier<'a> {
    f: &'a SsaFunction,
    consts: &'a [Option<u64>],
    webs: &'a BsWebs,
    predecessors: &'a [u32],
    last_pred: &'a [usize],
    entry_match_ctx: u64,
    budget: usize,
    pending: Vec<Request>,
}

pub(super) fn verify(s: &Sel, context: ValId, minimum: Option<u64>) -> bool {
    if vtype(s, context) != ValType::Term || s.webs.of(context) != BS_WEB_NONE {
        return false;
    }
    let mut check = Verifier {
        f: s.f,
        consts: &s.plan.consts,
        webs: &s.webs,
        predecessors: &s.plan.npred,
        last_pred: &s.plan.last_pred,
        entry_match_ctx: s.entry_match_ctx,
        budget: CHECK_BUDGET,
        pending: Vec::new(),
    };
    check.prove(Request { block: s.cur_b, end: s.cur_k, context, minimum, true_cond: None })
}

fn proven_bool_condition(types: &[ValType], cond: ValId) -> Option<ValId> {
    if types[cond.0 as usize] == ValType::Bool {
        Some(cond)
    } else {
        None
    }
}

fn defines_val(ins: &SsaInstr, v: ValId) -> bool {
    match ins {
        SsaInstr::ConstSmall { dst, .. }
        | SsaInstr::ConstAtom { dst, .. }
        | SsaInstr::ConstNil { dst }
        | SsaInstr::ConstFloatBits { dst, .. }
        | SsaInstr::BoxI64 { dst, .. }
        | SsaInstr::UnboxI64 { dst, .. }
        | SsaInstr::Add { dst, .. }
        | SsaInstr::Sub { dst, .. }
        | SsaInstr::Mul { dst, .. }
        | SsaInstr::IntDiv { dst, .. }
        | SsaInstr::IntRem { dst, .. }
        | SsaInstr::CmpEq { dst, .. }
        | SsaInstr::CmpLt { dst, .. }
        | SsaInstr::MakeTuple { dst, .. }
        | SsaInstr::TupleGet { dst, .. }
        | SsaInstr::MakeCons { dst, .. }
        | SsaInstr::ConsHead { dst, .. }
        | SsaInstr::ConsTail { dst, .. }
        | SsaInstr::CallBif { dst, .. }
        | SsaInstr::CallApply { dst, .. }
        | SsaInstr::Send { dst, .. }
        | SsaInstr::ConstLiteral { dst, .. }
        | SsaInstr::MakeFun { dst, .. }
        | SsaInstr::CallFun { dst, .. } => *dst == v,
        SsaInstr::RecvPeek { dst, has_msg } => *dst == v || *has_msg == v,
        SsaInstr::CallDirect { dsts, .. } | SsaInstr::Prim { dsts, .. } => dsts.contains(&v),
        SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => false,
    }
}

impl Verifier<'_> {
    fn charge(&mut self, cost: usize) -> bool {
        let Some(left) = self.budget.checked_sub(cost) else { return false };
        self.budget = left;
        true
    }

    fn prove(&mut self, request: Request) -> bool {
        match self.check_block(request) {
            Check::Proven => return true,
            Check::Unknown => return false,
            Check::Incoming(request) => {
                if !self.enqueue_incoming(request) {
                    return false;
                }
            }
        }
        let mut next = 0;
        while let Some(&request) = self.pending.get(next) {
            match self.check_block(request) {
                Check::Proven => {}
                Check::Unknown => return false,
                Check::Incoming(request) => {
                    if !self.enqueue_incoming(request) {
                        return false;
                    }
                }
            }
            next += 1;
        }
        true
    }

    fn check_block(&mut self, mut request: Request) -> Check {
        let body = &self.f.blocks[request.block];
        if !self.charge(request.end + 1) {
            return Check::Unknown;
        }
        let mut index = request.end;
        let mut answer = None;
        while index > 0 {
            index -= 1;
            answer = self.check_instr(&mut request, &body.instrs[index]);
            if answer.is_some() {
                break;
            }
        }
        match answer {
            Some(true) => Check::Proven,
            Some(false) => Check::Unknown,
            None => Check::Incoming(request),
        }
    }

    // A success can prove a shape directly; all aliases share mutable
    // position/remaining state. Account for a fixed advance even if its
    // input has a different SSA name.
    fn check_instr(&self, request: &mut Request, ins: &SsaInstr) -> Option<bool> {
        let SsaInstr::Prim { dsts, op, args, fail } = ins else {
            if request.minimum.is_none() {
                // Type-only query (`is context a heap MATCH_CTX?`): SSA values keep
                // their term tag/header across calls and GC; only reject if this
                // instruction defines `request.context` as a non-MATCH_CTX value.
                return if defines_val(ins, request.context) { Some(false) } else { None };
            }
            // These operations do not call user code or mutate the logical
            // match state. GC updates the Eterm root, not its position or size.
            return match ins {
                SsaInstr::Line { .. } | SsaInstr::ConstSmall { .. } | SsaInstr::ConstAtom { .. }
                | SsaInstr::ConstNil { .. } | SsaInstr::ConstLiteral { .. }
                | SsaInstr::ConstFloatBits { .. } | SsaInstr::BoxI64 { .. }
                | SsaInstr::UnboxI64 { .. } | SsaInstr::HeapCheck { .. }
                | SsaInstr::RedsCheck { .. } | SsaInstr::MakeCons { .. }
                | SsaInstr::MakeTuple { .. } | SsaInstr::ConsHead { .. }
                | SsaInstr::ConsTail { .. } | SsaInstr::TupleGet { .. }
                | SsaInstr::Add { .. } | SsaInstr::Sub { .. } | SsaInstr::Mul { .. }
                | SsaInstr::IntDiv { .. } | SsaInstr::IntRem { .. }
                | SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. } => None,
                _ => Some(false),
            };
        };
        let input = if args.is_empty() { None } else { Some(args[0]) };
        let same = input == Some(request.context);
        let on_true = fail.is_none()
            && dsts.len() == 1
            && matches!(request.true_cond, Some(cond) if cond == dsts[0]);
        match op {
            PrimOp::BsEnsureAtLeast { bits, .. } | PrimOp::BsEnsureExactly { bits }
            | PrimOp::BsTestTail { bits } if same && on_true => {
                if *bits >= request.minimum.unwrap_or(0) {
                    return Some(true);
                }
                None
            }
            PrimOp::BsEnsureAtLeast { .. } | PrimOp::BsEnsureExactly { .. } | PrimOp::BsTestTail { .. }
            | PrimOp::BsTestUnit { .. } | PrimOp::TypeTest(_) => None,
            PrimOp::BsStartMatch if dsts.len() == 1 && dsts[0] == request.context => {
                if request.minimum.is_none() {
                    return Some(true);
                }
                // A heap start is identical to its input when that input
                // already has the required heap-context fact.
                let Some(input) = input else { return Some(false) };
                if self.webs.of(input) != BS_WEB_NONE {
                    return Some(false);
                }
                request.context = input;
                None
            }
            PrimOp::BsStartMatch => None,
            PrimOp::BsGetPosition | PrimOp::BsGetTail => {
                if same && request.minimum.is_none() {
                    Some(true)
                } else {
                    None
                }
            }
            PrimOp::BsSetPosition => {
                if same { Some(request.minimum.is_none()) }
                else { request.minimum.map(|_| false) }
            }
            PrimOp::BsGet { kind: BsKind::Integer, .. } | PrimOp::BsSkip { kind: BsKind::Integer, .. } => {
                if same && request.minimum.is_none() {
                    return Some(true);
                }
                if let Some(needed) = request.minimum {
                    let used = bs_const_bits(self.consts, op, args);
                    if used == u64::MAX {
                        return Some(false);
                    }
                    let Some(total) = needed.checked_add(used) else { return Some(false) };
                    request.minimum = Some(total);
                }
                None
            }
            _ => {
                if request.minimum.is_none() && !dsts.contains(&request.context) {
                    None
                } else {
                    Some(false)
                }
            }
        }
    }

    fn enqueue_incoming(&mut self, request: Request) -> bool {
        let count = self.predecessors[request.block];
        if request.block == 0 {
            if request.minimum.is_some() {
                return false;
            }
            let Some(idx) = value_index(&self.f.blocks[0].params, request.context) else {
                return false;
            };
            if idx >= 64 || (self.entry_match_ctx & (1u64 << (idx as u32))) == 0 {
                return false;
            }
            if count == 0 {
                return true;
            }
            // Block zero also has internal back-edges: verify all `count` of them.
        } else if count == 0 {
            return false;
        }
        let last = self.last_pred[request.block];
        if count == 1 {
            return self.enqueue_edges(request, last) == Some(1);
        }
        let mut found = 0;
        // The plan counts every edge with multiplicity, including side exits.
        // If any incoming edge was not an ordinary terminator arm, no proof
        // that uses the entire source block is valid for this join.
        let mut predecessor = last;
        while let Some(edges) = self.enqueue_edges(request, predecessor) {
            found += edges;
            if found == count || predecessor == 0 {
                break;
            }
            predecessor -= 1;
        }
        found == count
    }

    fn enqueue_edges(&mut self, request: Request, predecessor: usize) -> Option<u32> {
        let block = &self.f.blocks[predecessor];
        if !self.charge(1) {
            return None;
        }
        match &block.term {
            SsaTerm::Jump { target: to, args } => {
                match self.enqueue_edge(request, predecessor, *to, args, None) {
                    Some(found) => Some(found as u32),
                    None => None,
                }
            }
            SsaTerm::Branch { cond, then_bb, then_args, else_bb, else_args } => {
                let proven = proven_bool_condition(&self.f.val_types, *cond);
                let Some(yes) = self.enqueue_edge(request, predecessor, *then_bb, then_args, proven) else { return None };
                let Some(no) = self.enqueue_edge(request, predecessor, *else_bb, else_args, None) else { return None };
                Some(yes as u32 + no as u32)
            }
            SsaTerm::Switch { cases, default, default_args, .. } => {
                // Charge a bounded scan cost (1 per 64 arms) instead of `cases.len()`
                // so 128..256-arm byte switches do not exhaust `CHECK_BUDGET`.
                let scan_cost = 1 + (cases.len() >> 6);
                if !self.charge(scan_cost) {
                    return None;
                }
                let Some(default_found) = self.enqueue_edge(request, predecessor, *default, default_args, None) else {
                    return None;
                };
                let mut count = default_found as u32;
                let mut i = 0;
                while i < cases.len() {
                    let case = &cases[i];
                    let Some(found) = self.enqueue_edge(request, predecessor, case.target, &case.args, None) else {
                        break;
                    };
                    count += found as u32;
                    i += 1;
                }
                if i == cases.len() { Some(count) } else { None }
            }
            _ => Some(0),
        }
    }

    fn enqueue_edge(
        &mut self,
        request: Request,
        block: usize,
        target: BlockId,
        args: &[ValId],
        true_cond: Option<ValId>,
    ) -> Option<bool> {
        if target.0 as usize != request.block {
            return Some(false);
        }
        let context = match value_index(&self.f.blocks[request.block].params, request.context) {
            Some(index) => {
                let Some(&arg) = args.get(index) else { return None };
                arg
            }
            None => request.context,
        };
        if self.webs.of(context) != BS_WEB_NONE {
            return None;
        }
        let next = Request { block, end: self.f.blocks[block].instrs.len(), context, true_cond, ..request };
        // A cycle with the same obligation adds no new condition. Its ordinary
        // entries are still checked. An advancing cycle grows the demand and
        // falls back once it exhausts the bounded proof budget.
        if !self.pending.contains(&next) {
            self.pending.push(next);
        }
        Some(true)
    }
}

/// One direct-call argument's heap-match-context origin inside its caller.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MatchCtxCallArg {
    pub callee: u32,
    pub arg_idx: u8,
    /// `true` when the argument is not proven to originate solely from `BsStartMatch`
    /// and/or caller entry parameters (`params`).
    pub unknown: bool,
    /// Bitmask of caller entry parameters (`k < 64`) whose match-context proof is required.
    pub params: u64,
}

/// Per-function summary for interprocedural heap-match-context parameter propagation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchCtxSummary {
    /// Bit `k` (`k < 64`) is 1 iff entry parameter `k` has `ValType::Term`.
    pub term_params: u64,
    /// Argument facts for every `CallDirect` / `TailCallDirect` argument with `arg_idx < 64`.
    pub call_args: Vec<MatchCtxCallArg>,
    /// Callees escaped through `SsaInstr::MakeFun`.
    pub make_funs: Vec<u32>,
    /// All directly called callees (so dead/unreachable private functions stay 0).
    pub direct_callees: Vec<u32>,
}

fn join_origin(
    states: &mut [u8],
    params: &mut [u64],
    dst: usize,
    src_state: u8,
    src_params: u64,
) -> bool {
    if src_state == 0 || states[dst] == 2 {
        return false;
    }
    if src_state == 2 {
        states[dst] = 2;
        params[dst] = 0;
        return true;
    }
    if states[dst] == 0 {
        states[dst] = 1;
        params[dst] = src_params;
        return true;
    }
    let merged = params[dst] | src_params;
    if merged != params[dst] {
        params[dst] = merged;
        true
    } else {
        false
    }
}

fn join_edge_args(
    f: &SsaFunction,
    states: &mut [u8],
    params: &mut [u64],
    target: BlockId,
    args: &[ValId],
) -> bool {
    let tb = target.0 as usize;
    if tb >= f.blocks.len() {
        return false;
    }
    let bparams = &f.blocks[tb].params;
    let n = if args.len() < bparams.len() { args.len() } else { bparams.len() };
    let mut changed = false;
    let mut i = 0;
    while i < n {
        let src = args[i].0 as usize;
        let dst = bparams[i].0 as usize;
        if src < states.len() && dst < states.len() {
            let ss = states[src];
            let sp = params[src];
            if join_origin(states, params, dst, ss, sp) {
                changed = true;
            }
        }
        i += 1;
    }
    changed
}

fn mark_block_params_bottom(f: &SsaFunction, states: &mut [u8], params: &mut [u64], target: BlockId) {
    let tb = target.0 as usize;
    if tb >= f.blocks.len() {
        return;
    }
    let bparams = &f.blocks[tb].params;
    let mut i = 0;
    while i < bparams.len() {
        let dst = bparams[i].0 as usize;
        if dst < states.len() {
            states[dst] = 2;
            params[dst] = 0;
        }
        i += 1;
    }
}

fn record_direct_call(
    callee: FuncId,
    args: &[ValId],
    states: &[u8],
    params: &[u64],
    call_args: &mut Vec<MatchCtxCallArg>,
    direct_callees: &mut Vec<u32>,
) {
    let cid = callee.0;
    if !direct_callees.contains(&cid) {
        direct_callees.push(cid);
    }
    let limit = if args.len() < 64 { args.len() } else { 64 };
    let mut i = 0;
    while i < limit {
        let v = args[i].0 as usize;
        let (unknown, pmask) = if v < states.len() && states[v] == 1 {
            (false, params[v])
        } else {
            (true, 0)
        };
        call_args.push(MatchCtxCallArg {
            callee: cid,
            arg_idx: i as u8,
            unknown,
            params: pmask,
        });
        i += 1;
    }
}

fn mark_vals_bottom(dsts: &[ValId], states: &mut [u8]) {
    let mut di = 0;
    while di < dsts.len() {
        let d = dsts[di].0 as usize;
        if d < states.len() {
            states[d] = 2;
        }
        di += 1;
    }
}

fn init_instr_state(
    f: &SsaFunction,
    ins: &SsaInstr,
    states: &mut [u8],
    params: &mut [u64],
) {
    let nv = states.len();
    match ins {
        SsaInstr::Prim { dsts, op: PrimOp::BsStartMatch, fail, .. } => {
            if dsts.len() == 1 {
                let d = dsts[0].0 as usize;
                if d < nv && f.val_types[d] == ValType::Term {
                    states[d] = 1;
                    params[d] = 0;
                } else if d < nv {
                    states[d] = 2;
                }
            } else {
                mark_vals_bottom(dsts, states);
            }
            if let Some(fb) = fail {
                mark_block_params_bottom(f, states, params, *fb);
            }
        }
        SsaInstr::Prim { dsts, fail, .. } => {
            mark_vals_bottom(dsts, states);
            if let Some(fb) = fail {
                mark_block_params_bottom(f, states, params, *fb);
            }
        }
        SsaInstr::CallDirect { dsts, exc, .. } => {
            mark_vals_bottom(dsts, states);
            if let Some(eb) = exc {
                mark_block_params_bottom(f, states, params, *eb);
            }
        }
        SsaInstr::CallBif { dst, exc, .. }
        | SsaInstr::CallApply { dst, exc, .. }
        | SsaInstr::CallFun { dst, exc, .. } => {
            let d = dst.0 as usize;
            if d < nv {
                states[d] = 2;
            }
            if let Some(eb) = exc {
                mark_block_params_bottom(f, states, params, *eb);
            }
        }
        SsaInstr::ConstSmall { dst, .. }
        | SsaInstr::ConstAtom { dst, .. }
        | SsaInstr::ConstNil { dst }
        | SsaInstr::ConstFloatBits { dst, .. }
        | SsaInstr::ConstLiteral { dst, .. }
        | SsaInstr::BoxI64 { dst, .. }
        | SsaInstr::UnboxI64 { dst, .. }
        | SsaInstr::Add { dst, .. }
        | SsaInstr::Sub { dst, .. }
        | SsaInstr::Mul { dst, .. }
        | SsaInstr::IntDiv { dst, .. }
        | SsaInstr::IntRem { dst, .. }
        | SsaInstr::CmpEq { dst, .. }
        | SsaInstr::CmpLt { dst, .. }
        | SsaInstr::MakeTuple { dst, .. }
        | SsaInstr::TupleGet { dst, .. }
        | SsaInstr::MakeCons { dst, .. }
        | SsaInstr::ConsHead { dst, .. }
        | SsaInstr::ConsTail { dst, .. }
        | SsaInstr::Send { dst, .. }
        | SsaInstr::MakeFun { dst, .. } => {
            let d = dst.0 as usize;
            if d < nv {
                states[d] = 2;
            }
        }
        SsaInstr::RecvPeek { dst, has_msg } => {
            let d = dst.0 as usize;
            if d < nv {
                states[d] = 2;
            }
            let h = has_msg.0 as usize;
            if h < nv {
                states[h] = 2;
            }
        }
        SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => {}
    }
}

fn init_block_instr_states(
    f: &SsaFunction,
    instrs: &[SsaInstr],
    states: &mut [u8],
    params: &mut [u64],
) {
    let mut k = 0;
    while k < instrs.len() {
        init_instr_state(f, &instrs[k], states, params);
        k += 1;
    }
}

fn propagate_term_edges(
    f: &SsaFunction,
    term: &SsaTerm,
    states: &mut [u8],
    params: &mut [u64],
) -> bool {
    let mut changed = false;
    match term {
        SsaTerm::Jump { target, args } => {
            if join_edge_args(f, states, params, *target, args) {
                changed = true;
            }
        }
        SsaTerm::Branch { then_bb, then_args, else_bb, else_args, .. } => {
            if join_edge_args(f, states, params, *then_bb, then_args) {
                changed = true;
            }
            if join_edge_args(f, states, params, *else_bb, else_args) {
                changed = true;
            }
        }
        SsaTerm::Switch { cases, default, default_args, .. } => {
            if join_edge_args(f, states, params, *default, default_args) {
                changed = true;
            }
            let mut ci = 0;
            while ci < cases.len() {
                if join_edge_args(f, states, params, cases[ci].target, &cases[ci].args) {
                    changed = true;
                }
                ci += 1;
            }
        }
        _ => {}
    }
    changed
}

fn collect_call_instr(
    ins: &SsaInstr,
    states: &[u8],
    params: &[u64],
    call_args: &mut Vec<MatchCtxCallArg>,
    make_funs: &mut Vec<u32>,
    direct_callees: &mut Vec<u32>,
) {
    match ins {
        SsaInstr::CallDirect { callee, args, .. } => {
            record_direct_call(*callee, args, states, params, call_args, direct_callees);
        }
        SsaInstr::MakeFun { callee, .. } => {
            if !make_funs.contains(&callee.0) {
                make_funs.push(callee.0);
            }
        }
        _ => {}
    }
}

fn collect_block_calls(
    blk: &crate::ssa::SsaBlock,
    states: &[u8],
    params: &[u64],
    call_args: &mut Vec<MatchCtxCallArg>,
    make_funs: &mut Vec<u32>,
    direct_callees: &mut Vec<u32>,
) {
    let mut k = 0;
    while k < blk.instrs.len() {
        collect_call_instr(&blk.instrs[k], states, params, call_args, make_funs, direct_callees);
        k += 1;
    }
    if let SsaTerm::TailCallDirect { callee, args } = &blk.term {
        record_direct_call(*callee, args, states, params, call_args, direct_callees);
    }
}

fn init_entry_param(
    param_types: &[ValType],
    index: usize,
    value: usize,
    states: &mut [u8],
    params: &mut [u64],
) -> u64 {
    if value >= states.len() {
        return 0;
    }
    if index >= 64 || index >= param_types.len() || param_types[index] != ValType::Term {
        states[value] = 2;
        return 0;
    }
    let bit = 1u64 << (index as u32);
    states[value] = 1;
    params[value] = bit;
    bit
}

/// Extract `MatchCtxSummary` for one lowered SSA function.
pub fn match_ctx_summary(f: &SsaFunction) -> MatchCtxSummary {
    let nv = f.val_types.len();
    // 0 = Top (unvisited), 1 = Proven(params), 2 = Bottom (unknown).
    let mut states = alloc::vec![0u8; nv];
    let mut params = alloc::vec![0u64; nv];

    let mut term_params = 0u64;
    if !f.blocks.is_empty() {
        let b0 = &f.blocks[0];
        let mut i = 0;
        while i < b0.params.len() {
            let v = b0.params[i].0 as usize;
            term_params |= init_entry_param(&f.param_types, i, v, &mut states, &mut params);
            i += 1;
        }
    }

    // Mark instruction definitions and exception/fail-block parameters.
    let mut b = 0;
    while b < f.blocks.len() {
        init_block_instr_states(f, &f.blocks[b].instrs, &mut states, &mut params);
        b += 1;
    }

    // Bounded forward dataflow over CFG edges for block parameters.
    let mut iter = 0;
    let mut changed = true;
    while changed && iter < 16 {
        changed = false;
        let mut bi = 0;
        while bi < f.blocks.len() {
            if propagate_term_edges(f, &f.blocks[bi].term, &mut states, &mut params) {
                changed = true;
            }
            bi += 1;
        }
        iter += 1;
    }
    // If not converged within 16 iterations, conservatively drop all block params
    // (including BlockId(0), which may receive internal back-edges) to Bottom.
    if changed {
        let mut bi = 0;
        while bi < f.blocks.len() {
            mark_block_params_bottom(f, &mut states, &mut params, BlockId(bi as u32));
            bi += 1;
        }
    }

    let mut call_args = Vec::new();
    let mut make_funs = Vec::new();
    let mut direct_callees = Vec::new();
    let mut bi = 0;
    while bi < f.blocks.len() {
        collect_block_calls(
            &f.blocks[bi],
            &states,
            &params,
            &mut call_args,
            &mut make_funs,
            &mut direct_callees,
        );
        bi += 1;
    }

    MatchCtxSummary { term_params, call_args, make_funs, direct_callees }
}

/// Greatest fixed-point interprocedural propagation of proven heap-match-context parameters.
/// Bit `k` (`k < 64`) of the returned mask for function `fi` is 1 iff `fi` is strictly
/// module-internal (not exported, not `on_load`, not in `extra_external` such as `FunT`
/// reflection entries, not escaped via `MakeFun`), has at least one direct caller, and every
/// `CallDirect`/`TailCallDirect` site passes a proven heap `MATCH_CTX`.
pub fn compute_match_ctx_params_from_summaries(
    sums: &[MatchCtxSummary],
    exports: &[(u32, u32, u32, FuncId)],
    on_load: &[FuncId],
    extra_external: &[FuncId],
) -> Vec<u64> {
    let n = sums.len();
    let mut external = alloc::vec![false; n];
    let mut i = 0;
    while i < exports.len() {
        let fi = exports[i].3.0 as usize;
        if fi < n {
            external[fi] = true;
        }
        i += 1;
    }
    let mut oi = 0;
    while oi < on_load.len() {
        let fi = on_load[oi].0 as usize;
        if fi < n {
            external[fi] = true;
        }
        oi += 1;
    }
    let mut ei = 0;
    while ei < extra_external.len() {
        let fi = extra_external[ei].0 as usize;
        if fi < n {
            external[fi] = true;
        }
        ei += 1;
    }
    let mut has_caller = alloc::vec![false; n];
    let mut si = 0;
    while si < n {
        let mfs = &sums[si].make_funs;
        let mut mi = 0;
        while mi < mfs.len() {
            let fi = mfs[mi] as usize;
            if fi < n {
                external[fi] = true;
            }
            mi += 1;
        }
        let dcs = &sums[si].direct_callees;
        let mut di = 0;
        while di < dcs.len() {
            let fi = dcs[di] as usize;
            if fi < n {
                has_caller[fi] = true;
            }
            di += 1;
        }
        si += 1;
    }

    let mut mask = alloc::vec![0u64; n];
    let mut fi = 0;
    while fi < n {
        if !external[fi] && has_caller[fi] {
            mask[fi] = sums[fi].term_params;
        }
        fi += 1;
    }

    let mut changed = true;
    while changed {
        changed = false;
        let mut ci = 0;
        while ci < n {
            let caller_mask = mask[ci];
            let args = &sums[ci].call_args;
            let mut ai = 0;
            while ai < args.len() {
                let edge = args[ai];
                let callee = edge.callee as usize;
                if callee < n {
                    let bit = 1u64 << (edge.arg_idx as u32);
                    if (mask[callee] & bit) != 0 {
                        let caller_params = caller_mask & edge.params;
                        if caller_params != edge.params || edge.unknown {
                            mask[callee] &= !bit;
                            changed = true;
                        }
                    }
                }
                ai += 1;
            }
            ci += 1;
        }
    }
    mask
}

/// Whole-program `compute_match_ctx_params` directly from a `LowProgram`, with optional
/// extra externally-callable function IDs (e.g. `FunT` entries from `ModuleReflection`).
pub fn compute_match_ctx_params_with_external(
    prog: &LowProgram,
    extra_external: &[FuncId],
) -> Vec<u64> {
    let n = prog.functions.len();
    let mut sums = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        sums.push(match_ctx_summary(&prog.functions[i].ssa));
        i += 1;
    }
    compute_match_ctx_params_from_summaries(&sums, &prog.exports, &prog.on_load, extra_external)
}

/// Whole-program `compute_match_ctx_params` directly from a `LowProgram`.
pub fn compute_match_ctx_params(prog: &LowProgram) -> Vec<u64> {
    compute_match_ctx_params_with_external(prog, &[])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssa::{CallConv, SsaBlock};
    use alloc::vec;

    fn branch(cond: u32, yes: u32, no: u32, args: Vec<ValId>) -> SsaTerm {
        SsaTerm::Branch {
            cond: ValId(cond),
            then_bb: BlockId(yes),
            then_args: args,
            else_bb: BlockId(no),
            else_args: vec![],
        }
    }

    fn block(id: u32, params: Vec<ValId>, instrs: Vec<SsaInstr>, term: SsaTerm) -> SsaBlock {
        SsaBlock { id: BlockId(id), params, instrs, term }
    }

    fn ensure(context: u32, cond: u32, bits: u64) -> SsaInstr {
        SsaInstr::Prim {
            dsts: vec![ValId(cond)],
            op: PrimOp::BsEnsureAtLeast { bits, unit: 1 },
            args: vec![ValId(context)],
            fail: None,
        }
    }

    fn diamond() -> SsaFunction {
        use ValType::{Bool, I64, Term};
        SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 3,
            conv: CallConv::Boxed,
            param_types: vec![Term, Term, Bool],
            ret_types: vec![],
            val_types: vec![Term, Term, Bool, Bool, Bool, Term, Term, I64],
            blocks: vec![
                block(0, vec![ValId(0), ValId(1), ValId(2)], vec![], branch(2, 1, 2, vec![])),
                block(1, vec![], vec![ensure(0, 3, 32)], branch(3, 3, 4, vec![ValId(0)])),
                block(2, vec![], vec![ensure(1, 4, 16)], branch(4, 3, 4, vec![ValId(1)])),
                block(3, vec![ValId(5)], vec![], SsaTerm::Return(vec![])),
                block(4, vec![], vec![], SsaTerm::Return(vec![])),
            ],
        }
    }

    fn at_exit(f: &SsaFunction, block: usize, context: u32, minimum: Option<u64>) -> bool {
        let webs = BsWebs::empty();
        let locs = alloc::vec![None; f.val_types.len()];
        let plan = make_plan(f, &webs, &locs, Target::LinuxX86_64, &[], false);
        Verifier {
            f,
            consts: &plan.consts,
            webs: &webs,
            predecessors: &plan.npred,
            last_pred: &plan.last_pred,
            entry_match_ctx: 0,
            budget: CHECK_BUDGET,
            pending: Vec::new(),
        }
        .prove(Request {
            block,
            end: f.blocks[block].instrs.len(),
            context: ValId(context),
            minimum,
            true_cond: None,
        })
    }

    #[test]
    fn intersection_uses_every_predecessor_argument() {
        let mut f = diamond();
        assert!(at_exit(&f, 3, 5, None));
        assert!(at_exit(&f, 3, 5, Some(16)));
        assert!(!at_exit(&f, 3, 5, Some(17)));

        // The right edge now passes a value that its own guard did not check.
        f.blocks[2].term = branch(4, 3, 4, vec![ValId(0)]);
        assert!(!at_exit(&f, 3, 5, None));
    }

    #[test]
    fn logical_bound_survives_gc_and_accounts_for_fixed_advance() {
        let mut f = diamond();
        f.blocks[3].instrs = vec![
            SsaInstr::RedsCheck { cost: 1 },
            SsaInstr::HeapCheck { words: 2 },
            SsaInstr::ConstSmall { dst: ValId(6), val: 8 },
            SsaInstr::Prim {
                dsts: vec![],
                op: PrimOp::BsSkip { kind: BsKind::Integer, unit: 1, flags: 0 },
                args: vec![ValId(5), ValId(6)],
                fail: Some(BlockId(4)),
            },
        ];
        assert!(at_exit(&f, 3, 5, Some(8)));
        assert!(!at_exit(&f, 3, 5, Some(9)));
    }

    #[test]
    fn aliased_position_write_and_opaque_call_invalidate_bounds() {
        let mut f = diamond();
        f.blocks[3].instrs = vec![
            SsaInstr::ConstSmall { dst: ValId(6), val: 4 },
            SsaInstr::Prim {
                dsts: vec![],
                op: PrimOp::BsSetPosition,
                args: vec![ValId(1), ValId(6)],
                fail: None,
            },
        ];
        assert!(!at_exit(&f, 3, 5, Some(8)));
        assert!(at_exit(&f, 3, 5, None));
        f.blocks[3].instrs.push(SsaInstr::CallDirect {
            dsts: vec![ValId(7)],
            callee: FuncId(1),
            args: vec![ValId(1)],
            exc: None,
        });
        // An opaque call invalidates remaining-bit bounds (the callee may advance
        // an aliased context), but never clears the immutable MATCH_CTX tag of an
        // already-proven SSA context. A value defined by the call itself is not proven.
        assert!(!at_exit(&f, 3, 5, Some(8)));
        assert!(at_exit(&f, 3, 5, None));
        assert!(!at_exit(&f, 3, 7, None));
    }

    #[test]
    fn side_exit_cannot_use_a_guard_later_in_its_source() {
        let mut f = diamond();
        f.blocks[1].instrs = vec![
            SsaInstr::UnboxI64 { dst: ValId(7), src: ValId(1), fail: BlockId(3) },
            ensure(0, 3, 32),
        ];
        f.blocks[1].term = branch(3, 3, 4, vec![]);
        f.blocks[2].instrs = vec![ensure(0, 4, 16)];
        f.blocks[2].term = branch(4, 3, 4, vec![]);
        f.blocks[3].params.clear();
        assert!(!at_exit(&f, 3, 0, Some(8)));
    }

    #[test]
    fn loop_checks_its_non_backedge_entries() {
        let mut f = diamond();
        f.blocks[3].instrs = vec![SsaInstr::RedsCheck { cost: 1 }];
        f.blocks[3].term = branch(2, 3, 4, vec![ValId(5)]);
        assert!(at_exit(&f, 3, 5, Some(16)));
        assert!(!at_exit(&f, 3, 5, Some(17)));

        f.blocks[2].term = branch(4, 3, 4, vec![ValId(0)]);
        assert!(!at_exit(&f, 3, 5, None));
    }

    #[test]
    fn switch_budget_does_not_exhaust_on_large_byte_switch() {
        use crate::ssa::{SwitchCase, SwitchKey, SwitchKind};
        // Three chained 256-arm byte switches (768 total cases > CHECK_BUDGET = 512)
        // between BsStartMatch and the query block: charging O(cases.len()) would
        // exhaust the budget, while O(1 + cases.len()/64) stays well within budget.
        let mut cases0 = Vec::with_capacity(256);
        let mut cases1 = Vec::with_capacity(256);
        let mut cases2 = Vec::with_capacity(256);
        for k in 0..256i64 {
            cases0.push(SwitchCase {
                key: SwitchKey::Small(k),
                target: BlockId(1),
                args: vec![],
            });
            cases1.push(SwitchCase {
                key: SwitchKey::Small(k),
                target: BlockId(2),
                args: vec![],
            });
            cases2.push(SwitchCase {
                key: SwitchKey::Small(k),
                target: BlockId(3),
                args: vec![],
            });
        }
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term, ValType::Term],
            blocks: vec![
                block(
                    0,
                    vec![ValId(0), ValId(1)],
                    vec![SsaInstr::Prim {
                        dsts: vec![ValId(2)],
                        op: PrimOp::BsStartMatch,
                        args: vec![ValId(0)],
                        fail: Some(BlockId(4)),
                    }],
                    SsaTerm::Switch {
                        kind: SwitchKind::Exact,
                        val: ValId(1),
                        cases: cases0,
                        default: BlockId(1),
                        default_args: vec![],
                    },
                ),
                block(
                    1,
                    vec![],
                    vec![],
                    SsaTerm::Switch {
                        kind: SwitchKind::Exact,
                        val: ValId(1),
                        cases: cases1,
                        default: BlockId(2),
                        default_args: vec![],
                    },
                ),
                block(
                    2,
                    vec![],
                    vec![],
                    SsaTerm::Switch {
                        kind: SwitchKind::Exact,
                        val: ValId(1),
                        cases: cases2,
                        default: BlockId(3),
                        default_args: vec![],
                    },
                ),
                block(3, vec![], vec![], SsaTerm::Return(vec![ValId(2)])),
                block(4, vec![], vec![], SsaTerm::Return(vec![ValId(0)])),
            ],
        };
        assert!(at_exit(&f, 3, 2, None));
    }

    #[test]
    fn interproc_match_ctx_propagates_across_mutually_recursive_private_helpers() {
        let mk_fn = |id: u32, val_types: Vec<ValType>, blocks: Vec<SsaBlock>| SsaFunction {
            id: FuncId(id),
            mod_atom: 0,
            fun_atom: id,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Term],
            ret_types: vec![ValType::Term],
            val_types,
            blocks,
        };

        // f0 (exported): BsStartMatch(v0) -> v2; calls f1(v2, v1), MakeFun(f3),
        // calls f3(v2, v1), calls f4(v2, v1) AND f4(v1, v2).
        let f0 = mk_fn(
            0,
            vec![
                ValType::Term,
                ValType::Term,
                ValType::Term,
                ValType::Term,
                ValType::Term,
                ValType::Term,
                ValType::Term,
            ],
            vec![
                block(
                    0,
                    vec![ValId(0), ValId(1)],
                    vec![
                        SsaInstr::Prim {
                            dsts: vec![ValId(2)],
                            op: PrimOp::BsStartMatch,
                            args: vec![ValId(0)],
                            fail: Some(BlockId(1)),
                        },
                        SsaInstr::CallDirect {
                            dsts: vec![ValId(3)],
                            callee: FuncId(1),
                            args: vec![ValId(2), ValId(1)],
                            exc: None,
                        },
                        SsaInstr::MakeFun {
                            dst: ValId(4),
                            callee: FuncId(3),
                            free: vec![],
                        },
                        SsaInstr::CallDirect {
                            dsts: vec![ValId(5)],
                            callee: FuncId(3),
                            args: vec![ValId(2), ValId(1)],
                            exc: None,
                        },
                        SsaInstr::CallDirect {
                            dsts: vec![ValId(6)],
                            callee: FuncId(4),
                            args: vec![ValId(2), ValId(1)],
                            exc: None,
                        },
                    ],
                    SsaTerm::TailCallDirect { callee: FuncId(4), args: vec![ValId(1), ValId(2)] },
                ),
                block(1, vec![], vec![], SsaTerm::Return(vec![ValId(0)])),
            ],
        );

        // f1 (private): tail-calls f2(p0, p1)
        let f1 = mk_fn(
            1,
            vec![ValType::Term, ValType::Term],
            vec![block(
                0,
                vec![ValId(0), ValId(1)],
                vec![],
                SsaTerm::TailCallDirect { callee: FuncId(2), args: vec![ValId(0), ValId(1)] },
            )],
        );

        // f2 (private): calls f1(p0, p1) and returns p0
        let f2 = mk_fn(
            2,
            vec![ValType::Term, ValType::Term, ValType::Term],
            vec![block(
                0,
                vec![ValId(0), ValId(1)],
                vec![SsaInstr::CallDirect {
                    dsts: vec![ValId(2)],
                    callee: FuncId(1),
                    args: vec![ValId(0), ValId(1)],
                    exc: None,
                }],
                SsaTerm::Return(vec![ValId(0)]),
            )],
        );

        // f3 (private, escaped via MakeFun): returns p0
        let f3 = mk_fn(
            3,
            vec![ValType::Term, ValType::Term],
            vec![block(0, vec![ValId(0), ValId(1)], vec![], SsaTerm::Return(vec![ValId(0)]))],
        );

        // f4 (private, mixed callers): returns p0
        let f4 = mk_fn(
            4,
            vec![ValType::Term, ValType::Term],
            vec![block(0, vec![ValId(0), ValId(1)], vec![], SsaTerm::Return(vec![ValId(0)]))],
        );

        // f5 (private, dead / no callers): returns p0
        let f5 = mk_fn(
            5,
            vec![ValType::Term, ValType::Term],
            vec![block(0, vec![ValId(0), ValId(1)], vec![], SsaTerm::Return(vec![ValId(0)]))],
        );

        let sums = vec![
            match_ctx_summary(&f0),
            match_ctx_summary(&f1),
            match_ctx_summary(&f2),
            match_ctx_summary(&f3),
            match_ctx_summary(&f4),
            match_ctx_summary(&f5),
        ];
        let exports = vec![(0, 0, 2, FuncId(0))];
        let masks = compute_match_ctx_params_from_summaries(&sums, &exports, &[], &[]);
        assert_eq!(masks, vec![0, 1, 1, 0, 0, 0]);

        // Entry match_ctx proves MATCH_CTX tag (minimum = None) for p0, but never
        // proves remaining-bit bounds (minimum = Some(8)) or unproven p1.
        let prove_with_entry = |f: &SsaFunction, entry_mask: u64, ctx: u32, minimum: Option<u64>| {
            let webs = BsWebs::empty();
            let locs = alloc::vec![None; f.val_types.len()];
            let plan = make_plan(f, &webs, &locs, Target::LinuxX86_64, &[], false);
            Verifier {
                f,
                consts: &plan.consts,
                webs: &webs,
                predecessors: &plan.npred,
                last_pred: &plan.last_pred,
                entry_match_ctx: entry_mask,
                budget: CHECK_BUDGET,
                pending: Vec::new(),
            }
            .prove(Request {
                block: 0,
                end: 0,
                context: ValId(ctx),
                minimum,
                true_cond: None,
            })
        };
        assert!(prove_with_entry(&f2, masks[2], 0, None));
        assert!(!prove_with_entry(&f2, masks[2], 0, Some(8)));
        assert!(!prove_with_entry(&f2, masks[2], 1, None));
    }

    #[test]
    fn select_and_validate_elides_bs_start_match_in_private_callee() {
        use crate::lower_rt::lower_program;
        use crate::mach::{select_and_validate, select_function, MachOp, PhysMachFunction, RtSym};
        use crate::ssa::SsaProgram;
        use crate::Target;

        let f0 = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term],
            blocks: vec![
                block(
                    0,
                    vec![ValId(0)],
                    vec![SsaInstr::Prim {
                        dsts: vec![ValId(1)],
                        op: PrimOp::BsStartMatch,
                        args: vec![ValId(0)],
                        fail: Some(BlockId(1)),
                    }],
                    SsaTerm::TailCallDirect { callee: FuncId(1), args: vec![ValId(1)] },
                ),
                block(1, vec![], vec![], SsaTerm::Return(vec![ValId(0)])),
            ],
        };
        let f1 = SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term, ValType::Term],
            blocks: vec![
                block(
                    0,
                    vec![ValId(0)],
                    vec![
                        SsaInstr::Prim {
                            dsts: vec![ValId(1)],
                            op: PrimOp::BsStartMatch,
                            args: vec![ValId(0)],
                            fail: Some(BlockId(1)),
                        },
                        SsaInstr::Prim {
                            dsts: vec![ValId(2)],
                            op: PrimOp::BsGetPosition,
                            args: vec![ValId(1)],
                            fail: None,
                        },
                    ],
                    // Return v1 (escapes f1, keeping BsStartMatch on the heap-context path).
                    SsaTerm::Return(vec![ValId(1)]),
                ),
                block(1, vec![], vec![], SsaTerm::Return(vec![ValId(0)])),
            ],
        };

        let prog = SsaProgram {
            atom_table: vec![alloc::string::String::from("m"), alloc::string::String::from("f")],
            literals: vec![],
            functions: vec![f0, f1],
            exports: vec![(0, 0, 1, FuncId(0))],
            on_load: vec![],
            records: vec![],
        };

        let has_prim_call = |mf: &PhysMachFunction| {
            mf.ops.iter().any(|op| {
                matches!(op, MachOp::CallRt { sym: RtSym::Prim, .. })
            })
        };

        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let low = lower_program(&prog, target).unwrap();
            let selected = select_and_validate(&low, target, &[]).unwrap();
            assert!(
                !has_prim_call(&selected.functions[1]),
                "{target:?}: private callee should elide heap BsStartMatch/BsGetPosition slow prim call"
            );

            // Without interprocedural match_ctx (entry_match_ctx = 0), the same callee
            // must still emit the fallback RtSym::Prim slow path.
            let unopt = select_function(&low, 1, target, &[], &[false, false], false).unwrap();
            assert!(
                has_prim_call(&unopt),
                "{target:?}: baseline select_function without match_ctx should keep slow prim call"
            );
        }
    }

    #[test]
    fn non_convergent_backedge_to_block0_drops_entry_param_to_unknown() {
        // f0 (exported): creates BsStartMatch and calls f1(ctx).
        let f0 = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term],
            blocks: vec![
                block(
                    0,
                    vec![ValId(0)],
                    vec![SsaInstr::Prim {
                        dsts: vec![ValId(1)],
                        op: PrimOp::BsStartMatch,
                        args: vec![ValId(0)],
                        fail: Some(BlockId(1)),
                    }],
                    SsaTerm::TailCallDirect { callee: FuncId(1), args: vec![ValId(1)] },
                ),
                block(1, vec![], vec![], SsaTerm::Return(vec![ValId(0)])),
            ],
        };

        // f1 (private): >16-block reverse back-edge chain feeding a non-MATCH_CTX constant
        // back into BlockId(0)'s entry param v0, while calling private f2(v0) from BlockId(0).
        // Because propagation walks blocks in ascending order (0..=18), the reverse chain
        // 0 -> 18 -> 17 -> ... -> 1 -> 0 does not converge in 16 iterations. The fallback
        // must drop BlockId(0) params to Bottom so f2 does not falsely receive entry_match_ctx = 1.
        const CHAIN: usize = 18;
        // ValId(0) = b0 param, ValId(1) = ConstSmall(0), ValId(2) = CallDirect dst,
        // ValId(3..=3+CHAIN-1) = params for blocks 1..=CHAIN.
        let val_types = alloc::vec![ValType::Term; 3 + CHAIN];
        let mut blocks = Vec::with_capacity(1 + CHAIN);
        blocks.push(block(
            0,
            vec![ValId(0)],
            vec![
                SsaInstr::ConstSmall { dst: ValId(1), val: 0 },
                SsaInstr::CallDirect {
                    dsts: vec![ValId(2)],
                    callee: FuncId(2),
                    args: vec![ValId(0)],
                    exc: None,
                },
            ],
            SsaTerm::Jump { target: BlockId(CHAIN as u32), args: vec![ValId(1)] },
        ));
        for bi in 1..=CHAIN {
            let p = ValId((2 + bi) as u32);
            let target = BlockId((bi - 1) as u32);
            blocks.push(block(bi as u32, vec![p], vec![], SsaTerm::Jump { target, args: vec![p] }));
        }
        let f1 = SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types,
            blocks,
        };

        // f2 (private): called by f1 with v0.
        let f2 = SsaFunction {
            id: FuncId(2),
            mod_atom: 0,
            fun_atom: 2,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term],
            blocks: vec![block(0, vec![ValId(0)], vec![], SsaTerm::Return(vec![ValId(0)]))],
        };

        let s1 = match_ctx_summary(&f1);
        assert_eq!(s1.call_args.len(), 1);
        assert!(s1.call_args[0].unknown, "non-convergent BlockId(0) back-edge must drop v0 to unknown");
        assert_eq!(s1.call_args[0].params, 0);

        let sums = vec![match_ctx_summary(&f0), s1, match_ctx_summary(&f2)];
        let exports = vec![(0, 0, 1, FuncId(0))];
        let masks = compute_match_ctx_params_from_summaries(&sums, &exports, &[], &[]);
        assert_eq!(masks[2], 0, "f2 must NOT inherit entry_match_ctx across non-convergent BlockId(0) back-edge");
    }

    #[test]
    fn extra_external_local_fun_blocks_interproc_match_ctx() {
        // f0 (exported) passes a proven BsStartMatch to f1 (private, no live MakeFun in SSA,
        // e.g. after V3 DCE), but f1 is still listed in extra_external (FunT / NEW_FUN_EXT).
        let f0 = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term, ValType::Term],
            blocks: vec![
                block(
                    0,
                    vec![ValId(0)],
                    vec![SsaInstr::Prim {
                        dsts: vec![ValId(1)],
                        op: PrimOp::BsStartMatch,
                        args: vec![ValId(0)],
                        fail: Some(BlockId(1)),
                    }],
                    SsaTerm::TailCallDirect { callee: FuncId(1), args: vec![ValId(1)] },
                ),
                block(1, vec![], vec![], SsaTerm::Return(vec![ValId(0)])),
            ],
        };
        let f1 = SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term],
            blocks: vec![block(0, vec![ValId(0)], vec![], SsaTerm::Return(vec![ValId(0)]))],
        };
        let sums = vec![match_ctx_summary(&f0), match_ctx_summary(&f1)];
        let exports = vec![(0, 0, 1, FuncId(0))];
        assert_eq!(compute_match_ctx_params_from_summaries(&sums, &exports, &[], &[]), vec![0, 1]);
        assert_eq!(
            compute_match_ctx_params_from_summaries(&sums, &exports, &[], &[FuncId(1)]),
            vec![0, 0]
        );
    }
}
