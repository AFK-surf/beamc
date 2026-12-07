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
        if count == 0 || request.block == 0 {
            // Block zero also has the entry from the caller.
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
                if !self.charge(cases.len()) {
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
}
