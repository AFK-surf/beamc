use alloc::{collections::VecDeque, string::String, vec, vec::Vec};
use beamc_core::{
    lower_rt::{instr_side_exit, term_immediate, term_succs, val_type},
    ssa::{BlockId, FuncId, InlineBif, PrimOp, SsaFunction, SsaInstr, SsaTerm, TypeTest, ValId, ValType},
};

pub(crate) type NodeId = usize;
const NONE: usize = usize::MAX;

#[derive(Clone, Debug)]
pub(crate) struct Node {
    pub block: usize,
    pub start: usize,
    pub end: usize,
    pub next: Option<NodeId>,
    /// The previous instruction ends in a typed continuation at this node.
    pub resumes: bool,
    pub cold_resume: bool,
    /// The same, after what gives up the turn at large terms only ([`meets_large_terms`]).
    pub large_terms: bool,
    successors: Vec<NodeId>,
}

pub(crate) struct Graph {
    pub nodes: Vec<Node>,
    pub starts: Vec<NodeId>,
    pub entries: Vec<NodeId>,
    pub owner: Vec<NodeId>,
    pub loops: Vec<bool>,
    pub cold: Vec<bool>,
    // Only dominator-tree children with multiple incoming forward edges need
    // labels. Single-predecessor subtrees are emitted at their incoming edge.
    pub merges: Vec<Vec<NodeId>>,
    pub direct: Option<Structure>,
    /// Destinations of FloatUnbox instructions with a dominating true type test.
    pub unboxes_known_float: Vec<bool>,
}

pub(crate) struct Structure {
    pub entries: Vec<NodeId>,
    pub owner: Vec<NodeId>,
    pub loops: Vec<bool>,
    pub merges: Vec<Vec<NodeId>>,
    idom: Vec<NodeId>,
    successors: Vec<Vec<NodeId>>,
}

pub(crate) fn splits_call(instr: &SsaInstr) -> bool {
    matches!(
        instr,
        SsaInstr::CallDirect { .. }
            | SsaInstr::CallBif { .. }
            | SsaInstr::CallFun { .. }
            | SsaInstr::CallApply { .. }
            | SsaInstr::RecvWait { .. }
    )
}

pub(crate) fn direct_bif_key(
    atoms: &[String],
    module: u32,
    function: u32,
    arity: usize,
) -> Option<u32> {
    use beamc_core::abi_names::direct_bif::{MAX_ARITY, MFAS, MODULE_LIMIT};

    if module >= MODULE_LIMIT || arity > MAX_ARITY {
        return None;
    }
    let m = atoms.get(module as usize)?.as_str();
    let f = atoms.get(function as usize)?.as_str();
    let id = MFAS
        .iter()
        .position(|&(name, fun, nargs)| (name, fun, nargs as usize) == (m, f, arity))?;
    Some(((id as u32) * MODULE_LIMIT) | module)
}

/// Term arithmetic can enter a resumable runtime kernel. Unboxed
/// instructions and explicit overflow branches still finish synchronously.
pub(crate) fn trapping_arith(f: &SsaFunction, instr: &SsaInstr) -> Option<ValId> {
    let dst = match instr {
        SsaInstr::Mul {
            dst,
            overflow: None,
            ..
        }
        | SsaInstr::IntDiv { dst, .. }
        | SsaInstr::IntRem { dst, .. } => *dst,
        SsaInstr::Prim {
            op:
                PrimOp::Bif {
                    bif: InlineBif::Div | InlineBif::Rem | InlineBif::Bsl | InlineBif::Bsr,
                    ..
                },
            dsts,
            ..
        } => dsts[0],
        _ => return None,
    };
    (val_type(f, dst) == ValType::Term).then_some(dst)
}

/// Whether an instruction may come to terms that are too large to be compared, or hashed, at once. None is
/// where they are compared with a constant that is one word.
pub(crate) fn meets_large_terms(fun: &SsaFunction, constant: &[Option<u64>], instr: &SsaInstr) -> bool {
    let large = |val: &ValId| term_immediate(constant, *val).is_none();
    match instr {
        SsaInstr::CmpEq { lhs, rhs, .. } | SsaInstr::CmpLt { lhs, rhs, .. } => {
            val_type(fun, *lhs) == ValType::Term && large(lhs) && large(rhs)
        }
        SsaInstr::Prim { op, args, .. } => match op {
            PrimOp::Cmp(_) => args.iter().all(large),
            PrimOp::MapGetElements | PrimOp::HasMapFields => args[1..].iter().any(large),
            // The keys that are there are put in order, or hashed, too.
            PrimOp::MapPutAssoc | PrimOp::MapPutExact => true,
            // A record made at run time may have any number of fields.
            PrimOp::PutRecord { create: false, .. } => true,
            _ => false,
        },
        _ => false,
    }
}

impl Graph {
    pub fn new(
        fun: &SsaFunction,
        constant: &[Option<u64>],
        elide_entry_reds: bool,
        leaf: impl Fn(FuncId) -> bool,
        atoms: &[String],
    ) -> Self {
        let large_after = |instr: &SsaInstr| meets_large_terms(fun, constant, instr);
        let cold_after = |instr: &SsaInstr| {
            large_after(instr)
                || trapping_arith(fun, instr).is_some()
                || matches!(instr, SsaInstr::Send { .. })
                || matches!(instr, SsaInstr::CallBif { mod_atom, fun_atom, args, .. }
                    if direct_bif_key(atoms, *mod_atom, *fun_atom, args.len()).is_some())
        };
        let resumes_after = |instr: &SsaInstr| {
            if let SsaInstr::CallDirect { callee, .. } = instr {
                !leaf(*callee)
            } else {
                splits_call(instr) && !cold_after(instr)
            }
        };
        let mut nodes: Vec<Node> = Vec::new();
        let mut starts = Vec::with_capacity(fun.blocks.len());
        let mut headers = Vec::new();
        for (block, bb) in fun.blocks.iter().enumerate() {
            starts.push(nodes.len());
            let mut start = 0;
            let mut resumes = false;
            let mut cold_resume = false;
            let mut large_terms = false;
            for (index, instr) in bb.instrs.iter().enumerate() {
                if matches!(instr, SsaInstr::RedsCheck { .. })
                    && (start != index || resumes || cold_resume)
                {
                    Self::split(&mut nodes, block, start, index, resumes, cold_resume, large_terms);
                    start = index;
                    resumes = false;
                    cold_resume = false;
                    large_terms = false;
                }
                if instr_side_exit(instr).is_some() || resumes_after(instr) || cold_after(instr) {
                    Self::split(&mut nodes, block, start, index + 1, resumes, cold_resume, large_terms);
                    start = index + 1;
                    resumes = resumes_after(instr);
                    cold_resume = cold_after(instr);
                    large_terms = large_after(instr);
                }
            }
            nodes.push(Node {
                block,
                start,
                end: bb.instrs.len(),
                next: None,
                resumes,
                cold_resume,
                large_terms,
                successors: Vec::new(),
            });
        }

        for (id, node) in nodes.iter_mut().enumerate() {
            let bb = &fun.blocks[node.block];
            let mut successors = Vec::new();
            if node.resumes {
                if let Some(side) = instr_side_exit(&bb.instrs[node.start - 1]) {
                    successors.push(starts[side.0 as usize]);
                }
            }
            if let Some(next) = node.next {
                if let Some(instr) = bb.instrs.get(node.end - 1) {
                    if !resumes_after(instr) {
                        if let Some(side) = instr_side_exit(instr) {
                            successors.push(starts[side.0 as usize]);
                        }
                    }
                }
                successors.push(next);
            } else {
                let mut targets = Vec::new();
                term_succs(&bb.term, &mut targets);
                if matches!(&bb.term, SsaTerm::TailCallDirect { callee, .. } if *callee == fun.id) {
                    targets.push(BlockId(0));
                }
                successors.extend(targets.into_iter().map(|target| starts[target.0 as usize]));
            }
            if id == 0
                || node.resumes
                || (node.start < node.end
                    && matches!(bb.instrs.get(node.start), Some(SsaInstr::RedsCheck { .. }))
                    && !(id == 0 && elide_entry_reds))
            {
                headers.push(id);
            }
            node.successors = successors;
        }

        let Structure {
            entries,
            owner,
            loops,
            merges,
            ..
        } = Structure::new(&nodes, headers);
        let mut direct_nodes = nodes.clone();
        for node in &mut direct_nodes {
            let Some(next) = node.next.filter(|&next| nodes[next].resumes) else {
                continue;
            };
            // In the direct body the call's exception edge precedes the normal
            // continuation. In CPS the typed continuation owns both edges.
            let resume = &nodes[next];
            if let Some(side) = instr_side_exit(&fun.blocks[resume.block].instrs[resume.start - 1])
            {
                let side = starts[side.0 as usize];
                node.successors.push(side);
            }
        }
        for node in direct_nodes.iter_mut().filter(|node| node.resumes) {
            if let Some(side) = instr_side_exit(&fun.blocks[node.block].instrs[node.start - 1]) {
                let side = starts[side.0 as usize];
                let index = node
                    .successors
                    .iter()
                    .position(|&succ| succ == side)
                    .unwrap();
                node.successors.remove(index);
            }
        }
        let direct = Structure::new(&direct_nodes, [0]);
        // The direct CFG models all logical control-flow edges, including
        // those through a CPS continuation. GC preserves the type of a value
        // spilled on those edges.
        let unboxes_known_float = direct.float_unboxes(fun, &direct_nodes, &starts);
        let direct = (direct.entries == [0]).then_some(direct);

        // Emit one cold copy of each reachable node until an existing
        // region entry can take over. Each node is visited at most once,
        // even when multiple suspensions reach the same suffix.
        let mut cold = vec![false; nodes.len()];
        let mut pending = Vec::new();
        for (id, node) in nodes
            .iter()
            .enumerate()
            .filter(|(_, node)| node.cold_resume)
        {
            pending.push(id);
            if let Some(side) = instr_side_exit(&fun.blocks[node.block].instrs[node.start - 1]) {
                pending.push(starts[side.0 as usize]);
            }
        }
        while let Some(id) = pending.pop() {
            if owner[id] != id && !core::mem::replace(&mut cold[id], true) {
                pending.extend(nodes[id].successors.iter().copied());
            }
        }

        Self {
            nodes,
            starts,
            entries,
            owner,
            loops,
            cold,
            merges,
            direct,
            unboxes_known_float,
        }
    }

    /// Follow the Scheme S graph from each transition to a cold continuation.
    /// The direct entry owns block zero and cold edges to it re-enter its adapter.
    /// Without `large_terms`, those are left out that only large terms lead to.
    pub fn recovery_nodes(&self, fun: &SsaFunction, large_terms: bool) -> Vec<bool> {
        let mut reachable = vec![false; self.nodes.len()];
        let mut pending = Vec::new();
        for (id, node) in self.nodes.iter().enumerate().skip(1) {
            if node.large_terms && !large_terms {
                continue;
            }
            if node.resumes
                || node.cold_resume
                || (node.start < node.end
                    && matches!(
                        fun.blocks[node.block].instrs[node.start],
                        SsaInstr::RedsCheck { .. }
                    ))
            {
                pending.push(id);
                if node.cold_resume {
                    if let Some(side) =
                        instr_side_exit(&fun.blocks[node.block].instrs[node.start - 1])
                    {
                        pending.push(self.starts[side.0 as usize]);
                    }
                }
            }
        }
        while let Some(id) = pending.pop() {
            if id != 0 && !core::mem::replace(&mut reachable[id], true) {
                pending.extend(self.nodes[id].successors.iter().copied());
            }
        }
        reachable
    }

    fn split(
        nodes: &mut Vec<Node>,
        block: usize,
        start: usize,
        end: usize,
        resumes: bool,
        cold_resume: bool,
        large_terms: bool,
    ) {
        nodes.push(Node {
            block,
            start,
            end,
            next: Some(nodes.len() + 1),
            resumes,
            cold_resume,
            large_terms,
            successors: Vec::new(),
        });
    }
}

impl Structure {
    fn new(nodes: &[Node], headers: impl IntoIterator<Item = NodeId>) -> Self {
        let mut forced = vec![false; nodes.len()];
        for header in headers {
            forced[header] = true;
        }
        loop {
            let (owner, promoted) = partition(nodes, &mut forced);
            if promoted {
                continue;
            }
            let entries: Vec<_> = (0..nodes.len()).filter(|&node| forced[node]).collect();
            let mut loops = vec![false; nodes.len()];
            let mut merges = vec![Vec::new(); nodes.len()];
            let mut order = vec![NONE; nodes.len()];
            let mut predecessors = vec![Vec::new(); nodes.len()];
            for (node, data) in nodes.iter().enumerate() {
                if owner[node] == NONE {
                    continue;
                }
                for &succ in &data.successors {
                    if owner[node] == owner[succ] {
                        predecessors[succ].push(node);
                    }
                }
            }
            let mut idom = vec![NONE; nodes.len()];
            let mut promoted = false;
            for &entry in &entries {
                let rpo = reverse_postorder(nodes, &owner, &mut order, entry);
                find_dominators(&predecessors, &order, &rpo, &mut idom);
                for &node in &rpo {
                    let mut forward = 0;
                    for &pred in &predecessors[node] {
                        if order[pred] < order[node] {
                            forward += 1;
                        } else if dominates(&idom, &order, node, pred) {
                            loops[node] = true;
                        } else {
                            // This back edge re-enters a node along a path that
                            // bypasses it. A tail-called region at that node
                            // removes the irreducible edge from the region.
                            forced[node] = true;
                            promoted = true;
                        }
                    }
                    if forward > 1 {
                        merges[idom[node]].push(node);
                    }
                }
            }
            if !promoted {
                return Self {
                    entries,
                    owner,
                    loops,
                    merges,
                    idom,
                    successors: nodes.iter().map(|node| node.successors.clone()).collect(),
                };
            }
        }
    }

    fn float_unboxes(&self, fun: &SsaFunction, nodes: &[Node], starts: &[NodeId]) -> Vec<bool> {
        let mut unboxes = Vec::new();
        let mut tests = Vec::new();
        for (node, data) in nodes.iter().enumerate() {
            for instr in &fun.blocks[data.block].instrs[data.start..data.end] {
                if let SsaInstr::Prim {
                    op,
                    args,
                    dsts,
                    fail,
                } = instr
                {
                    match op {
                        PrimOp::TypeTest(TypeTest::Float) if fail.is_none() => {
                            tests.push((dsts[0], args[0]));
                        }
                        PrimOp::FloatUnbox => unboxes.push((node, args[0], dsts[0])),
                        _ => {}
                    }
                }
            }
        }
        if unboxes.is_empty() {
            return Vec::new();
        }
        let mut known = vec![false; fun.val_types.len()];
        if tests.is_empty() {
            return known;
        }
        let mut test_inputs = vec![None; fun.val_types.len()];
        for (cond, src) in tests {
            test_inputs[cond.0 as usize] = Some(src);
        }
        let mut predecessors = vec![Vec::new(); nodes.len()];
        for (node, data) in nodes.iter().enumerate() {
            for &succ in &data.successors {
                predecessors[succ].push(node);
            }
        }
        let mut float_on_entry = vec![None; nodes.len()];
        for (node, data) in nodes
            .iter()
            .enumerate()
            .filter(|(_, data)| data.next.is_none())
        {
            if let SsaTerm::Branch {
                cond,
                then_bb,
                else_bb,
                ..
            } = &fun.blocks[data.block].term
            {
                let target = starts[then_bb.0 as usize];
                // The true edge must be the only way into the target from
                // outside its dominated subtree. Back edges may stay inside.
                if let Some(src) = test_inputs[cond.0 as usize] {
                    if then_bb != else_bb
                        && self.idom[target] == node
                        && node != target
                        && predecessors[target].iter().all(|&pred| {
                            pred == node || self.dominator_chain(pred).any(|dom| dom == target)
                        })
                    {
                        float_on_entry[target] = Some(src);
                    }
                }
            }
        }
        for (node, src, dst) in unboxes {
            known[dst.0 as usize] = self
                .dominator_chain(node)
                .any(|dom| float_on_entry[dom] == Some(src));
        }
        known
    }

    /// Whether `ancestor` dominates `node`. Unreachable nodes have no dominator.
    pub fn dominates(&self, ancestor: NodeId, node: NodeId) -> bool {
        self.dominator_chain(node).any(|dom| dom == ancestor)
    }

    /// The nearest common dominator of two reachable nodes.
    pub fn common_dominator(&self, a: NodeId, b: NodeId) -> NodeId {
        let mut on_chain = vec![false; self.idom.len()];
        for dom in self.dominator_chain(a) {
            on_chain[dom] = true;
        }
        self.dominator_chain(b)
            .find(|&dom| on_chain[dom])
            .expect("reachable nodes share the entry")
    }

    pub fn reachable(&self, node: NodeId) -> bool {
        self.idom[node] != NONE
    }

    /// Nodes on a cycle: members of a strongly connected component with
    /// more than one node, or with an edge to themselves.
    pub fn cyclic(&self) -> Vec<bool> {
        let n = self.successors.len();
        let mut predecessors = vec![Vec::new(); n];
        for (node, successors) in self.successors.iter().enumerate() {
            for &succ in successors {
                predecessors[succ].push(node);
            }
        }
        // Kosaraju: order by DFS finish time, then collect components on
        // the reversed graph in reverse finish order.
        let mut finished = Vec::with_capacity(n);
        let mut seen = vec![false; n];
        for root in 0..n {
            if core::mem::replace(&mut seen[root], true) {
                continue;
            }
            let mut stack = vec![(root, 0)];
            while let Some((node, index)) = stack.last_mut() {
                if let Some(&next) = self.successors[*node].get(*index) {
                    *index += 1;
                    if !core::mem::replace(&mut seen[next], true) {
                        stack.push((next, 0));
                    }
                } else {
                    finished.push(*node);
                    stack.pop();
                }
            }
        }
        let mut component = vec![NONE; n];
        let mut cyclic = vec![false; n];
        for &root in finished.iter().rev() {
            if component[root] != NONE {
                continue;
            }
            component[root] = root;
            let mut members = vec![root];
            let mut index = 0;
            while let Some(&node) = members.get(index) {
                index += 1;
                for &pred in &predecessors[node] {
                    if component[pred] == NONE {
                        component[pred] = root;
                        members.push(pred);
                    }
                }
            }
            let looped = members.len() > 1 || self.successors[root].contains(&root);
            for node in members {
                cyclic[node] = looped;
            }
        }
        cyclic
    }

    fn dominator_chain(&self, node: NodeId) -> impl Iterator<Item = NodeId> + '_ {
        core::iter::successors((self.idom[node] != NONE).then_some(node), |&node| {
            (self.idom[node] != node).then_some(self.idom[node])
        })
    }
}

fn partition(nodes: &[Node], forced: &mut [bool]) -> (Vec<NodeId>, bool) {
    let mut owner = vec![NONE; nodes.len()];
    let mut work = VecDeque::new();
    for (node, &header) in forced.iter().enumerate() {
        if header {
            owner[node] = node;
            work.push_back(node);
        }
    }
    let mut promoted = false;
    while let Some(node) = work.pop_front() {
        for &succ in &nodes[node].successors {
            if forced[succ] {
                continue;
            }
            if owner[succ] == NONE {
                owner[succ] = owner[node];
                work.push_back(succ);
            } else if owner[succ] != owner[node] {
                forced[succ] = true;
                promoted = true;
            }
        }
        if promoted {
            // Recompute when a new barrier is found. Propagating old
            // ownership beyond it could needlessly split its descendants.
            break;
        }
    }
    (owner, promoted)
}

fn reverse_postorder(
    nodes: &[Node],
    owner: &[NodeId],
    order: &mut [usize],
    entry: NodeId,
) -> Vec<NodeId> {
    let mut stack = vec![(entry, 0)];
    let mut postorder = Vec::new();
    order[entry] = 0;
    while let Some((node, index)) = stack.last_mut() {
        if let Some(&next) = nodes[*node].successors.get(*index) {
            *index += 1;
            if owner[next] == entry && order[next] == NONE {
                order[next] = 0;
                stack.push((next, 0));
            }
        } else {
            postorder.push(*node);
            stack.pop();
        }
    }
    postorder.reverse();
    for (index, &node) in postorder.iter().enumerate() {
        order[node] = index;
    }
    postorder
}

fn find_dominators(
    predecessors: &[Vec<NodeId>],
    order: &[usize],
    rpo: &[NodeId],
    idom: &mut [NodeId],
) {
    idom[rpo[0]] = rpo[0];
    let mut changed = true;
    while changed {
        changed = false;
        for &node in &rpo[1..] {
            let dom = predecessors[node]
                .iter()
                .copied()
                .filter(|&pred| idom[pred] != NONE)
                .reduce(|mut a, mut b| {
                    while a != b {
                        if order[a] > order[b] {
                            a = idom[a];
                        } else {
                            b = idom[b];
                        }
                    }
                    a
                })
                .expect("reverse postorder node has a visited predecessor");
            changed |= idom[node] != dom;
            idom[node] = dom;
        }
    }
}

fn dominates(idom: &[NodeId], order: &[usize], ancestor: NodeId, mut node: NodeId) -> bool {
    while order[node] > order[ancestor] {
        node = idom[node];
    }
    node == ancestor
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::{
        lower_rt,
        ssa::{CallConv, FuncId, SsaBlock, ValId, ValType},
    };

    fn function(terms: Vec<SsaTerm>) -> SsaFunction {
        SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::UnboxedWorker,
            param_types: vec![ValType::Bool],
            ret_types: vec![ValType::Bool],
            val_types: vec![ValType::Bool],
            blocks: terms
                .into_iter()
                .enumerate()
                .map(|(n, term)| SsaBlock {
                    id: BlockId(n as u32),
                    params: if n == 0 { vec![ValId(0)] } else { vec![] },
                    instrs: vec![],
                    term,
                })
                .collect(),
        }
    }

    fn branch(left: u32, right: u32) -> SsaTerm {
        SsaTerm::Branch {
            cond: ValId(0),
            then_bb: BlockId(left),
            then_args: vec![],
            else_bb: BlockId(right),
            else_args: vec![],
        }
    }

    fn jump(target: u32) -> SsaTerm {
        SsaTerm::Jump {
            target: BlockId(target),
            args: vec![],
        }
    }

    #[test]
    fn float_unbox_uses_the_true_edge_across_a_reduction_check() {
        let mut f = function(vec![
            branch(1, 2),
            jump(3),
            jump(3),
            SsaTerm::Return(vec![]),
        ]);
        f.param_types = vec![ValType::Term];
        f.ret_types.clear();
        f.val_types = vec![ValType::Term, ValType::Bool, ValType::F64, ValType::F64];
        f.blocks[0].term = SsaTerm::Branch {
            cond: ValId(1),
            then_bb: BlockId(1),
            then_args: vec![],
            else_bb: BlockId(2),
            else_args: vec![],
        };
        f.blocks[0].instrs.push(SsaInstr::Prim {
            dsts: vec![ValId(1)],
            op: PrimOp::TypeTest(TypeTest::Float),
            args: vec![ValId(0)],
            fail: None,
        });
        f.blocks[1].instrs.push(SsaInstr::RedsCheck { cost: 1 });
        for (block, dst) in [(1, 2), (3, 3)] {
            f.blocks[block].instrs.push(SsaInstr::Prim {
                dsts: vec![ValId(dst)],
                op: PrimOp::FloatUnbox,
                args: vec![ValId(0)],
                fail: None,
            });
        }
        let cfg = Graph::new(&f, &lower_rt::const_table(&f), false, |_| false, &[]);
        assert!(cfg.unboxes_known_float[2]);
        assert!(!cfg.unboxes_known_float[3]);

        // A second path into the first unbox bypasses the true edge.
        f.blocks[2].term = jump(1);
        let cfg = Graph::new(&f, &lower_rt::const_table(&f), false, |_| false, &[]);
        assert!(!cfg.unboxes_known_float[2]);
    }

    #[test]
    fn no_dispatch_inside_a_reducible_region() {
        let f = function(vec![
            jump(1),
            branch(2, 3),
            jump(1),
            SsaTerm::Return(vec![ValId(0)]),
        ]);
        let cfg = Graph::new(&f, &lower_rt::const_table(&f), false, |_| false, &[]);
        assert_eq!(cfg.entries, [0]);
        assert_eq!(cfg.loops, [false, true, false, false]);
        assert_eq!(cfg.owner, [0, 0, 0, 0]);
    }

    #[test]
    fn promotes_a_secondary_loop_entry() {
        let f = function(vec![branch(1, 2), jump(2), jump(1)]);
        let cfg = Graph::new(&f, &lower_rt::const_table(&f), false, |_| false, &[]);
        assert!(cfg.entries.len() > 1);
        assert_ne!(cfg.owner[1], cfg.owner[2]);
        assert!(cfg.loops.iter().all(|&is_loop| !is_loop));
    }

    #[test]
    fn promotes_an_entry_with_two_irreducible_back_edges_once() {
        use beamc_core::ssa::{SwitchCase, SwitchKey, SwitchKind};
        let f = function(vec![
            SsaTerm::Switch {
                val: ValId(0),
                kind: SwitchKind::Exact,
                cases: vec![
                    SwitchCase {
                        key: SwitchKey::Small(1),
                        target: BlockId(1),
                        args: vec![],
                    },
                    SwitchCase {
                        key: SwitchKey::Small(2),
                        target: BlockId(2),
                        args: vec![],
                    },
                ],
                default: BlockId(3),
                default_args: vec![],
            },
            branch(2, 3),
            jump(1),
            jump(1),
        ]);
        let cfg = Graph::new(&f, &lower_rt::const_table(&f), false, |_| false, &[]);
        assert!(cfg.entries.contains(&1));
        assert_ne!(cfg.owner[1], cfg.owner[2]);
        assert_ne!(cfg.owner[1], cfg.owner[3]);
    }

    #[test]
    fn direct_bifs_share_the_hot_region_and_the_cold_suffix() {
        let mut f = function(vec![SsaTerm::Return(vec![ValId(0)])]);
        let call = SsaInstr::CallBif {
            mod_atom: 0,
            fun_atom: 1,
            args: vec![ValId(0)],
            dst: ValId(0),
            exc: None,
        };
        f.blocks[0].instrs = vec![call.clone(), call, SsaInstr::RedsCheck { cost: 1 }];
        let atoms = ["erlang".into(), "get".into()];
        let cfg = Graph::new(&f, &lower_rt::const_table(&f), false, |_| false, &atoms);
        assert_eq!(cfg.entries, [0, 3]);
        assert_eq!(cfg.owner, [0, 0, 0, 3]);
        assert_eq!(cfg.cold, [false, true, true, false]);
        assert!(cfg.nodes[1].cold_resume && cfg.nodes[2].cold_resume);
    }

    #[test]
    fn a_send_resumes_in_a_cold_continuation() {
        let mut f = function(vec![SsaTerm::Return(vec![ValId(0)])]);
        f.blocks[0].instrs = vec![SsaInstr::Send {
            dst: ValId(0),
            pid: ValId(0),
            msg: ValId(0),
            move_unique: false,
        }];
        let cfg = Graph::new(&f, &lower_rt::const_table(&f), false, |_| false, &[]);
        assert_eq!(cfg.entries, [0]);
        assert!(cfg.nodes[1].cold_resume && !cfg.nodes[1].resumes);
    }

    #[test]
    fn dominators_and_cycles_of_the_direct_cfg() {
        // 0 -> {1, 2}; 1 -> 3; 2 -> 3; 3 -> 4 <-> 5; 4 -> 6
        let f = function(vec![
            branch(1, 2),
            jump(3),
            jump(3),
            jump(4),
            branch(5, 6),
            jump(4),
            SsaTerm::Return(vec![ValId(0)]),
        ]);
        let cfg = Graph::new(&f, &lower_rt::const_table(&f), false, |_| false, &[]);
        let direct = cfg.direct.as_ref().expect("single-entry direct CFG");
        assert_eq!(direct.common_dominator(1, 2), 0);
        assert_eq!(direct.common_dominator(5, 6), 4);
        assert!(direct.dominates(3, 6) && !direct.dominates(1, 3));
        assert_eq!(
            direct.cyclic(),
            [false, false, false, false, true, true, false]
        );
    }

    #[test]
    fn an_interior_reduction_starts_a_region() {
        let mut f = function(vec![SsaTerm::Return(vec![ValId(0)])]);
        f.blocks[0].instrs = vec![SsaInstr::Line { line: 1 }, SsaInstr::RedsCheck { cost: 3 }];
        let cfg = Graph::new(&f, &lower_rt::const_table(&f), false, |_| false, &[]);
        assert_eq!(cfg.entries, [0, 1]);
        assert_eq!(cfg.nodes[0].next, Some(1));
        assert_eq!(cfg.nodes[1].start, 1);
    }
}
