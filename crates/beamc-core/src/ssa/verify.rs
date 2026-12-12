//! CoreSSA well-formedness verifier and CFG utilities.
//!
//! `verify_function` checks, in O(N log N):
//! 1. block ids are dense and match their index; the entry block's parameters are the
//!    function arguments (`Term`);
//! 2. every value id is in range and defined exactly once (block parameter or destination);
//! 3. every edge passes exactly as many arguments as the target block has parameters, with
//!    matching value types; mid-block (exceptional / failure) edges target zero-parameter blocks;
//! 4. **def-use / dominance**: every use is dominated by its definition. Blocks are split into
//!    *segments* at every instruction that carries an edge; a destination of such an
//!    instruction is defined at the start of the *next* segment (it does not exist on the
//!    failure edge). Dominance is computed on this segment graph (Cooper-Harvey-Kennedy) and
//!    queried in O(1) with DFS pre/post intervals of the dominator tree;
//! 5. `Branch` conditions are `Bool`;
//! 6. **soft real-time**: every CFG cycle passes through a block containing `RedsCheck`.

use super::{BlockId, SsaBlock, SsaFunction, SsaInstr, SsaTerm, SwitchCase, ValId, ValType};
use crate::CompileError;
use alloc::string::String;
use alloc::vec::Vec;

const NONE: u32 = u32::MAX;

fn verr(f: &SsaFunction, msg: &str) -> CompileError {
    let mut s = String::from(msg);
    s.push_str(" [func #");
    crate::beam::reader::push_u64(&mut s, f.id.0 as u64);
    s.push(']');
    CompileError::new("ssa_verify", s)
}

/// Mid-block edge carried by an instruction (failure / exception / overflow / timeout).
pub fn instr_edge(ins: &SsaInstr) -> Option<BlockId> {
    match ins {
        SsaInstr::UnboxI64 { fail, .. }
        | SsaInstr::IntDiv { fail, .. }
        | SsaInstr::IntRem { fail, .. } => Some(*fail),
        SsaInstr::Add { overflow, .. }
        | SsaInstr::Sub { overflow, .. }
        | SsaInstr::Mul { overflow, .. } => *overflow,
        SsaInstr::CallDirect { exc, .. }
        | SsaInstr::CallBif { exc, .. }
        | SsaInstr::CallApply { exc, .. }
        | SsaInstr::CallFun { exc, .. } => *exc,
        SsaInstr::RecvWait { timeout_bb, .. } => *timeout_bb,
        SsaInstr::Prim { fail, .. } => *fail,
        _ => None,
    }
}

fn set_instr_edge(ins: &mut SsaInstr, map: &[u32]) {
    match ins {
        SsaInstr::UnboxI64 { fail, .. }
        | SsaInstr::IntDiv { fail, .. }
        | SsaInstr::IntRem { fail, .. } => {
            *fail = BlockId(map[fail.0 as usize]);
        }
        SsaInstr::Add { overflow, .. }
        | SsaInstr::Sub { overflow, .. }
        | SsaInstr::Mul { overflow, .. } => {
            if let Some(b) = overflow {
                *b = BlockId(map[b.0 as usize]);
            }
        }
        SsaInstr::CallDirect { exc, .. }
        | SsaInstr::CallBif { exc, .. }
        | SsaInstr::CallApply { exc, .. }
        | SsaInstr::CallFun { exc, .. } => {
            if let Some(b) = exc {
                *b = BlockId(map[b.0 as usize]);
            }
        }
        SsaInstr::RecvWait { timeout_bb, .. } => {
            if let Some(b) = timeout_bb {
                *b = BlockId(map[b.0 as usize]);
            }
        }
        SsaInstr::Prim { fail, .. } => {
            if let Some(b) = fail {
                *b = BlockId(map[b.0 as usize]);
            }
        }
        _ => {}
    }
}

/// Values defined by an instruction.
pub fn instr_defs(ins: &SsaInstr, out: &mut Vec<ValId>) {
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
        | SsaInstr::CallFun { dst, .. } => out.push(*dst),
        SsaInstr::RecvPeek { dst, has_msg } => {
            out.push(*dst);
            out.push(*has_msg);
        }
        SsaInstr::CallDirect { dsts, .. } | SsaInstr::Prim { dsts, .. } => {
            out.extend_from_slice(dsts)
        }
        SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => {}
    }
}

/// Values used by an instruction.
pub fn instr_uses(ins: &SsaInstr, out: &mut Vec<ValId>) {
    match ins {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvRemove
        | SsaInstr::RedsCheck { .. }
        | SsaInstr::HeapCheck { .. }
        | SsaInstr::Line { .. } => {}
        SsaInstr::BoxI64 { src, .. } | SsaInstr::UnboxI64 { src, .. } => out.push(*src),
        SsaInstr::Add { lhs, rhs, .. }
        | SsaInstr::Sub { lhs, rhs, .. }
        | SsaInstr::Mul { lhs, rhs, .. }
        | SsaInstr::IntDiv { lhs, rhs, .. }
        | SsaInstr::IntRem { lhs, rhs, .. }
        | SsaInstr::CmpEq { lhs, rhs, .. }
        | SsaInstr::CmpLt { lhs, rhs, .. } => {
            out.push(*lhs);
            out.push(*rhs);
        }
        SsaInstr::MakeTuple { elems, .. } => out.extend_from_slice(elems),
        SsaInstr::TupleGet { tuple, .. } => out.push(*tuple),
        SsaInstr::MakeCons { head, tail, .. } => {
            out.push(*head);
            out.push(*tail);
        }
        SsaInstr::ConsHead { list, .. } | SsaInstr::ConsTail { list, .. } => out.push(*list),
        SsaInstr::CallDirect { args, .. }
        | SsaInstr::CallBif { args, .. }
        | SsaInstr::Prim { args, .. } => out.extend_from_slice(args),
        SsaInstr::CallApply {
            mod_val,
            fun_val,
            args,
            ..
        } => {
            out.push(*mod_val);
            out.push(*fun_val);
            out.extend_from_slice(args);
        }
        SsaInstr::CallFun { fun_val, args, .. } => {
            out.push(*fun_val);
            out.extend_from_slice(args);
        }
        SsaInstr::Send { pid, msg, .. } => {
            out.push(*pid);
            out.push(*msg);
        }
        SsaInstr::RecvWait { timeout, .. } => {
            if let Some(t) = timeout {
                out.push(*t);
            }
        }
        SsaInstr::MakeFun { free, .. } => out.extend_from_slice(free),
    }
}

/// Values used by a terminator (including edge arguments).
pub fn term_uses(t: &SsaTerm, out: &mut Vec<ValId>) {
    match t {
        SsaTerm::Return(v) => out.extend_from_slice(v),
        SsaTerm::Jump { args, .. } => out.extend_from_slice(args),
        SsaTerm::Branch {
            cond,
            then_args,
            else_args,
            ..
        } => {
            out.push(*cond);
            out.extend_from_slice(then_args);
            out.extend_from_slice(else_args);
        }
        SsaTerm::TailCallDirect { args, .. } | SsaTerm::TailCallBif { args, .. } => {
            out.extend_from_slice(args)
        }
        SsaTerm::Raise { reason, .. } => out.push(*reason),
        SsaTerm::Unreachable => {}
        SsaTerm::Switch {
            val,
            cases,
            default_args,
            ..
        } => {
            out.push(*val);
            let mut k = 0;
            while k < cases.len() {
                out.extend_from_slice(&cases[k].args);
                k += 1;
            }
            out.extend_from_slice(default_args);
        }
        SsaTerm::TailCallApply {
            mod_val,
            fun_val,
            args,
        } => {
            out.push(*mod_val);
            out.push(*fun_val);
            out.extend_from_slice(args);
        }
        SsaTerm::TailCallFun { fun_val, args } => {
            out.push(*fun_val);
            out.extend_from_slice(args);
        }
    }
}

/// Terminator successors with their argument lists.
pub fn term_succs(t: &SsaTerm, out: &mut Vec<(BlockId, usize)>) {
    match t {
        SsaTerm::Jump { target, args } => out.push((*target, args.len())),
        SsaTerm::Branch {
            then_bb,
            then_args,
            else_bb,
            else_args,
            ..
        } => {
            out.push((*then_bb, then_args.len()));
            out.push((*else_bb, else_args.len()));
        }
        SsaTerm::Switch {
            cases,
            default,
            default_args,
            ..
        } => {
            let mut k = 0;
            while k < cases.len() {
                out.push((cases[k].target, cases[k].args.len()));
                k += 1;
            }
            out.push((*default, default_args.len()));
        }
        _ => {}
    }
}

fn remap_term(t: &mut SsaTerm, map: &[u32]) {
    match t {
        SsaTerm::Jump { target, .. } => *target = BlockId(map[target.0 as usize]),
        SsaTerm::Branch {
            then_bb, else_bb, ..
        } => {
            *then_bb = BlockId(map[then_bb.0 as usize]);
            *else_bb = BlockId(map[else_bb.0 as usize]);
        }
        SsaTerm::Switch { cases, default, .. } => {
            let mut k = 0;
            while k < cases.len() {
                cases[k].target = BlockId(map[cases[k].target.0 as usize]);
                k += 1;
            }
            *default = BlockId(map[default.0 as usize]);
        }
        _ => {}
    }
}

/// All successor block indices of a block (mid-block edges + terminator edges).
fn block_succs(b: &SsaBlock, out: &mut Vec<u32>) {
    let mut k = 0;
    while k < b.instrs.len() {
        if let Some(t) = instr_edge(&b.instrs[k]) {
            out.push(t.0);
        }
        k += 1;
    }
    let mut ts = Vec::new();
    term_succs(&b.term, &mut ts);
    k = 0;
    while k < ts.len() {
        out.push(ts[k].0 .0);
        k += 1;
    }
}

fn prepend_reduction_check(instrs: &mut Vec<SsaInstr>) {
    let mut next = SsaInstr::RedsCheck { cost: 1 };
    let mut i = 0;
    while i < instrs.len() {
        next = core::mem::replace(&mut instrs[i], next);
        i += 1;
    }
    instrs.push(next);
}

fn mark_loop_header(instrs: &mut Vec<SsaInstr>, header: bool) {
    let starts_with_check =
        !instrs.is_empty() && matches!(instrs[0], SsaInstr::RedsCheck { .. });
    if header && !starts_with_check {
        prepend_reduction_check(instrs);
    }
}

/// Remove blocks unreachable from block 0, renumber, and insert `RedsCheck { cost: 1 }` at
/// the start of every DFS back-edge target that does not already begin with one.
pub fn compact_and_mark_loops(blocks: Vec<SsaBlock>) -> Result<Vec<SsaBlock>, CompileError> {
    match compact_and_mark_loops_core(blocks) {
        Ok(blocks) => Ok(blocks),
        Err(error) => {
            let message = match error {
                CompactError::EmptyFunction => "function has no blocks",
                CompactError::DanglingEdge => "edge to nonexistent block",
            };
            Err(CompileError::new("ssa_verify", String::from(message)))
        }
    }
}

enum CompactError {
    EmptyFunction,
    DanglingEdge,
}

/// Assign dense IDs in original block order to the visited entries of the reachability map.
fn compact_ids(map: &[u32]) -> (Vec<u32>, u32) {
    let n = map.len();
    let mut ids = Vec::new();
    ids.resize(n, NONE);
    let mut next = 0;
    let mut i = 0;
    while i < n {
        if map[i] != NONE {
            ids[i] = next;
            next += 1;
        }
        i += 1;
    }
    (ids, next)
}

fn compact_and_mark_loops_core(blocks: Vec<SsaBlock>) -> Result<Vec<SsaBlock>, CompactError> {
    let n = blocks.len();
    if n == 0 {
        return Err(CompactError::EmptyFunction);
    }
    // Reachability.
    let mut map: Vec<u32> = Vec::new();
    map.resize(n, NONE);
    let mut order: Vec<u32> = Vec::new();
    map[0] = 0;
    order.push(0);
    let mut wi = 0;
    let mut bad = false;
    while wi < order.len() && !bad {
        let b = order[wi] as usize;
        wi += 1;
        if b >= n {
            bad = true;
        } else {
            let mut s = Vec::new();
            block_succs(&blocks[b], &mut s);
            let mut k = 0;
            while k < s.len() {
                let t = s[k] as usize;
                if t >= n {
                    bad = true;
                } else if map[t] == NONE {
                    map[t] = order.len() as u32;
                    order.push(t as u32);
                }
                k += 1;
            }
        }
    }
    if bad {
        return Err(CompactError::DanglingEdge);
    }
    let (new_id, next) = compact_ids(&map);
    let mut out: Vec<SsaBlock> = Vec::with_capacity(next as usize);
    let mut src = blocks;
    let mut i = 0;
    while i < n {
        if new_id[i] != NONE {
            let mut b = core::mem::replace(
                &mut src[i],
                SsaBlock {
                    id: BlockId(0),
                    params: Vec::new(),
                    instrs: Vec::new(),
                    term: SsaTerm::Unreachable,
                },
            );
            b.id = BlockId(new_id[i]);
            let mut k = 0;
            while k < b.instrs.len() {
                set_instr_edge(&mut b.instrs[k], &new_id);
                k += 1;
            }
            remap_term(&mut b.term, &new_id);
            out.push(b);
        }
        i += 1;
    }
    // DFS back edges.
    let m = out.len();
    let mut color: Vec<u8> = Vec::new();
    color.resize(m, 0);
    let mut header: Vec<bool> = Vec::new();
    header.resize(m, false);
    let mut stack: Vec<(u32, u32)> = Vec::new();
    let mut succ_cache: Vec<Vec<u32>> = Vec::with_capacity(m);
    i = 0;
    while i < m {
        let mut s = Vec::new();
        block_succs(&out[i], &mut s);
        succ_cache.push(s);
        i += 1;
    }
    stack.push((0, 0));
    color[0] = 1;
    let mut sp = 1;
    while sp > 0 {
        let (b, k) = stack[sp - 1];
        if (k as usize) < succ_cache[b as usize].len() {
            stack[sp - 1].1 = k + 1;
            let t = succ_cache[b as usize][k as usize];
            if color[t as usize] == 0 {
                color[t as usize] = 1;
                if sp < stack.len() {
                    stack[sp] = (t, 0);
                } else {
                    stack.push((t, 0));
                }
                sp += 1;
            } else if color[t as usize] == 1 {
                header[t as usize] = true;
            }
        } else {
            color[b as usize] = 2;
            sp -= 1;
        }
    }
    i = 0;
    while i < m {
        mark_loop_header(&mut out[i].instrs, header[i]);
        i += 1;
    }
    Ok(out)
}

/// Segment graph (Track 11B-2: flat arrays, CSR successor / predecessor lists).
struct SegGraph {
    /// First segment node of each block.
    base: Vec<u32>,
    /// `seg[ibase[b] + i]`: segment index (within its block) of instruction `i` of block `b`.
    ibase: Vec<u32>,
    seg: Vec<u32>,
    /// `slist[sstart[v]..sstart[v + 1]]`: successors of node `v` (same for predecessors).
    sstart: Vec<u32>,
    slist: Vec<u32>,
    pstart: Vec<u32>,
    plist: Vec<u32>,
}

impl SegGraph {
    fn seg_of(&self, b: usize, i: usize) -> u32 {
        self.seg[self.ibase[b] as usize + i]
    }

    fn nodes(&self) -> usize {
        self.sstart.len() - 1
    }
}

/// 1 if the instruction carries an exceptional/failure edge, else 0.
fn edge_count(ins: &SsaInstr) -> u32 {
    match instr_edge(ins) {
        Some(_) => 1,
        None => 0,
    }
}

fn build_segments(f: &SsaFunction) -> SegGraph {
    let nb = f.blocks.len();
    let mut base = Vec::with_capacity(nb);
    let mut ibase = Vec::with_capacity(nb + 1);
    let mut ninstr = 0usize;
    let mut b = 0;
    while b < nb {
        ninstr += f.blocks[b].instrs.len();
        b += 1;
    }
    let mut seg: Vec<u32> = Vec::with_capacity(ninstr);
    let mut total: u32 = 0;
    b = 0;
    while b < nb {
        base.push(total);
        ibase.push(seg.len() as u32);
        let mut s: u32 = 0;
        let mut k = 0;
        while k < f.blocks[b].instrs.len() {
            seg.push(s);
            s += edge_count(&f.blocks[b].instrs[k]);
            k += 1;
        }
        total += s + 1;
        b += 1;
    }
    ibase.push(seg.len() as u32);
    // Edges `(from, to)` in node order (a node's out-edges are contiguous).
    let n = total as usize;
    let mut sstart: Vec<u32> = Vec::with_capacity(n + 1);
    let mut slist: Vec<u32> = Vec::new();
    b = 0;
    while b < nb {
        let blk = &f.blocks[b];
        let mut s: u32 = 0;
        sstart.push(slist.len() as u32);
        let mut k = 0;
        while k < blk.instrs.len() {
            if let Some(t) = instr_edge(&blk.instrs[k]) {
                let from = base[b] + s;
                if (t.0 as usize) < nb {
                    slist.push(base[t.0 as usize]);
                }
                slist.push(from + 1);
                s += 1;
                sstart.push(slist.len() as u32);
            }
            k += 1;
        }
        let mut ts = Vec::new();
        term_succs(&blk.term, &mut ts);
        k = 0;
        while k < ts.len() {
            let t = ts[k].0 .0 as usize;
            if t < nb {
                slist.push(base[t]);
            }
            k += 1;
        }
        b += 1;
    }
    sstart.push(slist.len() as u32);
    let mut pstart: Vec<u32> = Vec::new();
    pstart.resize(n + 1, 0);
    let mut k = 0;
    while k < slist.len() {
        pstart[slist[k] as usize + 1] += 1;
        k += 1;
    }
    let mut v = 0;
    while v < n {
        pstart[v + 1] += pstart[v];
        v += 1;
    }
    let mut fill: Vec<u32> = Vec::new();
    fill.resize(n, 0);
    let mut plist: Vec<u32> = Vec::new();
    plist.resize(slist.len(), 0);
    v = 0;
    while v < n {
        let mut e = sstart[v] as usize;
        while e < sstart[v + 1] as usize {
            let t = slist[e] as usize;
            plist[(pstart[t] + fill[t]) as usize] = v as u32;
            fill[t] += 1;
            e += 1;
        }
        v += 1;
    }
    SegGraph {
        base,
        ibase,
        seg,
        sstart,
        slist,
        pstart,
        plist,
    }
}

/// Immediate dominators (Cooper-Harvey-Kennedy) over the segment graph; root = node 0.
/// Returns (`idom`, reverse-postorder index); unreachable nodes have `idom == NONE`.
fn dominators(g: &SegGraph) -> (Vec<u32>, Vec<u32>) {
    let n = g.nodes();
    let mut rpo_idx: Vec<u32> = Vec::new();
    rpo_idx.resize(n, NONE);
    let mut post: Vec<u32> = Vec::with_capacity(n);
    let mut visited: Vec<bool> = Vec::new();
    visited.resize(n, false);
    let mut stack: Vec<(u32, u32)> = Vec::new();
    stack.push((0, g.sstart[0]));
    visited[0] = true;
    let mut sp = 1;
    while sp > 0 {
        let (v, k) = stack[sp - 1];
        if k < g.sstart[v as usize + 1] {
            stack[sp - 1].1 = k + 1;
            let t = g.slist[k as usize];
            if !visited[t as usize] {
                visited[t as usize] = true;
                if sp < stack.len() {
                    stack[sp] = (t, g.sstart[t as usize]);
                } else {
                    stack.push((t, g.sstart[t as usize]));
                }
                sp += 1;
            }
        } else {
            post.push(v);
            sp -= 1;
        }
    }
    let np = post.len();
    let mut rpo: Vec<u32> = Vec::with_capacity(np);
    let mut i = np;
    while i > 0 {
        i -= 1;
        rpo_idx[post[i] as usize] = rpo.len() as u32;
        rpo.push(post[i]);
    }
    let mut idom: Vec<u32> = Vec::new();
    idom.resize(n, NONE);
    idom[0] = 0;
    let mut changed = true;
    while changed {
        changed = false;
        let mut r = 1;
        while r < rpo.len() {
            let v = rpo[r] as usize;
            let mut new_idom = NONE;
            let mut k = g.pstart[v] as usize;
            while k < g.pstart[v + 1] as usize {
                let p = g.plist[k];
                if idom[p as usize] != NONE {
                    new_idom = if new_idom == NONE {
                        p
                    } else {
                        intersect(&idom, &rpo_idx, p, new_idom)
                    };
                }
                k += 1;
            }
            if new_idom != idom[v] {
                idom[v] = new_idom;
                changed = true;
            }
            r += 1;
        }
    }
    (idom, rpo_idx)
}

fn intersect(idom: &[u32], rpo_idx: &[u32], a: u32, b: u32) -> u32 {
    let mut x = a;
    let mut y = b;
    while x != y {
        while rpo_idx[x as usize] > rpo_idx[y as usize] {
            x = idom[x as usize];
        }
        while rpo_idx[y as usize] > rpo_idx[x as usize] {
            y = idom[y as usize];
        }
    }
    x
}

/// DFS pre/post numbering of the dominator tree for O(1) dominance queries.
fn dom_intervals(idom: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let n = idom.len();
    let mut first_child: Vec<u32> = Vec::new();
    first_child.resize(n, NONE);
    let mut next_sib: Vec<u32> = Vec::new();
    next_sib.resize(n, NONE);
    let mut v = n;
    while v > 1 {
        v -= 1;
        let p = idom[v];
        if p != NONE && p as usize != v {
            next_sib[v] = first_child[p as usize];
            first_child[p as usize] = v as u32;
        }
    }
    let mut pre: Vec<u32> = Vec::new();
    pre.resize(n, NONE);
    let mut postn: Vec<u32> = Vec::new();
    postn.resize(n, NONE);
    let mut clock: u32 = 0;
    let mut stack: Vec<(u32, u32)> = Vec::new();
    stack.push((0, first_child[0]));
    pre[0] = clock;
    clock += 1;
    let mut sp = 1;
    while sp > 0 {
        let (node, child) = stack[sp - 1];
        if child != NONE {
            stack[sp - 1].1 = next_sib[child as usize];
            pre[child as usize] = clock;
            clock += 1;
            if sp < stack.len() {
                stack[sp] = (child, first_child[child as usize]);
            } else {
                stack.push((child, first_child[child as usize]));
            }
            sp += 1;
        } else {
            postn[node as usize] = clock;
            clock += 1;
            sp -= 1;
        }
    }
    (pre, postn)
}

/// Register the two Euler events of each numbered segment. Each event has a unique slot.
fn record_dom_interval(
    events: &mut [u32],
    idom: &[u32],
    pre: &[u32],
    post: &[u32],
    node: usize,
) -> bool {
    let first = pre[node];
    let last = post[node];
    if first == NONE {
        return last == NONE && idom[node] == NONE;
    }
    if last == NONE || first >= last || last as usize >= events.len() {
        return false;
    }
    if events[first as usize] != NONE || events[last as usize] != NONE {
        return false;
    }
    events[first as usize] = node as u32;
    events[last as usize] = node as u32;
    true
}

/// Validate one Euler event. The parent checked at entry restores the top at exit.
fn check_dom_event(
    top: u32,
    node: u32,
    time: usize,
    idom: &[u32],
    pre: &[u32],
    post: &[u32],
) -> (u32, bool) {
    if node == NONE {
        return (top, true);
    }
    let ni = node as usize;
    if pre[ni] as usize == time {
        if top == NONE {
            return (node, node == 0 && idom[ni] == 0);
        }
        return (node, node != 0 && idom[ni] == top);
    }
    if top != node {
        return (top, false);
    }
    if node == 0 {
        (NONE, true)
    } else {
        let parent = idom[ni];
        let pi = parent as usize;
        (parent, pi < post.len() && time < post[pi] as usize)
    }
}

fn check_dom_tree(idom: &[u32], pre: &[u32], post: &[u32]) -> bool {
    let n = idom.len();
    if n == 0 || n > NONE as usize || pre.len() != n || post.len() != n || pre[0] != 0 {
        return false;
    }
    let mut events = Vec::new();
    events.resize(n + n, NONE);
    let mut ok = true;
    let mut node = 0;
    while node < n {
        ok &= record_dom_interval(&mut events, idom, pre, post, node);
        node += 1;
    }
    if !ok {
        return false;
    }
    let mut top = NONE;
    let mut time = 0;
    while time < events.len() {
        let (next, valid) = check_dom_event(top, events[time], time, idom, pre, post);
        top = next;
        ok &= valid;
        time += 1;
    }
    ok && top == NONE
}

/// The parent of every non-entry target must enclose its reachable predecessor.
fn check_dom_edge(idom: &[u32], pre: &[u32], post: &[u32], from: usize, to: usize) -> bool {
    if to >= pre.len() || pre[to] == NONE {
        return false;
    }
    if to == 0 {
        return true;
    }
    let parent = idom[to] as usize;
    if parent >= pre.len() {
        return false;
    }
    if parent == from {
        return true;
    }
    pre[parent] < pre[from] && post[from] < post[parent]
}

fn check_dom_successors(g: &SegGraph, idom: &[u32], pre: &[u32], post: &[u32], from: usize) -> bool {
    if pre[from] == NONE {
        return true;
    }
    let mut ok = true;
    let mut edge = g.sstart[from] as usize;
    while edge < g.sstart[from + 1] as usize {
        ok &= check_dom_edge(idom, pre, post, from, g.slist[edge] as usize);
        edge += 1;
    }
    ok
}

/// Independently check the tree and its dominance over the segment CFG in O(V+E).
fn check_dom_certificate(g: &SegGraph, idom: &[u32], pre: &[u32], post: &[u32]) -> bool {
    if idom.len() != g.nodes() || !check_dom_tree(idom, pre, post) {
        return false;
    }
    let mut ok = true;
    let mut node = 0;
    while node < idom.len() {
        ok &= check_dom_successors(g, idom, pre, post, node);
        node += 1;
    }
    ok
}

/// `a == b` on value types, without the derived `PartialEq` (its Aeneas translation lives
/// in the `ValType` namespace, where the `ValType::Bool` constructor shadows Lean's `Bool`).
fn same_type(a: ValType, b: ValType) -> bool {
    matches!(
        (a, b),
        (ValType::Term, ValType::Term)
            | (ValType::I64, ValType::I64)
            | (ValType::F64, ValType::F64)
            | (ValType::Bool, ValType::Bool)
            | (ValType::RawHeapPtr, ValType::RawHeapPtr)
    )
}

// ---- Error codes of the core checker (`verify_code`). `VERIFY_OK` = accepted; every other
// code is the first violation found, in the order the checks run (`verify_message`). ----
pub const VERIFY_OK: u8 = 0;
pub const VERIFY_NO_BLOCKS: u8 = 1;
pub const VERIFY_BLOCK_ID: u8 = 2;
pub const VERIFY_ENTRY_ARITY: u8 = 3;
pub const VERIFY_ENTRY_TYPE: u8 = 4;
pub const VERIFY_DEF_TWICE: u8 = 5;
pub const VERIFY_UNDEFINED: u8 = 6;
pub const VERIFY_USE_BEFORE_DEF: u8 = 7;
pub const VERIFY_NOT_DOMINATED: u8 = 8;
pub const VERIFY_EXC_EDGE_PARAMS: u8 = 9;
pub const VERIFY_EDGE_TARGET: u8 = 10;
pub const VERIFY_EDGE_ARITY: u8 = 11;
pub const VERIFY_EDGE_TYPE: u8 = 12;
pub const VERIFY_BRANCH_COND: u8 = 13;
pub const VERIFY_CYCLE: u8 = 14;
pub const VERIFY_DOM_CERTIFICATE: u8 = 15;

/// Message of a `verify_code` error code.
pub fn verify_message(e: u8) -> &'static str {
    match e {
        VERIFY_NO_BLOCKS => "function has no blocks",
        VERIFY_BLOCK_ID => "block id does not match its index",
        VERIFY_ENTRY_ARITY => "entry block parameters differ from function arity",
        VERIFY_ENTRY_TYPE => "entry parameter type mismatch",
        VERIFY_DEF_TWICE => "value out of range or defined twice",
        VERIFY_UNDEFINED => "use of undefined value",
        VERIFY_USE_BEFORE_DEF => "use before definition",
        VERIFY_NOT_DOMINATED => "use not dominated by definition",
        VERIFY_EXC_EDGE_PARAMS => "exceptional/failure edge targets a block with parameters",
        VERIFY_EDGE_TARGET => "edge to nonexistent block",
        VERIFY_EDGE_ARITY => "edge argument count differs from target block parameters",
        VERIFY_EDGE_TYPE => "edge argument type differs from block parameter type",
        VERIFY_BRANCH_COND => "branch condition is not Bool",
        VERIFY_DOM_CERTIFICATE => "invalid dominator certificate",
        _ => "CFG cycle without RedsCheck",
    }
}

fn check_edge_args(f: &SsaFunction, target: BlockId, args: &[ValId]) -> u8 {
    if target.0 as usize >= f.blocks.len() {
        return VERIFY_EDGE_TARGET;
    }
    check_args_types(&f.val_types, &f.blocks[target.0 as usize].params, args)
}

/// Edge arguments match the target block's parameters in number and type.
pub(crate) fn check_args_types(val_types: &[ValType], params: &[ValId], args: &[ValId]) -> u8 {
    if params.len() != args.len() {
        return VERIFY_EDGE_ARITY;
    }
    let mut e = VERIFY_OK;
    let mut k = 0;
    while k < args.len() {
        let a = args[k].0 as usize;
        let p = params[k].0 as usize;
        if a >= val_types.len() || p >= val_types.len() || !same_type(val_types[a], val_types[p]) {
            e = VERIFY_EDGE_TYPE;
        }
        k += 1;
    }
    e
}

fn check_switch_edges(f: &SsaFunction, cases: &[SwitchCase]) -> u8 {
    let mut e = VERIFY_OK;
    let mut k = 0;
    while k < cases.len() {
        if e == VERIFY_OK {
            e = check_edge_args(f, cases[k].target, &cases[k].args);
        }
        k += 1;
    }
    e
}

fn check_term_edges(f: &SsaFunction, t: &SsaTerm) -> u8 {
    match t {
        SsaTerm::Jump { target, args } => check_edge_args(f, *target, args),
        SsaTerm::Branch {
            cond,
            then_bb,
            then_args,
            else_bb,
            else_args,
        } => {
            if cond.0 as usize >= f.val_types.len()
                || !same_type(f.val_types[cond.0 as usize], ValType::Bool)
            {
                return VERIFY_BRANCH_COND;
            }
            let e = check_edge_args(f, *then_bb, then_args);
            if e != VERIFY_OK {
                return e;
            }
            check_edge_args(f, *else_bb, else_args)
        }
        SsaTerm::Switch {
            cases,
            default,
            default_args,
            ..
        } => {
            let e = check_switch_edges(f, cases);
            if e != VERIFY_OK {
                return e;
            }
            check_edge_args(f, *default, default_args)
        }
        _ => VERIFY_OK,
    }
}

/// Index of the first *charging* `RedsCheck` (`cost > 0`) of a block; `instrs.len()` when
/// there is none.
pub fn first_charge(blk: &SsaBlock) -> usize {
    let n = blk.instrs.len();
    let mut found = n;
    let mut k = 0;
    while k < n {
        if found == n {
            if let SsaInstr::RedsCheck { cost } = blk.instrs[k] {
                if cost > 0 {
                    found = k;
                }
            }
        }
        k += 1;
    }
    found
}

/// Uncharged edges of block `b`, appended to `out` as targets: an edge leaving the block at
/// exit index `x` (instruction `k` for a mid-block edge, `instrs.len()` for a terminator
/// edge) is *charged* when a charging `RedsCheck` executes before it (`first_charge < x`).
fn uncharged_succs(b: &SsaBlock, out: &mut Vec<u32>) {
    let first = first_charge(b);
    let mut k = 0;
    while k < b.instrs.len() {
        if first >= k {
            if let Some(t) = instr_edge(&b.instrs[k]) {
                out.push(t.0);
            }
        }
        k += 1;
    }
    if first >= b.instrs.len() {
        let mut ts = Vec::new();
        term_succs(&b.term, &mut ts);
        k = 0;
        while k < ts.len() {
            out.push(ts[k].0 .0);
            k += 1;
        }
    }
}

/// Every CFG cycle must execute a `RedsCheck` with `cost > 0`: the graph of uncharged edges
/// must be acyclic. Kahn's algorithm computes a topological position `pos[b]` of every block;
/// the result is then re-checked edge by edge (every uncharged edge goes strictly forward in
/// `pos`), which is the certificate `BeamcProofs.Ssa.Reductions` turns into a ranking.
fn check_reductions(f: &SsaFunction) -> u8 {
    let n = f.blocks.len();
    let mut indeg: Vec<u32> = Vec::new();
    indeg.resize(n, 0);
    let mut succs: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut b = 0;
    while b < n {
        let mut s = Vec::new();
        uncharged_succs(&f.blocks[b], &mut s);
        let mut k = 0;
        while k < s.len() {
            let t = s[k] as usize;
            if t < n {
                indeg[t] += 1;
            }
            k += 1;
        }
        succs.push(s);
        b += 1;
    }
    // Kahn's algorithm on the uncharged-edge graph.
    let mut queue: Vec<u32> = Vec::new();
    let mut pos: Vec<u32> = Vec::new();
    pos.resize(n, NONE);
    b = 0;
    while b < n {
        if indeg[b] == 0 {
            pos[b] = queue.len() as u32;
            queue.push(b as u32);
        }
        b += 1;
    }
    let mut qi = 0;
    while qi < queue.len() {
        let v = queue[qi] as usize;
        qi += 1;
        let mut k = 0;
        while k < succs[v].len() {
            let t = succs[v][k] as usize;
            if t < n {
                indeg[t] -= 1;
                if indeg[t] == 0 {
                    pos[t] = queue.len() as u32;
                    queue.push(t as u32);
                }
            }
            k += 1;
        }
    }
    check_positions(f, &pos)
}

/// Certificate check of `check_reductions` (what `BeamcProofs.Ssa.VerifyReds` relies on):
/// every block has a position and every uncharged edge `b -> t` to an existing block goes
/// strictly forward, `pos[b] < pos[t]`. The uncharged edges are recomputed from the blocks so
/// that the check depends on nothing else computed by Kahn's algorithm.
fn check_positions(f: &SsaFunction, pos: &[u32]) -> u8 {
    let n = f.blocks.len();
    let mut e = VERIFY_OK;
    let mut b = 0;
    while b < n {
        if pos[b] == NONE {
            e = VERIFY_CYCLE;
        }
        let mut s = Vec::new();
        uncharged_succs(&f.blocks[b], &mut s);
        let mut k = 0;
        while k < s.len() {
            let t = s[k] as usize;
            if t < n && pos[b] >= pos[t] {
                e = VERIFY_CYCLE;
            }
            k += 1;
        }
        b += 1;
    }
    e
}

struct Defs {
    node: Vec<u32>,
    pos: Vec<i64>,
}

/// Record the definition of `v` at (`node`, `pos`); `false` if `v` is out of range or
/// already defined.
fn set_def(d: &mut Defs, v: ValId, node: u32, pos: i64) -> bool {
    let vi = v.0 as usize;
    if vi >= d.node.len() || d.node[vi] != NONE {
        return false;
    }
    d.node[vi] = node;
    d.pos[vi] = pos;
    true
}

/// Record the definitions of `vs` at (`node`, `pos`); `false` on the first failure.
fn set_defs(d: &mut Defs, vs: &[ValId], node: u32, pos: i64) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < vs.len() {
        if ok {
            ok = set_def(d, vs[k], node, pos);
        }
        k += 1;
    }
    ok
}

/// Record the definitions of instruction `i` of block `b`.
fn def_instr(f: &SsaFunction, g: &SegGraph, d: &mut Defs, b: usize, i: usize) -> bool {
    let mut defs = Vec::new();
    instr_defs(&f.blocks[b].instrs[i], &mut defs);
    let seg = g.seg_of(b, i);
    // A destination of an edge-carrying instruction only exists in the next segment.
    match instr_edge(&f.blocks[b].instrs[i]) {
        Some(_) => set_defs(d, &defs, g.base[b] + seg + 1, -1),
        None => set_defs(d, &defs, g.base[b] + seg, i as i64),
    }
}

fn def_block(f: &SsaFunction, g: &SegGraph, d: &mut Defs, b: usize) -> bool {
    let mut ok = set_defs(d, &f.blocks[b].params, g.base[b], -1);
    let mut i = 0;
    while i < f.blocks[b].instrs.len() {
        if ok {
            ok = def_instr(f, g, d, b, i);
        }
        i += 1;
    }
    ok
}

/// Definition site of each value: (segment node, position); position -1 = segment start.
/// `None` if a value is out of range or defined twice.
fn collect_defs(f: &SsaFunction, g: &SegGraph) -> Option<Defs> {
    let nv = f.val_types.len();
    let mut d = Defs {
        node: Vec::new(),
        pos: Vec::new(),
    };
    d.node.resize(nv, NONE);
    d.pos.resize(nv, 0);
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() {
        if ok {
            ok = def_block(f, g, &mut d, b);
        }
        b += 1;
    }
    if ok {
        Some(d)
    } else {
        None
    }
}

struct DomInfo {
    def_node: Vec<u32>,
    def_pos: Vec<i64>,
    pre: Vec<u32>,
    post: Vec<u32>,
}

fn check_use(d: &DomInfo, v: ValId, node: u32, pos: i64) -> u8 {
    let vi = v.0 as usize;
    if vi >= d.def_node.len() || d.def_node[vi] == NONE {
        return VERIFY_UNDEFINED;
    }
    let dn = d.def_node[vi];
    if dn == node {
        if d.def_pos[vi] >= pos {
            return VERIFY_USE_BEFORE_DEF;
        }
        return VERIFY_OK;
    }
    let dp = d.pre[dn as usize];
    let dq = d.post[dn as usize];
    let up = d.pre[node as usize];
    let uq = d.post[node as usize];
    if dp == NONE || up == NONE || dp >= up || uq >= dq {
        return VERIFY_NOT_DOMINATED;
    }
    VERIFY_OK
}

fn check_uses(d: &DomInfo, uses: &[ValId], node: u32, pos: i64) -> u8 {
    let mut e = VERIFY_OK;
    let mut u = 0;
    while u < uses.len() {
        if e == VERIFY_OK {
            e = check_use(d, uses[u], node, pos);
        }
        u += 1;
    }
    e
}

/// Uses of instruction `i` of block `b` (at its segment node) and its failure edge.
fn check_instr_uses(f: &SsaFunction, g: &SegGraph, d: &DomInfo, b: usize, i: usize) -> u8 {
    let ins = &f.blocks[b].instrs[i];
    let mut uses = Vec::new();
    instr_uses(ins, &mut uses);
    let node = g.base[b] + g.seg_of(b, i);
    let e = check_uses(d, &uses, node, i as i64);
    if e != VERIFY_OK {
        return e;
    }
    match instr_edge(ins) {
        Some(t) => {
            if t.0 as usize >= f.blocks.len() || !f.blocks[t.0 as usize].params.is_empty() {
                VERIFY_EXC_EDGE_PARAMS
            } else {
                VERIFY_OK
            }
        }
        None => VERIFY_OK,
    }
}

/// Segment node of a block's terminator.
fn term_node(g: &SegGraph, blk: &SsaBlock, b: usize) -> u32 {
    let n = blk.instrs.len();
    if n == 0 {
        return g.base[b];
    }
    match instr_edge(&blk.instrs[n - 1]) {
        Some(_) => g.base[b] + g.seg_of(b, n - 1) + 1,
        None => g.base[b] + g.seg_of(b, n - 1),
    }
}

fn check_block_uses(f: &SsaFunction, g: &SegGraph, d: &DomInfo, b: usize) -> u8 {
    let mut e = VERIFY_OK;
    let mut i = 0;
    while i < f.blocks[b].instrs.len() {
        if e == VERIFY_OK {
            e = check_instr_uses(f, g, d, b, i);
        }
        i += 1;
    }
    if e != VERIFY_OK {
        return e;
    }
    let blk = &f.blocks[b];
    let mut uses = Vec::new();
    term_uses(&blk.term, &mut uses);
    let e = check_uses(d, &uses, term_node(g, blk, b), blk.instrs.len() as i64);
    if e != VERIFY_OK {
        return e;
    }
    check_term_edges(f, &blk.term)
}

/// Block ids are dense and the entry block's parameters are the typed function arguments.
fn check_header(f: &SsaFunction) -> u8 {
    if f.blocks.is_empty() {
        return VERIFY_NO_BLOCKS;
    }
    let mut e = VERIFY_OK;
    let mut b = 0;
    while b < f.blocks.len() {
        if f.blocks[b].id.0 as usize != b {
            e = VERIFY_BLOCK_ID;
        }
        b += 1;
    }
    if e != VERIFY_OK {
        return e;
    }
    let params = &f.blocks[0].params;
    if params.len() != f.arity as usize || f.param_types.len() != f.arity as usize {
        return VERIFY_ENTRY_ARITY;
    }
    check_entry_types(&f.val_types, &f.param_types, params)
}

/// Entry block parameter `k` has type `param_types[k]`.
fn check_entry_types(val_types: &[ValType], param_types: &[ValType], params: &[ValId]) -> u8 {
    let mut e = VERIFY_OK;
    let mut k = 0;
    while k < params.len() {
        let v = params[k].0 as usize;
        if v >= val_types.len() || !same_type(val_types[v], param_types[k]) {
            e = VERIFY_ENTRY_TYPE;
        }
        k += 1;
    }
    e
}

fn check_all_uses(f: &SsaFunction, g: &SegGraph, d: &DomInfo) -> u8 {
    let mut e = VERIFY_OK;
    let mut b = 0;
    while b < f.blocks.len() {
        if e == VERIFY_OK {
            e = check_block_uses(f, g, d, b);
        }
        b += 1;
    }
    e
}

/// The core checker: `VERIFY_OK` or the first violation (see module docs). String-free so
/// that it extracts to Lean (`proofs/BeamcCore/Ssa`).
pub fn verify_code(f: &SsaFunction) -> u8 {
    let e = check_header(f);
    if e != VERIFY_OK {
        return e;
    }
    let g = build_segments(f);
    let defs = match collect_defs(f, &g) {
        Some(d) => d,
        None => return VERIFY_DEF_TWICE,
    };
    let (idom, _rpo) = dominators(&g);
    let (pre, post) = dom_intervals(&idom);
    let d = DomInfo {
        def_node: defs.node,
        def_pos: defs.pos,
        pre,
        post,
    };
    let e = check_all_uses(f, &g, &d);
    if e != VERIFY_OK {
        return e;
    }
    if !check_dom_certificate(&g, &idom, &d.pre, &d.post) {
        return VERIFY_DOM_CERTIFICATE;
    }
    check_reductions(f)
}

/// Verify CoreSSA well-formedness of one function (see module docs).
pub fn verify_function(f: &SsaFunction) -> Result<(), CompileError> {
    let e = verify_code(f);
    if e == VERIFY_OK {
        Ok(())
    } else {
        Err(verr(f, verify_message(e)))
    }
}

// Helpers for the translation validators (`opt_verify`), kept after every extracted item so
// that the extracted call graph and its line-numbered comments stay as they are.
/// The length `build_segments(f).slist` would have, counted without building it (as `u64`, so
/// callers can bound it before the `u32`-indexed graph is built).
pub fn segment_list_len(f: &SsaFunction) -> u64 {
    let nb = f.blocks.len();
    let mut n: u64 = 0;
    let mut b = 0;
    while b < nb {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            if let Some(t) = instr_edge(&blk.instrs[k]) {
                if (t.0 as usize) < nb {
                    n += 1;
                }
                n += 1;
            }
            k += 1;
        }
        let mut ts = Vec::new();
        term_succs(&blk.term, &mut ts);
        k = 0;
        while k < ts.len() {
            if (ts[k].0 .0 as usize) < nb {
                n += 1;
            }
            k += 1;
        }
        b += 1;
    }
    n
}

/// Blocks reachable from the entry over every in-function edge: terminator successors and
/// mid-block edges (failure, overflow, exception handler, receive timeout). Worklist, no recursion.
pub fn reachable_blocks(f: &SsaFunction) -> Vec<bool> {
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(f.blocks.len(), false);
    if f.blocks.is_empty() {
        return seen;
    }
    let mut work: Vec<u32> = Vec::new();
    work.push(0);
    seen[0] = true;
    let mut i = 0;
    while i < work.len() {
        let mut out: Vec<u32> = Vec::new();
        block_succs(&f.blocks[work[i] as usize], &mut out);
        let mut k = 0;
        while k < out.len() {
            let t = out[k] as usize;
            if t < seen.len() && !seen[t] {
                seen[t] = true;
                work.push(out[k]);
            }
            k += 1;
        }
        i += 1;
    }
    seen
}

/// `f` with every block not in `reachable_blocks` emptied (parameters kept, no rows, an
/// `Unreachable` terminator).
pub fn prune_unreachable(f: &SsaFunction) -> SsaFunction {
    let reach = reachable_blocks(f);
    let mut g = f.clone();
    let mut b = 0;
    while b < g.blocks.len() {
        if !reach[b] {
            g.blocks[b].instrs = Vec::new();
            g.blocks[b].term = SsaTerm::Unreachable;
        }
        b += 1;
    }
    g
}

/// `verify_code` over the blocks reachable from the entry only (`prune_unreachable`): a
/// validator's stage input may still hold dead blocks no execution reaches.
pub fn verify_code_reachable(f: &SsaFunction) -> u8 {
    if f.blocks.is_empty() {
        return VERIFY_NO_BLOCKS;
    }
    verify_code(&prune_unreachable(f))
}

/// Availability of values at block entries, for translation validators (`opt_verify::sim`):
/// the segment-graph dominator information `verify_code` computes.
pub struct AvailInfo {
    base: Vec<u32>,
    d: DomInfo,
}

/// `None` if a value is out of range or defined twice (`verify_code` rejects such functions).
pub fn avail_info(f: &SsaFunction) -> Option<AvailInfo> {
    let g = build_segments(f);
    match collect_defs(f, &g) {
        Some(defs) => {
            let (idom, _rpo) = dominators(&g);
            let (pre, post) = dom_intervals(&idom);
            Some(AvailInfo {
                base: g.base,
                d: DomInfo {
                    def_node: defs.node,
                    def_pos: defs.pos,
                    pre,
                    post,
                },
            })
        }
        None => None,
    }
}

/// Is `v` defined on every path from the entry to the start of block `b`, before `b`'s own
/// parameters are bound? (A parameter of `b` itself is not; callers treat those apart.)
pub fn avail_at_entry(a: &AvailInfo, v: ValId, b: usize) -> bool {
    b < a.base.len() && check_use(&a.d, v, a.base[b], -1) == VERIFY_OK
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssa::{CallConv, FuncId};
    use alloc::vec;

    fn blk(id: u32, params: Vec<u32>, instrs: Vec<SsaInstr>, term: SsaTerm) -> SsaBlock {
        SsaBlock {
            id: BlockId(id),
            params: params.into_iter().map(ValId).collect(),
            instrs,
            term,
        }
    }

    fn func(nvals: usize, blocks: Vec<SsaBlock>) -> SsaFunction {
        SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks,
            val_types: vec![ValType::Term; nvals],
        }
    }

    fn call(dst: u32, exc: Option<u32>) -> SsaInstr {
        SsaInstr::CallBif {
            dst: ValId(dst),
            mod_atom: 0,
            fun_atom: 0,
            args: vec![ValId(0)],
            exc: exc.map(BlockId),
        }
    }

    /// `b0 -> b1`, `b1` loops to itself through its terminator; `b1` runs `instrs`.
    fn self_loop(instrs: Vec<SsaInstr>) -> SsaFunction {
        func(
            1,
            vec![
                blk(
                    0,
                    vec![0],
                    vec![SsaInstr::RedsCheck { cost: 1 }],
                    SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![],
                    },
                ),
                blk(
                    1,
                    vec![],
                    instrs,
                    SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![],
                    },
                ),
            ],
        )
    }

    #[test]
    fn cycle_needs_a_charging_reds_check() {
        assert_eq!(verify_code(&self_loop(vec![])), VERIFY_CYCLE);
        assert_eq!(
            verify_code(&self_loop(vec![SsaInstr::RedsCheck { cost: 1 }])),
            VERIFY_OK
        );
        // `RedsCheck { cost: 0 }` consumes no reductions: the loop could run forever.
        assert_eq!(
            verify_code(&self_loop(vec![SsaInstr::RedsCheck { cost: 0 }])),
            VERIFY_CYCLE
        );
    }

    #[test]
    fn mid_block_edge_before_the_reds_check_is_uncharged() {
        // `b1: x1 = call(x0) [exc -> b1]; RedsCheck; return x1`: the exception edge leaves
        // `b1` before its `RedsCheck`, so `b1 -exc-> b1` is a cycle that never charges.
        let f = |instrs: Vec<SsaInstr>| {
            func(
                2,
                vec![
                    blk(
                        0,
                        vec![0],
                        vec![SsaInstr::RedsCheck { cost: 1 }],
                        SsaTerm::Jump {
                            target: BlockId(1),
                            args: vec![],
                        },
                    ),
                    blk(1, vec![], instrs, SsaTerm::Return(vec![ValId(1)])),
                ],
            )
        };
        let late = f(vec![call(1, Some(1)), SsaInstr::RedsCheck { cost: 1 }]);
        assert_eq!(verify_code(&late), VERIFY_CYCLE);
        let early = f(vec![SsaInstr::RedsCheck { cost: 1 }, call(1, Some(1))]);
        assert_eq!(verify_code(&early), VERIFY_OK);
        assert!(verify_function(&late).is_err());
        verify_function(&early).unwrap();
    }

    #[test]
    fn dominance_certificate_checks_tree_events_and_reachable_edges() {
        // Segment 2 is reachable both directly and through 1. Segment 3 is dead.
        let graph = SegGraph {
            base: vec![],
            ibase: vec![],
            seg: vec![],
            sstart: vec![0, 2, 3, 3, 4],
            slist: vec![1, 2, 2, 2],
            pstart: vec![0, 0, 1, 4, 4],
            plist: vec![0, 0, 1, 3],
        };
        assert!(check_dom_certificate(
            &graph,
            &[0, 0, 0, NONE],
            &[0, 1, 3, NONE],
            &[5, 2, 4, NONE],
        ));
        assert!(!check_dom_certificate(
            &graph,
            &[0, 0, 1, NONE],
            &[0, 1, 2, NONE],
            &[5, 4, 3, NONE],
        ));
        assert!(!check_dom_certificate(
            &graph,
            &[0, 0, 1, NONE],
            &[0, 1, 2, NONE],
            &[5, 3, 4, NONE],
        ));
    }

    #[test]
    fn messages_match_codes() {
        assert_eq!(verify_message(VERIFY_CYCLE), "CFG cycle without RedsCheck");
        assert_eq!(verify_message(VERIFY_NO_BLOCKS), "function has no blocks");
        let empty = func(0, vec![]);
        assert_eq!(verify_code(&empty), VERIFY_NO_BLOCKS);
    }
}
