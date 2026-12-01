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

use super::{BlockId, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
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

/// Remove blocks unreachable from block 0, renumber, and insert `RedsCheck { cost: 1 }` at
/// the start of every DFS back-edge target that does not already begin with one.
pub fn compact_and_mark_loops(blocks: Vec<SsaBlock>) -> Result<Vec<SsaBlock>, CompileError> {
    let n = blocks.len();
    if n == 0 {
        return Err(CompileError::new(
            "ssa_verify",
            String::from("function has no blocks"),
        ));
    }
    // Reachability.
    let mut map: Vec<u32> = Vec::new();
    map.resize(n, NONE);
    let mut order: Vec<u32> = Vec::new();
    map[0] = 0;
    order.push(0);
    let mut wi = 0;
    while wi < order.len() {
        let b = order[wi] as usize;
        wi += 1;
        if b >= n {
            return Err(CompileError::new(
                "ssa_verify",
                String::from("edge to nonexistent block"),
            ));
        }
        let mut s = Vec::new();
        block_succs(&blocks[b], &mut s);
        let mut bad = false;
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
        if bad {
            return Err(CompileError::new(
                "ssa_verify",
                String::from("edge to nonexistent block"),
            ));
        }
    }
    // Keep original relative order for readability: renumber reachable blocks by index.
    let mut new_id: Vec<u32> = Vec::new();
    new_id.resize(n, NONE);
    let mut next = 0;
    let mut i = 0;
    while i < n {
        if map[i] != NONE {
            new_id[i] = next;
            next += 1;
        }
        i += 1;
    }
    let mut out: Vec<SsaBlock> = Vec::with_capacity(next as usize);
    let mut src = blocks;
    i = 0;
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
        let starts_with_check =
            !out[i].instrs.is_empty() && matches!(out[i].instrs[0], SsaInstr::RedsCheck { .. });
        if header[i] && !starts_with_check {
            let mut v = Vec::with_capacity(out[i].instrs.len() + 1);
            v.push(SsaInstr::RedsCheck { cost: 1 });
            let old = core::mem::take(&mut out[i].instrs);
            v.extend(old);
            out[i].instrs = v;
        }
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

fn check_edge_args(f: &SsaFunction, target: BlockId, args: &[ValId]) -> Result<(), CompileError> {
    if target.0 as usize >= f.blocks.len() {
        return Err(verr(f, "edge to nonexistent block"));
    }
    let tb = &f.blocks[target.0 as usize];
    if tb.params.len() != args.len() {
        return Err(verr(
            f,
            "edge argument count differs from target block parameters",
        ));
    }
    // No `return` inside the loop (Aeneas): a mismatch stops it.
    let mut bad = false;
    let mut k = 0;
    while !bad && k < args.len() {
        let a = args[k].0 as usize;
        let p = tb.params[k].0 as usize;
        if a >= f.val_types.len()
            || p >= f.val_types.len()
            || !same_type(f.val_types[a], f.val_types[p])
        {
            bad = true;
        } else {
            k += 1;
        }
    }
    if bad {
        return Err(verr(
            f,
            "edge argument type differs from block parameter type",
        ));
    }
    Ok(())
}

fn check_term_edges(f: &SsaFunction, t: &SsaTerm) -> Result<(), CompileError> {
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
                return Err(verr(f, "branch condition is not Bool"));
            }
            check_edge_args(f, *then_bb, then_args)?;
            check_edge_args(f, *else_bb, else_args)
        }
        SsaTerm::Switch {
            cases,
            default,
            default_args,
            ..
        } => {
            let mut err: Option<CompileError> = None;
            let mut k = 0;
            while k < cases.len() {
                match check_edge_args(f, cases[k].target, &cases[k].args) {
                    Ok(()) => k += 1,
                    Err(e) => {
                        err = Some(e);
                        k = cases.len();
                    }
                }
            }
            if let Some(e) = err {
                return Err(e);
            }
            check_edge_args(f, *default, default_args)
        }
        _ => Ok(()),
    }
}

/// Every cycle must contain a block with `RedsCheck`: the graph restricted to blocks without
/// one must be acyclic.
fn check_reductions(f: &SsaFunction) -> Result<(), CompileError> {
    let n = f.blocks.len();
    let mut has_check: Vec<bool> = Vec::new();
    has_check.resize(n, false);
    let mut indeg: Vec<u32> = Vec::new();
    indeg.resize(n, 0);
    let mut succs: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut b = 0;
    while b < n {
        let mut k = 0;
        while k < f.blocks[b].instrs.len() {
            if let SsaInstr::RedsCheck { .. } = f.blocks[b].instrs[k] {
                has_check[b] = true;
            }
            k += 1;
        }
        let mut s = Vec::new();
        block_succs(&f.blocks[b], &mut s);
        succs.push(s);
        b += 1;
    }
    b = 0;
    while b < n {
        if !has_check[b] {
            let mut k = 0;
            while k < succs[b].len() {
                let t = succs[b][k] as usize;
                if t < n && !has_check[t] {
                    indeg[t] += 1;
                }
                k += 1;
            }
        }
        b += 1;
    }
    // Kahn's algorithm on the restricted graph.
    let mut queue: Vec<u32> = Vec::new();
    let mut remaining = 0;
    b = 0;
    while b < n {
        if !has_check[b] {
            remaining += 1;
            if indeg[b] == 0 {
                queue.push(b as u32);
            }
        }
        b += 1;
    }
    let mut qi = 0;
    while qi < queue.len() {
        let v = queue[qi] as usize;
        qi += 1;
        remaining -= 1;
        let mut k = 0;
        while k < succs[v].len() {
            let t = succs[v][k] as usize;
            if t < n && !has_check[t] {
                indeg[t] -= 1;
                if indeg[t] == 0 {
                    queue.push(t as u32);
                }
            }
            k += 1;
        }
    }
    if remaining != 0 {
        return Err(verr(f, "CFG cycle without RedsCheck"));
    }
    Ok(())
}

struct Defs {
    node: Vec<u32>,
    pos: Vec<i64>,
}

fn set_def(
    f: &SsaFunction,
    d: &mut Defs,
    v: ValId,
    node: u32,
    pos: i64,
) -> Result<(), CompileError> {
    let vi = v.0 as usize;
    if vi >= d.node.len() || d.node[vi] != NONE {
        return Err(verr(f, "value out of range or defined twice"));
    }
    d.node[vi] = node;
    d.pos[vi] = pos;
    Ok(())
}

/// Record the definitions of instruction `i` of block `b`.
fn def_instr(
    f: &SsaFunction,
    g: &SegGraph,
    d: &mut Defs,
    b: usize,
    i: usize,
) -> Result<(), CompileError> {
    let mut defs = Vec::new();
    instr_defs(&f.blocks[b].instrs[i], &mut defs);
    let has_edge = instr_edge(&f.blocks[b].instrs[i]).is_some();
    let seg = g.seg_of(b, i);
    // A destination of an edge-carrying instruction only exists in the next segment.
    let (node, pos) = if has_edge {
        (g.base[b] + seg + 1, -1)
    } else {
        (g.base[b] + seg, i as i64)
    };
    let mut err: Option<CompileError> = None;
    let mut k = 0;
    while k < defs.len() {
        match set_def(f, d, defs[k], node, pos) {
            Ok(()) => k += 1,
            Err(e) => {
                err = Some(e);
                k = defs.len();
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn def_block(f: &SsaFunction, g: &SegGraph, d: &mut Defs, b: usize) -> Result<(), CompileError> {
    let mut err: Option<CompileError> = None;
    let np = f.blocks[b].params.len();
    let mut k = 0;
    while k < np {
        match set_def(f, d, f.blocks[b].params[k], g.base[b], -1) {
            Ok(()) => k += 1,
            Err(e) => {
                err = Some(e);
                k = np;
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    let ni = f.blocks[b].instrs.len();
    let mut i = 0;
    while i < ni {
        match def_instr(f, g, d, b, i) {
            Ok(()) => i += 1,
            Err(e) => {
                err = Some(e);
                i = ni;
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Definition site of each value: (segment node, position); position -1 = segment start.
fn collect_defs(f: &SsaFunction, g: &SegGraph) -> Result<(Vec<u32>, Vec<i64>), CompileError> {
    let nv = f.val_types.len();
    let mut d = Defs {
        node: Vec::new(),
        pos: Vec::new(),
    };
    d.node.resize(nv, NONE);
    d.pos.resize(nv, 0);
    let mut err: Option<CompileError> = None;
    let mut b = 0;
    while b < f.blocks.len() {
        match def_block(f, g, &mut d, b) {
            Ok(()) => b += 1,
            Err(e) => {
                err = Some(e);
                b = f.blocks.len();
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok((d.node, d.pos)),
    }
}

struct DomInfo {
    def_node: Vec<u32>,
    def_pos: Vec<i64>,
    pre: Vec<u32>,
    post: Vec<u32>,
}

fn check_use(
    f: &SsaFunction,
    d: &DomInfo,
    v: ValId,
    node: u32,
    pos: i64,
) -> Result<(), CompileError> {
    let vi = v.0 as usize;
    if vi >= d.def_node.len() || d.def_node[vi] == NONE {
        return Err(verr(f, "use of undefined value"));
    }
    let dn = d.def_node[vi];
    if dn == node {
        if d.def_pos[vi] >= pos {
            return Err(verr(f, "use before definition"));
        }
        return Ok(());
    }
    let (dp, dq) = (d.pre[dn as usize], d.post[dn as usize]);
    let (up, uq) = (d.pre[node as usize], d.post[node as usize]);
    if dp == NONE || up == NONE || !(dp < up && uq < dq) {
        return Err(verr(f, "use not dominated by definition"));
    }
    Ok(())
}

fn check_uses(
    f: &SsaFunction,
    d: &DomInfo,
    uses: &[ValId],
    node: u32,
    pos: i64,
) -> Result<(), CompileError> {
    let mut err: Option<CompileError> = None;
    let mut u = 0;
    while u < uses.len() {
        match check_use(f, d, uses[u], node, pos) {
            Ok(()) => u += 1,
            Err(e) => {
                err = Some(e);
                u = uses.len();
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Uses and exceptional/failure edge of instruction `i` of block `b`.
fn check_instr_uses(
    f: &SsaFunction,
    g: &SegGraph,
    d: &DomInfo,
    b: usize,
    i: usize,
) -> Result<(), CompileError> {
    let mut uses = Vec::new();
    instr_uses(&f.blocks[b].instrs[i], &mut uses);
    let node = g.base[b] + g.seg_of(b, i);
    check_uses(f, d, &uses, node, i as i64)?;
    if let Some(t) = instr_edge(&f.blocks[b].instrs[i]) {
        if t.0 as usize >= f.blocks.len() || !f.blocks[t.0 as usize].params.is_empty() {
            return Err(verr(
                f,
                "exceptional/failure edge targets a block with parameters",
            ));
        }
    }
    Ok(())
}

fn check_block_uses(
    f: &SsaFunction,
    g: &SegGraph,
    d: &DomInfo,
    b: usize,
) -> Result<(), CompileError> {
    let blk = &f.blocks[b];
    let mut err: Option<CompileError> = None;
    let mut i = 0;
    while i < blk.instrs.len() {
        match check_instr_uses(f, g, d, b, i) {
            Ok(()) => i += 1,
            Err(e) => {
                err = Some(e);
                i = blk.instrs.len();
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    let mut uses = Vec::new();
    term_uses(&blk.term, &mut uses);
    let last = g.base[b]
        + if blk.instrs.is_empty() {
            0
        } else {
            g.seg_of(b, blk.instrs.len() - 1)
                + if instr_edge(&blk.instrs[blk.instrs.len() - 1]).is_some() {
                    1
                } else {
                    0
                }
        };
    check_uses(f, d, &uses, last, blk.instrs.len() as i64)?;
    check_term_edges(f, &blk.term)
}

/// Verify CoreSSA well-formedness of one function (see module docs).
pub fn verify_function(f: &SsaFunction) -> Result<(), CompileError> {
    if f.blocks.is_empty() {
        return Err(verr(f, "function has no blocks"));
    }
    let mut bad = false;
    let mut b = 0;
    while !bad && b < f.blocks.len() {
        if f.blocks[b].id.0 as usize != b {
            bad = true;
        } else {
            b += 1;
        }
    }
    if bad {
        return Err(verr(f, "block id does not match its index"));
    }
    let entry = &f.blocks[0];
    if entry.params.len() != f.arity as usize || f.param_types.len() != f.arity as usize {
        return Err(verr(f, "entry block parameters differ from function arity"));
    }
    let mut k = 0;
    while !bad && k < entry.params.len() {
        let v = entry.params[k].0 as usize;
        if v >= f.val_types.len() || !same_type(f.val_types[v], f.param_types[k]) {
            bad = true;
        } else {
            k += 1;
        }
    }
    if bad {
        return Err(verr(f, "entry parameter type mismatch"));
    }
    let g = build_segments(f);
    let (def_node, def_pos) = collect_defs(f, &g)?;
    let (idom, _rpo) = dominators(&g);
    let (pre, post) = dom_intervals(&idom);
    let d = DomInfo {
        def_node,
        def_pos,
        pre,
        post,
    };
    let mut err: Option<CompileError> = None;
    b = 0;
    while b < f.blocks.len() {
        match check_block_uses(f, &g, &d, b) {
            Ok(()) => b += 1,
            Err(e) => {
                err = Some(e);
                b = f.blocks.len();
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    check_reductions(f)
}
