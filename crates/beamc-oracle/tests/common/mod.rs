//! Test-only helpers: an SSA builder and a *reference evaluator* of CoreSSA semantics
//! used as a differential oracle ("optimized program == input program on every input").
//! This is test scaffolding, never linked into `beamc-core`, `beamc-driver` or `beamrt`.
#![allow(dead_code)]

use std::cell::Cell;
use std::rc::Rc;

use beamc_core::abi::{ATOM_BADARITH, ATOM_FALSE, ATOM_TRUE, EXC_ERROR};
use beamc_core::ssa::*;

pub const FIX_MIN: i128 = -(1i128 << 59);
pub const FIX_MAX: i128 = (1i128 << 59) - 1;

// ---------------------------------------------------------------------------------
// Builder

pub struct Fb {
    pub f: SsaFunction,
}

impl Fb {
    pub fn new(id: u32, fun_atom: u32, params: &[ValType], rets: &[ValType]) -> (Fb, Vec<ValId>) {
        let mut fb = Fb {
            f: SsaFunction {
                id: FuncId(id),
                mod_atom: 0,
                fun_atom,
                arity: params.len() as u16,
                conv: CallConv::Boxed,
                param_types: params.to_vec(),
                ret_types: rets.to_vec(),
                blocks: Vec::new(),
                val_types: Vec::new(),
            },
        };
        let (_, ps) = fb.block(params);
        (fb, ps)
    }

    pub fn val(&mut self, t: ValType) -> ValId {
        self.f.val_types.push(t);
        ValId(self.f.val_types.len() as u32 - 1)
    }

    pub fn block(&mut self, params: &[ValType]) -> (BlockId, Vec<ValId>) {
        let ps: Vec<ValId> = params.iter().map(|t| self.val(*t)).collect();
        let id = BlockId(self.f.blocks.len() as u32);
        self.f.blocks.push(SsaBlock { id, params: ps.clone(), instrs: Vec::new(), term: SsaTerm::Unreachable });
        (id, ps)
    }

    pub fn push(&mut self, b: BlockId, i: SsaInstr) {
        self.f.blocks[b.0 as usize].instrs.push(i);
    }

    pub fn term(&mut self, b: BlockId, t: SsaTerm) {
        self.f.blocks[b.0 as usize].term = t;
    }

    pub fn small(&mut self, b: BlockId, v: i64) -> ValId {
        let d = self.val(ValType::Term);
        self.push(b, SsaInstr::ConstSmall { dst: d, val: v });
        d
    }

    pub fn atom(&mut self, b: BlockId, a: u32) -> ValId {
        let d = self.val(ValType::Term);
        self.push(b, SsaInstr::ConstAtom { dst: d, atom_id: a });
        d
    }

    pub fn add(&mut self, b: BlockId, l: ValId, r: ValId) -> ValId {
        let d = self.val(ValType::Term);
        self.push(b, SsaInstr::Add { dst: d, lhs: l, rhs: r, overflow: None });
        d
    }

    pub fn sub(&mut self, b: BlockId, l: ValId, r: ValId) -> ValId {
        let d = self.val(ValType::Term);
        self.push(b, SsaInstr::Sub { dst: d, lhs: l, rhs: r, overflow: None });
        d
    }

    pub fn mul(&mut self, b: BlockId, l: ValId, r: ValId) -> ValId {
        let d = self.val(ValType::Term);
        self.push(b, SsaInstr::Mul { dst: d, lhs: l, rhs: r, overflow: None });
        d
    }

    pub fn lt(&mut self, b: BlockId, l: ValId, r: ValId) -> ValId {
        let d = self.val(ValType::Bool);
        self.push(b, SsaInstr::CmpLt { dst: d, lhs: l, rhs: r });
        d
    }

    pub fn eq(&mut self, b: BlockId, l: ValId, r: ValId) -> ValId {
        let d = self.val(ValType::Bool);
        self.push(b, SsaInstr::CmpEq { dst: d, lhs: l, rhs: r });
        d
    }

    pub fn tuple(&mut self, b: BlockId, es: &[ValId]) -> ValId {
        let d = self.val(ValType::Term);
        self.push(b, SsaInstr::MakeTuple { dst: d, elems: es.to_vec(), stack_alloc: false });
        d
    }

    pub fn get(&mut self, b: BlockId, t: ValId, i: u32) -> ValId {
        let d = self.val(ValType::Term);
        self.push(b, SsaInstr::TupleGet { dst: d, tuple: t, idx: i });
        d
    }

    pub fn call(&mut self, b: BlockId, callee: u32, args: &[ValId]) -> ValId {
        let d = self.val(ValType::Term);
        self.push(b, SsaInstr::CallDirect { dsts: vec![d], callee: FuncId(callee), args: args.to_vec(), exc: None });
        d
    }

    pub fn finish(self) -> SsaFunction {
        self.f
    }
}

pub fn program(functions: Vec<SsaFunction>, exports: &[u32]) -> SsaProgram {
    // An export's arity is its function's parameter count (`wf`).
    let exports = exports
        .iter()
        .map(|&f| (0, f, functions[f as usize].param_types.len() as u32, FuncId(f)))
        .collect();
    SsaProgram {
        atom_table: (0..64).map(|i| format!("a{i}")).collect(),
        functions,
        exports,
        ..Default::default()
    }
}

// ---------------------------------------------------------------------------------
// Reference evaluator

#[derive(Debug)]
pub struct TupleObj {
    pub elems: Vec<Term>,
    pub stack: bool,
    pub moved: Cell<bool>,
}

#[derive(Debug, Clone)]
pub enum Term {
    Int(i128),
    Atom(u32),
    Nil,
    Float(u64),
    Pid(u64),
    Tuple(Rc<TupleObj>),
    Cons(Rc<(Term, Term)>),
}

impl PartialEq for Term {
    fn eq(&self, o: &Term) -> bool {
        match (self, o) {
            (Term::Int(a), Term::Int(b)) => a == b,
            (Term::Atom(a), Term::Atom(b)) => a == b,
            (Term::Nil, Term::Nil) => true,
            (Term::Float(a), Term::Float(b)) => a == b,
            (Term::Pid(a), Term::Pid(b)) => a == b,
            (Term::Tuple(a), Term::Tuple(b)) => a.elems == b.elems,
            (Term::Cons(a), Term::Cons(b)) => a.0 == b.0 && a.1 == b.1,
            _ => false,
        }
    }
}

fn rank(t: &Term) -> u8 {
    match t {
        Term::Int(_) | Term::Float(_) => 0,
        Term::Atom(_) => 1,
        Term::Pid(_) => 5,
        Term::Tuple(_) => 6,
        Term::Nil => 8,
        Term::Cons(_) => 9,
    }
}

fn term_lt(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Int(x), Term::Int(y)) => x < y,
        (Term::Atom(x), Term::Atom(y)) => x < y,
        (Term::Pid(x), Term::Pid(y)) => x < y,
        (Term::Tuple(x), Term::Tuple(y)) => {
            if x.elems.len() != y.elems.len() {
                return x.elems.len() < y.elems.len();
            }
            for (p, q) in x.elems.iter().zip(&y.elems) {
                if p != q {
                    return term_lt(p, q);
                }
            }
            false
        }
        _ => rank(a) < rank(b),
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Val {
    T(Term),
    I(i64),
    F(u64),
    B(bool),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Outcome {
    Ok(Vec<Term>),
    Exc(u64, Term),
    Ub(String),
    Fuel,
}

pub enum Stop {
    Exc(u64, Term),
    Ub(String),
    Fuel,
}

pub struct Eval<'a> {
    pub p: &'a SsaProgram,
    pub fuel: u64,
    pub outbox: Vec<(Term, Term)>,
    pub reds: u64,
    pub escape_violations: u32,
    pub move_violations: u32,
    pub depth: u32,
    pub calls: u64,
    pub allocs: u64,
    pub boxes: u64,
    pub instrs: u64,
}

fn small(n: i128) -> bool {
    (FIX_MIN..=FIX_MAX).contains(&n)
}

fn atom_name(p: &SsaProgram, a: u32) -> &str {
    p.atom_table.get(a as usize).map(|s| s.as_str()).unwrap_or("?")
}

impl<'a> Eval<'a> {
    pub fn new(p: &'a SsaProgram) -> Self {
        Eval {
            p,
            fuel: 2_000_000,
            outbox: Vec::new(),
            reds: 0,
            escape_violations: 0,
            move_violations: 0,
            depth: 0,
            calls: 0,
            allocs: 0,
            boxes: 0,
            instrs: 0,
        }
    }

    fn touch(&mut self, t: &Term) {
        if let Term::Tuple(o) = t {
            if o.moved.get() {
                self.move_violations += 1;
            }
        }
    }

    /// A stack-allocated tuple flowing anywhere that outlives / leaves the frame.
    fn escape_check(&mut self, t: &Term) {
        if let Term::Tuple(o) = t {
            if o.stack {
                self.escape_violations += 1;
            }
        }
    }

    fn mark_moved(&mut self, t: &Term) {
        match t {
            Term::Tuple(o) => {
                o.moved.set(true);
                for e in &o.elems {
                    self.mark_moved(e);
                }
            }
            Term::Cons(c) => {
                self.mark_moved(&c.0);
                self.mark_moved(&c.1);
            }
            _ => {}
        }
    }

    pub fn run(&mut self, f: FuncId, args: Vec<Term>) -> Outcome {
        let a = args.into_iter().map(Val::T).collect();
        match self.call(f, a) {
            Ok(vs) => Outcome::Ok(
                vs.into_iter()
                    .map(|v| match v {
                        Val::T(t) => t,
                        Val::I(i) => Term::Int(i as i128),
                        Val::F(b) => Term::Float(b),
                        Val::B(b) => Term::Atom(if b { ATOM_TRUE } else { ATOM_FALSE }),
                    })
                    .collect(),
            ),
            Err(Stop::Exc(c, r)) => Outcome::Exc(c, r),
            Err(Stop::Ub(s)) => Outcome::Ub(s),
            Err(Stop::Fuel) => Outcome::Fuel,
        }
    }

    fn badarith(&self) -> Stop {
        Stop::Exc(EXC_ERROR, Term::Atom(ATOM_BADARITH))
    }

    pub fn call(&mut self, fid: FuncId, args: Vec<Val>) -> Result<Vec<Val>, Stop> {
        self.calls += 1;
        self.depth += 1;
        if self.depth > 20_000 {
            self.depth -= 1;
            return Err(Stop::Ub("stack overflow".into()));
        }
        let r = self.exec(fid, args);
        self.depth -= 1;
        r
    }

    fn exec(&mut self, fid: FuncId, args: Vec<Val>) -> Result<Vec<Val>, Stop> {
        let p = self.p;
        let f = &p.functions[fid.0 as usize];
        let mut vals: Vec<Option<Val>> = vec![None; f.val_types.len()];
        macro_rules! get {
            ($v:expr) => {
                match vals[$v.0 as usize].clone() {
                    Some(x) => x,
                    None => return Err(Stop::Ub(format!("undefined value v{}", $v.0))),
                }
            };
        }
        macro_rules! term {
            ($v:expr) => {
                match get!($v) {
                    Val::T(t) => {
                        self.touch(&t);
                        t
                    }
                    other => return Err(Stop::Ub(format!("expected term, got {other:?}"))),
                }
            };
        }
        let mut b = 0usize;
        let mut incoming = args;
        loop {
            let blk = &f.blocks[b];
            if blk.params.len() != incoming.len() {
                return Err(Stop::Ub("block arity".into()));
            }
            for (k, pv) in blk.params.iter().enumerate() {
                vals[pv.0 as usize] = Some(incoming[k].clone());
            }
            let mut next: Option<(usize, Vec<Val>)> = None;
            for ins in &blk.instrs {
                if self.fuel == 0 {
                    return Err(Stop::Fuel);
                }
                self.fuel -= 1;
                self.instrs += 1;
                let ty = |v: &ValId| f.val_types[v.0 as usize];
                match ins {
                    SsaInstr::ConstSmall { dst, val } => {
                        vals[dst.0 as usize] =
                            Some(if ty(dst) == ValType::I64 { Val::I(*val) } else { Val::T(Term::Int(*val as i128)) })
                    }
                    SsaInstr::ConstAtom { dst, atom_id } => vals[dst.0 as usize] = Some(Val::T(Term::Atom(*atom_id))),
                    SsaInstr::ConstNil { dst } => vals[dst.0 as usize] = Some(Val::T(Term::Nil)),
                    SsaInstr::ConstFloatBits { dst, bits } => {
                        vals[dst.0 as usize] =
                            Some(if ty(dst) == ValType::F64 { Val::F(*bits) } else { Val::T(Term::Float(*bits)) })
                    }
                    SsaInstr::BoxI64 { dst, src } => {
                        self.boxes += 1;
                        let x = match get!(src) {
                            Val::I(i) => i,
                            _ => return Err(Stop::Ub("box of non-i64".into())),
                        };
                        vals[dst.0 as usize] = Some(Val::T(Term::Int(x as i128)));
                    }
                    SsaInstr::UnboxI64 { dst, src, fail } => match term!(src) {
                        Term::Int(n) if small(n) => vals[dst.0 as usize] = Some(Val::I(n as i64)),
                        _ => {
                            next = Some((fail.0 as usize, vec![]));
                            break;
                        }
                    },
                    SsaInstr::Add { dst, lhs, rhs, overflow }
                    | SsaInstr::Sub { dst, lhs, rhs, overflow }
                    | SsaInstr::Mul { dst, lhs, rhs, overflow } => {
                        let op = match ins {
                            SsaInstr::Add { .. } => 0,
                            SsaInstr::Sub { .. } => 1,
                            _ => 2,
                        };
                        let calc = |a: i128, c: i128| -> Option<i128> {
                            match op {
                                0 => a.checked_add(c),
                                1 => a.checked_sub(c),
                                _ => a.checked_mul(c),
                            }
                        };
                        if ty(dst) == ValType::I64 {
                            let (a, c) = match (get!(lhs), get!(rhs)) {
                                (Val::I(a), Val::I(c)) => (a as i128, c as i128),
                                _ => return Err(Stop::Ub("i64 arith operands".into())),
                            };
                            let r = calc(a, c).unwrap();
                            if r < i64::MIN as i128 || r > i64::MAX as i128 {
                                match overflow {
                                    Some(bb) => {
                                        next = Some((bb.0 as usize, vec![]));
                                        break;
                                    }
                                    None => return Err(Stop::Ub("unchecked i64 overflow".into())),
                                }
                            }
                            vals[dst.0 as usize] = Some(Val::I(r as i64));
                        } else {
                            let (a, c) = (term!(lhs), term!(rhs));
                            match (a, c, overflow) {
                                (Term::Int(a), Term::Int(c), Some(bb)) => {
                                    let r = calc(a, c);
                                    match r {
                                        Some(r) if small(a) && small(c) && small(r) => {
                                            vals[dst.0 as usize] = Some(Val::T(Term::Int(r)))
                                        }
                                        _ => {
                                            next = Some((bb.0 as usize, vec![]));
                                            break;
                                        }
                                    }
                                }
                                (_, _, Some(bb)) => {
                                    next = Some((bb.0 as usize, vec![]));
                                    break;
                                }
                                (Term::Int(a), Term::Int(c), None) => match calc(a, c) {
                                    Some(r) => vals[dst.0 as usize] = Some(Val::T(Term::Int(r))),
                                    None => return Err(Stop::Ub("i128 overflow in reference".into())),
                                },
                                _ => return Err(self.badarith()),
                            }
                        }
                    }
                    SsaInstr::IntDiv { dst, lhs, rhs, fail } | SsaInstr::IntRem { dst, lhs, rhs, fail } => {
                        let is_div = matches!(ins, SsaInstr::IntDiv { .. });
                        let (a, c) = if ty(dst) == ValType::I64 {
                            match (get!(lhs), get!(rhs)) {
                                (Val::I(a), Val::I(c)) => (a as i128, c as i128),
                                _ => return Err(Stop::Ub("i64 div operands".into())),
                            }
                        } else {
                            match (term!(lhs), term!(rhs)) {
                                (Term::Int(a), Term::Int(c)) => (a, c),
                                _ => {
                                    next = Some((fail.0 as usize, vec![]));
                                    break;
                                }
                            }
                        };
                        if c == 0 {
                            next = Some((fail.0 as usize, vec![]));
                            break;
                        }
                        let r = if is_div { a / c } else { a % c };
                        vals[dst.0 as usize] =
                            Some(if ty(dst) == ValType::I64 { Val::I(r as i64) } else { Val::T(Term::Int(r)) });
                    }
                    SsaInstr::CmpEq { dst, lhs, rhs } | SsaInstr::CmpLt { dst, lhs, rhs } => {
                        let is_eq = matches!(ins, SsaInstr::CmpEq { .. });
                        let r = match (get!(lhs), get!(rhs)) {
                            (Val::I(a), Val::I(c)) => {
                                if is_eq {
                                    a == c
                                } else {
                                    a < c
                                }
                            }
                            (Val::B(a), Val::B(c)) => {
                                if is_eq {
                                    a == c
                                } else {
                                    !a & c
                                }
                            }
                            (Val::T(a), Val::T(c)) => {
                                self.touch(&a);
                                self.touch(&c);
                                if is_eq {
                                    a == c
                                } else {
                                    term_lt(&a, &c)
                                }
                            }
                            _ => return Err(Stop::Ub("compare operand types".into())),
                        };
                        vals[dst.0 as usize] = Some(if ty(dst) == ValType::Bool {
                            Val::B(r)
                        } else {
                            Val::T(Term::Atom(if r { ATOM_TRUE } else { ATOM_FALSE }))
                        });
                    }
                    SsaInstr::MakeTuple { dst, elems, stack_alloc } => {
                        let mut es = Vec::new();
                        for e in elems {
                            let t = term!(e);
                            self.escape_check(&t);
                            es.push(t);
                        }
                        if !*stack_alloc {
                            self.allocs += 1;
                        }
                        vals[dst.0 as usize] =
                            Some(Val::T(Term::Tuple(Rc::new(TupleObj { elems: es, stack: *stack_alloc, moved: Cell::new(false) }))));
                    }
                    SsaInstr::TupleGet { dst, tuple, idx } => match term!(tuple) {
                        Term::Tuple(o) if (*idx as usize) < o.elems.len() => {
                            vals[dst.0 as usize] = Some(Val::T(o.elems[*idx as usize].clone()))
                        }
                        _ => return Err(Stop::Ub("bad TupleGet".into())),
                    },
                    SsaInstr::MakeCons { dst, head, tail } => {
                        let (h, t) = (term!(head), term!(tail));
                        self.escape_check(&h);
                        self.escape_check(&t);
                        self.allocs += 1;
                        vals[dst.0 as usize] = Some(Val::T(Term::Cons(Rc::new((h, t)))));
                    }
                    SsaInstr::ConsHead { dst, list } | SsaInstr::ConsTail { dst, list } => {
                        let hd = matches!(ins, SsaInstr::ConsHead { .. });
                        match term!(list) {
                            Term::Cons(c) => vals[dst.0 as usize] = Some(Val::T(if hd { c.0.clone() } else { c.1.clone() })),
                            _ => return Err(Stop::Ub("bad cons access".into())),
                        }
                    }
                    SsaInstr::CallDirect { dsts, callee, args, exc } => {
                        let mut a = Vec::new();
                        for x in args {
                            a.push(get!(x));
                        }
                        match self.call(*callee, a) {
                            Ok(rs) => {
                                for (k, d) in dsts.iter().enumerate() {
                                    if let Val::T(t) = &rs[k] {
                                        self.escape_check(t);
                                    }
                                    vals[d.0 as usize] = Some(rs[k].clone());
                                }
                            }
                            Err(Stop::Exc(c, r)) => match exc {
                                Some(h) => {
                                    let _ = (c, r);
                                    next = Some((h.0 as usize, vec![]));
                                    break;
                                }
                                None => return Err(Stop::Exc(c, r)),
                            },
                            Err(e) => return Err(e),
                        }
                    }
                    SsaInstr::CallBif { dst, mod_atom, fun_atom, args, exc } => {
                        let mut a = Vec::new();
                        for x in args {
                            let t = term!(x);
                            self.escape_check(&t);
                            a.push(t);
                        }
                        let r = self.bif(atom_name(p, *mod_atom), atom_name(p, *fun_atom), &a);
                        match r {
                            Ok(t) => vals[dst.0 as usize] = Some(Val::T(t)),
                            Err(Stop::Exc(c, r)) => match exc {
                                Some(h) => {
                                    next = Some((h.0 as usize, vec![]));
                                    let _ = (c, r);
                                    break;
                                }
                                None => return Err(Stop::Exc(c, r)),
                            },
                            Err(e) => return Err(e),
                        }
                    }
                    SsaInstr::Send { dst, pid, msg, move_unique } => {
                        let (pd, m) = (term!(pid), term!(msg));
                        self.escape_check(&m);
                        self.outbox.push((pd, m.clone()));
                        if *move_unique {
                            self.mark_moved(&m);
                        }
                        vals[dst.0 as usize] = Some(Val::T(m));
                    }
                    SsaInstr::ConstLiteral { dst, lit } => {
                        let t = match p.literals.get(*lit as usize) {
                            Some(LitNode::Small(v)) => Term::Int(*v as i128),
                            Some(LitNode::Atom(a)) => Term::Atom(*a),
                            Some(LitNode::Nil) => Term::Nil,
                            _ => return Err(Stop::Ub("unsupported literal".into())),
                        };
                        vals[dst.0 as usize] = Some(Val::T(t));
                    }
                    SsaInstr::Prim { dsts, op: PrimOp::Cmp(c), args, fail: None } if dsts.len() == 1 && args.len() == 2 => {
                        let (a, b2) = (term!(args[0]), term!(args[1]));
                        let lt = term_lt(&a, &b2);
                        let eq = a == b2;
                        let r = match c {
                            CmpOp::Lt => lt,
                            CmpOp::Ge => !lt,
                            CmpOp::EqExact | CmpOp::Eq => eq,
                            CmpOp::NeExact | CmpOp::Ne => !eq,
                        };
                        vals[dsts[0].0 as usize] = Some(if ty(&dsts[0]) == ValType::Bool {
                            Val::B(r)
                        } else {
                            Val::T(Term::Atom(if r { ATOM_TRUE } else { ATOM_FALSE }))
                        });
                    }
                    SsaInstr::Prim { dsts, op: PrimOp::TypeTest(TypeTest::Integer), args, fail: None } if dsts.len() == 1 => {
                        let a = term!(args[0]);
                        vals[dsts[0].0 as usize] = Some(Val::B(matches!(a, Term::Int(_))));
                    }
                    SsaInstr::RedsCheck { cost } => self.reds += *cost as u64,
                    SsaInstr::HeapCheck { .. } | SsaInstr::Line { .. } => {}
                    other => return Err(Stop::Ub(format!("unsupported in reference evaluator: {other:?}"))),
                }
            }
            if let Some((nb, a)) = next {
                b = nb;
                incoming = a;
                continue;
            }
            match &blk.term {
                SsaTerm::Return(vs) => {
                    let mut out = Vec::new();
                    for v in vs {
                        let x = get!(v);
                        if let Val::T(t) = &x {
                            self.touch(t);
                            self.escape_check(t);
                        }
                        out.push(x);
                    }
                    return Ok(out);
                }
                SsaTerm::Jump { target, args } => {
                    let mut a = Vec::new();
                    for v in args {
                        a.push(get!(v));
                    }
                    b = target.0 as usize;
                    incoming = a;
                }
                SsaTerm::Branch { cond, then_bb, then_args, else_bb, else_args } => {
                    let c = match get!(cond) {
                        Val::B(x) => x,
                        Val::T(Term::Atom(a)) => a == ATOM_TRUE,
                        Val::T(_) => false,
                        _ => return Err(Stop::Ub("bad branch condition".into())),
                    };
                    let (t, args) = if c { (then_bb, then_args) } else { (else_bb, else_args) };
                    let mut a = Vec::new();
                    for v in args {
                        a.push(get!(v));
                    }
                    b = t.0 as usize;
                    incoming = a;
                }
                SsaTerm::TailCallDirect { callee, args } => {
                    let mut a = Vec::new();
                    for v in args {
                        let x = get!(v);
                        if let Val::T(t) = &x {
                            self.escape_check(t);
                        }
                        a.push(x);
                    }
                    return self.call(*callee, a);
                }
                SsaTerm::Raise { class, reason } => {
                    let r = term!(reason);
                    self.escape_check(&r);
                    return Err(Stop::Exc(*class, r));
                }
                SsaTerm::Unreachable => return Err(Stop::Ub("reached Unreachable".into())),
                SsaTerm::Switch { val, kind, cases, default, default_args } => {
                    let v = term!(val);
                    let mut chosen: Option<(BlockId, &Vec<ValId>)> = None;
                    for c in cases {
                        let hit = match (kind, c.key, &v) {
                            (SwitchKind::Exact, SwitchKey::Small(k), Term::Int(x)) => *x == k as i128,
                            (SwitchKind::Exact, SwitchKey::Atom(a), Term::Atom(y)) => a == *y,
                            (SwitchKind::TupleArity, SwitchKey::Small(k), Term::Tuple(o)) => o.elems.len() as i64 == k,
                            _ => false,
                        };
                        if hit && chosen.is_none() {
                            chosen = Some((c.target, &c.args));
                        }
                    }
                    let (t, args) = chosen.unwrap_or((*default, default_args));
                    let mut a = Vec::new();
                    for x in args {
                        a.push(get!(x));
                    }
                    b = t.0 as usize;
                    incoming = a;
                }
                other => return Err(Stop::Ub(format!("unsupported terminator: {other:?}"))),
            }
        }
    }

    fn bif(&mut self, _m: &str, fun: &str, a: &[Term]) -> Result<Term, Stop> {
        match (fun, a) {
            ("plus", [Term::Int(x), Term::Int(y)]) => Ok(Term::Int(x + y)),
            ("self", []) => Ok(Term::Pid(1)),
            ("element", [Term::Int(i), Term::Tuple(t)]) if *i >= 1 && (*i as usize) <= t.elems.len() => {
                Ok(t.elems[*i as usize - 1].clone())
            }
            _ => Err(self.badarith()),
        }
    }
}

pub type EvalResult = (Outcome, Vec<(Term, Term)>, EvalCounters);

/// Run `f(args)` on a big-stack thread.
pub fn eval(p: &SsaProgram, f: u32, args: Vec<Term>) -> EvalResult {
    eval_many(p, &[(f, args)]).pop().unwrap()
}

/// Run a batch of calls (fresh evaluator state each) on one big-stack thread.
pub fn eval_many(p: &SsaProgram, calls: &[(u32, Vec<Term>)]) -> Vec<EvalResult> {
    let p2 = p.clone();
    let calls2: Vec<(u32, Vec<TermSend>)> =
        calls.iter().map(|(f, a)| (*f, a.iter().cloned().map(TermSend::from).collect())).collect();
    type Sendable = (OutcomeSend, Vec<(TermSend, TermSend)>, EvalCounters);
    let res: Vec<Sendable> = std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(move || {
            let mut out = Vec::new();
            for (f, a) in calls2 {
                let args: Vec<Term> = a.into_iter().map(|t| t.into_term()).collect();
                let mut e = Eval::new(&p2);
                let o = e.run(FuncId(f), args);
                let c = EvalCounters {
                    calls: e.calls,
                    allocs: e.allocs,
                    boxes: e.boxes,
                    instrs: e.instrs,
                    reds: e.reds,
                    escape_violations: e.escape_violations,
                    move_violations: e.move_violations,
                };
                let ob = e.outbox.into_iter().map(|(a, b)| (TermSend::from(a), TermSend::from(b))).collect();
                out.push((OutcomeSend::from(o), ob, c));
            }
            out
        })
        .unwrap()
        .join()
        .unwrap();
    res.into_iter()
        .map(|(o, ob, c)| (o.into_outcome(), ob.into_iter().map(|(a, b)| (a.into_term(), b.into_term())).collect(), c))
        .collect()
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EvalCounters {
    pub calls: u64,
    pub allocs: u64,
    pub boxes: u64,
    pub instrs: u64,
    pub reds: u64,
    pub escape_violations: u32,
    pub move_violations: u32,
}

/// `Send`-able mirror of `Term` (Rc is not Send).
#[derive(Debug, Clone)]
pub enum TermSend {
    Int(i128),
    Atom(u32),
    Nil,
    Float(u64),
    Pid(u64),
    Tuple(Vec<TermSend>),
    Cons(Box<(TermSend, TermSend)>),
}

impl From<Term> for TermSend {
    fn from(t: Term) -> Self {
        match t {
            Term::Int(i) => TermSend::Int(i),
            Term::Atom(a) => TermSend::Atom(a),
            Term::Nil => TermSend::Nil,
            Term::Float(f) => TermSend::Float(f),
            Term::Pid(p) => TermSend::Pid(p),
            Term::Tuple(o) => TermSend::Tuple(o.elems.iter().cloned().map(TermSend::from).collect()),
            Term::Cons(c) => TermSend::Cons(Box::new((TermSend::from(c.0.clone()), TermSend::from(c.1.clone())))),
        }
    }
}

impl TermSend {
    pub fn into_term(self) -> Term {
        match self {
            TermSend::Int(i) => Term::Int(i),
            TermSend::Atom(a) => Term::Atom(a),
            TermSend::Nil => Term::Nil,
            TermSend::Float(f) => Term::Float(f),
            TermSend::Pid(p) => Term::Pid(p),
            TermSend::Tuple(es) => Term::Tuple(Rc::new(TupleObj {
                elems: es.into_iter().map(|e| e.into_term()).collect(),
                stack: false,
                moved: Cell::new(false),
            })),
            TermSend::Cons(c) => Term::Cons(Rc::new((c.0.into_term(), c.1.into_term()))),
        }
    }
}

pub enum OutcomeSend {
    Ok(Vec<TermSend>),
    Exc(u64, TermSend),
    Ub(String),
    Fuel,
}

impl From<Outcome> for OutcomeSend {
    fn from(o: Outcome) -> Self {
        match o {
            Outcome::Ok(v) => OutcomeSend::Ok(v.into_iter().map(TermSend::from).collect()),
            Outcome::Exc(c, t) => OutcomeSend::Exc(c, TermSend::from(t)),
            Outcome::Ub(s) => OutcomeSend::Ub(s),
            Outcome::Fuel => OutcomeSend::Fuel,
        }
    }
}

impl OutcomeSend {
    pub fn into_outcome(self) -> Outcome {
        match self {
            OutcomeSend::Ok(v) => Outcome::Ok(v.into_iter().map(|t| t.into_term()).collect()),
            OutcomeSend::Exc(c, t) => Outcome::Exc(c, t.into_term()),
            OutcomeSend::Ub(s) => Outcome::Ub(s),
            OutcomeSend::Fuel => Outcome::Fuel,
        }
    }
}

// ---------------------------------------------------------------------------------
// Static IR metrics

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct IrMetrics {
    pub functions: usize,
    pub instrs: usize,
    pub boxes: usize,
    pub unboxes: usize,
    pub term_arith: usize,
    pub i64_arith: usize,
    pub overflow_checks: usize,
    pub allocs: usize,
    pub stack_allocs: usize,
    pub calls: usize,
    pub tail_calls: usize,
    pub reds_checks: usize,
    pub blocks: usize,
}

pub fn metrics(p: &SsaProgram) -> IrMetrics {
    let mut m = IrMetrics { functions: p.functions.len(), ..Default::default() };
    for f in &p.functions {
        m.blocks += f.blocks.len();
        for b in &f.blocks {
            if matches!(b.term, SsaTerm::TailCallDirect { .. }) {
                m.tail_calls += 1;
            }
            for i in &b.instrs {
                m.instrs += 1;
                match i {
                    SsaInstr::BoxI64 { .. } => m.boxes += 1,
                    SsaInstr::UnboxI64 { .. } => m.unboxes += 1,
                    SsaInstr::Add { dst, overflow, .. } | SsaInstr::Sub { dst, overflow, .. } | SsaInstr::Mul { dst, overflow, .. } => {
                        if f.val_types[dst.0 as usize] == ValType::I64 {
                            m.i64_arith += 1;
                        } else {
                            m.term_arith += 1;
                        }
                        if overflow.is_some() {
                            m.overflow_checks += 1;
                        }
                    }
                    SsaInstr::MakeTuple { stack_alloc, .. } => {
                        if *stack_alloc {
                            m.stack_allocs += 1;
                        } else {
                            m.allocs += 1;
                        }
                    }
                    SsaInstr::MakeCons { .. } => m.allocs += 1,
                    SsaInstr::CallDirect { .. } => m.calls += 1,
                    SsaInstr::RedsCheck { .. } => m.reds_checks += 1,
                    _ => {}
                }
            }
        }
    }
    m
}
