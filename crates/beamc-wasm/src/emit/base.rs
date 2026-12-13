//! Guarded base-clause inlining.
//!
//! A callee whose entry reaches a `Return` through pure tests alone has a
//! base clause. A call site evaluates those tests on its own arguments. When
//! they hold and the callee's entry charge would not yield, the call site
//! charges the same reductions and takes the returned value without a call.
//! Otherwise it makes the original call, which yields or allocates as before.
//!
//! The base clause has no safepoint, so it cannot allocate, raise, suspend or
//! appear in a stack trace. Statically bound calls are never call-traced.

use beamc_core::ssa::{PrimOp, SwitchKey, SwitchKind, TypeTest};

use super::*;

/// The most blocks and instructions a base clause may follow.
const MAX_BLOCKS: usize = 4;
const MAX_INSTRS: usize = 12;

#[derive(Clone, Debug)]
pub(super) enum Step {
    /// Emit this instruction of the callee. It defines callee values.
    Instr(usize, usize),
    /// Continue only if the Bool value is `expect`.
    Require(ValId, bool),
    /// Continue only if the value is this switch key.
    Key(ValId, SwitchKind, SwitchKey),
    /// Copy block arguments to the parameters of the next block.
    Bind(Vec<ValId>, Vec<ValId>),
}

pub(super) struct BaseClause {
    /// The entry charge: the callee's entry check, unless it is elided.
    pub cost: u32,
    pub steps: Vec<Step>,
    pub result: ValId,
    pub constant: Vec<Option<u64>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Tuple(u32),
    Cons,
}

struct Search<'f> {
    f: &'f SsaFunction,
    constant: &'f [Option<u64>],
    remat: &'f [Option<Remat>],
    steps: Vec<Step>,
    /// Shapes proven on the current path, and the tests that would prove one.
    shapes: Vec<(ValId, Shape)>,
    tests: Vec<(ValId, ValId, Shape)>,
    blocks: usize,
    instrs: usize,
    visited: Vec<usize>,
}

/// The base clause of `f`, from its structure alone.
pub(super) fn base_clause(
    f: &SsaFunction,
    elide_reds: bool,
    remat: &[Option<Remat>],
    webs: &lower_rt::BsWebs,
) -> Option<BaseClause> {
    let (clause, values) = search_clause(f, elide_reds, remat)?;
    // Match contexts live in frame slots of the callee, which the caller does not have.
    if values.iter().any(|&v| webs.of(v) != BS_WEB_NONE) {
        return None;
    }
    Some(clause)
}

/// The most Wasm locals a call site's evaluation of `f`'s base clause adds to the caller's
/// body (`Emitter::base_guard`): one per callee value the clause names, plus the result
/// local. `None` when `f` has no base clause. A caller's frame weight counts it for each of
/// its call sites to `f` (`direct::frame_weight`). It ignores the match-context filter of
/// [`base_clause`], so it bounds the clause that the call site really inlines.
pub(super) fn clause_locals(f: &SsaFunction, remat: &[Option<Remat>]) -> Option<usize> {
    let (_, mut values) = search_clause(f, false, remat)?;
    values.sort_unstable();
    values.dedup();
    Some(values.len() + 1)
}

/// The base clause of `f` and every callee value it names (entry parameters, result, values
/// defined or bound on the path).
fn search_clause(
    f: &SsaFunction,
    elide_reds: bool,
    remat: &[Option<Remat>],
) -> Option<(BaseClause, Vec<ValId>)> {
    if f.ret_types.len() != 1 || f.blocks.is_empty() {
        return None;
    }
    let constant = lower_rt::const_table(f);
    let entry = &f.blocks[0];
    let mut start = 0;
    while matches!(entry.instrs.get(start), Some(SsaInstr::Line { .. })) {
        start += 1;
    }
    let cost = match entry.instrs.get(start) {
        Some(SsaInstr::RedsCheck { cost }) => {
            start += 1;
            if elide_reds {
                0
            } else {
                *cost
            }
        }
        _ => 0,
    };
    let mut search = Search {
        f,
        constant: &constant,
        remat,
        steps: Vec::new(),
        shapes: Vec::new(),
        tests: Vec::new(),
        blocks: 0,
        instrs: 0,
        visited: Vec::new(),
    };
    let result = search.block(0, start)?;
    let mut values = f.blocks[0].params.clone();
    values.push(result);
    for step in &search.steps {
        match step {
            &Step::Instr(block, index) => {
                lower_rt::instr_defs(&f.blocks[block].instrs[index], &mut values)
            }
            Step::Bind(params, _) => values.extend_from_slice(params),
            Step::Require(..) | Step::Key(..) => {}
        }
    }
    let steps = search.steps;
    let clause = BaseClause {
        cost,
        steps,
        result,
        constant,
    };
    Some((clause, values))
}

impl Search<'_> {
    /// Follows `block` from `start` to a return. Returns the returned value.
    fn block(&mut self, block: usize, start: usize) -> Option<ValId> {
        // A path enters each block once, so every shape fact on the path
        // still holds for the values it names.
        if self.visited.contains(&block) {
            return None;
        }
        self.visited.push(block);
        self.blocks += 1;
        if self.blocks > MAX_BLOCKS {
            return None;
        }
        let bb = &self.f.blocks[block];
        for (index, instr) in bb.instrs.iter().enumerate().skip(start) {
            if matches!(instr, SsaInstr::Line { .. }) {
                continue;
            }
            if !self.pure(instr) {
                return None;
            }
            if remat_const(instr, self.remat) {
                continue;
            }
            self.instrs += 1;
            if self.instrs > MAX_INSTRS {
                return None;
            }
            self.steps.push(Step::Instr(block, index));
            if let SsaInstr::Prim { dsts, op, args, .. } = instr {
                let shape = match op {
                    PrimOp::TypeTest(TypeTest::NonEmptyList) => Some(Shape::Cons),
                    PrimOp::TestArity(arity) => Some(Shape::Tuple(*arity)),
                    PrimOp::IsTaggedTuple { arity, .. } => Some(Shape::Tuple(*arity)),
                    _ => None,
                };
                if let Some(shape) = shape {
                    self.tests.push((dsts[0], args[0], shape));
                }
            }
        }
        match &bb.term {
            SsaTerm::Return(vals) => vals.first().copied(),
            SsaTerm::Jump { target, args } => self.edge(target.0 as usize, args),
            SsaTerm::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                for (expect, target, args) in
                    [(true, then_bb, then_args), (false, else_bb, else_args)]
                {
                    let saved = self.save();
                    self.steps.push(Step::Require(*cond, expect));
                    if expect {
                        if let Some(&(_, value, shape)) =
                            self.tests.iter().find(|(test, ..)| test == cond)
                        {
                            self.shapes.push((value, shape));
                        }
                    }
                    if let Some(result) = self.edge(target.0 as usize, args) {
                        return Some(result);
                    }
                    self.restore(saved);
                }
                None
            }
            SsaTerm::Switch {
                val, kind, cases, ..
            } if self.switchable(*val, *kind) => {
                for arm in cases {
                    let saved = self.save();
                    self.steps.push(Step::Key(*val, *kind, arm.key));
                    if let (SwitchKind::TupleArity, SwitchKey::Small(arity)) = (kind, arm.key) {
                        self.shapes.push((*val, Shape::Tuple(arity as u32)));
                    }
                    if let Some(result) = self.edge(arm.target.0 as usize, &arm.args) {
                        return Some(result);
                    }
                    self.restore(saved);
                }
                None
            }
            _ => None,
        }
    }

    fn switchable(&self, val: ValId, kind: SwitchKind) -> bool {
        match kind {
            SwitchKind::Exact => matches!(
                lower_rt::val_type(self.f, val),
                ssa::ValType::Term | ssa::ValType::I64
            ),
            SwitchKind::TupleArity => lower_rt::val_type(self.f, val) == ssa::ValType::Term,
        }
    }

    fn edge(&mut self, target: usize, args: &[ValId]) -> Option<ValId> {
        if !args.is_empty() {
            let params = &self.f.blocks[target].params;
            self.steps.push(Step::Bind(params.clone(), args.to_vec()));
            for (&param, &arg) in params.iter().zip(args) {
                if let Some(shape) = self.shape(arg) {
                    self.shapes.push((param, shape));
                }
            }
        }
        self.block(target, 0)
    }

    fn save(&self) -> [usize; 6] {
        [
            self.steps.len(),
            self.shapes.len(),
            self.tests.len(),
            self.blocks,
            self.instrs,
            self.visited.len(),
        ]
    }

    fn restore(&mut self, [steps, shapes, tests, blocks, instrs, visited]: [usize; 6]) {
        self.steps.truncate(steps);
        self.shapes.truncate(shapes);
        self.tests.truncate(tests);
        self.blocks = blocks;
        self.instrs = instrs;
        self.visited.truncate(visited);
    }

    fn shape(&self, value: ValId) -> Option<Shape> {
        self.shapes
            .iter()
            .rev()
            .find(|(v, _)| *v == value)
            .map(|&(_, shape)| shape)
    }

    /// Pure, inline, non-allocating code that is safe on this path.
    fn pure(&self, instr: &SsaInstr) -> bool {
        let f = self.f;
        match instr {
            SsaInstr::ConstSmall { .. }
            | SsaInstr::ConstAtom { .. }
            | SsaInstr::ConstNil { .. }
            | SsaInstr::ConstFloatBits { .. }
            | SsaInstr::ConstLiteral { .. } => remat_const(instr, self.remat),
            SsaInstr::TupleGet { tuple, idx, .. } => {
                matches!(self.shape(*tuple), Some(Shape::Tuple(arity)) if *idx < arity)
            }
            SsaInstr::ConsHead { list, .. } | SsaInstr::ConsTail { list, .. } => {
                self.shape(*list) == Some(Shape::Cons)
            }
            SsaInstr::CmpEq { lhs, .. } => {
                lower_rt::val_type(f, *lhs) != ssa::ValType::Term
                    || lower_rt::term_eq_is_pure(f, self.constant, instr)
            }
            SsaInstr::CmpLt { lhs, .. } => lower_rt::val_type(f, *lhs) != ssa::ValType::Term,
            SsaInstr::Add {
                dst,
                overflow: None,
                ..
            }
            | SsaInstr::Sub {
                dst,
                overflow: None,
                ..
            } => lower_rt::val_type(f, *dst) == ssa::ValType::I64,
            SsaInstr::Prim {
                op,
                args,
                fail: None,
                ..
            } => match op {
                PrimOp::TypeTest(_) | PrimOp::TestArity(_) | PrimOp::IsTaggedTuple { .. } => true,
                PrimOp::Cmp(_) => {
                    lower_rt::prim_class(self.constant, op, args) == lower_rt::PrimClass::Pure
                }
                PrimOp::IntBitOp(_) => true,
                _ => false,
            },
            _ => false,
        }
    }
}

fn remat_const(instr: &SsaInstr, remat: &[Option<Remat>]) -> bool {
    const_dst(instr).is_some_and(|dst| remat[dst.0 as usize].is_some())
}

/// An argument of a base-clause guard.
#[derive(Clone, Copy)]
pub(super) enum BaseArg {
    Val(ValId),
    /// The untagged payload of a small integer term.
    Untag(ValId),
}

impl Emitter<'_, '_> {
    /// Evaluates the base clause of `callee` on `args`. Leaves whether the
    /// clause applies on the stack, and returns the local that then holds its
    /// result and the reductions that the call site charges for it.
    pub(super) fn base_guard(&mut self, callee: FuncId, args: &[BaseArg]) -> Option<(u32, u32)> {
        if matches!(self.global.tier, Tier::MinBudget) {
            return None;
        }
        let index = self.global.indexes[&callee.0];
        let plans = self.plans;
        let clause = plans[index].base.as_ref()?;
        let low = self.global.low;
        let g = &low.functions[index].ssa;
        let mut locals = BTreeMap::new();
        for (i, (&param, &arg)) in g.blocks[0].params.iter().zip(args).enumerate() {
            match arg {
                BaseArg::Val(val) => self.get(val),
                BaseArg::Untag(val) => {
                    self.get(val);
                    self.b.const_i64(u64::from(SMALL_SHIFT));
                    self.b.byte(0x87); // i64.shr_s
                }
            }
            let local = self.new_local(ty(g.param_types[i]));
            self.b.set(local);
            locals.insert(param, local);
        }
        let result = self.new_local(ty(g.ret_types[0]));

        self.b.raw(&[0x02, I32 as u8]); // block (result i32)
        let miss = |b: &mut Code| b.raw(&[0x0d, 0, 0x1a]); // br_if 0 with 0; drop
                                                           // The callee's entry check would yield below one reduction.
        self.b.const_i32(0);
        if self.is_direct() {
            self.b.get(direct::ST);
            self.b.const_i64(u64::from(clause.cost + 1) << 32);
        } else {
            self.b.ctx_load(I64, CTX_OFF_REDS_LEFT);
            self.b.const_i64(u64::from(clause.cost + 1));
        }
        self.b.raw(&[0x53]); // i64.lt_s
        miss(&mut self.b);

        let mut sub = Emitter {
            global: &mut *self.global,
            f: g,
            plans,
            plan: &plans[index],
            region: 0,
            kind: self.kind,
            block: 0,
            index: 0,
            node: 0,
            param_count: self.param_count,
            local_indices: locals,
            local_types: core::mem::take(&mut self.local_types),
            state: StateCache {
                heap_top: None,
                heap_limit: None,
                reds: None,
            },
            direct_heap_limit: None,
            exc_site: None,
            frameless_sink: false,
            forward_calls: BTreeMap::new(),
            sunk: Vec::new(),
            b: core::mem::take(&mut self.b),
            labels: Vec::new(),
            switch_defaults: Vec::new(),
            work: Vec::new(),
            i32_temp: self.i32_temp,
            i32_aux: self.i32_aux,
            i64_temp: self.i64_temp,
            i64_aux: self.i64_aux,
            f64_temp: self.f64_temp,
            result_local: self.result_local,
            grow_temp: self.grow_temp,
            frame_live: true,
            cold_frame: false,
            suspend_at: None,
            constant: &clause.constant,
        };
        for step in &clause.steps {
            match step {
                &Step::Instr(block, index) => {
                    sub.block = block;
                    sub.index = index;
                    let check = sub.scalar(&g.blocks[block].instrs[index]);
                    assert!(
                        matches!(check, Ok(Check::None)),
                        "a base clause instruction has no failure edge"
                    );
                }
                &Step::Require(cond, expect) => {
                    sub.b.const_i32(0);
                    sub.get(cond);
                    if expect {
                        sub.b.byte(0x45); // i32.eqz
                    }
                    miss(&mut sub.b);
                }
                &Step::Key(val, kind, key) => {
                    sub.b.const_i32(0);
                    match kind {
                        SwitchKind::Exact => {
                            sub.get(val);
                            sub.b.const_i64(match (key, sub.val(val)) {
                                (SwitchKey::Small(small), ssa::ValType::Term) => {
                                    encode_small(small).expect("small switch key")
                                }
                                (SwitchKey::Small(small), _) => small as u64,
                                (SwitchKey::Atom(atom), _) => encode_atom(atom),
                            });
                            sub.b.byte(0x52); // i64.ne
                        }
                        SwitchKind::TupleArity => {
                            let SwitchKey::Small(arity) = key else {
                                unreachable!("tuple arity keys are small")
                            };
                            sub.header_test(val, u64::MAX, &[make_header(HDR_TUPLE, arity as u64)]);
                            sub.b.byte(0x45); // i32.eqz
                        }
                    }
                    miss(&mut sub.b);
                }
                Step::Bind(params, args) => sub.parallel_copy(params, args),
            }
        }
        sub.get(clause.result);
        sub.b.set(result);
        sub.b.const_i32(1);
        self.b = core::mem::take(&mut sub.b);
        self.local_types = core::mem::take(&mut sub.local_types);
        self.b.byte(0x0b);
        Some((result, clause.cost))
    }

    fn new_local(&mut self, typ: V) -> u32 {
        self.local_types.push(typ);
        (self.param_count + self.local_types.len() - 1) as u32
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::ssa::{CallConv, SsaBlock};

    /// A function of one term with these blocks. Value 1 is a Bool and every
    /// other value a term.
    fn function(blocks: Vec<(Vec<SsaInstr>, SsaTerm)>, values: usize) -> SsaFunction {
        SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ssa::ValType::Term],
            ret_types: vec![ssa::ValType::Term],
            val_types: (0..values)
                .map(|i| {
                    if i == 1 {
                        ssa::ValType::Bool
                    } else {
                        ssa::ValType::Term
                    }
                })
                .collect(),
            blocks: blocks
                .into_iter()
                .enumerate()
                .map(|(n, (instrs, term))| SsaBlock {
                    id: BlockId(n as u32),
                    params: if n == 0 { vec![ValId(0)] } else { vec![] },
                    instrs,
                    term,
                })
                .collect(),
        }
    }

    fn clause(f: &SsaFunction) -> Option<BaseClause> {
        let lv = lower_rt::compute_liveness(f);
        let webs = lower_rt::bs_webs_lv(f, &lv);
        base_clause(f, false, &remat_table(f), &webs)
    }

    fn branch(cond: u32, then_bb: u32, else_bb: u32) -> SsaTerm {
        SsaTerm::Branch {
            cond: ValId(cond),
            then_bb: BlockId(then_bb),
            then_args: vec![],
            else_bb: BlockId(else_bb),
            else_args: vec![],
        }
    }

    fn test(op: PrimOp) -> SsaInstr {
        SsaInstr::Prim {
            dsts: vec![ValId(1)],
            op,
            args: vec![ValId(0)],
            fail: None,
        }
    }

    #[test]
    fn a_tested_constant_return_is_a_base_clause() {
        let f = function(
            vec![
                (
                    vec![
                        SsaInstr::RedsCheck { cost: 1 },
                        test(PrimOp::TypeTest(TypeTest::Nil)),
                    ],
                    branch(1, 1, 2),
                ),
                (
                    vec![SsaInstr::ConstSmall {
                        dst: ValId(2),
                        val: 0,
                    }],
                    SsaTerm::Return(vec![ValId(2)]),
                ),
                (vec![], SsaTerm::Unreachable),
            ],
            3,
        );
        let base = clause(&f).expect("base clause");
        assert_eq!(base.cost, 1);
        assert_eq!(base.result, ValId(2));
        assert!(matches!(
            base.steps.as_slice(),
            [Step::Instr(0, 1), Step::Require(ValId(1), true)]
        ));
    }

    #[test]
    fn a_tuple_field_needs_a_proven_arity() {
        let field = |op| {
            function(
                vec![
                    (vec![test(op)], branch(1, 1, 2)),
                    (
                        vec![SsaInstr::TupleGet {
                            dst: ValId(2),
                            tuple: ValId(0),
                            idx: 1,
                        }],
                        SsaTerm::Return(vec![ValId(2)]),
                    ),
                    (vec![], SsaTerm::Unreachable),
                ],
                3,
            )
        };
        assert!(clause(&field(PrimOp::TestArity(2))).is_some());
        // Arity 1 has no field 1, and a tuple test alone proves no arity.
        assert!(clause(&field(PrimOp::TestArity(1))).is_none());
        assert!(clause(&field(PrimOp::TypeTest(TypeTest::Tuple))).is_none());
    }

    /// A callee with an unboxed result and a base clause reports exceptions of
    /// its other clauses through the context's class. A call site clears that
    /// class before its guard, so a hit never reads a stale class.
    #[test]
    fn the_exception_class_is_cleared_before_the_guard() {
        let mut atoms: Vec<_> = ssa::WELL_KNOWN_ATOM_NAMES
            .iter()
            .map(|name| (*name).into())
            .collect();
        let module = atoms.len() as u32;
        atoms.extend(["guard".into(), "caller".into(), "callee".into()]);
        let block = |params, instrs, term| SsaBlock {
            id: BlockId(0),
            params,
            instrs,
            term,
        };
        let mut callee_blocks = vec![
            block(
                vec![ValId(0)],
                vec![
                    SsaInstr::RedsCheck { cost: 1 },
                    SsaInstr::ConstSmall {
                        dst: ValId(1),
                        val: 0,
                    },
                    SsaInstr::CmpEq {
                        dst: ValId(2),
                        lhs: ValId(0),
                        rhs: ValId(1),
                    },
                ],
                branch(2, 1, 2),
            ),
            block(
                vec![],
                vec![SsaInstr::ConstSmall {
                    dst: ValId(3),
                    val: 7,
                }],
                SsaTerm::Return(vec![ValId(3)]),
            ),
            block(
                vec![],
                vec![SsaInstr::ConstAtom {
                    dst: ValId(4),
                    atom_id: module,
                }],
                SsaTerm::Raise {
                    class: EXC_ERROR,
                    reason: ValId(4),
                },
            ),
        ];
        for (n, bb) in callee_blocks.iter_mut().enumerate() {
            bb.id = BlockId(n as u32);
        }
        let callee = LowFunction {
            ssa: SsaFunction {
                id: FuncId(1),
                mod_atom: module,
                fun_atom: module + 2,
                arity: 1,
                conv: CallConv::UnboxedWorker,
                param_types: vec![ssa::ValType::I64],
                ret_types: vec![ssa::ValType::I64],
                val_types: vec![
                    ssa::ValType::I64,
                    ssa::ValType::I64,
                    ssa::ValType::Bool,
                    ssa::ValType::I64,
                    ssa::ValType::Term,
                ],
                blocks: callee_blocks,
            },
            safepoints: vec![
                lower_rt::Safepoint {
                    block: 0,
                    instr: 0,
                    line: 0,
                    roots: vec![],
                },
                lower_rt::Safepoint {
                    block: 2,
                    instr: 1,
                    line: 0,
                    roots: vec![],
                },
            ],
        };
        let caller = LowFunction {
            ssa: SsaFunction {
                id: FuncId(0),
                mod_atom: module,
                fun_atom: module + 1,
                arity: 1,
                conv: CallConv::Boxed,
                param_types: vec![ssa::ValType::Term],
                ret_types: vec![ssa::ValType::Term],
                val_types: vec![ssa::ValType::Term, ssa::ValType::I64, ssa::ValType::I64],
                blocks: vec![block(
                    vec![ValId(0)],
                    vec![
                        SsaInstr::ConstSmall {
                            dst: ValId(1),
                            val: 0,
                        },
                        SsaInstr::CallDirect {
                            dsts: vec![ValId(2)],
                            callee: FuncId(1),
                            args: vec![ValId(1)],
                            exc: None,
                        },
                    ],
                    SsaTerm::Return(vec![ValId(0)]),
                )],
            },
            safepoints: vec![lower_rt::Safepoint {
                block: 0,
                instr: 1,
                line: 0,
                roots: vec![(ValId(0), GcRootKind::TaggedTerm)],
            }],
        };
        let program = LowProgram {
            atom_table: atoms,
            functions: vec![caller, callee],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        // ctx; i64.const EXC_NONE; i64.store offset=CTX_OFF_EXC_CLASS
        let clear = [
            0x20,
            CTX as u8,
            0x42,
            EXC_NONE as u8,
            0x37,
            3,
            CTX_OFF_EXC_CLASS as u8,
        ];
        // block (result i32); i32.const 0
        let guard = [0x02, I32 as u8, 0x41, 0x00];
        for tier in [Tier::Direct, Tier::CpsOnly] {
            let object = super::super::compile(
                &program,
                vec![],
                &CompileOptions {
                    tier,
                    ..CompileOptions::default()
                },
            )
            .unwrap();
            let find = |pattern: &[u8]| object.windows(pattern.len()).position(|w| w == pattern);
            let guard_at = find(&guard).expect("base clause guard");
            assert!(find(&clear).expect("exception class reset") < guard_at);
        }
    }

    /// Every call site evaluates the callee's base clause in locals of its own (one per callee
    /// parameter and clause value), so a caller with such sites needs them in its frame weight:
    /// the direct body must stay within the locals its weight counts (`direct::emit` checks it).
    #[test]
    fn inlined_base_clauses_count_in_the_frame_weight() {
        const ARITY: u32 = 6;
        const SITES: u32 = 6;
        let mut atoms: Vec<_> = ssa::WELL_KNOWN_ATOM_NAMES
            .iter()
            .map(|name| (*name).into())
            .collect();
        let module = atoms.len() as u32;
        atoms.extend(["weight".into(), "caller".into(), "callee".into()]);
        let block = |id, params, instrs, term| SsaBlock {
            id: BlockId(id),
            params,
            instrs,
            term,
        };
        let params: Vec<_> = (0..ARITY).map(ValId).collect();
        let (zero, test, seven) = (ValId(ARITY), ValId(ARITY + 1), ValId(ARITY + 2));
        let mut callee_types = vec![ssa::ValType::I64; ARITY as usize];
        callee_types.extend([ssa::ValType::I64, ssa::ValType::Bool, ssa::ValType::I64]);
        // callee(X, ...) -> if X =:= 0 -> 7; true -> callee(X, ...) end. The call keeps the
        // callee out of the leaves, which have no base clause.
        let callee = LowFunction {
            ssa: SsaFunction {
                id: FuncId(1),
                mod_atom: module,
                fun_atom: module + 2,
                arity: ARITY as u16,
                conv: CallConv::UnboxedWorker,
                param_types: vec![ssa::ValType::I64; ARITY as usize],
                ret_types: vec![ssa::ValType::I64],
                val_types: callee_types,
                blocks: vec![
                    block(
                        0,
                        params.clone(),
                        vec![
                            SsaInstr::RedsCheck { cost: 1 },
                            SsaInstr::ConstSmall { dst: zero, val: 0 },
                            SsaInstr::CmpEq {
                                dst: test,
                                lhs: params[0],
                                rhs: zero,
                            },
                        ],
                        branch(test.0, 1, 2),
                    ),
                    block(
                        1,
                        vec![],
                        vec![SsaInstr::ConstSmall { dst: seven, val: 7 }],
                        SsaTerm::Return(vec![seven]),
                    ),
                    block(
                        2,
                        vec![],
                        vec![],
                        SsaTerm::TailCallDirect {
                            callee: FuncId(1),
                            args: params.clone(),
                        },
                    ),
                ],
            },
            safepoints: vec![
                lower_rt::Safepoint { block: 0, instr: 0, line: 0, roots: vec![] },
                lower_rt::Safepoint { block: 2, instr: 0, line: 0, roots: vec![] },
            ],
        };
        // caller(T) -> callee(0, ..., 0), ... (SITES times), T. The entry check lets a caller
        // with non-leaf calls take the direct tier.
        let root = |instr| lower_rt::Safepoint {
            block: 0,
            instr,
            line: 0,
            roots: vec![(ValId(0), GcRootKind::TaggedTerm)],
        };
        let arg = ValId(1);
        let mut instrs = vec![
            SsaInstr::RedsCheck { cost: 1 },
            SsaInstr::ConstSmall { dst: arg, val: 0 },
        ];
        let mut val_types = vec![ssa::ValType::Term, ssa::ValType::I64];
        let mut safepoints = vec![root(0)];
        for i in 0..SITES {
            safepoints.push(root(instrs.len() as u32));
            instrs.push(SsaInstr::CallDirect {
                dsts: vec![ValId(2 + i)],
                callee: FuncId(1),
                args: vec![arg; ARITY as usize],
                exc: None,
            });
            val_types.push(ssa::ValType::I64);
        }
        let caller = LowFunction {
            ssa: SsaFunction {
                id: FuncId(0),
                mod_atom: module,
                fun_atom: module + 1,
                arity: 1,
                conv: CallConv::Boxed,
                param_types: vec![ssa::ValType::Term],
                ret_types: vec![ssa::ValType::Term],
                val_types,
                blocks: vec![block(0, vec![ValId(0)], instrs, SsaTerm::Return(vec![ValId(0)]))],
            },
            safepoints,
        };
        let program = LowProgram {
            atom_table: atoms,
            functions: vec![caller, callee],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        let object = super::super::compile(
            &program,
            vec![],
            &CompileOptions {
                tier: Tier::Direct,
                ..CompileOptions::default()
            },
        )
        .unwrap();
        // The sites still evaluate the base clause: block (result i32); i32.const 0.
        let guard = [0x02, I32 as u8, 0x41, 0x00];
        let guards = object.windows(guard.len()).filter(|w| *w == guard).count();
        assert!(guards >= SITES as usize, "{guards} base clause guards");
    }

    #[test]
    fn allocation_or_a_call_ends_the_search() {
        for instr in [
            SsaInstr::MakeCons {
                dst: ValId(2),
                head: ValId(0),
                tail: ValId(0),
            },
            SsaInstr::CallDirect {
                dsts: vec![ValId(2)],
                callee: FuncId(0),
                args: vec![ValId(0)],
                exc: None,
            },
        ] {
            let f = function(
                vec![
                    (vec![test(PrimOp::TypeTest(TypeTest::Nil))], branch(1, 1, 1)),
                    (vec![instr], SsaTerm::Return(vec![ValId(2)])),
                ],
                3,
            );
            assert!(clause(&f).is_none());
        }
    }
}
