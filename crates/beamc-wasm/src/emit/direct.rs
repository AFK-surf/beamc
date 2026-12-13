//! The direct calling convention shares instruction and frame emission with
//! Scheme S. Only a CPS entry adapter can start a chain of host calls.

use super::*;

const BUDGET: u32 = 2;
pub(super) const ST: u32 = 3;
const ARGS: u32 = 4;

pub(super) const SUSPENDED: u64 = EXEC_SUSPENDED as u64;
/// What stress builds write into a new frame header before its first site.
pub(super) const SITE_POISON: u32 = beamc_wasm_abi::MAX_SITE_ID + 1;
const _: () = assert!(
    SITE_POISON < beamc_wasm_abi::SITE_OLD_ROOTS
        && SITE_POISON != SITE_CHUNK_LINK
        && SITE_POISON != beamc_wasm_abi::SITE_NONE
);
const REWIND: u64 = 2;
pub(super) const EXCEPTION: u64 = 3;
const FIRST_STATE: u64 = 4;

// Weight uses conservative host stack units, including Liftoff frame overhead,
// locals, and outgoing operands. A terminal callee can add at most W_CAP.
const FULL: u32 = 2048;
const W_CAP: u32 = 512;
const _: () = assert!(W_CAP <= FULL);

/// A boxed wrapper whose entry block charges reductions, unboxes small
/// integer parameters and tail-calls a worker with the same results.
pub(super) struct Forwarder {
    target: FuncId,
    cost: u32,
    /// The wrapper parameter passed as each worker argument, and whether the
    /// wrapper unboxes it first.
    args: Vec<(usize, bool)>,
}

pub(super) fn forwarder(f: &SsaFunction) -> Option<Forwarder> {
    let block = f.blocks.first()?;
    let SsaTerm::TailCallDirect { callee, args } = &block.term else {
        return None;
    };
    if *callee == f.id {
        return None;
    }
    let mut instrs = block
        .instrs
        .iter()
        .skip_while(|instr| matches!(instr, SsaInstr::Line { .. }));
    let Some(SsaInstr::RedsCheck { cost }) = instrs.next() else {
        return None;
    };
    let mut unboxed = Vec::new();
    for instr in instrs {
        match instr {
            SsaInstr::Line { .. } => {}
            SsaInstr::UnboxI64 { dst, src, .. }
                if lower_rt::val_type(f, *src) == ssa::ValType::Term =>
            {
                unboxed.push((*dst, block.params.iter().position(|p| p == src)?));
            }
            _ => return None,
        }
    }
    if unboxed.is_empty() {
        return None;
    }
    let args = args
        .iter()
        .map(|arg| match unboxed.iter().find(|(dst, _)| dst == arg) {
            Some(&(_, param)) => Some((param, true)),
            None => block
                .params
                .iter()
                .position(|p| p == arg)
                .map(|param| (param, false)),
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Forwarder {
        target: *callee,
        cost: *cost,
        args,
    })
}

/// The worker path never reads `dst`: it reaches the worker only unboxed,
/// and the wrapper call is its only use. The wrapper path alone boxes it.
fn box_only_unboxed(fast: &[FastArg], call_args: &[ValId], dst: ValId, uses: usize) -> bool {
    let unboxed = fast
        .iter()
        .any(|arg| matches!(arg, FastArg::Unbox(v, _) if *v == dst));
    let passed_boxed = fast
        .iter()
        .any(|arg| matches!(arg, FastArg::Pass(v) if *v == dst));
    let call_uses = call_args.iter().filter(|&&arg| arg == dst).count();
    unboxed && !passed_boxed && call_uses > 0 && uses == call_uses
}

#[derive(Clone, Copy)]
enum FastArg {
    Pass(ValId),
    /// A tagged small integer. The second value is its unboxed source when
    /// the caller boxed it with BoxI64.
    Unbox(ValId, Option<ValId>),
}

/// A direct call of a forwarder that calls its worker when every unboxed
/// argument is a small integer.
#[derive(Clone)]
pub(super) struct ForwardCall {
    worker: Func,
    target: FuncId,
    cost: u32,
    args: Vec<FastArg>,
    /// A `HeapCheck(2)` and the `BoxI64` it reserves for, moved to the
    /// wrapper call.
    sunk: Option<(usize, usize)>,
}

pub(super) fn frame_weight(
    global: &ProgramState<'_>,
    f: &SsaFunction,
    graph: &Graph,
    recovery: &[bool],
) -> Option<u32> {
    // Large CPS suffixes duplicate most of their instructions in a direct
    // body. Keep those in Scheme S to limit the linked code size.
    const MAX_RECOVERY_OPS: usize = 32;
    let recovery_ops: usize = graph
        .nodes
        .iter()
        .zip(recovery)
        .filter(|(_, reachable)| **reachable)
        .map(|(node, _)| node.end - node.start + 1)
        .sum();
    if recovery_ops > MAX_RECOVERY_OPS {
        return None;
    }
    let mut uses = Vec::new();
    let mut values = Vec::new();
    let mut operands = f.ret_types.len() + 1;
    let mut clause_locals = 0;
    for bb in &f.blocks {
        values.extend_from_slice(&bb.params);
        for instr in &bb.instrs {
            uses.clear();
            lower_rt::instr_uses(instr, &mut uses);
            values.extend_from_slice(&uses);
            lower_rt::instr_defs(instr, &mut values);
            let returns = if let SsaInstr::CallDirect { callee, .. } = instr {
                let forwarder = global.forwarders.get(&callee.0);
                if let Some(forwarder) = forwarder {
                    operands = operands.max(forwarder.args.len() + ARGS as usize);
                }
                // A call site may evaluate the callee's base clause in this body, in locals
                // of its own (`base_guard`): directly, or the worker's through a forwarder.
                clause_locals += [Some(callee.0), forwarder.map(|w| w.target.0)]
                    .into_iter()
                    .flatten()
                    .filter_map(|id| global.clause_locals.get(&id))
                    .max()
                    .copied()
                    .unwrap_or(0);
                global.function(*callee).ret_types.len() + 1
            } else {
                0
            };
            operands = operands.max(uses.len() + ARGS as usize).max(returns);
        }
        uses.clear();
        lower_rt::term_uses(&bb.term, &mut uses);
        values.extend_from_slice(&uses);
        operands = operands.max(uses.len() + ARGS as usize);
    }
    values.sort_unstable();
    values.dedup();
    // Include scratch locals, common intermediate operands, and frame
    // bookkeeping. Only values present in the function, and those of the base
    // clauses its call sites evaluate, can get Wasm locals.
    let weight = 32 + ARGS as usize + f.param_types.len() + values.len() + clause_locals + operands;
    (weight <= W_CAP as usize).then_some(weight as u32)
}

impl Code {
    pub(super) fn sync_in(&mut self, st: u32) {
        self.ctx_load(I64, CTX_OFF_REDS_LEFT);
        for (bound, comparison) in [(i32::MIN, 0x53), (i32::MAX, 0x55)] {
            self.set(st);
            self.const_i64(bound as i64 as u64);
            self.get(st);
            self.get(st);
            self.const_i64(bound as i64 as u64);
            self.raw(&[comparison, 0x1b]); // i64.lt_s/gt_s; select
        }
        self.const_i64(32);
        self.byte(0x86); // i64.shl
        self.ctx_load(I32, CTX_OFF_HEAP_TOP);
        self.raw(&[0xad, 0x84]); // i64.extend_i32_u; i64.or
        self.set(st);
    }

    pub(super) fn sync_out(&mut self, st: u32) {
        self.get(CTX);
        self.get(st);
        self.byte(0xa7); // i32.wrap_i64
        self.store(I32, CTX_OFF_HEAP_TOP as u32);
        self.get(CTX);
        self.get(st);
        self.const_i64(32);
        self.byte(0x87); // i64.shr_s
        self.store(I64, CTX_OFF_REDS_LEFT as u32);
    }

    pub(super) fn charge_packed(&mut self, cost: u32) {
        self.get(ST);
        self.const_i64(u64::from(cost) << 32);
        self.byte(0x7d); // i64.sub
        self.set(ST);
    }
}

/// Share the state boundary with helpers and adapters. Keeping the signed
/// clamp out of each call site also bounds the cold code size.
pub(super) struct StateBoundary {
    pack: Func,
    unpack: Func,
}

impl StateBoundary {
    pub(super) fn new(object: &mut Object) -> Self {
        let pack = object.function("beamw_pack_state", &[I32], &[I64]);
        let mut code = Code::default();
        code.sync_in(1);
        code.get(1);
        object.define(pack, &[I64], code);

        let unpack = object.function("beamw_unpack_state", &[I32, I64], &[]);
        let mut code = Code::default();
        code.sync_out(1);
        object.define(unpack, &[], code);

        Self { pack, unpack }
    }

    pub(super) fn sync_in(&self, code: &mut Code, state: u32) {
        code.get(CTX);
        code.call(self.pack);
        code.set(state);
    }

    pub(super) fn sync_out(&self, code: &mut Code, state: u32) {
        code.get(CTX);
        code.get(state);
        code.call(self.unpack);
    }
}

pub(super) fn emit<'a>(
    global: &mut ProgramState<'a>,
    plans: &[PlannedFunction],
    low: &'a LowFunction,
    plan: &PlannedFunction,
    constant: &[Option<u64>],
    func: Func,
) -> Result<(), CompileError> {
    let f = &low.ssa;
    if plan.weight.is_some() {
        for block in &f.blocks {
            if let SsaTerm::TailCallDirect { callee, .. } = &block.term {
                if global.function(*callee).ret_types != f.ret_types {
                    return Err(error("mismatched direct tail-call result types"));
                }
            }
        }
        emit_adapter(global, f, plan, func);
    }
    if let Some((entry, _)) = plan.enter {
        let mut b = Code::default();
        b.get(CTX);
        if plan.weight.is_none() {
            b.get(SP);
        }
        for &value in &plan.inputs[0] {
            reload_value(&mut b, f, plan, (0, u32::MAX as usize), value);
        }
        let locals = if plan.weight.is_some() {
            resume_adapter(&mut b, &mut global.object, f, plan)
        } else {
            b.const_i32(1); // Scheme S reuses the stub's frame
            b.return_call(plan.entry);
            Vec::new()
        };
        global.object.define(entry, &locals, b);
    }

    let param_count = ARGS as usize + f.param_types.len();
    let mut e = Emitter::new(
        global,
        plans,
        plan,
        f,
        constant,
        0,
        BodyKind::Direct,
        param_count,
        StateUse::default(),
    );
    if e.global.stress_gc {
        // Checks the entry invariants that pop_frame_now relies on: the
        // caller's frame header is not a chunk link, and a framed body's
        // caller has published a site there.
        e.b.get(SP);
        e.b.load(I32, SITE);
        e.b.const_i32(SITE_CHUNK_LINK);
        e.b.byte(0x46); // i32.eq
        if plan.frame != 0 {
            e.b.get(SP);
            e.b.load(I32, SITE);
            e.b.const_i32(SITE_POISON);
            e.b.raw(&[0x46, 0x72]); // i32.eq; i32.or
        }
        e.b.open(0x04);
        e.b.byte(0x00); // unreachable
        e.b.byte(0x0b);
    }
    if plan.frame != 0 {
        if plan.frame_at == Some(0) {
            e.allocate_frame(None);
        } else {
            e.frame_live = false;
        }
    }
    e.reload_direct_heap_limit();
    for (i, &arg) in plan.inputs[0].iter().enumerate() {
        e.local_indices.insert(arg, ARGS + i as u32);
    }

    let entry_cost = match f.blocks[0].instrs.first() {
        Some(SsaInstr::RedsCheck { cost }) if !plan.elide_reds => Some(*cost),
        _ => None,
    };
    if let Some(weight) = plan.weight {
        assert!(weight <= W_CAP && W_CAP <= FULL);
        if plan.nested || matches!(e.global.tier, Tier::MinBudget) {
            e.b.get(BUDGET);
            e.b.const_i32(weight);
            e.b.byte(0x49); // i32.lt_u
            e.b.open(0x04);
            e.rewind_at_entry(entry_cost);
            e.b.byte(0x0b);
        }
        e.plan_forward_calls();
        e.work.push(Work::Tree(0));
        e.emit_regions()?;
        assert!(e.param_count + e.local_types.len() <= weight as usize);
        e.b.byte(0x00); // structured branches exhaust the direct body
    } else {
        e.rewind_at_entry(entry_cost);
    }
    e.global.object.define(func, &e.local_types, e.b);
    Ok(())
}

fn emit_adapter(
    global: &mut ProgramState<'_>,
    f: &SsaFunction,
    plan: &PlannedFunction,
    direct: Func,
) {
    let params = 2 + f.param_types.len() as u32 + u32::from(plan.leaf.is_none());
    let status = params;
    let deep_sp = params + 1;
    let xentry = params + 2;
    let first_result = params + 3;
    let mut locals = vec![I64, I32, I32];
    locals.extend(f.ret_types.iter().copied().map(ty));

    let mut b = Code::default();
    global.boundary.sync_in(&mut b, status);
    b.get(CTX);
    b.get(SP);
    b.const_i32(FULL);
    b.get(status);
    for i in 0..f.param_types.len() as u32 {
        b.get(2 + i);
    }
    b.call(direct);
    b.set(status);
    for i in (0..f.ret_types.len() as u32).rev() {
        b.set(first_result + i);
    }

    b.get(status);
    b.const_i64(FIRST_STATE);
    b.byte(0x5a); // i64.ge_u
    b.open(0x04);
    global.boundary.sync_out(&mut b, status);
    b.get(CTX);
    b.get(SP);
    for i in 0..f.ret_types.len() as u32 {
        b.get(first_result + i);
    }
    b.get(SP);
    b.load(I32, CONT);
    b.return_call_indirect(plan.returns.sig);
    b.byte(0x0b);

    b.get(status);
    b.const_i64(SUSPENDED);
    b.byte(0x51);
    b.open(0x04);
    b.const_i32(EXEC_SUSPENDED as u32);
    b.byte(0x0f);
    b.byte(0x0b);

    b.get(status);
    b.const_i64(REWIND);
    b.byte(0x51);
    b.open(0x04);
    b.ctx_load(I32, CTX_OFF_SAVED_SP);
    b.set(deep_sp);
    b.global_get(global.pending_xentry);
    b.tee(xentry);
    b.open(0x04);
    b.const_i32(0);
    b.global_set(global.pending_xentry);
    b.get(CTX);
    b.get(deep_sp);
    b.get(xentry);
    b.return_call_indirect(global.xentry);
    b.byte(0x0b);
    b.get(CTX);
    b.get(deep_sp);
    b.const_i64(0);
    b.get(deep_sp);
    b.load(I32, CONT);
    let retry = global.object.signature(&[I32, I32, I64], &[I32]);
    b.return_call_indirect(retry);
    b.byte(0x0b);

    b.get(CTX);
    b.get(SP);
    b.failure_values(&f.ret_types);
    b.get(SP);
    b.load(I32, CONT);
    b.return_call_indirect(plan.returns.sig);
    global.object.define(plan.entry, &locals, b);
}

/// The continuation has placed ctx and the saved arguments on the operand
/// stack. Keep them while popping the frame and placing the restored SP.
pub(super) fn resume_adapter(
    b: &mut Code,
    object: &mut Object,
    f: &SsaFunction,
    plan: &PlannedFunction,
) -> Vec<V> {
    let locals: Vec<_> = f.param_types.iter().copied().map(ty).collect();
    for i in (0..locals.len()).rev() {
        b.set(3 + i as u32);
    }
    pop_resume_frame(b, object, plan.frame);
    b.get(SP);
    for i in 0..locals.len() {
        b.get(3 + i as u32);
    }
    plan.new_frame(b);
    b.return_call(plan.entry);
    locals
}

pub(super) fn pop_resume_frame(b: &mut Code, object: &mut Object, frame: u32) {
    if frame == 0 {
        return;
    }
    // ops::elide_entry_reds keeps a frame on every tail caller, so one shrink suffices.
    b.get(SP);
    b.const_i32(frame);
    b.byte(0x6a); // i32.add
    b.tee(SP);
    b.load(I32, SITE);
    b.const_i32(SITE_CHUNK_LINK);
    b.byte(0x46);
    b.open(0x04);
    shrink(b, object);
    b.byte(0x0b);
}

fn shrink(b: &mut Code, object: &mut Object) {
    let helper = object.import(SYM_STACK_SHRINK, &[I32, I32], &[I32]);
    b.get(CTX);
    b.get(SP);
    b.call(helper);
    b.set(SP);
}

impl Emitter<'_, '_> {
    /// Selects the direct calls that may enter a forwarder's worker, and the
    /// heap checks that move to their wrapper calls.
    fn plan_forward_calls(&mut self) {
        let f = self.f;
        let mut boxed = BTreeMap::new();
        let mut uses = vec![0usize; f.val_types.len()];
        let mut operands = Vec::new();
        for bb in &f.blocks {
            for instr in &bb.instrs {
                if let SsaInstr::BoxI64 { dst, src } = instr {
                    boxed.insert(*dst, *src);
                }
                operands.clear();
                lower_rt::instr_uses(instr, &mut operands);
                for val in &operands {
                    uses[val.0 as usize] += 1;
                }
            }
            operands.clear();
            lower_rt::term_uses(&bb.term, &mut operands);
            for val in &operands {
                uses[val.0 as usize] += 1;
            }
        }
        for (block, bb) in f.blocks.iter().enumerate() {
            for (index, instr) in bb.instrs.iter().enumerate() {
                let SsaInstr::CallDirect { callee, args, .. } = instr else {
                    continue;
                };
                let Some(forwarder) = self.global.forwarders.get(&callee.0) else {
                    continue;
                };
                let worker = &self.plans[self.global.indexes[&forwarder.target.0]];
                let (Some(direct), Some(_)) = (worker.direct, worker.weight) else {
                    continue;
                };
                let wrapper = self.global.function(*callee);
                let target = self.global.function(forwarder.target);
                if target.ret_types != wrapper.ret_types
                    || target.param_types.len() != forwarder.args.len()
                {
                    continue;
                }
                let fast: Vec<_> = forwarder
                    .args
                    .iter()
                    .map(|&(param, unbox)| {
                        let arg = args[param];
                        if unbox {
                            FastArg::Unbox(arg, boxed.get(&arg).copied())
                        } else {
                            FastArg::Pass(arg)
                        }
                    })
                    .collect();
                let mismatched = fast.iter().zip(&target.param_types).any(|(arg, &typ)| {
                    typ != match *arg {
                        FastArg::Unbox(..) => ssa::ValType::I64,
                        FastArg::Pass(val) => lower_rt::val_type(f, val),
                    }
                });
                if mismatched {
                    continue;
                }

                // The HeapCheck reserves exactly the BoxI64 words, which only
                // this wrapper call uses, and no other safepoint intervenes.
                let preceding = |end: usize| {
                    bb.instrs[..end]
                        .iter()
                        .rposition(|instr| !matches!(instr, SsaInstr::Line { .. }))
                };
                let sunk = preceding(index).and_then(|bx| {
                    let SsaInstr::BoxI64 { dst, .. } = bb.instrs[bx] else {
                        return None;
                    };
                    let hc = preceding(bx)?;
                    let SsaInstr::HeapCheck { words: 2 } = bb.instrs[hc] else {
                        return None;
                    };
                    let safepoints = &self.plan.safepoints;
                    let at = safepoints
                        .partition_point(|r| (r.block as usize, r.instr as usize) < (block, index));
                    let live_across = safepoints.get(at).is_some_and(|sp| {
                        (sp.block as usize, sp.instr as usize) == (block, index)
                            && sp.roots.iter().any(|&(root, _)| root == dst)
                    });
                    (!self.global.stress_gc
                        && box_only_unboxed(&fast, args, dst, uses[dst.0 as usize])
                        && !live_across
                        && lower_rt::alloc_words(f, &bb.instrs[bx]) == 2)
                        .then_some((hc, bx))
                });
                if let Some((hc, bx)) = sunk {
                    self.sunk.push((block, hc));
                    self.sunk.push((block, bx));
                }
                self.forward_calls.insert(
                    (block, index),
                    ForwardCall {
                        worker: direct,
                        target: forwarder.target,
                        cost: forwarder.cost,
                        args: fast,
                        sunk,
                    },
                );
            }
        }
        self.sunk.sort_unstable();
    }

    /// Pushes the context, stack, host budget and state of a direct call.
    fn direct_call_prefix(&mut self) {
        self.b.get(CTX);
        self.b.get(SP);
        if matches!(self.global.tier, Tier::MinBudget) {
            self.b.const_i32(0);
        } else {
            self.b.get(BUDGET);
            self.b
                .const_i32(self.plan.weight.expect("direct frame weight"));
            self.b.byte(0x6b); // i32.sub
        }
        self.b.get(ST);
    }

    /// Calls a forwarder's worker when every unboxed argument is a small
    /// integer and the wrapper's reduction check would pass. Otherwise runs
    /// the moved heap check and calls the wrapper. Both callees return the
    /// same values, which the caller handles once.
    fn forward_call(&mut self, call: ForwardCall, wrapper: Func, args: &[ValId], dsts: &[ValId]) {
        let mut guarded = Vec::new();
        for arg in &call.args {
            let FastArg::Unbox(term, source) = *arg else {
                continue;
            };
            if guarded.contains(&term) {
                continue;
            }
            if let Some(source) = source {
                let local = if self.plan.remat[source.0 as usize].is_some() {
                    self.get(source);
                    self.b.set(self.i64_temp);
                    self.i64_temp
                } else {
                    self.value_local(source)
                };
                self.fits_small(local);
            } else {
                self.get(term);
                self.b.const_i64(TAG_SMALL_MASK);
                self.b.byte(0x83); // i64.and
                self.b.const_i64(TAG_SMALL);
                self.b.byte(0x51); // i64.eq
            }
            if !guarded.is_empty() {
                self.b.byte(0x71); // i32.and
            }
            guarded.push(term);
        }
        // The wrapper's entry check yields when its charge leaves no
        // reductions. That call keeps the same yield point and retry.
        self.b.get(ST);
        self.b.const_i64((u64::from(call.cost) + 1) << 32);
        self.b.byte(0x59); // i64.ge_s
        self.b.byte(0x71); // i32.and
        self.open(0x04, None);
        self.b.charge_packed(call.cost);
        let base_args: Vec<_> = call
            .args
            .iter()
            .map(|arg| match *arg {
                FastArg::Pass(val) | FastArg::Unbox(_, Some(val)) => base::BaseArg::Val(val),
                FastArg::Unbox(term, None) => base::BaseArg::Untag(term),
            })
            .collect();
        let base = self.base_guard(call.target, &base_args);
        if let Some((result, cost)) = base {
            self.base_hit(result, cost, dsts);
            // The shared status check below reads the state as a callee's return.
            self.b.get(ST);
            self.b.set(self.result_local);
            self.b.byte(0x05);
        }
        self.direct_call_prefix();
        for arg in &call.args {
            match *arg {
                FastArg::Pass(val) | FastArg::Unbox(_, Some(val)) => self.get(val),
                FastArg::Unbox(term, None) => {
                    self.get(term);
                    self.b.const_i64(u64::from(SMALL_SHIFT));
                    self.b.byte(0x87); // i64.shr_s
                }
            }
        }
        self.b.call(call.worker);
        self.b.set(self.result_local);
        for &dst in dsts.iter().rev() {
            self.put(dst);
        }
        if base.is_some() {
            self.b.byte(0x0b);
            self.labels.pop();
        }
        self.b.byte(0x05);
        if let Some((hc, bx)) = call.sunk {
            let index = self.index;
            let SsaInstr::BoxI64 { dst, src } = self.f.blocks[self.block].instrs[bx] else {
                unreachable!("a moved heap check reserves for BoxI64");
            };
            // heap_check spills, publishes and reloads the roots of its own
            // site at `hc`. The call's roots are spilled again and its SITE
            // restored below, after the index returns to the call.
            self.index = hc;
            self.heap_check(2);
            self.index = bx;
            self.box_i64(dst, src);
            self.index = index;
            // A collection moved the call's roots and replaced its site.
            for i in 0..self.site_roots().len() {
                self.spill(self.site_roots()[i].0);
            }
            self.b.get(SP);
            self.b.const_i32(self.plan.sites[&(self.block, self.index)]);
            self.b.store(I32, SITE);
        }
        self.direct_call_prefix();
        for &arg in args {
            self.get(arg);
        }
        self.b.call(wrapper);
        self.b.set(self.result_local);
        for &dst in dsts.iter().rev() {
            self.put(dst);
        }
        self.b.byte(0x0b);
        self.labels.pop();
    }

    pub(super) fn sync_in(&mut self) {
        if self.is_direct() {
            self.global.boundary.sync_in(&mut self.b, ST);
            self.reload_direct_heap_limit();
        } else {
            self.state.reload(&mut self.b);
        }
    }

    fn reload_direct_heap_limit(&mut self) {
        if let Some(limit) = self.direct_heap_limit {
            self.b.ctx_load(I32, CTX_OFF_HEAP_LIMIT);
            self.b.set(limit);
        }
    }

    pub(super) fn sync_out(&mut self) {
        if self.is_direct() {
            self.global.boundary.sync_out(&mut self.b, ST);
        } else {
            self.state.sync(&mut self.b);
        }
    }

    pub(super) fn return_status(&mut self, status: u64) {
        self.b.failure_values(&self.f.ret_types);
        self.b.const_i64(status);
        self.b.byte(0x0f);
    }

    fn rewind_at_entry(&mut self, cost: Option<u32>) {
        let allocated = self.enter_cold_frame();
        if let Some(cost) = cost {
            // The retry credits back the charge it normally retries after a yield.
            self.b.charge_packed(cost);
            for &value in &self.plan.live[0] {
                self.spill(value);
            }
            self.write_continuation(self.plan.resumes[0].expect("entry retry"));
            self.save_site();
        } else {
            let (entry, site) = self.plan.enter.expect("unmetered entry retry");
            for &value in &self.plan.inputs[0] {
                self.b.get(SP);
                self.get(value);
                let off = spill_offset(&self.plan.site_slots[&(0, u32::MAX as usize)], value);
                self.b.store(ty(self.val(value)), off);
            }
            self.write_continuation(entry);
            self.b.publish(site);
            self.sync_out();
        }
        self.return_status(REWIND);
        // The rewound frame belongs to the CPS retry.
        self.frame_live &= !allocated;
    }

    pub(super) fn pop_direct_frame(&mut self) {
        if self.frame_live {
            self.pop_frame_now();
        }
    }

    /// Pops the direct frame regardless of the tracked emission state. A
    /// direct body never starts at a chunk link, and its caller has published
    /// a site in the header above its frame (see `docs/WASM_BACKEND.md`). A
    /// link above the frame therefore means that the frame started its chunk.
    pub(super) fn pop_frame_now(&mut self) {
        if self.plan.frame == 0 {
            return;
        }
        self.b.get(SP);
        self.b.const_i32(self.plan.frame);
        self.b.byte(0x6a);
        self.b.tee(SP);
        self.b.load(I32, SITE);
        self.b.const_i32(SITE_CHUNK_LINK);
        self.b.byte(0x46); // i32.eq
        self.b.open(0x04);
        shrink(&mut self.b, &mut self.global.object);
        self.b.byte(0x0b);
    }

    pub(super) fn resume_entry(&mut self, args: &[ValId]) {
        self.sync_out();
        pop_resume_frame(&mut self.b, &mut self.global.object, self.plan.frame);
        self.b.get(CTX);
        self.b.get(SP);
        for (i, &val) in self.plan.inputs[0].iter().enumerate() {
            self.get(args.get(i).copied().unwrap_or(val));
        }
        self.plan.new_frame(&mut self.b);
        self.b.return_call(self.plan.entry);
    }

    pub(super) fn tail_direct(&mut self, callee: FuncId, args: &[ValId]) {
        let target = &self.plans[self.global.indexes[&callee.0]];
        self.pop_frame();
        self.b.get(CTX);
        self.b.get(SP);
        if let Some(leaf) = target.leaf {
            for &arg in args {
                self.get(arg);
            }
            self.b.call(leaf);
            self.b.get(ST);
            self.b.byte(0x0f);
        } else {
            self.b.get(BUDGET);
            self.b.get(ST);
            for &arg in args {
                self.get(arg);
            }
            self.b
                .return_call(target.direct.expect("tail target has direct ABI"));
        }
    }

    pub(super) fn call_direct(
        &mut self,
        callee: FuncId,
        args: &[ValId],
        dsts: &[ValId],
        exc: Option<BlockId>,
        resume: NodeId,
    ) -> Check {
        let target = &self.plans[self.global.indexes[&callee.0]];
        assert!(self.frame_live, "direct call without a frame");
        self.clear_exception_for(callee);
        let base_args: Vec<_> = args.iter().map(|&arg| base::BaseArg::Val(arg)).collect();
        let base = self.base_guard(callee, &base_args);
        if let Some((result, cost)) = base {
            self.base_hit(result, cost, dsts);
            if exc.is_some() {
                self.b.const_i32(0);
                self.b.set(self.i32_aux);
            }
            self.b.byte(0x05);
        }
        for i in 0..self.site_roots().len() {
            self.spill(self.site_roots()[i].0);
        }
        self.b.get(SP);
        self.b.const_i32(self.plan.sites[&(self.block, self.index)]);
        self.b.store(I32, SITE);
        let wrapper = target.direct.expect("non-leaf target has direct ABI");
        if let Some(call) = self.forward_calls.remove(&(self.block, self.index)) {
            self.forward_call(call, wrapper, args, dsts);
        } else {
            self.direct_call_prefix();
            for &arg in args {
                self.get(arg);
            }
            self.b.call(wrapper);
            self.b.set(self.result_local);
            for &dst in dsts.iter().rev() {
                self.put(dst);
            }
        }

        self.b.get(self.result_local);
        self.b.const_i64(FIRST_STATE);
        self.b.byte(0x54); // i64.lt_u
        self.b.open(0x04);
        self.b.get(self.result_local);
        self.b.const_i64(EXCEPTION);
        self.b.byte(0x54);
        self.b.open(0x04);
        let continuation = self.plan.regions[resume].expect("direct call recovery continuation");
        self.materialize(resume, continuation);
        self.b.failure_values(&self.f.ret_types);
        self.b.get(self.result_local);
        self.b.byte(0x0f);
        self.b.byte(0x0b);
        if exc.is_some() {
            self.sync_in();
            self.b.const_i32(1);
            self.b.set(self.i32_aux);
        } else {
            // The throwing callee already synchronized the context.
            self.pop_frame();
            self.return_status(EXCEPTION);
        }
        self.b.byte(0x05);
        self.b.get(self.result_local);
        self.b.set(ST);
        if exc.is_some() {
            self.b.const_i32(0);
            self.b.set(self.i32_aux);
        }
        self.b.byte(0x0b);
        self.reload_roots();
        if base.is_some() {
            self.b.byte(0x0b);
            self.labels.pop();
        }
        if exc.is_some() {
            self.b.get(self.i32_aux);
            Check::Fail(exc)
        } else {
            Check::None
        }
    }

    /// Opens the branch of a call site whose callee's base clause applies.
    fn base_hit(&mut self, result: u32, cost: u32, dsts: &[ValId]) {
        self.open(0x04, None);
        if cost != 0 {
            self.b.charge_packed(cost);
        }
        self.b.get(result);
        self.put(dsts[0]);
    }

    pub(super) fn return_tail_bif(&mut self) {
        self.b.get(self.result_local);
        self.b.const_i64(TERM_THE_NON_VALUE);
        self.b.byte(0x51);
        self.b.open(0x04);
        self.propagate();
        self.b.byte(0x0b);
        self.pop_frame();
        self.b.get(self.result_local);
        self.b.get(ST);
        self.b.byte(0x0f);
    }

    pub(super) fn direct_call_or_helper(&mut self, instr: &SsaInstr, resume: NodeId) -> Check {
        match instr {
            SsaInstr::CallDirect {
                callee,
                args,
                dsts,
                exc,
            } => self.call_direct(*callee, args, dsts, *exc, resume),
            SsaInstr::CallBif {
                mod_atom,
                fun_atom,
                args,
                ..
            } => self.dynamic_call(Dynamic::Bif(*mod_atom, *fun_atom), args, Some(resume)),
            SsaInstr::CallFun { fun_val, args, .. } => {
                self.dynamic_call(Dynamic::Fun(*fun_val), args, Some(resume))
            }
            SsaInstr::CallApply {
                mod_val,
                fun_val,
                args,
                ..
            } => self.dynamic_call(Dynamic::Apply(*mod_val, *fun_val), args, Some(resume)),
            SsaInstr::RecvWait {
                timeout,
                timeout_bb,
            } => {
                self.save_site();
                let helper = self.helper(
                    beamc_wasm_abi::Helper::RecvWait,
                    SYM_RECV_WAIT,
                    &[I32, I64, I64],
                );
                self.b.get(CTX);
                if let Some(timeout) = timeout {
                    self.get(*timeout);
                } else {
                    self.b.const_i64(TERM_THE_NON_VALUE);
                }
                self.b
                    .const_i64(u64::from(recv_wait_ignores_messages(self.f, self.block)));
                self.b.call(helper);
                self.suspend_at = Some(resume);
                self.after_helper();
                self.suspend_at = None;
                if let Some(timeout) = timeout_bb {
                    self.b.get(self.result_local);
                    self.b.raw(&[0x50, 0x45]);
                    Check::Fail(Some(*timeout))
                } else {
                    Check::None
                }
            }
            _ => unreachable!("only calls and suspend ops need a continuation"),
        }
    }

    pub(super) fn dynamic_result(&mut self, resume: Option<NodeId>) -> Check {
        if let Some(resume) = resume {
            self.suspend_at = Some(resume);
        }
        self.return_if_block();
        self.suspend_at = None;

        self.b.get(self.result_local);
        self.b.byte(0x50); // zero is an exception
        self.b.open(0x04);
        if resume.is_none() {
            self.pop_frame();
            self.return_status(EXCEPTION);
        }
        self.b.byte(0x05);
        if let Some(resume) = resume {
            self.materialize(resume, self.plan.regions[resume].unwrap());
        } else {
            self.pop_frame();
            self.b.publish_parent();
        }
        self.b.get(self.result_local);
        self.b.byte(0xa7);
        self.b.global_set(self.global.pending_xentry);
        self.return_status(REWIND);
        self.b.byte(0x0b);
        if resume.is_none() {
            self.b.byte(0x00);
            return Check::None;
        }
        self.sync_in();
        self.reload_roots();

        let instr = &self.f.blocks[self.block].instrs[self.index];
        let (dst, exc) = match instr {
            SsaInstr::CallBif { dst, exc, .. }
            | SsaInstr::CallFun { dst, exc, .. }
            | SsaInstr::CallApply { dst, exc, .. } => (*dst, *exc),
            _ => unreachable!("only a non-tail resolver can handle its failure"),
        };
        self.b.const_i64(TERM_THE_NON_VALUE);
        self.put(dst);
        self.b.const_i32(1);
        Check::Fail(exc)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::ssa::{CallConv, SsaBlock};

    fn wrapper(instrs: Vec<SsaInstr>, args: Vec<ValId>) -> SsaFunction {
        SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ssa::ValType::Term; 2],
            ret_types: vec![ssa::ValType::Term],
            val_types: vec![
                ssa::ValType::Term,
                ssa::ValType::Term,
                ssa::ValType::I64,
                ssa::ValType::I64,
            ],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0), ValId(1)],
                    instrs,
                    term: SsaTerm::TailCallDirect {
                        callee: FuncId(2),
                        args,
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![],
                    instrs: vec![],
                    term: SsaTerm::Unreachable,
                },
            ],
        }
    }

    fn unbox(dst: u32, src: u32) -> SsaInstr {
        SsaInstr::UnboxI64 {
            dst: ValId(dst),
            src: ValId(src),
            fail: BlockId(1),
        }
    }

    #[test]
    fn recognizes_an_unboxing_forwarder() {
        let f = wrapper(
            vec![
                SsaInstr::Line { line: 3 },
                SsaInstr::RedsCheck { cost: 2 },
                unbox(2, 1),
                SsaInstr::Line { line: 4 },
            ],
            vec![ValId(0), ValId(2), ValId(1)],
        );
        let forwarder = forwarder(&f).expect("forwarder");
        assert_eq!(forwarder.target, FuncId(2));
        assert_eq!(forwarder.cost, 2);
        assert_eq!(forwarder.args, [(0, false), (1, true), (1, false)]);
    }

    #[test]
    fn moves_a_box_only_when_the_worker_path_never_reads_it() {
        let (x, boxed) = (ValId(5), ValId(6));
        let worker = |dst| FastArg::Unbox(dst, Some(ValId(7)));
        // Wrapper argument 1 reaches the worker both unboxed and boxed.
        let fast = [FastArg::Pass(x), worker(boxed), FastArg::Pass(boxed)];
        assert!(!box_only_unboxed(&fast, &[x, boxed], boxed, 1));
        // The same box passed twice, once kept boxed for the worker.
        let fast = [worker(boxed), worker(boxed), FastArg::Pass(boxed)];
        assert!(!box_only_unboxed(&fast, &[boxed, boxed], boxed, 2));
        // Another use outside this call keeps the box.
        let fast = [FastArg::Pass(x), worker(boxed)];
        assert!(!box_only_unboxed(&fast, &[x, boxed], boxed, 2));
        assert!(box_only_unboxed(&fast, &[x, boxed], boxed, 1));
        let fast = [worker(boxed)];
        assert!(box_only_unboxed(&fast, &[boxed, boxed], boxed, 2));
    }

    #[test]
    fn rejects_wrappers_with_other_work() {
        let checked = vec![SsaInstr::RedsCheck { cost: 1 }, unbox(2, 1)];
        // No unboxing, no reduction check, extra work, a non-parameter
        // argument, or a self call keep the wrapper call.
        let cases = [
            wrapper(vec![SsaInstr::RedsCheck { cost: 1 }], vec![ValId(0)]),
            wrapper(vec![unbox(2, 1)], vec![ValId(2)]),
            wrapper(
                [
                    checked.clone(),
                    vec![SsaInstr::ConstSmall {
                        dst: ValId(3),
                        val: 1,
                    }],
                ]
                .concat(),
                vec![ValId(2)],
            ),
            wrapper(checked.clone(), vec![ValId(3)]),
        ];
        for f in &cases {
            assert!(forwarder(f).is_none());
        }
        let mut recursive = wrapper(checked, vec![ValId(2)]);
        recursive.id = FuncId(2);
        assert!(forwarder(&recursive).is_none());
    }
}
