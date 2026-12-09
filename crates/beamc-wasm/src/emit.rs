use alloc::{collections::BTreeMap, format, rc::Rc, vec, vec::Vec};
use core::mem::{offset_of, size_of};

use beamc_core::{
    abi::*,
    lower_rt::{self, LowFunction, LowProgram, BS_WEB_NONE},
    module_reflection::reflected_fun_ids_for_low,
    ssa::{self, BlockId, FuncId, SsaFunction, SsaInstr, SsaTerm, ValId},
    CompileError,
};
use beamc_wasm_abi::{
    FrameHeader, RootDesc, SiteDesc, SiteFlags, BLOCK, EXEC_SUSPENDED, ROOT_BINARY_MATCH_BASE,
    ROOT_RAW_HEAP_PTR, ROOT_TAGGED_TERM, SITE_CHUNK_LINK, SITE_FLAG_DEAD_FRAME, SITE_FLAG_TAIL,
    SYM_STACK_GROW, SYM_STACK_GROW_DIRECT, SYM_STACK_SHRINK,
};

use crate::{
    cfg::{direct_bif_key, splits_call, trapping_arith, Graph, NodeId},
    obj::{Code, Func, Global, Object, Sig, ValType},
    tables::{self, CompileOptions, Literals, ModuleReflection, Prims, TableInputs, Tier},
};

mod base;
mod bits;
mod direct;
mod ops;

type V = ValType;
use crate::obj::ValType::{F64, I32, I64};

const CTX: u32 = 0;
const SP: u32 = 1;
const CONT: u32 = offset_of!(FrameHeader, continuation) as u32;
const SITE: u32 = offset_of!(FrameHeader, site) as u32;
// V8 bounds the number of locals (including parameters) per Wasm function.
const MAX_WASM_LOCALS: usize = 50_000;
const SCRATCH_LOCALS: [V; 6] = [I32, I32, I64, I64, F64, I64];

fn ty(typ: ssa::ValType) -> V {
    match typ {
        ssa::ValType::Term | ssa::ValType::I64 | ssa::ValType::RawHeapPtr => I64,
        ssa::ValType::F64 => F64,
        ssa::ValType::Bool => I32,
    }
}

fn cps_params(rest: impl IntoIterator<Item = V>) -> Vec<V> {
    [I32, I32].into_iter().chain(rest).collect()
}

fn error(message: &str) -> CompileError {
    CompileError::new("wasm", message.into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stack_growth_propagates_through_frameless_tail_calls() {
        let nil = SsaInstr::ConstNil { dst: ValId(0) };
        let function = |id, instrs, term| LowFunction {
            ssa: SsaFunction {
                id: FuncId(id),
                mod_atom: 0,
                fun_atom: 0,
                arity: 0,
                conv: ssa::CallConv::Boxed,
                param_types: vec![],
                ret_types: vec![ssa::ValType::Term],
                blocks: vec![ssa::SsaBlock {
                    id: BlockId(0),
                    params: vec![],
                    instrs,
                    term,
                }],
                val_types: vec![ssa::ValType::Term],
            },
            safepoints: vec![],
        };
        let program = LowProgram {
            atom_table: vec![],
            functions: vec![
                function(
                    0,
                    vec![],
                    SsaTerm::TailCallDirect {
                        callee: FuncId(1),
                        args: vec![],
                    },
                ),
                function(1, vec![nil], SsaTerm::Return(vec![ValId(0)])),
                function(
                    2,
                    vec![SsaInstr::ConstNil { dst: ValId(0) }],
                    SsaTerm::Return(vec![ValId(0)]),
                ),
            ],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        assert_eq!(ops::nothrow(&program, [0, 0, 0].into_iter()), [true; 3]);
        assert_eq!(
            ops::nothrow(&program, [0, 16, 0].into_iter()),
            [false, false, true],
        );
    }

    #[test]
    fn local_limit_is_per_region_instead_of_per_ssa_function() {
        let mut atom_table: Vec<_> = ssa::WELL_KNOWN_ATOM_NAMES
            .iter()
            .map(|name| (*name).into())
            .collect();
        let mod_atom = atom_table.len() as u32;
        atom_table.extend(["local_limit".into(), "main".into()]);
        let count = MAX_WASM_LOCALS + 1;
        // Constants need no locals, so each value reads the tuple parameter.
        let tuple = ValId(count as u32);
        let values = (0..count).map(|i| ValId(i as u32));
        let mut program = LowProgram {
            atom_table,
            functions: vec![LowFunction {
                ssa: SsaFunction {
                    id: FuncId(0),
                    mod_atom,
                    fun_atom: mod_atom + 1,
                    arity: 1,
                    conv: ssa::CallConv::Boxed,
                    param_types: vec![ssa::ValType::Term],
                    ret_types: vec![ssa::ValType::Term],
                    blocks: vec![ssa::SsaBlock {
                        id: BlockId(0),
                        params: vec![tuple],
                        instrs: values
                            .map(|dst| SsaInstr::TupleGet { dst, tuple, idx: 0 })
                            .collect(),
                        term: SsaTerm::Return(vec![ValId((count - 1) as u32)]),
                    }],
                    val_types: vec![ssa::ValType::Term; count + 1],
                },
                safepoints: vec![],
            }],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        let options = CompileOptions::default();
        let err = compile(&program, Vec::new(), &options).unwrap_err();
        assert!(err.message.contains("exceeds 50000 Wasm locals"));

        let split = count / 2;
        program.functions[0].ssa.blocks[0]
            .instrs
            .insert(split, SsaInstr::RedsCheck { cost: 1 });
        program.functions[0].safepoints.push(lower_rt::Safepoint {
            block: 0,
            instr: split as u32,
            line: 0,
            roots: vec![],
        });
        let object = compile(&program, Vec::new(), &options).unwrap();
        assert!(object.starts_with(b"\0asm\x01\0\0\0"));
    }

    #[test]
    fn badarith_sink_publishes_a_distinct_dead_frame_site() {
        let mut atoms: Vec<_> = ssa::WELL_KNOWN_ATOM_NAMES
            .iter()
            .map(|name| (*name).into())
            .collect();
        let module = atoms.len() as u32;
        let function = module + 1;
        atoms.extend(["sink".into(), "unbox".into()]);
        let param = ValId(0);
        let program = LowProgram {
            atom_table: atoms,
            functions: vec![LowFunction {
                ssa: SsaFunction {
                    id: FuncId(0),
                    mod_atom: module,
                    fun_atom: function,
                    arity: 1,
                    conv: ssa::CallConv::Boxed,
                    param_types: vec![ssa::ValType::Term],
                    ret_types: vec![ssa::ValType::Term],
                    blocks: vec![ssa::SsaBlock {
                        id: BlockId(0),
                        params: vec![param],
                        instrs: vec![SsaInstr::Prim {
                            dsts: vec![ValId(1)],
                            op: ssa::PrimOp::FloatUnbox,
                            args: vec![param],
                            fail: None,
                        }],
                        term: SsaTerm::Return(vec![param]),
                    }],
                    val_types: vec![ssa::ValType::Term, ssa::ValType::F64],
                },
                safepoints: vec![lower_rt::Safepoint {
                    block: 0,
                    instr: 0,
                    line: 123,
                    roots: vec![(param, GcRootKind::TaggedTerm)],
                }],
            }],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        let object = compile(
            &program,
            vec![],
            &CompileOptions {
                tier: Tier::CpsOnly,
                stress_gc: true,
                ..CompileOptions::default()
            },
        )
        .unwrap();
        // One rooted site followed by one dead site with the same frame and
        // source position. The dead site has no entries in the root table.
        let site_table: Vec<_> = [
            2,
            1,
            16,
            0,
            0,
            1,
            module,
            function,
            1,
            123,
            16,
            SITE_FLAG_DEAD_FRAME.0,
            0,
            0,
            module,
            function,
            1,
            123,
            module,
        ]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
        assert!(object
            .windows(site_table.len())
            .any(|bytes| bytes == site_table));
        // In the Wasm body, site 1 is published as an immediate for stress
        // GC. Site 2 is assigned to a local, and the failed header test
        // branches to the outer block. The tail block publishes the selected
        // local to both site fields.
        let branch = [0x41, 2, 0x21]; // i32.const 2; local.set
        let exc_site = object
            .windows(6)
            .find_map(|bytes| {
                (bytes.starts_with(&branch) && bytes[4..] == [0x0d, 0]).then_some(bytes[3])
            })
            .expect("branch to the badarith sink");
        let publish = [
            0x20,
            SP as u8,
            0x20,
            exc_site,
            0x36,
            2,
            SITE as u8,
            0x20,
            CTX as u8,
            0x20,
            SP as u8,
            0x36,
            2,
            CTX_OFF_SAVED_SP as u8,
            0x20,
            CTX as u8,
            0x20,
            exc_site,
            0x36,
            2,
            CTX_OFF_SAVED_PC as u8,
        ];
        assert_eq!(
            object
                .windows(publish.len())
                .filter(|bytes| *bytes == publish)
                .count(),
            1
        );
    }

    #[test]
    fn constants_live_across_a_call_are_rematerialized_without_roots() {
        let mut atoms: Vec<_> = ssa::WELL_KNOWN_ATOM_NAMES
            .iter()
            .map(|name| (*name).into())
            .collect();
        let module = atoms.len() as u32;
        atoms.extend(["remat".into(), "caller".into(), "callee".into()]);
        let (param, atom, result, equal) = (ValId(0), ValId(1), ValId(2), ValId(3));
        let callee = |id| LowFunction {
            ssa: SsaFunction {
                id: FuncId(id),
                mod_atom: module,
                fun_atom: module + 2,
                arity: 1,
                conv: ssa::CallConv::Boxed,
                param_types: vec![ssa::ValType::Term],
                ret_types: vec![ssa::ValType::Term],
                blocks: vec![ssa::SsaBlock {
                    id: BlockId(0),
                    params: vec![param],
                    instrs: vec![SsaInstr::RedsCheck { cost: 2 }],
                    term: SsaTerm::Return(vec![param]),
                }],
                val_types: vec![ssa::ValType::Term],
            },
            safepoints: vec![lower_rt::Safepoint {
                block: 0,
                instr: 0,
                line: 0,
                roots: vec![(param, GcRootKind::TaggedTerm)],
            }],
        };
        let caller = LowFunction {
            ssa: SsaFunction {
                id: FuncId(0),
                mod_atom: module,
                fun_atom: module + 1,
                arity: 1,
                conv: ssa::CallConv::Boxed,
                param_types: vec![ssa::ValType::Term],
                ret_types: vec![ssa::ValType::Term],
                blocks: vec![ssa::SsaBlock {
                    id: BlockId(0),
                    params: vec![param],
                    instrs: vec![
                        SsaInstr::ConstAtom {
                            dst: atom,
                            atom_id: module,
                        },
                        SsaInstr::CallDirect {
                            dsts: vec![result],
                            callee: FuncId(1),
                            args: vec![param],
                            exc: None,
                        },
                        SsaInstr::CmpEq {
                            dst: equal,
                            lhs: result,
                            rhs: atom,
                        },
                    ],
                    term: SsaTerm::Return(vec![param]),
                }],
                val_types: vec![
                    ssa::ValType::Term,
                    ssa::ValType::Term,
                    ssa::ValType::Term,
                    ssa::ValType::Bool,
                ],
            },
            // LowSSA roots every live term, the constant included.
            safepoints: vec![lower_rt::Safepoint {
                block: 0,
                instr: 1,
                line: 7,
                roots: vec![
                    (param, GcRootKind::TaggedTerm),
                    (atom, GcRootKind::TaggedTerm),
                ],
            }],
        };
        assert!(remat_table(&caller.ssa)[atom.0 as usize].is_some());
        let program = LowProgram {
            atom_table: atoms,
            functions: vec![caller, callee(1)],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        };
        for tier in [Tier::CpsOnly, Tier::Direct, Tier::MinBudget] {
            let object = compile(
                &program,
                vec![],
                &CompileOptions {
                    tier,
                    ..CompileOptions::default()
                },
            )
            .unwrap();
            // The call site keeps one slot and one root, for the parameter.
            let site: Vec<_> = [16, 0, 0, 1, module, module + 1, 1, 7]
                .into_iter()
                .flat_map(u32::to_le_bytes)
                .collect();
            assert!(object.windows(site.len()).any(|bytes| bytes == site));
        }

        // A boxed float constant allocates, so it stays an ordinary value.
        let mut boxed = program.functions[0].ssa.clone();
        boxed.blocks[0].instrs[0] = SsaInstr::ConstFloatBits {
            dst: atom,
            bits: 1.5f64.to_bits(),
        };
        assert!(remat_table(&boxed)[atom.0 as usize].is_none());
        boxed.val_types[atom.0 as usize] = ssa::ValType::F64;
        assert!(remat_table(&boxed)[atom.0 as usize].is_some());
    }

    #[test]
    fn signed_space_checks_match_widened_address_checks() {
        // A heap arena and a stack chunk each fit within a signed Wasm
        // offset. Exercise the same gaps at both ends of linear memory.
        let mut rng = 0xcb08_u32;
        for base in [0u32, 0x7fff_fff8, 0xffff_fff8] {
            for gap in [0, 8, 16, 0x7fff_fff8] {
                let low = base.saturating_sub(gap);
                let high = low + gap;
                for (end, start) in [(high, low), (low, high)] {
                    for bytes in [0, 8, u64::from(gap), u64::from(gap) + 8, 1 << 31, 1 << 35] {
                        let signed =
                            bytes >= (1 << 31) || (end.wrapping_sub(start) as i32) < bytes as i32;
                        assert_eq!(signed, u64::from(end) < u64::from(start) + bytes);
                    }
                }
            }
        }
        for _ in 0..4096 {
            rng = rng.wrapping_mul(1664525).wrapping_add(1013904223);
            let gap = rng & 0x7fff_fff8;
            rng = rng.wrapping_mul(1664525).wrapping_add(1013904223);
            let start = rng.min(u32::MAX - gap);
            let end = start + gap;
            let bytes = (rng ^ gap) & 0xffff_fff8;
            let signed = bytes >= (1 << 31) || (end.wrapping_sub(start) as i32) < bytes as i32;
            assert_eq!(signed, u64::from(end) < u64::from(start) + u64::from(bytes));
        }
    }
}

#[derive(Clone, Copy)]
struct ReturnAbi {
    sig: Sig,
    link: Func,
}

struct PlannedFunction {
    entry: Func,
    graph: Graph,
    regions: Vec<Option<Func>>,
    cold_regions: Vec<Option<Func>>,
    cold_resumes: Vec<Option<Func>>,
    inputs: Vec<Vec<ValId>>,
    slotted_inputs: Vec<bool>,
    resumes: Vec<Option<Func>>,
    live: Vec<Vec<ValId>>,
    input_slots: Vec<Option<u32>>,
    site_slots: BTreeMap<(usize, usize), Vec<ValId>>,
    bs_slots: Vec<u32>,
    tuple_slots: BTreeMap<(usize, usize), u32>,
    sites: BTreeMap<(usize, usize), u32>,
    frame: u32,
    /// Where the direct body allocates its frame: `Some(0)` at entry, another
    /// node at the start of its body, or `None` only for cold sites.
    frame_at: Option<NodeId>,
    leaf: Option<Func>,
    direct: Option<Func>,
    weight: Option<u32>,
    nested: bool,
    enter: Option<(Func, u32)>,
    returns: ReturnAbi,
    elide_reds: bool,
    webs: lower_rt::BsWebs,
    /// Constants that each use emits again instead of keeping them live.
    remat: Vec<Option<Remat>>,
    /// LowSSA safepoints without rematerialized roots.
    safepoints: Vec<lower_rt::Safepoint>,
    /// A pure path from the entry to a return that call sites evaluate.
    base: Option<base::BaseClause>,
}

/// A value that each use rematerializes. Immediates and static literals are
/// never in the collected heap, so they need no slot, root or region input.
#[derive(Clone, Copy)]
enum Remat {
    I32(u32),
    I64(u64),
    F64(u64),
    Literal(u32),
}

fn remat_table(f: &SsaFunction) -> Vec<Option<Remat>> {
    let mut table = vec![None; f.val_types.len()];
    let term = |v| lower_rt::val_type(f, v) == ssa::ValType::Term;
    for instr in f.blocks.iter().flat_map(|bb| &bb.instrs) {
        let (dst, remat) = match *instr {
            SsaInstr::ConstSmall { dst, val } => (
                dst,
                match lower_rt::val_type(f, dst) {
                    ssa::ValType::Term => encode_small(val).map(Remat::I64),
                    ssa::ValType::I64 => Some(Remat::I64(val as u64)),
                    ssa::ValType::Bool => Some(Remat::I32(val as u32)),
                    _ => None,
                },
            ),
            SsaInstr::ConstAtom { dst, atom_id } => {
                (dst, term(dst).then(|| Remat::I64(encode_atom(atom_id))))
            }
            SsaInstr::ConstNil { dst } => (dst, term(dst).then_some(Remat::I64(TERM_NIL))),
            SsaInstr::ConstLiteral { dst, lit } => (dst, term(dst).then_some(Remat::Literal(lit))),
            // A boxed float constant allocates under its HeapCheck.
            SsaInstr::ConstFloatBits { dst, bits } => (
                dst,
                (lower_rt::val_type(f, dst) == ssa::ValType::F64).then_some(Remat::F64(bits)),
            ),
            _ => continue,
        };
        table[dst.0 as usize] = remat;
    }
    table
}

/// The value a constant instruction defines.
fn const_dst(instr: &SsaInstr) -> Option<ValId> {
    match *instr {
        SsaInstr::ConstSmall { dst, .. }
        | SsaInstr::ConstAtom { dst, .. }
        | SsaInstr::ConstNil { dst }
        | SsaInstr::ConstFloatBits { dst, .. }
        | SsaInstr::ConstLiteral { dst, .. } => Some(dst),
        _ => None,
    }
}

fn roots_for(
    sp: &lower_rt::Safepoint,
    webs: &lower_rt::BsWebs,
    slots: &[ValId],
    bs_slots: &[u32],
    roots: &mut Vec<RootDesc>,
) {
    let first = roots.len();
    for &(value, kind) in &sp.roots {
        let web = webs.of(value);
        let (byte_offset, kind) = if web != BS_WEB_NONE {
            (bs_slots[web as usize], ROOT_BINARY_MATCH_BASE)
        } else {
            let kind = match kind {
                GcRootKind::TaggedTerm => ROOT_TAGGED_TERM,
                GcRootKind::RawHeapPtr => ROOT_RAW_HEAP_PTR,
                GcRootKind::BinaryMatchBase => ROOT_BINARY_MATCH_BASE,
            };
            (spill_offset(slots, value), kind)
        };
        if !roots[first..]
            .iter()
            .any(|root| root.byte_offset == byte_offset)
        {
            roots.push(RootDesc { byte_offset, kind });
        }
    }
}

impl PlannedFunction {
    fn new_frame(&self, b: &mut Code) {
        if self.leaf.is_none() {
            b.const_i32(0);
        }
    }

    fn new(global: &mut ProgramState<'_>, low: &LowFunction) -> Result<Self, CompileError> {
        let f = &low.ssa;
        if f.blocks.is_empty() {
            return Err(error("lowered function has no entry block"));
        }
        let constant = lower_rt::const_table(f);
        let remat = remat_table(f);
        let kept = |v: &ValId| remat[v.0 as usize].is_none();
        let safepoints: Vec<_> = low
            .safepoints
            .iter()
            .map(|sp| lower_rt::Safepoint {
                roots: sp.roots.iter().copied().filter(|(v, _)| kept(v)).collect(),
                ..sp.clone()
            })
            .collect();
        let elide_reds = ops::elide_entry_reds(f, &constant);
        let leaf = global.leaves.get(&f.id.0).copied();
        let graph = Graph::new(
            f,
            elide_reds,
            |callee| global.leaves.contains_key(&callee.0),
            &global.low.atom_table,
        );
        let lv = lower_rt::compute_liveness(f);
        let webs = lower_rt::bs_webs_lv(f, &lv);
        let details: Vec<_> = (0..f.blocks.len())
            .map(|b| lower_rt::block_live_detail(f, &lv, b))
            .collect();

        let returns = global.return_abi(&f.ret_types);
        let name = format!("beamw_{}_{}_{}", f.mod_atom, f.fun_atom, f.id.0);
        // The first region accepts either a caller SP or its own existing
        // frame on a cross-region edge / reduction retry.
        let entry = global.object.function(
            &name,
            &cps_params(
                f.param_types
                    .iter()
                    .copied()
                    .map(ty)
                    .chain(leaf.is_none().then_some(I32)),
            ),
            &[I32],
        );

        let nested = f.blocks.iter().any(|block| block.instrs.iter().any(|instr| {
            matches!(instr, SsaInstr::CallDirect { callee, .. } if !global.leaves.contains_key(&callee.0))
        }));
        let entry_cost = match f.blocks[0].instrs.first() {
            Some(SsaInstr::RedsCheck { cost }) if !elide_reds => Some(*cost),
            _ => None,
        };
        let direct = (leaf.is_none() && !matches!(global.tier, Tier::CpsOnly)).then(|| {
            let params: Vec<_> = [I32, I32, I32, I64]
                .into_iter()
                .chain(f.param_types.iter().copied().map(ty))
                .collect();
            let results: Vec<_> = f.ret_types.iter().copied().map(ty).chain([I64]).collect();
            global
                .object
                .function(&format!("{name}_d"), &params, &results)
        });
        let recovery = graph.recovery_nodes(f);
        let weight = direct
            .filter(|_| graph.direct.is_some() && (!nested || entry_cost.is_some()))
            .and_then(|_| direct::frame_weight(global, f, &graph, &recovery));
        let recovery = weight.map(|_| recovery);
        let enter = (direct.is_some()
            && entry_cost.is_none()
            && (weight.is_none() || matches!(global.tier, Tier::MinBudget)))
        .then(|| {
            global
                .object
                .function(&format!("{name}_enter_0"), &[I32, I32, I64], &[I32])
        });

        let mut required = vec![false; f.val_types.len()];
        let mut regions = vec![None; graph.nodes.len()];
        let mut cold_regions = vec![None; graph.nodes.len()];
        let mut cold_resumes = vec![None; graph.nodes.len()];
        let mut resumes = vec![None; graph.nodes.len()];
        let mut inputs = vec![Vec::new(); graph.nodes.len()];
        let mut slotted_inputs = vec![false; graph.nodes.len()];
        let mut live = vec![Vec::new(); graph.nodes.len()];
        let mut site_slots = BTreeMap::<_, Vec<ValId>>::new();
        for (id, n) in graph.nodes.iter().enumerate() {
            let hot_entry =
                graph.owner[id] == id && recovery.as_ref().is_none_or(|reachable| reachable[id]);
            let reduction_entry = id == 0 && entry_cost.is_some();
            if n.cold_resume {
                cold_resumes[id] = Some(global.object.function(
                    &format!("{name}_cold_resume_{id}"),
                    &[I32, I32, I64],
                    &[I32],
                ));
            }
            if !hot_entry && !graph.cold[id] && !n.cold_resume && !reduction_entry && id != 0 {
                continue;
            }
            let bb = &f.blocks[n.block];
            let detail = &details[n.block];
            let args = if n.resumes {
                let at = n.start - 1;
                live[id] = lower_rt::across_set(f, detail, n.block, at);
                live[id].retain(kept);
                let returns: Vec<_> = match &bb.instrs[at] {
                    SsaInstr::CallDirect { callee, .. } => global
                        .function(*callee)
                        .ret_types
                        .iter()
                        .copied()
                        .map(ty)
                        .collect(),
                    _ => vec![I64],
                };
                cps_params(returns)
            } else {
                inputs[id] = if n.start == 0 {
                    let mut values = bb.params.clone();
                    values.extend(lv.live_in(n.block));
                    values
                } else if n.start == bb.instrs.len() {
                    detail.after(n.start - 1).to_vec()
                } else {
                    detail.before(n.start).to_vec()
                };
                inputs[id].retain(kept);
                if n.start < n.end
                    && matches!(bb.instrs.get(n.start), Some(SsaInstr::RedsCheck { .. }))
                    && !(id == 0 && elide_reds)
                {
                    live[id] = inputs[id].clone();
                    resumes[id] = Some(global.object.function(
                        &format!("{name}_resume_{id}"),
                        &[I32, I32, I64],
                        &[I32],
                    ));
                }
                // Large joins can have more live values than a BEAM call's
                // arity. Keep these region ABIs short.
                if inputs[id].len() > CTX_X_MAX_ARGS {
                    assert_ne!(id, 0, "function entry exceeds BEAM arity");
                    slotted_inputs[id] = true;
                    for val in &inputs[id] {
                        required[val.0 as usize] = true;
                    }
                    cps_params([])
                } else {
                    cps_params(inputs[id].iter().map(|&v| ty(lower_rt::val_type(f, v))))
                }
            };
            if n.cold_resume {
                live[id] = lower_rt::across_set(f, detail, n.block, n.start - 1);
                live[id].retain(kept);
            }
            if !live[id].is_empty() {
                site_slots.insert(
                    (n.block, n.start - usize::from(n.resumes || n.cold_resume)),
                    live[id].clone(),
                );
            }
            if hot_entry {
                regions[id] = Some(if id == 0 {
                    leaf.unwrap_or(entry)
                } else {
                    global
                        .object
                        .function(&format!("{name}_region_{id}"), &args, &[I32])
                });
            }
            if graph.cold[id] {
                cold_regions[id] = Some(global.object.function(
                    &format!("{name}_cold_{id}"),
                    &args,
                    &[I32],
                ));
            }
        }

        let synthetic = enter.as_ref().map(|_| lower_rt::Safepoint {
            block: 0,
            instr: u32::MAX,
            line: 0,
            roots: f.blocks[0]
                .params
                .iter()
                .filter_map(|&val| {
                    let kind = match lower_rt::val_type(f, val) {
                        ssa::ValType::Term => GcRootKind::TaggedTerm,
                        ssa::ValType::RawHeapPtr => GcRootKind::RawHeapPtr,
                        _ => return None,
                    };
                    Some((val, kind))
                })
                .collect(),
        });
        if let Some(sp) = &synthetic {
            site_slots.insert((0, sp.instr as usize), f.blocks[0].params.clone());
        }
        let leaves = &global.leaves;
        let use_site = |sp: &lower_rt::Safepoint| {
            !(elide_reds && sp.block == 0 && sp.instr == 0
                || matches!(
                    f.blocks[sp.block as usize].instrs.get(sp.instr as usize),
                    Some(SsaInstr::CallDirect { callee, .. }) if leaves.contains_key(&callee.0)
                ))
        };
        for sp in safepoints
            .iter()
            .filter(|sp| use_site(sp))
            .chain(synthetic.iter())
        {
            site_slots
                .entry((sp.block as usize, sp.instr as usize))
                .or_default()
                .extend(sp.roots.iter().map(|&(v, _)| v));
        }
        // Only one safepoint is active per frame. Its values and roots share
        // the same space as the other sites, with their own ordering.
        for values in site_slots.values_mut() {
            values.retain(|&v| webs.of(v) == BS_WEB_NONE);
            values.sort_unstable();
            values.dedup();
        }
        let mut frame = size_of::<FrameHeader>() as u32;
        let spill_words = site_slots.values().map(Vec::len).max().unwrap_or(0);
        let spill_bytes = u32::try_from(spill_words)
            .ok()
            .and_then(|words| words.checked_mul(8))
            .ok_or_else(|| error("Wasm frame spill area too large"))?;
        reserve(&mut frame, spill_bytes)?;
        let mut input_slots = vec![None; f.val_types.len()];
        for (val, needed) in required.into_iter().enumerate() {
            if needed && webs.of(ValId(val as u32)) == BS_WEB_NONE {
                input_slots[val] = Some(reserve(&mut frame, 8)?);
            }
        }
        let bs_slots = (0..webs.count)
            .map(|_| reserve(&mut frame, beamc_wasm_abi::MATCH_STATE_BYTES))
            .collect::<Result<Vec<_>, _>>()?;
        let mut tuple_slots = BTreeMap::new();
        for (block, bb) in f.blocks.iter().enumerate() {
            for (index, instr) in bb.instrs.iter().enumerate() {
                if let SsaInstr::MakeTuple {
                    elems,
                    stack_alloc: true,
                    ..
                } = instr
                {
                    let bytes = u32::try_from(elems.len())
                        .ok()
                        .and_then(|n| n.checked_add(1)?.checked_mul(8))
                        .ok_or_else(|| error("Wasm tuple too large"))?;
                    tuple_slots.insert((block, index), reserve(&mut frame, bytes)?);
                }
            }
        }
        if frame == size_of::<FrameHeader>() as u32
            && !safepoints.iter().any(use_site)
            && synthetic.is_none()
        {
            frame = 0;
        }
        assert!(leaf.is_none() || (frame == 0 && graph.entries == [0]));
        let mut sites = BTreeMap::new();
        for sp in safepoints
            .iter()
            .filter(|sp| use_site(sp))
            .chain(synthetic.iter())
        {
            let key = (sp.block as usize, sp.instr as usize);
            if sites.contains_key(&key) {
                continue;
            }
            let site = u32::try_from(global.sites.len() + 1)
                .ok()
                .filter(|&s| s <= beamc_wasm_abi::MAX_SITE_ID)
                .ok_or_else(|| error("too many Wasm safepoints"))?;
            sites.insert(key, site);
            let first_root = global.roots.len();
            roots_for(sp, &webs, &site_slots[&key], &bs_slots, &mut global.roots);
            if let Some(SsaInstr::Prim {
                op: ssa::PrimOp::BsGet { .. } | ssa::PrimOp::BsGetTail,
                args,
                ..
            }) = f.blocks[key.0].instrs.get(key.1)
            {
                // The match helper uses the backing binary even at the last
                // use of its match context.
                let web = webs.of(args[0]);
                if web != BS_WEB_NONE {
                    let byte_offset = bs_slots[web as usize];
                    if !global.roots[first_root..]
                        .iter()
                        .any(|root| root.byte_offset == byte_offset)
                    {
                        global.roots.push(RootDesc {
                            byte_offset,
                            kind: ROOT_BINARY_MATCH_BASE,
                        });
                    }
                }
            }
            let bb = &f.blocks[key.0];
            let tail = key.1 == bb.instrs.len()
                && matches!(
                    bb.term,
                    SsaTerm::TailCallApply { .. }
                        | SsaTerm::TailCallFun { .. }
                        | SsaTerm::TailCallBif { .. }
                );
            global.sites.push(SiteDesc {
                frame_bytes: frame,
                flags: if tail { SITE_FLAG_TAIL } else { SiteFlags(0) },
                first_root: first_root as u32,
                root_count: (global.roots.len() - first_root) as u32,
                mod_atom: f.mod_atom,
                fun_atom: f.fun_atom,
                arity: u32::from(f.arity),
                line: sp.line,
            });
        }
        let enter = enter.map(|func| (func, sites[&(0, u32::MAX as usize)]));
        let frame_at = if weight.is_none()
            || global.stress_gc
            || webs.count > 0
            || slotted_inputs.iter().any(|&slotted| slotted)
            || !tuple_slots.is_empty()
        {
            Some(0)
        } else {
            frame_anchor(global, f, &graph)
        };
        let base = leaf
            .is_none()
            .then(|| base::base_clause(f, elide_reds, &remat, &webs))
            .flatten();
        Ok(Self {
            entry,
            graph,
            regions,
            cold_regions,
            cold_resumes,
            inputs,
            slotted_inputs,
            resumes,
            live,
            input_slots,
            site_slots,
            bs_slots,
            tuple_slots,
            sites,
            frame,
            frame_at,
            leaf,
            direct,
            weight,
            nested,
            enter,
            returns,
            elide_reds,
            webs,
            base,
            remat,
            safepoints,
        })
    }
}

/// Frame shrink-wrapping for the direct body. Anchors keep the frame alive
/// across an instruction on every execution. Their nearest common dominator
/// allocates the frame, unless it can run more than once per call. Other
/// safepoints allocate a frame in their cold branch.
fn frame_anchor(global: &ProgramState<'_>, f: &SsaFunction, graph: &Graph) -> Option<NodeId> {
    let structure = graph.direct.as_ref().expect("direct tier has a direct CFG");
    let mut placement = None;
    for (id, node) in graph.nodes.iter().enumerate() {
        if !structure.reachable(id) {
            continue;
        }
        let anchored = f.blocks[node.block].instrs[node.start..node.end]
            .iter()
            .any(|instr| match instr {
                SsaInstr::CallDirect { callee, .. } => !global.leaves.contains_key(&callee.0),
                SsaInstr::CallBif {
                    mod_atom,
                    fun_atom,
                    args,
                    ..
                } => direct_bif_key(&global.low.atom_table, *mod_atom, *fun_atom, args.len())
                    .is_none(),
                SsaInstr::CallFun { .. }
                | SsaInstr::CallApply { .. }
                | SsaInstr::RecvWait { .. }
                | SsaInstr::MakeFun { .. }
                | SsaInstr::Send { .. }
                | SsaInstr::RecvPeek { .. }
                | SsaInstr::RecvRemove => true,
                SsaInstr::MakeTuple { stack_alloc, .. } => *stack_alloc,
                // These reach a safepoint only on a slow path, or never.
                SsaInstr::ConstSmall { .. }
                | SsaInstr::ConstAtom { .. }
                | SsaInstr::ConstNil { .. }
                | SsaInstr::ConstFloatBits { .. }
                | SsaInstr::ConstLiteral { .. }
                | SsaInstr::BoxI64 { .. }
                | SsaInstr::UnboxI64 { .. }
                | SsaInstr::Add { .. }
                | SsaInstr::Sub { .. }
                | SsaInstr::Mul { .. }
                | SsaInstr::IntDiv { .. }
                | SsaInstr::IntRem { .. }
                | SsaInstr::CmpEq { .. }
                | SsaInstr::CmpLt { .. }
                | SsaInstr::TupleGet { .. }
                | SsaInstr::MakeCons { .. }
                | SsaInstr::ConsHead { .. }
                | SsaInstr::ConsTail { .. }
                | SsaInstr::Prim { .. }
                | SsaInstr::RedsCheck { .. }
                | SsaInstr::HeapCheck { .. }
                | SsaInstr::Line { .. } => false,
            });
        if anchored {
            placement = Some(placement.map_or(id, |p| structure.common_dominator(p, id)));
        }
    }
    // A frame allocated inside a loop would be allocated again on its back
    // edge. A loop without the frame would allocate one at each cold site,
    // and the stack pointer would change in its body. Both use the entry.
    let cyclic = structure.cyclic();
    let framed = |node| placement.is_some_and(|p| structure.dominates(p, node));
    let frameless_loop = (0..graph.nodes.len())
        .any(|node| cyclic[node] && structure.reachable(node) && !framed(node));
    if frameless_loop || placement.is_some_and(|p| cyclic[p]) {
        Some(0)
    } else {
        placement
    }
}

fn reserve(frame: &mut u32, bytes: u32) -> Result<u32, CompileError> {
    let start = *frame;
    *frame = start
        .checked_add(bytes)
        .ok_or_else(|| error("Wasm frame too large"))?;
    Ok(start)
}

struct ProgramState<'a> {
    low: &'a LowProgram,
    object: Object,
    xentries: Vec<Option<Func>>,
    xentry: Sig,
    links: Vec<ReturnAbi>,
    literals: Literals,
    prims: Prims,
    sites: Vec<SiteDesc>,
    dead_sites: BTreeMap<u32, u32>,
    roots: Vec<RootDesc>,
    indexes: BTreeMap<u32, usize>,
    leaves: BTreeMap<u32, Func>,
    forwarders: BTreeMap<u32, direct::Forwarder>,
    nothrow: Vec<bool>,
    stress_gc: bool,
    tier: Tier,
    pending_xentry: Global,
    /// A word that is no float header, read by unboxing a non-pointer.
    not_float: Option<crate::obj::Data>,
    boundary: direct::StateBoundary,
}

impl ProgramState<'_> {
    fn dead_frame_site(&mut self, rooted_site: u32) -> Result<u32, CompileError> {
        if let Some(&site) = self.dead_sites.get(&rooted_site) {
            return Ok(site);
        }
        let site = u32::try_from(self.sites.len() + 1)
            .ok()
            .filter(|&s| s <= beamc_wasm_abi::MAX_SITE_ID)
            .ok_or_else(|| error("too many Wasm safepoints"))?;
        self.sites.push(SiteDesc {
            flags: SITE_FLAG_DEAD_FRAME,
            first_root: 0,
            root_count: 0,
            ..self.sites[rooted_site as usize - 1]
        });
        self.dead_sites.insert(rooted_site, site);
        Ok(site)
    }

    fn function(&self, id: FuncId) -> &SsaFunction {
        &self.low.functions[self.indexes[&id.0]].ssa
    }

    fn return_abi(&mut self, returns: &[ssa::ValType]) -> ReturnAbi {
        let params = cps_params(returns.iter().copied().map(ty));
        let sig = self.object.signature(&params, &[I32]);
        if let Some(&abi) = self.links.iter().find(|abi| abi.sig == sig) {
            return abi;
        }
        let link =
            self.object
                .function(&format!("beamw_link_{}", self.links.len()), &params, &[I32]);
        let shrink = self.object.import(SYM_STACK_SHRINK, &[I32, I32], &[I32]);
        let mut b = Code::default();
        b.get(CTX);
        b.get(SP);
        b.call(shrink);
        b.set(SP);
        b.get(CTX);
        b.get(SP);
        for p in 2..params.len() {
            b.get(p as u32);
        }
        b.get(SP);
        b.load(I32, CONT);
        b.return_call_indirect(sig);
        self.object.define(link, &[], b);
        let abi = ReturnAbi { sig, link };
        self.links.push(abi);
        abi
    }
}

pub(super) fn compile(
    low: &LowProgram,
    modules: Vec<ModuleReflection>,
    options: &CompileOptions<'_>,
) -> Result<Vec<u8>, CompileError> {
    let (core_reflection, reflection) = ModuleReflection::split(modules);
    let reflected = reflected_fun_ids_for_low(low, &core_reflection);
    let mut object = Object::default();
    let literals = Literals::new(&mut object, &low.literals)?;
    let xentry = object.signature(&[I32, I32], &[I32]);
    let indexes: BTreeMap<_, _> = low
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.ssa.id.0, i))
        .collect();
    let mut needed = vec![false; low.functions.len()];
    for id in low
        .exports
        .iter()
        .map(|e| e.3)
        .chain(low.on_load.iter().copied())
    {
        needed[indexes[&id.0]] = true;
    }
    for id in reflected {
        let index = indexes[&id.0];
        // A specialized worker can share the closure's source MFA. Only
        // the boxed function implements the dynamically callable FunT ABI.
        if low.functions[index].ssa.conv == ssa::CallConv::Boxed {
            needed[index] = true;
        }
    }
    for f in &low.functions {
        for bb in &f.ssa.blocks {
            for i in &bb.instrs {
                if let SsaInstr::MakeFun { callee, .. } = i {
                    needed[indexes[&callee.0]] = true;
                }
            }
        }
    }
    let max_id = indexes
        .keys()
        .next_back()
        .copied()
        .map_or(0, |id| id as usize + 1);
    let mut xentries = vec![None; max_id];
    for (f, needed) in low.functions.iter().zip(needed) {
        if needed {
            xentries[f.ssa.id.0 as usize] =
                Some(object.function(&format!("beamwx_{}", f.ssa.id.0), &[I32, I32], &[I32]));
        }
    }
    let mut leaves = BTreeMap::new();
    for low in &low.functions {
        if !matches!(options.tier, Tier::MinBudget) && ops::direct_leaf(low) {
            let f = &low.ssa;
            let params = cps_params(f.param_types.iter().copied().map(ty));
            let results: Vec<_> = f.ret_types.iter().copied().map(ty).collect();
            let func = object.function(&format!("beamw_leaf_{}", f.id.0), &params, &results);
            leaves.insert(f.id.0, func);
        }
    }
    let pending_xentry = object.private_i32_global("beamw_pending_xentry");
    let boundary = direct::StateBoundary::new(&mut object);
    let mut global = ProgramState {
        object,
        low,
        xentries,
        xentry,
        literals,
        indexes,
        leaves,
        forwarders: low
            .functions
            .iter()
            .filter_map(|low| Some((low.ssa.id.0, direct::forwarder(&low.ssa)?)))
            .collect(),
        links: Vec::new(),
        prims: Prims::default(),
        roots: Vec::new(),
        sites: Vec::new(),
        dead_sites: BTreeMap::new(),
        nothrow: Vec::new(),
        stress_gc: options.stress_gc,
        tier: options.tier,
        pending_xentry,
        not_float: None,
        boundary,
    };
    let k_term = global.return_abi(&[ssa::ValType::Term]);
    let xret = global.object.global_function(SYM_XRET, &[I32, I32], &[I32]);
    let mut b = Code::default();
    b.get(CTX);
    b.get(SP);
    b.read_x(0, I64);
    b.get(SP);
    b.load(I32, CONT);
    b.return_call_indirect(k_term.sig);
    global.object.define(xret, &[], b);
    let plans = low
        .functions
        .iter()
        .map(|f| PlannedFunction::new(&mut global, f))
        .collect::<Result<Vec<_>, _>>()?;
    global.nothrow = ops::nothrow(low, plans.iter().map(|plan| plan.frame));
    for (f, plan) in low.functions.iter().zip(&plans) {
        emit_function(&mut global, &plans, f, plan)?;
    }
    let ProgramState {
        mut object,
        xentries,
        sites,
        roots,
        literals,
        prims,
        ..
    } = global;
    tables::emit_tables(
        &mut object,
        low,
        &reflection,
        options,
        TableInputs {
            xentries: &xentries,
            xret,
            sites: &sites,
            roots: &roots,
            literals: &literals,
            prims,
        },
    )?;
    Ok(object.finish())
}

impl Code {
    fn get(&mut self, local: u32) {
        self.byte(0x20);
        self.u32(local);
    }

    fn set(&mut self, local: u32) {
        self.byte(0x21);
        self.u32(local);
    }

    fn tee(&mut self, local: u32) {
        self.byte(0x22);
        self.u32(local);
    }

    fn load(&mut self, ty: V, offset: u32) {
        let (opcode, align) = match ty {
            I32 => (0x28, 2),
            I64 => (0x29, 3),
            F64 => (0x2b, 3),
        };
        self.byte(opcode);
        self.u32(align);
        self.u32(offset);
    }

    fn store(&mut self, ty: V, offset: u32) {
        let (opcode, align) = match ty {
            I32 => (0x36, 2),
            I64 => (0x37, 3),
            F64 => (0x39, 3),
        };
        self.byte(opcode);
        self.u32(align);
        self.u32(offset);
    }

    fn const_i32(&mut self, value: u32) {
        self.byte(0x41);
        self.i32(value as i32);
    }

    fn const_i64(&mut self, bits: u64) {
        self.byte(0x42);
        self.i64(bits as i64);
    }

    fn ctx_load(&mut self, typ: V, offset: i32) {
        self.get(CTX);
        self.load(typ, offset as u32);
    }

    fn x_address(&mut self, index: usize) -> u32 {
        self.get(CTX);
        if index < CTX_X_REG_COUNT {
            CTX_OFF_X_REGS as u32 + index as u32 * 8
        } else {
            self.load(I32, CTX_OFF_X_EXTRA as u32);
            ((index - CTX_X_REG_COUNT) * 8) as u32
        }
    }

    fn read_x(&mut self, index: usize, typ: V) {
        let offset = self.x_address(index);
        self.load(typ, offset);
    }

    fn open(&mut self, opcode: u8) {
        self.byte(opcode);
        self.byte(0x40); // empty block type
    }

    fn failure_values(&mut self, returns: &[ssa::ValType]) {
        for &typ in returns {
            match typ {
                ssa::ValType::Term => self.const_i64(TERM_THE_NON_VALUE),
                ssa::ValType::I64 | ssa::ValType::RawHeapPtr => self.const_i64(0),
                ssa::ValType::Bool => self.const_i32(0),
                ssa::ValType::F64 => {
                    self.byte(0x44);
                    self.raw(&0u64.to_le_bytes());
                }
            }
        }
    }

    fn publish(&mut self, site: u32) {
        self.publish_site(|b| b.const_i32(site));
    }

    fn publish_site(&mut self, site: impl Fn(&mut Code)) {
        self.get(SP);
        site(self);
        self.store(I32, SITE);
        self.get(CTX);
        self.get(SP);
        self.store(I32, CTX_OFF_SAVED_SP as u32);
        self.get(CTX);
        site(self);
        self.store(I32, CTX_OFF_SAVED_PC as u32);
    }

    fn publish_parent(&mut self) {
        self.get(CTX);
        self.get(SP);
        self.store(I32, CTX_OFF_SAVED_SP as u32);
        self.get(CTX);
        self.get(SP);
        self.load(I32, SITE);
        self.store(I32, CTX_OFF_SAVED_PC as u32);
    }
}

fn emit_function<'a>(
    global: &mut ProgramState<'a>,
    plans: &[PlannedFunction],
    low: &'a LowFunction,
    plan: &PlannedFunction,
) -> Result<(), CompileError> {
    let f = &low.ssa;
    assert_eq!(plan.inputs[0].len(), f.param_types.len());
    if let Some(leaf) = plan.leaf {
        let mut b = Code::default();
        b.get(CTX);
        b.get(SP);
        for param in 0..f.param_types.len() as u32 + 2 {
            b.get(param);
        }
        b.call(leaf);
        b.get(SP);
        b.load(I32, CONT);
        b.return_call_indirect(plan.returns.sig);
        global.object.define(plan.entry, &[], b);
    }

    if let Some(xentry) = global.xentries[f.id.0 as usize] {
        if f.param_types.iter().any(|&t| t != ssa::ValType::Term)
            || f.ret_types != [ssa::ValType::Term]
        {
            return Err(error("Wasm dynamic entry has an unboxed signature"));
        }
        let mut b = Code::default();
        b.get(CTX);
        b.get(SP);
        for (x, _) in f.param_types.iter().enumerate() {
            b.read_x(x, I64);
        }
        plan.new_frame(&mut b);
        b.return_call(plan.entry);
        global.object.define(xentry, &[], b);
    }

    let constant = lower_rt::const_table(f);
    if let Some(direct) = plan.direct {
        direct::emit(global, plans, low, plan, &constant, direct)?;
    }
    let hot = plan
        .graph
        .entries
        .iter()
        .filter_map(|&id| plan.regions[id].map(|_| (id, BodyKind::Hot)));
    let cold = plan
        .cold_regions
        .iter()
        .enumerate()
        .filter_map(|(id, f)| f.map(|_| (id, BodyKind::Cold)));
    let cold_resumes = plan
        .cold_resumes
        .iter()
        .enumerate()
        .filter_map(|(id, f)| f.map(|_| (id, BodyKind::Resume)));
    let mut state_per_node = Vec::with_capacity(plan.graph.nodes.len());
    let mut state_per_region = vec![StateUse::default(); plan.graph.nodes.len()];
    for (id, node) in plan.graph.nodes.iter().enumerate() {
        let mut usage = StateUse::default();
        for (offset, instr) in f.blocks[node.block].instrs[node.start..node.end]
            .iter()
            .enumerate()
        {
            usage.heap |=
                matches!(instr, SsaInstr::HeapCheck { .. }) || lower_rt::alloc_words(f, instr) > 0;
            usage.reds |= matches!(instr, SsaInstr::RedsCheck { .. })
                && !(plan.elide_reds && id == 0 && offset == 0);
        }
        state_per_node.push(usage);
        let owner = plan.graph.owner[id];
        if owner != usize::MAX {
            state_per_region[owner].heap |= usage.heap;
            state_per_region[owner].reds |= usage.reds;
        }
    }
    for (region, kind) in hot.chain(cold).chain(cold_resumes) {
        let node = &plan.graph.nodes[region];
        let params = if kind == BodyKind::Resume {
            1
        } else if node.resumes {
            match &f.blocks[node.block].instrs[node.start - 1] {
                SsaInstr::CallDirect { callee, .. } => global.function(*callee).ret_types.len(),
                _ => 1,
            }
        } else if plan.slotted_inputs[region] {
            0
        } else {
            plan.inputs[region].len()
        };
        let at_entry = kind == BodyKind::Hot && region == 0 && plan.leaf.is_none();
        let param_count = 2 + params + usize::from(at_entry);
        let temp = param_count as u32;
        let usage = match kind {
            BodyKind::Hot => state_per_region[region],
            BodyKind::Cold => state_per_node[region],
            BodyKind::Resume => StateUse::default(),
            BodyKind::Direct => unreachable!(),
        };
        let mut emitter = Emitter::new(
            global,
            plans,
            plan,
            f,
            &constant,
            region,
            kind,
            param_count,
            usage,
        );
        if at_entry && plan.frame != 0 {
            emitter.allocate_frame(Some(temp - 1));
        }
        emitter.state.reload(&mut emitter.b);
        if !node.resumes && kind != BodyKind::Resume {
            for (i, &val) in plan.inputs[region].iter().enumerate() {
                if plan.slotted_inputs[region] {
                    if let Some(off) = plan.input_slots[val.0 as usize] {
                        emitter.b.get(SP);
                        emitter.b.load(ty(emitter.val(val)), off);
                        emitter.put(val);
                    }
                } else {
                    emitter.b.get(i as u32 + 2);
                    emitter.put(val);
                }
            }
        }
        match kind {
            BodyKind::Direct => unreachable!(),
            BodyKind::Hot => emitter.work.push(Work::Tree(region)),
            BodyKind::Cold => emitter.work.push(Work::Body(region)),
            BodyKind::Resume => {
                emitter.index -= 1;
                let check = emitter.continuation(&f.blocks[node.block].instrs[emitter.index]);
                emitter.work.push(Work::Edge(region, &[], true));
                emitter.check(check);
            }
        }
        emitter.emit_regions()?;
        if param_count + emitter.local_types.len() > MAX_WASM_LOCALS {
            return Err(CompileError::new(
                "wasm",
                format!(
                    "function {:?}, region {region} exceeds {MAX_WASM_LOCALS} Wasm locals",
                    f.id
                ),
            ));
        }
        emitter.b.byte(0x00); // structured branches exhaust the region
        emitter.global.object.define(
            match kind {
                BodyKind::Direct => unreachable!(),
                BodyKind::Hot => plan.regions[region],
                BodyKind::Cold => plan.cold_regions[region],
                BodyKind::Resume => plan.cold_resumes[region],
            }
            .unwrap(),
            &emitter.local_types,
            emitter.b,
        );
    }

    for (region, resume) in plan
        .resumes
        .iter()
        .enumerate()
        .filter_map(|(id, &resume)| resume.map(|resume| (id, resume)))
    {
        let node = &plan.graph.nodes[region];
        let SsaInstr::RedsCheck { cost } = f.blocks[node.block].instrs[node.start] else {
            unreachable!("only reduction sites use a retry continuation");
        };
        let mut b = Code::default();
        b.get(CTX);
        b.ctx_load(I64, CTX_OFF_REDS_LEFT);
        b.const_i64(u64::from(cost));
        b.byte(0x7c); // i64.add
        b.store(I64, CTX_OFF_REDS_LEFT as u32);
        let reenter = region == 0 && plan.weight.is_some();
        if plan.slotted_inputs[region] {
            for &value in &plan.inputs[region] {
                if let Some(offset) = plan.input_slots[value.0 as usize] {
                    b.get(SP);
                    reload_value(&mut b, f, plan, (node.block, node.start), value);
                    b.store(ty(lower_rt::val_type(f, value)), offset);
                }
            }
        }
        b.get(CTX);
        if !reenter {
            b.get(SP);
        }
        if !plan.slotted_inputs[region] {
            for &val in &plan.inputs[region] {
                reload_value(&mut b, f, plan, (node.block, node.start), val);
            }
        }
        let locals = if reenter {
            direct::resume_adapter(&mut b, &mut global.object, f, plan)
        } else {
            if region == 0 {
                b.const_i32(1); // retry using the existing entry frame
            }
            b.return_call(plan.regions[region].expect("reduction retry region"));
            Vec::new()
        };
        global.object.define(resume, &locals, b);
    }

    Ok(())
}

fn spill_offset(values: &[ValId], val: ValId) -> u32 {
    let slot = values.binary_search(&val).expect("safepoint spill slot");
    size_of::<FrameHeader>() as u32 + slot as u32 * 8
}

fn reload_value(
    b: &mut Code,
    f: &SsaFunction,
    plan: &PlannedFunction,
    site: (usize, usize),
    value: ValId,
) {
    b.get(SP);
    let web = plan.webs.of(value);
    if web != BS_WEB_NONE {
        b.const_i32(plan.bs_slots[web as usize]);
        b.byte(0x6a);
        b.byte(0xad); // i64.extend_i32_u
    } else {
        let off = spill_offset(&plan.site_slots[&site], value);
        b.load(ty(lower_rt::val_type(f, value)), off);
    }
}

#[derive(Clone, Copy)]
enum Check {
    None,
    /// The instruction left an i32 predicate indicating failure.
    Fail(Option<BlockId>),
}

enum Work<'a> {
    Tree(NodeId),
    Node(NodeId),
    Body(NodeId),
    OpenBlock(NodeId),
    End,
    Else,
    /// An edge to a node. The flag records whether its source holds a frame.
    Edge(NodeId, &'a [ValId], bool),
    SwitchDefault,
    EndSwitchDefault,
    SparseSplit(
        Rc<[SwitchArm<'a>]>,
        core::ops::Range<usize>,
        core::ops::Range<usize>,
        u64,
        NodeId,
        &'a [ValId],
        bool,
    ),
    Sparse(
        Rc<[SwitchArm<'a>]>,
        core::ops::Range<usize>,
        NodeId,
        &'a [ValId],
        bool,
    ),
}

struct SwitchArm<'a> {
    key: u64,
    target: NodeId,
    args: &'a [ValId],
}

#[derive(Clone, Copy, Default)]
struct StateUse {
    heap: bool,
    reds: bool,
}

/// A region owns these values until a runtime safepoint or a CPS transfer.
/// Leaf helpers have no access to the process state.
struct StateCache {
    heap_top: Option<u32>,
    heap_limit: Option<u32>,
    reds: Option<u32>,
}

impl StateCache {
    fn new(usage: StateUse, params: usize, locals: &mut Vec<V>) -> Self {
        let mut local = |typ| {
            let index = (params + locals.len()) as u32;
            locals.push(typ);
            index
        };
        Self {
            heap_top: usage.heap.then(|| local(I32)),
            heap_limit: usage.heap.then(|| local(I32)),
            reds: usage.reds.then(|| local(I64)),
        }
    }

    fn sync(&self, b: &mut Code) {
        for (local, typ, offset) in [
            (self.heap_top, I32, CTX_OFF_HEAP_TOP),
            (self.reds, I64, CTX_OFF_REDS_LEFT),
        ] {
            if let Some(local) = local {
                b.get(CTX);
                b.get(local);
                b.store(typ, offset as u32);
            }
        }
    }

    fn reload(&self, b: &mut Code) {
        for (local, typ, offset) in [
            (self.heap_top, I32, CTX_OFF_HEAP_TOP),
            (self.heap_limit, I32, CTX_OFF_HEAP_LIMIT),
            (self.reds, I64, CTX_OFF_REDS_LEFT),
        ] {
            if let Some(local) = local {
                b.ctx_load(typ, offset);
                b.set(local);
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BodyKind {
    Direct,
    Hot,
    Cold,
    Resume,
}

struct Emitter<'a, 'state> {
    global: &'state mut ProgramState<'a>,
    f: &'a SsaFunction,
    plans: &'state [PlannedFunction],
    plan: &'state PlannedFunction,
    region: NodeId,
    kind: BodyKind,
    block: usize,
    index: usize,
    node: NodeId,
    param_count: usize,
    local_indices: BTreeMap<ValId, u32>,
    local_types: Vec<V>,
    state: StateCache,
    direct_heap_limit: Option<u32>,
    exc_site: Option<u32>,
    /// A frameless node branches to the badarith sink.
    frameless_sink: bool,
    forward_calls: BTreeMap<(usize, usize), direct::ForwardCall>,
    /// Sorted instructions that a forward call emits on its wrapper path.
    sunk: Vec<(usize, usize)>,
    b: Code,
    labels: Vec<Option<NodeId>>,
    switch_defaults: Vec<usize>,
    work: Vec<Work<'a>>,
    i32_temp: u32,
    i32_aux: u32,
    i64_temp: u32,
    i64_aux: u32,
    f64_temp: u32,
    result_local: u32,
    /// The i32 local that holds a grown stack pointer in allocate_frame.
    grow_temp: u32,
    /// The direct body has allocated its frame at the current emission point.
    frame_live: bool,
    /// A cold safepoint allocated the frame and pops it after its helper.
    cold_frame: bool,
    suspend_at: Option<NodeId>,
    constant: &'state [Option<u64>],
    /// Results of checked float operations whose finiteness test is
    /// deferred, each with the dead-frame site of its own badarith.
    pending_finite: Vec<(ValId, u32)>,
}

impl<'a, 'state> Emitter<'a, 'state> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        global: &'state mut ProgramState<'a>,
        plans: &'state [PlannedFunction],
        plan: &'state PlannedFunction,
        f: &'a SsaFunction,
        constant: &'state [Option<u64>],
        region: NodeId,
        kind: BodyKind,
        param_count: usize,
        usage: StateUse,
    ) -> Self {
        let temp = param_count as u32;
        let mut local_types = SCRATCH_LOCALS.to_vec();
        let state = StateCache::new(usage, param_count, &mut local_types);
        let lazy_frame = kind == BodyKind::Direct && plan.frame != 0 && plan.frame_at != Some(0);
        let grow_temp = if lazy_frame {
            // Cold sites allocate inside instructions that hold i32_temp.
            local_types.push(I32);
            (param_count + local_types.len() - 1) as u32
        } else {
            temp
        };
        let direct_heap_limit = (kind == BodyKind::Direct
            && plan.weight.is_some()
            && !plan.nested
            && f.blocks.iter().any(|bb| {
                bb.instrs.iter().any(|instr| {
                    matches!(instr, SsaInstr::HeapCheck { words } if u64::from(*words) * 8 < (1 << 31))
                })
            }))
        .then(|| {
            let local = (param_count + local_types.len()) as u32;
            local_types.push(I32);
            local
        });
        let node = &plan.graph.nodes[region];
        Self {
            global,
            f,
            plans,
            plan,
            region,
            kind,
            b: Code::default(),
            param_count,
            local_indices: BTreeMap::new(),
            local_types,
            state,
            direct_heap_limit,
            exc_site: None,
            frameless_sink: false,
            forward_calls: BTreeMap::new(),
            sunk: Vec::new(),
            labels: Vec::new(),
            switch_defaults: Vec::new(),
            work: Vec::new(),
            block: node.block,
            index: node.start,
            node: region,
            i32_temp: temp,
            i32_aux: temp + 1,
            i64_temp: temp + 2,
            i64_aux: temp + 3,
            f64_temp: temp + 4,
            result_local: temp + 5,
            grow_temp,
            frame_live: true,
            cold_frame: false,
            suspend_at: None,
            constant,
            pending_finite: Vec::new(),
        }
    }

    fn is_direct(&self) -> bool {
        self.kind == BodyKind::Direct
    }

    /// Some direct-body nodes run without the function's frame.
    fn lazy_frame(&self) -> bool {
        self.is_direct() && self.plan.frame != 0 && self.plan.frame_at != Some(0)
    }

    /// The static frame state on entry to a direct-body node.
    fn has_frame(&self, node: NodeId) -> bool {
        if !self.lazy_frame() {
            return true;
        }
        let structure = self.plan.graph.direct.as_ref().expect("direct CFG");
        self.plan
            .frame_at
            .is_some_and(|at| structure.dominates(at, node))
    }

    /// A cold safepoint in a frameless node allocates the frame that its
    /// helper, spills and continuation use. Returns whether it allocated.
    fn enter_cold_frame(&mut self) -> bool {
        if self.frame_live || self.plan.frame == 0 {
            return false;
        }
        self.allocate_frame(None);
        self.frame_live = true;
        true
    }

    fn val(&self, val: ValId) -> ssa::ValType {
        lower_rt::val_type(self.f, val)
    }

    /// Regions own their locals. Register values at emission time so this also
    /// covers continuation reloads, phi copies and operands used only on edges.
    fn value_local(&mut self, val: ValId) -> u32 {
        *self.local_indices.entry(val).or_insert_with(|| {
            let index = self.param_count + self.local_types.len();
            self.local_types.push(ty(lower_rt::val_type(self.f, val)));
            index as u32
        })
    }

    fn get(&mut self, val: ValId) {
        if let Some(remat) = self.plan.remat[val.0 as usize] {
            match remat {
                Remat::I32(bits) => self.b.const_i32(bits),
                Remat::I64(bits) => self.b.const_i64(bits),
                Remat::F64(bits) => {
                    self.b.const_i64(bits);
                    self.b.byte(0xbf); // f64.reinterpret_i64
                }
                Remat::Literal(lit) => self.global.literals.emit(&mut self.b, lit),
            }
            return;
        }
        let web = self.plan.webs.of(val);
        if web == BS_WEB_NONE {
            let local = self.value_local(val);
            self.b.get(local);
        } else {
            reload_value(
                &mut self.b,
                self.f,
                self.plan,
                (self.block, self.index),
                val,
            );
        }
    }

    fn put(&mut self, val: ValId) {
        if self.plan.webs.of(val) == BS_WEB_NONE {
            let local = self.value_local(val);
            self.b.set(local);
        } else {
            self.b.byte(0x1a); // drop, the match context is in its web's static slot
        }
    }

    fn temp(&self, typ: V) -> u32 {
        match typ {
            I32 => self.i32_temp,
            I64 => self.i64_temp,
            F64 => self.f64_temp,
        }
    }

    fn open(&mut self, opcode: u8, label: Option<NodeId>) {
        self.b.open(opcode);
        self.labels.push(label);
    }

    fn emit_regions(&mut self) -> Result<(), CompileError> {
        let body_start = self.b.position();
        while let Some(action) = self.work.pop() {
            match action {
                Work::Tree(id) => {
                    let (loops, merges) = if self.is_direct() {
                        let structure = self.plan.graph.direct.as_ref().unwrap();
                        (&structure.loops, &structure.merges)
                    } else {
                        (&self.plan.graph.loops, &self.plan.graph.merges)
                    };
                    let merges = merges[id].clone();
                    if loops[id] {
                        self.open(0x03, Some(id));
                        self.work.push(Work::End);
                    }
                    for &merge in merges.iter().rev() {
                        self.work.push(Work::Tree(merge));
                        self.work.push(Work::End);
                    }
                    self.work.push(Work::Node(id));
                    for merge in merges {
                        self.work.push(Work::OpenBlock(merge));
                    }
                }
                Work::OpenBlock(id) => self.open(0x02, Some(id)),
                Work::Node(id) => {
                    self.work.push(Work::Body(id));
                    let node = &self.plan.graph.nodes[id];
                    if node.resumes && !self.is_direct() {
                        self.block = node.block;
                        self.index = node.start - 1;
                        self.node = id;
                        let check =
                            self.continuation(&self.f.blocks[node.block].instrs[self.index]);
                        self.check(check);
                    }
                }
                Work::Body(id) => self.body(id)?,
                Work::End => {
                    self.labels.pop().expect("balanced region blocks");
                    self.b.byte(0x0b);
                }
                Work::Else => self.b.byte(0x05),
                Work::SwitchDefault => {
                    self.b.byte(0x0c);
                    self.b
                        .u32((self.labels.len() - 1 - self.switch_defaults.last().unwrap()) as u32);
                }
                Work::EndSwitchDefault => {
                    self.switch_defaults.pop().expect("switch default scope");
                    self.labels.pop().expect("switch default label");
                    self.b.byte(0x0b);
                }
                Work::SparseSplit(arms, lower, upper, key, default, args, frame) => {
                    if lower.is_empty() {
                        self.work
                            .push(Work::Sparse(arms, upper, default, args, frame));
                    } else if upper.is_empty() {
                        self.work
                            .push(Work::Sparse(arms, lower, default, args, frame));
                    } else {
                        self.b.get(self.i64_temp);
                        self.b.const_i64(key);
                        self.b.byte(0x54); // i64.lt_u
                        self.open(0x04, None);
                        self.work.push(Work::End);
                        self.work
                            .push(Work::Sparse(arms.clone(), upper, default, args, frame));
                        self.work.push(Work::Else);
                        self.work
                            .push(Work::Sparse(arms, lower, default, args, frame));
                    }
                }
                Work::Edge(id, args, frame) => self.edge(id, args, frame),
                Work::Sparse(arms, range, default, default_args, frame) => {
                    self.frame_live = frame;
                    self.sparse_switch(arms, range, default, default_args);
                }
            }
        }
        assert!(self.labels.is_empty());
        if let Some(site) = self.exc_site {
            self.b.byte(0x00); // the normal body always transfers control
            self.b.wrap_in_block(body_start);
            if self.lazy_frame() {
                // Frameless branches leave the inner block and allocate the
                // frame that the shared sink publishes and pops.
                if self.frameless_sink {
                    self.frame_live = false;
                    self.allocate_frame(None);
                }
                self.b.wrap_in_block(body_start);
            }
            self.frame_live = true;
            self.cold_frame = false;
            self.sync_out();
            self.b.publish_site(|b| b.get(site));
            // Each incoming branch has already registered its own safepoint.
            let helper = self
                .global
                .object
                .import(SYM_RAISE, &[I32, I64, I64], &[I64]);
            self.call_raise(helper, EXC_ERROR, encode_atom(ATOM_BADARITH));
            self.return_if_block();
            // The published frame and cached state are dead after the raise.
            self.return_exception();
        }
        Ok(())
    }

    fn body(&mut self, id: NodeId) -> Result<(), CompileError> {
        self.node = id;
        let n = &self.plan.graph.nodes[id];
        self.block = n.block;
        if self.lazy_frame() {
            self.cold_frame = false;
            self.frame_live = self.has_frame(id);
            if self.plan.frame_at == Some(id) {
                self.allocate_frame(None);
            }
        }
        let f = self.f;
        let bb = &f.blocks[self.block];
        for (offset, instr) in bb.instrs[n.start..n.end].iter().enumerate() {
            let index = n.start + offset;
            self.index = index;
            if self.sunk.binary_search(&(self.block, index)).is_ok()
                || const_dst(instr).is_some_and(|dst| self.plan.remat[dst.0 as usize].is_some())
            {
                continue;
            }
            if !ops::defers_finite_checks(instr) {
                self.flush_finite()?;
            }
            if self.global.stress_gc
                && self.plan.sites.contains_key(&(self.block, self.index))
                && !matches!(
                    instr,
                    SsaInstr::RedsCheck { .. }
                        | SsaInstr::HeapCheck { .. }
                        | SsaInstr::CmpEq { .. }
                        | SsaInstr::CmpLt { .. }
                        | SsaInstr::Prim {
                            op: ssa::PrimOp::Cmp(_),
                            ..
                        }
                )
            {
                let mut operands = Vec::new();
                lower_rt::instr_uses(instr, &mut operands);
                self.stress_site(operands);
            }
            if let SsaInstr::CallDirect {
                callee, args, dsts, ..
            } = instr
            {
                if let Some(&leaf) = self.global.leaves.get(&callee.0) {
                    self.b.get(CTX);
                    self.b.get(SP);
                    for &arg in args {
                        self.get(arg);
                    }
                    self.b.call(leaf);
                    for &dst in dsts.iter().rev() {
                        self.put(dst);
                    }
                    continue;
                }
            }
            let direct_bif = match instr {
                SsaInstr::CallBif {
                    mod_atom,
                    fun_atom,
                    args,
                    ..
                } => direct_bif_key(
                    &self.global.low.atom_table,
                    *mod_atom,
                    *fun_atom,
                    args.len(),
                ),
                _ => None,
            };
            if splits_call(instr) && direct_bif.is_none() {
                let next = n.next.expect("call continuation");
                if self.is_direct() {
                    let check = self.direct_call_or_helper(instr, next);
                    self.work.push(Work::Edge(next, &[], self.frame_live));
                    self.check(check);
                } else {
                    self.call(instr, next);
                }
                return Ok(());
            }
            self.suspend_at = n
                .next
                .filter(|&next| index + 1 == n.end && self.plan.graph.nodes[next].cold_resume);
            let check = if let Some(key) = direct_bif {
                let SsaInstr::CallBif {
                    dst,
                    exc,
                    mod_atom,
                    fun_atom,
                    args,
                } = instr
                else {
                    unreachable!()
                };
                self.direct_bif(key, *mod_atom, *fun_atom, args);
                self.put(*dst);
                self.non_value(*dst);
                Check::Fail(*exc)
            } else {
                self.instruction(instr)?
            };
            self.suspend_at = None;
            if let Check::Fail(Some(_)) = check {
                // Side exits are last in their synthetic CFG node.
                assert_eq!(index + 1, n.end);
                self.work.push(Work::Edge(
                    n.next.expect("side-exit split"),
                    &[],
                    self.frame_live,
                ));
                self.check(check);
                return Ok(());
            }
            self.check(check);
        }
        self.flush_finite()?;
        if let Some(next) = n.next {
            self.work.push(Work::Edge(next, &[], self.frame_live));
        } else {
            self.index = bb.instrs.len();
            if self.global.stress_gc && self.plan.sites.contains_key(&(self.block, self.index)) {
                let mut operands = Vec::new();
                lower_rt::term_uses(&bb.term, &mut operands);
                self.stress_site(operands);
            }
            self.terminator(&bb.term)?;
        }
        Ok(())
    }

    fn check(&mut self, check: Check) {
        match check {
            Check::None => {}
            Check::Fail(None) => {
                self.b.open(0x04);
                self.propagate();
                self.b.byte(0x0b);
            }
            Check::Fail(Some(block)) => {
                self.open(0x04, None);
                self.work.push(Work::End);
                self.work.push(Work::Edge(
                    self.plan.graph.starts[block.0 as usize],
                    &[],
                    self.frame_live,
                ));
            }
        }
    }

    fn edge(&mut self, id: NodeId, args: &[ValId], from_frame: bool) {
        if self.is_direct() && from_frame != self.has_frame(id) {
            // The frame's allocating node dominates every framed node, so
            // only its own body allocates. Other edges can only leave the region.
            if from_frame {
                self.pop_frame_now();
            } else {
                assert_eq!(self.plan.frame_at, Some(id), "edge into a framed region");
            }
        }
        let n = &self.plan.graph.nodes[id];
        assert!(
            self.is_direct() || !n.resumes,
            "resumption always uses the typed continuation ABI"
        );
        let params = if n.start == 0 {
            self.f.blocks[n.block].params.as_slice()
        } else {
            &[]
        };
        assert_eq!(params.len(), args.len(), "Wasm block parameter arity");
        if !self.is_direct() && id == 0 && self.plan.weight.is_some() {
            self.resume_entry(args);
        } else if !self.is_direct()
            && (self.kind != BodyKind::Hot || self.plan.graph.owner[id] != self.region)
        {
            if self.plan.slotted_inputs[id] {
                for (i, &dst) in self.plan.inputs[id].iter().enumerate() {
                    let src = args.get(i).copied().unwrap_or(dst);
                    if self.plan.webs.of(dst) == BS_WEB_NONE {
                        self.b.get(SP);
                        self.get(src);
                        let offset =
                            self.plan.input_slots[dst.0 as usize].expect("region input has a slot");
                        self.b.store(ty(self.val(dst)), offset);
                    }
                }
            }
            self.b.get(CTX);
            self.b.get(SP);
            if !self.plan.slotted_inputs[id] {
                for (i, &val) in self.plan.inputs[id].iter().enumerate() {
                    self.get(args.get(i).copied().unwrap_or(val));
                }
            }
            if id == 0 {
                self.b.const_i32(1); // existing frame on the incoming edge
            }
            self.state.sync(&mut self.b);
            self.b.return_call(
                self.plan.regions[id]
                    .or(self.plan.cold_regions[id])
                    .expect("cross-region target has an entry"),
            );
        } else {
            self.parallel_copy(params, args);
            if let Some(depth) = self
                .labels
                .iter()
                .rev()
                .position(|label| *label == Some(id))
            {
                self.b.byte(0x0c);
                self.b.u32(depth as u32);
            } else {
                self.work.push(Work::Tree(id));
            }
        }
    }

    fn parallel_copy(&mut self, params: &[ValId], args: &[ValId]) {
        let mut moves: Vec<_> = params
            .iter()
            .copied()
            .zip(args.iter().copied())
            .filter(|(dst, src)| dst != src && self.plan.webs.of(*dst) == BS_WEB_NONE)
            .map(|(dst, src)| (dst, Some(src)))
            .collect();
        while !moves.is_empty() {
            if let Some(i) = moves
                .iter()
                .position(|&(dst, _)| !moves.iter().any(|&(_, src)| src == Some(dst)))
            {
                let (dst, src) = moves.swap_remove(i);
                if let Some(src) = src {
                    self.get(src);
                } else {
                    self.b.get(self.temp(ty(self.val(dst))));
                }
                self.put(dst);
            } else {
                // All remaining moves are cycles. Preserve one source to break
                // a cycle, then complete that cycle before reusing the temporary.
                let src = moves[0].1.expect("cycle must have an unsaved source");
                self.get(src);
                self.b.set(self.temp(ty(self.val(src))));
                for (_, next) in &mut moves {
                    if *next == Some(src) {
                        *next = None;
                    }
                }
            }
        }
    }

    fn pop_frame(&mut self) {
        if self.is_direct() {
            self.pop_direct_frame();
        } else if self.plan.frame != 0 {
            self.b.get(SP);
            self.b.const_i32(self.plan.frame);
            self.b.byte(0x6a);
            self.b.set(SP);
        }
    }

    fn return_to_caller(&mut self, vals: &[ValId]) {
        if self.is_direct() {
            self.pop_frame();
            for &v in vals {
                self.get(v);
            }
            self.b.get(direct::ST);
            self.b.byte(0x0f);
            return;
        }
        if self.plan.leaf.is_some() {
            for &v in vals {
                self.get(v);
            }
            self.b.byte(0x0f); // return
            return;
        }
        self.state.sync(&mut self.b);
        self.pop_frame();
        self.b.get(CTX);
        self.b.get(SP);
        for &v in vals {
            self.get(v);
        }
        self.b.get(SP);
        self.b.load(I32, CONT);
        self.b.return_call_indirect(self.plan.returns.sig);
    }

    fn propagate(&mut self) {
        self.sync_out();
        self.return_exception();
    }

    fn return_exception(&mut self) {
        self.pop_frame();
        if self.is_direct() {
            self.return_status(direct::EXCEPTION);
            return;
        }
        self.b.get(CTX);
        self.b.get(SP);
        self.b.failure_values(&self.f.ret_types);
        self.b.get(SP);
        self.b.load(I32, CONT);
        self.b.return_call_indirect(self.plan.returns.sig);
    }

    fn terminator(&mut self, term: &'a SsaTerm) -> Result<(), CompileError> {
        match term {
            SsaTerm::Return(vals) => self.return_to_caller(vals),
            SsaTerm::Jump { target, args } => self.edge(
                self.plan.graph.starts[target.0 as usize],
                args,
                self.frame_live,
            ),
            SsaTerm::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                self.get(*cond);
                match self.val(*cond) {
                    ssa::ValType::Term => {
                        self.b.const_i64(encode_atom(ATOM_TRUE));
                        self.b.byte(0x51);
                    }
                    ssa::ValType::I64 => {
                        self.b.byte(0x50);
                        self.b.byte(0x45);
                    }
                    ssa::ValType::Bool => {}
                    _ => unreachable!("verified LowSSA branch condition"),
                }
                self.open(0x04, None);
                self.work.push(Work::End);
                self.work.push(Work::Edge(
                    self.plan.graph.starts[else_bb.0 as usize],
                    else_args,
                    self.frame_live,
                ));
                self.work.push(Work::Else);
                self.work.push(Work::Edge(
                    self.plan.graph.starts[then_bb.0 as usize],
                    then_args,
                    self.frame_live,
                ));
            }
            SsaTerm::Switch {
                val,
                kind,
                cases,
                default,
                default_args,
            } => {
                self.switch(
                    *val,
                    *kind,
                    cases,
                    self.plan.graph.starts[default.0 as usize],
                    default_args,
                );
            }
            SsaTerm::TailCallDirect { callee, args } if *callee == self.f.id => {
                self.edge(0, args, self.frame_live)
            }
            SsaTerm::TailCallDirect { callee, args } => {
                if self.is_direct() {
                    self.tail_direct(*callee, args);
                    return Ok(());
                }
                self.state.sync(&mut self.b);
                let callee = &self.plans[self.global.indexes[&callee.0]];
                if callee.weight.is_some() {
                    direct::pop_resume_frame(&mut self.b, &mut self.global.object, self.plan.frame);
                } else {
                    self.pop_frame();
                }
                self.b.get(CTX);
                self.b.get(SP);
                for &arg in args {
                    self.get(arg);
                }
                callee.new_frame(&mut self.b);
                self.b.return_call(callee.entry);
            }
            SsaTerm::Raise { class, reason }
                if *class == EXC_ERROR
                    && self.constant[reason.0 as usize] == Some(encode_atom(ATOM_BADARITH)) =>
            {
                self.branch_badarith()?;
            }
            SsaTerm::Raise { class, reason } => {
                self.save_site();
                let helper =
                    self.helper(beamc_wasm_abi::Helper::Raise, SYM_RAISE, &[I32, I64, I64]);
                self.b.get(CTX);
                self.b.const_i64(*class);
                self.get(*reason);
                self.b.call(helper);
                self.after_helper();
                self.propagate();
            }
            SsaTerm::TailCallApply {
                mod_val,
                fun_val,
                args,
            } => {
                self.dynamic_call(Dynamic::Apply(*mod_val, *fun_val), args, None);
            }
            SsaTerm::TailCallFun { fun_val, args } => {
                self.dynamic_call(Dynamic::Fun(*fun_val), args, None);
            }
            SsaTerm::TailCallBif {
                mod_atom,
                fun_atom,
                args,
            } => {
                if let Some(key) = direct_bif_key(
                    &self.global.low.atom_table,
                    *mod_atom,
                    *fun_atom,
                    args.len(),
                ) {
                    self.direct_bif(key, *mod_atom, *fun_atom, args);
                    self.b.set(self.result_local);
                    if self.is_direct() {
                        self.return_tail_bif();
                        return Ok(());
                    }
                    self.state.sync(&mut self.b);
                    self.pop_frame();
                    self.b.get(CTX);
                    self.b.get(SP);
                    self.b.get(self.result_local);
                    self.b.get(SP);
                    self.b.load(I32, CONT);
                    self.b.return_call_indirect(self.plan.returns.sig);
                } else {
                    self.dynamic_call(Dynamic::Bif(*mod_atom, *fun_atom), args, None);
                }
            }
            SsaTerm::Unreachable => self.b.byte(0x00),
        }
        Ok(())
    }
}

impl<'a> Emitter<'a, '_> {
    fn switch(
        &mut self,
        value: ValId,
        kind: ssa::SwitchKind,
        cases: &'a [ssa::SwitchCase],
        default: NodeId,
        default_args: &'a [ValId],
    ) {
        if cases.is_empty() {
            self.edge(default, default_args, self.frame_live);
            return;
        }
        let mut arms: Vec<_> = cases
            .iter()
            .map(|case| SwitchArm {
                key: match (kind, case.key) {
                    (ssa::SwitchKind::TupleArity, ssa::SwitchKey::Small(n)) => n as u64,
                    (ssa::SwitchKind::TupleArity, ssa::SwitchKey::Atom(_)) => {
                        unreachable!("invalid tuple arity")
                    }
                    (_, ssa::SwitchKey::Atom(atom)) => encode_atom(atom),
                    (_, ssa::SwitchKey::Small(n)) => encode_small(n).expect("switch immediate"),
                },
                target: self.plan.graph.starts[case.target.0 as usize],
                args: &case.args,
            })
            .collect();
        // Ordering signed small keys by their encoded unsigned words would
        // split a dense range that crosses zero into two distant ranges.
        let signed_small = kind == ssa::SwitchKind::Exact
            && arms.iter().all(|a| a.key & TAG_SMALL_MASK == TAG_SMALL);
        if signed_small {
            for arm in &mut arms {
                arm.key ^= 1 << 63;
            }
        }
        arms.sort_unstable_by_key(|a| a.key);
        self.get(value);
        if kind == ssa::SwitchKind::TupleArity {
            self.b.byte(0xa7); // i32.wrap_i64
            self.b.const_i32(!(TAG_PRIMARY_MASK as u32));
            self.b.byte(0x71);
            self.b.load(I64, 0);
            self.b.const_i64(u64::from(HDR_ARITY_SHIFT));
            self.b.byte(0x88); // i64.shr_u
        } else if signed_small {
            self.b.const_i64(1 << 63);
            self.b.byte(0x85); // i64.xor
        }
        self.b.set(self.i64_temp);

        let stride = match kind {
            ssa::SwitchKind::TupleArity => 1,
            ssa::SwitchKind::Exact if arms.iter().all(|a| a.key & TAG_SMALL_MASK == TAG_SMALL) => {
                1 << SMALL_SHIFT
            }
            ssa::SwitchKind::Exact if arms.iter().all(|a| a.key & TAG_IMMED2_MASK == TAG_ATOM) => {
                1 << IMMED2_SHIFT
            }
            ssa::SwitchKind::Exact => 0,
        };
        let first = arms[0].key;
        let span = arms.last().unwrap().key - first;
        if arms.len() >= 3
            && stride > 0
            && span / stride < arms.len() as u64 * 2
            && span / stride <= 4096
        {
            self.open(0x02, None); // default
            for _ in &arms {
                self.open(0x02, None);
            }
            self.b.get(self.i64_temp);
            self.b.const_i64(first);
            self.b.byte(0x7d); // i64.sub
            self.b.tee(self.i64_aux);
            self.b.const_i64(span);
            self.b.byte(0x56); // i64.gt_u
            if stride > 1 {
                self.b.get(self.i64_aux);
                self.b.const_i64(stride - 1);
                self.b.byte(0x83);
                self.b.byte(0x50);
                self.b.byte(0x45);
                self.b.byte(0x72);
            }
            self.b.byte(0x0d); // br_if default
            self.b.u32(arms.len() as u32);
            self.b.get(self.i64_aux);
            self.b.const_i64(u64::from(stride.trailing_zeros()));
            self.b.byte(0x88);
            self.b.byte(0xa7);
            let mut table = vec![arms.len() as u32; (span / stride) as usize + 1];
            for (i, arm) in arms.iter().enumerate() {
                table[((arm.key - first) / stride) as usize] = i as u32;
            }
            self.b.byte(0x0e);
            self.b.u32(table.len() as u32);
            for index in table {
                self.b.u32(index);
            }
            self.b.u32(arms.len() as u32);
            self.work
                .push(Work::Edge(default, default_args, self.frame_live));
            self.work.push(Work::End);
            for arm in arms.iter().rev() {
                self.work
                    .push(Work::Edge(arm.target, arm.args, self.frame_live));
                self.work.push(Work::End);
            }
        } else {
            let count = arms.len();
            self.switch_defaults.push(self.labels.len());
            self.open(0x02, None);
            self.work
                .push(Work::Edge(default, default_args, self.frame_live));
            self.work.push(Work::EndSwitchDefault);
            self.work.push(Work::Sparse(
                Rc::from(arms),
                0..count,
                default,
                default_args,
                self.frame_live,
            ));
        }
    }

    fn sparse_switch(
        &mut self,
        arms: Rc<[SwitchArm<'a>]>,
        range: core::ops::Range<usize>,
        default: NodeId,
        default_args: &'a [ValId],
    ) {
        let middle = range.start + range.len() / 2;
        let arm = &arms[middle];
        self.b.get(self.i64_temp);
        self.b.const_i64(arm.key);
        self.b.byte(0x51);
        self.open(0x04, None);
        self.work.push(Work::End);
        // Keep exactly one default edge in the CFG. Binary leaves jump to
        // a local default label instead of emitting the successor repeatedly.
        if range.len() > 1 {
            let lower = range.start..middle;
            let upper = middle + 1..range.end;
            self.work.push(Work::SparseSplit(
                arms.clone(),
                lower,
                upper,
                arm.key,
                default,
                default_args,
                self.frame_live,
            ));
        } else {
            self.work.push(Work::SwitchDefault);
        }
        self.work.push(Work::Else);
        self.work
            .push(Work::Edge(arm.target, arm.args, self.frame_live));
    }
}

#[derive(Clone, Copy)]
enum Dynamic {
    Bif(u32, u32),
    Apply(ValId, ValId),
    Fun(ValId),
}

impl Emitter<'_, '_> {
    fn helper(&mut self, class: beamc_wasm_abi::Helper, name: &str, inputs: &[V]) -> Func {
        if class.class() != beamc_wasm_abi::HelperClass::Leaf {
            assert!(
                self.plan.sites.contains_key(&(self.block, self.index)),
                "{name} at a non-safepoint (function {:?}, block {}, instruction {})",
                self.f.id,
                self.block,
                self.index
            );
        }
        self.global.object.import(name, inputs, &[I64])
    }

    /// Allocates `plan.frame` bytes below SP. When the frame does not fit,
    /// the `if (result i32)` check calls the grow helper. Its `then` arm
    /// produces the grown SP from the local set by `tee` after `call(grow)`.
    fn allocate_frame(&mut self, existing_frame: Option<u32>) {
        let direct = self.is_direct();
        let grow = self.global.object.import(
            if direct {
                SYM_STACK_GROW_DIRECT
            } else {
                SYM_STACK_GROW
            },
            &[I32, I32, I32, I32],
            &[I32],
        );
        let b = &mut self.b;
        if let Some(existing_frame) = existing_frame {
            b.get(existing_frame);
            b.byte(0x45); // i32.eqz
            b.open(0x04);
        }
        let check = self.plan.frame < (1 << 31);
        let temp = self.grow_temp;
        if check {
            // Both addresses are in the same stack chunk.
            b.get(SP);
            b.ctx_load(I32, CTX_OFF_STACK_LIMIT);
            b.byte(0x6b); // i32.sub
            b.const_i32(self.plan.frame);
            b.byte(0x48); // i32.lt_s
            b.raw(&[0x04, I32 as u8]); // if (result i32)
        }
        if direct {
            self.global.boundary.sync_out(b, direct::ST);
        }
        b.publish_parent();
        b.get(CTX);
        b.get(SP);
        b.const_i32(self.plan.frame);
        b.table_index(self.plan.returns.link);
        b.call(grow);
        // The `then` arm of `if (result i32)` leaves this local's new SP.
        b.tee(temp);
        b.byte(0x45);
        b.open(0x04);
        if direct {
            b.failure_values(&self.f.ret_types);
            b.const_i64(direct::EXCEPTION);
            b.byte(0x0f);
        } else {
            b.get(CTX);
            b.get(SP);
            b.failure_values(&self.f.ret_types);
            b.get(SP);
            b.load(I32, CONT);
            b.return_call_indirect(self.plan.returns.sig);
        }
        b.byte(0x0b);
        if direct {
            self.global.boundary.sync_in(b, direct::ST);
        }
        b.get(temp);
        if check {
            b.byte(0x05);
            b.get(SP);
            b.const_i32(self.plan.frame);
            b.byte(0x6b); // i32.sub
            b.byte(0x0b);
        }
        b.set(SP);
        if self.global.stress_gc {
            // A direct callee reads this header when it pops its frame. Every
            // call publishes a site here first; stress builds check that.
            b.get(SP);
            b.const_i32(direct::SITE_POISON);
            b.store(I32, SITE);
        }
        if existing_frame.is_some() {
            b.byte(0x0b);
        }
    }

    fn spill(&mut self, val: ValId) {
        if self.plan.webs.of(val) == BS_WEB_NONE {
            self.b.get(SP);
            self.get(val);
            self.b.store(
                ty(self.val(val)),
                spill_offset(&self.plan.site_slots[&(self.block, self.index)], val),
            );
        }
    }

    fn reload(&mut self, val: ValId) {
        if self.plan.webs.of(val) == BS_WEB_NONE {
            reload_value(
                &mut self.b,
                self.f,
                self.plan,
                (self.block, self.index),
                val,
            );
            self.put(val);
        }
    }

    fn site_roots(&self) -> &[(ValId, GcRootKind)] {
        let roots = &self.plan.safepoints;
        let at = roots
            .partition_point(|r| (r.block as usize, r.instr as usize) < (self.block, self.index));
        &roots[at].roots
    }

    fn save_site(&mut self) {
        if self.is_direct() && self.enter_cold_frame() {
            self.cold_frame = true;
        }
        self.sync_out();
        let site = self.plan.sites[&(self.block, self.index)];
        let safepoints = &self.plan.safepoints;
        let at = safepoints
            .partition_point(|r| (r.block as usize, r.instr as usize) < (self.block, self.index));
        for &(root, _) in &safepoints[at].roots {
            self.spill(root);
        }
        self.b.publish(site);
    }

    fn return_if_block(&mut self) {
        self.b.tee(self.result_local);
        self.b.const_i64(BLOCK);
        self.b.byte(0x51);
        self.b.open(0x04);
        if let Some(resume) = self.suspend_at {
            let entry = self.plan.cold_resumes[resume]
                .or(self.plan.regions[resume])
                .expect("helper recovery continuation");
            self.materialize(resume, entry);
        }
        if self.is_direct() {
            self.b.failure_values(&self.f.ret_types);
            self.b.const_i64(direct::SUSPENDED);
        } else {
            self.b.const_i32(EXEC_SUSPENDED as u32);
        }
        self.b.byte(0x0f);
        self.b.byte(0x0b);
    }

    fn materialize(&mut self, resume: NodeId, continuation: Func) {
        // The callee or helper may have forwarded these roots in place.
        for &val in &self.plan.live[resume] {
            if self
                .site_roots()
                .binary_search_by_key(&val, |root| root.0)
                .is_err()
            {
                self.spill(val);
            }
        }
        self.write_continuation(continuation);
    }

    fn after_helper(&mut self) {
        self.return_if_block();
        self.sync_in();
        self.reload_roots();
        if core::mem::take(&mut self.cold_frame) {
            // The helper returned to a frameless node.
            self.pop_frame_now();
            self.frame_live = false;
        }
    }

    fn reload_roots(&mut self) {
        let n = self.site_roots().len();
        for i in 0..n {
            let (root, _) = self.site_roots()[i];
            self.reload(root);
        }
    }

    fn raise(&mut self, class: u64, reason: u64) {
        self.save_site();
        let helper = self.helper(beamc_wasm_abi::Helper::Raise, SYM_RAISE, &[I32, I64, I64]);
        self.call_raise(helper, class, reason);
        self.after_helper();
    }

    fn call_raise(&mut self, helper: Func, class: u64, reason: u64) {
        self.b.get(CTX);
        self.b.const_i64(class);
        self.b.const_i64(reason);
        self.b.call(helper);
    }

    fn branch_badarith(&mut self) -> Result<(), CompileError> {
        self.badarith_branch(0x0c)
    }

    /// Branches to the badarith sink with `br`, or with `br_if` on the i32
    /// on the stack.
    fn badarith_branch(&mut self, opcode: u8) -> Result<(), CompileError> {
        let site = self.badarith_site()?;
        self.badarith_branch_to(site, opcode);
        Ok(())
    }

    /// The dead-frame site that a badarith of the current instruction reports.
    fn badarith_site(&mut self) -> Result<u32, CompileError> {
        let rooted_site = self.plan.sites[&(self.block, self.index)];
        self.global.dead_frame_site(rooted_site)
    }

    fn badarith_branch_to(&mut self, site: u32, opcode: u8) {
        let exc_site = *self.exc_site.get_or_insert_with(|| {
            let local = (self.param_count + self.local_types.len()) as u32;
            self.local_types.push(I32);
            local
        });
        self.b.const_i32(site);
        self.b.set(exc_site);
        // emit_regions places the sink immediately outside the structured body.
        // Every enclosing Wasm block must have an entry in self.labels: a
        // raw b.open() between here and the body would shift the depth.
        // With a lazy frame, a second block separates frameless branches.
        let depth = if !self.lazy_frame() {
            self.labels.len()
        } else if self.frame_live {
            self.labels.len() + 1
        } else {
            self.frameless_sink = true;
            self.labels.len()
        };
        self.b.byte(opcode);
        self.b.u32(depth as u32);
    }

    /// Branches to the badarith sink on the i32 on the stack. Deferred float
    /// checks are older, so their first failure is reported instead.
    pub(super) fn fail_badarith(&mut self) -> Result<(), CompileError> {
        if self.pending_finite.is_empty() {
            return self.badarith_branch(0x0d); // br_if
        }
        self.open(0x04, None);
        self.recheck_finite();
        self.badarith_branch(0x0c)?;
        self.labels.pop();
        self.b.byte(0x0b);
        Ok(())
    }

    /// Tests the deferred float results together. `x - x` is +0.0 exactly
    /// for finite x and NaN otherwise, and a sum with a NaN is NaN.
    pub(super) fn flush_finite(&mut self) -> Result<(), CompileError> {
        if self.pending_finite.is_empty() {
            return Ok(());
        }
        self.sum_not_finite(0, self.pending_finite.len());
        self.b.raw(&[0x44, 0, 0, 0, 0, 0, 0, 0, 0]); // f64.const 0
        self.b.byte(0x62); // f64.ne
        if self.pending_finite.len() == 1 {
            let (_, site) = self.pending_finite[0];
            self.badarith_branch_to(site, 0x0d);
        } else {
            self.open(0x04, None);
            self.recheck_finite();
            self.b.byte(0x00); // one of them was not finite
            self.labels.pop();
            self.b.byte(0x0b);
        }
        self.pending_finite.clear();
        Ok(())
    }

    /// Pushes the sum of `x - x` over deferred results `start..end`, as a
    /// balanced tree so that the additions do not form one long chain.
    fn sum_not_finite(&mut self, start: usize, end: usize) {
        if end - start == 1 {
            let value = self.pending_finite[start].0;
            self.get(value);
            self.get(value);
            self.b.byte(0xa1); // f64.sub
        } else {
            let middle = start + (end - start) / 2;
            self.sum_not_finite(start, middle);
            self.sum_not_finite(middle, end);
            self.b.byte(0xa0); // f64.add
        }
    }

    /// In order, branches to the sink for the first deferred result that is
    /// not finite, with that operation's site.
    fn recheck_finite(&mut self) {
        for i in 0..self.pending_finite.len() {
            let (value, site) = self.pending_finite[i];
            self.get(value);
            self.get(value);
            self.b.byte(0xa1); // f64.sub
            self.b.raw(&[0x44, 0, 0, 0, 0, 0, 0, 0, 0]); // f64.const 0
            self.b.byte(0x62); // f64.ne
            self.badarith_branch_to(site, 0x0d);
        }
    }

    fn bump(&mut self, words: u32) {
        let ins = &self.f.blocks[self.block].instrs[self.index];
        assert!(
            words <= lower_rt::alloc_words(self.f, ins),
            "bump exceeds LowSSA reservation"
        );
        if self.is_direct() {
            self.b.get(direct::ST);
            self.b.byte(0xa7); // i32.wrap_i64
            self.b.get(direct::ST);
            self.b.const_i64(u64::from(words) * 8);
            self.b.byte(0x7c);
            self.b.set(direct::ST);
            return;
        }
        let hp = self
            .state
            .heap_top
            .expect("allocation needs a cached heap pointer");
        self.b.get(hp); // Return the old top to the allocation instruction.
        self.b.get(hp);
        self.b.const_i32(words * 8);
        self.b.byte(0x6a);
        self.b.set(hp);
    }

    fn xargs(&mut self, args: &[ValId]) {
        if args.len() > CTX_X_REG_COUNT {
            let helper = self
                .global
                .object
                .import(SYM_ENSURE_X_EXTRA, &[I32], &[I64]);
            self.b.get(CTX);
            self.b.call(helper);
            self.b.byte(0x1a);
        }
        for (i, &val) in args.iter().enumerate() {
            let offset = self.b.x_address(i);
            self.get(val);
            let typ = ty(self.val(val));
            if typ == I32 {
                self.b.byte(0xad); // zero the upper half of the term slot
            }
            self.b.store(if typ == I32 { I64 } else { typ }, offset);
        }
    }

    fn install_continuation(&mut self, node: NodeId) {
        for &val in &self.plan.live[node] {
            self.spill(val);
        }
        self.write_continuation(self.plan.regions[node].expect("call continuation entry"));
    }

    fn write_continuation(&mut self, continuation: Func) {
        self.b.get(SP);
        self.b.table_index(continuation);
        self.b.store(I32, CONT);
    }

    /// A callee with an unboxed result reports an exception only through the
    /// context's class, so its caller clears that class first.
    fn clear_exception_for(&mut self, callee: FuncId) {
        if self.global.function(callee).ret_types.first() != Some(&ssa::ValType::Term) {
            self.b.get(CTX);
            self.b.const_i64(EXC_NONE);
            self.b.store(I64, CTX_OFF_EXC_CLASS as u32);
        }
    }

    fn continuation(&mut self, instr: &SsaInstr) -> Check {
        for &val in &self.plan.live[self.node] {
            self.reload(val);
        }
        if let Some(dst) = trapping_arith(self.f, instr) {
            self.b.get(2);
            self.put(dst);
            self.b.get(2);
            self.b.const_i64(TERM_THE_NON_VALUE);
            self.b.byte(0x51);
            return Check::Fail(lower_rt::instr_side_exit(instr));
        }
        let (exc, ret_type) = match instr {
            SsaInstr::CallDirect {
                callee, dsts, exc, ..
            } => {
                for (i, &val) in dsts.iter().enumerate() {
                    self.b.get(i as u32 + 2);
                    self.put(val);
                }
                let index = self.global.indexes[&callee.0];
                if self.global.nothrow[index] {
                    return Check::None;
                }
                (
                    *exc,
                    self.global.function(*callee).ret_types.first().copied(),
                )
            }
            SsaInstr::CallBif { dst, exc, .. }
            | SsaInstr::CallFun { dst, exc, .. }
            | SsaInstr::CallApply { dst, exc, .. } => {
                self.b.get(2);
                self.put(*dst);
                (*exc, Some(ssa::ValType::Term))
            }
            SsaInstr::RecvWait { timeout_bb, .. } => {
                if let Some(timeout) = timeout_bb {
                    self.b.get(2);
                    self.b.byte(0x50);
                    self.b.byte(0x45);
                    return Check::Fail(Some(*timeout));
                }
                return Check::None;
            }
            _ => unreachable!("typed continuation must follow a splitting instruction"),
        };
        if ret_type == Some(ssa::ValType::Term) {
            self.b.get(2);
            self.b.const_i64(TERM_THE_NON_VALUE);
            self.b.byte(0x51);
        } else {
            self.b.ctx_load(I64, CTX_OFF_EXC_CLASS);
            self.b.byte(0x50);
            self.b.byte(0x45);
        }
        Check::Fail(exc)
    }

    fn call(&mut self, instr: &SsaInstr, resume: NodeId) {
        use beamc_wasm_abi::Helper;
        match instr {
            SsaInstr::CallDirect { callee, args, .. } => {
                self.state.sync(&mut self.b);
                self.install_continuation(resume);
                // The continuation reads this for an unboxed result, also
                // after an inlined base clause.
                self.clear_exception_for(*callee);
                let base_args: Vec<_> = args.iter().map(|&arg| base::BaseArg::Val(arg)).collect();
                if let Some((result, cost)) = self.base_guard(*callee, &base_args) {
                    // The continuation takes the clause's result as the callee's return.
                    self.b.open(0x04);
                    if cost != 0 {
                        self.b.get(CTX);
                        self.b.ctx_load(I64, CTX_OFF_REDS_LEFT);
                        self.b.const_i64(u64::from(cost));
                        self.b.byte(0x7d); // i64.sub
                        self.b.store(I64, CTX_OFF_REDS_LEFT as u32);
                    }
                    self.b.get(CTX);
                    self.b.get(SP);
                    self.b.get(result);
                    self.b
                        .return_call(self.plan.regions[resume].expect("call continuation entry"));
                    self.b.byte(0x0b);
                }
                let site = self.plan.sites[&(self.block, self.index)];
                // The callee publishes its own site at the next runtime
                // boundary. Walking its parent frame only needs this header.
                for i in 0..self.site_roots().len() {
                    let (root, _) = self.site_roots()[i];
                    if self.plan.live[resume].binary_search(&root).is_err() {
                        self.spill(root);
                    }
                }
                self.b.get(SP);
                self.b.const_i32(site);
                self.b.store(I32, SITE);
                self.b.get(CTX);
                self.b.get(SP);
                for &arg in args {
                    self.get(arg);
                }
                let callee = &self.plans[self.global.indexes[&callee.0]];
                callee.new_frame(&mut self.b);
                self.b.return_call(callee.entry);
            }
            SsaInstr::CallBif {
                mod_atom,
                fun_atom,
                args,
                ..
            } => {
                self.dynamic_call(Dynamic::Bif(*mod_atom, *fun_atom), args, Some(resume));
            }
            SsaInstr::CallApply {
                mod_val,
                fun_val,
                args,
                ..
            } => {
                self.dynamic_call(Dynamic::Apply(*mod_val, *fun_val), args, Some(resume));
            }
            SsaInstr::CallFun { fun_val, args, .. } => {
                self.dynamic_call(Dynamic::Fun(*fun_val), args, Some(resume));
            }
            SsaInstr::RecvWait { timeout, .. } => {
                self.install_continuation(resume);
                self.save_site();
                let helper = self.helper(Helper::RecvWait, SYM_RECV_WAIT, &[I32, I64, I64]);
                self.b.get(CTX);
                if let Some(timeout) = timeout {
                    self.get(*timeout);
                } else {
                    self.b.const_i64(TERM_THE_NON_VALUE);
                }
                self.b
                    .const_i64(u64::from(recv_wait_ignores_messages(self.f, self.block)));
                self.b.call(helper);
                self.return_if_block();
                self.b.get(CTX);
                self.b.get(SP);
                self.b.get(self.result_local);
                self.b.return_call(self.plan.regions[resume].unwrap());
            }
            _ => unreachable!("only calls and suspend ops need a continuation"),
        }
    }

    fn dynamic_call(&mut self, dynamic: Dynamic, args: &[ValId], resume: Option<NodeId>) -> Check {
        use beamc_wasm_abi::Helper;
        if !self.is_direct() {
            if let Some(resume) = resume {
                self.install_continuation(resume);
            }
        }
        self.save_site();
        self.xargs(args);
        let func = match dynamic {
            Dynamic::Fun(_) => self.helper(Helper::ApplyFun, SYM_APPLY_FUN, &[I32, I64, I64]),
            _ => self.helper(Helper::ApplyMfa, SYM_APPLY_MFA, &[I32, I64, I64, I64]),
        };
        self.b.get(CTX);
        match dynamic {
            Dynamic::Fun(fun) => self.get(fun),
            Dynamic::Apply(module, function) => {
                self.get(module);
                self.get(function);
            }
            Dynamic::Bif(module, function) => {
                self.b.const_i64(encode_atom(module));
                self.b.const_i64(encode_atom(function));
            }
        }
        self.b.const_i64(args.len() as u64);
        self.b.call(func);
        if self.is_direct() {
            return self.dynamic_result(resume);
        }
        self.return_if_block();
        if resume.is_none() {
            // An x-entry may enter the direct tier. Retire the empty chunk
            // now, while no direct caller still owns a pointer into it.
            if matches!(self.global.tier, Tier::CpsOnly) {
                self.pop_frame();
            } else {
                direct::pop_resume_frame(&mut self.b, &mut self.global.object, self.plan.frame);
            }
        }
        self.b.get(self.result_local);
        self.b.byte(0x50);
        self.b.open(0x04);
        self.b.get(CTX);
        self.b.get(SP);
        self.b.const_i64(TERM_THE_NON_VALUE);
        if let Some(resume) = resume {
            self.b.return_call(self.plan.regions[resume].unwrap());
        } else {
            self.b.get(SP);
            self.b.load(I32, CONT);
            self.b.return_call_indirect(self.plan.returns.sig);
        }
        self.b.byte(0x0b);
        self.b.get(CTX);
        self.b.get(SP);
        self.b.get(self.result_local);
        self.b.byte(0xa7);
        self.b.return_call_indirect(self.global.xentry);
        Check::None
    }
}

fn recv_wait_ignores_messages(f: &SsaFunction, start: usize) -> bool {
    let mut block = start;
    for _ in 0..16 {
        if f.blocks[block]
            .instrs
            .iter()
            .any(|i| matches!(i, SsaInstr::RecvPeek { .. }))
        {
            return false;
        }
        let SsaTerm::Jump { target, .. } = f.blocks[block].term else {
            return false;
        };
        block = target.0 as usize;
        if block == start {
            return true;
        }
    }
    false
}

impl Emitter<'_, '_> {
    fn instruction(&mut self, instr: &SsaInstr) -> Result<Check, CompileError> {
        use beamc_wasm_abi::Helper;
        match instr {
            SsaInstr::RedsCheck { cost } => self.reductions(*cost),
            SsaInstr::HeapCheck { words } => self.heap_check(*words),
            SsaInstr::MakeFun { dst, callee, free } => {
                self.save_site();
                self.xargs(free);
                let helper = self.helper(Helper::MakeFun, SYM_MAKE_FUN, &[I32, I64, I64, I64]);
                self.b.get(CTX);
                self.b
                    .table_index(self.global.xentries[callee.0 as usize].expect("fun x-entry"));
                self.b.byte(0xad);
                let arity = usize::from(self.global.function(*callee).arity) - free.len();
                self.b.const_i64(arity as u64);
                self.b.const_i64(free.len() as u64);
                self.b.call(helper);
                self.after_helper();
                self.b.get(self.result_local);
                self.put(*dst);
            }
            SsaInstr::Send {
                dst,
                pid,
                msg,
                move_unique,
            } => {
                self.save_site();
                let helper = self.helper(Helper::Send, SYM_SEND, &[I32, I64, I64, I64]);
                self.b.get(CTX);
                self.get(*pid);
                self.get(*msg);
                self.b.const_i64(u64::from(*move_unique));
                self.b.call(helper);
                self.after_helper();
                self.b.get(self.result_local);
                self.put(*dst);
                self.b.get(self.result_local);
                self.b.const_i64(TERM_THE_NON_VALUE);
                self.b.byte(0x51);
                return Ok(Check::Fail(None));
            }
            SsaInstr::RecvPeek { dst, has_msg } => {
                self.save_site();
                let helper = self.helper(Helper::RecvPeek, SYM_RECV_PEEK, &[I32]);
                self.b.get(CTX);
                self.b.call(helper);
                self.after_helper();
                self.b.get(self.result_local);
                self.put(*dst);
                self.b.get(self.result_local);
                self.b.const_i64(TERM_THE_NON_VALUE);
                self.b.byte(0x52);
                self.put(*has_msg);
            }
            SsaInstr::RecvRemove => {
                self.save_site();
                let helper = self.helper(Helper::RecvRemove, SYM_RECV_REMOVE, &[I32]);
                self.b.get(CTX);
                self.b.call(helper);
                self.after_helper();
            }
            SsaInstr::Prim {
                op,
                dsts,
                args,
                fail,
            } if lower_rt::bs_inline_class(&self.plan.webs, instr).is_some() => {
                return self.binary_web(op, dsts, args, *fail);
            }
            _ => return self.scalar(instr),
        }
        Ok(Check::None)
    }
}

impl Emitter<'_, '_> {
    fn charge_bif(&mut self) {
        // The resolver charges one reduction when it enters a BIF. Keep that
        // charge for the new inline paths, including an existing deficit.
        if self.is_direct() {
            self.b.charge_packed(1);
            return;
        }
        let reds = self.state.reds.unwrap_or(self.result_local);
        if self.state.reds.is_none() {
            self.b.get(CTX);
            self.b.ctx_load(I64, CTX_OFF_REDS_LEFT);
            self.b.set(reds);
        }
        self.b.get(reds);
        self.b.get(reds);
        self.b.const_i64(i64::MIN as u64);
        self.b.raw(&[0x52, 0xad, 0x7d]); // i64.ne; i64.extend_i32_u; i64.sub
        if self.state.reds.is_some() {
            self.b.set(reds);
        } else {
            self.b.store(I64, CTX_OFF_REDS_LEFT as u32);
        }
    }

    fn reductions(&mut self, cost: u32) {
        if self.plan.elide_reds && self.block == 0 && self.index == 0 {
            return;
        }
        assert_eq!(self.plan.graph.nodes[self.node].start, self.index);
        let resume = self.plan.resumes[self.node].expect("reduction resume");
        if self.is_direct() {
            self.b.charge_packed(cost);
            self.b.get(direct::ST);
            self.b.const_i64(1 << 32);
            self.b.byte(0x53); // i64.lt_s
        } else {
            let reds = self
                .state
                .reds
                .expect("reduction check needs a cached counter");
            self.b.get(reds);
            self.b.const_i64(u64::from(cost));
            self.b.byte(0x7d);
            self.b.tee(reds);
            self.b.const_i64(0);
            self.b.byte(0x57); // i64.le_s
        }
        self.b.open(0x04);
        let allocated = self.enter_cold_frame();
        for &val in &self.plan.live[self.node] {
            // save_site spills and publishes the roots.
            if self
                .site_roots()
                .binary_search_by_key(&val, |root| root.0)
                .is_err()
            {
                self.spill(val);
            }
        }
        self.b.get(SP);
        self.b.table_index(resume);
        self.b.store(I32, CONT);
        self.save_site();
        let yield_fn = self.helper(beamc_wasm_abi::Helper::Yield, SYM_YIELD, &[I32]);
        self.b.get(CTX);
        self.b.call(yield_fn);
        self.b.byte(0x1a);
        if self.is_direct() {
            self.return_status(direct::SUSPENDED);
        } else {
            self.b.const_i32(EXEC_SUSPENDED as u32);
            self.b.byte(0x0f);
        }
        self.b.byte(0x0b);
        // The suspended frame belongs to the retry continuation.
        self.frame_live &= !allocated;
    }

    fn heap_check(&mut self, words: u32) {
        let bytes = u64::from(words) * 8;
        let check = bytes < (1 << 31);
        if check {
            if self.is_direct() {
                if let Some(limit) = self.direct_heap_limit {
                    self.b.get(limit);
                } else {
                    self.b.ctx_load(I32, CTX_OFF_HEAP_LIMIT);
                }
                self.b.get(direct::ST);
                self.b.byte(0xa7); // i32.wrap_i64
            } else {
                self.b.get(
                    self.state
                        .heap_limit
                        .expect("heap check needs a cached limit"),
                );
                self.b.get(
                    self.state
                        .heap_top
                        .expect("heap check needs a cached heap pointer"),
                );
            }
            self.b.byte(0x6b); // i32.sub
            self.b.const_i32(bytes as u32);
            self.b.byte(0x48); // i32.lt_s
            if self.global.stress_gc {
                self.stress_gc_enabled();
                self.b.byte(0x72);
            }
            self.b.open(0x04);
        }
        self.save_site();
        let gc_alloc = self.helper(beamc_wasm_abi::Helper::GcAlloc, SYM_GC_ALLOC, &[I32, I64]);
        self.b.get(CTX);
        self.b.const_i64(u64::from(words));
        self.b.call(gc_alloc);
        self.after_helper();
        if check {
            self.b.byte(0x0b);
        }
    }

    fn stress_gc_enabled(&mut self) {
        let symbol = self
            .global
            .object
            .import_data(beamc_wasm_abi::SYM_STRESS_FLAGS);
        self.b.address(symbol, 0);
        self.b.load(I32, 0);
        self.b.const_i32(beamc_wasm_abi::STRESS_GC);
        self.b.byte(0x71);
    }
}

impl Emitter<'_, '_> {
    fn stress_site(&mut self, mut operands: Vec<ValId>) {
        let safepoints = &self.plan.safepoints;
        let at = safepoints
            .partition_point(|r| (r.block as usize, r.instr as usize) < (self.block, self.index));
        let across = &safepoints[at].roots;
        operands.sort_unstable();
        operands.dedup();
        operands.retain(|&val| {
            let t = self.val(val);
            matches!(t, ssa::ValType::Term | ssa::ValType::RawHeapPtr)
                && self.plan.remat[val.0 as usize].is_none()
                && self.plan.webs.of(val) == BS_WEB_NONE
                && across.binary_search_by_key(&val, |r| r.0).is_err()
        });
        self.stress_gc_enabled();
        self.b.open(0x04);
        self.save_site();

        let size = operands.len() as u32;
        if size > 0 {
            let scratch =
                self.global
                    .object
                    .import(beamc_wasm_abi::SYM_GC_ROOTS, &[I32, I32], &[I32]);
            self.b.get(CTX);
            self.b.const_i32(size);
            self.b.call(scratch);
            self.b.set(self.i32_aux);
            for (i, &val) in operands.iter().enumerate() {
                self.b.get(self.i32_aux);
                self.get(val);
                if self.val(val) == ssa::ValType::RawHeapPtr {
                    self.b.const_i64(TAG_PRIMARY_BOXED);
                    self.b.byte(0x84); // i64.or
                    self.b.const_i64(0);
                    self.get(val);
                    self.b.const_i64(0);
                    self.b.byte(0x52); // i64.ne
                    self.b.byte(0x1b); // select, preserve a null raw pointer
                }
                self.b.store(I64, i as u32 * 8);
            }
        }

        let collect =
            self.global
                .object
                .import(beamc_wasm_abi::SYM_GC_WITH_ROOTS, &[I32, I32], &[I64]);
        self.b.get(CTX);
        self.b.const_i32(size);
        self.b.call(collect);
        self.after_helper();
        for (i, &val) in operands.iter().enumerate() {
            self.b.get(self.i32_aux);
            self.b.load(I64, i as u32 * 8);
            if self.val(val) == ssa::ValType::RawHeapPtr {
                self.b.const_i64(!TAG_PRIMARY_MASK);
                self.b.byte(0x83);
            }
            self.put(val);
        }
        self.b.byte(0x0b);
    }
}
