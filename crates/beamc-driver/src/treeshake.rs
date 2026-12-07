//! Closed-world module-level reachability pruning (tree-shaking).
//!
//! Given a closed-world set of `.beam` inputs and a root specification (`--entry`,
//! `--keep-module`, `--keep-boot`, plus implicit `beamrt` runtime hooks), this pass
//! computes the conservative transitive closure of reachable modules before SSA lifting
//! and compilation.
//!
//! # Soundness Model
//!
//! Erlang/Elixir programs can invoke functions dynamically via `apply/3`, `spawn/3`,
//! `gen_server` / `supervisor` callback modules, `-behaviour(...)` attributes, or literal
//! `{M, F, A}` terms. To guarantee zero false prunes (`undef` at runtime) without needing
//! fragile call-graph heuristics, a module `A` is treated as referencing every input module
//! whose name appears as an atom anywhere in:
//! 1. `A`'s BEAM atom table (`AtU8` / `Atom` — covers `ImpT`, `ExpT`, `Code`, `FunT`, `Recs`),
//! 2. `A`'s literal table (`LitT` ETF terms), and
//! 3. `A`'s module attributes (`Attr` ETF chunk).
//!
//! Because `beamc_core::beam::etf::EtfTerm` stores decoded terms in a flat `Vec<EtfNode>`
//! arena, atom extraction over arbitrarily nested literals/attributes is a single linear
//! scan with zero OS-stack recursion.
//!
//! # Function-Level Pruning (`prune_beam_module_functions`)
//!
//! For kept modules whose full export set was not demanded (partial modules),
//! [`prune_beam_module_functions`] removes unreachable functions from `BeamModule::code`
//! before SSA lifting and reflection extraction, while always retaining:
//! - `module_info/0,1`, `-nifs`, `-on_load`, and at least one representative function;
//! - the transitive local call (`OP_CALL*`) and `FunT` (`OP_MAKE_FUN3`) closure of every
//!   kept function (compacting `m.funs` and remapping `OP_MAKE_FUN3` indices).
//!
//! Tradeoffs to keep in mind (disable via `--no-prune-functions` if needed):
//! - Compacting `FunT` changes closure indices for kept anonymous functions, which is
//!   transparent to closed-world AOT calls but alters raw `FunT` table ordering.
//! - Pruned exports are removed from `m.exports` before [`ModuleReflection`] is built, so
//!   `Mod:module_info(exports)` and `erlang:function_exported/3` reflect only retained
//!   exports; Elixir's compiler-generated `__info__(:functions)` returns a static literal
//!   list baked at `.beam` compile time and may still list exports pruned from `m.exports`.

use std::collections::{HashMap, HashSet, VecDeque};
use std::io::Read;
use std::path::{Path, PathBuf};

use beamc_core::beam::etf::{decode_etf, EtfNode, EtfTerm};
use beamc_core::beam::opcodes;
use beamc_core::beam::{BeamArg, BeamInstr, BeamModule};
use beamc_core::CompileError;

use crate::decode_beam;
use crate::pipeline::par_map;

/// Core runtime hook modules that `beamrt` may invoke directly in any executable
/// (error handling, BIF fallbacks, internal ERTS signal/GC/purge helpers).
const CORE_RUNTIME_HOOKS: &[&str] = &[
    "atomics",
    "counters",
    "erlang",
    "error_handler",
    "erts_code_purger",
    "erts_dirty_process_signal_handler",
    "erts_internal",
    "erts_literal_area_collector",
    "erts_trace_cleaner",
    "persistent_term",
    "prim_eval",
];

/// Additional OTP preload modules kept automatically when booting via `init` / `erl_init`
/// or when a `.boot` script is supplied (`--keep-boot`).
const OTP_BOOT_HOOKS: &[&str] = &[
    "erl_init",
    "erl_prim_loader",
    "erl_tracer",
    "init",
    "prim_buffer",
    "prim_file",
    "prim_inet",
    "prim_net",
    "prim_socket",
    "prim_tty",
    "prim_zip",
    "socket_registry",
    "zlib",
];

/// Configuration for closed-world module reachability pruning.
#[derive(Debug, Clone, Default)]
pub struct TreeShakeConfig {
    /// Explicit root module names (all exports kept, e.g. from `--keep-app` or module-level API).
    pub roots: Vec<String>,
    /// Explicit `--keep-app` application names (activate matching `{application, AppName, Props}`
    /// conditional specs in embedded release boot tables).
    pub keep_apps: Vec<String>,
    /// Explicit entry MFAs (`(module, function, arity)`, e.g. from `--entry` or default `main`).
    /// When provided without OTP boot, reachability starts from these exact functions rather than
    /// pulling in every unrelated export of the entry module or `erlang`/`error_handler`.
    pub entry_mfas: Vec<(String, String, u32)>,
    /// Module patterns to force-keep (exact name or trailing `*` prefix wildcard,
    /// e.g. `rabbit_*`).
    pub keep_patterns: Vec<String>,
    /// Raw OTP `.boot` file payloads (ETF `{script, ...}`, uncompressed or tag-80
    /// zlib-compressed). Every atom matching an input module is added to the root set.
    pub boot_etf: Vec<Vec<u8>>,
    /// Keep `beamrt` runtime hook modules present in the input.
    pub include_runtime_hooks: bool,
}

/// Summary and index mask produced by [`tree_shake_beams`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TreeShakeReport {
    /// Total number of input `.beam` modules before pruning.
    pub total_modules: usize,
    /// Number of reachable modules kept.
    pub kept_modules: usize,
    /// Number of unreachable modules pruned.
    pub pruned_modules: usize,
    /// Indices into the original input slice to keep, strictly in original input order.
    pub kept_indices: Vec<usize>,
    /// Names of pruned modules, in original input order.
    pub pruned_names: Vec<String>,
    /// Per-kept-module function reachability mask (aligned with `kept_indices`).
    /// `None` means keep all functions in the module; `Some(mask)` lists per-function
    /// reachability for partial modules (`!all_exports_queued`).
    pub kept_funcs: Vec<Option<Vec<bool>>>,
    /// Total functions across kept modules before function-level pruning.
    pub total_functions: usize,
    /// Reachable functions retained across kept modules.
    pub kept_functions: usize,
    /// Unreachable functions eligible for pruning inside kept modules.
    pub pruned_functions: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConditionalEdgeKind {
    /// Embedded `{application, AppName, Props}` spec: gated on `AppName` being started
    /// (in `--keep-app` transitive closure when `--keep-app` is given, else any reachable atom).
    AppSpec,
    /// Elixir consolidated protocol `struct_impl_for/1` branch: gated on `StructMod` being
    /// reachable from outside protocol dispatch.
    ProtocolStruct,
}

#[derive(Clone)]
struct ConditionalEdge {
    kind: ConditionalEdgeKind,
    guard_atom: String,
    atoms: Vec<String>,
    exports: Vec<(String, String, u32)>,
}

type CallArgAtoms = ((String, String, u32, usize), Vec<String>);
type TrampolineEntry = ((String, u32), (String, String, u32));

#[derive(Clone)]
struct FuncSummary {
    local_calls: Vec<(usize, bool)>,
    ext_calls: Vec<(String, String, u32)>,
    /// Dynamic calls where module and arity are statically known (`OP_APPLY`/`OP_APPLY_LAST`),
    /// e.g. `prim_file:Func(Path)` -> `("prim_file", 1)`.
    arity_calls: Vec<(String, u32)>,
    /// Dynamic calls where module and function name are statically known (`spawn*`/`apply/3`),
    /// e.g. `erlang:spawn_opt(erlang, apply, [Fun, []], [monitor])` -> `("erlang", "apply")`.
    mod_fun_calls: Vec<(String, String)>,
    value_atoms: Vec<String>,
    returned_tags: Vec<String>,
    /// Process names registered via `erlang:register(Atom, Pid)`.
    registered_names: Vec<String>,
    /// True if `erlang:register(Var, Pid)` is called with a non-constant name.
    has_dynamic_register: bool,
    /// Applications explicitly started/loaded via `application:{start,ensure_started,ensure_all_started,load}(App, ...)`
    /// or `Elixir.Application:*` with a constant atom argument.
    started_app_calls: Vec<String>,
    /// Value atoms constructed exclusively for a `try ... RegName ! Msg catch ... end` where
    /// neither `Msg` nor any intermediate `y` register escapes; flushed if `RegName` is ever
    /// registered or referenced in `value_atoms` (or if any dynamic `register/2` is reachable).
    guarded_sends: Vec<(String, Vec<String>)>,
    /// Atom-gated conditional edges (embedded `{application, App, Props}` specs and Elixir
    /// consolidated protocol `struct_impl_for/1` dispatch branches), activated once `guard_atom`
    /// is reached from outside the conditional edge.
    conditional_edges: Vec<ConditionalEdge>,
    /// Atoms/literals passed directly as argument `arg_idx` of external call `(M, F, A)`;
    /// skipped during BFS if `(M, F, A, arg_idx)` is proven to forward exclusively to a
    /// non-module BIF storage/lookup key argument (e.g. `defdelegate` over `persistent_term`).
    call_arg_atoms: Vec<CallArgAtoms>,
}

struct ModuleIndex {
    name: String,
    has_functions: bool,
    fallback_atoms: Vec<String>,
    functions: Vec<FuncSummary>,
    /// Pure tail-call trampolines (`defdelegate`) `((fun, arity) -> (target_mod, target_fun, arity))`
    /// for interprocedural non-module storage-key argument propagation.
    trampolines: Vec<TrampolineEntry>,
    /// Function name -> `(arity, func_idx)` pairs for zero-allocation `&str` MFA lookups.
    mfa_to_func: crate::FastMap<String, Vec<(u32, usize)>>,
    exports: Vec<(usize, String, u32)>,
    on_load: Option<usize>,
    /// Exported `on_load/0` function index (even without `-on_load`), matching `beamrt`'s
    /// `boot_entry` (`crates/beamrt/src/exports.rs:1945-1956`) for preloaded modules like
    /// `prim_socket` and `prim_net`.
    exported_on_load: Option<usize>,
    record_default_atoms: Vec<String>,
    record_default_exports: Vec<(String, String, u32)>,
}

impl ModuleIndex {
    #[inline]
    fn lookup_mfa(&self, name: &str, arity: u32) -> Option<usize> {
        lookup_mfa_map(&self.mfa_to_func, name, arity)
    }
}

#[inline]
fn lookup_mfa_map(
    map: &crate::FastMap<String, Vec<(u32, usize)>>,
    name: &str,
    arity: u32,
) -> Option<usize> {
    map.get(name)?
        .iter()
        .find_map(|&(a, fi)| (a == arity).then_some(fi))
}

fn xreg_num(arg: &BeamArg) -> Option<u32> {
    match arg {
        BeamArg::XReg(r) => Some(*r),
        BeamArg::TypedReg {
            reg, is_y: false, ..
        } => Some(*reg),
        _ => None,
    }
}

fn is_xreg(arg: &BeamArg, expected: u32) -> bool {
    xreg_num(arg) == Some(expected)
}

fn is_x0(arg: &BeamArg) -> bool {
    is_xreg(arg, 0)
}

fn is_match_or_meta_opcode(op: u16) -> bool {
    matches!(
        op,
        opcodes::OP_LABEL
            | opcodes::OP_FUNC_INFO
            | opcodes::OP_INT_CODE_END
            | opcodes::OP_LINE
            | opcodes::OP_EXECUTABLE_LINE
            | opcodes::OP_DEBUG_LINE
            | opcodes::OP_IS_LT
            | opcodes::OP_IS_GE
            | opcodes::OP_IS_EQ
            | opcodes::OP_IS_NE
            | opcodes::OP_IS_EQ_EXACT
            | opcodes::OP_IS_NE_EXACT
            | opcodes::OP_IS_INTEGER
            | opcodes::OP_IS_FLOAT
            | opcodes::OP_IS_NUMBER
            | opcodes::OP_IS_ATOM
            | opcodes::OP_IS_PID
            | opcodes::OP_IS_REFERENCE
            | opcodes::OP_IS_PORT
            | opcodes::OP_IS_NIL
            | opcodes::OP_IS_BINARY
            | opcodes::OP_IS_LIST
            | opcodes::OP_IS_NONEMPTY_LIST
            | opcodes::OP_IS_TUPLE
            | opcodes::OP_TEST_ARITY
            | opcodes::OP_SELECT_VAL
            | opcodes::OP_SELECT_TUPLE_ARITY
            | opcodes::OP_IS_BOOLEAN
            | opcodes::OP_IS_FUNCTION
            | opcodes::OP_IS_FUNCTION2
            | opcodes::OP_IS_BITSTR
            | opcodes::OP_IS_MAP
            | opcodes::OP_HAS_MAP_FIELDS
            | opcodes::OP_GET_MAP_ELEMENTS
            | opcodes::OP_IS_TAGGED_TUPLE
            | opcodes::OP_IS_ANY_NATIVE_RECORD
            | opcodes::OP_IS_NATIVE_RECORD
            | opcodes::OP_IS_RECORD_ACCESSIBLE
            | opcodes::OP_GET_RECORD_ELEMENTS
            | opcodes::OP_GET_RECORD_FIELD
            | opcodes::OP_BS_START_MATCH3
            | opcodes::OP_BS_START_MATCH4
            | opcodes::OP_BS_MATCH
            | opcodes::OP_BS_MATCH_STRING
            | opcodes::OP_BS_TEST_TAIL2
            | opcodes::OP_BS_TEST_UNIT
    )
}

fn atom_str(m: &BeamModule, idx: u32) -> Option<&str> {
    m.atoms
        .get(idx as usize)
        .map(String::as_str)
        .filter(|s| !s.is_empty())
}

/// Iteratively walk an ETF term arena without OS-stack recursion:
/// - `EtfNode::Export { module, function, arity }` records an exact MFA call target.
/// - `EtfNode::NativeRecord { module, values, .. }` records `module` and scans field values.
/// - Inside an OTP `.app` spec tuple `{application, AppName, Props}`, records a conditional
///   edge gated on `AppName` (still skipping `{modules, [...]}` matching `parse_app_file`),
///   so embedded release `.app` tables only pull in `{mod, ...}` and `{applications, ...}`
///   for applications that are actually started or referenced.
fn collect_etf_refs(
    term: &EtfTerm,
    atoms_out: &mut HashSet<String>,
    exports_out: &mut HashSet<(String, String, u32)>,
    cond_edges_out: Option<&mut Vec<ConditionalEdge>>,
) {
    if term.nodes.is_empty() {
        return;
    }
    collect_etf_refs_from_node(term, term.root, false, atoms_out, exports_out, cond_edges_out);
}

fn collect_etf_refs_from_node(
    term: &EtfTerm,
    start_node: u32,
    start_in_app_props: bool,
    atoms_out: &mut HashSet<String>,
    exports_out: &mut HashSet<(String, String, u32)>,
    mut cond_edges_out: Option<&mut Vec<ConditionalEdge>>,
) {
    let is_atom = |id: u32, expected: &str| -> bool {
        matches!(term.nodes.get(id as usize), Some(EtfNode::Atom(s)) if s == expected)
    };
    let atom_at = |id: u32| -> Option<&str> {
        match term.nodes.get(id as usize) {
            Some(EtfNode::Atom(s)) if !s.is_empty() => Some(s.as_str()),
            _ => None,
        }
    };

    // Work items: `(node_id, in_app_props_list)`.
    let mut stack: Vec<(u32, bool)> = vec![(start_node, start_in_app_props)];
    while let Some((id, in_app_props)) = stack.pop() {
        let Some(node) = term.nodes.get(id as usize) else {
            continue;
        };
        match node {
            EtfNode::Atom(s) => {
                if !s.is_empty() {
                    atoms_out.insert(s.clone());
                }
            }
            EtfNode::Export {
                module,
                function,
                arity,
            } => {
                if let (Some(m), Some(f)) = (atom_at(*module), atom_at(*function)) {
                    exports_out.insert((m.to_owned(), f.to_owned(), *arity));
                }
            }
            EtfNode::NativeRecord { module, values, .. } => {
                if let Some(m) = atom_at(*module) {
                    atoms_out.insert(m.to_owned());
                }
                for &v in values {
                    stack.push((v, false));
                }
            }
            EtfNode::Tuple(elems) => {
                // `{application, AppName, Props}` where `Props` is a list: when `cond_edges_out`
                // is provided, gate `Props` (excluding `{modules, [...]}`) on `AppName` becoming
                // reachable from outside this spec; otherwise preserve `AppName` and descend.
                if elems.len() == 3
                    && is_atom(elems[0], "application")
                    && atom_at(elems[1]).is_some()
                    && matches!(
                        term.nodes.get(elems[2] as usize),
                        Some(EtfNode::Cons { .. } | EtfNode::Nil)
                    )
                {
                    if let Some(cond_out) = cond_edges_out.as_deref_mut() {
                        let app_name = atom_at(elems[1]).unwrap().to_owned();
                        let mut sub_atoms = HashSet::new();
                        let mut sub_exports = HashSet::new();
                        collect_etf_refs_from_node(
                            term,
                            elems[2],
                            true,
                            &mut sub_atoms,
                            &mut sub_exports,
                            Some(cond_out),
                        );
                        cond_out.push(ConditionalEdge {
                            kind: ConditionalEdgeKind::AppSpec,
                            guard_atom: app_name,
                            atoms: sub_atoms.into_iter().collect(),
                            exports: sub_exports.into_iter().collect(),
                        });
                        continue;
                    }
                    stack.push((elems[2], true));
                    stack.push((elems[1], false));
                    continue;
                }
                // Inside `.app` `Props`, skip `{modules, [...]}` (same rule as `parse_app_file`).
                if in_app_props && elems.len() == 2 && is_atom(elems[0], "modules") {
                    continue;
                }
                for &e in elems {
                    stack.push((e, false));
                }
            }
            EtfNode::Cons { head, tail } => {
                stack.push((*tail, in_app_props));
                stack.push((*head, in_app_props));
            }
            EtfNode::Map { keys, values } => {
                for &k in keys {
                    stack.push((k, false));
                }
                for &v in values {
                    stack.push((v, false));
                }
            }
            EtfNode::Int(_)
            | EtfNode::BigInt { .. }
            | EtfNode::Nil
            | EtfNode::FloatBits(_)
            | EtfNode::Binary { .. } => {}
        }
    }
}

struct CachedLitRefs {
    atoms: Vec<String>,
    exports: Vec<(String, String, u32)>,
    cond_edges: Vec<ConditionalEdge>,
}

/// Iteratively collect value-producing atoms and `LiteralRef` indices from a `BeamArg`,
/// lazily caching per-literal ETF traversal results to avoid rescanning large literals.
fn collect_arg_refs(
    arg: &BeamArg,
    m: &BeamModule,
    decoded_lits: &[Option<EtfTerm>],
    lit_cache: &mut [Option<CachedLitRefs>],
    atoms_out: &mut HashSet<String>,
    exports_out: &mut HashSet<(String, String, u32)>,
    mut cond_edges_out: Option<&mut Vec<ConditionalEdge>>,
) {
    let mut stack = vec![arg];
    while let Some(a) = stack.pop() {
        match a {
            BeamArg::Atom(idx) => {
                if let Some(s) = atom_str(m, *idx) {
                    atoms_out.insert(s.to_owned());
                }
            }
            BeamArg::LiteralRef(idx) => {
                let li = *idx as usize;
                if li < decoded_lits.len() {
                    if lit_cache[li].is_none() {
                        let mut la = HashSet::new();
                        let mut le = HashSet::new();
                        let mut lc = Vec::new();
                        if let Some(term) = &decoded_lits[li] {
                            collect_etf_refs(term, &mut la, &mut le, Some(&mut lc));
                        }
                        lit_cache[li] = Some(CachedLitRefs {
                            atoms: la.into_iter().collect(),
                            exports: le.into_iter().collect(),
                            cond_edges: lc,
                        });
                    }
                    if let Some(cached) = &lit_cache[li] {
                        for a in &cached.atoms {
                            atoms_out.insert(a.clone());
                        }
                        for e in &cached.exports {
                            exports_out.insert(e.clone());
                        }
                        if let Some(cond_out) = cond_edges_out.as_deref_mut() {
                            cond_out.extend(cached.cond_edges.iter().cloned());
                        } else {
                            for ce in &cached.cond_edges {
                                atoms_out.insert(ce.guard_atom.clone());
                                for a in &ce.atoms {
                                    atoms_out.insert(a.clone());
                                }
                                for e in &ce.exports {
                                    exports_out.insert(e.clone());
                                }
                            }
                        }
                    }
                }
            }
            BeamArg::List(items) => {
                for item in items {
                    stack.push(item);
                }
            }
            _ => {}
        }
    }
}

fn arg_mentions_x0(arg: &BeamArg) -> bool {
    let mut stack = vec![arg];
    while let Some(a) = stack.pop() {
        if is_x0(a) {
            return true;
        }
        if let BeamArg::List(items) = a {
            for item in items {
                stack.push(item);
            }
        }
    }
    false
}

/// Check whether the 2-tuple branch at `label_target` inside `body` immediately unpacks `x0`
/// without reading element 0 (`get_tuple_element(x0, 0, _)`) or letting `x0` escape.
fn arity2_branch_discards_tag(
    body: &[BeamInstr],
    label_pos: &HashMap<u32, usize>,
    label_target: u32,
) -> bool {
    let Some(&start) = label_pos.get(&label_target) else {
        return false;
    };
    for instr in &body[start + 1..] {
        match instr.opcode {
            opcodes::OP_LINE
            | opcodes::OP_EXECUTABLE_LINE
            | opcodes::OP_DEBUG_LINE
            | opcodes::OP_TEST_HEAP
            | opcodes::OP_INIT_YREGS
            | opcodes::OP_TRIM
            | opcodes::OP_ALLOCATE
            | opcodes::OP_ALLOCATE_ZERO
            | opcodes::OP_ALLOCATE_HEAP
            | opcodes::OP_ALLOCATE_HEAP_ZERO => continue,
            opcodes::OP_GET_TUPLE_ELEMENT => {
                if let [src, BeamArg::Unsigned(elem_idx), dst] = instr.args.as_slice() {
                    if is_x0(src) {
                        if *elem_idx == 0 {
                            return false;
                        }
                        if is_x0(dst) {
                            return true;
                        }
                        continue;
                    }
                    if is_x0(dst) {
                        return true;
                    }
                    continue;
                }
                return false;
            }
            opcodes::OP_MOVE => {
                if let [src, dst] = instr.args.as_slice() {
                    if is_x0(src) {
                        return false;
                    }
                    if is_x0(dst) {
                        return true;
                    }
                    continue;
                }
                return false;
            }
            opcodes::OP_PUT_TUPLE2 | opcodes::OP_PUT_LIST => {
                // `put_tuple2 Dst, Elems` or `put_list H, T, Dst`
                let (dst, srcs) = if instr.opcode == opcodes::OP_PUT_TUPLE2 {
                    (instr.args.first(), instr.args.get(1..).unwrap_or(&[]))
                } else {
                    (instr.args.last(), instr.args.get(..2).unwrap_or(&[]))
                };
                if srcs.iter().any(arg_mentions_x0) {
                    return false;
                }
                if dst.is_some_and(is_x0) {
                    return true;
                }
                continue;
            }
            _ => return false,
        }
    }
    false
}

/// Check whether a direct call at `body[call_idx]` is immediately followed by
/// `select_tuple_arity(x0, _, [..., 2 -> L2, ...])` whose arity-2 branch discards element 0.
fn call_site_consumes_arity2_tag(
    body: &[BeamInstr],
    label_pos: &HashMap<u32, usize>,
    call_idx: usize,
) -> bool {
    let mut j = call_idx + 1;
    while j < body.len()
        && matches!(
            body[j].opcode,
            opcodes::OP_LINE | opcodes::OP_EXECUTABLE_LINE | opcodes::OP_DEBUG_LINE
        )
    {
        j += 1;
    }
    let Some(next) = body.get(j) else {
        return false;
    };
    if next.opcode != opcodes::OP_SELECT_TUPLE_ARITY {
        return false;
    }
    let [src, _fail, BeamArg::List(pairs)] = next.args.as_slice() else {
        return false;
    };
    if !is_x0(src) {
        return false;
    }
    let mut k = 0;
    while k + 1 < pairs.len() {
        if pairs[k] == BeamArg::LiteralInt(2) || pairs[k] == BeamArg::Unsigned(2) {
            if let BeamArg::Label(l2) = pairs[k + 1] {
                return arity2_branch_discards_tag(body, label_pos, l2);
            }
        }
        k += 2;
    }
    false
}

/// Check whether `body[i]` (`OP_PUT_TUPLE2 x0, [Atom(Tag), NonAtom]`) is immediately followed
/// by `[OP_DEALLOCATE] + OP_RETURN`.
fn is_immediate_return(body: &[BeamInstr], i: usize) -> bool {
    let mut j = i + 1;
    while j < body.len()
        && matches!(
            body[j].opcode,
            opcodes::OP_DEALLOCATE
                | opcodes::OP_LINE
                | opcodes::OP_EXECUTABLE_LINE
                | opcodes::OP_DEBUG_LINE
        )
    {
        j += 1;
    }
    matches!(body.get(j), Some(ins) if ins.opcode == opcodes::OP_RETURN)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ErrorExitKind {
    ExitOrError,
    Error3,
}

/// Returns `Some(...)` when `body[start_idx]` is inside a straight-line term-construction
/// sequence (no labels, branches, sends, or other calls) that terminates directly in
/// `erlang:exit/1` or `erlang:error/1,2,3` (never `erlang:throw/1`, since parsers such as
/// `yecc` throw `{error, {Loc, ?MODULE, Msg}}` and invoke `Mod:format_error/1` after `catch`).
///
/// Heuristic boundary: used solely to filter self-module error tags (e.g.
/// `{'DOWN', ?MODULE, Reason}` or `{?MODULE, Reason}` inside `error_info`) and to narrow
/// EEP-54 `erlang:error/3` options lists `[{error_info, #{module => M}}]` to `M:format_error/2`.
fn straight_line_error_exit_kind(
    body: &[BeamInstr],
    start_idx: usize,
    m: &BeamModule,
) -> Option<ErrorExitKind> {
    let mut k = start_idx + 1;
    let limit = (start_idx + 12).min(body.len());
    while k < limit {
        let ins = &body[k];
        match ins.opcode {
            opcodes::OP_LINE
            | opcodes::OP_EXECUTABLE_LINE
            | opcodes::OP_DEBUG_LINE
            | opcodes::OP_TEST_HEAP
            | opcodes::OP_MOVE
            | opcodes::OP_SWAP
            | opcodes::OP_PUT_TUPLE2
            | opcodes::OP_PUT_LIST
            | opcodes::OP_PUT_MAP_ASSOC
            | opcodes::OP_PUT_MAP_EXACT
            | opcodes::OP_BIF0
            | opcodes::OP_DEALLOCATE => {
                k += 1;
            }
            opcodes::OP_CALL_EXT | opcodes::OP_CALL_EXT_LAST | opcodes::OP_CALL_EXT_ONLY => {
                if let Some(BeamArg::Unsigned(imp_idx)) = ins.args.get(1) {
                    if let Some(imp) = m.imports.get(*imp_idx as usize) {
                        if let (Some(im), Some(ifun)) =
                            (atom_str(m, imp.mod_atom), atom_str(m, imp.fun_atom))
                        {
                            return match (im, ifun, imp.arity) {
                                ("erlang", "error", 3) => Some(ErrorExitKind::Error3),
                                ("erlang", "exit", 1) | ("erlang", "error", 1 | 2) => {
                                    Some(ErrorExitKind::ExitOrError)
                                }
                                _ => None,
                            };
                        }
                    }
                }
                return None;
            }
            _ => return None,
        }
    }
    None
}

/// If `term` is an EEP-54 `erlang:error/3` options list `[{error_info, #{module => M, ...}}]`
/// containing only `error_info` metadata, return `(M, Fun, 2)` (where `Fun` defaults to
/// `"format_error"`). Returns `None` for any other literal shape so callers fall back
/// conservatively.
fn extract_error_info_mfa(term: &EtfTerm) -> Option<(String, String, u32)> {
    let atom_at = |id: u32| -> Option<&str> {
        match term.nodes.get(id as usize) {
            Some(EtfNode::Atom(s)) if !s.is_empty() => Some(s.as_str()),
            _ => None,
        }
    };
    let EtfNode::Cons { head, tail } = term.nodes.get(term.root as usize)? else {
        return None;
    };
    if !matches!(term.nodes.get(*tail as usize), Some(EtfNode::Nil)) {
        return None;
    }
    let EtfNode::Tuple(elems) = term.nodes.get(*head as usize)? else {
        return None;
    };
    if elems.len() != 2 || atom_at(elems[0]) != Some("error_info") {
        return None;
    }
    let EtfNode::Map { keys, values } = term.nodes.get(elems[1] as usize)? else {
        return None;
    };
    let mut mod_name: Option<String> = None;
    let mut fun_name = "format_error".to_owned();
    for (&k, &v) in keys.iter().zip(values.iter()) {
        match atom_at(k) {
            Some("module") => mod_name = atom_at(v).map(str::to_owned),
            Some("function") => {
                if let Some(f) = atom_at(v) {
                    fun_name = f.to_owned();
                }
            }
            Some("cause") | Some("override_extension") => {}
            _ => return None,
        }
    }
    Some((mod_name?, fun_name, 2))
}

/// Check whether `x0` is immediately overwritten (without being read) starting at `pos`
/// (following up to two unconditional `OP_JUMP`s).
fn x0_dead_at(body: &[BeamInstr], label_pos: &HashMap<u32, usize>, mut pos: usize) -> bool {
    let mut jumps = 0;
    while pos < body.len() {
        let ins = &body[pos];
        match ins.opcode {
            opcodes::OP_LINE | opcodes::OP_EXECUTABLE_LINE | opcodes::OP_DEBUG_LINE => {
                pos += 1;
            }
            opcodes::OP_JUMP if jumps < 2 => {
                if let Some(BeamArg::Label(lbl)) = ins.args.first() {
                    if let Some(&target) = label_pos.get(lbl) {
                        pos = target + 1;
                        jumps += 1;
                        continue;
                    }
                }
                return false;
            }
            opcodes::OP_MOVE => {
                if let [src, dst] = ins.args.as_slice() {
                    if is_x0(src) {
                        return false;
                    }
                    if is_x0(dst) {
                        return true;
                    }
                    pos += 1;
                    continue;
                }
                return false;
            }
            _ => return false,
        }
    }
    false
}

fn yreg_num(arg: &BeamArg) -> Option<u32> {
    match arg {
        BeamArg::YReg(r) => Some(*r),
        BeamArg::TypedReg {
            reg, is_y: true, ..
        } => Some(*reg),
        _ => None,
    }
}

/// Recognize a straight-line `try ... RegName ! Msg ... try_end` block where:
/// - No labels, branches, local calls, or dynamic applies appear inside the `try` body.
/// - Every `y` register written inside the body is cleared by `OP_INIT_YREGS` before `OP_SEND`.
/// - `OP_SEND` sends to a statically known registered process name (`move {atom, RegName}, x0`).
/// - `x0` (the return value of `send`, which is `Msg`) is dead immediately after `OP_TRY_END`.
///
/// Returns `Some((try_end_idx, reg_name))` so value atoms built exclusively for `Msg` can be
/// deferred until `RegName` is actually registered or referenced.
fn find_try_send_block(
    body: &[BeamInstr],
    try_idx: usize,
    label_pos: &HashMap<u32, usize>,
    m: &BeamModule,
) -> Option<(usize, String)> {
    let try_y = body[try_idx].args.first().and_then(yreg_num)?;
    // Track `y` registers written inside the block in execution order: writing inserts `y`,
    // `OP_INIT_YREGS` removes `y`; at `OP_SEND`, `live_written_y` must be empty.
    let mut live_written_y: HashSet<u32> = HashSet::new();
    let mut last_x0_atom: Option<String> = None;
    let limit = (try_idx + 32).min(body.len());
    let mut k = try_idx + 1;
    while k < limit {
        let ins = &body[k];
        match ins.opcode {
            opcodes::OP_LINE
            | opcodes::OP_EXECUTABLE_LINE
            | opcodes::OP_DEBUG_LINE
            | opcodes::OP_TEST_HEAP => {}
            opcodes::OP_MOVE => {
                if let [src, dst] = ins.args.as_slice() {
                    if let Some(y) = yreg_num(dst) {
                        live_written_y.insert(y);
                    }
                    if is_x0(dst) {
                        last_x0_atom = match src {
                            BeamArg::Atom(ai) => atom_str(m, *ai).map(str::to_owned),
                            _ => None,
                        };
                    }
                } else {
                    return None;
                }
            }
            opcodes::OP_PUT_MAP_ASSOC | opcodes::OP_PUT_MAP_EXACT => {
                if let Some(dst) = ins.args.get(2) {
                    if let Some(y) = yreg_num(dst) {
                        live_written_y.insert(y);
                    }
                    if is_x0(dst) {
                        last_x0_atom = None;
                    }
                }
            }
            opcodes::OP_PUT_TUPLE2 => {
                if let Some(dst) = ins.args.first() {
                    if let Some(y) = yreg_num(dst) {
                        live_written_y.insert(y);
                    }
                    if is_x0(dst) {
                        last_x0_atom = None;
                    }
                }
            }
            opcodes::OP_PUT_LIST | opcodes::OP_BIF0 => {
                if let Some(dst) = ins.args.last() {
                    if let Some(y) = yreg_num(dst) {
                        live_written_y.insert(y);
                    }
                    if is_x0(dst) {
                        last_x0_atom = None;
                    }
                }
            }
            opcodes::OP_CALL_EXT => {
                // Only allow 0-arity calls (no argument atoms can be deferred, e.g.
                // `erlang:group_leader/0`) or pure read-only time-unit BIFs whose sole arg is a
                // time unit (`os:system_time/1`, `erlang:system_time/1`, `erlang:monotonic_time/1`).
                // Any other call with arguments aborts so call arguments are never deferred.
                let allowed = match ins.args.get(1) {
                    Some(BeamArg::Unsigned(imp_idx)) => {
                        m.imports.get(*imp_idx as usize).is_some_and(|imp| {
                            if imp.arity == 0 {
                                true
                            } else if let (Some(im), Some(ifun)) =
                                (atom_str(m, imp.mod_atom), atom_str(m, imp.fun_atom))
                            {
                                matches!(
                                    (im, ifun, imp.arity),
                                    ("os", "system_time", 1)
                                        | ("erlang", "system_time", 1)
                                        | ("erlang", "monotonic_time", 1)
                                )
                            } else {
                                false
                            }
                        })
                    }
                    _ => false,
                };
                if !allowed {
                    return None;
                }
                last_x0_atom = None;
            }
            opcodes::OP_INIT_YREGS => {
                if let Some(BeamArg::List(items)) = ins.args.first() {
                    for it in items {
                        if let Some(y) = yreg_num(it) {
                            live_written_y.remove(&y);
                        }
                    }
                }
            }
            opcodes::OP_SEND => {
                let reg_name = last_x0_atom?;
                if !live_written_y.is_empty() {
                    return None;
                }
                let next = body.get(k + 1)?;
                if next.opcode != opcodes::OP_TRY_END {
                    return None;
                }
                if next.args.first().and_then(yreg_num) != Some(try_y) {
                    return None;
                }
                if !x0_dead_at(body, label_pos, k + 2) {
                    return None;
                }
                return Some((k + 1, reg_name));
            }
            _ => return None,
        }
        k += 1;
    }
    None
}

/// Returns `true` when argument `arg_idx` of external BIF `m:f/arity` is strictly a
/// registered process name, function name, or storage lookup key (never a module name invoked
/// via dynamic dispatch, and never returned as a value).
///
/// `erlang:get_module_info/1,2` arg 0 is handled separately so only self-module queries
/// (`module_info/0,1` querying `m.name`) are skipped while explicit
/// `erlang:get_module_info(other_mod, ...)` still keeps `other_mod`.
fn is_non_module_bif_arg(m: &str, f: &str, arity: u32, arg_idx: usize) -> bool {
    matches!(
        (m, f, arity, arg_idx),
        ("erlang", "whereis", 1, 0)
            | ("erlang", "unregister", 1, 0)
            | ("erlang", "register", 2, 0)
            | ("erlang", "monitor", 2, 0 | 1)
            | ("erlang", "monitor", 3, 0 | 1)
            | ("erlang", "get", 1, 0)
            | ("erlang", "erase", 1, 0)
            | ("erlang", "display", 1, 0)
            // Argument 1 of `spawn*`/`apply/3` is the target function name, never a module name.
            | ("erlang", "spawn", 3, 1)
            | ("erlang", "spawn_link", 3, 1)
            | ("erlang", "spawn_monitor", 3, 1)
            | ("erlang", "spawn_opt", 4, 1)
            | ("erlang", "apply", 3, 1)
            | ("erts_internal", "spawn_system_process", 3, 1)
            | ("persistent_term", "get", 1, 0)
            | ("persistent_term", "get", 2, 0)
            | ("persistent_term", "erase", 1, 0)
            | ("persistent_term", "put", 2, 0)
            // Read-only / in-place ETS operations whose arg 0 is strictly a table identifier
            // (excludes `ets:new` which returns the name and `ets:info` which returns `{name, T}`).
            | ("ets", "lookup" | "insert" | "insert_new" | "delete" | "delete_object"
                | "lookup_element" | "member" | "update_counter" | "update_element"
                | "whereis" | "tab2list" | "first" | "next"
                | "select" | "match" | "match_object", _, 0)
            // Read-only / delete application env key (arg 1); excludes `set_env`/`put_env` whose
            // keys can be enumerated via `get_all_env/1`. Arg 0 (AppName) is always kept.
            | ("application", "get_env" | "fetch_env" | "get_key" | "unset_env", _, 1)
            | ("Elixir.Application", "get_env" | "fetch_env" | "fetch_env!" | "delete_env", _, 1)
            // `io_lib:format/2` only formats its argument list into text, never dispatches modules.
            | ("io_lib", "format", 2, 1)
    )
}

/// Explicit whitelist of BIF arguments proven never to escape via return values, messages
/// (e.g. `erlang:monitor/2,3` `{'DOWN', ...}`), or enumeration APIs (`persistent_term:get/0`,
/// `erlang:registered/0`, `erlang:get_keys/0`, `ets:all/0`, `application:get_all_env/1`).
/// Used exclusively for interprocedural `defdelegate` trampoline propagation.
fn is_sound_trampoline_non_module_bif_arg(m: &str, f: &str, arity: u32, arg_idx: usize) -> bool {
    matches!(
        (m, f, arity, arg_idx),
        ("erlang", "whereis" | "unregister" | "get" | "erase" | "display", 1, 0)
            | ("persistent_term", "get", 1 | 2, 0)
            | ("persistent_term", "erase", 1, 0)
            | (
                "ets",
                "lookup"
                    | "insert"
                    | "insert_new"
                    | "delete"
                    | "delete_object"
                    | "lookup_element"
                    | "member"
                    | "update_counter"
                    | "update_element"
                    | "whereis"
                    | "tab2list"
                    | "first"
                    | "next"
                    | "select"
                    | "match"
                    | "match_object",
                _,
                0
            )
            | ("application", "get_env" | "fetch_env" | "get_key" | "unset_env", _, 1)
            | ("Elixir.Application", "get_env" | "fetch_env" | "fetch_env!" | "delete_env", _, 1)
            | ("io_lib", "format", 2, 1)
    )
}

fn is_app_start_call(m: &str, f: &str, arity: u32) -> bool {
    matches!(
        (m, f, arity),
        (
            "application" | "Elixir.Application",
            "start" | "ensure_started" | "ensure_all_started" | "load",
            1 | 2
        ) | ("application", "ensure_all_started", 3)
    )
}

fn collect_arg_labels(arg: &BeamArg, out: &mut HashSet<u32>) {
    match arg {
        BeamArg::Label(lbl) => {
            out.insert(*lbl);
        }
        BeamArg::List(items) => {
            for item in items {
                collect_arg_labels(item, out);
            }
        }
        _ => {}
    }
}

fn is_self_module_info_bif_arg(
    m: &str,
    f: &str,
    arity: u32,
    arg_idx: usize,
    atom_name: &str,
    current_mod: &str,
) -> bool {
    m == "erlang"
        && f == "get_module_info"
        && matches!(arity, 1 | 2)
        && arg_idx == 0
        && atom_name == current_mod
}

fn is_mfa_dispatch_bif(m: &str, f: &str, arity: u32) -> bool {
    matches!(
        (m, f, arity),
        ("erlang", "spawn", 3)
            | ("erlang", "spawn_link", 3)
            | ("erlang", "spawn_monitor", 3)
            | ("erlang", "spawn_opt", 4)
            | ("erlang", "apply", 3)
            | ("erts_internal", "spawn_system_process", 3)
    )
}

fn arg_mentions_xreg(arg: &BeamArg, target_reg: u32) -> bool {
    let mut stack = vec![arg];
    while let Some(a) = stack.pop() {
        if is_xreg(a, target_reg) {
            return true;
        }
        if let BeamArg::List(items) = a {
            for item in items {
                stack.push(item);
            }
        }
    }
    false
}

/// Find the atom moved into `{x, target_reg}` immediately preceding `call_idx` within the
/// same straight-line argument-setup sequence (no labels, calls, or branches).
fn find_const_xreg_before_call(
    body: &[BeamInstr],
    call_idx: usize,
    target_reg: u32,
    m: &BeamModule,
) -> Option<String> {
    let mut k = call_idx;
    let floor = call_idx.saturating_sub(12);
    while k > floor {
        k -= 1;
        let ins = &body[k];
        match ins.opcode {
            opcodes::OP_LINE | opcodes::OP_EXECUTABLE_LINE | opcodes::OP_DEBUG_LINE => {}
            opcodes::OP_MOVE => {
                if let [src, dst] = ins.args.as_slice() {
                    if is_xreg(dst, target_reg) {
                        return match src {
                            BeamArg::Atom(a_idx) => atom_str(m, *a_idx).map(str::to_owned),
                            _ => None,
                        };
                    }
                }
            }
            opcodes::OP_PUT_LIST
            | opcodes::OP_PUT_TUPLE2
            | opcodes::OP_TEST_HEAP
            | opcodes::OP_BIF0 => {
                if ins.args.iter().any(|a| arg_mentions_xreg(a, target_reg)) {
                    return None;
                }
            }
            _ => return None,
        }
    }
    None
}

/// Find constant app name atom(s) moved into `{x, target_reg}` before an `application:start/load`
/// call, supporting both a single `Atom` and a `LiteralRef` containing an atom or list of atoms
/// (e.g. `application:ensure_all_started([app1, app2])`).
fn find_const_app_args_before_call(
    body: &[BeamInstr],
    call_idx: usize,
    target_reg: u32,
    m: &BeamModule,
    decoded_lits: &[Option<EtfTerm>],
) -> Vec<String> {
    let mut k = call_idx;
    let floor = call_idx.saturating_sub(12);
    while k > floor {
        k -= 1;
        let ins = &body[k];
        match ins.opcode {
            opcodes::OP_LINE | opcodes::OP_EXECUTABLE_LINE | opcodes::OP_DEBUG_LINE => {}
            opcodes::OP_MOVE => {
                if let [src, dst] = ins.args.as_slice() {
                    if is_xreg(dst, target_reg) {
                        return match src {
                            BeamArg::Atom(a_idx) => {
                                atom_str(m, *a_idx).map(str::to_owned).into_iter().collect()
                            }
                            BeamArg::LiteralRef(lit_idx) => {
                                let mut apps = Vec::new();
                                if let Some(Some(term)) = decoded_lits.get(*lit_idx as usize) {
                                    match term.nodes.get(term.root as usize) {
                                        Some(EtfNode::Atom(s)) => apps.push(s.clone()),
                                        Some(EtfNode::Cons { .. } | EtfNode::Nil) => {
                                            let mut cur = term.root;
                                            let mut steps = 0usize;
                                            let max_steps = term.nodes.len();
                                            while steps < max_steps {
                                                steps += 1;
                                                match term.nodes.get(cur as usize) {
                                                    Some(EtfNode::Cons { head, tail }) => {
                                                        if let Some(EtfNode::Atom(s)) =
                                                            term.nodes.get(*head as usize)
                                                        {
                                                            apps.push(s.clone());
                                                        }
                                                        cur = *tail;
                                                    }
                                                    _ => break,
                                                }
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                                apps
                            }
                            _ => Vec::new(),
                        };
                    }
                }
            }
            opcodes::OP_PUT_LIST
            | opcodes::OP_PUT_TUPLE2
            | opcodes::OP_TEST_HEAP
            | opcodes::OP_BIF0 => {
                if ins.args.iter().any(|a| arg_mentions_xreg(a, target_reg)) {
                    return Vec::new();
                }
            }
            _ => return Vec::new(),
        }
    }
    Vec::new()
}

enum MoveAtomUse {
    /// Consumed exclusively as a registered process name, function name, or non-module storage key.
    Skip,
    /// Consumed exclusively as the module register `x[arity]` of `OP_APPLY`/`OP_APPLY_LAST`.
    ApplyArity(u32),
    /// Consumed exclusively as arg 0 (`Mod`) of `erlang:spawn*`/`apply/3` with statically known
    /// arg 1 (`Fun`).
    CallModFun(String),
    /// Consumed exclusively as argument `arg_idx` of external call `(mod, fun, arity)`;
    /// may be skipped during BFS if proven to be a `defdelegate` wrapper over a non-module BIF arg.
    CallArg(String, String, u32, usize),
    /// May escape to arbitrary code (treat as full module reference).
    Escape,
}

/// Classify how `move {atom, atom_name}, {x, reg}` at `move_idx` is consumed before the next
/// call/send instruction that clobbers all `x` registers.
fn classify_move_atom_consumer(
    body: &[BeamInstr],
    move_idx: usize,
    reg: u32,
    atom_name: &str,
    m: &BeamModule,
) -> MoveAtomUse {
    let mut k = move_idx + 1;
    let limit = (move_idx + 10).min(body.len());
    while k < limit {
        let ins = &body[k];
        match ins.opcode {
            opcodes::OP_LINE
            | opcodes::OP_EXECUTABLE_LINE
            | opcodes::OP_DEBUG_LINE
            | opcodes::OP_INIT_YREGS => {
                k += 1;
            }
            opcodes::OP_MOVE => {
                // Allow intervening moves that neither read nor overwrite `{x, reg}`.
                if let [src, dst] = ins.args.as_slice() {
                    if is_xreg(src, reg) || is_xreg(dst, reg) {
                        return MoveAtomUse::Escape;
                    }
                    k += 1;
                } else {
                    return MoveAtomUse::Escape;
                }
            }
            opcodes::OP_BIF0 => {
                if let Some(dst) = ins.args.last() {
                    if is_xreg(dst, reg) {
                        return MoveAtomUse::Escape;
                    }
                    k += 1;
                } else {
                    return MoveAtomUse::Escape;
                }
            }
            opcodes::OP_SEND => {
                return if reg == 0 {
                    MoveAtomUse::Skip
                } else {
                    MoveAtomUse::Escape
                };
            }
            opcodes::OP_APPLY | opcodes::OP_APPLY_LAST => {
                // `apply Arity` / `apply_last Arity, Dealloc`:
                // args are in `x0..x[Arity-1]`, module in `x[Arity]`, fun in `x[Arity+1]`.
                if let Some(BeamArg::Unsigned(arity)) = ins.args.first() {
                    if *arity == reg as u64 {
                        return MoveAtomUse::ApplyArity(*arity as u32);
                    }
                }
                return MoveAtomUse::Escape;
            }
            opcodes::OP_CALL_EXT | opcodes::OP_CALL_EXT_LAST | opcodes::OP_CALL_EXT_ONLY => {
                if let Some(BeamArg::Unsigned(imp_idx)) = ins.args.get(1) {
                    if let Some(imp) = m.imports.get(*imp_idx as usize) {
                        if let (Some(im), Some(ifun)) =
                            (atom_str(m, imp.mod_atom), atom_str(m, imp.fun_atom))
                        {
                            if is_non_module_bif_arg(im, ifun, imp.arity, reg as usize)
                                || is_self_module_info_bif_arg(
                                    im,
                                    ifun,
                                    imp.arity,
                                    reg as usize,
                                    atom_name,
                                    &m.name,
                                )
                            {
                                return MoveAtomUse::Skip;
                            }
                            if reg == 0 && is_mfa_dispatch_bif(im, ifun, imp.arity) {
                                if let Some(target_fun) =
                                    find_const_xreg_before_call(body, k, 1, m)
                                {
                                    return MoveAtomUse::CallModFun(target_fun);
                                }
                            }
                            if reg < imp.arity {
                                return MoveAtomUse::CallArg(
                                    im.to_owned(),
                                    ifun.to_owned(),
                                    imp.arity,
                                    reg as usize,
                                );
                            }
                        }
                    }
                }
                return MoveAtomUse::Escape;
            }
            _ => return MoveAtomUse::Escape,
        }
    }
    MoveAtomUse::Escape
}

/// Decode a `.beam` module into a function-level call & value-producing-atom index,
/// optionally returning the decoded [`BeamModule`] so downstream compilation can reuse it
/// without decoding kept modules a second time.
fn extract_module_index(
    raw: &[u8],
    keep_decoded: bool,
) -> Result<(ModuleIndex, Option<BeamModule>), CompileError> {
    let m = decode_beam(raw)?;

    // Decode all literals once for this module.
    let decoded_lits: Vec<Option<EtfTerm>> = m
        .literals
        .iter()
        .map(|b| decode_etf(b).ok())
        .collect();

    // Split `m.code` into functions at `OP_FUNC_INFO`.
    struct RawFunc {
        name: String,
        arity: u32,
        start: usize,
        end: usize,
        entry_label: Option<u32>,
        func_info_label: Option<u32>,
    }
    let mut raw_funcs: Vec<RawFunc> = Vec::new();
    let mut prev_label: Option<u32> = None;
    for (idx, instr) in m.code.iter().enumerate() {
        match instr.opcode {
            opcodes::OP_LABEL => {
                if let Some(BeamArg::Unsigned(l)) = instr.args.first() {
                    prev_label = Some(*l as u32);
                }
            }
            opcodes::OP_FUNC_INFO => {
                if let Some(last) = raw_funcs.last_mut() {
                    last.end = idx;
                }
                let fname = match instr.args.get(1) {
                    Some(BeamArg::Atom(a)) => atom_str(&m, *a).unwrap_or("").to_owned(),
                    _ => String::new(),
                };
                let arity = match instr.args.get(2) {
                    Some(BeamArg::Unsigned(a)) => *a as u32,
                    _ => 0,
                };
                // Entry label is typically the `OP_LABEL` right after `OP_FUNC_INFO`.
                let entry_label = m.code.get(idx + 1).and_then(|next| {
                    if next.opcode == opcodes::OP_LABEL {
                        match next.args.first() {
                            Some(BeamArg::Unsigned(l)) => Some(*l as u32),
                            _ => None,
                        }
                    } else {
                        None
                    }
                });
                raw_funcs.push(RawFunc {
                    name: fname,
                    arity,
                    start: idx,
                    end: m.code.len(),
                    entry_label,
                    func_info_label: prev_label,
                });
            }
            opcodes::OP_INT_CODE_END => {
                if let Some(last) = raw_funcs.last_mut() {
                    last.end = idx;
                }
            }
            _ => {}
        }
    }

    // Synthetic stub BEAMs (e.g. unit test fixtures with empty Code chunk) fall back to
    // whole-module `AtU8 + LitT + Attr` scanning.
    if raw_funcs.is_empty() {
        let mut atoms = HashSet::with_capacity(m.atoms.len());
        let mut exports_tmp = HashSet::new();
        for a in &m.atoms {
            if !a.is_empty() {
                atoms.insert(a.clone());
            }
        }
        for lit in decoded_lits.iter().flatten() {
            collect_etf_refs(lit, &mut atoms, &mut exports_tmp, None);
        }
        for (em, _, _) in exports_tmp {
            atoms.insert(em);
        }
        if !m.attr_chunk.is_empty() {
            if let Ok(term) = decode_etf(&m.attr_chunk) {
                collect_etf_atoms(&term.nodes, &mut atoms);
            }
        }
        let idx = ModuleIndex {
            name: m.name.clone(),
            has_functions: false,
            fallback_atoms: atoms.into_iter().collect(),
            functions: Vec::new(),
            trampolines: Vec::new(),
            mfa_to_func: Default::default(),
            exports: Vec::new(),
            on_load: None,
            exported_on_load: None,
            record_default_atoms: Vec::new(),
            record_default_exports: Vec::new(),
        };
        return Ok((idx, keep_decoded.then_some(m)));
    }

    let mut lit_cache: Vec<Option<CachedLitRefs>> = (0..decoded_lits.len()).map(|_| None).collect();

    let mut label_to_func: HashMap<u32, usize> = HashMap::with_capacity(raw_funcs.len() * 2);
    let mut mfa_to_func: crate::FastMap<String, Vec<(u32, usize)>> =
        crate::FastMap::with_capacity_and_hasher(raw_funcs.len(), Default::default());
    for (fi, rf) in raw_funcs.iter().enumerate() {
        if let Some(l) = rf.entry_label {
            label_to_func.insert(l, fi);
        }
        if let Some(l) = rf.func_info_label {
            label_to_func.entry(l).or_insert(fi);
        }
        let entries = mfa_to_func.entry(rf.name.clone()).or_default();
        if let Some(slot) = entries.iter_mut().find(|(a, _)| *a == rf.arity) {
            slot.1 = fi;
        } else {
            entries.push((rf.arity, fi));
        }
    }

    let is_elixir_protocol = m.name.starts_with("Elixir.")
        && m.exports
            .iter()
            .any(|e| atom_str(&m, e.fun_atom) == Some("__protocol__") && e.arity == 1);

    let mut functions = Vec::with_capacity(raw_funcs.len());
    let mut trampolines: Vec<TrampolineEntry> = Vec::new();
    for (cur_fi, rf) in raw_funcs.iter().enumerate() {
        let body = &m.code[rf.start..rf.end];
        // Detect pure `defdelegate` tail-call trampolines:
        // `[label, line*, func_info, label, line*, call_ext_only(Arity, {M, F, Arity})]`.
        {
            let mut seen_func_info = false;
            let mut seen_entry_label = false;
            let mut target: Option<(String, String, u32)> = None;
            let mut pure = true;
            for ins in body {
                match ins.opcode {
                    opcodes::OP_LINE
                    | opcodes::OP_EXECUTABLE_LINE
                    | opcodes::OP_DEBUG_LINE => {}
                    opcodes::OP_FUNC_INFO if !seen_func_info => seen_func_info = true,
                    opcodes::OP_LABEL if !seen_func_info => {}
                    opcodes::OP_LABEL if seen_func_info && !seen_entry_label => {
                        seen_entry_label = true;
                    }
                    opcodes::OP_LABEL if target.is_some() => {
                        // Trailing `func_info` label belonging to the next function in `m.code`.
                        break;
                    }
                    opcodes::OP_CALL_EXT_ONLY if seen_entry_label && target.is_none() => {
                        if let Some(BeamArg::Unsigned(imp_idx)) = ins.args.get(1) {
                            if let Some(imp) = m.imports.get(*imp_idx as usize) {
                                if imp.arity == rf.arity {
                                    if let (Some(im), Some(ifun)) =
                                        (atom_str(&m, imp.mod_atom), atom_str(&m, imp.fun_atom))
                                    {
                                        target = Some((im.to_owned(), ifun.to_owned(), imp.arity));
                                        continue;
                                    }
                                }
                            }
                        }
                        pure = false;
                        break;
                    }
                    _ => {
                        pure = false;
                        break;
                    }
                }
            }
            if pure {
                if let Some(t) = target {
                    trampolines.push(((rf.name.clone(), rf.arity), t));
                }
            }
        }
        let mut label_pos_cache: Option<HashMap<u32, usize>> = None;
        let build_label_pos = |body: &[BeamInstr]| -> HashMap<u32, usize> {
            let mut map = HashMap::new();
            for (pos, ins) in body.iter().enumerate() {
                if ins.opcode == opcodes::OP_LABEL {
                    if let Some(BeamArg::Unsigned(l)) = ins.args.first() {
                        map.insert(*l as u32, pos);
                    }
                }
            }
            map
        };
        let mut local_calls: Vec<(usize, bool)> = Vec::new();
        let mut ext_calls: HashSet<(String, String, u32)> = HashSet::new();
        let mut arity_calls: HashSet<(String, u32)> = HashSet::new();
        let mut mod_fun_calls: HashSet<(String, String)> = HashSet::new();
        let mut value_atoms: HashSet<String> = HashSet::new();
        let mut returned_tags: HashSet<String> = HashSet::new();
        let mut registered_names: HashSet<String> = HashSet::new();
        let mut has_dynamic_register = false;
        let mut started_app_calls: HashSet<String> = HashSet::new();
        let mut guarded_sends: Vec<(String, Vec<String>)> = Vec::new();
        let mut conditional_edges: Vec<ConditionalEdge> = Vec::new();
        let mut call_arg_atoms: Vec<CallArgAtoms> = Vec::new();

        // For Elixir consolidated protocols (`struct_impl_for/1` / `impl_for/1`), enumerate ALL
        // incoming control-flow edges to every label in `body`. Only when 100% of incoming edges
        // to `lbl` come from `OP_SELECT_VAL` `(Atom(Struct), Label(lbl))` pairs (no sequential
        // fallthrough, no fail/default target, no `jump`, no non-atom case, no fun entry) and
        // `lbl` immediately does `move {atom, ImplMod}, x0; return`, record `ProtocolStruct`
        // conditional edges gated on each matching `Struct` atom.
        let mut cond_move_positions: HashSet<usize> = HashSet::new();
        if is_elixir_protocol
            && matches!(rf.name.as_str(), "struct_impl_for" | "impl_for")
            && rf.arity == 1
        {
            let label_pos = label_pos_cache.get_or_insert_with(|| build_label_pos(body));
            let mut other_incoming: HashSet<u32> = HashSet::new();
            let mut select_val_atom_edges: HashMap<u32, Vec<String>> = HashMap::new();
            for fe in &m.funs {
                other_incoming.insert(fe.label);
            }
            for (&lbl, &pos) in label_pos.iter() {
                if pos > 0
                    && !matches!(
                        body[pos - 1].opcode,
                        opcodes::OP_RETURN
                            | opcodes::OP_JUMP
                            | opcodes::OP_CALL_ONLY
                            | opcodes::OP_CALL_LAST
                            | opcodes::OP_CALL_EXT_ONLY
                            | opcodes::OP_CALL_EXT_LAST
                            | opcodes::OP_APPLY_LAST
                            | opcodes::OP_SELECT_VAL
                            | opcodes::OP_SELECT_TUPLE_ARITY
                            | opcodes::OP_FUNC_INFO
                    )
                {
                    other_incoming.insert(lbl);
                }
            }
            for ins in body {
                if ins.opcode == opcodes::OP_SELECT_VAL {
                    if let Some(a0) = ins.args.first() {
                        collect_arg_labels(a0, &mut other_incoming);
                    }
                    if let Some(fail_arg) = ins.args.get(1) {
                        collect_arg_labels(fail_arg, &mut other_incoming);
                    }
                    if let Some(BeamArg::List(pairs)) = ins.args.get(2) {
                        let mut k = 0;
                        while k + 1 < pairs.len() {
                            if let (BeamArg::Atom(struct_ai), BeamArg::Label(lbl)) =
                                (&pairs[k], &pairs[k + 1])
                            {
                                if let Some(struct_atom) = atom_str(&m, *struct_ai) {
                                    select_val_atom_edges
                                        .entry(*lbl)
                                        .or_default()
                                        .push(struct_atom.to_owned());
                                } else {
                                    other_incoming.insert(*lbl);
                                }
                            } else {
                                collect_arg_labels(&pairs[k], &mut other_incoming);
                                collect_arg_labels(&pairs[k + 1], &mut other_incoming);
                            }
                            k += 2;
                        }
                        if pairs.len() % 2 == 1 {
                            collect_arg_labels(&pairs[pairs.len() - 1], &mut other_incoming);
                        }
                    } else if let Some(a2) = ins.args.get(2) {
                        collect_arg_labels(a2, &mut other_incoming);
                    }
                    for extra in ins.args.get(3..).unwrap_or(&[]) {
                        collect_arg_labels(extra, &mut other_incoming);
                    }
                } else {
                    for arg in &ins.args {
                        collect_arg_labels(arg, &mut other_incoming);
                    }
                }
            }
            for (lbl, struct_atoms) in select_val_atom_edges {
                if other_incoming.contains(&lbl) {
                    continue;
                }
                let Some(&pos) = label_pos.get(&lbl) else {
                    continue;
                };
                let mut mp = pos + 1;
                while mp < body.len()
                    && matches!(
                        body[mp].opcode,
                        opcodes::OP_LINE | opcodes::OP_EXECUTABLE_LINE | opcodes::OP_DEBUG_LINE
                    )
                {
                    mp += 1;
                }
                if let Some(move_ins) = body.get(mp) {
                    if move_ins.opcode == opcodes::OP_MOVE {
                        if let [BeamArg::Atom(impl_ai), dst] = move_ins.args.as_slice() {
                            if is_x0(dst) && is_immediate_return(body, mp) {
                                if let Some(impl_atom) = atom_str(&m, *impl_ai) {
                                    cond_move_positions.insert(mp);
                                    for struct_atom in struct_atoms {
                                        conditional_edges.push(ConditionalEdge {
                                            kind: ConditionalEdgeKind::ProtocolStruct,
                                            guard_atom: struct_atom,
                                            atoms: vec![impl_atom.to_owned()],
                                            exports: Vec::new(),
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        let mut i = 0;
        while i < body.len() {
            let instr = &body[i];
            let op = instr.opcode;

            // `try ... RegName ! Msg ... try_end` where `Msg` and all intermediate `y` regs do
            // not escape: collect external calls normally, but defer value atoms until `RegName`
            // is registered/referenced (or any dynamic `register/2` is reachable).
            if op == opcodes::OP_TRY {
                let label_pos = label_pos_cache.get_or_insert_with(|| build_label_pos(body));
                if let Some((try_end_idx, reg_name)) = find_try_send_block(body, i, label_pos, &m)
                {
                    let mut deferred_atoms: HashSet<String> = HashSet::new();
                    for ins in &body[i + 1..try_end_idx] {
                        match ins.opcode {
                            opcodes::OP_CALL_EXT
                            | opcodes::OP_CALL_EXT_LAST
                            | opcodes::OP_CALL_EXT_ONLY => {
                                if let Some(BeamArg::Unsigned(imp_idx)) = ins.args.get(1) {
                                    if let Some(imp) = m.imports.get(*imp_idx as usize) {
                                        if let (Some(im), Some(ifun)) =
                                            (atom_str(&m, imp.mod_atom), atom_str(&m, imp.fun_atom))
                                        {
                                            ext_calls.insert((
                                                im.to_owned(),
                                                ifun.to_owned(),
                                                imp.arity,
                                            ));
                                        }
                                    }
                                }
                            }
                            opcodes::OP_SEND
                            | opcodes::OP_INIT_YREGS
                            | opcodes::OP_TEST_HEAP
                            | opcodes::OP_BIF0 => {}
                            _ if is_match_or_meta_opcode(ins.opcode) => {}
                            _ => {
                                for a in &ins.args {
                                    collect_arg_refs(
                                        a,
                                        &m,
                                        &decoded_lits,
                                        &mut lit_cache,
                                        &mut deferred_atoms,
                                        &mut ext_calls,
                                        None,
                                    );
                                }
                            }
                        }
                    }
                    deferred_atoms.remove(&reg_name);
                    if !deferred_atoms.is_empty() {
                        guarded_sends.push((reg_name, deferred_atoms.into_iter().collect()));
                    }
                    i = try_end_idx + 1;
                    continue;
                }
            }

            // `move {atom|literal, Val}, Dst`:
            // - If consumed exclusively by `send` (`Dst = x0`), as a non-module key/process-name
            //   argument to a BIF call (`erlang:whereis/1`, `erlang:monitor/2`, `erlang:display/1`,
            //   `persistent_term:get/1`, etc.), or as self-module arg 0 of
            //   `erlang:get_module_info/1,2`, skip it.
            // - If consumed exclusively as the module register `x[Arity]` of `apply`/`apply_last`,
            //   only exports of `Name` with exact arity `Arity` are reachable.
            // - If consumed exclusively as arg 0 (`Mod`) of `erlang:spawn*`/`apply/3` with a
            //   statically known function name `Fun`, only exports `Name:Fun/*` are reachable.
            // - Otherwise, record `Name` in `value_atoms` (including `m.name`, so self-references
            //   in `?MODULE`, `{?MODULE, F, A}`, literals, and map values all soundly expand).
            if op == opcodes::OP_MOVE {
                if cond_move_positions.contains(&i) {
                    i += 1;
                    continue;
                }
                if let [BeamArg::LiteralRef(lit_idx), dst] = instr.args.as_slice() {
                    if let Some(reg) = xreg_num(dst) {
                        if reg == 2
                            && straight_line_error_exit_kind(body, i, &m)
                                == Some(ErrorExitKind::Error3)
                        {
                            if let Some(Some(term)) = decoded_lits.get(*lit_idx as usize) {
                                if let Some(mfa) = extract_error_info_mfa(term) {
                                    ext_calls.insert(mfa);
                                    i += 1;
                                    continue;
                                }
                            }
                        }
                        match classify_move_atom_consumer(body, i, reg, "", &m) {
                            MoveAtomUse::Skip => {
                                i += 1;
                                continue;
                            }
                            MoveAtomUse::CallArg(cm, cf, ca, arg_idx) => {
                                let mut tmp_atoms = HashSet::new();
                                collect_arg_refs(
                                    &instr.args[0],
                                    &m,
                                    &decoded_lits,
                                    &mut lit_cache,
                                    &mut tmp_atoms,
                                    &mut ext_calls,
                                    Some(&mut conditional_edges),
                                );
                                if !tmp_atoms.is_empty() {
                                    call_arg_atoms.push((
                                        (cm, cf, ca, arg_idx),
                                        tmp_atoms.into_iter().collect(),
                                    ));
                                }
                                i += 1;
                                continue;
                            }
                            _ => {}
                        }
                    }
                }
                if let [BeamArg::Atom(a_idx), dst] = instr.args.as_slice() {
                    if let Some(s) = atom_str(&m, *a_idx) {
                        let atom_use = if let Some(reg) = xreg_num(dst) {
                            classify_move_atom_consumer(body, i, reg, s, &m)
                        } else {
                            MoveAtomUse::Escape
                        };
                        match atom_use {
                            MoveAtomUse::Skip => {}
                            MoveAtomUse::ApplyArity(arity) => {
                                arity_calls.insert((s.to_owned(), arity));
                            }
                            MoveAtomUse::CallModFun(target_fun) => {
                                mod_fun_calls.insert((s.to_owned(), target_fun));
                            }
                            MoveAtomUse::CallArg(cm, cf, ca, arg_idx) => {
                                call_arg_atoms
                                    .push(((cm, cf, ca, arg_idx), vec![s.to_owned()]));
                            }
                            MoveAtomUse::Escape => {
                                value_atoms.insert(s.to_owned());
                            }
                        }
                    }
                    i += 1;
                    continue;
                }
            }

            match op {
                opcodes::OP_CALL | opcodes::OP_CALL_LAST | opcodes::OP_CALL_ONLY => {
                    if let Some(BeamArg::Label(lbl)) = instr.args.get(1) {
                        if let Some(&callee_fi) = label_to_func.get(lbl) {
                            if callee_fi == cur_fi
                                && matches!(op, opcodes::OP_CALL_LAST | opcodes::OP_CALL_ONLY)
                            {
                                // Self-tail-call returns directly to the current function's caller.
                                i += 1;
                                continue;
                            }
                            let consumed = op == opcodes::OP_CALL
                                && call_site_consumes_arity2_tag(
                                    body,
                                    label_pos_cache.get_or_insert_with(|| build_label_pos(body)),
                                    i,
                                );
                            local_calls.push((callee_fi, consumed));
                        }
                    }
                }
                opcodes::OP_CALL_EXT | opcodes::OP_CALL_EXT_LAST | opcodes::OP_CALL_EXT_ONLY => {
                    if let Some(BeamArg::Unsigned(imp_idx)) = instr.args.get(1) {
                        if let Some(imp) = m.imports.get(*imp_idx as usize) {
                            if let (Some(im), Some(ifun)) =
                                (atom_str(&m, imp.mod_atom), atom_str(&m, imp.fun_atom))
                            {
                                if im == "erlang" && ifun == "register" && imp.arity == 2 {
                                    if let Some(rn) = find_const_xreg_before_call(body, i, 0, &m) {
                                        registered_names.insert(rn);
                                    } else {
                                        has_dynamic_register = true;
                                    }
                                }
                                if is_app_start_call(im, ifun, imp.arity) {
                                    for app_atom in find_const_app_args_before_call(
                                        body,
                                        i,
                                        0,
                                        &m,
                                        &decoded_lits,
                                    ) {
                                        started_app_calls.insert(app_atom);
                                    }
                                }
                                ext_calls.insert((im.to_owned(), ifun.to_owned(), imp.arity));
                            }
                        }
                    }
                }
                opcodes::OP_MAKE_FUN3 => {
                    if let Some(BeamArg::Unsigned(fun_idx)) = instr.args.first() {
                        if let Some(fe) = m.funs.get(*fun_idx as usize) {
                            if let Some(&callee_fi) = label_to_func.get(&fe.label) {
                                local_calls.push((callee_fi, false));
                            }
                        }
                    }
                    if let Some(env) = instr.args.get(2) {
                        collect_arg_refs(
                            env,
                            &m,
                            &decoded_lits,
                            &mut lit_cache,
                            &mut value_atoms,
                            &mut ext_calls,
                            Some(&mut conditional_edges),
                        );
                    }
                }
                opcodes::OP_BIF0 => {}
                opcodes::OP_BIF1 | opcodes::OP_BIF2 | opcodes::OP_BIF3 => {
                    // Args: [Fail, Imp, S0..Sn, Dst]
                    let bif_mfa = match instr.args.get(1) {
                        Some(BeamArg::Unsigned(imp_idx)) => {
                            m.imports.get(*imp_idx as usize).and_then(|imp| {
                                Some((
                                    atom_str(&m, imp.mod_atom)?,
                                    atom_str(&m, imp.fun_atom)?,
                                    imp.arity,
                                ))
                            })
                        }
                        _ => None,
                    };
                    let end = instr.args.len().saturating_sub(1);
                    for (arg_idx, a) in instr.args.get(2..end).unwrap_or(&[]).iter().enumerate() {
                        if let Some((bm, bf, ba)) = bif_mfa {
                            let skip_self_info = matches!(a, BeamArg::Atom(ai) if atom_str(&m, *ai)
                                .is_some_and(|s| is_self_module_info_bif_arg(bm, bf, ba, arg_idx, s, &m.name)));
                            if is_non_module_bif_arg(bm, bf, ba, arg_idx) || skip_self_info {
                                continue;
                            }
                        }
                        collect_arg_refs(
                            a,
                            &m,
                            &decoded_lits,
                            &mut lit_cache,
                            &mut value_atoms,
                            &mut ext_calls,
                            Some(&mut conditional_edges),
                        );
                    }
                }
                opcodes::OP_GC_BIF1 | opcodes::OP_GC_BIF2 | opcodes::OP_GC_BIF3 => {
                    // Args: [Fail, Live, Imp, S0..Sn, Dst]
                    let bif_mfa = match instr.args.get(2) {
                        Some(BeamArg::Unsigned(imp_idx)) => {
                            m.imports.get(*imp_idx as usize).and_then(|imp| {
                                Some((
                                    atom_str(&m, imp.mod_atom)?,
                                    atom_str(&m, imp.fun_atom)?,
                                    imp.arity,
                                ))
                            })
                        }
                        _ => None,
                    };
                    let end = instr.args.len().saturating_sub(1);
                    for (arg_idx, a) in instr.args.get(3..end).unwrap_or(&[]).iter().enumerate() {
                        if let Some((bm, bf, ba)) = bif_mfa {
                            let skip_self_info = matches!(a, BeamArg::Atom(ai) if atom_str(&m, *ai)
                                .is_some_and(|s| is_self_module_info_bif_arg(bm, bf, ba, arg_idx, s, &m.name)));
                            if is_non_module_bif_arg(bm, bf, ba, arg_idx) || skip_self_info {
                                continue;
                            }
                        }
                        collect_arg_refs(
                            a,
                            &m,
                            &decoded_lits,
                            &mut lit_cache,
                            &mut value_atoms,
                            &mut ext_calls,
                            Some(&mut conditional_edges),
                        );
                    }
                }
                opcodes::OP_PUT_RECORD => {
                    // Native record field names are fixed compile-time identifiers, not module
                    // atoms; keep record ID, source record, and field values.
                    for a in instr.args.get(1..3).unwrap_or(&[]) {
                        collect_arg_refs(
                            a,
                            &m,
                            &decoded_lits,
                            &mut lit_cache,
                            &mut value_atoms,
                            &mut ext_calls,
                            Some(&mut conditional_edges),
                        );
                    }
                    if let Some(BeamArg::List(kvs)) = instr.args.get(5) {
                        let mut k = 0;
                        while k + 1 < kvs.len() {
                            collect_arg_refs(
                                &kvs[k + 1],
                                &m,
                                &decoded_lits,
                                &mut lit_cache,
                                &mut value_atoms,
                                &mut ext_calls,
                                Some(&mut conditional_edges),
                            );
                            k += 2;
                        }
                    }
                }
                opcodes::OP_PUT_LIST => {
                    // Args: [Head, Tail, Dst]
                    if let [head, tail, dst] = instr.args.as_slice() {
                        if let Some(reg) = xreg_num(dst) {
                            if matches!(
                                classify_move_atom_consumer(body, i, reg, "", &m),
                                MoveAtomUse::Skip
                            ) {
                                i += 1;
                                continue;
                            }
                        }
                        collect_arg_refs(
                            head,
                            &m,
                            &decoded_lits,
                            &mut lit_cache,
                            &mut value_atoms,
                            &mut ext_calls,
                            Some(&mut conditional_edges),
                        );
                        collect_arg_refs(
                            tail,
                            &m,
                            &decoded_lits,
                            &mut lit_cache,
                            &mut value_atoms,
                            &mut ext_calls,
                            Some(&mut conditional_edges),
                        );
                    }
                }
                opcodes::OP_PUT_TUPLE2 => {
                    // Args: [Dst, List(Elems)]
                    if let [dst, BeamArg::List(elems)] = instr.args.as_slice() {
                        if is_x0(dst)
                            && elems.len() == 2
                            && is_immediate_return(body, i)
                            && !matches!(elems[1], BeamArg::Atom(_))
                        {
                            if let BeamArg::Atom(tag_idx) = elems[0] {
                                if let Some(tag) = atom_str(&m, tag_idx) {
                                    returned_tags.insert(tag.to_owned());
                                }
                                collect_arg_refs(
                                    &elems[1],
                                    &m,
                                    &decoded_lits,
                                    &mut lit_cache,
                                    &mut value_atoms,
                                    &mut ext_calls,
                                    Some(&mut conditional_edges),
                                );
                                i += 1;
                                continue;
                            }
                        }
                        let skip_self_error_tag =
                            straight_line_error_exit_kind(body, i, &m).is_some();
                        for e in elems {
                            if skip_self_error_tag
                                && matches!(e, BeamArg::Atom(ai) if atom_str(&m, *ai) == Some(m.name.as_str()))
                            {
                                continue;
                            }
                            collect_arg_refs(
                                e,
                                &m,
                                &decoded_lits,
                                &mut lit_cache,
                                &mut value_atoms,
                                &mut ext_calls,
                                Some(&mut conditional_edges),
                            );
                        }
                    }
                }
                _ if is_match_or_meta_opcode(op) => {}
                _ => {
                    for a in &instr.args {
                        collect_arg_refs(
                            a,
                            &m,
                            &decoded_lits,
                            &mut lit_cache,
                            &mut value_atoms,
                            &mut ext_calls,
                            Some(&mut conditional_edges),
                        );
                    }
                }
            }
            i += 1;
        }

        // If `erlang:register/2` appears as an indirect export literal (`fun erlang:register/2`)
        // without a direct constant-name `call_ext`, conservatively mark dynamic registration.
        if registered_names.is_empty()
            && ext_calls.contains(&("erlang".to_owned(), "register".to_owned(), 2))
        {
            has_dynamic_register = true;
        }

        functions.push(FuncSummary {
            local_calls,
            ext_calls: ext_calls.into_iter().collect(),
            arity_calls: arity_calls.into_iter().collect(),
            mod_fun_calls: mod_fun_calls.into_iter().collect(),
            value_atoms: value_atoms.into_iter().collect(),
            returned_tags: returned_tags.into_iter().collect(),
            registered_names: registered_names.into_iter().collect(),
            has_dynamic_register,
            started_app_calls: started_app_calls.into_iter().collect(),
            guarded_sends,
            conditional_edges,
            call_arg_atoms,
        });
    }

    let exports: Vec<(usize, String, u32)> = m
        .exports
        .iter()
        .filter_map(|e| {
            let fname = atom_str(&m, e.fun_atom)?;
            let fi = label_to_func
                .get(&e.label)
                .copied()
                .or_else(|| lookup_mfa_map(&mfa_to_func, fname, e.arity))?;
            Some((fi, fname.to_owned(), e.arity))
        })
        .collect();

    let on_load = m.on_load.and_then(|(fun_atom, arity)| {
        let fname = atom_str(&m, fun_atom)?;
        lookup_mfa_map(&mfa_to_func, fname, arity)
    });
    let exported_on_load = exports
        .iter()
        .find(|(_, fname, arity)| fname == "on_load" && *arity == 0)
        .map(|(fi, _, _)| *fi);

    let mut rec_atoms = HashSet::new();
    let mut rec_exports = HashSet::new();
    for rec in &m.records {
        for def in rec.field_defaults.iter().flatten() {
            collect_arg_refs(
                def,
                &m,
                &decoded_lits,
                &mut lit_cache,
                &mut rec_atoms,
                &mut rec_exports,
                None,
            );
        }
    }

    let idx = ModuleIndex {
        name: m.name.clone(),
        has_functions: true,
        fallback_atoms: Vec::new(),
        functions,
        trampolines,
        mfa_to_func,
        exports,
        on_load,
        exported_on_load,
        record_default_atoms: rec_atoms.into_iter().collect(),
        record_default_exports: rec_exports.into_iter().collect(),
    };
    Ok((idx, keep_decoded.then_some(m)))
}

fn collect_etf_atoms(nodes: &[EtfNode], out: &mut HashSet<String>) {
    for node in nodes {
        if let EtfNode::Atom(s) = node {
            if !s.is_empty() {
                out.insert(s.clone());
            }
        }
    }
}

/// Decode an OTP `.boot` ETF binary (supporting both uncompressed `131 <tag>...` and
/// zlib-compressed `131 80 <u32_be size> <zlib>` formats) and collect all atom strings.
pub fn extract_boot_atoms(raw: &[u8]) -> Result<HashSet<String>, CompileError> {
    let err = |msg: String| CompileError::new("treeshake", msg);
    if raw.len() < 2 || raw[0] != 131 {
        return Err(err(
            "invalid .boot file: missing ETF version byte 131".into(),
        ));
    }
    let decoded = if raw[1] == 80 {
        if raw.len() < 6 {
            return Err(err(
                "invalid .boot file: truncated compressed ETF header".into(),
            ));
        }
        let expected_len = u32::from_be_bytes([raw[2], raw[3], raw[4], raw[5]]) as usize;
        let mut inflated = Vec::with_capacity(expected_len.saturating_add(1));
        inflated.push(131);
        let mut z = flate2::read::ZlibDecoder::new(&raw[6..]);
        z.read_to_end(&mut inflated)
            .map_err(|e| err(format!("invalid compressed .boot file: {e}")))?;
        if inflated.len() != expected_len + 1 {
            return Err(err(format!(
                "invalid compressed .boot file: inflated {} bytes, expected {}",
                inflated.len().saturating_sub(1),
                expected_len
            )));
        }
        decode_etf(&inflated)?
    } else {
        decode_etf(raw)?
    };
    let mut atoms = HashSet::new();
    collect_etf_atoms(&decoded.nodes, &mut atoms);
    Ok(atoms)
}

/// Match a module name against a `--keep-module` pattern (exact name or trailing `*` prefix).
pub fn matches_keep_pattern(name: &str, pattern: &str) -> bool {
    if let Some(prefix) = pattern.strip_suffix('*') {
        name.starts_with(prefix)
    } else {
        name == pattern
    }
}

/// Parsed metadata from an OTP `.app` resource file (`{application, Name, Props}.`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AppSpec {
    /// Application name atom from `{application, Name, _}`.
    pub name: String,
    /// Callback module from `{mod, {AppMod, StartArgs}}`, if present.
    pub mod_module: Option<String>,
    /// Required runtime dependency apps from `{applications, [...]}`.
    pub applications: Vec<String>,
    /// Required included apps from `{included_applications, [...]}`.
    pub included_applications: Vec<String>,
    /// Optional dependency apps from `{optional_applications, [...]}`.
    pub optional_applications: Vec<String>,
}

/// Maximum container nesting depth accepted by the iterative `.app` term parser.
const APP_PARSE_MAX_DEPTH: usize = 64;

#[derive(Debug, PartialEq, Eq)]
enum AppTok {
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    HashLBrace,
    LBin,
    RBin,
    Comma,
    Pipe,
    FatArrow,
    ColonEq,
    Dot,
    Atom(String),
    Other,
}

fn lex_app_terms(src: &str, origin: &str) -> Result<Vec<AppTok>, CompileError> {
    let err = |msg: String| CompileError::new("treeshake", format!("{origin}: {msg}"));
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut toks = Vec::new();

    while i < len {
        let b = bytes[i];
        // Whitespace
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // `%` line comment
        if b == b'%' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Multi-byte punctuation
        if b == b'#' && i + 1 < len && bytes[i + 1] == b'{' {
            toks.push(AppTok::HashLBrace);
            i += 2;
            continue;
        }
        if b == b'<' && i + 1 < len && bytes[i + 1] == b'<' {
            toks.push(AppTok::LBin);
            i += 2;
            continue;
        }
        if b == b'>' && i + 1 < len && bytes[i + 1] == b'>' {
            toks.push(AppTok::RBin);
            i += 2;
            continue;
        }
        if b == b'=' && i + 1 < len && bytes[i + 1] == b'>' {
            toks.push(AppTok::FatArrow);
            i += 2;
            continue;
        }
        if b == b':' && i + 1 < len && bytes[i + 1] == b'=' {
            toks.push(AppTok::ColonEq);
            i += 2;
            continue;
        }
        // Single-byte punctuation
        match b {
            b'{' => {
                toks.push(AppTok::LBrace);
                i += 1;
                continue;
            }
            b'}' => {
                toks.push(AppTok::RBrace);
                i += 1;
                continue;
            }
            b'[' => {
                toks.push(AppTok::LBracket);
                i += 1;
                continue;
            }
            b']' => {
                toks.push(AppTok::RBracket);
                i += 1;
                continue;
            }
            b',' => {
                toks.push(AppTok::Comma);
                i += 1;
                continue;
            }
            b'|' => {
                toks.push(AppTok::Pipe);
                i += 1;
                continue;
            }
            b'.' => {
                toks.push(AppTok::Dot);
                i += 1;
                continue;
            }
            _ => {}
        }
        // Quoted atom `'...'`
        if b == b'\'' {
            i += 1;
            let mut atom = String::new();
            let mut closed = false;
            while i < len {
                let c = bytes[i];
                if c == b'\'' {
                    i += 1;
                    closed = true;
                    break;
                }
                if c == b'\\' {
                    i += 1;
                    if i >= len {
                        return Err(err("unterminated escape in quoted atom".into()));
                    }
                    let (ch, next_i) = decode_erlang_escape(src, i)?;
                    atom.push(ch);
                    i = next_i;
                } else {
                    let ch = src[i..].chars().next().unwrap();
                    atom.push(ch);
                    i += ch.len_utf8();
                }
            }
            if !closed {
                return Err(err("unterminated quoted atom".into()));
            }
            toks.push(AppTok::Atom(atom));
            continue;
        }
        // String literal `"..."`
        if b == b'"' {
            i += 1;
            let mut closed = false;
            while i < len {
                let c = bytes[i];
                if c == b'"' {
                    i += 1;
                    closed = true;
                    break;
                }
                if c == b'\\' {
                    i += 1;
                    if i >= len {
                        return Err(err("unterminated escape in string literal".into()));
                    }
                    let (_, next_i) = decode_erlang_escape(src, i)?;
                    i = next_i;
                } else {
                    let ch = src[i..].chars().next().unwrap();
                    i += ch.len_utf8();
                }
            }
            if !closed {
                return Err(err("unterminated string literal".into()));
            }
            toks.push(AppTok::Other);
            continue;
        }
        // Character literal `$c` or `$\escape`
        if b == b'$' {
            i += 1;
            if i >= len {
                return Err(err("unterminated character literal".into()));
            }
            if bytes[i] == b'\\' {
                i += 1;
                if i >= len {
                    return Err(err("unterminated character escape".into()));
                }
                let (_, next_i) = decode_erlang_escape(src, i)?;
                i = next_i;
            } else {
                let ch = src[i..].chars().next().unwrap();
                i += ch.len_utf8();
            }
            toks.push(AppTok::Other);
            continue;
        }
        // Unquoted atom `[a-z][a-zA-Z0-9_@]*`
        if b.is_ascii_lowercase() {
            let start = i;
            i += 1;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'@')
            {
                i += 1;
            }
            toks.push(AppTok::Atom(src[start..i].to_string()));
            continue;
        }
        // Number (integer, signed integer, float, or `base#digits`)
        if b.is_ascii_digit()
            || ((b == b'-' || b == b'+') && i + 1 < len && bytes[i + 1].is_ascii_digit())
        {
            if b == b'-' || b == b'+' {
                i += 1;
            }
            while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            if i < len && bytes[i] == b'#' {
                i += 1;
                while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            } else {
                if i + 1 < len && bytes[i] == b'.' && bytes[i + 1].is_ascii_digit() {
                    i += 1;
                    while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                        i += 1;
                    }
                }
                if i < len && (bytes[i] == b'e' || bytes[i] == b'E') {
                    i += 1;
                    if i < len && (bytes[i] == b'+' || bytes[i] == b'-') {
                        i += 1;
                    }
                    while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                        i += 1;
                    }
                }
            }
            toks.push(AppTok::Other);
            continue;
        }
        // Other tokens that may appear inside `{env, ...}` (e.g. `:`, `/`, `-`, `+`, `*`,
        // variables/identifiers starting with uppercase or `_`, `=`, etc.)
        if b.is_ascii_uppercase() || b == b'_' {
            i += 1;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'@')
            {
                i += 1;
            }
            toks.push(AppTok::Other);
            continue;
        }
        // Fallback single punctuation inside env expressions (e.g. `:` or `/` in bitstring
        // specifiers like `<<"abc"/utf8>>`, `-`, `+`, etc.)
        i += 1;
        toks.push(AppTok::Other);
    }

    Ok(toks)
}

fn decode_erlang_escape(src: &str, i: usize) -> Result<(char, usize), CompileError> {
    let bytes = src.as_bytes();
    let b = bytes[i];
    match b {
        b'b' => Ok(('\u{0008}', i + 1)),
        b'd' => Ok(('\u{007f}', i + 1)),
        b'e' => Ok(('\u{001b}', i + 1)),
        b'f' => Ok(('\u{000c}', i + 1)),
        b'n' => Ok(('\n', i + 1)),
        b'r' => Ok(('\r', i + 1)),
        b's' => Ok((' ', i + 1)),
        b't' => Ok(('\t', i + 1)),
        b'v' => Ok(('\u{000b}', i + 1)),
        b'^' => match src.get(i + 1..).and_then(|s| s.chars().next()) {
            Some(ch) if ch.is_ascii() => Ok((((ch as u8) & 0x1f) as char, i + 2)),
            Some(_) => Err(CompileError::new(
                "treeshake",
                "invalid non-ASCII \\^ escape in .app file".into(),
            )),
            None => Err(CompileError::new(
                "treeshake",
                "truncated \\^ escape in .app file".into(),
            )),
        },
        b'x' => {
            if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                let start = i + 2;
                let mut end = start;
                while end < bytes.len() && bytes[end] != b'}' {
                    end += 1;
                }
                if end >= bytes.len() {
                    return Err(CompileError::new(
                        "treeshake",
                        "unterminated \\x{...} escape in .app file".into(),
                    ));
                }
                let hex = src.get(start..end).ok_or_else(|| {
                    CompileError::new("treeshake", "invalid \\x{...} escape in .app file".into())
                })?;
                let val = u32::from_str_radix(hex, 16).map_err(|_| {
                    CompileError::new("treeshake", "invalid hex escape in .app file".into())
                })?;
                let ch = char::from_u32(val).ok_or_else(|| {
                    CompileError::new("treeshake", "invalid Unicode scalar in .app file".into())
                })?;
                Ok((ch, end + 1))
            } else if let Some(hex) = src.get(i + 1..i + 3) {
                let val = u32::from_str_radix(hex, 16).map_err(|_| {
                    CompileError::new("treeshake", "invalid \\xHH escape in .app file".into())
                })?;
                Ok((char::from_u32(val).unwrap_or('\u{fffd}'), i + 3))
            } else {
                Err(CompileError::new(
                    "treeshake",
                    "truncated or invalid \\x escape in .app file".into(),
                ))
            }
        }
        b'0'..=b'7' => {
            let mut val = (b - b'0') as u32;
            let mut j = i + 1;
            let mut digits = 1;
            while digits < 3 && j < bytes.len() && (b'0'..=b'7').contains(&bytes[j]) {
                val = val * 8 + (bytes[j] - b'0') as u32;
                j += 1;
                digits += 1;
            }
            Ok((char::from_u32(val).unwrap_or('\u{fffd}'), j))
        }
        _ => {
            let ch = src[i..].chars().next().unwrap();
            Ok((ch, i + ch.len_utf8()))
        }
    }
}

enum AppNode {
    Atom(String),
    Tuple(Vec<usize>),
    List(Vec<usize>),
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ContainerKind {
    Tuple,
    List,
    Map,
    Bitstring,
}

struct ContainerFrame {
    kind: ContainerKind,
    items: Vec<usize>,
}

/// Parse an OTP `.app` resource file (`{application, AppName, Props}.`) into an [`AppSpec`].
///
/// Uses an explicit stack and flat node arena (no recursion) with bounded nesting depth.
/// Only extracts `{mod, {AppMod, _}}`, `applications`, `included_applications`, and
/// `optional_applications`; `{modules, [...]}` is intentionally ignored so unreachable
/// internal modules can still be pruned by tree-shaking.
pub fn parse_app_file(src: &str, origin: &str) -> Result<AppSpec, CompileError> {
    let err = |msg: String| CompileError::new("treeshake", format!("{origin}: {msg}"));
    let toks = lex_app_terms(src, origin)?;
    let mut nodes: Vec<AppNode> = Vec::new();
    let mut stack: Vec<ContainerFrame> = Vec::new();
    let mut root: Option<usize> = None;

    let push_node = |node: AppNode,
                     nodes: &mut Vec<AppNode>,
                     stack: &mut [ContainerFrame],
                     root: &mut Option<usize>|
     -> Result<(), CompileError> {
        let id = nodes.len();
        nodes.push(node);
        if let Some(top) = stack.last_mut() {
            top.items.push(id);
        } else if root.is_none() {
            *root = Some(id);
        } else {
            return Err(err("unexpected extra term at top level".into()));
        }
        Ok(())
    };

    for tok in toks {
        match tok {
            AppTok::LBrace => {
                if stack.len() >= APP_PARSE_MAX_DEPTH {
                    return Err(err(format!(
                        "term nesting exceeds maximum depth ({APP_PARSE_MAX_DEPTH})"
                    )));
                }
                stack.push(ContainerFrame {
                    kind: ContainerKind::Tuple,
                    items: Vec::new(),
                });
            }
            AppTok::LBracket => {
                if stack.len() >= APP_PARSE_MAX_DEPTH {
                    return Err(err(format!(
                        "term nesting exceeds maximum depth ({APP_PARSE_MAX_DEPTH})"
                    )));
                }
                stack.push(ContainerFrame {
                    kind: ContainerKind::List,
                    items: Vec::new(),
                });
            }
            AppTok::HashLBrace => {
                if stack.len() >= APP_PARSE_MAX_DEPTH {
                    return Err(err(format!(
                        "term nesting exceeds maximum depth ({APP_PARSE_MAX_DEPTH})"
                    )));
                }
                stack.push(ContainerFrame {
                    kind: ContainerKind::Map,
                    items: Vec::new(),
                });
            }
            AppTok::LBin => {
                if stack.len() >= APP_PARSE_MAX_DEPTH {
                    return Err(err(format!(
                        "term nesting exceeds maximum depth ({APP_PARSE_MAX_DEPTH})"
                    )));
                }
                stack.push(ContainerFrame {
                    kind: ContainerKind::Bitstring,
                    items: Vec::new(),
                });
            }
            AppTok::RBrace => {
                let frame = stack
                    .pop()
                    .ok_or_else(|| err("unexpected '}'".into()))?;
                let node = match frame.kind {
                    ContainerKind::Tuple => AppNode::Tuple(frame.items),
                    ContainerKind::Map => AppNode::Other,
                    _ => return Err(err("mismatched '}'".into())),
                };
                push_node(node, &mut nodes, &mut stack, &mut root)?;
            }
            AppTok::RBracket => {
                let frame = stack
                    .pop()
                    .ok_or_else(|| err("unexpected ']'".into()))?;
                if frame.kind != ContainerKind::List {
                    return Err(err("mismatched ']'".into()));
                }
                push_node(AppNode::List(frame.items), &mut nodes, &mut stack, &mut root)?;
            }
            AppTok::RBin => {
                let frame = stack
                    .pop()
                    .ok_or_else(|| err("unexpected '>>'".into()))?;
                if frame.kind != ContainerKind::Bitstring {
                    return Err(err("mismatched '>>'".into()));
                }
                push_node(AppNode::Other, &mut nodes, &mut stack, &mut root)?;
            }
            AppTok::Atom(s) => {
                push_node(AppNode::Atom(s), &mut nodes, &mut stack, &mut root)?;
            }
            AppTok::Other => {
                push_node(AppNode::Other, &mut nodes, &mut stack, &mut root)?;
            }
            AppTok::Comma | AppTok::Pipe | AppTok::FatArrow | AppTok::ColonEq => {}
            AppTok::Dot => {
                if stack.is_empty() && root.is_some() {
                    break;
                }
            }
        }
    }

    if !stack.is_empty() {
        return Err(err("unclosed container in .app file".into()));
    }
    let root_id = root.ok_or_else(|| err("empty .app file".into()))?;
    let AppNode::Tuple(ref top) = nodes[root_id] else {
        return Err(err("expected {application, Name, Props} tuple".into()));
    };
    if top.len() != 3 {
        return Err(err("expected 3-tuple {application, Name, Props}".into()));
    }
    match &nodes[top[0]] {
        AppNode::Atom(tag) if tag == "application" => {}
        _ => return Err(err("expected 'application' tag in root tuple".into())),
    }
    let AppNode::Atom(ref app_name) = nodes[top[1]] else {
        return Err(err("expected application name atom".into()));
    };
    let AppNode::List(ref props) = nodes[top[2]] else {
        return Err(err("expected proplist as 3rd element of {application, Name, Props}".into()));
    };

    let mut spec = AppSpec {
        name: app_name.clone(),
        ..Default::default()
    };

    let collect_atom_list = |node_id: usize, out: &mut Vec<String>| {
        if let AppNode::List(ref items) = nodes[node_id] {
            for &item_id in items {
                if let AppNode::Atom(ref a) = nodes[item_id] {
                    if !a.is_empty() {
                        out.push(a.clone());
                    }
                }
            }
        }
    };

    for &prop_id in props {
        let AppNode::Tuple(ref pair) = nodes[prop_id] else {
            continue;
        };
        if pair.len() != 2 {
            continue;
        }
        let AppNode::Atom(ref key) = nodes[pair[0]] else {
            continue;
        };
        match key.as_str() {
            "mod" => {
                if let AppNode::Tuple(ref mod_tuple) = nodes[pair[1]] {
                    if mod_tuple.len() == 2 {
                        if let AppNode::Atom(ref app_mod) = nodes[mod_tuple[0]] {
                            if !app_mod.is_empty() {
                                spec.mod_module = Some(app_mod.clone());
                            }
                        }
                    }
                }
            }
            "applications" => collect_atom_list(pair[1], &mut spec.applications),
            "included_applications" => collect_atom_list(pair[1], &mut spec.included_applications),
            "optional_applications" => collect_atom_list(pair[1], &mut spec.optional_applications),
            _ => {}
        }
    }

    Ok(spec)
}

fn ebin_lib_root_with_cwd(parent: &Path, cwd: Option<&Path>) -> Option<PathBuf> {
    if parent.file_name().and_then(|n| n.to_str()) != Some("ebin") {
        return None;
    }
    if let Some(app_dir) = parent.parent().filter(|p| p.file_name().is_some()) {
        let lib_root = app_dir
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        return Some(lib_root.to_path_buf());
    }
    let resolved = std::fs::canonicalize(parent).ok().or_else(|| {
        let mut rel = parent;
        while let Ok(stripped) = rel.strip_prefix(".") {
            rel = stripped;
        }
        cwd.map(|c| c.join(rel))
    })?;
    let app_dir = resolved.parent().filter(|p| p.file_name().is_some())?;
    let lib_root = app_dir.parent().filter(|p| !p.as_os_str().is_empty())?;
    Some(lib_root.to_path_buf())
}

fn scan_lib_root_ebins(
    lib_root: &Path,
    seen_roots: &mut HashSet<PathBuf>,
    seen: &mut HashSet<PathBuf>,
    dirs: &mut Vec<PathBuf>,
) {
    if !seen_roots.insert(lib_root.to_path_buf()) {
        return;
    }
    let Ok(rd) = std::fs::read_dir(lib_root) else {
        return;
    };
    let mut children: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    children.sort();
    for child in children {
        let ebin = child.join("ebin");
        if ebin.is_dir() && seen.insert(ebin.clone()) {
            dirs.push(ebin);
        }
    }
}

/// Collect unique directories to search for `<app>.app` files from the input `.beam` paths.
///
/// Equivalent to [`collect_app_search_dirs_with_extra`] with no explicit `--app-dir` entries.
pub fn collect_app_search_dirs(beam_inputs: &[PathBuf]) -> Vec<PathBuf> {
    collect_app_search_dirs_with_extra(beam_inputs, &[])
}

/// Collect unique directories to search for `<app>.app` files from explicit `--app-dir` roots
/// and input `.beam` paths.
///
/// Search priority is two-pass so explicit inputs always win over auto-discovered siblings:
/// 1. Explicit `app_dir` directories (plus `<app_dir>/ebin` and sorted `<app_dir>/*/ebin`
///    when not itself named `ebin`), followed by every input `.beam` file's direct parent
///    directory (plus `<parent>/ebin` for non-`ebin` parents).
/// 2. Sibling `.../<sibling>/ebin` directories for every `.../<app>/ebin` input layout, so
///    0-`.beam` applications (e.g. pure C-library apps whose `ebin/` contains only `<app>.app`)
///    are discovered without extra flags while never shadowing explicit input `.beam` parents.
///    Non-`ebin` input directories do not scan unrelated siblings.
pub fn collect_app_search_dirs_with_extra(
    beam_inputs: &[PathBuf],
    app_dirs: &[PathBuf],
) -> Vec<PathBuf> {
    let cwd = std::env::current_dir().ok();
    collect_app_search_dirs_inner(beam_inputs, app_dirs, cwd.as_deref())
}

fn collect_app_search_dirs_inner(
    beam_inputs: &[PathBuf],
    app_dirs: &[PathBuf],
    cwd: Option<&Path>,
) -> Vec<PathBuf> {
    let mut seen = HashSet::new();
    let mut seen_lib_roots = HashSet::new();
    let mut dirs = Vec::new();
    let mut sibling_lib_roots = Vec::new();

    // Pass 1a: explicit `--app-dir` directories.
    for app_dir in app_dirs {
        if seen.insert(app_dir.clone()) {
            dirs.push(app_dir.clone());
        }
        if app_dir.file_name().and_then(|n| n.to_str()) != Some("ebin") {
            let ebin = app_dir.join("ebin");
            if ebin.is_dir() && seen.insert(ebin.clone()) {
                dirs.push(ebin);
            }
            scan_lib_root_ebins(app_dir, &mut seen_lib_roots, &mut seen, &mut dirs);
        }
    }

    // Pass 1b: direct parent directories of all input `.beam` files.
    for input in beam_inputs {
        let parent = input
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        if seen.insert(parent.to_path_buf()) {
            dirs.push(parent.to_path_buf());
        }
        if parent.file_name().and_then(|n| n.to_str()) == Some("ebin") {
            if let Some(lib_root) = ebin_lib_root_with_cwd(parent, cwd) {
                sibling_lib_roots.push(lib_root);
            }
        } else {
            let ebin = parent.join("ebin");
            if ebin.is_dir() && seen.insert(ebin.clone()) {
                dirs.push(ebin);
            }
        }
    }

    // Pass 2: auto-discovered sibling `ebin/` directories (lower priority than explicit inputs).
    for lib_root in sibling_lib_roots {
        scan_lib_root_ebins(&lib_root, &mut seen_lib_roots, &mut seen, &mut dirs);
    }

    dirs
}

fn find_app_file(app: &str, search_dirs: &[PathBuf], allow_direct_path: bool) -> Option<PathBuf> {
    if allow_direct_path {
        let as_path = Path::new(app);
        if (app.ends_with(".app") || app.contains(std::path::MAIN_SEPARATOR)) && as_path.is_file() {
            return Some(as_path.to_path_buf());
        }
    }
    let filename = format!("{app}.app");
    for dir in search_dirs {
        let cand = dir.join(&filename);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// Resolve `--keep-app` names transitively across `applications`, `included_applications`,
/// and `optional_applications`, returning the deduplicated `{mod, {AppMod, _}}` root modules.
///
/// - Missing `.app` files for explicitly requested apps, non-optional `applications`, or
///   `included_applications` return an error.
/// - Per OTP `app(4)` / Mix `optional: true`, optional dependencies listed in
///   `optional_applications` (even when also listed in `applications`) are skipped tolerantly
///   when their `.app` file is absent.
/// - `{modules, [...]}` entries are intentionally NOT added as roots so unreachable internal
///   modules of an application remain eligible for tree-shaking.
pub fn resolve_keep_apps(
    app_names: &[String],
    search_dirs: &[PathBuf],
) -> Result<Vec<String>, CompileError> {
    let (mods, _) = resolve_keep_apps_with_names(app_names, search_dirs)?;
    Ok(mods)
}

/// Like [`resolve_keep_apps`], also returning the deduplicated transitive set of resolved
/// application names (for gating embedded `{application, AppName, Props}` specs).
pub fn resolve_keep_apps_with_names(
    app_names: &[String],
    search_dirs: &[PathBuf],
) -> Result<(Vec<String>, Vec<String>), CompileError> {
    let mut extra_dirs: Vec<PathBuf> = search_dirs.to_vec();
    let mut queue: VecDeque<(String, bool, bool)> = VecDeque::new();
    for raw in app_names {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let path = Path::new(trimmed);
        if (trimmed.ends_with(".app") || trimmed.contains(std::path::MAIN_SEPARATOR))
            && path.is_file()
        {
            if let Some(parent) = path.parent() {
                if !parent.as_os_str().is_empty() && !extra_dirs.iter().any(|d| d == parent) {
                    extra_dirs.push(parent.to_path_buf());
                }
            }
        }
        queue.push_back((trimmed.to_string(), true, true));
    }

    let mut loaded: HashSet<String> = HashSet::new();
    let mut seen_root_mods: HashSet<String> = HashSet::new();
    let mut root_mods: Vec<String> = Vec::new();

    while let Some((app, required, allow_direct_path)) = queue.pop_front() {
        // Normalize key for cycle detection (strip `.app` path suffix if a direct path was given).
        let app_key = if allow_direct_path
            && (app.ends_with(".app") || app.contains(std::path::MAIN_SEPARATOR))
        {
            Path::new(&app)
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or(&app)
                .to_string()
        } else {
            app.clone()
        };
        if loaded.contains(&app_key) {
            continue;
        }
        let Some(app_path) = find_app_file(&app, &extra_dirs, allow_direct_path) else {
            if required {
                return Err(CompileError::new(
                    "treeshake",
                    format!(
                        "--keep-app: could not find '{app}.app' in {} search dir(s) (pass --app-dir DIR to add search directories)",
                        extra_dirs.len()
                    ),
                ));
            }
            continue;
        };
        loaded.insert(app_key);

        let raw_bytes = std::fs::read(&app_path).map_err(|e| {
            CompileError::new(
                "treeshake",
                format!("failed to read {}: {e}", app_path.display()),
            )
        })?;
        // Older Erlang/OTP `.app` files may contain Latin-1 bytes in description/comments.
        let content = String::from_utf8_lossy(&raw_bytes);
        let spec = parse_app_file(&content, &app_path.display().to_string())?;
        if !spec.name.is_empty() {
            loaded.insert(spec.name.clone());
        }
        if let Some(mod_name) = spec.mod_module {
            if seen_root_mods.insert(mod_name.clone()) {
                root_mods.push(mod_name);
            }
        }
        for dep in &spec.applications {
            let dep_required = !spec.optional_applications.contains(dep);
            if !loaded.contains(dep) {
                queue.push_back((dep.clone(), dep_required, false));
            }
        }
        for dep in &spec.included_applications {
            if !loaded.contains(dep) {
                queue.push_back((dep.clone(), true, false));
            }
        }
        for opt_dep in &spec.optional_applications {
            if !loaded.contains(opt_dep) {
                queue.push_back((opt_dep.clone(), false, false));
            }
        }
    }

    let mut resolved_apps: Vec<String> = loaded.into_iter().collect();
    resolved_apps.sort();
    Ok((root_mods, resolved_apps))
}

/// Compute the closed-world reachable subset of `raw_beams` via function-level bytecode
/// reachability and value-producing atom analysis.
///
/// The returned [`TreeShakeReport::kept_indices`] preserves the exact original input order
/// so downstream compilation and `--cache-dir` CAS keys remain deterministic.
pub fn tree_shake_beams(
    raw_beams: &[&[u8]],
    config: &TreeShakeConfig,
) -> Result<TreeShakeReport, CompileError> {
    let (report, _) = tree_shake_beams_inner(raw_beams, config, false)?;
    Ok(report)
}

/// Like [`tree_shake_beams`], also returning the decoded [`BeamModule`]s for each kept module
/// in `report.kept_indices` order so downstream compilation avoids decoding them a second time.
pub fn tree_shake_beams_with_decoded(
    raw_beams: &[&[u8]],
    config: &TreeShakeConfig,
) -> Result<(TreeShakeReport, Vec<BeamModule>), CompileError> {
    tree_shake_beams_inner(raw_beams, config, true)
}

fn tree_shake_beams_inner(
    raw_beams: &[&[u8]],
    config: &TreeShakeConfig,
    keep_decoded: bool,
) -> Result<(TreeShakeReport, Vec<BeamModule>), CompileError> {
    let total = raw_beams.len();
    if total == 0 {
        return Ok((
            TreeShakeReport {
                total_modules: 0,
                kept_modules: 0,
                pruned_modules: 0,
                kept_indices: Vec::new(),
                pruned_names: Vec::new(),
                kept_funcs: Vec::new(),
                total_functions: 0,
                kept_functions: 0,
                pruned_functions: 0,
            },
            Vec::new(),
        ));
    }

    // Decode all input BEAMs in parallel into function-level indices.
    let decoded_results = par_map(raw_beams, |_, raw| extract_module_index(raw, keep_decoded));
    let mut modules = Vec::with_capacity(total);
    let mut decoded_beams: Vec<Option<BeamModule>> = if keep_decoded {
        Vec::with_capacity(total)
    } else {
        Vec::new()
    };
    for res in decoded_results {
        let (idx, beam) = res?;
        modules.push(idx);
        if keep_decoded {
            decoded_beams.push(beam);
        }
    }
    tree_shake_indexed(modules, decoded_beams, config, keep_decoded)
}

fn tree_shake_indexed(
    modules: Vec<ModuleIndex>,
    mut decoded_beams: Vec<Option<BeamModule>>,
    config: &TreeShakeConfig,
    keep_decoded: bool,
) -> Result<(TreeShakeReport, Vec<BeamModule>), CompileError> {
    let total = modules.len();

    // Map module name -> input indices (supports duplicate module entries deterministically).
    let mut name_to_indices: crate::FastMap<&str, Vec<usize>> =
        crate::FastMap::with_capacity_and_hasher(total, Default::default());
    for (idx, m) in modules.iter().enumerate() {
        name_to_indices.entry(m.name.as_str()).or_default().push(idx);
    }

    // Interprocedural fixed-point propagation of non-module storage-key arguments across
    // pure `defdelegate` tail-call trampolines (`M:F/A -> TM:TF/A`). Only include modules whose
    // name is unique in the input set so duplicate module inputs cannot shadow each other.
    let mut trampoline_map: crate::FastMap<(&str, &str, u32), (&str, &str, u32)> =
        Default::default();
    for m in &modules {
        if name_to_indices
            .get(m.name.as_str())
            .is_some_and(|indices| indices.len() == 1)
        {
            for ((f, a), (tm, tf, ta)) in &m.trampolines {
                trampoline_map.insert(
                    (m.name.as_str(), f.as_str(), *a),
                    (tm.as_str(), tf.as_str(), *ta),
                );
            }
        }
    }
    let mut non_module_args: crate::FastSet<(&str, &str, u32, usize)> = Default::default();
    for (&(m, f, a), &target) in &trampoline_map {
        // Follow trampoline chain (bounded to 8 hops to avoid cycles).
        let mut cur = target;
        let mut hops = 0;
        while hops < 8 {
            if let Some(&next) = trampoline_map.get(&cur) {
                cur = next;
                hops += 1;
            } else {
                break;
            }
        }
        for arg_idx in 0..(a as usize) {
            if is_sound_trampoline_non_module_bif_arg(cur.0, cur.1, cur.2, arg_idx) {
                non_module_args.insert((m, f, a, arg_idx));
            }
        }
    }

    #[derive(Clone, Copy)]
    enum WorkItem {
        ModuleAllExports(usize),
        /// Visit module metadata (`on_load`, exported `on_load/0`, record defaults, and
        /// `'$handle_undefined_function'/2` if present) without expanding all exports.
        ModuleVisitOnly(usize),
        Func {
            mod_idx: usize,
            func_idx: usize,
            tag_consumed: bool,
        },
    }

    let mut visited_mod = vec![false; total];
    let mut mod_header_queued = vec![false; total];
    let mut all_exports_queued = vec![false; total];
    let mut arity_queued: Vec<HashSet<u32>> = vec![HashSet::new(); total];
    let mut mod_fun_queued: Vec<HashSet<String>> = vec![HashSet::new(); total];
    let mut visited_func: Vec<Vec<bool>> = modules
        .iter()
        .map(|m| vec![false; m.functions.len()])
        .collect();
    let mut tags_escaped: Vec<Vec<bool>> = modules
        .iter()
        .map(|m| vec![false; m.functions.len()])
        .collect();
    let mut worklist: VecDeque<WorkItem> = VecDeque::new();
    // Native/built-in registered process names in `beamrt` (`crates/beamrt/src/stdio.rs:41`
    // registers `"user"`; `"standard_io"` and `"standard_error"` are standard OTP I/O aliases;
    // OTP boot additionally registers `"init"`, `"code_server"`, `"erts_code_purger"`).
    // Borrows `&str` from `modules` / static literals so the BFS allocates zero `String`s.
    let mut registered_names: crate::FastSet<&str> = ["user", "standard_io", "standard_error"]
        .into_iter()
        .collect();
    let mut dynamic_register = false;
    let mut pending_guarded_sends: crate::FastMap<&str, Vec<&str>> = Default::default();
    let mut reachable_atoms: crate::FastSet<&str> = Default::default();
    let mut started_apps: crate::FastSet<&str> = Default::default();
    let strict_keep_apps = !config.keep_apps.is_empty();
    let mut pending_cond_edges: crate::FastMap<&str, Vec<&ConditionalEdge>> = Default::default();
    let mut pending_app_specs: crate::FastMap<&str, Vec<&ConditionalEdge>> = Default::default();
    let mut atom_queue: VecDeque<&str> = VecDeque::new();
    let mut app_queue: VecDeque<&str> = VecDeque::new();
    for app in &config.keep_apps {
        let trimmed = app.trim();
        if !trimmed.is_empty() {
            if started_apps.insert(trimmed) {
                app_queue.push_back(trimmed);
            }
            if reachable_atoms.insert(trimmed) {
                atom_queue.push_back(trimmed);
            }
        }
    }
    for root in &config.roots {
        if reachable_atoms.insert(root.as_str()) {
            atom_queue.push_back(root.as_str());
        }
    }
    for (m, _, _) in &config.entry_mfas {
        if reachable_atoms.insert(m.as_str()) {
            atom_queue.push_back(m.as_str());
        }
    }

    let enqueue_module = |name: &str,
                          name_to_indices: &crate::FastMap<&str, Vec<usize>>,
                          all_exports_queued: &mut [bool],
                          worklist: &mut VecDeque<WorkItem>| {
        if let Some(indices) = name_to_indices.get(name) {
            for &idx in indices {
                if !all_exports_queued[idx] {
                    all_exports_queued[idx] = true;
                    worklist.push_back(WorkItem::ModuleAllExports(idx));
                }
            }
        }
    };

    let enqueue_mfa = |mod_name: &str,
                       fun_name: &str,
                       arity: u32,
                       modules: &[ModuleIndex],
                       name_to_indices: &crate::FastMap<&str, Vec<usize>>,
                       all_exports_queued: &mut [bool],
                       visited_func: &[Vec<bool>],
                       tags_escaped: &[Vec<bool>],
                       worklist: &mut VecDeque<WorkItem>| {
        if let Some(indices) = name_to_indices.get(mod_name) {
            for &idx in indices {
                let m = &modules[idx];
                if !m.has_functions {
                    if !all_exports_queued[idx] {
                        all_exports_queued[idx] = true;
                        worklist.push_back(WorkItem::ModuleAllExports(idx));
                    }
                } else if let Some(fi) = m.lookup_mfa(fun_name, arity) {
                    if !visited_func[idx][fi] || !tags_escaped[idx][fi] {
                        worklist.push_back(WorkItem::Func {
                            mod_idx: idx,
                            func_idx: fi,
                            tag_consumed: false,
                        });
                    }
                } else {
                    // Module exists in inputs, but the target `F/A` is not defined in its Code
                    // chunk (e.g. handled by `'$handle_undefined_function'/2` or BIF/NIF stub):
                    // still mark the module visited so `-on_load` / `on_load/0` / undefined-fun
                    // handler semantics are preserved.
                    worklist.push_back(WorkItem::ModuleVisitOnly(idx));
                }
            }
        }
    };

    // 1. Explicit module roots (`--keep-app` or module-level API callers).
    for root in &config.roots {
        enqueue_module(
            root.as_str(),
            &name_to_indices,
            &mut all_exports_queued,
            &mut worklist,
        );
    }

    // 1b. Explicit function-level entry MFAs (`--entry M:F/A` / standalone `main/0,1`).
    for (m, f, a) in &config.entry_mfas {
        enqueue_mfa(
            m.as_str(),
            f.as_str(),
            *a,
            &modules,
            &name_to_indices,
            &mut all_exports_queued,
            &visited_func,
            &tags_escaped,
            &mut worklist,
        );
    }

    // 2. Explicit `--keep-module` patterns (exact or trailing `*` wildcard).
    if !config.keep_patterns.is_empty() {
        for (idx, m) in modules.iter().enumerate() {
            if !all_exports_queued[idx]
                && config
                    .keep_patterns
                    .iter()
                    .any(|pat| matches_keep_pattern(&m.name, pat))
            {
                all_exports_queued[idx] = true;
                worklist.push_back(WorkItem::ModuleAllExports(idx));
            }
        }
    }

    // 3. OTP `.boot` script ETF atoms (`--keep-boot`).
    let mut boot_atoms_all: Vec<HashSet<String>> = Vec::with_capacity(config.boot_etf.len());
    for boot_raw in &config.boot_etf {
        boot_atoms_all.push(extract_boot_atoms(boot_raw)?);
    }
    for boot_atoms in &boot_atoms_all {
        for atom in boot_atoms {
            if started_apps.insert(atom.as_str()) {
                app_queue.push_back(atom.as_str());
            }
            if reachable_atoms.insert(atom.as_str()) {
                atom_queue.push_back(atom.as_str());
            }
            enqueue_module(
                atom.as_str(),
                &name_to_indices,
                &mut all_exports_queued,
                &mut worklist,
            );
        }
    }

    // 4. Implicit `beamrt` runtime hooks present in the input.
    //
    // Audit of every Rust -> Erlang call site in `crates/beamrt/src/**`:
    // - `exports.rs:1945-1956` (`boot_entry`): calls `prim_socket:on_load/0` and
    //   `prim_net:on_load/0` only if those modules are present (covered automatically by
    //   `mark_module_visited` enqueueing `exported_on_load`), then runs `prog.on_load`
    //   (covered by `mark_module_visited` enqueueing `m.on_load`), then `prog.desc.entry`.
    // - `exports.rs:1957-1973`: spawns `erts_code_purger:start/0` only when `prog.otp_boot`.
    // - `exports.rs:1080-1096`: OTP boot shim (`init:*`, `code:*`) only when `on_load::enabled()`.
    // - `exports.rs:1119-1134`: `resolve_unloaded_export` calls `error_handler:undefined_function/3`
    //   if loaded, otherwise falls back directly to `undef(p, m, f, arity)`.
    // - `stdio.rs:246-277`: calls user-supplied IO protocol MFA (already referenced by caller).
    // - `bif.rs:3822,3849-3850`: `erts_trace_cleaner` / `erts_literal_area_collector` BIFs are
    //   `closed_world_bifs::notsup` (never spawned in standalone mode).
    if config.include_runtime_hooks {
        let otp_boot = !config.boot_etf.is_empty()
            || config
                .roots
                .iter()
                .any(|r| r == "init" || r == "erl_init")
            || config
                .entry_mfas
                .iter()
                .any(|(m, _, _)| m == "init" || m == "erl_init");
        let standalone_narrow_entry = !otp_boot
            && config.roots.is_empty()
            && config.keep_patterns.is_empty()
            && config.boot_etf.is_empty()
            && !config.entry_mfas.is_empty();
        if otp_boot {
            for &rn in &["init", "code_server", "erts_code_purger"] {
                registered_names.insert(rn);
            }
            for &hook in CORE_RUNTIME_HOOKS {
                enqueue_module(hook, &name_to_indices, &mut all_exports_queued, &mut worklist);
            }
            for &hook in OTP_BOOT_HOOKS {
                enqueue_module(hook, &name_to_indices, &mut all_exports_queued, &mut worklist);
            }
        } else if !standalone_narrow_entry {
            // Backward-compatible module-level API, `--keep-app` (`roots`), or `--keep-module`.
            for &hook in CORE_RUNTIME_HOOKS {
                enqueue_module(hook, &name_to_indices, &mut all_exports_queued, &mut worklist);
            }
        } else {
            // Pure standalone executable with explicit `--entry M:F/A` and no `--keep-app`/
            // `--keep-module`/`--keep-boot`: seed only `prim_eval:'receive'/2`; any actually-called
            // helper in `erlang.beam` / `erts_internal.beam` is pulled in via direct `call_ext`.
            enqueue_mfa(
                "prim_eval",
                "receive",
                2,
                &modules,
                &name_to_indices,
                &mut all_exports_queued,
                &visited_func,
                &tags_escaped,
                &mut worklist,
            );
        }
    }

    // 5. Function-level BFS transitive closure.
    let mark_module_visited = |mod_idx: usize,
                               modules: &[ModuleIndex],
                               name_to_indices: &crate::FastMap<&str, Vec<usize>>,
                               visited_mod: &mut [bool],
                               mod_header_queued: &mut [bool],
                               all_exports_queued: &mut [bool],
                               visited_func: &[Vec<bool>],
                               tags_escaped: &[Vec<bool>],
                               worklist: &mut VecDeque<WorkItem>| {
        visited_mod[mod_idx] = true;
        if mod_header_queued[mod_idx] {
            return;
        }
        mod_header_queued[mod_idx] = true;
        let m = &modules[mod_idx];
        if let Some(ol_fi) = m.on_load {
            worklist.push_back(WorkItem::Func {
                mod_idx,
                func_idx: ol_fi,
                tag_consumed: false,
            });
        }
        if let Some(eol_fi) = m.exported_on_load {
            if Some(eol_fi) != m.on_load {
                worklist.push_back(WorkItem::Func {
                    mod_idx,
                    func_idx: eol_fi,
                    tag_consumed: false,
                });
            }
        }
        for (em, ef, ea) in &m.record_default_exports {
            enqueue_mfa(
                em.as_str(),
                ef.as_str(),
                *ea,
                modules,
                name_to_indices,
                all_exports_queued,
                visited_func,
                tags_escaped,
                worklist,
            );
        }
        for atom in &m.record_default_atoms {
            enqueue_module(atom.as_str(), name_to_indices, all_exports_queued, worklist);
        }
    };

    while let Some(item) = worklist.pop_front() {
        match item {
            WorkItem::ModuleVisitOnly(mod_idx) => {
                mark_module_visited(
                    mod_idx,
                    &modules,
                    &name_to_indices,
                    &mut visited_mod,
                    &mut mod_header_queued,
                    &mut all_exports_queued,
                    &visited_func,
                    &tags_escaped,
                    &mut worklist,
                );
                if reachable_atoms.insert(modules[mod_idx].name.as_str()) {
                    atom_queue.push_back(modules[mod_idx].name.as_str());
                }
                if let Some(uh_fi) = modules[mod_idx].lookup_mfa("$handle_undefined_function", 2) {
                    if !visited_func[mod_idx][uh_fi] || !tags_escaped[mod_idx][uh_fi] {
                        worklist.push_back(WorkItem::Func {
                            mod_idx,
                            func_idx: uh_fi,
                            tag_consumed: false,
                        });
                    }
                }
            }
            WorkItem::ModuleAllExports(mod_idx) => {
                if modules[mod_idx].name == "erlang" && !dynamic_register {
                    dynamic_register = true;
                    for (_, deferred) in pending_guarded_sends.drain() {
                        for a in deferred {
                            if reachable_atoms.insert(a) {
                                atom_queue.push_back(a);
                            }
                            enqueue_module(
                                a,
                                &name_to_indices,
                                &mut all_exports_queued,
                                &mut worklist,
                            );
                        }
                    }
                }
                if reachable_atoms.insert(modules[mod_idx].name.as_str()) {
                    atom_queue.push_back(modules[mod_idx].name.as_str());
                }
                mark_module_visited(
                    mod_idx,
                    &modules,
                    &name_to_indices,
                    &mut visited_mod,
                    &mut mod_header_queued,
                    &mut all_exports_queued,
                    &visited_func,
                    &tags_escaped,
                    &mut worklist,
                );
                let m = &modules[mod_idx];
                if !m.has_functions {
                    for atom in &m.fallback_atoms {
                        if reachable_atoms.insert(atom.as_str()) {
                            atom_queue.push_back(atom.as_str());
                        }
                        enqueue_module(
                            atom.as_str(),
                            &name_to_indices,
                            &mut all_exports_queued,
                            &mut worklist,
                        );
                    }
                } else {
                    for &(fi, _, _) in &m.exports {
                        if !visited_func[mod_idx][fi] || !tags_escaped[mod_idx][fi] {
                            worklist.push_back(WorkItem::Func {
                                mod_idx,
                                func_idx: fi,
                                tag_consumed: false,
                            });
                        }
                    }
                }
            }
            WorkItem::Func {
                mod_idx,
                func_idx,
                tag_consumed,
            } => {
                mark_module_visited(
                    mod_idx,
                    &modules,
                    &name_to_indices,
                    &mut visited_mod,
                    &mut mod_header_queued,
                    &mut all_exports_queued,
                    &visited_func,
                    &tags_escaped,
                    &mut worklist,
                );
                if reachable_atoms.insert(modules[mod_idx].name.as_str()) {
                    atom_queue.push_back(modules[mod_idx].name.as_str());
                }
                let f = &modules[mod_idx].functions[func_idx];
                if !tag_consumed && !tags_escaped[mod_idx][func_idx] {
                    tags_escaped[mod_idx][func_idx] = true;
                    for tag in &f.returned_tags {
                        if reachable_atoms.insert(tag.as_str()) {
                            atom_queue.push_back(tag.as_str());
                        }
                        enqueue_module(
                            tag.as_str(),
                            &name_to_indices,
                            &mut all_exports_queued,
                            &mut worklist,
                        );
                    }
                }
                if visited_func[mod_idx][func_idx] {
                    continue;
                }
                visited_func[mod_idx][func_idx] = true;
                for &(callee_fi, callee_consumed) in &f.local_calls {
                    if !visited_func[mod_idx][callee_fi]
                        || (!callee_consumed && !tags_escaped[mod_idx][callee_fi])
                    {
                        worklist.push_back(WorkItem::Func {
                            mod_idx,
                            func_idx: callee_fi,
                            tag_consumed: callee_consumed,
                        });
                    }
                }
                for (em, ef, ea) in &f.ext_calls {
                    enqueue_mfa(
                        em.as_str(),
                        ef.as_str(),
                        *ea,
                        &modules,
                        &name_to_indices,
                        &mut all_exports_queued,
                        &visited_func,
                        &tags_escaped,
                        &mut worklist,
                    );
                }
                for (am, arity) in &f.arity_calls {
                    if am == "erlang" && *arity == 2 && !dynamic_register {
                        dynamic_register = true;
                        for (_, deferred) in pending_guarded_sends.drain() {
                            for a in deferred {
                                enqueue_module(
                                    a,
                                    &name_to_indices,
                                    &mut all_exports_queued,
                                    &mut worklist,
                                );
                            }
                        }
                    }
                    if let Some(indices) = name_to_indices.get(am.as_str()) {
                        for &idx in indices {
                            let tm = &modules[idx];
                            if !tm.has_functions {
                                if !all_exports_queued[idx] {
                                    all_exports_queued[idx] = true;
                                    worklist.push_back(WorkItem::ModuleAllExports(idx));
                                }
                            } else if !all_exports_queued[idx] && arity_queued[idx].insert(*arity) {
                                mark_module_visited(
                                    idx,
                                    &modules,
                                    &name_to_indices,
                                    &mut visited_mod,
                                    &mut mod_header_queued,
                                    &mut all_exports_queued,
                                    &visited_func,
                                    &tags_escaped,
                                    &mut worklist,
                                );
                                for &(fi, _, ea) in &tm.exports {
                                    if ea == *arity
                                        && (!visited_func[idx][fi] || !tags_escaped[idx][fi])
                                    {
                                        worklist.push_back(WorkItem::Func {
                                            mod_idx: idx,
                                            func_idx: fi,
                                            tag_consumed: false,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
                for (am, af) in &f.mod_fun_calls {
                    if am == "erlang" && af == "register" && !dynamic_register {
                        dynamic_register = true;
                        for (_, deferred) in pending_guarded_sends.drain() {
                            for a in deferred {
                                enqueue_module(
                                    a,
                                    &name_to_indices,
                                    &mut all_exports_queued,
                                    &mut worklist,
                                );
                            }
                        }
                    }
                    if let Some(indices) = name_to_indices.get(am.as_str()) {
                        for &idx in indices {
                            let tm = &modules[idx];
                            if !tm.has_functions {
                                if !all_exports_queued[idx] {
                                    all_exports_queued[idx] = true;
                                    worklist.push_back(WorkItem::ModuleAllExports(idx));
                                }
                            } else if !all_exports_queued[idx]
                                && mod_fun_queued[idx].insert(af.clone())
                            {
                                mark_module_visited(
                                    idx,
                                    &modules,
                                    &name_to_indices,
                                    &mut visited_mod,
                                    &mut mod_header_queued,
                                    &mut all_exports_queued,
                                    &visited_func,
                                    &tags_escaped,
                                    &mut worklist,
                                );
                                for (fi, ef, _) in &tm.exports {
                                    if ef == af
                                        && (!visited_func[idx][*fi] || !tags_escaped[idx][*fi])
                                    {
                                        worklist.push_back(WorkItem::Func {
                                            mod_idx: idx,
                                            func_idx: *fi,
                                            tag_consumed: false,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
                if f.has_dynamic_register && !dynamic_register {
                    dynamic_register = true;
                    for (_, deferred) in pending_guarded_sends.drain() {
                        for a in deferred {
                            enqueue_module(
                                a,
                                &name_to_indices,
                                &mut all_exports_queued,
                                &mut worklist,
                            );
                        }
                    }
                }
                if !dynamic_register {
                    for rn in &f.registered_names {
                        if registered_names.insert(rn.as_str()) {
                            if let Some(deferred) = pending_guarded_sends.remove(rn.as_str()) {
                                for a in deferred {
                                    enqueue_module(
                                        a,
                                        &name_to_indices,
                                        &mut all_exports_queued,
                                        &mut worklist,
                                    );
                                }
                            }
                        }
                    }
                    for atom in &f.value_atoms {
                        if reachable_atoms.insert(atom.as_str()) {
                            atom_queue.push_back(atom.as_str());
                        }
                        if registered_names.insert(atom.as_str()) {
                            if let Some(deferred) = pending_guarded_sends.remove(atom.as_str()) {
                                for a in deferred {
                                    if reachable_atoms.insert(a) {
                                        atom_queue.push_back(a);
                                    }
                                    enqueue_module(
                                        a,
                                        &name_to_indices,
                                        &mut all_exports_queued,
                                        &mut worklist,
                                    );
                                }
                            }
                        }
                        enqueue_module(
                            atom.as_str(),
                            &name_to_indices,
                            &mut all_exports_queued,
                            &mut worklist,
                        );
                    }
                } else {
                    for atom in &f.value_atoms {
                        if reachable_atoms.insert(atom.as_str()) {
                            atom_queue.push_back(atom.as_str());
                        }
                        enqueue_module(
                            atom.as_str(),
                            &name_to_indices,
                            &mut all_exports_queued,
                            &mut worklist,
                        );
                    }
                }
                for ((cm, cf, ca, arg_idx), atoms) in &f.call_arg_atoms {
                    if is_non_module_bif_arg(cm.as_str(), cf.as_str(), *ca, *arg_idx)
                        || non_module_args.contains(&(cm.as_str(), cf.as_str(), *ca, *arg_idx))
                    {
                        continue;
                    }
                    for atom in atoms {
                        if reachable_atoms.insert(atom.as_str()) {
                            atom_queue.push_back(atom.as_str());
                        }
                        if !dynamic_register && registered_names.insert(atom.as_str()) {
                            if let Some(deferred) = pending_guarded_sends.remove(atom.as_str()) {
                                for a in deferred {
                                    if reachable_atoms.insert(a) {
                                        atom_queue.push_back(a);
                                    }
                                    enqueue_module(
                                        a,
                                        &name_to_indices,
                                        &mut all_exports_queued,
                                        &mut worklist,
                                    );
                                }
                            }
                        }
                        enqueue_module(
                            atom.as_str(),
                            &name_to_indices,
                            &mut all_exports_queued,
                            &mut worklist,
                        );
                    }
                }
                for (reg_target, atoms) in &f.guarded_sends {
                    if dynamic_register || registered_names.contains(reg_target.as_str()) {
                        for a in atoms {
                            if reachable_atoms.insert(a.as_str()) {
                                atom_queue.push_back(a.as_str());
                            }
                            enqueue_module(
                                a.as_str(),
                                &name_to_indices,
                                &mut all_exports_queued,
                                &mut worklist,
                            );
                        }
                    } else {
                        pending_guarded_sends
                            .entry(reg_target.as_str())
                            .or_default()
                            .extend(atoms.iter().map(String::as_str));
                    }
                }
                for app in &f.started_app_calls {
                    if started_apps.insert(app.as_str()) {
                        app_queue.push_back(app.as_str());
                    }
                }
                for ce in &f.conditional_edges {
                    let active = match ce.kind {
                        ConditionalEdgeKind::AppSpec if strict_keep_apps => {
                            started_apps.contains(ce.guard_atom.as_str())
                        }
                        ConditionalEdgeKind::AppSpec => true,
                        ConditionalEdgeKind::ProtocolStruct => {
                            reachable_atoms.contains(ce.guard_atom.as_str())
                        }
                    };
                    if active {
                        if ce.kind == ConditionalEdgeKind::AppSpec && !strict_keep_apps {
                            if reachable_atoms.insert(ce.guard_atom.as_str()) {
                                atom_queue.push_back(ce.guard_atom.as_str());
                            }
                            enqueue_module(
                                ce.guard_atom.as_str(),
                                &name_to_indices,
                                &mut all_exports_queued,
                                &mut worklist,
                            );
                        }
                        for a in &ce.atoms {
                            if ce.kind == ConditionalEdgeKind::AppSpec && started_apps.insert(a.as_str()) {
                                app_queue.push_back(a.as_str());
                            }
                            if reachable_atoms.insert(a.as_str()) {
                                atom_queue.push_back(a.as_str());
                            }
                            enqueue_module(
                                a.as_str(),
                                &name_to_indices,
                                &mut all_exports_queued,
                                &mut worklist,
                            );
                        }
                        for (em, ef, ea) in &ce.exports {
                            if reachable_atoms.insert(em.as_str()) {
                                atom_queue.push_back(em.as_str());
                            }
                            enqueue_mfa(
                                em.as_str(),
                                ef.as_str(),
                                *ea,
                                &modules,
                                &name_to_indices,
                                &mut all_exports_queued,
                                &visited_func,
                                &tags_escaped,
                                &mut worklist,
                            );
                        }
                    } else if ce.kind == ConditionalEdgeKind::AppSpec && strict_keep_apps {
                        pending_app_specs
                            .entry(ce.guard_atom.as_str())
                            .or_default()
                            .push(ce);
                    } else {
                        pending_cond_edges
                            .entry(ce.guard_atom.as_str())
                            .or_default()
                            .push(ce);
                    }
                }
            }
        }
        while let Some(act_app) = app_queue.pop_front() {
            if let Some(edges) = pending_app_specs.remove(act_app) {
                for ce in edges {
                    for a in &ce.atoms {
                        if started_apps.insert(a.as_str()) {
                            app_queue.push_back(a.as_str());
                        }
                        if reachable_atoms.insert(a.as_str()) {
                            atom_queue.push_back(a.as_str());
                        }
                        enqueue_module(
                            a.as_str(),
                            &name_to_indices,
                            &mut all_exports_queued,
                            &mut worklist,
                        );
                    }
                    for (em, ef, ea) in &ce.exports {
                        if reachable_atoms.insert(em.as_str()) {
                            atom_queue.push_back(em.as_str());
                        }
                        enqueue_mfa(
                            em.as_str(),
                            ef.as_str(),
                            *ea,
                            &modules,
                            &name_to_indices,
                            &mut all_exports_queued,
                            &visited_func,
                            &tags_escaped,
                            &mut worklist,
                        );
                    }
                }
            }
        }
        while let Some(act_atom) = atom_queue.pop_front() {
            if let Some(edges) = pending_cond_edges.remove(act_atom) {
                for ce in edges {
                    for a in &ce.atoms {
                        if ce.kind == ConditionalEdgeKind::AppSpec && started_apps.insert(a.as_str()) {
                            app_queue.push_back(a.as_str());
                        }
                        if reachable_atoms.insert(a.as_str()) {
                            atom_queue.push_back(a.as_str());
                        }
                        enqueue_module(
                            a.as_str(),
                            &name_to_indices,
                            &mut all_exports_queued,
                            &mut worklist,
                        );
                    }
                    for (em, ef, ea) in &ce.exports {
                        if reachable_atoms.insert(em.as_str()) {
                            atom_queue.push_back(em.as_str());
                        }
                        enqueue_mfa(
                            em.as_str(),
                            ef.as_str(),
                            *ea,
                            &modules,
                            &name_to_indices,
                            &mut all_exports_queued,
                            &visited_func,
                            &tags_escaped,
                            &mut worklist,
                        );
                    }
                }
            }
        }
    }

    // 6. Collect kept indices, function-level masks, and pruned names in original input order.
    let mut kept_indices = Vec::with_capacity(total);
    let mut kept_funcs = Vec::with_capacity(total);
    let mut pruned_names = Vec::new();
    let mut total_functions = 0usize;
    let mut kept_functions = 0usize;
    let mut pruned_functions = 0usize;
    for (idx, m) in modules.iter().enumerate() {
        if visited_mod[idx] {
            kept_indices.push(idx);
            let nf = m.functions.len();
            total_functions += nf;
            if !m.has_functions || all_exports_queued[idx] || nf == 0 {
                kept_functions += nf;
                kept_funcs.push(None);
            } else {
                let mut mask = visited_func[idx].clone();
                // Always retain `module_info/0,1` so `erlang:module_loaded/1` and
                // reflection keep working for every kept module.
                for arity in [0u32, 1u32] {
                    if let Some(fi) = m.lookup_mfa("module_info", arity) {
                        if fi < mask.len() {
                            mask[fi] = true;
                        }
                    }
                }
                let live_cnt = mask.iter().filter(|&&b| b).count();
                if live_cnt >= nf {
                    kept_functions += nf;
                    kept_funcs.push(None);
                } else {
                    kept_functions += live_cnt;
                    pruned_functions += nf - live_cnt;
                    kept_funcs.push(Some(mask));
                }
            }
        } else {
            pruned_names.push(m.name.clone());
        }
    }

    let kept_beams = if keep_decoded {
        let mut kept = Vec::with_capacity(kept_indices.len());
        for &idx in &kept_indices {
            if let Some(b) = decoded_beams[idx].take() {
                kept.push(b);
            }
        }
        crate::drop_in_background(decoded_beams);
        kept
    } else {
        Vec::new()
    };
    drop(registered_names);
    drop(pending_guarded_sends);
    drop(name_to_indices);
    crate::drop_in_background(modules);

    Ok((
        TreeShakeReport {
            total_modules: total,
            kept_modules: kept_indices.len(),
            pruned_modules: pruned_names.len(),
            kept_indices,
            pruned_names,
            kept_funcs,
            total_functions,
            kept_functions,
            pruned_functions,
        },
        kept_beams,
    ))
}

/// Prune unreachable functions from a decoded [`BeamModule`] using the per-function
/// reachability mask produced by [`tree_shake_beams`].
///
/// Preserves `module_info/0,1`, `-nifs`, `-on_load`, at least one representative function
/// (for loaded-module inventory), and the transitive local call/`FunT` closure of every kept
/// function. Remaps `OP_MAKE_FUN3` indices into the compacted `m.funs` table.
/// Returns the number of pruned functions (0 if nothing was removed or on any structural mismatch).
pub fn prune_beam_module_functions(m: &mut BeamModule, kept: &[bool]) -> usize {
    // Locate each function's `(start_label_idx, func_info_idx)` using the exact same boundary
    // rule as `beamc_core::ssa::program::scan_functions`.
    let mut funcs: Vec<(usize, usize)> = Vec::new();
    let mut i = 0usize;
    while i < m.code.len() {
        if m.code[i].opcode == opcodes::OP_FUNC_INFO {
            let mut j = i;
            let mut start = usize::MAX;
            while j > 0 && start == usize::MAX {
                j -= 1;
                let op = m.code[j].opcode;
                if op == opcodes::OP_LABEL {
                    start = j;
                } else if op != opcodes::OP_LINE
                    && op != opcodes::OP_EXECUTABLE_LINE
                    && op != opcodes::OP_DEBUG_LINE
                {
                    j = 0;
                }
            }
            if start == usize::MAX {
                return 0;
            }
            funcs.push((start, i));
        }
        i += 1;
    }

    if funcs.is_empty() || funcs.len() != kept.len() {
        return 0;
    }
    let Some(last_instr) = m.code.last() else {
        return 0;
    };
    if last_instr.opcode != opcodes::OP_INT_CODE_END {
        return 0;
    }

    let nf = funcs.len();
    let mut ends: Vec<usize> = Vec::with_capacity(nf);
    let mut entry_labels: Vec<u32> = Vec::with_capacity(nf);
    let mut label_to_func: HashMap<u32, usize> = HashMap::with_capacity(nf * 2);
    for fi in 0..nf {
        let (start, info_idx) = funcs[fi];
        let end = if fi + 1 < nf {
            funcs[fi + 1].0
        } else {
            m.code.len() - 1
        };
        ends.push(end);
        let entry_label = match m.code.get(info_idx + 1) {
            Some(ins) if ins.opcode == opcodes::OP_LABEL => match ins.args.first() {
                Some(BeamArg::Unsigned(l)) => *l as u32,
                _ => return 0,
            },
            _ => return 0,
        };
        entry_labels.push(entry_label);
        label_to_func.insert(entry_label, fi);
        if let Some(BeamArg::Unsigned(l)) = m.code[start].args.first() {
            label_to_func.insert(*l as u32, fi);
        }
    }

    // Seed keep mask from treeshake reachability + module_info/0,1 + nifs + on_load.
    let mut keep = kept.to_vec();
    for fi in 0..nf {
        let (_, info_idx) = funcs[fi];
        let (fun_atom, arity) = match (m.code[info_idx].args.get(1), m.code[info_idx].args.get(2)) {
            (Some(BeamArg::Atom(a)), Some(BeamArg::Unsigned(ar))) => (*a, *ar as u32),
            _ => continue,
        };
        if let Some(name) = m.atoms.get(fun_atom as usize) {
            if name == "module_info" && arity <= 1 {
                keep[fi] = true;
            }
        }
        if m.on_load == Some((fun_atom, arity)) || m.nifs.contains(&(fun_atom, arity)) {
            keep[fi] = true;
        }
    }
    if !keep.iter().any(|&b| b) {
        keep[0] = true;
    }

    // Belt-and-suspenders local closure over kept functions so no local call or FunT edge can dangle.
    let mut work: Vec<usize> = (0..nf).filter(|&fi| keep[fi]).collect();
    while let Some(fi) = work.pop() {
        let (start, _) = funcs[fi];
        let end = ends[fi];
        for instr in &m.code[start..end] {
            match instr.opcode {
                opcodes::OP_CALL | opcodes::OP_CALL_ONLY | opcodes::OP_CALL_LAST => {
                    if let Some(BeamArg::Label(l)) = instr.args.get(1) {
                        if let Some(&callee) = label_to_func.get(l) {
                            if !keep[callee] {
                                keep[callee] = true;
                                work.push(callee);
                            }
                        }
                    }
                }
                opcodes::OP_MAKE_FUN3 => {
                    if let Some(BeamArg::Unsigned(fun_idx)) = instr.args.first() {
                        if let Some(fe) = m.funs.get(*fun_idx as usize) {
                            if let Some(&callee) = label_to_func.get(&fe.label) {
                                if !keep[callee] {
                                    keep[callee] = true;
                                    work.push(callee);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let kept_count = keep.iter().filter(|&&b| b).count();
    if kept_count >= nf {
        return 0;
    }

    let mut kept_entry_labels: HashSet<u32> = HashSet::with_capacity(kept_count);
    for fi in 0..nf {
        if keep[fi] {
            kept_entry_labels.insert(entry_labels[fi]);
        }
    }

    // Compact FunT and build remap table for OP_MAKE_FUN3.
    let mut new_funs = Vec::with_capacity(m.funs.len());
    let mut fun_remap: Vec<Option<u32>> = vec![None; m.funs.len()];
    for (old_i, fe) in m.funs.iter().enumerate() {
        if kept_entry_labels.contains(&fe.label) {
            fun_remap[old_i] = Some(new_funs.len() as u32);
            new_funs.push(*fe);
        }
    }

    // Rebuild m.code with only kept functions and remapped OP_MAKE_FUN3 indices.
    let mut new_code: Vec<BeamInstr> = Vec::with_capacity(m.code.len());
    for fi in 0..nf {
        if !keep[fi] {
            continue;
        }
        let (start, _) = funcs[fi];
        let end = ends[fi];
        for instr in &m.code[start..end] {
            if instr.opcode == opcodes::OP_MAKE_FUN3 {
                if let Some(BeamArg::Unsigned(old_idx)) = instr.args.first() {
                    let Some(Some(new_idx)) = fun_remap.get(*old_idx as usize) else {
                        return 0;
                    };
                    let mut cloned = instr.clone();
                    cloned.args[0] = BeamArg::Unsigned(u64::from(*new_idx));
                    new_code.push(cloned);
                    continue;
                }
            }
            new_code.push(instr.clone());
        }
    }
    new_code.push(last_instr.clone());

    m.code = new_code;
    m.funs = new_funs;
    m.exports.retain(|e| kept_entry_labels.contains(&e.label));
    m.locals.retain(|l| kept_entry_labels.contains(&l.label));
    m.function_count = kept_count as u32;
    nf - kept_count
}

#[cfg(test)]
mod tests {
    use super::*;
    use flate2::write::ZlibEncoder;
    use flate2::Compression;
    use std::io::Write;

    /// Build a minimal valid IFF BEAM binary containing `AtU8`, `Code`, `StrT`, `ImpT`,
    /// `ExpT`, and optional `LitT` / `Attr` chunks.
    fn make_beam(
        name: &str,
        extra_atoms: &[&str],
        literals_etf: &[Vec<u8>],
        attr_etf: Option<&[u8]>,
    ) -> Vec<u8> {
        let mut chunks: Vec<(&[u8; 4], Vec<u8>)> = Vec::new();

        // AtU8: count (u32 be) + [len (u8), utf8 bytes]...
        let mut atoms = Vec::with_capacity(1 + extra_atoms.len());
        atoms.push(name);
        for &a in extra_atoms {
            if a != name {
                atoms.push(a);
            }
        }
        let mut atu8 = Vec::new();
        atu8.extend_from_slice(&(atoms.len() as u32).to_be_bytes());
        for a in &atoms {
            atu8.push(a.len() as u8);
            atu8.extend_from_slice(a.as_bytes());
        }
        chunks.push((b"AtU8", atu8));

        // Minimal Code chunk: sub_size=16, version=0, max_op=1, label_count=1, fun_count=0,
        // code=[int_code_end(3)]
        let mut code = Vec::new();
        code.extend_from_slice(&16u32.to_be_bytes());
        code.extend_from_slice(&0u32.to_be_bytes());
        code.extend_from_slice(&3u32.to_be_bytes());
        code.extend_from_slice(&1u32.to_be_bytes());
        code.extend_from_slice(&0u32.to_be_bytes());
        code.push(3u8); // int_code_end
        chunks.push((b"Code", code));

        // Empty StrT, ImpT, ExpT
        chunks.push((b"StrT", Vec::new()));
        chunks.push((b"ImpT", 0u32.to_be_bytes().to_vec()));
        chunks.push((b"ExpT", 0u32.to_be_bytes().to_vec()));

        // Optional LitT: u32_be uncompressed_len + zlib(count: u32_be, [len: u32_be, etf]...)
        if !literals_etf.is_empty() {
            let mut plain = Vec::new();
            plain.extend_from_slice(&(literals_etf.len() as u32).to_be_bytes());
            for lit in literals_etf {
                plain.extend_from_slice(&(lit.len() as u32).to_be_bytes());
                plain.extend_from_slice(lit);
            }
            let mut enc = ZlibEncoder::new(Vec::new(), Compression::default());
            enc.write_all(&plain).unwrap();
            let compressed = enc.finish().unwrap();
            let mut litt = Vec::new();
            litt.extend_from_slice(&(plain.len() as u32).to_be_bytes());
            litt.extend_from_slice(&compressed);
            chunks.push((b"LitT", litt));
        }

        // Optional Attr chunk
        if let Some(attr) = attr_etf {
            chunks.push((b"Attr", attr.to_vec()));
        }

        // Assemble FOR1 <len> BEAM <chunks...>
        let mut body = b"BEAM".to_vec();
        for (tag, data) in chunks {
            body.extend_from_slice(tag);
            body.extend_from_slice(&(data.len() as u32).to_be_bytes());
            body.extend_from_slice(&data);
            while !body.len().is_multiple_of(4) {
                body.push(0);
            }
        }
        let mut out = b"FOR1".to_vec();
        out.extend_from_slice(&(body.len() as u32).to_be_bytes());
        out.extend_from_slice(&body);
        out
    }

    /// Encode a small UTF-8 atom term in ETF: `131, 119, len, bytes...`
    fn etf_atom(s: &str) -> Vec<u8> {
        let mut v = vec![131, 119, s.len() as u8];
        v.extend_from_slice(s.as_bytes());
        v
    }

    /// Encode a small tuple of UTF-8 atoms in ETF: `131, 104, arity, [119, len, bytes]...`
    fn etf_atom_tuple(atoms: &[&str]) -> Vec<u8> {
        let mut v = vec![131, 104, atoms.len() as u8];
        for a in atoms {
            v.push(119);
            v.push(a.len() as u8);
            v.extend_from_slice(a.as_bytes());
        }
        v
    }

    /// Encode a minimal OTP `Attr` proplist `[{Key, [Val]}]` in ETF.
    fn etf_attr_entry(key: &str, val: &str) -> Vec<u8> {
        let mut v = vec![131, 108, 0, 0, 0, 1]; // list of 1 element
        v.extend_from_slice(&[104, 2]); // 2-tuple {Key, [Val]}
        v.push(119);
        v.push(key.len() as u8);
        v.extend_from_slice(key.as_bytes());
        v.extend_from_slice(&[108, 0, 0, 0, 1]); // list of 1 element [Val]
        v.push(119);
        v.push(val.len() as u8);
        v.extend_from_slice(val.as_bytes());
        v.push(106); // nil tail of [Val]
        v.push(106); // nil tail of proplist
        v
    }

    #[test]
    fn transitive_reachability_via_atoms_literals_and_attrs() {
        // entry -> dep_a (via AtU8) -> dep_b (via LitT tuple) -> dep_c (via Attr)
        // dead_1 -> dead_2 (unreachable island)
        let b_entry = make_beam("entry", &["dep_a"], &[], None);
        let b_dep_a = make_beam("dep_a", &[], &[etf_atom_tuple(&["mfa", "dep_b", "run"])], None);
        let b_dep_b = make_beam("dep_b", &[], &[], Some(&etf_attr_entry("behaviour", "dep_c")));
        let b_dep_c = make_beam("dep_c", &[], &[], None);
        let b_dead1 = make_beam("dead_1", &["dead_2"], &[], None);
        let b_dead2 = make_beam("dead_2", &["dead_1"], &[], None);

        let inputs: Vec<&[u8]> = vec![
            &b_dead1, &b_entry, &b_dep_c, &b_dead2, &b_dep_a, &b_dep_b,
        ];
        let cfg = TreeShakeConfig {
            roots: vec!["entry".into()],
            include_runtime_hooks: false,
            ..Default::default()
        };
        let rep = tree_shake_beams(&inputs, &cfg).unwrap();
        assert_eq!(rep.total_modules, 6);
        assert_eq!(rep.kept_modules, 4);
        assert_eq!(rep.pruned_modules, 2);
        // Preserves original input order!
        assert_eq!(rep.kept_indices, vec![1, 2, 4, 5]);
        assert_eq!(rep.pruned_names, vec!["dead_1", "dead_2"]);
    }

    #[test]
    fn keep_module_wildcards_and_boot_etf() {
        let b_main = make_beam("app_main", &[], &[], None);
        let b_p1 = make_beam("rabbit_auth", &["rabbit_util"], &[], None);
        let b_p2 = make_beam("rabbit_util", &[], &[], None);
        let b_booted = make_beam("booted_mod", &["booted_dep"], &[], None);
        let b_booted_dep = make_beam("booted_dep", &[], &[], None);
        let b_unused = make_beam("wx_gui", &[], &[], None);

        // Build a compressed (tag 80) .boot ETF referencing `booted_mod`.
        let boot_plain = etf_atom_tuple(&["script", "booted_mod"]);
        let mut enc = ZlibEncoder::new(Vec::new(), Compression::default());
        enc.write_all(&boot_plain[1..]).unwrap();
        let comp = enc.finish().unwrap();
        let mut boot_comp = vec![131, 80];
        boot_comp.extend_from_slice(&((boot_plain.len() - 1) as u32).to_be_bytes());
        boot_comp.extend_from_slice(&comp);

        let inputs: Vec<&[u8]> = vec![
            &b_main,
            &b_p1,
            &b_p2,
            &b_booted,
            &b_booted_dep,
            &b_unused,
        ];
        let cfg = TreeShakeConfig {
            roots: vec!["app_main".into()],
            keep_patterns: vec!["rabbit_a*".into()],
            boot_etf: vec![boot_comp],
            include_runtime_hooks: false,
            ..Default::default()
        };
        let rep = tree_shake_beams(&inputs, &cfg).unwrap();
        assert_eq!(rep.kept_indices, vec![0, 1, 2, 3, 4]);
        assert_eq!(rep.pruned_names, vec!["wx_gui"]);
    }

    #[test]
    fn runtime_hooks_kept_selectively() {
        let b_app = make_beam("my_app", &[], &[], None);
        let b_erlang = make_beam("erlang", &[], &[], None);
        let b_err = make_beam("error_handler", &[], &[], None);
        let b_init = make_beam("init", &[], &[], None);
        let b_prim_inet = make_beam("prim_inet", &[], &[], None);
        let b_dead = make_beam("unused_mod", &[], &[], None);

        let inputs: Vec<&[u8]> = vec![&b_app, &b_erlang, &b_err, &b_init, &b_prim_inet, &b_dead];

        // Non-OTP standalone entry: keeps core hooks (`erlang`, `error_handler`),
        // does NOT pull in `init` or `prim_inet`.
        let cfg = TreeShakeConfig {
            roots: vec!["my_app".into()],
            include_runtime_hooks: true,
            ..Default::default()
        };
        let rep = tree_shake_beams(&inputs, &cfg).unwrap();
        assert_eq!(rep.kept_indices, vec![0, 1, 2]);
        assert_eq!(rep.pruned_names, vec!["init", "prim_inet", "unused_mod"]);

        // OTP boot entry (`init`): keeps OTP boot hooks (`prim_inet`, etc.) too.
        let cfg_boot = TreeShakeConfig {
            roots: vec!["init".into()],
            include_runtime_hooks: true,
            ..Default::default()
        };
        let rep_boot = tree_shake_beams(&inputs, &cfg_boot).unwrap();
        assert_eq!(rep_boot.kept_indices, vec![1, 2, 3, 4]);
        assert_eq!(rep_boot.pruned_names, vec!["my_app", "unused_mod"]);
    }

    #[test]
    fn invalid_boot_etf_returns_error() {
        assert!(extract_boot_atoms(b"not etf").is_err());
        assert!(extract_boot_atoms(&[131, 80, 0, 0]).is_err());
        let ok = extract_boot_atoms(&etf_atom("kernel")).unwrap();
        assert!(ok.contains("kernel"));
    }

    #[test]
    fn parse_app_file_handles_comments_quoted_atoms_maps_bitstrings_and_ignores_modules_list() {
        let src = r#"
%% Leading comment with {fake, tuple} and 'unclosed quote
{application, 'my-app',
  [{description, "App with \"escaped\" quotes and % not a comment"},
   {vsn, "1.2.3"},
   % Quoted Elixir-style module atom + char literals + maps + bitstrings in env
   {mod, {'Elixir.MyApp.Application', [{flag, $'}, {bin, <<"hi"/utf8>>}, {cfg, #{k => 16#FF}}]}},
   {modules, ['Elixir.MyApp.Application', unused_internal_1, unused_internal_2]},
   {registered, [my_sup]},
   {applications, [kernel, stdlib, 'dep-a']},
   {included_applications, [inc_app]},
   {optional_applications, [opt_missing, opt_present]},
   {env, [{timeout, 5_000}, {neg, -42}, {pi, 3.14e-1}]}]}.
"#;
        let spec = parse_app_file(src, "my-app.app").unwrap();
        assert_eq!(spec.name, "my-app");
        assert_eq!(
            spec.mod_module.as_deref(),
            Some("Elixir.MyApp.Application")
        );
        assert_eq!(spec.applications, vec!["kernel", "stdlib", "dep-a"]);
        assert_eq!(spec.included_applications, vec!["inc_app"]);
        assert_eq!(spec.optional_applications, vec!["opt_missing", "opt_present"]);
    }

    #[test]
    fn parse_app_file_rejects_excessive_nesting_without_stack_overflow() {
        let depth = APP_PARSE_MAX_DEPTH + 4;
        let mut src = String::new();
        for _ in 0..depth {
            src.push('[');
        }
        src.push_str("ok");
        for _ in 0..depth {
            src.push(']');
        }
        src.push('.');
        let err = parse_app_file(&src, "deep.app").unwrap_err();
        assert!(err.message.contains("maximum depth"), "unexpected: {}", err.message);
    }

    #[test]
    fn resolve_keep_apps_transitive_cycles_optional_and_missing_required() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_treeshake_keep_app_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let ebin_a = dir.join("app_a/ebin");
        let ebin_b = dir.join("app_b/ebin");
        std::fs::create_dir_all(&ebin_a).unwrap();
        std::fs::create_dir_all(&ebin_b).unwrap();

        // app_a -> app_b (required), inc_c (included), opt_d (present optional), opt_missing (absent optional)
        // app_b -> app_a (cycle!), lib_only (no {mod, ...})
        std::fs::write(
            ebin_a.join("app_a.app"),
            r#"{application, app_a, [
                {mod, {app_a_mod, []}},
                {modules, [app_a_mod, app_a_dead]},
                {applications, [app_b]},
                {included_applications, [inc_c]},
                {optional_applications, [opt_d, opt_missing]}
            ]}."#,
        )
        .unwrap();
        std::fs::write(
            ebin_b.join("app_b.app"),
            r#"{application, app_b, [
                {mod, {app_b_mod, []}},
                {applications, [app_a, lib_only]}
            ]}."#,
        )
        .unwrap();
        std::fs::write(
            ebin_b.join("inc_c.app"),
            r#"{application, inc_c, [{mod, {inc_c_mod, []}}]}."#,
        )
        .unwrap();
        std::fs::write(
            ebin_b.join("opt_d.app"),
            r#"{application, opt_d, [{mod, {opt_d_mod, []}}]}."#,
        )
        .unwrap();
        std::fs::write(
            ebin_b.join("lib_only.app"),
            r#"{application, lib_only, [{modules, [lib_helper]}]}."#,
        )
        .unwrap();

        let search_dirs = collect_app_search_dirs(&[
            ebin_a.join("app_a_mod.beam"),
            ebin_b.join("app_b_mod.beam"),
        ]);
        let mods = resolve_keep_apps(&["app_a".into()], &search_dirs).unwrap();
        assert_eq!(mods, vec!["app_a_mod", "app_b_mod", "inc_c_mod", "opt_d_mod"]);

        // Verify `{modules, [app_a_mod, app_a_dead]}` does NOT keep `app_a_dead`!
        let b_a = make_beam("app_a_mod", &["app_a_live"], &[], None);
        let b_a_live = make_beam("app_a_live", &[], &[], None);
        let b_a_dead = make_beam("app_a_dead", &[], &[], None);
        let b_b = make_beam("app_b_mod", &[], &[], None);
        let b_c = make_beam("inc_c_mod", &[], &[], None);
        let b_d = make_beam("opt_d_mod", &[], &[], None);
        let b_lib = make_beam("lib_helper", &[], &[], None);
        let inputs: Vec<&[u8]> = vec![&b_a, &b_a_live, &b_a_dead, &b_b, &b_c, &b_d, &b_lib];
        let rep = tree_shake_beams(
            &inputs,
            &TreeShakeConfig {
                roots: mods,
                include_runtime_hooks: false,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(rep.kept_modules, 5);
        assert_eq!(rep.pruned_names, vec!["app_a_dead", "lib_helper"]);

        // Missing required app must return a clear error.
        let err = resolve_keep_apps(&["no_such_app".into()], &search_dirs).unwrap_err();
        assert!(
            err.message.contains("no_such_app.app"),
            "unexpected error: {}",
            err.message
        );

        // OTP app(4) / Mix `optional: true`: an optional dep listed in BOTH `applications`
        // and `optional_applications` whose `.app` is absent must be skipped without error,
        // and Latin-1 bytes in description/comments must not fail `.app` loading.
        let mut latin1_app =
            b"{application, mix_opt_app, [{description, \"Caf\xe9\"}, {mod, {mix_opt_mod, []}}, {applications, [app_b, castore]}, {optional_applications, [castore]}]}."
                .to_vec();
        latin1_app.push(b'\n');
        std::fs::write(ebin_a.join("mix_opt_app.app"), &latin1_app).unwrap();
        let mix_mods = resolve_keep_apps(&["mix_opt_app".into()], &search_dirs).unwrap();
        assert_eq!(mix_mods, vec!["mix_opt_mod", "app_b_mod", "app_a_mod", "inc_c_mod", "opt_d_mod"]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn parse_app_file_malformed_utf8_escapes_return_error_without_panic() {
        for bad in [
            "{application, a, [{description, \"\\^é\"}]}.",
            "{application, a, [{description, \"\\xé\"}]}.",
            "{application, a, [{description, \"\\x1é\"}]}.",
        ] {
            assert!(parse_app_file(bad, "bad.app").is_err(), "expected error for {bad}");
        }
    }

    #[test]
    fn keep_app_discovers_zero_beam_sibling_ebin() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_keep_app_sibling_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let lib_root = dir.join("lib");
        let ebin_web = lib_root.join("web_app-0.1.0/ebin");
        let ebin_native = lib_root.join("native_dep-0.5.2/ebin");
        std::fs::create_dir_all(&ebin_web).unwrap();
        std::fs::create_dir_all(&ebin_native).unwrap();

        std::fs::write(
            ebin_web.join("web_app.app"),
            r#"{application, web_app, [
                {mod, {'Elixir.WebApp.Application', []}},
                {applications, [native_dep]}
            ]}."#,
        )
        .unwrap();
        // Zero-`.beam` pure C-library app: only `native_dep.app` exists in its `ebin/`.
        std::fs::write(
            ebin_native.join("native_dep.app"),
            r#"{application, native_dep, [{modules, []}, {applications, []}]}."#,
        )
        .unwrap();

        let search_dirs = collect_app_search_dirs(&[ebin_web.join("Elixir.WebApp.beam")]);
        assert!(
            search_dirs.contains(&ebin_native),
            "expected sibling 0-.beam ebin {} in {:?}",
            ebin_native.display(),
            search_dirs
        );
        let mods = resolve_keep_apps(&["web_app".into()], &search_dirs).unwrap();
        assert_eq!(mods, vec!["Elixir.WebApp.Application"]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keep_app_prefers_explicit_input_parent_over_sibling_ebin() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_keep_app_priority_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let lib_root = dir.join("lib");
        let ebin_bar = lib_root.join("bar-1.0/ebin");
        let ebin_foo_v1 = lib_root.join("foo-1.0/ebin");
        let ebin_foo_v2 = lib_root.join("foo-2.0/ebin");
        std::fs::create_dir_all(&ebin_bar).unwrap();
        std::fs::create_dir_all(&ebin_foo_v1).unwrap();
        std::fs::create_dir_all(&ebin_foo_v2).unwrap();

        // Stale older version on disk sorts before foo-2.0 alphabetically.
        std::fs::write(
            ebin_foo_v1.join("foo.app"),
            r#"{application, foo, [{mod, {foo_v1_mod, []}}]}."#,
        )
        .unwrap();
        std::fs::write(
            ebin_foo_v2.join("foo.app"),
            r#"{application, foo, [{mod, {foo_v2_mod, []}}]}."#,
        )
        .unwrap();

        // bar-1.0 comes first, triggering lib_root discovery; explicit foo-2.0 must still win.
        let search_dirs = collect_app_search_dirs(&[
            ebin_bar.join("bar.beam"),
            ebin_foo_v2.join("foo_v2_mod.beam"),
        ]);
        let mods = resolve_keep_apps(&["foo".into()], &search_dirs).unwrap();
        assert_eq!(mods, vec!["foo_v2_mod"]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keep_app_relative_ebin_discovers_sibling_with_cwd() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_keep_app_rel_ebin_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let lib_root = dir.join("lib");
        let app_dir = lib_root.join("web_app-0.1.0");
        let ebin_native = lib_root.join("native_dep-0.5.2/ebin");
        std::fs::create_dir_all(app_dir.join("ebin")).unwrap();
        std::fs::create_dir_all(&ebin_native).unwrap();
        std::fs::write(
            ebin_native.join("native_dep.app"),
            r#"{application, native_dep, [{modules, []}, {applications, []}]}."#,
        )
        .unwrap();

        for rel in [PathBuf::from("ebin/x.beam"), PathBuf::from("./ebin/x.beam")] {
            let search_dirs = collect_app_search_dirs_inner(&[rel], &[], Some(&app_dir));
            assert!(
                search_dirs.contains(&ebin_native),
                "relative ebin input failed to discover sibling {} in {:?}",
                ebin_native.display(),
                search_dirs
            );
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keep_app_explicit_app_dir_ebin_and_lib_root() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_keep_app_explicit_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let direct_ebin = dir.join("direct/ebin");
        let extra_lib = dir.join("extra_lib");
        let nested_ebin = extra_lib.join("nested_dep-1.0.0/ebin");
        std::fs::create_dir_all(&direct_ebin).unwrap();
        std::fs::create_dir_all(&nested_ebin).unwrap();

        std::fs::write(
            direct_ebin.join("top_app.app"),
            r#"{application, top_app, [{mod, {top_mod, []}}, {applications, [nested_dep]}]}."#,
        )
        .unwrap();
        std::fs::write(
            nested_ebin.join("nested_dep.app"),
            r#"{application, nested_dep, [{mod, {nested_mod, []}}]}."#,
        )
        .unwrap();

        let search_dirs = collect_app_search_dirs_with_extra(&[], &[direct_ebin, extra_lib]);
        let mods = resolve_keep_apps(&["top_app".into()], &search_dirs).unwrap();
        assert_eq!(mods, vec!["top_mod", "nested_mod"]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keep_app_non_ebin_layout_does_not_scan_siblings() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_keep_app_non_ebin_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let flat_a = dir.join("dir_a");
        let unrelated_sibling_ebin = dir.join("dir_b/ebin");
        std::fs::create_dir_all(&flat_a).unwrap();
        std::fs::create_dir_all(&unrelated_sibling_ebin).unwrap();

        std::fs::write(
            unrelated_sibling_ebin.join("unrelated.app"),
            r#"{application, unrelated, [{mod, {unrelated_mod, []}}]}."#,
        )
        .unwrap();

        let search_dirs = collect_app_search_dirs(&[flat_a.join("foo.beam")]);
        assert!(
            !search_dirs.contains(&unrelated_sibling_ebin),
            "non-ebin input layout must not scan sibling dirs: {:?}",
            search_dirs
        );
        assert!(resolve_keep_apps(&["unrelated".into()], &search_dirs).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn guarded_send_flushed_by_dynamic_register_matches_unskipped() {
        let empty_summary = || FuncSummary {
            local_calls: Vec::new(),
            ext_calls: Vec::new(),
            arity_calls: Vec::new(),
            mod_fun_calls: Vec::new(),
            value_atoms: Vec::new(),
            returned_tags: Vec::new(),
            registered_names: Vec::new(),
            has_dynamic_register: false,
            started_app_calls: Vec::new(),
            guarded_sends: Vec::new(),
            conditional_edges: Vec::new(),
            call_arg_atoms: Vec::new(),
        };
        let mk_mod = |name: &str, fns: Vec<(&str, u32, FuncSummary)>| {
            let mut mfa_to_func: crate::FastMap<String, Vec<(u32, usize)>> = Default::default();
            let mut exports = Vec::new();
            let mut functions = Vec::new();
            for (fi, (fname, arity, summary)) in fns.into_iter().enumerate() {
                mfa_to_func
                    .entry(fname.to_string())
                    .or_default()
                    .push((arity, fi));
                exports.push((fi, fname.to_string(), arity));
                functions.push(summary);
            }
            ModuleIndex {
                name: name.to_string(),
                has_functions: true,
                fallback_atoms: Vec::new(),
                functions,
                trampolines: Vec::new(),
                mfa_to_func,
                exports,
                on_load: None,
                exported_on_load: None,
                record_default_atoms: Vec::new(),
                record_default_exports: Vec::new(),
            }
        };

        // Order of execution in BFS:
        // 1. entry:main/0 -> guarded send to `svc` carrying `deferred_mod`, then calls `dyn_reg/0`
        //    and `later_reg/0`.
        // 2. `dyn_reg/0` sets `has_dynamic_register = true` (flushes `deferred_mod`).
        // 3. `later_reg/0` registers `svc` in `registered_names`, references `extra_mod` in
        //    `value_atoms`, and performs a second guarded send to `svc2` carrying `second_mod`.
        // Skipping `registered_names.insert` after `dynamic_register == true` must keep the exact
        // same modules (`entry`, `deferred_mod`, `extra_mod`, `second_mod`) and prune `unused_mod`.
        let mut f_main = empty_summary();
        f_main.guarded_sends.push(("svc".into(), vec!["deferred_mod".into()]));
        f_main.local_calls.push((1, false));
        f_main.local_calls.push((2, false));

        let mut f_dyn = empty_summary();
        f_dyn.has_dynamic_register = true;

        let mut f_later = empty_summary();
        f_later.registered_names.push("svc".into());
        f_later.value_atoms.push("extra_mod".into());
        f_later.guarded_sends.push(("svc2".into(), vec!["second_mod".into()]));

        let modules = vec![
            mk_mod(
                "entry",
                vec![("main", 0, f_main), ("dyn_reg", 0, f_dyn), ("later_reg", 0, f_later)],
            ),
            mk_mod("deferred_mod", vec![("f", 0, empty_summary())]),
            mk_mod("extra_mod", vec![("f", 0, empty_summary())]),
            mk_mod("second_mod", vec![("f", 0, empty_summary())]),
            mk_mod("unused_mod", vec![("f", 0, empty_summary())]),
        ];
        let cfg = TreeShakeConfig {
            roots: Vec::new(),
            keep_apps: Vec::new(),
            entry_mfas: vec![("entry".into(), "main".into(), 0)],
            keep_patterns: Vec::new(),
            boot_etf: Vec::new(),
            include_runtime_hooks: false,
        };
        let (report, _) = tree_shake_indexed(modules, Vec::new(), &cfg, false).unwrap();
        assert_eq!(report.kept_indices, vec![0, 1, 2, 3]);
        assert_eq!(report.pruned_names, vec!["unused_mod"]);
    }

    #[test]
    fn func_visited_consumed_then_escaping_keeps_returned_tags() {
        let empty_summary = || FuncSummary {
            local_calls: Vec::new(),
            ext_calls: Vec::new(),
            arity_calls: Vec::new(),
            mod_fun_calls: Vec::new(),
            value_atoms: Vec::new(),
            returned_tags: Vec::new(),
            registered_names: Vec::new(),
            has_dynamic_register: false,
            started_app_calls: Vec::new(),
            guarded_sends: Vec::new(),
            conditional_edges: Vec::new(),
            call_arg_atoms: Vec::new(),
        };
        let mk_mod = |name: &str, fns: Vec<(&str, u32, FuncSummary)>| {
            let mut mfa_to_func: crate::FastMap<String, Vec<(u32, usize)>> = Default::default();
            let mut exports = Vec::new();
            let mut functions = Vec::new();
            for (fi, (fname, arity, summary)) in fns.into_iter().enumerate() {
                mfa_to_func
                    .entry(fname.to_string())
                    .or_default()
                    .push((arity, fi));
                exports.push((fi, fname.to_string(), arity));
                functions.push(summary);
            }
            ModuleIndex {
                name: name.to_string(),
                has_functions: true,
                fallback_atoms: Vec::new(),
                functions,
                trampolines: Vec::new(),
                mfa_to_func,
                exports,
                on_load: None,
                exported_on_load: None,
                record_default_atoms: Vec::new(),
                record_default_exports: Vec::new(),
            }
        };
        let cfg = TreeShakeConfig {
            roots: Vec::new(),
            keep_apps: Vec::new(),
            entry_mfas: vec![("entry".into(), "main".into(), 0)],
            keep_patterns: Vec::new(),
            boot_etf: Vec::new(),
            include_runtime_hooks: false,
        };

        // Case 1: `helper/0` is first reached with `tag_consumed = true`, then later reached with
        // `tag_consumed = false`. The worklist dedup must still re-enqueue it so `returned_tags`
        // (`tagged_mod`) is kept.
        let mut f_main = empty_summary();
        f_main.local_calls.push((1, true));
        f_main.local_calls.push((2, false));
        let mut f_helper = empty_summary();
        f_helper.returned_tags.push("tagged_mod".into());
        let mut f_caller = empty_summary();
        f_caller.local_calls.push((1, false));

        let modules = vec![
            mk_mod(
                "entry",
                vec![("main", 0, f_main), ("helper", 0, f_helper), ("caller", 0, f_caller)],
            ),
            mk_mod("tagged_mod", vec![("f", 0, empty_summary())]),
            mk_mod("unused_mod", vec![("f", 0, empty_summary())]),
        ];
        let (report, _) = tree_shake_indexed(modules, Vec::new(), &cfg, false).unwrap();
        assert_eq!(report.kept_indices, vec![0, 1]);
        assert_eq!(report.pruned_names, vec!["unused_mod"]);

        // Case 2: Control — `helper/0` reached ONLY with `tag_consumed = true` prunes `tagged_mod`.
        let mut f_main_only_consumed = empty_summary();
        f_main_only_consumed.local_calls.push((1, true));
        let mut f_helper_ctrl = empty_summary();
        f_helper_ctrl.returned_tags.push("tagged_mod".into());
        let modules_ctrl = vec![
            mk_mod(
                "entry",
                vec![("main", 0, f_main_only_consumed), ("helper", 0, f_helper_ctrl)],
            ),
            mk_mod("tagged_mod", vec![("f", 0, empty_summary())]),
            mk_mod("unused_mod", vec![("f", 0, empty_summary())]),
        ];
        let (report_ctrl, _) = tree_shake_indexed(modules_ctrl, Vec::new(), &cfg, false).unwrap();
        assert_eq!(report_ctrl.kept_indices, vec![0]);
        assert_eq!(report_ctrl.pruned_names, vec!["tagged_mod", "unused_mod"]);
    }

    #[test]
    fn conditional_app_spec_gates_unstarted_apps_under_keep_app() {
        let empty_summary = || FuncSummary {
            local_calls: Vec::new(),
            ext_calls: Vec::new(),
            arity_calls: Vec::new(),
            mod_fun_calls: Vec::new(),
            value_atoms: Vec::new(),
            returned_tags: Vec::new(),
            registered_names: Vec::new(),
            has_dynamic_register: false,
            started_app_calls: Vec::new(),
            guarded_sends: Vec::new(),
            conditional_edges: Vec::new(),
            call_arg_atoms: Vec::new(),
        };
        let mk_mod = |name: &str, fns: Vec<(&str, u32, FuncSummary)>| {
            let mut mfa_to_func: crate::FastMap<String, Vec<(u32, usize)>> = Default::default();
            let mut exports = Vec::new();
            let mut functions = Vec::new();
            for (fi, (fname, arity, summary)) in fns.into_iter().enumerate() {
                mfa_to_func
                    .entry(fname.to_string())
                    .or_default()
                    .push((arity, fi));
                exports.push((fi, fname.to_string(), arity));
                functions.push(summary);
            }
            ModuleIndex {
                name: name.to_string(),
                has_functions: true,
                fallback_atoms: Vec::new(),
                functions,
                trampolines: Vec::new(),
                mfa_to_func,
                exports,
                on_load: None,
                exported_on_load: None,
                record_default_atoms: Vec::new(),
                record_default_exports: Vec::new(),
            }
        };

        // `boot:specs/0` embeds `{application, live_app, ...}` and `{application, dead_app, ...}`.
        // `entry:main/0` references `dead_app` only as a data atom (e.g. `MapSet.member?` check),
        // while `--keep-app` only starts `live_app`.
        let mut f_main = empty_summary();
        f_main.ext_calls.push(("boot".into(), "specs".into(), 0));
        f_main.value_atoms.push("dead_app".into());

        let mut f_specs = empty_summary();
        f_specs.conditional_edges.push(ConditionalEdge {
            kind: ConditionalEdgeKind::AppSpec,
            guard_atom: "live_app".into(),
            atoms: vec!["live_app_mod".into()],
            exports: Vec::new(),
        });
        f_specs.conditional_edges.push(ConditionalEdge {
            kind: ConditionalEdgeKind::AppSpec,
            guard_atom: "dead_app".into(),
            atoms: vec!["dead_app_mod".into()],
            exports: Vec::new(),
        });

        let make_mods = || {
            vec![
                mk_mod("entry", vec![("main", 0, f_main.clone())]),
                mk_mod("boot", vec![("specs", 0, f_specs.clone())]),
                mk_mod("live_app_mod", vec![("start", 2, empty_summary())]),
                mk_mod("dead_app_mod", vec![("start", 2, empty_summary())]),
            ]
        };

        // With `keep_apps = ["live_app"]`: `live_app_mod` is kept, `dead_app_mod` is pruned.
        let cfg_strict = TreeShakeConfig {
            keep_apps: vec!["live_app".into()],
            entry_mfas: vec![("entry".into(), "main".into(), 0)],
            ..Default::default()
        };
        let (rep_strict, _) =
            tree_shake_indexed(make_mods(), Vec::new(), &cfg_strict, false).unwrap();
        assert_eq!(rep_strict.kept_indices, vec![0, 1, 2]);
        assert_eq!(rep_strict.pruned_names, vec!["dead_app_mod"]);

        // Without `keep_apps`: backward-compatible immediate activation of reachable
        // `{application, App, Props}` specs keeps both `live_app_mod` and `dead_app_mod`.
        let cfg_open = TreeShakeConfig {
            entry_mfas: vec![("entry".into(), "main".into(), 0)],
            ..Default::default()
        };
        let (rep_open, _) = tree_shake_indexed(make_mods(), Vec::new(), &cfg_open, false).unwrap();
        assert_eq!(rep_open.kept_indices, vec![0, 1, 2, 3]);
        assert!(rep_open.pruned_names.is_empty());
    }

    #[test]
    fn consolidated_protocol_and_trampoline_non_module_args() {
        let empty_summary = || FuncSummary {
            local_calls: Vec::new(),
            ext_calls: Vec::new(),
            arity_calls: Vec::new(),
            mod_fun_calls: Vec::new(),
            value_atoms: Vec::new(),
            returned_tags: Vec::new(),
            registered_names: Vec::new(),
            has_dynamic_register: false,
            started_app_calls: Vec::new(),
            guarded_sends: Vec::new(),
            conditional_edges: Vec::new(),
            call_arg_atoms: Vec::new(),
        };
        let mk_mod = |name: &str,
                      fns: Vec<(&str, u32, FuncSummary)>,
                      trampolines: Vec<TrampolineEntry>| {
            let mut mfa_to_func: crate::FastMap<String, Vec<(u32, usize)>> = Default::default();
            let mut exports = Vec::new();
            let mut functions = Vec::new();
            for (fi, (fname, arity, summary)) in fns.into_iter().enumerate() {
                mfa_to_func
                    .entry(fname.to_string())
                    .or_default()
                    .push((arity, fi));
                exports.push((fi, fname.to_string(), arity));
                functions.push(summary);
            }
            ModuleIndex {
                name: name.to_string(),
                has_functions: true,
                fallback_atoms: Vec::new(),
                functions,
                trampolines,
                mfa_to_func,
                exports,
                on_load: None,
                exported_on_load: None,
                record_default_atoms: Vec::new(),
                record_default_exports: Vec::new(),
            }
        };

        // `entry:main/0`:
        // - calls `Elixir.Proto:struct_impl_for/1`,
        // - references `Elixir.LiveStruct` (must activate `Elixir.Proto.LiveStruct`, NOT `Elixir.Proto.DeadStruct`),
        // - passes `skipped_key_mod` to `pt_wrapper:get/2` arg 0 (must be skipped via trampoline to `persistent_term:get/2`),
        // - passes `escaping_val_mod` to `pt_wrapper:get/2` arg 1 (default value; must NOT be skipped!).
        let mut f_main = empty_summary();
        f_main
            .ext_calls
            .push(("Elixir.Proto".into(), "struct_impl_for".into(), 1));
        f_main.value_atoms.push("Elixir.LiveStruct".into());
        f_main
            .ext_calls
            .push(("pt_wrapper".into(), "get".into(), 2));
        f_main.call_arg_atoms.push((
            ("pt_wrapper".into(), "get".into(), 2, 0),
            vec!["skipped_key_mod".into()],
        ));
        f_main.call_arg_atoms.push((
            ("pt_wrapper".into(), "get".into(), 2, 1),
            vec!["escaping_val_mod".into()],
        ));

        let mut f_proto = empty_summary();
        f_proto.conditional_edges.push(ConditionalEdge {
            kind: ConditionalEdgeKind::ProtocolStruct,
            guard_atom: "Elixir.LiveStruct".into(),
            atoms: vec!["Elixir.Proto.LiveStruct".into()],
            exports: Vec::new(),
        });
        f_proto.conditional_edges.push(ConditionalEdge {
            kind: ConditionalEdgeKind::ProtocolStruct,
            guard_atom: "Elixir.DeadStruct".into(),
            atoms: vec!["Elixir.Proto.DeadStruct".into()],
            exports: Vec::new(),
        });

        let modules = vec![
            mk_mod("entry", vec![("main", 0, f_main)], Vec::new()),
            mk_mod(
                "Elixir.Proto",
                vec![("struct_impl_for", 1, f_proto)],
                Vec::new(),
            ),
            mk_mod(
                "Elixir.LiveStruct",
                vec![("__struct__", 0, empty_summary())],
                Vec::new(),
            ),
            mk_mod(
                "Elixir.Proto.LiveStruct",
                vec![("encode", 2, empty_summary())],
                Vec::new(),
            ),
            mk_mod(
                "Elixir.DeadStruct",
                vec![("__struct__", 0, empty_summary())],
                Vec::new(),
            ),
            mk_mod(
                "Elixir.Proto.DeadStruct",
                vec![("encode", 2, empty_summary())],
                Vec::new(),
            ),
            mk_mod(
                "pt_wrapper",
                vec![("get", 2, empty_summary())],
                vec![(
                    ("get".into(), 2),
                    ("persistent_term".into(), "get".into(), 2),
                )],
            ),
            mk_mod("skipped_key_mod", vec![("f", 0, empty_summary())], Vec::new()),
            mk_mod("escaping_val_mod", vec![("f", 0, empty_summary())], Vec::new()),
        ];
        let cfg = TreeShakeConfig {
            entry_mfas: vec![("entry".into(), "main".into(), 0)],
            ..Default::default()
        };
        let (rep, _) = tree_shake_indexed(modules, Vec::new(), &cfg, false).unwrap();
        assert_eq!(rep.kept_indices, vec![0, 1, 2, 3, 6, 8]);
        assert_eq!(
            rep.pruned_names,
            vec!["Elixir.DeadStruct", "Elixir.Proto.DeadStruct", "skipped_key_mod"]
        );
    }
}
