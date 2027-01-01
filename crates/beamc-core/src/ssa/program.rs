//! Program-level lifting: global atom table, function table, literal pool, closed-world
//! call resolution and export table.

use super::atoms::{find_pair, sort_pairs, AtomCollector, AtomTable};
use super::bifs::{export_shadowed, export_shadowed_mode, resolves_to_bif};
use super::{
    lift, verify, FuncId, LitNode, PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaRecordDef, SsaTerm,
    ValId, ValType,
};
use crate::abi_names::{is_boot_export_first, is_closed_world_override};
use crate::abi_names::AtomName;
use crate::abi_names::WELL_KNOWN_ATOMS;
use crate::beam::etf::{decode_etf, EtfNode, EtfTerm};
use crate::beam::opcodes::{
    OP_BIF0, OP_BIF1, OP_BIF2, OP_BIF3, OP_BS_MATCH, OP_DEBUG_LINE, OP_EXECUTABLE_LINE, OP_FUNC_INFO,
    OP_GC_BIF1, OP_GC_BIF2, OP_GC_BIF3, OP_INT_CODE_END, OP_IS_TAGGED_TUPLE, OP_JUMP, OP_LABEL, OP_LINE,
    OP_MOVE, OP_SELECT_TUPLE_ARITY, OP_SELECT_VAL, OP_TRY, OP_TRY_CASE,
};
use crate::beam::{BeamArg, BeamModule, BeamProgram, ImportEntry, NativeRecordDef};
use crate::CompileError;
use alloc::string::String;
use alloc::vec::Vec;

pub const NONE: u32 = u32::MAX;

pub fn lerr(msg: &str) -> CompileError {
    CompileError::new("ssa_lift", String::from(msg))
}

pub fn lerr_at(msg: &str, module: &str, n: u64) -> CompileError {
    let mut s = String::from(msg);
    s.push_str(" [module ");
    s.push_str(module);
    s.push_str(", #");
    crate::beam::reader::push_u64(&mut s, n);
    s.push(']');
    CompileError::new("ssa_lift", s)
}

#[rustfmt::skip] // Keep the source locations of the frozen Opt declarations below.
const EXTRA_ATOMS: [AtomName; 7] = [
    AtomName { name: "erlang" },
    AtomName { name: "!" },
    AtomName { name: "try_clause" },
    AtomName { name: "all" },
    AtomName { name: "undefined" },
    AtomName { name: "error_handler" },
    AtomName { name: "undefined_function" },
];
pub const XA_ERLANG: usize = 0;
pub const XA_SEND: usize = 1;
pub const XA_TRY_CLAUSE: usize = 2;

#[derive(Debug, Clone, Copy)]
pub struct FuncInfo {
    pub module: u32,
    /// Code index of the function's first label (the `func_info` fail label).
    pub start: usize,
    /// Code index of `func_info`.
    pub info_idx: usize,
    /// Exclusive end code index.
    pub end: usize,
    pub fun_atom: u32,
    pub arity: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Callee {
    Direct(FuncId),
    Bif { mod_atom: u32, fun_atom: u32 },
    Apply { mod_atom: u32, fun_atom: u32 },
}

pub struct ModCtx {
    pub mod_atom: u32,
    /// Local atom index -> global atom id.
    pub atom_map: Vec<u32>,
    /// Local literal index -> global literal root node.
    pub lit_map: Vec<u32>,
    /// Entry label -> function id (`NONE` otherwise).
    pub label_func: Vec<u32>,
    /// Resolved import table.
    pub imports: Vec<Callee>,
}

/// Prepared metadata shared by the sequential and per-function lifters.
pub struct ProgCtx {
    pub atoms: AtomTable,
    pub extra: [u32; 7],
    pub funcs: Vec<FuncInfo>,
    pub mods: Vec<ModCtx>,
}

fn packed_mfa(m: u32, f: u32, a: u32) -> Option<u64> {
    if m >= (1 << 28) || f >= (1 << 28) || a > 255 {
        return None;
    }
    Some(((m as u64) << 36) | ((f as u64) << 8) | a as u64)
}

fn mfa_packing_error() -> CompileError {
    lerr("atom table or arity exceeds packing limits")
}

fn pack_mfa(m: u32, f: u32, a: u32) -> Result<u64, CompileError> {
    match packed_mfa(m, f, a) {
        Some(key) => Ok(key),
        None => Err(mfa_packing_error()),
    }
}

fn collect_etf_atoms(t: &EtfTerm, c: &mut AtomCollector) {
    let mut i = 0;
    while i < t.nodes.len() {
        if let EtfNode::Atom(s) = &t.nodes[i] {
            c.add(s);
        }
        i += 1;
    }
}

fn etf_atom_id(t: &EtfTerm, node: u32, atoms: &AtomTable) -> Result<u32, CompileError> {
    match &t.nodes[node as usize] {
        EtfNode::Atom(s) => match atoms.lookup(s) {
            Some(id) => Ok(id),
            None => Err(lerr("literal atom missing from atom table")),
        },
        _ => Err(lerr("expected atom node in literal")),
    }
}

/// Whether two literal nodes are the same atom.
fn same_atom_node(t: &EtfTerm, a: u32, b: u32) -> bool {
    match (&t.nodes[a as usize], &t.nodes[b as usize]) {
        (EtfNode::Atom(x), EtfNode::Atom(y)) => x.as_str() == y.as_str(),
        _ => false,
    }
}

/// Whether the field names of a `RECORD_EXT` literal are pairwise distinct: OTP 29.1.2 rejects
/// a repeated field name when it decodes one (`external.c` `dec_term`), as the runtime does.
fn record_keys_distinct(t: &EtfTerm, keys: &[u32]) -> bool {
    let mut distinct = true;
    let mut i = 0;
    while i < keys.len() && distinct {
        let mut j = i + 1;
        while j < keys.len() && distinct {
            distinct = !same_atom_node(t, keys[i], keys[j]);
            j += 1;
        }
        i += 1;
    }
    distinct
}

pub fn small_fits(v: i64) -> bool {
    crate::abi::encode_small(v).is_some()
}

pub fn int_node(v: i64) -> LitNode {
    if small_fits(v) {
        LitNode::Small(v)
    } else {
        let negative = v < 0;
        let mut mag: u64 = if negative {
            (v as u64).wrapping_neg()
        } else {
            v as u64
        };
        let mut bytes = Vec::new();
        while mag > 0 {
            bytes.push((mag & 0xFF) as u8);
            mag >>= 8;
        }
        LitNode::BigInt {
            negative,
            magnitude_le: bytes,
        }
    }
}

/// Big-endian two's complement -> literal node.
pub fn bigint_node(be: &[u8]) -> LitNode {
    let negative = !be.is_empty() && (be[0] & 0x80) != 0;
    // magnitude = negative ? -value : value, computed on the little-endian byte vector.
    let mut le: Vec<u8> = Vec::with_capacity(be.len());
    let mut i = be.len();
    while i > 0 {
        le.push(be[i - 1]);
        i -= 1;
    }
    if negative {
        // two's complement negate: invert and add one.
        let mut carry: u16 = 1;
        let mut k = 0;
        while k < le.len() {
            let v = (!le[k]) as u16 + carry;
            le[k] = (v & 0xFF) as u8;
            carry = v >> 8;
            k += 1;
        }
    }
    let mut len = le.len();
    while len > 0 && le[len - 1] == 0 {
        len -= 1;
    }
    le.resize(len, 0);
    LitNode::BigInt {
        negative,
        magnitude_le: le,
    }
}

/// Append the nodes of `t` to `pool` (indices offset by the current pool length); returns the root.
/// Convert ETF node `i` of `t` into a pool node (child indices offset by `base`).
fn convert_node(
    t: &EtfTerm,
    i: usize,
    atoms: &AtomTable,
    base: u32,
) -> Result<LitNode, CompileError> {
    let node = match &t.nodes[i] {
        EtfNode::Int(v) => int_node(*v),
        EtfNode::BigInt {
            negative,
            magnitude_le,
        } => LitNode::BigInt {
            negative: *negative,
            magnitude_le: magnitude_le.clone(),
        },
        EtfNode::Atom(s) => match atoms.lookup(s) {
            Some(id) => LitNode::Atom(id),
            None => return Err(lerr("literal atom missing from atom table")),
        },
        EtfNode::Nil => LitNode::Nil,
        EtfNode::FloatBits(b) => LitNode::FloatBits(*b),
        EtfNode::Tuple(el) => {
            let mut v = Vec::with_capacity(el.len());
            let mut k = 0;
            while k < el.len() {
                v.push(base + el[k]);
                k += 1;
            }
            LitNode::Tuple(v)
        }
        EtfNode::Cons { head, tail } => LitNode::Cons {
            head: base + *head,
            tail: base + *tail,
        },
        EtfNode::Binary { bytes, bit_size } => LitNode::Binary {
            bytes: bytes.clone(),
            bit_size: *bit_size,
        },
        EtfNode::Map { keys, values } => {
            let mut ks = Vec::with_capacity(keys.len());
            let mut vs = Vec::with_capacity(values.len());
            let mut k = 0;
            while k < keys.len() {
                ks.push(base + keys[k]);
                vs.push(base + values[k]);
                k += 1;
            }
            LitNode::Map {
                keys: ks,
                values: vs,
            }
        }
        EtfNode::Export {
            module,
            function,
            arity,
        } => LitNode::ExternalFun {
            mod_atom: etf_atom_id(t, *module, atoms)?,
            fun_atom: etf_atom_id(t, *function, atoms)?,
            arity: *arity,
        },
        EtfNode::NativeRecord {
            flags,
            module,
            name,
            keys,
            values,
        } => {
            if !record_keys_distinct(t, keys) {
                return Err(lerr("native record literal with a repeated field name"));
            }
            let mut fa = Vec::with_capacity(keys.len());
            let mut vs = Vec::with_capacity(values.len());
            let mut k = 0;
            while k < keys.len() {
                fa.push(etf_atom_id(t, keys[k], atoms)?);
                vs.push(base + values[k]);
                k += 1;
            }
            // `RECORD_EXT` flags: bit 0 is `is_exported`, the other bits are reserved and must be
            // zero (OTP 29.1.2 `external.c` `dec_term`).
            let exported = match *flags {
                0 => false,
                1 => true,
                _ => return Err(lerr("native record literal with reserved flags")),
            };
            LitNode::NativeRecord {
                mod_atom: etf_atom_id(t, *module, atoms)?,
                name_atom: etf_atom_id(t, *name, atoms)?,
                exported,
                field_atoms: fa,
                values: vs,
            }
        }
    };
    Ok(node)
}

fn append_literal(
    t: &EtfTerm,
    atoms: &AtomTable,
    pool: &mut Vec<LitNode>,
) -> Result<u32, CompileError> {
    let base = pool.len() as u32;
    let mut i = 0;
    while i < t.nodes.len() {
        let node = convert_node(t, i, atoms, base)?;
        pool.push(node);
        i += 1;
    }
    Ok(base + t.root)
}

/// Locate functions in a module: `(first label idx, func_info idx)` pairs and the code end.
fn scan_functions(m: &BeamModule) -> Result<Vec<(usize, usize)>, CompileError> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < m.code.len() {
        if m.code[i].opcode == OP_FUNC_INFO {
            let mut j = i;
            let mut start = NONE as usize;
            while j > 0 && start == NONE as usize {
                j -= 1;
                let op = m.code[j].opcode;
                if op == OP_LABEL {
                    start = j;
                } else if op != OP_LINE && op != OP_EXECUTABLE_LINE && op != OP_DEBUG_LINE {
                    j = 0;
                }
            }
            if start == NONE as usize {
                return Err(lerr_at(
                    "func_info without leading label",
                    &m.name,
                    i as u64,
                ));
            }
            out.push((start, i));
        }
        i += 1;
    }
    Ok(out)
}

fn label_num(a: &BeamArg) -> u32 {
    match a {
        BeamArg::Unsigned(v) => *v as u32,
        _ => 0,
    }
}

/// Phase 1 for one module: record its atom appearances and decode its literals.
fn collect_module(m: &BeamModule, col: &mut AtomCollector) -> Result<Vec<EtfTerm>, CompileError> {
    let mut a = 0;
    while a < m.atoms.len() {
        col.add(&m.atoms[a]);
        a += 1;
    }
    let mut lits = Vec::with_capacity(m.literals.len());
    let mut l = 0;
    while l < m.literals.len() {
        let t = decode_etf(&m.literals[l])?;
        collect_etf_atoms(&t, col);
        lits.push(t);
        l += 1;
    }
    Ok(lits)
}

/// Program-wide tables filled module by module in phase 2.
struct Tables {
    literals: Vec<LitNode>,
    funcs: Vec<FuncInfo>,
    /// All functions: packed MFA -> FuncId.
    fun_keys: Vec<(u64, u32)>,
    /// Exported functions, in module/export-table order.
    exp_keys: Vec<(u64, u32)>,
}

fn func_info_operands(m: &BeamModule, info_idx: usize) -> Result<(u32, u32), CompileError> {
    let fun_local = match m.code[info_idx].args[1] {
        BeamArg::Atom(x) => x,
        _ => {
            return Err(lerr_at(
                "func_info name is not an atom",
                &m.name,
                info_idx as u64,
            ))
        }
    };
    let arity = match m.code[info_idx].args[2] {
        BeamArg::Unsigned(x) => x as u32,
        _ => {
            return Err(lerr_at(
                "func_info arity is not unsigned",
                &m.name,
                info_idx as u64,
            ))
        }
    };
    Ok((fun_local, arity))
}

/// Phase 2 for one module: atom map, literal pool entries, function table and exports.
fn build_module(
    mi: usize,
    m: &BeamModule,
    atoms: &AtomTable,
    atom_base: usize,
    decoded: &[EtfTerm],
    tab: &mut Tables,
) -> Result<ModCtx, CompileError> {
    let mut atom_map = Vec::with_capacity(m.atoms.len());
    let mut a = 0;
    while a < m.atoms.len() {
        atom_map.push(atoms.appearance_ids[atom_base + a]);
        a += 1;
    }
    let mod_atom = atom_map[0];
    let lit_map = module_literals(decoded, atoms, &mut tab.literals)?;
    let label_func = module_functions(mi, m, mod_atom, &atom_map, tab)?;
    module_exports(m, mod_atom, &atom_map, &label_func, &mut tab.exp_keys)?;
    Ok(ModCtx {
        mod_atom,
        atom_map,
        lit_map,
        label_func,
        imports: Vec::new(),
    })
}

fn module_literals(
    decoded: &[EtfTerm],
    atoms: &AtomTable,
    pool: &mut Vec<LitNode>,
) -> Result<Vec<u32>, CompileError> {
    let mut lit_map = Vec::with_capacity(decoded.len());
    let mut l = 0;
    loop {
        if l == decoded.len() {
            break Ok(lit_map);
        }
        match append_literal(&decoded[l], atoms, pool) {
            Ok(literal) => lit_map.push(literal),
            Err(error) => break Err(error),
        }
        l += 1;
    }
}

fn module_functions(
    mi: usize,
    m: &BeamModule,
    mod_atom: u32,
    atom_map: &[u32],
    tab: &mut Tables,
) -> Result<Vec<u32>, CompileError> {
    let mut label_func: Vec<u32> = Vec::new();
    label_func.resize(m.label_count as usize, NONE);
    let fns = scan_functions(m)?;
    let mut f = 0;
    loop {
        if f == fns.len() {
            break Ok(label_func);
        }
        let (start, info_idx) = fns[f];
        let end = if f + 1 < fns.len() {
            fns[f + 1].0
        } else {
            m.code.len() - 1
        };
        if let Err(error) = register_function(
            mi,
            m,
            mod_atom,
            atom_map,
            &mut label_func,
            tab,
            (start, info_idx, end),
        ) {
            break Err(error);
        }
        f += 1;
    }
}

fn module_exports(
    m: &BeamModule,
    mod_atom: u32,
    atom_map: &[u32],
    label_func: &[u32],
    exports: &mut Vec<(u64, u32)>,
) -> Result<(), CompileError> {
    let mut e = 0;
    loop {
        if e == m.exports.len() {
            break Ok(());
        }
        let ex = m.exports[e];
        let fid = match export_function(m, label_func, ex.label) {
            Ok(fid) => fid,
            Err(error) => break Err(error),
        };
        match pack_mfa(mod_atom, atom_map[ex.fun_atom as usize], ex.arity) {
            Ok(key) => exports.push((key, fid)),
            Err(error) => break Err(error),
        }
        e += 1;
    }
}

/// Phase 3 for one module: closed-world resolution of its import table.
fn resolve_imports(
    m: &BeamModule,
    mc: &ModCtx,
    exp_keys: &[(u64, u32)],
    deferred_modules: &[(u64, u32)],
) -> Result<Vec<Callee>, CompileError> {
    let mut imports = Vec::with_capacity(m.imports.len());
    let mut t = 0;
    while t < m.imports.len() {
        imports.push(resolve_import(m, mc, exp_keys, deferred_modules, t)?);
        t += 1;
    }
    Ok(imports)
}

/// Lower one `Recs` default operand into the literal pool.
fn default_node(
    d: &Option<BeamArg>,
    mc: &ModCtx,
    literals: &mut Vec<LitNode>,
) -> Result<Option<u32>, CompileError> {
    let node = match d {
        None => return Ok(None),
        Some(BeamArg::LiteralRef(l)) => return Ok(Some(mc.lit_map[*l as usize])),
        Some(BeamArg::LiteralInt(v)) => int_node(*v),
        Some(BeamArg::BigInt(b)) => bigint_node(b),
        Some(BeamArg::Atom(a)) => LitNode::Atom(mc.atom_map[*a as usize]),
        Some(BeamArg::Nil) => LitNode::Nil,
        Some(BeamArg::FloatBits(f)) => LitNode::FloatBits(*f),
        Some(_) => return Err(lerr("invalid native record default value")),
    };
    literals.push(node);
    Ok(Some((literals.len() - 1) as u32))
}

fn lower_record(
    r: &NativeRecordDef,
    mc: &ModCtx,
    literals: &mut Vec<LitNode>,
) -> Result<SsaRecordDef, CompileError> {
    let mut field_atoms = Vec::with_capacity(r.field_atoms.len());
    let mut field_defaults = Vec::with_capacity(r.field_defaults.len());
    let mut k = 0;
    while k < r.field_atoms.len() && k < r.field_defaults.len() {
        field_atoms.push(mc.atom_map[r.field_atoms[k] as usize]);
        field_defaults.push(default_node(&r.field_defaults[k], mc, literals)?);
        k += 1;
    }
    Ok(SsaRecordDef {
        mod_atom: mc.mod_atom,
        name_atom: mc.atom_map[r.name_atom as usize],
        exported: r.exported,
        field_atoms,
        field_defaults,
    })
}

fn lower_module_records(
    m: &BeamModule,
    mc: &ModCtx,
    literals: &mut Vec<LitNode>,
    out: &mut Vec<SsaRecordDef>,
) -> Result<(), CompileError> {
    let mut r = 0;
    while r < m.records.len() {
        out.push(lower_record(&m.records[r], mc, literals)?);
        r += 1;
    }
    Ok(())
}

/** Errors from looking up a module's on_load function in the closed world. */
enum OnLoadError {
    PackingLimit,
    MissingFunction,
}

fn resolve_on_load(
    on_load: Option<(u32, u32)>,
    mc: &ModCtx,
    fun_keys: &[(u64, u32)],
) -> Result<Option<FuncId>, OnLoadError> {
    match on_load {
        None => Ok(None),
        Some((fa, ar)) => {
            let Some(key) = packed_mfa(mc.mod_atom, mc.atom_map[fa as usize], ar) else {
                return Err(OnLoadError::PackingLimit);
            };
            match find_pair(fun_keys, key) {
                Some(fid) => Ok(Some(FuncId(fid))),
                None => Err(OnLoadError::MissingFunction),
            }
        }
    }
}

fn on_load_func(
    m: &BeamModule,
    mc: &ModCtx,
    fun_keys: &[(u64, u32)],
) -> Result<Option<FuncId>, CompileError> {
    match resolve_on_load(m.on_load, mc, fun_keys) {
        Ok(on_load) => Ok(on_load),
        Err(OnLoadError::PackingLimit) => Err(mfa_packing_error()),
        Err(OnLoadError::MissingFunction) => Err(lerr_at("on_load function not found", &m.name, 0)),
    }
}

/// Phases 1–3 of lifting (atom table, function table, literal pool, closed-world import
/// resolution, native records): everything except the per-function lift itself.
///
/// `lift_program` = `lift_prepare` + `lift::lift_function` of every function in order (each
/// against the pool grown by the previous ones) + the export/`on_load` tables. A parallel
/// driver instead lifts every function against the same prepared pool (`lift_planned`, any
/// order, on any thread) and stitches them with `lift_finish`, which renumbers each
/// function's own literal nodes exactly as the sequential pool would (`rebase_literals`):
/// the result is identical to `lift_program`.
pub struct LiftPlan<'p> {
    prog: &'p BeamProgram,
    ctx: ProgCtx,
    literals: Vec<LitNode>,
    exports_in_order: Vec<(u64, u32)>,
    fun_keys: Vec<(u64, u32)>,
    records: Vec<SsaRecordDef>,
}

impl LiftPlan<'_> {
    /// Functions to lift (`FuncId(0) .. FuncId(n)`).
    pub fn function_count(&self) -> usize {
        self.ctx.funcs.len()
    }

    /// Module index of function `f` (`f < function_count()`).
    pub fn function_module(&self, f: usize) -> usize {
        self.ctx.funcs[f].module as usize
    }
}

/// "No FunT entry" in `fun_index_of` / `fun_index_table`.
pub const NO_FUN_INDEX: u32 = u32::MAX;

/// **The FunT index of function `id` of module `mod_atom`** (`NO_FUN_INDEX` if none): the first
/// module (program order) whose context has that atom, then that module's first FunT entry whose
/// label `label_func` maps to `id`, its `index` (BEAM's `new_index`, the identity the runtime's
/// `program::local_fun` gives a closure of `id`). The Lean `LiftFunIndex.funIndexOf plan`'s first
/// component.
pub fn fun_index_of(plan: &LiftPlan<'_>, mod_atom: u32, id: u32) -> u32 {
    let n = if plan.prog.modules.len() < plan.ctx.mods.len() {
        plan.prog.modules.len()
    } else {
        plan.ctx.mods.len()
    };
    let k = first_module_with_atom(&plan.ctx.mods, n, mod_atom);
    if k < n {
        fun_index_in(&plan.prog.modules[k].funs, &plan.ctx.mods[k].label_func, id)
    } else {
        NO_FUN_INDEX
    }
}

/// The first of the first `n` module contexts with atom `mod_atom` (`n` if none).
fn first_module_with_atom(mods: &[ModCtx], n: usize, mod_atom: u32) -> usize {
    let mut k = n;
    let mut j = 0;
    while j < n && j < mods.len() {
        if k == n && mods[j].mod_atom == mod_atom {
            k = j;
        }
        j += 1;
    }
    k
}

/// The `index` of the first FunT entry of `funs` whose label `label_func` maps to `id`
/// (`NO_FUN_INDEX` if none).
fn fun_index_in(funs: &[crate::beam::FunEntry], label_func: &[u32], id: u32) -> u32 {
    let mut index = NO_FUN_INDEX;
    let mut found = false;
    let mut e = 0;
    while e < funs.len() {
        let label = funs[e].label as usize;
        if !found && label < label_func.len() && label_func[label] == id {
            index = funs[e].index;
            found = true;
        }
        e += 1;
    }
    index
}

/// **The FunT free count of function `id` of module `mod_atom`** (`NO_FUN_INDEX` if none): the
/// `num_free` of the FunT entry `fun_index_of` reads (same module, same first entry). The Lean
/// `LiftFunIndex.funIndexOf plan`'s second component.
pub fn fun_free_of(plan: &LiftPlan<'_>, mod_atom: u32, id: u32) -> u32 {
    let n = if plan.prog.modules.len() < plan.ctx.mods.len() {
        plan.prog.modules.len()
    } else {
        plan.ctx.mods.len()
    };
    let k = first_module_with_atom(&plan.ctx.mods, n, mod_atom);
    if k < n {
        fun_free_in(&plan.prog.modules[k].funs, &plan.ctx.mods[k].label_func, id)
    } else {
        NO_FUN_INDEX
    }
}

/// The `num_free` of the first FunT entry of `funs` whose label `label_func` maps to `id`
/// (`NO_FUN_INDEX` if none), the entry `fun_index_in` reads.
fn fun_free_in(funs: &[crate::beam::FunEntry], label_func: &[u32], id: u32) -> u32 {
    let mut free = NO_FUN_INDEX;
    let mut found = false;
    let mut e = 0;
    while e < funs.len() {
        let label = funs[e].label as usize;
        if !found && label < label_func.len() && label_func[label] == id {
            free = funs[e].num_free;
            found = true;
        }
        e += 1;
    }
    free
}

/// **The FunT index and free-count tables of a program's functions**: `fun_index_of` and
/// `fun_free_of` of each `(module atom, FuncId)` of `funcs` (the selected functions, in order), on
/// `prog`'s lift plan (`lift_prepare`, the plan `lift_program` lifts with). What
/// `compile_program_with` checks the linked local fun rows' `new_index` and `num_free` against
/// (`closure_rows::check_linked_indices`, FUNINDEX-OF-IMAGE, IMAGE-FUNS).
pub fn fun_index_table(
    prog: &BeamProgram,
    funcs: &[(u32, u32)],
) -> Result<(Vec<u32>, Vec<u32>), CompileError> {
    let plan = lift_prepare(prog)?;
    let mut index = Vec::with_capacity(funcs.len());
    let mut free = Vec::with_capacity(funcs.len());
    let mut g = 0;
    while g < funcs.len() {
        index.push(fun_index_of(&plan, funcs[g].0, funcs[g].1));
        free.push(fun_free_of(&plan, funcs[g].0, funcs[g].1));
        g += 1;
    }
    Ok((index, free))
}

pub fn lift_prepare(prog: &BeamProgram) -> Result<LiftPlan<'_>, CompileError> {
    lift_prepare_with_on_load(prog, false)
}

pub fn lift_prepare_with_on_load(
    prog: &BeamProgram,
    defer_on_load: bool,
) -> Result<LiftPlan<'_>, CompileError> {
    let nmods = prog.modules.len();
    // ---- Phase 1: collect atom appearances and decode literals ----
    let mut col = AtomCollector::new();
    let extra_app = seed_atom_names(&mut col);
    let (mod_atom_base, decoded) = collect_input_modules(prog, &mut col)?;
    let atoms = col.finish();
    let mut extra: [u32; 7] = [0; 7];
    let mut i = 0;
    while i < 7 {
        extra[i] = atoms.appearance_ids[extra_app[i] as usize];
        i += 1;
    }
    // ---- Phase 2: per-module atom maps, literal pool, function table ----
    let mut tab = Tables {
        literals: Vec::new(),
        funcs: Vec::new(),
        fun_keys: Vec::new(),
        exp_keys: Vec::new(),
    };
    let (mut mods, mut mod_keys) =
        build_module_tables(prog, &atoms, &mod_atom_base, &decoded, &mut tab)?;
    sort_pairs(&mut mod_keys);
    check_unique_modules(prog, &mod_keys)?;
    let mut fun_keys = tab.fun_keys;
    sort_pairs(&mut fun_keys);
    let exports_in_order = tab.exp_keys.clone();
    let mut exp_keys = tab.exp_keys;
    sort_pairs(&mut exp_keys);
    let mut literals = tab.literals;
    // ---- Phase 3: closed-world import resolution, native record table ----
    let mut deferred_modules = Vec::new();
    if defer_on_load {
        let mut mi = 0;
        while mi < nmods {
            if prog.modules[mi].on_load.is_some() {
                deferred_modules.push((mods[mi].mod_atom as u64, 0));
            }
            mi += 1;
        }
        sort_pairs(&mut deferred_modules);
    }
    let records =
        resolve_module_tables(prog, &exp_keys, &deferred_modules, &mut mods, &mut literals)?;
    Ok(LiftPlan {
        prog,
        ctx: ProgCtx {
            atoms,
            extra,
            funcs: tab.funcs,
            mods,
        },
        literals,
        exports_in_order,
        fun_keys,
        records,
    })
}

/// Phase 4 for one function, against the prepared pool: the lifted, verified function and
/// the literal nodes it adds (numbered from the prepared pool's end; see `lift_finish`).
/// Reads `plan` only, so any number of functions can be lifted concurrently.
pub fn lift_planned(
    plan: &LiftPlan,
    f: usize,
) -> Result<(SsaFunction, Vec<LitNode>), CompileError> {
    let (func, lits) = lift::lift_function(plan.prog, &plan.ctx, &plan.literals, FuncId(f as u32))?;
    verify::verify_function(&func)?;
    Ok((func, lits))
}

fn register_function(
    mi: usize,
    m: &BeamModule,
    mod_atom: u32,
    atom_map: &[u32],
    label_func: &mut [u32],
    tab: &mut Tables,
    (start, info_idx, end): (usize, usize, usize),
) -> Result<(), CompileError> {
    let (fun_local, arity) = func_info_operands(m, info_idx)?;
    check_function_end(m, end)?;
    check_function_count(m, tab.funcs.len())?;
    let fid = tab.funcs.len() as u32;
    let entry_label = label_num(&m.code[info_idx + 1].args[0]);
    label_func[entry_label as usize] = fid;
    let fun_atom = atom_map[fun_local as usize];
    tab.funcs.push(FuncInfo {
        module: mi as u32,
        start,
        info_idx,
        end,
        fun_atom,
        arity,
    });
    tab.fun_keys
        .push((pack_mfa(mod_atom, fun_atom, arity)?, fid));
    Ok(())
}

type ModuleLiterals = Vec<Vec<EtfTerm>>;

/// Seed ABI atom IDs before collecting module atoms.
fn seed_atom_names(col: &mut AtomCollector) -> [u32; 7] {
    let mut i = 0;
    while i < crate::abi::WELL_KNOWN_ATOM_COUNT as usize {
        seed_well_known_atom(col, i);
        i += 1;
    }
    let mut extra_app = [0; 7];
    i = 0;
    while i < extra_app.len() {
        extra_app[i] = seed_extra_atom(col, i);
        i += 1;
    }
    extra_app
}

/// Shift every `ConstLiteral` of `f` at or above `from` by `delta` (the function's own literal
/// nodes, numbered from `from` by `lift_planned`, move to where the sequential pool has them).
pub fn rebase_literals(f: &mut SsaFunction, from: u32, delta: u32) {
    if delta == 0 {
        return;
    }
    let mut b = 0;
    while b < f.blocks.len() {
        let instrs = &mut f.blocks[b].instrs;
        let mut i = 0;
        while i < instrs.len() {
            if let super::SsaInstr::ConstLiteral { lit, .. } = &mut instrs[i] {
                if *lit >= from {
                    *lit += delta;
                }
            }
            i += 1;
        }
        b += 1;
    }
}

/// Stitch functions lifted by `lift_planned` into the program `lift_program` returns:
/// `functions[f]` / `new_lits[f]` are the two halves of `lift_planned(&plan, f)`.
pub fn lift_finish(
    plan: LiftPlan,
    functions: Vec<SsaFunction>,
    new_lits: Vec<Vec<LitNode>>,
) -> Result<SsaProgram, CompileError> {
    let (functions, literals) =
        match stitch_lifted_functions(plan.ctx.funcs.len(), functions, plan.literals, &new_lits) {
            Ok(stitched) => stitched,
            Err(LiftFinishError::FunctionCount) => {
                return Err(lerr("one lifted body per function expected"));
            }
            Err(LiftFinishError::FunctionOrder) => return Err(lerr("lifted functions out of order")),
        };
    program_tables(plan.prog,
        &plan.ctx,
        functions,
        literals,
        &plan.exports_in_order,
        &plan.fun_keys,
        plan.records,
        0,
    )
}

enum LiftFinishError {
    FunctionCount,
    FunctionOrder,
}

fn stitch_lifted_functions(
    expected: usize,
    mut functions: Vec<SsaFunction>,
    mut literals: Vec<LitNode>,
    new_lits: &[Vec<LitNode>],
) -> Result<(Vec<SsaFunction>, Vec<LitNode>), LiftFinishError> {
    if functions.len() != expected || new_lits.len() != functions.len() {
        return Err(LiftFinishError::FunctionCount);
    }
    let base = literals.len() as u32;
    let mut f = 0;
    while f < functions.len() && functions[f].id.0 as usize == f {
        rebase_literals(&mut functions[f], base, literals.len() as u32 - base);
        let lits = &new_lits[f];
        let mut k = 0;
        while k < lits.len() {
            literals.push(lits[k].clone());
            k += 1;
        }
        f += 1;
    }
    if f == functions.len() {
        Ok((functions, literals))
    } else {
        Err(LiftFinishError::FunctionOrder)
    }
}

fn export_rows(
    funcs: &[FuncInfo],
    mods: &[ModCtx],
    exports_in_order: &[(u64, u32)],
) -> Vec<(u32, u32, u32, FuncId)> {
    let mut exports = Vec::with_capacity(exports_in_order.len());
    let mut e = 0;
    while e < exports_in_order.len() {
        let (key, fid) = exports_in_order[e];
        let fi = &funcs[fid as usize];
        exports.push((
            mods[fi.module as usize].mod_atom,
            fi.fun_atom,
            (key & 0xFF) as u32,
            FuncId(fid),
        ));
        e += 1;
    }
    exports
}

/// The program's exports: `rows` without the shadowed names (`export_shadowed`): those calls resolve
/// BIF first (`resolves_to_bif`: OTP's BIFs and the direct-BIF overrides of OTP library wrappers) and
/// the closed-world overrides beamrt never resolves to the export (`is_override_shadowed`).
/// OTP's loader replaces a
/// module's stub for an OTP BIF name (`erlang:get_module_info/1,2`, ...) with the BIF, and calls
/// resolve these names BIF first (`resolve_import`, beamrt's `lookup_target_miss`), so the stub is
/// never a call target. beamrt still lists these names in `module_info(exports)`
/// (`beamrt::program::module_exports`).
///
/// In the certified build (`mode` `build_mode::CERTIFIED_BUILD`) the shadowed set is
/// `export_shadowed_mode`'s: also `prim_inet:send/2,3` and `code:ensure_loaded/1`
/// (`abi_names::is_certified_shadowed`), whose export beamrt never enters in a certified image.
fn visible_exports(
    names: &[String],
    rows: &[(u32, u32, u32, FuncId)],
    mode: u64,
) -> Vec<(u32, u32, u32, FuncId)> {
    let mut out = Vec::with_capacity(rows.len());
    let mut e = 0;
    while e < rows.len() {
        let (m, f, a, id) = rows[e];
        if !export_shadowed_mode(mode, &names[m as usize], &names[f as usize], a) {
            out.push((m, f, a, id));
        }
        e += 1;
    }
    out
}

/// Export and `on_load` tables around the lifted functions.
#[allow(clippy::too_many_arguments)]
fn program_tables(
    prog: &BeamProgram,
    ctx: &ProgCtx,
    functions: Vec<SsaFunction>,
    literals: Vec<LitNode>,
    exports_in_order: &[(u64, u32)],
    fun_keys: &[(u64, u32)],
    records: Vec<SsaRecordDef>,
    mode: u64,
) -> Result<SsaProgram, CompileError> {
    let exports = visible_exports(&ctx.atoms.names, &export_rows(&ctx.funcs, &ctx.mods, exports_in_order), mode);
    if !direct_imports_exported(prog, &ctx.mods, &exports) {
        return Err(lerr("a direct import is not the program's export of its name"));
    }
    let on_load = collect_on_load(prog, &ctx.mods, fun_keys)?;
    Ok(assemble_program(
        ctx.atoms.names.clone(),
        functions,
        exports,
        literals,
        on_load,
        records,
    ))
}

/// Index of `key` in `v` sorted by key (binary search), `v.len()` if absent.
fn find_index(v: &[(u64, u32)], key: u64) -> usize {
    let mut lo = 0;
    let mut hi = v.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if v[mid].0 < key {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo < v.len() && v[lo].0 == key {
        lo
    } else {
        v.len()
    }
}

/// `v`'s keys are strictly increasing.
fn strictly_increasing(v: &[(u64, u32)]) -> bool {
    let mut ok = true;
    let mut k = 1;
    while k < v.len() {
        if v[k - 1].0 >= v[k].0 {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// The export rows' packed names with their row indices, sorted, when every row's names pack.
fn export_table(exports: &[(u32, u32, u32, FuncId)]) -> Option<Vec<(u64, u32)>> {
    if exports.len() > u32::MAX as usize {
        return None;
    }
    let mut table = Vec::with_capacity(exports.len());
    let mut ok = true;
    let mut e = 0;
    while e < exports.len() {
        let (m, f, a, _) = exports[e];
        match packed_mfa(m, f, a) {
            Some(key) => table.push((key, e as u32)),
            None => ok = false,
        }
        e += 1;
    }
    if ok {
        sort_pairs(&mut table);
        Some(table)
    } else {
        None
    }
}

/// Every export row, looked up by its packed names in the table, is found with its own index.
fn rows_in_table(exports: &[(u32, u32, u32, FuncId)], table: &[(u64, u32)]) -> bool {
    let mut ok = true;
    let mut e = 0;
    while e < exports.len() {
        let (m, f, a, _) = exports[e];
        match packed_mfa(m, f, a) {
            Some(key) => {
                let i = find_index(table, key);
                if !(i < table.len() && table[i].1 as usize == e) {
                    ok = false;
                }
            }
            None => ok = false,
        }
        e += 1;
    }
    ok
}

/// The row the table holds for `want`'s packed names is `want`.
fn names_found(exports: &[(u32, u32, u32, FuncId)], table: &[(u64, u32)], want: (u32, u32, u32, FuncId)) -> bool {
    let (mg, fg, ar, fid) = want;
    match packed_mfa(mg, fg, ar) {
        Some(key) => {
            let i = find_index(table, key);
            if i < table.len() && (table[i].1 as usize) < exports.len() {
                let (m, f, a, id) = exports[table[i].1 as usize];
                m == mg && f == fg && a == ar && id.0 == fid.0
            } else {
                false
            }
        }
        None => false,
    }
}

/// Every `Callee::Direct(fid)` import (resolved by `resolve_import`) is the function of an export
/// row with its global names and arity, and every row with those names is that row: the reading of
/// a direct call by name (`CoreToFullSsa.programLink.exportId`, the first row in row order) gives
/// the same function. O((imports + exports) log exports): the import's names are looked up in a
/// sorted table of (packed names, row index) and the row found is compared field by field; the
/// table's keys are strictly increasing and every row is found at its own index, so no property of
/// the sort or of the packing is relied on. Fail closed (`DirectImportsExported`).
pub(crate) fn direct_imports_exported(prog: &BeamProgram, mods: &[ModCtx], exports: &[(u32, u32, u32, FuncId)]) -> bool {
    let table = match export_table(exports) {
        Some(t) => t,
        None => return false,
    };
    if !(strictly_increasing(&table) && rows_in_table(exports, &table)) {
        return false;
    }
    let mut ok = true;
    let mut mi = 0;
    while mi < mods.len() {
        let mut t = 0;
        while t < mods[mi].imports.len() {
            ok &= import_exported(prog, mods, mi, t, exports, &table);
            t += 1;
        }
        mi += 1;
    }
    ok
}

/// Import `t` of module `mi`, when `Callee::Direct(fid)`, is the export row of its global names.
fn import_exported(
    prog: &BeamProgram,
    mods: &[ModCtx],
    mi: usize,
    t: usize,
    exports: &[(u32, u32, u32, FuncId)],
    table: &[(u64, u32)],
) -> bool {
    match mods[mi].imports[t] {
        Callee::Direct(fid) => {
            if mi < prog.modules.len() && t < prog.modules[mi].imports.len() {
                let im = prog.modules[mi].imports[t];
                let map = &mods[mi].atom_map;
                if (im.mod_atom as usize) < map.len() && (im.fun_atom as usize) < map.len() {
                    names_found(exports, table, (map[im.mod_atom as usize], map[im.fun_atom as usize], im.arity, fid))
                } else {
                    false
                }
            } else {
                false
            }
        }
        _ => true,
    }
}

fn append_nodes(pool: &mut Vec<LitNode>, nodes: &[LitNode]) {
    let mut i = 0;
    while i < nodes.len() {
        pool.push(nodes[i].clone());
        i += 1;
    }
}

fn assemble_program(
    atom_table: Vec<String>,
    functions: Vec<SsaFunction>,
    exports: Vec<(u32, u32, u32, FuncId)>,
    literals: Vec<LitNode>,
    on_load: Vec<FuncId>,
    records: Vec<SsaRecordDef>,
) -> SsaProgram {
    SsaProgram {
        atom_table,
        functions,
        exports,
        literals,
        on_load,
        records,
    }
}

// ---- The narrow certified build (fail-closed allowlist) ----

/// The BEAM opcodes the certified build accepts with an entry of the admission table
/// (`LiftAdmit.admittedSpecs`), beside the data and test opcodes (`data_opcode`): the narrow first closure, `label` 1,
/// `func_info` 2, `int_code_end` 3, the local calls `call` 4, `call_last` 5 and `call_only` 6,
/// `test_heap` 16, `return` 19, `jump` 61, `call_ext_only` 78, `line` 153,
/// and the FunT switch's `call_fun` 75 and `call_fun2` 178. `move`, `make_fun3`, the switches,
/// `is_function2` 115, `apply` 112 and `apply_last` 113 are `data_opcode`s.
/// Widening it means adding an opcode here only after its entry of the admission table is proved.
pub const CERTIFIED_OPCODES: [u16; 18] = [1, 2, 3, 4, 5, 6, 12, 13, 16, 18, 19, 61, 75, 78, 153, 172, 178, 179];

fn opcode_allowed(op: u16) -> bool {
    let mut found = false;
    let mut k = 0;
    while k < CERTIFIED_OPCODES.len() {
        if CERTIFIED_OPCODES[k] == op {
            found = true;
        }
        k += 1;
    }
    found
}

/// A label other than 0 (a test's fail label that names a block, not the exception edge).
fn nonzero_label(a: &BeamArg) -> bool {
    match a {
        BeamArg::Label(l) => *l != 0,
        _ => false,
    }
}

/// `call_fun2`'s function in the narrow fragment (`LiftAdmit.F0FunSrc`): an x register (plain or
/// typed), an atom, `[]` or a small integer; not a y register and not a module literal.
fn narrow_src_x(a: &BeamArg) -> bool {
    match a {
        BeamArg::XReg(_) | BeamArg::TypedReg { is_y: false, .. } | BeamArg::Atom(_) | BeamArg::Nil => true,
        BeamArg::LiteralInt(v) => small_fits(*v),
        _ => false,
    }
}

/// A scalar operand of a narrow instruction: `u`, an atom, `[]`, an integer, a plain x or y
/// register, a label, a module literal or the alloc list of a heap need. No float register and no
/// list of operands, so `compute_layout` counts
/// only x and y registers. Narrower than `LiftF0Rows.F0Leaf`, which also has an x register with a
/// type hint. A label or a literal stands only where the opcode's
/// operand kind spec has one: `validate_module` checks every operand against `OpInfo::spec`
/// (`check_spec`); among the opcodes checked here only `label`, the call target of `call` /
/// `call_last` / `call_only` and the target of `jump` take a label, only `call_fun2` a source (its shape
/// refuses a literal), and only the heap need of `test_heap` and `allocate_heap` (kind `M`) an alloc list,
/// whose entries `heap_need_ok` bounds.
fn narrow_arg(a: &BeamArg) -> bool {
    matches!(
        a,
        BeamArg::Unsigned(_)
            | BeamArg::Atom(_)
            | BeamArg::Nil
            | BeamArg::LiteralInt(_)
            | BeamArg::XReg(_)
            | BeamArg::YReg(_)
            | BeamArg::Label(_)
            | BeamArg::LiteralRef(_)
            | BeamArg::AllocList(_)
    )
}

// Reminder of a HARD GATE (lead and Fable, 12-17): `test_heap`'s alloc list is admitted, so erlc's
// closures reach the linear check, which refuses them, or the cut check, which takes them; the gate is at
// R-RT-MakeFun in `mach_verify/linear/table.rs` (`closure_rows::check_linked_keys_unique`).
fn narrow_args(args: &[BeamArg]) -> bool {
    let mut all = true;
    let mut k = 0;
    while k < args.len() {
        if !narrow_arg(&args[k]) {
            all = false;
        }
        k += 1;
    }
    all
}

/// One instruction of the narrow fragment: an allowed opcode, narrow operands, and the operand shape
/// of its admission-table entry (`LiftAdmit.admittedSpecs`): the frame instructions with unsigned
/// counts and `init_yregs` of plain Y registers. A `data_opcode` (`move`, the data, test, comparison and
/// switch opcodes, `make_fun3`, `trim`, the errors) takes `data_narrow`'s shape instead. The Y area is bounded by
/// `NarrowStackY` (`ny <= 1024`).
fn narrow_instr(ins: &crate::beam::BeamInstr) -> bool {
    if data_opcode(ins.opcode) {
        data_narrow(ins.opcode, &ins.args)
    } else if !opcode_allowed(ins.opcode) {
        false
    } else if ins.opcode == 172 {
        // `init_yregs [y...]` (`LiftAdmit.initYregsShape`): one list of plain Y registers.
        ins.args.len() == 1
            && match &ins.args[0] {
                BeamArg::List(items) => all_y(items),
                _ => false,
            }
    } else if ins.opcode == 178 {
        // `call_fun2 Tag Arity Func`: at most 255 arguments, the function a closure operand that is
        // not a module literal (`LiftAdmit.callFun2Shape`; a literal closure call is not admitted).
        // `Tag` and `Arity` stay `narrow_arg`, while `Func` may also be a typed X register.
        ins.args.len() == 3
            && narrow_arg(&ins.args[0])
            && narrow_arg(&ins.args[1])
            && arity_below(&ins.args[1])
            && narrow_src_x(&ins.args[2])
    } else if !narrow_args(&ins.args) {
        false
    } else if ins.opcode == 78 {
        // `call_ext_only Arity Import`: the arity is inside the X bank (`CALL-ARITY-BELOW`;
        // `validate` already bounds call arities by 255, restated here for the narrow scope).
        ins.args.len() == 2
            && match &ins.args[0] {
                BeamArg::Unsigned(n) => *n <= 255,
                _ => true,
            }
    } else if ins.opcode == 4 || ins.opcode == 6 {
        // `call Arity Label` / `call_only Arity Label` (`LiftAdmit.localCallShape`).
        ins.args.len() == 2 && arity_below(&ins.args[0]) && matches!(ins.args[1], BeamArg::Label(_))
    } else if ins.opcode == 75 {
        // `call_fun Arity`: at most 255 arguments (`LiftAdmit.callFunShape`).
        ins.args.len() == 1 && arity_below(&ins.args[0])
    } else if ins.opcode == 5 {
        // `call_last Arity Label N`: a local tail call after `deallocate N`
        // (`LiftAdmit.callLastShape`).
        ins.args.len() == 3
            && arity_below(&ins.args[0])
            && matches!(ins.args[1], BeamArg::Label(_))
            && matches!(ins.args[2], BeamArg::Unsigned(_))
    } else if ins.opcode == 61 {
        // `jump Label` (`LiftAdmit.jumpShape`).
        ins.args.len() == 1 && matches!(ins.args[0], BeamArg::Label(_))
    } else if ins.opcode == 12 {
        // `allocate StackNeed Live` (`LiftAdmit.twoUnsignedShape`).
        ins.args.len() == 2
            && matches!(ins.args[0], BeamArg::Unsigned(_))
            && matches!(ins.args[1], BeamArg::Unsigned(_))
    } else if ins.opcode == 13 {
        // `allocate_heap StackNeed HeapNeed Live`: a heap need in words or as an alloc list
        // (`LiftAdmit.allocateHeapShape`).
        ins.args.len() == 3
            && matches!(ins.args[0], BeamArg::Unsigned(_))
            && matches!(ins.args[1], BeamArg::Unsigned(_) | BeamArg::AllocList(_))
            && matches!(ins.args[2], BeamArg::Unsigned(_))
    } else if ins.opcode == 18 {
        // `deallocate N`.
        ins.args.len() == 1 && matches!(ins.args[0], BeamArg::Unsigned(_))
    } else if ins.opcode == 2 {
        // `func_info Module Function Arity`: an arity of at most 255 (`LiftAdmit.funcInfoShape`), the
        // bound `CALL-ARITY-BELOW` already places on the calls (`arity_below`; registered once there,
        // `proofs/scoreboard/ABI_ROWSAT.md`): OTP's own `MAX_ARG`, 0 hello88 functions refused. It
        // makes a function's parameters fit the X area whatever its Y area (`EntryArityF0`).
        ins.args.len() == 3 && arity_below(&ins.args[2])
    } else if ins.opcode == 179 {
        // `nif_start` (`LiftAdmit.nifStartShape`): no operands.
        ins.args.is_empty()
    } else {
        true
    }
}

/// The opcodes that move a term, build or read a tuple or a list cell, build a closure, test, compare
/// or switch on terms, trim the frame, call
/// another module, send a message, swap two registers or raise an error (`LiftAdmit.wideOps`): `move` 64, `make_fun3` 171,
/// `select_val` 59, `select_tuple_arity` 60, the comparisons 39..=44,
/// the type tests 45..=53, 55..=57, 77, 114, 115, 129 and `is_map` 156, `test_arity` 58, `is_tagged_tuple` 159, `get_list` 65, `get_tuple_element` 66,
/// `put_list` 69, `get_hd` 162, `get_tl` 163, `put_tuple2` 164, `put_map_assoc` 154, `put_map_exact` 155,
/// `has_map_fields` 157, `get_map_elements` 158, `trim` 136, `badmatch` 72, `if_end` 73,
/// `case_end` 74, `badrecord` 180, `update_record` 181, `swap` 169, the remote calls `call_ext` 7 and `call_ext_last` 8, `send` 20 and
/// the BIF instructions (`bif_opcode`). They take any operand `validate_module` accepts (typed registers,
/// literals and big integers too), but for the shapes `data_narrow` checks. `validate_module` bounds the
/// arity of a remote call by 255 and checks it against its import.
/// `apply` 112 is the dynamic call and `apply_last` 113 is the dynamic tail call.
#[allow(clippy::if_same_then_else)] // Separate arms: the shape Aeneas translates.
fn data_opcode(op: u16) -> bool {
    if bif_opcode(op) {
        true
    } else if op == 7 || op == 8 || op == 20 {
        true
    } else if op <= 26 {
        op >= 21
    } else if op <= 53 {
        op >= 39
    } else if op <= 60 {
        op >= 55
    } else if op >= 96 {
        data_opcode_high(op)
    } else {
        op == 64
            || op == 65
            || op == 66
            || op == 69
            || op == 72
            || op == 73
            || op == 74
            || op == 77
    }
}

fn data_opcode_high(op: u16) -> bool {
    op <= 102
        || op == 104
        || op == 105
        || op == 106
        || op == 107
        || op == 108
        || op == 112
        || op == 113
        || op == 114
        || op == 115
        || op == 129
        || op == 133
        || op == 136
        || op == 154
        || op == 155
        || op == 156
        || op == 157
        || op == 158
        || op == 159
        || op == 161
        || op == 162
        || op == 163
        || op == 164
        || op == 165
        || op == 166
        || op == 167
        || op == 168
        || op == 169
        || op == 170
        || op == 171
        || op == 173
        || op == 174
        || op == 175
        || op == 176
        || op == 177
        || op == 180
        || op == 181
        || op == 182
}

/// The BIF instructions: `bif0` 9, `bif1` 10, `bif2` 11, `bif3` 185, `gc_bif1` 124, `gc_bif2` 125 and
/// `gc_bif3` 152.
fn bif_opcode(op: u16) -> bool {
    op == OP_BIF0
        || op == OP_BIF1
        || op == OP_BIF2
        || op == OP_BIF3
        || op == OP_GC_BIF1
        || op == OP_GC_BIF2
        || op == OP_GC_BIF3
}

/// The fail label of a BIF instruction whose error is raised: 0.
fn zero_label(a: &BeamArg) -> bool {
    match a {
        BeamArg::Label(l) => *l == 0,
        _ => false,
    }
}

/// The operand shapes the proofs read of a `data_opcode`: a non-zero fail label for the comparisons
/// (39..=44), `is_atom` 48, `is_nil` 52, `is_nonempty_list` 56, `is_tuple` 57, `is_map` 156 and
/// `test_arity` 58 (`LiftAdmit.failShape`), the pairs of a switch (`select_val_narrow`), the free variables
/// of `make_fun3` (`make_fun_narrow`), the pairs or keys of the map opcodes (`put_map_narrow`,
/// `map_keys_narrow`, `get_map_narrow`), the size and pairs of `update_record` (`update_record_narrow`), an arity of `test_arity` that fits a `u32`
/// (`LiftAdmit.testArityShape`), elements of `put_tuple2` that are sources
/// (`LiftAdmit.putTupleShape`), and a label fail operand of a BIF instruction with operands
/// (`LiftAdmit.labelFailShape`: `0` raises or enters a `try` handler, a non-zero label jumps
/// through a parameterless trampoline to that label's block, `LiftB0BifTrampoline`). `validate_module`
/// (`narrowed_positions`) already bounds the arity of `test_arity`; it is checked again here so that
/// the shape follows from this check alone.
fn data_narrow(op: u16, args: &[BeamArg]) -> bool {
    if op == OP_BIF0 || op == 7 || op == 8 || op == 20 {
        true
    } else if op == 21 || op == 22 {
        args.is_empty()
    } else if op == 23 || op == 26 {
        args.len() == 2 && nonzero_label(&args[0])
    } else if op == 24 || op == 25 {
        args.len() == 1 && nonzero_label(&args[0])
    } else if bif_opcode(op) {
        args.len() >= 4 && matches!(args[0], BeamArg::Label(_))
    } else if op <= 44 {
        args.len() == 3 && nonzero_label(&args[0])
    } else if op == 48 || op == 52 || op == 56 || op == 57 || op == 156 {
        args.len() == 2 && nonzero_label(&args[0])
    } else if op == 58 {
        args.len() == 3
            && nonzero_label(&args[0])
            && match &args[2] {
                BeamArg::Unsigned(n) => *n <= u32::MAX as u64,
                _ => false,
            }
    } else if op == 59 || op == 60 {
        select_val_narrow(args)
    } else if op == 164 {
        args.len() == 2
            && match &args[1] {
                BeamArg::List(items) => all_sources(items),
                _ => false,
            }
    } else if op == 171 {
        make_fun_narrow(args)
    } else if op < 96 {
        true
    } else if op <= 102 {
        float_narrow(op, args)
    } else {
        data_narrow_high(op, args)
    }
}

/// Operand shape checks for high `data_opcode`s (`154..=181`).
fn data_narrow_high(op: u16, args: &[BeamArg]) -> bool {
    if op == 154 || op == 155 {
        put_map_narrow(args)
    } else if op == 157 {
        map_keys_narrow(args)
    } else if op == 158 {
        get_map_narrow(args)
    } else if op == 133 || op == 161 {
        args.is_empty()
    } else if op == 165 || op == 167 {
        args.len() == 3
    } else if op == 168 {
        args.len() == 2
    } else if op == 166 || op == 170 {
        args.len() == 4
    } else if op == 173 {
        args.len() == 2
    } else if op == 174 || op == 175 || op == 176 {
        args.len() == 1
    } else if op == 177 {
        bs_create_bin_narrow(args)
    } else if op == 181 {
        update_record_narrow(args)
    } else if op == 182 {
        bs_match_narrow(args)
    } else {
        true
    }
}

/// The operand shape of `bs_match` (182): fail label, context register, and command list
/// (command contents are checked by `fragment_shape_ok` / `S5`).
fn bs_match_narrow(args: &[BeamArg]) -> bool {
    args.len() == 3 && nonzero_label(&args[0]) && matches!(args[2], BeamArg::List(_))
}

/// The operand shapes of the float opcodes `96..=102`: two operands for `fmove` (96) and `fconv`
/// (97), fail label `0` and three operands for `fnegate` (102), and fail label `0` and four
/// operands for `fadd`/`fsub`/`fmul`/`fdiv` (98..=101).
fn float_narrow(op: u16, args: &[BeamArg]) -> bool {
    if op == 96 || op == 97 {
        args.len() == 2
    } else if op == 102 {
        args.len() == 3 && zero_label(&args[0])
    } else {
        args.len() == 4 && zero_label(&args[0])
    }
}

/// Every item is a source operand (`beam::validate::is_source`).
fn all_sources(items: &[BeamArg]) -> bool {
    let mut all = true;
    let mut k = 0;
    while k < items.len() {
        if !source_operand(&items[k]) {
            all = false;
        }
        k += 1;
    }
    all
}

/// `make_fun3 Index Dst [Free...]` (`LiftAdmit.makeFunWideShape`): a FunT index, a destination (any
/// register, checked by `validate_module`) and a list of sources (the free variables).
fn make_fun_narrow(args: &[BeamArg]) -> bool {
    args.len() == 3
        && matches!(args[0], BeamArg::Unsigned(_))
        && match &args[2] {
            BeamArg::List(l) => all_sources(l),
            _ => false,
        }
}

/// The operands of `put_map_assoc` / `put_map_exact` `Fail Map Dst Live [Key, Value, ...]`
/// (`LiftAdmit.putMapShape`): fail label 0, so an error is raised (a guard's failure edge is not
/// admitted), and at least one pair of sources.
fn put_map_narrow(args: &[BeamArg]) -> bool {
    args.len() == 5
        && zero_label(&args[0])
        && match &args[4] {
            BeamArg::List(l) => l.len() >= 2 && l.len() % 2 == 0 && all_sources(l),
            _ => false,
        }
}

/// The operands of `has_map_fields Fail Map [Key, ...]` (`LiftAdmit.mapKeysShape`): a real label and
/// 1 to 15 sources, the keys one runtime call takes.
fn map_keys_narrow(args: &[BeamArg]) -> bool {
    args.len() == 3
        && nonzero_label(&args[0])
        && match &args[2] {
            BeamArg::List(l) => !l.is_empty() && l.len() <= 15 && all_sources(l),
            _ => false,
        }
}

/// The operands of `get_map_elements Fail Map [Key, Dst, ...]` (`LiftAdmit.getMapShape`): a real label
/// and at least one pair of a source and a register.
fn get_map_narrow(args: &[BeamArg]) -> bool {
    args.len() == 3
        && nonzero_label(&args[0])
        && match &args[2] {
            BeamArg::List(l) => map_pairs_narrow(l),
            _ => false,
        }
}

/// The items are a source and a register in turn, at least one pair.
fn map_pairs_narrow(items: &[BeamArg]) -> bool {
    let mut all = items.len() % 2 == 0 && items.len() >= 2;
    let mut k = 0;
    while k < items.len() {
        if k % 2 == 0 {
            if !source_operand(&items[k]) {
                all = false;
            }
        } else if !reg_subject(&items[k]) {
            all = false;
        }
        k += 1;
    }
    all
}

/// The operands of `bs_create_bin Fail Heap Live Unit Dst [Seg...]`
/// (`LiftAdmit.bsCreateBinShape`): fail label 0, so an error is raised, an unsigned live count,
/// a unit fitting a `u32`, and a segment list whose length is a multiple of 6.
fn bs_create_bin_narrow(args: &[BeamArg]) -> bool {
    args.len() == 6
        && zero_label(&args[0])
        && matches!(args[2], BeamArg::Unsigned(_))
        && match &args[3] {
            BeamArg::Unsigned(u) => *u <= u32::MAX as u64,
            _ => false,
        }
        && match &args[5] {
            BeamArg::List(l) => l.len() % 6 == 0,
            _ => false,
        }
}

/// The operands of `update_record Hint Size Src Dst [Pos, Val, ...]`
/// (`LiftAdmit.updateRecordShape`): an atom hint, a size fitting a `u32`, a source operand and at
/// least one pair of a 1-based position within `size` and a source value.
fn update_record_narrow(args: &[BeamArg]) -> bool {
    args.len() == 5
        && matches!(args[0], BeamArg::Atom(_))
        && match &args[1] {
            BeamArg::Unsigned(size) => {
                *size <= u32::MAX as u64
                    && source_operand(&args[2])
                    && match &args[4] {
                        BeamArg::List(l) => update_record_pairs_narrow(l, *size),
                        _ => false,
                    }
            }
            _ => false,
        }
}

/// The items are a 1-based position within `size` (`Unsigned`) and a source operand in turn, at
/// least one pair.
fn update_record_pairs_narrow(items: &[BeamArg], size: u64) -> bool {
    let mut all = items.len() % 2 == 0 && items.len() >= 2;
    let mut k = 0;
    while k < items.len() {
        if k % 2 == 0 {
            if !update_record_pos(&items[k], size) {
                all = false;
            }
        } else if !source_operand(&items[k]) {
            all = false;
        }
        k += 1;
    }
    all
}

/// A 1-based tuple position within `size` (`Unsigned`).
fn update_record_pos(a: &BeamArg, size: u64) -> bool {
    match a {
        BeamArg::Unsigned(pos) => *pos >= 1 && *pos <= size,
        _ => false,
    }
}

/// A source operand (`Frontend.IsSource`).
fn source_operand(a: &BeamArg) -> bool {
    crate::beam::is_source_arg(a)
}

/// `select_val` / `select_tuple_arity Src Fail [Key, Label, ...]` (`LiftAdmit.selectWideShape`): a register
/// subject (`reg_subject`), a non-zero fail label, and a list of at least two key / label pairs whose keys have
/// `switch_key_shape` and whose labels are non-zero (each names a block; `select_pairs_narrow`).
fn select_val_narrow(args: &[BeamArg]) -> bool {
    args.len() == 3
        && reg_subject(&args[0])
        && nonzero_label(&args[1])
        && match &args[2] {
            BeamArg::List(l) => select_pairs_narrow(l),
            _ => false,
        }
}

/// A select's subject (`Frontend.IsReg`): an x or y register, plain or with a type hint. The hint is
/// not read: `lift::rid` and the register bounds treat a `TypedReg` as its register.
fn reg_subject(a: &BeamArg) -> bool {
    matches!(a, BeamArg::XReg(_) | BeamArg::YReg(_) | BeamArg::TypedReg { .. })
}

/// An even number of items, at least two pairs: every key (even position) has `switch_key_shape`,
/// every label (odd position) is a non-zero label. Scope narrowing (`SELECT-ONE-PAIR`): a one-pair
/// `select_val` lowers by its fallthrough pc (`CoreToFullSsa.lowerSelect`), so it stays outside, and
/// `refused_block` refuses every one-case switch, so a one-pair `select_tuple_arity` does too.
fn select_pairs_narrow(items: &[BeamArg]) -> bool {
    let mut all = items.len() % 2 == 0 && items.len() >= 4;
    let mut k = 0;
    while k < items.len() {
        if k % 2 == 0 {
            if !switch_key_shape(&items[k]) {
                all = false;
            }
        } else if !nonzero_label(&items[k]) {
            all = false;
        }
        k += 1;
    }
    all
}

/// Every operand of the list is a plain Y register.
fn all_y(items: &[BeamArg]) -> bool {
    let mut all = true;
    let mut k = 0;
    while k < items.len() {
        if !matches!(items[k], BeamArg::YReg(_)) {
            all = false;
        }
        k += 1;
    }
    all
}

/// An unsigned call arity of at most 255 (`CALL-ARITY-BELOW`).
fn arity_below(a: &BeamArg) -> bool {
    match a {
        BeamArg::Unsigned(n) => *n <= 255,
        _ => false,
    }
}

/// Index of the first module with an instruction outside the narrow fragment (`len` if none). A
/// literal table is accepted: every literal of it converts (`DECODE-LIT-TOTAL`: the lifter resolves
/// its atoms, `module_literals_keys_narrow` its shapes), so a `move {literal, i}` reads a value.
#[allow(clippy::len_zero)] // `Vec::is_empty` is outside the Aeneas subset.
fn first_wide_module(prog: &BeamProgram) -> usize {
    let mut bad = prog.modules.len();
    let mut i = 0;
    while i < prog.modules.len() {
        // A label table entry stores a block index as `u32` (`ENTRY-LIFT-F0` width): at most
        // `u32::MAX` instructions, so at most that many blocks.
        if prog.modules[i].code.len() > u32::MAX as usize {
            bad = i;
        }
        let code = &prog.modules[i].code;
        let mut j = 0;
        while bad == prog.modules.len() && j < code.len() {
            if narrow_instr(&code[j]) {
                j += 1;
            } else {
                bad = i;
                j = code.len();
            }
        }
        if bad < prog.modules.len() {
            i = prog.modules.len();
        } else {
            i += 1;
        }
    }
    bad
}

/// `erlang:'!'/2` called through the builtin path with an exception edge: a `send` inside an
/// active try handler (`RECV-SEND-CAUGHT`; the lifter emits `SsaInstr::Send` outside handlers).
fn caught_send(lifted: &SsaProgram, mod_atom: u32, fun_atom: u32, caught: bool) -> bool {
    caught
        && (mod_atom as usize) < lifted.atom_table.len()
        && (fun_atom as usize) < lifted.atom_table.len()
        && lifted.atom_table[mod_atom as usize] == "erlang"
        && lifted.atom_table[fun_atom as usize] == "!"
}

/// `erlang:apply/2` or `erlang:apply/3` as a builtin tail call (`IMPORT-NO-APPLY-BIF`): the lifter
/// resolves it to `Callee::Bif` (`is_otp_bif`), but the runtime expands `apply` itself rather than
/// through its builtin table, so the narrow build's import facts do not cover it.
fn apply_bif(lifted: &SsaProgram, mod_atom: u32, fun_atom: u32, arity: usize) -> bool {
    (arity == 2 || arity == 3)
        && (mod_atom as usize) < lifted.atom_table.len()
        && (fun_atom as usize) < lifted.atom_table.len()
        && lifted.atom_table[mod_atom as usize] == "erlang"
        && lifted.atom_table[fun_atom as usize] == "apply"
}

/// An instruction the narrow build refuses after lifting: a builtin call of `erlang:apply/2` or `/3` (the
/// runtime unwraps those before the export table, `resolve_call`), a caught `send`, or a float
/// constant that is not finite. A dynamic `apply` (`CallApply`, `TailCallApply`) is kept. A direct call
/// (`CallDirect`, `TailCallDirect`) names a function of the program itself (`FuncId`, resolved by
/// the lifter to a local or in-program export), so it is kept, across modules too, unless its
/// callee's name resolves BIF first (`bif_named_callee`); so is a closure (`MakeFun`).
fn refused_instr(lifted: &SsaProgram, val_types: &[ValType], ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::CallDirect { callee, .. } => bif_named_callee(lifted, *callee),
        SsaInstr::MakeFun { callee, .. } => bif_named_callee(lifted, *callee),
        SsaInstr::ConstSmall { dst, .. } => {
            let d = dst.0 as usize;
            if d < val_types.len() {
                !matches!(val_types[d], ValType::Term)
            } else {
                true
            }
        }
        SsaInstr::Prim {
            dsts,
            op:
                PrimOp::Cmp(_)
                | PrimOp::TypeTest(_)
                | PrimOp::IsFunctionArity
                | PrimOp::TestArity(_)
                | PrimOp::IsTaggedTuple { .. }
                | PrimOp::HasMapFields
                | PrimOp::BsEnsureAtLeast { .. }
                | PrimOp::BsEnsureExactly { .. },
            fail,
            ..
        } => {
            // A comparison, a type, arity or tagged-tuple test, a map key test, or a bs_match
            // length test: one `Bool` destination and no exception edge (`LiftHopF0Reference.CmpTyped`,
            // `LiftBsMatchSemantics`).
            !cmp_row_ok(val_types, dsts, fail.is_none())
        }
        SsaInstr::Prim {
            dsts,
            op: PrimOp::BsEqual { bits, .. },
            fail,
            ..
        } => *bits > 64 || !cmp_row_ok(val_types, dsts, fail.is_none()),
        SsaInstr::ConstLiteral { dst, lit } => {
            // A module literal's constant (`move {literal, i}`): a `Term` value of a pool node
            // (`LiftHopF0Reference.LiteralsLinked`).
            let d = dst.0 as usize;
            if d < val_types.len() && (*lit as usize) < lifted.literals.len() {
                !matches!(val_types[d], ValType::Term)
            } else {
                true
            }
        }
        SsaInstr::CallBif {
            mod_atom,
            fun_atom,
            args,
            exc,
            ..
        } => {
            caught_send(lifted, *mod_atom, *fun_atom, exc.is_some())
                || apply_bif(lifted, *mod_atom, *fun_atom, args.len())
        }
        // A float constant that is an infinity or a NaN: no Erlang float is one (`FLOAT-FINITE`).
        SsaInstr::ConstFloatBits { bits, .. } => !float_bits_finite(*bits),
        // Map writes, record updates, and map reads may carry a failure edge
        // (`LiftF0Compact.F0Emit`, `NarrowExtLink.TailPrimRow`).
        SsaInstr::Prim {
            op: PrimOp::MapPutAssoc | PrimOp::MapPutExact | PrimOp::UpdateRecord { .. },
            ..
        } => false,
        SsaInstr::Prim {
            dsts,
            op: PrimOp::BsInitWritable,
            args,
            fail,
        } => !(fail.is_none() && args.len() == 1 && dsts.len() == 1 && one_term_val(val_types, dsts)),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::RawRaise,
            args,
            ..
        } => !(args.len() == 3 && dsts.len() == 1 && one_term_val(val_types, dsts)),
        SsaInstr::Prim {
            op: PrimOp::BsCreateBin { segments, .. },
            args,
            fail,
            ..
        } => fail.is_some() || !bs_create_bin_row_ok(segments, args.len()),
        SsaInstr::Prim {
            op: PrimOp::MapGetElements,
            fail,
            ..
        } => fail.is_none(),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::GetException,
            args,
            fail,
        } => {
            if fail.is_none() && args.is_empty() && dsts.len() == 3 {
                !three_term_vals(val_types, dsts)
            } else {
                true
            }
        }
        SsaInstr::Prim {
            dsts,
            op: PrimOp::RecvNext | PrimOp::RecvTimeout,
            args,
            fail,
        } => !(fail.is_none() && args.is_empty() && dsts.is_empty()),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::CheckTimeout | PrimOp::RecvMarkerUse | PrimOp::RecvMarkerClear,
            args,
            fail,
        } => !(fail.is_none() && args.len() == 1 && dsts.is_empty()),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::RecvMarkerBind,
            args,
            fail,
        } => !(fail.is_none() && args.len() == 2 && dsts.is_empty()),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::RecvMarkerReserve,
            args,
            fail,
        } => {
            if fail.is_none() && args.is_empty() && dsts.len() == 1 {
                !one_term_val(val_types, dsts)
            } else {
                true
            }
        }
        SsaInstr::Prim {
            dsts,
            op: PrimOp::FloatBox,
            args,
            fail,
        } => {
            if fail.is_none() && args.len() == 1 && dsts.len() == 1 {
                !one_term_val(val_types, dsts)
            } else {
                true
            }
        }
        SsaInstr::Prim {
            dsts,
            op: PrimOp::FloatUnbox,
            args,
            fail,
        } => {
            if fail.is_none() && args.len() == 1 && dsts.len() == 1 {
                !one_f64_val(val_types, dsts)
            } else {
                true
            }
        }
        SsaInstr::Prim {
            dsts,
            op: PrimOp::FloatFromTerm,
            args,
            ..
        } => {
            if args.len() == 1 && dsts.len() == 1 {
                !one_f64_val(val_types, dsts)
            } else {
                true
            }
        }
        SsaInstr::Prim {
            dsts,
            op: PrimOp::FloatArith(super::FloatOp::Neg),
            args,
            ..
        } => {
            if args.len() == 1 && dsts.len() == 1 {
                !one_f64_val(val_types, dsts)
            } else {
                true
            }
        }
        SsaInstr::Prim {
            dsts,
            op:
                PrimOp::FloatArith(
                    super::FloatOp::Add
                    | super::FloatOp::Sub
                    | super::FloatOp::Mul
                    | super::FloatOp::Div,
                ),
            args,
            ..
        } => {
            if args.len() == 2 && dsts.len() == 1 {
                !one_f64_val(val_types, dsts)
            } else {
                true
            }
        }
        SsaInstr::Prim {
            dsts,
            op: PrimOp::ReRaise,
            args,
            ..
        } => !(dsts.is_empty() && args.len() == 2),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::BsStartMatch | PrimOp::BsGetTail,
            args,
            ..
        } => !(args.len() == 1 && dsts.len() == 1 && one_term_val(val_types, dsts)),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::BsGetPosition,
            args,
            fail,
        } => !(fail.is_none() && args.len() == 1 && dsts.len() == 1 && one_term_val(val_types, dsts)),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::BsSetPosition,
            args,
            fail,
        } => !(fail.is_none() && dsts.is_empty() && args.len() == 2),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::BsGet { kind, flags, .. },
            args,
            ..
        } => {
            let kind_ok = match kind {
                super::BsKind::Integer
                | super::BsKind::Binary
                | super::BsKind::Utf8
                | super::BsKind::Utf16
                | super::BsKind::Utf32 => true,
                super::BsKind::Float => (*flags & 0x100) == 0,
                super::BsKind::String | super::BsKind::Append | super::BsKind::PrivateAppend => false,
            };
            let is_utf = matches!(
                kind,
                super::BsKind::Utf8 | super::BsKind::Utf16 | super::BsKind::Utf32
            );
            let args_ok = args.len() == 2 || (is_utf && args.len() == 1);
            !(kind_ok && args_ok && dsts.len() == 1 && one_term_val(val_types, dsts))
        }
        SsaInstr::Prim {
            dsts,
            op: PrimOp::BsSkip { kind, .. },
            args,
            ..
        } => {
            let kind_ok = matches!(
                kind,
                super::BsKind::Integer
                    | super::BsKind::Utf8
                    | super::BsKind::Utf16
                    | super::BsKind::Utf32
            );
            let is_utf = matches!(
                kind,
                super::BsKind::Utf8 | super::BsKind::Utf16 | super::BsKind::Utf32
            );
            let args_ok = args.len() == 2 || (is_utf && args.len() == 1);
            !(kind_ok && dsts.is_empty() && args_ok)
        }
        // Any other primitive row (`Prim`): only the `-nifs` stub's query row (`nif_query_row`),
        // which no admitted opcode produces until `nif_start` (179) is admitted (NIFSTART-ADMIT).
        // With the arms above, every kept `Prim` row is a query, comparison, test, map,
        // `BsCreateBin`, `bs_match`, `GetException`, `ReRaise`, or `receive` row
        // (`LiftHopF0Reference.refFunctionNif_of_rows` reads this).
        SsaInstr::Prim {
            dsts,
            op,
            args,
            fail,
        } => !nif_query_row(val_types, dsts, op, args, fail.is_none()),
        _ => false,
    }
}

/// Whether one `BsCreateBin` segment descriptor converts in `CoreToFullSsa.createBinWithUtf`.
fn bs_create_bin_seg_ok(seg: &super::BsSegment) -> bool {
    match seg.kind {
        super::BsKind::String => {
            let unit = if seg.unit == 0 { 1u64 } else { seg.unit as u64 };
            let len = seg.bytes.len() as u64;
            if len > u32::MAX as u64 {
                false
            } else {
                (len * 8) % unit == 0
            }
        }
        _ => true,
    }
}

/// Number of operands one `BsCreateBin` segment descriptor consumes (`0` for `String`, `2` otherwise).
fn bs_create_bin_seg_arity(seg: &super::BsSegment) -> usize {
    match seg.kind {
        super::BsKind::String => 0,
        _ => 2,
    }
}

/// Whether `PrimOp::BsCreateBin`'s segments and operand count convert in
/// `CoreToFullSsa.createBinWithUtf`: each `String` segment fits in `u32` bytes and has bit length
/// divisible by `max(1, unit)`, and every other segment takes two operands (value and size).
fn bs_create_bin_row_ok(segments: &[super::BsSegment], args_len: usize) -> bool {
    let mut need: usize = 0;
    let mut ok = true;
    let mut k = 0;
    while k < segments.len() {
        let seg = &segments[k];
        if !bs_create_bin_seg_ok(seg) {
            ok = false;
        }
        let arity = bs_create_bin_seg_arity(seg);
        if need <= usize::MAX - arity {
            need += arity;
        } else {
            ok = false;
        }
        k += 1;
    }
    ok && need == args_len
}

/// Whether the double with these bits is finite: its exponent field is not all ones. An Erlang float
/// is always finite; `beam::etf` refuses any other in a literal chunk, but a float operand of the
/// code chunk (`beam::reader`) is not checked there.
fn float_bits_finite(bits: u64) -> bool {
    (bits >> 52) & 0x7FF != 0x7FF
}

/// All three destinations of `GetException` are in bounds and typed `Term`.
fn three_term_vals(val_types: &[ValType], dsts: &[ValId]) -> bool {
    let d0 = dsts[0].0 as usize;
    let d1 = dsts[1].0 as usize;
    let d2 = dsts[2].0 as usize;
    if d0 < val_types.len() && d1 < val_types.len() && d2 < val_types.len() {
        matches!(val_types[d0], ValType::Term)
            && matches!(val_types[d1], ValType::Term)
            && matches!(val_types[d2], ValType::Term)
    } else {
        false
    }
}

/// The single destination of `RecvMarkerReserve` or `FloatBox` is in bounds and typed `Term`.
fn one_term_val(val_types: &[ValType], dsts: &[ValId]) -> bool {
    let d0 = dsts[0].0 as usize;
    if d0 < val_types.len() {
        matches!(val_types[d0], ValType::Term)
    } else {
        false
    }
}

/// The single destination of a float primitive is in bounds and typed `F64`.
fn one_f64_val(val_types: &[ValType], dsts: &[ValId]) -> bool {
    let d0 = dsts[0].0 as usize;
    if d0 < val_types.len() {
        matches!(val_types[d0], ValType::F64)
    } else {
        false
    }
}

/// The `-nifs` stub's query row (`lift.rs` `lift_nif_start`): `loaded = NifStart [M, F, A]` with no
/// exception edge and one `Bool` destination (`CoreToFullSsa.NifStartQuery`).
fn nif_query_row(
    val_types: &[ValType],
    dsts: &[ValId],
    op: &PrimOp,
    args: &[ValId],
    edge_free: bool,
) -> bool {
    if !edge_free || args.len() != 3 || dsts.len() != 1 || !matches!(op, PrimOp::NifStart) {
        false
    } else {
        let d = dsts[0].0 as usize;
        d < val_types.len() && matches!(val_types[d], ValType::Bool)
    }
}

/// A comparison or test row's destinations: exactly one, typed `Bool`, and no exception edge.
fn cmp_row_ok(val_types: &[ValType], dsts: &[ValId], no_fail: bool) -> bool {
    if no_fail && dsts.len() == 1 {
        let d = dsts[0].0 as usize;
        d < val_types.len() && matches!(val_types[d], ValType::Bool)
    } else {
        false
    }
}

/// A direct call's callee (`CallDirect`, `TailCallDirect`) or a closure's function (`MakeFun`) whose
/// own name (its module, function and arity) is shadowed (`export_shadowed`: BIF first, or an `is_override_shadowed` override), or a
/// callee outside the program's functions (fail-closed). OTP's loader replaces a BIF's stub by the
/// BIF (and rewrites `erlang:hibernate/0`'s recursive stub), so a local call to such a function
/// would run the BIF under OTP and the stub's body here (`LOCAL-CALL-BIF-STUB`), and so would a call
/// of `fun f/1` over it, for which `erlc` makes a closure of the stub itself. A cross-module
/// direct call never names such a function (`visible_exports` drops its export), so this refuses
/// the local calls to it. Scope narrowing: for the direct-BIF overrides of Erlang wrappers
/// (`DIRECT_FAST_BIFS`, `erlang:system_monitor/0,1,2`) OTP runs the module's Erlang code too, so
/// those local calls are refused without a mismatch (hello88: `binary:bin_to_list/2,3`).
fn bif_named_callee(lifted: &SsaProgram, callee: FuncId) -> bool {
    let c = callee.0 as usize;
    if c < lifted.functions.len() {
        let f = &lifted.functions[c];
        let m = f.mod_atom as usize;
        let n = f.fun_atom as usize;
        if f.id == callee && m < lifted.atom_table.len() && n < lifted.atom_table.len() {
            export_shadowed(&lifted.atom_table[m], &lifted.atom_table[n], f.arity as u32)
        } else {
            true
        }
    } else {
        true
    }
}

/// Every id of `ids` names a pool node before node `k`.
fn ids_below(ids: &[u32], k: usize) -> bool {
    let mut all = true;
    let mut j = 0;
    while j < ids.len() {
        if ids[j] as usize >= k {
            all = false;
        }
        j += 1;
    }
    all
}

/// A pool node the reference translation converts once its children have
/// (`CoreToFullSsa.literalNode`): every child an earlier node, a map with as many keys as values,
/// a bitstring within its bytes, a finite float (`FLOAT-FINITE`), no native record, and no export fun `fun erlang:apply/2,3`
/// (`RowSem.applyFun` has no successor for it, APPLY-VIA-CALLFUN-MACH; LIT-POOL-NO-APPLY-FUN).
fn pool_node_narrow(lifted: &SsaProgram, node: &LitNode, k: usize) -> bool {
    match node {
        LitNode::Tuple(ids) => ids_below(ids, k),
        LitNode::Cons { head, tail } => (*head as usize) < k && (*tail as usize) < k,
        LitNode::Map { keys, values } => {
            keys.len() == values.len() && ids_below(keys, k) && ids_below(values, k)
        }
        LitNode::Binary { bytes, bit_size } => *bit_size <= (bytes.len() as u64) * 8,
        LitNode::FloatBits(bits) => float_bits_finite(*bits),
        LitNode::NativeRecord { .. } => false,
        LitNode::ExternalFun {
            mod_atom,
            fun_atom,
            arity,
        } => pool_fun_narrow(lifted, *mod_atom, *fun_atom, *arity),
        _ => true,
    }
}

/// An export-fun pool node other than `fun erlang:apply/2,3`.
// Literal `false` / `true` branches rather than `!apply_bif(..)`: AGENTS.md §1.3 (a negated-bool
// branch return hits Aeneas's `Prop` extraction bug).
#[allow(clippy::needless_bool)]
fn pool_fun_narrow(lifted: &SsaProgram, mod_atom: u32, fun_atom: u32, arity: u32) -> bool {
    if apply_bif(lifted, mod_atom, fun_atom, arity as usize) {
        false
    } else {
        true
    }
}

/// Whether the integer node `Small(v)` may be the same value as node `y`: a small is compared
/// by value; a bignum is possibly any integer (`CoreToFullSsa.literalNode` reads it by value).
fn small_same(v: i64, y: &LitNode) -> bool {
    match y {
        LitNode::Small(w) => v == *w,
        LitNode::BigInt { .. } => true,
        _ => false,
    }
}

/// Whether a bignum node may be the same value as node `y`: as any integer.
// A `match` with literal results, the form Aeneas extracts (as in beam/validate.rs).
#[allow(clippy::match_like_matches_macro)]
fn big_same(y: &LitNode) -> bool {
    match y {
        LitNode::Small(_) => true,
        LitNode::BigInt { .. } => true,
        _ => false,
    }
}

/// Whether two bitstrings may be the same: equal sizes and equal whole bytes. A trailing partial
/// byte is not compared (its unused bits are free), so it counts as possibly the same.
fn bits_same(a: &[u8], sa: u64, b: &[u8], sb: u64) -> bool {
    if sa != sb {
        return false;
    }
    let whole = (sa / 8) as usize;
    if whole > a.len() || whole > b.len() {
        return true;
    }
    let mut same = true;
    let mut i = 0;
    while i < whole {
        if a[i] != b[i] {
            same = false;
        }
        i += 1;
    }
    same
}

/// Queue the child pairs `(xs[i], ys[i])` of nodes `x` and `y` and say whether they may be the
/// same: unequal arities are not; a child not before its parent stops the walk as possibly the
/// same (every queued pair then names earlier nodes, so `lit_same` ends).
fn children_push(xs: &[u32], x: u32, ys: &[u32], y: u32, work: &mut Vec<(u32, u32)>) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    let mut ordered = true;
    let mut i = 0;
    while i < xs.len() {
        if xs[i] >= x || ys[i] >= y {
            ordered = false;
        }
        i += 1;
    }
    if ordered {
        let mut j = 0;
        while j < xs.len() {
            work.push((xs[j], ys[j]));
            j += 1;
        }
    }
    true
}

/// One step of `lit_same` on nodes `x` and `y` (both in the pool): whether they may be the same
/// on their own fields, their child pairs queued on `work`.
#[allow(clippy::match_like_matches_macro)]
fn node_same_push(pool: &[LitNode], x: u32, y: u32, work: &mut Vec<(u32, u32)>) -> bool {
    let ny = &pool[y as usize];
    match &pool[x as usize] {
        LitNode::Small(v) => small_same(*v, ny),
        LitNode::BigInt { .. } => big_same(ny),
        LitNode::Atom(p) => match ny {
            LitNode::Atom(q) => *p == *q,
            _ => false,
        },
        LitNode::Nil => match ny {
            LitNode::Nil => true,
            _ => false,
        },
        LitNode::FloatBits(p) => match ny {
            LitNode::FloatBits(q) => *p == *q,
            _ => false,
        },
        LitNode::Tuple(xs) => match ny {
            LitNode::Tuple(ys) => children_push(xs, x, ys, y, work),
            _ => false,
        },
        LitNode::Cons { head, tail } => match ny {
            LitNode::Cons {
                head: head2,
                tail: tail2,
            } => {
                let xs = [*head, *tail];
                let ys = [*head2, *tail2];
                children_push(&xs, x, &ys, y, work)
            }
            _ => false,
        },
        LitNode::Binary { bytes, bit_size } => match ny {
            LitNode::Binary {
                bytes: bytes2,
                bit_size: bit_size2,
            } => bits_same(bytes, *bit_size, bytes2, *bit_size2),
            _ => false,
        },
        // A map denotes its bindings (`FullVal.canonPairs`), not their order: two maps are
        // possibly the same.
        LitNode::Map { .. } => match ny {
            LitNode::Map { .. } => true,
            _ => false,
        },
        LitNode::ExternalFun {
            mod_atom,
            fun_atom,
            arity,
        } => match ny {
            LitNode::ExternalFun {
                mod_atom: m2,
                fun_atom: f2,
                arity: a2,
            } => *mod_atom == *m2 && *fun_atom == *f2 && *arity == *a2,
            _ => false,
        },
        LitNode::NativeRecord { .. } => true,
    }
}

/// Whether pool nodes `a` and `b` may denote the same value (fail-closed: `true` whenever
/// `CoreToFullSsa.literalNode` gives them the same value with nested maps' bindings unordered).
/// Iterative over a work list of node pairs (no recursion over the literal's depth).
fn lit_same(pool: &[LitNode], a: u32, b: u32) -> bool {
    let mut work: Vec<(u32, u32)> = Vec::new();
    work.push((a, b));
    let mut same = true;
    let mut i = 0;
    while same && i < work.len() {
        let (x, y) = work[i];
        i += 1;
        if x != y && (x as usize) < pool.len() && (y as usize) < pool.len() {
            same = node_same_push(pool, x, y, &mut work);
        }
    }
    same
}

/// Whether pool node `k`, if a map, has pairwise distinct keys (`lit_same` false on every pair):
/// the compiler's literal area owes `FullRepr.flatMap`'s `ks.Nodup` for a literal map (OTP 29
/// `dec_term` rejects a repeated map key too).
fn map_keys_distinct(pool: &[LitNode], k: usize) -> bool {
    match &pool[k] {
        LitNode::Map { keys, .. } => {
            let mut distinct = true;
            let mut i = 0;
            while i < keys.len() && distinct {
                let mut j = i + 1;
                while j < keys.len() && distinct {
                    distinct = !lit_same(pool, keys[i], keys[j]);
                    j += 1;
                }
                i += 1;
            }
            distinct
        }
        _ => true,
    }
}

/// Index of the first pool node outside `pool_node_narrow` or naming a map key twice
/// (`map_keys_distinct`; `len` if none): the whole pool then converts, in order
/// (`CoreToFullSsa.literalTable`), every literal map with distinct keys.
fn first_wide_pool_node(lifted: &SsaProgram) -> usize {
    let mut bad = lifted.literals.len();
    let mut k = 0;
    while k < lifted.literals.len() {
        if bad == lifted.literals.len()
            && !(pool_node_narrow(lifted, &lifted.literals[k], k) && map_keys_distinct(&lifted.literals, k))
        {
            bad = k;
        }
        k += 1;
    }
    bad
}

fn refused_block(lifted: &SsaProgram, val_types: &[ValType], b: &super::SsaBlock) -> bool {
    let mut bad = match &b.term {
        SsaTerm::TailCallBif {
            mod_atom,
            fun_atom,
            args,
        } => apply_bif(lifted, *mod_atom, *fun_atom, args.len()),
        SsaTerm::TailCallDirect { callee, .. } => bif_named_callee(lifted, *callee),
        // A switch of fewer than two cases lowers by its fallthrough pc (`SELECT-ONE-PAIR`,
        // `CoreToFullSsaF0Ext.SwitchTerm`); `select_val_narrow` admits only two pairs or more.
        SsaTerm::Switch { cases, .. } => cases.len() < 2,
        _ => false,
    };
    let mut k = 0;
    while !bad && k < b.instrs.len() {
        bad = refused_instr(lifted, val_types, &b.instrs[k]);
        k += 1;
    }
    bad
}

/// Index of the first function with a refused call (`len` if none).
fn first_refused_function(lifted: &SsaProgram) -> usize {
    let mut bad = lifted.functions.len();
    let mut f = 0;
    while f < lifted.functions.len() {
        let blocks = &lifted.functions[f].blocks;
        let val_types = &lifted.functions[f].val_types;
        let mut found = false;
        let mut b = 0;
        while !found && b < blocks.len() {
            found = refused_block(lifted, val_types, &blocks[b]);
            b += 1;
        }
        if found {
            bad = f;
            f = lifted.functions.len();
        } else {
            f += 1;
        }
    }
    bad
}

/// A line annotation (`line`, `executable_line`, `debug_line`): the only instructions
/// `scan_functions`' back-scan crosses between a function's leading label and its `func_info`.
fn line_op(op: u16) -> bool {
    op == OP_LINE || op == OP_EXECUTABLE_LINE || op == OP_DEBUG_LINE
}

/// One function range of `build_module` (`start`, `info_idx`, `end`) in the shape
/// `LiftF0Rows.F0Function` names (`F0-FUNCTION`): the leading label strictly before `func_info`
/// and only line annotations between them (`line_op`), the entry label right after `func_info`
/// and strictly inside the range, no other `func_info` in the range, and `end + 2` inside `u32`.
/// The function head's block (from `start` to `func_info`) then lifts no instruction that opens a
/// block, so its cursor is the head block when `func_info` raises (`LiftF0Block`).
fn range_ok(m: &BeamModule, start: usize, info_idx: usize, end: usize) -> bool {
    if start >= info_idx
        || info_idx + 1 >= end
        || end >= (u32::MAX - 1) as usize
        || m.code[info_idx + 1].opcode != OP_LABEL
    {
        false
    } else {
        let mut ok = true;
        let mut k = start;
        while ok && k < end {
            let op = m.code[k].opcode;
            if op == OP_FUNC_INFO && k != info_idx {
                ok = false;
            }
            if op == OP_LABEL && start < k && k <= info_idx {
                ok = false;
            }
            if start < k && k < info_idx && !line_op(op) {
                ok = false;
            }
            k += 1;
        }
        ok
    }
}

/// Every function range of the module, cut from `scan_functions` as `build_module` cuts it
/// (`module_functions`: `end` is the next row's start, or `code.len() - 1`; change both together),
/// passes `range_ok`. `validate` and the back-scan give this on every module they accept; the
/// narrow build restates it so its proof reads `F0Function` off one check.
fn function_ranges_ok(m: &BeamModule) -> bool {
    match scan_functions(m) {
        Err(_) => false,
        Ok(fns) => {
            let mut ok = true;
            let mut f = 0;
            while ok && f < fns.len() {
                let (start, info_idx) = fns[f];
                let end = if f + 1 < fns.len() {
                    fns[f + 1].0
                } else {
                    m.code.len() - 1
                };
                ok = range_ok(m, start, info_idx, end);
                f += 1;
            }
            ok
        }
    }
}

/// A closed-world override name the certified build neither shadows (`export_shadowed_mode` in
/// `build_mode::CERTIFIED_BUILD`: `OVERRIDE_SHADOWED` and `is_certified_shadowed`) nor keeps as an
/// OTP boot export-first export (`is_boot_export_first`). Today no override is one (the test
/// `every_override_is_covered`): this stays as a fail-closed guard, so that an override added to
/// `closed_world_overrides` without a classification refuses its module instead of resolving to
/// the program's export in the model while beamrt runs its builtin.
// Literal `false` / `true` branches: AGENTS.md §1.3.
#[allow(clippy::needless_bool, clippy::if_same_then_else)]
fn override_unshadowed(m: &str, f: &str, a: u32) -> bool {
    if is_closed_world_override(m, f, a) {
        if export_shadowed_mode(crate::build_mode::CERTIFIED_BUILD, m, f, a) {
            false
        } else if is_boot_export_first(m, f, a) {
            false
        } else {
            true
        }
    } else {
        false
    }
}

/// A module exporting a closed-world override name `override_unshadowed` reads (none today), or an
/// export whose function atom is out of range. Since RESOLVE-CALL-FALLBACK every override name is
/// shadowed in the certified build or an OTP boot export-first name.
#[allow(clippy::len_zero)] // `Vec::is_empty` is outside the Aeneas subset.
fn exports_override(m: &BeamModule) -> bool {
    let mut found = false;
    let mut e = 0;
    while !found && e < m.exports.len() {
        let f = m.exports[e].fun_atom as usize;
        if m.atoms.len() == 0
            || f >= m.atoms.len()
            || override_unshadowed(&m.atoms[0], &m.atoms[f], m.exports[e].arity)
        {
            found = true;
        }
        e += 1;
    }
    found
}

/// Index of the first module with a function range outside `range_ok` or exporting a closed-world
/// override (`len` if none). A program's own `erlang` module is accepted: the lifter's
/// `visible_exports` drops its `apply/2,3` (OTP BIFs), and the runtime and the reference semantics
/// unwrap `erlang:apply/2,3` before any export lookup.
fn first_unranged_module(prog: &BeamProgram) -> usize {
    let mut bad = prog.modules.len();
    let mut i = 0;
    while bad == prog.modules.len() && i < prog.modules.len() {
        if !function_ranges_ok(&prog.modules[i]) || exports_override(&prog.modules[i]) {
            bad = i;
        }
        i += 1;
    }
    bad
}

/// Is `atoms[i]` equal to an earlier entry of `atoms`?
fn atom_repeats_before(atoms: &[String], i: usize) -> bool {
    let mut found = false;
    let mut j = 0;
    while !found && j < i {
        if atoms[j].as_str() == atoms[i].as_str() {
            found = true;
        }
        j += 1;
    }
    found
}

/// Does module `m` name some atom twice in its atom table? The OTP 29 loader accepts it; the
/// reference front end's fragment (`Fragment.InFragment.atomsUnique`, `U1`) does not, so the
/// narrow build leaves such modules out (erlc never writes one).
fn atoms_repeat(m: &BeamModule) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < m.atoms.len() {
        if atom_repeats_before(&m.atoms, i) {
            found = true;
        }
        i += 1;
    }
    found
}

/// An operand's X registers, if any, are below `MAX_REG`, without a list inside a list: the X
/// area `compute_layout` derives from it stays inside the reference X window.
fn x_operand_narrow(a: &BeamArg) -> bool {
    match a {
        BeamArg::XReg(r) => *r < crate::beam::MAX_REG,
        BeamArg::TypedReg { reg, is_y, .. } => *is_y || *reg < crate::beam::MAX_REG,
        BeamArg::List(items) => {
            let mut ok = true;
            let mut i = 0;
            while i < items.len() {
                ok &= x_item_narrow(&items[i]);
                i += 1;
            }
            ok
        }
        _ => true,
    }
}

/// A list item: no nested list, and its X register, if any, below `MAX_REG`.
fn x_item_narrow(a: &BeamArg) -> bool {
    match a {
        BeamArg::XReg(r) => *r < crate::beam::MAX_REG,
        BeamArg::TypedReg { reg, is_y, .. } => *is_y || *reg < crate::beam::MAX_REG,
        BeamArg::List(_) => false,
        _ => true,
    }
}

/// Is `a` a typed register (`TypedReg`)?
fn typed_register(a: &BeamArg) -> bool {
    matches!(a, BeamArg::TypedReg { .. })
}

/// An operand list names no typed register (`TypedReg`); any other operand passes.
fn list_untyped(a: &BeamArg) -> bool {
    match a {
        BeamArg::List(items) => {
            let mut ok = true;
            let mut i = 0;
            while i < items.len() {
                ok &= !typed_register(&items[i]);
                i += 1;
            }
            ok
        }
        _ => true,
    }
}

/// An instruction the narrow build's register layout covers: its implicit X count and every X
/// operand stay within `MAX_REG` (so `compute_layout` gives `nx <= MAX_REG`, below the reference
/// Y window `1024 + i`), a `move` names only plain registers (no `TypedReg`), and a `bs_match`'s
/// command list names no typed register (`BSM-DST-PLAIN`: its destinations, `integer` / `binary`
/// at +5 and `get_tail` at +3, are plain X or Y registers; OTP 29's `beam_asm` types source
/// operands only, and no `bs_match` of the OTP 29.1.2 library or of the fixtures has one there).
fn registers_narrow(ins: &crate::beam::BeamInstr) -> bool {
    let mut ok = lift::implicit_x(ins) <= crate::beam::MAX_REG;
    let mut k = 0;
    while k < ins.args.len() {
        ok &= x_operand_narrow(&ins.args[k]);
        if ins.opcode == OP_MOVE {
            ok &= !typed_register(&ins.args[k]);
        } else if ins.opcode == OP_BS_MATCH {
            ok &= list_untyped(&ins.args[k]);
        }
        k += 1;
    }
    ok
}

/// Every instruction of `m` is within `registers_narrow`.
fn module_registers_narrow(m: &BeamModule) -> bool {
    let mut ok = true;
    let mut j = 0;
    while j < m.code.len() {
        ok &= registers_narrow(&m.code[j]);
        j += 1;
    }
    ok
}

/// Index of the first module with an instruction outside `registers_narrow` (`len` if none).
fn first_wide_register_module(prog: &BeamProgram) -> usize {
    let mut bad = prog.modules.len();
    let mut i = 0;
    while bad == prog.modules.len() && i < prog.modules.len() {
        if !module_registers_narrow(&prog.modules[i]) {
            bad = i;
        }
        i += 1;
    }
    bad
}

/// A `select_val` / `select_tuple_arity` key the lifter's `switch_key` reads as a `Switch` case: a
/// small integer, an unsigned below `2^59`, or an atom.
fn switch_key_shape(a: &BeamArg) -> bool {
    match a {
        BeamArg::LiteralInt(x) => small_fits(*x),
        BeamArg::Unsigned(x) => *x < (1u64 << 59),
        BeamArg::Atom(_) => true,
        _ => false,
    }
}

/// Every key of a `select_val` / `select_tuple_arity` has `switch_key_shape`, so the lifter takes
/// the `Switch` path (`all_keys_ok`), never the compare-chain fallback.
fn select_keys_narrow(ins: &crate::beam::BeamInstr) -> bool {
    if (ins.opcode == OP_SELECT_VAL || ins.opcode == OP_SELECT_TUPLE_ARITY) && ins.args.len() > 2 {
        match &ins.args[2] {
            BeamArg::List(items) => {
                let mut ok = true;
                let mut k = 0;
                while k + 1 < items.len() {
                    ok &= switch_key_shape(&items[k]);
                    k += 2;
                }
                ok
            }
            _ => true,
        }
    } else {
        true
    }
}

/// An `is_tagged_tuple` names its arity as an unsigned that fits `u32` (the lifter reads it
/// `as u32`).
fn tagged_arity_narrow(ins: &crate::beam::BeamInstr) -> bool {
    if ins.opcode == OP_IS_TAGGED_TUPLE {
        if ins.args.len() > 2 {
            match ins.args[2] {
                BeamArg::Unsigned(x) => x <= u32::MAX as u64,
                _ => false,
            }
        } else {
            false
        }
    } else {
        true
    }
}

/// No node of the decoded term is a native record.
fn record_free(t: &EtfTerm) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < t.nodes.len() {
        ok &= !matches!(t.nodes[i], EtfNode::NativeRecord { .. });
        i += 1;
    }
    ok
}

/// Every node of the decoded term converts in the reference front end
/// (`Frontend.etfValue`, `DECODE-LIT-TOTAL`) once its atoms resolve: a map has as many values as
/// keys, a bitstring's size fits its bytes (`BitSlice.extract`), and an export's module and
/// function atoms sit before it (the decoder's post-order, as for the arena children). The decoder
/// builds all three so;
/// the narrow build restates them, fail-closed, so the totality proof reads them off one check.
fn literal_shapes(t: &EtfTerm) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < t.nodes.len() {
        ok &= match &t.nodes[i] {
            EtfNode::Map { keys, values } => keys.len() == values.len(),
            EtfNode::Binary { bytes, bit_size } => *bit_size <= (bytes.len() as u64) * 8,
            EtfNode::Export { module, function, .. } => ((*module as usize) < i) & ((*function as usize) < i),
            _ => true,
        };
        i += 1;
    }
    ok
}

/// Every literal of `m` that decodes has no native record node, every select key of `m` has
/// `switch_key_shape`, and every `is_tagged_tuple` arity of `m` fits `u32`.
fn module_literals_keys_narrow(m: &BeamModule) -> bool {
    let mut ok = true;
    let mut l = 0;
    while l < m.literals.len() {
        ok &= match decode_etf(&m.literals[l]) {
            Ok(t) => record_free(&t) && literal_shapes(&t),
            Err(_) => true,
        };
        l += 1;
    }
    let mut j = 0;
    while j < m.code.len() {
        ok &= select_keys_narrow(&m.code[j]);
        ok &= tagged_arity_narrow(&m.code[j]);
        j += 1;
    }
    ok
}

/// The instruction of `code` immediately after index `i` is `try_case`: a `label` at `i` opens a
/// try landing (the only source of `GetException`). No `OP_LINE` / source marker is allowed in
/// between, because `OP_LINE` emits `SsaInstr::Line`, which `CoreToFullSsa.isRuntimeCheck`,
/// `lower_rt::is_runtime_check`, and `certcheck_mach::after_reduction_header` do not skip.
fn opens_try_landing(code: &[crate::beam::BeamInstr], i: usize) -> bool {
    i + 1 < code.len() && code[i + 1].opcode == OP_TRY_CASE
}

/// A `try_case` at `j` opens a landing: the instruction immediately before it is a `label`
/// (`TRY-CASE-AT-LANDING`), so `GetException` is reached directly after that label with no
/// intervening `SsaInstr::Line` or other instruction.
fn try_case_at_landing(code: &[crate::beam::BeamInstr], j: usize) -> bool {
    if code[j].opcode != OP_TRY_CASE {
        return true;
    }
    j > 0 && code[j - 1].opcode == OP_LABEL
}

/// `landing[l]` for every label number `l` of `m` that opens a try landing; the table covers every
/// label number `m` defines.
fn try_landings(m: &BeamModule) -> Vec<bool> {
    let mut top: u64 = 0;
    let mut i = 0;
    while i < m.code.len() {
        if let Some(l) = label_number(&m.code[i]) {
            if l >= top {
                top = l + 1;
            }
        }
        i += 1;
    }
    let mut landing = Vec::new();
    if top <= u32::MAX as u64 {
        landing.resize(top as usize, false);
    }
    let mut k = 0;
    while k < m.code.len() {
        if let Some(l) = label_number(&m.code[k]) {
            if l < landing.len() as u64 && opens_try_landing(&m.code, k) {
                landing[l as usize] = true;
            }
        }
        k += 1;
    }
    landing
}

/// An operand naming a label, if any, names no try landing; a label number outside the table is
/// refused (fail closed).
fn label_not_landing(landing: &[bool], a: &BeamArg) -> bool {
    match a {
        BeamArg::Label(l) => (*l as usize) < landing.len() && !landing[*l as usize],
        _ => true,
    }
}

/// An instruction other than `try` and `jump` names no try landing, in its operands or their lists
/// (erlc does jump to a shared landing; a test's or fallible primitive's fail label never names
/// one). A label number past the table is refused.
fn labels_not_try(landing: &[bool], ins: &crate::beam::BeamInstr) -> bool {
    let mut ok = true;
    if ins.opcode != OP_TRY && ins.opcode != OP_JUMP {
        let mut k = 0;
        while k < ins.args.len() {
            match &ins.args[k] {
                BeamArg::List(items) => {
                    let mut i = 0;
                    while i < items.len() {
                        ok &= label_not_landing(landing, &items[i]);
                        i += 1;
                    }
                }
                other => ok &= label_not_landing(landing, other),
            }
            k += 1;
        }
    }
    ok
}

/// A `try` names only try landings (`TRY-LABEL-CASE`): its handler label's first instruction,
/// skipping source markers, is `try_case`. A label number past the table is refused.
fn try_label_case(landing: &[bool], ins: &crate::beam::BeamInstr) -> bool {
    let mut ok = true;
    if ins.opcode == OP_TRY {
        let mut k = 0;
        while k < ins.args.len() {
            if let BeamArg::Label(l) = &ins.args[k] {
                ok &= (*l as usize) < landing.len() && landing[*l as usize];
            }
            k += 1;
        }
    }
    ok
}

/// No instruction of `m` other than `try` and `jump` names a try landing (`LABEL-NOT-TRY`), every
/// `try` names one (`TRY-LABEL-CASE`), and every `try_case` opens a landing (`TRY-CASE-AT-LANDING`).
fn module_labels_not_try(m: &BeamModule) -> bool {
    let landing = try_landings(m);
    let mut ok = true;
    let mut j = 0;
    while j < m.code.len() {
        ok &= labels_not_try(&landing, &m.code[j]);
        ok &= try_label_case(&landing, &m.code[j]);
        ok &= try_case_at_landing(&m.code, j);
        j += 1;
    }
    ok
}

/// Index of the first module outside `module_literals_keys_narrow` (`len` if none).
fn first_wide_literal_module(prog: &BeamProgram) -> usize {
    let mut bad = prog.modules.len();
    let mut i = 0;
    while bad == prog.modules.len() && i < prog.modules.len() {
        if !(module_literals_keys_narrow(&prog.modules[i]) && module_labels_not_try(&prog.modules[i])) {
            bad = i;
        }
        i += 1;
    }
    bad
}

/// Index of the first module whose atom table repeats a name (`len` if none).
fn first_repeated_atoms_module(prog: &BeamProgram) -> usize {
    let mut bad = prog.modules.len();
    let mut i = 0;
    while bad == prog.modules.len() && i < prog.modules.len() {
        if atoms_repeat(&prog.modules[i]) {
            bad = i;
        }
        i += 1;
    }
    bad
}

/// The label number a `label` instruction defines (`label [Unsigned l]`), else `None`.
fn label_number(ins: &crate::beam::BeamInstr) -> Option<u64> {
    if ins.opcode == OP_LABEL && ins.args.len() == 1 {
        match ins.args[0] {
            BeamArg::Unsigned(l) => Some(l),
            _ => None,
        }
    } else {
        None
    }
}

/// Whether some `label` instruction of `code` at index `from` or later defines `l`.
fn label_from(code: &[crate::beam::BeamInstr], from: usize, l: u64) -> bool {
    let mut found = false;
    let mut k = from;
    while !found && k < code.len() {
        if let Some(m) = label_number(&code[k]) {
            if m == l {
                found = true;
            }
        }
        k += 1;
    }
    found
}

/// Whether two `label` instructions of `code` define the same number.
fn repeated_label(code: &[crate::beam::BeamInstr]) -> bool {
    let mut bad = false;
    let mut j = 0;
    while !bad && j < code.len() {
        if let Some(l) = label_number(&code[j]) {
            if label_from(code, j + 1, l) {
                bad = true;
            }
        }
        j += 1;
    }
    bad
}

/// Whether import `im` of `m` is `erlang:self/0` or `erlang:node/0`, the two imports OTP's loader has a
/// rule for in a `bif0` (`Frontend.lowerBif0`).
fn import_is_bif0(m: &BeamModule, im: &ImportEntry) -> bool {
    let module = im.mod_atom as usize;
    let function = im.fun_atom as usize;
    if im.arity == 0 && module < m.atoms.len() && function < m.atoms.len() {
        m.atoms[module] == "erlang" && (m.atoms[function] == "self" || m.atoms[function] == "node")
    } else {
        false
    }
}

/// A `call_ext_only` (78) `[Unsigned a, Unsigned i]` names an import of arity `a`, and a `bif0` (9)
/// `[Unsigned i, _]` the import `erlang:self/0` or `erlang:node/0`; every other instruction passes.
fn call_arity_ok(m: &BeamModule, ins: &crate::beam::BeamInstr) -> bool {
    if ins.opcode == crate::beam::opcodes::OP_CALL_EXT_ONLY && ins.args.len() == 2 {
        match ins.args[0] {
            BeamArg::Unsigned(a) => match ins.args[1] {
                BeamArg::Unsigned(i) => {
                    i < m.imports.len() as u64 && m.imports[i as usize].arity as u64 == a
                }
                _ => true,
            },
            _ => true,
        }
    } else if ins.opcode == OP_BIF0 && ins.args.len() == 2 {
        match ins.args[0] {
            BeamArg::Unsigned(i) => {
                i < m.imports.len() as u64 && import_is_bif0(m, &m.imports[i as usize])
            }
            _ => true,
        }
    } else {
        true
    }
}

/// Whether no native record declaration of `m` other than `r` has `r`'s name.
fn record_name_unique(m: &BeamModule, r: usize) -> bool {
    let mut ok = true;
    let mut q = 0;
    while ok && q < m.records.len() {
        if q != r && m.records[q].name_atom == m.records[r].name_atom {
            ok = false;
        }
        q += 1;
    }
    ok
}

/// Whether no field after position `k` repeats field `k`.
fn field_unique(fields: &[u32], k: usize) -> bool {
    let mut ok = true;
    let mut l = k + 1;
    while ok && l < fields.len() {
        if fields[l] == fields[k] {
            ok = false;
        }
        l += 1;
    }
    ok
}

/// A field default the narrow build accepts: absent, an integer, `[]` or an atom of the table
/// (`atoms` entries); a literal is refused (the narrow build's literal table is empty).
fn default_narrow(atoms: usize, d: &Option<BeamArg>) -> bool {
    match d {
        None => true,
        Some(BeamArg::Atom(i)) => (*i as usize) < atoms,
        Some(BeamArg::LiteralInt(_)) | Some(BeamArg::Nil) => true,
        Some(_) => false,
    }
}

/// Whether the fields of a declaration are distinct atoms of the table, each with an accepted
/// default (`fields` and `defaults` of one length).
fn record_fields_narrow(atoms: usize, fields: &[u32], defaults: &[Option<BeamArg>]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while ok && k < fields.len() {
        if fields[k] as usize >= atoms || !field_unique(fields, k) || !default_narrow(atoms, &defaults[k]) {
            ok = false;
        }
        k += 1;
    }
    ok
}

/// Whether the native record declaration `r` of `m` is one the reference front end resolves
/// (`Frontend.tablesAccepted`): its name is an atom of the table that no other declaration of
/// the module names, it has one default per field, its fields are distinct atoms of the table,
/// and each default is absent, an integer, `[]` or an atom of the table (`default_narrow`).
fn record_narrow(m: &BeamModule, r: usize) -> bool {
    let n = m.atoms.len();
    let rec = &m.records[r];
    (rec.name_atom as usize) < n
        && rec.field_atoms.len() == rec.field_defaults.len()
        && record_name_unique(m, r)
        && record_fields_narrow(n, &rec.field_atoms, &rec.field_defaults)
}

/// A `make_fun3 Index Dst [Free...]` names an entry of the module's lambda table and captures
/// exactly that entry's `num_free` values (the reference front end lowers it only then; the lifter
/// checks the same, `lift_apply_or_make_fun`). Other instructions pass.
fn make_fun_fits(m: &BeamModule, ins: &crate::beam::BeamInstr) -> bool {
    if ins.opcode != crate::beam::opcodes::OP_MAKE_FUN3 {
        return true;
    }
    // Fail closed on its own: a `make_fun3` of any other shape does not fit (`tables_narrow` is an
    // entry of its own, not only behind `narrow_instr`'s shape check).
    if ins.args.len() != 3 {
        return false;
    }
    match ins.args[0] {
        BeamArg::Unsigned(i) => match &ins.args[2] {
            BeamArg::List(l) => i < m.funs.len() as u64 && l.len() as u64 == m.funs[i as usize].num_free as u64,
            _ => false,
        },
        _ => false,
    }
}

/// The tables of `m` that the reference front end resolves (`Frontend.tablesAccepted`) are
/// trivially in bounds: every native record declaration passes `record_narrow`, the atom table
/// starts with the module name, every import names atoms of the table, every `call_ext_only` has
/// its import's arity, every `bif0` names `erlang:self/0` or `erlang:node/0`, every export names an
/// atom of the table and a label some `label` instruction defines, and no label is defined twice. Repeated atom text is refused separately
/// (`first_repeated_atoms_module`, `U1`). A lambda table (`FunT`) is accepted when every entry
/// names an atom of the table and a label some `label` instruction defines, and captures at most
/// its arity (`tablesAccepted`'s FunT clause; its distinct indices and labels come from decoding,
/// `FunTablesDecoded.funs_unique_of_decoded`); every `make_fun3` fits its entry (`make_fun_fits`).
#[allow(clippy::len_zero)] // `Vec::is_empty` is outside the Aeneas subset.
pub(crate) fn tables_narrow(m: &BeamModule) -> bool {
    if m.atoms.len() == 0 {
        return false;
    }
    let named = m.atoms[0].as_str() == m.name.as_str();
    if !named {
        return false;
    }
    let mut ok = true;
    let mut k = 0;
    while ok && k < m.imports.len() {
        if m.imports[k].mod_atom as usize >= m.atoms.len()
            || m.imports[k].fun_atom as usize >= m.atoms.len()
        {
            ok = false;
        }
        k += 1;
    }
    let mut c = 0;
    while ok && c < m.code.len() {
        if !call_arity_ok(m, &m.code[c]) || !make_fun_fits(m, &m.code[c]) {
            ok = false;
        }
        c += 1;
    }
    let mut e = 0;
    while ok && e < m.exports.len() {
        if m.exports[e].fun_atom as usize >= m.atoms.len()
            || !label_from(&m.code, 0, m.exports[e].label as u64)
        {
            ok = false;
        }
        e += 1;
    }
    let mut r = 0;
    while ok && r < m.records.len() {
        if !record_narrow(m, r) {
            ok = false;
        }
        r += 1;
    }
    let mut f = 0;
    while ok && f < m.funs.len() {
        if m.funs[f].fun_atom as usize >= m.atoms.len()
            || !label_from(&m.code, 0, m.funs[f].label as u64)
            || m.funs[f].num_free > m.funs[f].arity
        {
            ok = false;
        }
        f += 1;
    }
    ok && !repeated_label(&m.code)
}

/// Whether two modules have the same name.
fn same_name(a: &BeamModule, b: &BeamModule) -> bool {
    a.name.as_str() == b.name.as_str()
}

/// Whether module `k >= from` of `modules` has the name of module `i`.
fn module_from(modules: &[BeamModule], from: usize, i: usize) -> bool {
    let mut found = false;
    let mut k = from;
    while !found && k < modules.len() {
        if same_name(&modules[k], &modules[i]) {
            found = true;
        }
        k += 1;
    }
    found
}

/// Index of the first module whose tables are not `tables_narrow`, or whose name a later module
/// repeats (`len` if none).
fn first_untabled_module(prog: &BeamProgram) -> usize {
    let mut bad = prog.modules.len();
    let mut i = 0;
    while bad == prog.modules.len() && i < prog.modules.len() {
        if !tables_narrow(&prog.modules[i])
            || module_from(&prog.modules, i + 1, i)
        {
            bad = i;
        }
        i += 1;
    }
    bad
}

/// The narrow certified build's fail-closed checks (`compile_program_with` calls it after
/// lifting; it checks only when `certified`):
/// - every instruction of every module is in the narrow fragment (`CERTIFIED_OPCODES`, and the `move`,
///   data, closure, test, comparison, switch, trim, error, remote call, `swap` and BIF opcodes, `data_opcode` with `data_narrow`); a
///   fallthrough into a label is allowed (the lift hop covers it, `FALLTHROUGH-SITE-F0`);
/// - a dynamic `apply` (`CallApply`: `apply` 112, or a `call_ext` of a function outside the program;
///   `TailCallApply`: `apply_last`, or a `call_ext_last` / `call_ext_only` of a function outside the
///   program) is accepted here with any argument count; the checker of selected code bounds the count;
/// - no `send` is caught (`CallBif erlang:'!'/2` with an exception edge);
/// - no builtin call of `erlang:apply/2` or `/3` (`apply_bif`), as a tail call or not: the runtime
///   unwraps it before it reads the export table (`beamrt` `resolve_call`);
/// - every `ConstSmall` writes a `Term` value (`emit_constant` makes it with `new_val(Term)`);
/// - every comparison and every type, arity, tagged-tuple or map key test (`Prim`) writes one `Bool` value and has no
///   exception edge (`cmp_row_ok`), a map update has no failure edge and a map read has one;
/// - every switch has at least two cases (`SELECT-ONE-PAIR`);
/// - every `ConstLiteral` writes a `Term` value of a pool node, and every pool node converts once
///   its children have (`first_wide_pool_node`: children earlier, maps with as many keys as
///   values and pairwise distinct keys (`map_keys_distinct`), bitstrings within their bytes, no
///   native record);
/// - no direct call and no closure names a function whose own name resolves BIF first (`bif_named_callee`,
///   `LOCAL-CALL-BIF-STUB`);
/// - every function range passes `range_ok` (`F0-FUNCTION`), and no module exports a closed-world
///   override name (a module named `erlang` is accepted);
/// - no module's atom table names an atom twice (`U1`);
/// - every module's tables pass `tables_narrow`: no lambda (`FunT`), native record declarations
///   (`Recs`), atoms, imports, exports and labels the reference front end resolves (`DECODE-PROJ`);
///   no two modules have the same name;
/// - the import of every BIF instruction (`bif0`-`bif3`, `gc_bif1`-`gc_bif3`) is a BIF and not
///   `erlang:apply` (`first_foreign_bif_module`, `BIF-IMPORT`).
pub fn check_narrow(
    prog: &BeamProgram,
    lifted: &SsaProgram,
    certified: bool,
) -> Result<(), CompileError> {
    if !certified {
        return Ok(());
    }
    // A function row names its module by `mi as u32` (`register_function`): the narrow build
    // keeps module indices inside `u32` so the row names its own module.
    if prog.modules.len() > u32::MAX as usize {
        return Err(lerr("more than u32::MAX modules in the certified build"));
    }
    let m = first_wide_module(prog);
    if m < prog.modules.len() {
        return Err(lerr("instruction outside the certified build's allowlist"));
    }
    let r = first_unranged_module(prog);
    if r < prog.modules.len() {
        return Err(lerr("function range or override export outside the certified build's shape"));
    }
    let a = first_repeated_atoms_module(prog);
    if a < prog.modules.len() {
        return Err(lerr("repeated atom name in a module's atom table in the certified build"));
    }
    let f = first_refused_function(lifted);
    if f < lifted.functions.len() {
        return Err(lerr("fallback apply, apply builtin, caught send, local call to or closure over a BIF-named function, non-Term constant or primitive row in the certified build"));
    }
    let t = first_untabled_module(prog);
    if t < prog.modules.len() {
        return Err(lerr("lambda, native record, module table, repeated module name or bif0 import outside the certified build's shape"));
    }
    let w = first_wide_register_module(prog);
    if w < prog.modules.len() {
        return Err(lerr("X register beyond MAX_REG, nested operand list or typed register in a move in the certified build"));
    }
    let n = first_wide_literal_module(prog);
    if n < prog.modules.len() {
        return Err(lerr("native record literal, select key outside small integers and atoms, is_tagged_tuple arity beyond u32, or a label naming a try landing in the certified build"));
    }
    let p = first_wide_pool_node(lifted);
    if p < lifted.literals.len() {
        return Err(lerr("literal pool node naming a later node, a map with unequal key and value counts or a repeated key, a bitstring beyond its bytes or a native record in the certified build"));
    }
    let b = first_foreign_bif_module(prog);
    if b < prog.modules.len() {
        return Err(lerr("bif instruction whose import is not a BIF in the certified build"));
    }
    Ok(())
}


/// Whether import `im` of `m` is a BIF (`resolves_to_bif`) and not `erlang:apply`, which the
/// runtime expands itself.
fn import_is_bif(m: &BeamModule, im: &ImportEntry) -> bool {
    let module = im.mod_atom as usize;
    let function = im.fun_atom as usize;
    if module < m.atoms.len() && function < m.atoms.len() {
        if m.atoms[module] == "erlang" && m.atoms[function] == "apply" {
            false
        } else {
            resolves_to_bif(&m.atoms[module], &m.atoms[function], im.arity)
        }
    } else {
        false
    }
}

/// Whether operand `pos` of `ins` names an import of `m` that is a BIF (`import_is_bif`).
fn bif_operand_narrow(m: &BeamModule, ins: &crate::beam::BeamInstr, pos: usize) -> bool {
    if pos < ins.args.len() {
        match ins.args[pos] {
            BeamArg::Unsigned(i) => {
                if i < m.imports.len() as u64 {
                    import_is_bif(m, &m.imports[i as usize])
                } else {
                    false
                }
            }
            _ => false,
        }
    } else {
        false
    }
}

/// The import a BIF instruction names is a BIF (`BIF-IMPORT`). The validator compares only the
/// arity, and the lifter emits `CallBif` for any import; OTP's loader refuses such a module
/// (`import %d not a BIF`; `erlang:apply/2,3` has no `bif.tab` entry either), so no module it
/// loads is refused here. `resolves_to_bif` accepts a few imports that the loader refuses.
fn bif_import_narrow(m: &BeamModule, ins: &crate::beam::BeamInstr) -> bool {
    let op = ins.opcode;
    if op == OP_BIF0 {
        bif_operand_narrow(m, ins, 0)
    } else if op == OP_BIF1 || op == OP_BIF2 || op == OP_BIF3 {
        bif_operand_narrow(m, ins, 1)
    } else if op == OP_GC_BIF1 || op == OP_GC_BIF2 || op == OP_GC_BIF3 {
        bif_operand_narrow(m, ins, 2)
    } else {
        true
    }
}

/// Every instruction of `m` is `bif_import_narrow`.
fn module_bif_imports_narrow(m: &BeamModule) -> bool {
    let mut ok = true;
    let mut j = 0;
    while j < m.code.len() {
        ok &= bif_import_narrow(m, &m.code[j]);
        j += 1;
    }
    ok
}

/// Index of the first module outside `module_bif_imports_narrow` (`len` if none).
fn first_foreign_bif_module(prog: &BeamProgram) -> usize {
    let mut bad = prog.modules.len();
    let mut i = 0;
    while bad == prog.modules.len() && i < prog.modules.len() {
        if !module_bif_imports_narrow(&prog.modules[i]) {
            bad = i;
        }
        i += 1;
    }
    bad
}

/// `check_narrow`'s checks attributed to the module and the function they fail in: a
/// measurement (`beamc-bench`'s `b2-census`, reading (b2)), not a gate and not trusted: no build
/// calls it (the certified build calls `check_narrow`), and it is outside every extraction slice.
/// The report is all clear exactly when `check_narrow` accepts (`b2-census` and the test
/// `narrow_report_attributes_check_narrow` check it), so a check added there and not here fails. Every check is one of `check_narrow`'s predicates, cut by function
/// range (`scan_functions`; a range ends at the next range's start, or at `code.len() - 1`).
pub struct NarrowReport {
    /// Per module, `NARROW_MOD_*` bits.
    pub module: Vec<u8>,
    /// Per module, per function range in code order: `(func_info index, NARROW_FN_* bits)`.
    pub functions: Vec<Vec<(usize, u8)>>,
    /// Per lifted function: a refused call or constant (`refused_block`).
    pub lifted: Vec<bool>,
    /// A literal pool node outside `pool_node_narrow` (`first_wide_pool_node`).
    pub pool: bool,
}

/// More than `u32::MAX` instructions.
pub const NARROW_MOD_CODE_LEN: u8 = 1;
/// An instruction outside every function range that fails one of the function-level checks
/// (`NARROW_FN_*`) there.
pub const NARROW_MOD_CODE: u8 = 2;
/// Exporting a closed-world override name (`first_unranged_module`).
pub const NARROW_MOD_NAME: u8 = 4;
/// An atom named twice in the atom table.
pub const NARROW_MOD_ATOMS: u8 = 8;
/// Tables outside `tables_narrow` (lambdas, native records, ...), or a later module of the same
/// name.
pub const NARROW_MOD_TABLES: u8 = 16;
/// The function ranges cannot be cut (`scan_functions` fails).
pub const NARROW_MOD_SCAN: u8 = 32;
/// A literal of the module's literal table outside `record_free` / `literal_shapes`
/// (`module_literals_keys_narrow`'s table half, `first_wide_literal_module`).
pub const NARROW_MOD_LITERALS: u8 = 64;
/// An instruction of the function outside the narrow fragment (`narrow_instr`).
pub const NARROW_FN_INSTR: u8 = 1;
/// Retired: `check_narrow` admits a fallthrough into a label (the lift hop covers it,
/// `FALLTHROUGH-SITE-F0`), so `narrow_report` never sets this bit. Kept so the bit numbering and
/// the census tools' tables stay stable.
pub const NARROW_FN_FALLTHROUGH: u8 = 2;
/// The range is outside `range_ok`.
pub const NARROW_FN_RANGE: u8 = 4;
/// An instruction of the function outside `registers_narrow` (`first_wide_register_module`).
pub const NARROW_FN_REGS: u8 = 8;
/// An instruction of the function outside `first_wide_literal_module`'s instruction checks: a
/// select key outside small integers and atoms (`select_keys_narrow`), an `is_tagged_tuple` arity
/// beyond `u32` (`tagged_arity_narrow`), or a label naming a try landing other than from `try` /
/// `jump`, a `try` naming a non-landing, a `try_case` opening none (`module_labels_not_try`).
pub const NARROW_FN_LITERAL: u8 = 16;
/// A BIF instruction of the function whose import is not a BIF (`first_foreign_bif_module`).
pub const NARROW_FN_BIF: u8 = 32;

/// Whether some literal of `m`'s literal table is outside `record_free` / `literal_shapes`
/// (the table half of `module_literals_keys_narrow`; an undecodable literal passes, as there).
fn literal_table_wide(m: &BeamModule) -> bool {
    let mut wide = false;
    let mut l = 0;
    while l < m.literals.len() {
        let ok = match decode_etf(&m.literals[l]) {
            Ok(t) => record_free(&t) && literal_shapes(&t),
            Err(_) => true,
        };
        if !ok {
            wide = true;
        }
        l += 1;
    }
    wide
}

/// Whether instruction `k` of `m` passes the instruction half of `first_wide_literal_module`
/// (`select_keys_narrow`, `tagged_arity_narrow`, and `module_labels_not_try`'s per-instruction
/// checks against the module's try landings `landing`).
fn literal_instr_narrow(landing: &[bool], code: &[crate::beam::BeamInstr], k: usize) -> bool {
    select_keys_narrow(&code[k])
        && tagged_arity_narrow(&code[k])
        && labels_not_try(landing, &code[k])
        && try_label_case(landing, &code[k])
        && try_case_at_landing(code, k)
}

#[allow(clippy::len_zero)] // `Vec::is_empty` is outside the Aeneas subset.
fn narrow_module(prog: &BeamProgram, i: usize) -> (u8, Vec<(usize, u8)>) {
    let m = &prog.modules[i];
    let mut bits: u8 = 0;
    if m.code.len() > u32::MAX as usize {
        bits |= NARROW_MOD_CODE_LEN;
    }
    if exports_override(m) {
        bits |= NARROW_MOD_NAME;
    }
    if atoms_repeat(m) {
        bits |= NARROW_MOD_ATOMS;
    }
    if !tables_narrow(m) || module_from(&prog.modules, i + 1, i) {
        bits |= NARROW_MOD_TABLES;
    }
    if literal_table_wide(m) {
        bits |= NARROW_MOD_LITERALS;
    }
    let mut out: Vec<(usize, u8)> = Vec::new();
    match scan_functions(m) {
        Err(_) => {
            bits |= NARROW_MOD_SCAN;
        }
        Ok(fns) => {
            let mut f = 0;
            while f < fns.len() {
                let (start, info_idx) = fns[f];
                let end = if f + 1 < fns.len() { fns[f + 1].0 } else { m.code.len() - 1 };
                let mut fb: u8 = 0;
                if !range_ok(m, start, info_idx, end) {
                    fb |= NARROW_FN_RANGE;
                }
                out.push((info_idx, fb));
                f += 1;
            }
            let code = &m.code;
            let landing = try_landings(m);
            // `r`: the range holding instruction `k` (`fns.len()` before the first one).
            let mut r = fns.len();
            let mut k = 0;
            while k < code.len() {
                let nxt = if r < fns.len() { r + 1 } else { 0 };
                if nxt < fns.len() && fns[nxt].0 <= k {
                    r = nxt;
                }
                let mut kb: u8 = 0;
                if !narrow_instr(&code[k]) {
                    kb |= NARROW_FN_INSTR;
                }
                if !registers_narrow(&code[k]) {
                    kb |= NARROW_FN_REGS;
                }
                if !literal_instr_narrow(&landing, code, k) {
                    kb |= NARROW_FN_LITERAL;
                }
                if !bif_import_narrow(m, &code[k]) {
                    kb |= NARROW_FN_BIF;
                }
                if kb != 0 {
                    if r < out.len() {
                        out[r].1 |= kb;
                    } else {
                        bits |= NARROW_MOD_CODE;
                    }
                }
                k += 1;
            }
        }
    }
    (bits, out)
}

/// `check_narrow`'s checks per module and per function (`NarrowReport`).
pub fn narrow_report(prog: &BeamProgram, lifted: &SsaProgram) -> NarrowReport {
    let mut module: Vec<u8> = Vec::new();
    let mut functions: Vec<Vec<(usize, u8)>> = Vec::new();
    let mut i = 0;
    while i < prog.modules.len() {
        let (b, f) = narrow_module(prog, i);
        module.push(b);
        functions.push(f);
        i += 1;
    }
    let mut refused: Vec<bool> = Vec::new();
    let mut f = 0;
    while f < lifted.functions.len() {
        let blocks = &lifted.functions[f].blocks;
        let val_types = &lifted.functions[f].val_types;
        let mut found = false;
        let mut b = 0;
        while !found && b < blocks.len() {
            found = refused_block(lifted, val_types, &blocks[b]);
            b += 1;
        }
        refused.push(found);
        f += 1;
    }
    let pool = first_wide_pool_node(lifted) < lifted.literals.len();
    NarrowReport { module, functions, lifted: refused, pool }
}

/// The sequential reference lifter: every function lifted in order against the pool grown
/// by the functions before it.
pub fn lift_program(prog: &BeamProgram) -> Result<SsaProgram, CompileError> {
    lift_program_mode(prog, 0)
}

/// `lift_program` in build mode `mode`: the certified build (`build_mode::CERTIFIED_BUILD`) drops
/// the export rows of `export_shadowed_mode`'s larger set (`visible_exports`).
pub fn lift_program_mode(prog: &BeamProgram, mode: u64) -> Result<SsaProgram, CompileError> {
    let plan = lift_prepare(prog)?;
    let mut literals = plan.literals;
    let functions = lift_program_functions(plan.prog, &plan.ctx, &mut literals)?;
    program_tables(
        plan.prog,
        &plan.ctx,
        functions,
        literals,
        &plan.exports_in_order,
        &plan.fun_keys,
        plan.records,
        mode,
    )
}

fn lift_program_functions(
    prog: &BeamProgram,
    ctx: &ProgCtx,
    literals: &mut Vec<LitNode>,
) -> Result<Vec<SsaFunction>, CompileError> {
    let n = ctx.funcs.len();
    let mut functions = Vec::with_capacity(n);
    let mut f = 0;
    loop {
        if f == n {
            break Ok(functions);
        }
        if let Err(error) =
            append_lifted_function(prog, ctx, literals, &mut functions, FuncId(f as u32))
        {
            break Err(error);
        }
        f += 1;
    }
}

fn append_lifted_function(
    prog: &BeamProgram,
    ctx: &ProgCtx,
    literals: &mut Vec<LitNode>,
    functions: &mut Vec<SsaFunction>,
    id: FuncId,
) -> Result<(), CompileError> {
    let (func, lits) = lift::lift_function(prog, ctx, literals, id)?;
    verify::verify_function(&func)?;
    append_nodes(literals, &lits);
    functions.push(func);
    Ok(())
}

fn collect_on_load(
    prog: &BeamProgram,
    mods: &[ModCtx],
    fun_keys: &[(u64, u32)],
) -> Result<Vec<FuncId>, CompileError> {
    let mut on_load = Vec::new();
    let mut mi = 0;
    loop {
        if mi == prog.modules.len() {
            break Ok(on_load);
        }
        match on_load_func(&prog.modules[mi], &mods[mi], fun_keys) {
            Ok(Some(fid)) => on_load.push(fid),
            Ok(None) => {}
            Err(error) => break Err(error),
        }
        mi += 1;
    }
}

fn seed_well_known_atom(col: &mut AtomCollector, i: usize) {
    col.add(WELL_KNOWN_ATOMS[i].name);
}

fn seed_extra_atom(col: &mut AtomCollector, i: usize) -> u32 {
    col.add(EXTRA_ATOMS[i].name)
}

/// Phase 1 for the whole program. Appearance numbers are `u32` (`AtomCollector::add`,
/// `finish`), so a program with more appearances is refused (fail-closed).
fn collect_input_modules(
    prog: &BeamProgram,
    col: &mut AtomCollector,
) -> Result<(Vec<u32>, ModuleLiterals), CompileError> {
    let collected = collect_modules(prog, col)?;
    if col.appearances.len() > u32::MAX as usize {
        Err(lerr("program has more than 2^32 atom appearances"))
    } else {
        Ok(collected)
    }
}

fn collect_modules(
    prog: &BeamProgram,
    col: &mut AtomCollector,
) -> Result<(Vec<u32>, ModuleLiterals), CompileError> {
    let nmods = prog.modules.len();
    let mut mod_atom_base = Vec::with_capacity(nmods);
    let mut decoded = Vec::with_capacity(nmods);
    let mut mi = 0;
    loop {
        if mi == nmods {
            break Ok((mod_atom_base, decoded));
        }
        mod_atom_base.push(col.appearances.len() as u32);
        match collect_module(&prog.modules[mi], col) {
            Ok(literals) => decoded.push(literals),
            Err(error) => break Err(error),
        }
        mi += 1;
    }
}

type ModuleKeys = Vec<(u64, u32)>;

fn build_module_tables(
    prog: &BeamProgram,
    atoms: &AtomTable,
    mod_atom_base: &[u32],
    decoded: &[Vec<EtfTerm>],
    tab: &mut Tables,
) -> Result<(Vec<ModCtx>, ModuleKeys), CompileError> {
    let nmods = prog.modules.len();
    let mut mods = Vec::with_capacity(nmods);
    let mut mod_keys = Vec::with_capacity(nmods);
    let mut mi = 0;
    loop {
        if mi == nmods {
            break Ok((mods, mod_keys));
        }
        let mc = match build_module(
            mi,
            &prog.modules[mi],
            atoms,
            mod_atom_base[mi] as usize,
            &decoded[mi],
            tab,
        ) {
            Ok(mc) => mc,
            Err(error) => break Err(error),
        };
        mod_keys.push((mc.mod_atom as u64, mi as u32));
        mods.push(mc);
        mi += 1;
    }
}

fn resolve_module_tables(
    prog: &BeamProgram,
    exp_keys: &[(u64, u32)],
    deferred_modules: &[(u64, u32)],
    mods: &mut [ModCtx],
    literals: &mut Vec<LitNode>,
) -> Result<Vec<SsaRecordDef>, CompileError> {
    let mut records = Vec::new();
    let mut mi = 0;
    loop {
        if mi == prog.modules.len() {
            break Ok(records);
        }
        if let Err(error) = resolve_module_tables_row(
            &prog.modules[mi],
            exp_keys,
            deferred_modules,
            &mut mods[mi],
            literals,
            &mut records,
        ) {
            break Err(error);
        }
        mi += 1;
    }
}

fn resolve_module_tables_row(
    module: &BeamModule,
    exp_keys: &[(u64, u32)],
    deferred_modules: &[(u64, u32)],
    ctx: &mut ModCtx,
    literals: &mut Vec<LitNode>,
    records: &mut Vec<SsaRecordDef>,
) -> Result<(), CompileError> {
    ctx.imports = resolve_imports(module, ctx, exp_keys, deferred_modules)?;
    lower_module_records(module, ctx, literals, records)
}

fn check_function_end(m: &BeamModule, end: usize) -> Result<(), CompileError> {
    let opcode = m.code[end].opcode;
    if opcode != OP_LABEL && opcode != OP_INT_CODE_END {
        return Err(lerr_at(
            "function does not end at a label",
            &m.name,
            end as u64,
        ));
    }
    Ok(())
}

/// The new function's id `count as u32` must not wrap and must differ from the `NONE`
/// sentinel `label_func` uses for "no function": at most `u32::MAX` functions, ids below `NONE`.
fn check_function_count(m: &BeamModule, count: usize) -> Result<(), CompileError> {
    if count >= NONE as usize {
        return Err(lerr_at("too many functions for u32 ids", &m.name, count as u64));
    }
    Ok(())
}

fn export_function(m: &BeamModule, label_func: &[u32], label: u32) -> Result<u32, CompileError> {
    let fid = label_func[label as usize];
    if fid == NONE {
        return Err(lerr_at(
            "export label is not a function entry",
            &m.name,
            label as u64,
        ));
    }
    Ok(fid)
}

fn resolve_import(
    m: &BeamModule,
    mc: &ModCtx,
    exp_keys: &[(u64, u32)],
    deferred_modules: &[(u64, u32)],
    index: usize,
) -> Result<Callee, CompileError> {
    let im = m.imports[index];
    let mg = mc.atom_map[im.mod_atom as usize];
    let fg = mc.atom_map[im.fun_atom as usize];
    let module = &m.atoms[im.mod_atom as usize];
    let function = &m.atoms[im.fun_atom as usize];
    if resolves_to_bif(module, function, im.arity) {
        return Ok(Callee::Bif {
            mod_atom: mg,
            fun_atom: fg,
        });
    }
    if is_closed_world_override(module, function, im.arity)
        || find_pair(deferred_modules, mg as u64).is_some()
    {
        return Ok(Callee::Apply {
            mod_atom: mg,
            fun_atom: fg,
        });
    }
    let key = pack_mfa(mg, fg, im.arity)?;
    Ok(match find_pair(exp_keys, key) {
        Some(fid) => Callee::Direct(FuncId(fid)),
        None => Callee::Apply {
            mod_atom: mg,
            fun_atom: fg,
        },
    })
}

fn check_unique_modules(prog: &BeamProgram, mod_keys: &[(u64, u32)]) -> Result<(), CompileError> {
    let mut k = 1;
    while k < mod_keys.len() {
        if mod_keys[k].0 == mod_keys[k - 1].0 {
            return Err(lerr_at(
                "duplicate module in closed-world program",
                &prog.modules[mod_keys[k].1 as usize].name,
                0,
            ));
        }
        k += 1;
    }
    Ok(())
}

/// [`narrow_instr`], for `certified_site`'s error message (not on an extracted path).
pub(crate) fn is_narrow_instr(ins: &crate::beam::BeamInstr) -> bool {
    narrow_instr(ins)
}

#[cfg(test)]
mod record_literal_tests {
    use super::*;
    use alloc::string::String;

    /// A `RECORD_EXT` literal must not repeat a field name (OTP 29.1.2 `dec_term`).
    #[test]
    fn repeated_record_field_names_are_rejected() {
        let atom = |s: &str| EtfNode::Atom(String::from(s));
        let t = EtfTerm {
            nodes: alloc::vec![atom("x"), atom("y"), atom("x")],
            root: 0,
        };
        assert!(record_keys_distinct(&t, &[0, 1]));
        assert!(!record_keys_distinct(&t, &[0, 1, 2]));
        assert!(record_keys_distinct(&t, &[]));
    }

    /// `literal_shapes`: a map with as many values as keys and a bitstring whose size fits its
    /// bytes pass; a short or long value list, or a size beyond the bytes, is refused.
    #[test]
    fn literal_shapes_of_maps_and_bitstrings() {
        let t = |nodes: Vec<EtfNode>| EtfTerm { nodes, root: 0 };
        let map = |k: usize, v: usize| EtfNode::Map { keys: alloc::vec![0; k], values: alloc::vec![0; v] };
        let bin = |n: usize, bits: u64| EtfNode::Binary { bytes: alloc::vec![0; n], bit_size: bits };
        assert!(literal_shapes(&t(alloc::vec![EtfNode::Nil, map(2, 2)])));
        assert!(!literal_shapes(&t(alloc::vec![EtfNode::Nil, map(2, 1)])));
        assert!(!literal_shapes(&t(alloc::vec![EtfNode::Nil, map(1, 2)])));
        assert!(literal_shapes(&t(alloc::vec![bin(2, 16), bin(2, 9), bin(0, 0)])));
        assert!(!literal_shapes(&t(alloc::vec![bin(2, 17)])));
        let atom = |s: &str| EtfNode::Atom(String::from(s));
        let export = |m: u32, f: u32| EtfNode::Export { module: m, function: f, arity: 1 };
        assert!(literal_shapes(&t(alloc::vec![atom("m"), atom("f"), export(0, 1)])));
        assert!(!literal_shapes(&t(alloc::vec![export(1, 2), atom("m"), atom("f")])));
    }

    /// The narrow build accepts a module with a literal table that its code does not read.
    #[test]
    fn a_literal_table_is_narrow() {
        let raw: &[u8] = include_bytes!("../../../../tests/fixtures/f0/f0.beam");
        let mut m = crate::beam::decode_module(raw).expect("decodes");
        let _ = crate::beam::take_reflection_chunks(&mut m);
        m.literals.push(alloc::vec![131, 97, 5]);
        let prog = crate::beam::BeamProgram { modules: alloc::vec![m] };
        let core = lift_program(&prog).expect("lifts");
        check_narrow(&prog, &core, true).expect("a literal table is narrow");
    }
}

#[cfg(test)]
mod register_window_tests {
    use super::*;
    use crate::beam::opcodes::OP_CALL;
    use crate::beam::BeamInstr;

    /// The narrow build's register window: X operands and implicit X counts within `MAX_REG`,
    /// no nested operand list, no typed register in a `move`.
    #[test]
    fn registers_outside_the_narrow_window_are_refused() {
        let mv = |a: BeamArg, b: BeamArg| BeamInstr { opcode: OP_MOVE, args: alloc::vec![a, b] };
        assert!(registers_narrow(&mv(BeamArg::XReg(0), BeamArg::YReg(3))));
        assert!(registers_narrow(&mv(BeamArg::XReg(1023), BeamArg::XReg(1))));
        assert!(!registers_narrow(&mv(BeamArg::XReg(1024), BeamArg::XReg(1))));
        let typed = BeamArg::TypedReg { reg: 0, is_y: false, type_idx: 0 };
        assert!(!registers_narrow(&mv(typed.clone(), BeamArg::XReg(1))));
        assert!(!registers_narrow(&mv(BeamArg::XReg(1), typed)));
        let call = |n: u64| BeamInstr { opcode: OP_CALL, args: alloc::vec![BeamArg::Unsigned(n), BeamArg::Unsigned(1)] };
        assert!(registers_narrow(&call(1024)));
        assert!(!registers_narrow(&call(1025)));
        let list = |items: Vec<BeamArg>| BeamInstr { opcode: OP_CALL, args: alloc::vec![BeamArg::Unsigned(0), BeamArg::List(items)] };
        assert!(registers_narrow(&list(alloc::vec![BeamArg::XReg(5), BeamArg::YReg(2000)])));
        assert!(!registers_narrow(&list(alloc::vec![BeamArg::XReg(1024)])));
        assert!(!registers_narrow(&list(alloc::vec![BeamArg::List(alloc::vec![])])));
        // `bs_match Fail Ctx [Commands]`: no typed register among the commands (`BSM-DST-PLAIN`).
        let bsm = |dst: BeamArg| BeamInstr {
            opcode: OP_BS_MATCH,
            args: alloc::vec![
                BeamArg::Label(3),
                BeamArg::XReg(0),
                BeamArg::List(alloc::vec![BeamArg::Atom(1), BeamArg::XReg(1), BeamArg::Nil, BeamArg::Unsigned(8), BeamArg::Unsigned(1), dst]),
            ],
        };
        assert!(registers_narrow(&bsm(BeamArg::XReg(2))));
        assert!(registers_narrow(&bsm(BeamArg::YReg(0))));
        assert!(!registers_narrow(&bsm(BeamArg::TypedReg { reg: 2, is_y: false, type_idx: 0 })));
        assert!(!registers_narrow(&bsm(BeamArg::TypedReg { reg: 0, is_y: true, type_idx: 0 })));
    }

    /// `BIF-IMPORT`: each of the 7 BIF opcodes must name a BIF other than `erlang:apply`. An import of
    /// the program's own export, which the validator accepts (it compares the arity alone), is refused.
    #[test]
    fn bif_imports_that_are_not_bifs_are_refused() {
        let atoms = ["mine", "f", "erlang", "self", "hd", "+", "binary_part", "apply"];
        let mut m = crate::beam::decode_module(include_bytes!("../../../../tests/fixtures/f0/f0.beam")).expect("decodes");
        m.atoms = atoms.iter().map(|a| String::from(*a)).collect();
        // Imports 0..=3: `mine:f/0..3`; 4..=7: a BIF of each arity; 8, 9: `erlang:apply/2,3`; 10: an
        // atom past the table.
        let im = |mod_atom: u32, fun_atom: u32, arity: u32| ImportEntry { mod_atom, fun_atom, arity };
        m.imports = alloc::vec![
            im(0, 1, 0), im(0, 1, 1), im(0, 1, 2), im(0, 1, 3),
            im(2, 3, 0), im(2, 4, 1), im(2, 5, 2), im(2, 6, 3),
            im(2, 7, 2), im(2, 7, 3), im(2, 99, 1),
        ];
        let call = |op: u16, import: BeamArg| {
            let gc = op == OP_GC_BIF1 || op == OP_GC_BIF2 || op == OP_GC_BIF3;
            let args = if op == OP_BIF0 {
                alloc::vec![import, BeamArg::XReg(0)]
            } else if gc {
                alloc::vec![BeamArg::Label(0), BeamArg::Unsigned(1), import, BeamArg::XReg(0), BeamArg::XReg(0)]
            } else {
                alloc::vec![BeamArg::Label(0), import, BeamArg::XReg(0), BeamArg::XReg(0)]
            };
            BeamInstr { opcode: op, args }
        };
        let arities = [(OP_BIF0, 0), (OP_BIF1, 1), (OP_BIF2, 2), (OP_BIF3, 3), (OP_GC_BIF1, 1), (OP_GC_BIF2, 2), (OP_GC_BIF3, 3)];
        let alone = |ins: BeamInstr| {
            let mut one = m.clone();
            one.code = alloc::vec![ins];
            first_foreign_bif_module(&BeamProgram { modules: alloc::vec![one] }) == 1
        };
        for (op, arity) in arities {
            assert!(alone(call(op, BeamArg::Unsigned(4 + arity))), "opcode {op} of a BIF");
            assert!(!alone(call(op, BeamArg::Unsigned(arity))), "opcode {op} of the program's own export");
            assert!(!alone(call(op, BeamArg::Unsigned(10))), "opcode {op} of an atom past the table");
            assert!(!alone(call(op, BeamArg::Unsigned(11))), "opcode {op} of an import past the table");
            assert!(!alone(call(op, BeamArg::XReg(4))), "opcode {op} without an import");
            assert!(!alone(BeamInstr { opcode: op, args: alloc::vec![] }), "opcode {op} without operands");
        }
        for (op, import) in [(OP_BIF2, 8), (OP_GC_BIF2, 8), (OP_BIF3, 9), (OP_GC_BIF3, 9)] {
            assert!(!alone(call(op, BeamArg::Unsigned(import))), "opcode {op} of erlang:apply");
        }
        // Any other opcode passes, whatever its operands.
        assert!(alone(BeamInstr { opcode: OP_MOVE, args: alloc::vec![BeamArg::Unsigned(0), BeamArg::XReg(0)] }));
    }

    /// Select keys outside small integers and atoms, and native record literals, are refused.
    #[test]
    fn select_keys_and_record_literals_outside_the_narrow_shape_are_refused() {
        let sel = |items: Vec<BeamArg>| BeamInstr {
            opcode: OP_SELECT_VAL,
            args: alloc::vec![BeamArg::XReg(0), BeamArg::Label(1), BeamArg::List(items)],
        };
        assert!(select_keys_narrow(&sel(alloc::vec![BeamArg::Atom(1), BeamArg::Label(2), BeamArg::LiteralInt(5), BeamArg::Label(3)])));
        assert!(!select_keys_narrow(&sel(alloc::vec![BeamArg::LiteralRef(0), BeamArg::Label(2)])));
        assert!(!select_keys_narrow(&sel(alloc::vec![BeamArg::LiteralInt(i64::MAX), BeamArg::Label(2)])));
        assert!(!select_keys_narrow(&sel(alloc::vec![BeamArg::Unsigned(1u64 << 59), BeamArg::Label(2)])));
        let plain = EtfTerm { nodes: alloc::vec![EtfNode::Nil], root: 0 };
        assert!(record_free(&plain));
        let tagged = |a: BeamArg| BeamInstr {
            opcode: OP_IS_TAGGED_TUPLE,
            args: alloc::vec![BeamArg::Label(1), BeamArg::XReg(0), a, BeamArg::Atom(1)],
        };
        assert!(tagged_arity_narrow(&tagged(BeamArg::Unsigned(u32::MAX as u64))));
        assert!(!tagged_arity_narrow(&tagged(BeamArg::Unsigned(u32::MAX as u64 + 1))));
        assert!(!tagged_arity_narrow(&tagged(BeamArg::XReg(2))));
        let landing = alloc::vec![false, false, true];
        let jump = |l: u32| BeamInstr { opcode: OP_CALL, args: alloc::vec![BeamArg::Label(l)] };
        assert!(labels_not_try(&landing, &jump(1)));
        assert!(!labels_not_try(&landing, &jump(2)));
        assert!(!labels_not_try(&landing, &jump(3)));
        let try_ins = BeamInstr { opcode: OP_TRY, args: alloc::vec![BeamArg::YReg(0), BeamArg::Label(2)] };
        assert!(labels_not_try(&landing, &try_ins));
        let jmp = BeamInstr { opcode: OP_JUMP, args: alloc::vec![BeamArg::Label(2)] };
        assert!(labels_not_try(&landing, &jmp));
        assert!(!labels_not_try(&landing, &sel(alloc::vec![BeamArg::Atom(1), BeamArg::Label(2)])));
        let ins = |op: u16, args: Vec<BeamArg>| BeamInstr { opcode: op, args };
        let landing_code = alloc::vec![
            ins(OP_LABEL, alloc::vec![BeamArg::Unsigned(2)]),
            ins(OP_TRY_CASE, alloc::vec![BeamArg::YReg(0)]),
        ];
        assert!(opens_try_landing(&landing_code, 0));
        assert!(try_case_at_landing(&landing_code, 1));
        let marked = alloc::vec![
            ins(OP_LABEL, alloc::vec![BeamArg::Unsigned(2)]),
            ins(OP_LINE, alloc::vec![]),
            ins(OP_TRY_CASE, alloc::vec![BeamArg::YReg(0)]),
        ];
        assert!(!opens_try_landing(&marked, 0));
        assert!(!try_case_at_landing(&marked, 2));
        let buried = alloc::vec![
            ins(OP_LABEL, alloc::vec![BeamArg::Unsigned(2)]),
            ins(OP_MOVE, alloc::vec![BeamArg::XReg(0), BeamArg::XReg(1)]),
            ins(OP_TRY_CASE, alloc::vec![BeamArg::YReg(0)]),
        ];
        assert!(!opens_try_landing(&buried, 0));
        assert!(!try_case_at_landing(&buried, 2));
        assert!(!try_case_at_landing(&buried[2..], 0));
        assert!(try_label_case(&landing, &try_ins));
        let try_elsewhere = BeamInstr { opcode: OP_TRY, args: alloc::vec![BeamArg::YReg(0), BeamArg::Label(1)] };
        assert!(!try_label_case(&landing, &try_elsewhere));
        let try_past = BeamInstr { opcode: OP_TRY, args: alloc::vec![BeamArg::YReg(0), BeamArg::Label(9)] };
        assert!(!try_label_case(&landing, &try_past));
    }
}

#[cfg(test)]
mod local_call_tests {
    use super::*;
    use crate::beam::BeamInstr;

    /// The local-call switch: `call` / `call_only Arity Label` and `call_last Arity Label 0` with an
    /// arity of at most 255 are in the narrow fragment; other shapes are refused.
    #[test]
    fn local_calls_in_the_narrow_fragment() {
        let ins = |op: u16, args: Vec<BeamArg>| BeamInstr { opcode: op, args };
        assert!(narrow_instr(&ins(4, alloc::vec![BeamArg::Unsigned(2), BeamArg::Label(7)])));
        assert!(narrow_instr(&ins(6, alloc::vec![BeamArg::Unsigned(255), BeamArg::Label(7)])));
        assert!(narrow_instr(&ins(
            5,
            alloc::vec![BeamArg::Unsigned(1), BeamArg::Label(7), BeamArg::Unsigned(0)]
        )));
        assert!(!narrow_instr(&ins(4, alloc::vec![BeamArg::Unsigned(256), BeamArg::Label(7)])));
        assert!(!narrow_instr(&ins(6, alloc::vec![BeamArg::Unsigned(1), BeamArg::XReg(0)])));
        // `call_last` with a frame: the deallocation count is any unsigned (the frames switch).
        assert!(narrow_instr(&ins(
            5,
            alloc::vec![BeamArg::Unsigned(1), BeamArg::Label(7), BeamArg::Unsigned(2)]
        )));
        assert!(!narrow_instr(&ins(5, alloc::vec![BeamArg::Unsigned(1), BeamArg::Label(7)])));
        assert!(!narrow_instr(&ins(4, alloc::vec![BeamArg::Unsigned(1), BeamArg::Label(7), BeamArg::Unsigned(0)])));
        // `jump Label` (the jump switch); any other operand is refused.
        assert!(narrow_instr(&ins(61, alloc::vec![BeamArg::Label(7)])));
        assert!(!narrow_instr(&ins(61, alloc::vec![BeamArg::XReg(0)])));
        assert!(!narrow_instr(&ins(61, alloc::vec![BeamArg::Label(7), BeamArg::Label(8)])));
        // Dynamic `apply` 112 is in the narrow fragment; the checker of selected code bounds its arity.
        assert!(narrow_instr(&ins(112, alloc::vec![BeamArg::Unsigned(3)])));
    }

    /// `select_val` on a register with a non-zero fail label and at least two key / label pairs is
    /// in the narrow fragment; every other shape is refused (`SELECT-ONE-PAIR` for a single pair).
    #[test]
    fn select_val_in_the_narrow_fragment() {
        let sel = |src: BeamArg, fail: u32, items: Vec<BeamArg>| BeamInstr {
            opcode: 59,
            args: alloc::vec![src, BeamArg::Label(fail), BeamArg::List(items)],
        };
        let pair = |key: BeamArg, label: u32| alloc::vec![BeamArg::Atom(1), BeamArg::Label(2), key, BeamArg::Label(label)];
        assert!(narrow_instr(&sel(BeamArg::XReg(0), 7, pair(BeamArg::LiteralInt(5), 3))));
        assert!(narrow_instr(&sel(BeamArg::XReg(0), 7, pair(BeamArg::Unsigned(5), 3))));
        // One pair, no pair, an odd number of items.
        assert!(!narrow_instr(&sel(BeamArg::XReg(0), 7, alloc::vec![BeamArg::Atom(1), BeamArg::Label(2)])));
        assert!(!narrow_instr(&sel(BeamArg::XReg(0), 7, alloc::vec![])));
        let mut odd = pair(BeamArg::LiteralInt(5), 3);
        odd.push(BeamArg::Atom(3));
        assert!(!narrow_instr(&sel(BeamArg::XReg(0), 7, odd)));
        // A zero label, a zero fail label, a key outside `switch_key_shape`.
        assert!(!narrow_instr(&sel(BeamArg::XReg(0), 7, pair(BeamArg::LiteralInt(5), 0))));
        assert!(!narrow_instr(&sel(BeamArg::XReg(0), 0, pair(BeamArg::LiteralInt(5), 3))));
        assert!(!narrow_instr(&sel(BeamArg::XReg(0), 7, pair(BeamArg::LiteralRef(0), 3))));
        // An x or y register subject, plain or typed; a constant subject is refused.
        let typed = |is_y: bool| BeamArg::TypedReg { reg: 0, is_y, type_idx: 1 };
        for subject in [typed(false), typed(true), BeamArg::YReg(0)] {
            assert!(narrow_instr(&sel(subject, 7, pair(BeamArg::LiteralInt(5), 3))));
        }
        for subject in [BeamArg::Atom(1), BeamArg::LiteralInt(5), BeamArg::LiteralRef(0)] {
            assert!(!narrow_instr(&sel(subject, 7, pair(BeamArg::LiteralInt(5), 3))));
        }
    }

    /// `select_tuple_arity` takes `select_val`'s shape: a register, a non-zero fail label, at least
    /// two arity / label pairs.
    #[test]
    fn select_tuple_arity_in_the_narrow_fragment() {
        let sel = |src: BeamArg, fail: u32, items: Vec<BeamArg>| BeamInstr {
            opcode: 60,
            args: alloc::vec![src, BeamArg::Label(fail), BeamArg::List(items)],
        };
        let two = |label: u32| alloc::vec![BeamArg::Unsigned(2), BeamArg::Label(2), BeamArg::Unsigned(3), BeamArg::Label(label)];
        assert!(narrow_instr(&sel(BeamArg::XReg(0), 7, two(3))));
        // One pair, an odd number of items, a zero label, a zero fail label.
        assert!(!narrow_instr(&sel(BeamArg::XReg(0), 7, alloc::vec![BeamArg::Unsigned(2), BeamArg::Label(2)])));
        let mut odd = two(3);
        odd.push(BeamArg::Unsigned(4));
        assert!(!narrow_instr(&sel(BeamArg::XReg(0), 7, odd)));
        assert!(!narrow_instr(&sel(BeamArg::XReg(0), 7, two(0))));
        assert!(!narrow_instr(&sel(BeamArg::XReg(0), 0, two(3))));
        let typed = |is_y: bool| BeamArg::TypedReg { reg: 0, is_y, type_idx: 1 };
        for subject in [typed(false), typed(true), BeamArg::YReg(0)] {
            assert!(narrow_instr(&sel(subject, 7, two(3))));
        }
    }
}

#[cfg(test)]
mod call_fun2_tests {
    use super::*;
    use crate::beam::BeamInstr;

    /// The FunT switch admits `call_fun2 Tag Arity Func` with an arity of at most 255 and a closure
    /// operand that is an x register or a scalar F0 constant; a module literal as the closure is refused.
    #[test]
    fn call_fun2_closure_operand_is_not_a_literal() {
        let ins = |args: Vec<BeamArg>| BeamInstr { opcode: 178, args };
        assert!(narrow_instr(&ins(alloc::vec![BeamArg::Atom(1), BeamArg::Unsigned(2), BeamArg::XReg(2)])));
        assert!(narrow_instr(&ins(alloc::vec![
            BeamArg::Atom(1),
            BeamArg::Unsigned(2),
            BeamArg::TypedReg { reg: 2, is_y: false, type_idx: 7 }
        ])));
        assert!(!narrow_instr(&ins(alloc::vec![
            BeamArg::Atom(1),
            BeamArg::Unsigned(2),
            BeamArg::TypedReg { reg: 2, is_y: true, type_idx: 7 }
        ])));
        assert!(!narrow_instr(&ins(alloc::vec![BeamArg::Atom(1), BeamArg::Unsigned(2), BeamArg::LiteralRef(0)])));
        assert!(!narrow_instr(&ins(alloc::vec![BeamArg::Atom(1), BeamArg::Unsigned(2), BeamArg::YReg(0)])));
        assert!(!narrow_instr(&ins(alloc::vec![BeamArg::Atom(1), BeamArg::Unsigned(256), BeamArg::XReg(2)])));
        assert!(!narrow_instr(&ins(alloc::vec![
            BeamArg::TypedReg { reg: 0, is_y: false, type_idx: 1 },
            BeamArg::Unsigned(2),
            BeamArg::XReg(2)
        ])));
    }
}

#[cfg(test)]
mod literal_move_tests {
    use super::*;
    use crate::beam::BeamInstr;

    /// `move {literal, i}` into an x or a y register is in the narrow fragment; a literal where a
    /// shape has another operand is refused.
    #[test]
    fn literal_move_in_the_narrow_fragment() {
        let ins = |op: u16, args: Vec<BeamArg>| BeamInstr { opcode: op, args };
        assert!(narrow_instr(&ins(64, alloc::vec![BeamArg::LiteralRef(0), BeamArg::XReg(3)])));
        assert!(narrow_instr(&ins(64, alloc::vec![BeamArg::LiteralRef(0), BeamArg::YReg(0)])));
        assert!(!narrow_instr(&ins(4, alloc::vec![BeamArg::LiteralRef(0), BeamArg::Label(7)])));
    }

    /// The pool check behind `ConstLiteral`: children name earlier nodes, maps pair keys with
    /// values, bitstrings fit their bytes, no native record, no `fun erlang:apply/2,3`.
    #[test]
    fn pool_nodes_in_the_narrow_fragment() {
        let names = ["erlang", "apply", "lists", "map"];
        let p = SsaProgram {
            atom_table: names.iter().map(|n| String::from(*n)).collect(),
            ..SsaProgram::default()
        };
        assert!(pool_node_narrow(&p, &LitNode::Cons { head: 0, tail: 1 }, 2));
        assert!(!pool_node_narrow(&p, &LitNode::Cons { head: 0, tail: 2 }, 2));
        assert!(pool_node_narrow(&p, &LitNode::Tuple(alloc::vec![0, 1]), 2));
        assert!(!pool_node_narrow(&p, &LitNode::Tuple(alloc::vec![3]), 2));
        assert!(pool_node_narrow(&p, &LitNode::Map { keys: alloc::vec![0], values: alloc::vec![1] }, 2));
        assert!(!pool_node_narrow(&p, &LitNode::Map { keys: alloc::vec![0], values: alloc::vec![] }, 2));
        assert!(pool_node_narrow(&p, &LitNode::Binary { bytes: alloc::vec![0], bit_size: 8 }, 0));
        assert!(!pool_node_narrow(&p, &LitNode::Binary { bytes: alloc::vec![0], bit_size: 9 }, 0));
        assert!(!pool_node_narrow(
            &p,
            &LitNode::NativeRecord {
                mod_atom: 0,
                name_atom: 0,
                exported: true,
                field_atoms: alloc::vec![],
                values: alloc::vec![],
            },
            0
        ));
        assert!(pool_node_narrow(&p, &LitNode::Small(1), 0));
        // LIT-POOL-NO-APPLY-FUN: `fun erlang:apply/2,3` is refused, every other export fun kept
        let ef = |m: u32, f: u32, a: u32| LitNode::ExternalFun { mod_atom: m, fun_atom: f, arity: a };
        assert!(!pool_node_narrow(&p, &ef(0, 1, 2), 0));
        assert!(!pool_node_narrow(&p, &ef(0, 1, 3), 0));
        assert!(pool_node_narrow(&p, &ef(0, 1, 1), 0));
        assert!(pool_node_narrow(&p, &ef(0, 1, 4), 0));
        assert!(pool_node_narrow(&p, &ef(2, 3, 2), 0));
        assert!(pool_node_narrow(&p, &ef(2, 1, 2), 0));
        assert!(pool_node_narrow(&p, &ef(0, 3, 2), 0));
    }

    /// FLOAT-FINITE: an infinity or a NaN is refused as a pool node and as a float constant; every
    /// finite double, the largest, the least and both zeros among them, is kept.
    #[test]
    fn non_finite_float_constants_are_refused() {
        let p = SsaProgram::default();
        let konst = |bits: u64| SsaInstr::ConstFloatBits { dst: crate::ssa::ValId(0), bits };
        // 0.0, -0.0, 1.5, the largest double and its negation, the least normal and subnormal ones
        for bits in [
            0,
            0x8000_0000_0000_0000,
            0x3FF8_0000_0000_0000,
            0x7FEF_FFFF_FFFF_FFFF,
            0xFFEF_FFFF_FFFF_FFFF,
            0x0010_0000_0000_0000,
            1,
        ] {
            assert!(pool_node_narrow(&p, &LitNode::FloatBits(bits), 0));
            assert!(!refused_instr(&p, &[], &konst(bits)));
        }
        // the infinities, a quiet NaN of each sign, a signalling NaN
        for bits in [
            0x7FF0_0000_0000_0000,
            0xFFF0_0000_0000_0000,
            0x7FF8_0000_0000_0000,
            0xFFF8_0000_0000_0000,
            0x7FF0_0000_0000_0001,
        ] {
            assert!(!pool_node_narrow(&p, &LitNode::FloatBits(bits), 0));
            assert!(refused_instr(&p, &[], &konst(bits)));
        }
    }
}

#[cfg(test)]
mod local_bif_call_tests {
    use super::*;
    use crate::ssa::{BlockId, CallConv, SsaBlock, ValId};

    fn function(id: u32, m: u32, f: u32, arity: u16) -> SsaFunction {
        SsaFunction {
            id: FuncId(id),
            mod_atom: m,
            fun_atom: f,
            arity,
            conv: CallConv::Boxed,
            param_types: alloc::vec![],
            ret_types: alloc::vec![],
            blocks: alloc::vec![],
            val_types: alloc::vec![],
        }
    }

    /// LOCAL-CALL-BIF-STUB: a direct call (and a direct tail call, and a closure) whose callee's own
    /// name resolves BIF first (an OTP BIF or a direct-BIF override) is refused; any other callee is kept; a
    /// callee outside the program's functions is refused (fail-closed).
    #[test]
    fn direct_calls_to_and_closures_over_bif_named_functions_are_refused() {
        let names = ["lists", "reverse", "m", "f", "binary", "bin_to_list"];
        let p = SsaProgram {
            atom_table: names.iter().map(|n| String::from(*n)).collect(),
            functions: alloc::vec![function(0, 0, 1, 2), function(1, 2, 3, 1), function(2, 4, 5, 3)],
            ..SsaProgram::default()
        };
        let call = |c: u32| SsaInstr::CallDirect { dsts: alloc::vec![ValId(0)], callee: FuncId(c), args: alloc::vec![], exc: None };
        assert!(refused_instr(&p, &[], &call(0)));
        assert!(!refused_instr(&p, &[], &call(1)));
        assert!(refused_instr(&p, &[], &call(2)));
        assert!(refused_instr(&p, &[], &call(3)));
        let closure = |c: u32| SsaInstr::MakeFun { dst: ValId(0), callee: FuncId(c), free: alloc::vec![] };
        assert!(refused_instr(&p, &[], &closure(0)));
        assert!(!refused_instr(&p, &[], &closure(1)));
        assert!(refused_instr(&p, &[], &closure(2)));
        assert!(refused_instr(&p, &[], &closure(3)));
        let tail = |c: u32| SsaBlock {
            id: BlockId(0),
            params: alloc::vec![],
            instrs: alloc::vec![],
            term: SsaTerm::TailCallDirect { callee: FuncId(c), args: alloc::vec![] },
        };
        assert!(refused_block(&p, &[], &tail(0)));
        assert!(!refused_block(&p, &[], &tail(1)));
        assert!(refused_block(&p, &[], &tail(2)));
        // an override beamrt never resolves to the export is shadowed too: a local call to
        // `erlang:hibernate/0` is refused (OTP's loader rewrites its recursive stub)
        let names = ["erlang", "hibernate"];
        let q = SsaProgram {
            atom_table: names.iter().map(|n| String::from(*n)).collect(),
            functions: alloc::vec![function(0, 0, 1, 0)],
            ..SsaProgram::default()
        };
        assert!(refused_instr(&q, &[], &call(0)));
    }

    /// OVERRIDE-EXPORT-FALLBACK: a module exporting `erlang:garbage_collect/1,2` or
    /// `erlang:hibernate/0` is accepted (`export_shadowed` drops them); any other closed-world
    /// override still refuses its module.
    #[test]
    fn only_unshadowed_override_exports_refuse_their_module() {
        let c = crate::build_mode::CERTIFIED_BUILD;
        assert!(export_shadowed("erlang", "hibernate", 0));
        assert!(export_shadowed("prim_tty", "isatty", 1));
        assert!(export_shadowed("lists", "reverse", 2));
        assert!(export_shadowed("code", "which", 1));
        assert!(!export_shadowed("init", "get_argument", 1));
        assert!(!export_shadowed("prim_inet", "send", 2));
        assert!(super::super::bifs::export_shadowed_mode(c, "prim_inet", "send", 2));
        assert!(super::super::bifs::export_shadowed_mode(c, "code", "ensure_loaded", 1));
        assert!(!super::super::bifs::export_shadowed_mode(c, "init", "get_argument", 1));
        assert!(!super::super::bifs::export_shadowed_mode(0, "code", "ensure_loaded", 1));
        assert!(!export_shadowed("m", "f", 1));
    }

    /// No closed-world override is `override_unshadowed` today: every one is shadowed in the
    /// certified build or OTP boot export-first, so `exports_override` refuses no module for its
    /// names (RESOLVE-CALL-FALLBACK).
    #[test]
    fn every_override_is_covered() {
        macro_rules! check {
            ($( $m:literal : $f:literal / $a:literal => $right:ident $implementation:path ),*; ) => {
                $( assert!(!override_unshadowed($m, $f, $a), "{}:{}/{}", $m, $f, $a); )*
            };
        }
        crate::closed_world_overrides!(check,);
    }
}

#[cfg(test)]
mod frames_tests {
    use super::*;
    use crate::beam::BeamInstr;

    /// The data, closure, test, comparison, trim, error, remote call and `swap` opcodes (`data_opcode`) on any validated operand,
    /// and the shapes `data_narrow` refuses.
    #[test]
    fn data_and_tests_in_the_narrow_fragment() {
        let ins = |op: u16, args: Vec<BeamArg>| BeamInstr { opcode: op, args };
        use BeamArg::{Atom, Label, List, LiteralInt, LiteralRef, TypedReg, Unsigned, XReg, YReg};
        let typed = || TypedReg { reg: 0, is_y: true, type_idx: 0 };
        for op in CERTIFIED_OPCODES {
            assert!(opcode_allowed(op) && !data_opcode(op), "{op}");
        }
        assert!(narrow_instr(&ins(179, alloc::vec![])));
        assert!(!narrow_instr(&ins(179, alloc::vec![Unsigned(0)])));
        assert!(narrow_instr(&ins(
            177,
            alloc::vec![Label(0), Unsigned(0), Unsigned(1), Unsigned(8), XReg(0), List(alloc::vec![])]
        )));
        assert!(!narrow_instr(&ins(
            177,
            alloc::vec![Label(3), Unsigned(0), Unsigned(1), Unsigned(8), XReg(0), List(alloc::vec![])]
        )));
        assert!(!narrow_instr(&ins(
            177,
            alloc::vec![Label(0), Unsigned(0), Unsigned(1), Unsigned(u32::MAX as u64 + 1), XReg(0), List(alloc::vec![])]
        )));
        assert!(!narrow_instr(&ins(
            177,
            alloc::vec![Label(0), Unsigned(0), Unsigned(1), Unsigned(8), XReg(0), List(alloc::vec![Unsigned(0)])]
        )));
        for op in [45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 77, 114, 129, 156] {
            assert!(narrow_instr(&ins(op, alloc::vec![Label(3), typed()])), "{op}");
        }
        assert!(narrow_instr(&ins(115, alloc::vec![Label(3), typed(), Unsigned(2)])));
        for op in [48, 52, 56, 57, 156] {
            assert!(!narrow_instr(&ins(op, alloc::vec![Label(0), XReg(0)])), "{op}");
        }
        for op in 39..=44 {
            assert!(narrow_instr(&ins(op, alloc::vec![Label(3), typed(), LiteralRef(0)])), "{op}");
            assert!(!narrow_instr(&ins(op, alloc::vec![Label(0), XReg(0), XReg(1)])), "{op}");
        }
        assert!(narrow_instr(&ins(136, alloc::vec![Unsigned(1), Unsigned(1)])));
        for op in [72, 74, 180] {
            assert!(narrow_instr(&ins(op, alloc::vec![typed()])), "{op}");
        }
        assert!(narrow_instr(&ins(73, alloc::vec![])));
        assert!(narrow_instr(&ins(169, alloc::vec![typed(), YReg(1)])));
        assert!(narrow_instr(&ins(7, alloc::vec![Unsigned(2), Unsigned(0)])));
        assert!(narrow_instr(&ins(8, alloc::vec![Unsigned(2), Unsigned(0), Unsigned(1)])));
        assert!(narrow_instr(&ins(113, alloc::vec![Unsigned(2), Unsigned(1)])));
        assert!(narrow_instr(&ins(112, alloc::vec![Unsigned(2)])));
        assert!(narrow_instr(&ins(OP_BIF0, alloc::vec![Unsigned(0), XReg(0)])));
        let gc = |op: u16| op == OP_GC_BIF1 || op == OP_GC_BIF2 || op == OP_GC_BIF3;
        for op in [OP_BIF1, OP_BIF2, OP_BIF3, OP_GC_BIF1, OP_GC_BIF2, OP_GC_BIF3] {
            let call = |fail: BeamArg| {
                let mut args = alloc::vec![fail];
                if gc(op) {
                    args.push(Unsigned(1));
                }
                args.push(Unsigned(0));
                args.push(typed());
                args.push(XReg(0));
                ins(op, args)
            };
            assert!(narrow_instr(&call(Label(0))), "{op}");
            assert!(narrow_instr(&call(Label(3))), "{op}");
            assert!(!narrow_instr(&call(Unsigned(0))), "{op}");
            assert!(!narrow_instr(&ins(op, alloc::vec![])), "{op}");
        }
        for op in [12, 123, 126, 151, 153, 184, 186] {
            assert!(!data_opcode(op), "{op}");
        }
        let make_fun = |dst: BeamArg, free: BeamArg| ins(171, alloc::vec![Unsigned(0), dst, free]);
        for free in [XReg(1), YReg(1), typed(), Atom(1), LiteralRef(0)] {
            assert!(narrow_instr(&make_fun(XReg(0), List(alloc::vec![free.clone()]))), "{free:?}");
            assert!(narrow_instr(&make_fun(YReg(0), List(alloc::vec![XReg(0), free.clone()]))), "{free:?}");
        }
        assert!(!narrow_instr(&make_fun(XReg(0), List(alloc::vec![Label(3)]))));
        assert!(!narrow_instr(&make_fun(XReg(0), XReg(1))));
        for op in [38, 54, 61, 71, 75, 135, 137, 179] {
            assert!(!data_opcode(op), "{op}");
        }
        let arity = |label: u32, n: u64| ins(58, alloc::vec![Label(label), XReg(0), Unsigned(n)]);
        assert!(narrow_instr(&arity(3, u32::MAX as u64)));
        assert!(!narrow_instr(&arity(3, u32::MAX as u64 + 1)));
        assert!(!narrow_instr(&arity(0, 2)));
        assert!(narrow_instr(&ins(159, alloc::vec![Label(3), XReg(0), Unsigned(2), Atom(1)])));
        assert!(narrow_instr(&ins(65, alloc::vec![typed(), XReg(1), YReg(0)])));
        assert!(narrow_instr(&ins(66, alloc::vec![XReg(0), Unsigned(1), YReg(0)])));
        assert!(narrow_instr(&ins(69, alloc::vec![LiteralRef(0), LiteralInt(i64::MAX), XReg(0)])));
        assert!(narrow_instr(&ins(162, alloc::vec![YReg(0), XReg(0)])));
        assert!(narrow_instr(&ins(163, alloc::vec![typed(), YReg(0)])));
        assert!(narrow_instr(&ins(164, alloc::vec![XReg(0), List(alloc::vec![Atom(1), typed(), LiteralRef(0)])])));
        assert!(!narrow_instr(&ins(164, alloc::vec![XReg(0), List(alloc::vec![Label(3)])])));
    }

    /// The map opcodes: a `put_map_assoc` / `put_map_exact` that raises (label 0) with pairs of sources, a
    /// `has_map_fields` with a real label and 1 to 15 keys, a `get_map_elements` with a real label and pairs
    /// of a source and a register.
    #[test]
    fn maps_in_the_narrow_fragment() {
        let ins = |op: u16, args: Vec<BeamArg>| BeamInstr { opcode: op, args };
        use BeamArg::{Atom, Label, List, LiteralRef, TypedReg, Unsigned, XReg, YReg};
        let typed = || TypedReg { reg: 0, is_y: true, type_idx: 0 };
        let put = |op: u16, label: u32, pairs: Vec<BeamArg>| ins(op, alloc::vec![Label(label), typed(), YReg(0), Unsigned(1), List(pairs)]);
        for op in [154, 155] {
            assert!(narrow_instr(&put(op, 0, alloc::vec![Atom(1), typed(), LiteralRef(0), XReg(1)])), "{op}");
            assert!(!narrow_instr(&put(op, 3, alloc::vec![Atom(1), XReg(1)])), "{op}: a label");
            assert!(!narrow_instr(&put(op, 0, alloc::vec![])), "{op}: no pair");
            assert!(!narrow_instr(&put(op, 0, alloc::vec![Atom(1), XReg(1), Atom(2)])), "{op}: half a pair");
            assert!(!narrow_instr(&put(op, 0, alloc::vec![Atom(1), Label(3)])), "{op}: no source");
        }
        let read = |op: u16, label: u32, items: Vec<BeamArg>| ins(op, alloc::vec![Label(label), typed(), List(items)]);
        assert!(narrow_instr(&read(157, 3, alloc::vec![typed()])));
        assert!(narrow_instr(&read(157, 3, alloc::vec![Atom(1); 15])));
        assert!(!narrow_instr(&read(157, 3, alloc::vec![Atom(1); 16])));
        assert!(!narrow_instr(&read(157, 3, alloc::vec![])));
        assert!(!narrow_instr(&read(157, 0, alloc::vec![Atom(1)])));
        assert!(!narrow_instr(&read(157, 3, alloc::vec![Label(3)])));
        assert!(narrow_instr(&read(158, 3, alloc::vec![Atom(1), XReg(0), typed(), YReg(1)])));
        assert!(!narrow_instr(&read(158, 0, alloc::vec![Atom(1), XReg(0)])));
        assert!(!narrow_instr(&read(158, 3, alloc::vec![])));
        assert!(!narrow_instr(&read(158, 3, alloc::vec![Atom(1), XReg(0), Atom(2)])));
        assert!(!narrow_instr(&read(158, 3, alloc::vec![XReg(0), Atom(1)])));
        assert!(!narrow_instr(&ins(158, alloc::vec![Label(3), typed()])));
    }

    /// `update_record` (181): atom hint, size fitting `u32`, source operand, at least one
    /// `(1..=size, source)` pair.
    #[test]
    fn update_record_in_the_narrow_fragment() {
        let ins = |op: u16, args: Vec<BeamArg>| BeamInstr { opcode: op, args };
        use BeamArg::{Atom, Label, List, LiteralRef, TypedReg, Unsigned, XReg, YReg};
        let typed = || TypedReg { reg: 0, is_y: true, type_idx: 0 };
        let upd = |hint: BeamArg, size: u64, src: BeamArg, pairs: Vec<BeamArg>| {
            ins(181, alloc::vec![hint, Unsigned(size), src, YReg(0), List(pairs)])
        };
        assert!(narrow_instr(&upd(Atom(1), 3, typed(), alloc::vec![Unsigned(1), LiteralRef(0), Unsigned(3), XReg(1)])));
        assert!(!narrow_instr(&upd(Unsigned(0), 3, XReg(0), alloc::vec![Unsigned(1), XReg(1)])));
        assert!(!narrow_instr(&upd(Atom(1), u32::MAX as u64 + 1, XReg(0), alloc::vec![Unsigned(1), XReg(1)])));
        assert!(!narrow_instr(&upd(Atom(1), 3, Label(3), alloc::vec![Unsigned(1), XReg(1)])));
        assert!(!narrow_instr(&upd(Atom(1), 3, XReg(0), alloc::vec![])));
        assert!(!narrow_instr(&upd(Atom(1), 3, XReg(0), alloc::vec![Unsigned(1)])));
        assert!(!narrow_instr(&upd(Atom(1), 3, XReg(0), alloc::vec![Unsigned(0), XReg(1)])));
        assert!(!narrow_instr(&upd(Atom(1), 3, XReg(0), alloc::vec![Unsigned(4), XReg(1)])));
        assert!(!narrow_instr(&upd(Atom(1), 3, XReg(0), alloc::vec![Unsigned(1), Label(3)])));
        assert!(!narrow_instr(&ins(181, alloc::vec![Atom(1), Unsigned(3), XReg(0), YReg(0)])));
    }

    /// The frames switch: `allocate` / `allocate_heap` / `deallocate` with unsigned counts (a heap
    /// need, here and in `test_heap`, also as an alloc list), `move`
    /// over plain X and Y registers, `init_yregs` of Y registers, `swap` of any two registers.
    #[test]
    fn frames_in_the_narrow_fragment() {
        let ins = |op: u16, args: Vec<BeamArg>| BeamInstr { opcode: op, args };
        use BeamArg::{AllocList, List, Unsigned, XReg, YReg};
        assert!(narrow_instr(&ins(12, alloc::vec![Unsigned(2), Unsigned(1)])));
        assert!(narrow_instr(&ins(13, alloc::vec![Unsigned(2), Unsigned(3), Unsigned(1)])));
        assert!(narrow_instr(&ins(13, alloc::vec![Unsigned(2), AllocList(alloc::vec![(0, 3), (2, 1)]), Unsigned(1)])));
        assert!(!narrow_instr(&ins(13, alloc::vec![AllocList(alloc::vec![(0, 3)]), Unsigned(3), Unsigned(1)])));
        assert!(narrow_instr(&ins(16, alloc::vec![Unsigned(3), Unsigned(1)])));
        assert!(narrow_instr(&ins(16, alloc::vec![AllocList(alloc::vec![(0, 3), (2, 1)]), Unsigned(1)])));
        assert!(narrow_instr(&ins(18, alloc::vec![Unsigned(2)])));
        assert!(narrow_instr(&ins(2, alloc::vec![BeamArg::Atom(0), BeamArg::Atom(1), Unsigned(255)])));
        assert!(!narrow_instr(&ins(2, alloc::vec![BeamArg::Atom(0), BeamArg::Atom(1), Unsigned(256)])));
        assert!(narrow_instr(&ins(64, alloc::vec![YReg(0), XReg(1)])));
        assert!(narrow_instr(&ins(64, alloc::vec![XReg(0), YReg(1)])));
        assert!(narrow_instr(&ins(169, alloc::vec![XReg(0), YReg(1)])));
        assert!(narrow_instr(&ins(172, alloc::vec![List(alloc::vec![YReg(0), YReg(2)])])));
        assert!(!narrow_instr(&ins(172, alloc::vec![List(alloc::vec![XReg(0)])])));
        assert!(!narrow_instr(&ins(172, alloc::vec![YReg(0)])));
    }

    /// R10 witness (`Top/FramesWitness.lean`): `erl_parse:ret_err/2` of hello88 (OTP 29.1.2
    /// stdlib), a framed function, passes the narrow check instruction by instruction.
    #[test]
    fn frames_witness_ret_err() {
        use BeamArg::{Atom, Label, Unsigned, XReg, YReg};
        let ins = |op: u16, args: Vec<BeamArg>| crate::beam::BeamInstr { opcode: op, args };
        let code = [
            ins(153, alloc::vec![Unsigned(104)]),
            ins(2, alloc::vec![Atom(0), Atom(115), Unsigned(2)]),
            ins(1, alloc::vec![Unsigned(191)]),
            ins(12, alloc::vec![Unsigned(1), Unsigned(2)]),
            ins(64, alloc::vec![XReg(1), YReg(0)]),
            ins(153, alloc::vec![Unsigned(105)]),
            ins(4, alloc::vec![Unsigned(1), Label(210)]),
            ins(64, alloc::vec![YReg(0), XReg(1)]),
            ins(5, alloc::vec![Unsigned(2), Label(417), Unsigned(1)]),
        ];
        for i in code.iter() {
            assert!(narrow_instr(i), "{:?}", i);
        }
    }

    /// `map_keys_distinct`: a literal map naming the same key twice is refused, whether the two
    /// keys are one node, equal nodes, the same integer as a small and a bignum, two maps (their
    /// bindings are unordered) or tuples holding equal elements; distinct keys pass.
    #[test]
    fn literal_map_keys_distinct() {
        let map = |keys: Vec<u32>| {
            let values = keys.clone();
            LitNode::Map { keys, values }
        };
        let mut pool = alloc::vec![
            LitNode::Atom(1),                                              // 0
            LitNode::Atom(2),                                              // 1
            LitNode::Atom(1),                                              // 2
            LitNode::Small(300),                                           // 3
            LitNode::BigInt { negative: false, magnitude_le: alloc::vec![0x2C, 0x01, 0] }, // 4
            LitNode::Tuple(alloc::vec![0, 3]),                             // 5
            LitNode::Tuple(alloc::vec![2, 4]),                             // 6
            LitNode::Tuple(alloc::vec![1, 3]),                             // 7
            LitNode::Map { keys: alloc::vec![0], values: alloc::vec![1] }, // 8
            LitNode::Map { keys: alloc::vec![1], values: alloc::vec![0] }, // 9
            LitNode::Binary { bytes: alloc::vec![0xA0], bit_size: 3 },     // 10
            LitNode::Binary { bytes: alloc::vec![0xBF], bit_size: 3 },     // 11
            LitNode::BigInt { negative: true, magnitude_le: alloc::vec![0] }, // 12
            LitNode::Small(0),                                             // 13
        ];
        let base = pool.len();
        pool.push(map(alloc::vec![0, 1, 3])); // distinct
        pool.push(map(alloc::vec![0, 0])); // one node twice
        pool.push(map(alloc::vec![0, 2])); // equal atoms
        pool.push(map(alloc::vec![3, 4])); // 300 as a small and a bignum
        pool.push(map(alloc::vec![5, 6])); // equal tuples
        pool.push(map(alloc::vec![5, 7])); // distinct tuples
        pool.push(map(alloc::vec![8, 9])); // two maps
        pool.push(map(alloc::vec![10, 11])); // equal partial bytes
        pool.push(map(alloc::vec![12, 13])); // -0 and 0
        let expect = [true, false, false, false, false, true, false, false, false];
        let mut i = 0;
        while i < expect.len() {
            assert_eq!(map_keys_distinct(&pool, base + i), expect[i], "map {i}");
            i += 1;
        }
        assert!(map_keys_distinct(&pool, 0));
        // Two tuple keys whose children are not before them: the walk stops as possibly the same.
        let k = pool.len() as u32;
        pool.push(LitNode::Tuple(alloc::vec![k + 2]));
        pool.push(LitNode::Tuple(alloc::vec![k + 3]));
        pool.push(LitNode::Atom(1));
        pool.push(LitNode::Atom(2));
        pool.push(map(alloc::vec![k, k + 1]));
        assert!(!map_keys_distinct(&pool, pool.len() - 1));
    }
}

#[cfg(test)]
mod nif_query_row_tests {
    use super::*;

    /// NIFSTART-EMIT: the certified build keeps a primitive row only in the `nif_start` query's
    /// shape: `NifStart` on three operands, one `Bool` destination, no exception edge.
    #[test]
    fn only_the_query_row_is_kept() {
        let types = alloc::vec![ValType::Term, ValType::Bool];
        let three = [ValId(0), ValId(0), ValId(0)];
        assert!(nif_query_row(&types, &[ValId(1)], &PrimOp::NifStart, &three, true));
        assert!(!nif_query_row(&types, &[ValId(1)], &PrimOp::NifStart, &three, false));
        assert!(!nif_query_row(&types, &[ValId(0)], &PrimOp::NifStart, &three, true));
        assert!(!nif_query_row(&types, &[], &PrimOp::NifStart, &[], true));
        assert!(!nif_query_row(&types, &[ValId(2)], &PrimOp::NifStart, &three, true));
        assert!(!nif_query_row(&types, &[ValId(1)], &PrimOp::GetException, &three, true));
    }

    #[test]
    fn recv_in_the_narrow_fragment() {
        let ins = |op: u16, args: Vec<BeamArg>| crate::beam::BeamInstr { opcode: op, args };
        use BeamArg::{Label, XReg, YReg};
        assert!(narrow_instr(&ins(21, alloc::vec![])));
        assert!(!narrow_instr(&ins(21, alloc::vec![XReg(0)])));
        assert!(narrow_instr(&ins(22, alloc::vec![])));
        assert!(narrow_instr(&ins(23, alloc::vec![Label(3), XReg(0)])));
        assert!(!narrow_instr(&ins(23, alloc::vec![Label(0), XReg(0)])));
        assert!(narrow_instr(&ins(24, alloc::vec![Label(3)])));
        assert!(!narrow_instr(&ins(24, alloc::vec![Label(0)])));
        assert!(narrow_instr(&ins(25, alloc::vec![Label(3)])));
        assert!(narrow_instr(&ins(26, alloc::vec![Label(3), YReg(0)])));
        assert!(!narrow_instr(&ins(26, alloc::vec![Label(0), YReg(0)])));
        assert!(narrow_instr(&ins(173, alloc::vec![YReg(0), XReg(0)])));
        assert!(!narrow_instr(&ins(173, alloc::vec![YReg(0)])));
        assert!(narrow_instr(&ins(174, alloc::vec![YReg(0)])));
        assert!(narrow_instr(&ins(175, alloc::vec![YReg(0)])));
        assert!(narrow_instr(&ins(176, alloc::vec![YReg(0)])));
        let p = SsaProgram {
            atom_table: Vec::new(),
            functions: Vec::new(),
            literals: Vec::new(),
            records: Vec::new(),
            exports: Vec::new(),
            on_load: Vec::new(),
        };
        let vt = [ValType::Term, ValType::Bool];
        let p0 = |op: PrimOp, args: Vec<ValId>, fail: Option<crate::ssa::BlockId>| SsaInstr::Prim {
            dsts: Vec::new(),
            op,
            args,
            fail,
        };
        assert!(!refused_instr(&p, &vt, &p0(PrimOp::RecvNext, alloc::vec![], None)));
        assert!(refused_instr(&p, &vt, &p0(PrimOp::RecvNext, alloc::vec![], Some(crate::ssa::BlockId(1)))));
        assert!(!refused_instr(&p, &vt, &p0(PrimOp::RecvTimeout, alloc::vec![], None)));
        assert!(!refused_instr(&p, &vt, &p0(PrimOp::CheckTimeout, alloc::vec![ValId(0)], None)));
        assert!(refused_instr(&p, &vt, &p0(PrimOp::CheckTimeout, alloc::vec![ValId(0)], Some(crate::ssa::BlockId(1)))));
        assert!(!refused_instr(&p, &vt, &p0(PrimOp::RecvMarkerBind, alloc::vec![ValId(0), ValId(0)], None)));
        assert!(!refused_instr(&p, &vt, &p0(PrimOp::RecvMarkerUse, alloc::vec![ValId(0)], None)));
        assert!(!refused_instr(&p, &vt, &p0(PrimOp::RecvMarkerClear, alloc::vec![ValId(0)], None)));
        assert!(!refused_instr(
            &p,
            &vt,
            &SsaInstr::Prim {
                dsts: alloc::vec![ValId(0)],
                op: PrimOp::RecvMarkerReserve,
                args: Vec::new(),
                fail: None,
            }
        ));
        assert!(refused_instr(
            &p,
            &vt,
            &SsaInstr::Prim {
                dsts: alloc::vec![ValId(1)],
                op: PrimOp::RecvMarkerReserve,
                args: Vec::new(),
                fail: None,
            }
        ));
    }

    #[test]
    fn float_in_the_narrow_fragment() {
        let ins = |op: u16, args: Vec<BeamArg>| crate::beam::BeamInstr { opcode: op, args };
        use BeamArg::{FReg, FloatBits, Label, XReg};
        assert!(narrow_instr(&ins(96, alloc::vec![FReg(0), XReg(0)])));
        assert!(narrow_instr(&ins(96, alloc::vec![FloatBits(0), FReg(0)])));
        assert!(!narrow_instr(&ins(96, alloc::vec![FReg(0)])));
        assert!(narrow_instr(&ins(97, alloc::vec![XReg(0), FReg(0)])));
        assert!(!narrow_instr(&ins(97, alloc::vec![XReg(0)])));
        assert!(narrow_instr(&ins(98, alloc::vec![Label(0), FReg(0), FReg(1), FReg(2)])));
        assert!(!narrow_instr(&ins(98, alloc::vec![Label(3), FReg(0), FReg(1), FReg(2)])));
        assert!(narrow_instr(&ins(99, alloc::vec![Label(0), FReg(0), FReg(1), FReg(2)])));
        assert!(narrow_instr(&ins(100, alloc::vec![Label(0), FReg(0), FReg(1), FReg(2)])));
        assert!(narrow_instr(&ins(101, alloc::vec![Label(0), FReg(0), FReg(1), FReg(2)])));
        assert!(narrow_instr(&ins(102, alloc::vec![Label(0), FReg(0), FReg(1)])));
        assert!(!narrow_instr(&ins(102, alloc::vec![Label(3), FReg(0), FReg(1)])));
        let p = SsaProgram {
            atom_table: Vec::new(),
            functions: Vec::new(),
            literals: Vec::new(),
            records: Vec::new(),
            exports: Vec::new(),
            on_load: Vec::new(),
        };
        let vt = [ValType::Term, ValType::F64];
        let prim = |dsts: Vec<ValId>, op: PrimOp, args: Vec<ValId>, fail: Option<crate::ssa::BlockId>| {
            SsaInstr::Prim { dsts, op, args, fail }
        };
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::FloatBox, alloc::vec![ValId(1)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::FloatBox, alloc::vec![ValId(1)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::FloatBox, alloc::vec![ValId(1)], Some(crate::ssa::BlockId(1)))));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::FloatUnbox, alloc::vec![ValId(0)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::FloatUnbox, alloc::vec![ValId(0)], None)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::FloatFromTerm, alloc::vec![ValId(0)], Some(crate::ssa::BlockId(1)))));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::FloatArith(super::super::FloatOp::Add), alloc::vec![ValId(1), ValId(1)], None)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::FloatArith(super::super::FloatOp::Neg), alloc::vec![ValId(1)], Some(crate::ssa::BlockId(1)))));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::FloatArith(super::super::FloatOp::Sqrt), alloc::vec![ValId(1)], None)));
    }

    #[test]
    fn bs_match_in_the_narrow_fragment() {
        use crate::beam::{BeamArg::*, BeamInstr};
        let ins = |opcode: u16, args: Vec<BeamArg>| BeamInstr { opcode, args };
        assert!(narrow_instr(&ins(165, alloc::vec![XReg(0), XReg(1), Unsigned(1)])));
        assert!(!narrow_instr(&ins(165, alloc::vec![XReg(0), XReg(1)])));
        assert!(narrow_instr(&ins(166, alloc::vec![Label(1), XReg(0), Unsigned(1), XReg(1)])));
        assert!(!narrow_instr(&ins(166, alloc::vec![Label(1), XReg(0), XReg(1)])));
        assert!(narrow_instr(&ins(167, alloc::vec![XReg(0), XReg(1), Unsigned(1)])));
        assert!(!narrow_instr(&ins(167, alloc::vec![XReg(0), XReg(1)])));
        assert!(narrow_instr(&ins(168, alloc::vec![XReg(0), XReg(1)])));
        assert!(narrow_instr(&ins(170, alloc::vec![Label(1), Unsigned(1), XReg(0), XReg(1)])));
        assert!(narrow_instr(&ins(182, alloc::vec![Label(1), XReg(0), List(Vec::new())])));
        assert!(!narrow_instr(&ins(182, alloc::vec![Label(0), XReg(0), List(Vec::new())])));
        let p = SsaProgram {
            atom_table: Vec::new(),
            functions: Vec::new(),
            literals: Vec::new(),
            records: Vec::new(),
            exports: Vec::new(),
            on_load: Vec::new(),
        };
        let vt = [ValType::Term, ValType::Bool];
        let prim = |dsts: Vec<ValId>, op: PrimOp, args: Vec<ValId>, fail: Option<crate::ssa::BlockId>| {
            SsaInstr::Prim { dsts, op, args, fail }
        };
        let b1 = Some(crate::ssa::BlockId(1));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsStartMatch, alloc::vec![ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsStartMatch, alloc::vec![ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::BsStartMatch, alloc::vec![ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0), ValId(0)], PrimOp::BsStartMatch, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGetPosition, alloc::vec![ValId(0)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGetPosition, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsSetPosition, alloc::vec![ValId(0), ValId(0)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsSetPosition, alloc::vec![ValId(0), ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGetTail, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGet { kind: super::super::BsKind::Integer, unit: 1, flags: 0 }, alloc::vec![ValId(0), ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGet { kind: super::super::BsKind::Float, unit: 1, flags: 0 }, alloc::vec![ValId(0), ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGet { kind: super::super::BsKind::Float, unit: 1, flags: 1 << 8 }, alloc::vec![ValId(0), ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::BsGet { kind: super::super::BsKind::Integer, unit: 1, flags: 0 }, alloc::vec![ValId(0), ValId(0)], None)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsSkip { kind: super::super::BsKind::Integer, unit: 1, flags: 0 }, alloc::vec![ValId(0), ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsSkip { kind: super::super::BsKind::Binary, unit: 1, flags: 0 }, alloc::vec![ValId(0), ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsSkip { kind: super::super::BsKind::Float, unit: 1, flags: 0 }, alloc::vec![ValId(0), ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGet { kind: super::super::BsKind::Utf8, unit: 1, flags: 0 }, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGet { kind: super::super::BsKind::Utf16, unit: 1, flags: 0 }, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGet { kind: super::super::BsKind::Utf32, unit: 1, flags: 0 }, alloc::vec![ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGet { kind: super::super::BsKind::Integer, unit: 1, flags: 0 }, alloc::vec![ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGet { kind: super::super::BsKind::Binary, unit: 1, flags: 0 }, alloc::vec![ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsGet { kind: super::super::BsKind::Float, unit: 1, flags: 0 }, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsSkip { kind: super::super::BsKind::Utf8, unit: 1, flags: 0 }, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsSkip { kind: super::super::BsKind::Utf16, unit: 1, flags: 0 }, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsSkip { kind: super::super::BsKind::Utf32, unit: 1, flags: 0 }, alloc::vec![ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsSkip { kind: super::super::BsKind::Integer, unit: 1, flags: 0 }, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::BsEnsureAtLeast { bits: 8, unit: 1 }, alloc::vec![ValId(0)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsEnsureAtLeast { bits: 8, unit: 1 }, alloc::vec![ValId(0)], None)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::BsEnsureExactly { bits: 8 }, alloc::vec![ValId(0)], None)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::BsEqual { bits: 8, value: 42 }, alloc::vec![ValId(0)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::BsEqual { bits: 65, value: 42 }, alloc::vec![ValId(0)], None)));
        assert!(narrow_instr(&ins(133, Vec::new())));
        assert!(!narrow_instr(&ins(133, alloc::vec![XReg(0)])));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsInitWritable, alloc::vec![ValId(0)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::BsInitWritable, alloc::vec![ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::BsInitWritable, alloc::vec![ValId(0)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::BsInitWritable, alloc::vec![ValId(0)], None)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::MapPutAssoc, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::MapPutExact, alloc::vec![ValId(0)], b1)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::UpdateRecord { size: 2, idxs: alloc::vec![1], inplace: false }, alloc::vec![ValId(0)], b1)));
        assert!(narrow_instr(&ins(161, Vec::new())));
        assert!(!narrow_instr(&ins(161, alloc::vec![XReg(0)])));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::RawRaise, alloc::vec![ValId(0), ValId(0), ValId(0)], None)));
        assert!(!refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::RawRaise, alloc::vec![ValId(0), ValId(0), ValId(0)], b1)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(0)], PrimOp::RawRaise, alloc::vec![ValId(0), ValId(0)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![], PrimOp::RawRaise, alloc::vec![ValId(0), ValId(0), ValId(0)], None)));
        assert!(refused_instr(&p, &vt, &prim(alloc::vec![ValId(1)], PrimOp::RawRaise, alloc::vec![ValId(0), ValId(0), ValId(0)], None)));
    }
}

