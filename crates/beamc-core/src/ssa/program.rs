//! Program-level lifting: global atom table, function table, literal pool, closed-world
//! call resolution and export table.

use super::atoms::{find_pair, sort_pairs, AtomCollector, AtomTable};
use super::bifs::is_otp_bif;
use super::{
    lift, verify, FuncId, LitNode, SsaFunction, SsaProgram, SsaRecordDef, WELL_KNOWN_ATOM_NAMES,
};
use crate::abi_names::is_closed_world_override;
use crate::beam::etf::{decode_etf, EtfNode, EtfTerm};
use crate::beam::opcodes::{
    OP_DEBUG_LINE, OP_EXECUTABLE_LINE, OP_FUNC_INFO, OP_INT_CODE_END, OP_LABEL, OP_LINE,
};
use crate::beam::{BeamArg, BeamModule, BeamProgram, NativeRecordDef};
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

/// Atoms the lifter itself needs beyond the well-known ones.
pub const EXTRA_ATOMS: [&str; 7] = [
    "erlang",
    "!",
    "try_clause",
    "all",
    "undefined",
    "error_handler",
    "undefined_function",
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

pub struct ProgCtx<'a> {
    pub prog: &'a BeamProgram,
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
            flags: _,
            module,
            name,
            keys,
            values,
        } => {
            let mut fa = Vec::with_capacity(keys.len());
            let mut vs = Vec::with_capacity(values.len());
            let mut k = 0;
            while k < keys.len() {
                fa.push(etf_atom_id(t, keys[k], atoms)?);
                vs.push(base + values[k]);
                k += 1;
            }
            LitNode::NativeRecord {
                mod_atom: etf_atom_id(t, *module, atoms)?,
                name_atom: etf_atom_id(t, *name, atoms)?,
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
    let mut lit_map = Vec::with_capacity(decoded.len());
    let mut l = 0;
    while l < decoded.len() {
        lit_map.push(append_literal(&decoded[l], atoms, &mut tab.literals)?);
        l += 1;
    }
    let mut label_func: Vec<u32> = Vec::new();
    label_func.resize(m.label_count as usize, NONE);
    let fns = scan_functions(m)?;
    let mut f = 0;
    while f < fns.len() {
        let (start, info_idx) = fns[f];
        let end = if f + 1 < fns.len() {
            fns[f + 1].0
        } else {
            m.code.len() - 1
        };
        let (fun_local, arity) = func_info_operands(m, info_idx)?;
        if m.code[end].opcode != OP_LABEL && m.code[end].opcode != OP_INT_CODE_END {
            return Err(lerr_at(
                "function does not end at a label",
                &m.name,
                end as u64,
            ));
        }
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
        f += 1;
    }
    let mut e = 0;
    while e < m.exports.len() {
        let ex = m.exports[e];
        let fid = label_func[ex.label as usize];
        if fid == NONE {
            return Err(lerr_at(
                "export label is not a function entry",
                &m.name,
                ex.label as u64,
            ));
        }
        tab.exp_keys.push((
            pack_mfa(mod_atom, atom_map[ex.fun_atom as usize], ex.arity)?,
            fid,
        ));
        e += 1;
    }
    Ok(ModCtx {
        mod_atom,
        atom_map,
        lit_map,
        label_func,
        imports: Vec::new(),
    })
}

/// Phase 3 for one module: closed-world resolution of its import table.
fn resolve_imports(
    m: &BeamModule,
    mc: &ModCtx,
    exp_keys: &[(u64, u32)],
    deferred_modules: &[u32],
) -> Result<Vec<Callee>, CompileError> {
    let mut imports = Vec::with_capacity(m.imports.len());
    let mut t = 0;
    while t < m.imports.len() {
        let im = m.imports[t];
        let mg = mc.atom_map[im.mod_atom as usize];
        let fg = mc.atom_map[im.fun_atom as usize];
        let module = &m.atoms[im.mod_atom as usize];
        let function = &m.atoms[im.fun_atom as usize];
        let callee = if is_otp_bif(module, function, im.arity) {
            Callee::Bif {
                mod_atom: mg,
                fun_atom: fg,
            }
        } else if is_closed_world_override(module, function, im.arity)
            || deferred_modules.binary_search(&mg).is_ok()
        {
            Callee::Apply {
                mod_atom: mg,
                fun_atom: fg,
            }
        } else {
            match find_pair(exp_keys, pack_mfa(mg, fg, im.arity)?) {
                Some(fid) => Callee::Direct(FuncId(fid)),
                None => Callee::Apply {
                    mod_atom: mg,
                    fun_atom: fg,
                },
            }
        };
        imports.push(callee);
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
    ctx: ProgCtx<'p>,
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
    let mut i = 0;
    while i < WELL_KNOWN_ATOM_NAMES.len() {
        col.add(WELL_KNOWN_ATOM_NAMES[i]);
        i += 1;
    }
    let mut extra_app: [u32; 7] = [0; 7];
    i = 0;
    while i < EXTRA_ATOMS.len() {
        extra_app[i] = col.add(EXTRA_ATOMS[i]);
        i += 1;
    }
    let mut mod_atom_base: Vec<u32> = Vec::with_capacity(nmods);
    let mut decoded: Vec<Vec<EtfTerm>> = Vec::with_capacity(nmods);
    let mut mi = 0;
    while mi < nmods {
        mod_atom_base.push(col.appearances.len() as u32);
        decoded.push(collect_module(&prog.modules[mi], &mut col)?);
        mi += 1;
    }
    let atoms = col.finish();
    let mut extra: [u32; 7] = [0; 7];
    i = 0;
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
    let mut mods: Vec<ModCtx> = Vec::with_capacity(nmods);
    let mut mod_keys: Vec<(u64, u32)> = Vec::with_capacity(nmods);
    mi = 0;
    while mi < nmods {
        let mc = build_module(
            mi,
            &prog.modules[mi],
            &atoms,
            mod_atom_base[mi] as usize,
            &decoded[mi],
            &mut tab,
        )?;
        mod_keys.push((mc.mod_atom as u64, mi as u32));
        mods.push(mc);
        mi += 1;
    }
    sort_pairs(&mut mod_keys);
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
    let mut fun_keys = tab.fun_keys;
    sort_pairs(&mut fun_keys);
    let exports_in_order = tab.exp_keys.clone();
    let mut exp_keys = tab.exp_keys;
    sort_pairs(&mut exp_keys);
    let mut literals = tab.literals;
    // ---- Phase 3: closed-world import resolution, native record table ----
    let mut deferred_modules = Vec::new();
    if defer_on_load {
        mi = 0;
        while mi < nmods {
            if prog.modules[mi].on_load.is_some() {
                deferred_modules.push(mods[mi].mod_atom);
            }
            mi += 1;
        }
        deferred_modules.sort_unstable();
    }
    let mut records = Vec::new();
    mi = 0;
    while mi < nmods {
        mods[mi].imports =
            resolve_imports(&prog.modules[mi], &mods[mi], &exp_keys, &deferred_modules)?;
        lower_module_records(&prog.modules[mi], &mods[mi], &mut literals, &mut records)?;
        mi += 1;
    }
    Ok(LiftPlan {
        ctx: ProgCtx {
            prog,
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
    let (func, lits) = lift::lift_function(&plan.ctx, &plan.literals, FuncId(f as u32))?;
    verify::verify_function(&func)?;
    Ok((func, lits))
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
    program_tables(
        &plan.ctx,
        functions,
        literals,
        &plan.exports_in_order,
        &plan.fun_keys,
        plan.records,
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

/// Export and `on_load` tables around the lifted functions.
fn program_tables(
    ctx: &ProgCtx,
    functions: Vec<SsaFunction>,
    literals: Vec<LitNode>,
    exports_in_order: &[(u64, u32)],
    fun_keys: &[(u64, u32)],
    records: Vec<SsaRecordDef>,
) -> Result<SsaProgram, CompileError> {
    let prog = ctx.prog;
    let nmods = prog.modules.len();
    let exports = export_rows(&ctx.funcs, &ctx.mods, exports_in_order);
    let mut on_load = Vec::new();
    let mut mi = 0;
    while mi < nmods {
        if let Some(fid) = on_load_func(&prog.modules[mi], &ctx.mods[mi], fun_keys)? {
            on_load.push(fid);
        }
        mi += 1;
    }
    Ok(assemble_program(
        ctx.atoms.names.clone(),
        functions,
        exports,
        literals,
        on_load,
        records,
    ))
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

/// The sequential reference lifter: every function lifted in order against the pool grown
/// by the functions before it.
pub fn lift_program(prog: &BeamProgram) -> Result<SsaProgram, CompileError> {
    let plan = lift_prepare(prog)?;
    let mut literals = plan.literals;
    let mut functions = Vec::with_capacity(plan.ctx.funcs.len());
    let mut f = 0;
    while f < plan.ctx.funcs.len() {
        let (func, lits) = lift::lift_function(&plan.ctx, &literals, FuncId(f as u32))?;
        verify::verify_function(&func)?;
        let mut k = 0;
        while k < lits.len() {
            literals.push(lits[k].clone());
            k += 1;
        }
        functions.push(func);
        f += 1;
    }
    program_tables(
        &plan.ctx,
        functions,
        literals,
        &plan.exports_in_order,
        &plan.fun_keys,
        plan.records,
    )
}
