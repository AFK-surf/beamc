//! Program-level lifting: global atom table, function table, literal pool, closed-world
//! call resolution and export table.

use super::atoms::{cmp_bytes, find_pair, sort_pairs, AtomCollector, AtomTable};
use super::bifs::BIFS;
use super::{lift, verify, FuncId, LitNode, SsaProgram, WELL_KNOWN_ATOM_NAMES};
use crate::beam::etf::{decode_etf, EtfNode, EtfTerm};
use crate::beam::opcodes::{
    OP_DEBUG_LINE, OP_EXECUTABLE_LINE, OP_FUNC_INFO, OP_INT_CODE_END, OP_LABEL, OP_LINE,
};
use crate::beam::{BeamArg, BeamModule, BeamProgram};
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

fn pack_mfa(m: u32, f: u32, a: u32) -> Result<u64, CompileError> {
    if m >= (1 << 28) || f >= (1 << 28) || a > 255 {
        return Err(lerr("atom table or arity exceeds packing limits"));
    }
    Ok(((m as u64) << 36) | ((f as u64) << 8) | a as u64)
}

fn is_bif(m: &str, f: &str, a: u32) -> bool {
    let mut lo = 0;
    let mut hi = BIFS.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let e = BIFS[mid];
        let mut c = cmp_bytes(e.0.as_bytes(), m.as_bytes());
        if c == 0 {
            c = cmp_bytes(e.1.as_bytes(), f.as_bytes());
        }
        if c == 0 {
            c = if (e.2 as u32) < a {
                -1
            } else if (e.2 as u32) > a {
                1
            } else {
                0
            };
        }
        if c < 0 {
            lo = mid + 1;
        } else if c > 0 {
            hi = mid;
        } else {
            return true;
        }
    }
    false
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
fn append_literal(
    t: &EtfTerm,
    atoms: &AtomTable,
    pool: &mut Vec<LitNode>,
) -> Result<u32, CompileError> {
    let base = pool.len() as u32;
    let mut i = 0;
    while i < t.nodes.len() {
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

pub fn lift_program(prog: &BeamProgram) -> Result<SsaProgram, CompileError> {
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
        let m = &prog.modules[mi];
        mod_atom_base.push(col.appearances.len() as u32);
        let mut a = 0;
        while a < m.atoms.len() {
            col.add(&m.atoms[a]);
            a += 1;
        }
        let mut lits = Vec::with_capacity(m.literals.len());
        let mut l = 0;
        while l < m.literals.len() {
            let t = decode_etf(&m.literals[l])?;
            collect_etf_atoms(&t, &mut col);
            lits.push(t);
            l += 1;
        }
        decoded.push(lits);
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
    let mut literals: Vec<LitNode> = Vec::new();
    let mut mods: Vec<ModCtx> = Vec::with_capacity(nmods);
    let mut funcs: Vec<FuncInfo> = Vec::new();
    let mut fun_keys: Vec<(u64, u32)> = Vec::new();
    let mut exp_keys: Vec<(u64, u32)> = Vec::new();
    let mut mod_keys: Vec<(u64, u32)> = Vec::with_capacity(nmods);
    mi = 0;
    while mi < nmods {
        let m = &prog.modules[mi];
        let base = mod_atom_base[mi] as usize;
        let mut atom_map = Vec::with_capacity(m.atoms.len());
        let mut a = 0;
        while a < m.atoms.len() {
            atom_map.push(atoms.appearance_ids[base + a]);
            a += 1;
        }
        let mod_atom = atom_map[0];
        mod_keys.push((mod_atom as u64, mi as u32));
        let mut lit_map = Vec::with_capacity(decoded[mi].len());
        let mut l = 0;
        while l < decoded[mi].len() {
            lit_map.push(append_literal(&decoded[mi][l], &atoms, &mut literals)?);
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
            if m.code[end].opcode != OP_LABEL && m.code[end].opcode != OP_INT_CODE_END {
                return Err(lerr_at(
                    "function does not end at a label",
                    &m.name,
                    end as u64,
                ));
            }
            let fid = funcs.len() as u32;
            let entry_label = label_num(&m.code[info_idx + 1].args[0]);
            label_func[entry_label as usize] = fid;
            let fun_atom = atom_map[fun_local as usize];
            funcs.push(FuncInfo {
                module: mi as u32,
                start,
                info_idx,
                end,
                fun_atom,
                arity,
            });
            fun_keys.push((pack_mfa(mod_atom, fun_atom, arity)?, fid));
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
            exp_keys.push((
                pack_mfa(mod_atom, atom_map[ex.fun_atom as usize], ex.arity)?,
                fid,
            ));
            e += 1;
        }
        mods.push(ModCtx {
            mod_atom,
            atom_map,
            lit_map,
            label_func,
            imports: Vec::new(),
        });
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
    sort_pairs(&mut fun_keys);
    let exports_in_order = exp_keys.clone();
    sort_pairs(&mut exp_keys);
    // ---- Phase 3: closed-world import resolution ----
    mi = 0;
    while mi < nmods {
        let m = &prog.modules[mi];
        let mut imports = Vec::with_capacity(m.imports.len());
        let mut t = 0;
        while t < m.imports.len() {
            let im = m.imports[t];
            let mg = mods[mi].atom_map[im.mod_atom as usize];
            let fg = mods[mi].atom_map[im.fun_atom as usize];
            let callee = if is_bif(
                &m.atoms[im.mod_atom as usize],
                &m.atoms[im.fun_atom as usize],
                im.arity,
            ) {
                Callee::Bif {
                    mod_atom: mg,
                    fun_atom: fg,
                }
            } else {
                match find_pair(&exp_keys, pack_mfa(mg, fg, im.arity)?) {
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
        mods[mi].imports = imports;
        mi += 1;
    }
    let ctx = ProgCtx {
        prog,
        atoms,
        extra,
        funcs,
        mods,
    };
    // ---- Phase 4: lift + verify every function ----
    let mut functions = Vec::with_capacity(ctx.funcs.len());
    let mut f = 0;
    while f < ctx.funcs.len() {
        let func = lift::lift_function(&ctx, &mut literals, FuncId(f as u32))?;
        verify::verify_function(&func)?;
        functions.push(func);
        f += 1;
    }
    let mut exports = Vec::with_capacity(exports_in_order.len());
    let mut e = 0;
    while e < exports_in_order.len() {
        let (key, fid) = exports_in_order[e];
        let fi = &ctx.funcs[fid as usize];
        exports.push((
            ctx.mods[fi.module as usize].mod_atom,
            fi.fun_atom,
            (key & 0xFF) as u32,
            FuncId(fid),
        ));
        e += 1;
    }
    let mut on_load = Vec::new();
    mi = 0;
    while mi < nmods {
        if let Some((fa, ar)) = prog.modules[mi].on_load {
            let key = pack_mfa(
                ctx.mods[mi].mod_atom,
                ctx.mods[mi].atom_map[fa as usize],
                ar,
            )?;
            match find_pair(&fun_keys, key) {
                Some(fid) => on_load.push(FuncId(fid)),
                None => {
                    return Err(lerr_at(
                        "on_load function not found",
                        &prog.modules[mi].name,
                        0,
                    ))
                }
            }
        }
        mi += 1;
    }
    Ok(SsaProgram {
        atom_table: ctx.atoms.names,
        functions,
        exports,
        literals,
        on_load,
    })
}
