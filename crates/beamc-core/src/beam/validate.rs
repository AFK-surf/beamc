//! Structural validator for decoded OTP 29 modules.
//!
//! Checks (all O(N) or O(N log N), no trust in the `Type` chunk):
//! - every opcode exists in OTP 29's table, is not obsolete-and-unloadable, and every operand
//!   has the kind demanded by the opcode's spec (`opcodes::OPCODES`);
//! - labels are unique, in `1..label_count`, and every referenced label is defined;
//! - X/Y/F registers are below `MAX_REG`; atom, literal, import, lambda, line and string-table
//!   indices are in range;
//! - function structure: `label; [line]*; func_info M F A; label Entry` with `M` = module name,
//!   one `func_info` per declared function, `int_code_end` only at the end;
//! - export/local/lambda table labels are function entry labels with matching arity;
//! - every literal is a well-formed ETF term.

use super::opcodes::{self, OP_FUNC_INFO, OP_INT_CODE_END, OP_LABEL, OP_LINE};
use super::{derr, derr_n, etf, BeamArg, BeamModule, MAX_REG};
use crate::CompileError;
use super::keys::{first_repeated_key, name_ids};
use alloc::vec::Vec;

fn is_reg(a: &BeamArg) -> bool {
    matches!(
        a,
        BeamArg::XReg(_) | BeamArg::YReg(_) | BeamArg::TypedReg { .. }
    )
}

fn is_source(a: &BeamArg) -> bool {
    matches!(
        a,
        BeamArg::XReg(_)
            | BeamArg::YReg(_)
            | BeamArg::TypedReg { .. }
            | BeamArg::Atom(_)
            | BeamArg::Nil
            | BeamArg::LiteralInt(_)
            | BeamArg::BigInt(_)
            | BeamArg::LiteralRef(_)
            | BeamArg::FloatBits(_)
            | BeamArg::Char(_)
    )
}

fn unsigned_below(a: &BeamArg, bound: u64) -> bool {
    match a {
        BeamArg::Unsigned(v) => *v < bound,
        _ => false,
    }
}

/// Generic per-operand range checks (applied recursively into lists).
/// `defined[l]` = label `l` is defined.
fn check_arg_ranges(
    m: &BeamModule,
    defined: &[bool],
    a: &BeamArg,
    depth: u32,
) -> Result<(), CompileError> {
    match a {
        BeamArg::XReg(r) | BeamArg::YReg(r) | BeamArg::FReg(r) => {
            if *r >= MAX_REG {
                return Err(derr_n("register number out of range", *r as u64));
            }
        }
        BeamArg::TypedReg { reg, .. } => {
            if *reg >= MAX_REG {
                return Err(derr_n("register number out of range", *reg as u64));
            }
        }
        BeamArg::Atom(i) => {
            if *i as usize >= m.atoms.len() {
                return Err(derr_n("atom operand out of range", *i as u64));
            }
        }
        BeamArg::LiteralRef(i) => {
            if *i as usize >= m.literals.len() {
                return Err(derr_n("literal operand out of range", *i as u64));
            }
        }
        BeamArg::Label(l) => {
            if *l != 0 && (*l as usize >= defined.len() || !defined[*l as usize]) {
                return Err(derr_n("reference to undefined label", *l as u64));
            }
        }
        BeamArg::List(items) => {
            if depth > 2 {
                return Err(derr("nested operand lists"));
            }
            return check_args_ranges(m, defined, items, depth + 1);
        }
        _ => {}
    }
    Ok(())
}

/// `check_arg_ranges` on every operand of `args` (first error wins). The loop records the
/// error instead of returning from inside it (Aeneas: no early return from loops).
fn check_args_ranges(
    m: &BeamModule,
    defined: &[bool],
    args: &[BeamArg],
    depth: u32,
) -> Result<(), CompileError> {
    let mut err: Option<CompileError> = None;
    let mut k = 0;
    while k < args.len() {
        match check_arg_ranges(m, defined, &args[k], depth) {
            Ok(()) => k += 1,
            Err(e) => {
                err = Some(e);
                k = args.len();
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Opcodes whose `L` operand is a mandatory jump target (label 0 is not allowed).
fn label_required(opcode: u16) -> bool {
    opcode == opcodes::OP_CALL
        || opcode == opcodes::OP_CALL_LAST
        || opcode == opcodes::OP_CALL_ONLY
        || opcode == opcodes::OP_JUMP
        || opcode == opcodes::OP_LOOP_REC_END
        || opcode == opcodes::OP_WAIT
        || opcode == opcodes::OP_WAIT_TIMEOUT
        || opcode == opcodes::OP_CATCH
        || opcode == opcodes::OP_TRY
        || opcode == opcodes::OP_LOOP_REC
        || opcode == opcodes::OP_SELECT_VAL
        || opcode == opcodes::OP_SELECT_TUPLE_ARITY
}

/// Does operand `a` have the kind demanded by spec byte `kind` of `opcode`?
fn operand_kind_ok(m: &BeamModule, opcode: u16, kind: u8, a: &BeamArg) -> bool {
    match kind {
        b'L' => match a {
            BeamArg::Label(l) => *l != 0 || !label_required(opcode),
            _ => false,
        },
        b'S' => is_source(a),
        b'D' => is_reg(a),
        b'Y' => matches!(a, BeamArg::YReg(_) | BeamArg::TypedReg { is_y: true, .. }),
        b'F' => matches!(a, BeamArg::FReg(_)),
        b'G' => matches!(a, BeamArg::FReg(_)) || is_source(a),
        b'U' => matches!(a, BeamArg::Unsigned(_)),
        b'I' => unsigned_below(a, m.imports.len() as u64),
        b'T' => unsigned_below(a, m.funs.len() as u64),
        b'N' => unsigned_below(a, m.lines.len() as u64),
        b's' => match a {
            BeamArg::Unsigned(v) => *v <= m.strings.len() as u64,
            _ => false,
        },
        b'A' => matches!(a, BeamArg::Atom(_)),
        b'M' => matches!(a, BeamArg::Unsigned(_) | BeamArg::AllocList(_)),
        b'B' => matches!(a, BeamArg::Label(_) | BeamArg::Atom(_)),
        b'C' => matches!(a, BeamArg::Atom(_)) || unsigned_below(a, m.funs.len() as u64),
        b'l' => matches!(a, BeamArg::List(_)),
        _ => true,
    }
}

fn check_spec(
    m: &BeamModule,
    opcode: u16,
    spec: &[u8],
    args: &[BeamArg],
) -> Result<(), CompileError> {
    // Index of the first operand whose kind mismatches (`spec.len()` if none).
    let mut bad = spec.len();
    let mut k = 0;
    while k < spec.len() {
        if operand_kind_ok(m, opcode, spec[k], &args[k]) {
            k += 1;
        } else {
            bad = k;
            k = spec.len();
        }
    }
    if bad < spec.len() {
        let mut s = alloc::string::String::from("operand kind mismatch for opcode ");
        s.push_str(opcodes::OPCODES[opcode as usize].name);
        s.push_str(" operand #");
        super::reader::push_u64(&mut s, bad as u64);
        return Err(CompileError::new("beam_validate", s));
    }
    Ok(())
}

fn label_of(m: &BeamModule, idx: usize) -> Option<u32> {
    if idx < m.code.len() && m.code[idx].opcode == OP_LABEL {
        if let BeamArg::Unsigned(l) = m.code[idx].args[0] {
            return Some(l as u32);
        }
    }
    None
}

/// Is there a label before code index `i`, skipping only line annotations?
fn preceded_by_label(m: &BeamModule, i: usize) -> bool {
    let mut j = i;
    let mut found = false;
    let mut stop = false;
    while j > 0 && !found && !stop {
        j -= 1;
        let op = m.code[j].opcode;
        if op == OP_LABEL {
            found = true;
        } else if op != OP_LINE && op != opcodes::OP_EXECUTABLE_LINE && op != opcodes::OP_DEBUG_LINE
        {
            stop = true;
        }
    }
    found
}

/// Bounds on immediate operands that size register windows or stack frames.
fn check_bounds(ins: &super::BeamInstr) -> Result<(), CompileError> {
    let op = ins.opcode;
    let (pos, max): (usize, u64) = if op == opcodes::OP_CALL
        || op == opcodes::OP_CALL_LAST
        || op == opcodes::OP_CALL_ONLY
        || op == opcodes::OP_CALL_EXT
        || op == opcodes::OP_CALL_EXT_LAST
        || op == opcodes::OP_CALL_EXT_ONLY
        || op == opcodes::OP_APPLY
        || op == opcodes::OP_APPLY_LAST
        || op == opcodes::OP_CALL_FUN
    {
        (0, 255)
    } else if op == opcodes::OP_CALL_FUN2 {
        (1, 255)
    } else if op == opcodes::OP_ALLOCATE
        || op == opcodes::OP_ALLOCATE_ZERO
        || op == opcodes::OP_ALLOCATE_HEAP
        || op == opcodes::OP_ALLOCATE_HEAP_ZERO
        || op == opcodes::OP_TRIM
        || op == opcodes::OP_DEALLOCATE
    {
        (0, MAX_REG as u64)
    } else {
        return Ok(());
    };
    match ins.args[pos] {
        BeamArg::Unsigned(v) if v <= max => Ok(()),
        _ => Err(derr_n(
            "arity / frame size operand out of range for opcode",
            op as u64,
        )),
    }
}

fn arg_u(a: &BeamArg) -> u64 {
    match a {
        BeamArg::Unsigned(v) => *v,
        _ => u64::MAX,
    }
}

fn check_call_arity(
    m: &BeamModule,
    ins: &super::BeamInstr,
    entry_arity: &[u32],
) -> Result<(), CompileError> {
    let op = ins.opcode;
    if op == opcodes::OP_CALL || op == opcodes::OP_CALL_LAST || op == opcodes::OP_CALL_ONLY {
        let a = arg_u(&ins.args[0]);
        let l = match ins.args[1] {
            BeamArg::Label(l) => l as usize,
            _ => 0,
        };
        if l >= entry_arity.len() || entry_arity[l] == 0 || (entry_arity[l] - 1) as u64 != a {
            return Err(derr_n(
                "local call does not target a function entry of that arity",
                l as u64,
            ));
        }
    } else if op == opcodes::OP_CALL_EXT
        || op == opcodes::OP_CALL_EXT_LAST
        || op == opcodes::OP_CALL_EXT_ONLY
    {
        let a = arg_u(&ins.args[0]);
        let im = arg_u(&ins.args[1]) as usize;
        if m.imports[im].arity as u64 != a {
            return Err(derr_n("call_ext arity differs from import arity", a));
        }
    } else if op == opcodes::OP_BIF0
        || op == opcodes::OP_BIF1
        || op == opcodes::OP_BIF2
        || op == opcodes::OP_BIF3
        || op == opcodes::OP_GC_BIF1
        || op == opcodes::OP_GC_BIF2
        || op == opcodes::OP_GC_BIF3
    {
        let (pos, n) = if op == opcodes::OP_BIF0 {
            (0, 0)
        } else if op == opcodes::OP_BIF1 || op == opcodes::OP_BIF2 || op == opcodes::OP_BIF3 {
            (1, ins.args.len() - 3)
        } else {
            (2, ins.args.len() - 4)
        };
        let im = arg_u(&ins.args[pos]) as usize;
        if m.imports[im].arity as usize != n {
            return Err(derr_n(
                "bif operand count differs from import arity",
                n as u64,
            ));
        }
    }
    Ok(())
}

/// Validate instruction `i`; returns `true` if it is a `func_info`.
fn check_instr(
    m: &BeamModule,
    defined: &[bool],
    i: usize,
    entry_arity: &mut [u32],
) -> Result<bool, CompileError> {
    let ins = &m.code[i];
    let info = match opcodes::op_info(ins.opcode as u32) {
        Some(x) => x,
        None => return Err(derr_n("unknown opcode", ins.opcode as u64)),
    };
    if info.obsolete {
        return Err(derr_n("opcode is not loadable by OTP 29", ins.opcode as u64));
    }
    if ins.args.len() != info.arity as usize {
        return Err(derr_n(
            "operand count mismatch for opcode",
            ins.opcode as u64,
        ));
    }
    check_spec(m, ins.opcode, info.spec.as_bytes(), &ins.args)?;
    check_args_ranges(m, defined, &ins.args, 0)?;
    if ins.opcode == OP_INT_CODE_END && i + 1 != m.code.len() {
        return Err(derr("int_code_end before end of code"));
    }
    check_bounds(ins)?;
    if ins.opcode != OP_FUNC_INFO {
        return Ok(false);
    }
    match ins.args[0] {
        BeamArg::Atom(0) => {}
        _ => return Err(derr("func_info module is not the module name")),
    }
    let arity = match ins.args[2] {
        BeamArg::Unsigned(a) if a <= 255 => a as u32,
        _ => return Err(derr("func_info arity out of range")),
    };
    if !preceded_by_label(m, i) {
        return Err(derr("func_info is not preceded by a label"));
    }
    match label_of(m, i + 1) {
        Some(l) => entry_arity[l as usize] = arity + 1,
        None => return Err(derr("func_info is not followed by an entry label")),
    }
    Ok(true)
}

fn check_record_defaults(m: &BeamModule, r: &super::NativeRecordDef) -> Result<(), CompileError> {
    let mut bad = false;
    let mut d = 0;
    while d < r.field_defaults.len() {
        if let Some(BeamArg::LiteralRef(l)) = r.field_defaults[d] {
            if l as usize >= m.literals.len() {
                bad = true;
                d = r.field_defaults.len();
            } else {
                d += 1;
            }
        } else {
            d += 1;
        }
    }
    if bad {
        return Err(derr("record default literal out of range"));
    }
    Ok(())
}

/// Label number defined by a `label` instruction (pass 1).
fn label_def(
    ins: &super::BeamInstr,
    label_count: u32,
    defined: &[bool],
) -> Result<u64, CompileError> {
    let l = match ins.args[0] {
        BeamArg::Unsigned(v) => v,
        _ => return Err(derr("label operand must be unsigned")),
    };
    if l == 0 || l >= label_count as u64 {
        return Err(derr_n("label number out of range", l));
    }
    if defined[l as usize] {
        return Err(derr_n("duplicate label", l));
    }
    Ok(l)
}

/// Pass 1: mark every defined label (first error wins).
fn define_labels(m: &BeamModule, defined: &mut [bool]) -> Result<(), CompileError> {
    let mut err: Option<CompileError> = None;
    let mut i = 0;
    while i < m.code.len() {
        if m.code[i].opcode == OP_LABEL {
            match label_def(&m.code[i], m.label_count, defined) {
                Ok(l) => {
                    defined[l as usize] = true;
                    i += 1;
                }
                Err(e) => {
                    err = Some(e);
                    i = m.code.len();
                }
            }
        } else {
            i += 1;
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Pass 2: operands and function structure; returns the number of `func_info`s.
fn check_instrs(
    m: &BeamModule,
    defined: &[bool],
    entry_arity: &mut [u32],
) -> Result<u32, CompileError> {
    let mut func_count: u32 = 0;
    let mut err: Option<CompileError> = None;
    let mut i = 0;
    while i < m.code.len() {
        match check_instr(m, defined, i, entry_arity) {
            Ok(is_func) => {
                if is_func {
                    func_count += 1;
                }
                i += 1;
            }
            Err(e) => {
                err = Some(e);
                i = m.code.len();
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(func_count),
    }
}

/// Pass 3: call arities agree with their targets.
fn check_call_arities(m: &BeamModule, entry_arity: &[u32]) -> Result<(), CompileError> {
    let mut err: Option<CompileError> = None;
    let mut i = 0;
    while i < m.code.len() {
        match check_call_arity(m, &m.code[i], entry_arity) {
            Ok(()) => i += 1,
            Err(e) => {
                err = Some(e);
                i = m.code.len();
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Does `label` name a function entry of arity `arity`? (`arity + 1` is computed in `u64`:
/// an untrusted `u32::MAX` arity must neither overflow nor wrap to the "not an entry" 0.)
fn is_entry(entry_arity: &[u32], label: u32, arity: u32) -> bool {
    (label as usize) < entry_arity.len() && entry_arity[label as usize] as u64 == arity as u64 + 1
}

/// Index of the first export/local entry that is not a function entry (`len` if none).
fn first_bad_export(t: &[super::ExportEntry], entry_arity: &[u32]) -> usize {
    let mut bad = t.len();
    let mut k = 0;
    while k < t.len() {
        if is_entry(entry_arity, t[k].label, t[k].arity) {
            k += 1;
        } else {
            bad = k;
            k = t.len();
        }
    }
    bad
}

/// Index of the first lambda entry that is not a function entry (`len` if none).
fn first_bad_fun(t: &[super::FunEntry], entry_arity: &[u32]) -> usize {
    let mut bad = t.len();
    let mut k = 0;
    while k < t.len() {
        if is_entry(entry_arity, t[k].label, t[k].arity) {
            k += 1;
        } else {
            bad = k;
            k = t.len();
        }
    }
    bad
}

/// Index of the first lambda entry whose label an earlier entry already names (`len` if
/// none). The OTP 29 loader rejects such a module ("lambda already defined for label").
/// `label_count` is bounded by the code length before this runs (`validate_module`'s
/// `label_count > code.len() + 1` check, the same bound the `defined` table relies on).
fn first_shared_fun_label(t: &[super::FunEntry], label_count: u32) -> usize {
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(label_count as usize, false);
    let mut bad = t.len();
    let mut k = 0;
    while k < t.len() {
        let l = t[k].label as usize;
        if l < seen.len() && seen[l] {
            bad = k;
            k = t.len();
        } else {
            if l < seen.len() {
                seen[l] = true;
            }
            k += 1;
        }
    }
    bad
}

/// Function name atom of every entry label (`u32::MAX`: not an entry).
fn entry_names(m: &BeamModule) -> Vec<u32> {
    let mut names: Vec<u32> = Vec::new();
    names.resize(m.label_count as usize, u32::MAX);
    let mut i = 0;
    while i + 1 < m.code.len() {
        if m.code[i].opcode == OP_FUNC_INFO {
            if let BeamArg::Atom(a) = m.code[i].args[1] {
                if let Some(l) = label_of(m, i + 1) {
                    if (l as usize) < names.len() {
                        names[l as usize] = a;
                    }
                }
            }
        }
        i += 1;
    }
    names
}

/// Index of the first export whose name differs from the name in the `func_info` of the
/// function it points at (`len` if none).
fn first_misnamed_export(t: &[super::ExportEntry], names: &[u32], ids: &[u32]) -> usize {
    let mut bad = t.len();
    let mut k = 0;
    while k < t.len() {
        let l = t[k].label as usize;
        let own = if l < names.len() { names[l] } else { u32::MAX };
        let same = (own as usize) < ids.len()
            && (t[k].fun_atom as usize) < ids.len()
            && ids[own as usize] == ids[t[k].fun_atom as usize];
        if same {
            k += 1;
        } else {
            bad = k;
            k = t.len();
        }
    }
    bad
}

/// Export keys `(name id, arity)`, by ExpT position.
fn export_keys(t: &[super::ExportEntry], ids: &[u32]) -> Vec<u64> {
    let mut keys = Vec::with_capacity(t.len());
    let mut k = 0;
    while k < t.len() {
        let a = t[k].fun_atom as usize;
        let name = if a < ids.len() { ids[a] as u64 } else { u32::MAX as u64 + 1 };
        keys.push((name << 32) | t[k].arity as u64);
        k += 1;
    }
    keys
}

/// FunT `index` fields, by FunT position.
fn fun_index_keys(t: &[super::FunEntry]) -> Vec<u64> {
    let mut keys = Vec::with_capacity(t.len());
    let mut k = 0;
    while k < t.len() {
        keys.push(t[k].index as u64);
        k += 1;
    }
    keys
}

/// Native record name ids, by Recs position.
fn record_keys(t: &[super::NativeRecordDef], ids: &[u32]) -> Vec<u64> {
    let mut keys = Vec::with_capacity(t.len());
    let mut k = 0;
    while k < t.len() {
        let a = t[k].name_atom as usize;
        let name = if a < ids.len() { ids[a] as u64 } else { u32::MAX as u64 + 1 };
        keys.push(name);
        k += 1;
    }
    keys
}

fn check_all_record_defaults(m: &BeamModule) -> Result<(), CompileError> {
    let mut err: Option<CompileError> = None;
    let mut t = 0;
    while t < m.records.len() {
        match check_record_defaults(m, &m.records[t]) {
            Ok(()) => t += 1,
            Err(e) => {
                err = Some(e);
                t = m.records.len();
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn check_literals(m: &BeamModule) -> Result<(), CompileError> {
    let mut err: Option<CompileError> = None;
    let mut t = 0;
    while t < m.literals.len() {
        match etf::decode_etf(&m.literals[t]) {
            Ok(_) => t += 1,
            Err(e) => {
                err = Some(e);
                t = m.literals.len();
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// The structural validator: one `?` step per group of checks, so that "validated" implies
/// each group's result by one bind (the Lean proofs rely on this shape).
pub fn validate_module(m: &BeamModule) -> Result<(), CompileError> {
    let entry_arity = check_code(m)?;
    check_entry_tables(m, &entry_arity)?;
    check_conformance(m)?;
    check_all_record_defaults(m)?;
    check_literals(m)
}

/// Labels, instructions, call arities and function count; returns `entry_arity`
/// (`entry_arity[l]` = arity + 1 if label `l` is a function entry, else 0).
fn check_code(m: &BeamModule) -> Result<Vec<u32>, CompileError> {
    if m.atoms.is_empty() {
        return Err(derr("empty atom table"));
    }
    // Every label is a `label` instruction, so the count is bounded by the code size
    // (an untrusted header value must not drive large allocations).
    if m.label_count == 0 || m.label_count as usize > m.code.len() + 1 {
        return Err(derr_n("invalid label count", m.label_count as u64));
    }
    // Pass 1: labels.
    let mut defined: Vec<bool> = Vec::new();
    defined.resize(m.label_count as usize, false);
    define_labels(m, &mut defined)?;
    let mut entry_arity: Vec<u32> = Vec::new();
    entry_arity.resize(m.label_count as usize, 0);
    // Pass 2: operands and function structure.
    let func_count = check_instrs(m, &defined, &mut entry_arity)?;
    // Pass 3: call arities agree with their targets.
    check_call_arities(m, &entry_arity)?;
    let n = m.code.len();
    if n == 0 || m.code[n - 1].opcode != OP_INT_CODE_END {
        return Err(derr("code does not end with int_code_end"));
    }
    if func_count != m.function_count {
        return Err(derr_n("function count mismatch", func_count as u64));
    }
    Ok(entry_arity)
}

/// ExpT, LocT and FunT entries point at function entries of their arity.
fn check_entry_tables(m: &BeamModule, entry_arity: &[u32]) -> Result<(), CompileError> {
    let e = first_bad_export(&m.exports, entry_arity);
    if e < m.exports.len() {
        return Err(derr_n(
            "export does not point to a function entry",
            m.exports[e].label as u64,
        ));
    }
    let e = first_bad_export(&m.locals, entry_arity);
    if e < m.locals.len() {
        return Err(derr_n(
            "local does not point to a function entry",
            m.locals[e].label as u64,
        ));
    }
    let f = first_bad_fun(&m.funs, entry_arity);
    if f < m.funs.len() {
        return Err(derr_n(
            "lambda does not point to a function entry",
            m.funs[f].label as u64,
        ));
    }
    Ok(())
}

/// Tables the OTP 29 loader rejects (two lambdas on one label) or that beamc rejects although
/// the loader accepts them (OTP29_CONFORMANCE.md, "Load-time differences"): an export named
/// differently from its function, a repeated export key, a repeated FunT index, a repeated
/// record name. Names are compared as names (`keys::name_ids`). Runs after `check_entry_tables`:
/// every label below is a function entry, below `label_count`.
fn check_conformance(m: &BeamModule) -> Result<(), CompileError> {
    let ids = match name_ids(&m.atoms) {
        Some(ids) => ids,
        None => return Err(derr("atom table order check failed")),
    };
    let e = first_misnamed_export(&m.exports, &entry_names(m), &ids);
    if e < m.exports.len() {
        return Err(derr_n(
            "export name differs from its function",
            m.exports[e].label as u64,
        ));
    }
    if let Some(e) = first_repeated_key(&export_keys(&m.exports, &ids)) {
        return Err(derr_n("duplicate export", e as u64));
    }
    if let Some(f) = first_repeated_key(&fun_index_keys(&m.funs)) {
        return Err(derr_n("duplicate lambda index", f as u64));
    }
    if let Some(r) = first_repeated_key(&record_keys(&m.records, &ids)) {
        return Err(derr_n("duplicate record name", r as u64));
    }
    let f = first_shared_fun_label(&m.funs, m.label_count);
    if f < m.funs.len() {
        return Err(derr_n(
            "lambda label already used by another lambda",
            m.funs[f].label as u64,
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::beam::{decode_module, ExportEntry};

    /// An export with arity `u32::MAX` must not pass validation: `arity + 1` used to wrap to
    /// 0 (= "not a function entry") in release builds, so an export pointing at any non-entry
    /// label was accepted (and debug builds panicked on the overflow).
    #[test]
    fn export_arity_u32_max_is_rejected() {
        let bytes = include_bytes!("../../tests/fixtures/xa.beam");
        let mut m = decode_module(bytes).expect("fixture decodes");
        // `code[0]` is the `label` that precedes the first `func_info`: not an entry label.
        let l = match m.code[0].args[0] {
            BeamArg::Unsigned(l) => l as u32,
            _ => panic!("first instruction is a label"),
        };
        let fun_atom = m.exports[0].fun_atom;
        m.exports[0] = ExportEntry {
            fun_atom,
            arity: u32::MAX,
            label: l,
        };
        assert!(validate_module(&m).is_err());
    }

    fn rejected_with(m: &BeamModule, needle: &str) -> bool {
        match validate_module(m) {
            Ok(()) => false,
            Err(e) => e.message.contains(needle),
        }
    }

    /// `probe`: `a() -> fun(X) -> X + 1 end`, `b() -> fun(X) -> X + 2 end`, `f(X) -> {X}`.
    fn lambdas() -> BeamModule {
        let m = decode_module(include_bytes!("../../tests/fixtures/lambdas.beam")).expect("decodes");
        assert_eq!(m.funs.len(), 2);
        m
    }

    /// Index of the export named `name` with arity 0.
    fn export_named(m: &BeamModule, name: &str) -> usize {
        let mut k = 0;
        while m.atoms[m.exports[k].fun_atom as usize] != name || m.exports[k].arity != 0 {
            k += 1;
        }
        k
    }

    // Each test below is a table the OTP 29 loader rejects or that beamc rejects on purpose
    // although the loader accepts it (CONFORMANCE.md, "Load-time differences").

    #[test]
    fn otp29_unloadable_opcode_is_rejected() {
        let mut m = lambdas();
        let i = m.code.iter().position(|ins| ins.opcode == OP_LINE).expect("a line instruction");
        m.code[i] = super::super::BeamInstr { opcode: 94, args: Vec::new() };
        assert!(rejected_with(&m, "not loadable by OTP 29"));
    }

    #[test]
    fn shared_lambda_label_is_rejected() {
        let mut m = lambdas();
        m.funs[1].label = m.funs[0].label;
        assert!(rejected_with(&m, "lambda label already used"));
    }

    #[test]
    fn repeated_lambda_index_is_rejected() {
        let mut m = lambdas();
        m.funs[1].index = m.funs[0].index;
        assert!(rejected_with(&m, "duplicate lambda index"));
    }

    #[test]
    fn repeated_export_is_rejected() {
        let mut m = lambdas();
        let a = m.exports[export_named(&m, "a")];
        m.exports.push(a);
        assert!(rejected_with(&m, "duplicate export"));
    }

    #[test]
    fn export_named_after_another_function_is_rejected() {
        let mut m = lambdas();
        let a = export_named(&m, "a");
        let b = export_named(&m, "b");
        m.exports[a].label = m.exports[b].label;
        assert!(rejected_with(&m, "export name differs from its function"));
    }

    #[test]
    fn repeated_record_name_is_rejected() {
        let mut m =
            decode_module(include_bytes!("../../tests/fixtures/records2.beam")).expect("decodes");
        assert_eq!(m.records.len(), 2);
        m.records[1].name_atom = m.records[0].name_atom;
        assert!(rejected_with(&m, "duplicate record name"));
    }

    #[test]
    fn repeated_atom_name_is_accepted() {
        // The loader identifies atoms by name; a repeated AtU8 name changes nothing.
        let mut m = lambdas();
        let last = m.atoms[m.atoms.len() - 1].clone();
        m.atoms.push(last);
        assert!(validate_module(&m).is_ok());
    }
}
