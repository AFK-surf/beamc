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

struct Ctx<'a> {
    m: &'a BeamModule,
    /// `defined[l]` = label `l` is defined.
    defined: Vec<bool>,
}

/// Generic per-operand range checks (applied recursively into lists).
fn check_arg_ranges(c: &Ctx, a: &BeamArg, depth: u32) -> Result<(), CompileError> {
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
            if *i as usize >= c.m.atoms.len() {
                return Err(derr_n("atom operand out of range", *i as u64));
            }
        }
        BeamArg::LiteralRef(i) => {
            if *i as usize >= c.m.literals.len() {
                return Err(derr_n("literal operand out of range", *i as u64));
            }
        }
        BeamArg::Label(l) => {
            if *l != 0 && (*l as usize >= c.defined.len() || !c.defined[*l as usize]) {
                return Err(derr_n("reference to undefined label", *l as u64));
            }
        }
        BeamArg::List(items) => {
            if depth > 2 {
                return Err(derr("nested operand lists"));
            }
            let mut i = 0;
            while i < items.len() {
                check_arg_ranges(c, &items[i], depth + 1)?;
                i += 1;
            }
        }
        _ => {}
    }
    Ok(())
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

fn check_spec(c: &Ctx, opcode: u16, spec: &[u8], args: &[BeamArg]) -> Result<(), CompileError> {
    let m = c.m;
    let mut k = 0;
    while k < spec.len() {
        let a = &args[k];
        let ok = match spec[k] {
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
        };
        if !ok {
            let mut s = alloc::string::String::from("operand kind mismatch for opcode ");
            s.push_str(opcodes::OPCODES[opcode as usize].name);
            s.push_str(" operand #");
            super::reader::push_u64(&mut s, k as u64);
            return Err(CompileError::new("beam_validate", s));
        }
        k += 1;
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

fn check_all_args(c: &Ctx, args: &[BeamArg]) -> Result<(), CompileError> {
    let mut k = 0;
    while k < args.len() {
        check_arg_ranges(c, &args[k], 0)?;
        k += 1;
    }
    Ok(())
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
fn check_instr(c: &Ctx, i: usize, entry_arity: &mut [u32]) -> Result<bool, CompileError> {
    let m = c.m;
    let ins = &m.code[i];
    let info = match opcodes::op_info(ins.opcode as u32) {
        Some(x) => x,
        None => return Err(derr_n("unknown opcode", ins.opcode as u64)),
    };
    if ins.args.len() != info.arity as usize {
        return Err(derr_n(
            "operand count mismatch for opcode",
            ins.opcode as u64,
        ));
    }
    check_spec(c, ins.opcode, info.spec, &ins.args)?;
    check_all_args(c, &ins.args)?;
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
    let mut d = 0;
    while d < r.field_defaults.len() {
        if let Some(BeamArg::LiteralRef(l)) = r.field_defaults[d] {
            if l as usize >= m.literals.len() {
                return Err(derr("record default literal out of range"));
            }
        }
        d += 1;
    }
    Ok(())
}

pub fn validate_module(m: &BeamModule) -> Result<(), CompileError> {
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
    let mut i = 0;
    while i < m.code.len() {
        if m.code[i].opcode == OP_LABEL {
            let l = match m.code[i].args[0] {
                BeamArg::Unsigned(v) => v,
                _ => return Err(derr("label operand must be unsigned")),
            };
            if l == 0 || l >= m.label_count as u64 {
                return Err(derr_n("label number out of range", l));
            }
            if defined[l as usize] {
                return Err(derr_n("duplicate label", l));
            }
            defined[l as usize] = true;
        }
        i += 1;
    }
    let c = Ctx { m, defined };
    // `entry_arity[l]` = arity + 1 if label `l` is a function entry, else 0.
    let mut entry_arity: Vec<u32> = Vec::new();
    entry_arity.resize(m.label_count as usize, 0);
    // Pass 2: operands and function structure.
    let mut func_count: u32 = 0;
    i = 0;
    while i < m.code.len() {
        if check_instr(&c, i, &mut entry_arity)? {
            func_count += 1;
        }
        i += 1;
    }
    // Pass 3: call arities agree with their targets.
    i = 0;
    while i < m.code.len() {
        check_call_arity(m, &m.code[i], &entry_arity)?;
        i += 1;
    }
    match m.code.last() {
        Some(ins) if ins.opcode == OP_INT_CODE_END => {}
        _ => return Err(derr("code does not end with int_code_end")),
    }
    if func_count != m.function_count {
        return Err(derr_n("function count mismatch", func_count as u64));
    }
    // Tables.
    let mut t = 0;
    while t < m.exports.len() {
        let e = m.exports[t];
        if e.label as usize >= entry_arity.len() || entry_arity[e.label as usize] != e.arity + 1 {
            return Err(derr_n(
                "export does not point to a function entry",
                e.label as u64,
            ));
        }
        t += 1;
    }
    t = 0;
    while t < m.locals.len() {
        let e = m.locals[t];
        if e.label as usize >= entry_arity.len() || entry_arity[e.label as usize] != e.arity + 1 {
            return Err(derr_n(
                "local does not point to a function entry",
                e.label as u64,
            ));
        }
        t += 1;
    }
    t = 0;
    while t < m.funs.len() {
        let f = m.funs[t];
        if f.label as usize >= entry_arity.len() || entry_arity[f.label as usize] != f.arity + 1 {
            return Err(derr_n(
                "lambda does not point to a function entry",
                f.label as u64,
            ));
        }
        t += 1;
    }
    t = 0;
    while t < m.records.len() {
        check_record_defaults(m, &m.records[t])?;
        t += 1;
    }
    t = 0;
    while t < m.literals.len() {
        etf::decode_etf(&m.literals[t])?;
        t += 1;
    }
    Ok(())
}
