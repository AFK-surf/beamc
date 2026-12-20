//! Structural validator for decoded OTP 29 modules.
//!
//! Checks (all O(N) or O(N log N), no trust in the `Type` chunk):
//! - every opcode exists in OTP 29's table, is not obsolete-and-unloadable, and every operand
//!   has the kind demanded by the opcode's spec (`opcodes::OPCODES`);
//! - labels are unique, in `1..label_count`, and every referenced label is defined;
//! - X/Y/F registers are below `MAX_REG`; atom, literal, import, lambda, line and string-table
//!   indices are in range;
//! - every `u` operand the lifter narrows to `u32` fits in 32 bits (`narrowed_positions`);
//! - function structure: `label; [line]*; func_info M F A; label Entry` with `M` = module name,
//!   one `func_info` per declared function, `int_code_end` only at the end;
//! - export/local/lambda table labels are function entry labels with matching arity;
//! - every literal is a well-formed ETF term.

use super::keys::{first_repeated_key, name_ids};
use super::opcodes::{
    self, OP_ALLOCATE_HEAP, OP_CATCH, OP_CATCH_END, OP_FUNC_INFO, OP_INIT_YREGS,
    OP_INT_CODE_END, OP_LABEL, OP_LINE, OP_TEST_HEAP, OP_TRIM, OP_TRY, OP_TRY_CASE,
};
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
        // The compact-term reader produces at least one byte; an empty one has no value.
        BeamArg::BigInt(bytes) => {
            if bytes.is_empty() {
                return Err(derr("empty integer operand"));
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
    if idx < m.code.len() && m.code[idx].opcode == OP_LABEL && !m.code[idx].args.is_empty() {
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

/// No position: a sentinel above every operand count.
const NO_POSITION: usize = 255;

/// The positions of `opcode`'s operands that the lifter (`ssa::lift`) narrows to `u32` with
/// `as u32` and that no other check bounds: arities, tuple indices, units, flags, record sizes
/// and heap needs. At most two per opcode; `NO_POSITION` for none. The call, frame and `trim`
/// operands it also narrows are bounded by `check_bounds`, labels by `label_def`;
/// `bs_test_unit`, which it also narrows, is not loadable by OTP 29 and rejected as such.
/// Positions the lifter also checks itself (`bs_flags`, `uarg32`, the `update_record` size) are
/// listed too: `validate` is the authority. Any new `as u32` on an operand must add its position here.
fn narrowed_positions(opcode: u16) -> (usize, usize) {
    if opcode == opcodes::OP_TEST_ARITY
        || opcode == opcodes::OP_IS_TAGGED_TUPLE
        || opcode == opcodes::OP_SET_TUPLE_ELEMENT
    {
        (2, NO_POSITION)
    } else if opcode == opcodes::OP_GET_TUPLE_ELEMENT
        || opcode == OP_ALLOCATE_HEAP
        || opcode == opcodes::OP_UPDATE_RECORD
    {
        (1, NO_POSITION)
    } else if opcode == OP_TEST_HEAP {
        (0, NO_POSITION)
    } else if opcode == opcodes::OP_BS_GET_INTEGER2
        || opcode == opcodes::OP_BS_GET_FLOAT2
        || opcode == opcodes::OP_BS_GET_BINARY2
    {
        (4, 5)
    } else if opcode == opcodes::OP_BS_SKIP_BITS2 {
        (3, 4)
    } else if opcode == opcodes::OP_BS_GET_UTF8
        || opcode == opcodes::OP_BS_SKIP_UTF8
        || opcode == opcodes::OP_BS_GET_UTF16
        || opcode == opcodes::OP_BS_SKIP_UTF16
        || opcode == opcodes::OP_BS_GET_UTF32
        || opcode == opcodes::OP_BS_SKIP_UTF32
        || opcode == opcodes::OP_BS_CREATE_BIN
    {
        (3, NO_POSITION)
    } else {
        (NO_POSITION, NO_POSITION)
    }
}

/// Operand `pos` of `args` is not an integer above `u32::MAX` (or there is no such operand).
/// Inside lists the lifter also reads non-negative `LiteralInt`s as unsigned (`uarg`).
fn fits_u32_at(args: &[BeamArg], pos: usize) -> bool {
    if pos >= args.len() {
        return true;
    }
    match &args[pos] {
        BeamArg::Unsigned(v) => *v <= u32::MAX as u64,
        BeamArg::LiteralInt(v) => *v <= u32::MAX as i64,
        _ => true,
    }
}

/// In list `l`, read in groups of `group`, the elements at offsets `p` and `q` of each group
/// fit in 32 bits.
fn groups_fit_u32(l: &[BeamArg], group: usize, p: usize, q: usize) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < l.len() {
        if fits_u32_at(l, k + p) && fits_u32_at(l, k + q) {
            k += group;
        } else {
            ok = false;
            k = l.len();
        }
    }
    ok
}

/// Atom `a` is the atom named `name` (false for a non-atom or an atom outside the table).
fn atom_named(m: &BeamModule, a: &BeamArg, name: &str) -> bool {
    match a {
        BeamArg::Atom(i) => (*i as usize) < m.atoms.len() && m.atoms[*i as usize] == name,
        _ => false,
    }
}

/// A `bs_match` command as the lifter reads it (`ssa::lift`, `bs_cmd_len` and
/// `lift_bs_match_command`): the number of operands after the command atom, and the offsets
/// (from the atom) of the operands it narrows to `u32`. Length 0: not a command (the lifter
/// rejects it).
fn bs_match_command(m: &BeamModule, a: &BeamArg) -> (usize, usize, usize) {
    if atom_named(m, a, "ensure_at_least") {
        (2, 2, NO_POSITION)
    } else if atom_named(m, a, "ensure_exactly") || atom_named(m, a, "skip") {
        (1, NO_POSITION, NO_POSITION)
    } else if atom_named(m, a, "integer") || atom_named(m, a, "binary") {
        (5, 2, 4)
    } else if atom_named(m, a, "get_tail") || atom_named(m, a, "=:=") {
        (3, NO_POSITION, NO_POSITION)
    } else {
        (0, NO_POSITION, NO_POSITION)
    }
}

/// The units and flags of `bs_match` commands fit in 32 bits, walking the command list as the
/// lifter does. The walk stops at the first command the lifter rejects.
fn bs_match_fits_u32(m: &BeamModule, l: &[BeamArg]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < l.len() {
        let (n, p, q) = bs_match_command(m, &l[k]);
        if n == 0 || k + n >= l.len() {
            k = l.len();
        } else if fits_u32_at(l, k + p) && fits_u32_at(l, k + q) {
            k += n + 1;
        } else {
            ok = false;
            k = l.len();
        }
    }
    ok
}

/// The list operands whose elements the lifter narrows to `u32` fit: `bs_create_bin` segment
/// units and flags (groups of 6, offsets 2 and 3), `update_record` field positions (groups of
/// 2, offset 0), `bs_match` command units and flags, and the length of the `make_fun3`
/// environment (compared as a `u32` with the FunT `num_free`).
fn lists_fit_u32(m: &BeamModule, ins: &super::BeamInstr) -> bool {
    let op = ins.opcode;
    let (pos, group, p, q) = if op == opcodes::OP_BS_CREATE_BIN {
        (5, 6, 2, 3)
    } else if op == opcodes::OP_UPDATE_RECORD {
        (4, 2, 0, NO_POSITION)
    } else if op == opcodes::OP_BS_MATCH || op == opcodes::OP_MAKE_FUN3 {
        (2, 0, NO_POSITION, NO_POSITION)
    } else {
        return true;
    };
    if pos >= ins.args.len() {
        return true;
    }
    match &ins.args[pos] {
        BeamArg::List(l) => {
            if op == opcodes::OP_BS_MATCH {
                bs_match_fits_u32(m, l)
            } else if op == opcodes::OP_MAKE_FUN3 {
                l.len() as u64 <= u32::MAX as u64
            } else {
                groups_fit_u32(l, group, p, q)
            }
        }
        _ => true,
    }
}

/// The operands the lifter narrows to `u32` fit in 32 bits, so the narrowing keeps their value.
fn check_narrowed(m: &BeamModule, ins: &super::BeamInstr) -> Result<(), CompileError> {
    let op = ins.opcode;
    let (p, q) = narrowed_positions(op);
    if !(fits_u32_at(&ins.args, p) && fits_u32_at(&ins.args, q) && lists_fit_u32(m, ins)) {
        return Err(derr_n(
            "operand does not fit in 32 bits for opcode",
            op as u64,
        ));
    }
    Ok(())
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
        || op == OP_TRIM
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
/// The checks of one instruction that look at it alone: a loadable opcode of OTP 29's table,
/// its operand count, kinds and ranges, and its operand shapes (`check_loader_shape`).
fn check_instr_operands(
    m: &BeamModule,
    defined: &[bool],
    ins: &super::BeamInstr,
) -> Result<(), CompileError> {
    let info = match opcodes::op_info(ins.opcode as u32) {
        Some(x) => x,
        None => return Err(derr_n("unknown opcode", ins.opcode as u64)),
    };
    if info.obsolete {
        return Err(derr_n(
            "opcode is not loadable by OTP 29",
            ins.opcode as u64,
        ));
    }
    if ins.args.len() != info.arity as usize {
        return Err(derr_n(
            "operand count mismatch for opcode",
            ins.opcode as u64,
        ));
    }
    check_spec(m, ins.opcode, info.spec.as_bytes(), &ins.args)?;
    check_args_ranges(m, defined, &ins.args, 0)?;
    check_narrowed(m, ins)?;
    check_bounds(ins)?;
    check_loader_shape(m, ins)
}

fn check_instr(
    m: &BeamModule,
    defined: &[bool],
    i: usize,
    entry_arity: &mut [u32],
) -> Result<bool, CompileError> {
    let ins = &m.code[i];
    check_instr_operands(m, defined, ins)?;
    if ins.opcode == OP_INT_CODE_END && i + 1 != m.code.len() {
        return Err(derr("int_code_end before end of code"));
    }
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

/// Words a heap need asks for, as the OTP 29 loader reads it (`beam_file.c`,
/// `marshal_allocation_list`): an unsigned count, or an allocation list of at most 3
/// `(kind, count)` entries with kinds 0 (words, 1 word each), 1 (floats, 2) or 2 (funs, 2),
/// each count at most `INT32_MAX / 3`, and a running total at most `INT32_MAX`. `None` if the
/// loader refuses it.
fn heap_need(a: &BeamArg) -> Option<u64> {
    match a {
        BeamArg::Unsigned(w) => Some(*w),
        BeamArg::AllocList(items) => {
            if items.len() > 3 {
                return None;
            }
            let mut sum: u64 = 0;
            let mut ok = true;
            let mut k = 0;
            while k < items.len() {
                let (kind, number) = items[k];
                let size: u64 = if kind == 0 {
                    1
                } else if kind == 1 || kind == 2 {
                    2
                } else {
                    0
                };
                if size == 0 || number as u64 > 2147483647 / 3 {
                    ok = false;
                    k = items.len();
                } else {
                    sum += size * number as u64;
                    if sum > 2147483647 {
                        ok = false;
                        k = items.len();
                    } else {
                        k += 1;
                    }
                }
            }
            if ok {
                Some(sum)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Whether every entry of an `init_yregs` list is a plain `y` register below `MAX_REG`
/// (`beam_validator.erl`, `init_yregs`).
fn all_y_regs(regs: &[BeamArg]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < regs.len() {
        if is_small_y_reg(&regs[k]) {
            k += 1;
        } else {
            ok = false;
            k = regs.len();
        }
    }
    ok
}

/// A plain `y` register below `MAX_REG`.
fn is_small_y_reg(a: &BeamArg) -> bool {
    match a {
        BeamArg::YReg(r) => *r < MAX_REG,
        _ => false,
    }
}

/// The 16 type tests of `SCOPE-FRAGMENT` row F2 (`Fragment.typeTestOps`), which take a fail
/// label first. Other test opcodes (`is_atom`, `is_nil`, `is_tuple`, `test_arity`, the
/// comparisons, ...) are not in this list, so their fail label is not checked here.
fn is_type_test(op: u16) -> bool {
    matches!(
        op,
        45 | 46 | 47 | 49 | 50 | 51 | 53 | 55 | 77 | 114 | 115 | 129 | 159 | 186 | 187 | 190
    )
}

/// Operand shapes outside `LoaderShape` (`proofs/BeamcProofs/Top/LoaderShape.lean`, which
/// cites the OTP sources) although their operand kinds are right. Two kinds of rejection:
/// * the OTP 29 loader refuses the shape: `is_tagged_tuple` of arity 0, a native-record test on
///   a non-register, an `is_record_accessible` scope that is not an atom, a heap need the
///   loader refuses;
/// * only OTP's `beam_validator` refuses it (the loader does not run it; listed in
///   `docs/OTP29_CONFORMANCE.md`, "Modules the OTP validator rejects"): one of the 16 type
///   tests of `is_type_test` without a fail label, a `trim` past the `y` window, an `init_yregs` entry that is not a `y` register,
///   a list operand read in fixed-size groups (`grouped_list_operand`) whose length is not a
///   multiple of the group size (`beam_validator:assert_choices`, `extract_keys`, ...), and a
///   `put_record` the validator refuses (`put_record_ok`).
fn check_loader_shape(m: &BeamModule, ins: &super::BeamInstr) -> Result<(), CompileError> {
    if !(tagged_tuple_arity_ok(ins)
        && native_record_source_ok(ins)
        && record_scope_ok(ins)
        && heap_need_ok(ins))
    {
        return Err(derr_n(
            "operand shape not loadable by OTP 29 for opcode",
            ins.opcode as u64,
        ));
    }
    if !(type_test_fail_label_ok(ins)
        && trim_ok(ins)
        && init_yregs_ok(ins)
        && grouped_list_ok(ins)
        && put_record_ok(m, ins))
    {
        return Err(derr_n(
            "operand shape rejected by the OTP validator for opcode",
            ins.opcode as u64,
        ));
    }
    Ok(())
}

/// A type test of `is_type_test` branches to a real label (not 0).
// A `match` with literal results, not `!matches!`: Aeneas turns a negated `bool` into a `Prop`.
#[allow(clippy::match_like_matches_macro)]
fn type_test_fail_label_ok(ins: &super::BeamInstr) -> bool {
    if !is_type_test(ins.opcode) {
        return true;
    }
    match ins.args[0] {
        BeamArg::Label(0) => false,
        _ => true,
    }
}

/// `is_tagged_tuple` has a nonzero arity.
// A `match` with literal results, not `!matches!`: Aeneas turns a negated `bool` into a `Prop`.
#[allow(clippy::match_like_matches_macro)]
fn tagged_tuple_arity_ok(ins: &super::BeamInstr) -> bool {
    if ins.opcode != 159 {
        return true;
    }
    match ins.args[2] {
        BeamArg::Unsigned(0) => false,
        _ => true,
    }
}

/// The native-record tests read a register.
fn native_record_source_ok(ins: &super::BeamInstr) -> bool {
    if ins.opcode != 186 && ins.opcode != 187 && ins.opcode != 190 {
        return true;
    }
    is_reg(&ins.args[1])
}

/// The scope of `is_record_accessible` is an atom.
fn record_scope_ok(ins: &super::BeamInstr) -> bool {
    if ins.opcode != 190 {
        return true;
    }
    matches!(ins.args[2], BeamArg::Atom(_))
}

/// `trim N Remaining` stays inside the `y` window.
fn trim_ok(ins: &super::BeamInstr) -> bool {
    if ins.opcode != OP_TRIM {
        return true;
    }
    match (&ins.args[0], &ins.args[1]) {
        (BeamArg::Unsigned(n), BeamArg::Unsigned(r)) => {
            *n <= MAX_REG as u64 && *r <= MAX_REG as u64 - *n
        }
        _ => true,
    }
}

/// `init_yregs` lists plain `y` registers below `MAX_REG`.
fn init_yregs_ok(ins: &super::BeamInstr) -> bool {
    if ins.opcode != OP_INIT_YREGS {
        return true;
    }
    match &ins.args[0] {
        BeamArg::List(regs) => all_y_regs(regs),
        _ => false,
    }
}

/// The list operands lowering reads in fixed-size groups, as `(operand index, group size)`;
/// `(0, 0)` for an opcode without one. One row per `while k + 1 < l.len()` (pairs) or
/// `k + 5 < l.len()` (`bs_create_bin` segments) loop of `ssa/lift.rs`, so a list with a
/// partial last group is refused here instead of being cut short by lowering. OTP 29.1.2
/// (`lib/compiler/src/beam_validator.erl`) refuses each with a `function_clause`:
/// `select_val` / `select_tuple_arity` `assert_choices` (2112-2125); `put_map_assoc` /
/// `put_map_exact` `extract_keys` (1347-1350, from `verify_put_map` 1377); `get_map_elements`
/// `clobber_map_vals` (1311-1321, from `verify_get_map` 1287); `get_record_elements`
/// `clobber_record_vals` (1323-1333) and `extract_keys`; `put_record` `extract_keys` (from
/// `verify_put_record` 1415) and `record_field_types` (1467-1471); `update_record`
/// `update_tuple_type_1` (1518-1521, from `verify_update_record` 1494); `bs_create_bin`
/// `verify_create_bin_list` (1527-1544).
fn grouped_list_operand(op: u16) -> (usize, usize) {
    if op == opcodes::OP_SELECT_VAL || op == opcodes::OP_SELECT_TUPLE_ARITY {
        (2, 2)
    } else if op == opcodes::OP_PUT_MAP_ASSOC || op == opcodes::OP_PUT_MAP_EXACT {
        (4, 2)
    } else if op == opcodes::OP_GET_MAP_ELEMENTS || op == opcodes::OP_GET_RECORD_ELEMENTS {
        (2, 2)
    } else if op == opcodes::OP_UPDATE_RECORD {
        (4, 2)
    } else if op == opcodes::OP_PUT_RECORD {
        (5, 2)
    } else if op == opcodes::OP_BS_CREATE_BIN {
        (5, 6)
    } else {
        (0, 0)
    }
}

/// A list operand of `grouped_list_operand` has no partial last group.
fn grouped_list_ok(ins: &super::BeamInstr) -> bool {
    let (pos, group) = grouped_list_operand(ins.opcode);
    if group == 0 {
        return true;
    }
    match &ins.args[pos] {
        BeamArg::List(l) => l.len() % group == 0,
        _ => false,
    }
}

/// `put_record Fail Id Src Dst Live Updates` (189) as OTP 29.1.2 accepts it, beyond its operand
/// kinds (`LSSDUl`):
/// * creating (`Src` is `[]`) a local record (`Id` an atom): the name is not `'_'`
///   (`beam_validator:put_record_type/4` 1437-1446, `invalid_underscore_name`) and this module
///   declares it in `Recs` (loader `create_local_record`, `erts/emulator/beam/generators.tab`
///   255-297; `emu/ops.tab` 1641-1647);
/// * updating (`Src` not `[]`): `Src` is an `x` / `y` register (`i_update_native_record`,
///   `emu/ops.tab` 1646-1647).
///
/// A literal `Id` (`{Module, Name}`) is checked by `lift`'s `record_ref`.
fn put_record_ok(m: &BeamModule, ins: &super::BeamInstr) -> bool {
    if ins.opcode != opcodes::OP_PUT_RECORD {
        return true;
    }
    match &ins.args[2] {
        BeamArg::Nil => match &ins.args[1] {
            BeamArg::Atom(i) => local_record_declared(m, *i),
            _ => true,
        },
        src => is_reg(src),
    }
}

/// The atom `i` is not `'_'` and names a record of this module's `Recs` chunk (by name, as the
/// loader identifies atoms; `Recs` names are atom indices below `m.atoms.len()`).
fn local_record_declared(m: &BeamModule, i: u32) -> bool {
    if (i as usize) >= m.atoms.len() || atom_is_underscore(m, i as usize) {
        return false;
    }
    let n = m.records.len();
    let mut found = false;
    let mut r = 0;
    while r < n {
        if record_named(m, r, i as usize) {
            found = true;
            r = n;
        } else {
            r += 1;
        }
    }
    found
}

/// Atom `i` is `'_'`.
fn atom_is_underscore(m: &BeamModule, i: usize) -> bool {
    m.atoms[i] == "_"
}

/// Record `r` of `Recs` is named by the same atom text as atom `i` (a separate function so that
/// the caller's loop holds no loan into `m.atoms`). A record name outside the atom table names
/// nothing (the decoder never builds one; `validate_module` is also called on modules built by
/// hand, and must reject, not panic).
fn record_named(m: &BeamModule, r: usize, i: usize) -> bool {
    let a = m.records[r].name_atom as usize;
    if a >= m.atoms.len() {
        return false;
    }
    let name: &str = &m.atoms[i];
    m.atoms[a] == name
}

/// The heap need of `allocate_heap` / `test_heap` is one the loader accepts.
fn heap_need_ok(ins: &super::BeamInstr) -> bool {
    if ins.opcode == OP_ALLOCATE_HEAP {
        heap_need(&ins.args[1]).is_some()
    } else if ins.opcode == OP_TEST_HEAP {
        heap_need(&ins.args[0]).is_some()
    } else {
        true
    }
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
    // Pass 1 runs before the operand counts are checked (pass 2).
    if ins.args.is_empty() {
        return Err(derr("label operand must be unsigned"));
    }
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

/// Index of the first lambda entry whose label an earlier entry already names, or that is not
/// below `label_count` (`len` if none). The OTP 29 loader rejects such a module ("lambda already
/// defined for label"); an out-of-range label is already refused by `check_entry_tables`
/// (`first_bad_fun`), refused here again so that "no index returned" alone means distinct labels.
/// `label_count` is bounded by the code length before this runs (`validate_module`'s
/// `label_count > code.len() + 1` check, the same bound the `defined` table relies on).
fn first_shared_fun_label(t: &[super::FunEntry], label_count: u32) -> usize {
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(label_count as usize, false);
    let mut bad = t.len();
    let mut k = 0;
    while k < t.len() {
        let l = t[k].label as usize;
        let used = if l < seen.len() { seen[l] } else { true };
        if used {
            bad = k;
            k = t.len();
        } else {
            seen[l] = true;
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

/// Export keys `(name id, arity)`, by ExpT position; `None` if a name is outside the atom table.
fn export_keys(t: &[super::ExportEntry], ids: &[u32]) -> Option<Vec<u64>> {
    let mut keys = Vec::with_capacity(t.len());
    let mut ok = true;
    let mut k = 0;
    while k < t.len() {
        let a = t[k].fun_atom as usize;
        if a < ids.len() {
            keys.push(((ids[a] as u64) << 32) | t[k].arity as u64);
            k += 1;
        } else {
            ok = false;
            k = t.len();
        }
    }
    if ok {
        Some(keys)
    } else {
        None
    }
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

/// Native record name ids, by Recs position; `None` if a name is outside the atom table.
fn record_keys(t: &[super::NativeRecordDef], ids: &[u32]) -> Option<Vec<u64>> {
    let mut keys = Vec::with_capacity(t.len());
    let mut ok = true;
    let mut k = 0;
    while k < t.len() {
        let a = t[k].name_atom as usize;
        if a < ids.len() {
            keys.push(ids[a] as u64);
            k += 1;
        } else {
            ok = false;
            k = t.len();
        }
    }
    if ok {
        Some(keys)
    } else {
        None
    }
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
    check_literals(m)?;
    check_prologue(m)
}

/// The module prologue: before the first `func_info` only `label` and the line annotations
/// (`line`, `executable_line`, `debug_line`, as a function head admits them: `preceded_by_label`)
/// occur, besides `int_code_end` (no instruction of a function: the whole code of a module without
/// functions), so every other instruction lies inside a function. `nif_start` reads its `M:F/A`
/// from the nearest earlier `func_info` (`lift_nif_start`, the reference `lowerNifStart`).
fn check_prologue(m: &BeamModule) -> Result<(), CompileError> {
    let mut i = 0;
    let mut ok = true;
    let mut done = false;
    while i < m.code.len() && !done {
        let op = m.code[i].opcode;
        if op == OP_FUNC_INFO {
            done = true;
        } else if op != OP_LABEL
            && op != OP_LINE
            && op != opcodes::OP_EXECUTABLE_LINE
            && op != opcodes::OP_DEBUG_LINE
            && op != OP_INT_CODE_END
        {
            ok = false;
            done = true;
        }
        i += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(derr("instruction before the first func_info"))
    }
}

/// Labels, instructions, call arities and function count; returns `entry_arity`
/// (`entry_arity[l]` = arity + 1 if label `l` is a function entry, else 0).
fn check_code(m: &BeamModule) -> Result<Vec<u32>, CompileError> {
    // Pass 1: labels.
    let defined = check_labels(m)?;
    let mut entry_arity: Vec<u32> = Vec::new();
    entry_arity.resize(m.label_count as usize, 0);
    // Pass 2: operands and function structure.
    let func_count = check_instrs(m, &defined, &mut entry_arity)?;
    // Pass 3: call arities, the end of the code, the function count.
    check_code_end(m, &entry_arity, func_count)?;
    Ok(entry_arity)
}

/// The atom table is not empty, the label count is plausible, and every label is defined once;
/// returns the table of defined labels.
fn check_labels(m: &BeamModule) -> Result<Vec<bool>, CompileError> {
    if m.atoms.is_empty() {
        return Err(derr("empty atom table"));
    }
    // Every label is a `label` instruction, so the count is bounded by the code size
    // (an untrusted header value must not drive large allocations).
    if m.label_count == 0 || m.label_count as usize > m.code.len() + 1 {
        return Err(derr_n("invalid label count", m.label_count as u64));
    }
    let mut defined: Vec<bool> = Vec::new();
    defined.resize(m.label_count as usize, false);
    define_labels(m, &mut defined)?;
    Ok(defined)
}

/// Call arities agree with their targets, the code ends with `int_code_end`, and the
/// function count is the header's.
fn check_code_end(
    m: &BeamModule,
    entry_arity: &[u32],
    func_count: u32,
) -> Result<(), CompileError> {
    check_call_arities(m, entry_arity)?;
    let n = m.code.len();
    if n == 0 || m.code[n - 1].opcode != OP_INT_CODE_END {
        return Err(derr("code does not end with int_code_end"));
    }
    if func_count != m.function_count {
        return Err(derr_n("function count mismatch", func_count as u64));
    }
    Ok(())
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
    let exports = match export_keys(&m.exports, &ids) {
        Some(keys) => keys,
        None => return Err(derr("export name outside the atom table")),
    };
    if let Some(e) = first_repeated_key(&exports) {
        return Err(derr_n("duplicate export", e as u64));
    }
    if let Some(f) = first_repeated_key(&fun_index_keys(&m.funs)) {
        return Err(derr_n("duplicate lambda index", f as u64));
    }
    let records = match record_keys(&m.records, &ids) {
        Some(keys) => keys,
        None => return Err(derr("record name outside the atom table")),
    };
    if let Some(r) = first_repeated_key(&records) {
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

/// Handler kind of every label (`0` none, `1` the target of a `try`, `2` of a `catch`, `3`
/// both); `None` if a handler operand is not a label below `label_count`.
fn handler_kinds(m: &BeamModule) -> Option<Vec<u8>> {
    let mut kinds: Vec<u8> = Vec::new();
    kinds.resize(m.label_count as usize, 0);
    let mut ok = true;
    let mut i = 0;
    while i < m.code.len() {
        let op = m.code[i].opcode;
        if op == OP_TRY || op == OP_CATCH {
            let bit: u8 = if op == OP_TRY { 1 } else { 2 };
            let mut l = kinds.len();
            if m.code[i].args.len() == 2 {
                if let BeamArg::Label(v) = m.code[i].args[1] {
                    l = v as usize;
                }
            }
            if l < kinds.len() {
                kinds[l] = if kinds[l] == 0 || kinds[l] == bit { bit } else { 3 };
            } else {
                ok = false;
                i = m.code.len();
            }
        }
        i += 1;
    }
    if ok {
        Some(kinds)
    } else {
        None
    }
}

/// The opcode a handler label of kind `kind` must be followed by: `try_case` for a `try`,
/// `catch_end` for a `catch`; `0` (no opcode) for a label that is both.
fn handler_head(kind: u8) -> u16 {
    if kind == 1 {
        OP_TRY_CASE
    } else if kind == 2 {
        OP_CATCH_END
    } else {
        0
    }
}

/// Index of the first `label` instruction of a handler whose next instruction is not the
/// handler's head (`handler_head`), `len` if none. Immediately next: a `line` in between is
/// refused too (the reference semantics lands a handler on `target` and `target + 1`).
fn first_bad_handler(m: &BeamModule, kinds: &[u8]) -> usize {
    let mut bad = m.code.len();
    let mut j = 0;
    while j < m.code.len() {
        let mut ok = true;
        if let Some(l) = label_of(m, j) {
            let l = l as usize;
            if l < kinds.len() && kinds[l] != 0 {
                let want = handler_head(kinds[l]);
                ok = j + 1 < m.code.len() && want != 0 && m.code[j + 1].opcode == want;
            }
        }
        if ok {
            j += 1;
        } else {
            bad = j;
            j = m.code.len();
        }
    }
    bad
}

/// Index of the first record whose field names repeat an atom index (`len` if none).
fn first_repeated_fields(t: &[super::NativeRecordDef]) -> usize {
    let mut bad = t.len();
    let mut r = 0;
    while r < t.len() {
        let mut keys: Vec<u64> = Vec::with_capacity(t[r].field_atoms.len());
        let mut k = 0;
        while k < t[r].field_atoms.len() {
            keys.push(t[r].field_atoms[k] as u64);
            k += 1;
        }
        if first_repeated_key(&keys).is_some() {
            bad = r;
            r = t.len();
        } else {
            r += 1;
        }
    }
    bad
}

// ---- Second fragment batch: operand shapes the reference front end lowers ----
//
// `Fragment.InFragment`'s groups F3 (floats), F4 (tuples and records), F5 (bit syntax),
// S2 (`bs_start_match4`), S3 (bit-syntax flags), S4 (`bs_create_bin`) and S5 (`bs_match`) hold
// when every instruction of the group has one of the operand shapes `Frontend.lowerInstruction`
// lowers. `validate_module` already gives operand kinds (`OpInfo::spec`), registers below
// `MAX_REG`, atom and literal indices in range and defined labels, also inside operand lists;
// the functions below check the rest. Each is `true` for an opcode outside its group.

/// `Label(0)`: the `p` operand, no failure label.
#[allow(clippy::match_like_matches_macro)]
fn no_fail(a: &BeamArg) -> bool {
    match a {
        BeamArg::Label(0) => true,
        _ => false,
    }
}

/// A nonzero label: a real failure label.
#[allow(clippy::match_like_matches_macro)]
fn real_fail(a: &BeamArg) -> bool {
    match a {
        BeamArg::Label(0) => false,
        BeamArg::Label(_) => true,
        _ => false,
    }
}

/// Atom operand `a` names the atom `text`.
fn atom_is(m: &BeamModule, a: &BeamArg, text: &str) -> bool {
    match a {
        BeamArg::Atom(i) => (*i as usize) < m.atoms.len() && m.atoms[*i as usize] == text,
        _ => false,
    }
}

/// Literal `l` is a proper list of flag atoms. The walk takes at most `nodes.len()` steps and
/// demands the terminating `[]` within them, so the list is acyclic and its conversion's fuel
/// (`nodes.len()`) suffices.
fn literal_flags_ok(m: &BeamModule, l: u32) -> bool {
    if l as usize >= m.literals.len() {
        return false;
    }
    match etf::decode_etf(&m.literals[l as usize]) {
        Ok(t) => flag_list_ok(&t),
        Err(_) => false,
    }
}

fn flag_list_ok(t: &etf::EtfTerm) -> bool {
    let n = t.nodes.len();
    let mut cur = t.root as usize;
    let mut steps = 0;
    let mut state: u8 = 0; // 0 walking, 1 accepted, 2 refused
    while steps < n && state == 0 {
        if cur >= n {
            state = 2;
        } else {
            match &t.nodes[cur] {
                etf::EtfNode::Nil => state = 1,
                etf::EtfNode::Cons { head, tail } => {
                    if node_is_flag_atom(t, *head) {
                        cur = *tail as usize;
                        steps += 1;
                    } else {
                        state = 2;
                    }
                }
                _ => state = 2,
            }
        }
    }
    state == 1
}

fn node_is_flag_atom(t: &etf::EtfTerm, h: u32) -> bool {
    if h as usize >= t.nodes.len() {
        return false;
    }
    match &t.nodes[h as usize] {
        // A flag atom: `little`, `native`, `signed`, `big` or `unsigned` (`String == &str`, the
        // comparison the extracted slice models).
        etf::EtfNode::Atom(name) => {
            *name == "little"
                || *name == "native"
                || *name == "signed"
                || *name == "big"
                || *name == "unsigned"
        }
        _ => false,
    }
}

/// A flags operand `Frontend.bitsFlags` decodes: bits within {2, 4, 16}, `[]`, or a literal
/// list of flag atoms.
fn flags_ok(m: &BeamModule, a: &BeamArg) -> bool {
    match a {
        BeamArg::Unsigned(f) => *f & 22 == *f,
        BeamArg::Nil => true,
        BeamArg::LiteralRef(l) => literal_flags_ok(m, *l),
        _ => false,
    }
}

/// An immediate `nonnegativeImmediate` reads: `u` or a nonnegative integer.
#[allow(clippy::match_like_matches_macro)]
fn nonneg_imm(a: &BeamArg) -> bool {
    match a {
        BeamArg::Unsigned(_) => true,
        BeamArg::LiteralInt(v) => *v >= 0,
        _ => false,
    }
}

fn nonneg_value(a: &BeamArg) -> u64 {
    match a {
        BeamArg::Unsigned(v) => *v,
        BeamArg::LiteralInt(v) => *v as u64,
        _ => 0,
    }
}

/// `fmove`: a float register on exactly one side; a load reads a register or a literal, a
/// store writes a register.
fn fmove_ok(src: &BeamArg, dst: &BeamArg) -> bool {
    match (src, dst) {
        (BeamArg::FReg(_), BeamArg::FReg(_)) => false,
        (BeamArg::FReg(_), d) => is_reg(d),
        (s, BeamArg::FReg(_)) => is_reg(s) || matches!(s, BeamArg::LiteralRef(_)),
        _ => false,
    }
}

/// `get_record_field`'s id is an atom (`'_'` or a record name) and its field an atom. A
/// `{M, N}` literal id is refused (not produced on OTP 29.1.2).
fn record_field_ok(id: &BeamArg, field: &BeamArg) -> bool {
    matches!(id, BeamArg::Atom(_)) && matches!(field, BeamArg::Atom(_))
}

/// `bs_start_match4`'s fail operand: a label, `no_fail` or `resume`.
fn start_match_fail_ok(m: &BeamModule, a: &BeamArg) -> bool {
    match a {
        BeamArg::Label(_) => true,
        _ => atom_is(m, a, "no_fail") || atom_is(m, a, "resume"),
    }
}

/// A source operand inside an operand list: as `is_source`, or a `u` below `2^63` (an integer
/// immediate, `Frontend.immediate`).
fn list_src_ok(a: &BeamArg) -> bool {
    match a {
        BeamArg::Unsigned(v) => *v < (1u64 << 63),
        _ => is_source(a),
    }
}

/// One `bs_create_bin` segment `Kind SegIndex Unit Flags Value Size` starting at `s[k]`.
fn segment_ok(m: &BeamModule, s: &[BeamArg], k: usize) -> bool {
    if !(nonneg_imm(&s[k + 1]) && nonneg_imm(&s[k + 2]) && flags_ok(m, &s[k + 3])) {
        return false;
    }
    let value = &s[k + 4];
    let size = &s[k + 5];
    let kind = &s[k];
    if atom_is(m, kind, "string") {
        nonneg_imm(value)
            && nonneg_imm(size)
            && nonneg_value(size) <= m.strings.len() as u64
            && nonneg_value(value) <= m.strings.len() as u64 - nonneg_value(size)
    } else if atom_is(m, kind, "append")
        || atom_is(m, kind, "private_append")
        || atom_is(m, kind, "utf8")
        || atom_is(m, kind, "utf16")
        || atom_is(m, kind, "utf32")
    {
        list_src_ok(value)
    } else if atom_is(m, kind, "integer") || atom_is(m, kind, "binary") || atom_is(m, kind, "float")
    {
        list_src_ok(value) && list_src_ok(size)
    } else {
        false
    }
}

/// `bs_create_bin`'s segment list: whole segments of six operands, each lowered.
fn segments_ok(m: &BeamModule, s: &[BeamArg]) -> bool {
    if s.len() % 6 != 0 {
        return false;
    }
    let mut ok = true;
    let mut k = 0;
    while k < s.len() {
        if segment_ok(m, s, k) {
            k += 6;
        } else {
            ok = false;
            k = s.len();
        }
    }
    ok
}

/// Operands of the `bs_match` command at `c[k]`, or 0 if the command is not one
/// `matchCommands` reads (or its operands do not have the shapes the lowering needs).
fn match_command_width(m: &BeamModule, c: &[BeamArg], k: usize) -> usize {
    let rest = c.len() - k;
    let cmd = &c[k];
    if atom_is(m, cmd, "ensure_at_least") {
        if rest >= 3 && matches!(c[k + 1], BeamArg::Unsigned(_)) && matches!(c[k + 2], BeamArg::Unsigned(_)) {
            3
        } else {
            0
        }
    } else if atom_is(m, cmd, "ensure_exactly") {
        if rest >= 2 && matches!(c[k + 1], BeamArg::Unsigned(_)) {
            2
        } else {
            0
        }
    } else if atom_is(m, cmd, "integer") || atom_is(m, cmd, "binary") {
        if rest >= 6
            && matches!(c[k + 1], BeamArg::Unsigned(_))
            && flags_ok(m, &c[k + 2])
            && list_src_ok(&c[k + 3])
            && matches!(c[k + 4], BeamArg::Unsigned(_))
            && is_reg(&c[k + 5])
        {
            6
        } else {
            0
        }
    } else if atom_is(m, cmd, "skip") {
        if rest >= 2 && list_src_ok(&c[k + 1]) {
            2
        } else {
            0
        }
    } else if atom_is(m, cmd, "get_tail") {
        if rest >= 4 && is_reg(&c[k + 3]) {
            4
        } else {
            0
        }
    } else if atom_is(m, cmd, "=:=") {
        if rest >= 4 && equal_ok(&c[k + 2], &c[k + 3]) {
            4
        } else {
            0
        }
    } else {
        0
    }
}

/// `=:=`: a width of at most 64 bits and a value below `2^width`.
fn equal_ok(width: &BeamArg, value: &BeamArg) -> bool {
    match (width, value) {
        (BeamArg::Unsigned(w), BeamArg::Unsigned(v)) => *w <= 64 && (*w == 64 || *v < (1u64 << *w)),
        _ => false,
    }
}

/// `bs_match`'s command list parses into commands that lower.
fn match_commands_ok(m: &BeamModule, c: &[BeamArg]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < c.len() {
        let w = match_command_width(m, c, k);
        if w == 0 {
            ok = false;
            k = c.len();
        } else {
            k += w;
        }
    }
    ok
}

/// The operand shapes of the second fragment batch, for one instruction validated by
/// `check_instr_operands` (operand count and kinds as `OpInfo::spec` says).
fn fragment_shape_ok(m: &BeamModule, ins: &super::BeamInstr) -> bool {
    let a = &ins.args;
    let op = ins.opcode;
    if op == opcodes::OP_FMOVE {
        fmove_ok(&a[0], &a[1])
    } else if op == opcodes::OP_FADD
        || op == opcodes::OP_FSUB
        || op == opcodes::OP_FMUL
        || op == opcodes::OP_FDIV
        || op == opcodes::OP_FNEGATE
    {
        no_fail(&a[0])
    } else if op == opcodes::OP_SET_TUPLE_ELEMENT {
        is_reg(&a[1])
    } else if op == opcodes::OP_GET_RECORD_FIELD {
        record_field_ok(&a[2], &a[3])
    } else if op == opcodes::OP_BS_GET_FLOAT2 {
        real_fail(&a[0]) && is_reg(&a[1]) && flags_ok(m, &a[5])
    } else if op == opcodes::OP_BS_GET_UTF8 || op == opcodes::OP_BS_SKIP_UTF8 {
        real_fail(&a[0]) && is_reg(&a[1])
    } else if op == opcodes::OP_BS_GET_UTF16
        || op == opcodes::OP_BS_SKIP_UTF16
        || op == opcodes::OP_BS_GET_UTF32
        || op == opcodes::OP_BS_SKIP_UTF32
    {
        real_fail(&a[0]) && is_reg(&a[1]) && flags_ok(m, &a[3])
    } else if op == opcodes::OP_BS_START_MATCH4 {
        start_match_fail_ok(m, &a[0])
    } else if op == opcodes::OP_BS_GET_INTEGER2 || op == opcodes::OP_BS_GET_BINARY2 {
        flags_ok(m, &a[5])
    } else if op == opcodes::OP_BS_SKIP_BITS2 {
        flags_ok(m, &a[4])
    } else if op == opcodes::OP_BS_CREATE_BIN {
        match &a[5] {
            BeamArg::List(s) => segments_ok(m, s),
            _ => false,
        }
    } else if op == opcodes::OP_BS_MATCH {
        match &a[2] {
            BeamArg::List(c) => match_commands_ok(m, c),
            _ => false,
        }
    } else if op == opcodes::OP_MOVE {
        // `MOVE-DST-PLAIN`: the destination is a plain X or Y register, never a typed one
        // (`compile_value` / `beam_asm` write type information only on source operands).
        matches!(a[1], BeamArg::XReg(_) | BeamArg::YReg(_))
    } else {
        true
    }
}

/// Index of the first instruction outside the second batch's shapes (`len` if none).
fn first_unshaped(m: &BeamModule) -> usize {
    let mut bad = m.code.len();
    let mut i = 0;
    while i < m.code.len() {
        if fragment_shape_ok(m, &m.code[i]) {
            i += 1;
        } else {
            bad = i;
            i = m.code.len();
        }
    }
    bad
}

/// The certified build's fragment check of one validated module (`super::check_fragment`):
/// - every `try` handler label is immediately followed by `try_case`, every `catch` handler
///   label by `catch_end`, and no label is both (OTP's `beam_validator` demands the same of
///   the compiler's output; the loader does not check it);
/// - the field names of each native record are distinct atoms;
/// - every instruction of the groups F3, F4, F5, S2, S3, S4 and S5 has an operand shape the
///   reference front end lowers, and every `move` writes a plain X or Y register
///   (`fragment_shape_ok`).
pub(super) fn check_fragment(m: &BeamModule) -> Result<(), CompileError> {
    let kinds = match handler_kinds(m) {
        Some(k) => k,
        None => return Err(derr("handler operand is not a label")),
    };
    let h = first_bad_handler(m, &kinds);
    if h < m.code.len() {
        return Err(derr_n("handler label not followed by its handler head", h as u64));
    }
    let r = first_repeated_fields(&m.records);
    if r < m.records.len() {
        return Err(derr_n("record field name repeated", r as u64));
    }
    let u = first_unshaped(m);
    if u < m.code.len() {
        return Err(derr_n("operand shape outside the certified fragment at instruction", u as u64));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::beam::{decode_module, ExportEntry};
    use alloc::vec;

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
        let m =
            decode_module(include_bytes!("../../tests/fixtures/lambdas.beam")).expect("decodes");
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
        let i = m
            .code
            .iter()
            .position(|ins| ins.opcode == OP_LINE)
            .expect("a line instruction");
        m.code[i] = super::super::BeamInstr {
            opcode: 94,
            args: Vec::new(),
        };
        assert!(rejected_with(&m, "not loadable by OTP 29"));
    }

    /// Module prologue: only `label` / `line` before the first `func_info`; a `nif_start` (or any
    /// other instruction) there is outside every function.
    #[test]
    fn instruction_before_first_func_info_is_rejected() {
        let mut m = lambdas();
        m.code.insert(
            1,
            super::super::BeamInstr {
                opcode: opcodes::OP_NIF_START,
                args: Vec::new(),
            },
        );
        assert!(check_prologue(&m).is_err());
        assert!(check_prologue(&lambdas()).is_ok());
        // A module without functions: its code is `int_code_end` alone.
        let mut empty = lambdas();
        empty.code = vec![super::super::BeamInstr {
            opcode: OP_INT_CODE_END,
            args: Vec::new(),
        }];
        assert!(check_prologue(&empty).is_ok());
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

    /// `shp`: `t(X) when is_integer(X) -> 1; t({a, _} = Y) -> element(2, Y); t(_) -> 0.`,
    /// `u(A, B)` with a frame and a heap test.
    fn shapes() -> BeamModule {
        decode_module(include_bytes!("../../tests/fixtures/shapes.beam")).expect("decodes")
    }

    fn position(m: &BeamModule, opcode: u16) -> usize {
        m.code
            .iter()
            .position(|ins| ins.opcode == opcode)
            .expect("instruction present")
    }

    fn replace_line(m: &mut BeamModule, opcode: u16, args: Vec<BeamArg>) {
        let i = position(m, OP_LINE);
        m.code[i] = super::super::BeamInstr { opcode, args };
    }

    /// Inserts an instruction right after the entry label of the first function, so an
    /// accepted instruction leaves a valid module.
    fn insert_in_body(m: &mut BeamModule, opcode: u16, args: Vec<BeamArg>) {
        let i = position(m, OP_FUNC_INFO) + 2;
        m.code.insert(i, super::super::BeamInstr { opcode, args });
    }

    const SHAPE: &str = "operand shape not loadable by OTP 29";
    const VALIDATOR: &str = "operand shape rejected by the OTP validator";

    #[test]
    fn type_test_without_fail_label_is_rejected() {
        let mut m = shapes();
        let i = position(&m, 45);
        m.code[i].args[0] = BeamArg::Label(0);
        assert!(rejected_with(&m, VALIDATOR));
    }

    #[test]
    fn empty_integer_operand_is_rejected() {
        let mut m = shapes();
        let i = position(&m, 45);
        m.code[i].args[1] = BeamArg::BigInt(Vec::new());
        assert!(rejected_with(&m, "empty integer operand"));
        m.code[i].args[1] = BeamArg::BigInt(vec![1, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert!(validate_module(&m).is_ok());
    }

    #[test]
    fn tagged_tuple_of_arity_zero_is_rejected() {
        let mut m = shapes();
        let i = position(&m, 159);
        m.code[i].args[2] = BeamArg::Unsigned(0);
        assert!(rejected_with(&m, SHAPE));
    }

    #[test]
    fn native_record_tests_need_a_register() {
        let mut m = shapes();
        let i = position(&m, 45);
        let fail = m.code[i].args[0].clone();
        m.code[i] = super::super::BeamInstr {
            opcode: 186,
            args: vec![fail.clone(), BeamArg::Nil],
        };
        assert!(rejected_with(&m, SHAPE));
        m.code[i] = super::super::BeamInstr {
            opcode: 190,
            args: vec![fail, BeamArg::XReg(0), BeamArg::XReg(1)],
        };
        assert!(rejected_with(&m, SHAPE));
    }

    #[test]
    fn trim_past_the_y_window_is_rejected() {
        let mut m = shapes();
        replace_line(
            &mut m,
            OP_TRIM,
            vec![BeamArg::Unsigned(1000), BeamArg::Unsigned(100)],
        );
        assert!(rejected_with(&m, VALIDATOR));
    }

    #[test]
    fn init_yregs_of_an_x_register_is_rejected() {
        let mut m = shapes();
        replace_line(
            &mut m,
            OP_INIT_YREGS,
            vec![BeamArg::List(vec![BeamArg::XReg(0)])],
        );
        assert!(rejected_with(&m, VALIDATOR));
    }

    #[test]
    fn heap_needs_the_loader_refuses_are_rejected() {
        let bad = [
            vec![(0, 1), (1, 1), (2, 1), (0, 1)],
            vec![(3, 1)],
            vec![(0, 2147483647 / 3 + 1)],
            vec![(1, 715827882), (1, 715827882)],
        ];
        for items in bad {
            let mut m = shapes();
            let i = position(&m, OP_TEST_HEAP);
            m.code[i].args[0] = BeamArg::AllocList(items);
            assert!(rejected_with(&m, SHAPE));
        }
        let mut m = shapes();
        let i = position(&m, OP_TEST_HEAP);
        m.code[i].args[0] = BeamArg::AllocList(vec![(0, 6), (1, 1), (2, 1)]);
        assert!(validate_module(&m).is_ok());
    }

    const NARROW: &str = "operand does not fit in 32 bits";

    /// Every `u` operand the lifter narrows to `u32` (`narrowed_positions`) is rejected above
    /// `u32::MAX` and accepted at it: `2^32 + 1` used to reach the lifter and be truncated to 1
    /// (`test_arity` of 2^32 + 1 compiled as a test of arity 1).
    #[test]
    fn operands_narrowed_to_u32_must_fit() {
        use super::super::BeamInstr;
        let x = |r| BeamArg::XReg(r);
        let u = BeamArg::Unsigned;
        let cases: Vec<(u16, Vec<usize>)> = vec![
            (opcodes::OP_TEST_ARITY, vec![2]),
            (opcodes::OP_GET_TUPLE_ELEMENT, vec![1]),
            (opcodes::OP_SET_TUPLE_ELEMENT, vec![2]),
            (opcodes::OP_BS_GET_INTEGER2, vec![4, 5]),
            (opcodes::OP_BS_SKIP_BITS2, vec![3, 4]),
            (opcodes::OP_BS_GET_UTF8, vec![3]),
            (opcodes::OP_BS_SKIP_UTF8, vec![3]),
            (opcodes::OP_BS_CREATE_BIN, vec![3]),
            (opcodes::OP_UPDATE_RECORD, vec![1]),
            (OP_ALLOCATE_HEAP, vec![1]),
        ];
        for (opcode, positions) in cases {
            for pos in positions {
                for (value, rejected) in [(u32::MAX as u64 + 2, true), (u32::MAX as u64, false)] {
                    let mut m = shapes();
                    let i = position(&m, 45);
                    let fail = m.code[i].args[0].clone();
                    let mut args = match opcode {
                        opcodes::OP_TEST_ARITY => vec![fail, x(0), u(1)],
                        opcodes::OP_GET_TUPLE_ELEMENT => vec![x(0), u(1), x(1)],
                        opcodes::OP_SET_TUPLE_ELEMENT => vec![x(0), x(1), u(1)],
                        opcodes::OP_BS_GET_INTEGER2 => {
                            vec![fail, x(0), u(2), x(1), u(1), u(0), x(2)]
                        }
                        opcodes::OP_BS_SKIP_BITS2 => vec![fail, x(0), x(1), u(1), u(0)],
                        opcodes::OP_BS_GET_UTF8 => vec![fail, x(0), u(2), u(0), x(1)],
                        opcodes::OP_BS_SKIP_UTF8 => vec![fail, x(0), u(2), u(0)],
                        opcodes::OP_BS_CREATE_BIN => {
                            vec![fail, u(0), u(0), u(1), x(0), BeamArg::List(vec![])]
                        }
                        opcodes::OP_UPDATE_RECORD => {
                            vec![BeamArg::Atom(0), u(1), x(0), x(1), BeamArg::List(vec![])]
                        }
                        _ => vec![u(0), u(1), u(0)],
                    };
                    args[pos] = u(value);
                    m.code[i] = BeamInstr { opcode, args };
                    assert_eq!(
                        rejected_with(&m, NARROW),
                        rejected,
                        "opcode {opcode} operand {pos}"
                    );
                }
            }
        }
        // The two operands `check_loader_shape` reads first: the tagged-tuple arity and the
        // heap need.
        for (opcode, pos) in [(opcodes::OP_IS_TAGGED_TUPLE, 2), (OP_TEST_HEAP, 0)] {
            let mut m = shapes();
            let i = position(&m, opcode);
            m.code[i].args[pos] = u(u32::MAX as u64 + 2);
            assert!(rejected_with(&m, NARROW), "opcode {opcode}");
        }
    }

    /// The list elements the lifter narrows to `u32`: `bs_create_bin` segment unit and flags,
    /// `update_record` field positions, `bs_match` command units and flags (also as
    /// `LiteralInt`s, which the lifter reads as unsigned).
    #[test]
    fn list_elements_narrowed_to_u32_must_fit() {
        let big = u32::MAX as u64 + 2;
        let fail = {
            let m = shapes();
            m.code[position(&m, 45)].args[0].clone()
        };
        let atom = |m: &mut BeamModule, name: &str| -> BeamArg {
            let id = match m.atoms.iter().position(|s| s == name) {
                Some(i) => i as u32,
                None => {
                    m.atoms.push(name.into());
                    (m.atoms.len() - 1) as u32
                }
            };
            BeamArg::Atom(id)
        };
        let u = BeamArg::Unsigned;
        let x = BeamArg::XReg;
        // bs_create_bin: [type, segment, unit, flags, source, size] per segment.
        for (at, value, rejected) in [(2, big, true), (3, big, true), (2, 8, false)] {
            let mut m = shapes();
            let integer = atom(&mut m, "integer");
            let mut seg = vec![integer, u(1), u(1), u(0), x(0), u(8)];
            seg[at] = u(value);
            insert_in_body(
                &mut m,
                opcodes::OP_BS_CREATE_BIN,
                vec![fail.clone(), u(0), u(1), u(1), x(0), BeamArg::List(seg)],
            );
            assert_eq!(
                rejected_with(&m, NARROW),
                rejected,
                "bs_create_bin offset {at}"
            );
        }
        // update_record: [position, value] pairs.
        for (value, rejected) in [(big, true), (1, false)] {
            let mut m = shapes();
            let name = atom(&mut m, "r");
            insert_in_body(
                &mut m,
                opcodes::OP_UPDATE_RECORD,
                vec![name, u(2), x(0), x(1), BeamArg::List(vec![u(value), x(0)])],
            );
            assert_eq!(
                rejected_with(&m, NARROW),
                rejected,
                "update_record position {value}"
            );
        }
        // bs_match: ensure_at_least size unit; integer live flags size unit dst.
        let cases: Vec<(Vec<BeamArg>, bool)> = vec![
            (vec![u(8), u(big)], true),
            (vec![u(8), BeamArg::LiteralInt(big as i64)], true),
            (vec![u(8), u(8)], false),
        ];
        for (tail, rejected) in cases {
            let mut m = shapes();
            let ensure = atom(&mut m, "ensure_at_least");
            let mut cmds = vec![ensure];
            cmds.extend(tail);
            insert_in_body(
                &mut m,
                opcodes::OP_BS_MATCH,
                vec![fail.clone(), x(0), BeamArg::List(cmds)],
            );
            assert_eq!(
                rejected_with(&m, NARROW),
                rejected,
                "bs_match ensure_at_least"
            );
        }
        for (at, rejected) in [(2, true), (4, true)] {
            let mut m = shapes();
            let ensure = atom(&mut m, "ensure_exactly");
            let integer = atom(&mut m, "integer");
            let mut cmd = vec![integer, u(1), u(0), u(8), u(1), x(1)];
            cmd[at] = u(big);
            let mut cmds = vec![ensure, u(8)];
            cmds.extend(cmd);
            insert_in_body(
                &mut m,
                opcodes::OP_BS_MATCH,
                vec![fail.clone(), x(0), BeamArg::List(cmds)],
            );
            assert_eq!(
                rejected_with(&m, NARROW),
                rejected,
                "bs_match integer offset {at}"
            );
        }
        // The `=:=` value is a 64-bit pattern, not narrowed.
        let mut m = shapes();
        let eq = atom(&mut m, "=:=");
        insert_in_body(
            &mut m,
            opcodes::OP_BS_MATCH,
            vec![
                fail,
                x(0),
                BeamArg::List(vec![eq, BeamArg::Nil, u(64), u(u64::MAX)]),
            ],
        );
        assert!(!rejected_with(&m, NARROW));
    }

    /// `validate_module` is public and also sees modules built by hand: a `label` without an
    /// operand and a record named outside the atom table are rejected, not a panic.
    #[test]
    fn hand_built_modules_are_rejected_not_a_panic() {
        let mut m = shapes();
        let i = position(&m, OP_LABEL);
        m.code[i].args.clear();
        assert!(rejected_with(&m, "label operand must be unsigned"));

        let mut m = shapes();
        m.records.push(super::super::NativeRecordDef {
            name_atom: m.atoms.len() as u32 + 7,
            exported: false,
            field_atoms: vec![],
            field_defaults: vec![],
        });
        let i = position(&m, 45);
        m.code[i] = super::super::BeamInstr {
            opcode: opcodes::OP_PUT_RECORD,
            args: vec![
                BeamArg::Label(0),
                BeamArg::Atom(1),
                BeamArg::Nil,
                BeamArg::XReg(0),
                BeamArg::Unsigned(0),
                BeamArg::List(vec![]),
            ],
        };
        assert!(validate_module(&m).is_err());
    }

    #[test]
    fn select_with_an_unpaired_choice_is_rejected() {
        let mut m = shapes();
        let fail = m.code[position(&m, 45)].args[0].clone();
        replace_line(
            &mut m,
            opcodes::OP_SELECT_VAL,
            vec![
                BeamArg::XReg(0),
                fail.clone(),
                BeamArg::List(vec![BeamArg::Nil, fail, BeamArg::Nil]),
            ],
        );
        assert!(rejected_with(&m, VALIDATOR));
    }

    /// Each list operand of `grouped_list_operand`, with whole groups (accepted) and with one
    /// more entry (refused).
    #[test]
    fn grouped_lists_with_a_partial_last_group_are_rejected() {
        let base = shapes();
        let fail = base.code[position(&base, 45)].args[0].clone();
        let a = BeamArg::Atom(1);
        let x0 = BeamArg::XReg(0);
        let x1 = BeamArg::XReg(1);
        let pair = || vec![a.clone(), x1.clone()];
        let rows: Vec<(u16, Vec<BeamArg>, usize)> = vec![
            (opcodes::OP_SELECT_VAL, vec![x0.clone(), fail.clone()], 2),
            (
                opcodes::OP_SELECT_TUPLE_ARITY,
                vec![x0.clone(), fail.clone()],
                2,
            ),
            (
                opcodes::OP_PUT_MAP_ASSOC,
                vec![
                    BeamArg::Label(0),
                    x0.clone(),
                    x0.clone(),
                    BeamArg::Unsigned(2),
                ],
                4,
            ),
            (
                opcodes::OP_PUT_MAP_EXACT,
                vec![fail.clone(), x0.clone(), x0.clone(), BeamArg::Unsigned(2)],
                4,
            ),
            (
                opcodes::OP_GET_MAP_ELEMENTS,
                vec![fail.clone(), x0.clone()],
                2,
            ),
            (
                opcodes::OP_GET_RECORD_ELEMENTS,
                vec![fail.clone(), x0.clone()],
                2,
            ),
            (
                opcodes::OP_UPDATE_RECORD,
                vec![a.clone(), BeamArg::Unsigned(2), x0.clone(), x0.clone()],
                4,
            ),
            (
                opcodes::OP_PUT_RECORD,
                vec![
                    fail.clone(),
                    a.clone(),
                    x0.clone(),
                    x0.clone(),
                    BeamArg::Unsigned(2),
                ],
                5,
            ),
        ];
        for (op, head, pos) in rows {
            assert_eq!(head.len(), pos);
            let choices = op == opcodes::OP_SELECT_VAL || op == opcodes::OP_SELECT_TUPLE_ARITY;
            let mut list = if choices {
                vec![BeamArg::Nil, fail.clone()]
            } else {
                pair()
            };
            let mut args = head.clone();
            args.push(BeamArg::List(list.clone()));
            let mut m = shapes();
            insert_in_body(&mut m, op, args);
            assert_eq!(
                validate_module(&m).map_err(|e| e.message),
                Ok(()),
                "opcode {op} with whole groups"
            );
            list.push(a.clone());
            let mut args = head;
            args.push(BeamArg::List(list));
            let mut m = shapes();
            insert_in_body(&mut m, op, args);
            assert!(
                rejected_with(&m, VALIDATOR),
                "opcode {op} with a partial last group"
            );
        }
        let seg = || {
            vec![
                BeamArg::Atom(1),
                BeamArg::Unsigned(1),
                BeamArg::Unsigned(1),
                BeamArg::Nil,
                x0.clone(),
                BeamArg::Atom(1),
            ]
        };
        let bs = |list: Vec<BeamArg>| {
            vec![
                fail.clone(),
                BeamArg::Unsigned(0),
                BeamArg::Unsigned(1),
                BeamArg::Unsigned(1),
                x0.clone(),
                BeamArg::List(list),
            ]
        };
        let mut m = shapes();
        insert_in_body(&mut m, opcodes::OP_BS_CREATE_BIN, bs(seg()));
        assert!(
            validate_module(&m).is_ok(),
            "bs_create_bin with one segment"
        );
        let mut short = seg();
        short.push(BeamArg::Nil);
        let mut m = shapes();
        insert_in_body(&mut m, opcodes::OP_BS_CREATE_BIN, bs(short));
        assert!(
            rejected_with(&m, VALIDATOR),
            "bs_create_bin with a partial segment"
        );
    }

    /// `records2` with a `put_record` of record `name` from `src`, one field.
    fn put_record(name: &str, src: BeamArg) -> BeamModule {
        let mut m =
            decode_module(include_bytes!("../../tests/fixtures/records2.beam")).expect("decodes");
        let id = match m.atoms.iter().position(|s| s == name) {
            Some(i) => i as u32,
            None => {
                m.atoms.push(name.into());
                (m.atoms.len() - 1) as u32
            }
        };
        let field = m.records[0].field_atoms[0];
        insert_in_body(
            &mut m,
            opcodes::OP_PUT_RECORD,
            vec![
                BeamArg::Label(0),
                BeamArg::Atom(id),
                src,
                BeamArg::XReg(0),
                BeamArg::Unsigned(1),
                BeamArg::List(vec![BeamArg::Atom(field), BeamArg::XReg(0)]),
            ],
        );
        m
    }

    #[test]
    fn put_record_the_otp_validator_refuses_is_rejected() {
        let m =
            decode_module(include_bytes!("../../tests/fixtures/records2.beam")).expect("decodes");
        let declared = m.atoms[m.records[0].name_atom as usize].clone();
        // Creating a declared local record from `[]`, and updating a register: accepted.
        assert_eq!(
            validate_module(&put_record(&declared, BeamArg::Nil)).map_err(|e| e.message),
            Ok(())
        );
        assert!(validate_module(&put_record(&declared, BeamArg::XReg(0))).is_ok());
        // The name `'_'`, an undeclared name, an update of a non-register: refused.
        assert!(rejected_with(&put_record("_", BeamArg::Nil), VALIDATOR));
        assert!(rejected_with(
            &put_record("no_such_record", BeamArg::Nil),
            VALIDATOR
        ));
        assert!(rejected_with(
            &put_record(&declared, BeamArg::Atom(1)),
            VALIDATOR
        ));
        // A repeated atom name still names the declared record.
        let mut m = put_record(&declared, BeamArg::Nil);
        m.atoms.push(declared.clone());
        let i = position(&m, opcodes::OP_PUT_RECORD);
        m.code[i].args[1] = BeamArg::Atom((m.atoms.len() - 1) as u32);
        assert!(validate_module(&m).is_ok());
    }

    /// `check_fragment`: on `features.beam` (four `try`/`catch` handlers, each label followed
    /// by its head) it passes; a handler label followed by a `line`, a `try` and a `catch` on
    /// one label, and a repeated record field are each refused.
    #[test]
    fn fragment_check_handler_heads_and_record_fields() {
        let base =
            decode_module(include_bytes!("../../tests/fixtures/features.beam")).expect("decodes");
        assert!(check_fragment(&base).is_ok());
        let handler = |m: &BeamModule, op: u16| {
            let i = m.code.iter().position(|ins| ins.opcode == op).expect("handler user");
            match m.code[i].args[1] {
                BeamArg::Label(l) => {
                    m.code.iter().position(|ins| label_of_ins(ins) == Some(l)).expect("label")
                }
                _ => panic!("handler operand"),
            }
        };
        for op in [OP_TRY, OP_CATCH] {
            if !base.code.iter().any(|ins| ins.opcode == op) {
                continue;
            }
            let mut m = base.clone();
            let j = handler(&m, op);
            m.code.insert(
                j + 1,
                super::super::BeamInstr { opcode: OP_LINE, args: vec![BeamArg::Unsigned(0)] },
            );
            assert!(check_fragment(&m).is_err(), "line after a handler label of {op}");
        }
        let t = base.code.iter().position(|ins| ins.opcode == OP_TRY).expect("try");
        let c = base.code.iter().position(|ins| ins.opcode == OP_CATCH);
        if let Some(c) = c {
            let mut m = base.clone();
            m.code[c].args[1] = m.code[t].args[1].clone();
            assert!(check_fragment(&m).is_err(), "try and catch on one label");
        }
        let mut r =
            decode_module(include_bytes!("../../tests/fixtures/records2.beam")).expect("decodes");
        assert!(check_fragment(&r).is_ok());
        let f = r.records[0].field_atoms[0];
        r.records[0].field_atoms.push(f);
        assert!(check_fragment(&r).is_err(), "repeated field");
    }

    /// `first_shared_fun_label`: a repeated label and a label not below `label_count` are each
    /// reported at their position; distinct in-range labels are not.
    /// ETF bytes of the one-element list `[name]`.
    fn atom_list_etf(name: &str) -> Vec<u8> {
        let mut b = vec![131, 108, 0, 0, 0, 1, 119, name.len() as u8];
        b.extend_from_slice(name.as_bytes());
        b.push(106);
        b
    }

    #[test]
    fn fragment_shapes_second_batch() {
        let mut m =
            decode_module(include_bytes!("../../tests/fixtures/features.beam")).expect("decodes");
        assert_eq!(first_unshaped(&m), m.code.len());
        let a = |m: &mut BeamModule, s: &str| {
            m.atoms.push(alloc::string::String::from(s));
            BeamArg::Atom(m.atoms.len() as u32 - 1)
        };
        let ins = |opcode: u16, args: Vec<BeamArg>| super::super::BeamInstr { opcode, args };
        let ok = |m: &BeamModule, i: &super::super::BeamInstr| fragment_shape_ok(m, i);
        // F3: one float register side; arithmetic without a failure label.
        assert!(ok(&m, &ins(opcodes::OP_FMOVE, vec![BeamArg::FReg(0), BeamArg::XReg(0)])));
        assert!(!ok(&m, &ins(opcodes::OP_FMOVE, vec![BeamArg::FReg(0), BeamArg::FReg(1)])));
        assert!(!ok(&m, &ins(opcodes::OP_FMOVE, vec![BeamArg::Atom(1), BeamArg::FReg(1)])));
        let fadd = |l| ins(opcodes::OP_FADD, vec![BeamArg::Label(l), BeamArg::FReg(0), BeamArg::FReg(1), BeamArg::FReg(2)]);
        assert!(ok(&m, &fadd(0)) && !ok(&m, &fadd(1)));
        // S2: `bs_start_match4` fails to a label, `no_fail` or `resume`.
        let resume = a(&mut m, "resume");
        let other = a(&mut m, "other");
        let sm = |f| ins(opcodes::OP_BS_START_MATCH4, vec![f, BeamArg::Unsigned(0), BeamArg::XReg(0), BeamArg::XReg(0)]);
        assert!(ok(&m, &sm(resume)) && !ok(&m, &sm(other.clone())));
        // S3: flag bits within {2, 4, 16}.
        let gi = |f| ins(opcodes::OP_BS_GET_INTEGER2, vec![BeamArg::Label(1), BeamArg::XReg(0), BeamArg::Unsigned(0), BeamArg::XReg(1), BeamArg::Unsigned(1), f, BeamArg::XReg(2)]);
        assert!(ok(&m, &gi(BeamArg::Unsigned(22))) && !ok(&m, &gi(BeamArg::Unsigned(1))));
        // S4/S5: a literal flag list of flag atoms; anything else is refused.
        let little = atom_list_etf("little");
        let bogus = atom_list_etf("bogus");
        m.literals.push(little);
        m.literals.push(bogus);
        let n = m.literals.len() as u32;
        assert!(flags_ok(&m, &BeamArg::LiteralRef(n - 2)) && !flags_ok(&m, &BeamArg::LiteralRef(n - 1)));
        // S5: `=:=` with a value of more than `width` bits is refused.
        assert!(equal_ok(&BeamArg::Unsigned(8), &BeamArg::Unsigned(255)));
        assert!(!equal_ok(&BeamArg::Unsigned(8), &BeamArg::Unsigned(256)));
        assert!(!equal_ok(&BeamArg::Unsigned(65), &BeamArg::Unsigned(0)));
        let bm = |c| ins(opcodes::OP_BS_MATCH, vec![BeamArg::Label(1), BeamArg::XReg(0), BeamArg::List(c)]);
        let eq = a(&mut m, "=:=");
        assert!(ok(&m, &bm(vec![eq.clone(), BeamArg::Nil, BeamArg::Unsigned(8), BeamArg::Unsigned(1)])));
        assert!(!ok(&m, &bm(vec![eq, BeamArg::Nil, BeamArg::Unsigned(8)])));
        assert!(!ok(&m, &bm(vec![other])));
    }

    #[test]
    fn shared_fun_label_and_out_of_range() {
        let fe = |label: u32| super::super::FunEntry {
            fun_atom: 0,
            arity: 0,
            label,
            index: 0,
            num_free: 0,
            old_uniq: 0,
        };
        assert_eq!(first_shared_fun_label(&[fe(1), fe(2)], 3), 2);
        assert_eq!(first_shared_fun_label(&[fe(1), fe(2), fe(1)], 3), 2);
        assert_eq!(first_shared_fun_label(&[fe(1), fe(3)], 3), 1);
    }

    fn label_of_ins(ins: &super::super::BeamInstr) -> Option<u32> {
        match (ins.opcode, ins.args.first()) {
            (OP_LABEL, Some(BeamArg::Unsigned(l))) => Some(*l as u32),
            _ => None,
        }
    }

}
