//! `linear_check`: the single-pass fragment checker (F0).
//!
//! Statement: `linear_check(prog, fi, target, mf) = Accepted` implies that the final
//! `PhysMachFunction` `mf` (after selection, regalloc, peephole and layout: exactly what is
//! encoded) simulates the lowered FullSsa function `fi` under MachEv. The proof is one Lean
//! lemma per entry of `table::TABLE` plus one block/region composition lemma (`matcher.rs`:
//! block-entry contracts at labels, cold fragments rejoining with a meet).
//!
//! Inputs are never trusted: the liveness/safepoint certificate is checked by
//! `verify_lower_rt` and the regalloc witness by `validate_regalloc_w` (as in `check.rs`
//! `prepare`); everything outside the table is `Uncovered`, a table entry whose constraints
//! fail is `Mismatch`. Nothing is ever accepted by default.
//!
//! Not this checker's responsibility: soft real-time (every CFG cycle decrements `reds_left`
//! and can yield). The templates check that each `RedsCheck` the SSA has is implemented
//! with its decrement and yield path (or elided under its side condition), but that the SSA
//! has one on every cycle is a property of the lowering, proved elsewhere.

// Aeneas-subset style: plain `%` rather than `is_multiple_of`.
#![allow(clippy::manual_is_multiple_of)]

pub mod matcher;
pub mod table;
#[cfg(test)]
mod tests;

use crate::lower_rt::{compute_liveness, LowFunction, LowProgram};
use crate::mach::{reg_info, validate_regalloc_w, MachOp, PhysMachFunction};
use crate::Target;
use matcher::{fail, uncovered_reason, Fail, Mx, NONE};

fn fail_at0(why: &'static str) -> Fail {
    Fail {
        why,
        pc: 0,
        block: 0,
        instr: 0,
    }
}
use table::{Form, FORM_COUNT};

pub use table::{form_label, render_table, TABLE};

/// Verdict of `linear_check`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinearVerdict {
    /// Every op is matched by a table entry whose constraints hold.
    Accepted(LinearStats),
    /// Some form is outside the table.
    Uncovered(&'static str),
    /// A table entry applies but its constraints fail at `pc`.
    Mismatch {
        why: &'static str,
        pc: u32,
        block: u32,
        instr: u32,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinearStats {
    /// Ops consumed (cost: linear in the function size).
    pub steps: u64,
    pub templates: u64,
    /// Uses of each table entry.
    pub uses: [u32; FORM_COUNT],
    /// Optional groups left out (stack probe, entry reduction check).
    pub absent: [u32; 2],
}

impl LinearVerdict {
    pub fn accepted(&self) -> bool {
        matches!(self, LinearVerdict::Accepted(_))
    }
}

fn mismatch(e: Fail) -> LinearVerdict {
    LinearVerdict::Mismatch {
        why: e.why,
        pc: e.pc,
        block: e.block,
        instr: e.instr,
    }
}

/// Whether the certified gate accepts function `fi` (a `bool`, so the loop of
/// [`check_program_strict`] holds no verdict and its `&'static str`).
fn certified_accepts(
    low: &LowProgram,
    fi: usize,
    target: Target,
    mf: &PhysMachFunction,
    match_ctx: &[u64],
) -> bool {
    linear_check_certified(low, fi, target, mf, match_ctx).accepted()
}

/// **The strict linear check of a whole program** (the certified build): every function of
/// `mach` must be `Accepted` by the certified gate [`linear_check_certified`] against function
/// `i` of `low` (the walk's certificate accepted by `cert::check_func_cert`), with the
/// match-context parameter masks the selector used (`match_ctx`). The first function that is
/// not is an error, as the driver's `BEAMC_LINEAR_CHECK=strict` (`linear_check_labelled`,
/// `crates/beamc-driver/src/pipeline.rs`): `Uncovered` names the function and the reason,
/// `Mismatch` the function, block, instruction and op.
pub fn check_program_strict(
    low: &LowProgram,
    target: Target,
    mach: &crate::mach::PhysMachProgram,
    match_ctx: &[u64],
) -> Result<(), crate::CompileError> {
    // Function ids stay below the reserved thunk ids: at most `NativeThunk::FIRST_FUNC_ID`
    // functions (ids `0 .. FIRST_FUNC_ID`).
    if low.functions.len() > crate::abi_names::native_thunk::NativeThunk::FIRST_FUNC_ID as usize {
        return Err(crate::CompileError::new(
            "linear_check",
            alloc::string::String::from("program has more functions than function ids"),
        ));
    }
    if mach.functions.len() != low.functions.len() || match_ctx.len() != low.functions.len() {
        return Err(crate::CompileError::new(
            "linear_check",
            alloc::string::String::from("program shape differs from the lowered program"),
        ));
    }
    // The loop carries only the index of the first refused function (a verdict or an error
    // holds a `&'static str`, a borrow Aeneas does not carry through a loop); that one
    // function's gate runs again for the error, which is deterministic.
    let n = mach.functions.len();
    let mut bad = n;
    let mut i = 0usize;
    while i < n && bad == n {
        if !certified_accepts(low, i, target, &mach.functions[i], match_ctx) {
            bad = i;
        }
        i += 1;
    }
    if bad == n {
        Ok(())
    } else {
        strict_result(bad, linear_check_certified(low, bad, target, &mach.functions[bad], match_ctx))
    }
}

/// The certified build's error for function `i`'s gate verdict (`Ok` only for `Accepted`).
pub fn strict_result(i: usize, verdict: LinearVerdict) -> Result<(), crate::CompileError> {
    match verdict {
        LinearVerdict::Accepted(_) => Ok(()),
        LinearVerdict::Uncovered(why) => {
            let mut m = alloc::string::String::from("function ");
            crate::beam::reader::push_u64(&mut m, i as u64);
            m.push_str(" outside the linear-check fragment (");
            m.push_str(why);
            m.push(')');
            Err(crate::CompileError::new("linear_check", m))
        }
        LinearVerdict::Mismatch {
            why,
            pc,
            block,
            instr,
        } => {
            let mut m = alloc::string::String::from("linear_check: ");
            m.push_str(why);
            m.push_str(" (function ");
            crate::beam::reader::push_u64(&mut m, i as u64);
            m.push_str(" block ");
            crate::beam::reader::push_u64(&mut m, block as u64);
            m.push_str(" instr ");
            crate::beam::reader::push_u64(&mut m, instr as u64);
            m.push_str(" op ");
            crate::beam::reader::push_u64(&mut m, pc as u64);
            m.push(')');
            Err(crate::CompileError::new("linear_check", m))
        }
    }
}

/// Check function `fi` of `prog`, selected for `target` as `mf` (the final Mach).
/// `match_ctx` is the interprocedural match-context parameter mask of every function, as the
/// selector used it (functions with match-context parameters are outside F0, and so are tail
/// calls to them); a missing entry is uncovered.
pub fn linear_check(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    mf: &PhysMachFunction,
    match_ctx: &[u64],
) -> LinearVerdict {
    let mut cert = None;
    linear_check_cert(prog, fi, target, mf, match_ctx, &mut cert)
}

/// The certified build's gate: `linear_check` produces the certificate, and the function is
/// accepted on `cert::check_func_cert`'s verdict alone. A certificate the small checker refuses
/// is a mismatch (the generator and the checker disagree; nothing is proved).
pub fn linear_check_certified(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    mf: &PhysMachFunction,
    match_ctx: &[u64],
) -> LinearVerdict {
    let mut cert = None;
    let v = linear_check_cert(prog, fi, target, mf, match_ctx, &mut cert);
    certify(prog, fi, target, mf, v, &cert)
}

/// The certified gate's verdict from `linear_check`'s verdict `v` and certificate `cert`:
/// `Accepted` only when the function has no jump tables and `cert::check_func_cert` accepts `cert`
/// (`v` and `cert` are untrusted).
#[allow(clippy::len_zero)] // `Vec::is_empty` is outside the Aeneas subset.
pub fn certify(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    mf: &PhysMachFunction,
    v: LinearVerdict,
    cert: &Option<crate::mach_verify::cert::FuncCert>,
) -> LinearVerdict {
    // A function with jump tables is not certified (MACHEV-JUMP-TABLE): the certified build
    // selects none (#1348), so the proof side's program model (`Prog.denseTables`) has none.
    if mf.jump_tables.len() != 0 {
        return LinearVerdict::Uncovered("jump tables");
    }
    match v {
        LinearVerdict::Accepted(stats) => match &cert {
            Some(c) => match crate::mach_verify::cert::check_func_cert(prog, fi, target, mf, c) {
                Ok(()) => LinearVerdict::Accepted(stats),
                Err(e) => LinearVerdict::Mismatch {
                    why: crate::mach_verify::cert::why_text(e.why),
                    pc: 0,
                    block: 0,
                    instr: e.row,
                },
            },
            None => LinearVerdict::Mismatch {
                why: "no certificate",
                pc: 0,
                block: 0,
                instr: 0,
            },
        },
        other => other,
    }
}

/// `linear_check`, also producing on `Accepted` the certificate of the walk (`cert`). The
/// certificate is untrusted: the certified build accepts the function on
/// `cert::check_func_cert`'s verdict alone.
pub fn linear_check_cert(
    prog: &LowProgram,
    fi: usize,
    target: Target,
    mf: &PhysMachFunction,
    match_ctx: &[u64],
    cert: &mut Option<crate::mach_verify::cert::FuncCert>,
) -> LinearVerdict {
    let low = &prog.functions[fi];
    let f = &low.ssa;
    let nargs = reg_info(target).args.len();
    if mf.id != f.id
        || mf.mod_atom != f.mod_atom
        || mf.fun_atom != f.fun_atom
        || mf.arity != f.arity
        || mf.nparams as usize != f.param_types.len()
        || mf.nrets as usize != f.ret_types.len()
    {
        return LinearVerdict::Mismatch {
            why: "function header mismatch",
            pc: 0,
            block: 0,
            instr: 0,
        };
    }
    // Coverage first: anything outside the table is uncovered, whatever the Mach is.
    if fi >= match_ctx.len() || match_ctx.len() != prog.functions.len() {
        return LinearVerdict::Uncovered("match-context masks missing");
    }
    if match_ctx[fi] != 0 {
        return LinearVerdict::Uncovered("match-context parameters");
    }
    if let Some(why) = uncovered_reason(f, &prog.atom_table, &prog.functions, match_ctx, nargs) {
        return LinearVerdict::Uncovered(why);
    }
    // Frame: fits the saved callee-saved registers (and the AArch64 link register).
    let nsaved = mf.saved_csr_mask.count_ones() as u64
        + link_reg_slots(target);
    let fs = mf.frame_size as u64;
    if fs >= (1u64 << 31)
        || (fs != 0 && 8 * nsaved > fs)
        || (fs == 0 && mf.saved_csr_mask != 0)
        || mf.saved_csr_mask >> crate::mach::csr_regs(target).len() != 0
    {
        return LinearVerdict::Mismatch {
            why: "frame too small for its saved registers",
            pc: 0,
            block: 0,
            instr: 0,
        };
    }
    // Call-site alignment (MachEv `CallSiteOk`): AArch64 frames are 16-byte multiples; an
    // x86-64 frame leaves `sp` 16-byte aligned below the return address.
    if !frame_aligned(target, fs) {
        return LinearVerdict::Mismatch {
            why: "misaligned frame",
            pc: 0,
            block: 0,
            instr: 0,
        };
    }
    if fs == 0 {
        if let Some(pc) = frameless_violation(target, &mf.ops) {
            return LinearVerdict::Mismatch {
                why: "call that needs a frame in a frameless function",
                pc,
                block: 0,
                instr: 0,
            };
        }
    }
    if !mf.jump_tables.is_empty() || !mf.prims.is_empty() {
        return LinearVerdict::Mismatch {
            why: "jump tables or primitive descriptors in an F0 function",
            pc: 0,
            block: 0,
            instr: 0,
        };
    }
    // Certificates (checked, never trusted): liveness + safepoints, regalloc locations.
    let lv = compute_liveness(f);
    let webs = crate::lower_rt::bs_webs_lv(f, &lv);
    if webs.count != 0 {
        return LinearVerdict::Uncovered("binary match webs");
    }
    if crate::lower_rt::verify_lower_rt(f, &lv, &webs, &low.safepoints).is_err() {
        return LinearVerdict::Mismatch {
            why: "liveness / safepoint certificate rejected",
            pc: 0,
            block: 0,
            instr: 0,
        };
    }
    let locs = match validate_regalloc_w(f, &lv, &webs, target, &mf.regalloc) {
        Ok(l) => l,
        Err(_) => {
            return LinearVerdict::Mismatch {
                why: "regalloc witness rejected",
                pc: 0,
                block: 0,
                instr: 0,
            }
        }
    };
    let mut mx = Mx::new(low, mf, target, locs, lv);
    let mut fi = 0;
    while fi < prog.functions.len() {
        mx.arities.push(prog.functions[fi].ssa.param_types.len() as u32);
        fi += 1;
    }
    match run(&mut mx, low, mf, &prog.atom_table, &prog.functions, match_ctx) {
        Ok(()) => {
            *cert = Some(crate::mach_verify::cert::FuncCert {
                rows: mx.cert_rows.clone(),
            });
            LinearVerdict::Accepted(LinearStats {
            steps: mx.steps,
            templates: mx.templates,
            uses: mx.uses,
            absent: mx.absent,
            })
        }
        Err(e) => mismatch(e),
    }
}

/// A frameless function may contain only tail transfers and, on x86-64, the runtime calls
/// that run from a zero frame (of `x64_rt_allows_zero_frame`, the F0 ones: `Yield`, `Raise`);
/// no `CallFunc`, `CallInd` or `GrowStack`, and on AArch64 no call at all.
fn frameless_violation(target: Target, ops: &[MachOp]) -> Option<u32> {
    let mut i = 0;
    let mut bad: Option<u32> = None;
    while i < ops.len() {
        let op = ops[i].clone();
        let ok = match op {
            MachOp::CallFunc { .. } | MachOp::CallInd { .. } | MachOp::GrowStack { .. } => false,
            MachOp::CallRt { sym, .. } => {
                target == Target::LinuxX86_64
                    && (sym == crate::mach::RtSym::Yield || sym == crate::mach::RtSym::Raise)
            }
            _ => true,
        };
        if !ok && bad.is_none() {
            bad = Some(i as u32);
        }
        i += 1;
    }
    bad
}

fn run(
    mx: &mut Mx,
    low: &LowFunction,
    mf: &PhysMachFunction,
    atoms: &[alloc::string::String],
    funcs: &[LowFunction],
    mctx: &[u64],
) -> Result<(), Fail> {
    mx.prepare(low, mf)?;
    let nb = low.ssa.blocks.len();
    // Function entry, then block 0 (directly, or through its label).
    let st = mx.entry_state(low);
    let mut w = mx.new_walk(0, st, 0);
    w.k = NONE;
    mx.run_template(
        low,
        mf,
        atoms,
        &mut w,
        Form::Entry,
        matcher::Site {
            form: Form::Entry,
            b: 0,
            k: NONE,
        },
    )?;
    entry_into_block0(mx, low, mf, atoms, funcs, mctx, &mut w)?;
    // Every labelled block, from its contract; the first failure stops the walk.
    let mut b = 0;
    let mut res: Result<(), Fail> = Ok(());
    while b < nb {
        let r = walk_if_labelled(mx, low, mf, atoms, funcs, mctx, b);
        if let Err(e) = r {
            res = Err(e);
            b = nb;
        } else {
            b += 1;
        }
    }
    res?;
    mx.check_sp_pairs(mf)?;
    mx.all_covered()?;
    if mx.steps > mx.budget {
        return Err(fail_at0("work budget exceeded"));
    }
    Ok(())
}

/// Call-site alignment of a frame of `fs` bytes (`fs < 2^31`).
fn frame_aligned(target: Target, fs: u64) -> bool {
    // One-line match arms: the Lean projection qualifies the constructor names in the arms,
    // which would shift a multi-line arm's layout.
    if link_reg_slots(target) == 0 {
        fs == 0 || (fs + 8) % 16 == 0
    } else {
        fs % 16 == 0
    }
}

/// Saved-register slots beyond the callee-saved mask: the AArch64 link register.
fn link_reg_slots(target: Target) -> u64 {
    match target {
        Target::LinuxX86_64 => 0,
        _ => 1,
    }
}

fn entry_into_block0(
    mx: &mut Mx,
    low: &LowFunction,
    mf: &PhysMachFunction,
    atoms: &[alloc::string::String],
    funcs: &[LowFunction],
    mctx: &[u64],
    w: &mut matcher::Walk,
) -> Result<(), Fail> {
    let at = w.pc;
    if at < mf.ops.len() && mf.ops[at] == MachOp::Label(0) {
        let f = &low.ssa;
        let st = w.st.clone();
        if !entry_contract(mx, low, &st, &f.blocks[0].params) {
            return Err(fail("block-entry contract of block 0 does not hold at entry", w));
        }
        return Ok(());
    }
    mx.walked[0] = true;
    w.b = 0;
    w.k = 0;
    mx.walk_chain(low, mf, atoms, funcs, mctx, w)
}

fn entry_contract(
    mx: &mut Mx,
    low: &LowFunction,
    st: &matcher::AState,
    params: &[crate::ssa::ValId],
) -> bool {
    mx.contract_holds(low, st, 0, params)
}

/// Walk block `b` from its contract if it is labelled (the body of `run`'s block loop).
fn walk_if_labelled(
    mx: &mut Mx,
    low: &LowFunction,
    mf: &PhysMachFunction,
    atoms: &[alloc::string::String],
    funcs: &[LowFunction],
    mctx: &[u64],
    b: usize,
) -> Result<(), Fail> {
    if mx.is_labelled(b) {
        walk_labelled(mx, low, mf, atoms, funcs, mctx, b)
    } else {
        Ok(())
    }
}

fn walk_labelled(
    mx: &mut Mx,
    low: &LowFunction,
    mf: &PhysMachFunction,
    atoms: &[alloc::string::String],
    funcs: &[LowFunction],
    mctx: &[u64],
    b: usize,
) -> Result<(), Fail> {
    mx.ovr_st = None;
    if mx.walked[b] {
        let w = mx.new_walk(mx.label_at[b] as usize, mx.block_state(low, b), b as u32);
        return Err(fail("block reached both by label and by fall-through", &w));
    }
    mx.walked[b] = true;
    mx.steps += (mx.nslots + mx.lv.live_in(b).len() + low.ssa.blocks[b].params.len()) as u64;
    let pc = mx.label_at[b] as usize;
    mx.covered[pc] = true;
    let st = mx.block_state(low, b);
    let mut w = mx.new_walk(pc + 1, st, b as u32);
    mx.walk_chain(low, mf, atoms, funcs, mctx, &mut w)
}
