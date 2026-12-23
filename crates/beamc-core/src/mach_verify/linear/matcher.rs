//! The generic matcher: walks `table::TABLE` over the final `PhysMachFunction`.
//!
//! Every SSA block is matched once. One entered by a single edge is walked on from that edge, in
//! the state it brings; any other from its label, in the block-entry contract `E(b)` (live-in
//! values and parameters in their validated regalloc locations, unsaved callee-saved registers
//! holding their entry words, `CTX` pinned), which each edge into it is compared with. An
//! instruction selects one template (`classify`), whose elements consume the ops at the cursor.
//! Cold fragments are matched at the `Jcc` that reaches them, from a copy of the state, and rejoin
//! with a meet. No walk enumerates paths.
//!
//! Cost: each op is consumed by one element of one template, except the ops of shared
//! tails (`Jmp` to an internal label, bounded by `MAX_HOPS` per walk) and of cold fragments
//! reached from several `Jcc`s (each at most the fragment's bounded length).

// Aeneas-subset style (`AGENTS.md`): explicit index loops, no closures.
#![allow(
    clippy::collapsible_if,
    clippy::collapsible_else_if,
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::needless_range_loop,
    clippy::too_many_arguments,
    clippy::manual_range_contains,
    clippy::manual_map,
    clippy::if_same_then_else,
    clippy::collapsible_match,
    clippy::new_without_default
)]

use super::table::{cold_form, form_index, row_call, Cold, Form, Pat, RtResult, Side, Sync, Thunk, When, TABLE};
use crate::abi::{
    encode_atom, encode_small, GcLocKind, GcRootKind, CTX_OFF_STACK_LIMIT, CTX_OFF_X_EXTRA,
    CTX_OFF_X_REGS, CTX_X_EXTRA_COUNT, CTX_X_MAX_ARGS, CTX_X_REG_COUNT, IMMED2_SHIFT, TAG_ATOM,
    TAG_IMMED2_MASK, TERM_NIL, TERM_THE_NON_VALUE,
};
use crate::abi_names::native_thunk::{NativeThunk, LEAF_MAX_FRAME_NO_GROW};
use crate::lower_rt::{LowFunction, Liveness};
use crate::mach::{
    csr_regs, AluOp, Cond, LocTable, MachOp, PhysMachFunction, RegInfo, RtSym, SymRef, NO_SAFEPOINT,
};
use crate::ssa::{CallConv, SsaBlock, SsaFunction, SsaInstr, SsaTerm, SwitchCase, SwitchKey, SwitchKind, ValId, ValType};
use crate::witness::PhysLoc;
use crate::Target;
use alloc::vec::Vec;

pub const NONE: u32 = u32::MAX;
/// Internal-label jumps followed per walk (shared tails).
const MAX_HOPS: u32 = 16;

/// Abstract machine word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Av {
    Unknown,
    /// The value of SSA value `v`.
    Val(u32),
    /// A known constant word.
    Imm(u64),
    /// The pinned process context pointer.
    Ctx,
    /// The `x_extra` buffer pointer (the word at `ctx + CTX_OFF_X_EXTRA`).
    XPtr,
    /// Callee-saved register `i`'s word at function entry.
    Csr(u8),
    /// The result of the current template's call.
    Res,
    /// The address of function `f`'s x-entry (`LeaSym XEntry(f)`, a `Fresh` row's argument).
    XEntry(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flags {
    None,
    /// After `RedsSub`.
    Reds,
    /// After the stack probe comparison.
    Probe,
    /// After `CmpRI CRET, 0` with `CRET` = the call result.
    CretZero,
}

#[derive(Debug, Clone)]
pub struct AState {
    pub regs: [Av; 64],
    /// Frame slots indexed by byte offset / 8 from `SP` (empty outside the frame).
    pub slots: Vec<Av>,
    pub xregs: [Av; CTX_X_REG_COUNT],
    /// The `x_extra` words (`x[16..]`); empty while every one is `Unknown`.
    pub xextra: Vec<Av>,
    pub framed: bool,
    pub flags: Flags,
}

/// Why matching failed (fail closed).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Fail {
    pub why: &'static str,
    pub pc: u32,
    pub block: u32,
    pub instr: u32,
}

/// What an element is matched for (operands of the SSA form).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Site {
    pub form: Form,
    pub b: u32,
    /// Instruction index (`instrs.len()` for the terminator, `NONE` for the entry).
    pub k: u32,
}

/// The register conventions of `mach::RegInfo` the matcher reads, owned (a `RegInfo` holds
/// `&'static` slices; a borrow inside the matcher state does not extract with Aeneas).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Regs {
    /// Allocatable registers (`RegInfo::alloc`; not named `alloc`, which would shadow the
    /// `alloc` namespace in the Lean translation of the later fields).
    pub allocatable: Vec<u8>,
    pub args: Vec<u8>,
    pub rets: Vec<u8>,
    pub s0: u8,
    pub s1: u8,
    pub sp: u8,
    pub ctx: u8,
    pub reds: u8,
    pub heap: u8,
    pub cret: u8,
    pub stack_slack: i32,
}

fn copy_regs(rs: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < rs.len() {
        out.push(rs[i]);
        i += 1;
    }
    out
}

impl Regs {
    pub fn of(ri: &RegInfo) -> Regs {
        Regs {
            allocatable: copy_regs(ri.alloc),
            args: copy_regs(ri.args),
            rets: copy_regs(ri.rets),
            s0: ri.s0,
            s1: ri.s1,
            sp: ri.sp,
            ctx: ri.ctx,
            reds: ri.reds,
            heap: ri.heap,
            cret: ri.cret,
            stack_slack: ri.stack_slack,
        }
    }
}

pub struct Mx {
    /// `mf.saved_csr_mask`, `mf.frame_size` and `low.ssa.blocks.len()` of the checked
    /// function (the inputs themselves are passed to every method that reads them, so the
    /// matcher state holds no borrow and extracts with Aeneas).
    pub csr_mask: u8,
    pub frame_size: u32,
    pub nblocks: usize,
    pub target: Target,
    pub ri: Regs,
    /// `mach::csr_regs(target)`, owned.
    pub csrs: Vec<u8>,
    pub locs: LocTable,
    pub lv: Liveness,
    pub label_at: Vec<u32>,
    pub covered: Vec<bool>,
    /// Constant word of each constant-defined value (`konst_ok` false otherwise).
    pub konst: Vec<u64>,
    pub konst_ok: Vec<bool>,
    /// Parameter of a block walked on from its only edge -> the edge argument it equals.
    pub alias: Vec<u32>,
    /// Blocks already matched (or being matched).
    pub walked: Vec<bool>,
    /// Labelled blocks walked from their only entry (`edge_to`), not from their contract.
    pub through: Vec<bool>,
    /// Edges of the function that lead to each block (one more for the entry block).
    pub entries: Vec<u32>,
    /// First `low.safepoints` index of each block.
    pub sp_base: Vec<u32>,
    /// (machine safepoint, LowerRt safepoint) of every call matched.
    pub sp_pairs: Vec<(u32, u32)>,
    /// Frame bytes usable for slots (below the callee-saved / link-register save area).
    pub slot_limit: i32,
    /// Number of frame slots (`slot_limit / 8`).
    pub nslots: usize,
    pub elided_reds_ok: bool,
    /// The function makes no non-tail BEAM call and its frame needs no stack probe.
    pub leaf_ok: bool,
    /// Work done (ops consumed, state copies, contract and root checks); bounded by `budget`.
    pub steps: u64,
    pub budget: u64,
    pub templates: u64,
    pub uses: [u32; super::table::FORM_COUNT],
    /// Optional groups left out, per side condition (`LeafFrame`, `ElidableEntryReds`).
    pub absent: [u32; 2],
    scratch: Vec<bool>,
    seen: Vec<bool>,
    root_slot: Vec<bool>,
    /// The certificate this walk produces (untrusted: `cert::check_func_cert` decides), by
    /// FullSsa row; the first row of each block; the walk order (for the rank).
    pub cert_rows: Vec<crate::mach_verify::cert::RowCert>,
    pub row_base: Vec<u32>,
    pub seq: u32,
    /// Where the moves consumed since the last other op began, and the state there (`None`:
    /// no such moves): the next rows start there.
    pub ovr_pc: usize,
    pub ovr_st: Option<AState>,
    /// Where the last label skipped or `Jmp` followed among those moves led, and the state there:
    /// the first row of a block entered by this edge starts there.
    pub hop_pc: usize,
    pub hop_st: Option<AState>,
    /// Where the code of an unlabelled block with several entries starts (`NONE`: not known yet).
    pub shared_at: Vec<u32>,
    /// Parameter count of every program function (a `MakeFun` row's `arity - n` argument).
    pub arities: Vec<u32>,
    /// `Switch` arms that continue into their block, still to be walked (from `next_arm` on).
    pub arms: Vec<Arm>,
    pub next_arm: usize,
}

/// A path that leaves a `Switch` into a block it alone enters: its cursor, and where the moves of its
/// edge began (`Mx::ovr_pc`, `Mx::ovr_st`).
#[derive(Debug, Clone)]
pub struct Arm {
    pub walk: Walk,
    pub ovr_pc: usize,
    pub ovr_st: Option<AState>,
}

/// Work allowed per op of the function (plus a constant): linear cost, fail closed beyond.
pub const WORK_PER_OP: u64 = 64;

/// Per-walk cursor.
#[derive(Debug, Clone)]
pub struct Walk {
    pub pc: usize,
    pub st: AState,
    pub b: u32,
    pub k: u32,
    pub hops: u32,
    /// Label returned by the last cold fragment that rejoins (`NONE` when none is open).
    pub rejoin: u32,
    pub join_state: Option<AState>,
    /// The walk ended (unconditional transfer or edge into a labelled block).
    pub done: bool,
    /// The path continues into this block, which no other edge enters.
    pub fall: u32,
    /// Follow `Jmp` to internal labels (off in rejoining cold fragments, whose final `Jmp`
    /// is the rejoin itself).
    pub follow: bool,
}

pub fn fail(why: &'static str, w: &Walk) -> Fail {
    Fail {
        why,
        pc: w.pc as u32,
        block: w.b,
        instr: w.k,
    }
}

fn fail_at(why: &'static str, pc: usize, b: u32, k: u32) -> Fail {
    Fail {
        why,
        pc: pc as u32,
        block: b,
        instr: k,
    }
}

fn slot_get(slots: &[Av], off: i32) -> Av {
    if off >= 0 && off % 8 == 0 && ((off / 8) as usize) < slots.len() {
        slots[(off / 8) as usize]
    } else {
        Av::Unknown
    }
}

fn slot_set(slots: &mut [Av], off: i32, v: Av) {
    if off >= 0 && off % 8 == 0 && ((off / 8) as usize) < slots.len() {
        slots[(off / 8) as usize] = v;
    }
}

fn contains_reg(rs: &[u8], r: u8) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < rs.len() {
        if rs[i] == r {
            found = true;
        }
        i += 1;
    }
    found
}

/// Packed `ApplyMfa` immediate of `mod:fun/arity` (`None` when not packable).
pub fn packed_mfa(module: u32, function: u32, arity: usize) -> Option<u64> {
    let m = encode_atom(module);
    let f = encode_atom(function);
    if m & TAG_IMMED2_MASK != TAG_ATOM || f & TAG_IMMED2_MASK != TAG_ATOM {
        return None;
    }
    let mid = m >> IMMED2_SHIFT;
    let fid = f >> IMMED2_SHIFT;
    let ar = arity as u64;
    if mid > 0xFFFF || fid > 0xFFFF || ar > 0xFFFF {
        return None;
    }
    Some(mid | (fid << 16) | (ar << 32))
}

/// Direct-BIF key of `mod:fun/arity` (the runtime's static call table).
pub fn direct_key(atoms: &[alloc::string::String], module: u32, function: u32, arity: usize) -> Option<u32> {
    use crate::abi_names::direct_bif;
    if module >= direct_bif::MODULE_LIMIT || arity > direct_bif::MAX_ARITY {
        return None;
    }
    if module as usize >= atoms.len() || function as usize >= atoms.len() {
        return None;
    }
    match direct_bif::lookup(&atoms[module as usize], &atoms[function as usize], arity) {
        Some(id) => Some(direct_bif::call_key(module, id)),
        None => None,
    }
}

/// BIFs the selector may expand inline at a tail call (outside F0: uncovered). Same table
/// as the selector's (`direct_bif::INLINE_BIFS`).
pub fn inline_bif(atoms: &[alloc::string::String], module: u32, function: u32, arity: usize) -> bool {
    if module as usize >= atoms.len() || function as usize >= atoms.len() {
        return true;
    }
    crate::abi_names::direct_bif::is_inline_bif(&atoms[module as usize], &atoms[function as usize], arity)
}

/// Word of a constant-defining instruction (`None`: not an F0 constant).
pub fn const_word(f: &SsaFunction, ins: &SsaInstr) -> Option<(ValId, u64)> {
    match ins {
        SsaInstr::ConstSmall { dst, val } => {
            let ty = f.val_types[dst.0 as usize];
            if ty == ValType::Term {
                match encode_small(*val) {
                    Some(w) => Some((*dst, w)),
                    None => None,
                }
            } else if ty == ValType::I64 {
                Some((*dst, *val as u64))
            } else {
                None
            }
        }
        SsaInstr::ConstAtom { dst, atom_id } => {
            if f.val_types[dst.0 as usize] == ValType::Term {
                Some((*dst, encode_atom(*atom_id)))
            } else {
                None
            }
        }
        SsaInstr::ConstNil { dst } => {
            if f.val_types[dst.0 as usize] == ValType::Term {
                Some((*dst, TERM_NIL))
            } else {
                None
            }
        }
        _ => None,
    }
}

impl Mx {
    pub fn new(
        low: &LowFunction,
        mf: &PhysMachFunction,
        target: Target,
        locs: LocTable,
        lv: Liveness,
    ) -> Mx {
        let ri = crate::mach::reg_info(target);
        let n = mf.saved_csr_mask.count_ones() as i32
            + match target {
                Target::LinuxX86_64 => 0,
                _ => 1,
            };
        let slot_limit = mf.frame_size as i32 - 8 * n;
        let nslots = if slot_limit > 0 { (slot_limit / 8) as usize } else { 0 };
        let mut mx = Mx {
            csr_mask: mf.saved_csr_mask,
            frame_size: mf.frame_size,
            nblocks: low.ssa.blocks.len(),
            target,
            ri: Regs::of(&ri),
            csrs: copy_regs(csr_regs(target)),
            locs,
            lv,
            label_at: Vec::new(),
            covered: Vec::new(),
            konst: Vec::new(),
            konst_ok: Vec::new(),
            alias: Vec::new(),
            walked: Vec::new(),
            through: Vec::new(),
            entries: Vec::new(),
            sp_base: Vec::new(),
            sp_pairs: Vec::new(),
            slot_limit,
            nslots,
            elided_reds_ok: false,
            leaf_ok: false,
            steps: 0,
            budget: WORK_PER_OP * (mf.ops.len() as u64) + 4096,
            templates: 0,
            uses: [0; super::table::FORM_COUNT],
            absent: [0; 2],
            scratch: Vec::new(),
            seen: Vec::new(),
            root_slot: Vec::new(),
            cert_rows: Vec::new(),
            row_base: Vec::new(),
            seq: 0,
            ovr_pc: 0,
            ovr_st: None,
            hop_pc: 0,
            hop_st: None,
            shared_at: Vec::new(),
            arities: Vec::new(),
            arms: Vec::new(),
            next_arm: 0,
        };
        mx.root_slot.resize(nslots, false);
        mx.covered.resize(mf.ops.len(), false);
        mx.walked.resize(low.ssa.blocks.len(), false);
        mx.through.resize(low.ssa.blocks.len(), false);
        mx.entries.resize(low.ssa.blocks.len(), 0);
        mx.shared_at.resize(low.ssa.blocks.len(), NONE);
        mx.konst.resize(low.ssa.val_types.len(), 0);
        mx.konst_ok.resize(low.ssa.val_types.len(), false);
        mx.alias.resize(low.ssa.val_types.len(), NONE);
        mx.scratch.resize(low.ssa.val_types.len(), false);
        mx.seen.resize(low.ssa.val_types.len(), false);
        let n = row_count(&low.ssa);
        mx.row_base = row_bases(&low.ssa);
        let blank = crate::mach_verify::cert::RowCert {
            op_at: NONE,
            ret_op_at: NONE,
            loc: Vec::new(),
            loc_across: Vec::new(),
            rank: 0,
        };
        mx.cert_rows.resize(n as usize, blank);
        mx
    }

    // -----------------------------------------------------------------------------------
    // The certificate (untrusted).
    // -----------------------------------------------------------------------------------

    /// Values live at row `k` of block `b` (ascending): the terminator's uses, a jump target's
    /// live-in values and parameters, less the destinations of the instructions from `k` on.
    fn live_at(&self, low: &LowFunction, b: usize, k: usize) -> Vec<ValId> {
        let f = &low.ssa;
        let mut uses = term_uses(&f.blocks[b].term);
        // Operands of the block's instructions from `k` on (`MakeFun`'s free variables, the list
        // of `ConsHead` / `ConsTail`, a comparison's; the other instructions of the table read none).
        let ins = &f.blocks[b].instrs;
        let mut j = k;
        while j < ins.len() {
            match &ins[j] {
                SsaInstr::MakeFun { free, .. } => {
                    let mut q = 0;
                    while q < free.len() {
                        uses.push(free[q]);
                        q += 1;
                    }
                }
                SsaInstr::ConsHead { list, .. } | SsaInstr::ConsTail { list, .. } => uses.push(*list),
                SsaInstr::Prim { args, .. } => push_vals(&mut uses, args),
                _ => {}
            }
            j += 1;
        }
        let uses = args_sorted(&uses);
        let t = jump_target(&f.blocks[b].term);
        let n = f.blocks.len();
        let at = target_or(t, n, b);
        let li = self.lv.live_in(at);
        let live = merge_live(uses, li, t < n);
        let live = self.switch_live(&f.blocks[b].term, n, live);
        not_defined_from(f, b, k, &live)
    }

    /// `live` joined with the live-in values of every target of a `Switch` or a `Branch`.
    fn switch_live(&self, t: &SsaTerm, n: usize, live: Vec<ValId>) -> Vec<ValId> {
        match t {
            SsaTerm::Switch { cases, default, .. } => {
                let mut out = live;
                let d = default.0 as usize;
                if d < n {
                    out = crate::lower_rt::union_sorted(&out, self.lv.live_in(d));
                }
                let mut j = 0;
                while j < cases.len() {
                    let c = cases[j].target.0 as usize;
                    if c < n {
                        out = crate::lower_rt::union_sorted(&out, self.lv.live_in(c));
                    }
                    j += 1;
                }
                out
            }
            SsaTerm::Branch { then_bb, else_bb, .. } => {
                let mut out = live;
                let y = then_bb.0 as usize;
                if y < n {
                    out = crate::lower_rt::union_sorted(&out, self.lv.live_in(y));
                }
                let z = else_bb.0 as usize;
                if z < n {
                    out = crate::lower_rt::union_sorted(&out, self.lv.live_in(z));
                }
                out
            }
            _ => live,
        }
    }

    /// Where the state keeps `v`: an immediate for a constant, else its home, a GPR, a slot.
    fn cert_loc(&self, st: &AState, v: ValId) -> Option<crate::mach_verify::cert::VLoc> {
        use crate::mach_verify::cert::VLoc;
        let c = self.canon(v.0) as usize;
        if self.konst_ok[c] {
            return Some(VLoc::Imm(self.konst[c]));
        }
        if self.konst_ok[v.0 as usize] {
            return Some(VLoc::Imm(self.konst[v.0 as usize]));
        }
        let mut found = self.home_loc(st, v.0 as usize, v);
        if found.is_none() {
            found = self.home_loc(st, c, v);
        }
        let mut r = 0;
        while r < 32 && found.is_none() {
            if self.holds(st.regs[r], v) {
                found = Some(VLoc::Reg(r as u8));
            }
            r += 1;
        }
        let mut s = 0;
        while st.framed && s < st.slots.len() && found.is_none() {
            if self.holds(st.slots[s], v) {
                found = Some(VLoc::Slot(8 * s as u32));
            }
            s += 1;
        }
        found
    }

    /// The home of value `h` (`self.locs[h]`) when it holds `v` in `st`.
    fn home_loc(&self, st: &AState, h: usize, v: ValId) -> Option<crate::mach_verify::cert::VLoc> {
        use crate::mach_verify::cert::VLoc;
        match self.locs[h] {
            Some(PhysLoc::Reg(r)) => {
                if self.holds(st.regs[r as usize & 63], v) {
                    Some(VLoc::Reg(r))
                } else {
                    None
                }
            }
            Some(PhysLoc::SpillSlot(o)) => {
                if st.framed && o >= 0 && self.holds(slot_get(&st.slots, o), v) {
                    Some(VLoc::Slot(o as u32))
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// Record row `k` of block `b` at the walk's cursor (`op_at`, `loc`, `rank`). The first row
    /// of a block entered by fall-through starts where its jump row started.
    fn record(&mut self, low: &LowFunction, mf: &PhysMachFunction, w: &Walk, b: usize, k: usize) {
        let i = self.row_base[b] as usize + k;
        if i >= self.cert_rows.len() || self.cert_rows[i].op_at != NONE {
            return;
        }
        // A row starts where the moves consumed since the last other op began: a template's
        // trailing moves belong to the next row with code (the row that reads them).
        let (mut pc, mut st) = match &self.ovr_st {
            Some(s0) => (self.ovr_pc, s0.clone()),
            None => (w.pc, w.st.clone()),
        };
        let live = self.live_at(low, b, k);
        // A row whose live values are not all at their homes where its moves begin (a
        // parameter passed in an x register is moved home from `ctx` / `x_extra` by the entry
        // moves) starts at the first point of the following moves where they all are.
        if !self.all_located(&st, &live) {
            let mut p = pc;
            let mut s = st.clone();
            let mut found = false;
            let mut going = true;
            while going && !found && p < mf.ops.len() {
                let moved = matches!(self.try_move(&mut s, &mf.ops[p]), Ok(true));
                if moved {
                    p += 1;
                    found = self.all_located(&s, &live);
                } else {
                    going = false;
                }
            }
            if found {
                pc = p;
                st = s;
            }
        }
        let mut loc = Vec::new();
        let mut j = 0;
        // The rows of constants right before the terminator have its code, so its locations too.
        let at_end = silent_from(&low.ssa.blocks[b].instrs, k);
        while j < live.len() {
            let read = if at_end {
                self.read_loc(mf, &low.ssa.blocks[b].term, &st, pc, live[j])
            } else {
                None
            };
            let found = match read {
                Some(l) => Some(l),
                None => self.cert_loc(&st, live[j]),
            };
            if let Some(l) = found {
                loc.push(crate::mach_verify::cert::LocEntry { id: live[j].0, loc: l });
            }
            j += 1;
        }
        self.cert_rows[i].op_at = pc as u32;
        self.cert_rows[i].loc = loc;
        self.cert_rows[i].rank = NONE - 1 - self.seq;
        self.seq += 1;
    }

    /// Where the code of the terminator `t` from `pc` reads `v` when it returns or passes it: a
    /// value can be in two places, and a path that goes on through a block's label reads any.
    fn read_loc(&self, mf: &PhysMachFunction, t: &SsaTerm, st: &AState, pc: usize, v: ValId) -> Option<crate::mach_verify::cert::VLoc> {
        use crate::mach_verify::cert::{arch_of, arg_src, moves_end, moves_src, Src, VLoc};
        let a = arch_of(self.target);
        let out = match t {
            SsaTerm::Return(vs) => {
                if vs.len() == 1 && vs[0].0 == v.0 {
                    Src::Reg(a.ret)
                } else {
                    Src::None
                }
            }
            SsaTerm::TailCallDirect { args, .. } => {
                let j = position(args, v);
                if j < args.len() {
                    arg_src(&a, j)
                } else {
                    Src::None
                }
            }
            _ => Src::None,
        };
        match moves_src(&a, &mf.ops, pc, moves_end(&mf.ops, pc), out) {
            Src::Reg(r) => {
                if r < 32 && self.holds(st.regs[r as usize & 63], v) {
                    Some(VLoc::Reg(r))
                } else {
                    None
                }
            }
            Src::Slot(o) => {
                if st.framed && o < 8 * st.slots.len() as u64 && self.holds(slot_get(&st.slots, o as i32), v) {
                    Some(VLoc::Slot(o as u32))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Every value of `live` is at its home in `st` (`cert_loc`).
    fn all_located(&self, st: &AState, live: &[ValId]) -> bool {
        let mut ok = true;
        let mut j = 0;
        while ok && j < live.len() {
            if self.cert_loc(st, live[j]).is_none() {
                ok = false;
            }
            j += 1;
        }
        ok
    }

    /// Labels (each bound at most once), constants, safepoint table offsets, elision fact.
    pub fn prepare(&mut self, low: &LowFunction, mf: &PhysMachFunction) -> Result<(), Fail> {
        let f = &low.ssa;
        let nl = mf.num_labels as usize;
        self.label_at.resize(nl, NONE);
        let mut i = 0;
        let mut bad = NONE;
        while i < mf.ops.len() {
            if let MachOp::Label(l) = mf.ops[i] {
                let l = l as usize;
                if l >= nl || self.label_at[l] != NONE {
                    bad = i as u32;
                } else {
                    self.label_at[l] = i as u32;
                }
            }
            i += 1;
        }
        if bad != NONE {
            return Err(fail_at("label out of range or bound twice", bad as usize, 0, 0));
        }
        let mut b = 0;
        while b < f.blocks.len() {
            let mut k = 0;
            while k < f.blocks[b].instrs.len() {
                if let Some((v, w)) = const_word(f, &f.blocks[b].instrs[k]) {
                    self.konst[v.0 as usize] = w;
                    self.konst_ok[v.0 as usize] = true;
                }
                k += 1;
            }
            b += 1;
        }
        count_entries(&mut self.entries, f);
        self.sp_base.resize(f.blocks.len() + 1, 0);
        let sps = &low.safepoints;
        let mut i = 0;
        while i < sps.len() {
            let blk = sps[i].block as usize;
            if blk < f.blocks.len() {
                self.sp_base[blk + 1] += 1;
            }
            i += 1;
        }
        let mut b = 0;
        while b < f.blocks.len() {
            self.sp_base[b + 1] += self.sp_base[b];
            b += 1;
        }
        self.elided_reds_ok = elidable_entry_reds(f);
        self.leaf_ok =
            self.frame_size <= LEAF_MAX_FRAME_NO_GROW && !has_beam_call(&mf.ops);
        Ok(())
    }

    // -----------------------------------------------------------------------------------
    // Abstract state.
    // -----------------------------------------------------------------------------------

    fn blank(&self) -> AState {
        let mut regs = [Av::Unknown; 64];
        regs[self.ri.ctx as usize & 63] = av_ctx();
        let mut i = 0;
        while i < self.csrs.len() {
            if self.csr_mask & (1u8 << i) == 0 {
                regs[self.csrs[i] as usize & 63] = Av::Csr(i as u8);
            }
            i += 1;
        }
        AState {
            regs,
            slots: Vec::new(),
            xregs: [Av::Unknown; CTX_X_REG_COUNT],
            xextra: Vec::new(),
            framed: false,
            flags: Flags::None,
        }
    }

    /// State at function entry: parameters in the BEAM argument registers.
    pub fn entry_state(&self, low: &LowFunction) -> AState {
        let f = &low.ssa;
        let mut st = self.blank();
        let mut i = 0;
        while i < self.csrs.len() {
            st.regs[self.csrs[i] as usize & 63] = Av::Csr(i as u8);
            i += 1;
        }
        let ps = &f.blocks[0].params;
        let mut i = 0;
        while i < ps.len() && i < CTX_X_MAX_ARGS {
            self.arg_set(&mut st, i, Av::Val(ps[i].0));
            i += 1;
        }
        st
    }

    /// Boxed-call argument `i` (`mach.rs` `arg_loc`): an argument register, then x register
    /// `i - nargs`.
    fn arg_get(&self, st: &AState, i: usize) -> Av {
        let n = self.ri.args.len();
        if i < n {
            st.regs[self.ri.args[i] as usize & 63]
        } else {
            x_get(st, i - n)
        }
    }

    fn arg_set(&self, st: &mut AState, i: usize, v: Av) {
        let n = self.ri.args.len();
        if i < n {
            st.regs[self.ri.args[i] as usize & 63] = v;
        } else {
            x_set(st, i - n, v);
        }
    }

    fn put_loc(&self, st: &mut AState, v: ValId) {
        match self.locs[v.0 as usize] {
            Some(PhysLoc::Reg(r)) => st.regs[r as usize & 63] = Av::Val(v.0),
            Some(PhysLoc::SpillSlot(o)) => slot_set(&mut st.slots, o, Av::Val(v.0)),

            None => {}
        }
    }

    fn get_loc(&self, st: &AState, v: ValId) -> Option<Av> {
        match self.locs[v.0 as usize] {
            Some(PhysLoc::Reg(r)) => Some(st.regs[r as usize & 63]),
            Some(PhysLoc::SpillSlot(o)) => {
                if st.framed {
                    Some(slot_get(&st.slots, o))
                } else {
                    Some(Av::Unknown)
                }
            }
            None => None,
        }
    }

    /// The block-entry contract `E(b)`.
    pub fn block_state(&self, low: &LowFunction, b: usize) -> AState {
        let f = &low.ssa;
        let mut st = self.blank();
        st.framed = self.frame_size != 0;
        if st.framed {
            st.slots.resize(self.nslots, Av::Unknown);
        }
        let li = self.lv.live_in(b);
        let mut i = 0;
        while i < li.len() {
            self.put_loc(&mut st, li[i]);
            i += 1;
        }
        let ps = &f.blocks[b].params;
        let mut i = 0;
        while i < ps.len() {
            self.put_loc(&mut st, ps[i]);
            i += 1;
        }
        st
    }

    /// Canonical name of `v`: the edge argument a single-entry block parameter equals
    /// (`alias` entries are stored canonical, so this is one step).
    pub fn canon(&self, v: u32) -> u32 {
        if self.alias[v as usize] != NONE {
            self.alias[v as usize]
        } else {
            v
        }
    }

    /// The machine word `a` represents SSA value `v`.
    pub fn holds(&self, a: Av, v: ValId) -> bool {
        let cv = self.canon(v.0);
        match a {
            Av::Val(y) => y == v.0 || self.canon(y) == cv,
            Av::Imm(c) => {
                (self.konst_ok[v.0 as usize] && self.konst[v.0 as usize] == c)
                    || (self.konst_ok[cv as usize] && self.konst[cv as usize] == c)
            }
            _ => false,
        }
    }

    fn csrs_intact(&self, st: &AState) -> bool {
        let mut ok = true;
        let mut i = 0;
        while i < self.csrs.len() {
            if self.csr_mask & (1u8 << i) == 0
                && st.regs[self.csrs[i] as usize & 63] != Av::Csr(i as u8)
            {
                ok = false;
            }
            i += 1;
        }
        ok
    }

    /// Registers a data move may write: allocatable, argument, return and `S0`/`S1` (never
    /// pinned, FP, encoder-reserved or unallocated ones such as AArch64 x16, x18, x29, x30),
    /// and never a callee-saved register outside `saved_csr_mask`. MachEv r4: only
    /// stack-map-listed CSRs are roots and every other CSR is bit-equal across collecting
    /// calls, so a function may not touch the caller's CSRs at all (a CSR word parked in a
    /// plain slot would go stale when the collector moves what the caller keeps there).
    fn movable(&self, r: u8) -> bool {
        let mut csr_ok = true;
        let mut i = 0;
        while i < self.csrs.len() {
            if self.csrs[i] == r && self.csr_mask & (1u8 << i) == 0 {
                csr_ok = false;
            }
            i += 1;
        }
        csr_ok
            && (contains_reg(&self.ri.allocatable, r)
                || contains_reg(&self.ri.args, r)
                || contains_reg(&self.ri.rets, r)
                || r == self.ri.s0
                || r == self.ri.s1)
    }

    /// `S0`/`S1` do not survive anything but data moves (encoder expansions of calls and
    /// branches may use them).
    fn drop_scratch(&self, st: &mut AState) {
        st.regs[self.ri.s0 as usize & 63] = av_unknown();
        st.regs[self.ri.s1 as usize & 63] = av_unknown();
    }

    fn slot_ok(&self, st: &AState, off: i32) -> bool {
        st.framed && off >= 0 && off % 8 == 0 && off + 8 <= self.slot_limit
    }

    fn xe_index(off: i32) -> Option<usize> {
        if off >= 0 && off % 8 == 0 && ((off / 8) as usize) < CTX_X_EXTRA_COUNT {
            Some((off / 8) as usize)
        } else {
            None
        }
    }

    fn xreg_index(off: i32) -> Option<usize> {
        let d = off - CTX_OFF_X_REGS;
        if d >= 0 && d % 8 == 0 && ((d / 8) as usize) < CTX_X_REG_COUNT {
            Some((d / 8) as usize)
        } else {
            None
        }
    }

    fn read_reg(&self, st: &AState, r: u8) -> Av {
        if r == self.ri.reds || r == self.ri.heap || r == self.ri.sp || r >= 64 {
            Av::Unknown
        } else {
            st.regs[r as usize]
        }
    }

    /// Execute one data move; `Ok(false)` when `op` is not a data move.
    fn try_move(&self, st: &mut AState, op: &MachOp) -> Result<bool, &'static str> {
        match *op {
            MachOp::MovRR { dst, src } => {
                if !self.movable(dst) {
                    return Err("move into a pinned or FP register");
                }
                st.regs[dst as usize] = self.read_reg(st, src);
                Ok(true)
            }
            MachOp::MovRI { dst, imm } => {
                if !self.movable(dst) {
                    return Err("move into a pinned or FP register");
                }
                st.regs[dst as usize] = Av::Imm(imm);
                Ok(true)
            }
            MachOp::LeaSym { dst, sym: SymRef::XEntry(fid) } => {
                if !self.movable(dst) {
                    return Err("move into a pinned or FP register");
                }
                st.regs[dst as usize] = Av::XEntry(fid);
                Ok(true)
            }
            MachOp::Load { dst, base, off } => {
                if !self.movable(dst) {
                    return Err("load into a pinned or FP register");
                }
                if base == self.ri.sp {
                    if !self.slot_ok(st, off) {
                        return Err("load outside the frame's slots");
                    }
                    st.regs[dst as usize] = slot_get(&st.slots, off);
                    Ok(true)
                } else if base == self.ri.ctx {
                    if off == CTX_OFF_X_EXTRA {
                        st.regs[dst as usize] = av_xptr();
                        return Ok(true);
                    }
                    match Self::xreg_index(off) {
                        Some(i) => {
                            st.regs[dst as usize] = st.xregs[i];
                            Ok(true)
                        }
                        None => Ok(false),
                    }
                } else if self.read_reg(st, base) == Av::XPtr {
                    match Self::xe_index(off) {
                        Some(i) => {
                            st.regs[dst as usize] = xe_get(st, i);
                            Ok(true)
                        }
                        None => Ok(false),
                    }
                } else {
                    Ok(false)
                }
            }
            MachOp::Store { src, base, off } => {
                let v = self.read_reg(st, src);
                if base == self.ri.sp {
                    if !self.slot_ok(st, off) {
                        return Err("store outside the frame's slots");
                    }
                    slot_set(&mut st.slots, off, v);
                    Ok(true)
                } else if base == self.ri.ctx {
                    match Self::xreg_index(off) {
                        Some(i) => {
                            st.xregs[i] = v;
                            Ok(true)
                        }
                        None => Ok(false),
                    }
                } else if self.read_reg(st, base) == Av::XPtr {
                    match Self::xe_index(off) {
                        Some(i) => {
                            xe_set(st, i, v);
                            Ok(true)
                        }
                        None => Ok(false),
                    }
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        }
    }

    /// Meet of two states (equal words survive).
    fn meet(&self, a: &AState, b: &AState) -> Option<AState> {
        if a.framed != b.framed {
            return None;
        }
        let mut out = a.clone();
        let mut r = 0;
        while r < 64 {
            if a.regs[r] != b.regs[r] {
                out.regs[r] = av_unknown();
            }
            r += 1;
        }
        let mut i = 0;
        while i < out.slots.len() {
            if i >= b.slots.len() || b.slots[i] != out.slots[i] {
                out.slots[i] = av_unknown();
            }
            i += 1;
        }
        let mut x = 0;
        while x < CTX_X_REG_COUNT {
            if a.xregs[x] != b.xregs[x] {
                out.xregs[x] = av_unknown();
            }
            x += 1;
        }
        let mut x = 0;
        while x < out.xextra.len() {
            if xe_get(b, x) != out.xextra[x] {
                out.xextra[x] = av_unknown();
            }
            x += 1;
        }
        out.flags = Flags::None;
        Some(out)
    }

    /// After a call: caller-saved registers are clobbered; a collection may move every
    /// object, so a `Term` value survives only in a root location of the call's map.
    fn clobber(&mut self, low: &LowFunction, mf: &PhysMachFunction, st: &mut AState, sp: u32, keep_x: bool, keep_args: bool) {
        let mut r = 0;
        while r < 64 {
            let keep = r == self.ri.ctx as usize
                || contains_reg(&self.csrs, r as u8)
                || (keep_args && contains_reg(&self.ri.args, r as u8));
            if !keep {
                st.regs[r] = av_unknown();
            }
            r += 1;
        }
        st.flags = Flags::None;
        if !keep_x {
            let mut x = 0;
            while x < CTX_X_REG_COUNT {
                st.xregs[x] = av_unknown();
                x += 1;
            }
            st.xextra = Vec::new();
        }
        if sp == NO_SAFEPOINT {
            return;
        }
        // Moved objects: Term values outside the map's roots are stale.
        let roots = &mf.safepoints[sp as usize].roots;
        self.mark_root_slots(roots, true);
        let mut i = 0;
        while i < st.slots.len() {
            let a = st.slots[i];
            if self.stale_slot(low, a, i) {
                st.slots[i] = av_unknown();
            }
            i += 1;
        }
        self.mark_root_slots(roots, false);
        self.steps += (st.slots.len() + roots.len()) as u64;
        let mut c = 0;
        while c < self.csrs.len() {
            let r = self.csrs[c] as usize & 63;
            let a = st.regs[r];
            if self.stale_csr(low, roots, a, c) {
                st.regs[r] = av_unknown();
            }
            c += 1;
        }
        // Belt and braces: an entry CSR word copied anywhere but its own register is not
        // known to survive a collection (it may be a caller's root the collector moves).
        let mut r = 0;
        while r < 64 {
            let a = st.regs[r];
            if csr_misplaced(&self.csrs, a, r) {
                st.regs[r] = av_unknown();
            }
            r += 1;
        }
        let mut i = 0;
        while i < st.slots.len() {
            let a = st.slots[i];
            if is_csr_word(a) {
                st.slots[i] = av_unknown();
            }
            i += 1;
        }
        let mut x = 0;
        while x < CTX_X_REG_COUNT {
            let a = st.xregs[x];
            if is_csr_word(a) {
                st.xregs[x] = av_unknown();
            }
            x += 1;
        }
        let mut x = 0;
        while x < st.xextra.len() {
            if is_csr_word(st.xextra[x]) {
                st.xextra[x] = av_unknown();
            }
            x += 1;
        }
    }

    /// A `Term` word in slot `i` that is not a root of the current map (stale after a GC).
    fn stale_slot(&self, low: &LowFunction, a: Av, i: usize) -> bool {
        let root = i < self.root_slot.len() && self.root_slot[i];
        self.is_term_val(low, a) && !root
    }

    /// A `Term` word in callee-saved register `c` that is not a root of the map.
    fn stale_csr(&self, low: &LowFunction, roots: &[crate::abi::StackMapRoot], a: Av, c: usize) -> bool {
        self.is_term_val(low, a) && !csr_is_root(roots, c as i16)
    }

    fn mark_root_slots(&mut self, roots: &[crate::abi::StackMapRoot], on: bool) {
        let n = self.root_slot.len();
        let mut r = 0;
        while r < roots.len() {
            let s = root_slot_index(roots[r], n);
            if s < n {
                self.root_slot[s] = on;
            }
            r += 1;
        }
    }

    fn is_term_val(&self, low: &LowFunction, a: Av) -> bool {
        let f = &low.ssa;
        match a {
            Av::Val(x) => f.val_types[x as usize] == ValType::Term,
            _ => false,
        }
    }

    // -----------------------------------------------------------------------------------
    // Safepoints.
    // -----------------------------------------------------------------------------------

    /// The call at `w.pc` with machine safepoint `sp` serves instruction `j` of block `b`:
    /// the LowerRt entry exists, lines agree, every live GC value is held by a root and every
    /// root holds a term word.
    fn safepoint(&mut self, low: &LowFunction, mf: &PhysMachFunction, w: &Walk, b: u32, j: u32, sp: u32) -> Result<(), Fail> {
        let f = &low.ssa;
        if sp == NO_SAFEPOINT || sp as usize >= mf.safepoints.len() {
            return Err(fail("call without a valid safepoint", w));
        }
        // LowerRt entries are sorted by (block, instr): binary search inside the block.
        let mut lo = self.sp_base[b as usize] as usize;
        let mut hi = self.sp_base[b as usize + 1] as usize;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if low.safepoints[mid].instr < j {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let end = self.sp_base[b as usize + 1] as usize;
        if lo >= end || low.safepoints[lo].instr != j {
            return Err(fail("call has a safepoint but its instruction has none", w));
        }
        let found = lo;
        let msp = &mf.safepoints[sp as usize];
        let lsp = &low.safepoints[found];
        if msp.line != lsp.line {
            return Err(fail("safepoint line does not match its instruction", w));
        }
        self.sp_pairs.push((sp, found as u32));
        self.steps += (lsp.roots.len() + 2 * msp.roots.len()) as u64;
        let st = &w.st;
        // Every root holds a term word; mark the (canonical) values the roots hold.
        let terms_ok = self.mark_roots(f, st, &msp.roots);
        // Every live GC value (not a constant) is held by a root.
        let held_ok = self.all_held(&lsp.roots);
        self.unmark_roots(st, &msp.roots);
        if !terms_ok {
            return Err(fail("GC root location does not hold a term", w));
        }
        if !held_ok {
            return Err(fail("live GC value without a root holding it at a safepoint", w));
        }
        Ok(())
    }

    /// Marks the value a safepoint root holds as seen; false when the root does not hold a
    /// term word.
    fn mark_root(&mut self, f: &SsaFunction, st: &AState, root: crate::abi::StackMapRoot) -> bool {
        if root.root_kind != GcRootKind::TaggedTerm {
            return false;
        }
        // The saved-CSR mask is no root of this frame: the collector reads the callers' CSR roots
        // in this frame's save slots through it (`MachEv.frameLoc`). It must be the function's
        // (`cert::csr_mask_roots_ok` checks it once per row).
        if root.loc_kind == GcLocKind::SavedCsrMask {
            return self.csr_mask != 0 && root.reg_or_slot == self.csr_mask as i16;
        }
        let h = self.root_word(st, root.loc_kind, root.reg_or_slot);
        match h {
            Av::Val(y) => {
                let c = self.canon(y) as usize;
                self.seen[c] = true;
                f.val_types[y as usize] == ValType::Term
            }
            Av::Imm(c) => c & 3 == 3,
            _ => false,
        }
    }

    fn mark_roots(&mut self, f: &SsaFunction, st: &AState, roots: &[crate::abi::StackMapRoot]) -> bool {
        let mut ok = true;
        let mut r = 0;
        while r < roots.len() {
            ok &= self.mark_root(f, st, roots[r]);
            r += 1;
        }
        ok
    }

    fn unmark_roots(&mut self, st: &AState, roots: &[crate::abi::StackMapRoot]) {
        let mut r = 0;
        while r < roots.len() {
            self.unmark_root(st, roots[r]);
            r += 1;
        }
    }

    fn all_held(&self, roots: &[(ValId, GcRootKind)]) -> bool {
        let mut ok = true;
        let mut i = 0;
        while i < roots.len() {
            let (x, kind) = roots[i];
            ok &= self.held(x, kind);
            i += 1;
        }
        ok
    }

    fn held(&self, x: ValId, kind: GcRootKind) -> bool {
        let cx = self.canon(x.0) as usize;
        kind == GcRootKind::TaggedTerm && (self.konst_ok[x.0 as usize] || self.konst_ok[cx] || self.seen[cx])
    }

    fn unmark_root(&mut self, st: &AState, root: crate::abi::StackMapRoot) {
        let h = self.root_word(st, root.loc_kind, root.reg_or_slot);
        match h {
            Av::Val(y) => {
                let c = self.canon(y) as usize;
                self.seen[c] = false;
            }
            _ => {}
        }
    }

    fn root_word(&self, st: &AState, kind: GcLocKind, at: i16) -> Av {
        match kind {
            GcLocKind::StackSlot => {
                if st.framed && self.slot_ok(st, at as i32) {
                    slot_get(&st.slots, at as i32)
                } else {
                    Av::Unknown
                }
            }
            GcLocKind::PhysReg => {
                if at >= 0 && (at as usize) < self.csrs.len() {
                    st.regs[self.csrs[at as usize] as usize & 63]
                } else {
                    Av::Unknown
                }
            }
            _ => Av::Unknown,
        }
    }

    /// Machine safepoint indices map onto the LowerRt entries of matched calls as a
    /// strictly increasing function (every machine safepoint is used).
    pub fn check_sp_pairs(&self, mf: &PhysMachFunction) -> Result<(), Fail> {
        let n = mf.safepoints.len();
        let mut low_of: Vec<u32> = Vec::new();
        low_of.resize(n, NONE);
        let mut i = 0;
        let mut ok = true;
        while i < self.sp_pairs.len() {
            let (j, l) = self.sp_pairs[i];
            let j = j as usize;
            if j >= n || (low_of[j] != NONE && low_of[j] != l) {
                ok = false;
            } else {
                low_of[j] = l;
            }
            i += 1;
        }
        if !ok {
            return Err(fail_at("safepoint index maps to two instructions", 0, 0, 0));
        }
        let mut j = 0;
        let mut prev = NONE;
        while j < n {
            let l = low_of[j];
            // Onto: every machine safepoint is the map of some matched call.
            if l == NONE || (prev != NONE && l <= prev) {
                ok = false;
            }
            if l != NONE {
                prev = l;
            }
            j += 1;
        }
        if !ok {
            return Err(fail_at("safepoint indices unused or out of LowerRt order", 0, 0, 0));
        }
        Ok(())
    }

    // -----------------------------------------------------------------------------------
    // Cursor.
    // -----------------------------------------------------------------------------------

    fn nb(&self) -> u32 {
        self.nblocks as u32
    }

    /// Skip internal labels and follow `Jmp` to internal labels (shared tails), except to
    /// the open rejoin label.
    fn settle(&mut self, mf: &PhysMachFunction, w: &mut Walk) -> Result<(), Fail> {
        let nb = self.nb();
        let mut going = true;
        let mut res = Ok(());
        while going {
            if w.pc >= mf.ops.len() {
                res = Err(fail("control falls off the end of the function", w));
                going = false;
            } else {
                match mf.ops[w.pc] {
                    MachOp::Label(l) if l >= nb && l != w.rejoin => {
                        // Another path may join here: scratch registers are not trusted.
                        self.covered[w.pc] = true;
                        self.steps += 1;
                        self.drop_scratch(&mut w.st);
                        w.pc += 1;
                    }
                    MachOp::Jmp { label } if w.follow && label >= nb && label != w.rejoin => {
                        self.covered[w.pc] = true;
                        if w.hops >= MAX_HOPS {
                            res = Err(fail("internal jump chain too long", w));
                            going = false;
                        } else if (label as usize) >= self.label_at.len()
                            || self.label_at[label as usize] == NONE
                        {
                            res = Err(fail("branch to an unbound label", w));
                            going = false;
                        } else {
                            self.barriers(mf, w.pc + 1);
                            w.hops += 1;
                            self.steps += 1;
                            self.drop_scratch(&mut w.st);
                            w.st.flags = Flags::None;
                            w.pc = self.label_at[label as usize] as usize;
                        }
                    }
                    _ => going = false,
                }
            }
        }
        res
    }

    /// The `Trap`s from `t` on, right after a `Jmp` the walk follows, are dead barriers of it.
    fn barriers(&mut self, mf: &PhysMachFunction, t: usize) {
        let mut t = t;
        while t < mf.ops.len() && mf.ops[t] == MachOp::Trap {
            self.covered[t] = true;
            t += 1;
        }
    }

    /// The next row starts at the cursor: no moves before it are pending.
    pub fn no_moves(&mut self) {
        self.ovr_st = None;
        self.hop_st = None;
    }

    /// Control came to the cursor through a label or a `Jmp`.
    fn hopped(&mut self, w: &Walk) {
        self.hop_pc = w.pc;
        self.hop_st = Some(w.st.clone());
    }

    /// Consume the op at the cursor.
    fn take(&mut self, mf: &PhysMachFunction, w: &mut Walk) -> MachOp {
        self.no_moves();
        self.covered[w.pc] = true;
        self.steps += 1;
        let op = mf.ops[w.pc].clone();
        w.pc += 1;
        op
    }

    // -----------------------------------------------------------------------------------
    // Templates.
    // -----------------------------------------------------------------------------------

    pub fn run_template(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], w: &mut Walk, form: Form, site: Site) -> Result<(), Fail> {
        if self.steps > self.budget {
            return Err(fail("work budget exceeded", w));
        }
        self.templates += 1;
        self.uses[form_index(form)] += 1;
        self.run_elems(low, mf, atoms, w, TABLE[form_index(form)].elems, site)
    }

    fn run_elems(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], w: &mut Walk, elems: &[super::table::Elem], site: Site) -> Result<(), Fail> {
        let ne = elems.len();
        let mut i = 0;
        let mut res: Result<(), Fail> = Ok(());
        // The open optional group: its side condition and whether it is present.
        let mut group: Option<Side> = None;
        let mut present = true;
        if w.done {
            i = ne;
        }
        // The loop stops by moving the index to the end (Aeneas: no `break`, no borrow
        // held in the loop condition).
        while i < ne {
            let (g, p, r) = self.run_elem(low, mf, atoms, w, elems[i], site, group, present);
            group = g;
            present = p;
            if let Err(e) = r {
                res = Err(e);
                i = ne;
            } else if w.done {
                i = ne;
            } else {
                i += 1;
            }
        }
        res
    }

    /// One template element (the body of `run_elems`' loop): the new open group, whether
    /// it is present, and the element's result.
    fn run_elem(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], w: &mut Walk, e: super::table::Elem, site: Site, group: Option<Side>, present: bool) -> (Option<Side>, bool, Result<(), Fail>) {
        match e.when {
            When::Always => (None, present, self.match_pat(low, mf, atoms, w, e.pat, site)),
            When::Framed => {
                if self.frame_size != 0 {
                    (None, present, self.match_pat(low, mf, atoms, w, e.pat, site))
                } else {
                    (None, present, Ok(()))
                }
            }
            When::Opt(side) => {
                if group != Some(side) {
                    match self.group_present(mf, w, e.pat, side, site) {
                        Ok(true) => (Some(side), true, self.match_pat(low, mf, atoms, w, e.pat, site)),
                        Ok(false) => (Some(side), false, Ok(())),
                        Err(x) => (Some(side), present, Err(x)),
                    }
                } else if present {
                    (group, present, self.match_pat(low, mf, atoms, w, e.pat, site))
                } else {
                    (group, present, Ok(()))
                }
            }
        }
    }

    /// An optional group is present iff the op at the cursor has the kind of its first
    /// pattern; it may be absent only under its side condition.
    fn group_present(&mut self, mf: &PhysMachFunction, w: &mut Walk, head: Pat, side: Side, site: Site) -> Result<bool, Fail> {
        self.settle(mf, w)?;
        if head_kind_matches(head, &mf.ops[w.pc]) {
            return Ok(true);
        }
        let allowed = match side {
            Side::LeafFrame => self.leaf_ok,
            Side::ElidableEntryReds => self.elided_reds_ok && site.b == 0 && site.k == 0,
        };
        if !allowed {
            return Err(fail("required template group missing", w));
        }
        let idx = match side {
            Side::LeafFrame => 0,
            Side::ElidableEntryReds => 1,
        };
        self.absent[idx] += 1;
        Ok(false)
    }

    fn match_pat(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], w: &mut Walk, p: Pat, site: Site) -> Result<(), Fail> {
        match p {
            Pat::Moves => self.moves(mf, w),
            Pat::Barrier => {
                let mut going = true;
                while going {
                    if w.pc < mf.ops.len() && mf.ops[w.pc] == MachOp::Trap {
                        self.covered[w.pc] = true;
                        w.pc += 1;
                    } else {
                        going = false;
                    }
                }
                w.done = true;
                Ok(())
            }
            Pat::Rejoin => {
                // The rejoin label must follow directly (no settling past it).
                if w.pc >= mf.ops.len() || w.rejoin == NONE {
                    return Err(fail("missing rejoin", w));
                }
                if mf.ops[w.pc] != MachOp::Label(w.rejoin) {
                    return Err(fail("cold fragment does not rejoin after its branch", w));
                }
                self.take(mf, w);
                let cold = match &w.join_state {
                    Some(s) => s.clone(),
                    None => return Err(fail("missing rejoin state", w)),
                };
                self.steps += (64 + cold.slots.len()) as u64;
                match self.meet(&w.st, &cold) {
                    Some(m) => w.st = m,
                    None => return Err(fail("cold fragment rejoins with a different frame", w)),
                }
                w.rejoin = NONE;
                w.join_state = None;
                Ok(())
            }
            Pat::Arms => self.switch_arms(low, mf, atoms, w, site),
            Pat::Edge => self.edge(low, mf, w, site),
            _ => {
                self.settle(mf, w)?;
                let at = w.pc;
                let op = mf.ops[at].clone();
                self.covered[at] = true;
                self.steps += 1;
                // A fixed op ends the run of moves before it: a later row starts after it (a call
                // inside a block, `MakeFun`, is followed by more rows of the same block).
                self.no_moves();
                // Flags live from one fixed op to the next only: every fixed op clobbers them
                // unless it sets them (`RedsSub`, `ProbeCmp`, `CmpCretZero`).
                let flags_in = w.st.flags;
                w.st.flags = Flags::None;
                // Table precondition: no F0 runtime row writes frame slots (`clobber`).
                if super::table::call_written_slots(p) != 0 {
                    return Err(fail("runtime row writes frame slots", w));
                }
                // Encoder expansions of fixed ops may use the scratch registers.
                self.drop_scratch(&mut w.st);
                let r = self.fixed(low, mf, atoms, w, p, &op, site, flags_in);
                w.pc = at + 1;
                r
            }
        }
    }

    fn moves(&mut self, mf: &PhysMachFunction, w: &mut Walk) -> Result<(), Fail> {
        let mut going = true;
        let mut res = Ok(());
        let mut any = false;
        while going {
            let at = w.pc;
            match self.settle(mf, w) {
                Err(e) => {
                    res = Err(e);
                    going = false;
                }
                Ok(()) => {
                    if w.pc != at {
                        self.hopped(w);
                    }
                    let op = mf.ops[w.pc].clone();
                    let before = w.st.clone();
                    match self.try_move(&mut w.st, &op) {
                        Ok(true) => {
                            if self.ovr_st.is_none() {
                                self.ovr_pc = w.pc;
                                self.ovr_st = Some(before);
                            }
                            self.covered[w.pc] = true;
                            self.steps += 1;
                            w.pc += 1;
                            any = true;
                        }
                        Ok(false) => going = false,
                        Err(why) => {
                            res = Err(fail(why, w));
                            going = false;
                        }
                    }
                }
            }
        }
        if any {
            w.st.flags = Flags::None;
        }
        res
    }

    /// One fixed op (the cursor stays on it while it is checked).
    fn fixed(
        &mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String],
        w: &mut Walk,
        p: Pat,
        op: &MachOp,
        site: Site,
        flags_in: Flags,
    ) -> Result<(), Fail> {
        let f = &low.ssa;
        let frame = self.frame_size;
        match (p, op) {
            (Pat::ProbeLea, MachOp::Lea { dst, base, off }) => {
                if *dst != self.ri.s0
                    || *base != self.ri.sp
                    || w.st.framed
                    || (*off as i64) > -((frame as i64) + (self.ri.stack_slack as i64))
                {
                    return Err(fail("stack probe does not cover the frame", w));
                }
                w.st.regs[self.ri.s0 as usize] = av_unknown();
                w.st.flags = Flags::None;
                Ok(())
            }
            (Pat::ProbeLimit, MachOp::Load { dst, base, off }) => {
                if *dst != self.ri.s1 || *base != self.ri.ctx || *off != CTX_OFF_STACK_LIMIT {
                    return Err(fail("stack probe without the stack limit", w));
                }
                w.st.regs[self.ri.s1 as usize] = av_unknown();
                Ok(())
            }
            (Pat::ProbeCmp, MachOp::CmpRR { a, b }) => {
                if *a != self.ri.s0 || *b != self.ri.s1 {
                    return Err(fail("stack probe without its comparison", w));
                }
                w.st.flags = Flags::Probe;
                Ok(())
            }
            (Pat::JccCold(c, cold), MachOp::Jcc { cond, label }) => {
                let want_flags = match cold {
                    Cold::Grow => Flags::Probe,
                    Cold::Yield => Flags::Reds,
                    Cold::Propagate => Flags::CretZero,
                };
                if *cond != c || flags_in != want_flags {
                    return Err(fail("conditional branch with a wrong condition", w));
                }
                let l = *label as usize;
                if l < f.blocks.len() || l >= self.label_at.len() || self.label_at[l] == NONE {
                    return Err(fail("cold branch to a block or unbound label", w));
                }
                let mut cw = Walk {
                    pc: self.label_at[l] as usize,
                    st: w.st.clone(),
                    b: w.b,
                    k: w.k,
                    hops: 0,
                    rejoin: NONE,
                    join_state: None,
                    done: false,
                    fall: NONE,
                    follow: cold == Cold::Propagate,
                };
                cw.st.flags = Flags::None;
                self.steps += (64 + cw.st.slots.len()) as u64;
                self.covered[cw.pc] = true;
                cw.pc += 1;
                if cold == Cold::Propagate {
                    // Taken: `CRET == 0`, the exception is recorded.
                    cw.st.regs[self.ri.cret as usize] = Av::Imm(0);
                }
                self.run_template(low, mf, atoms, &mut cw, cold_form(cold), site)?;
                w.st.flags = Flags::None;
                if cold != Cold::Propagate {
                    if cw.rejoin == NONE {
                        return Err(fail("cold fragment does not rejoin", w));
                    }
                    w.rejoin = cw.rejoin;
                    w.join_state = Some(cw.st);
                } else if !cw.done {
                    return Err(fail("propagation fragment does not return", w));
                }
                Ok(())
            }
            (Pat::GrowStack, MachOp::GrowStack { frame: g }) => {
                if *g < frame || w.st.framed {
                    return Err(fail("stack growth for a smaller frame", w));
                }
                self.clobber(low, mf, &mut w.st, NO_SAFEPOINT, true, true);
                Ok(())
            }
            (Pat::JmpRejoin, MachOp::Jmp { label }) => {
                if (*label as usize) < f.blocks.len() {
                    return Err(fail("cold fragment jumps to a block", w));
                }
                w.rejoin = *label;
                w.done = true;
                Ok(())
            }
            (Pat::FrameEnter, MachOp::FrameEnter { frame: g }) => {
                if *g != frame || w.st.framed {
                    return Err(fail("frame entry mismatch", w));
                }
                w.st.framed = true;
                w.st.slots = Vec::new();
                w.st.slots.resize(self.nslots, Av::Unknown);
                self.steps += self.nslots as u64;
                Ok(())
            }
            (Pat::FrameExit, MachOp::FrameExit { frame: g }) => {
                if *g != frame || !w.st.framed {
                    return Err(fail("frame exit mismatch", w));
                }
                w.st.framed = false;
                w.st.slots = Vec::new();
                let mut i = 0;
                while i < self.csrs.len() {
                    if self.csr_mask & (1u8 << i) != 0 {
                        w.st.regs[self.csrs[i] as usize & 63] = Av::Csr(i as u8);
                    }
                    i += 1;
                }
                Ok(())
            }
            (Pat::RedsSub, MachOp::AluRI { op: AluOp::Sub, dst, imm }) => {
                let cost = match f.blocks[site.b as usize].instrs[site.k as usize] {
                    SsaInstr::RedsCheck { cost } => cost,
                    _ => return Err(fail("reduction decrement for a non-RedsCheck", w)),
                };
                // `classify_instr` leaves `cost > 4095` uncovered (the selector clamps it).
                if cost > 4095 || *dst != self.ri.reds || *imm != cost as i32 {
                    return Err(fail("reduction decrement with a wrong amount", w));
                }
                w.st.flags = Flags::Reds;
                Ok(())
            }
            (Pat::CallRt(sym, sync), MachOp::CallRt { sym: s, safepoint }) => {
                if *s != sym {
                    return Err(fail("runtime call to the wrong helper", w));
                }
                self.call_frame_ok(w, false)?;
                self.sync(low, mf, atoms, w, sync, site, *safepoint)?;
                self.clobber(low, mf, &mut w.st, *safepoint, false, false);
                if sym == RtSym::Raise {
                    w.st.regs[self.ri.cret as usize] = av_unknown();
                }
                match sync {
                    // The row's result: the instruction's value (a fresh term, never failing).
                    Sync::Row(RtResult::Fresh) => match Self::make_fun_at(low, site) {
                        Some((dst, _, _)) => {
                            w.st.regs[self.ri.cret as usize] = Av::Val(dst.0);
                        }
                        None => return Err(fail("fresh-term row for a non-MakeFun instruction", w)),
                    },
                    // A resolved entry (or 0), tested by the template's `CmpCretZero`.
                    Sync::Row(RtResult::Resolver) => {
                        w.st.regs[self.ri.cret as usize] = av_res();
                    }
                    _ => {}
                }
                Ok(())
            }
            (Pat::CallThunk(t, sync), MachOp::CallFunc { func, safepoint }) => {
                let id = match t {
                    Thunk::CallBifDirect => NativeThunk::CallBifDirect.func_id(),
                    Thunk::ApplyMfaPacked => NativeThunk::ApplyMfaPacked.func_id(),
                };
                if *func != id {
                    return Err(fail("call to the wrong runtime thunk", w));
                }
                self.call_frame_ok(w, true)?;
                self.sync(low, mf, atoms, w, sync, site, *safepoint)?;
                // No X register is kept across a thunk. `ApplyMfaPacked` leaves the arguments
                // in place on the x-entry path, but on its BIF path it writes `X(0)` and
                // returns `beamc_xret`; the template reads no `X(i)` after the call either way
                // (the arguments were checked at the call; the target consumes them).
                self.clobber(low, mf, &mut w.st, *safepoint, false, false);
                let r = match t {
                    Thunk::CallBifDirect => self.ri.rets[0],
                    Thunk::ApplyMfaPacked => self.ri.cret,
                };
                w.st.regs[r as usize] = av_res();
                Ok(())
            }
            (Pat::CmpCretZero, MachOp::CmpRI { a, imm }) => {
                if *a != self.ri.cret || *imm != 0 || w.st.regs[self.ri.cret as usize] != Av::Res {
                    return Err(fail("result test on the wrong register", w));
                }
                w.st.flags = Flags::CretZero;
                Ok(())
            }
            (Pat::RetOperand, MachOp::Ret) => {
                let v = match &f.blocks[site.b as usize].term {
                    SsaTerm::Return(vs) => {
                        if vs.len() != 1 {
                            return Err(fail("multi-value return", w));
                        }
                        vs[0]
                    }
                    _ => return Err(fail("return for a non-return terminator", w)),
                };
                self.exit_ok(w)?;
                if !self.holds(w.st.regs[self.ri.rets[0] as usize], v) {
                    return Err(fail("returned value not in the return register", w));
                }
                Ok(())
            }
            (Pat::RetResult, MachOp::Ret) => {
                self.exit_ok(w)?;
                if w.st.regs[self.ri.rets[0] as usize] != Av::Res {
                    return Err(fail("call result not returned", w));
                }
                Ok(())
            }
            (Pat::RetNonValue, MachOp::Ret) => {
                self.exit_ok(w)?;
                if w.st.regs[self.ri.rets[0] as usize] != Av::Imm(TERM_THE_NON_VALUE) {
                    return Err(fail("exception propagated without THE_NON_VALUE", w));
                }
                Ok(())
            }
            (Pat::TailJmpFunc, MachOp::TailJmpFunc { func }) => {
                let (callee, args) = match &f.blocks[site.b as usize].term {
                    SsaTerm::TailCallDirect { callee, args } => (callee.0, args),
                    _ => return Err(fail("tail jump for a non-tail-call terminator", w)),
                };
                if *func != callee {
                    return Err(fail("tail jump to the wrong function", w));
                }
                self.exit_ok(w)?;
                if w.st.regs[self.ri.ctx as usize & 63] != Av::Ctx {
                    return Err(fail("tail jump without the ctx register", w));
                }
                if args.len() > CTX_X_MAX_ARGS {
                    return Err(fail("tail call arguments beyond the x registers", w));
                }
                if !self.args_at(&w.st, args) {
                    return Err(fail("tail call argument not in its register", w));
                }
                Ok(())
            }
            (Pat::LeaLit, MachOp::LeaSym { dst: d, sym: SymRef::Literal(n) }) => {
                // The form's `ConstLiteral { dst, lit }`: `d` holds `dst` (the literal's linked
                // address); which literals are admitted is the certificate's (`lit_row`).
                let (v, lit) = match &f.blocks[site.b as usize].instrs[site.k as usize] {
                    SsaInstr::ConstLiteral { dst, lit } => (dst.0, *lit),
                    _ => return Err(fail("literal address for another instruction", w)),
                };
                if lit != *n {
                    return Err(fail("address of another literal", w));
                }
                if !self.movable(*d) {
                    return Err(fail("literal address into a pinned or FP register", w));
                }
                w.st.regs[*d as usize] = Av::Val(v);
                Ok(())
            }
            (Pat::LoadCons, MachOp::Load { dst: d, base, off }) => {
                // The form's `ConsHead` / `ConsTail { dst, list }`: the cell word of the list
                // `base` holds, into `d`; that `list` is a cons is the source's (the instruction
                // is stuck otherwise).
                let (v, list, want) = match &f.blocks[site.b as usize].instrs[site.k as usize] {
                    SsaInstr::ConsHead { dst, list } => (dst.0, *list, -(crate::abi::TAG_PRIMARY_LIST as i32)),
                    SsaInstr::ConsTail { dst, list } => (dst.0, *list, 8 - (crate::abi::TAG_PRIMARY_LIST as i32)),
                    _ => return Err(fail("cons load for another instruction", w)),
                };
                if *off != want {
                    return Err(fail("cons load at another offset", w));
                }
                if !self.holds(w.st.regs[*base as usize & 63], list) {
                    return Err(fail("cons load from a register not holding the list", w));
                }
                if !self.movable(*d) {
                    return Err(fail("cons load into a pinned or FP register", w));
                }
                w.st.regs[*d as usize] = Av::Val(v);
                Ok(())
            }
            (Pat::TailJmpIndResult, MachOp::TailJmpInd { reg }) => {
                self.exit_ok(w)?;
                if *reg != self.ri.cret || w.st.regs[self.ri.cret as usize] != Av::Res {
                    return Err(fail("indirect tail jump to an unresolved target", w));
                }
                // No `X(i)` is read here: they were checked at the `ApplyMfaPacked` call, and
                // what the runtime row leaves in them is the row's contract.
                Ok(())
            }
            _ => Err(fail("op does not match the template", w)),
        }
    }

    /// Calls run inside the frame (x86-64 runtime helpers may run from a zero frame).
    fn call_frame_ok(&self, w: &Walk, thunk: bool) -> Result<(), Fail> {
        let need = self.frame_size != 0
            || thunk
            || self.target != Target::LinuxX86_64;
        if need && !(w.st.framed && self.frame_size != 0) {
            return Err(fail("call outside the frame", w));
        }
        Ok(())
    }

    /// Leaving the function: frame gone, unsaved callee-saved registers intact.
    fn exit_ok(&self, w: &Walk) -> Result<(), Fail> {
        if w.st.framed {
            return Err(fail("leaving the function inside the frame", w));
        }
        if !self.csrs_intact(&w.st) {
            return Err(fail("callee-saved register not preserved", w));
        }
        Ok(())
    }

    fn term_args(low: &LowFunction, b: u32) -> Option<&[ValId]> {
        match &low.ssa.blocks[b as usize].term {
            SsaTerm::TailCallBif { args, .. } => Some(args),
            _ => None,
        }
    }

    fn xargs_ok(&self, low: &LowFunction, w: &Walk, site: Site) -> Result<(), Fail> {
        let args = match Self::term_args(low, site.b) {
            Some(a) => a,
            None => return Err(fail("x-register arguments for a non-call", w)),
        };
        if args.len() > CTX_X_MAX_ARGS {
            return Err(fail("too many x-register arguments", w));
        }
        let mut i = 0;
        let mut ok = true;
        while i < args.len() {
            if !self.holds(x_get(&w.st, i), args[i]) {
                ok = false;
            }
            i += 1;
        }
        if !ok {
            return Err(fail("call argument not in its x register", w));
        }
        Ok(())
    }

    /// The `MakeFun` instruction of `site`: its value, callee and free variables.
    fn make_fun_at(low: &LowFunction, site: Site) -> Option<(ValId, u32, &[ValId])> {
        let ins = &low.ssa.blocks[site.b as usize].instrs;
        let k = site.k as usize;
        if k < ins.len() {
            match &ins[k] {
                SsaInstr::MakeFun { dst, callee, free } => Some((*dst, callee.0, free)),
                _ => None,
            }
        } else {
            None
        }
    }

    /// `X(i) ~ vs[i]` for every operand (at most the x register file).
    fn xvals_ok(&self, st: &AState, vs: &[ValId]) -> bool {
        let mut ok = vs.len() <= CTX_X_REG_COUNT;
        let mut i = 0;
        while ok && i < vs.len() {
            if !self.holds(st.xregs[i], vs[i]) {
                ok = false;
            }
            i += 1;
        }
        ok
    }

    /// A row call's machine arguments (`Sync::Row`): the shape's convention.
    fn row_sync(&mut self, low: &LowFunction, w: &Walk, shape: RtResult, site: Site, implicit_ctx_ok: bool) -> Result<(), Fail> {
        let f = &low.ssa;
        let st = &w.st;
        let a = &self.ri.args;
        if a.len() < 4 {
            return Err(fail("row call needs four argument registers", w));
        }
        if !implicit_ctx_ok && st.regs[a[0] as usize] != Av::Ctx {
            return Err(fail("runtime helper without its ctx argument", w));
        }
        match shape {
            RtResult::Fresh => {
                let (_, callee, free) = match Self::make_fun_at(low, site) {
                    Some(m) => m,
                    None => return Err(fail("fresh-term row for a non-MakeFun instruction", w)),
                };
                if callee as usize >= self.arities.len() {
                    return Err(fail("closure of an unknown function", w));
                }
                let arity = self.arities[callee as usize] as u64;
                let n = free.len() as u64;
                if n > arity
                    || st.regs[a[1] as usize] != Av::XEntry(callee)
                    || st.regs[a[2] as usize] != Av::Imm(arity - n)
                    || st.regs[a[3] as usize] != Av::Imm(n)
                {
                    return Err(fail("closure row arguments do not match", w));
                }
                if !self.xvals_ok(st, free) {
                    return Err(fail("free variable not in its x register", w));
                }
                Ok(())
            }
            RtResult::Resolver => {
                let (fun, args) = match &f.blocks[site.b as usize].term {
                    SsaTerm::TailCallFun { fun_val, args } => {
                        let s: &[ValId] = args;
                        (*fun_val, s)
                    }
                    _ => return Err(fail("fun resolver for a non-fun call", w)),
                };
                if !self.holds(st.regs[a[1] as usize], fun)
                    || st.regs[a[2] as usize] != Av::Imm(args.len() as u64)
                {
                    return Err(fail("fun resolver arguments do not match", w));
                }
                if !self.xvals_ok(st, args) {
                    return Err(fail("call argument not in its x register", w));
                }
                Ok(())
            }
            RtResult::Own => Err(fail("row with its own convention", w)),
            // The shared primitive thunk is a cut-route producer row (`segprod`); no linear
            // template calls it.
            RtResult::PrimDispatch => Err(fail("primitive dispatch row on the linear route", w)),
        }
    }

    /// The runtime contract's precondition at a call.
    fn sync(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], w: &Walk, s: Sync, site: Site, sp: u32) -> Result<(), Fail> {
        let f = &low.ssa;
        let st = &w.st;
        let ctx_ok = st.regs[self.ri.args[0] as usize] == Av::Ctx;
        let nk = f.blocks[site.b as usize].instrs.len() as u32;
        match s {
            Sync::Yield => {
                if !ctx_ok {
                    return Err(fail("runtime helper without its ctx argument", w));
                }
                self.safepoint(low, mf, w, site.b, site.k, sp)
            }
            Sync::Raise => {
                let (class, reason) = match &f.blocks[site.b as usize].term {
                    SsaTerm::Raise { class, reason } => (*class, *reason),
                    _ => return Err(fail("raise helper for a non-raise terminator", w)),
                };
                if !ctx_ok
                    || st.regs[self.ri.args[1] as usize] != Av::Imm(class)
                    || !self.holds(st.regs[self.ri.args[2] as usize], reason)
                {
                    return Err(fail("raise helper arguments do not match", w));
                }
                self.safepoint(low, mf, w, site.b, nk, sp)
            }
            Sync::BifDirect => {
                let (m, fu, args) = match &f.blocks[site.b as usize].term {
                    SsaTerm::TailCallBif {
                        mod_atom,
                        fun_atom,
                        args,
                    } => (*mod_atom, *fun_atom, args),
                    _ => return Err(fail("BIF call for a non-BIF terminator", w)),
                };
                let key = match direct_key(atoms, m, fu, args.len()) {
                    Some(k) => k,
                    None => return Err(fail("direct BIF call without a key", w)),
                };
                if self.target != Target::LinuxX86_64 && !ctx_ok {
                    return Err(fail("runtime helper without its ctx argument", w));
                }
                if st.regs[self.ri.args[1] as usize] != Av::Imm(key as u64) {
                    return Err(fail("direct BIF call with a wrong key", w));
                }
                if !self.args_in_regs(st, args, 2) {
                    return Err(fail("BIF argument not in its register", w));
                }
                self.safepoint(low, mf, w, site.b, nk, sp)
            }
            Sync::Row(shape) => {
                // Row calls go through native thunks, which take `ctx` from its pinned register
                // on every target (`rt_uses_implicit_ctx`): no `A(0)`.
                let implicit = true;
                self.row_sync(low, w, shape, site, implicit)?;
                let k = site.k;
                self.safepoint(low, mf, w, site.b, k, sp)
            }
            Sync::Mfa => {
                let (m, fu, n) = match &f.blocks[site.b as usize].term {
                    SsaTerm::TailCallBif {
                        mod_atom,
                        fun_atom,
                        args,
                    } => (*mod_atom, *fun_atom, args.len()),
                    _ => return Err(fail("apply for a non-BIF terminator", w)),
                };
                let packed = match packed_mfa(m, fu, n) {
                    Some(p) => p,
                    None => return Err(fail("apply without a packed MFA", w)),
                };
                if st.regs[self.ri.args[1] as usize] != Av::Imm(packed) {
                    return Err(fail("apply of the wrong MFA", w));
                }
                self.xargs_ok(low, w, site)?;
                self.safepoint(low, mf, w, site.b, nk, sp)
            }
        }
    }

    // -----------------------------------------------------------------------------------
    // Blocks and edges.
    // -----------------------------------------------------------------------------------

    /// `state` satisfies `E(c)` with `c`'s parameters bound to `args`.
    pub fn contract_holds(&mut self, low: &LowFunction, st: &AState, c: usize, args: &[ValId]) -> bool {
        let f = &low.ssa;
        let ps = &f.blocks[c].params;
        if ps.len() != args.len() || st.framed != (self.frame_size != 0) {
            return false;
        }
        let mut ok = self.csrs_intact(st);
        self.steps += (ps.len() + self.lv.live_in(c).len()) as u64;
        let mut i = 0;
        while i < ps.len() {
            self.scratch[ps[i].0 as usize] = true;
            match self.get_loc(st, ps[i]) {
                Some(a) => {
                    if !self.holds(a, args[i]) {
                        ok = false;
                    }
                }
                None => {}
            }
            i += 1;
        }
        let li = self.lv.live_in(c);
        let mut i = 0;
        while i < li.len() {
            if !self.scratch[li[i].0 as usize] {
                match self.get_loc(st, li[i]) {
                    Some(a) => {
                        if !self.holds(a, li[i]) {
                            ok = false;
                        }
                    }
                    None => ok = false,
                }
            }
            i += 1;
        }
        let mut i = 0;
        while i < ps.len() {
            self.scratch[ps[i].0 as usize] = false;
            i += 1;
        }
        ok
    }

    fn edge(&mut self, low: &LowFunction, mf: &PhysMachFunction, w: &mut Walk, site: Site) -> Result<(), Fail> {
        match &low.ssa.blocks[site.b as usize].term {
            SsaTerm::Jump { target, args } => self.edge_to(low, mf, w, target.0 as usize, args),
            SsaTerm::Switch { default, default_args, .. } => {
                self.edge_to(low, mf, w, default.0 as usize, default_args)
            }
            SsaTerm::Branch { else_bb, else_args, .. } => {
                self.edge_to(low, mf, w, else_bb.0 as usize, else_args)
            }
            _ => Err(fail("edge for a non-jump terminator", w)),
        }
    }

    /// The comparison chain of a `Switch` (`Pat::Arms`), case by case in source order.
    fn switch_arms(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], w: &mut Walk, site: Site) -> Result<(), Fail> {
        match &low.ssa.blocks[site.b as usize].term {
            SsaTerm::Switch { val, cases, .. } => {
                let key = self.compared_reg(mf, w, *val)?;
                let n = cases.len();
                let mut j = 0;
                let mut res: Result<(), Fail> = Ok(());
                while j < n {
                    let r = self.switch_case(low, mf, atoms, w, site, key, &cases[j]);
                    if let Err(e) = r {
                        res = Err(e);
                        j = n;
                    } else {
                        j += 1;
                    }
                }
                self.no_moves();
                res
            }
            SsaTerm::Branch { then_bb, then_args, .. } => {
                let (x, k) = match crate::mach_verify::cert::fused_compare(&low.ssa.blocks[site.b as usize]) {
                    Some((_, x, k)) => (x, k),
                    None => return Err(fail("branch on another condition than its block's last comparison", w)),
                };
                if !self.konst_ok[k.0 as usize] {
                    return Err(fail("comparison with a value that is not an immediate", w));
                }
                let word = self.konst[k.0 as usize];
                let key = self.compared_reg(mf, w, x)?;
                self.switch_arm(low, mf, atoms, w, site, key, word, then_bb.0 as usize, then_args)
            }
            _ => Err(fail("switch pattern for another terminator", w)),
        }
    }

    /// The register the comparison at the cursor reads, which holds `v` (the chain writes none).
    fn compared_reg(&mut self, mf: &PhysMachFunction, w: &mut Walk, v: ValId) -> Result<u8, Fail> {
        self.settle(mf, w)?;
        let key = match &mf.ops[w.pc] {
            MachOp::CmpRI { a, .. } => *a,
            _ => return Err(fail("switch without a comparison", w)),
        };
        if !self.holds(self.read_reg(&w.st, key), v) {
            return Err(fail("switch compares a register that is not its selector", w));
        }
        Ok(key)
    }

    fn switch_case(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], w: &mut Walk, site: Site, key: u8, case: &SwitchCase) -> Result<(), Fail> {
        let word = match crate::mach_verify::cert::switch_key_word(case.key) {
            Some(x) => x,
            None => return Err(fail("switch key outside the small integers", w)),
        };
        self.switch_arm(low, mf, atoms, w, site, key, word, case.target.0 as usize, &case.args)
    }

    /// One comparison of the chain, with `word`: the equal side is walked as the edge to `target`
    /// with `args`, `w` continues on the other.
    fn switch_arm(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], w: &mut Walk, site: Site, key: u8, word: u64, target: usize, args: &[ValId]) -> Result<(), Fail> {
        self.settle(mf, w)?;
        let cmp = self.take(mf, w);
        if !crate::mach_verify::cert::compares(&cmp, key, word) || w.pc >= mf.ops.len() {
            return Err(fail("switch comparison of another register or key", w));
        }
        let (cond, label) = match self.take(mf, w) {
            MachOp::Jcc { cond, label } => (cond, label),
            _ => return Err(fail("switch comparison without its branch", w)),
        };
        if (label as usize) >= self.label_at.len() || self.label_at[label as usize] == NONE {
            return Err(fail("branch to an unbound label", w));
        }
        let taken = self.label_at[label as usize] as usize;
        w.st.flags = Flags::None;
        let mut arm = w.clone();
        self.steps += w.st.slots.len() as u64;
        match cond {
            Cond::Eq => arm.pc = taken,
            Cond::Ne => w.pc = taken,
            _ => return Err(fail("switch branch on another condition", w)),
        }
        self.moves(mf, &mut arm)?;
        self.edge_to(low, mf, &mut arm, target, args)?;
        if arm.fall != NONE {
            self.arms.push(Arm { walk: arm, ovr_pc: self.ovr_pc, ovr_st: self.ovr_st.clone() });
        } else if !arm.done {
            self.match_pat(low, mf, atoms, &mut arm, Pat::Barrier, site)?;
        }
        self.no_moves();
        Ok(())
    }

    fn edge_to(&mut self, low: &LowFunction, mf: &PhysMachFunction, w: &mut Walk, target: usize, args: &[ValId]) -> Result<(), Fail> {
        let f = &low.ssa;
        if target >= f.blocks.len() {
            return Err(fail("jump to an unknown block", w));
        }
        self.settle(mf, w)?;
        let labelled = self.is_labelled(target);
        let jmp_to = jmp_label(&mf.ops[w.pc]) as usize == target;
        let label_here = bound_label(&mf.ops[w.pc]) as usize == target;
        // The block's only entry: the path goes on through its label with the state it has (the
        // selected code may read a value where the edge left it, not at its home).
        if labelled && (jmp_to || label_here) && !self.walked[target] && self.entries[target] == 1 {
            if jmp_to {
                self.take(mf, w);
                self.barriers(mf, w.pc);
                w.pc = self.label_at[target] as usize;
            }
            self.take(mf, w);
            self.through[target] = true;
            return self.enter(f, w, target, args);
        }
        if (jmp_to || label_here) && !self.contract_holds(low, &w.st, target, args) {
            return Err(fail("block-entry contract does not hold on an edge", w));
        }
        if jmp_to {
            // `Barrier` (next element) ends the path.
            self.take(mf, w);
            Ok(())
        } else if label_here {
            // Fall-through into a labelled block: matched from its label.
            w.done = true;
            Ok(())
        } else if labelled {
            Err(fail("jump target code not found", w))
        } else if self.entries[target] == 1 {
            // Unlabelled block entered by its only predecessor: the same path continues there. The
            // preceding `Moves` may already be the target's: its first row starts where the last
            // label or `Jmp` among them led, or with them.
            // A block without code that jumps to the block labelled here ends at that label.
            if passes_to(&f.blocks[target], &mf.ops[w.pc]) {
                self.start_past_label(low, mf, w);
            } else {
                self.follow_shared(mf, w);
            }
            if let Some(st) = self.hop_st.clone() {
                self.ovr_pc = self.hop_pc;
                self.ovr_st = Some(st);
            }
            self.enter(f, w, target, args)
        } else {
            self.join(low, mf, w, target, args)
        }
    }

    /// The rows of the block without code entered at the cursor, a block's label, start past that
    /// label: a branch to the label continues there. The labelled block's own rows, which start at
    /// the same op, must be recorded later (ranks decrease along rows without code).
    fn start_past_label(&mut self, low: &LowFunction, mf: &PhysMachFunction, w: &Walk) {
        let l = bound_label(&mf.ops[w.pc]) as usize;
        if l < low.ssa.blocks.len() && !self.walked[l] && self.ovr_st.is_none() && self.hop_st.is_none() {
            self.ovr_pc = w.pc + 1;
            self.ovr_st = Some(w.st.clone());
        }
    }

    /// The code of an unlabelled block can be that of another block (equal tails are merged): go
    /// to it through the other block's label.
    fn follow_shared(&mut self, mf: &PhysMachFunction, w: &mut Walk) {
        let l = jmp_label(&mf.ops[w.pc]);
        if (l as usize) < self.label_at.len() && self.label_at[l as usize] != NONE {
            self.covered[w.pc] = true;
            self.barriers(mf, w.pc + 1);
            w.pc = self.label_at[l as usize] as usize;
        }
        if bound_label(&mf.ops[w.pc]) != NONE && w.pc + 1 < mf.ops.len() {
            self.covered[w.pc] = true;
            w.pc += 1;
            self.hopped(w);
        }
    }

    /// An edge into the unlabelled block `target`, which has other entries: its code starts at the
    /// label the path came through, is the same for every entry, and is matched from the block's
    /// contract.
    fn join(&mut self, low: &LowFunction, mf: &PhysMachFunction, w: &mut Walk, target: usize, args: &[ValId]) -> Result<(), Fail> {
        self.follow_shared(mf, w);
        let (pc, st) = match &self.hop_st {
            Some(st) => (self.hop_pc, st.clone()),
            None => return Err(fail("jump target code not found", w)),
        };
        let known = self.shared_at[target];
        if known != NONE && known as usize != pc {
            return Err(fail("jump target code not found", w));
        }
        if !self.contract_holds(low, &st, target, args) {
            return Err(fail("block-entry contract does not hold on an edge", w));
        }
        if known == NONE {
            self.shared_at[target] = pc as u32;
            self.walked[target] = true;
            let mut walk = self.new_walk(pc, self.block_state(low, target), target as u32);
            walk.fall = target as u32;
            self.arms.push(Arm { walk, ovr_pc: pc, ovr_st: None });
        }
        w.done = true;
        Ok(())
    }

    /// The path goes on into block `target`, whose only entry is this edge: each parameter equals
    /// its argument.
    fn enter(&mut self, f: &SsaFunction, w: &mut Walk, target: usize, args: &[ValId]) -> Result<(), Fail> {
        self.walked[target] = true;
        if f.blocks[target].params.len() != args.len() {
            return Err(fail("jump argument count mismatch", w));
        }
        self.alias_params(&f.blocks[target].params, args);
        w.fall = target as u32;
        w.done = true;
        Ok(())
    }

    /// Match block `w.b`, the unlabelled blocks it falls into, and those its `Switch` arms continue into.
    pub fn walk_chain(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], funcs: &[LowFunction], mctx: &[u64], w: &mut Walk) -> Result<(), Fail> {
        let mut res = self.walk_fall(low, mf, atoms, funcs, mctx, w);
        let mut go = res.is_ok();
        while go && self.next_arm < self.arms.len() {
            let r = self.walk_arm(low, mf, atoms, funcs, mctx);
            if let Err(e) = r {
                res = Err(e);
                go = false;
            }
        }
        res
    }

    /// Match the blocks the next pending `Switch` arm continues into.
    fn walk_arm(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], funcs: &[LowFunction], mctx: &[u64]) -> Result<(), Fail> {
        let arm = self.arms[self.next_arm].clone();
        self.next_arm += 1;
        let mut w = arm.walk;
        self.no_moves();
        self.ovr_pc = arm.ovr_pc;
        self.ovr_st = arm.ovr_st;
        fall_into(&mut w);
        self.walk_fall(low, mf, atoms, funcs, mctx, &mut w)
    }

    /// Match block `w.b` and the unlabelled blocks it falls into.
    fn walk_fall(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], funcs: &[LowFunction], mctx: &[u64], w: &mut Walk) -> Result<(), Fail> {
        let mut res = self.walk_body(low, mf, atoms, funcs, mctx, w);
        let mut go = res.is_ok() & (w.fall != NONE);
        while go {
            fall_into(w);
            let r = self.walk_body(low, mf, atoms, funcs, mctx, w);
            if let Err(e) = r {
                res = Err(e);
                go = false;
            } else {
                go = w.fall != NONE;
            }
        }
        res
    }

    /// Match instruction `k` of block `b` at the cursor.
    fn walk_instr(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], w: &mut Walk, b: usize, k: usize) -> Result<(), Fail> {
        w.k = k as u32;
        self.record(low, mf, w, b, k);
        let form = match classify_instr(&low.ssa, &low.ssa.blocks[b].instrs[k]) {
            Some(fm) => fm,
            None => return Err(fail("instruction outside the table", w)),
        };
        self.run_template(low, mf, atoms, w, form, Site { form, b: b as u32, k: k as u32 })
    }

    /// Match block `w.b` from instruction 0 at the cursor.
    pub fn walk_body(&mut self, low: &LowFunction, mf: &PhysMachFunction, atoms: &[alloc::string::String], funcs: &[LowFunction], mctx: &[u64], w: &mut Walk) -> Result<(), Fail> {
        let b = w.b as usize;
        // A comparison fused with the block's `Branch` is matched with it, at the comparison's row;
        // the `Branch`'s own row has no code.
        let fused = crate::mach_verify::cert::fused_compare(&low.ssa.blocks[b]).is_some();
        let n = low.ssa.blocks[b].instrs.len() - fused as usize;
        let mut k = 0;
        let mut res: Result<(), Fail> = Ok(());
        while k < n {
            let r = self.walk_instr(low, mf, atoms, w, b, k);
            if let Err(e) = r {
                res = Err(e);
                k = n;
            } else {
                k += 1;
            }
        }
        res?;
        w.k = n as u32;
        self.record(low, mf, w, b, n);
        let f = &low.ssa;
        let form = match block_end_form(f, atoms, funcs, mctx, b, fused) {
            Some(fm) => fm,
            None => return Err(fail("terminator outside the table", w)),
        };
        let r = self.run_template(low, mf, atoms, 
            w,
            form,
            Site {
                form,
                b: b as u32,
                k: n as u32,
            },
        );
        r?;
        if !w.done {
            return Err(fail("terminator template did not end the path", w));
        }
        Ok(())
    }

    /// Each parameter of an unlabelled block equals its (canonical) edge argument.
    fn alias_params(&mut self, ps: &[ValId], args: &[ValId]) {
        let mut i = 0;
        while i < ps.len() && i < args.len() {
            let c = self.canon(args[i].0);
            self.alias[ps[i].0 as usize] = c;
            i += 1;
        }
    }

    /// Block `b` has a label in the final Mach.
    pub fn is_labelled(&self, b: usize) -> bool {
        b < self.label_at.len() && self.label_at[b] != NONE
    }

    /// `args[i]` is held in boxed-call argument `i` (`arg_get`), for every `i`.
    fn args_at(&self, st: &AState, args: &[ValId]) -> bool {
        let mut ok = true;
        let mut i = 0;
        while ok && i < args.len() {
            if !self.holds(self.arg_get(st, i), args[i]) {
                ok = false;
            }
            i += 1;
        }
        ok
    }

    /// `args[i]` is held in argument register `base + i`, for every `i`.
    fn args_in_regs(&self, st: &AState, args: &[ValId], base: usize) -> bool {
        let mut ok = base + args.len() <= self.ri.args.len();
        let mut i = 0;
        while ok && i < args.len() {
            let reg = self.ri.args[base + i] as usize & 63;
            let a = st.regs[reg];
            if !self.holds(a, args[i]) {
                ok = false;
            }
            i += 1;
        }
        ok
    }

    pub fn new_walk(&self, pc: usize, st: AState, b: u32) -> Walk {
        Walk {
            pc,
            st,
            b,
            k: 0,
            hops: 0,
            rejoin: NONE,
            join_state: None,
            done: false,
            fall: NONE,
            follow: true,
        }
    }

    /// Every op belongs to some matched template.
    pub fn all_covered(&self) -> Result<(), Fail> {
        let mut i = 0;
        let mut bad = NONE;
        while i < self.covered.len() {
            if !self.covered[i] && bad == NONE {
                bad = i as u32;
            }
            i += 1;
        }
        if bad != NONE {
            return Err(fail_at("op not covered by any template", bad as usize, 0, 0));
        }
        Ok(())
    }
}

/// The first certificate row of each block of `f` (a block has a row per instruction and one
/// for its terminator).
fn row_bases(f: &SsaFunction) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut n = 0u32;
    let mut b = 0;
    while b < f.blocks.len() {
        out.push(n);
        n += f.blocks[b].instrs.len() as u32 + 1;
        b += 1;
    }
    out
}

/// The number of certificate rows of `f`.
fn row_count(f: &SsaFunction) -> u32 {
    let mut n = 0u32;
    let mut b = 0;
    while b < f.blocks.len() {
        n += f.blocks[b].instrs.len() as u32 + 1;
        b += 1;
    }
    n
}

/// The values a terminator uses, ascending (a `Jump`'s edge arguments; not its target's
/// live-in values).
#[allow(clippy::vec_init_then_push)]
fn term_uses(t: &SsaTerm) -> Vec<ValId> {
    match t {
        SsaTerm::Jump { args, .. } => args_sorted(args),
        SsaTerm::Return(vs) => args_sorted(vs),
        SsaTerm::Raise { reason, .. } => {
            let mut one: Vec<ValId> = Vec::new();
            one.push(*reason);
            one
        }
        SsaTerm::TailCallBif { args, .. } => args_sorted(args),
        SsaTerm::TailCallDirect { args, .. } => args_sorted(args),
        // The condition is the block's last comparison's result, which has no location.
        SsaTerm::Branch { then_args, else_args, .. } => {
            let mut vs = then_args.clone();
            push_vals(&mut vs, else_args);
            args_sorted(&vs)
        }
        SsaTerm::TailCallFun { fun_val, args } => {
            let mut vs = args.clone();
            vs.push(*fun_val);
            args_sorted(&vs)
        }
        SsaTerm::Switch { val, cases, default_args, .. } => {
            let mut vs = default_args.clone();
            vs.push(*val);
            let mut j = 0;
            while j < cases.len() {
                push_vals(&mut vs, &cases[j].args);
                j += 1;
            }
            args_sorted(&vs)
        }
        _ => Vec::new(),
    }
}

/// Add to `out` how many edges of `f` lead to each block, the function's entry counted as one to
/// block 0.
fn count_entries(out: &mut [u32], f: &SsaFunction) {
    count_edge(out, 0);
    let mut i = 0;
    while i < f.blocks.len() {
        count_edges(out, &f.blocks[i].term);
        i += 1;
    }
}

fn count_edges(out: &mut [u32], t: &SsaTerm) {
    match t {
        SsaTerm::Jump { target, .. } => count_edge(out, target.0),
        SsaTerm::Branch { then_bb, else_bb, .. } => {
            count_edge(out, then_bb.0);
            count_edge(out, else_bb.0);
        }
        SsaTerm::Switch { cases, default, .. } => {
            count_edge(out, default.0);
            let mut j = 0;
            while j < cases.len() {
                count_edge(out, cases[j].target.0);
                j += 1;
            }
        }
        _ => {}
    }
}

fn count_edge(out: &mut [u32], b: u32) {
    let b = b as usize;
    if b < out.len() {
        out[b] = out[b].wrapping_add(1);
    }
}

/// The first position of `v` in `vs` (`vs.len()`: none).
fn position(vs: &[ValId], v: ValId) -> usize {
    let mut at = vs.len();
    let mut i = 0;
    while i < vs.len() {
        if at == vs.len() && vs[i].0 == v.0 {
            at = i;
        }
        i += 1;
    }
    at
}

fn push_vals(out: &mut Vec<ValId>, vs: &[ValId]) {
    let mut i = 0;
    while i < vs.len() {
        out.push(vs[i]);
        i += 1;
    }
}

/// `t` when it is a block of the `n` blocks, else `b`.
fn target_or(t: usize, n: usize, b: usize) -> usize {
    if t < n {
        t
    } else {
        b
    }
}

/// `uses` joined with the jump target's live-in values `li` (when the terminator jumps).
fn merge_live(uses: Vec<ValId>, li: &[ValId], jumps: bool) -> Vec<ValId> {
    if jumps {
        crate::lower_rt::union_sorted(&uses, li)
    } else {
        uses
    }
}

/// The values of `live` that no instruction of block `b` from `k` on defines.
fn not_defined_from(f: &SsaFunction, b: usize, k: usize, live: &[ValId]) -> Vec<ValId> {
    let instrs = &f.blocks[b].instrs;
    let mut out = Vec::new();
    let mut i = 0;
    while i < live.len() {
        let mut defined_later = false;
        let mut j = k;
        while j < instrs.len() {
            if let Some((d, _)) = const_word(f, &instrs[j]) {
                if d == live[i] {
                    defined_later = true;
                }
            }
            j += 1;
        }
        if !defined_later {
            out.push(live[i]);
        }
        i += 1;
    }
    out
}

/// The target block of a `Jump` (`usize::MAX` for any other terminator).
fn jump_target(t: &SsaTerm) -> usize {
    match t {
        SsaTerm::Jump { target, .. } => target.0 as usize,
        _ => usize::MAX,
    }
}

/// `vs` ascending, without repeats.
#[allow(clippy::vec_init_then_push)]
fn args_sorted(vs: &[ValId]) -> Vec<ValId> {
    let mut out: Vec<ValId> = Vec::new();
    let mut i = 0;
    while i < vs.len() {
        let mut one = Vec::new();
        one.push(vs[i]);
        out = crate::lower_rt::union_sorted(&out, &one);
        i += 1;
    }
    out
}

/// Slot index of a tagged stack-slot root (`n` when it is not one or is outside `0..n`).
fn root_slot_index(root: crate::abi::StackMapRoot, n: usize) -> usize {
    let o = root.reg_or_slot as i32;
    if root.loc_kind == GcLocKind::StackSlot
        && root.root_kind == GcRootKind::TaggedTerm
        && o >= 0
        && o % 8 == 0
        && ((o / 8) as usize) < n
    {
        (o / 8) as usize
    } else {
        n
    }
}

fn is_reg_root(root: crate::abi::StackMapRoot, idx: i16) -> bool {
    root.loc_kind == GcLocKind::PhysReg && root.root_kind == GcRootKind::TaggedTerm && root.reg_or_slot == idx
}

fn csr_is_root(roots: &[crate::abi::StackMapRoot], idx: i16) -> bool {
    let mut r = 0;
    let mut found = false;
    while r < roots.len() {
        if is_reg_root(roots[r], idx) {
            found = true;
        }
        r += 1;
    }
    found
}

/// `x_extra` word `i` (`Unknown` beyond the materialized prefix).
fn xe_get(st: &AState, i: usize) -> Av {
    if i < st.xextra.len() {
        st.xextra[i]
    } else {
        Av::Unknown
    }
}

fn xe_set(st: &mut AState, i: usize, v: Av) {
    if i < CTX_X_EXTRA_COUNT {
        if st.xextra.len() < CTX_X_EXTRA_COUNT {
            st.xextra.resize(CTX_X_EXTRA_COUNT, av_unknown());
        }
        st.xextra[i] = v;
    }
}

/// x register `j`: a `ctx` x register below 16, else `x_extra[j - 16]`.
fn x_get(st: &AState, j: usize) -> Av {
    if j < CTX_X_REG_COUNT {
        st.xregs[j]
    } else {
        xe_get(st, j - CTX_X_REG_COUNT)
    }
}

fn x_set(st: &mut AState, j: usize, v: Av) {
    if j < CTX_X_REG_COUNT {
        st.xregs[j] = v;
    } else {
        xe_set(st, j - CTX_X_REG_COUNT, v);
    }
}

/// The fieldless `Av` variants through a call: Aeneas (2026.11.30) translates an array element
/// store of one (`regs[r] = Av::Unknown`) as `Array.update a r ()`.
fn av_unknown() -> Av {
    Av::Unknown
}

fn av_ctx() -> Av {
    Av::Ctx
}

fn av_xptr() -> Av {
    Av::XPtr
}

fn av_res() -> Av {
    Av::Res
}

fn is_csr_word(a: Av) -> bool {
    match a {
        Av::Csr(_) => true,
        _ => false,
    }
}

/// An entry CSR word held anywhere but its own register `r`.
fn csr_misplaced(csrs: &[u8], a: Av, r: usize) -> bool {
    match a {
        Av::Csr(i) => (i as usize) >= csrs.len() || csrs[i as usize] as usize != r,
        _ => false,
    }
}

/// Label of a `Jmp` (`NONE` for any other op).
fn jmp_label(op: &MachOp) -> u32 {
    match op {
        MachOp::Jmp { label } => *label,
        _ => NONE,
    }
}

/// Block `blk` has no code of its own and jumps to the block whose label `op` binds or jumps to.
fn passes_to(blk: &SsaBlock, op: &MachOp) -> bool {
    match &blk.term {
        SsaTerm::Jump { target, .. } => {
            let here = (jmp_label(op) == target.0) | (bound_label(op) == target.0);
            here && silent_from(&blk.instrs, 0)
        }
        _ => false,
    }
}

/// The instructions from `k` on have no code: lines and constants (materialised at their uses).
fn silent_from(instrs: &[SsaInstr], k: usize) -> bool {
    let mut ok = true;
    let mut j = k;
    while j < instrs.len() {
        ok &= matches!(
            &instrs[j],
            SsaInstr::Line { .. }
                | SsaInstr::ConstSmall { .. }
                | SsaInstr::ConstAtom { .. }
                | SsaInstr::ConstNil { .. }
        );
        j += 1;
    }
    ok
}

/// Label bound by a `Label` op (`NONE` for any other op).
fn bound_label(op: &MachOp) -> u32 {
    match op {
        MachOp::Label(l) => *l,
        _ => NONE,
    }
}

/// Some op is a non-tail BEAM call (`CallInd`, or `CallFunc` to a non-thunk).
pub fn has_beam_call(ops: &[MachOp]) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < ops.len() {
        let op = ops[i].clone();
        match op {
            MachOp::CallInd { .. } => found = true,
            MachOp::CallFunc { func, .. } => {
                if !NativeThunk::is_reserved(func) {
                    found = true;
                }
            }
            _ => {}
        }
        i += 1;
    }
    found
}

/// The op has the kind of pattern `p` (decides whether an optional group is present).
fn head_kind_matches(p: Pat, op: &MachOp) -> bool {
    match (p, op) {
        (Pat::ProbeLea, MachOp::Lea { .. })
        | (Pat::ProbeLimit, MachOp::Load { .. })
        | (Pat::ProbeCmp, MachOp::CmpRR { .. })
        | (Pat::JccCold(..), MachOp::Jcc { .. })
        | (Pat::Rejoin, MachOp::Label(_))
        | (Pat::FrameEnter, MachOp::FrameEnter { .. })
        | (Pat::FrameExit, MachOp::FrameExit { .. })
        | (Pat::RedsSub, MachOp::AluRI { .. })
        | (Pat::CallRt(..), MachOp::CallRt { .. })
        | (Pat::CallThunk(..), MachOp::CallFunc { .. })
        | (Pat::CmpCretZero, MachOp::CmpRI { .. })
        | (Pat::GrowStack, MachOp::GrowStack { .. })
        | (Pat::JmpRejoin, MachOp::Jmp { .. })
        | (Pat::RetOperand, MachOp::Ret)
        | (Pat::RetResult, MachOp::Ret)
        | (Pat::RetNonValue, MachOp::Ret)
        | (Pat::TailJmpIndResult, MachOp::TailJmpInd { .. })
        | (Pat::LeaLit, MachOp::LeaSym { .. })
        | (Pat::TailJmpFunc, MachOp::TailJmpFunc { .. }) => true,
        _ => false,
    }
}

/// `RedsCheck { cost: 1 }` at (0, 0) of a call-free function whose control flow only moves
/// forward: it runs a bounded number of instructions, so dropping the entry decrement keeps
/// every CFG and call cycle charged (the selector's `can_elide_entry_reds`, F0 subset).
pub fn elidable_entry_reds(f: &SsaFunction) -> bool {
    if f.blocks.is_empty() || f.blocks[0].instrs.is_empty() {
        return false;
    }
    let mut ok = matches!(f.blocks[0].instrs[0], SsaInstr::RedsCheck { cost: 1 });
    let mut b = 0;
    while ok && b < f.blocks.len() {
        if !forward_straight_block(f, b) {
            ok = false;
        }
        b += 1;
    }
    ok
}

fn straight_instr(ins: &SsaInstr) -> bool {
    match ins {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::ConsHead { .. }
        | SsaInstr::ConsTail { .. }
        | SsaInstr::Line { .. }
        | SsaInstr::RedsCheck { .. } => true,
        _ => false,
    }
}

/// The first `n` of `instrs` are straight.
fn all_straight(instrs: &[SsaInstr], n: usize) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < n {
        ok &= straight_instr(&instrs[k]);
        k += 1;
    }
    ok
}

/// The number of instructions of block `b` that are matched one by one: all, or all but the last
/// when it is a comparison fused with the block's `Branch` (`fused_ok`).
fn plain_instrs(f: &SsaFunction, words: &[Option<u64>], b: usize) -> usize {
    let n = f.blocks[b].instrs.len();
    if fused_ok(f, words, b) {
        n - 1
    } else {
        n
    }
}

/// First of the first `n` instructions outside the table (`n` when none).
fn first_unclassified(f: &SsaFunction, instrs: &[SsaInstr], n: usize) -> usize {
    let mut bad = n;
    let mut k = 0;
    while k < n {
        let none = classify_instr(f, &instrs[k]).is_none();
        if none & (bad == n) {
            bad = k;
        }
        k += 1;
    }
    bad
}

/// Block `b` is call-free and leaves by a return, a raise, a forward jump, a forward switch or a
/// forward branch on its last comparison (in a function of the table that comparison is with an
/// immediate, so it calls nothing).
fn forward_straight_block(f: &SsaFunction, b: usize) -> bool {
    let fused = crate::mach_verify::cert::fused_compare(&f.blocks[b]).is_some();
    let ok = all_straight(&f.blocks[b].instrs, f.blocks[b].instrs.len() - fused as usize);
    let fwd = match &f.blocks[b].term {
        SsaTerm::Return(_) | SsaTerm::Raise { .. } => true,
        SsaTerm::Jump { target, .. } => (target.0 as usize) > b,
        SsaTerm::Switch { cases, default, .. } => switch_forward(cases, default.0 as usize, b),
        SsaTerm::Branch { then_bb, else_bb, .. } => {
            fused & (then_bb.0 as usize > b) & (else_bb.0 as usize > b)
        }
        _ => false,
    };
    ok && fwd
}

/// Every case and the default (block `d`) lead to blocks after `b`.
fn switch_forward(cases: &[SwitchCase], d: usize, b: usize) -> bool {
    let fwd = cases_forward(cases, b);
    fwd & (d > b)
}

/// Every case leads to a block after `b`.
fn cases_forward(cases: &[SwitchCase], b: usize) -> bool {
    let mut j = 0;
    let mut ok = true;
    while j < cases.len() {
        if cases[j].target.0 as usize <= b {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// The F0 form of an instruction (`None`: outside the table).
/// Continue the walk into the unlabelled block it falls into.
fn fall_into(w: &mut Walk) {
    w.b = w.fall;
    w.k = 0;
    w.fall = NONE;
    w.done = false;
}

pub fn classify_instr(f: &SsaFunction, ins: &SsaInstr) -> Option<Form> {
    match ins {
        SsaInstr::Line { .. } => Some(Form::Line),
        SsaInstr::RedsCheck { cost } => {
            if *cost <= 4095 {
                Some(Form::RedsCheck)
            } else {
                None
            }
        }
        SsaInstr::ConstSmall { .. } | SsaInstr::ConstAtom { .. } | SsaInstr::ConstNil { .. } => {
            match const_word(f, ins) {
                Some(_) => Some(Form::Const),
                None => None,
            }
        }
        SsaInstr::ConstLiteral { dst, .. } => {
            if f.val_types[dst.0 as usize] == ValType::Term {
                Some(Form::ConstLit)
            } else {
                None
            }
        }
        SsaInstr::ConsHead { dst, list } | SsaInstr::ConsTail { dst, list } => {
            if f.val_types[dst.0 as usize] == ValType::Term && f.val_types[list.0 as usize] == ValType::Term {
                Some(Form::ConsGet)
            } else {
                None
            }
        }
        SsaInstr::MakeFun { dst, free, .. } => {
            if f.val_types[dst.0 as usize] == ValType::Term
                && free.len() <= CTX_X_REG_COUNT
                && all_term(f, free)
                && row_call(RtSym::MakeFun) == Some(RtResult::Fresh)
            {
                Some(Form::MakeFun)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Every case's key is an immediate of `CmpRI`.
fn keys_fit(cases: &[SwitchCase]) -> bool {
    let mut ok = true;
    let mut j = 0;
    while ok && j < cases.len() {
        ok = key_fits(cases[j].key);
        j += 1;
    }
    ok
}

fn key_fits(key: SwitchKey) -> bool {
    match crate::mach_verify::cert::switch_key_word(key) {
        Some(w) => w as i32 as i64 as u64 == w,
        None => false,
    }
}

/// The word of every constant of `f`, by value (`const_word`).
pub fn const_words(f: &SsaFunction) -> Vec<Option<u64>> {
    let mut out: Vec<Option<u64>> = Vec::new();
    out.resize(f.val_types.len(), None);
    let mut b = 0;
    while b < f.blocks.len() {
        block_const_words(f, b, &mut out);
        b += 1;
    }
    out
}

fn block_const_words(f: &SsaFunction, b: usize, out: &mut [Option<u64>]) {
    let mut k = 0;
    while k < f.blocks[b].instrs.len() {
        if let Some((v, w)) = const_word(f, &f.blocks[b].instrs[k]) {
            out[v.0 as usize] = Some(w);
        }
        k += 1;
    }
}

/// Block `b` ends in a comparison and `Branch` that are one template (`Form::CmpBranch`): `=:=` of
/// a `Term` that is no constant with an immediate of `CmpRI`, the `Bool` result tested by the
/// `Branch`. A second use of the result needs no check here: every form that could read a `Bool`
/// (an edge's argument, another block's `Branch`) is outside the table.
pub fn fused_ok(f: &SsaFunction, words: &[Option<u64>], b: usize) -> bool {
    match crate::mach_verify::cert::fused_compare(&f.blocks[b]) {
        Some((c, x, k)) => {
            f.val_types[c.0 as usize] == ValType::Bool
                && f.val_types[x.0 as usize] == ValType::Term
                && f.val_types[k.0 as usize] == ValType::Term
                && words[x.0 as usize].is_none()
                && immediate_fits(words[k.0 as usize])
        }
        None => false,
    }
}

/// `w` is the word of an immediate term that `CmpRI` can name.
fn immediate_fits(w: Option<u64>) -> bool {
    match w {
        Some(w) => crate::mach_verify::cert::is_immediate(w) && w as i32 as i64 as u64 == w,
        None => false,
    }
}

/// The form that ends block `b`: its terminator's, or `CmpBranch` when `fused`.
fn block_end_form(
    f: &SsaFunction,
    atoms: &[alloc::string::String],
    funcs: &[LowFunction],
    mctx: &[u64],
    b: usize,
    fused: bool,
) -> Option<Form> {
    if fused {
        Some(Form::CmpBranch)
    } else {
        classify_term(f, atoms, funcs, mctx, &f.blocks[b].term)
    }
}

/// Every value is a `Term` or an `I64`, or the `Bool` result of a fused comparison.
pub fn value_types_ok(f: &SsaFunction, words: &[Option<u64>]) -> bool {
    let mut fused: Vec<bool> = Vec::new();
    fused.resize(f.val_types.len(), false);
    let mut b = 0;
    while b < f.blocks.len() {
        if fused_ok(f, words, b) {
            if let Some((c, _, _)) = crate::mach_verify::cert::fused_compare(&f.blocks[b]) {
                fused[c.0 as usize] = true;
            }
        }
        b += 1;
    }
    let mut v = 0;
    let mut ok = true;
    while v < f.val_types.len() {
        let t = f.val_types[v];
        if t != ValType::Term && t != ValType::I64 && !fused[v] {
            ok = false;
        }
        v += 1;
    }
    ok
}

fn all_term(f: &SsaFunction, vs: &[ValId]) -> bool {
    let mut i = 0;
    let mut ok = true;
    while i < vs.len() {
        if f.val_types[vs[i].0 as usize] != ValType::Term {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// The F0 form of a terminator (`None`: outside the table).
/// The entry block starts with `RedsCheck { cost > 0 }` (the selector's condition for compiling
/// a self tail call as a loop back to block 0).
pub fn entry_charged(f: &SsaFunction) -> bool {
    if f.blocks.is_empty() || f.blocks[0].instrs.is_empty() {
        false
    } else {
        match &f.blocks[0].instrs[0] {
            SsaInstr::RedsCheck { cost } => *cost > 0,
            _ => false,
        }
    }
}

/// The form of `TailCallDirect { callee, args }` in `f` (`None`: outside the table). The
/// selector's preconditions (`mach.rs`, `SsaTerm::TailCallDirect`) are checked here, so the
/// template sees only calls it compiled: arguments of the callee's parameter types (Term / I64
/// only), the same return types, no match-context parameter, at most `CTX_X_MAX_ARGS` arguments
/// (`mach.rs` `arg_loc`); and the callee is a boxed function.
pub fn classify_tail_direct(
    f: &SsaFunction,
    funcs: &[LowFunction],
    mctx: &[u64],
    callee: u32,
    args: &[ValId],
) -> Option<Form> {
    let ci = callee as usize;
    // A boxed callee: the lowering (`CoreToFullSsa.term`) makes it a `callDirect` to its entry
    // (same module) or a `callImport` of its export (another module, closed world), both of
    // which enter the callee's entry, which is what `TailJmpFunc` does. An unboxed worker is a
    // `callWorker` (argument representation checks): not this form.
    if ci >= funcs.len() || ci >= mctx.len() {
        None
    } else if mctx[ci] != 0 || !tail_callee_ok(f, &funcs[ci].ssa, args) {
        None
    } else if callee == f.id.0 && entry_charged(f) {
        // The selector compiles this self call as a loop back to block 0 (`Jmp 0`): no
        // template (no Lean row), so the function is uncovered.
        None
    } else if args.len() > CTX_X_MAX_ARGS {
        None
    } else {
        Some(Form::TailDirect)
    }
}

/// `cf` is a boxed function with `f`'s return types whose parameter types are those of `args`
/// (each `Term` or `I64`).
fn tail_callee_ok(f: &SsaFunction, cf: &SsaFunction, args: &[ValId]) -> bool {
    cf.conv == CallConv::Boxed
        && args.len() == cf.param_types.len()
        && same_types(&cf.ret_types, &f.ret_types)
        && all_term_or_i64(f, args)
        && arg_types_are(f, args, &cf.param_types)
}

fn same_types(a: &[ValType], b: &[ValType]) -> bool {
    let mut ok = a.len() == b.len();
    let mut i = 0;
    while ok && i < a.len() {
        if a[i] != b[i] {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// `args.len() == ts.len()` is the caller's: each argument's type is `ts[i]`.
fn arg_types_are(f: &SsaFunction, args: &[ValId], ts: &[ValType]) -> bool {
    let mut ok = args.len() <= ts.len();
    let mut i = 0;
    while ok && i < args.len() {
        if f.val_types[args[i].0 as usize] != ts[i] {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn all_term_or_i64(f: &SsaFunction, vs: &[ValId]) -> bool {
    let mut i = 0;
    let mut ok = true;
    while i < vs.len() {
        let t = f.val_types[vs[i].0 as usize];
        if t != ValType::Term && t != ValType::I64 {
            ok = false;
        }
        i += 1;
    }
    ok
}

pub fn classify_term(
    f: &SsaFunction,
    atoms: &[alloc::string::String],
    funcs: &[LowFunction],
    mctx: &[u64],
    t: &SsaTerm,
) -> Option<Form> {
    match t {
        SsaTerm::Return(vs) => {
            if vs.len() == 1 && all_term(f, vs) {
                Some(Form::Return)
            } else {
                None
            }
        }
        SsaTerm::TailCallBif {
            mod_atom,
            fun_atom,
            args,
        } => {
            let names_ok = (*mod_atom as usize) < atoms.len() && (*fun_atom as usize) < atoms.len();
            if !names_ok
                || !super::table::f0_builtin(
                    &atoms[*mod_atom as usize],
                    &atoms[*fun_atom as usize],
                    args.len(),
                )
                || !all_term(f, args)
            {
                // Only the whitelisted F0 builtins are in the fragment.
                None
            } else if direct_key(atoms, *mod_atom, *fun_atom, args.len()).is_some() {
                if inline_bif(atoms, *mod_atom, *fun_atom, args.len()) {
                    None
                } else {
                    Some(Form::TailBifDirect)
                }
            } else if args.len() <= CTX_X_REG_COUNT
                && packed_mfa(*mod_atom, *fun_atom, args.len()).is_some()
            {
                Some(Form::TailMfa)
            } else {
                None
            }
        }
        SsaTerm::Raise { reason, .. } => {
            if f.val_types[reason.0 as usize] == ValType::Term {
                Some(Form::Raise)
            } else {
                None
            }
        }
        SsaTerm::Jump { .. } => Some(Form::Jump),
        // `TupleArity` reads the tuple's header: outside the table until an `is_tuple` decision
        // before it is checked (E, `select_tuple_arity`).
        SsaTerm::Switch { val, kind: SwitchKind::Exact, cases, .. } => {
            if f.val_types[val.0 as usize] == ValType::Term && !cases.is_empty() && keys_fit(cases) {
                Some(Form::Switch)
            } else {
                None
            }
        }
        SsaTerm::TailCallFun { fun_val, args } => {
            if f.val_types[fun_val.0 as usize] == ValType::Term
                && args.len() <= CTX_X_REG_COUNT
                && all_term(f, args)
                && f.ret_types.len() == 1
                && f.ret_types[0] == ValType::Term
                && row_call(RtSym::ApplyFun) == Some(RtResult::Resolver)
            {
                Some(Form::TailFun)
            } else {
                None
            }
        }
        SsaTerm::TailCallDirect { callee, args } => {
            classify_tail_direct(f, funcs, mctx, callee.0, args)
        }
        _ => None,
    }
}

/// Uncovered reasons of a whole function (`None`: every form is in the table).
pub fn uncovered_reason(
    f: &SsaFunction,
    atoms: &[alloc::string::String],
    funcs: &[LowFunction],
    mctx: &[u64],
) -> Option<&'static str> {
    if f.blocks.is_empty() {
        return Some("no blocks");
    }
    if f.ret_types.len() != 1 || f.ret_types[0] != ValType::Term {
        return Some("non-Term or multi-value return type");
    }
    if f.blocks[0].params.len() > CTX_X_MAX_ARGS {
        return Some("parameters beyond the x registers");
    }
    let words = const_words(f);
    let mut b = 0;
    let mut bad = f.blocks.len();
    while b < f.blocks.len() {
        if bad == f.blocks.len() && !block_covered(f, &words, atoms, funcs, mctx, b) {
            bad = b;
        }
        b += 1;
    }
    if bad < f.blocks.len() {
        return block_uncovered(f, &words, atoms, funcs, mctx, bad);
    }
    if value_types_ok(f, &words) {
        None
    } else {
        Some("value type outside Term/I64")
    }
}

fn block_covered(
    f: &SsaFunction,
    words: &[Option<u64>],
    atoms: &[alloc::string::String],
    funcs: &[LowFunction],
    mctx: &[u64],
    b: usize,
) -> bool {
    let n = plain_instrs(f, words, b);
    let fused = n < f.blocks[b].instrs.len();
    first_unclassified(f, &f.blocks[b].instrs, n) == n
        && block_end_form(f, atoms, funcs, mctx, b, fused).is_some()
}

fn block_uncovered(
    f: &SsaFunction,
    words: &[Option<u64>],
    atoms: &[alloc::string::String],
    funcs: &[LowFunction],
    mctx: &[u64],
    b: usize,
) -> Option<&'static str> {
    let n = plain_instrs(f, words, b);
    let bad = first_unclassified(f, &f.blocks[b].instrs, n);
    if bad < n {
        Some(instr_name(&f.blocks[b].instrs[bad]))
    } else if classify_term(f, atoms, funcs, mctx, &f.blocks[b].term).is_none() {
        Some(term_name(&f.blocks[b].term))
    } else {
        None
    }
}

pub fn instr_name(ins: &SsaInstr) -> &'static str {
    match ins {
        SsaInstr::ConstSmall { .. } => "ConstSmall(non-F0 type)",
        SsaInstr::ConstAtom { .. } => "ConstAtom(non-Term)",
        SsaInstr::ConstNil { .. } => "ConstNil(non-Term)",
        SsaInstr::ConstFloatBits { .. } => "ConstFloatBits",
        SsaInstr::ConstLiteral { .. } => "ConstLiteral",
        SsaInstr::HeapCheck { .. } => "HeapCheck",
        SsaInstr::Add { .. } | SsaInstr::Sub { .. } => "Add/Sub",
        SsaInstr::Mul { .. } | SsaInstr::IntDiv { .. } | SsaInstr::IntRem { .. } => "Mul/Div",
        SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. } => "Cmp",
        SsaInstr::BoxI64 { .. } | SsaInstr::UnboxI64 { .. } => "Box/Unbox",
        SsaInstr::MakeTuple { .. } => "MakeTuple",
        SsaInstr::MakeCons { .. } => "MakeCons",
        SsaInstr::TupleGet { .. } => "TupleGet",
        SsaInstr::ConsHead { .. } | SsaInstr::ConsTail { .. } => "ConsHead/Tail",
        SsaInstr::CallDirect { .. } => "CallDirect",
        SsaInstr::CallBif { .. } => "CallBif",
        SsaInstr::CallApply { .. } | SsaInstr::CallFun { .. } => "CallApply/Fun",
        SsaInstr::Send { .. } => "Send",
        SsaInstr::RecvPeek { .. } | SsaInstr::RecvWait { .. } | SsaInstr::RecvRemove => "Recv",
        SsaInstr::MakeFun { .. } => "MakeFun",
        SsaInstr::Prim { .. } => "Prim",
        SsaInstr::RedsCheck { .. } => "RedsCheck(cost > 4095)",
        SsaInstr::Line { .. } => "marker",
    }
}

pub fn term_name(t: &SsaTerm) -> &'static str {
    match t {
        SsaTerm::Return(_) => "Return(multi/non-Term)",
        SsaTerm::Jump { .. } => "Jump",
        SsaTerm::Branch { .. } => "Branch",
        SsaTerm::Switch { kind: SwitchKind::TupleArity, .. } => "Switch(TupleArity)",
        SsaTerm::Switch { .. } => "Switch(non-Term, no case or wide key)",
        SsaTerm::TailCallDirect { .. } => "TailCallDirect",
        SsaTerm::TailCallApply { .. } | SsaTerm::TailCallFun { .. } => "TailCallApply/Fun",
        SsaTerm::TailCallBif { .. } => "TailCallBif(non-F0 builtin, inline or unpackable)",
        SsaTerm::Raise { .. } => "Raise(non-Term)",
        SsaTerm::Unreachable => "Unreachable",
    }
}

