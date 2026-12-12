//! The generic matcher: walks `table::TABLE` over the final `PhysMachFunction`.
//!
//! Every SSA block is matched once, from its label (or from the single fall-through edge
//! that enters an unlabelled block), starting from the block-entry contract `E(b)` (every
//! live-in value and parameter in its validated regalloc location, unsaved callee-saved
//! registers holding their entry words, `CTX` pinned). Each instruction selects one template
//! (`classify`), whose elements consume the ops at the cursor. Cold fragments are matched at
//! the `Jcc` that reaches them, from a copy of the state, and rejoin with a meet. Edges into
//! labelled blocks compare the state with `E(target)`; they never enumerate paths.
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

use super::table::{cold_form, form_index, Cold, Form, Pat, Side, Sync, Thunk, When, TABLE};
use crate::abi::{
    encode_atom, encode_small, GcLocKind, GcRootKind, CTX_OFF_STACK_LIMIT, CTX_OFF_X_REGS,
    CTX_X_REG_COUNT, IMMED2_SHIFT, TAG_ATOM, TAG_IMMED2_MASK, TERM_NIL, TERM_THE_NON_VALUE,
};
use crate::abi_names::native_thunk::{NativeThunk, LEAF_MAX_FRAME_NO_GROW};
use crate::lower_rt::{LowFunction, Liveness};
use crate::mach::{
    csr_regs, AluOp, LocTable, MachOp, PhysMachFunction, RegInfo, RtSym, NO_SAFEPOINT,
};
use crate::ssa::{CallConv, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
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
    /// Callee-saved register `i`'s word at function entry.
    Csr(u8),
    /// The result of the current template's call.
    Res,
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

pub struct Mx<'a> {
    pub low: &'a LowFunction,
    pub f: &'a SsaFunction,
    /// Every function of the program (callee signatures of `TailCallDirect`).
    pub funcs: &'a [LowFunction],
    /// Match-context parameter mask of every function.
    pub mctx: &'a [u64],
    pub mf: &'a PhysMachFunction,
    pub atoms: &'a [alloc::string::String],
    pub target: Target,
    pub ri: RegInfo,
    pub csrs: &'static [u8],
    pub locs: LocTable,
    pub lv: Liveness,
    pub label_at: Vec<u32>,
    pub covered: Vec<bool>,
    /// Constant word of each constant-defined value (`konst_ok` false otherwise).
    pub konst: Vec<u64>,
    pub konst_ok: Vec<bool>,
    /// Parameter of an unlabelled (single-entry) block -> the edge argument it equals.
    pub alias: Vec<u32>,
    /// Blocks already matched (or being matched).
    pub walked: Vec<bool>,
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
    /// The path continues into this unlabelled block (its only, fall-through entry).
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
    crate::abi_names::direct_bif::inline_index(&atoms[module as usize], &atoms[function as usize], arity)
        .is_some()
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

impl<'a> Mx<'a> {
    pub fn new(
        low: &'a LowFunction,
        funcs: &'a [LowFunction],
        mctx: &'a [u64],
        mf: &'a PhysMachFunction,
        atoms: &'a [alloc::string::String],
        target: Target,
        locs: LocTable,
        lv: Liveness,
    ) -> Mx<'a> {
        let ri = crate::mach::reg_info(target);
        let n = mf.saved_csr_mask.count_ones() as i32
            + match target {
                Target::LinuxX86_64 => 0,
                _ => 1,
            };
        let mut mx = Mx {
            low,
            f: &low.ssa,
            funcs,
            mctx,
            mf,
            atoms,
            target,
            ri,
            csrs: csr_regs(target),
            locs,
            lv,
            label_at: Vec::new(),
            covered: Vec::new(),
            konst: Vec::new(),
            konst_ok: Vec::new(),
            alias: Vec::new(),
            walked: Vec::new(),
            sp_base: Vec::new(),
            sp_pairs: Vec::new(),
            slot_limit: mf.frame_size as i32 - 8 * n,
            nslots: 0,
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
        };
        if mx.slot_limit > 0 {
            mx.nslots = (mx.slot_limit / 8) as usize;
        }
        mx.root_slot.resize(mx.nslots, false);
        mx.covered.resize(mf.ops.len(), false);
        mx.walked.resize(mx.f.blocks.len(), false);
        mx.konst.resize(mx.f.val_types.len(), 0);
        mx.konst_ok.resize(mx.f.val_types.len(), false);
        mx.alias.resize(mx.f.val_types.len(), NONE);
        mx.scratch.resize(mx.f.val_types.len(), false);
        mx.seen.resize(mx.f.val_types.len(), false);
        let mut n = 0u32;
        let mut b = 0;
        while b < mx.f.blocks.len() {
            mx.row_base.push(n);
            n += mx.f.blocks[b].instrs.len() as u32 + 1;
            b += 1;
        }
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
    fn live_at(&self, b: usize, k: usize) -> Vec<ValId> {
        let blk = &self.f.blocks[b];
        let mut live: Vec<ValId> = Vec::new();
        match &blk.term {
            SsaTerm::Jump { target, args } => {
                live = crate::lower_rt::union_sorted(&live, args_sorted(args).as_slice());
                let t = target.0 as usize;
                if t < self.f.blocks.len() {
                    live = crate::lower_rt::union_sorted(&live, self.lv.live_in(t));
                }
            }
            SsaTerm::Return(vs) => live = args_sorted(vs),
            SsaTerm::Raise { reason, .. } => live.push(*reason),
            SsaTerm::TailCallBif { args, .. } | SsaTerm::TailCallDirect { args, .. } => {
                live = args_sorted(args)
            }
            _ => {}
        }
        let mut out = Vec::new();
        let mut i = 0;
        while i < live.len() {
            let mut defined_later = false;
            let mut j = k;
            while j < blk.instrs.len() {
                if let Some((d, _)) = const_word(self.f, &blk.instrs[j]) {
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
        let mut found: Option<VLoc> = None;
        let homes = [self.locs[v.0 as usize], self.locs[c]];
        let mut h = 0;
        while h < 2 && found.is_none() {
            match homes[h] {
                Some(PhysLoc::Reg(r)) => {
                    if self.holds(st.regs[r as usize & 63], v) {
                        found = Some(VLoc::Reg(r));
                    }
                }
                Some(PhysLoc::SpillSlot(o)) => {
                    if st.framed && o >= 0 && self.holds(slot_get(&st.slots, o), v) {
                        found = Some(VLoc::Slot(o as u32));
                    }
                }
                None => {}
            }
            h += 1;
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

    /// Record row `k` of block `b` at the walk's cursor (`op_at`, `loc`, `rank`). The first row
    /// of a block entered by fall-through starts where its jump row started.
    fn record(&mut self, w: &Walk, b: usize, k: usize) {
        let i = self.row_base[b] as usize + k;
        if i >= self.cert_rows.len() || self.cert_rows[i].op_at != NONE {
            return;
        }
        // A row starts where the moves consumed since the last other op began: a template's
        // trailing moves belong to the next row with code (the row that reads them).
        let (pc, st) = match &self.ovr_st {
            Some(s0) => (self.ovr_pc, s0.clone()),
            None => (w.pc, w.st.clone()),
        };
        let live = self.live_at(b, k);
        let mut loc = Vec::new();
        let mut j = 0;
        while j < live.len() {
            if let Some(l) = self.cert_loc(&st, live[j]) {
                loc.push(crate::mach_verify::cert::LocEntry { id: live[j].0, loc: l });
            }
            j += 1;
        }
        self.cert_rows[i].op_at = pc as u32;
        self.cert_rows[i].loc = loc;
        self.cert_rows[i].rank = NONE - 1 - self.seq;
        self.seq += 1;
    }

    /// Labels (each bound at most once), constants, safepoint table offsets, elision fact.
    pub fn prepare(&mut self) -> Result<(), Fail> {
        let nl = self.mf.num_labels as usize;
        self.label_at.resize(nl, NONE);
        let mut i = 0;
        let mut bad = NONE;
        while i < self.mf.ops.len() {
            if let MachOp::Label(l) = self.mf.ops[i] {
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
        let f = self.f;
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
        self.sp_base.resize(f.blocks.len() + 1, 0);
        let sps = &self.low.safepoints;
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
            self.mf.frame_size <= LEAF_MAX_FRAME_NO_GROW && !has_beam_call(&self.mf.ops);
        Ok(())
    }

    // -----------------------------------------------------------------------------------
    // Abstract state.
    // -----------------------------------------------------------------------------------

    fn blank(&self) -> AState {
        let mut regs = [Av::Unknown; 64];
        regs[self.ri.ctx as usize & 63] = Av::Ctx;
        let mut i = 0;
        while i < self.csrs.len() {
            if self.mf.saved_csr_mask & (1u8 << i) == 0 {
                regs[self.csrs[i] as usize & 63] = Av::Csr(i as u8);
            }
            i += 1;
        }
        AState {
            regs,
            slots: Vec::new(),
            xregs: [Av::Unknown; CTX_X_REG_COUNT],
            framed: false,
            flags: Flags::None,
        }
    }

    /// State at function entry: parameters in the BEAM argument registers.
    pub fn entry_state(&self) -> AState {
        let mut st = self.blank();
        let mut i = 0;
        while i < self.csrs.len() {
            st.regs[self.csrs[i] as usize & 63] = Av::Csr(i as u8);
            i += 1;
        }
        let ps = &self.f.blocks[0].params;
        let mut i = 0;
        while i < ps.len() && i < self.ri.args.len() {
            st.regs[self.ri.args[i] as usize & 63] = Av::Val(ps[i].0);
            i += 1;
        }
        st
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
    pub fn block_state(&self, b: usize) -> AState {
        let mut st = self.blank();
        st.framed = self.mf.frame_size != 0;
        if st.framed {
            st.slots.resize(self.nslots, Av::Unknown);
        }
        let li = self.lv.live_in(b);
        let mut i = 0;
        while i < li.len() {
            self.put_loc(&mut st, li[i]);
            i += 1;
        }
        let ps = &self.f.blocks[b].params;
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
            if self.mf.saved_csr_mask & (1u8 << i) == 0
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
            if self.csrs[i] == r && self.mf.saved_csr_mask & (1u8 << i) == 0 {
                csr_ok = false;
            }
            i += 1;
        }
        csr_ok
            && (contains_reg(self.ri.alloc, r)
                || contains_reg(self.ri.args, r)
                || contains_reg(self.ri.rets, r)
                || r == self.ri.s0
                || r == self.ri.s1)
    }

    /// `S0`/`S1` do not survive anything but data moves (encoder expansions of calls and
    /// branches may use them).
    fn drop_scratch(&self, st: &mut AState) {
        st.regs[self.ri.s0 as usize & 63] = Av::Unknown;
        st.regs[self.ri.s1 as usize & 63] = Av::Unknown;
    }

    fn slot_ok(&self, st: &AState, off: i32) -> bool {
        st.framed && off >= 0 && off % 8 == 0 && off + 8 <= self.slot_limit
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
                    match Self::xreg_index(off) {
                        Some(i) => {
                            st.regs[dst as usize] = st.xregs[i];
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
                out.regs[r] = Av::Unknown;
            }
            r += 1;
        }
        let mut i = 0;
        while i < out.slots.len() {
            if i >= b.slots.len() || b.slots[i] != out.slots[i] {
                out.slots[i] = Av::Unknown;
            }
            i += 1;
        }
        let mut x = 0;
        while x < CTX_X_REG_COUNT {
            if a.xregs[x] != b.xregs[x] {
                out.xregs[x] = Av::Unknown;
            }
            x += 1;
        }
        out.flags = Flags::None;
        Some(out)
    }

    /// After a call: caller-saved registers are clobbered; a collection may move every
    /// object, so a `Term` value survives only in a root location of the call's map.
    fn clobber(&mut self, st: &mut AState, sp: u32, keep_x: bool, keep_args: bool) {
        let mut r = 0;
        while r < 64 {
            let keep = r == self.ri.ctx as usize
                || contains_reg(self.csrs, r as u8)
                || (keep_args && contains_reg(self.ri.args, r as u8));
            if !keep {
                st.regs[r] = Av::Unknown;
            }
            r += 1;
        }
        st.flags = Flags::None;
        if !keep_x {
            let mut x = 0;
            while x < CTX_X_REG_COUNT {
                st.xregs[x] = Av::Unknown;
                x += 1;
            }
        }
        if sp == NO_SAFEPOINT {
            return;
        }
        // Moved objects: Term values outside the map's roots are stale.
        let mf: &'a PhysMachFunction = self.mf;
        let roots = &mf.safepoints[sp as usize].roots;
        self.mark_root_slots(roots, true);
        let mut i = 0;
        while i < st.slots.len() {
            let root = i < self.root_slot.len() && self.root_slot[i];
            if self.is_term_val(st.slots[i]) && !root {
                st.slots[i] = Av::Unknown;
            }
            i += 1;
        }
        self.mark_root_slots(roots, false);
        self.steps += (st.slots.len() + roots.len()) as u64;
        let mut c = 0;
        while c < self.csrs.len() {
            let r = self.csrs[c] as usize & 63;
            if self.is_term_val(st.regs[r]) && !csr_is_root(roots, c as i16) {
                st.regs[r] = Av::Unknown;
            }
            c += 1;
        }
        // Belt and braces: an entry CSR word copied anywhere but its own register is not
        // known to survive a collection (it may be a caller's root the collector moves).
        let mut r = 0;
        while r < 64 {
            if let Av::Csr(i) = st.regs[r] {
                if (i as usize) >= self.csrs.len() || self.csrs[i as usize] as usize != r {
                    st.regs[r] = Av::Unknown;
                }
            }
            r += 1;
        }
        let mut i = 0;
        while i < st.slots.len() {
            if let Av::Csr(_) = st.slots[i] {
                st.slots[i] = Av::Unknown;
            }
            i += 1;
        }
        let mut x = 0;
        while x < CTX_X_REG_COUNT {
            if let Av::Csr(_) = st.xregs[x] {
                st.xregs[x] = Av::Unknown;
            }
            x += 1;
        }
    }

    fn mark_root_slots(&mut self, roots: &[crate::abi::StackMapRoot], on: bool) {
        let mut r = 0;
        while r < roots.len() {
            let o = roots[r].reg_or_slot as i32;
            if roots[r].loc_kind == GcLocKind::StackSlot
                && roots[r].root_kind == GcRootKind::TaggedTerm
                && o >= 0
                && o % 8 == 0
                && ((o / 8) as usize) < self.root_slot.len()
            {
                self.root_slot[(o / 8) as usize] = on;
            }
            r += 1;
        }
    }

    fn is_term_val(&self, a: Av) -> bool {
        match a {
            Av::Val(x) => self.f.val_types[x as usize] == ValType::Term,
            _ => false,
        }
    }

    // -----------------------------------------------------------------------------------
    // Safepoints.
    // -----------------------------------------------------------------------------------

    /// The call at `w.pc` with machine safepoint `sp` serves instruction `j` of block `b`:
    /// the LowerRt entry exists, lines agree, every live GC value is held by a root and every
    /// root holds a term word.
    fn safepoint(&mut self, w: &Walk, b: u32, j: u32, sp: u32) -> Result<(), Fail> {
        if sp == NO_SAFEPOINT || sp as usize >= self.mf.safepoints.len() {
            return Err(fail("call without a valid safepoint", w));
        }
        // LowerRt entries are sorted by (block, instr): binary search inside the block.
        let mut lo = self.sp_base[b as usize] as usize;
        let mut hi = self.sp_base[b as usize + 1] as usize;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.low.safepoints[mid].instr < j {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let end = self.sp_base[b as usize + 1] as usize;
        if lo >= end || self.low.safepoints[lo].instr != j {
            return Err(fail("call has a safepoint but its instruction has none", w));
        }
        let found = lo;
        let mf: &'a PhysMachFunction = self.mf;
        let low: &'a LowFunction = self.low;
        let msp = &mf.safepoints[sp as usize];
        let lsp = &low.safepoints[found];
        if msp.line != lsp.line {
            return Err(fail("safepoint line does not match its instruction", w));
        }
        self.sp_pairs.push((sp, found as u32));
        self.steps += (lsp.roots.len() + 2 * msp.roots.len()) as u64;
        let st = &w.st;
        // Every root holds a term word; mark the (canonical) values the roots hold.
        let mut terms_ok = true;
        let mut r = 0;
        while r < msp.roots.len() {
            let root = msp.roots[r];
            if root.root_kind != GcRootKind::TaggedTerm {
                terms_ok = false;
            } else {
                let h = self.root_word(st, root.loc_kind, root.reg_or_slot);
                match h {
                    Av::Val(y) => {
                        if self.f.val_types[y as usize] != ValType::Term {
                            terms_ok = false;
                        }
                        let c = self.canon(y) as usize;
                        self.seen[c] = true;
                    }
                    Av::Imm(c) => {
                        if c & 3 != 3 {
                            terms_ok = false;
                        }
                    }
                    _ => terms_ok = false,
                }
            }
            r += 1;
        }
        // Every live GC value (not a constant) is held by a root.
        let mut held_ok = true;
        let mut i = 0;
        while i < lsp.roots.len() {
            let (x, kind) = lsp.roots[i];
            let cx = self.canon(x.0) as usize;
            if kind != GcRootKind::TaggedTerm {
                held_ok = false;
            } else if !self.konst_ok[x.0 as usize] && !self.konst_ok[cx] && !self.seen[cx] {
                held_ok = false;
            }
            i += 1;
        }
        let mut r = 0;
        while r < msp.roots.len() {
            let root = msp.roots[r];
            if let Av::Val(y) = self.root_word(st, root.loc_kind, root.reg_or_slot) {
                let c = self.canon(y) as usize;
                self.seen[c] = false;
            }
            r += 1;
        }
        if !terms_ok {
            return Err(fail("GC root location does not hold a term", w));
        }
        if !held_ok {
            return Err(fail("live GC value without a root holding it at a safepoint", w));
        }
        Ok(())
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
    pub fn check_sp_pairs(&self) -> Result<(), Fail> {
        let n = self.mf.safepoints.len();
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
        self.f.blocks.len() as u32
    }

    /// Skip internal labels and follow `Jmp` to internal labels (shared tails), except to
    /// the open rejoin label.
    fn settle(&mut self, w: &mut Walk) -> Result<(), Fail> {
        let nb = self.nb();
        let mut going = true;
        let mut res = Ok(());
        while going {
            if w.pc >= self.mf.ops.len() {
                res = Err(fail("control falls off the end of the function", w));
                going = false;
            } else {
                match self.mf.ops[w.pc] {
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
                            // `Trap`s right after the `Jmp` are dead barriers of this transfer.
                            let mut t = w.pc + 1;
                            while t < self.mf.ops.len() && self.mf.ops[t] == MachOp::Trap {
                                self.covered[t] = true;
                                t += 1;
                            }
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

    /// Consume the op at the cursor.
    fn take(&mut self, w: &mut Walk) -> MachOp {
        self.ovr_st = None;
        self.covered[w.pc] = true;
        self.steps += 1;
        let op = self.mf.ops[w.pc].clone();
        w.pc += 1;
        op
    }

    // -----------------------------------------------------------------------------------
    // Templates.
    // -----------------------------------------------------------------------------------

    pub fn run_template(&mut self, w: &mut Walk, form: Form, site: Site) -> Result<(), Fail> {
        if self.steps > self.budget {
            return Err(fail("work budget exceeded", w));
        }
        self.templates += 1;
        self.uses[form_index(form)] += 1;
        let elems = TABLE[form_index(form)].elems;
        let mut i = 0;
        let mut res = Ok(());
        // The open optional group: its side condition and whether it is present.
        let mut group: Option<Side> = None;
        let mut present = true;
        while i < elems.len() && res.is_ok() && !w.done {
            let e = elems[i];
            match e.when {
                When::Always => {
                    group = None;
                    res = self.match_pat(w, e.pat, site);
                }
                When::Framed => {
                    group = None;
                    if self.mf.frame_size != 0 {
                        res = self.match_pat(w, e.pat, site);
                    }
                }
                When::Opt(side) => {
                    if group != Some(side) {
                        group = Some(side);
                        match self.group_present(w, e.pat, side, site) {
                            Ok(p) => present = p,
                            Err(x) => res = Err(x),
                        }
                    }
                    if res.is_ok() && present {
                        res = self.match_pat(w, e.pat, site);
                    }
                }
            }
            i += 1;
        }
        res
    }

    /// An optional group is present iff the op at the cursor has the kind of its first
    /// pattern; it may be absent only under its side condition.
    fn group_present(&mut self, w: &mut Walk, head: Pat, side: Side, site: Site) -> Result<bool, Fail> {
        self.settle(w)?;
        if head_kind_matches(head, &self.mf.ops[w.pc]) {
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

    fn match_pat(&mut self, w: &mut Walk, p: Pat, site: Site) -> Result<(), Fail> {
        match p {
            Pat::Moves => self.moves(w),
            Pat::Barrier => {
                let mut going = true;
                while going {
                    if w.pc < self.mf.ops.len() && self.mf.ops[w.pc] == MachOp::Trap {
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
                if w.pc >= self.mf.ops.len() || w.rejoin == NONE {
                    return Err(fail("missing rejoin", w));
                }
                if self.mf.ops[w.pc] != MachOp::Label(w.rejoin) {
                    return Err(fail("cold fragment does not rejoin after its branch", w));
                }
                self.take(w);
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
            Pat::Edge => self.edge(w, site),
            _ => {
                self.settle(w)?;
                let at = w.pc;
                let op = self.mf.ops[at].clone();
                self.covered[at] = true;
                self.steps += 1;
                let ri = self.ri;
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
                let r = self.fixed(w, p, &op, site, ri, flags_in);
                w.pc = at + 1;
                r
            }
        }
    }

    fn moves(&mut self, w: &mut Walk) -> Result<(), Fail> {
        let mut going = true;
        let mut res = Ok(());
        let mut any = false;
        while going {
            match self.settle(w) {
                Err(e) => {
                    res = Err(e);
                    going = false;
                }
                Ok(()) => {
                    let op = self.mf.ops[w.pc].clone();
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
        &mut self,
        w: &mut Walk,
        p: Pat,
        op: &MachOp,
        site: Site,
        ri: RegInfo,
        flags_in: Flags,
    ) -> Result<(), Fail> {
        let frame = self.mf.frame_size;
        match (p, op) {
            (Pat::ProbeLea, MachOp::Lea { dst, base, off }) => {
                if *dst != ri.s0
                    || *base != ri.sp
                    || w.st.framed
                    || (*off as i64) > -((frame as i64) + (ri.stack_slack as i64))
                {
                    return Err(fail("stack probe does not cover the frame", w));
                }
                w.st.regs[ri.s0 as usize] = Av::Unknown;
                w.st.flags = Flags::None;
                Ok(())
            }
            (Pat::ProbeLimit, MachOp::Load { dst, base, off }) => {
                if *dst != ri.s1 || *base != ri.ctx || *off != CTX_OFF_STACK_LIMIT {
                    return Err(fail("stack probe without the stack limit", w));
                }
                w.st.regs[ri.s1 as usize] = Av::Unknown;
                Ok(())
            }
            (Pat::ProbeCmp, MachOp::CmpRR { a, b }) => {
                if *a != ri.s0 || *b != ri.s1 {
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
                if l < self.f.blocks.len() || l >= self.label_at.len() || self.label_at[l] == NONE {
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
                    cw.st.regs[ri.cret as usize] = Av::Imm(0);
                }
                self.run_template(&mut cw, cold_form(cold), site)?;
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
                self.clobber(&mut w.st, NO_SAFEPOINT, true, true);
                Ok(())
            }
            (Pat::JmpRejoin, MachOp::Jmp { label }) => {
                if (*label as usize) < self.f.blocks.len() {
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
                    if self.mf.saved_csr_mask & (1u8 << i) != 0 {
                        w.st.regs[self.csrs[i] as usize & 63] = Av::Csr(i as u8);
                    }
                    i += 1;
                }
                Ok(())
            }
            (Pat::RedsSub, MachOp::AluRI { op: AluOp::Sub, dst, imm }) => {
                let cost = match self.f.blocks[site.b as usize].instrs[site.k as usize] {
                    SsaInstr::RedsCheck { cost } => cost,
                    _ => return Err(fail("reduction decrement for a non-RedsCheck", w)),
                };
                // `classify_instr` leaves `cost > 4095` uncovered (the selector clamps it).
                if cost > 4095 || *dst != ri.reds || *imm != cost as i32 {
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
                self.sync(w, sync, site, *safepoint)?;
                self.clobber(&mut w.st, *safepoint, false, false);
                if sym == RtSym::Raise {
                    w.st.regs[ri.cret as usize] = Av::Unknown;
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
                self.sync(w, sync, site, *safepoint)?;
                // No X register is kept across a thunk. `ApplyMfaPacked` leaves the arguments
                // in place on the x-entry path, but on its BIF path it writes `X(0)` and
                // returns `beamc_xret`; the template reads no `X(i)` after the call either way
                // (the arguments were checked at the call; the target consumes them).
                self.clobber(&mut w.st, *safepoint, false, false);
                let r = match t {
                    Thunk::CallBifDirect => ri.rets[0],
                    Thunk::ApplyMfaPacked => ri.cret,
                };
                w.st.regs[r as usize] = Av::Res;
                Ok(())
            }
            (Pat::CmpCretZero, MachOp::CmpRI { a, imm }) => {
                if *a != ri.cret || *imm != 0 || w.st.regs[ri.cret as usize] != Av::Res {
                    return Err(fail("result test on the wrong register", w));
                }
                w.st.flags = Flags::CretZero;
                Ok(())
            }
            (Pat::RetOperand, MachOp::Ret) => {
                let v = match &self.f.blocks[site.b as usize].term {
                    SsaTerm::Return(vs) => {
                        if vs.len() != 1 {
                            return Err(fail("multi-value return", w));
                        }
                        vs[0]
                    }
                    _ => return Err(fail("return for a non-return terminator", w)),
                };
                self.exit_ok(w)?;
                if !self.holds(w.st.regs[ri.rets[0] as usize], v) {
                    return Err(fail("returned value not in the return register", w));
                }
                Ok(())
            }
            (Pat::RetResult, MachOp::Ret) => {
                self.exit_ok(w)?;
                if w.st.regs[ri.rets[0] as usize] != Av::Res {
                    return Err(fail("call result not returned", w));
                }
                Ok(())
            }
            (Pat::RetNonValue, MachOp::Ret) => {
                self.exit_ok(w)?;
                if w.st.regs[ri.rets[0] as usize] != Av::Imm(TERM_THE_NON_VALUE) {
                    return Err(fail("exception propagated without THE_NON_VALUE", w));
                }
                Ok(())
            }
            (Pat::TailJmpFunc, MachOp::TailJmpFunc { func }) => {
                let (callee, args) = match &self.f.blocks[site.b as usize].term {
                    SsaTerm::TailCallDirect { callee, args } => (callee.0, args),
                    _ => return Err(fail("tail jump for a non-tail-call terminator", w)),
                };
                if *func != callee {
                    return Err(fail("tail jump to the wrong function", w));
                }
                self.exit_ok(w)?;
                if w.st.regs[ri.ctx as usize & 63] != Av::Ctx {
                    return Err(fail("tail jump without the ctx register", w));
                }
                if args.len() > ri.args.len() {
                    return Err(fail("tail call arguments beyond the argument registers", w));
                }
                let mut i = 0;
                let mut ok = true;
                while i < args.len() {
                    if !self.holds(w.st.regs[ri.args[i] as usize & 63], args[i]) {
                        ok = false;
                    }
                    i += 1;
                }
                if !ok {
                    return Err(fail("tail call argument not in its register", w));
                }
                Ok(())
            }
            (Pat::TailJmpIndResult, MachOp::TailJmpInd { reg }) => {
                self.exit_ok(w)?;
                if *reg != ri.cret || w.st.regs[ri.cret as usize] != Av::Res {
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
        let need = self.mf.frame_size != 0
            || thunk
            || self.target != Target::LinuxX86_64;
        if need && !(w.st.framed && self.mf.frame_size != 0) {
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

    fn term_args(&self, b: u32) -> Option<&'a [ValId]> {
        let f: &'a SsaFunction = self.f;
        match &f.blocks[b as usize].term {
            SsaTerm::TailCallBif { args, .. } => Some(args),
            _ => None,
        }
    }

    fn xargs_ok(&self, w: &Walk, site: Site) -> Result<(), Fail> {
        let args = match self.term_args(site.b) {
            Some(a) => a,
            None => return Err(fail("x-register arguments for a non-call", w)),
        };
        if args.len() > CTX_X_REG_COUNT {
            return Err(fail("too many x-register arguments", w));
        }
        let mut i = 0;
        let mut ok = true;
        while i < args.len() {
            if !self.holds(w.st.xregs[i], args[i]) {
                ok = false;
            }
            i += 1;
        }
        if !ok {
            return Err(fail("call argument not in its x register", w));
        }
        Ok(())
    }

    /// The runtime contract's precondition at a call.
    fn sync(&mut self, w: &Walk, s: Sync, site: Site, sp: u32) -> Result<(), Fail> {
        let ri = self.ri;
        let f: &'a SsaFunction = self.f;
        let st = &w.st;
        let ctx_ok = st.regs[ri.args[0] as usize] == Av::Ctx;
        let nk = f.blocks[site.b as usize].instrs.len() as u32;
        match s {
            Sync::Yield => {
                if !ctx_ok {
                    return Err(fail("runtime helper without its ctx argument", w));
                }
                self.safepoint(w, site.b, site.k, sp)
            }
            Sync::Raise => {
                let (class, reason) = match &f.blocks[site.b as usize].term {
                    SsaTerm::Raise { class, reason } => (*class, *reason),
                    _ => return Err(fail("raise helper for a non-raise terminator", w)),
                };
                if !ctx_ok
                    || st.regs[ri.args[1] as usize] != Av::Imm(class)
                    || !self.holds(st.regs[ri.args[2] as usize], reason)
                {
                    return Err(fail("raise helper arguments do not match", w));
                }
                self.safepoint(w, site.b, nk, sp)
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
                let key = match direct_key(self.atoms, m, fu, args.len()) {
                    Some(k) => k,
                    None => return Err(fail("direct BIF call without a key", w)),
                };
                if self.target != Target::LinuxX86_64 && !ctx_ok {
                    return Err(fail("runtime helper without its ctx argument", w));
                }
                if st.regs[ri.args[1] as usize] != Av::Imm(key as u64) {
                    return Err(fail("direct BIF call with a wrong key", w));
                }
                let mut i = 0;
                let mut ok = 2 + args.len() <= ri.args.len();
                while ok && i < args.len() {
                    if !self.holds(st.regs[ri.args[2 + i] as usize], args[i]) {
                        ok = false;
                    }
                    i += 1;
                }
                if !ok {
                    return Err(fail("BIF argument not in its register", w));
                }
                self.safepoint(w, site.b, nk, sp)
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
                if st.regs[ri.args[1] as usize] != Av::Imm(packed) {
                    return Err(fail("apply of the wrong MFA", w));
                }
                self.xargs_ok(w, site)?;
                self.safepoint(w, site.b, nk, sp)
            }
        }
    }

    // -----------------------------------------------------------------------------------
    // Blocks and edges.
    // -----------------------------------------------------------------------------------

    /// `state` satisfies `E(c)` with `c`'s parameters bound to `args`.
    pub fn contract_holds(&mut self, st: &AState, c: usize, args: &[ValId]) -> bool {
        let f: &'a SsaFunction = self.f;
        let ps = &f.blocks[c].params;
        if ps.len() != args.len() || st.framed != (self.mf.frame_size != 0) {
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

    fn edge(&mut self, w: &mut Walk, site: Site) -> Result<(), Fail> {
        let f: &'a SsaFunction = self.f;
        let (target, args) = match &f.blocks[site.b as usize].term {
            SsaTerm::Jump { target, args } => (target.0 as usize, args),
            _ => return Err(fail("edge for a non-jump terminator", w)),
        };
        if target >= f.blocks.len() {
            return Err(fail("jump to an unknown block", w));
        }
        self.settle(w)?;
        let op = self.mf.ops[w.pc].clone();
        let labelled = target < self.label_at.len() && self.label_at[target] != NONE;
        let into_label = match op {
            MachOp::Jmp { label } => label as usize == target,
            MachOp::Label(l) => l as usize == target,
            _ => false,
        };
        if into_label && !self.contract_holds(&w.st, target, args) {
            return Err(fail("block-entry contract does not hold on an edge", w));
        }
        match op {
            MachOp::Jmp { label } if label as usize == target => {
                // `Barrier` (next element) ends the path.
                self.take(w);
                Ok(())
            }
            MachOp::Label(l) if l as usize == target => {
                // Fall-through into a labelled block: matched from its label.
                w.done = true;
                Ok(())
            }
            _ => {
                if labelled || self.walked[target] {
                    return Err(fail("jump target code not found", w));
                }
                // Unlabelled block entered by its only (fall-through) predecessor: the same
                // path continues there (the preceding `Moves` may already be the target's). This
                // edge is the block's only entry, so each parameter equals its argument.
                self.walked[target] = true;
                let ps = &f.blocks[target].params;
                if ps.len() != args.len() {
                    return Err(fail("jump argument count mismatch", w));
                }
                let mut i = 0;
                while i < ps.len() {
                    let c = self.canon(args[i].0);
                    self.alias[ps[i].0 as usize] = c;
                    i += 1;
                }
                w.fall = target as u32;
                w.done = true;
                Ok(())
            }
        }
    }

    /// Match block `w.b` and the unlabelled blocks it falls into.
    pub fn walk_chain(&mut self, w: &mut Walk) -> Result<(), Fail> {
        let mut res = self.walk_body(w);
        while res.is_ok() && w.fall != NONE {
            w.b = w.fall;
            w.k = 0;
            w.fall = NONE;
            w.done = false;
            res = self.walk_body(w);
        }
        res
    }

    /// Match block `w.b` from instruction 0 at the cursor.
    pub fn walk_body(&mut self, w: &mut Walk) -> Result<(), Fail> {
        let b = w.b as usize;
        let n = self.f.blocks[b].instrs.len();
        let mut k = 0;
        let mut res = Ok(());
        while k < n && res.is_ok() {
            w.k = k as u32;
            self.record(w, b, k);
            match classify_instr(self.f, &self.f.blocks[b].instrs[k]) {
                Some(form) => {
                    res = self.run_template(
                        w,
                        form,
                        Site {
                            form,
                            b: b as u32,
                            k: k as u32,
                        },
                    );
                }
                None => res = Err(fail("instruction outside the table", w)),
            }
            k += 1;
        }
        res?;
        w.k = n as u32;
        self.record(w, b, n);
        let form = match classify_term(
            self.f,
            self.atoms,
            self.funcs,
            self.mctx,
            self.ri.args.len(),
            &self.f.blocks[b].term,
        ) {
            Some(fm) => fm,
            None => return Err(fail("terminator outside the table", w)),
        };
        let r = self.run_template(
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

fn csr_is_root(roots: &[crate::abi::StackMapRoot], idx: i16) -> bool {
    let mut r = 0;
    let mut found = false;
    while r < roots.len() {
        if roots[r].loc_kind == GcLocKind::PhysReg
            && roots[r].root_kind == GcRootKind::TaggedTerm
            && roots[r].reg_or_slot == idx
        {
            found = true;
        }
        r += 1;
    }
    found
}

/// Some op is a non-tail BEAM call (`CallInd`, or `CallFunc` to a non-thunk).
pub fn has_beam_call(ops: &[MachOp]) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < ops.len() {
        match ops[i] {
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
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            match blk.instrs[k] {
                SsaInstr::ConstSmall { .. }
                | SsaInstr::ConstAtom { .. }
                | SsaInstr::ConstNil { .. }
                | SsaInstr::Line { .. }
                | SsaInstr::RedsCheck { .. } => {}
                _ => ok = false,
            }
            k += 1;
        }
        match &blk.term {
            SsaTerm::Return(_) | SsaTerm::Raise { .. } => {}
            SsaTerm::Jump { target, .. } => {
                if (target.0 as usize) <= b {
                    ok = false;
                }
            }
            _ => ok = false,
        }
        b += 1;
    }
    ok
}

/// The F0 form of an instruction (`None`: outside the table).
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
        _ => None,
    }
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
/// only), the same return types, no match-context parameter, at most one argument per argument
/// register (`nargs`); and the callee is a boxed function.
pub fn classify_tail_direct(
    f: &SsaFunction,
    funcs: &[LowFunction],
    mctx: &[u64],
    nargs: usize,
    callee: u32,
    args: &[ValId],
) -> Option<Form> {
    let ci = callee as usize;
    if ci >= funcs.len() || ci >= mctx.len() || mctx[ci] != 0 {
        return None;
    }
    let cf = &funcs[ci].ssa;
    // A boxed callee: the lowering (`CoreToFullSsa.term`) makes it a `callDirect` to its entry
    // (same module) or a `callImport` of its export (another module, closed world), both of
    // which enter the callee's entry, which is what `TailJmpFunc` does. An unboxed worker is a
    // `callWorker` (argument representation checks): not this form.
    if cf.conv != CallConv::Boxed {
        return None;
    }
    if args.len() != cf.param_types.len() || cf.ret_types != f.ret_types || !all_term_or_i64(f, args) {
        return None;
    }
    let mut i = 0;
    let mut same = true;
    while i < args.len() {
        if f.val_types[args[i].0 as usize] != cf.param_types[i] {
            same = false;
        }
        i += 1;
    }
    if !same {
        None
    } else if callee == f.id.0 && entry_charged(f) {
        // The selector compiles this self call as a loop back to block 0 (`Jmp 0`): no
        // template (no Lean row), so the function is uncovered.
        None
    } else if args.len() > nargs {
        None
    } else {
        Some(Form::TailDirect)
    }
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
    nargs: usize,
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
        SsaTerm::TailCallDirect { callee, args } => {
            classify_tail_direct(f, funcs, mctx, nargs, callee.0, args)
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
    ri: &RegInfo,
) -> Option<&'static str> {
    if f.blocks.is_empty() {
        return Some("no blocks");
    }
    if f.ret_types.len() != 1 || f.ret_types[0] != ValType::Term {
        return Some("non-Term or multi-value return type");
    }
    if f.blocks[0].params.len() > ri.args.len() {
        return Some("parameters beyond the argument registers");
    }
    let mut b = 0;
    let mut why: Option<&'static str> = None;
    while b < f.blocks.len() && why.is_none() {
        why = block_uncovered(f, atoms, funcs, mctx, ri.args.len(), b);
        b += 1;
    }
    if why.is_some() {
        return why;
    }
    let mut v = 0;
    while v < f.val_types.len() {
        let t = f.val_types[v];
        if why.is_none() && t != ValType::Term && t != ValType::I64 {
            why = Some("value type outside Term/I64");
        }
        v += 1;
    }
    why
}

fn block_uncovered(
    f: &SsaFunction,
    atoms: &[alloc::string::String],
    funcs: &[LowFunction],
    mctx: &[u64],
    nargs: usize,
    b: usize,
) -> Option<&'static str> {
    let blk = &f.blocks[b];
    let mut k = 0;
    let mut why: Option<&'static str> = None;
    while k < blk.instrs.len() {
        if why.is_none() && classify_instr(f, &blk.instrs[k]).is_none() {
            why = Some(instr_name(&blk.instrs[k]));
        }
        k += 1;
    }
    if why.is_none() && classify_term(f, atoms, funcs, mctx, nargs, &blk.term).is_none() {
        why = Some(term_name(&blk.term));
    }
    why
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
        SsaTerm::Switch { .. } => "Switch",
        SsaTerm::TailCallDirect { .. } => "TailCallDirect",
        SsaTerm::TailCallApply { .. } | SsaTerm::TailCallFun { .. } => "TailCallApply/Fun",
        SsaTerm::TailCallBif { .. } => "TailCallBif(non-F0 builtin, inline or unpackable)",
        SsaTerm::Raise { .. } => "Raise(non-Term)",
        SsaTerm::Unreachable => "Unreachable",
    }
}
