//! Compact PC-relative binary-search switch tables (`BSearch` and `Value`) and their
//! shared per-object-file lookup helpers on x86-64 and AArch64.
//!
//! All table offsets are signed 32-bit PC-relative displacements (zero object/dynamic
//! relocations, 100% PIE / ELF64 / macOS Mach-O / OpenBSD safe).

use alloc::string::String;
use alloc::vec::Vec;

use crate::encode::aarch64::{
    addsub_imm, addsub_reg, adr, b, b_cond, br, ldp_post, ldr_uimm, ldur, mov_reg, stp_pre,
    str_uimm, ubfm, A64Emitter, BRK0, IP0, S0, S1, SP, XZR,
};
use crate::encode::x86_64::{X86Emitter, RCX, RDX, R10, R11, RSP};
use crate::encode::{
    enc_err, patch_u32, put_u32, put_u64, FuncFixup, FuncLayout, RelocKind, Relocation,
};
use crate::mach::{AluOp, Cond, JumpTable, SwitchTableKind, SwitchValKind};
use crate::CompileError;

pub(in crate::encode) const PREFIX: &str = "$beamc.sw.";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SwitchHelper {
    BSearchU32,
    BSearchI32,
    ValU32U32,
    ValU32I32,
    ValU32U64,
    ValI32U32,
    ValI32I32,
    ValI32U64,
}

impl SwitchHelper {
    fn from_kind(kind: SwitchTableKind) -> Option<Self> {
        match kind {
            SwitchTableKind::Dense => None,
            SwitchTableKind::BSearch { signed: false } => Some(Self::BSearchU32),
            SwitchTableKind::BSearch { signed: true } => Some(Self::BSearchI32),
            SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::U32 } => {
                Some(Self::ValU32U32)
            }
            SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::I32 } => {
                Some(Self::ValU32I32)
            }
            SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::U64 } => {
                Some(Self::ValU32U64)
            }
            SwitchTableKind::Value { signed: true, val_kind: SwitchValKind::U32 } => {
                Some(Self::ValI32U32)
            }
            SwitchTableKind::Value { signed: true, val_kind: SwitchValKind::I32 } => {
                Some(Self::ValI32I32)
            }
            SwitchTableKind::Value { signed: true, val_kind: SwitchValKind::U64 } => {
                Some(Self::ValI32U64)
            }
        }
    }

    fn symbol(self) -> &'static str {
        match self {
            Self::BSearchU32 => "$beamc.sw.bsearch_u32",
            Self::BSearchI32 => "$beamc.sw.bsearch_i32",
            Self::ValU32U32 => "$beamc.sw.val_u32_u32",
            Self::ValU32I32 => "$beamc.sw.val_u32_i32",
            Self::ValU32U64 => "$beamc.sw.val_u32_u64",
            Self::ValI32U32 => "$beamc.sw.val_i32_u32",
            Self::ValI32I32 => "$beamc.sw.val_i32_i32",
            Self::ValI32U64 => "$beamc.sw.val_i32_u64",
        }
    }

    fn parse(sym: &str) -> Option<Self> {
        match sym {
            "$beamc.sw.bsearch_u32" => Some(Self::BSearchU32),
            "$beamc.sw.bsearch_i32" => Some(Self::BSearchI32),
            "$beamc.sw.val_u32_u32" => Some(Self::ValU32U32),
            "$beamc.sw.val_u32_i32" => Some(Self::ValU32I32),
            "$beamc.sw.val_u32_u64" => Some(Self::ValU32U64),
            "$beamc.sw.val_i32_u32" => Some(Self::ValI32U32),
            "$beamc.sw.val_i32_i32" => Some(Self::ValI32I32),
            "$beamc.sw.val_i32_u64" => Some(Self::ValI32U64),
            _ => None,
        }
    }

    fn signed_key(self) -> bool {
        matches!(
            self,
            Self::BSearchI32 | Self::ValI32U32 | Self::ValI32I32 | Self::ValI32U64
        )
    }

    fn val_kind(self) -> Option<SwitchValKind> {
        match self {
            Self::BSearchU32 | Self::BSearchI32 => None,
            Self::ValU32U32 | Self::ValI32U32 => Some(SwitchValKind::U32),
            Self::ValU32I32 | Self::ValI32I32 => Some(SwitchValKind::I32),
            Self::ValU32U64 | Self::ValI32U64 => Some(SwitchValKind::U64),
        }
    }
}

/// Emit an x86-64 `BSearch` or `Value` switch dispatch + inline table.
///
/// - `BSearch` uses `lea r10, [rip + 5]; jmp $beamc.sw.bsearch_*` (zero `call`/`ret`,
///   so the CPU's Return Stack Buffer is never corrupted).
/// - `Value` uses `lea r10, [rip + 16]; call $beamc.sw.val_*; jnc default; jmp hit`
///   (normal RSB-matched `call`/`ret` + direct branches, zero indirect jump).
///
/// Returns `start`:
/// - `BSearch`: offset of inline table (`u32 N` at `start`, `i32 default_rel` at `start + 4`).
/// - `Value`: offset of `jnc default_rel32` (`start + 0`, 6B) followed by `jmp hit_rel32`
///   (`start + 6`, 5B) and inline table (`u32 N` at `start + 11`).
pub(in crate::encode) fn emit_x64_site(
    e: &mut X86Emitter,
    relocs: &mut Vec<Relocation>,
    table: &JumpTable,
) -> u32 {
    let helper = SwitchHelper::from_kind(table.kind).expect("emit_x64_site called on Dense");
    match table.kind {
        SwitchTableKind::BSearch { .. } => {
            // lea r10, [rip + table_rel]  (points to inline table right after `jmp rel32`)
            let lea_pos = e.lea_rip(R10);
            let jmp_pos = e.jmp32();
            relocs.push(Relocation {
                offset: jmp_pos as u32,
                symbol: String::from(helper.symbol()),
                kind: RelocKind::X86PcRel32,
                addend: -4,
            });
            let start = e.buf.len() as u32;
            patch_u32(&mut e.buf, lea_pos, start - (lea_pos as u32 + 4));
            // `start + 0`: `u32 N`
            put_u32(&mut e.buf, table.keys.len() as u32);
            // `start + 4`: `i32 default_rel` (relative to `start + 4`)
            put_u32(&mut e.buf, 0);
            // `start + 8`: N entries of `(u32 key, i32 rel_target)`.
            let mut i = 0;
            while i < table.keys.len() {
                put_u32(&mut e.buf, table.keys[i]);
                put_u32(&mut e.buf, 0);
                i += 1;
            }
            start
        }
        SwitchTableKind::Value { val_kind, .. } => {
            // lea r10, [rip + table_rel]  (points to inline table after call + jnc + jmp)
            let lea_pos = e.lea_rip(R10);
            let call_pos = e.call32();
            relocs.push(Relocation {
                offset: call_pos as u32,
                symbol: String::from(helper.symbol()),
                kind: RelocKind::X86PcRel32,
                addend: -4,
            });
            let start = e.buf.len() as u32;
            // `start + 0`: 6-byte `jnc default_rel32` (CF=0 on miss).
            e.jcc32(Cond::Uge);
            // `start + 6`: 5-byte `jmp hit_rel32` (CF=1 on hit; mapped value in R10).
            e.jmp32();
            let table_start = e.buf.len() as u32;
            patch_u32(&mut e.buf, lea_pos, table_start - (lea_pos as u32 + 4));
            // `start + 11`: `u32 N` followed by N `(u32 key, val)` entries.
            put_u32(&mut e.buf, table.keys.len() as u32);
            let mut i = 0;
            while i < table.keys.len() {
                put_u32(&mut e.buf, table.keys[i]);
                match val_kind {
                    SwitchValKind::U32 | SwitchValKind::I32 => {
                        put_u32(&mut e.buf, table.values[i] as u32);
                    }
                    SwitchValKind::U64 => {
                        put_u64(&mut e.buf, table.values[i]);
                    }
                }
                i += 1;
            }
            start
        }
        SwitchTableKind::Dense => unreachable!(),
    }
}

/// Emit an AArch64 `BSearch` or `Value` switch dispatch + inline table (no LR clobber,
/// and immune to >128 MiB `branch_islands` veneers clobbering `IP0`/`S0`).
/// Returns `start`, the byte offset of the inline table (`u32 count` at `start`,
/// `default_rel` at `start + 4`).
pub(in crate::encode) fn emit_a64_site(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    table: &JumpTable,
) -> u32 {
    let helper = SwitchHelper::from_kind(table.kind).expect("emit_a64_site called on Dense");
    let adr_pos = e.pos();
    e.w(adr(IP0, 0));
    // str x16, [sp, #-16]! — passes `&table` across any branch-island veneer without
    // clobbering LR or any live register (total helper stack depth = 32B <= stack_slack).
    e.w(str_pre(IP0, SP, -16));
    relocs.push(Relocation {
        offset: e.pos(),
        symbol: String::from(helper.symbol()),
        kind: RelocKind::AArch64Call26,
        addend: 0,
    });
    e.w(b(0));
    let start = e.pos();
    e.patch(adr_pos, adr(IP0, (start - adr_pos) as i32));
    // `start + 0`: `u32 count`
    put_u32(&mut e.buf, table.keys.len() as u32);
    match table.kind {
        SwitchTableKind::BSearch { .. } => {
            // `start + 4`: `default_rel` (relative to `start + 4`).
            put_u32(&mut e.buf, 0);
            // `start + 8`: N entries of `(u32 key, i32 rel_target)`.
            let mut i = 0;
            while i < table.keys.len() {
                put_u32(&mut e.buf, table.keys[i]);
                put_u32(&mut e.buf, 0);
                i += 1;
            }
        }
        SwitchTableKind::Value { val_kind, .. } => {
            // `start + 4`: `default_rel` (relative to `start + 4`).
            // `start + 8`: `hit_rel` (relative to `start + 8`).
            put_u32(&mut e.buf, 0);
            put_u32(&mut e.buf, 0);
            let mut i = 0;
            while i < table.keys.len() {
                put_u32(&mut e.buf, table.keys[i]);
                match val_kind {
                    SwitchValKind::U32 | SwitchValKind::I32 => {
                        put_u32(&mut e.buf, table.values[i] as u32);
                    }
                    SwitchValKind::U64 => {
                        put_u64(&mut e.buf, table.values[i]);
                    }
                }
                i += 1;
            }
        }
        SwitchTableKind::Dense => unreachable!(),
    }
    start
}

fn label_pc(labels: &[u32], label: u32) -> Result<u32, CompileError> {
    let pc = labels.get(label as usize).copied().unwrap_or(u32::MAX);
    if pc == u32::MAX {
        Err(enc_err("switch table has an undefined target"))
    } else {
        Ok(pc)
    }
}

fn rel32(target: u32, base: u32) -> Result<u32, CompileError> {
    i32::try_from(i64::from(target) - i64::from(base))
        .map(|d| d as u32)
        .map_err(|_| enc_err("switch table target is out of range"))
}

/// Patch an x86-64 `BSearch` or `Value` table at `start`.
pub(in crate::encode) fn patch_x64_table(
    text: &mut [u8],
    start: u32,
    table: &JumpTable,
    labels: &[u32],
) -> Result<(), CompileError> {
    match table.kind {
        SwitchTableKind::BSearch { .. } => {
            let n = table.keys.len();
            if table.targets.len() != n + 1 {
                return Err(enc_err("bsearch switch table target count mismatch"));
            }
            let default_pc = label_pc(labels, table.targets[n])?;
            let def_hdr = start + 4;
            patch_u32(text, def_hdr as usize, rel32(default_pc, def_hdr)?);
            let entries_base = start + 8;
            let mut i = 0;
            while i < n {
                let entry_pc = entries_base + (8 * i as u32);
                let target_pc = label_pc(labels, table.targets[i])?;
                patch_u32(text, entry_pc as usize + 4, rel32(target_pc, entry_pc)?);
                i += 1;
            }
            Ok(())
        }
        SwitchTableKind::Value { .. } => {
            if table.targets.len() != 2 {
                return Err(enc_err("value switch table target count mismatch"));
            }
            let hit_pc = label_pc(labels, table.targets[0])?;
            let default_pc = label_pc(labels, table.targets[1])?;
            // `start + 0`: 6-byte `jnc default_rel32` (0F 83 rel32; next IP = `start + 6`).
            patch_u32(text, start as usize + 2, rel32(default_pc, start + 6)?);
            // `start + 6`: 5-byte `jmp hit_rel32` (E9 rel32; next IP = `start + 11`).
            patch_u32(text, start as usize + 7, rel32(hit_pc, start + 11)?);
            Ok(())
        }
        SwitchTableKind::Dense => Ok(()),
    }
}

/// Patch an AArch64 `BSearch` or `Value` table at `start` (`u32 count` at `start`,
/// `default_rel` at `start + 4`).
pub(in crate::encode) fn patch_a64_table(
    text: &mut [u8],
    start: u32,
    table: &JumpTable,
    labels: &[u32],
) -> Result<(), CompileError> {
    let hdr = start + 4;
    match table.kind {
        SwitchTableKind::BSearch { .. } => {
            let n = table.keys.len();
            if table.targets.len() != n + 1 {
                return Err(enc_err("bsearch switch table target count mismatch"));
            }
            let default_pc = label_pc(labels, table.targets[n])?;
            patch_u32(text, hdr as usize, rel32(default_pc, hdr)?);
            let entries_base = hdr + 4;
            let mut i = 0;
            while i < n {
                let entry_pc = entries_base + (8 * i as u32);
                let target_pc = label_pc(labels, table.targets[i])?;
                patch_u32(text, entry_pc as usize + 4, rel32(target_pc, entry_pc)?);
                i += 1;
            }
            Ok(())
        }
        SwitchTableKind::Value { .. } => {
            if table.targets.len() != 2 {
                return Err(enc_err("value switch table target count mismatch"));
            }
            let hit_pc = label_pc(labels, table.targets[0])?;
            let default_pc = label_pc(labels, table.targets[1])?;
            patch_u32(text, hdr as usize, rel32(default_pc, hdr)?);
            patch_u32(text, (hdr + 4) as usize, rel32(hit_pc, hdr + 4)?);
            Ok(())
        }
        SwitchTableKind::Dense => Ok(()),
    }
}

fn emit_x64_helper(e: &mut X86Emitter, helper: SwitchHelper) {
    let signed = helper.signed_key();
    let val_kind = helper.val_kind();
    let wide = val_kind == Some(SwitchValKind::U64);

    e.push_reg(RCX);
    e.push_reg(RDX);
    if val_kind.is_none() {
        // Save `&table` (`r10`) for miss path (`default_rel` at `[table + 4]`).
        e.push_reg(R10);
    }
    e.mov_rr(RCX, R10);
    e.load32(R10, RCX, 0); // N (zero-extends to r10)
    let entries_off: i32 = if val_kind.is_some() { 4 } else { 8 };
    e.alu_ri(AluOp::Add, RCX, entries_off);

    let loop_pos = e.buf.len();
    e.cmp_ri32(R10, 1);
    let jbe_patch = e.jcc8(Cond::Ule);
    e.mov_rr32(RDX, R10);
    e.shr1_32(RDX);
    let left_cond = if signed { Cond::Gt } else { Cond::Ugt };
    let jcc_left_patch;
    if !wide {
        e.cmp_sib_r32(RCX, RDX, 8, R11);
        jcc_left_patch = e.jcc8(left_cond);
        e.lea_sib(RCX, RCX, RDX, 8);
        e.sub_rr32(R10, RDX);
    } else {
        // rdx = 3 * half; entry offset = rdx * 4 = 12 * half
        e.lea_sib(RDX, RDX, RDX, 2);
        e.cmp_sib_r32(RCX, RDX, 4, R11);
        jcc_left_patch = e.jcc8(left_cond);
        e.lea_sib(RCX, RCX, RDX, 4);
        e.mov_rr32(RDX, R10);
        e.shr1_32(RDX);
        e.sub_rr32(R10, RDX);
    }
    let jmp_loop1 = e.jmp8();
    e.patch_rel8(jmp_loop1, loop_pos);

    let left_pos = e.buf.len();
    e.patch_rel8(jcc_left_patch, left_pos);
    if wide {
        e.mov_rr32(RDX, R10);
        e.shr1_32(RDX);
    }
    e.mov_rr32(R10, RDX);
    let jmp_loop2 = e.jmp8();
    e.patch_rel8(jmp_loop2, loop_pos);

    let check_pos = e.buf.len();
    e.patch_rel8(jbe_patch, check_pos);
    e.cmp_mem_r32(RCX, 0, R11);
    let jne_miss_patch = e.jcc8(Cond::Ne);

    match val_kind {
        None => {
            e.load_sxd32(R10, RCX, 4);
            e.alu_rr(AluOp::Add, R10, RCX);
            // Discard saved `&table`, restore rdx/rcx, jump directly (zero RSB touch).
            e.alu_ri(AluOp::Add, RSP, 8);
            e.pop_reg(RDX);
            e.pop_reg(RCX);
            e.jmp_reg(R10);
            e.ud2();
        }
        Some(vk) => {
            match vk {
                SwitchValKind::U32 => e.load32(R10, RCX, 4),
                SwitchValKind::I32 => e.load_sxd32(R10, RCX, 4),
                SwitchValKind::U64 => e.load(R10, RCX, 4),
            }
            // CF=1 -> hit; pop does not touch CF; normal RSB-matched ret.
            e.stc();
            e.pop_reg(RDX);
            e.pop_reg(RCX);
            e.ret();
        }
    }

    let miss_pos = e.buf.len();
    e.patch_rel8(jne_miss_patch, miss_pos);
    match val_kind {
        None => {
            // Pop saved `&table` into rcx, compute `(&table + 4) + i32 [rcx + 4]`.
            e.pop_reg(RCX);
            e.load_sxd32(R10, RCX, 4);
            e.alu_ri(AluOp::Add, RCX, 4);
            e.alu_rr(AluOp::Add, R10, RCX);
            e.pop_reg(RDX);
            e.pop_reg(RCX);
            e.jmp_reg(R10);
            e.ud2();
        }
        Some(_) => {
            // CF=0 -> miss; normal RSB-matched ret.
            e.clc();
            e.pop_reg(RDX);
            e.pop_reg(RCX);
            e.ret();
        }
    }
}

fn lookup_helper_u32(entries: &[(SwitchHelper, u32)], target: SwitchHelper) -> Option<u32> {
    let mut i = 0;
    while i < entries.len() {
        if entries[i].0 == target {
            return Some(entries[i].1);
        }
        i += 1;
    }
    None
}

/// Resolve all `$beamc.sw.*` relocations on x86-64 by emitting each referenced helper once.
/// The helper body `resolve_x64` places for `symbol` (for the verifier).
pub(in crate::encode) fn expected_x64_helper(e: &mut X86Emitter, symbol: &str) -> bool {
    match SwitchHelper::parse(symbol) {
        Some(h) => {
            emit_x64_helper(e, h);
            true
        }
        None => false,
    }
}

/// The helper body `resolve_a64` places for `symbol` (for the verifier).
pub(in crate::encode) fn expected_a64_helper(e: &mut A64Emitter, symbol: &str) -> bool {
    match SwitchHelper::parse(symbol) {
        Some(h) => {
            emit_a64_helper(e, h);
            true
        }
        None => false,
    }
}

pub(in crate::encode) fn resolve_x64(
    e: &mut X86Emitter,
    relocs: &mut Vec<Relocation>,
) -> Result<(), CompileError> {
    let mut helpers: Vec<SwitchHelper> = Vec::new();
    let mut ri = 0;
    while ri < relocs.len() {
        if relocs[ri].symbol.starts_with(PREFIX) {
            let h = SwitchHelper::parse(&relocs[ri].symbol)
                .ok_or_else(|| enc_err("invalid x86-64 switch helper symbol"))?;
            if !helpers.contains(&h) {
                helpers.push(h);
            }
        }
        ri += 1;
    }
    if helpers.is_empty() {
        return Ok(());
    }
    helpers.sort_unstable();
    let mut starts: Vec<(SwitchHelper, u32)> = Vec::with_capacity(helpers.len());
    let mut hi = 0;
    while hi < helpers.len() {
        let h = helpers[hi];
        while e.buf.len() % 16 != 0 {
            e.int3();
        }
        let start = e.buf.len() as u32;
        emit_x64_helper(e, h);
        starts.push((h, start));
        hi += 1;
    }
    let mut kept = Vec::with_capacity(relocs.len());
    for reloc in core::mem::take(relocs) {
        if let Some(h) = SwitchHelper::parse(&reloc.symbol) {
            let target = lookup_helper_u32(&starts, h)
                .ok_or_else(|| enc_err("missing x86-64 switch helper"))?;
            let disp = i32::try_from(i64::from(target) - i64::from(reloc.offset) + reloc.addend)
                .map_err(|_| enc_err("x86-64 switch helper out of range"))?;
            patch_u32(&mut e.buf, reloc.offset as usize, disp as u32);
        } else {
            kept.push(reloc);
        }
    }
    *relocs = kept;
    Ok(())
}

fn r(x: u8) -> u32 {
    (x as u32) & 31
}

/// `ldr Wt, [Xn, #off]` (`off` multiple of 4, `< 16384`).
fn ldr_w_uimm(t: u8, n: u8, off: u32) -> u32 {
    0xB940_0000 | (((off / 4) & 0xFFF) << 10) | (r(n) << 5) | r(t)
}

/// `ldrsw Xt, [Xn, #off]` (`off` multiple of 4, `< 16384`).
pub(in crate::encode) fn ldrsw_uimm(t: u8, n: u8, off: u32) -> u32 {
    0xB980_0000 | (((off / 4) & 0xFFF) << 10) | (r(n) << 5) | r(t)
}

/// `str Xt, [Xn, #simm9]!` (pre-indexed 64-bit store).
fn str_pre(t: u8, n: u8, imm: i32) -> u32 {
    0xF800_0C00 | (((imm as u32) & 0x1FF) << 12) | (r(n) << 5) | r(t)
}

/// `cmp Wn, Wm` (`subs wzr, Wn, Wm`).
fn cmp_w_reg(n: u8, m: u8) -> u32 {
    0x6B00_001F | (r(m) << 16) | (r(n) << 5)
}

fn emit_a64_helper(e: &mut A64Emitter, helper: SwitchHelper) {
    let signed = helper.signed_key();
    let val_kind = helper.val_kind();
    let wide = val_kind == Some(SwitchValKind::U64);
    let entries_off: u32 = if val_kind.is_some() { 12 } else { 8 };

    // On entry: `[sp + 0]` holds `&table` (pushed by site's `str x16, [sp, #-16]!`).
    // Save x9 in `[sp + 8]`, push x10/x11 (total stack depth = 32B, 16-byte aligned).
    e.w(ldr_uimm(IP0, SP, 0));
    e.w(str_uimm(9, SP, 8));
    e.w(stp_pre(10, 11, SP, -16));
    // S0 = count (`[IP0 + 0]`), x9 = &default_rel (`IP0 + 4`), IP0 = &entries[0].
    e.w(ldr_w_uimm(S0, IP0, 0));
    e.w(addsub_imm(false, false, 9, IP0, 4, false));
    e.w(addsub_imm(false, false, IP0, IP0, entries_off, false));

    let loop_pos = e.pos();
    // cmp x17, #1; b.ls .check
    e.w(addsub_imm(true, true, XZR, S0, 1, false));
    let bls_pos = e.pos();
    e.w(b_cond(Cond::Ule, 0));
    // lsr x10, x17, #1
    e.w(ubfm(10, S0, 1, 63));
    if !wide {
        // add x11, x16, x10, lsl #3
        e.w(addsub_reg(false, false, 11, IP0, 10, 0, 3));
    } else {
        // add x11, x10, x10, lsl #1  (3 * half)
        e.w(addsub_reg(false, false, 11, 10, 10, 0, 1));
        // add x11, x16, x11, lsl #2  (base + 12 * half)
        e.w(addsub_reg(false, false, 11, IP0, 11, 0, 2));
    }
    // ldr w11, [x11]; cmp w11, w15
    e.w(ldr_w_uimm(11, 11, 0));
    e.w(cmp_w_reg(11, S1));
    let left_cond = if signed { Cond::Gt } else { Cond::Ugt };
    let b_left_pos = e.pos();
    e.w(b_cond(left_cond, 0));
    if !wide {
        e.w(addsub_reg(false, false, IP0, IP0, 10, 0, 3));
    } else {
        e.w(addsub_reg(false, false, 11, 10, 10, 0, 1));
        e.w(addsub_reg(false, false, IP0, IP0, 11, 0, 2));
    }
    e.w(addsub_reg(true, false, S0, S0, 10, 0, 0));
    e.w(b(((loop_pos as i32) - (e.pos() as i32)) / 4));

    let left_pos = e.pos();
    e.patch(b_left_pos, b_cond(left_cond, ((left_pos as i32) - (b_left_pos as i32)) / 4));
    e.w(mov_reg(S0, 10));
    e.w(b(((loop_pos as i32) - (e.pos() as i32)) / 4));

    let check_pos = e.pos();
    e.patch(bls_pos, b_cond(Cond::Ule, ((check_pos as i32) - (bls_pos as i32)) / 4));
    // ldr w11, [x16]; cmp w11, w15; b.ne .miss
    e.w(ldr_w_uimm(11, IP0, 0));
    e.w(cmp_w_reg(11, S1));
    let b_miss_pos = e.pos();
    e.w(b_cond(Cond::Ne, 0));

    match val_kind {
        None => {
            // ldrsw x17, [x16, #4]; add x16, x16, x17
            e.w(ldrsw_uimm(S0, IP0, 4));
            e.w(addsub_reg(false, false, IP0, IP0, S0, 0, 0));
        }
        Some(vk) => {
            match vk {
                SwitchValKind::U32 => e.w(ldr_w_uimm(S0, IP0, 4)),
                SwitchValKind::I32 => e.w(ldrsw_uimm(S0, IP0, 4)),
                SwitchValKind::U64 => e.w(ldur(S0, IP0, 4)),
            }
            // ldrsw x11, [x9, #4]; add x16, x9, #4; add x16, x16, x11
            e.w(ldrsw_uimm(11, 9, 4));
            e.w(addsub_imm(false, false, IP0, 9, 4, false));
            e.w(addsub_reg(false, false, IP0, IP0, 11, 0, 0));
        }
    }
    e.w(ldp_post(10, 11, SP, 16));
    e.w(ldr_uimm(9, SP, 8));
    e.w(addsub_imm(false, false, SP, SP, 16, false));
    e.w(br(IP0));
    e.w(BRK0);

    let miss_pos = e.pos();
    e.patch(b_miss_pos, b_cond(Cond::Ne, ((miss_pos as i32) - (b_miss_pos as i32)) / 4));
    // ldrsw x17, [x9, #0]; add x16, x9, x17
    e.w(ldrsw_uimm(S0, 9, 0));
    e.w(addsub_reg(false, false, IP0, 9, S0, 0, 0));
    e.w(ldp_post(10, 11, SP, 16));
    e.w(ldr_uimm(9, SP, 8));
    e.w(addsub_imm(false, false, SP, SP, 16, false));
    e.w(br(IP0));
    e.w(BRK0);
}

/// Resolve all `$beamc.sw.*` relocations on AArch64 by emitting each referenced helper once
/// and registering it in `layouts` + `func_fixups` so `branch_islands` handles >128 MiB code.
pub(in crate::encode) fn resolve_a64(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    fixups: &mut Vec<FuncFixup>,
    layouts: &mut Vec<FuncLayout>,
) -> Result<(), CompileError> {
    let mut helpers: Vec<SwitchHelper> = Vec::new();
    for reloc in relocs.iter() {
        if reloc.symbol.starts_with(PREFIX) {
            let h = SwitchHelper::parse(&reloc.symbol)
                .ok_or_else(|| enc_err("invalid AArch64 switch helper symbol"))?;
            if !helpers.contains(&h) {
                helpers.push(h);
            }
        }
    }
    if helpers.is_empty() {
        return Ok(());
    }
    helpers.sort_unstable();
    let mut helper_ids: Vec<(SwitchHelper, u32)> = Vec::with_capacity(helpers.len());
    for h in helpers {
        while e.buf.len() % 16 != 0 {
            e.w(BRK0);
        }
        let start = e.pos();
        emit_a64_helper(e, h);
        let id = layouts.len() as u32;
        layouts.push(FuncLayout {
            start,
            len: e.pos() - start,
            safepoint_pcs: Vec::new(),
        });
        helper_ids.push((h, id));
    }
    let mut kept = Vec::with_capacity(relocs.len());
    for reloc in core::mem::take(relocs) {
        if let Some(h) = SwitchHelper::parse(&reloc.symbol) {
            let func = lookup_helper_u32(&helper_ids, h)
                .ok_or_else(|| enc_err("missing AArch64 switch helper"))?;
            fixups.push(FuncFixup {
                pos: reloc.offset,
                func,
            });
        } else {
            kept.push(reloc);
        }
    }
    *relocs = kept;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{SMALL_SHIFT, TAG_ATOM, TAG_SMALL};
    use crate::encode::encode_program;
    use crate::lower_rt::{lower_function, LowProgram};
    use crate::mach::select_and_validate;
    use crate::ssa::{
        verify_function, BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaInstr, SsaTerm,
        SwitchCase, SwitchKey, SwitchKind, ValId, ValType,
    };
    use crate::Target;
    use alloc::vec;

    fn wrap_low(f: SsaFunction) -> LowProgram {
        verify_function(&f).expect("valid SSA");
        LowProgram {
            atom_table: vec![String::from("test"), String::from("sw")],
            functions: vec![lower_function(&f).expect("lower")],
            exports: vec![],
            literals: vec![],
            on_load: vec![],
            records: vec![],
        }
    }

    fn make_const_ret_switch_prog(signed_keys: bool, wide_vals: bool) -> LowProgram {
        let mut blocks = Vec::new();
        let mut val_types = vec![ValType::Term]; // v0 = param
        let mut cases = Vec::new();

        let keys: [SwitchKey; 6] = if signed_keys {
            [
                SwitchKey::Small(-500),
                SwitchKey::Small(-10),
                SwitchKey::Small(0),
                SwitchKey::Small(7),
                SwitchKey::Small(1024),
                SwitchKey::Small(-10), // duplicate key: must keep first occurrence!
            ]
        } else {
            [
                SwitchKey::Atom(10),
                SwitchKey::Atom(200),
                SwitchKey::Atom(5),
                SwitchKey::Atom(4000),
                SwitchKey::Atom(100),
                SwitchKey::Atom(5), // duplicate key: must keep first occurrence!
            ]
        };

        blocks.push(SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs: vec![],
            term: SsaTerm::Return(vec![ValId(0)]),
        });

        for (i, key) in keys.iter().enumerate() {
            let v = ValId(val_types.len() as u32);
            val_types.push(ValType::Term);
            let instr = if wide_vals {
                SsaInstr::ConstSmall {
                    dst: v,
                    val: (1i64 << 40) + (i as i64) * 13,
                }
            } else if i % 2 == 0 {
                SsaInstr::ConstSmall { dst: v, val: (i as i64) * 10 - 20 }
            } else {
                SsaInstr::ConstAtom { dst: v, atom_id: (i as u32) + 1 }
            };
            let bid = BlockId(blocks.len() as u32);
            blocks.push(SsaBlock {
                id: bid,
                params: vec![],
                instrs: vec![instr],
                term: SsaTerm::Return(vec![v]),
            });
            cases.push(SwitchCase { key: *key, target: bid, args: vec![] });
        }

        let def_v = ValId(val_types.len() as u32);
        val_types.push(ValType::Term);
        let def_bid = BlockId(blocks.len() as u32);
        blocks.push(SsaBlock {
            id: def_bid,
            params: vec![],
            instrs: vec![SsaInstr::ConstNil { dst: def_v }],
            term: SsaTerm::Return(vec![def_v]),
        });

        blocks[0].term = SsaTerm::Switch {
            val: ValId(0),
            kind: SwitchKind::Exact,
            cases,
            default: def_bid,
            default_args: vec![],
        };

        wrap_low(SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            val_types,
            blocks,
        })
    }

    fn make_single_join_value_switch_prog() -> LowProgram {
        // 5 cases all branching to BlockId(1) with a single constant arg -> Mode B Value table.
        let mut val_types = vec![ValType::Term, ValType::Term]; // v0 = key, v1 = x
        let mut entry_instrs = Vec::new();
        let mut cases = Vec::new();
        let join_param = ValId(2);
        val_types.push(ValType::Term);
        let res = ValId(3);
        val_types.push(ValType::Term);
        let def_arg = ValId(4);
        val_types.push(ValType::Term);
        entry_instrs.push(SsaInstr::ConstSmall { dst: def_arg, val: 0 });

        for (i, atom_id) in [3u32, 9, 27, 81, 243].iter().enumerate() {
            let c = ValId(val_types.len() as u32);
            val_types.push(ValType::Term);
            entry_instrs.push(SsaInstr::ConstSmall { dst: c, val: (i as i64 + 1) * 7 });
            cases.push(SwitchCase {
                key: SwitchKey::Atom(*atom_id),
                target: BlockId(1),
                args: vec![c],
            });
        }

        let blocks = vec![
            SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0), ValId(1)],
                instrs: entry_instrs,
                term: SsaTerm::Switch {
                    val: ValId(0),
                    kind: SwitchKind::Exact,
                    cases,
                    default: BlockId(1),
                    default_args: vec![def_arg],
                },
            },
            SsaBlock {
                id: BlockId(1),
                params: vec![join_param],
                instrs: vec![SsaInstr::Add {
                    dst: res,
                    lhs: ValId(1),
                    rhs: join_param,
                    overflow: None,
                }],
                term: SsaTerm::Return(vec![res]),
            },
        ];

        wrap_low(SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Term],
            ret_types: vec![ValType::Term],
            val_types,
            blocks,
        })
    }

    fn make_bsearch_switch_prog(signed_keys: bool) -> LowProgram {
        let mut blocks = Vec::new();
        let mut val_types = vec![ValType::Term, ValType::Term]; // v0 = key, v1 = x
        let mut cases = Vec::new();

        blocks.push(SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0), ValId(1)],
            instrs: vec![],
            term: SsaTerm::Return(vec![ValId(1)]),
        });

        let keys: [SwitchKey; 14] = if signed_keys {
            [
                SwitchKey::Small(-50000),
                SwitchKey::Small(-10000),
                SwitchKey::Small(-5000),
                SwitchKey::Small(-1000),
                SwitchKey::Small(-100),
                SwitchKey::Small(-10),
                SwitchKey::Small(-1),
                SwitchKey::Small(50),
                SwitchKey::Small(500),
                SwitchKey::Small(2000),
                SwitchKey::Small(5000),
                SwitchKey::Small(20000),
                SwitchKey::Small(50000),
                SwitchKey::Small(99999),
            ]
        } else {
            [
                SwitchKey::Atom(10),
                SwitchKey::Atom(25),
                SwitchKey::Atom(50),
                SwitchKey::Atom(75),
                SwitchKey::Atom(100),
                SwitchKey::Atom(250),
                SwitchKey::Atom(500),
                SwitchKey::Atom(750),
                SwitchKey::Atom(1000),
                SwitchKey::Atom(2500),
                SwitchKey::Atom(5000),
                SwitchKey::Atom(7500),
                SwitchKey::Atom(10000),
                SwitchKey::Atom(50000),
            ]
        };

        for (i, key) in keys.iter().enumerate() {
            let c = ValId(val_types.len() as u32);
            val_types.push(ValType::Term);
            let res = ValId(val_types.len() as u32);
            val_types.push(ValType::Term);
            let bid = BlockId(blocks.len() as u32);
            blocks.push(SsaBlock {
                id: bid,
                params: vec![],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: c, val: (i as i64) + 1 },
                    SsaInstr::Add { dst: res, lhs: ValId(1), rhs: c, overflow: None },
                ],
                term: SsaTerm::Return(vec![res]),
            });
            cases.push(SwitchCase { key: *key, target: bid, args: vec![] });
        }

        let def_bid = BlockId(blocks.len() as u32);
        blocks.push(SsaBlock {
            id: def_bid,
            params: vec![],
            instrs: vec![],
            term: SsaTerm::Return(vec![ValId(1)]),
        });

        blocks[0].term = SsaTerm::Switch {
            val: ValId(0),
            kind: SwitchKind::Exact,
            cases,
            default: def_bid,
            default_args: vec![],
        };

        wrap_low(SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Term],
            ret_types: vec![ValType::Term],
            val_types,
            blocks,
        })
    }

    #[test]
    fn value_and_bsearch_tables_select_dedup_and_encode_on_both_arches() {
        let targets = [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64];
        for (signed, wide) in [(false, false), (true, false), (false, true), (true, true)] {
            let prog = make_const_ret_switch_prog(signed, wide);
            for target in targets {
                let mach = select_and_validate(&prog, target, &[]).expect("select value switch");
                let jt = &mach.functions[0].jump_tables;
                assert_eq!(jt.len(), 1, "expected 1 value jump table");
                assert_eq!(jt[0].keys.len(), 5, "duplicate key must be deduplicated");
                match jt[0].kind {
                    SwitchTableKind::Value { signed: s, val_kind } => {
                        assert_eq!(s, signed);
                        if wide {
                            assert_eq!(val_kind, SwitchValKind::U64);
                        }
                    }
                    other => panic!("expected Value table, got {other:?}"),
                }
                let dup_key = if signed {
                    ((-10i64 << SMALL_SHIFT) | TAG_SMALL as i64) as u32
                } else {
                    (5u32 << 6) | TAG_ATOM as u32
                };
                let pos = jt[0].keys.iter().position(|&k| k == dup_key).expect("dup key present");
                if wide {
                    let expected_i = if signed { 1i64 } else { 2i64 };
                    let expected =
                        (((1i64 << 40) + expected_i * 13) << SMALL_SHIFT) as u64 | TAG_SMALL;
                    assert_eq!(jt[0].values[pos], expected);
                }
                let encoded = encode_program(&mach, target).expect("encode value switch");
                assert!(
                    encoded.relocs.iter().all(|r| !r.symbol.starts_with(PREFIX)),
                    "all $beamc.sw.* relocs must be resolved internally on {target:?}"
                );
            }
        }

        // Mode B: single-join constant-arg Value table.
        let join_prog = make_single_join_value_switch_prog();
        for target in targets {
            let mach = select_and_validate(&join_prog, target, &[]).expect("select mode-b value switch");
            let jt = &mach.functions[0].jump_tables;
            assert_eq!(jt.len(), 1);
            assert_eq!(
                jt[0].kind,
                SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::U32 }
            );
            assert_eq!(jt[0].keys.len(), 5);
            let encoded = encode_program(&mach, target).expect("encode mode-b value switch");
            assert!(encoded.relocs.iter().all(|r| !r.symbol.starts_with(PREFIX)));
        }

        for signed in [false, true] {
            let prog = make_bsearch_switch_prog(signed);
            for target in targets {
                let mach = select_and_validate(&prog, target, &[]).expect("select bsearch switch");
                let jt = &mach.functions[0].jump_tables;
                assert_eq!(jt.len(), 1, "expected 1 bsearch jump table");
                assert_eq!(jt[0].keys.len(), 14);
                assert_eq!(jt[0].targets.len(), 15);
                assert_eq!(jt[0].kind, SwitchTableKind::BSearch { signed });
                let encoded = encode_program(&mach, target).expect("encode bsearch switch");
                assert!(
                    encoded.relocs.iter().all(|r| !r.symbol.starts_with(PREFIX)),
                    "all $beamc.sw.* relocs must be resolved internally on {target:?}"
                );
            }
        }
    }

    #[test]
    fn x64_site_and_helpers_emit_exact_machine_code() {
        let bsearch_table = JumpTable {
            dispatch: 0,
            targets: vec![1, 2],
            kind: SwitchTableKind::BSearch { signed: false },
            keys: vec![42],
            values: vec![],
        };
        let mut e = X86Emitter::new();
        let mut relocs = Vec::new();
        let start = emit_x64_site(&mut e, &mut relocs, &bsearch_table);
        assert_eq!(start, 12);
        assert_eq!(
            &e.buf[..12],
            &[0x4C, 0x8D, 0x15, 0x05, 0x00, 0x00, 0x00, 0xE9, 0x00, 0x00, 0x00, 0x00]
        );

        let value_table = JumpTable {
            dispatch: 0,
            targets: vec![1, 2],
            kind: SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::U32 },
            keys: vec![42],
            values: vec![99],
        };
        let mut e = X86Emitter::new();
        let mut relocs = Vec::new();
        let start = emit_x64_site(&mut e, &mut relocs, &value_table);
        assert_eq!(start, 12);
        assert_eq!(
            &e.buf[..23],
            &[
                0x4C, 0x8D, 0x15, 0x10, 0x00, 0x00, 0x00,
                0xE8, 0x00, 0x00, 0x00, 0x00,
                0x0F, 0x83, 0x00, 0x00, 0x00, 0x00,
                0xE9, 0x00, 0x00, 0x00, 0x00,
            ]
        );

        let mut e = X86Emitter::new();
        emit_x64_helper(&mut e, SwitchHelper::BSearchU32);
        assert_eq!(
            e.buf,
            &[
                0x51, 0x52, 0x41, 0x52,
                0x4C, 0x89, 0xD1,
                0x44, 0x8B, 0x11,
                0x48, 0x83, 0xC1, 0x08,
                0x41, 0x83, 0xFA, 0x01,
                0x76, 0x19,
                0x44, 0x89, 0xD2, 0xD1, 0xEA,
                0x44, 0x39, 0x1C, 0xD1,
                0x77, 0x09,
                0x48, 0x8D, 0x0C, 0xD1,
                0x41, 0x29, 0xD2,
                0xEB, 0xE6,
                0x41, 0x89, 0xD2,
                0xEB, 0xE1,
                0x44, 0x39, 0x19,
                0x75, 0x12,
                0x4C, 0x63, 0x51, 0x04,
                0x49, 0x01, 0xCA,
                0x48, 0x83, 0xC4, 0x08,
                0x5A, 0x59,
                0x41, 0xFF, 0xE2, 0x0F, 0x0B,
                0x59,
                0x4C, 0x63, 0x51, 0x04,
                0x48, 0x83, 0xC1, 0x04,
                0x49, 0x01, 0xCA,
                0x5A, 0x59,
                0x41, 0xFF, 0xE2, 0x0F, 0x0B,
            ]
        );
    }
}
