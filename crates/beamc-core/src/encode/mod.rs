//! V7: Pure Rust x86-64 & AArch64 machine code encoders + metadata tables (Track 2: opus-backend).
//!
//! Output (`CompiledProgram`) is object-format neutral: `.text` bytes, `.rodata` bytes (pure data),
//! `relro` bytes (data with absolute relocations, emitted as `.data.rel.ro` / `__DATA,__const`),
//! relocations against named symbols, and symbol definitions. `beamc-driver` turns it into
//! ELF64 or Mach-O relocatable objects.
//!
//! Static tables (all little-endian, 8-byte aligned, symbol names without the Mach-O `_` prefix):
//! - `beamc_atom_table` (rodata): `u32 count, u32 0`, then `count × {u32 offset, u32 len}` into the
//!   string blob that follows the entries.
//! - `beamc_export_table` (rodata): a header and 24-byte entries sorted by module, function and
//!   arity. Code, C-ABI wrapper and x-entry are offsets from `beamc_code_start`; absent wrappers
//!   and x-entries use zero.
//! - `beamc_literals` (relro) and `beamc_pure_literals` (rodata): static literal objects.
//! - `beamc_record_table` (rodata): a header, `count × {u32 mod, u32 name, u32 exported,
//!   u32 nfields, u32 first_field, u32 0}`, then fields `{u32 atom, u32 has_default, u64 term}`.
//! - `beamc_on_load_table` (rodata): a header followed by module IDs and x-entry offsets.
//! - `beamc_prim_table` (rodata): `u32 count, u32 0`, `count × {u32 opcode, u32 payload_off,
//!   u32 payload_len, u32 0}`, payload blob (see `serialize_prim`); indexed by the `desc`
//!   argument of `beamrt_prim(ctx, desc, nargs)`.
//! - `beamc_stackmap_table` (rodata): `u32 count, u32 nroots`, then `count × {u32 pc_offset,
//!   u16 frame_size, u16 nroots, u32 first_root, u32 0}` sorted by `pc_offset`, then
//!   `nroots × {u8 loc_kind, u8 root_kind, i16 reg_or_slot}`.
//! - `beamc_pcln_table` (rodata): PC-sorted line rows, a sparse array of inline parents,
//!   and an MFA per run of rows. The table ends with sorted unique module IDs.
//!
//! `pc_offset`s are relative to the `beamc_code_start` symbol (offset 0 of `.text`); a StackMap
//! `pc_offset` is the return address of the call (`ctx.saved_pc` for runtime calls), and every
//! StackSlot root is an `sp`-relative byte offset in the frame of that pc.

// The Aeneas-extractable subset is written on purpose with explicit `while` loops, `match`
// instead of `Option` combinators, comparisons instead of `Range::contains`, and `Vec::resize`.
#![allow(
    clippy::slow_vector_initialization,
    clippy::manual_range_contains,
    clippy::manual_map,
    clippy::manual_filter,
    clippy::manual_is_multiple_of,
    clippy::manual_div_ceil,
    clippy::match_like_matches_macro,
    clippy::collapsible_match,
    clippy::implicit_saturating_add,
    clippy::needless_range_loop,
    clippy::too_many_arguments
)]

pub mod aarch64;
pub mod x86_64;

use crate::abi::{self, PclnEntry, StackMapEntry};
use crate::abi::{
    encode_atom, encode_small, make_header, HDR_BIGNUM_NEG, HDR_BIGNUM_POS, HDR_EXPORT, HDR_FLOAT,
    HDR_HEAP_BIN, HDR_MAP, HDR_NATIVE_RECORD, HDR_TUPLE, TAG_PRIMARY_BOXED, TAG_PRIMARY_LIST,
    TERM_NIL, TERM_THE_NON_VALUE,
};
use crate::mach::{MachOp, PhysMachFunction, PhysMachProgram, SymRef, SYM_XRET};
use crate::ssa::{BsKind, CmpOp, FloatOp, LitNode, PrimOp, RecordRef, TypeTest};
use crate::{CompileError, Target};
use alloc::string::String;
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocKind {
    /// x86-64 `call rel32` / `jmp rel32` to a symbol (`R_X86_64_PLT32`, addend -4).
    X86PcRel32,
    /// x86-64 PC-relative data reference (`R_X86_64_PC32`, addend -4).
    X86Pc32,
    /// AArch64 `bl`/`b` (`R_AARCH64_CALL26` / `ARM64_RELOC_BRANCH26`).
    AArch64Call26,
    /// AArch64 `adrp` (`R_AARCH64_ADR_PREL_PG_HI21` / `ARM64_RELOC_PAGE21`).
    AArch64AdrpPage21,
    /// AArch64 `add #lo12` (`R_AARCH64_ADD_ABS_LO12_NC` / `ARM64_RELOC_PAGEOFF12`).
    AArch64AddLo12,
    /// 64-bit absolute address (`R_X86_64_64` / `R_AARCH64_ABS64` / `ARM64_RELOC_UNSIGNED`).
    Abs64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Relocation {
    pub offset: u32,
    pub symbol: String,
    pub kind: RelocKind,
    pub addend: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymSection {
    Text,
    Rodata,
    Relro,
}

/// A symbol defined by the compiled program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefinedSymbol {
    pub name: String,
    pub section: SymSection,
    pub offset: u32,
    pub size: u32,
    pub global: bool,
    pub is_func: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledFunc {
    pub symbol: String,
    pub mod_atom: u32,
    pub fun_atom: u32,
    pub arity: u16,
    pub text_offset: u32,
    pub text_len: u32,
    /// Code-relative x-entry offset, or zero when this function has no x-entry.
    pub xentry: u32,
    /// C-ABI entry wrapper (`uint64_t sym(ProcessCtx*, args...)`), when generated.
    pub cabi_symbol: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledProgram {
    pub target: Target,
    pub atom_table: Vec<String>,
    pub text: Vec<u8>,
    /// Relocations applied to `.text`.
    pub relocs: Vec<Relocation>,
    pub funcs: Vec<CompiledFunc>,
    pub rodata: Vec<u8>,
    pub relro: Vec<u8>,
    /// Relocations applied to `relro`.
    pub relro_relocs: Vec<Relocation>,
    pub symbols: Vec<DefinedSymbol>,
    pub stack_maps: Vec<StackMapEntry>,
    pub pcln: Vec<PclnEntry>,
}

pub fn encode_program(
    prog: &PhysMachProgram,
    target: Target,
) -> Result<CompiledProgram, CompileError> {
    match target {
        Target::LinuxX86_64 => x86_64::encode(prog),
        Target::LinuxAArch64 | Target::MacOSAArch64 => aarch64::encode(prog, target),
    }
}

/// The machine code of one function, encoded on its own (Track 8B): positions (`text`
/// offsets of relocations, call fixups and safepoint pcs, `layout.start == 0`) are relative to
/// the function's first byte, which is 16-byte aligned in the final `.text`. Encoding a
/// function reads only the function, the read-only program context and its `prim_base`, so
/// functions can be encoded independently (and concurrently by the driver) and then laid out
/// by `assemble_program`; `encode_program` is exactly `encode_function_code` for every
/// function in order followed by `assemble_program`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncCode {
    pub text: Vec<u8>,
    pub relocs: Vec<Relocation>,
    pub func_fixups: Vec<FuncFixup>,
    /// x86-64 `lea rip` references to x-entries / `beamc_xret` (AArch64: always empty).
    pub sym_fixups: Vec<(u32, SymRef)>,
    pub layout: FuncLayout,
    pub meta: FuncMeta,
}

/// A function's symbol and its StackMap / Pcln entries (pcs relative to the function's
/// start until `assemble_functions` places it; Pcln starts with the function-entry row).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncMeta {
    pub symbol: String,
    pub stack_maps: Vec<StackMapEntry>,
    pub pcln: Vec<PclnEntry>,
    /// Some safepoint has no emitted call (reported by `finish_program`).
    pub missing_safepoint: bool,
}

/// Whole-program facts every function's encoding reads: `prim_bases` and `export_index`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodeCtx {
    pub prim_bases: Vec<u32>,
    pub exports: Vec<u32>,
}

pub fn encode_context(prog: &PhysMachProgram) -> EncodeCtx {
    EncodeCtx {
        prim_bases: prim_bases(prog),
        exports: export_index(prog),
    }
}

/// Placeholder `FuncMeta` (filled by `encode_function_code`).
pub fn empty_meta() -> FuncMeta {
    FuncMeta {
        symbol: String::new(),
        stack_maps: Vec::new(),
        pcln: Vec::new(),
        missing_safepoint: false,
    }
}

/// Encode function `fi` of `prog` on its own.
pub fn encode_function_code(
    prog: &PhysMachProgram,
    ctx: &EncodeCtx,
    fi: usize,
    target: Target,
) -> Result<FuncCode, CompileError> {
    if fi >= prog.functions.len() || fi >= ctx.prim_bases.len() || fi >= ctx.exports.len() {
        return Err(enc_err("function index out of range"));
    }
    let r = match target {
        Target::LinuxX86_64 => x86_64::encode_function_code(prog, fi, ctx.prim_bases[fi]),
        Target::LinuxAArch64 | Target::MacOSAArch64 => {
            aarch64::encode_function_code(prog, fi, ctx.prim_bases[fi])
        }
    };
    match r {
        Ok(mut c) => {
            c.meta = function_meta(prog, fi, ctx.exports[fi] != u32::MAX, &c.layout);
            Ok(c)
        }
        Err(e) => Err(e),
    }
}

/// Symbol, StackMap and Pcln entries of function `fi` from its layout: the entry row, then
/// one StackMap + Pcln row per safepoint in pc order (safepoint pcs are emitted in increasing
/// order except that cold paths follow the main body; insertion sort, stable).
pub fn function_meta(
    prog: &PhysMachProgram,
    fi: usize,
    exported: bool,
    lay: &FuncLayout,
) -> FuncMeta {
    let f = &prog.functions[fi];
    let mut m = FuncMeta {
        symbol: func_symbol(prog, f, exported),
        stack_maps: Vec::with_capacity(f.safepoints.len()),
        pcln: Vec::with_capacity(f.safepoints.len() + 1),
        missing_safepoint: false,
    };
    m.pcln.push(PclnEntry {
        pc_offset: lay.start,
        mod_atom: f.mod_atom,
        fun_atom: f.fun_atom,
        arity: f.arity,
        line: 0,
        inline_parent: -1,
    });
    let mut k = 0;
    while k < f.safepoints.len() {
        if lay.safepoint_pcs[k] == u32::MAX {
            m.missing_safepoint = true;
        }
        k += 1;
    }
    let mut order: Vec<usize> = Vec::new();
    k = 0;
    while k < f.safepoints.len() {
        let mut pos = order.len();
        order.push(k);
        while pos > 0 && lay.safepoint_pcs[order[pos - 1]] > lay.safepoint_pcs[k] {
            order[pos] = order[pos - 1];
            pos -= 1;
        }
        order[pos] = k;
        k += 1;
    }
    k = 0;
    while k < order.len() {
        let si = order[k];
        let pc = lay.safepoint_pcs[si];
        m.stack_maps.push(StackMapEntry {
            pc_offset: pc,
            frame_size: f.frame_size as u16,
            roots: f.safepoints[si].roots.clone(),
        });
        m.pcln.push(PclnEntry {
            pc_offset: pc,
            mod_atom: f.mod_atom,
            fun_atom: f.fun_atom,
            arity: f.arity,
            line: f.safepoints[si].line,
            inline_parent: -1,
        });
        k += 1;
    }
    m
}

/// Lay out the per-function code of every function of `prog` (in function order) and emit
/// the wrappers, x-entries, `beamc_xret`, call fixups and static tables.
pub fn assemble_program(
    prog: &PhysMachProgram,
    target: Target,
    codes: Vec<FuncCode>,
) -> Result<CompiledProgram, CompileError> {
    if codes.len() != prog.functions.len() {
        return Err(enc_err("one encoded body per function expected"));
    }
    match target {
        Target::LinuxX86_64 => x86_64::assemble_code(prog, codes),
        Target::LinuxAArch64 | Target::MacOSAArch64 => {
            aarch64::assemble_code(prog, target, codes)
        }
    }
}

/// Text being assembled from per-function code (see `FuncCode`), with absolute positions.
pub struct Assembly {
    pub text: Vec<u8>,
    pub relocs: Vec<Relocation>,
    pub func_fixups: Vec<FuncFixup>,
    pub sym_fixups: Vec<(u32, SymRef)>,
    pub layouts: Vec<FuncLayout>,
    pub metas: Vec<FuncMeta>,
}

/// Append every function's code at the next 16-byte boundary (padding with the 4-byte
/// pattern `fill`, e.g. `int3` ×4 or `brk #0`), relocating its positions; the same bytes the
/// whole-program encoders produce when they emit the functions back to back.
pub fn assemble_functions(mut codes: Vec<FuncCode>, fill: [u8; 4]) -> Assembly {
    let mut total = 0usize;
    let mut i = 0;
    while i < codes.len() {
        total += codes[i].text.len() + 15;
        i += 1;
    }
    let mut a = Assembly {
        text: Vec::with_capacity(total),
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        sym_fixups: Vec::new(),
        layouts: Vec::with_capacity(codes.len()),
        metas: Vec::with_capacity(codes.len()),
    };
    i = 0;
    while i < codes.len() {
        while a.text.len() % 16 != 0 {
            let k = a.text.len() % 4;
            a.text.push(fill[k]);
        }
        let base = a.text.len() as u32;
        let c = &mut codes[i];
        a.text.extend_from_slice(&c.text);
        let mut k = 0;
        while k < c.relocs.len() {
            c.relocs[k].offset += base;
            k += 1;
        }
        a.relocs.append(&mut c.relocs);
        k = 0;
        while k < c.func_fixups.len() {
            a.func_fixups.push(FuncFixup {
                pos: c.func_fixups[k].pos + base,
                func: c.func_fixups[k].func,
            });
            k += 1;
        }
        k = 0;
        while k < c.sym_fixups.len() {
            a.sym_fixups.push((c.sym_fixups[k].0 + base, c.sym_fixups[k].1));
            k += 1;
        }
        let mut pcs = core::mem::take(&mut c.layout.safepoint_pcs);
        k = 0;
        while k < pcs.len() {
            if pcs[k] != u32::MAX {
                pcs[k] += base;
            }
            k += 1;
        }
        a.layouts.push(FuncLayout {
            start: c.layout.start + base,
            len: c.layout.len,
            safepoint_pcs: pcs,
        });
        let mut m = FuncMeta {
            symbol: core::mem::take(&mut c.meta.symbol),
            stack_maps: core::mem::take(&mut c.meta.stack_maps),
            pcln: core::mem::take(&mut c.meta.pcln),
            missing_safepoint: c.meta.missing_safepoint,
        };
        k = 0;
        while k < m.stack_maps.len() {
            m.stack_maps[k].pc_offset = m.stack_maps[k].pc_offset.wrapping_add(base);
            k += 1;
        }
        k = 0;
        while k < m.pcln.len() {
            m.pcln[k].pc_offset = m.pcln[k].pc_offset.wrapping_add(base);
            k += 1;
        }
        a.metas.push(m);
        i += 1;
    }
    a
}

pub(crate) fn enc_err(msg: &str) -> CompileError {
    CompileError::new("encode", String::from(msg))
}

// ---------------------------------------------------------------------------------------------
// Symbol naming.
// ---------------------------------------------------------------------------------------------

fn hex_digit(n: u8) -> char {
    if n < 10 {
        (b'0' + n) as char
    } else {
        (b'a' + n - 10) as char
    }
}

/// Append `s`, escaping every byte outside `[A-Za-z0-9]` as `_xx` (so `__` never occurs).
pub fn mangle_into(out: &mut String, s: &str) {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        let plain =
            (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z') || (c >= b'0' && c <= b'9');
        if plain {
            out.push(c as char);
        } else {
            out.push('_');
            out.push(hex_digit(c >> 4));
            out.push(hex_digit(c & 15));
        }
        i += 1;
    }
}

pub fn push_u64_dec(out: &mut String, v: u64) {
    let mut digits: Vec<u8> = Vec::new();
    let mut x = v;
    if x == 0 {
        digits.push(b'0');
    }
    while x > 0 {
        digits.push(b'0' + (x % 10) as u8);
        x /= 10;
    }
    let mut i = digits.len();
    while i > 0 {
        i -= 1;
        out.push(digits[i] as char);
    }
}

fn atom_name_into(out: &mut String, atoms: &[String], id: u32) {
    if (id as usize) < atoms.len() {
        mangle_into(out, &atoms[id as usize]);
    } else {
        out.push('a');
        push_u64_dec(out, id as u64);
    }
}

/// `beam__<mod>__<fun>__<arity>` for exported functions, `...__f<id>` for all others.
pub fn func_symbol(prog: &PhysMachProgram, f: &PhysMachFunction, exported: bool) -> String {
    let mut s = String::from("beam__");
    atom_name_into(&mut s, &prog.atom_table, f.mod_atom);
    s.push_str("__");
    atom_name_into(&mut s, &prog.atom_table, f.fun_atom);
    s.push_str("__");
    push_u64_dec(&mut s, f.arity as u64);
    if !exported {
        s.push_str("__f");
        push_u64_dec(&mut s, f.id.0 as u64);
    }
    s
}

/// `beamc_cabi__<mod>__<fun>__<arity>`.
pub fn cabi_symbol(prog: &PhysMachProgram, f: &PhysMachFunction) -> String {
    let mut s = String::from("beamc_cabi__");
    atom_name_into(&mut s, &prog.atom_table, f.mod_atom);
    s.push_str("__");
    atom_name_into(&mut s, &prog.atom_table, f.fun_atom);
    s.push_str("__");
    push_u64_dec(&mut s, f.arity as u64);
    s
}

/// `export_index(prog)[fi]`: index into `prog.exports` of the first export naming function
/// `fi` (`u32::MAX`: none), i.e. `export_of` for every function in one O(F + E) pass.
pub fn export_index(prog: &PhysMachProgram) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    out.resize(prog.functions.len(), u32::MAX);
    let mut i = 0;
    while i < prog.exports.len() {
        let f = prog.exports[i].3 .0 as usize;
        if f < out.len() && out[f] == u32::MAX {
            out[f] = i as u32;
        }
        i += 1;
    }
    out
}

/// `per_function[fi]`: whether some entry of `list` (`(function, start, len)`, e.g. the
/// x-entries) belongs to function `fi`.
pub fn has_entry(n: usize, list: &[(usize, u32, u32)]) -> Vec<bool> {
    let mut out: Vec<bool> = Vec::new();
    out.resize(n, false);
    let mut i = 0;
    while i < list.len() {
        if list[i].0 < n {
            out[list[i].0] = true;
        }
        i += 1;
    }
    out
}

/// Index into `prog.exports` of the export naming function `fi` (first match), if any.
pub fn export_of(prog: &PhysMachProgram, fi: usize) -> Option<usize> {
    let mut i = 0;
    let mut found = None;
    while i < prog.exports.len() {
        if found.is_none() && prog.exports[i].3 .0 as usize == fi {
            found = Some(i);
        }
        i += 1;
    }
    found
}

// ---------------------------------------------------------------------------------------------
// Little-endian helpers.
// ---------------------------------------------------------------------------------------------

pub fn put_u16(buf: &mut Vec<u8>, v: u16) {
    buf.push((v & 0xFF) as u8);
    buf.push((v >> 8) as u8);
}

pub fn put_u32(buf: &mut Vec<u8>, v: u32) {
    let mut i = 0;
    while i < 4 {
        buf.push(((v >> (8 * i)) & 0xFF) as u8);
        i += 1;
    }
}

pub fn put_u64(buf: &mut Vec<u8>, v: u64) {
    let mut i = 0;
    while i < 8 {
        buf.push(((v >> (8 * i)) & 0xFF) as u8);
        i += 1;
    }
}

// ---------------------------------------------------------------------------------------------
// ABI constants used by the per-op emitters (`{x86_64,aarch64}::emit_op`).
//
// The Lean proofs translate `crate::abi` / `crate::mach` items in their own `abi` slice, and a
// slice cannot re-translate them, so the `encode` slice reads these mirrors instead. Each one is
// checked equal to the ABI original at compile time (and by `rfl` in the proofs).
// ---------------------------------------------------------------------------------------------

pub const CTX_OFF_HEAP_TOP: i32 = 0x00;
pub const CTX_OFF_SCHED_OS_SP: i32 = 0x18;
pub const CTX_OFF_REDS_LEFT: i32 = 0x20;
pub const CTX_OFF_SAVED_PC: i32 = 0x50;
pub const CTX_OFF_SAVED_SP: i32 = 0x58;
/// x86-64 System V integer argument registers (`mach::X86_ARGS`).
pub const X86_ARGS: [u8; 6] = [7, 6, 2, 1, 8, 9];

const _: () = {
    assert!(CTX_OFF_HEAP_TOP == crate::abi::CTX_OFF_HEAP_TOP);
    assert!(CTX_OFF_SCHED_OS_SP == crate::abi::CTX_OFF_SCHED_OS_SP);
    assert!(CTX_OFF_REDS_LEFT == crate::abi::CTX_OFF_REDS_LEFT);
    assert!(CTX_OFF_SAVED_PC == crate::abi::CTX_OFF_SAVED_PC);
    assert!(CTX_OFF_SAVED_SP == crate::abi::CTX_OFF_SAVED_SP);
    let mut i = 0;
    while i < X86_ARGS.len() {
        assert!(X86_ARGS[i] == crate::mach::X86_ARGS[i]);
        i += 1;
    }
    assert!(X86_ARGS.len() == crate::mach::X86_ARGS.len());
};

pub fn patch_u32(buf: &mut [u8], pos: usize, v: u32) {
    let mut i = 0;
    while i < 4 {
        buf[pos + i] = ((v >> (8 * i)) & 0xFF) as u8;
        i += 1;
    }
}

pub fn read_u32(buf: &[u8], pos: usize) -> u32 {
    (buf[pos] as u32)
        | ((buf[pos + 1] as u32) << 8)
        | ((buf[pos + 2] as u32) << 16)
        | ((buf[pos + 3] as u32) << 24)
}

fn align_to(buf: &mut Vec<u8>, a: usize) {
    while buf.len() % a != 0 {
        buf.push(0);
    }
}

// ---------------------------------------------------------------------------------------------
// Shared per-program encoding state.
// ---------------------------------------------------------------------------------------------

/// Pending reference to a compiled function's entry (resolved after layout).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FuncFixup {
    pub pos: u32,
    pub func: u32,
}

/// Per-function code record collected by an architecture encoder.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncLayout {
    pub start: u32,
    pub len: u32,
    /// Return-address offsets indexed by safepoint index (`u32::MAX` = not emitted).
    pub safepoint_pcs: Vec<u32>,
}

/// Build symbols, StackMap/Pcln entries and the static tables once code layout is known.
pub fn finish_program(
    prog: &PhysMachProgram,
    target: Target,
    text: Vec<u8>,
    relocs: Vec<Relocation>,
    layouts: &[FuncLayout],
    wrappers: &[(usize, u32, u32)],
    xentries: &[(usize, u32, u32)],
    xret: (u32, u32),
    mut metas: Vec<FuncMeta>,
) -> Result<CompiledProgram, CompileError> {
    if metas.len() != prog.functions.len() || layouts.len() != prog.functions.len() {
        return Err(enc_err(
            "one layout and symbol table entry per function expected",
        ));
    }
    let mut symbols = Vec::new();
    let mut funcs = Vec::new();
    let mut stack_maps = Vec::new();
    let mut pcln = Vec::new();
    let mut modules = Vec::with_capacity(prog.functions.len());
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_CODE_START),
        section: SymSection::Text,
        offset: 0,
        size: 0,
        global: true,
        is_func: false,
    });
    let mut missing = false;
    let mut total_sm = 0;
    let mut total_pc = 0;
    let mut fi = 0;
    while fi < metas.len() {
        total_sm += metas[fi].stack_maps.len();
        total_pc += metas[fi].pcln.len();
        fi += 1;
    }
    stack_maps.reserve(total_sm);
    pcln.reserve(total_pc);
    let exp = export_index(prog);
    let mut xentry_offsets = Vec::new();
    xentry_offsets.resize(prog.functions.len(), 0);
    for &(index, offset, _) in xentries {
        if let Some(slot) = xentry_offsets.get_mut(index) {
            *slot = offset;
        }
    }
    let mut cabi_offsets = Vec::new();
    cabi_offsets.resize(prog.functions.len(), 0);
    // Wrappers are emitted in increasing function order: walk them with a cursor.
    let mut w = 0;
    while w + 1 < wrappers.len() {
        if wrappers[w].0 >= wrappers[w + 1].0 {
            missing = true;
        }
        w += 1;
    }
    if missing {
        return Err(enc_err("C-ABI wrappers out of function order"));
    }
    w = 0;
    fi = 0;
    while fi < prog.functions.len() {
        let f = &prog.functions[fi];
        let lay = &layouts[fi];
        let exported = exp[fi] != u32::MAX;
        let sym = core::mem::take(&mut metas[fi].symbol);
        let mut cabi = None;
        while w < wrappers.len() && wrappers[w].0 == fi {
            let cs = cabi_symbol(prog, f);
            symbols.push(DefinedSymbol {
                name: cs.clone(),
                section: SymSection::Text,
                offset: wrappers[w].1,
                size: wrappers[w].2,
                global: true,
                is_func: true,
            });
            cabi_offsets[fi] = wrappers[w].1;
            cabi = Some(cs);
            w += 1;
        }
        symbols.push(DefinedSymbol {
            name: sym.clone(),
            section: SymSection::Text,
            offset: lay.start,
            size: lay.len,
            global: exported,
            is_func: true,
        });
        funcs.push(CompiledFunc {
            symbol: sym,
            mod_atom: f.mod_atom,
            fun_atom: f.fun_atom,
            arity: f.arity,
            text_offset: lay.start,
            text_len: lay.len,
            xentry: xentry_offsets[fi],
            cabi_symbol: cabi,
        });
        modules.push(f.mod_atom);
        let m = &mut metas[fi];
        if m.missing_safepoint {
            missing = true;
        }
        stack_maps.append(&mut m.stack_maps);
        pcln.append(&mut m.pcln);
        fi += 1;
    }
    if missing {
        return Err(enc_err("safepoint without emitted call"));
    }
    // --- rodata: atom table, record table, stack maps, pcln.
    let mut rodata = Vec::new();
    let atom_off = rodata.len() as u32;
    TableHeader {
        count: prog.atom_table.len() as u32,
        extra: 0,
    }
    .write_to(&mut rodata);
    let mut blob_off = 0u32;
    let mut a = 0;
    while a < prog.atom_table.len() {
        let len = prog.atom_table[a].len() as u32;
        AtomTableEntry {
            offset: blob_off,
            len,
        }
        .write_to(&mut rodata);
        blob_off += len;
        a += 1;
    }
    a = 0;
    while a < prog.atom_table.len() {
        let bytes = prog.atom_table[a].as_bytes();
        let mut j = 0;
        while j < bytes.len() {
            rodata.push(bytes[j]);
            j += 1;
        }
        a += 1;
    }
    let atom_size = rodata.len() as u32 - atom_off;
    align_to(&mut rodata, 8);
    let sm_off = rodata.len() as u32;
    write_stack_maps(&stack_maps, &mut rodata)?;
    let sm_size = rodata.len() as u32 - sm_off;
    align_to(&mut rodata, 8);
    let pc_off = rodata.len() as u32;
    for &(module, _, _, fid) in &prog.exports {
        if xentry_offsets
            .get(fid.0 as usize)
            .is_some_and(|&off| off != 0)
        {
            modules.push(module);
        }
    }
    modules.sort_unstable();
    modules.dedup();
    write_pcln(&pcln, &modules, &mut rodata)?;
    let pc_size = rodata.len() as u32 - pc_off;
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_ATOM_TABLE),
        section: SymSection::Rodata,
        offset: atom_off,
        size: atom_size,
        global: true,
        is_func: false,
    });
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_STACKMAP_TABLE),
        section: SymSection::Rodata,
        offset: sm_off,
        size: sm_size,
        global: true,
        is_func: false,
    });
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_PCLN_TABLE),
        section: SymSection::Rodata,
        offset: pc_off,
        size: pc_size,
        global: true,
        is_func: false,
    });
    align_to(&mut rodata, 8);
    let export_offset = rodata.len() as u32;
    let mut exports = Vec::with_capacity(prog.exports.len());
    for &(mod_atom, fun_atom, arity, fid) in &prog.exports {
        let index = fid.0 as usize;
        let Some(func) = funcs.get(index) else {
            return Err(enc_err("export of unknown function"));
        };
        exports.push(CodeExportEntry {
            mod_atom,
            fun_atom,
            arity,
            code: func.text_offset,
            cabi: cabi_offsets[index],
            xentry: xentry_offsets[index],
        });
    }
    exports.sort_unstable_by_key(CodeExportEntry::key);
    if exports
        .windows(2)
        .any(|pair| pair[0].key() == pair[1].key())
    {
        return Err(enc_err("duplicate export"));
    }
    TableHeader {
        count: exports.len() as u32,
        extra: CODE_OFFSET_TABLE,
    }
    .write_to(&mut rodata);
    for entry in exports {
        entry.write_to(&mut rodata);
    }
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_EXPORT_TABLE),
        section: SymSection::Rodata,
        offset: export_offset,
        size: rodata.len() as u32 - export_offset,
        global: true,
        is_func: false,
    });
    align_to(&mut rodata, 8);
    let on_load_offset = rodata.len() as u32;
    TableHeader {
        count: prog.on_load.len() as u32,
        extra: ON_LOAD_MODULE_TABLE,
    }
    .write_to(&mut rodata);
    for fid in &prog.on_load {
        let index = fid.0 as usize;
        match xentry_offsets.get(index) {
            Some(&xentry) if xentry != 0 => OnLoadEntry {
                mod_atom: prog.functions[index].mod_atom,
                xentry,
            }
            .write_to(&mut rodata),
            _ => return Err(enc_err("on_load function without x-entry")),
        }
    }
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_ON_LOAD_TABLE),
        section: SymSection::Rodata,
        offset: on_load_offset,
        size: rodata.len() as u32 - on_load_offset,
        global: true,
        is_func: false,
    });

    let mut relro = Vec::new();
    let mut relro_relocs = Vec::new();
    let mut xi = 0;
    while xi < xentries.len() {
        symbols.push(DefinedSymbol {
            name: xentry_symbol_of(
                prog,
                xentries[xi].0,
                xentries[xi].0 < exp.len() && exp[xentries[xi].0] != u32::MAX,
            ),
            section: SymSection::Text,
            offset: xentries[xi].1,
            size: xentries[xi].2,
            global: false,
            is_func: true,
        });
        xi += 1;
    }
    symbols.push(DefinedSymbol {
        name: String::from(SYM_XRET),
        section: SymSection::Text,
        offset: xret.0,
        size: xret.1,
        global: true,
        is_func: true,
    });
    emit_data_tables(
        prog,
        &mut rodata,
        &mut relro,
        &mut relro_relocs,
        &mut symbols,
    )?;
    Ok(CompiledProgram {
        target,
        atom_table: prog.atom_table.clone(),
        text,
        relocs,
        funcs,
        rodata,
        relro,
        relro_relocs,
        symbols,
        stack_maps,
        pcln,
    })
}

fn root_key(root: &abi::StackMapRoot) -> u32 {
    let [lo, hi] = root.reg_or_slot.to_le_bytes();
    u32::from_le_bytes([root.loc_kind as u8, root.root_kind as u8, lo, hi])
}

fn write_stack_maps(entries: &[StackMapEntry], out: &mut Vec<u8>) -> Result<(), CompileError> {
    if entries.windows(2).any(|w| w[0].pc_offset >= w[1].pc_offset) {
        return Err(enc_err("stack map PCs must be strictly increasing"));
    }
    // Group likely matches by fingerprint, then share only exactly equal root slices.
    let mut sorted = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        if !entry.roots.is_empty() {
            let mut hash = 0u64;
            for root in &entry.roots {
                hash = (hash.rotate_left(5) ^ u64::from(root_key(root)))
                    .wrapping_mul(0x517c_c1b7_2722_0a95);
            }
            sorted.push((hash, index));
        }
    }
    sorted.sort_unstable_by_key(|&(hash, _)| hash);
    let mut roots = Vec::new();
    let mut first_roots = Vec::new();
    first_roots.resize(entries.len(), 0);
    let mut previous: &[abi::StackMapRoot] = &[];
    let mut first = 0;
    let root_size = core::mem::size_of::<StackMapTableRoot>();
    for (_, index) in sorted {
        let current = &entries[index].roots;
        if *current != previous {
            first = (roots.len() / root_size) as u32;
            for root in current {
                StackMapTableRoot {
                    loc_kind: root.loc_kind as u8,
                    root_kind: root.root_kind as u8,
                    reg_or_slot: root.reg_or_slot,
                }
                .write_to(&mut roots);
            }
            previous = current;
        }
        first_roots[index] = first;
    }
    TableHeader {
        count: entries.len() as u32,
        extra: (roots.len() / root_size) as u32,
    }
    .write_to(out);
    for (i, entry) in entries.iter().enumerate() {
        let root_count = u16::try_from(entry.roots.len())
            .map_err(|_| enc_err("too many roots at one safepoint"))?;
        StackMapTableEntry {
            pc_offset: entry.pc_offset,
            frame_size: entry.frame_size,
            root_count,
            first_root: first_roots[i],
            reserved: 0,
        }
        .write_to(out);
    }
    out.extend_from_slice(&roots);
    Ok(())
}

fn write_pcln(rows: &[PclnEntry], modules: &[u32], out: &mut Vec<u8>) -> Result<(), CompileError> {
    if rows.windows(2).any(|w| w[0].pc_offset > w[1].pc_offset) {
        return Err(enc_err("line table PCs out of order"));
    }
    let has_inline_parents = rows.iter().any(|row| row.inline_parent >= 0);
    let mut functions = Vec::new();
    let mut parents = Vec::new();
    let mut previous = None;
    let mut count = 0;
    let start = out.len();
    out.resize(
        start + size_of::<TableHeader>() + size_of::<PclnIndexHeader>(),
        0,
    );
    for row in rows {
        let function = (row.mod_atom, row.fun_atom, row.arity);
        if !has_inline_parents && previous == Some((function, row.line)) {
            continue;
        }
        if previous.is_none_or(|(last, _)| last != function) {
            functions.push(PclnFunction {
                first_row: count,
                mod_atom: row.mod_atom,
                fun_atom: row.fun_atom,
                arity: row.arity,
                reserved: 0,
            });
        }
        if row.inline_parent >= 0 {
            parents.push(PclnParent {
                row: count,
                parent: row.inline_parent,
            });
        }
        // If any inline parent exists, keep the original row indices and equal-PC order.
        PclnLine {
            pc_offset: row.pc_offset,
            line: row.line,
        }
        .write_to(out);
        previous = Some((function, row.line));
        count += 1;
    }
    patch_u32(out, start + offset_of!(TableHeader, count), count);
    patch_u32(
        out,
        start + offset_of!(TableHeader, extra),
        COMPACT_PCLN | modules.len() as u32,
    );
    let index = start + size_of::<TableHeader>();
    patch_u32(
        out,
        index + offset_of!(PclnIndexHeader, function_count),
        functions.len() as u32,
    );
    patch_u32(
        out,
        index + offset_of!(PclnIndexHeader, parent_count),
        parents.len() as u32,
    );
    for function in functions {
        function.write_to(out);
    }
    for parent in parents {
        parent.write_to(out);
    }
    for &module in modules {
        put_u32(out, module);
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Literal area, record table, primitive descriptors (relro / rodata).
// ---------------------------------------------------------------------------------------------

pub fn literal_symbol(n: u32) -> String {
    let mut s = String::from("beamc_lit_");
    push_u64_dec(&mut s, n as u64);
    s
}

/// `beamx__<mod>__<fun>__<arity>[__f<id>]`: x-entry (arguments in `ctx.x_regs`).
pub fn xentry_symbol(prog: &PhysMachProgram, fi: usize) -> String {
    xentry_symbol_of(prog, fi, export_of(prog, fi).is_some())
}

/// `xentry_symbol` given whether `fi` is exported (`export_index`).
pub fn xentry_symbol_of(prog: &PhysMachProgram, fi: usize, exported: bool) -> String {
    let f = &prog.functions[fi];
    let base = func_symbol(prog, f, exported);
    let mut s = String::from("beamx");
    let bytes = base.as_bytes();
    let mut i = 4; // skip "beam"
    while i < bytes.len() {
        s.push(bytes[i] as char);
        i += 1;
    }
    s
}

pub fn sym_ref_name(prog: &PhysMachProgram, r: SymRef) -> String {
    match r {
        SymRef::Literal(n) => literal_symbol(n),
        SymRef::XEntry(f) => xentry_symbol(prog, f as usize),
        SymRef::XRet => String::from(SYM_XRET),
    }
}

/// Static literal objects (BEAM heap layout, 8-byte words). `vals[i]` is the term of node `i`
/// when `is_ptr[i]` is false; otherwise the term is `area + ptr_off[i]` (offset includes the tag).
pub struct LitArea {
    pub words: Vec<u64>,
    /// `(word index, area-relative target offset incl. tag)` for every pointer word.
    pub relocs: Vec<(u32, u32)>,
    pub vals: Vec<u64>,
    pub is_ptr: Vec<bool>,
    pub ptr_off: Vec<u32>,
}

fn lit_child(a: &mut LitArea, parent: usize, c: u32) -> bool {
    let ci = c as usize;
    if ci >= parent {
        false
    } else {
        if a.is_ptr[ci] {
            a.relocs.push((a.words.len() as u32, a.ptr_off[ci]));
            a.words.push(0);
        } else {
            a.words.push(a.vals[ci]);
        }
        true
    }
}

fn lit_children(a: &mut LitArea, parent: usize, cs: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < cs.len() {
        if !lit_child(a, parent, cs[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn lit_obj_start(a: &mut LitArea, i: usize, tag: u64) {
    a.is_ptr[i] = true;
    a.ptr_off[i] = (a.words.len() as u32) * 8 + tag as u32;
}

/// Lay out the literal pool. Layouts (documented for `beamrt`):
/// Float `[hdr(FLOAT,1), bits]`; bignum `[hdr(BIGNUM_POS|NEG, n), limb0..]` (little-endian u64
/// limbs); tuple `[hdr(TUPLE,n), e..]`; cons `[head, tail]`; binary `[hdr(HEAP_BIN,1+w),
/// bit_size, bytes..]`; flatmap `[hdr(MAP,1+2n), n, keys.., values..]`; external fun
/// `[hdr(EXPORT,3), mod, fun, arity]`; native record `[hdr(NATIVE_RECORD,2+2n), mod, name,
/// field atoms.., values..]`.
pub fn build_literals(lits: &[LitNode]) -> Result<LitArea, CompileError> {
    let n = lits.len();
    let mut a = LitArea {
        words: Vec::new(),
        relocs: Vec::new(),
        vals: Vec::new(),
        is_ptr: Vec::new(),
        ptr_off: Vec::new(),
    };
    a.vals.resize(n, 0);
    a.is_ptr.resize(n, false);
    a.ptr_off.resize(n, 0);
    let mut ok = true;
    let mut i = 0;
    while i < n {
        match &lits[i] {
            LitNode::Small(v) => match encode_small(*v) {
                Some(b) => a.vals[i] = b,
                None => ok = false,
            },
            LitNode::Atom(x) => a.vals[i] = encode_atom(*x),
            LitNode::Nil => a.vals[i] = TERM_NIL,
            LitNode::FloatBits(b) => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                a.words.push(make_header(HDR_FLOAT, 1));
                a.words.push(*b);
            }
            LitNode::BigInt {
                negative,
                magnitude_le,
            } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                let nl = (magnitude_le.len() + 7) / 8;
                let st = if *negative {
                    HDR_BIGNUM_NEG
                } else {
                    HDR_BIGNUM_POS
                };
                a.words.push(make_header(st, nl as u64));
                let mut l = 0;
                while l < nl {
                    let mut w: u64 = 0;
                    let mut k = 0;
                    while k < 8 {
                        let bi = l * 8 + k;
                        if bi < magnitude_le.len() {
                            w |= (magnitude_le[bi] as u64) << (8 * k);
                        }
                        k += 1;
                    }
                    a.words.push(w);
                    l += 1;
                }
            }
            LitNode::Tuple(es) => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                a.words.push(make_header(HDR_TUPLE, es.len() as u64));
                if !lit_children(&mut a, i, es) {
                    ok = false;
                }
            }
            LitNode::Cons { head, tail } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_LIST);
                if !lit_child(&mut a, i, *head) || !lit_child(&mut a, i, *tail) {
                    ok = false;
                }
            }
            LitNode::Binary { bytes, bit_size } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                let nw = (bytes.len() + 7) / 8;
                a.words.push(make_header(HDR_HEAP_BIN, 1 + nw as u64));
                a.words.push(*bit_size);
                let mut l = 0;
                while l < nw {
                    let mut w: u64 = 0;
                    let mut k = 0;
                    while k < 8 {
                        let bi = l * 8 + k;
                        if bi < bytes.len() {
                            w |= (bytes[bi] as u64) << (8 * k);
                        }
                        k += 1;
                    }
                    a.words.push(w);
                    l += 1;
                }
            }
            LitNode::Map { keys, values } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                a.words
                    .push(make_header(HDR_MAP, 1 + 2 * keys.len() as u64));
                match encode_small((keys.len() as i64) << crate::abi_names::term_layout::MAP_KIND_SHIFT) {
                    Some(b) => a.words.push(b),
                    None => ok = false,
                }
                if keys.len() != values.len()
                    || !lit_children(&mut a, i, keys)
                    || !lit_children(&mut a, i, values)
                {
                    ok = false;
                }
            }
            LitNode::ExternalFun {
                mod_atom,
                fun_atom,
                arity,
            } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                a.words.push(make_header(HDR_EXPORT, 3));
                a.words.push(encode_atom(*mod_atom));
                a.words.push(encode_atom(*fun_atom));
                match encode_small(*arity as i64) {
                    Some(b) => a.words.push(b),
                    None => ok = false,
                }
            }
            LitNode::NativeRecord {
                mod_atom,
                name_atom,
                field_atoms,
                values,
            } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                a.words.push(make_header(
                    HDR_NATIVE_RECORD,
                    2 + 2 * field_atoms.len() as u64,
                ));
                a.words.push(encode_atom(*mod_atom));
                a.words.push(encode_atom(*name_atom));
                let mut k = 0;
                while k < field_atoms.len() {
                    a.words.push(encode_atom(field_atoms[k]));
                    k += 1;
                }
                if field_atoms.len() != values.len() || !lit_children(&mut a, i, values) {
                    ok = false;
                }
            }
        }
        i += 1;
    }
    if ok {
        Ok(a)
    } else {
        Err(enc_err(
            "malformed literal pool (child after parent, out-of-range small, or arity mismatch)",
        ))
    }
}

fn put_vec_u32(out: &mut Vec<u8>, vs: &[u32]) {
    put_u32(out, vs.len() as u32);
    let mut i = 0;
    while i < vs.len() {
        put_u32(out, vs[i]);
        i += 1;
    }
}

fn put_bytes_padded(out: &mut Vec<u8>, bs: &[u8]) {
    put_u32(out, bs.len() as u32);
    let mut i = 0;
    while i < bs.len() {
        out.push(bs[i]);
        i += 1;
    }
    while out.len() % 4 != 0 {
        out.push(0);
    }
}

fn put_record_ref(out: &mut Vec<u8>, r: &Option<RecordRef>) {
    match r {
        Some(x) => {
            put_u32(out, 1);
            put_u32(out, x.mod_atom);
            put_u32(out, x.name_atom);
        }
        None => {
            put_u32(out, 0);
            put_u32(out, 0);
            put_u32(out, 0);
        }
    }
}

pub fn type_test_code(t: TypeTest) -> u32 {
    match t {
        TypeTest::Integer => 0,
        TypeTest::Float => 1,
        TypeTest::Number => 2,
        TypeTest::Atom => 3,
        TypeTest::Pid => 4,
        TypeTest::Reference => 5,
        TypeTest::Port => 6,
        TypeTest::Nil => 7,
        TypeTest::Binary => 8,
        TypeTest::Bitstring => 9,
        TypeTest::List => 10,
        TypeTest::NonEmptyList => 11,
        TypeTest::Tuple => 12,
        TypeTest::Map => 13,
        TypeTest::Function => 14,
        TypeTest::Boolean => 15,
        TypeTest::AnyNativeRecord => 16,
    }
}

pub fn bs_kind_code(k: BsKind) -> u32 {
    match k {
        BsKind::Integer => 0,
        BsKind::Float => 1,
        BsKind::Binary => 2,
        BsKind::Utf8 => 3,
        BsKind::Utf16 => 4,
        BsKind::Utf32 => 5,
        BsKind::String => 6,
        BsKind::Append => 7,
        BsKind::PrivateAppend => 8,
    }
}

/// Primitive descriptor opcodes (stable; `PrimOp` declaration order starting at 1).
pub const PRIM_GET_EXCEPTION: u32 = 18;
pub const PRIM_CATCH_VALUE: u32 = 19;

/// Serialize a `PrimOp` payload (u32 little-endian fields; vectors are length-prefixed; byte
/// strings are length-prefixed and padded to 4). Returns the opcode.
pub fn serialize_prim(op: &PrimOp, out: &mut Vec<u8>) -> u32 {
    match op {
        PrimOp::TypeTest(t) => {
            put_u32(out, type_test_code(*t));
            1
        }
        PrimOp::IsFunctionArity => 2,
        PrimOp::TestArity(n) => {
            put_u32(out, *n);
            3
        }
        PrimOp::IsTaggedTuple { arity, tag_atom } => {
            put_u32(out, *arity);
            put_u32(out, *tag_atom);
            4
        }
        PrimOp::IsNativeRecord(r) => {
            put_u32(out, r.mod_atom);
            put_u32(out, r.name_atom);
            5
        }
        PrimOp::IsRecordAccessible => 6,
        PrimOp::Cmp(c) => {
            let code = match c {
                CmpOp::EqExact => 0,
                CmpOp::NeExact => 1,
                CmpOp::Eq => 2,
                CmpOp::Ne => 3,
                CmpOp::Lt => 4,
                CmpOp::Ge => 5,
            };
            put_u32(out, code);
            7
        }
        PrimOp::HasMapFields => 8,
        PrimOp::TupleSetElement { idx } => {
            put_u32(out, *idx);
            9
        }
        PrimOp::UpdateRecord {
            size,
            idxs,
            inplace,
        } => {
            put_u32(out, *size);
            put_u32(out, if *inplace { 1 } else { 0 });
            put_vec_u32(out, idxs);
            10
        }
        PrimOp::MapGetElements => 11,
        PrimOp::MapPutAssoc => 12,
        PrimOp::MapPutExact => 13,
        PrimOp::PutRecord {
            record,
            create,
            keys,
        } => {
            put_record_ref(out, record);
            put_u32(out, if *create { 1 } else { 0 });
            put_vec_u32(out, keys);
            14
        }
        PrimOp::GetRecordElements { keys } => {
            put_vec_u32(out, keys);
            15
        }
        PrimOp::GetRecordField { record, field } => {
            put_record_ref(out, record);
            put_u32(out, *field);
            16
        }
        PrimOp::GetException => PRIM_GET_EXCEPTION,
        PrimOp::CatchValue => PRIM_CATCH_VALUE,
        PrimOp::BuildStacktrace => 20,
        PrimOp::RawRaise => 21,
        PrimOp::ReRaise => 22,
        PrimOp::Raise { class } => {
            put_u64(out, *class);
            23
        }
        PrimOp::FloatFromTerm => 24,
        PrimOp::FloatUnbox => 25,
        PrimOp::FloatBox => 26,
        // Selected inline only (`mach::sel_float_arith` raises through `FloatArith(Mul)`,
        // `mach::sel_bif` calls the BIF): never in the table; an unknown opcode is `badarg`.
        PrimOp::FloatArith(FloatOp::Sqrt)
        | PrimOp::FloatArithUnchecked(_)
        | PrimOp::Bif { .. }
        | PrimOp::FloatCmp(_)
        | PrimOp::FloatTrunc { .. } => {
            PRIM_OP_CORE_ONLY
        }
        PrimOp::FloatArith(f) => {
            let code = match f {
                FloatOp::Add => 0,
                FloatOp::Sub => 1,
                FloatOp::Mul => 2,
                FloatOp::Div => 3,
                _ => 4,
            };
            put_u32(out, code);
            27
        }
        PrimOp::CheckTimeout => 28,
        PrimOp::RecvNext => 29,
        PrimOp::RecvTimeout => 30,
        PrimOp::RecvMarkerReserve => 31,
        PrimOp::RecvMarkerBind => 32,
        PrimOp::RecvMarkerUse => 33,
        PrimOp::RecvMarkerClear => 34,
        PrimOp::BsStartMatch => 35,
        PrimOp::BsGetPosition => 36,
        PrimOp::BsSetPosition => 37,
        PrimOp::BsGetTail => 38,
        PrimOp::BsTestTail { bits } => {
            put_u64(out, *bits);
            39
        }
        PrimOp::BsTestUnit { unit } => {
            put_u32(out, *unit);
            40
        }
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            put_u64(out, *bits);
            put_u32(out, *unit);
            41
        }
        PrimOp::BsEnsureExactly { bits } => {
            put_u64(out, *bits);
            42
        }
        PrimOp::BsMatchString { bits, bytes } => {
            put_u64(out, *bits);
            put_bytes_padded(out, bytes);
            43
        }
        PrimOp::BsEqual { bits, value } => {
            put_u32(out, *bits);
            put_u64(out, *value);
            44
        }
        PrimOp::BsGet { kind, unit, flags } => {
            put_u32(out, bs_kind_code(*kind));
            put_u32(out, *unit);
            put_u32(out, *flags);
            45
        }
        PrimOp::BsSkip { kind, unit, flags } => {
            put_u32(out, bs_kind_code(*kind));
            put_u32(out, *unit);
            put_u32(out, *flags);
            46
        }
        PrimOp::BsInitWritable => 47,
        PrimOp::BsCreateBin { unit, segments } => {
            put_u32(out, *unit);
            put_u32(out, segments.len() as u32);
            let mut i = 0;
            while i < segments.len() {
                put_u32(out, bs_kind_code(segments[i].kind));
                put_u32(out, segments[i].unit);
                put_u32(out, segments[i].flags);
                put_bytes_padded(out, &segments[i].bytes);
                i += 1;
            }
            48
        }
        PrimOp::NifStart => 49,
    }
}

/// Descriptor opcode of primitives that only exist inside `beamc-core` (no `beamrt` handler).
pub const PRIM_OP_CORE_ONLY: u32 = 0xFFFF_FFFF;

const PURE_LITERALS: &str = "beamc_pure_literals";

#[derive(Clone, Copy, PartialEq, Eq)]
struct LiteralRef {
    offset: u32,
    readonly: bool,
}

impl LiteralRef {
    fn symbol(self) -> &'static str {
        if self.readonly {
            PURE_LITERALS
        } else {
            abi::SYM_LITERALS
        }
    }
}

struct LiteralObject {
    word: usize,
    end: usize,
    fixups: core::ops::Range<usize>,
    tag: u32,
}

/// Lay out immutable objects without pointer fields in shared file-backed storage. Other
/// objects retain the runtime heap layout and receive native linker relocations. The input
/// pool is topologically ordered, so children have canonical addresses before their parents.
fn pack_literals(
    input: &LitArea,
    rodata: &mut Vec<u8>,
    relro: &mut Vec<u8>,
    relro_relocs: &mut Vec<Relocation>,
    symbols: &mut Vec<DefinedSymbol>,
) -> Vec<LiteralRef> {
    let mut objects: Vec<LiteralObject> = Vec::new();
    let mut fixup = 0;
    for (&is_ptr, &offset) in input.is_ptr.iter().zip(&input.ptr_off) {
        if is_ptr {
            let word = offset as usize / 8;
            if let Some(prev) = objects.last_mut() {
                prev.end = word;
                while fixup < input.relocs.len() && (input.relocs[fixup].0 as usize) < word {
                    fixup += 1;
                }
                prev.fixups.end = fixup;
            }
            objects.push(LiteralObject {
                word,
                end: input.words.len(),
                fixups: fixup..input.relocs.len(),
                tag: offset % 8,
            });
        }
    }
    let mut fingerprints = Vec::new();
    fingerprints.resize(input.words.len(), (0u32, 0u64));
    let mut order = Vec::with_capacity(objects.len());
    for (i, obj) in objects.iter().enumerate() {
        let mut depth = 0;
        let mut hash = u64::from(obj.tag);
        let mut fixups = input.relocs[obj.fixups.clone()].iter().peekable();
        for w in obj.word..obj.end {
            let value = match fixups.peek() {
                Some(&&(word, target)) if word as usize == w => {
                    fixups.next();
                    let (child_depth, child_hash) = fingerprints[target as usize / 8];
                    depth = depth.max(child_depth + 1);
                    child_hash
                }
                _ => input.words[w],
            };
            hash = (hash.rotate_left(5) ^ value).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        fingerprints[obj.word] = (depth, hash);
        order.push((depth, hash, i));
    }
    order.sort_unstable_by_key(|&(depth, hash, _)| (depth, hash));

    let ro_base = rodata.len() as u32;
    let rel_base = relro.len() as u32;
    // The descriptor's literal address points to this header. The read-only address
    // requires one relocation irrespective of how many immutable objects are emitted.
    relro_relocs.push(Relocation {
        offset: rel_base,
        symbol: String::from(PURE_LITERALS),
        kind: RelocKind::Abs64,
        addend: 0,
    });
    let header_end = relro.len() + core::mem::size_of::<LiteralAreaHeader>();
    relro.resize(header_end, 0);

    let mut references = Vec::new();
    references.resize(
        input.words.len(),
        LiteralRef {
            offset: 0,
            readonly: false,
        },
    );
    let mut previous: Option<(u32, u64, usize)> = None;
    for (depth, hash, index) in order {
        let obj = &objects[index];
        let found = match previous {
            Some((d, h, last)) if d == depth && h == hash => {
                let old = &objects[last];
                let this_words = &input.words[obj.word..obj.end];
                let old_words = &input.words[old.word..old.end];
                let this_fixups = &input.relocs[obj.fixups.clone()];
                let old_fixups = &input.relocs[old.fixups.clone()];
                if obj.tag == old.tag
                    && this_words == old_words
                    && this_fixups.len() == old_fixups.len()
                    && this_fixups
                        .iter()
                        .zip(old_fixups)
                        .all(|(&(a, x), &(b, y))| {
                            a as usize - obj.word == b as usize - old.word
                                && references[x as usize / 8] == references[y as usize / 8]
                        })
                {
                    Some(references[old.word])
                } else {
                    None
                }
            }
            _ => None,
        };
        let reference = if let Some(reference) = found {
            reference
        } else if obj.fixups.is_empty() {
            let offset = rodata.len() as u32 - ro_base;
            for &word in &input.words[obj.word..obj.end] {
                put_u64(rodata, word);
            }
            LiteralRef {
                offset: offset + obj.tag,
                readonly: true,
            }
        } else {
            let start = relro.len() as u32;
            for &word in &input.words[obj.word..obj.end] {
                put_u64(relro, word);
            }
            for &(word, target) in &input.relocs[obj.fixups.clone()] {
                let child = references[target as usize / 8];
                relro_relocs.push(Relocation {
                    offset: start + 8 * (word - obj.word as u32),
                    symbol: String::from(child.symbol()),
                    kind: RelocKind::Abs64,
                    addend: child.offset as i64,
                });
            }
            LiteralRef {
                offset: start - rel_base + obj.tag,
                readonly: false,
            }
        };
        references[obj.word] = reference;
        previous = Some((depth, hash, index));
    }

    let ro_size = rodata.len() as u32 - ro_base;
    let rel_size = relro.len() as u32 - rel_base;
    patch_u32(
        relro,
        rel_base as usize + offset_of!(LiteralAreaHeader, ro_len),
        ro_size,
    );
    patch_u32(
        relro,
        rel_base as usize + offset_of!(LiteralAreaHeader, relro_len),
        rel_size,
    );
    symbols.push(DefinedSymbol {
        name: String::from(PURE_LITERALS),
        section: SymSection::Rodata,
        offset: ro_base,
        size: ro_size,
        global: false,
        is_func: false,
    });
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_LITERALS),
        section: SymSection::Relro,
        offset: rel_base,
        size: rel_size,
        global: true,
        is_func: false,
    });
    references
}

/// Emits the two literal areas and the read-only record and primitive tables.
#[allow(clippy::too_many_arguments)]
pub fn emit_data_tables(
    prog: &PhysMachProgram,
    rodata: &mut Vec<u8>,
    relro: &mut Vec<u8>,
    relro_relocs: &mut Vec<Relocation>,
    symbols: &mut Vec<DefinedSymbol>,
) -> Result<(), CompileError> {
    // Literal area.
    let lit = build_literals(&prog.literals)?;
    align_to(rodata, 8);
    align_to(relro, 8);
    let ro_base = rodata.len() as u32;
    let rel_base = relro.len() as u32;
    let references = pack_literals(&lit, rodata, relro, relro_relocs, symbols);
    // Root symbols for literals materialized by code.
    let mut used: Vec<bool> = Vec::new();
    used.resize(prog.literals.len(), false);
    let mut fi = 0;
    while fi < prog.functions.len() {
        let ops = &prog.functions[fi].ops;
        let mut k = 0;
        while k < ops.len() {
            if let MachOp::LeaSym {
                sym: SymRef::Literal(n),
                ..
            } = &ops[k]
            {
                if (*n as usize) < used.len() {
                    used[*n as usize] = true;
                }
            }
            k += 1;
        }
        fi += 1;
    }
    let mut n = 0;
    while n < used.len() {
        if used[n] && lit.is_ptr[n] {
            let reference = references[lit.ptr_off[n] as usize / 8];
            let (section, base) = if reference.readonly {
                (SymSection::Rodata, ro_base)
            } else {
                (SymSection::Relro, rel_base)
            };
            symbols.push(DefinedSymbol {
                name: literal_symbol(n as u32),
                section,
                offset: base + reference.offset,
                size: 0,
                global: false,
                is_func: false,
            });
        }
        n += 1;
    }
    // Record table: header, 24-byte entries, then 16-byte fields {u32 atom, u32 has_default,
    // u64 default term}.
    align_to(rodata, 8);
    let rec = rodata.len() as u32;
    TableHeader {
        count: prog.records.len() as u32,
        extra: LITERAL_OFFSET_TABLE,
    }
    .write_to(rodata);
    let mut first = 0u32;
    let mut i = 0;
    while i < prog.records.len() {
        let d = &prog.records[i];
        RecordTableEntry {
            mod_atom: d.mod_atom,
            name_atom: d.name_atom,
            exported: u32::from(d.exported),
            field_count: d.field_atoms.len() as u32,
            first_field: first,
            reserved: 0,
        }
        .write_to(rodata);
        first += d.field_atoms.len() as u32;
        i += 1;
    }
    let mut ok = true;
    i = 0;
    while i < prog.records.len() {
        let d = &prog.records[i];
        if d.field_defaults.len() != d.field_atoms.len() {
            ok = false;
        }
        let mut k = 0;
        while k < d.field_atoms.len() {
            let def = if k < d.field_defaults.len() {
                d.field_defaults[k]
            } else {
                None
            };
            let (has_default, default) = match def {
                None => (0, TERM_THE_NON_VALUE),
                Some(node) if node as usize >= lit.vals.len() => {
                    ok = false;
                    (0, TERM_THE_NON_VALUE)
                }
                Some(node) if lit.is_ptr[node as usize] => {
                    let reference = references[lit.ptr_off[node as usize] as usize / 8];
                    let kind = if reference.readonly {
                        RECORD_DEFAULT_RODATA
                    } else {
                        RECORD_DEFAULT_RELRO
                    };
                    (kind, u64::from(reference.offset))
                }
                Some(node) => (RECORD_DEFAULT_IMMEDIATE, lit.vals[node as usize]),
            };
            RecordTableField {
                atom: d.field_atoms[k],
                has_default,
                default,
            }
            .write_to(rodata);
            k += 1;
        }
        i += 1;
    }
    if !ok {
        return Err(enc_err("malformed record definition"));
    }
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_RECORD_TABLE),
        section: SymSection::Rodata,
        offset: rec,
        size: rodata.len() as u32 - rec,
        global: true,
        is_func: false,
    });
    // Primitive descriptor table (rodata): header, 16-byte entries {opcode, payload_off,
    // payload_len, 0}, then the payload blob (offsets relative to the blob start).
    align_to(rodata, 8);
    let pt = rodata.len() as u32;
    let mut total = 0usize;
    fi = 0;
    while fi < prog.functions.len() {
        total += prog.functions[fi].prims.len();
        fi += 1;
    }
    TableHeader {
        count: total as u32,
        extra: 0,
    }
    .write_to(rodata);
    let mut blob = Vec::new();
    let mut entries = Vec::with_capacity(total);
    for function in &prog.functions {
        for prim in &function.prims {
            let off = blob.len() as u32;
            let code = serialize_prim(prim, &mut blob);
            entries.push(PrimTableEntry {
                opcode: code,
                payload_offset: off,
                payload_len: blob.len() as u32 - off,
                reserved: 0,
            });
        }
    }
    let mut payloads = Vec::new();
    for (i, entry) in entries.iter_mut().enumerate() {
        if entry.payload_len == 0 {
            entry.payload_offset = 0;
        } else {
            let start = entry.payload_offset as usize;
            let payload = &blob[start..start + entry.payload_len as usize];
            let mut hash = 0u64;
            for &byte in payload {
                hash = (hash.rotate_left(5) ^ u64::from(byte)).wrapping_mul(0x517c_c1b7_2722_0a95);
            }
            payloads.push((hash, i));
        }
    }
    payloads.sort_unstable_by_key(|&(hash, _)| hash);
    let mut shared = Vec::new();
    let mut previous: &[u8] = &[];
    let mut offset = 0;
    for (_, i) in payloads {
        let entry = &mut entries[i];
        let start = entry.payload_offset as usize;
        let payload = &blob[start..start + entry.payload_len as usize];
        if payload != previous {
            offset = shared.len() as u32;
            shared.extend_from_slice(payload);
            previous = payload;
        }
        entry.payload_offset = offset;
    }
    for entry in entries {
        entry.write_to(rodata);
    }
    rodata.extend_from_slice(&shared);
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_PRIM_TABLE),
        section: SymSection::Rodata,
        offset: pt,
        size: rodata.len() as u32 - pt,
        global: true,
        is_func: false,
    });
    Ok(())
}

/// Program-global index of the first primitive descriptor of each function.
pub fn prim_bases(prog: &PhysMachProgram) -> Vec<u32> {
    let mut out = Vec::with_capacity(prog.functions.len());
    let mut acc = 0u32;
    let mut i = 0;
    while i < prog.functions.len() {
        out.push(acc);
        acc += prog.functions[i].prims.len() as u32;
        i += 1;
    }
    out
}

use crate::abi_names::tables::{
    AtomTableEntry, CodeExportEntry, LiteralAreaHeader, OnLoadEntry, PclnFunction, PclnIndexHeader,
    PclnLine, PclnParent, PrimTableEntry, RecordTableEntry, RecordTableField, StackMapTableEntry,
    StackMapTableRoot, TableHeader, CODE_OFFSET_TABLE, COMPACT_PCLN, LITERAL_OFFSET_TABLE,
    ON_LOAD_MODULE_TABLE, RECORD_DEFAULT_IMMEDIATE, RECORD_DEFAULT_RELRO, RECORD_DEFAULT_RODATA,
};
use core::mem::{offset_of, size_of};

mod native;
