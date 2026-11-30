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
//! - `beamc_export_table` (relro): `u32 count, u32 0`, then `count × {u32 mod_atom, u32 fun_atom,
//!   u32 arity, u32 flags(bit0 = has C-ABI wrapper), u64 code_addr, u64 cabi_addr}` (32 bytes).
//! - `beamc_record_table` (rodata): `u32 count, u32 0` (native records are not lowered yet).
//! - `beamc_stackmap_table` (rodata): `u32 count, u32 nroots`, then `count × {u32 pc_offset,
//!   u16 frame_size, u16 nroots, u32 first_root, u32 0}` sorted by `pc_offset`, then
//!   `nroots × {u8 loc_kind, u8 root_kind, i16 reg_or_slot}`.
//! - `beamc_pcln_table` (rodata): `u32 count, u32 0`, then `count × {u32 pc_offset, u32 mod_atom,
//!   u32 fun_atom, u16 arity, u16 0, u32 line, i32 inline_parent}` (24 bytes) sorted by `pc_offset`.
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

use crate::abi::{PclnEntry, StackMapEntry};
use crate::mach::{PhysMachFunction, PhysMachProgram};
use crate::{CompileError, Target};
use alloc::string::String;
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocKind {
    /// x86-64 `call rel32` / `jmp rel32` to a symbol (`R_X86_64_PLT32`, addend -4).
    X86PcRel32,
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
) -> Result<CompiledProgram, CompileError> {
    let mut symbols = Vec::new();
    let mut funcs = Vec::new();
    let mut stack_maps = Vec::new();
    let mut pcln = Vec::new();
    symbols.push(DefinedSymbol {
        name: String::from("beamc_code_start"),
        section: SymSection::Text,
        offset: 0,
        size: 0,
        global: true,
        is_func: false,
    });
    let mut missing = false;
    let mut fi = 0;
    while fi < prog.functions.len() {
        let f = &prog.functions[fi];
        let lay = &layouts[fi];
        let exported = export_of(prog, fi).is_some();
        let sym = func_symbol(prog, f, exported);
        let mut cabi = None;
        let mut w = 0;
        while w < wrappers.len() {
            if wrappers[w].0 == fi {
                let cs = cabi_symbol(prog, f);
                symbols.push(DefinedSymbol {
                    name: cs.clone(),
                    section: SymSection::Text,
                    offset: wrappers[w].1,
                    size: wrappers[w].2,
                    global: true,
                    is_func: true,
                });
                cabi = Some(cs);
            }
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
            cabi_symbol: cabi,
        });
        pcln.push(PclnEntry {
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
                missing = true;
            }
            k += 1;
        }
        // Safepoint pcs are emitted in increasing order except that cold paths follow the
        // main body; sort (insertion sort on the small per-function list) by pc.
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
            stack_maps.push(StackMapEntry {
                pc_offset: pc,
                frame_size: f.frame_size as u16,
                roots: f.safepoints[si].roots.clone(),
            });
            pcln.push(PclnEntry {
                pc_offset: pc,
                mod_atom: f.mod_atom,
                fun_atom: f.fun_atom,
                arity: f.arity,
                line: f.safepoints[si].line,
                inline_parent: -1,
            });
            k += 1;
        }
        fi += 1;
    }
    if missing {
        return Err(enc_err("safepoint without emitted call"));
    }
    // --- rodata: atom table, record table, stack maps, pcln.
    let mut rodata = Vec::new();
    let atom_off = rodata.len() as u32;
    put_u32(&mut rodata, prog.atom_table.len() as u32);
    put_u32(&mut rodata, 0);
    let mut blob_off = 0u32;
    let mut a = 0;
    while a < prog.atom_table.len() {
        let len = prog.atom_table[a].len() as u32;
        put_u32(&mut rodata, blob_off);
        put_u32(&mut rodata, len);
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
    let rec_off = rodata.len() as u32;
    put_u32(&mut rodata, 0);
    put_u32(&mut rodata, 0);
    let sm_off = rodata.len() as u32;
    let mut total_roots = 0u32;
    let mut e = 0;
    while e < stack_maps.len() {
        total_roots += stack_maps[e].roots.len() as u32;
        e += 1;
    }
    put_u32(&mut rodata, stack_maps.len() as u32);
    put_u32(&mut rodata, total_roots);
    let mut first = 0u32;
    e = 0;
    while e < stack_maps.len() {
        put_u32(&mut rodata, stack_maps[e].pc_offset);
        put_u16(&mut rodata, stack_maps[e].frame_size);
        put_u16(&mut rodata, stack_maps[e].roots.len() as u16);
        put_u32(&mut rodata, first);
        put_u32(&mut rodata, 0);
        first += stack_maps[e].roots.len() as u32;
        e += 1;
    }
    e = 0;
    while e < stack_maps.len() {
        let roots = &stack_maps[e].roots;
        let mut r = 0;
        while r < roots.len() {
            rodata.push(roots[r].loc_kind as u8);
            rodata.push(roots[r].root_kind as u8);
            put_u16(&mut rodata, roots[r].reg_or_slot as u16);
            r += 1;
        }
        e += 1;
    }
    let sm_size = rodata.len() as u32 - sm_off;
    align_to(&mut rodata, 8);
    let pc_off = rodata.len() as u32;
    put_u32(&mut rodata, pcln.len() as u32);
    put_u32(&mut rodata, 0);
    e = 0;
    while e < pcln.len() {
        let p = &pcln[e];
        put_u32(&mut rodata, p.pc_offset);
        put_u32(&mut rodata, p.mod_atom);
        put_u32(&mut rodata, p.fun_atom);
        put_u16(&mut rodata, p.arity);
        put_u16(&mut rodata, 0);
        put_u32(&mut rodata, p.line);
        put_u32(&mut rodata, p.inline_parent as u32);
        e += 1;
    }
    let pc_size = rodata.len() as u32 - pc_off;
    symbols.push(DefinedSymbol {
        name: String::from("beamc_atom_table"),
        section: SymSection::Rodata,
        offset: atom_off,
        size: atom_size,
        global: true,
        is_func: false,
    });
    symbols.push(DefinedSymbol {
        name: String::from("beamc_record_table"),
        section: SymSection::Rodata,
        offset: rec_off,
        size: 8,
        global: true,
        is_func: false,
    });
    symbols.push(DefinedSymbol {
        name: String::from("beamc_stackmap_table"),
        section: SymSection::Rodata,
        offset: sm_off,
        size: sm_size,
        global: true,
        is_func: false,
    });
    symbols.push(DefinedSymbol {
        name: String::from("beamc_pcln_table"),
        section: SymSection::Rodata,
        offset: pc_off,
        size: pc_size,
        global: true,
        is_func: false,
    });
    // --- relro: export table with absolute code pointers.
    let mut relro = Vec::new();
    let mut relro_relocs = Vec::new();
    put_u32(&mut relro, prog.exports.len() as u32);
    put_u32(&mut relro, 0);
    let mut x = 0;
    while x < prog.exports.len() {
        let (m, fu, ar, fid) = prog.exports[x];
        let fidx = fid.0 as usize;
        if fidx >= funcs.len() {
            return Err(enc_err("export of unknown function"));
        }
        let has_cabi = funcs[fidx].cabi_symbol.is_some();
        put_u32(&mut relro, m);
        put_u32(&mut relro, fu);
        put_u32(&mut relro, ar);
        put_u32(&mut relro, if has_cabi { 1 } else { 0 });
        relro_relocs.push(Relocation {
            offset: relro.len() as u32,
            symbol: funcs[fidx].symbol.clone(),
            kind: RelocKind::Abs64,
            addend: 0,
        });
        put_u64(&mut relro, 0);
        if let Some(cs) = &funcs[fidx].cabi_symbol {
            relro_relocs.push(Relocation {
                offset: relro.len() as u32,
                symbol: cs.clone(),
                kind: RelocKind::Abs64,
                addend: 0,
            });
        }
        put_u64(&mut relro, 0);
        x += 1;
    }
    symbols.push(DefinedSymbol {
        name: String::from("beamc_export_table"),
        section: SymSection::Relro,
        offset: 0,
        size: relro.len() as u32,
        global: true,
        is_func: false,
    });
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
