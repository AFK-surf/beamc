//! V1.7d-b: the code of the written object (ELF64 or Mach-O 64-bit, as the driver writes them) is
//! the validated program's code. Read back from the object bytes alone:
//!
//! * `.text` / `__text` is `out.text` followed by the writer's no-op padding to
//!   `1 << TEXT_ALIGN_LOG2` bytes (x86-64 `0x90`, AArch64 `nop`); on Mach-O the 8 bytes at an
//!   `Abs64` relocation hold its addend (Mach-O relocations carry implicit addends);
//! * the code relocations are `out.relocs`, one for one and in order: offset, symbol, the type
//!   `abi_names::reloc_types` gives the kind, and the addend (ELF: explicit; Mach-O: implicit,
//!   `0` except `Abs64`);
//! * every global symbol `out` defines in the code is defined in the object's code section at
//!   the same offset.
//!
//! An executable's object also carries the driver's startup glue, which only appends: code after
//! the validated code, relocations after the validated relocations, symbols. It is checked against
//! the validated (pre-glue) program with `verify_object_code_appended`: the validated code is a
//! prefix of the code section, the validated relocations are the first ones, and the validated
//! global code symbols are at their offsets; what the glue appended is `META-ENTRY-GLUE`.
//!
//! A failure names the first mismatch (`CodeMismatch`: byte offset, relocation row, symbol).
//!
//! Fail-closed: anything the reader cannot parse is an error. Written in the Aeneas subset.

use alloc::vec::Vec;

use super::objfile::{rd16, rd32, rd64};
use crate::abi_names::reloc_types::{elf_type, macho_type, TEXT_ALIGN_LOG2};
use crate::encode::{CompiledProgram, RelocKind, Relocation, SymSection};
use crate::Target;

/// Why the object's code is not the validated program's: the first mismatch found.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CodeMismatch {
    /// The code section, its relocations or its symbols do not parse.
    Malformed,
    /// A validated Mach-O `Abs64` relocation lies outside the validated code.
    AddendOutside(usize),
    /// The code section is shorter than the validated code.
    Short,
    /// The code section differs from the validated code at this byte offset.
    Byte(usize),
    /// The code section is not the validated code padded to the writer's alignment.
    Length,
    /// The padding is not no-ops at this byte offset.
    Padding(usize),
    /// The object has a different number of code relocations (fewer, when appended).
    RelocCount,
    /// Code relocation row `n` differs from the validated row `n`.
    Reloc(usize),
    /// The validated global code symbol `out.symbols[n]` is missing or at another offset.
    Symbol(usize),
}

/// A relocation of the object's code section: offset, symbol name (as written), type (ELF type;
/// Mach-O `type | pcrel << 8 | length << 9`), addend (ELF; `0` on Mach-O).
pub struct ObjReloc {
    pub offset: usize,
    pub name: Vec<u8>,
    pub ty: usize,
    pub addend: i64,
}

/// A symbol defined in the object's code section: name (as written), offset, global.
pub struct ObjSym {
    pub name: Vec<u8>,
    pub value: usize,
    pub global: bool,
}

/// The object's code section, its relocations and the symbols defined in it.
pub struct ObjCode {
    pub text: Vec<u8>,
    pub relocs: Vec<ObjReloc>,
    pub syms: Vec<ObjSym>,
}

/// The NUL-terminated name at `at`, bounded by `end` (`None` if unterminated).
fn cstr(b: &[u8], at: usize, end: usize) -> Option<Vec<u8>> {
    if at >= end || end > b.len() {
        return None;
    }
    let mut k = at;
    let mut found = false;
    while k < end && !found {
        if b[k] == 0 {
            found = true;
        } else {
            k += 1;
        }
    }
    if found {
        Some(b[at..k].to_vec())
    } else {
        None
    }
}

/// A little-endian 64-bit word as `i64`.
fn rd_i64(b: &[u8], at: usize) -> Option<i64> {
    match (rd32(b, at), rd32(b, at + 4)) {
        (Some(lo), Some(hi)) => Some(((hi as u64) << 32 | lo as u64) as i64),
        _ => None,
    }
}

/// Read the object's code back (ELF64 or Mach-O 64-bit).
pub fn read_code(obj: &[u8]) -> Option<ObjCode> {
    read_section(obj, crate::abi::SYM_CODE_START.as_bytes())
}

/// Read back the section the symbol `anchor` (unprefixed) is defined in, its relocations and the
/// symbols defined in it (ELF64 or Mach-O 64-bit).
pub fn read_section(obj: &[u8], anchor: &[u8]) -> Option<ObjCode> {
    if obj.len() >= 4 && obj[0] == 0x7f && obj[1] == b'E' && obj[2] == b'L' && obj[3] == b'F' {
        elf_code(obj, anchor)
    } else if rd32(obj, 0) == Some(0xfeed_facf) {
        macho_code(obj, anchor)
    } else {
        None
    }
}

/// ELF section header `i`: `(type, offset, size, link, info)`.
fn elf_sh(obj: &[u8], shoff: usize, i: usize) -> Option<(usize, usize, usize, usize, usize)> {
    let h = shoff + i * 64;
    match (rd32(obj, h + 4), rd64(obj, h + 0x18), rd64(obj, h + 0x20), rd32(obj, h + 0x28), rd32(obj, h + 0x2c)) {
        (Some(t), Some(o), Some(s), Some(l), Some(n)) => Some((t, o, s, l, n)),
        _ => None,
    }
}

fn elf_code(obj: &[u8], anchor: &[u8]) -> Option<ObjCode> {
    let shoff = rd64(obj, 0x28)?;
    let shnum = rd16(obj, 0x3c)?;
    if rd16(obj, 0x3a)? != 64 || shoff + shnum * 64 > obj.len() {
        return None;
    }
    // The symbol table (exactly one) and its string table.
    let mut symtab = shnum;
    let mut n_symtab = 0;
    let mut i = 0;
    while i < shnum {
        if rd32(obj, shoff + i * 64 + 4) == Some(2) {
            symtab = i;
            n_symtab += 1;
        }
        i += 1;
    }
    if n_symtab != 1 {
        return None;
    }
    let (_, sym_off, sym_size, link, _) = elf_sh(obj, shoff, symtab)?;
    if link >= shnum || sym_off + sym_size > obj.len() || sym_size % 24 != 0 {
        return None;
    }
    let (_, str_off, str_size, _, _) = elf_sh(obj, shoff, link)?;
    let str_end = str_off + str_size;
    if str_end > obj.len() {
        return None;
    }
    // The section `anchor` is defined in.
    let nsym = sym_size / 24;
    let mut text_idx = 0;
    let mut k = 0;
    while k < nsym {
        let s = sym_off + k * 24;
        if let (Some(n), Some(shndx)) = (rd32(obj, s), rd16(obj, s + 6)) {
            if super::objfile::name_is(obj, str_off + n, str_end, anchor) {
                text_idx = shndx;
            }
        }
        k += 1;
    }
    if text_idx == 0 || text_idx >= shnum {
        return None;
    }
    let (_, text_off, text_size, _, _) = elf_sh(obj, shoff, text_idx)?;
    if text_off + text_size > obj.len() {
        return None;
    }
    // Symbols defined in the code section.
    let mut syms: Vec<ObjSym> = Vec::new();
    let mut ok = true;
    k = 0;
    while k < nsym && ok {
        let s = sym_off + k * 24;
        match (rd32(obj, s), rd16(obj, s + 6), rd64(obj, s + 8)) {
            (Some(n), Some(shndx), Some(value)) => {
                if shndx == text_idx {
                    match cstr(obj, str_off + n, str_end) {
                        Some(name) => {
                            let global = if obj[s + 4] >> 4 == 1 { true } else { false };
                            syms.push(ObjSym { name, value, global });
                        }
                        None => ok = false,
                    }
                }
            }
            _ => ok = false,
        }
        k += 1;
    }
    // The code relocations: the one `SHT_RELA` section whose `sh_info` is the code section.
    let mut relocs: Vec<ObjReloc> = Vec::new();
    let mut n_rela = 0;
    i = 0;
    while i < shnum && ok {
        match elf_sh(obj, shoff, i) {
            Some((4, off, size, rlink, info)) => {
                if info == text_idx {
                    n_rela += 1;
                    if rlink != symtab || off + size > obj.len() || size % 24 != 0 {
                        ok = false;
                    } else {
                        ok = elf_relas(obj, off, size / 24, sym_off, nsym, str_off, str_end, &mut relocs);
                    }
                }
            }
            Some(_) => {}
            None => ok = false,
        }
        i += 1;
    }
    if !ok || n_rela > 1 {
        return None;
    }
    Some(ObjCode { text: obj[text_off..text_off + text_size].to_vec(), relocs, syms })
}

/// Append `count` `Elf64_Rela` entries at `off`.
#[allow(clippy::too_many_arguments)]
fn elf_relas(
    obj: &[u8],
    off: usize,
    count: usize,
    sym_off: usize,
    nsym: usize,
    str_off: usize,
    str_end: usize,
    relocs: &mut Vec<ObjReloc>,
) -> bool {
    let mut ok = true;
    let mut j = 0;
    while j < count && ok {
        let e = off + j * 24;
        match (rd64(obj, e), rd32(obj, e + 8), rd32(obj, e + 12), rd_i64(obj, e + 16)) {
            (Some(offset), Some(ty), Some(sym), Some(addend)) => {
                if sym >= nsym {
                    ok = false;
                } else {
                    match rd32(obj, sym_off + sym * 24) {
                        Some(n) => match cstr(obj, str_off + n, str_end) {
                            Some(name) => relocs.push(ObjReloc { offset, name, ty, addend }),
                            None => ok = false,
                        },
                        None => ok = false,
                    }
                }
            }
            _ => ok = false,
        }
        j += 1;
    }
    ok
}

fn macho_code(obj: &[u8], anchor: &[u8]) -> Option<ObjCode> {
    let ncmds = rd32(obj, 16)?;
    let sizeofcmds = rd32(obj, 20)?;
    if 32 + sizeofcmds > obj.len() {
        return None;
    }
    // Every section (in ordinal order: file offset, size, relocations, address) and the symbol
    // table. A symbol's `n_value` is an address: the section's address is subtracted.
    let mut sects: Vec<(usize, usize, usize, usize, usize)> = Vec::new();
    let mut symtab: Option<(usize, usize, usize, usize)> = None;
    let mut at = 32;
    let mut ok = true;
    let mut c = 0;
    while c < ncmds && ok {
        match (rd32(obj, at), rd32(obj, at + 4)) {
            (Some(cmd), Some(size)) => {
                if size < 8 || at + size > 32 + sizeofcmds {
                    ok = false;
                } else {
                    if cmd == 0x19 {
                        match rd32(obj, at + 64) {
                            Some(nsects) => {
                                if 72 + nsects * 80 > size {
                                    ok = false;
                                } else {
                                    let mut i = 0;
                                    while i < nsects && ok {
                                        let s = at + 72 + i * 80;
                                        match (rd64(obj, s + 40), rd32(obj, s + 48), rd32(obj, s + 56), rd32(obj, s + 60), rd64(obj, s + 32)) {
                                            (Some(sz), Some(off), Some(reloff), Some(nreloc), Some(addr)) => {
                                                sects.push((off, sz, reloff, nreloc, addr));
                                            }
                                            _ => ok = false,
                                        }
                                        i += 1;
                                    }
                                }
                            }
                            None => ok = false,
                        }
                    } else if cmd == 0x2 {
                        match (rd32(obj, at + 8), rd32(obj, at + 12), rd32(obj, at + 16), rd32(obj, at + 20)) {
                            (Some(a), Some(b), Some(d), Some(e)) => symtab = Some((a, b, d, e)),
                            _ => ok = false,
                        }
                    }
                    at += size;
                }
            }
            _ => ok = false,
        }
        c += 1;
    }
    let (symoff, nsyms, stroff, strsize) = symtab?;
    let str_end = stroff + strsize;
    if !ok || symoff + nsyms * 16 > obj.len() || str_end > obj.len() {
        return None;
    }
    // The section `_anchor` is defined in (1-based ordinal).
    let prefixed = obj_name(Target::MacOSAArch64, anchor);
    let mut sect = 0;
    let mut k = 0;
    while k < nsyms {
        let s = symoff + k * 16;
        if let Some(n) = rd32(obj, s) {
            if obj[s + 4] & 0x0e == 0x0e && super::objfile::name_is(obj, stroff + n, str_end, &prefixed) {
                sect = usize::from(obj[s + 5]);
            }
        }
        k += 1;
    }
    if sect == 0 || sect > sects.len() {
        return None;
    }
    let (off, size, reloff, nreloc, addr) = sects[sect - 1];
    if off + size > obj.len() || reloff + nreloc * 8 > obj.len() {
        return None;
    }
    let mut syms: Vec<ObjSym> = Vec::new();
    let mut k = 0;
    while k < nsyms && ok {
        let s = symoff + k * 16;
        let ty = obj[s + 4];
        if ty & 0xe0 == 0 && ty & 0x0e == 0x0e && usize::from(obj[s + 5]) == sect {
            match (rd32(obj, s), rd64(obj, s + 8)) {
                (Some(n), Some(value)) => {
                    if value < addr {
                        ok = false;
                    } else {
                        match cstr(obj, stroff + n, str_end) {
                            Some(name) => {
                                let global = if ty & 0x01 == 0x01 { true } else { false };
                                syms.push(ObjSym { name, value: value - addr, global });
                            }
                            None => ok = false,
                        }
                    }
                }
                _ => ok = false,
            }
        }
        k += 1;
    }
    let mut relocs: Vec<ObjReloc> = Vec::new();
    let mut j = 0;
    while j < nreloc && ok {
        let e = reloff + j * 8;
        match (rd32(obj, e), rd32(obj, e + 4)) {
            (Some(offset), Some(info)) => {
                let sym = info & 0x00ff_ffff;
                let external = (info >> 27) & 1;
                if external != 1 || sym >= nsyms {
                    ok = false;
                } else {
                    match rd32(obj, symoff + sym * 16) {
                        Some(n) => match cstr(obj, stroff + n, str_end) {
                            Some(name) => {
                                let ty = (info >> 28) | (((info >> 24) & 1) << 8) | (((info >> 25) & 3) << 9);
                                relocs.push(ObjReloc { offset, name, ty, addend: 0 });
                            }
                            None => ok = false,
                        },
                        None => ok = false,
                    }
                }
            }
            _ => ok = false,
        }
        j += 1;
    }
    if !ok {
        return None;
    }
    Some(ObjCode { text: obj[off..off + size].to_vec(), relocs, syms })
}

/// The bytes the object's code section must start with: `out.text`, with each Mach-O `Abs64`
/// relocation's addend written into its 8 bytes.
fn expected_text(out: &CompiledProgram) -> Result<Vec<u8>, CodeMismatch> {
    with_addends(out.target, &out.text, &out.relocs)
}

/// `bytes` as the object holds them: on Mach-O each `Abs64` relocation's addend written into its
/// 8 bytes (implicit addends); `AddendOutside(i)` if row `i` lies outside `bytes`.
pub(super) fn with_addends(target: Target, bytes: &[u8], relocs: &[Relocation]) -> Result<Vec<u8>, CodeMismatch> {
    let mut t = bytes.to_vec();
    if target == Target::MacOSAArch64 {
        let mut bad = relocs.len();
        let mut i = 0;
        while i < relocs.len() && bad == relocs.len() {
            let r = &relocs[i];
            if r.kind == RelocKind::Abs64 {
                let at = r.offset as usize;
                if at + 8 > t.len() {
                    bad = i;
                } else {
                    let v = r.addend as u64;
                    let mut b = 0;
                    while b < 8 {
                        t[at + b] = (v >> (8 * b)) as u8;
                        b += 1;
                    }
                }
            }
            i += 1;
        }
        if bad != relocs.len() {
            return Err(CodeMismatch::AddendOutside(bad));
        }
    }
    Ok(t)
}

/// Byte `k` of the writer's padding after the code (x86-64 `0x90`, AArch64 `nop` little-endian).
fn pad_byte(target: Target, k: usize) -> u8 {
    match target {
        Target::LinuxX86_64 => 0x90,
        _ => {
            (crate::encode::aarch64::NOP >> (8 * (k % 4))) as u8
        }
    }
}

/// Index of the first differing byte (`None`: equal).
pub(super) fn first_diff(a: &[u8], b: &[u8]) -> Option<usize> {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut k = 0;
    let mut found = n;
    while k < n && found == n {
        if a[k] != b[k] {
            found = k;
        }
        k += 1;
    }
    if found < n {
        Some(found)
    } else if a.len() != b.len() {
        Some(n)
    } else {
        None
    }
}

/// The code section is `out.text` (with Mach-O implicit addends) and the writer's padding
/// (`appended`: starts with `out.text`).
fn check_text(out: &CompiledProgram, code: &ObjCode, appended: bool) -> Result<(), CodeMismatch> {
    let want = expected_text(out)?;
    if code.text.len() < want.len() {
        return Err(CodeMismatch::Short);
    }
    if let Some(k) = first_diff(&code.text[0..want.len()], &want) {
        return Err(CodeMismatch::Byte(k));
    }
    if appended {
        return Ok(());
    }
    let align = 1usize << TEXT_ALIGN_LOG2;
    let padded = (want.len() + align - 1) / align * align;
    if code.text.len() != padded {
        return Err(CodeMismatch::Length);
    }
    let mut bad = padded;
    let mut k = want.len();
    while k < padded && bad == padded {
        if code.text[k] != pad_byte(out.target, k) {
            bad = k;
        }
        k += 1;
    }
    if bad == padded {
        Ok(())
    } else {
        Err(CodeMismatch::Padding(bad))
    }
}

/// The name the object writes for a symbol (Mach-O: leading `_`).
pub(super) fn obj_name(target: Target, name: &[u8]) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::with_capacity(name.len() + 1);
    if target == Target::MacOSAArch64 {
        v.push(b'_');
    }
    v.extend_from_slice(name);
    v
}

/// The code relocations are `out.relocs`, one for one and in order (`appended`: the first ones).
fn check_relocs(out: &CompiledProgram, code: &ObjCode, appended: bool) -> Result<(), CodeMismatch> {
    reloc_rows(out.target, &out.relocs, &code.relocs, appended)
}

/// The object relocation type word and addend the writer stores for `r`.
fn reloc_type(target: Target, r: &Relocation) -> (usize, i64) {
    if target == Target::MacOSAArch64 {
        match macho_type(r.kind) {
            Some((t, pcrel, len)) => {
                let p = if pcrel { 1 } else { 0 };
                let a = if r.kind == RelocKind::Abs64 { 0 } else { r.addend };
                ((t | (p << 8) | (len << 9)) as usize, a)
            }
            None => (usize::MAX, 0),
        }
    } else {
        match elf_type(target, r.kind) {
            Some(t) => (t as usize, r.addend),
            None => (usize::MAX, 0),
        }
    }
}

/// The object relocation `g` is the one the writer stores for the validated `r`.
fn reloc_row_eq(target: Target, r: &Relocation, g: &ObjReloc) -> bool {
    let (ty, addend) = reloc_type(target, r);
    let name = obj_name(target, r.symbol.as_bytes());
    if g.offset != r.offset as usize || g.ty != ty || g.addend != addend {
        false
    } else {
        bytes_eq(&g.name, &name)
    }
}

/// The object's relocations of a section are `want`, one for one and in order (`appended`: the
/// first ones): `RelocCount` or the first differing row `Reloc(i)`.
pub(super) fn reloc_rows(
    target: Target,
    want: &[Relocation],
    got: &[ObjReloc],
    appended: bool,
) -> Result<(), CodeMismatch> {
    // Compared directly in the branches: a `bool` bound from a comparison
    // extracts as a `Prop` with no `Decidable` instance.
    if appended {
        if got.len() < want.len() {
            return Err(CodeMismatch::RelocCount);
        }
    } else if got.len() != want.len() {
        return Err(CodeMismatch::RelocCount);
    }
    let mut bad = want.len();
    let mut i = 0;
    while i < want.len() && bad == want.len() {
        if !reloc_row_eq(target, &want[i], &got[i]) {
            bad = i;
        }
        i += 1;
    }
    if bad == want.len() {
        Ok(())
    } else {
        Err(CodeMismatch::Reloc(bad))
    }
}

/// `a == b`.
pub(super) fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    first_diff(a, b).is_none()
}

/// FNV-1a of a name (for the symbol join).
pub(super) fn name_hash(b: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut k = 0;
    while k < b.len() {
        h = (h ^ u64::from(b[k])).wrapping_mul(0x0000_0100_0000_01b3);
        k += 1;
    }
    h
}

/// Every global symbol `out` defines in the code is a global symbol of the object's code section
/// at the same offset.
fn check_symbols(out: &CompiledProgram, code: &ObjCode) -> Result<(), CodeMismatch> {
    let (order, sorted) = sym_index(code);
    let mut bad = out.symbols.len();
    let mut i = 0;
    while i < out.symbols.len() && bad == out.symbols.len() {
        let d = &out.symbols[i];
        let is_text = match d.section {
            SymSection::Text => true,
            _ => false,
        };
        if is_text && d.global {
            let name = obj_name(out.target, d.name.as_bytes());
            if !sym_at(code, &order, &sorted, &name, d.offset as usize) {
                bad = i;
            }
        }
        i += 1;
    }
    if bad == out.symbols.len() {
        Ok(())
    } else {
        Err(CodeMismatch::Symbol(bad))
    }
}

/// The order of `code.syms` by name hash, and the sorted hashes (for `sym_at` / `sym_unique`).
pub(super) fn sym_index(code: &ObjCode) -> (Vec<u32>, Vec<u64>) {
    let mut keys: Vec<u64> = Vec::with_capacity(code.syms.len());
    let mut k = 0;
    while k < code.syms.len() {
        keys.push(name_hash(&code.syms[k].name));
        k += 1;
    }
    let order = super::meta::sort_idx(&keys);
    let mut sorted: Vec<u64> = Vec::with_capacity(order.len());
    k = 0;
    while k < order.len() {
        sorted.push(keys[order[k] as usize]);
        k += 1;
    }
    (order, sorted)
}

/// The first position in `sorted` with hash `h` or more.
fn lower_bound(sorted: &[u64], h: u64) -> usize {
    let mut lo = 0;
    let mut hi = sorted.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if sorted[mid] < h {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// The object symbol `code.syms[j]` is named `name`.
fn sym_named(code: &ObjCode, j: usize, name: &[u8]) -> bool {
    bytes_eq(&code.syms[j].name, name)
}

/// The object symbol `code.syms[j]` is a global named `name` at `value`.
fn sym_global_at(code: &ObjCode, j: usize, name: &[u8], value: usize) -> bool {
    let s = &code.syms[j];
    if s.global && s.value == value {
        bytes_eq(&s.name, name)
    } else {
        false
    }
}

/// The value of the only object symbol named `name` (`None`: none or several).
pub(super) fn sym_unique(code: &ObjCode, order: &[u32], sorted: &[u64], name: &[u8]) -> Option<usize> {
    let h = name_hash(name);
    let mut k = lower_bound(sorted, h);
    let mut found = 0;
    let mut value = 0;
    while k < sorted.len() && sorted[k] == h {
        let j = order[k] as usize;
        if sym_named(code, j, name) {
            found += 1;
            value = code.syms[j].value;
        }
        k += 1;
    }
    if found == 1 {
        Some(value)
    } else {
        None
    }
}

/// Some global object symbol named `name` is at `value` (binary search on the name hashes).
fn sym_at(code: &ObjCode, order: &[u32], sorted: &[u64], name: &[u8], value: usize) -> bool {
    let h = name_hash(name);
    let mut found = false;
    let mut k = lower_bound(sorted, h);
    while k < sorted.len() && sorted[k] == h && !found {
        if sym_global_at(code, order[k] as usize, name, value) {
            found = true;
        }
        k += 1;
    }
    found
}

/// `verify_object_code`: the written object's code, code relocations and code symbols are the
/// validated program's (module doc).
pub fn verify_object_code(out: &CompiledProgram, obj: &[u8]) -> Result<(), CodeMismatch> {
    check_code(out, obj, false)
}

/// `verify_object_code` for an object the driver's startup glue appended to: `validated` is the
/// program before the glue (module doc).
pub fn verify_object_code_appended(validated: &CompiledProgram, obj: &[u8]) -> Result<(), CodeMismatch> {
    check_code(validated, obj, true)
}

pub(super) fn check_code(out: &CompiledProgram, obj: &[u8], appended: bool) -> Result<(), CodeMismatch> {
    let code = match read_code(obj) {
        Some(c) => c,
        None => return Err(CodeMismatch::Malformed),
    };
    check_text(out, &code, appended)?;
    check_relocs(out, &code, appended)?;
    check_symbols(out, &code)
}
