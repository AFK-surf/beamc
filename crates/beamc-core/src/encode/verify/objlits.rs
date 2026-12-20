//! LitArea of the written object (`LIT-SYMS-POST-GLUE`): the literal areas and literal symbols
//! of the object the driver wrote are those `lits::check` checked on the compiled image, as
//! `snapshot` recorded them from the image core returned (before the driver adds startup glue
//! or prunes symbols).
//!
//! Writing the object moves `.rodata` symbols (the driver repacks the line and stack-map tables
//! in front of the literal area) and prunes unreferenced local `beamc_lit_<n>`; the startup glue
//! adds descriptor relocations to `.data.rel.ro` and bundle symbols to `.rodata`. So the object
//! is compared with the image's snapshot, not checked from scratch: the decoded areas are equal word for
//! word (their places are area-relative), every literal symbol the object keeps is at the
//! image's area-relative place, every relocated reference to a literal or area symbol is to a
//! definition in the object, and the area symbols exist once.

use alloc::vec::Vec;

use super::super::{CompiledProgram, SymSection};
use super::lits::{self, decode_areas, literal_index, reloc_is, same_areas, Areas, STORAGE_BASE};
use super::verr;
use crate::abi;
use crate::CompileError;

const PURE: &str = "beamc_pure_literals";
const STORAGE: &str = "beamc_literal_storage";

/// The area-relative place of a literal symbol: section (`Rodata` / `Bss`) and offset.
#[derive(Clone, Copy, PartialEq, Eq)]
struct LitAt {
    section: SymSection,
    offset: u32,
}

/// What the object must hold of the image's literals, taken from the image core returned:
/// its decoded areas (with `.relro`'s relocations exactly the area header's), area header
/// size, storage size, and the area-relative place of each literal symbol.
pub struct LitSnapshot {
    areas: Areas,
    header_size: usize,
    literal_bss_size: u32,
    places: Vec<Option<LitAt>>,
    /// The literal names core's code relocations (`.text`) carry, one per such relocation.
    refs: Vec<alloc::string::String>,
}

/// The literal snapshot of `img`, the image core returned (`lits::check` checked it), taken by
/// `compile_program_certified` (`CertifiedProgram::literals`) before the driver adds startup glue
/// or prunes symbols. Crate-private: a caller holds only the snapshot the certified entry returned. The area header's relocations are
/// checked as on the object (`header_relocs_ok`): on core's image they are all of `.relro`'s
/// (`lits::check`), the snapshot only records what the object must match.
pub(crate) fn snapshot(img: &CompiledProgram) -> Result<LitSnapshot, CompileError> {
    area_symbols(img)?;
    let d = decode_areas(img)?;
    if !header_relocs_ok(img, d.header, d.header_size) {
        return Err(verr("image: literal area header relocations differ"));
    }
    let places = image_places(img)?;
    let refs = image_refs(img);
    Ok(LitSnapshot { areas: d.areas, header_size: d.header_size, literal_bss_size: img.literal_bss_size, places, refs })
}

/// `snapshot` of an image that is not a certified build's, for the object tests of programs the
/// certified build refuses (`test-snapshot` feature: only beamc-driver's dev-dependency turns it
/// on, so no production build has it).
#[cfg(feature = "test-snapshot")]
#[doc(hidden)]
pub fn snapshot_for_test(img: &CompiledProgram) -> Result<LitSnapshot, CompileError> {
    snapshot(img)
}

/// The written object bytes `obj` hold the snapshot's literal areas and literal symbols. The check
/// reads ELF64 objects only: any other object (a Mach-O one included) is rejected. Only a
/// certified build runs it, and that build accepts only linux-x86_64 (`certified_target`).
pub fn verify_object_literals(snap: &LitSnapshot, obj: &[u8]) -> Result<(), CompileError> {
    match super::objfile::data_view(obj) {
        Some(v) => check(snap, &v.data, &v.outside),
        None => Err(verr("object: not an ELF64 object the literal check reads")),
    }
}

/// The object `view` (`objfile::data_view`, with the names `outside` its relocations reach
/// outside it) holds the literal areas and symbols of `snap`.
pub(super) fn check(snap: &LitSnapshot, view: &CompiledProgram, outside: &[alloc::string::String]) -> Result<(), CompileError> {
    area_symbols(view)?;
    let obj = decode_areas(view)?;
    if obj.header_size != snap.header_size || view.literal_bss_size != snap.literal_bss_size {
        return Err(verr("object: literal area format differs from the image"));
    }
    if !header_relocs_ok(view, obj.header, obj.header_size) {
        return Err(verr("object: literal area header relocations differ"));
    }
    if !same_areas(&obj.areas, &snap.areas) {
        return Err(verr("object: literal areas differ from the image"));
    }
    let seen = object_places(view, &snap.places)?;
    references(view, outside, &seen)?;
    refs_defined(view, &snap.refs, snap.places.len())
}

/// `beamc_pure_literals` (`.rodata`) and the area header (`.relro`) exist once; for a packed
/// area `beamc_literal_storage` exists once at the start of `.bss` and spans it, else not at
/// all; none of these names is a `.text` symbol.
pub(super) fn area_symbols(view: &CompiledProgram) -> Result<(), CompileError> {
    let mut pure = 0usize;
    let mut hdr = 0usize;
    let mut storage = 0usize;
    let mut ok = true;
    let mut i = 0;
    while i < view.symbols.len() && ok {
        let k = area_symbol_kind(&view.symbols[i], view.literal_bss_size);
        if k == 1 {
            pure += 1;
        } else if k == 2 {
            hdr += 1;
        } else if k == 3 {
            storage += 1;
        } else if k == 4 {
            ok = false;
        }
        i += 1;
    }
    let want_storage = if view.literal_bss_size == 0 { 0 } else { 1 };
    if ok && pure == 1 && hdr == 1 && storage == want_storage {
        Ok(())
    } else {
        Err(verr("object: literal area symbols missing, repeated or misplaced"))
    }
}

/// What `s` is to `area_symbols`: 1 `beamc_pure_literals` in `.rodata`, local, 2 the area header in
/// `.relro`, 3 `beamc_literal_storage` local at the start of `.bss` spanning `bss_size` (local, as
/// the literal symbols: a relocation against them resolves to this object's definition), 4 one of these
/// names (or a literal symbol) misplaced, 0 any other symbol or a literal symbol in its area.
fn area_symbol_kind(s: &super::super::DefinedSymbol, bss_size: u32) -> u8 {
    if s.name == PURE {
        if s.section == SymSection::Rodata && !s.global { 1 } else { 4 }
    } else if s.name == abi::SYM_LITERALS {
        if s.section == SymSection::Relro { 2 } else { 4 }
    } else if s.name == STORAGE {
        if s.section == SymSection::Bss && s.offset == 0 && s.size == bss_size && !s.global { 3 } else { 4 }
    } else if literal_index(&s.name).is_some() {
        if s.section == SymSection::Rodata || s.section == SymSection::Bss { 0 } else { 4 }
    } else {
        0
    }
}

/// The relocations of `.relro` inside the area header `[hb, hb + size)` are exactly the
/// header's own (`ro_base`, and for a packed area `storage_base`, each `Abs64` addend 0 to
/// its area symbol, in that order, over words written 0). Relocations outside the header
/// (the startup glue's descriptors) are not the literal areas'.
fn header_relocs_ok(view: &CompiledProgram, hb: usize, size: usize) -> bool {
    let mut inside: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < view.relro_relocs.len() {
        let at = view.relro_relocs[i].offset as usize;
        // Any relocation whose 8 patched bytes overlap the header, not only those starting in it.
        if at + 8 > hb && at < hb + size {
            inside.push(i);
        }
        i += 1;
    }
    let packed = size == 32;
    let want = if packed { 2 } else { 1 };
    let mut ok = inside.len() == want && lits::rd64(&view.relro, hb) == Some(0);
    if ok {
        let k0 = inside[0];
        ok = reloc_is(&view.relro_relocs[k0], hb, "beamc_pure_literals");
    }
    if ok && packed {
        let k1 = inside[1];
        ok = lits::rd64(&view.relro, hb + STORAGE_BASE) == Some(0) && reloc_is(&view.relro_relocs[k1], hb + STORAGE_BASE, "beamc_literal_storage");
    }
    ok
}

/// The offset of `beamc_pure_literals` in a program whose area symbols were checked.
fn pure_offset(p: &CompiledProgram) -> Result<u32, CompileError> {
    match lits::find(p, PURE) {
        Some(i) => Ok(p.symbols[i].offset),
        None => Err(verr("missing literal area")),
    }
}

/// The area-relative place of literal symbol `s` (`pure`: start of the read-only area).
fn place_of(s: &super::super::DefinedSymbol, pure: u32) -> Option<LitAt> {
    if s.section == SymSection::Rodata && s.offset >= pure {
        Some(LitAt { section: SymSection::Rodata, offset: s.offset - pure })
    } else if s.section == SymSection::Bss {
        Some(LitAt { section: SymSection::Bss, offset: s.offset })
    } else {
        None
    }
}

/// The image's literal symbols, by literal index (`lits::check` made them unique, local, of
/// size 0, in the read-only area or the storage).
fn image_places(out: &CompiledProgram) -> Result<Vec<Option<LitAt>>, CompileError> {
    let pure = pure_offset(out)?;
    let mut places: Vec<Option<LitAt>> = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while i < out.symbols.len() && ok {
        let s = &out.symbols[i];
        if let Some(n) = literal_index(&s.name) {
            let li = n as usize;
            if li >= places.len() {
                places.resize(li + 1, None);
            }
            match place_of(s, pure) {
                Some(at) => {
                    ok = places[li].is_none();
                    places[li] = Some(at);
                }
                None => ok = false,
            }
        }
        i += 1;
    }
    if ok {
        Ok(places)
    } else {
        Err(verr("image literal symbols differ"))
    }
}

/// Every literal symbol of the object is unique, local, of size 0, and at the image's place of
/// its literal (relative to its own area start). Returns which literals the object defines.
fn object_places(view: &CompiledProgram, places: &[Option<LitAt>]) -> Result<Vec<bool>, CompileError> {
    let pure = pure_offset(view)?;
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(places.len(), false);
    let mut ok = true;
    let mut i = 0;
    while i < view.symbols.len() && ok {
        let s = &view.symbols[i];
        if let Some(n) = literal_index(&s.name) {
            let li = n as usize;
            ok = li < places.len() && !seen[li] && !s.global && s.size == 0;
            if ok {
                seen[li] = true;
                ok = match (place_of(s, pure), places[li]) {
                    (Some(a), Some(b)) => a == b,
                    _ => false,
                };
            }
        }
        i += 1;
    }
    if ok {
        Ok(seen)
    } else {
        Err(verr("object: literal symbol repeated, misplaced or not the image's"))
    }
}

/// A relocated reference to a literal or area symbol is to its definition in this object: no
/// such name is referenced outside it, and every referenced literal symbol is defined.
fn references(view: &CompiledProgram, outside: &[alloc::string::String], seen: &[bool]) -> Result<(), CompileError> {
    let mut ok = true;
    let mut i = 0;
    while i < outside.len() && ok {
        ok = !literal_or_area(&outside[i]);
        i += 1;
    }
    let mut k = 0;
    while k < view.relocs.len() && ok {
        ok = referenced_defined(&view.relocs[k].symbol, seen);
        k += 1;
    }
    let mut j = 0;
    while j < view.relro_relocs.len() && ok {
        ok = referenced_defined(&view.relro_relocs[j].symbol, seen);
        j += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("object: a literal reference does not resolve inside the object"))
    }
}

fn literal_or_area(name: &str) -> bool {
    name == PURE || name == STORAGE || literal_index(name).is_some()
}

/// A referenced literal symbol is one the object defines (area symbols: `area_symbols`).
/// The literal names core's `.text` relocations carry (`snapshot`'s `refs`).
pub(super) fn image_refs(img: &CompiledProgram) -> Vec<alloc::string::String> {
    let mut refs: Vec<alloc::string::String> = Vec::new();
    let mut k = 0;
    while k < img.relocs.len() {
        if literal_index(&img.relocs[k].symbol).is_some() {
            refs.push(img.relocs[k].symbol.clone());
        }
        k += 1;
    }
    refs
}

/// Every literal name a relocation of core's code carries is the name of a symbol the object
/// defines (the driver prunes only literal symbols no relocation names), compared byte for byte.
/// `at[n]` is one plus the index of the object's symbol with literal number `n` (`n < bound`).
pub(super) fn refs_defined(view: &CompiledProgram, refs: &[alloc::string::String], bound: usize) -> Result<(), CompileError> {
    let mut at: Vec<usize> = Vec::new();
    at.resize(bound, 0);
    let mut i = 0;
    while i < view.symbols.len() {
        if let Some(n) = literal_index(&view.symbols[i].name) {
            let li = n as usize;
            if li < bound {
                at[li] = i + 1;
            }
        }
        i += 1;
    }
    let mut ok = true;
    let mut k = 0;
    while k < refs.len() && ok {
        ok = ref_defined(view, &at, &refs[k]);
        k += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("object: a literal symbol core's code names is not defined in the object"))
    }
}

/// `name` is a literal name whose number `n` has `at[n]` set to the object symbol named `name`.
fn ref_defined(view: &CompiledProgram, at: &[usize], name: &alloc::string::String) -> bool {
    match literal_index(name) {
        Some(n) => {
            let li = n as usize;
            if li < at.len() && at[li] != 0 {
                view.symbols[at[li] - 1].name == *name
            } else {
                false
            }
        }
        None => false,
    }
}

fn referenced_defined(name: &str, seen: &[bool]) -> bool {
    match literal_index(name) {
        Some(n) => (n as usize) < seen.len() && seen[n as usize],
        None => true,
    }
}
