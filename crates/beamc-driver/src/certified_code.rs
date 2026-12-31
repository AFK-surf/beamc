//! The object a certified build writes carries the code core returned (`META-DRIVER`, the `text` and
//! `relocs` clauses of `DriverAgrees`, `Top/Pipeline.lean`): the driver adds startup glue, prunes
//! symbols and serializes in between, so the bytes about to be written are read back and compared
//! with a copy taken when core returned them. A difference refuses the write.

use crate::obj_elf::reloc_type;
use beamc_core::encode::verify::objlits::LitSnapshot;
use beamc_core::encode::{CompiledProgram, Relocation, SymSection};
use beamc_core::{CertifiedProgram, Target};
use std::collections::HashMap;
use std::sync::Arc;

/// What core's certified entry returned, kept as returned until `write_object_with` checks the
/// written object bytes against it: the literal snapshot, the code and its relocations.
#[derive(Clone)]
pub struct CertifiedImage(Arc<Parts>);

struct Parts {
    target: Target,
    literals: LitSnapshot,
    text: Vec<u8>,
    relocs: Vec<Relocation>,
    /// The symbols core's image defines: the offset of those in `.text`, `None` for the others.
    defines: HashMap<String, Option<u32>>,
}

impl CertifiedImage {
    /// The program core returned, to add glue to, and the copy to check the object against.
    pub fn split(certified: CertifiedProgram) -> (CompiledProgram, Self) {
        let CertifiedProgram { program, literals } = certified;
        let parts = Parts {
            target: program.target,
            literals,
            text: program.text.clone(),
            relocs: program.relocs.clone(),
            defines: program
                .symbols
                .iter()
                .map(|s| (s.name.clone(), (s.section == SymSection::Text).then_some(s.offset)))
                .collect(),
        };
        (program, Self(Arc::new(parts)))
    }

    /// The literal snapshot, unchanged.
    pub fn literals(&self) -> &LitSnapshot {
        &self.0.literals
    }

    /// The object's `.text` starts with core's code, and its relocation table with core's
    /// relocations (offset, type, symbol name, addend); every further relocation lies past core's code,
    /// in the glue. The names mean what they mean in core's image: a symbol core defines in `.text` is
    /// there at core's offset, one a relocation of core's names is undefined when core did not define
    /// it (so the glue cannot stand in for a runtime function), and in a data section when core defined
    /// it in one. The place inside a data section is not compared here: the writer repacks `.rodata`
    /// (`verify_object_literals` places the literals).
    pub(crate) fn check_code(&self, obj: &[u8]) -> Result<(), String> {
        let Parts { target, text: own, relocs: own_relocs, defines, .. } = &*self.0;
        let Code { text, relocs, symbols } = code(obj, *target).ok_or("not an ELF object for the target whose code this check reads")?;
        if !text.starts_with(own) {
            let at = own.iter().zip(text).position(|(a, b)| a != b);
            return Err(at.map_or_else(
                || format!("the object's code has {} bytes, core returned {}", text.len(), own.len()),
                |at| format!("the object's code differs from core's at byte {at:#x}"),
            ));
        }
        if relocs.len() < own_relocs.len() {
            return Err(format!("the object's code has {} relocations, core returned {}", relocs.len(), own_relocs.len()));
        }
        let (kept, added) = relocs.split_at(own_relocs.len());
        for (i, (r, own)) in kept.iter().zip(own_relocs).enumerate() {
            let same = r.offset == u64::from(own.offset)
                && r.kind == reloc_type(*target, own.kind)?
                && r.symbol == own.symbol.as_bytes()
                && r.addend == own.addend
                && match (defines.get(&own.symbol), r.place) {
                    (None, Place::Undefined) | (Some(None), Place::Data) => true,
                    (Some(Some(at)), Place::Text(value)) => value == u64::from(*at),
                    _ => false,
                };
            if !same {
                return Err(format!("code relocation {i} of the object is {r}, core returned {own:?}"));
            }
        }
        for (name, place) in symbols {
            let Some(Some(at)) = std::str::from_utf8(name).ok().and_then(|n| defines.get(n)) else { continue };
            if !matches!(place, Place::Text(value) if value == u64::from(*at)) {
                return Err(format!("the object has {} at {place:?}, core at {at:#x} of the code", String::from_utf8_lossy(name)));
            }
        }
        // a field may start before its bytes end, never the reverse: past the code means disjoint from it
        match added.iter().find(|r| r.offset < own.len() as u64) {
            Some(r) => Err(format!("the object relocates core's code at {r}, which core does not")),
            None => Ok(()),
        }
    }
}

impl std::fmt::Debug for CertifiedImage {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("CertifiedImage")
    }
}

/// Where the object defines a symbol.
#[derive(Clone, Copy, Debug)]
enum Place {
    Undefined,
    Text(u64),
    Data,
}

struct Rela<'a> {
    offset: u64,
    kind: u32,
    symbol: &'a [u8],
    place: Place,
    addend: i64,
}

impl std::fmt::Display for Rela<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let symbol = String::from_utf8_lossy(self.symbol);
        write!(f, "{:#x} type {} {symbol} ({:?}) {:+}", self.offset, self.kind, self.place, self.addend)
    }
}

struct Section {
    name: usize,
    kind: u32,
    offset: usize,
    size: usize,
    link: usize,
    info: usize,
}

struct Code<'a> {
    text: &'a [u8],
    relocs: Vec<Rela<'a>>,
    symbols: Vec<(&'a [u8], Place)>,
}

/// The one `.text` section of an ELF64 object for `target`, the relocations that apply to it, in
/// file order, and every symbol; `None` for any other file.
fn code(obj: &[u8], target: Target) -> Option<Code<'_>> {
    const SHT_PROGBITS: u32 = 1;
    const SHT_SYMTAB: u32 = 2;
    const SHT_RELA: u32 = 4;
    const SHT_REL: u32 = 9;
    let machine = match target {
        Target::LinuxX86_64 => 62,
        Target::LinuxAArch64 => 183,
        Target::MacOSAArch64 => return None,
    };
    let u16_at = |at: usize| Some(u16::from_le_bytes(*obj.get(at..)?.first_chunk()?));
    let u32_at = |at: usize| Some(u32::from_le_bytes(*obj.get(at..)?.first_chunk()?));
    let u64_at = |at: usize| Some(u64::from_le_bytes(*obj.get(at..)?.first_chunk()?));
    let usize_at = |at: usize| usize::try_from(u64_at(at)?).ok();
    if obj.get(..6)? != b"\x7fELF\x02\x01" || u16_at(18)? != machine || u16_at(58)? != 64 {
        return None;
    }
    let table = usize_at(40)?;
    let sections: Vec<Section> = (0..usize::from(u16_at(60)?))
        .map(|i| {
            let at = table.checked_add(64 * i)?;
            Some(Section {
                name: u32_at(at)? as usize,
                kind: u32_at(at + 4)?,
                offset: usize_at(at + 24)?,
                size: usize_at(at + 32)?,
                link: u32_at(at + 40)? as usize,
                info: u32_at(at + 44)? as usize,
            })
        })
        .collect::<Option<_>>()?;
    let bytes = |s: &Section| obj.get(s.offset..s.offset.checked_add(s.size)?);
    let string = |table: usize, at: usize| {
        let rest = bytes(sections.get(table)?)?.get(at..)?;
        rest.get(..rest.iter().position(|&b| b == 0)?)
    };
    let names = usize::from(u16_at(62)?);
    let mut found = None;
    for (i, s) in sections.iter().enumerate() {
        if string(names, s.name)? == b".text" && (s.kind != SHT_PROGBITS || found.replace(i).is_some()) {
            return None;
        }
    }
    let text = found?;
    // a symbol row: name, info, other, section index, value, size
    let symbol = |t: &Section, i: usize| {
        let row: &[u8; 24] = bytes(t)?.get(i.checked_mul(24)?..)?.first_chunk()?;
        let place = match usize::from(u16::from_le_bytes([row[6], row[7]])) {
            0 => Place::Undefined,
            s if s == text => Place::Text(u64::from_le_bytes(*row[8..].first_chunk()?)),
            _ => Place::Data,
        };
        Some((string(t.link, u32::from_le_bytes(*row.first_chunk()?) as usize)?, place))
    };
    let mut symbols = Vec::new();
    for t in sections.iter().filter(|t| t.kind == SHT_SYMTAB) {
        for i in 0..t.size / 24 {
            symbols.push(symbol(t, i)?);
        }
    }
    let mut relocs = Vec::new();
    for s in sections.iter().filter(|s| matches!(s.kind, SHT_RELA | SHT_REL) && s.info == text) {
        let table = sections.get(s.link).filter(|t| s.kind == SHT_RELA && t.kind == SHT_SYMTAB)?;
        let (rows, rest) = bytes(s)?.as_chunks::<24>();
        if !rest.is_empty() {
            return None;
        }
        for row in rows {
            let word = |at: usize| Some(u64::from_le_bytes(*row.get(at..)?.first_chunk()?));
            let info = word(8)?;
            let (name, place) = symbol(table, (info >> 32) as usize)?;
            relocs.push(Rela {
                offset: word(0)?,
                kind: info as u32,
                symbol: name,
                place,
                addend: word(16)? as i64,
            });
        }
    }
    Some(Code { text: bytes(&sections[text])?, relocs, symbols })
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::witness::ProgramWitness;

    /// The F0 sample as core's certified entry returns it (after `edit`), and the object written after the glue is
    /// added and the symbols pruned.
    fn sample(edit: fn(&mut CompiledProgram)) -> (CertifiedImage, CompiledProgram) {
        let raw = include_bytes!("../../../tests/fixtures/f0/f0.beam").as_slice();
        let mut certified = beamc_core::compile_program_certified(&[raw], Target::LinuxX86_64, &ProgramWitness::default())
            .expect("the F0 sample is certified");
        edit(&mut certified.program);
        let (mut p, image) = CertifiedImage::split(certified);
        let x = crate::entry_xentry_symbol(&p, "f0", "f", 0).expect("entry");
        crate::append_entry_glue(&mut p, &x, 0).expect("glue");
        crate::obj_elf::prune_executable_symbols(&mut p);
        (image, p)
    }

    #[test]
    fn the_written_object_carries_cores_code_and_relocations() {
        let (image, p) = sample(|_| ());
        let Parts { text, relocs, .. } = &*image.0;
        // the glue adds code and relocations after core's, and both are there to compare
        assert!(p.text.len() > text.len() && p.relocs.len() > relocs.len() && relocs.len() > 1);
        image.check_code(&crate::obj_elf::write_elf(&p).unwrap()).expect("the object as written");
        assert!(image.check_code(&crate::obj_elf::write_elf(&p).unwrap()[..200]).is_err(), "a cut object");

        type Edit = fn(&mut CompiledProgram, usize);
        let n = text.len();
        let bad: [(&str, Edit, &str); 10] = [
            ("first code byte", |p, _| p.text[0] ^= 1, "at byte 0x0"),
            ("last code byte", |p, n| p.text[n - 1] ^= 1, "differs from core's at byte"),
            ("relocation moved", |p, _| p.relocs[0].offset += 1, "code relocation 0"),
            ("another symbol", |p, _| p.relocs[1].symbol.push('x'), "code relocation 1"),
            ("another addend", |p, _| p.relocs[0].addend += 1, "code relocation 0"),
            ("two relocations swapped", |p, _| p.relocs.swap(0, 1), "code relocation 0"),
            ("a relocation dropped", |p, _| drop(p.relocs.remove(0)), "code relocation"),
            ("every relocation dropped", |p, _| p.relocs.clear(), "has 0 relocations"),
            ("a relocation added in core's code", |p, n| {
                let last = Relocation { offset: n as u32 - 4, ..p.relocs[p.relocs.len() - 1].clone() };
                p.relocs.push(last);
            }, "which core does not"),
            ("a runtime function defined by the glue", |p, n| {
                let runtime = p.relocs.iter().find(|r| p.symbols.iter().all(|s| s.name != r.symbol)).expect("a call to the runtime");
                let name = runtime.symbol.clone();
                let main = p.symbols.iter().find(|s| s.name == "main").expect("the glue").clone();
                assert!(main.offset as usize >= n);
                p.symbols.push(beamc_core::encode::DefinedSymbol { name, ..main });
            }, "(Text("),
        ];
        for (what, edit, why) in bad {
            let mut q = p.clone();
            edit(&mut q, n);
            let e = image.check_code(&crate::obj_elf::write_elf(&q).unwrap()).expect_err(what);
            assert!(e.contains(why), "{what}: {e}");
        }
        // a relocation of another type: the same field, `R_X86_64_PC32` for `R_X86_64_PLT32`
        let mut q = p.clone();
        use beamc_core::encode::RelocKind::{X86Pc32, X86PcRel32};
        q.relocs[0].kind = if q.relocs[0].kind == X86Pc32 { X86PcRel32 } else { X86Pc32 };
        let e = image.check_code(&crate::obj_elf::write_elf(&q).unwrap()).expect_err("another type");
        assert!(e.contains("code relocation 0"), "{e}");
        // what the driver adds after core's code is the glue's own business
        let mut q = p.clone();
        q.text[n..].fill(0x90);
        image.check_code(&crate::obj_elf::write_elf(&q).unwrap()).expect("only the glue changed");
        // a relocation of core's to a symbol core defines in `.text` (the sample has none): the symbol
        // has to stay where core put it
        let (image, p) = sample(|p| {
            let text = p.symbols.iter().find(|s| s.section == SymSection::Text && s.name == beamc_core::abi::SYM_XRET).expect("xret");
            let symbol = text.name.clone();
            p.relocs[0].symbol = symbol;
        });
        image.check_code(&crate::obj_elf::write_elf(&p).unwrap()).expect("the symbol in its place");
        let mut q = p;
        q.symbols.iter_mut().find(|s| s.name == beamc_core::abi::SYM_XRET).expect("kept").offset += 1;
        let e = image.check_code(&crate::obj_elf::write_elf(&q).unwrap()).expect_err("the symbol moved");
        assert!(e.contains("code relocation 0"), "{e}");
    }

    /// Each of core's symbols that is still in the object: a code symbol moved by one byte is refused,
    /// referenced by core's code or not, and so is a runtime function's name defined by the glue.
    #[test]
    fn core_symbols_keep_their_places() {
        let (image, p) = sample(|_| ());
        let Parts { text, relocs, defines, .. } = &*image.0;
        let refused = |q: &CompiledProgram, what: &str| {
            image.check_code(&crate::obj_elf::write_elf(q).unwrap()).expect_err(what);
        };
        let mut moved = 0;
        for i in (0..p.symbols.len()).filter(|&i| matches!(defines.get(&p.symbols[i].name), Some(Some(_)))) {
            let mut q = p.clone();
            q.symbols[i].offset += 1;
            refused(&q, &p.symbols[i].name);
            q.symbols[i].offset -= 1;
            q.symbols[i].section = SymSection::Rodata;
            refused(&q, &p.symbols[i].name);
            moved += 1;
        }
        let runtime: std::collections::BTreeSet<&str> =
            relocs.iter().map(|r| r.symbol.as_str()).filter(|s| !defines.contains_key(*s)).collect();
        for name in &runtime {
            let mut q = p.clone();
            q.symbols.push(beamc_core::encode::DefinedSymbol {
                name: name.to_string(),
                section: SymSection::Text,
                offset: text.len() as u32,
                size: 0,
                global: false,
                is_func: true,
            });
            refused(&q, name);
        }
        assert!(moved > 1 && runtime.len() > 1, "{moved} code symbols, runtime functions {runtime:?}");
    }
}
