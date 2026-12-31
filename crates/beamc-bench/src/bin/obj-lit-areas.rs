//! `obj-lit-areas <program.o>`: the literal areas of an x86-64 ELF object beamc wrote, as the
//! checker's own decoder (`encode::verify::literal_areas`) reads them, in the JSON of
//! `BEAMC_DUMP_LITERAL_AREAS`.
//!
//! For the twin-image probe (tools/machev-probe/twin.sh): a certified build refuses
//! `BEAMC_DUMP_LITERAL_AREAS` (CERTIFIED-CLOSED-INPUTS), so the areas are decoded from the object
//! the certified link read instead (the twin's ld.lld keeps a copy). The decoder reads only the
//! object's `.rodata`, `.data.rel.ro`, its relocations, the size of `.bss.beamc_literals` and the
//! symbols, which this rebuilds from the ELF file (of `.data.rel.ro`'s relocations, those in the
//! area header `beamc_literals`, as before the entry glue adds the tables'); every other field of
//! the program is empty.
//! Malformed input (out-of-range offsets, an unknown relocation type in `.rela.data.rel.ro`) is an
//! error, never a guess.

use beamc_core::encode::verify::literal_areas;
use beamc_core::encode::{CompiledProgram, DefinedSymbol, RelocKind, Relocation, SymSection};
use beamc_core::Target;

fn rd(b: &[u8], at: usize, n: usize) -> Result<u64, String> {
    let s = b.get(at..at + n).ok_or_else(|| format!("read of {n} bytes at {at} out of range"))?;
    Ok(s.iter().rev().fold(0u64, |a, &x| (a << 8) | u64::from(x)))
}

struct Sec {
    name: String,
    kind: u32,
    off: usize,
    size: usize,
    link: usize,
}

fn cstr(b: &[u8], at: usize) -> Result<String, String> {
    let s = b.get(at..).ok_or("string out of range")?;
    let end = s.iter().position(|&c| c == 0).ok_or("unterminated string")?;
    Ok(String::from_utf8_lossy(&s[..end]).into_owned())
}

fn program_of(obj: &[u8]) -> Result<CompiledProgram, String> {
    if obj.get(..6) != Some(b"\x7fELF\x02\x01") || rd(obj, 18, 2)? != 62 || rd(obj, 16, 2)? != 1 {
        return Err("not an x86-64 ELF64 relocatable object".into());
    }
    let shoff = rd(obj, 0x28, 8)? as usize;
    let shentsize = rd(obj, 0x3a, 2)? as usize;
    let shnum = rd(obj, 0x3c, 2)? as usize;
    let shstrndx = rd(obj, 0x3e, 2)? as usize;
    let mut raw = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let h = shoff + i * shentsize;
        raw.push((
            rd(obj, h, 4)? as usize,
            rd(obj, h + 4, 4)? as u32,
            rd(obj, h + 24, 8)? as usize,
            rd(obj, h + 32, 8)? as usize,
            rd(obj, h + 40, 4)? as usize,
        ));
    }
    let strsec = raw.get(shstrndx).ok_or("bad e_shstrndx")?.2;
    let secs: Vec<Sec> = raw
        .iter()
        .map(|&(n, kind, off, size, link)| {
            Ok(Sec { name: cstr(obj, strsec + n)?, kind, off, size, link })
        })
        .collect::<Result<_, String>>()?;
    let bytes = |s: &Sec| -> Result<Vec<u8>, String> {
        if s.kind == 8 {
            return Ok(Vec::new()); // SHT_NOBITS
        }
        obj.get(s.off..s.off + s.size).map(<[u8]>::to_vec).ok_or_else(|| format!("{} out of range", s.name))
    };
    let find = |name: &str| secs.iter().position(|s| s.name == name);
    let i_rodata = find(".rodata").ok_or("no .rodata")?;
    let i_relro = find(".data.rel.ro").ok_or("no .data.rel.ro")?;
    let i_text = find(".text");
    let i_bss = find(".bss.beamc_literals");
    let i_symtab = secs.iter().position(|s| s.kind == 2).ok_or("no .symtab")?;
    let symtab = &secs[i_symtab];
    let strtab = secs.get(symtab.link).ok_or("bad .symtab link")?.off;

    let mut names = Vec::new();
    let mut symbols = Vec::new();
    for k in 0..symtab.size / 24 {
        let e = symtab.off + k * 24;
        let name = cstr(obj, strtab + rd(obj, e, 4)? as usize)?;
        let info = rd(obj, e + 4, 1)? as u8;
        let shndx = rd(obj, e + 6, 2)? as usize;
        let value = rd(obj, e + 8, 8)?;
        let size = rd(obj, e + 16, 8)?;
        let section = if Some(shndx) == i_text {
            Some(SymSection::Text)
        } else if shndx == i_rodata {
            Some(SymSection::Rodata)
        } else if shndx == i_relro {
            Some(SymSection::Relro)
        } else if Some(shndx) == i_bss {
            Some(SymSection::Bss)
        } else {
            None
        };
        if let (Some(section), false) = (section, name.is_empty() || info & 0xf == 3) {
            symbols.push(DefinedSymbol {
                name: name.clone(),
                section,
                offset: u32::try_from(value).map_err(|_| format!("{name}: offset {value}"))?,
                size: u32::try_from(size).map_err(|_| format!("{name}: size {size}"))?,
                global: info >> 4 != 0,
                is_func: info & 0xf == 2,
            });
        }
        names.push(name);
    }
    let mut relro_relocs: Vec<Relocation> = Vec::new();
    for s in secs.iter().filter(|s| s.kind == 4 && s.name == ".rela.data.rel.ro") {
        for k in 0..s.size / 24 {
            let e = s.off + k * 24;
            let info = rd(obj, e + 8, 8)?;
            if info & 0xffff_ffff != 1 {
                return Err(format!(".rela.data.rel.ro: relocation type {} is not R_X86_64_64", info & 0xffff_ffff));
            }
            let symbol = names.get((info >> 32) as usize).ok_or("relocation symbol index")?.clone();
            if symbol.is_empty() {
                // a section symbol (or an unnamed one): the decoder resolves relocations by name
                return Err(format!(".rela.data.rel.ro: the relocation at {} names no symbol", rd(obj, e, 8)?));
            }
            relro_relocs.push(Relocation {
                offset: u32::try_from(rd(obj, e, 8)?).map_err(|_| "relocation offset")?,
                symbol,
                kind: RelocKind::Abs64,
                addend: rd(obj, e + 16, 8)? as i64,
            });
        }
    }
    // The decoder reads the program as the entry glue receives it, whose only `.data.rel.ro`
    // relocations are the literal area header's; the glue adds the tables' (exports, funs, ...)
    // before the object is written. Keep the relocations inside the header (`beamc_literals`).
    let hdr = symbols
        .iter()
        .find(|s| s.name == beamc_core::abi::SYM_LITERALS && s.section == SymSection::Relro)
        .ok_or("no beamc_literals in .data.rel.ro")?;
    let (lo, hi) = (hdr.offset, hdr.offset + hdr.size);
    relro_relocs.retain(|r| lo <= r.offset && r.offset < hi);
    Ok(CompiledProgram {
        target: Target::LinuxX86_64,
        atom_table: Vec::new(),
        text: Vec::new(),
        relocs: Vec::new(),
        funcs: Vec::new(),
        rodata: bytes(&secs[i_rodata])?,
        relro: bytes(&secs[i_relro])?,
        literal_bss_size: match i_bss {
            Some(i) => u32::try_from(secs[i].size).map_err(|_| "bss size")?,
            None => 0,
        },
        relro_relocs,
        symbols,
        stack_maps: Vec::new(),
        pcln: Vec::new(),
        reflection_atoms: Vec::new(),
        reds_sites: Vec::new(),
        step_addrs: Vec::new(),
        safepoint_rets: Vec::new(),
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, path] = &args[..] else {
        eprintln!("usage: obj-lit-areas <program.o>");
        std::process::exit(2);
    };
    let run = || -> Result<String, String> {
        let obj = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        let p = program_of(&obj)?;
        let areas = literal_areas(&p).map_err(|e| format!("literal_areas: {e:?}"))?;
        let pure = p
            .symbols
            .iter()
            .find(|s| {
                s.name == beamc_core::abi_names::tables::PURE_LITERALS_SYMBOL
                    && s.section == SymSection::Rodata
            })
            .ok_or("no beamc_pure_literals in .rodata")?
            .offset;
        Ok(beamc_driver::render_literal_areas(&areas, pure))
    };
    match run() {
        Ok(json) => println!("{json}"),
        Err(e) => {
            eprintln!("obj-lit-areas: {e}");
            std::process::exit(2);
        }
    }
}
