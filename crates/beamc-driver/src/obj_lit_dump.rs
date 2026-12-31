//! `BEAMC_DUMP_LITERAL_AREAS=<path>`: write the literal areas of the compiled image, as
//! `encode::verify::literal_areas` (the checker's own decoder) reads them, to `<path>` as JSON.
//! Written when the entry glue starts, before it adds `.relro` relocations or repacks `.rodata`
//! (the checker runs on that image). The areas' contents do not depend on where the glue moves
//! them: the `LIT-AREA-LOADED` probe (machev-probe) compares them word by word with the running
//! image, `ro[i]` at the final address of `beamc_pure_literals` + 8 i, `storage[i]` at the final
//! address of `beamc_literal_storage` + 8 i, a reference resolved to its place's address
//! (`readonly`: `beamc_pure_literals` + offset, else `beamc_literal_storage` + offset; the
//! offset carries the tag). `pure_offset` is the pre-glue offset, for reference only.

use beamc_core::encode::verify::{literal_areas, LiteralAreas, LiteralWord};
use beamc_core::encode::{CompiledProgram, SymSection};

/// The JSON of `areas` with the read-only area's offset in `.rodata`.
pub fn render(areas: &LiteralAreas, pure_offset: u32) -> String {
    let mut s = String::from("{\"pure_offset\":");
    s.push_str(&pure_offset.to_string());
    s.push_str(",\"ro\":[");
    for (i, w) in areas.ro.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&w.to_string());
    }
    s.push_str("],\"storage\":[");
    for (i, w) in areas.storage.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        match w {
            LiteralWord::Imm(v) => s.push_str(&format!("{{\"imm\":{v}}}")),
            LiteralWord::Ref(p) => {
                s.push_str(&format!("{{\"readonly\":{},\"offset\":{}}}", p.readonly, p.offset))
            }
        }
    }
    s.push_str("]}");
    s
}

/// Decode `p`'s literal areas and render them; `None` when the program has no literal area.
pub(crate) fn dump(p: &CompiledProgram) -> Option<String> {
    let areas = literal_areas(p).ok()?;
    let pure = p
        .symbols
        .iter()
        .find(|s| {
            s.name == beamc_core::abi_names::tables::PURE_LITERALS_SYMBOL
                && s.section == SymSection::Rodata
        })?
        .offset;
    Some(render(&areas, pure))
}

/// Write the dump when `BEAMC_DUMP_LITERAL_AREAS` names a path (probe builds only).
pub(crate) fn dump_if_requested(p: &CompiledProgram) {
    if let Ok(path) = std::env::var("BEAMC_DUMP_LITERAL_AREAS") {
        if let Some(json) = dump(p) {
            if let Err(e) = std::fs::write(&path, json) {
                eprintln!("beamc: BEAMC_DUMP_LITERAL_AREAS: {path}: {e}");
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::encode::verify::LiteralPlace;

    #[test]
    fn render_shape() {
        let areas = LiteralAreas {
            ro: vec![1, 2],
            storage: vec![
                LiteralWord::Imm(7),
                LiteralWord::Ref(LiteralPlace { readonly: true, offset: 10 }),
            ],
        };
        assert_eq!(
            render(&areas, 64),
            "{\"pure_offset\":64,\"ro\":[1,2],\"storage\":[{\"imm\":7},{\"readonly\":true,\"offset\":10}]}"
        );
    }

    #[test]
    fn compiled_program_with_literals_dumps() {
        let beam = std::fs::read(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/data_ops.beam"))
            .expect("fixture");
        let p = crate::compile_beams(&[beam.as_slice()], beamc_core::Target::LinuxX86_64, true).expect("compiles");
        let json = dump(&p).expect("a literal area");
        assert!(json.starts_with("{\"pure_offset\":"), "{json}");
    }
}
