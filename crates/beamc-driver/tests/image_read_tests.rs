//! `U-ENCODE-ENDS` (`META-EXTRACT-ENCODE`): what the production ends return, against the object
//! `write_object` makes of it (before the driver's startup glue), for many programs. Here the object's tables, read from its bytes as the
//! runtime reads them, are the program's (`DriverAgrees`, the fields an object holds). With
//! `BEAMC_IMAGE_TRACE=<file>` the test also writes both down for `scripts/image-diff.py`, which has
//! Lean read the program (`Image.ofProgram`, `proofs/DiffFuzzMain/ImageRunner.lean`) and compares.

#[path = "common/object_tables.rs"]
mod object_tables;

use beamc_core::encode::verify::objfile::data_view;
use beamc_core::encode::{CompiledProgram, SymSection};
use beamc_core::{abi, beam, witness::ProgramWitness, Target};
use object_tables::{exports, read_object};
use std::fmt::Write;
use std::path::Path;

/// Programs the certified build accepts (`twinlit.beam`: `erlc +deterministic tools/machev-probe/twinlit.erl`).
const CERTIFIED: &[&[&str]] = &[
    &["tests/fixtures/f0/f0.beam"],
    &["tests/fixtures/f0lit/f0lit.beam"],
    &["tests/fixtures/twinlit/twinlit.beam"],
    &["crates/beamc-driver/tests/e2e_fixtures/e2e_family_none.beam"],
    &["crates/beamc-driver/tests/e2e_fixtures/cache_const/v1/e2e_cache_const.beam"],
    &["crates/beamc-driver/tests/popular_apps_fixtures/otp/math.beam"],
    &[
        "tests/fixtures/f0/f0.beam",
        "tests/fixtures/f0lit/f0lit.beam",
        "tests/fixtures/twinlit/twinlit.beam",
        "crates/beamc-driver/tests/popular_apps_fixtures/otp/math.beam",
    ],
];

/// Programs it refuses, built by `compile_program`: the certified ones have no closure, and few
/// literals. The ends and the reading are the same.
const PRODUCTION: &[&[&str]] = &[
    &["crates/beamc-core/tests/fixtures/lambdas.beam"],
    &["tests/fixtures/proc_ring.beam"],
    &["tests/fixtures/data_ops.beam"],
    &["crates/beamc-driver/tests/e2e_fixtures/local_fun_identity.beam"],
    &["crates/beamc-driver/tests/e2e_fixtures/module_reflection.beam"],
    &["crates/beamc-driver/tests/e2e_fixtures/e2e_apply_long_args.beam"],
    &["crates/beamc-driver/tests/popular_apps_fixtures/gaps/pa_gap_bs_select.beam"],
    &["crates/beamc-driver/tests/e2e_fixtures/l4h/sbx@labels.beam"],
    &[
        "crates/beamc-driver/tests/e2e_fixtures/l4h/gleam@json.beam",
        "crates/beamc-driver/tests/e2e_fixtures/l4h/gleam@result.beam",
        "crates/beamc-driver/tests/e2e_fixtures/l4h/gleam@dict.beam",
    ],
];

/// The place of a literal symbol relative to its area's start, in the image and in the object: the
/// startup glue may move an area, not what lies in it (`LitAgrees`).
fn literal_places(p: &CompiledProgram) -> Vec<(String, SymSection, i64)> {
    let area = |section| {
        let name = if section == SymSection::Bss { "beamc_literal_storage" } else { "beamc_pure_literals" };
        p.symbols.iter().find(|s| s.name == name && s.section == section).map_or(0, |s| i64::from(s.offset))
    };
    let mut out: Vec<_> = p
        .symbols
        .iter()
        .filter(|s| s.name.starts_with("beamc_lit_"))
        .map(|s| (s.name.clone(), s.section, i64::from(s.offset) - area(s.section)))
        .collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

#[test]
fn an_object_holds_the_tables_of_the_program_the_ends_return() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let target = Target::LinuxX86_64;
    let mut trace = String::new();
    let (mut funs, mut literals, mut bss) = (0, 0, 0);
    for (kind, programs) in [("certified", CERTIFIED), ("production", PRODUCTION)] {
        for paths in programs {
            let names: Vec<&str> = paths.iter().map(|p| p.rsplit('/').next().unwrap()).collect();
            let id = format!("{kind}:{}", names.join("+"));
            let raws: Vec<Vec<u8>> = paths.iter().map(|p| std::fs::read(root.join(p)).expect(p)).collect();
            let refs: Vec<&[u8]> = raws.iter().map(Vec::as_slice).collect();
            let w = ProgramWitness::default();
            let out = if kind == "certified" {
                beamc_core::compile_program_certified(&refs, target, &w).map(|c| c.program)
            } else {
                assert!(beamc_core::compile_program_certified(&refs, target, &w).is_err(), "{id}: list it as certified");
                beamc_core::compile_program(&refs, target, &w)
            }
            .unwrap_or_else(|e| panic!("{id}: {e:?}"));
            let obj = beamc_driver::write_object(&out).expect("write_object");
            let back = read_object(&obj, target);
            let view = data_view(&obj).expect("data view").data;

            assert!(back.text.starts_with(&out.text), "{id}: the object's .text starts with the code");
            assert_eq!(back.rows, out.stack_maps, "{id}: stack maps");
            assert_eq!(back.exports.as_ref(), Some(&exports(&out)), "{id}: export rows");
            assert_eq!(back.relocs, out.relocs, "{id}: relocations");
            assert_eq!(back.atoms, out.atom_table, "{id}: atoms");
            let xret = out.symbols.iter().find(|s| s.name == abi::SYM_XRET && s.section == SymSection::Text);
            assert_eq!(Some(back.xret), xret.map(|s| s.offset), "{id}: beamc_xret");
            let places = literal_places(&out);
            assert_eq!(literal_places(&view), places, "{id}: literal symbols");

            // Each local fun row is a lambda of its module's FunT, under its index.
            let mut signatures = Vec::new();
            for raw in &refs {
                let m = beam::decode_module(raw).expect("decode");
                let module = back.atoms.iter().position(|a| *a == m.name).expect("module atom") as u32;
                for f in &m.funs {
                    signatures.push(((module, f.index), (f.arity - f.num_free, f.num_free)));
                }
            }
            for &((_, free, module), index) in &back.local_funs {
                let found = signatures.iter().find(|s| s.0 == (module, index));
                assert_eq!(found.map(|s| s.1 .1), Some(free), "{id}: fun row {module}/{index}");
            }
            funs += back.local_funs.len();
            literals += places.len();
            bss += places.iter().filter(|p| p.1 == SymSection::Bss).count();

            writeln!(trace, "CASE {id}\nPROGRAM {out:?}\nTEXT {:?}\nROWS {:?}", back.text, back.rows).unwrap();
            writeln!(trace, "EXPORTS {:?}\nRELOCS {:?}", back.exports.unwrap(), back.relocs).unwrap();
            writeln!(trace, "ATOMS {:?}\nXRET {}", back.atoms, back.xret).unwrap();
            writeln!(trace, "LOCALFUNS {:?}\nFUNT {signatures:?}", back.local_funs).unwrap();
        }
    }
    eprintln!("{funs} local fun rows, {literals} literal symbols ({bss} in .bss)");
    assert!(funs > 0 && literals > bss && bss > 0, "a table with no row in any program");
    if let Some(path) = std::env::var_os("BEAMC_IMAGE_TRACE") {
        std::fs::write(path, trace).expect("write the trace");
    }
}
