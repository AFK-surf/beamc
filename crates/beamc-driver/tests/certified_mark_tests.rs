//! The certified mark of an executable (R-RT-BIF-GATE): `PROGRAM_DESC_FLAG_CERTIFIED` in the
//! program descriptor's magic. Its only writer is the entry glue
//! (`append_entry_glue_with_bundle`), and only in a certified build; its only reader is
//! beamrt's `program::link_bif_families`, which then gates the builtins and NIFs the image
//! may run. One test per binary: the certified switch is process-wide.

use beamc_core::abi_names::tables::{PROGRAM_DESC_FLAG_CERTIFIED, PROGRAM_DESC_FLAG_MASK};
use beamc_core::abi_names::PROGRAM_DESC_SYMBOL;
use beamc_core::encode::SymSection;
use beamc_core::Target;
use std::path::Path;

/// The magic the glue writes for the F0 sample, in the current build mode.
fn glued_magic() -> u64 {
    let beam = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/f0/f0.beam"))
        .expect("fixture");
    let mut program = beamc_driver::compile_beams(&[beam.as_slice()], Target::LinuxX86_64, true)
        .expect("the F0 sample compiles in both modes");
    let entry = beamc_driver::entry_xentry_symbol(&program, "f0", "f", 0).unwrap();
    beamc_driver::append_entry_glue_with_bundle(&mut program, &entry, 0, false, &beamc_driver::Bundle::default())
        .unwrap();
    let at = program
        .symbols
        .iter()
        .find(|s| s.name == PROGRAM_DESC_SYMBOL && s.section == SymSection::Relro)
        .expect("descriptor")
        .offset as usize;
    u64::from_le_bytes(*program.relro[at..].first_chunk().unwrap())
}

#[test]
fn only_a_certified_build_marks_its_executable_certified() {
    assert_ne!(PROGRAM_DESC_FLAG_CERTIFIED & PROGRAM_DESC_FLAG_MASK, 0, "the mark is a descriptor flag");
    beamc_driver::set_certified_build(false);
    assert_eq!(glued_magic() & PROGRAM_DESC_FLAG_CERTIFIED, 0, "a build that is not --certified is unmarked");
    beamc_driver::set_certified_build(true);
    assert_ne!(glued_magic() & PROGRAM_DESC_FLAG_CERTIFIED, 0, "a --certified executable is marked");
    beamc_driver::set_certified_build(false);
}
