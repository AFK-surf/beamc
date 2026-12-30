//! A certified build checks the written object bytes' literals against the snapshot core's
//! certified entry returned with the image (`CertifiedProgram::literals`, taken before startup
//! glue and symbol pruning): writing an image without that snapshot is refused, never checked
//! against a snapshot of the changed image.
//! One test per binary: the certified switch is process-wide.

use beamc_core::witness::ProgramWitness;
use beamc_core::Target;
use std::path::Path;

#[test]
fn certified_write_needs_the_snapshot_taken_before_glue() {
    let raw = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/f0/f0.beam")).expect("fixture");
    beamc_driver::set_certified_build(true);
    let certified = beamc_core::compile_program_certified(&[raw.as_slice()], Target::LinuxX86_64, &ProgramWitness::default())
        .expect("the F0 sample is certified");
    let (mut p, image) = beamc_driver::CertifiedImage::split(certified);
    let x = beamc_driver::entry_xentry_symbol(&p, "f0", "f", 0).expect("entry");
    beamc_driver::append_entry_glue(&mut p, &x, 0).expect("glue");
    beamc_driver::obj_elf::prune_executable_symbols(&mut p);
    let fallback = beamc_driver::write_object(&p);
    let with = beamc_driver::write_object_with(&p, Some(&image));
    beamc_driver::set_certified_build(false);
    let e = fallback.expect_err("a certified write without the snapshot is refused");
    assert!(e.contains("no copy of the image"), "{e}");
    with.expect("the object matches the snapshot taken before glue");
}
