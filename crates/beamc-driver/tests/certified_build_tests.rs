//! Certified build (`--certified`): the optimizer does not run (lead ruling 2026-12-10). The
//! lifted program goes to `lower_rt` unchanged, as on the optimizer's fallback path. One test
//! per binary: the switch is process-wide.

use beamc_core::Target;
use std::path::Path;

fn build(refs: &[&[u8]], certified: bool) -> Result<Vec<u8>, String> {
    beamc_driver::set_certified_build(certified);
    let p = beamc_driver::compile_beams(refs, Target::LinuxX86_64, true).map_err(|e| format!("{e:?}"))?;
    beamc_driver::write_object(&p).map_err(|e| format!("{e:?}"))
}

#[test]
fn certified_build_skips_the_optimizer() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    let mut differs = 0;
    for name in ["arith.beam", "data_ops.beam", "native_rec.beam", "proc_ring.beam"] {
        let raw = std::fs::read(root.join(name)).expect("fixture");
        let refs = [raw.as_slice()];
        let certified = build(&refs, true).expect("certified build");
        let again = build(&refs, true).expect("certified build");
        assert_eq!(certified, again, "{name}: certified builds are deterministic");
        let default = build(&refs, false).expect("default build");
        if certified != default {
            differs += 1;
        }
    }
    beamc_driver::set_certified_build(false);
    assert!(differs > 0, "the optimizer changes at least one fixture, so the bypass is observable");
}
