// Measurement-only probe (never commit): OptStats with and without proof mode.
use beamc_core::opt;
use std::path::Path;
use std::sync::atomic::Ordering;

fn stats(task: &str, proof: bool) -> opt::OptStats {
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/clbg_fixtures");
    let mut files = vec![base.join(format!("{task}.beam"))];
    for m in ["lists", "io_lib", "io_lib_format", "io_real"] {
        files.push(base.join(format!("otp29/{m}.beam")));
    }
    let raw: Vec<Vec<u8>> = files.iter().map(|p| std::fs::read(p).unwrap()).collect();
    let slices: Vec<&[u8]> = raw.iter().map(|v| v.as_slice()).collect();
    let beam = beamc_driver::pipeline::decode_all(&slices).unwrap();
    let ssa = beamc_core::ssa::lift_program(&beam).unwrap();
    let (inf, value_facts) = beamc_oracle::infer_values(&beam, &ssa);
    let fx = opt::facts::check(&ssa, &value_facts);
    let mut w = beamc_oracle::plan_with_facts(&ssa, &inf, value_facts, &fx, &mut |_| {});
    opt::PROOF_MODE.store(proof, Ordering::Relaxed);
    if proof {
        w.inline_sites.clear();
        w.type_hints.clear();
    }
    let mut t = beamc_driver::Timings::default();
    let (_, st) = beamc_driver::pipeline::optimize_program_par(&ssa, &w, Some(fx), &mut t).unwrap();
    opt::PROOF_MODE.store(false, Ordering::Relaxed);
    st
}

#[test]
fn proof_mode_counters() {
    for task in ["nbody", "spectralnorm", "fannkuchredux", "mandelbrot"] {
        let n = stats(task, false);
        let p = stats(task, true);
        println!("{task}: normal inlined={} dual_abi={} spec_loops={} | proof inlined={} dual_abi={} spec_loops={}",
            n.inlined, n.dual_abi, n.spec_loops, p.inlined, p.dual_abi, p.spec_loops);
        assert_eq!((p.inlined, p.dual_abi, p.spec_loops), (0, 0, 0));
        assert!(n.inlined + n.dual_abi + n.spec_loops > 0);
    }
}
