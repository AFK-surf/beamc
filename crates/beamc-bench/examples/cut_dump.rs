//! Print a program as the certified x86-64 build has it before encoding (`beamc_core::certified_selection`) with the
//! producer's CUT certificates, in Rust's `Debug` format, then what the checker and the certified encoding say of it.
//! The data of `proofs/BeamcProofs/Top/R10/Sample.lean` is this output for `tests/fixtures/r10/r10.beam`:
//!
//!     cargo run -p beamc-bench --example cut_dump -- tests/fixtures/r10/r10.beam

use beamc_bench::headline::selected_program;
use beamc_core::certcheck_mach::check_program_cut;
use beamc_core::Target;

fn main() {
    let target = Target::LinuxX86_64;
    let path = std::env::args().nth(1).expect("usage: cut_dump FILE.beam");
    let beam = std::fs::read(&path).expect("read the module");
    let raws: [&[u8]; 1] = [&beam];
    let mut witness = None;
    let selected = selected_program(&raws, target, |beam, core| {
        witness = Some(beamc_oracle::analyze_program_for(beam, core, target));
        beamc_oracle::analyze_program_for(beam, core, target)
    })
    .expect("select the program");
    let witness = witness.expect("the witness");
    let (low, mach) = match beamc_core::certified_selection(&raws, target, &witness) {
        Ok(selection) => selection,
        // The full certified build names the site of the refusal.
        Err(refusal) => match beamc_core::compile_program_certified(&raws, target, &witness) {
            Err(e) => panic!("refused at {}: {}", e.stage, e.message),
            Ok(_) => panic!(
                "the selection alone is refused: {}: {}",
                refusal.stage, refusal.message
            ),
        },
    };
    let (certs, refused) = beamc_oracle::cut_cert::cut_certs_any(&low, &mach);
    println!("LOW\n{low:#?}\nMACH\n{mach:#?}\nCERTS\n{certs:#?}");
    for (i, why) in refused.iter().enumerate() {
        if let Some(why) = why {
            println!("NO-CERT {i} {why}");
        }
    }
    println!("CHECK {:?}", check_program_cut(&low, target, &mach, &certs));
    match beamc_core::finish_certified(&mach, target, selected.reflection) {
        Ok(_) => println!("ENCODE accept"),
        Err(e) => println!("ENCODE {}: {}", e.stage, e.message),
    }
}
