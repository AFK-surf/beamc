//! `beamc` CLI driver: compiles closed-world OTP 29 `.beam` files into standalone ELF64 / Mach-O executables.
//! (Track 2: opus-backend)

use beamc_core::witness::ProgramWitness;
use beamc_core::{compile_program, Target};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: beamc [--target linux-x86_64|linux-aarch64|macos-aarch64] [-o out] <module.beam>...");
        std::process::exit(2);
    }
    let mut target = if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Target::MacOSAArch64
    } else if cfg!(target_arch = "aarch64") {
        Target::LinuxAArch64
    } else {
        Target::LinuxX86_64
    };
    let mut inputs = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--target" && i + 1 < args.len() {
            target = match args[i + 1].as_str() {
                "linux-x86_64" => Target::LinuxX86_64,
                "linux-aarch64" => Target::LinuxAArch64,
                "macos-aarch64" => Target::MacOSAArch64,
                other => {
                    eprintln!("unknown target: {other}");
                    std::process::exit(2);
                }
            };
            i += 2;
        } else if args[i] == "-o" && i + 1 < args.len() {
            i += 2;
        } else {
            inputs.push(args[i].clone());
            i += 1;
        }
    }
    let mut owned = Vec::with_capacity(inputs.len());
    for path in &inputs {
        match std::fs::read(path) {
            Ok(bytes) => owned.push(bytes),
            Err(e) => {
                eprintln!("failed to read {path}: {e}");
                std::process::exit(1);
            }
        }
    }
    let slices: Vec<&[u8]> = owned.iter().map(|v| v.as_slice()).collect();
    match compile_program(&slices, target, &ProgramWitness::default()) {
        Ok(compiled) => {
            println!(
                "compiled {} modules ({} bytes .text) for {:?}",
                slices.len(),
                compiled.text.len(),
                compiled.target
            );
        }
        Err(err) => {
            eprintln!("compile error [{}]: {}", err.stage, err.message);
            std::process::exit(1);
        }
    }
}
