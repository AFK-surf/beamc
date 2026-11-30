//! `beamc` CLI driver: compiles closed-world OTP 29 `.beam` files into ELF64 / Mach-O objects and
//! standalone executables. (Track 2: opus-backend)

use std::path::PathBuf;

use beamc_core::compile_program;
use beamc_core::witness::ProgramWitness;
use beamc_driver::cas::{module_key, program_key, Cas};
use beamc_driver::link::{host_target, link, LinkOptions};
use beamc_driver::{parse_target, write_object};

const USAGE: &str = "usage: beamc [--target linux-x86_64|linux-aarch64|macos-aarch64] [-o out] \
[--emit obj|exe] [--cache-dir DIR] [--runtime libbeamrt.a]... [--link-extra file]... <module.beam>...";

fn fail(msg: impl std::fmt::Display) -> ! {
    eprintln!("beamc: {msg}");
    std::process::exit(1);
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        eprintln!("{USAGE}");
        std::process::exit(2);
    }
    let mut target = host_target();
    let mut output: Option<PathBuf> = None;
    let mut emit_exe = false;
    let mut cache_dir: Option<PathBuf> = None;
    let mut runtime_libs = Vec::new();
    let mut extra = Vec::new();
    let mut inputs = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let next = || {
            args.get(i + 1)
                .cloned()
                .unwrap_or_else(|| fail(format!("missing value for {a}")))
        };
        match a {
            "--target" => {
                target = parse_target(&next())
                    .unwrap_or_else(|| fail(format!("unknown target {}", next())));
                i += 2;
            }
            "-o" => {
                output = Some(PathBuf::from(next()));
                i += 2;
            }
            "--emit" => {
                emit_exe = match next().as_str() {
                    "obj" => false,
                    "exe" => true,
                    other => fail(format!("unknown --emit {other}")),
                };
                i += 2;
            }
            "--cache-dir" => {
                cache_dir = Some(PathBuf::from(next()));
                i += 2;
            }
            "--runtime" => {
                runtime_libs.push(PathBuf::from(next()));
                i += 2;
            }
            "--link-extra" => {
                extra.push(PathBuf::from(next()));
                i += 2;
            }
            _ => {
                inputs.push(PathBuf::from(a));
                i += 1;
            }
        }
    }
    let owned: Vec<Vec<u8>> = inputs
        .iter()
        .map(|p| {
            std::fs::read(p)
                .unwrap_or_else(|e| fail(format!("failed to read {}: {e}", p.display())))
        })
        .collect();
    let slices: Vec<&[u8]> = owned.iter().map(|v| v.as_slice()).collect();
    let witness = ProgramWitness::default();
    let build = || -> Result<Vec<u8>, String> {
        let compiled = compile_program(&slices, target, &witness)
            .map_err(|e| format!("compile error [{}]: {}", e.stage, e.message))?;
        eprintln!(
            "beamc: compiled {} modules ({} bytes .text, {} stack maps) for {:?}",
            slices.len(),
            compiled.text.len(),
            compiled.stack_maps.len(),
            compiled.target
        );
        write_object(&compiled)
    };
    let object = match &cache_dir {
        Some(dir) => {
            let cas = Cas::open(dir).unwrap_or_else(|e| fail(format!("cache: {e}")));
            let keys: Vec<_> = owned.iter().map(|m| module_key(target, m, b"")).collect();
            let key = program_key(target, &keys, b"");
            if let Some(b) = cas.get(&key) {
                eprintln!("beamc: cache hit {}", key.hex());
                b
            } else {
                let b = build().unwrap_or_else(|e| fail(e));
                cas.put(&key, &b)
                    .unwrap_or_else(|e| fail(format!("cache: {e}")));
                b
            }
        }
        None => build().unwrap_or_else(|e| fail(e)),
    };
    let out = output.unwrap_or_else(|| PathBuf::from(if emit_exe { "a.out" } else { "a.o" }));
    if emit_exe {
        let obj = out.with_extension("beamc.o");
        std::fs::write(&obj, &object).unwrap_or_else(|e| fail(e));
        let mut inputs = vec![obj];
        inputs.extend(extra);
        link(&LinkOptions {
            target,
            inputs,
            runtime_libs,
            output: out.clone(),
            extra_args: Vec::new(),
        })
        .unwrap_or_else(|e| fail(e));
    } else {
        std::fs::write(&out, &object).unwrap_or_else(|e| fail(e));
    }
    eprintln!("beamc: wrote {}", out.display());
}
