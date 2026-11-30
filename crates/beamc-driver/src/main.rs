//! `beamc` CLI driver: compiles closed-world OTP 29 `.beam` files into ELF64 / Mach-O objects and
//! standalone native executables linked against `libbeamrt.a`.

use std::path::PathBuf;

use beamc_driver::archive::write_archive;
use beamc_driver::cas::{module_key, program_key, Cas};
use beamc_driver::link::{host_target, link, link_executable, LinkOptions};
use beamc_driver::{
    append_entry_glue, compile_beams, compile_incremental, entry_xentry_symbol, parse_target,
    write_object,
};

const USAGE: &str = "usage: beamc [--target linux-x86_64|linux-aarch64|macos-aarch64] [-o out] \
[--emit obj|exe] [--entry mod:fun[/1]] [--no-opt] [--cache-dir DIR] [--runtime libbeamrt.a]... \
[--link-extra file]... <module.beam>...

  --emit exe --entry mod:fun[/1]  standalone executable: runs mod:fun() (or mod:fun(Argv),
                               Argv = command-line arguments as strings) in the first process
                               (needs --runtime path/to/libbeamrt.a or $BEAMRT_LIB)
  --no-opt                     skip the beamc-oracle witnesses (A/B baseline, debugging)
  --cache-dir DIR              CAS of per-module objects: every module compiles in isolation
                               and is cached under hash(module bytes, target, flags); warm
                               rebuilds after one-module changes hit the cache on all other
                               modules (Cue-scale incremental, see CORPUS_AUDIT.md §5). The
                               output is an ar(1) archive of the module objects when
                               multiple modules are given, or a single .o otherwise.";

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
    let mut entry: Option<(String, String, u16)> = None;
    let mut use_oracle = true;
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
            "--entry" => {
                let v = next();
                let (mf, arity) = match v.rsplit_once('/') {
                    Some((mf, a)) => (
                        mf.to_string(),
                        a.parse::<u16>()
                            .unwrap_or_else(|_| fail("--entry expects mod:fun[/0|/1]")),
                    ),
                    None => (v.clone(), 0),
                };
                let (m, f) = mf
                    .split_once(':')
                    .unwrap_or_else(|| fail("--entry expects mod:fun[/0|/1]"));
                entry = Some((m.to_string(), f.to_string(), arity));
                i += 2;
            }
            "--no-opt" => {
                use_oracle = false;
                i += 1;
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
    // Per-module CAS path: when `--cache-dir` is set and more than one module is given, we
    // compile each module in isolation (open world, cross-module calls become `CallApply`
    // resolved by `beamrt` at run time) and cache each `.o` keyed only on its own bytes +
    // target + flags. Changing one module out of N invalidates one entry; the other N−1
    // come straight from CAS. This replaces the earlier program-key CAS (which hashed the
    // whole program, so any change recompiled everything — see CORPUS_AUDIT.md §5).
    let incremental = cache_dir.is_some() && inputs.len() > 1 && !emit_exe && entry.is_none();
    if incremental {
        let cas = Cas::open(cache_dir.as_ref().unwrap())
            .unwrap_or_else(|e| fail(format!("cache: {e}")));
        let modules: Vec<(String, Vec<u8>)> = inputs
            .iter()
            .zip(owned.iter())
            .map(|(p, bytes)| {
                let name = p
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or("mod")
                    .to_owned();
                (name, bytes.clone())
            })
            .collect();
        let report = compile_incremental(&modules, target, use_oracle, &cas);
        let archive_members: Vec<(String, Vec<u8>)> = report
            .members
            .iter()
            .map(|(name, obj)| (format!("{name}.o"), obj.clone()))
            .collect();
        let archive = write_archive(&archive_members);
        let out = output.unwrap_or_else(|| PathBuf::from("a.a"));
        std::fs::write(&out, &archive).unwrap_or_else(|e| fail(e));
        eprintln!(
            "beamc: cas {} hit / {} miss / {} failed, wrote {} ({} modules, {} bytes)",
            report.hits,
            report.misses,
            report.failures.len(),
            out.display(),
            archive_members.len(),
            archive.len()
        );
        for (name, err) in &report.failures {
            eprintln!("beamc: {name}: {err}");
        }
        return;
    }
    // `--emit exe` without `--entry` (and without a C harness via `--link-extra`): the first
    // module's exported `main/1` (argv) or `main/0`.
    let default_entry: Option<(String, u16)> = if emit_exe && entry.is_none() && extra.is_empty() {
        slices
            .first()
            .and_then(|b| beamc_core::beam::decode_module(b).ok())
            .and_then(|m| {
                let has = |a: u32| {
                    m.exports.iter().any(|e| {
                        e.arity == a
                            && m.atoms.get(e.fun_atom as usize).map(|s| s.as_str()) == Some("main")
                    })
                };
                let arity = if has(1) {
                    1
                } else if has(0) {
                    0
                } else {
                    return None;
                };
                Some((m.name.clone(), arity))
            })
    } else {
        None
    };
    let build = || -> Result<Vec<u8>, String> {
        let mut compiled = compile_beams(&slices, target, use_oracle)
            .map_err(|e| format!("compile error [{}]: {}", e.stage, e.message))?;
        eprintln!(
            "beamc: compiled {} modules ({} bytes .text, {} stack maps) for {:?}",
            slices.len(),
            compiled.text.len(),
            compiled.stack_maps.len(),
            compiled.target
        );
        if let Some((m, f, a)) = &entry {
            let x = entry_xentry_symbol(&compiled, m, f, *a)?;
            append_entry_glue(&mut compiled, &x, *a)?;
        } else if let Some((m, a)) = &default_entry {
            let x = entry_xentry_symbol(&compiled, m, "main", *a)?;
            append_entry_glue(&mut compiled, &x, *a)?;
        }
        write_object(&compiled)
    };
    let object = match &cache_dir {
        Some(dir) => {
            let cas = Cas::open(dir).unwrap_or_else(|e| fail(format!("cache: {e}")));
            let keys: Vec<_> = owned.iter().map(|m| module_key(target, m, b"")).collect();
            let mut salt = Vec::new();
            if let Some((m, f, a)) = &entry {
                salt.extend_from_slice(format!("entry={m}:{f}/{a};").as_bytes());
            }
            salt.extend_from_slice(if use_oracle { b"opt" } else { b"no-opt" });
            let key = program_key(target, &keys, &salt);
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
        if entry.is_some() || default_entry.is_some() {
            let rt = runtime_libs
                .first()
                .cloned()
                .or_else(|| std::env::var_os("BEAMRT_LIB").map(PathBuf::from))
                .unwrap_or_else(|| {
                    fail("--emit exe --entry needs --runtime libbeamrt.a (or $BEAMRT_LIB)")
                });
            link_executable(target, obj, rt, out.clone(), extra).unwrap_or_else(|e| fail(e));
        } else {
            // Legacy harness mode: the caller supplies `main` through --link-extra.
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
        }
    } else {
        std::fs::write(&out, &object).unwrap_or_else(|e| fail(e));
    }
    eprintln!("beamc: wrote {}", out.display());
}
