//! `beamc` CLI driver: compiles closed-world OTP 29 `.beam` files into ELF64 / Mach-O objects and
//! standalone native executables linked against `libbeamrt.a`.

use std::path::PathBuf;

use beamc_driver::cas::Cas;
use beamc_driver::link::{
    find_runtime, link_with_config, standalone_export_args, LinkConfig, LinkOptions,
};
use beamc_driver::obj_elf::prune_executable_symbols;
use beamc_driver::target::{host_target, BuildTarget, OperatingSystem};
use beamc_driver::treeshake::{
    collect_app_search_dirs_with_extra, resolve_keep_apps, tree_shake_beams, TreeShakeConfig,
};
use beamc_driver::{
    append_entry_glue_for_link, compile_beams_cas_timed_with_options,
    compile_beams_timed_with_options, decode_beam, entry_xentry_symbol, write_object, Timings,
};

const VERSION: &str = env!("BEAMC_VERSION");

const USAGE: &str = "usage: beamc [--target linux-x86_64|linux-aarch64|macos-aarch64|openbsd-x86_64|openbsd-aarch64] [-o out] \
[--emit obj|exe] [--entry mod:fun[/1]] [--tree-shake|--no-tree-shake] [--keep-module mod[,...]]... \
[--keep-app app[,...]]... [--app-dir DIR]... [--keep-boot file.boot]... [--no-opt] [--cache-dir DIR] [--runtime libbeamrt.a]... \
[--link-extra file]... [--timings] [-V|--version] <module.beam>...

  --emit exe --entry mod:fun[/1]  standalone executable: runs mod:fun() (or mod:fun(Argv),
                               Argv = command-line arguments as strings) in the first process
  --tree-shake                 prune input .beam modules unreachable from roots (--entry /
                               default main / --keep-module / --keep-app / --keep-boot + hooks)
  --no-tree-shake              disable module tree-shaking (default)
  --keep-module PAT[,PAT...]   keep matching modules as tree-shake roots (exact name or
                               trailing `*` prefix wildcard, e.g. `rabbit_*`; implies
                               --tree-shake unless --no-tree-shake is given)
  --keep-app APP[,APP...]      resolve `<app>.app` (and transitive `applications`,
                               `included_applications`, `optional_applications`) from explicit
                               `--app-dir` directories, input directories, and sibling `ebin/`
                               directories, keeping each `{mod, {AppMod, _}}` as a tree-shake
                               root (implies --tree-shake unless --no-tree-shake is given)
  --app-dir DIR                additional directory to search for `<app>.app` files (an `ebin`
                               directory, an app root with `ebin/`, or a `lib` root containing
                               `*/ebin`; repeatable)
  --keep-boot FILE             keep all modules referenced in an OTP `.boot` ETF script as
                               tree-shake roots (implies --tree-shake unless --no-tree-shake)
  --runtime PATH               use a specific runtime archive
  --runtime-dir DIR            search DIR/<target>/libbeamrt.a
  --sysroot DIR                target system libraries or macOS SDK
  --linker PATH                use a specific linker or C compiler driver
  --keep-symbols               retain debugging symbols in a standalone executable
  --pack-relative-relocs       use DT_RELR on Linux (requires linker and loader support;
                               default with the native ld.lld on a glibc >= 2.36 host)
  --no-pack-relative-relocs    never use DT_RELR (executables for glibc < 2.36)
  --timings                    per-stage wall-time breakdown on stderr (also BEAMC_TIMINGS=1;
                               BEAMC_THREADS=N caps the worker threads)
  --no-opt                     skip the beamc-oracle witnesses (A/B baseline, debugging)
  --cache-dir DIR              CAS of IRC regalloc witnesses + whole-program objects. The
                               regalloc step consults the cache per function (keyed on the
                               canonical post-V3 function bytes); if a cached whole-program
                               object exists it is returned without re-running V3 at all.
                               Produces a single closed-world ELF/Mach-O object (never an ar
                               archive) — one atom table, one export table, zero duplicate
                               globals (CORPUS_AUDIT.md §5, R2 P0 #1).
  -V, --version                print compiler version and exit";

fn fail(msg: impl std::fmt::Display) -> ! {
    eprintln!("beamc: {msg}");
    std::process::exit(1);
}

fn main() {
    disable_transparent_huge_pages();
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        eprintln!("{USAGE}");
        std::process::exit(2);
    }
    if args.iter().any(|a| a == "-V" || a == "--version") {
        println!("beamc {VERSION}");
        return;
    }
    let mut target = host_target();
    let mut output: Option<PathBuf> = None;
    let mut emit_exe = false;
    let mut keep_symbols = false;
    let mut pack_relative_relocs = None;
    let mut cache_dir: Option<PathBuf> = None;
    let mut runtime_libs = Vec::new();
    let mut runtime_dir = None;
    let mut link_config = LinkConfig::default();
    let mut extra = Vec::new();
    let mut inputs = Vec::new();
    let mut entry: Option<(String, String, u16)> = None;
    let mut tree_shake: Option<bool> = None;
    let mut keep_modules: Vec<String> = Vec::new();
    let mut keep_apps: Vec<String> = Vec::new();
    let mut app_dirs: Vec<PathBuf> = Vec::new();
    let mut keep_boots: Vec<PathBuf> = Vec::new();
    let mut use_oracle = true;
    let mut timings = Timings::from_env();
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
                target = Some(
                    BuildTarget::parse(&next())
                        .unwrap_or_else(|| fail(format!("unknown target {}", next()))),
                );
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
            "--keep-symbols" => {
                keep_symbols = true;
                i += 1;
            }
            "--pack-relative-relocs" => {
                pack_relative_relocs = Some(true);
                i += 1;
            }
            "--no-pack-relative-relocs" => {
                pack_relative_relocs = Some(false);
                i += 1;
            }
            "--timings" => {
                timings.enabled = true;
                i += 1;
            }
            "--no-opt" => {
                use_oracle = false;
                i += 1;
            }
            "--tree-shake" => {
                tree_shake = Some(true);
                i += 1;
            }
            "--no-tree-shake" => {
                tree_shake = Some(false);
                i += 1;
            }
            "--keep-module" => {
                for pat in next().split(',') {
                    let pat = pat.trim();
                    if !pat.is_empty() {
                        keep_modules.push(pat.to_string());
                    }
                }
                i += 2;
            }
            "--keep-app" => {
                for app in next().split(',') {
                    let app = app.trim();
                    if !app.is_empty() {
                        keep_apps.push(app.to_string());
                    }
                }
                i += 2;
            }
            "--app-dir" => {
                let dir = PathBuf::from(next());
                if !dir.is_dir() {
                    fail(format!(
                        "--app-dir: '{}' is not an existing directory",
                        dir.display()
                    ));
                }
                app_dirs.push(dir);
                i += 2;
            }
            "--keep-boot" => {
                keep_boots.push(PathBuf::from(next()));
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
            "--runtime-dir" => {
                runtime_dir = Some(PathBuf::from(next()));
                i += 2;
            }
            "--sysroot" => {
                link_config.sysroot = Some(PathBuf::from(next()));
                i += 2;
            }
            "--linker" => {
                link_config.linker = Some(PathBuf::from(next()));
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
    let target = target.unwrap_or_else(|| fail("unsupported host platform; pass --target"));
    let core_target = target.core_target();
    if pack_relative_relocs == Some(true) && (!emit_exe || !target.is_linux()) {
        fail("--pack-relative-relocs requires a Linux --emit exe target");
    }
    let owned: Vec<Vec<u8>> = inputs
        .iter()
        .map(|p| {
            std::fs::read(p)
                .unwrap_or_else(|e| fail(format!("failed to read {}: {e}", p.display())))
        })
        .collect();
    let mut slices: Vec<&[u8]> = owned.iter().map(|v| v.as_slice()).collect();
    timings.mark("read_inputs");
    // `--emit exe` without `--entry` (and without a C harness via `--link-extra`): the first
    // module's exported `main/1` (argv) or `main/0`.
    let default_entry: Option<(String, u16)> = if emit_exe && entry.is_none() && extra.is_empty() {
        slices
            .first()
            .and_then(|b| decode_beam(b).ok())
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
    let do_tree_shake = tree_shake
        .unwrap_or(!keep_modules.is_empty() || !keep_apps.is_empty() || !keep_boots.is_empty());
    if do_tree_shake {
        let mut roots = Vec::new();
        if let Some((m, _, _)) = &entry {
            roots.push(m.clone());
        } else if let Some((m, _)) = &default_entry {
            roots.push(m.clone());
        }
        if !keep_apps.is_empty() {
            let search_dirs = collect_app_search_dirs_with_extra(&inputs, &app_dirs);
            let app_roots = resolve_keep_apps(&keep_apps, &search_dirs)
                .unwrap_or_else(|e| fail(format!("tree-shake error [{}]: {}", e.stage, e.message)));
            roots.extend(app_roots);
        }
        let boot_etf: Vec<Vec<u8>> = keep_boots
            .iter()
            .map(|p| {
                std::fs::read(p)
                    .unwrap_or_else(|e| fail(format!("failed to read --keep-boot {}: {e}", p.display())))
            })
            .collect();
        if roots.is_empty() && keep_modules.is_empty() && boot_etf.is_empty() {
            fail("--tree-shake requires --entry, a default main module (--emit exe), --keep-module, --keep-app, or --keep-boot");
        }
        let report = tree_shake_beams(
            &slices,
            &TreeShakeConfig {
                roots,
                keep_patterns: keep_modules,
                boot_etf,
                include_runtime_hooks: true,
            },
        )
        .unwrap_or_else(|e| fail(format!("tree-shake error [{}]: {}", e.stage, e.message)));
        slices = report.kept_indices.iter().map(|&idx| slices[idx]).collect();
        timings.mark("tree_shake");
        eprintln!(
            "beamc: tree-shook {} -> {} modules (pruned {})",
            report.total_modules, report.kept_modules, report.pruned_modules
        );
    }
    // Compile the closed-world program. With `--cache-dir` we route through
    // `compile_beams_cas`: whole-program key short-circuits the entire pipeline on an
    // unchanged program, and on a miss the IRC regalloc step consults the per-function
    // CAS (R2 P0 #1). Without `--cache-dir` it's the plain pipeline.
    let mut salt: Vec<u8> = Vec::new();
    if let Some((m, f, a)) = &entry {
        salt.extend_from_slice(format!("entry={m}:{f}/{a};").as_bytes());
    }
    salt.extend_from_slice(if use_oracle { b"opt" } else { b"no-opt" });
    let standalone = emit_exe && (entry.is_some() || default_entry.is_some());
    if standalone {
        let rt = find_runtime(
            target,
            runtime_libs.first().map(PathBuf::as_path),
            runtime_dir.as_deref(),
        )
        .unwrap_or_else(|e| fail(e));
        runtime_libs = vec![rt];
    }
    let emit_cabi_wrappers = !emit_exe || !extra.is_empty();
    let defer_on_load = entry.as_ref().is_some_and(|(module, function, arity)| {
        (module.as_str(), function.as_str(), *arity) == ("init", "boot", 1)
    });
    let startup_entry = entry
        .as_ref()
        .map(|(m, f, a)| (m.as_str(), f.as_str(), *a))
        .or_else(|| {
            default_entry
                .as_ref()
                .map(|(m, a)| (m.as_str(), "main", *a))
        });
    let native_inputs = !extra.is_empty();
    let mut exports_nifs = false;
    let mut add_entry_glue = |program: &mut beamc_core::encode::CompiledProgram| {
        if let Some((module, function, arity)) = startup_entry {
            let x =
                entry_xentry_symbol(program, module, function, arity).unwrap_or_else(|e| fail(e));
            exports_nifs = append_entry_glue_for_link(program, &x, arity, native_inputs)
                .unwrap_or_else(|e| fail(e));
        }
    };
    let (object, cache_note) = match &cache_dir {
        Some(dir) => {
            let cas = Cas::open(dir).unwrap_or_else(|e| fail(format!("cache: {e}")));
            if entry.is_some() || default_entry.is_some() {
                // Startup-glue appended builds don't share objects with headless ones, so the
                // IRC-witness cache still helps but the whole-program cache is bypassed —
                // run the IRC-cache path and append glue by hand.
                let mut compiled = compile_beams_timed_with_options(
                    &slices,
                    core_target,
                    use_oracle,
                    Some(&cas),
                    defer_on_load,
                    emit_cabi_wrappers,
                    &mut timings,
                )
                .unwrap_or_else(|e| fail(format!("compile error [{}]: {}", e.stage, e.message)))
                .program;
                eprintln!(
                    "beamc: compiled {} modules ({} bytes .text, {} stack maps) for {}",
                    slices.len(),
                    compiled.text.len(),
                    compiled.stack_maps.len(),
                    target
                );
                add_entry_glue(&mut compiled);
                if standalone && !keep_symbols {
                    prune_executable_symbols(&mut compiled);
                }
                let bytes = write_object(&compiled).unwrap_or_else(|e| fail(e));
                // The process exits right after writing: skip the destructor.
                std::mem::forget(compiled);
                timings.mark("write_object");
                (bytes, "cas irc-per-function".to_string())
            } else {
                let (bytes, summary) = compile_beams_cas_timed_with_options(
                    &slices,
                    core_target,
                    use_oracle,
                    &cas,
                    &salt,
                    emit_cabi_wrappers,
                    &mut timings,
                )
                .unwrap_or_else(|e| fail(e));
                let note = if summary.program_hit {
                    "cas program-hit".to_string()
                } else {
                    format!(
                        "cas v3 {}/{} hit, irc {}/{} hit (program-miss)",
                        summary.v3.hits,
                        summary.v3.hits + summary.v3.misses,
                        summary.irc_hits,
                        summary.irc_hits + summary.irc_misses
                    )
                };
                (bytes, note)
            }
        }
        None => {
            let mut compiled = compile_beams_timed_with_options(
                &slices,
                core_target,
                use_oracle,
                None,
                defer_on_load,
                emit_cabi_wrappers,
                &mut timings,
            )
            .unwrap_or_else(|e| fail(format!("compile error [{}]: {}", e.stage, e.message)))
            .program;
            eprintln!(
                "beamc: compiled {} modules ({} bytes .text, {} stack maps) for {}",
                slices.len(),
                compiled.text.len(),
                compiled.stack_maps.len(),
                target
            );
            add_entry_glue(&mut compiled);
            if standalone && !keep_symbols {
                prune_executable_symbols(&mut compiled);
            }
            let bytes = write_object(&compiled).unwrap_or_else(|e| fail(e));
            // The process exits right after writing: skip the destructor.
            std::mem::forget(compiled);
            timings.mark("write_object");
            (bytes, "".to_string())
        }
    };
    let out = output.unwrap_or_else(|| PathBuf::from(if emit_exe { "a.out" } else { "a.o" }));
    if emit_exe {
        let obj = out.with_extension("beamc.o");
        std::fs::write(&obj, &object).unwrap_or_else(|e| fail(e));
        // The standalone object keeps its compiled code in one section. The
        // linker can discard unused runtime sections while rooting NIF exports.
        let trim_runtime = standalone && !keep_symbols && extra.is_empty();
        let mut inputs = vec![obj.clone()];
        inputs.extend(extra);
        let mut extra_args = if standalone {
            standalone_export_args(target, exports_nifs, trim_runtime)
        } else {
            Vec::new()
        };
        if standalone {
            if target.os() == OperatingSystem::MacOs {
                if !keep_symbols {
                    extra_args.push("-Wl,-S,-x".into());
                }
            } else if !keep_symbols {
                extra_args.push("-Wl,--strip-all".into());
            }
        }
        if trim_runtime && target.os() == OperatingSystem::MacOs {
            extra_args.push("-Wl,-dead_strip".into());
        } else if trim_runtime && target.is_linux() {
            extra_args.push("-Wl,--gc-sections".into());
        }
        link_config.pack_relative_relocs = pack_relative_relocs;
        let linked = link_with_config(
            &LinkOptions {
                target,
                inputs,
                runtime_libs,
                output: out.clone(),
                extra_args,
            },
            &link_config,
        );
        // The object is only the linker's input: never leave it next to the executable.
        let _ = std::fs::remove_file(&obj);
        linked.unwrap_or_else(|e| fail(e));
    } else {
        std::fs::write(&out, &object).unwrap_or_else(|e| fail(e));
    }
    timings.mark(if emit_exe { "write_link" } else { "write_file" });
    if timings.enabled {
        eprint!("{}", timings.report());
    }
    if cache_note.is_empty() {
        eprintln!("beamc: wrote {}", out.display());
    } else {
        eprintln!("beamc: wrote {} ({})", out.display(), cache_note);
    }
}

/// Opt this process out of transparent huge pages (Track 11B-2). A build touches ~1.3 GB of
/// fresh heap once and exits; with THP every first touch of a 2 MiB region faults in and
/// zeroes the whole huge page, which cost 15-20% of all CPU time (and far more system time
/// on a loaded host) for no TLB benefit at this lifetime. Output bytes do not depend on it.
fn disable_transparent_huge_pages() {
    #[cfg(target_os = "linux")]
    {
        use std::ffi::{c_int, c_ulong};
        extern "C" {
            fn prctl(option: c_int, ...) -> c_int;
        }
        const PR_SET_THP_DISABLE: c_int = 41;
        // SAFETY: `prctl(PR_SET_THP_DISABLE, 1, 0, 0, 0)` only sets a flag of this process
        // (inherited by children); it has no memory-safety preconditions and its failure (an
        // old kernel) leaves the default in place.
        unsafe {
            prctl(
                PR_SET_THP_DISABLE,
                1 as c_ulong,
                0 as c_ulong,
                0 as c_ulong,
                0 as c_ulong,
            );
        }
    }
}

/// mimalloc instead of glibc malloc (Track 10B): the compiler makes millions of small,
/// short-lived allocations on all cores, where glibc's arenas spend ~25% of the CPU time
/// (and contend on `mprotect` when growing them). Output bytes do not depend on it.
#[cfg(not(target_os = "openbsd"))]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
