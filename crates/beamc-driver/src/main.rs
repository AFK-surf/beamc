//! `beamc` CLI driver: compiles closed-world OTP 29 `.beam` files into native or Wasm objects
//! and links programs against `libbeamrt.a`.

use std::path::PathBuf;

use beamc_driver::cas::Cas;
use beamc_driver::link::{
    find_runtime, link_cache_key, link_with_config, standalone_export_args, LinkConfig,
    LinkOptions,
};
use beamc_driver::obj_elf::prune_executable_symbols;
use beamc_driver::target::{host_target, BuildTarget, OperatingSystem};
use beamc_driver::treeshake::{
    collect_app_search_dirs_with_extra, resolve_keep_apps_with_names, tree_shake_beams_with_decoded,
    TreeShakeConfig,
};
use beamc_driver::{
    append_entry_glue_with_bundle, compile_beams_cas_timed_with_func_masks_and_decoded,
    compile_beams_timed_with_func_masks_and_decoded, decode_beam, drop_in_background,
    encode_func_masks_salt, entry_xentry_symbol, pre_treeshake_cache_key, program_cache_key,
    bundle_tree, link_extra_static_nifs, on_load_objects, parse_embed_spec, should_emit_cabi_wrappers,
    sibling_app_files, write_object_with, Bundle, PreTreeShakeKeyInputs, Timings,
};

const VERSION: &str = env!("BEAMC_VERSION");

const USAGE: &str = "usage: beamc [--target linux-x86_64|linux-aarch64|macos-aarch64|openbsd-x86_64|openbsd-aarch64|wasm32-wasip1|wasm32-unknown-unknown] [-o out] \
[--emit obj|exe] [--entry mod:fun[/1]] [--tree-shake|--no-tree-shake] [--no-prune-functions] [--keep-module mod[,...]]... \
[--keep-app app[,...]]... [--app-dir DIR]... [--keep-boot file.boot]... [--no-opt] [--certified [--cut-switch]] [--cache-dir DIR] [--runtime libbeamrt.a]... \
[--link-extra file]... [--embed app/priv=DIR]... [--boot-arg ARG]... [--island name=mod[,...]]... [--timings] [--verify-encoded] [--opt-verify] [--strict-opt-verify] [-V|--version] <module.beam>...
       beamc cache gc --cache-dir DIR --used-since UNIX_SECONDS [--dry-run] [--json] [--force]

  --emit exe --entry mod:fun[/1]  standalone executable: runs mod:fun() (or mod:fun(Argv),
                               Argv = command-line arguments as strings) in the first process
  --target wasm32-wasip1       link a WASI command with wasm-ld (--emit exe; default a.wasm)
  --target wasm32-unknown-unknown
                               link a reactor for a WebAssembly host (--emit exe)
  --tree-shake                 prune input .beam modules and unreachable functions inside partial
                               modules from roots (--entry / default main / --keep-module /
                               --keep-app / --keep-boot + hooks). Function pruning retains
                               module_info/0,1, -nifs, -on_load, and local call/FunT closures;
                               compacting FunT and m.exports drops pruned exports from
                               module_info(exports) (Elixir __info__(:functions) literals stay as
                               compiled). Pass --no-prune-functions to keep all functions in
                               retained modules.
  --no-tree-shake              disable module tree-shaking (default)
  --no-prune-functions         with --tree-shake, disable tree-shake's function-level
                               dead-function pruning inside retained modules (does not
                               affect post-SSA standalone pruning)
  --keep-module PAT[,PAT...]   keep matching modules as tree-shake roots (exact name or
                               trailing `*` prefix wildcard, e.g. `rabbit_*`; implies
                               --tree-shake unless --no-tree-shake is given)
  --keep-app APP[,APP...]      resolve `<app>.app` (and transitive `applications`,
                               `included_applications`, `optional_applications`) from explicit
                               `--app-dir` directories, input directories, and sibling `ebin/`
                               directories, keeping each `{mod, {AppMod, _}}` as a tree-shake
                               root (implies --tree-shake unless --no-tree-shake is given).
                               When set, embedded `{application, App, Props}` specs only
                               activate for listed apps, their transitive deps, and statically
                               known `application:{start,ensure_*started,load}(App)` calls;
                               list any dynamically started apps via `--keep-app`
  --app-dir DIR                additional directory to search for `<app>.app` files (an `ebin`
                               directory, an app root with `ebin/`, or a `lib` root containing
                               `*/ebin`; repeatable)
  --keep-boot FILE             keep all modules referenced in an OTP `.boot` ETF script as
                               tree-shake roots (implies --tree-shake unless --no-tree-shake)
                               and, in a standalone executable, carry the script as
                               /__beamrt__/bin/<name>.boot (the first also as start.boot):
                               with --entry init:boot/1 the stock init boots from the
                               executable, with the .app files of the applications compiled in
  --runtime PATH               use a specific runtime archive
  --runtime-dir DIR            search DIR/<target>/libbeamrt.a
  --link-extra FILE            also link a target object or archive. A static NIF library in
                               it (built with -DSTATIC_ERLANG_NIF: a global <name>_nif_init)
                               needs no registration code: erlang:load_nif/2 finds it by
                               module name, and code:priv_dir/1 of an application compiled in
                               answers a path under /__beamrt__ when no release is on disk
  --embed APP/priv=DIR         with --emit exe and an entry: carry the files under DIR in the
                               executable as APP's priv directory. code:priv_dir(APP) is then
                               /__beamrt__/lib/APP/priv whatever is on disk, and the file
                               module reads there from the executable itself (read-only:
                               changes fail with erofs). Repeatable
  --boot-arg ARG               with --entry init:boot/1: an argument OTP's init is given
                               before the command line's own, as if the executable were
                               always started with it (--boot-arg -noshell). Repeatable, in
                               order; a flag's value is one more --boot-arg
  --island NAME=PAT[,PAT...]   with --emit exe and an entry: the matching modules (as for
                               --keep-module) are the Island NAME. They run only in execution
                               scopes (beamc_scope:run, beamc_scope:start), which hold them to
                               a memory limit and keep them from the files, the network and
                               every process and name they were not given. A call from another
                               module into an Island is an error. Repeatable
  --sysroot DIR                target system libraries or macOS SDK
  --linker PATH                use a specific linker or C compiler driver
  --keep-symbols               retain debugging symbols in a standalone executable
  --pack-relative-relocs       use DT_RELR on Linux (requires linker and loader support;
                               default with the native ld.lld on a glibc >= 2.36 host)
  --no-pack-relative-relocs    never use DT_RELR (executables for glibc < 2.36)
  --verify-encoded             validate the final code and tables with verify_encoded (V1b;
                               off by default; also BEAMC_VERIFY_ENCODED=1)
  --opt-verify                 run the translation-validated optimizer steps (Route B
                               opt_verify; also BEAMC_OPT_VERIFY=1; default off)
  --strict-opt-verify          fail the build when a translation-validated optimizer step
                               (Route B opt_verify) rejects a changed output (default: warn
                               once and keep that step's input)
  --timings                    per-stage wall-time breakdown on stderr (also BEAMC_TIMINGS=1;
                               BEAMC_THREADS=N caps the worker threads)
  --certified                  certified build: for an object (-o x.o), the code and tables are
                               exactly what core compile_program_certified returns (the function
                               the top theorems are stated over: decode, lift, lower, select,
                               encode; the certified build does not run the optimizer;
                               verify_encoded always runs inside core); an
                               executable also gets the driver's entry glue, bundle tables and
                               symbol pruning. Core compiles sequentially; no build cache (an
                               error with --cache-dir); no function masks or dead-function /
                               literal pruning (larger objects). Native targets only (Linux,
                               OpenBSD, macOS). The linear checker always runs in strict
                               mode (every function must be accepted; BEAMC_LINEAR_CHECK is
                               redundant). Errors on: Wasm, the init:boot/1 entry. Not yet covered:
                               the serialized object's stack-map and line tables are checked
                               against the compiled program's tables (verify_object_tables; for
                               an executable the descriptor comes from the driver's entry
                               glue); its other tables and the linker are trusted
  --cut-switch                 with --certified: Route B's check (certificates the oracle
                               searches for, checked in core by check_program_cut) accepts the
                               selected code instead of the strict linear checker; a refusal is
                               an error, never a strict build. The headline theorem covers
                               this build on x86-64 (Stmt.endToEndCut)
  --no-opt                     skip the beamc-oracle witnesses (A/B baseline, debugging)
  --cache-dir DIR              CAS of IRC regalloc witnesses + whole-program objects. The
                               regalloc step consults the cache per function (keyed on the
                               canonical post-V3 function bytes); if a cached whole-program
                               object exists it is returned without re-running V3 at all.
                               Produces a single closed-world ELF/Mach-O/Wasm object (never an ar
                               archive) — one atom table, one export table, zero duplicate
                               globals (CORPUS_AUDIT.md §5, R2 P0 #1). Builds record
                               what they used; `beamc cache gc --help` trims the
                               directory to what was used since a given time (CI caches)
  -V, --version                print compiler version and exit";

fn fail(msg: impl std::fmt::Display) -> ! {
    eprintln!("beamc: {msg}");
    std::process::exit(1);
}

fn print_compile_summary(
    modules: usize,
    pruned_functions: usize,
    text_len: usize,
    stack_maps: usize,
    target: BuildTarget,
) {
    if pruned_functions > 0 {
        eprintln!(
            "beamc: compiled {modules} modules (pruned {pruned_functions} functions, {text_len} bytes .text, {stack_maps} stack maps) for {target}"
        );
    } else {
        eprintln!(
            "beamc: compiled {modules} modules ({text_len} bytes .text, {stack_maps} stack maps) for {target}"
        );
    }
}

fn main() {
    disable_transparent_huge_pages();
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "cache") {
        cache_command(&args[1..]);
    }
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
    // `--emit check`: compile and run every check, write nothing.
    let mut emit_check = false;
    // Every option given, with the argument after it: a certified build accepts only some.
    let mut options: Vec<(String, Option<String>)> = Vec::new();
    let mut keep_symbols = false;
    let mut pack_relative_relocs = None;
    let mut cache_dir: Option<PathBuf> = None;
    let mut runtime_libs = Vec::new();
    let mut runtime_dir = None;
    let mut link_config = LinkConfig::default();
    let mut extra = Vec::new();
    let mut embeds: Vec<(String, PathBuf)> = Vec::new();
    let mut boot_args: Vec<String> = Vec::new();
    let mut islands: Vec<String> = Vec::new();
    let mut inputs = Vec::new();
    let mut entry: Option<(String, String, u16)> = None;
    let mut tree_shake: Option<bool> = None;
    let mut prune_functions = true;
    let mut keep_modules: Vec<String> = Vec::new();
    let mut keep_apps: Vec<String> = Vec::new();
    let mut app_dirs: Vec<PathBuf> = Vec::new();
    let mut keep_boots: Vec<PathBuf> = Vec::new();
    let mut use_oracle = true;
    let mut timings = Timings::from_env();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if a.starts_with('-') {
            options.push((a.to_string(), args.get(i + 1).cloned()));
        }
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
                (emit_exe, emit_check) = match next().as_str() {
                    "obj" => (false, false),
                    "exe" => (true, false),
                    "check" => (false, true),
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
            "--opt-verify" => {
                beamc_driver::set_opt_verify(true);
                i += 1;
            }
            "--strict-opt-verify" => {
                beamc_driver::set_strict_opt_verify(true);
                i += 1;
            }
            "--verify-encoded" => {
                beamc_driver::set_verify_encoded(true);
                i += 1;
            }
            "--certified" => {
                beamc_driver::set_certified_build(true);
                i += 1;
            }
            "--cut-switch" => {
                beamc_driver::set_cut_switch(true);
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
            "--no-prune-functions" => {
                prune_functions = false;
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
            "--embed" => {
                embeds.push(parse_embed_spec(&next()).unwrap_or_else(|e| fail(e)));
                i += 2;
            }
            "--boot-arg" => {
                boot_args.push(next());
                i += 2;
            }
            "--island" => {
                islands.push(next());
                i += 2;
            }
            _ => {
                inputs.push(PathBuf::from(a));
                i += 1;
            }
        }
    }
    beamc_driver::cut_switch_check().unwrap_or_else(|e| fail(e.message));
    if beamc_driver::certified_build() {
        // Only the `.beam` inputs, the boot data and the baked runtime shape a certified image
        // (CERTIFIED-CLOSED-INPUTS): any other option or environment variable is refused.
        use beamc_driver::certified_inputs as ci;
        let env_keys: Vec<String> = std::env::vars_os()
            .filter_map(|(k, _)| k.into_string().ok())
            .collect();
        let refused = ci::refused_env(env_keys.iter().map(String::as_str));
        if !refused.is_empty() {
            fail(format!(
                "--certified does not run with {} set: unset it (CERTIFIED-CLOSED-INPUTS)",
                refused.join(", ")
            ));
        }
        if let Some(option) = ci::refused_option(&options) {
            fail(format!("--certified does not accept {option}: only the .beam inputs, the OTP boot data (--keep-boot, --boot-arg) and the runtime baked into this beamc shape a certified image (CERTIFIED-CLOSED-INPUTS)"));
        }
    }
    let target = target.unwrap_or_else(|| fail("unsupported host platform; pass --target"));
    let core_target = target.core_target();
    let wasm_static_nifs = if target.is_wasm() {
        beamc_driver::wasm_link_extra_static_nifs(&extra).unwrap_or_else(|error| fail(error))
    } else {
        Vec::new()
    };
    if pack_relative_relocs == Some(true) && (!emit_exe || !target.is_linux()) {
        fail("--pack-relative-relocs requires a Linux --emit exe target");
    }
    let read_results = beamc_driver::pipeline::par_map(&inputs, |_, p| std::fs::read(p));
    let mut owned: Vec<Vec<u8>> = Vec::with_capacity(inputs.len());
    for (p, res) in inputs.iter().zip(read_results) {
        owned.push(
            res.unwrap_or_else(|e| fail(format!("failed to read {}: {e}", p.display()))),
        );
    }
    // Applications are found beside every input, the left-out ones included.
    let app_inputs = inputs.clone();
    if target.is_wasm() {
        // Without the modules, `crypto` calls resolve at run time to the runtime's BIFs
        // (no `on_load` asking for the NIF); `crypto.app` still comes with the program.
        let raw: Vec<&[u8]> = owned.iter().map(Vec::as_slice).collect();
        let crypto = beamc_driver::wasm::otp_crypto_inputs(&raw);
        if !crypto.is_empty() {
            for &(i, _) in crypto.iter().rev() {
                inputs.remove(i);
                owned.remove(i);
            }
            let names: Vec<&str> = crypto.iter().map(|(_, name)| name.as_str()).collect();
            eprintln!(
                "beamc: {target}: left out OTP crypto modules {}; crypto calls use the runtime's crypto subset",
                names.join(", ")
            );
        }
        // Report the calls the subset cannot serve now rather than as undef in production.
        let raw: Vec<&[u8]> = owned.iter().map(Vec::as_slice).collect();
        for ((function, arity), modules) in beamc_driver::wasm::crypto_calls_outside_subset(&raw) {
            eprintln!(
                "beamc: {target}: crypto:{function}/{arity} is outside the runtime's crypto subset and raises undef if called (imported by {}; from import tables, without reachability pruning)",
                modules.join(", ")
            );
        }
    }
    let mut slices: Vec<&[u8]> = owned.iter().map(|v| v.as_slice()).collect();
    timings.mark("read_inputs");
    // `--emit exe` without `--entry` (and without a C harness via `--link-extra`): the first
    // module's exported `main/1` (argv) or `main/0`.
    let may_default_entry = target.is_wasm() || extra.is_empty();
    let default_entry: Option<(String, u16)> = if emit_exe && entry.is_none() && may_default_entry {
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
    let standalone = emit_exe && (entry.is_some() || default_entry.is_some());
    if target.is_wasm() && emit_exe && !standalone {
        fail("Wasm --emit exe requires --entry or an exported main/0 or main/1");
    }
    // A certified executable links the checked runtime (CERTIFIED-CLOSED-INPUTS), written into a
    // private directory just before the link.
    let mut certified_runtime: Option<PathBuf> = None;
    let mut certified_runtime_bytes: Option<Vec<u8>> = None;
    if standalone && !beamc_driver::certified_build() {
        let rt = find_runtime(
            target,
            runtime_libs.first().map(PathBuf::as_path),
            runtime_dir.as_deref(),
        )
        .unwrap_or_else(|e| fail(e));
        runtime_libs = vec![rt];
    }
    let emit_cabi_wrappers =
        !target.is_wasm() && should_emit_cabi_wrappers(emit_exe, standalone, &extra);
    if !target.is_wasm() && emit_exe && standalone && !extra.is_empty() {
        timings.mark(if emit_cabi_wrappers {
            "cabi_scan(emit)"
        } else {
            "cabi_scan(skip)"
        });
    }
    let defer_on_load = entry.as_ref().is_some_and(|(module, function, arity)| {
        (module.as_str(), function.as_str(), *arity) == ("init", "boot", 1)
    });
    // OTP's boot starts as ERTS's first process does, in `erl_init:start/2`, which calls
    // the `on_load/0` of four modules whatever is loaded, then `init:boot/1` (beamrt
    // `exports::Boot`): each must be among the inputs, or the boot would end in `undef`.
    if defer_on_load {
        use beamc_core::abi_names::{ERL_INIT_ON_LOADS, ERL_INIT_UNCONDITIONAL};
        let required = core::iter::once("erl_init").chain(ERL_INIT_ON_LOADS[..ERL_INIT_UNCONDITIONAL].iter().copied());
        let given = |module: &str| inputs.iter().any(|input| input.file_stem().is_some_and(|stem| stem == module));
        let mut missing: Vec<&str> = required.filter(|module| !given(module)).collect();
        // With `prim_socket` loaded, `erl_init` calls `prim_net:on_load/0` too.
        if given("prim_socket") && !given("prim_net") {
            missing.push("prim_net");
        }
        if !missing.is_empty() {
            fail(format!(
                "--entry init:boot/1 needs OTP's {} among the inputs (erts/ebin): OTP's boot starts in erl_init:start/2, which calls the on_load/0 of zlib, erl_tracer, prim_buffer and prim_file",
                missing.join(", ")
            ));
        }
    }
    if beamc_driver::certified_build() {
        // Refuse what a certified build does not cover before any work is done.
        if cache_dir.is_some() {
            fail("--certified builds use no build cache; drop --cache-dir");
        }
        if target != BuildTarget::LinuxX86_64 {
            fail(format!("--certified: the certified build accepts only linux-x86_64, not {target}"));
        }
        // Native code linked in (`--link-extra` objects, archives, static NIF libraries) is
        // outside the top theorems and could call into the runtime (`beamrt_register_export`
        // is a C symbol): refuse it (SCOPE_REJECT `CERTIFIED-NO-NATIVE-INPUTS`). The runtime
        // archive (`--runtime`) is the trusted runtime, not an extra input.
        if !extra.is_empty() {
            fail("--certified links no native code besides the runtime: drop --link-extra (CERTIFIED-NO-NATIVE-INPUTS)");
        }
        if !emit_exe && !emit_check {
            fail("--certified makes an executable (--emit exe) or checks the program (--emit check), not an object to link elsewhere (CERTIFIED-CLOSED-INPUTS)");
        }
        if emit_exe && !standalone {
            fail("--certified --emit exe needs an entry (--entry) (CERTIFIED-CLOSED-INPUTS)");
        }
        // The certified build always runs the linear checker in strict mode (core
        // `compile_program_with`, `mach_verify::linear::check_program_strict`), so
        // `BEAMC_LINEAR_CHECK` is redundant there and any value is accepted. The gate report
        // runs in the driver's parallel pipeline, which a certified build does not use: refuse
        // it rather than skip it silently (until it hooks into core).
        if beamc_driver::pipeline::gate_report_requested() {
            fail("--certified does not write the per-function gate report yet; unset BEAMC_GATE_REPORT");
        }
        if beamc_driver::opt_verify_enabled() {
            fail("--certified does not run the opt_verify wrappers (core's optimizer runs them off); drop --opt-verify / BEAMC_OPT_VERIFY");
        }
        // Function-level tree-shake masks are not used: core compiles whole modules.
        prune_functions = false;
    }
    // The old `verify_selection` validator is retired: a build that still asks for it must not
    // silently run without it (it used to fail closed, and `--certified` refused it).
    if let Ok(v) = std::env::var("BEAMC_VERIFY_SELECTION") {
        if !v.is_empty() && v != "off" && v != "0" {
            fail("BEAMC_VERIFY_SELECTION is retired; use BEAMC_LINEAR_CHECK=on|strict");
        }
    }
    // Created (with its header) before any work, so no stale report survives a failed build.
    if let Err(m) = beamc_driver::pipeline::gate_report_init() {
        fail(m);
    }
    let native_inputs = !extra.is_empty();
    // What the executable carries besides code: the static NIF libraries among the native
    // inputs and the applications compiled in (those whose `.app` lies beside an input, and
    // `--keep-app`'s).
    let mut bundle = Bundle {
        static_nifs: wasm_static_nifs,
        ..Bundle::default()
    };
    if !boot_args.is_empty() && !defer_on_load {
        fail("--boot-arg requires --emit exe --entry init:boot/1 (the arguments are OTP init's)");
    }
    if !embeds.is_empty() && !standalone {
        fail("--embed requires --emit exe with an entry (--entry or a default main module)");
    }
    if !islands.is_empty() {
        if !standalone {
            fail("--island requires --emit exe with an entry (--entry or a default main module)");
        }
        let modules = beamc_driver::module_names(&slices).unwrap_or_else(|e| fail(e.message));
        bundle.islands = beamc_driver::Islands::new(&islands, &modules).unwrap_or_else(|e| fail(e));
        let main = entry.as_ref().map(|(m, ..)| m).or(default_entry.as_ref().map(|(m, _)| m));
        if let Some(module) = main.filter(|module| bundle.islands.of(module) != 0) {
            fail(format!("--island: {module} has the program's entry, which the Mainland runs"));
        }
    }
    if standalone {
        if !target.is_wasm() {
            bundle.static_nifs = link_extra_static_nifs(&extra);
        }
        // A certified build takes no `.app` from beside its inputs or from search directories:
        // the applications come from the boot script alone (CERTIFIED-CLOSED-INPUTS).
        let mut app_files = if beamc_driver::certified_build() {
            Vec::new()
        } else {
            sibling_app_files(&app_inputs)
        };
        if !keep_apps.is_empty() {
            // --keep-app names applications of the program, with or without tree-shaking
            // (which reports the ones that do not resolve): those found are carried too.
            let search_dirs = collect_app_search_dirs_with_extra(&app_inputs, &app_dirs);
            if let Ok((_, app_names)) = resolve_keep_apps_with_names(&keep_apps, &search_dirs) {
                for app in app_names {
                    let file = search_dirs
                        .iter()
                        .map(|dir| dir.join(format!("{app}.app")))
                        .find(|file| file.is_file());
                    match file {
                        Some(file) => app_files.push((app, file)),
                        None => bundle.apps.push(app),
                    }
                }
            }
        }
        // The applications' `.app` files, the --embed directories and the --keep-boot
        // scripts are the executable's own release tree.
        let tree = bundle_tree(&app_files, &embeds, &keep_boots).unwrap_or_else(|e| fail(e));
        if defer_on_load {
            // OTP's loader runs the on-load callbacks: it looks for the modules' object
            // files, and finds in the tree what stands for them.
            bundle.files.extend(
                on_load_objects(&inputs, &slices, &app_files, &tree).unwrap_or_else(|e| fail(e)),
            );
        }
        bundle.apps.extend(tree.apps);
        bundle.files.extend(tree.files);
        bundle.boot_args = boot_args;
        bundle.normalize().unwrap_or_else(|e| fail(e));
        if !bundle.is_empty() {
            timings.mark("bundle_inputs");
        }
    }
    let has_entry = entry.is_some() || default_entry.is_some();
    let strip_exec_symbols = standalone && !keep_symbols;
    let mut exports_nifs = false;
    beamc_driver::fbip_stats_path(cache_dir.is_some()).unwrap_or_else(|e| fail(e.message));
    // Every cache key names the compiler by the bytes of its executable: without that
    // identity (an unreadable executable, OpenBSD) no entry can be shared, so the cache is
    // not used at all.
    let cas = cache_dir
        .as_ref()
        .filter(|_| {
            let known = beamc_driver::compiler_id::compiler_digest().is_some();
            if !known {
                eprintln!(
                    "beamc: warning: --cache-dir ignored: the compiler executable cannot be \
                     identified by its contents"
                );
            }
            known
        })
        .and_then(|dir| match Cas::open(dir) {
            Ok(cas) => Some(cas),
            // A cache another beamc version laid out is not ours to read or extend.
            Err(e) if e.kind() == std::io::ErrorKind::Unsupported => {
                eprintln!("beamc: warning: --cache-dir ignored: {e}");
                None
            }
            Err(e) => fail(format!("cache: {e}")),
        });

    let wasm_stress_gc = target.is_wasm()
        && std::env::var_os("BEAMC_WASM_STRESS_GC").is_some_and(|value| value == "1");

    let wasm_tier = if target.is_wasm() {
        match std::env::var("BEAMC_WASM_TIER").as_deref() {
            Ok("cps") => beamc_wasm::Tier::CpsOnly,
            Ok("min-budget") => beamc_wasm::Tier::MinBudget,
            Ok(value) => fail(format!("unknown BEAMC_WASM_TIER: {value}")),
            Err(_) => beamc_wasm::Tier::Direct,
        }
    } else {
        beamc_wasm::Tier::Direct
    };

    let mut func_masks: Option<Vec<Option<Vec<bool>>>> = None;
    let mut predecoded: Option<Vec<beamc_core::beam::BeamModule>> = None;
    let mut pre_ts_key: Option<beamc_driver::cas::CacheKey> = None;
    let mut pre_ts_hit: Option<(Vec<u8>, String)> = None;
    if do_tree_shake {
        let mut roots = Vec::new();
        let mut entry_mfas = Vec::new();
        if let Some((m, f, a)) = &entry {
            entry_mfas.push((m.clone(), f.clone(), u32::from(*a)));
        } else if let Some((m, a)) = &default_entry {
            entry_mfas.push((m.clone(), "main".to_string(), u32::from(*a)));
        }
        let mut resolved_keep_apps = Vec::new();
        if !keep_apps.is_empty() {
            let search_dirs = collect_app_search_dirs_with_extra(&app_inputs, &app_dirs);
            let (app_roots, app_names) = resolve_keep_apps_with_names(&keep_apps, &search_dirs)
                .unwrap_or_else(|e| fail(format!("tree-shake error [{}]: {}", e.stage, e.message)));
            roots.extend(app_roots);
            resolved_keep_apps = app_names;
        }
        let boot_etf: Vec<Vec<u8>> = keep_boots
            .iter()
            .map(|p| {
                std::fs::read(p)
                    .unwrap_or_else(|e| fail(format!("failed to read --keep-boot {}: {e}", p.display())))
            })
            .collect();
        if roots.is_empty()
            && entry_mfas.is_empty()
            && keep_modules.is_empty()
            && boot_etf.is_empty()
        {
            fail("--tree-shake requires --entry, a default main module (--emit exe), --keep-module, --keep-app, or --keep-boot");
        }
        if let Some(cas) = &cas {
            let key = pre_treeshake_cache_key(&PreTreeShakeKeyInputs {
                raw_beams: &slices,
                target,
                wasm_stress_gc,
                wasm_tier,
                prune_functions,
                entry: entry.as_ref().map(|(m, f, a)| (m.as_str(), f.as_str(), *a)),
                default_entry: default_entry.as_ref().map(|(m, a)| (m.as_str(), *a)),
                keep_modules: &keep_modules,
                app_roots: &roots,
                keep_apps: &resolved_keep_apps,
                boot_etf: &boot_etf,
                use_oracle,
                emit_cabi_wrappers,
                defer_on_load,
                native_inputs,
                strip_exec_symbols,
                bundle: &bundle.cache_salt(),
            });
            // With a fail-closed validator on, a cached object is not reused (it was not validated
            // in this build); it is still written below.
            let cached = cas
                .get_checked(&key)
                .filter(|_| !beamc_driver::fresh_build_required());
            timings.mark("cas.pre_treeshake_lookup");
            if let Some(bytes) = cached {
                beamc_driver::pipeline::gate_report_cached_object(core_target, "pre-treeshake");
                if has_entry && !target.is_wasm() {
                    if let Some((&flag, obj)) = bytes.split_first() {
                        exports_nifs = flag != 0;
                        pre_ts_hit = Some((obj.to_vec(), "cas pre-treeshake-hit".to_string()));
                    }
                } else {
                    pre_ts_hit = Some((bytes, "cas pre-treeshake-hit".to_string()));
                }
            }
            pre_ts_key = Some(key);
        }
        if pre_ts_hit.is_none() {
            let (report, kept_beams) = tree_shake_beams_with_decoded(
                &slices,
                &TreeShakeConfig {
                    roots,
                    keep_apps: resolved_keep_apps,
                    entry_mfas,
                    keep_patterns: keep_modules,
                    boot_etf,
                    include_runtime_hooks: true,
                },
            )
            .unwrap_or_else(|e| fail(format!("tree-shake error [{}]: {}", e.stage, e.message)));
            // Release raw byte buffers of pruned modules immediately to keep peak RSS down.
            let mut kept_owned: Vec<Vec<u8>> = Vec::with_capacity(report.kept_indices.len());
            for &idx in &report.kept_indices {
                kept_owned.push(std::mem::take(&mut owned[idx]));
            }
            drop_in_background(owned);
            owned = kept_owned;
            slices = owned.iter().map(|v| v.as_slice()).collect();
            predecoded = Some(kept_beams);
            if prune_functions && report.pruned_functions > 0 {
                func_masks = Some(report.kept_funcs);
            }
            timings.mark("tree_shake");
            if !prune_functions {
                eprintln!(
                    "beamc: tree-shook {} -> {} modules (pruned {}) (function pruning disabled)",
                    report.total_modules, report.kept_modules, report.pruned_modules
                );
            } else if report.pruned_functions > 0 {
                eprintln!(
                    "beamc: tree-shook {} -> {} modules (pruned {}), {} -> {} candidate functions (up to {} prunable)",
                    report.total_modules,
                    report.kept_modules,
                    report.pruned_modules,
                    report.total_functions,
                    report.kept_functions,
                    report.pruned_functions,
                );
            } else {
                eprintln!(
                    "beamc: tree-shook {} -> {} modules (pruned {})",
                    report.total_modules, report.kept_modules, report.pruned_modules
                );
            }
        }
    }
    if beamc_driver::certified_build() && emit_exe {
        use beamc_driver::certified_inputs as ci;
        if !defer_on_load {
            // Of the modules that are linked, after tree-shaking, by their own names (not the files').
            let modules = predecoded.take().unwrap_or_else(|| {
                slices
                    .iter()
                    .map(|b| decode_beam(b).unwrap_or_else(|e| fail(format!("compile error [{}]: {}", e.stage, e.message))))
                    .collect()
            });
            let refused = ci::boot_segments(modules.iter().map(|m| m.name.as_str()));
            if !refused.is_empty() {
                fail(format!(
                    "--certified --emit exe: a program that does not boot OTP (--entry init:boot/1) cannot link {}: the runtime would call on_load/0 there before the entry (CERTIFIED-NO-BOOT-SEGMENTS)",
                    refused.join(", ")
                ));
            }
            predecoded = Some(modules);
        }
        // The runtime archive from its usual place (or `--runtime`), read once and checked
        // against the baked SHA-256; the link uses this copy.
        let path = find_runtime(target, runtime_libs.first().map(PathBuf::as_path), None).unwrap_or_else(|e| fail(e));
        certified_runtime_bytes =
            Some(ci::load_checked(&path, ci::baked_runtime_sha256(), "runtime archive").unwrap_or_else(|e| fail(e)));
        let linker = ci::baked_linker().unwrap_or_else(|e| fail(e));
        link_config.certified_linker = Some((linker.0, linker.1, PathBuf::new()));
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
    let startup_entry = entry
        .as_ref()
        .map(|(m, f, a)| (m.as_str(), f.as_str(), *a))
        .or_else(|| {
            default_entry
                .as_ref()
                .map(|(m, a)| (m.as_str(), "main", *a))
        });
    let mut add_entry_glue = |program: &mut beamc_core::encode::CompiledProgram| {
        if let Some((module, function, arity)) = startup_entry {
            let x =
                entry_xentry_symbol(program, module, function, arity).unwrap_or_else(|e| fail(e));
            exports_nifs =
                append_entry_glue_with_bundle(program, &x, arity, native_inputs, &bundle)
                    .unwrap_or_else(|e| fail(e));
        }
    };
    let (object, cache_note) = if let Some(hit) = pre_ts_hit {
        hit
    } else {
        let (object, cache_note) = match (&cas, core_target) {
            (cache, None) => {
                let options = beamc_driver::wasm::Options {
                    target,
                    stress_gc: wasm_stress_gc,
                    tier: wasm_tier,
                    use_oracle,
                    defer_on_load,
                    entry: startup_entry,
                    bundle: &bundle,
                };
                let (bytes, hit) = beamc_driver::wasm::compile_beams(
                    &slices,
                    &options,
                    cache.as_ref(),
                    func_masks.as_deref(),
                    predecoded.take(),
                    &mut timings,
                )
                .unwrap_or_else(|e| fail(format!("compile error [{}]: {}", e.stage, e.message)));
                let note = if hit {
                    "cas wasm-object-hit"
                } else if cache.is_some() {
                    "cas wasm-object-miss"
                } else {
                    ""
                };
                (bytes, note.into())
            }
            (Some(cas), Some(core_target)) => {
                if has_entry {
                    // Startup glue and symbol pruning make this object differ from a headless
                    // build's, so it has a whole-program entry of its own. The flag byte in
                    // front records whether the glue exports the NIF API (link arguments).
                    let mut exe_salt = salt.clone();
                    encode_func_masks_salt(func_masks.as_deref(), &mut exe_salt);
                    if let Some((m, a)) = &default_entry {
                        exe_salt.extend_from_slice(format!("default={m}/{a};").as_bytes());
                    }
                    exe_salt.extend_from_slice(&[
                        u8::from(defer_on_load),
                        u8::from(native_inputs),
                        u8::from(strip_exec_symbols),
                    ]);
                    exe_salt.extend_from_slice(&bundle.cache_salt());
                    let program_key =
                        program_cache_key(&slices, core_target, emit_cabi_wrappers, &exe_salt);
                    let exe_key = beamc_driver::cas::build_key(b"exe-object", &[&program_key.0]);
                    // Not reused with a fail-closed validator on (see the pre-tree-shake lookup).
                    let cached = cas
                        .get_checked(&exe_key)
                        .filter(|_| !beamc_driver::fresh_build_required());
                    timings.mark("cas.exe_object_lookup");
                    if let Some((&flag, bytes)) = cached.as_deref().and_then(<[u8]>::split_first) {
                        if let Some(pre) = predecoded.take() {
                            drop_in_background(pre);
                        }
                        exports_nifs = flag != 0;
                        beamc_driver::pipeline::gate_report_cached_object(
                            Some(core_target),
                            "exe-object",
                        );
                        (bytes.to_vec(), "cas exe-object-hit".to_string())
                    } else {
                        let built = compile_beams_timed_with_func_masks_and_decoded(
                            &slices,
                            core_target,
                            use_oracle,
                            Some(cas),
                            defer_on_load,
                            emit_cabi_wrappers,
                            func_masks.as_deref(),
                            predecoded.take(),
                            &bundle.islands,
                            &mut timings,
                        )
                        .unwrap_or_else(|e| fail(format!("compile error [{}]: {}", e.stage, e.message)));
                        let certified = built.certified;
                        let mut compiled = built.program;
                        print_compile_summary(
                            slices.len(),
                            built.pruned_functions,
                            compiled.text.len(),
                            compiled.stack_maps.len(),
                            target,
                        );
                        add_entry_glue(&mut compiled);
                        if strip_exec_symbols {
                            prune_executable_symbols(&mut compiled);
                        }
                        let bytes = write_object_with(&compiled, certified.as_ref()).unwrap_or_else(|e| fail(e));
                        // The process exits right after writing: skip the destructor.
                        std::mem::forget(compiled);
                        timings.mark("write_object");
                        let mut entry_bytes = Vec::with_capacity(1 + bytes.len());
                        entry_bytes.push(u8::from(exports_nifs));
                        entry_bytes.extend_from_slice(&bytes);
                        // A whole-program optimizer fallback (warned about) is not cached.
                        if !built.v3.opt_fell_back {
                            let _ = cas.put_checked(&exe_key, &entry_bytes);
                        }
                        timings.mark("cas.store");
                        (bytes, "cas irc-per-function".to_string())
                    }
                } else {
                    let (bytes, summary) = compile_beams_cas_timed_with_func_masks_and_decoded(
                        &slices,
                        core_target,
                        use_oracle,
                        cas,
                        &salt,
                        emit_cabi_wrappers,
                        func_masks.as_deref(),
                        predecoded.take(),
                        &mut timings,
                    )
                    .unwrap_or_else(|e| fail(e));
                    let note = if summary.program_hit {
                        "cas program-hit".to_string()
                    } else {
                        let pruned = if summary.pruned_functions > 0 {
                            format!(", pruned {} functions", summary.pruned_functions)
                        } else {
                            String::new()
                        };
                        let fell = if summary.v3.opt_fell_back {
                            ", OPTIMIZER FELL BACK: program compiled unoptimized"
                        } else {
                            ""
                        };
                        format!(
                            "cas v3 {}/{} hit, irc {}/{} hit{pruned} (program-miss){fell}",
                            summary.v3.hits,
                            summary.v3.hits + summary.v3.misses,
                            summary.irc_hits,
                            summary.irc_hits + summary.irc_misses
                        )
                    };
                    (bytes, note)
                }
            }
            (None, Some(core_target)) => {
                let built = compile_beams_timed_with_func_masks_and_decoded(
                    &slices,
                    core_target,
                    use_oracle,
                    None,
                    defer_on_load,
                    emit_cabi_wrappers,
                    func_masks.as_deref(),
                    predecoded.take(),
                    &bundle.islands,
                    &mut timings,
                )
                .unwrap_or_else(|e| fail(format!("compile error [{}]: {}", e.stage, e.message)));
                let certified = built.certified;
                let mut compiled = built.program;
                print_compile_summary(
                    slices.len(),
                    built.pruned_functions,
                    compiled.text.len(),
                    compiled.stack_maps.len(),
                    target,
                );
                add_entry_glue(&mut compiled);
                if strip_exec_symbols {
                    prune_executable_symbols(&mut compiled);
                }
                let bytes = write_object_with(&compiled, certified.as_ref()).unwrap_or_else(|e| fail(e));
                // The process exits right after writing: skip the destructor.
                std::mem::forget(compiled);
                timings.mark("write_object");
                (bytes, "".to_string())
            }
        };
        // A whole-program optimizer fallback (warned about) is not cached either.
        let cacheable = !beamc_driver::pipeline::whole_program_fell_back();
        if let (Some(cas), Some(key), true) = (&cas, &pre_ts_key, cacheable) {
            if has_entry && !target.is_wasm() {
                let mut entry_bytes = Vec::with_capacity(1 + object.len());
                entry_bytes.push(u8::from(exports_nifs));
                entry_bytes.extend_from_slice(&object);
                let _ = cas.put_checked(key, &entry_bytes);
            } else {
                let _ = cas.put_checked(key, &object);
            }
            timings.mark("cas.pre_treeshake_store");
        }
        (object, cache_note)
    };
    let out = output.unwrap_or_else(|| {
        PathBuf::from(match (emit_exe, target.is_wasm()) {
            (true, true) => "a.wasm",
            (true, false) => "a.out",
            (false, _) => "a.o",
        })
    });
    let mut cache_note = cache_note;
    if emit_exe {
        // A certified link reads the object and the checked runtime from a new private
        // directory (also the linker's TMPDIR), removed after the link, failed or not.
        if link_config.certified_linker.is_some() {
            certified_runtime = Some(beamc_driver::certified_inputs::private_dir().unwrap_or_else(|e| fail(e)));
        }
        let obj = if let Some(dir) = &certified_runtime {
            dir.join("program.o")
        } else if target.is_wasm() {
            out.with_extension(format!("{}.beamc.o", std::process::id()))
        } else {
            out.with_extension("beamc.o")
        };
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
        if target.is_wasm() {
            if !keep_symbols {
                extra_args.extend(["--strip-all".into(), "--compress-relocations".into()]);
            }
        } else if standalone {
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
        if let (Some(linker), Some(dir)) = (link_config.certified_linker.as_mut(), &certified_runtime) {
            runtime_libs = vec![dir.join("libbeamrt.a")];
            linker.2 = dir.clone();
        }
        let link_opts = LinkOptions {
            target,
            inputs,
            runtime_libs,
            output: out.clone(),
            extra_args,
        };
        // A link whose inputs cannot be identified (a missing file) or whose output path
        // is an existing non-regular file (e.g. /dev/null) is simply not cached.
        let cacheable_out = std::fs::symlink_metadata(&out)
            .map(|m| m.is_file())
            .unwrap_or(true);
        let link_key = cas.as_ref().filter(|_| cacheable_out).and_then(|cas| {
            link_cache_key(&link_opts, &link_config, &object, Some(cas))
                .ok()
                .map(|key| (cas, key))
        });
        let cached = link_key
            .as_ref()
            .and_then(|(cas, key)| cas.get_checked(key));
        timings.mark("cas.link_lookup");
        if let Some(exe) = cached {
            write_executable(&out, &exe).unwrap_or_else(|e| fail(e));
            cache_note.push_str(", link-hit");
        } else {
            std::fs::write(&obj, &object).unwrap_or_else(|e| fail(e));
            if let Some(dir) = &certified_runtime {
                let bytes = certified_runtime_bytes.as_deref().unwrap_or_else(|| fail("no checked runtime"));
                beamc_driver::certified_inputs::write_runtime(dir, bytes).unwrap_or_else(|e| {
                    let _ = std::fs::remove_dir_all(dir);
                    fail(e)
                });
            }
            let linked = link_with_config(&link_opts, &link_config);
            // The object is only the linker's input: never leave it next to the executable.
            let _ = std::fs::remove_file(&obj);
            if let Some(dir) = &certified_runtime {
                let _ = std::fs::remove_dir_all(dir);
            }
            linked.unwrap_or_else(|e| fail(e));
            if let Some((cas, key)) = &link_key {
                if std::fs::symlink_metadata(&out).is_ok_and(|m| m.is_file()) {
                    if let Ok(exe) = std::fs::read(&out) {
                        if !exe.is_empty() {
                            let _ = cas.put_checked(key, &exe);
                        }
                    }
                }
            }
        }
    } else {
        if !emit_check {
            std::fs::write(&out, &object).unwrap_or_else(|e| fail(e));
        }
    }
    timings.mark(if emit_exe { "write_link" } else { "write_file" });
    if timings.enabled {
        eprint!("{}", timings.report());
    }
    if beamc_driver::pipeline::linear_check_mode() != beamc_driver::pipeline::LinearCheckMode::Off {
        use std::sync::atomic::Ordering::Relaxed;
        let st = &beamc_driver::pipeline::LINEAR_CHECK_STATS;
        eprintln!(
            "beamc: linear_check: {} functions accepted, {} outside the fragment, {} mismatches",
            st[0].load(Relaxed),
            st[1].load(Relaxed),
            st[2].load(Relaxed)
        );
    }
    if let Some(cas) = &cas {
        // A lost record only lets `beamc cache gc` drop entries this build used.
        let _ = cas.flush_usage();
    }
    if beamc_driver::pipeline::gate_report_failed() {
        fail("BEAMC_GATE_REPORT: writing the gate report failed (see above)");
    }
    let cache_note = cache_note.trim_start_matches(", ");
    if cache_note.is_empty() {
        eprintln!("beamc: wrote {}", out.display());
    } else {
        eprintln!("beamc: wrote {} ({})", out.display(), cache_note);
    }
}

const CACHE_USAGE: &str = "usage: beamc cache gc --cache-dir DIR --used-since UNIX_SECONDS [--dry-run] [--json] [--force]

  Remove from a --cache-dir what no build used since UNIX_SECONDS (an integer or decimal
  number of seconds since the Unix epoch, e.g. from `date +%s`). Builds record which cache
  entries they read or wrote (DIR/usage); gc keeps those used at or after the given time,
  and entries written since then by a build whose record it cannot see yet, rewrites each
  pack namespace into one segment, removes everything else (also damaged segments and
  temp files older than an hour), and merges the usage records. Builds may run meanwhile;
  only one gc runs at a time (DIR/gc.lock). gc refuses a directory no build has opened
  as a cache (no DIR/LAYOUT), and refuses when no build recorded a use since the given
  time: run it only after the builds succeeded.

  --dry-run   report what would be removed, change nothing
  --json      print the report as one JSON object on stdout
  --force     collect even when no build recorded a use since the given time

  In CI, to save a cache holding only the current working set:
    restore DIR; T0=$(date +%s); build with --cache-dir DIR ...;
    beamc cache gc --cache-dir DIR --used-since $T0  # only if the builds succeeded
    save DIR";

/// Parse `--used-since`: seconds since the Unix epoch, integer or decimal, into nanoseconds.
fn parse_used_since(s: &str) -> Option<u64> {
    let (int, frac) = s.split_once('.').unwrap_or((s, ""));
    if int.is_empty() || !int.bytes().all(|b| b.is_ascii_digit()) || !frac.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let secs: u64 = int.parse().ok()?;
    let mut nanos = 0u64;
    for (i, b) in frac.bytes().take(9).enumerate() {
        nanos += u64::from(b - b'0') * 10u64.pow(8 - i as u32);
    }
    secs.checked_mul(1_000_000_000)?.checked_add(nanos)
}

/// `beamc cache ...` (exits).
fn cache_command(args: &[String]) -> ! {
    let usage = |msg: &str| -> ! {
        if !msg.is_empty() {
            eprintln!("beamc cache: {msg}");
        }
        eprintln!("{CACHE_USAGE}");
        std::process::exit(2);
    };
    if args.first().map(String::as_str) != Some("gc") {
        usage(if args.iter().any(|a| a == "-h" || a == "--help") { "" } else { "unknown subcommand" });
    }
    let (mut dir, mut since, mut dry_run, mut json, mut force) = (None, None, false, false, false);
    let mut it = args[1..].iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--cache-dir" => dir = it.next().map(PathBuf::from),
            "--used-since" => {
                let v = it.next().map(String::as_str).unwrap_or("");
                since = Some(parse_used_since(v).unwrap_or_else(|| {
                    usage(&format!("--used-since: not a number of seconds since the Unix epoch: {v:?}"))
                }));
            }
            "--dry-run" => dry_run = true,
            "--force" => force = true,
            "--json" => json = true,
            "-h" | "--help" => usage(""),
            other => usage(&format!("unknown argument {other:?}")),
        }
    }
    let Some(dir) = dir else { usage("--cache-dir is required") };
    let Some(used_since) = since else { usage("--used-since is required") };
    let opts = beamc_driver::cache_gc::GcOptions { used_since, dry_run, force };
    match beamc_driver::cache_gc::gc(&dir, &opts) {
        Ok(r) => {
            if json {
                println!("{}", r.json(dry_run, used_since));
            }
            let mb = |b: u64| b as f64 / 1e6;
            eprintln!(
                "beamc cache gc{}: {}: {:.1} MB -> {:.1} MB; kept {} entries in {} files, removed {} entries and {} files ({} damaged segments, {} stale temp files); merged {} usage records",
                if dry_run { " (dry run)" } else { "" },
                dir.display(),
                mb(r.before_bytes),
                mb(r.after_bytes),
                r.kept_entries,
                r.kept_files,
                r.removed_entries,
                r.removed_files,
                r.damaged_segments,
                r.stale_temp_files,
                r.records_merged,
            );
            std::process::exit(0);
        }
        Err(e) => {
            if json {
                let mut q = String::from("\"");
                for c in e.chars() {
                    match c {
                        '"' => q.push_str("\\\""),
                        '\\' => q.push_str("\\\\"),
                        c if (c as u32) < 0x20 => q.push_str(&format!("\\u{:04x}", c as u32)),
                        c => q.push(c),
                    }
                }
                q.push('"');
                println!("{{\"ok\":false,\"error\":{q}}}");
            }
            eprintln!("beamc cache gc: {e}");
            std::process::exit(1);
        }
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

/// Writes a cached executable as the linker would: replaced atomically, mode 0755.
fn write_executable(out: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let mut tmp = out.as_os_str().to_owned();
    tmp.push(format!(".tmp-{}", std::process::id()));
    let tmp = PathBuf::from(tmp);
    let res = (|| {
        std::fs::write(&tmp, bytes)?;
        std::fs::set_permissions(&tmp, std::fs::Permissions::from_mode(0o755))?;
        std::fs::rename(&tmp, out)
    })();
    if res.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    res
}
