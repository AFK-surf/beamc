//! Link beamc objects and runtime archives using the target's system libraries.

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::Command;

use beamc_core::Target;

use crate::target::{self, BuildTarget, OperatingSystem};

#[derive(Debug, Clone)]
pub struct LinkOptions<T = Target> {
    pub target: T,
    pub inputs: Vec<PathBuf>,
    pub runtime_libs: Vec<PathBuf>,
    pub output: PathBuf,
    pub extra_args: Vec<String>,
}

#[derive(Debug, Default)]
pub struct LinkConfig {
    pub sysroot: Option<PathBuf>,
    pub linker: Option<PathBuf>,
    /// Pack relative relocations as DT_RELR (Linux executables). `None` enables them only
    /// where both ends are known to support it: the auto-selected native `ld.lld` and a host
    /// glibc >= 2.36 that will load the executable.
    pub pack_relative_relocs: Option<bool>,
}

/// The native object ABI. Use [`target::host_target`] for the executable platform.
pub fn host_target() -> Target {
    target::host_target()
        .and_then(BuildTarget::core_target)
        .expect("unsupported beamc host platform")
}

fn target_env(
    target: BuildTarget,
    prefix: &str,
    global: &str,
    getenv: impl Fn(&str) -> Option<OsString>,
) -> Option<PathBuf> {
    getenv(&target.env_key(prefix))
        .or_else(|| getenv(global))
        .map(PathBuf::from)
}

/// Find the runtime for an executable. Targetless Cargo outputs are accepted
/// only when the requested platform is the running compiler's platform.
pub fn find_runtime(
    target: BuildTarget,
    explicit: Option<&Path>,
    runtime_dir: Option<&Path>,
) -> Result<PathBuf, String> {
    let exe = target::current_executable();
    let cargo_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| "target".into());
    let (path, warning) = find_runtime_in(
        target,
        target::host_target(),
        explicit,
        runtime_dir,
        exe.as_deref().and_then(Path::parent),
        &cargo_dir,
        |key| std::env::var_os(key),
    )?;
    if let Some(warning) = warning {
        eprintln!("beamc: warning: {warning}");
    }
    Ok(path)
}

fn find_runtime_in(
    target: BuildTarget,
    host: Option<BuildTarget>,
    explicit: Option<&Path>,
    runtime_dir: Option<&Path>,
    exe_dir: Option<&Path>,
    cargo_dir: &Path,
    getenv: impl Fn(&str) -> Option<OsString>,
) -> Result<(PathBuf, Option<String>), String> {
    const ARCHIVE: &str = "libbeamrt.a";
    if let Some(path) = explicit
        .map(Path::to_path_buf)
        .or_else(|| target_env(target, "BEAMRT_LIB", "BEAMRT_LIB", getenv))
    {
        return if path.is_file() {
            Ok((path, None))
        } else {
            Err(format!(
                "runtime archive for {target} does not exist: {}",
                path.display()
            ))
        };
    }

    let build = if target.is_wasm() {
        format!("cargo build --profile runtime -p beamrt-static --target {target}")
    } else {
        format!("scripts/build-cross-runtime.sh {target}")
    };
    let installed = [
        runtime_dir.map(Path::to_path_buf),
        exe_dir.map(|dir| dir.join("../lib/beamc")),
    ];
    if let Some(path) = installed
        .into_iter()
        .flatten()
        .map(|root| root.join(target.name()).join(ARCHIVE))
        .find(|path| path.is_file())
    {
        return Ok((path, None));
    }
    // Cargo outputs: the `runtime` profile's archive (`panic = "abort"`, the workspace
    // `Cargo.toml`), else the unoptimized `debug` one with a warning. A `release` archive
    // unwinds: one without a `runtime` archive beside it is an error, never a fallback.
    let mut dirs = vec![cargo_dir.join(target.rust_triple())];
    if host == Some(target) {
        dirs.push(cargo_dir.to_path_buf());
    }
    for dir in &dirs {
        let runtime = dir.join("runtime").join(ARCHIVE);
        if runtime.is_file() {
            return Ok((runtime, None));
        }
        let release = dir.join("release").join(ARCHIVE);
        if release.is_file() {
            return Err(format!(
                "{} is a release archive, which unwinds: rebuild the runtime with {build} \
                 (Cargo profile `runtime`, `panic = \"abort\"`) or pass --runtime PATH",
                release.display()
            ));
        }
    }
    for dir in &dirs {
        let debug = dir.join("debug").join(ARCHIVE);
        if debug.is_file() {
            let warning = format!(
                "linking the unoptimized debug runtime {}: build the runtime archive with {build}",
                debug.display()
            );
            return Ok((debug, Some(warning)));
        }
    }
    Err(format!(
        "missing runtime archive for {target}: run {build}, \
         pass --runtime PATH or set {}",
        target.env_key("BEAMRT_LIB")
    ))
}

fn macos_sdk() -> Option<PathBuf> {
    let out = Command::new("xcrun").arg("--show-sdk-path").output().ok()?;
    let path = std::str::from_utf8(&out.stdout).ok()?.trim();
    (out.status.success() && !path.is_empty()).then(|| path.into())
}

fn resolve_sysroot(
    target: BuildTarget,
    native: bool,
    explicit: Option<&Path>,
    getenv: impl Fn(&str) -> Option<OsString>,
    sdk: impl FnOnce() -> Option<PathBuf>,
) -> Result<Option<PathBuf>, String> {
    let sysroot = explicit
        .map(Path::to_path_buf)
        .or_else(|| target_env(target, "BEAMC_SYSROOT", "BEAMC_SYSROOT", getenv))
        .or_else(|| {
            if native && target.os() == OperatingSystem::MacOs {
                sdk()
            } else {
                None
            }
        });
    match sysroot {
        Some(path) if path.is_dir() => {
            // Linkers can interpret individual paths relative to the sysroot.
            // An absolute root keeps our explicit crt paths unambiguous.
            std::path::absolute(&path)
                .map(Some)
                .map_err(|e| format!("invalid sysroot for {target} ({}): {e}", path.display()))
        }
        Some(path) => Err(format!(
            "sysroot for {target} is not a directory: {}",
            path.display()
        )),
        None if native => Ok(None),
        None => Err(format!(
            "missing sysroot for {target}: pass --sysroot DIR or set {}",
            target.env_key("BEAMC_SYSROOT")
        )),
    }
}

#[derive(Debug, Eq, PartialEq)]
enum Linker {
    Cc(PathBuf),
    /// The native C driver with LLD as its linker (`cc -fuse-ld=lld`): same libraries, CRT
    /// files and defaults as `Cc`, several times faster than GNU ld on the runtime archive.
    CcLld(PathBuf),
    Clang(PathBuf, Option<PathBuf>),
    Lld(PathBuf),
    Ld64(PathBuf),
    Zig(PathBuf),
}

fn tool_named(path: &Path, name: &str) -> bool {
    path.file_name()
        .and_then(OsStr::to_str)
        .is_some_and(|base| {
            base == name
                || base
                    .strip_prefix(name)
                    .and_then(|suffix| suffix.strip_prefix('-'))
                    .is_some_and(|version| version.starts_with(|c: char| c.is_ascii_digit()))
        })
}

fn select_linker(
    target: BuildTarget,
    native: bool,
    explicit: Option<PathBuf>,
    find: impl Fn(&str) -> Option<PathBuf>,
) -> Result<Linker, String> {
    let clang = |lld| {
        find("clang")
            .map(|path| Linker::Clang(path, lld))
            .ok_or_else(|| format!("clang is required to drive the Linux linker for {target}"))
    };
    if let Some(path) = explicit {
        return if tool_named(&path, "ld.lld") {
            match target.os() {
                OperatingSystem::OpenBsd => Ok(Linker::Lld(path)),
                OperatingSystem::Linux => clang(Some(path)),
                OperatingSystem::MacOs => Err(format!(
                    "{target} requires a Mach-O linker such as ld64.lld"
                )),
                OperatingSystem::Wasi | OperatingSystem::BareWasm => unreachable!(),
            }
        } else if tool_named(&path, "ld64.lld") {
            if target.os() == OperatingSystem::MacOs {
                Ok(Linker::Ld64(path))
            } else {
                Err(format!("{target} requires an ELF linker such as ld.lld"))
            }
        } else if tool_named(&path, "clang") && !native {
            Ok(Linker::Clang(path, None))
        } else if tool_named(&path, "zig") && target.is_linux() {
            Ok(Linker::Zig(path))
        } else {
            // An explicit C-driver wrapper can encapsulate any target toolchain.
            Ok(Linker::Cc(path))
        };
    }
    if native {
        // `-fuse-ld=lld` resolves `ld.lld` through the same `PATH` searched here.
        if target.is_linux() && find("ld.lld").is_some() {
            return Ok(Linker::CcLld("cc".into()));
        }
        return Ok(Linker::Cc("cc".into()));
    }
    match target.os() {
        OperatingSystem::MacOs => find("ld64.lld").map(Linker::Ld64),
        OperatingSystem::OpenBsd => find("ld.lld").map(Linker::Lld),
        OperatingSystem::Linux => {
            let lld = find("ld.lld");
            find("clang")
                .filter(|_| lld.is_some())
                .map(|path| Linker::Clang(path, lld))
                .or_else(|| find("zig").map(Linker::Zig))
        }
        OperatingSystem::Wasi | OperatingSystem::BareWasm => unreachable!(),
    }
    .ok_or_else(|| {
        format!(
            "no cross-linker for {target}: install LLVM or pass --linker PATH (or set {})",
            target.env_key("BEAMC_LINKER")
        )
    })
}

fn driver_sysroot(cmd: &mut Command, target: BuildTarget, sysroot: Option<&Path>) {
    if let Some(root) = sysroot {
        if target.os() == OperatingSystem::MacOs {
            cmd.arg("-isysroot").arg(root);
        } else {
            cmd.arg(prefixed_path("--sysroot=", root));
        }
    }
}

fn prefixed_path(prefix: &str, path: &Path) -> OsString {
    let mut arg = OsString::from(prefix);
    arg.push(path);
    arg
}

// OpenBSD base sets install versioned DSOs without an unversioned .so link.
fn openbsd_library(lib_dir: &Path, name: &str) -> Result<OsString, String> {
    let prefix = format!("lib{name}.so");
    let mut latest = None;
    for entry in std::fs::read_dir(lib_dir).map_err(|e| format!("{}: {e}", lib_dir.display()))? {
        let entry = entry.map_err(|e| format!("{}: {e}", lib_dir.display()))?;
        let file = entry.file_name();
        let Some(tail) = file.to_str().and_then(|s| s.strip_prefix(&prefix)) else {
            continue;
        };
        if !entry.path().is_file() {
            continue;
        }
        if tail.is_empty() {
            return Ok(format!("-l:{prefix}").into());
        }
        let version = tail
            .strip_prefix('.')
            .and_then(|s| s.split_once('.'))
            .and_then(|(major, minor)| {
                Some((major.parse::<u32>().ok()?, minor.parse::<u32>().ok()?))
            });
        if let Some(version) = version {
            if latest.as_ref().is_none_or(|(best, _)| version > *best) {
                latest = Some((version, file));
            }
        }
    }
    latest
        .map(|(_, file)| prefixed_path("-l:", Path::new(&file)))
        .ok_or_else(|| format!("missing {prefix} in OpenBSD sysroot {}", lib_dir.display()))
}

fn make_command<T>(
    opts: &LinkOptions<T>,
    target: BuildTarget,
    host: Option<BuildTarget>,
    linker: &Linker,
    sysroot: Option<&Path>,
) -> Result<Command, String> {
    let mut openbsd_tail = Vec::new();
    let (mut cmd, direct) = match linker {
        Linker::Cc(path) => {
            let mut cmd = Command::new(path);
            if target.os() == OperatingSystem::MacOs {
                cmd.args(["-arch", "arm64"]);
            }
            driver_sysroot(&mut cmd, target, sysroot);
            (cmd, false)
        }
        Linker::CcLld(path) => {
            let mut cmd = Command::new(path);
            cmd.arg("-fuse-ld=lld");
            driver_sysroot(&mut cmd, target, sysroot);
            (cmd, false)
        }
        Linker::Clang(path, lld) => {
            let mut cmd = Command::new(path);
            cmd.arg(format!("--target={}", target.rust_triple()));
            if let Some(lld) = lld {
                cmd.arg(prefixed_path("--ld-path=", lld));
            } else {
                cmd.arg("-fuse-ld=lld");
            }
            if target.os() == OperatingSystem::MacOs {
                cmd.arg("-mmacosx-version-min=11.0");
            }
            if target.os() == OperatingSystem::OpenBsd {
                // Foreign clang needs the target's compiler-rt builtins.
                // The CRT files and libraries are handled by direct LLD by default.
                cmd.arg("-pie");
            }
            driver_sysroot(&mut cmd, target, sysroot);
            (cmd, false)
        }
        Linker::Zig(path) => {
            let mut cmd = Command::new(path);
            cmd.args([
                "cc",
                "-target",
                target.zig_linux_target().expect("Zig GNU Linux target"),
            ]);
            driver_sysroot(&mut cmd, target, sysroot);
            (cmd, false)
        }
        Linker::Lld(path) => {
            let root = sysroot.unwrap_or(Path::new("/"));
            let lib = root.join("usr/lib");
            let crt = |name: &str| {
                let path = lib.join(name);
                if path.is_file() {
                    Ok(path)
                } else {
                    Err(format!(
                        "incomplete OpenBSD sysroot for {target}: missing {} (install the matching base and comp sets)",
                        path.display()
                    ))
                }
            };
            let mut cmd = Command::new(path);
            cmd.arg(prefixed_path("--sysroot=", root));
            cmd.args([
                "-m",
                target.elf_emulation().expect("OpenBSD ELF target"),
                "-pie",
                "--eh-frame-hdr",
                "-z",
                "now",
                "-z",
                "nobtcfi",
                "--no-execute-only",
                "-e",
                "__start",
                "--dynamic-linker",
                "/usr/libexec/ld.so",
            ]);
            cmd.arg("-L")
                .arg(&lib)
                .arg(crt("crt0.o")?)
                .arg(crt("crtbegin.o")?);
            for name in ["pthread", "m", "c++abi", "c"] {
                openbsd_tail.push(openbsd_library(&lib, name)?);
            }
            openbsd_tail.push("-lcompiler_rt".into());
            openbsd_tail.push(crt("crtend.o")?.into_os_string());
            (cmd, true)
        }
        Linker::Ld64(path) => {
            let sdk =
                sysroot.ok_or_else(|| format!("ld64.lld requires a macOS SDK for {target}"))?;
            let mut cmd = Command::new(path);
            cmd.args([
                "-platform_version",
                "macos",
                "11.0",
                "11.0",
                "-arch",
                "arm64",
                "-adhoc_codesign",
                "-syslibroot",
            ])
            .arg(sdk);
            (cmd, true)
        }
    };
    cmd.arg("-o")
        .arg(&opts.output)
        .args(&opts.inputs)
        .args(&opts.runtime_libs);
    match target.os() {
        OperatingSystem::Linux => {
            cmd.args(["-lpthread", "-ldl", "-lm"]);
            // OpenBSD's LLD places .got.plt in RELRO even without DT_BIND_NOW.
            // Resolve PLT relocations before the Linux loader protects that region.
            if host.is_some_and(|host| host.os() == OperatingSystem::OpenBsd) {
                cmd.arg("-Wl,-z,now");
            }
        }
        OperatingSystem::OpenBsd if !direct => {
            cmd.args([
                "-lpthread",
                "-lm",
                "-lc++abi",
                "-Wl,-z,nobtcfi",
                "-Wl,--no-execute-only",
            ]);
        }
        OperatingSystem::OpenBsd => {
            cmd.args(openbsd_tail);
        }
        OperatingSystem::MacOs => {
            if direct {
                cmd.arg("-lSystem");
            }
            if !opts.runtime_libs.is_empty() {
                cmd.args(["-framework", "CoreFoundation"]);
            }
        }
        OperatingSystem::Wasi | OperatingSystem::BareWasm => unreachable!(),
    }
    for arg in &opts.extra_args {
        if let (true, Some(linker_args)) = (direct, arg.strip_prefix("-Wl,")) {
            cmd.args(linker_args.split(','));
        } else {
            cmd.arg(arg);
        }
    }
    Ok(cmd)
}

pub fn linker_command<T: Into<BuildTarget> + Copy>(
    opts: &LinkOptions<T>,
) -> Result<Command, String> {
    configured_command(opts, &LinkConfig::default()).map(|(cmd, _)| cmd)
}

fn configured_command<T: Into<BuildTarget> + Copy>(
    opts: &LinkOptions<T>,
    config: &LinkConfig,
) -> Result<(Command, Vec<PathBuf>), String> {
    let target = opts.target.into();
    if target.is_wasm() {
        return wasm_command(opts, config, target);
    }
    let host = target::host_target();
    let native = Some(target) == host;
    let getenv = |key: &str| std::env::var_os(key);
    let sysroot = resolve_sysroot(target, native, config.sysroot.as_deref(), getenv, macos_sdk)?;
    let linker = select_linker(
        target,
        native,
        config
            .linker
            .clone()
            .or_else(|| target_env(target, "BEAMC_LINKER", "BEAMC_CC", getenv)),
        |name| target::find_program(name),
    )?;
    let mut cmd = make_command(opts, target, host, &linker, sysroot.as_deref())?;
    let relr = config
        .pack_relative_relocs
        .unwrap_or_else(|| default_relr(&linker, glibc_version()));
    if relr && target.is_linux() {
        cmd.arg("-Wl,-z,pack-relative-relocs");
    }
    Ok((cmd, Vec::new()))
}

fn rust_target_libdir(target: Option<&str>) -> Result<PathBuf, String> {
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let mut cmd = Command::new(&rustc);
    cmd.args(["--print", "target-libdir"]);
    if let Some(target) = target {
        cmd.args(["--target", target]);
    }
    let output = cmd.output().map_err(|e| format!("{cmd:?}: {e}"))?;
    if !output.status.success() {
        return Err(format!("{cmd:?}: {}", String::from_utf8_lossy(&output.stderr).trim()));
    }
    let path = std::str::from_utf8(&output.stdout).map_err(|e| format!("{cmd:?}: {e}"))?;
    Ok(PathBuf::from(path.trim()))
}

fn wasm_linker(target: BuildTarget, config: &LinkConfig) -> Result<PathBuf, String> {
    if let Some(path) = config.linker.clone().or_else(|| {
        target_env(target, "BEAMC_LINKER", "WASM_LD", |key| std::env::var_os(key))
    }) {
        return Ok(path);
    }
    if let Some(path) = target::find_program("wasm-ld") {
        return Ok(path);
    }
    let lib = rust_target_libdir(None)?;
    let fallback = lib.with_file_name("bin").join("gcc-ld/wasm-ld");
    if fallback.is_file() {
        Ok(fallback)
    } else {
        Err(format!(
            "missing wasm-ld for {target}: pass --linker PATH or set WASM_LD (also searched {})",
            fallback.display()
        ))
    }
}

fn wasi_link_libraries(config: &LinkConfig) -> Result<[PathBuf; 3], String> {
    let target = BuildTarget::Wasm32Wasi;
    let root = config.sysroot.clone().or_else(|| {
        target_env(target, "BEAMC_SYSROOT", "BEAMC_SYSROOT", |key| std::env::var_os(key))
    });
    let dir = match root {
        Some(path) if path.join("crt1-command.o").is_file() => path,
        Some(path) => path.join("lib/rustlib/wasm32-wasip1/lib/self-contained"),
        None => rust_target_libdir(Some(target.rust_triple()))?.join("self-contained"),
    };
    let libraries = ["crt1-command.o", "libc.a", "libunwind.a"].map(|name| dir.join(name));
    if let Some(missing) = libraries.iter().find(|path| !path.is_file()) {
        return Err(format!(
            "missing WASI link input {}: install rustup target wasm32-wasip1 or pass --sysroot DIR",
            missing.display()
        ));
    }
    Ok(libraries)
}

fn wasm_command<T>(
    opts: &LinkOptions<T>,
    config: &LinkConfig,
    target: BuildTarget,
) -> Result<(Command, Vec<PathBuf>), String> {
    use beamc_wasm_abi::{
        SYM_ABI_VERSION, SYM_ALLOC, SYM_DELIVER, SYM_EXIT_CODE, SYM_FATAL, SYM_FREE, SYM_INIT,
        SYM_INIT_ARGV, SYM_PORT_EXIT, SYM_SETENV, SYM_SET_STRESS, SYM_STEP,
    };

    let mut cmd = Command::new(wasm_linker(target, config)?);
    cmd.args(wasm_memory_args(|key| std::env::var(key))?);
    // Match rustc's Wasm target stack layout for the runtime. Compiled BEAM frames use
    // their own process stacks and do not consume this space.
    cmd.args([
        "--fatal-warnings",
        "--gc-sections",
        "--export-memory",
        "-z",
        "stack-size=1048576",
        "--stack-first",
    ])
    .arg(format!("--export={SYM_SET_STRESS}"))
    .arg(format!("--export={SYM_FATAL}"));
    let wasi = (target == BuildTarget::Wasm32Wasi)
        .then(|| wasi_link_libraries(config))
        .transpose()?;
    if let Some([crt, ..]) = &wasi {
        cmd.arg("--entry=_start").arg(crt);
    } else {
        cmd.arg("--no-entry");
        for export in [
            SYM_INIT,
            SYM_INIT_ARGV,
            SYM_STEP,
            SYM_ALLOC,
            SYM_FREE,
            SYM_DELIVER,
            SYM_EXIT_CODE,
            SYM_ABI_VERSION,
            SYM_PORT_EXIT,
            SYM_SETENV,
            beamc_core::abi_names::PROGRAM_DESC_SYMBOL,
        ] {
            cmd.arg(format!("--export={export}"));
        }
    }
    cmd.arg("-o")
        .arg(&opts.output)
        .args(&opts.inputs)
        .args(&opts.runtime_libs);
    if let Some([_, libc, unwind]) = &wasi {
        cmd.arg(libc).arg(unwind);
    }
    cmd.args(&opts.extra_args);
    Ok((cmd, wasi.into_iter().flatten().collect()))
}

const WASM_PAGE: u64 = 65_536;
const WASM_INITIAL_MEMORY: &str = "BEAMC_WASM_INITIAL_MEMORY";
const WASM_MAX_MEMORY: &str = "BEAMC_WASM_MAX_MEMORY";

/// Wasm linear memory limits in bytes, aligned to 64 KiB pages. Without
/// `BEAMC_WASM_INITIAL_MEMORY`, wasm-ld sizes the initial memory to the stack and static
/// data, and the runtime grows it from there.
fn wasm_memory_args(
    getenv: impl Fn(&str) -> Result<String, std::env::VarError>,
) -> Result<Vec<String>, String> {
    let mut args = Vec::new();
    for (flag, key, default) in [
        ("--initial-memory", WASM_INITIAL_MEMORY, None),
        ("--max-memory", WASM_MAX_MEMORY, Some(128 << 20)),
    ] {
        let bytes = match getenv(key) {
            Ok(value) => Some(
                value
                    .parse::<u64>()
                    .ok()
                    .filter(|&bytes| bytes <= 1 << 32 && bytes % WASM_PAGE == 0)
                    .ok_or_else(|| {
                        format!("{key} must be a byte count aligned to a 64 KiB Wasm page")
                    })?,
            ),
            Err(std::env::VarError::NotPresent) => default,
            Err(e) => return Err(format!("invalid {key}: {e}")),
        };
        if let Some(bytes) = bytes {
            args.push(format!("{flag}={bytes}"));
        }
    }
    Ok(args)
}

/// Explains a wasm-ld memory limit error (`initial memory too small, N bytes needed`)
/// in terms of the variable that set the limit.
fn explain_wasm_memory_error(stderr: &str) -> Option<String> {
    let (key, kind, needed) = stderr.lines().find_map(|line| {
        let (kind, key) = if line.contains("initial memory too small") {
            ("initial", WASM_INITIAL_MEMORY)
        } else if line.contains("maximum memory too small") {
            ("maximum", WASM_MAX_MEMORY)
        } else {
            return None;
        };
        let (_, rest) = line.split_once("too small, ")?;
        let needed = rest.strip_suffix(" bytes needed")?.parse::<u64>().ok()?;
        Some((key, kind, needed))
    })?;
    let aligned = needed.div_ceil(WASM_PAGE) * WASM_PAGE;
    let advice = if key == WASM_INITIAL_MEMORY {
        format!("set {key} to at least {aligned}, or unset it to size the memory automatically")
    } else {
        format!("set {key} to at least {aligned}")
    };
    Some(format!(
        "the program needs {needed} bytes of linear memory for its stack and static data, \
         more than the {kind} memory {key} allows: {advice}"
    ))
}

/// DT_RELR by default only with the auto-selected native `ld.lld` (known to support it),
/// when the host glibc (whose loader runs native executables) is 2.36 or newer.
fn default_relr(linker: &Linker, host_glibc: Option<(u32, u32)>) -> bool {
    matches!(linker, Linker::CcLld(_)) && host_glibc.is_some_and(|v| v >= (2, 36))
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn glibc_version() -> Option<(u32, u32)> {
    unsafe extern "C" {
        fn gnu_get_libc_version() -> *const std::ffi::c_char;
    }
    // SAFETY: returns a pointer to a static NUL-terminated version string.
    let v = unsafe { std::ffi::CStr::from_ptr(gnu_get_libc_version()) };
    parse_glibc_version(v.to_str().ok()?)
}

#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
fn glibc_version() -> Option<(u32, u32)> {
    None
}

#[cfg(any(test, all(target_os = "linux", target_env = "gnu")))]
fn parse_glibc_version(v: &str) -> Option<(u32, u32)> {
    let mut parts = v.split('.');
    let major = parts.next()?.parse().ok()?;
    let minor = parts
        .next()?
        .trim_end_matches(|c: char| !c.is_ascii_digit());
    Some((major, minor.parse().ok()?))
}

/// Path, size and modification time of a file the linker reads.
fn file_identity(path: &Path) -> Result<Vec<u8>, String> {
    use std::os::unix::fs::MetadataExt;
    let path = path
        .canonicalize()
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let meta = path
        .metadata()
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let mut id = path.as_os_str().as_encoded_bytes().to_vec();
    id.extend_from_slice(&meta.len().to_le_bytes());
    id.extend_from_slice(&meta.mtime().to_le_bytes());
    id.extend_from_slice(&meta.mtime_nsec().to_le_bytes());
    Ok(id)
}

/// Cache key of a link whose first input is the object `first_input`: the linker command
/// (the resolved linker, sysroot and flags) with the first input's and the output's paths
/// left out, the object's bytes, the identity (path, size, mtime) of the linker program
/// and of the LLD it selects, every other input and runtime archive, and the host C
/// library version.
pub fn link_cache_key<T: Into<BuildTarget> + Copy>(
    opts: &LinkOptions<T>,
    config: &LinkConfig,
    first_input: &[u8],
) -> Result<crate::cas::CacheKey, String> {
    let (cmd, implicit_inputs) = configured_command(opts, config)?;
    let program = Path::new(cmd.get_program());
    let program = if program.components().count() > 1 {
        program.to_path_buf()
    } else {
        target::find_program(program).ok_or("linker not found")?
    };
    let object_path = opts.inputs.first().ok_or("no link inputs")?;
    let mut parts: Vec<Vec<u8>> = vec![
        opts.target.into().to_string().into_bytes(),
        file_identity(&program)?,
        format!("{:?}", glibc_version()).into_bytes(),
        crate::cas::Sha256::digest(first_input).to_vec(),
    ];
    let (object_path, output) = (object_path.as_os_str(), opts.output.as_os_str());
    for arg in cmd.get_args() {
        // The linker the C driver hands off to is a program read like any other input.
        let bytes = arg.as_encoded_bytes();
        if let Some(lld) = bytes.strip_prefix(b"--ld-path=") {
            // SAFETY: a suffix after an ASCII prefix of OS-string bytes is itself valid.
            let lld = unsafe { std::ffi::OsStr::from_encoded_bytes_unchecked(lld) };
            parts.push(file_identity(Path::new(lld))?);
        } else if bytes == b"-fuse-ld=lld" {
            let lld = target::find_program(Path::new("ld.lld")).ok_or("ld.lld not found")?;
            parts.push(file_identity(&lld)?);
        }
        parts.push(if arg == object_path {
            b"<object>".to_vec()
        } else if arg == output {
            b"<output>".to_vec()
        } else {
            arg.as_encoded_bytes().to_vec()
        });
    }
    for path in opts.inputs.iter().skip(1) {
        parts.push(file_identity(path)?);
        if opts.target.into().is_wasm() {
            // Static NIF code can change without changing the bundle's library names.
            let bytes =
                std::fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
            parts.push(crate::cas::Sha256::digest(&bytes).to_vec());
        }
    }
    for path in opts.runtime_libs.iter().chain(&implicit_inputs) {
        parts.push(file_identity(path)?);
    }
    let parts: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
    Ok(crate::cas::build_key(b"link", &parts))
}

pub fn link<T: Into<BuildTarget> + Copy>(opts: &LinkOptions<T>) -> Result<(), String> {
    link_with_config(opts, &LinkConfig::default())
}

pub fn link_with_config<T: Into<BuildTarget> + Copy>(
    opts: &LinkOptions<T>,
    config: &LinkConfig,
) -> Result<(), String> {
    let (mut cmd, _) = configured_command(opts, config)?;
    let out = cmd
        .output()
        .map_err(|e| format!("failed to spawn linker {cmd:?}: {e}"))?;
    let target = opts.target.into();
    let stderr = String::from_utf8_lossy(&out.stderr);
    if target.os() == OperatingSystem::OpenBsd && stderr.contains("unknown -z value: nobtcfi") {
        return Err(format!(
            "linker for {target} lacks -z nobtcfi support: use OpenBSD's ld.lld or LLVM LLD 23+ \
             (override with --linker PATH)"
        ));
    }
    if !out.status.success() {
        if let Some(explanation) = target
            .is_wasm()
            .then(|| explain_wasm_memory_error(&stderr))
            .flatten()
        {
            return Err(format!(
                "{explanation}\nlinker failed ({}) for {target}: {stderr}",
                out.status
            ));
        }
        return Err(format!(
            "linker failed ({}) for {}: {cmd:?}\n{}{}",
            out.status,
            target,
            String::from_utf8_lossy(&out.stdout),
            stderr
        ));
    }
    Ok(())
}

/// Export the dynamic NIF API from standalone executables.
pub fn nif_export_args(target: impl Into<BuildTarget>) -> Vec<String> {
    match target.into().os() {
        OperatingSystem::MacOs => vec!["-Wl,-exported_symbol,_enif_*".into()],
        OperatingSystem::Linux | OperatingSystem::OpenBsd => {
            vec!["-Wl,--export-dynamic-symbol=enif_*".into()]
        }
        OperatingSystem::Wasi | OperatingSystem::BareWasm => Vec::new(),
    }
}

/// Standalone export roots. A dead-stripped Mach-O without NIFs only exports its entry.
pub fn standalone_export_args(
    target: BuildTarget,
    exports_nifs: bool,
    trim_runtime: bool,
) -> Vec<String> {
    if exports_nifs {
        nif_export_args(target)
    } else if trim_runtime && target.os() == OperatingSystem::MacOs {
        vec!["-Wl,-exported_symbol,_main".into()]
    } else {
        Vec::new()
    }
}

/// Link a standalone executable with startup glue. An opaque object may need the
/// dynamic NIF API, so this entry point always exports it.
pub fn link_executable(
    target: impl Into<BuildTarget>,
    object: PathBuf,
    runtime_lib: PathBuf,
    output: PathBuf,
    extra_inputs: Vec<PathBuf>,
) -> Result<(), String> {
    let mut inputs = vec![object];
    inputs.extend(extra_inputs);
    let target = target.into();
    link(&LinkOptions {
        target,
        inputs,
        runtime_libs: vec![runtime_lib],
        output,
        extra_args: nif_export_args(target),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Self {
            static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let path = std::env::temp_dir().join(format!(
                "beamc-link-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            ));
            std::fs::create_dir(&path).unwrap();
            Self(path)
        }

        fn file(&self, name: &str) -> PathBuf {
            let path = self.0.join(name);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, []).unwrap();
            path
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn link_cache_key_follows_every_link_input_but_not_the_output_path() {
        let Some(host) = target::host_target() else {
            return;
        };
        let dir = Scratch::new();
        let linker = dir.file("tools/cc");
        let runtime = dir.file("libbeamrt.a");
        std::fs::write(&runtime, b"runtime v1").unwrap();
        let config = LinkConfig {
            linker: Some(linker.clone()),
            pack_relative_relocs: Some(false),
            ..LinkConfig::default()
        };
        let opts = |name: &str| LinkOptions {
            target: host,
            inputs: vec![dir.0.join(format!("{name}.beamc.o"))],
            runtime_libs: vec![runtime.clone()],
            output: dir.0.join(name),
            extra_args: vec!["-Wl,--gc-sections".into()],
        };
        let key = |name: &str, object: &[u8]| link_cache_key(&opts(name), &config, object).unwrap();
        let base = key("a", b"object");
        assert_eq!(base, key("b", b"object"), "output path is not a link input");
        assert_ne!(base, key("a", b"object2"), "object bytes");
        let mut stripped = opts("a");
        stripped.extra_args.push("-Wl,--strip-all".into());
        assert_ne!(
            base,
            link_cache_key(&stripped, &config, b"object").unwrap(),
            "flags"
        );
        std::fs::write(&runtime, b"runtime v2 (rebuilt)").unwrap();
        let rebuilt = key("a", b"object");
        assert_ne!(base, rebuilt, "runtime archive");
        std::fs::write(&linker, b"#!/bin/sh\n").unwrap();
        assert_ne!(rebuilt, key("a", b"object"), "linker program");
        std::fs::remove_file(&runtime).unwrap();
        assert!(link_cache_key(&opts("a"), &config, b"object").is_err());
    }

    #[test]
    fn wasm_link_cache_reads_extra_object_contents() {
        let dir = Scratch::new();
        let extra = dir.file("static_nif.o");
        std::fs::write(&extra, b"old").unwrap();
        let mtime = extra.metadata().unwrap().modified().unwrap();
        let config = LinkConfig {
            linker: Some(dir.file("wasm-ld")),
            ..LinkConfig::default()
        };
        let opts = LinkOptions {
            target: BuildTarget::Wasm32Unknown,
            inputs: vec![dir.0.join("program.o"), extra.clone()],
            runtime_libs: vec![dir.file("libbeamrt.a")],
            output: dir.0.join("program.wasm"),
            extra_args: vec![],
        };
        let before = link_cache_key(&opts, &config, b"object").unwrap();
        std::fs::write(&extra, b"new").unwrap();
        std::fs::File::open(&extra).unwrap().set_modified(mtime).unwrap();
        let after = link_cache_key(&opts, &config, b"object").unwrap();
        assert_ne!(before, after);
    }

    #[test]
    fn wasm_link_uses_command_or_reactor_startup_and_tracks_wasi_libraries() {
        let dir = Scratch::new();
        let crt = dir.file("wasi/crt1-command.o");
        let libc = dir.file("wasi/libc.a");
        let unwind = dir.file("wasi/libunwind.a");
        let config = LinkConfig {
            linker: Some(dir.file("tools/wasm-ld")),
            sysroot: Some(dir.0.join("wasi")),
            ..LinkConfig::default()
        };
        let mut opts = LinkOptions {
            target: BuildTarget::Wasm32Wasi,
            inputs: vec![dir.0.join("program.o")],
            runtime_libs: vec![dir.file("libbeamrt.a")],
            output: dir.0.join("program.wasm"),
            extra_args: vec![],
        };
        let (cmd, libs) = configured_command(&opts, &config).unwrap();
        assert_eq!(libs, [crt.clone(), libc.clone(), unwind.clone()]);
        let args: Vec<_> = cmd.get_args().collect();
        assert!(args.contains(&OsStr::new("--fatal-warnings")));
        assert!(args.contains(&OsStr::new("--stack-first")));
        assert!(args.windows(2).any(|pair| pair == ["-z", "stack-size=1048576"]));
        assert!(args.contains(&OsStr::new("--entry=_start")));
        assert!(args.ends_with(&[
            opts.inputs[0].as_os_str(),
            opts.runtime_libs[0].as_os_str(),
            libc.as_os_str(),
            unwind.as_os_str(),
        ]));

        let before = link_cache_key(&opts, &config, b"object").unwrap();
        std::fs::write(&libc, b"new archive").unwrap();
        let after = link_cache_key(&opts, &config, b"object").unwrap();
        assert_ne!(before, after);

        opts.target = BuildTarget::Wasm32Unknown;
        let (cmd, libs) = configured_command(&opts, &config).unwrap();
        assert!(libs.is_empty());
        let args: Vec<_> = cmd.get_args().collect();
        for required in [
            "--no-entry",
            "--export=beamc_program_desc",
            "--export=beamrt_wasm_step",
            "--export=beamrt_wasm_abi_version",
            "--export=beamrt_wasm_port_exit",
            "--export=beamrt_wasm_setenv",
            "--export=beamrt_wasm_fatal",
        ] {
            assert!(args.contains(&OsStr::new(required)));
        }
        assert!(!args.contains(&crt.as_os_str()));
        assert_ne!(after, link_cache_key(&opts, &config, b"object").unwrap());
    }

    #[test]
    fn wasm_memory_defaults_let_wasm_ld_size_the_initial_memory() {
        use std::env::VarError;
        let unset = |_: &str| Err(VarError::NotPresent);
        assert_eq!(wasm_memory_args(unset).unwrap(), ["--max-memory=134217728"]);
        let both = |key: &str| {
            Ok(if key == WASM_INITIAL_MEMORY {
                "16777216"
            } else {
                "100663296"
            }
            .to_owned())
        };
        assert_eq!(
            wasm_memory_args(both).unwrap(),
            ["--initial-memory=16777216", "--max-memory=100663296"]
        );
        for bad in ["8388609", "-65536", "8MiB", "4295032832"] {
            let initial = |key: &str| {
                if key == WASM_INITIAL_MEMORY {
                    Ok(bad.to_owned())
                } else {
                    Err(VarError::NotPresent)
                }
            };
            let error = wasm_memory_args(initial).unwrap_err();
            assert!(error.contains(WASM_INITIAL_MEMORY), "{bad}: {error}");
        }
    }

    #[test]
    fn wasm_memory_errors_name_the_needed_bytes_and_variable() {
        let initial = explain_wasm_memory_error(
            "wasm-ld: error: initial memory too small, 10551296 bytes needed\n",
        )
        .unwrap();
        assert!(initial.contains("needs 10551296 bytes"), "{initial}");
        assert!(
            initial.contains("BEAMC_WASM_INITIAL_MEMORY to at least 10551296"),
            "{initial}"
        );
        let maximum = explain_wasm_memory_error(
            "rust-lld: error: maximum memory too small, 9437185 bytes needed",
        )
        .unwrap();
        assert!(
            maximum.contains("BEAMC_WASM_MAX_MEMORY to at least 9502720"),
            "{maximum}"
        );
        assert_eq!(
            explain_wasm_memory_error("wasm-ld: error: undefined symbol: f"),
            None
        );
    }

    #[test]
    fn standalone_export_roots_follow_nif_reachability_and_runtime_trimming() {
        for target in BuildTarget::ALL {
            for trim_runtime in [false, true] {
                let with_nifs = standalone_export_args(target, true, trim_runtime);
                assert_eq!(with_nifs, nif_export_args(target));
                let without_nifs = standalone_export_args(target, false, trim_runtime);
                if target.os() == OperatingSystem::MacOs && trim_runtime {
                    assert_eq!(without_nifs, ["-Wl,-exported_symbol,_main"]);
                } else {
                    assert!(without_nifs.is_empty(), "{target}: {without_nifs:?}");
                }
            }
        }
    }

    #[test]
    fn linker_commands_cover_all_25_host_target_pairs() {
        let root = Scratch::new();
        for name in [
            "crt0.o",
            "crtbegin.o",
            "crtend.o",
            "libpthread.so.9.0",
            "libm.so.9.0",
            "libc++abi.so.9.0",
            "libc.so.99.1",
            "libc.so.100.0",
        ] {
            root.file(&format!("usr/lib/{name}"));
        }
        let lookup = |name: &str| Some(Path::new("/tools").join(name));
        let native_targets = || BuildTarget::ALL.into_iter().filter(|target| !target.is_wasm());
        for host in native_targets() {
            for target in native_targets() {
                let native = host == target;
                let linker = select_linker(target, native, None, lookup).unwrap();
                let opts = LinkOptions {
                    target,
                    inputs: vec!["program.o".into(), "extra.o".into()],
                    runtime_libs: vec!["libbeamrt.a".into()],
                    output: "program".into(),
                    extra_args: nif_export_args(target),
                };
                let cmd = make_command(&opts, target, Some(host), &linker, Some(&root.0)).unwrap();
                let args: Vec<_> = cmd.get_args().map(|a| a.to_str().unwrap()).collect();
                assert!(args
                    .windows(3)
                    .any(|w| w == ["program.o", "extra.o", "libbeamrt.a"]));
                assert!(args.windows(2).any(|w| w == ["-o", "program"]));
                assert_eq!(args.contains(&"-ldl"), target.is_linux());
                assert_eq!(
                    args.contains(&"-Wl,-z,now"),
                    host.os() == OperatingSystem::OpenBsd && target.is_linux()
                );
                assert_eq!(
                    args.windows(2).any(|w| w == ["-z", "nobtcfi"]),
                    target.os() == OperatingSystem::OpenBsd && !native
                );
                assert_eq!(
                    args.contains(&"--no-execute-only"),
                    target.os() == OperatingSystem::OpenBsd && !native
                );
                assert_eq!(
                    args.contains(&"-Wl,-z,nobtcfi"),
                    target.os() == OperatingSystem::OpenBsd && native
                );
                assert_eq!(
                    args.contains(&"-Wl,--no-execute-only"),
                    target.os() == OperatingSystem::OpenBsd && native
                );
                assert_eq!(
                    cmd.get_program(),
                    match (native, target.os()) {
                        (true, _) => "cc",
                        (false, OperatingSystem::Linux) => "/tools/clang",
                        (false, OperatingSystem::OpenBsd) => "/tools/ld.lld",
                        (false, OperatingSystem::MacOs) => "/tools/ld64.lld",
                        (false, OperatingSystem::Wasi | OperatingSystem::BareWasm) => unreachable!(),
                    }
                );
                match target.os() {
                    OperatingSystem::OpenBsd if !native => {
                        assert!(args.contains(&"--export-dynamic-symbol=enif_*"));
                        assert!(args.contains(&target.elf_emulation().unwrap()));
                        assert!(args.contains(&"/usr/libexec/ld.so"));
                        assert!(args.contains(&"-l:libc.so.100.0"));
                        assert!(!args.contains(&"-l:libc.so.99.1"));
                    }
                    OperatingSystem::MacOs if !native => {
                        assert!(args.contains(&"-adhoc_codesign"));
                        assert!(args
                            .windows(4)
                            .any(|w| w == ["-platform_version", "macos", "11.0", "11.0"]));
                        assert!(args
                            .windows(2)
                            .any(|w| w == ["-exported_symbol", "_enif_*"]));
                        assert!(args
                            .windows(2)
                            .any(|w| w == ["-framework", "CoreFoundation"]));
                    }
                    OperatingSystem::Linux if !native => {
                        assert!(
                            args.contains(&format!("--target={}", target.rust_triple()).as_str())
                        );
                        assert!(args.contains(&"--ld-path=/tools/ld.lld"));
                    }
                    OperatingSystem::Linux | OperatingSystem::OpenBsd => {
                        assert!(args.contains(&"-Wl,--export-dynamic-symbol=enif_*"));
                        assert_eq!(args.contains(&"-fuse-ld=lld"), target.is_linux());
                    }
                    OperatingSystem::MacOs => {
                        assert!(args.contains(&"-Wl,-exported_symbol,_enif_*"));
                    }
                    OperatingSystem::Wasi | OperatingSystem::BareWasm => unreachable!(),
                }
            }
        }
    }

    #[test]
    fn runtime_search_precedence_and_native_only_fallback() {
        let root = Scratch::new();
        let target = BuildTarget::OpenBsdAArch64;
        let cargo = root.0.join("target");
        let exe = root.0.join("bin");
        std::fs::create_dir(&exe).unwrap();
        let runtime_dir = root.0.join("custom");
        let native = root.file("target/runtime/libbeamrt.a");
        let found = |host, explicit, env: &dyn Fn(&str) -> Option<OsString>| {
            find_runtime_in(
                target,
                host,
                explicit,
                Some(&runtime_dir),
                Some(&exe),
                &cargo,
                env,
            )
        };
        let search = |host, explicit, env: &dyn Fn(&str) -> Option<OsString>| {
            found(host, explicit, env).map(|(path, _)| path)
        };
        let absent = |_: &str| None;
        let foreign = Some(BuildTarget::LinuxAArch64);
        assert!(search(foreign, None, &absent)
            .unwrap_err()
            .contains("BEAMRT_LIB_OPENBSD_AARCH64"));
        assert_eq!(search(Some(target), None, &absent).unwrap(), native);

        assert_eq!(found(Some(target), None, &absent).unwrap().1, None);

        // The debug archive is a fallback, with a warning.
        let debug = root.file("target/aarch64-unknown-openbsd/debug/libbeamrt.a");
        let (path, warning) = found(foreign, None, &absent).unwrap();
        assert_eq!(path, debug);
        assert!(warning.unwrap().contains("unoptimized debug runtime"));
        // A `release` archive unwinds: with no `runtime` archive beside it, it is an error
        // that says how to rebuild, not a silent fallback to `debug`.
        root.file("target/aarch64-unknown-openbsd/release/libbeamrt.a");
        let stale = search(foreign, None, &absent).unwrap_err();
        assert!(stale.contains("unwinds") && stale.contains("Cargo profile `runtime`"));
        let runtime = root.file("target/aarch64-unknown-openbsd/runtime/libbeamrt.a");
        assert_eq!(found(foreign, None, &absent).unwrap(), (runtime, None));
        let packaged = root.file("lib/beamc/openbsd-aarch64/libbeamrt.a");
        assert_eq!(
            search(foreign, None, &absent)
                .unwrap()
                .canonicalize()
                .unwrap(),
            packaged.canonicalize().unwrap()
        );
        let custom = root.file("custom/openbsd-aarch64/libbeamrt.a");
        assert_eq!(search(foreign, None, &absent).unwrap(), custom);
        let env_global = root.file("global.a");
        let env_target = root.file("qualified.a");
        let env = |key: &str| match key {
            "BEAMRT_LIB" => Some(env_global.clone().into()),
            "BEAMRT_LIB_OPENBSD_AARCH64" => Some(env_target.clone().into()),
            _ => None,
        };
        assert_eq!(search(foreign, None, &env).unwrap(), env_target);
        assert_eq!(
            search(foreign, Some(&env_global), &env).unwrap(),
            env_global
        );
        assert!(search(foreign, Some(&root.0.join("missing")), &env)
            .unwrap_err()
            .contains("does not exist"));
    }

    #[test]
    fn sysroot_precedence_and_native_macos_sdk() {
        let root = Scratch::new();
        for name in ["explicit", "qualified", "global", "sdk"] {
            std::fs::create_dir(root.0.join(name)).unwrap();
        }
        let target = BuildTarget::MacOSAArch64;
        let env = |key: &str| match key {
            "BEAMC_SYSROOT_MACOS_AARCH64" => Some(root.0.join("qualified").into()),
            "BEAMC_SYSROOT" => Some(root.0.join("global").into()),
            _ => None,
        };
        let sdk = || Some(root.0.join("sdk"));
        let explicit = root.0.join("explicit");
        assert_eq!(
            resolve_sysroot(target, false, Some(&explicit), env, sdk).unwrap(),
            Some(explicit)
        );
        assert_eq!(
            resolve_sysroot(target, false, None, env, sdk).unwrap(),
            Some(root.0.join("qualified"))
        );
        assert_eq!(
            resolve_sysroot(target, true, None, |_| None, sdk).unwrap(),
            sdk()
        );
        assert!(resolve_sysroot(target, false, None, |_| None, sdk)
            .unwrap_err()
            .contains("missing sysroot"));
        assert!(
            resolve_sysroot(target, true, Some(&root.0.join("missing")), env, sdk)
                .unwrap_err()
                .contains("is not a directory")
        );
    }

    #[test]
    fn native_linux_prefers_lld_and_packs_relocs_on_new_glibc() {
        let lld = |name: &str| (name == "ld.lld").then(|| PathBuf::from("/usr/bin/ld.lld"));
        for target in [BuildTarget::LinuxX86_64, BuildTarget::LinuxAArch64] {
            let linker = select_linker(target, true, None, lld).unwrap();
            assert_eq!(linker, Linker::CcLld("cc".into()));
            let opts = LinkOptions {
                target,
                inputs: vec!["program.o".into()],
                runtime_libs: vec!["libbeamrt.a".into()],
                output: "program".into(),
                extra_args: vec![],
            };
            let cmd = make_command(&opts, target, Some(target), &linker, None).unwrap();
            assert_eq!(cmd.get_program(), "cc");
            assert!(cmd.get_args().any(|a| a == "-fuse-ld=lld"));
            // Without ld.lld on PATH: the plain C driver, as before.
            assert_eq!(
                select_linker(target, true, None, |_| None).unwrap(),
                Linker::Cc("cc".into())
            );
            // An explicit linker always wins over the lld preference.
            assert_eq!(
                select_linker(target, true, Some("/opt/cc".into()), lld).unwrap(),
                Linker::Cc("/opt/cc".into())
            );
        }
        // macOS keeps its native driver.
        let mac = select_linker(BuildTarget::MacOSAArch64, true, None, lld).unwrap();
        assert_eq!(mac, Linker::Cc("cc".into()));

        let cc_lld = Linker::CcLld("cc".into());
        assert!(default_relr(&cc_lld, Some((2, 36))));
        assert!(default_relr(&cc_lld, Some((2, 41))));
        assert!(default_relr(&cc_lld, Some((3, 0))));
        assert!(!default_relr(&cc_lld, Some((2, 35))));
        assert!(!default_relr(&cc_lld, None));
        assert!(!default_relr(&Linker::Cc("cc".into()), Some((2, 41))));
        assert_eq!(parse_glibc_version("2.41"), Some((2, 41)));
        assert_eq!(parse_glibc_version("2.36.9000"), Some((2, 36)));
        assert_eq!(parse_glibc_version("2.39+git"), Some((2, 39)));
        assert_eq!(parse_glibc_version("garbage"), None);
    }

    #[test]
    fn explicit_linker_and_linux_zig_fallback() {
        let target = BuildTarget::LinuxAArch64;
        let zig = PathBuf::from("/cross/zig");
        assert_eq!(
            select_linker(target, false, None, |name| (name == "zig")
                .then(|| zig.clone()))
            .unwrap(),
            Linker::Zig(zig)
        );
        let wrapper = PathBuf::from("/cross/target-cc");
        assert_eq!(
            select_linker(target, false, Some(wrapper.clone()), |_| None).unwrap(),
            Linker::Cc(wrapper)
        );
        assert!(select_linker(target, false, None, |_| None)
            .unwrap_err()
            .contains("BEAMC_LINKER_LINUX_AARCH64"));
        assert!(select_linker(target, false, Some("ld64.lld".into()), |_| None).is_err());
    }
}
