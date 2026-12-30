//! The closed inputs of a certified build (`--certified`): only the `.beam` inputs, the OTP
//! boot data (`--keep-boot` script, `--boot-arg`s: data the compiled code reads at run time,
//! embedded verbatim) and the beamrt archive whose SHA-256 was baked into this beamc when it
//! was built may shape the image. Every option and environment variable outside the lists here
//! is refused, naming it. The runtime archive must hash to the SHA-256 baked into beamc when it
//! was built; it is read once, checked, and linked from that in-memory copy. The link runs the
//! clang and ld.lld whose absolute paths and SHA-256 were baked in, with an environment holding
//! only `TMPDIR` (`build.rs`: `BEAMC_CERTIFIED_*`). Non-certified builds are unaffected.

use std::path::PathBuf;

/// The options a certified build accepts (anything else that starts with `-` is refused).
/// `.beam` inputs are positional. `--keep-module` and the tree-shake switches only choose which
/// `.beam` files take part; `--keep-boot` / `--boot-arg` are OTP boot data (V5 12-14 13:18; the
/// applications' `.app` specs come from the boot script, never from directories: no `--app-dir`,
/// no `--keep-app`, no `.app` beside the inputs). There is no `--runtime`: the archive is baked
/// against the baked SHA-256. `--cut-switch` only chooses which checker accepts the selection
/// (default: the strict one).
pub const ACCEPTED_OPTIONS: &[&str] = &[
    "--certified",
    "--cut-switch",
    "--target",
    "--emit",
    "--entry",
    "-o",
    "--keep-module",
    "--tree-shake",
    "--no-tree-shake",
    "--keep-boot",
    "--boot-arg",
    "--runtime",
    "--timings",
];

/// The `--emit` kinds a certified build accepts: an executable, or `check` (compile and run
/// every certified check, write nothing: the measurement path, not an image).
pub const ACCEPTED_EMITS: &[&str] = &["exe", "check"];

/// Environment variables a certified build tolerates among those beamc reads: they change
/// timing output, or a check that a certified build always runs strictly, never the image.
/// (`BEAMC_NO_SHA_NI` is refused: it picks the SHA-256 implementation that checks the runtime
/// and the linkers.)
pub const ACCEPTED_ENV: &[&str] = &["BEAMC_TIMINGS", "BEAMC_LINEAR_CHECK"];

/// The prefixes of the environment variables beamc reads (linkers, sysroots, runtime archives,
/// diagnostics, test switches): a name with one of them is refused unless accepted, whether or
/// not this beamc reads it (a test, `every_variable_beamc_reads_has_a_known_prefix`, keeps
/// every name the driver, core, oracle and Wasm backend read under one of them). The prefixes
/// of other tools' variables (`BEAMC_OTP29`, `BEAMRT_SCHEDULERS`, read by test harnesses and by
/// programs at run time) are exempt.
pub const ENV_PREFIXES: &[&str] = &["BEAMC_", "BEAMRT_LIB", "WASM_LD"];
/// Variables with an [`ENV_PREFIXES`] prefix that beamc never reads (test harnesses' own).
pub const FOREIGN_ENV: &[&str] = &["BEAMC_OTP29"];

/// The first option outside [`ACCEPTED_OPTIONS`] among `options` (every argument that starts
/// with `-`, in order), or an `--emit` outside [`ACCEPTED_EMITS`].
pub fn refused_option(options: &[(String, Option<String>)]) -> Option<String> {
    for (option, value) in options {
        if !ACCEPTED_OPTIONS.contains(&option.as_str()) {
            return Some(option.clone());
        }
        if option == "--emit"
            && !value
                .as_deref()
                .is_some_and(|v| ACCEPTED_EMITS.contains(&v))
        {
            return Some(format!("--emit {}", value.as_deref().unwrap_or("")));
        }
    }
    None
}

/// The environment variables among `vars` that a certified build refuses.
pub fn refused_env<'a>(vars: impl IntoIterator<Item = &'a str>) -> Vec<&'a str> {
    vars.into_iter()
        .filter(|k| {
            ENV_PREFIXES.iter().any(|p| k.starts_with(p))
                && !ACCEPTED_ENV.contains(k)
                && !FOREIGN_ENV.contains(k)
        })
        .collect()
}

/// The modules among `linked` whose `on_load/0` the runtime calls before the entry of a program
/// that does not boot OTP (`beamrt` `exports::Boot`), each call an entry into compiled code of
/// its own. A certified executable without OTP's boot links none of them, so its first process
/// enters compiled code once (SCOPE_REJECT `CERTIFIED-NO-BOOT-SEGMENTS`); `-on_load` hooks, the
/// runtime's other calls before the entry, are refused by core (`CERTIFIED-NO-ON-LOAD`).
pub fn boot_segments<'a>(linked: impl IntoIterator<Item = &'a str>) -> Vec<&'a str> {
    linked.into_iter().filter(|m| beamc_core::abi_names::ERL_INIT_ON_LOADS.contains(m)).collect()
}

fn baked(value: &'static str) -> Option<&'static str> {
    Some(value).filter(|v| !v.is_empty())
}

/// The SHA-256 (lowercase hex) of the linux-x86_64 `libbeamrt.a` this beamc was built with.
pub fn baked_runtime_sha256() -> Option<&'static str> {
    baked(env!("BEAMC_BAKED_RUNTIME_SHA256"))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Reads `path` once and returns its bytes if they hash to `want`: the archive that is then
/// linked is this copy, never the file again (no window between check and use). A thin archive
/// (`!<thin>`, members by path only) is refused.
pub fn load_checked(path: &std::path::Path, want: Option<&str>, what: &str) -> Result<Vec<u8>, String> {
    let Some(want) = want else {
        return Err(format!(
            "--certified --emit exe: this beamc was built without a baked SHA-256 for the {what} (CERTIFIED-CLOSED-INPUTS)"
        ));
    };
    let bytes = std::fs::read(path).map_err(|e| format!("--certified: {what} {}: {e}", path.display()))?;
    if bytes.starts_with(b"!<thin>") {
        return Err(format!("--certified: {what} {} is a thin archive", path.display()));
    }
    let got = hex(&crate::cas::Sha256::digest(&bytes));
    if got != want {
        return Err(format!(
            "--certified: {what} {} has SHA-256 {got}, not the {want} baked into this beamc (CERTIFIED-CLOSED-INPUTS)",
            path.display()
        ));
    }
    Ok(bytes)
}

/// A new directory only this user can enter (created exclusively, mode 0700), to hold the
/// baked runtime for the link and the linker's temporary files.
pub fn private_dir() -> Result<PathBuf, String> {
    use std::os::unix::fs::DirBuilderExt;
    let base = std::env::temp_dir();
    for attempt in 0..16u32 {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.subsec_nanos());
        let dir = base.join(format!(
            "beamc-certified-{}-{nanos}-{attempt}",
            std::process::id()
        ));
        match std::fs::DirBuilder::new().mode(0o700).create(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("{}: {e}", dir.display())),
        }
    }
    Err(format!(
        "no private directory could be created in {}",
        base.display()
    ))
}

/// Writes `bytes` (the checked runtime) into `dir` (a [`private_dir`]) as `libbeamrt.a`,
/// created exclusively.
pub fn write_runtime(dir: &std::path::Path, bytes: &[u8]) -> Result<(), String> {
    use std::io::Write;
    let path = dir.join("libbeamrt.a");
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    file.write_all(bytes).map_err(|e| format!("{}: {e}", path.display()))
}

/// The clang and ld.lld this beamc links certified images with, if baked in: each is checked
/// against its baked SHA-256 before the link. (The programs are still run by path: their
/// content is checked, the resource directory, CRT objects and libraries they read are not:
/// TCB-LINK.)
pub fn baked_linker() -> Result<(PathBuf, PathBuf), String> {
    let (Some(clang), Some(lld)) = (baked(env!("BEAMC_BAKED_CLANG")), baked(env!("BEAMC_BAKED_LLD"))) else {
        return Err("--certified --emit exe: this beamc was built without baked clang and ld.lld paths (BEAMC_CERTIFIED_CLANG, BEAMC_CERTIFIED_LLD) (CERTIFIED-CLOSED-INPUTS)".into());
    };
    load_checked(std::path::Path::new(clang), baked(env!("BEAMC_BAKED_CLANG_SHA256")), "clang")?;
    load_checked(std::path::Path::new(lld), baked(env!("BEAMC_BAKED_LLD_SHA256")), "ld.lld")?;
    Ok((PathBuf::from(clang), PathBuf::from(lld)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn opts(list: &[(&str, Option<&str>)]) -> Vec<(String, Option<String>)> {
        list.iter()
            .map(|(o, v)| (o.to_string(), v.map(str::to_string)))
            .collect()
    }

    #[test]
    fn options_outside_the_list_are_refused() {
        let ok = opts(&[
            ("--certified", None),
            ("--target", Some("linux-x86_64")),
            ("--emit", Some("exe")),
            ("--entry", Some("m:f/0")),
        ]);
        assert_eq!(refused_option(&ok), None);
        for refused in [
            "--linker",
            "--sysroot",
            "--runtime-dir",
            "--embed",
            "--keep-symbols",
            "--pack-relative-relocs",
            "--no-pack-relative-relocs",
            "--cache-dir",
            "--link-extra",
            "--opt-verify",
            "--verify-encoded",
            "--no-prune-functions",
            "--app-dir",
            "--keep-app",
        ] {
            let mut list = ok.clone();
            list.push((refused.to_string(), Some("x".into())));
            assert_eq!(refused_option(&list).as_deref(), Some(refused));
        }
        assert_eq!(
            refused_option(&opts(&[("--emit", Some("obj"))])).as_deref(),
            Some("--emit obj")
        );
        assert_eq!(refused_option(&opts(&[("--emit", Some("check"))])), None);
    }

    /// Every `BEAMC_*` / `BEAMRT_*` / `WASM_LD*` name in the sources of what a certified build
    /// runs falls under [`ENV_PREFIXES`], so none slips past the refusal.
    #[test]
    fn every_variable_beamc_reads_has_a_known_prefix() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let mut dirs: Vec<_> = [
            "beamc-driver/src",
            "beamc-core/src",
            "beamc-oracle/src",
            "beamc-wasm/src",
        ]
        .iter()
        .map(|d| root.join(d))
        .collect();
        let mut names = std::collections::BTreeSet::new();
        let mut reads = std::collections::BTreeSet::new();
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(&dir).unwrap().flatten() {
                let path = entry.path();
                if path.is_dir() {
                    dirs.push(path);
                } else if path.extension().is_some_and(|e| e == "rs")
                    && !path.ends_with("certified_inputs.rs")
                {
                    let text = std::fs::read_to_string(&path).unwrap();
                    for call in ["env::var(\"", "env::var_os(\""] {
                        for (i, _) in text.match_indices(call) {
                            let rest = &text[i + call.len()..];
                            if let Some(end) = rest.find('"') {
                                reads.insert(rest[..end].to_string());
                            }
                        }
                    }
                    for part in text.split('"').skip(1).step_by(2) {
                        if (part.starts_with("BEAMC_")
                            || part.starts_with("BEAMRT_")
                            || part.starts_with("WASM_LD"))
                            && part
                                .bytes()
                                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                        {
                            names.insert(part.to_string());
                        }
                    }
                }
            }
        }
        // Names that are not variables the build reads: the baked values (compile-time env!),
        // the version (compile-time), and the prefixes themselves.
        let not_read = [
            "BEAMC_BAKED_CLANG",
            "BEAMC_BAKED_LLD",
            "BEAMC_VERSION",
            "BEAMC_",
            "BEAMRT_",
        ];
        // Every environment read (`env::var` / `var_os` of a literal name) without one of those
        // prefixes, and why a certified build does not depend on it.
        const UNPREFIXED: &[(&str, &str)] = &[
            ("CARGO_TARGET_DIR", "where to look for the runtime archive; its content is checked against the baked hash"),
            ("PATH", "where to find tools; a certified link runs the baked clang / ld.lld paths, checked by hash"),
            ("RUSTC", "the Wasm linker search only; a certified build refuses Wasm targets"),
        ];
        for read in reads.iter().filter(|r| !ENV_PREFIXES.iter().any(|p| r.starts_with(p))) {
            assert!(
                UNPREFIXED.iter().any(|(name, _)| name == read),
                "{read} is read by beamc without a refused prefix and is not in UNPREFIXED"
            );
        }
        for name in names.iter().filter(|n| !not_read.contains(&n.as_str())) {
            assert!(
                ENV_PREFIXES.iter().any(|p| name.starts_with(p))
                    && !FOREIGN_ENV.contains(&name.as_str()),
                "{name} is read by beamc but not refused in a certified build"
            );
        }
    }

    #[test]
    fn environment_variables_outside_the_list_are_refused() {
        let vars = [
            "PATH",
            "HOME",
            "BEAMC_OTP29",
            "BEAMRT_SCHEDULERS",
            "BEAMC_TIMINGS",
            "BEAMC_LINKER",
            "BEAMC_CC_LINUX_X86_64",
            "BEAMRT_LIB_LINUX_X86_64",
            "BEAMC_SYSROOT",
            "WASM_LD",
            "BEAMC_CERTIFIED_WITHOUT_SELECTION_CHECK",
            "BEAMC_THREADS",
        ];
        assert_eq!(
            refused_env(vars),
            [
                "BEAMC_LINKER",
                "BEAMC_CC_LINUX_X86_64",
                "BEAMRT_LIB_LINUX_X86_64",
                "BEAMC_SYSROOT",
                "WASM_LD",
                "BEAMC_CERTIFIED_WITHOUT_SELECTION_CHECK",
                "BEAMC_THREADS"
            ]
        );
    }

    #[test]
    fn a_file_is_accepted_only_with_the_baked_hash() {
        let dir = std::env::temp_dir().join(format!("beamc-certified-load-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let rt = dir.join("libbeamrt.a");
        std::fs::write(&rt, b"!<arch>\nruntime").unwrap();
        let good = hex(&crate::cas::Sha256::digest(b"!<arch>\nruntime"));
        assert_eq!(load_checked(&rt, Some(&good), "runtime").unwrap(), b"!<arch>\nruntime");
        let other = hex(&crate::cas::Sha256::digest(b"other"));
        let err = load_checked(&rt, Some(&other), "runtime").unwrap_err();
        assert!(err.contains(&good) && err.contains(&other), "{err}");
        assert!(load_checked(&rt, None, "runtime").unwrap_err().contains("without a baked SHA-256"));
        std::fs::write(&rt, b"!<thin>\nmembers").unwrap();
        let thin = hex(&crate::cas::Sha256::digest(b"!<thin>\nmembers"));
        assert!(load_checked(&rt, Some(&thin), "runtime").unwrap_err().contains("thin archive"));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
