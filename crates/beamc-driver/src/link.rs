//! Native linker driver: links beamc objects + `libbeamrt.a` (+ optional extra objects such as a
//! C harness) into a runnable executable with the system C compiler driver (`cc` / `clang`),
//! which supplies crt files and libc. Override the driver with `BEAMC_CC`.

use std::path::PathBuf;
use std::process::Command;

use beamc_core::Target;

#[derive(Debug, Clone)]
pub struct LinkOptions {
    pub target: Target,
    pub inputs: Vec<PathBuf>,
    pub runtime_libs: Vec<PathBuf>,
    pub output: PathBuf,
    pub extra_args: Vec<String>,
}

pub fn host_target() -> Target {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Target::MacOSAArch64
    } else if cfg!(target_arch = "aarch64") {
        Target::LinuxAArch64
    } else {
        Target::LinuxX86_64
    }
}

/// Build the linker command line (exposed for tests / `--print-link-command`).
pub fn linker_command(opts: &LinkOptions) -> Command {
    let native = opts.target == host_target();
    let driver =
        std::env::var("BEAMC_CC")
            .unwrap_or_else(|_| if native { "cc".into() } else { "clang".into() });
    let mut cmd = Command::new(driver);
    match opts.target {
        Target::LinuxX86_64 if !native => {
            cmd.args(["--target=x86_64-linux-gnu", "-fuse-ld=lld"]);
        }
        Target::LinuxAArch64 if !native => {
            cmd.args(["--target=aarch64-linux-gnu", "-fuse-ld=lld"]);
        }
        Target::MacOSAArch64 => {
            cmd.args(["-arch", "arm64"]);
            if !native {
                cmd.args(["--target=arm64-apple-macos11", "-fuse-ld=lld"]);
            }
        }
        _ => {}
    }
    cmd.arg("-o").arg(&opts.output);
    for i in &opts.inputs {
        cmd.arg(i);
    }
    for l in &opts.runtime_libs {
        cmd.arg(l);
    }
    if opts.target != Target::MacOSAArch64 {
        cmd.args(["-lpthread", "-ldl", "-lm"]);
    }
    cmd.args(&opts.extra_args);
    cmd
}

pub fn link(opts: &LinkOptions) -> Result<(), String> {
    let mut cmd = linker_command(opts);
    let out = cmd
        .output()
        .map_err(|e| format!("failed to spawn linker {cmd:?}: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "linker failed ({}): {}\n{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}
