//! Platform selection for the CLI and linker. OSes that share an object ABI
//! also share the compiler pipeline and its cache keys.

use beamc_core::Target;
use std::ffi::OsStr;
use std::fmt;
use std::path::PathBuf;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BuildTarget {
    LinuxX86_64,
    LinuxAArch64,
    MacOSAArch64,
    OpenBsdX86_64,
    OpenBsdAArch64,
    Wasm32Wasi,
    Wasm32Unknown,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperatingSystem {
    Linux,
    MacOs,
    OpenBsd,
    Wasi,
    BareWasm,
}

impl BuildTarget {
    pub const ALL: [Self; 7] = [
        Self::LinuxX86_64,
        Self::LinuxAArch64,
        Self::MacOSAArch64,
        Self::OpenBsdX86_64,
        Self::OpenBsdAArch64,
        Self::Wasm32Wasi,
        Self::Wasm32Unknown,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::LinuxX86_64 => "linux-x86_64",
            Self::LinuxAArch64 => "linux-aarch64",
            Self::MacOSAArch64 => "macos-aarch64",
            Self::OpenBsdX86_64 => "openbsd-x86_64",
            Self::OpenBsdAArch64 => "openbsd-aarch64",
            Self::Wasm32Wasi => "wasm32-wasip1",
            Self::Wasm32Unknown => "wasm32-unknown-unknown",
        }
    }

    pub const fn rust_triple(self) -> &'static str {
        match self {
            Self::LinuxX86_64 => "x86_64-unknown-linux-gnu",
            Self::LinuxAArch64 => "aarch64-unknown-linux-gnu",
            Self::MacOSAArch64 => "aarch64-apple-darwin",
            Self::OpenBsdX86_64 => "x86_64-unknown-openbsd",
            Self::OpenBsdAArch64 => "aarch64-unknown-openbsd",
            Self::Wasm32Wasi | Self::Wasm32Unknown => self.name(),
        }
    }

    pub fn parse(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|target| {
            name == target.name()
                || name == target.rust_triple()
                || target.aliases().contains(&name)
        })
    }

    const fn aliases(self) -> &'static [&'static str] {
        match self {
            Self::LinuxX86_64 => &["linux-amd64", "x86_64-linux"],
            Self::LinuxAArch64 => &["linux-arm64", "aarch64-linux"],
            Self::MacOSAArch64 => &["macos-arm64", "arm64-macos", "aarch64-macos"],
            Self::OpenBsdX86_64 => &["openbsd-amd64", "x86_64-openbsd", "amd64-openbsd"],
            Self::OpenBsdAArch64 => &["openbsd-arm64", "aarch64-openbsd", "arm64-openbsd"],
            Self::Wasm32Wasi => &["wasi", "wasm32-wasi"],
            Self::Wasm32Unknown => &["wasm32", "wasm-browser"],
        }
    }

    pub const fn core_target(self) -> Option<Target> {
        match self {
            Self::LinuxX86_64 | Self::OpenBsdX86_64 => Some(Target::LinuxX86_64),
            Self::LinuxAArch64 | Self::OpenBsdAArch64 => Some(Target::LinuxAArch64),
            Self::MacOSAArch64 => Some(Target::MacOSAArch64),
            Self::Wasm32Wasi | Self::Wasm32Unknown => None,
        }
    }

    pub const fn is_wasm(self) -> bool {
        self.core_target().is_none()
    }

    /// Native object ABIs can be shared across platforms. Each Wasm target has its own key.
    pub(crate) fn object_tag(self) -> &'static str {
        self.core_target().map_or(self, Self::from).name()
    }

    pub const fn is_linux(self) -> bool {
        matches!(self.os(), OperatingSystem::Linux)
    }

    pub const fn os(self) -> OperatingSystem {
        match self {
            Self::LinuxX86_64 | Self::LinuxAArch64 => OperatingSystem::Linux,
            Self::MacOSAArch64 => OperatingSystem::MacOs,
            Self::OpenBsdX86_64 | Self::OpenBsdAArch64 => OperatingSystem::OpenBsd,
            Self::Wasm32Wasi => OperatingSystem::Wasi,
            Self::Wasm32Unknown => OperatingSystem::BareWasm,
        }
    }

    pub(crate) const fn elf_emulation(self) -> Option<&'static str> {
        match self.core_target() {
            Some(Target::LinuxX86_64) => Some("elf_x86_64"),
            Some(Target::LinuxAArch64) => Some("aarch64linux"),
            Some(Target::MacOSAArch64) | None => None,
        }
    }

    pub(crate) const fn zig_linux_target(self) -> Option<&'static str> {
        match self {
            Self::LinuxX86_64 => Some("x86_64-linux-gnu"),
            Self::LinuxAArch64 => Some("aarch64-linux-gnu"),
            _ => None,
        }
    }

    pub(crate) fn env_key(self, prefix: &str) -> String {
        format!(
            "{prefix}_{}",
            self.name().replace('-', "_").to_ascii_uppercase()
        )
    }
}

impl From<Target> for BuildTarget {
    fn from(target: Target) -> Self {
        match target {
            Target::LinuxX86_64 => Self::LinuxX86_64,
            Target::LinuxAArch64 => Self::LinuxAArch64,
            Target::MacOSAArch64 => Self::MacOSAArch64,
        }
    }
}

impl fmt::Display for BuildTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// The native build platform, if it is among beamc's executable targets.
pub fn host_target() -> Option<BuildTarget> {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => Some(BuildTarget::LinuxX86_64),
        ("linux", "aarch64") => Some(BuildTarget::LinuxAArch64),
        ("macos", "aarch64") => Some(BuildTarget::MacOSAArch64),
        ("openbsd", "x86_64") => Some(BuildTarget::OpenBsdX86_64),
        ("openbsd", "aarch64") => Some(BuildTarget::OpenBsdAArch64),
        _ => None,
    }
}

pub(crate) fn find_program(name: impl AsRef<OsStr>) -> Option<PathBuf> {
    use std::os::unix::fs::PermissionsExt;

    let name = name.as_ref();
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|dir| dir.join(name))
        .find(|path| {
            path.metadata()
                .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
        })
}

#[cfg(not(target_os = "openbsd"))]
pub(crate) fn current_executable() -> Option<PathBuf> {
    std::env::current_exe().ok()
}

#[cfg(target_os = "openbsd")]
pub(crate) fn current_executable() -> Option<PathBuf> {
    use std::os::unix::ffi::OsStrExt;

    // Rust 1.100's current_exe assumes KERN_PROC_ARGV returns a whole number
    // of pointers. The result also contains the argument text.
    let arg = std::env::args_os().next()?;
    let path = if arg.as_bytes().contains(&b'/') {
        PathBuf::from(arg)
    } else {
        find_program(arg)?
    };
    std::fs::canonicalize(&path)
        .or_else(|_| std::path::absolute(&path))
        .ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_names_triples_and_aliases_round_trip() {
        for target in BuildTarget::ALL {
            for name in [target.name(), target.rust_triple()]
                .into_iter()
                .chain(target.aliases().iter().copied())
            {
                assert_eq!(BuildTarget::parse(name), Some(target), "{name}");
            }
        }
        assert_eq!(BuildTarget::parse("macos-x86_64"), None);
        assert_eq!(BuildTarget::Wasm32Wasi.core_target(), None);
        assert_eq!(BuildTarget::Wasm32Unknown.core_target(), None);
        assert_eq!(
            BuildTarget::OpenBsdX86_64.core_target(),
            BuildTarget::LinuxX86_64.core_target()
        );
        assert_eq!(
            BuildTarget::OpenBsdAArch64.core_target(),
            BuildTarget::LinuxAArch64.core_target()
        );
    }
}
