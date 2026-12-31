# Cross-compiling beamc programs

A beamc executable can emit relocatable objects or link standalone programs for
all five targets. The compiler accepts every target on every supported host.
Object emission needs only beamc and the BEAM inputs. Executable linking also
needs the target's `libbeamrt.a`, system libraries, and linker.

| Target | Rust triple | Other spellings |
| --- | --- | --- |
| `linux-x86_64` | `x86_64-unknown-linux-gnu` | `linux-amd64`, `x86_64-linux` |
| `linux-aarch64` | `aarch64-unknown-linux-gnu` | `linux-arm64`, `aarch64-linux` |
| `macos-aarch64` | `aarch64-apple-darwin` | `macos-arm64`, `arm64-macos`, `aarch64-macos` |
| `openbsd-x86_64` | `x86_64-unknown-openbsd` | `openbsd-amd64`, `x86_64-openbsd`, `amd64-openbsd` |
| `openbsd-aarch64` | `aarch64-unknown-openbsd` | `openbsd-arm64`, `aarch64-openbsd`, `arm64-openbsd` |

The default target is the native platform on a supported host. OpenBSD uses the
same ELF relocatable format and compiler pipeline as Linux on the matching CPU.
The target OS determines the startup code, libraries, and dynamic loader at
link time. Standalone programs include beamrt and use the target OS's system
libraries.

## Build runtime archives

From the repository root, use Rust and its matching standard-library sources.
Install only the Rust targets needed for this build.

```sh
rustup target add aarch64-unknown-linux-gnu aarch64-apple-darwin
rustup component add rust-src
scripts/build-cross-runtime.sh linux-aarch64 macos-aarch64 openbsd-aarch64
cargo build --release --bin beamc
```

Pass canonical target names to the script. With no arguments it builds all five
archives. The archives are under `target/<rust-triple>/runtime/libbeamrt.a` or
the corresponding path under `CARGO_TARGET_DIR`: the Cargo profile `runtime` is
`release` with `panic = "abort"`, the panic strategy of the runtime on every
target. For Tier 3 OpenBSD, the script also builds Rust's standard library. The
cross-build of the archive requires `rust-src`; the final link uses the target's
system libraries.

For example, given `hello.beam` with an exported `hello:main/0`, build an
OpenBSD arm64 program on Linux as follows.

```sh
target/release/beamc --target openbsd-arm64 --emit exe \
  --sysroot /opt/sysroots/openbsd-arm64 --entry hello:main \
  -o hello hello.beam
```

Use `--emit obj` to retain the target relocatable object for a separate linker.

## Runtime, sysroot, and linker selection

For environment variables with a target suffix, capitalize the canonical
target name and replace hyphens with underscores. For example,
`openbsd-aarch64` uses `BEAMRT_LIB_OPENBSD_AARCH64`,
`BEAMC_SYSROOT_OPENBSD_AARCH64`, and `BEAMC_LINKER_OPENBSD_AARCH64`.

beamc searches for the runtime archive in this order.

1. `--runtime PATH`, then `BEAMRT_LIB_<TARGET>`, then `BEAMRT_LIB`.
2. `--runtime-dir DIR`, searching `DIR/<target>/libbeamrt.a`.
3. `../lib/beamc/<target>/libbeamrt.a` relative to the compiler's directory.
4. `target/<rust-triple>/runtime/libbeamrt.a`, followed by `debug`.
   `CARGO_TARGET_DIR` overrides the `target` directory. A `release` archive is
   not searched: it unwinds.
5. The Cargo `runtime` and `debug` archives without a triple, for native
   builds only.

For the sysroot, specify `--sysroot DIR`, `BEAMC_SYSROOT_<TARGET>`, or
`BEAMC_SYSROOT`, in that order. Native macOS can discover its SDK using
`xcrun --show-sdk-path`. Cross-links require a target sysroot.

| Destination | Linker and sysroot |
| --- | --- |
| Linux | Clang plus `ld.lld`, or `zig cc` for GNU Linux. Use a glibc sysroot with the target startup objects, libraries, and compiler support files. |
| macOS arm64 | `ld64.lld` with an Apple macOS SDK on a foreign host. The link includes a macOS deployment version and an ad-hoc signature. |
| OpenBSD | OpenBSD's `ld.lld` or LLVM LLD 23+ on a foreign host. Extract `usr/lib` from the matching architecture and release's verified OpenBSD base and comp sets. Include `crt0.o`, `crtbegin.o`, `crtend.o`, `libcompiler_rt.a`, and the versioned `libc`, `libm`, `libpthread`, and `libc++abi` DSOs. |

The native default is `cc`; on a Linux host with `ld.lld` on `PATH` it is
`cc -fuse-ld=lld` (several times faster than GNU ld on the runtime archive).
Override the linker with `--linker PATH`, `BEAMC_LINKER_<TARGET>`, or
`BEAMC_CC`, in that order. An explicit wrapper should accept C compiler driver
arguments and configure the selected target.
A runtime dynamically loading a native NIF needs a shared library for the same
OS and architecture as the executable. The linker exports the `enif_*` API
for these libraries. `--pack-relative-relocs` (DT_RELR) is available for Linux
targets; it is the default for native links through `ld.lld` on a host with
glibc 2.36 or newer, and `--no-pack-relative-relocs` turns it off for
executables that must load on an older glibc.

OpenBSD charges writable anonymous stack reservations to `RLIMIT_DATA`.
Compiled processes reserve 1 MiB each and the standalone init process
reserves 64 MiB. Slabs containing more than one stack are limited to 16 MiB.

OpenBSD executables use `-z nobtcfi` to emit `PT_OPENBSD_NOBTCFI`. This
disables branch-target enforcement for the generated process and preserves
W^X. Enabling hardware BTI on arm64 or IBT on amd64 requires the encoder to
emit landing instructions at indirect branch targets. Older generic LLD
releases such as 19 ignore the flag. Use a supported linker, such as the
`ld.lld` shipped with Rust 1.100, via `--linker` or `PATH`.

Because generated `.text` embeds inline PC-relative jump and lookup tables
(`Dense`, `BSearch`, and `Value` switch tables), OpenBSD executables must also
be linked with `--no-execute-only` (or `-Wl,--no-execute-only` when invoking a
compiler driver) alongside `-z nobtcfi` so `.text` pages remain readable under
OpenBSD's default execute-only policy. `beamc --emit exe` and
`scripts/openbsd-cross-link.sh` pass this automatically; manual links of
`--emit obj` outputs on or for OpenBSD must include it as well.

## Verify on the target

The smoke suite compares arithmetic, exceptions, process messaging, GC, TCP
readiness, file I/O, a dynamic NIF, and CLBG fannkuchredux with OTP 29 output.

```sh
tests/cross-compilation-smoke.sh prepare /tmp/beamc-smoke-input
BEAMC=target/release/beamc tests/cross-compilation-smoke.sh build \
  /tmp/beamc-smoke-input /tmp/beamc-smoke-output \
  --target openbsd-aarch64 --sysroot /opt/sysroots/openbsd-arm64
```

Copy both directories and the smoke script into an OpenBSD arm64 host or VM,
then run the verification command.

```sh
sh cross-compilation-smoke.sh verify beamc-smoke-input beamc-smoke-output openbsd
```

The verification step builds the dynamic NIF with the target's C compiler and
runs the linked programs. It also accepts an optional runner and runner
arguments after the OS name. When using a runner from another architecture,
set `CC` to the target's C cross-compiler for the NIF.
