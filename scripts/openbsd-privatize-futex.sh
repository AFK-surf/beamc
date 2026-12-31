#!/usr/bin/env bash
# Isolate OpenBSD direct `futex` calls inside `libbeamrt.a` as process-private.
#
# OpenBSD 8.0's `futex(2)` (before openbsd/src@9de18de8c3) can misroute wakeups
# across processes for non-private futexes at the same virtual address, and Rust
# std's OpenBSD futex path omits FUTEX_PRIVATE_FLAG (0x80).
#
# Rewriting only `libbeamrt.a` (without `--wrap=futex`) keeps user static NIF
# calls to shared-memory `futex(2)` untouched.
#
#   openbsd-privatize-futex.sh apply <triple> <libbeamrt.a> <deps-dir>
#   openbsd-privatize-futex.sh verify <libbeamrt.a>
set -euo pipefail

STUB_NAME=beamrt_openbsd_futex_stub.o
STUB_SYM=__beamrt_openbsd_private_futex

# Prefer rustc's `llvm-tools` component, then fall back to PATH.
llvm_tool() {
    local name=$1 host candidate
    host=$(rustc -vV | awk '/^host:/ { print $2 }')
    candidate="$(rustc --print sysroot)/lib/rustlib/${host}/bin/${name}"
    if [ -x "${candidate}" ]; then
        printf '%s\n' "${candidate}"
        return 0
    fi
    if command -v "${name}" >/dev/null 2>&1; then
        command -v "${name}"
        return 0
    fi
    printf 'openbsd-privatize-futex: missing %s (install llvm-tools via rustup)\n' "${name}" >&2
    exit 1
}

verify_archive() {
    local archive=$1 nm_bin
    [ -f "${archive}" ] || {
        printf 'openbsd-privatize-futex: archive not found: %s\n' "${archive}" >&2
        exit 1
    }
    nm_bin=$(llvm_tool llvm-nm)
    python3 - "${nm_bin}" "${archive}" "${STUB_NAME}" "${STUB_SYM}" <<'PY'
import subprocess
import sys

nm_bin, archive, stub_name, stub_sym = sys.argv[1:5]
proc = subprocess.run(
    [nm_bin, "--print-file-name", archive],
    check=True,
    capture_output=True,
    text=True,
)

# `llvm-nm --print-file-name` emits lines shaped like:
#   <archive>:<member>: [addr] <type> <symbol>
# Split after the archive prefix so paths with colons still parse cleanly.
prefix = archive + ":"
stub_defs = []
stub_undef_futex = False
stub_other_undefs = []
bad_raw_futex = []
private_refs = 0

for raw in proc.stdout.splitlines():
    line = raw.strip()
    if not line:
        continue
    if line.startswith(prefix):
        rest = line[len(prefix):]
    else:
        rest = line
    if ":" not in rest:
        continue
    member, sym_part = rest.split(":", 1)
    fields = sym_part.split()
    if len(fields) == 2:
        sym_type, sym_name = fields
    elif len(fields) >= 3:
        sym_type, sym_name = fields[1], fields[2]
    else:
        continue

    if sym_name == stub_sym and sym_type in ("T", "t", "D", "d", "R", "r"):
        stub_defs.append(member)
    if member == stub_name:
        if sym_type == "U":
            if sym_name == "futex":
                stub_undef_futex = True
            else:
                stub_other_undefs.append(sym_name)
    else:
        if sym_name == "futex":
            bad_raw_futex.append((member, sym_type))
        if sym_name == stub_sym and sym_type == "U":
            private_refs += 1

errors = []
if stub_defs != [stub_name]:
    errors.append(
        f"expected exactly one definition of {stub_sym} in {stub_name}, found: {stub_defs}"
    )
if not stub_undef_futex:
    errors.append(f"{stub_name} does not reference undefined `futex`")
if stub_other_undefs:
    errors.append(f"{stub_name} has unexpected undefined symbols: {stub_other_undefs}")
if bad_raw_futex:
    errors.append(
        f"archive contains unrewritten `futex` symbols outside {stub_name}: {bad_raw_futex[:10]}"
    )
if private_refs == 0:
    errors.append(
        f"no archive member references {stub_sym}; rewrite did not catch any `futex` call"
    )

if errors:
    for err in errors:
        print(f"openbsd-privatize-futex: FAIL: {err}", file=sys.stderr)
    sys.exit(1)

print(
    f"openbsd-privatize-futex: OK ({archive}: {private_refs} member reference(s) to {stub_sym}, "
    f"0 raw `futex` outside {stub_name})"
)
PY
}

apply_archive() {
    local triple=$1 archive=$2 deps_dir=$3
    local objcopy_bin ar_bin nm_bin
    [ -f "${archive}" ] || {
        printf 'openbsd-privatize-futex: archive not found: %s\n' "${archive}" >&2
        exit 1
    }
    [ -d "${deps_dir}" ] || {
        printf 'openbsd-privatize-futex: deps directory not found: %s\n' "${deps_dir}" >&2
        exit 1
    }
    nm_bin=$(llvm_tool llvm-nm)
    if "${nm_bin}" --defined-only "${archive}" | awk '{print $NF}' | grep -Fxq "${STUB_SYM}"; then
        verify_archive "${archive}"
        return 0
    fi

    objcopy_bin=$(llvm_tool llvm-objcopy)
    ar_bin=$(llvm_tool llvm-ar)

    shopt -s nullglob
    local core_candidates=("${deps_dir}"/libcore-*.rmeta)
    if [ "${#core_candidates[@]}" -eq 0 ]; then
        core_candidates=("${deps_dir}"/libcore-*.rlib)
    fi
    if [ "${#core_candidates[@]}" -eq 0 ]; then
        printf 'openbsd-privatize-futex: missing libcore-*.rmeta or libcore-*.rlib in %s\n' "${deps_dir}" >&2
        exit 1
    fi
    local core_rlib
    core_rlib=$(ls -t "${core_candidates[@]}" | head -n 1)

    local tmpdir
    tmpdir=$(mktemp -d)
    trap 'rm -rf "${tmpdir}"' RETURN

    local stub_rs="${tmpdir}/beamrt_openbsd_futex_stub.rs"
    local stub_obj="${tmpdir}/${STUB_NAME}"
    cat > "${stub_rs}" <<'RS'
#![no_std]
use core::ffi::{c_int, c_void};

// OpenBSD <sys/futex.h>: FUTEX_PRIVATE_FLAG = 0x0080.
const FUTEX_PRIVATE_FLAG: c_int = 0x80;

unsafe extern "C" {
    fn futex(
        uaddr: *mut u32,
        op: c_int,
        val: c_int,
        timeout: *const c_void,
        uaddr2: *mut u32,
    ) -> c_int;
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn __beamrt_openbsd_private_futex(
    uaddr: *mut u32,
    op: c_int,
    val: c_int,
    timeout: *const c_void,
    uaddr2: *mut u32,
) -> c_int {
    unsafe { futex(uaddr, op | FUTEX_PRIVATE_FLAG, val, timeout, uaddr2) }
}
RS

    # Compile the stub with the same rustc & target `core` rlib (no C compiler or sysroot needed).
    rustc \
        --edition=2024 \
        --crate-name beamrt_openbsd_futex_stub \
        --crate-type=lib \
        --target "${triple}" \
        --emit=obj \
        -C opt-level=2 \
        -C panic=abort \
        -C relocation-model=pic \
        -C embed-bitcode=no \
        --extern "core=${core_rlib}" \
        -o "${stub_obj}" \
        "${stub_rs}"

    # Rewrite all `futex` references inside the archive first, then append the stub
    # so the stub itself continues to call the real libc `futex(2)`.
    "${objcopy_bin}" --redefine-sym "futex=${STUB_SYM}" "${archive}"
    "${ar_bin}" rcs "${archive}" "${stub_obj}"

    verify_archive "${archive}"
}

case "${1:-}" in
    apply)
        [ "$#" -eq 4 ] || {
            echo "usage: $0 apply <triple> <libbeamrt.a> <deps-dir>" >&2
            exit 2
        }
        apply_archive "$2" "$3" "$4"
        ;;
    verify)
        [ "$#" -eq 2 ] || {
            echo "usage: $0 verify <libbeamrt.a>" >&2
            exit 2
        }
        verify_archive "$2"
        ;;
    *)
        echo "usage: $0 apply <triple> <libbeamrt.a> <deps-dir> | verify <libbeamrt.a>" >&2
        exit 2
        ;;
esac
