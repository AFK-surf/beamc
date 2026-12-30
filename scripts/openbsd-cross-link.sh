#!/usr/bin/env bash
set -euo pipefail

: "${OPENBSD_TARGET_TRIPLE:?OPENBSD_TARGET_TRIPLE must be set}"
: "${OPENBSD_SYSROOT:?OPENBSD_SYSROOT must be set}"
: "${OPENBSD_LD_PATH:?OPENBSD_LD_PATH must be set}"

exec clang \
    --target="${OPENBSD_TARGET_TRIPLE}" \
    --sysroot="${OPENBSD_SYSROOT}" \
    --ld-path="${OPENBSD_LD_PATH}" \
    -B"${OPENBSD_SYSROOT}/usr/lib" \
    -L"${OPENBSD_SYSROOT}/usr/lib" \
    -Wl,-z,nobtcfi \
    -Wl,--no-execute-only \
    "$@"
