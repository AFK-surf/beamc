#!/bin/sh
# Installed as `cc` first on PATH for one beamc build (xrun.sh): beamc's native Linux link runs
# `cc` with the arguments beamc-driver/src/link.rs chooses (`-fuse-ld=lld` when ld.lld is on PATH,
# and the rest), which this passes through to the real `cc` unchanged, adding only a link map at
# $LITPROBE_MAP (the address the linker gave each input section) and a copy of beamc's object as
# linked at $LITPROBE_OBJ (the driver writes its object beside the output as <out>.beamc.o and
# removes it after the link, so $LITPROBE_OBJ must be another path). For linkdata.py.
# a second entry means the PATH filter below missed this directory: stop instead of looping
[ -z "${LITPROBE_IN_WRAPPER:-}" ] || { echo "ld-map.sh: re-entered (PATH still names the wrapper)" >&2; exit 2; }
export LITPROBE_IN_WRAPPER=1
for a in "$@"; do
  case "$a" in *.beamc.o) cp "$a" "$LITPROBE_OBJ";; esac
done
self=$(cd "$(dirname "$0")" && pwd)
PATH=$(printf '%s' "$PATH" | tr ':' '\n' | grep -vxF "$self" | paste -sd: -)
exec cc "$@" "-Wl,-Map=$LITPROBE_MAP"
