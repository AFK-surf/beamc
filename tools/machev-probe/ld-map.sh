#!/bin/sh
# beamc's native Linux linker (`cc`, with `-fuse-ld=lld` when ld.lld is on PATH, as
# beamc-driver/src/link.rs picks it) plus, for linkdata.py, a link map at $LITPROBE_MAP (the
# address the linker gave each input section) and a copy of beamc's object as linked at
# $LITPROBE_OBJ (the driver writes its object beside the output as <out>.beamc.o and removes it
# after the link, so $LITPROBE_OBJ must be another path).
for a in "$@"; do
  case "$a" in *.beamc.o) cp "$a" "$LITPROBE_OBJ";; esac
done
if command -v ld.lld > /dev/null 2>&1; then exec cc -fuse-ld=lld "$@" "-Wl,-Map=$LITPROBE_MAP"; fi
exec cc "$@" "-Wl,-Map=$LITPROBE_MAP"
