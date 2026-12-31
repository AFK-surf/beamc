#!/bin/bash
# Every transfer of control between compiled code and beamrt in whole runs of hello88 (production build, OTP's boot),
# xuser (whose I/O server enters compiled code from stdio::user_entry) and xspawn (a process for every arity 0..255),
# against the registered ones: crossing.py.
# qemu-user runs the program with the plugin crossing.c; distributions build qemu without plugins, so
# this builds it once into $QEMU_PLUGIN_DIR (default target/qemu-plugin; about a minute; needs ninja, glib's headers, python3-venv).
# usage: tools/machev-probe/crossing.sh   (from the repository root, after run.sh --build-only; Linux on x86-64 or AArch64; needs erl, nm, readelf)
# exit: 0 all registered, 4 one is not (a gate failure, as xrun.sh), 2 not measured
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}/crossing
rt=${MACHEV_RUNTIME_TARGET_DIR:-$target/machev-rt}/runtime/libbeamrt.a
qemu=${QEMU_PLUGIN_DIR:-$target/qemu-plugin}
version=9.2.0 sum=f859f0bc65e1f533d040bbe8c92bcfecee5af2c921a6687c652fb44d089bd894
arch=$(uname -m)
die() { echo "crossing.sh: $*"; exit 2; }
case "$(uname -s) $arch" in "Linux x86_64" | "Linux aarch64") ;; *) die "the host is $(uname -sm)";; esac
python3 "$here/test_crossing.py" || die "the judge's negative control failed"
rm -rf "$out" && mkdir -p "$out/wd" "$out/cc" || die "no $out"
if [ "$("$qemu/qemu-$arch" --version 2> /dev/null | sed -n 's/^qemu-[a-z0-9_]* version \([0-9.]*\).*/\1/p')" != $version ]; then
  src=$(mktemp -d) && trap 'rm -rf "$src"' EXIT && start=$SECONDS
  curl -fsSL --retry 3 --max-time 300 -o "$src/q.tar.xz" https://download.qemu.org/qemu-$version.tar.xz || die "qemu's sources did not come"
  echo "$sum  $src/q.tar.xz" | sha256sum -c --quiet || die "qemu's sources are not the ones expected"
  tar xJf "$src/q.tar.xz" -C "$src" && cd "$src/qemu-$version" || die "tar"
  ./configure --target-list=$arch-linux-user --enable-plugins --disable-docs --disable-tools --disable-system > "$out/qemu.log" 2>&1 &&
    ninja -C build qemu-$arch >> "$out/qemu.log" 2>&1 || { tail -20 "$out/qemu.log"; die "qemu did not build"; }
  mkdir -p "$qemu" && cp build/qemu-$arch include/qemu/qemu-plugin.h "$qemu/" || die "no $qemu"
  cd "$root" && echo "qemu $version built in $((SECONDS - start)) s"
fi
cc -shared -fPIC -O2 -Wall -Werror -I"$qemu" "$here/crossing.c" -o "$out/crossing.so" $(pkg-config --cflags --libs glib-2.0) || die "the plugin did not build"
otp=$(erl -noshell -eval 'io:format("~nOTPROOT=~s~n", [code:root_dir()]), halt().' | tr -d '\r' | sed -n 's/^OTPROOT=//p')
[ -d "$otp/lib" ] || die "no OTP root ($otp)"
python3 "$here/xspawn.py" "$out/wd" && erlc -o "$out/wd" "$root/scripts/headline/programs/hello.erl" "$here/xuser.erl" "$out/wd/xspawn.erl" || die "erlc"
hello88=()
while read -r m; do
  case "$m" in ''|'#'*) continue;; esac
  if [ "$m" = hello ]; then hello88+=("$out/wd/hello.beam"); else f=("$otp"/lib/*/ebin/"$m".beam); hello88+=("${f[0]}"); fi
done < "$root/scripts/headline/hello88.txt"
ln -sf "$here/ld-map.sh" "$out/cc/cc"
status=0
measure() { # name, beamc's arguments...
  local n=$1 plugin rc=0; shift
  PATH="$out/cc:$PATH" LITPROBE_MAP="$out/$n.map" LITPROBE_OBJ="$out/$n-linked.o" "$target/release/beamc" --target $arch-linux --emit exe \
    --keep-symbols --runtime "$rt" -o "$out/$n.exe" "$@" > "$out/$n.build" 2>&1 || { tail -5 "$out/$n.build"; die "$n did not build"; }
  local image=(--exe "$out/$n.exe" --map "$out/$n.map" --obj "$out/$n-linked.o")
  plugin=$(python3 "$here/crossing.py" "${image[@]}") || die "$n: $plugin"
  (cd "$out/wd" && timeout 60 "$out/$n.exe") > "$out/$n.native" 2>&1 || die "$n fails outside qemu"
  (cd "$out/wd" && timeout 300 "$qemu/qemu-$arch" -plugin "$out/crossing.so,$plugin,out=$out/$n.crossings" "$out/$n.exe") > "$out/$n.out" 2>&1 ||
    { tail -5 "$out/$n.out"; die "$n fails under qemu"; }
  cmp "$out/$n.native" "$out/$n.out" || { diff -u "$out/$n.native" "$out/$n.out" || true; die "$n prints something else under qemu"; }
  echo "# $n"
  python3 "$here/crossing.py" "${image[@]}" --record "$out/$n.crossings" || rc=$?
  case "$rc" in 0) ;; 3) status=4;; *) exit 2;; esac
}
# prim_socket:on_load/1 spawns socket_registry:start/0 before kernel:start/2; add this one module (leaving frozen hello88.txt untouched) to avoid <0.3.0> undef and logger_simple_h stdout avalanche races.
socket_registry=("$otp"/lib/*/ebin/socket_registry.beam)
measure hello88 --entry init:boot/1 --keep-boot "$otp/bin/start.boot" --keep-module hello --boot-arg -noshell --boot-arg -s \
  --boot-arg hello --boot-arg main --boot-arg -s --boot-arg init --boot-arg stop "${hello88[@]}" "${socket_registry[0]}"
measure xuser --entry xuser:main/0 "$out/wd/xuser.beam"
measure xspawn --entry xspawn:main/0 "$out/wd/xspawn.beam"
[ "$status" -eq 0 ] || echo "::error title=crossing check::control went between compiled code and beamrt at a place that is not registered, listed above"
exit "$status"
