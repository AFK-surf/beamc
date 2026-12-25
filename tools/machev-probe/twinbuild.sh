# Sourced by twin.sh and cutrt.sh, which set `here`, `root`, `target`, `out` and `die`. It builds the runtime ($rt) and two
# certified drivers, $out/beamc-cert and $out/beamc-twin: one tree, one baked runtime and clang, only the baked ld.lld is another
# (twin.sh's head says why). A link of beamc-twin leaves in $out/cap: program.o, twin.map, symfile, lld-argv.txt.
clang=$(command -v clang) || die "no clang"
lld=$(command -v ld.lld) || die "no ld.lld"
sha() { sha256sum "$(readlink -f "$1")" | cut -d' ' -f1; }
cat > "$out/twin-ld.lld" <<EOF
#!/bin/sh
# twin.sh's ld.lld (a certified link runs it with an empty environment: paths are fixed here)
printf '%s\n' "\$@" > "$out/cap/lld-argv.txt"
for a in "\$@"; do case "\$a" in */program.o) cp "\$a" "$out/cap/program.o";; esac; done
"$lld" "\$@" "-Map=$out/cap/twin.map" || exit \$?
prev=; for a in "\$@"; do shift; [ "\$prev" = -o ] && a="$out/cap/symfile"; prev=\$a; [ "\$a" = --strip-all ] || set -- "\$@" "\$a"; done
exec "$lld" "\$@"
EOF
chmod +x "$out/twin-ld.lld"
(cd "$root" && cargo build --profile runtime -q -p beamrt-static) || die "runtime build failed"
rt=$target/runtime/libbeamrt.a
build() { # baked ld.lld, copy to
  (cd "$root" && BEAMC_CERTIFIED_RUNTIME_SHA256=$(sha "$rt") BEAMC_CERTIFIED_CLANG=$clang \
    BEAMC_CERTIFIED_CLANG_SHA256=$(sha "$clang") BEAMC_CERTIFIED_LLD=$1 BEAMC_CERTIFIED_LLD_SHA256=$(sha "$1") \
    cargo build --release -q -p beamc-driver --bin beamc) || die "beamc build failed"
  cp "$target/release/beamc" "$2"
}
build "$lld" "$out/beamc-cert"
build "$out/twin-ld.lld" "$out/beamc-twin"
