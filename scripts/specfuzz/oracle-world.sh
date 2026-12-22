#!/bin/bash
# What OTP 29.1.2 answers for the cases of crates/beamc-driver/tests/oracle_world (the reference of
# oracle_world_tests.rs, `U-ORACLE-BEAMRT`): compiles the modules and the NIF libraries, runs the case
# program and each halt case on it, and compares with the committed files, or writes them (--record).
#   oracle_world*.beam, oracle_world.expected, oracle_world_halt.expected
# usage: scripts/specfuzz/oracle-world.sh OTP_ROOT [--record]     exit 1: OTP answers otherwise
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cases=$(cd "$here/../../crates/beamc-driver/tests/oracle_world" && pwd)
otp=${1:?usage: oracle-world.sh OTP_ROOT [--record]}
version=$(cat "$otp"/releases/*/OTP_VERSION | head -1)
[ "$version" = 29.1.2 ] || { echo "oracle-world: OTP 29.1.2 needed, found $version"; exit 2; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
limited() { python3 -c 'import subprocess, sys; sys.exit(subprocess.run(sys.argv[2:], stdin=subprocess.DEVNULL, timeout=int(sys.argv[1])).returncode)' "$@"; }
# +deterministic: no path of this machine in the files, and the same bytes every time
(cd "$cases" && "$otp/bin/erlc" +deterministic -o "$tmp" oracle_world.erl oracle_world_info.erl oracle_world_nif.erl)
shared=(-shared -fPIC -O2 -I"$otp/usr/include"); [ "$(uname)" != Darwin ] || shared+=(-undefined dynamic_lookup)
for module in oracle_world_nif oracle_world_other; do
  "${CC:-cc}" "${shared[@]}" -DORACLE_MODULE=$module "$cases/oracle_world_nif.c" -o "$tmp/$module.so"
done
cd "$tmp"
ORACLE_NIF_DIR=$tmp limited 300 "$otp/bin/erl" -noshell -eval 'oracle_world:main(), halt().' > out 2> err || { echo "oracle-world: the case program failed"; head -5 err; exit 1; }
[ ! -s err ] || { echo "oracle-world: unexpected output on stderr"; head -5 err; exit 1; }
# (from the first record on: a host without libsctp gets a warning of OTP's socket library first)
tr -d '\r' < out | sed -n '/^{case,/,$p' > oracle_world.expected
[ "$(tail -1 oracle_world.expected)" = "{case,end}" ] || { echo "oracle-world: the case program did not finish"; exit 1; }
# `Case Status Output`: the status as a shell gives it (128 + the signal), the lines of stdout joined with `|`
export ERL_CRASH_DUMP_SECONDS=0
for n in 1 2 3 4 5 6 7 8 9 10 11; do
  status=0; out=$(ORACLE_HALT=$n "$otp/bin/erl" -noshell -s oracle_world main < /dev/null 2> /dev/null) || status=$?
  printf '%s %s %s\n' "$n" "$status" "$(printf '%s' "$out" | tr -d '\r' | sed -n '/^before_halt/,$p' | tr '\n' '|')"
done > oracle_world_halt.expected
files="oracle_world.expected oracle_world_halt.expected oracle_world.beam oracle_world_info.beam oracle_world_nif.beam"
if [ "${2:-}" = --record ]; then
  cp $files "$cases/"; chmod 644 "$cases"/*
else
  for f in $files; do
    cmp -s "$f" "$cases/$f" || { echo "oracle-world: $f is not what OTP $version gives now"; diff "$cases/$f" "$f" | head -20; exit 1; }
  done
fi
echo "#ORACLE-WORLD otp=$version records=$(grep -c '^{case,' oracle_world.expected) halt=$(wc -l < oracle_world_halt.expected | tr -d ' ')"
