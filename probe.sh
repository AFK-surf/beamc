set -u
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR=$PWD/target
OTP=$HOME/.cache/shelf/otp-29.1.2/erlang
ls -d $OTP/lib >/dev/null || { echo NO_OTP; exit 3; }
H=$(mktemp -d)
for f in scripts/headline/programs/*.erl; do $OTP/bin/erlc -o $H $f 2>&1 | tail -2; done
ls $H
(cd relocprobe && cargo build --release -q 2>&1 | tail -5)
target/release/relocprobe $OTP/lib/*/ebin/*.beam tests/fixtures/f0/f0.beam crates/beamc-core/tests/fixtures/*.beam $H/*.beam 2>&1 | grep -v "^ACC .*erts\|^ACC [a-z_]*.beam" | tail -20
target/release/relocprobe $H/*.beam tests/fixtures/f0/f0.beam 2>&1 | tail -8
X=$(mktemp -d)
for f in xprobe/*.erl; do $OTP/bin/erlc -o $X $f 2>&1 | tail -1; done
target/release/relocprobe --together $X/xm1.beam $X/xm2.beam
target/release/relocprobe --together crates/beamc-core/tests/fixtures/xa.beam crates/beamc-core/tests/fixtures/xb.beam
