set -u
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR=$PWD/target
OTP=$HOME/.cache/shelf/otp-29.1.2/erlang
(cd relocprobe && cargo build --release -q 2>&1 | tail -5)
target/release/relocprobe --time-lift $OTP/lib/*/ebin/*.beam 2>&1 | tail -6
