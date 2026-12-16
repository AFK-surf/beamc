set -e
export PATH="$HOME/.cargo/bin:$PATH"
[ -d proofs/.deps/bin ] || { mkdir -p proofs/.deps; cp -c -R ../beamc-522eb9-s33/proofs/.deps/bin ../beamc-522eb9-s33/proofs/.deps/rust-toolchain proofs/.deps/; }
rm -rf .git; git init -q; T=$(mktemp); cp crates/beamc-core/src/ssa/program.rs $T; cp base_program.rs crates/beamc-core/src/ssa/program.rs
git add -A >/dev/null 2>&1; git -c user.email=x@x -c user.name=x commit -qm base; git tag probebase
cp $T crates/beamc-core/src/ssa/program.rs
python3 scripts/aeneas-probe.py --base probebase 2>&1 | tail -40
rm -rf .git
