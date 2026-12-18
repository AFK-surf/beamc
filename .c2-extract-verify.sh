set -u
. ~/beamc-cache/tools/env.sh
C=~/.cache/shelf/aeneas-2026.11.30-b434e6e
mkdir -p proofs/.deps/bin proofs/.deps/aeneas
cp -R $C/charon $C/charon-driver $C/aeneas $C/libs proofs/.deps/bin/
cp $C/rust-toolchain proofs/.deps/
cp -R $C/backends/lean/. proofs/.deps/aeneas/
echo "== probe"; python3 scripts/aeneas-probe.py crate::encode::verify::objlits::verify_object_literals crate::encode::verify::objlits::snapshot > probe.log 2>&1; echo PROBE=$?; tail -15 probe.log
echo "== extract"; bash ~/beamc-cache/bin/beamc-gate.sh extract --prio 2 --who C2 --what "LIT-SYMS-POST-GLUE verify slice" -- bash -c 'cd proofs && bash scripts/extract.sh --slice verify' > extract.log 2>&1; echo EXTRACT=$?; grep -v "waiting" extract.log | tail -15
git status --short proofs | head
