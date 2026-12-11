# Mutation test of the differential (run inside proofs/): each mutation of scripts/specfuzz/mutate.py
# alone (M00_base = none), proofs it breaks replaced by sorry, then the SpecFuzz corpus and the
# module-level stream are run; outputs in .lake/mut/<name>/. Compare them with M00_base.
set -u
FILES="BeamcProofs/Spec/FullPrim.lean BeamcProofs/Spec/FullMachine.lean BeamcProofs/Sim/BeamToSsa/LiftSsaExt.lean"
# The backup is taken from a clean checkout at every start, and restored on any exit, so an
# interrupted run never leaves a mutated spec (with sorry) in the tree.
# Proof repairs (`mutate.py repair`) may touch any file under BeamcProofs/, so all of it must be clean.
git diff --quiet -- BeamcProofs || { echo "refusing: BeamcProofs/ differs from HEAD (an earlier run was interrupted?)"; exit 1; }
rm -rf .lake/mut/orig .lake/mut/orig2; mkdir -p .lake/mut/orig
for f in $FILES; do cp "$f" ".lake/mut/orig/$(basename $f)"; done
restore() { for f in $FILES; do cp ".lake/mut/orig/$(basename $f)" "$f"; done; python3 ../scripts/specfuzz/mutate.py restore2; }
trap restore EXIT; trap "exit 130" INT TERM HUP
for m in "$@"; do
  restore
  out=.lake/mut/$m; mkdir -p $out
  [ "$m" = M00_base ] || python3 ../scripts/specfuzz/mutate.py apply $m || { echo "$m apply-failed"; continue; }
  t0=$(date +%s)
  lake build BeamcProofs.Spec.FullPrim BeamcProofs.DiffFuzz.BeamRunner > $out/build.txt 2>&1; rc=$?
  n=0
  while [ $rc != 0 ] && [ $n -lt 6 ] && python3 ../scripts/specfuzz/mutate.py repair $out/build.txt >> $out/repair.txt; do
    n=$((n+1)); lake build BeamcProofs.Spec.FullPrim BeamcProofs.DiffFuzz.BeamRunner > $out/build.txt 2>&1; rc=$?
  done
  echo "$m repairs=$n $(grep -c sorried $out/repair.txt 2>/dev/null)"
  echo "$m build rc=$rc $(( $(date +%s) - t0 ))s"; [ $rc = 0 ] || { grep -m3 -A3 'error' $out/build.txt; continue; }
  lake env lean --run SpecFuzz/Main.lean SpecFuzz/corpus/cases.txt > $out/spec.txt 2>&1
  SF_BIF_ANSWERS=SpecFuzz/corpus/bif_answers.txt lake env lean --run DiffFuzzMain/BeamRunner.lean < ${DECODED:?decoded stream from diff_beam.py --dump-decoded} > $out/lean.txt 2>&1
  echo "$m done $(( $(date +%s) - t0 ))s"
done
restore; trap - EXIT
git diff --quiet -- BeamcProofs || { echo "restore left BeamcProofs/ differing from HEAD"; exit 1; }
lake build BeamcProofs.Spec.FullPrim BeamcProofs.DiffFuzz.BeamRunner > .lake/mut/restore-build.txt 2>&1; echo "restore build rc=$?"
