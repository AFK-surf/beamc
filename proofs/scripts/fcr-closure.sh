set -e
python3 proofs/scripts/closure2.py write .
(cd proofs && lake env lean FcrClosure.lean > ../closure.out 2>&1) || true
python3 proofs/scripts/closure2.py hash . closure.out closure.json
echo "== CLOSURE lines =="; grep '^CLOSURE ' closure.out
echo "== closure.json =="; cat closure.json
