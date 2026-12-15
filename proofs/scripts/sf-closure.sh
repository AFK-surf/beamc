#!/usr/bin/env bash
# SF closure export (temporary branch, not for merge): the headline proved.py closure, one line per constant.
set -u
PY=$(ls -d $HOME/.local/share/uv/python/cpython-3.12*/bin/python3 2>/dev/null | tail -1); [ -n "$PY" ] || PY=python3
T=$(mktemp -d)
sed "s|^EXTRA\[\"closure_sha256\"\] = |open(\"$T/closure-lines.txt\",\"w\").write(\"\\\\n\".join(closure)+\"\\\\n\")\nEXTRA[\"closure_sha256\"] = |" scripts/headline/proved.py > $T/proved_k.py
grep -q closure-lines $T/proved_k.py || { echo "SF-CLOSURE: patch point not found"; exit 2; }
HEADLINE_PROOFS=1 "$PY" $T/proved_k.py "$PWD" $T/proved.json > $T/proved.out 2>&1; echo "SF-CLOSURE proved rc=$?"
tail -5 $T/proved.out
"$PY" -c "
import json;d=json.load(open('$T/proved.json'));print('SF-CLOSURE checked',d['checked'],d['reason'][:200],'closure',d.get('closure_sha256','')[:16],len(d.get('closure',[])))"
echo "=== SF-CLOSURE-BEGIN $(git rev-parse HEAD) $(wc -l < $T/closure-lines.txt)"
cat $T/closure-lines.txt
echo "=== SF-CLOSURE-END"
