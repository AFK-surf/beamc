set -u
cd "$(dirname "$0")/.."
export PATH="$PWD/.sfx/bin:$HOME/.cargo/bin:$HOME/.cache/shelf/otp-29.1.2/erlang/bin:$PATH"
O=$HOME/.cache/shelf/otp-29.1.2/erlang; out=$PWD/.sfx/outf; mkdir -p $out
erlc -o $out .sfx/sffloat.erl
stdlib=$(ls $O/lib/stdlib-*/ebin/*.beam $O/lib/kernel-*/ebin/*.beam)
target/release/beamc --target x86_64-linux --emit exe --keep-symbols --tree-shake --entry sffloat:main/0 --runtime target/runtime/libbeamrt.a --cache-dir $out/cas -o $out/f.exe $out/sffloat.beam $stdlib > $out/build.log 2>&1; echo "build rc=$?"; tail -2 $out/build.log
(cd $out && ./f.exe; echo "run rc=$?")
(cd $out && ORC_OUT=$out/orc.jsonl timeout 900 gdb -q -batch -x ../orc.py --args ./f.exe > $out/gdb.log 2>&1); grep -E "ORC EXIT|NOLOC|BPFAIL|SYM" $out/gdb.log
python3 .sfx/fa/ana.py $out/orc.jsonl $out/f.exe . scripts/headline/hello88.txt $out > $out/ana.txt; python3 -c "
import json;d=json.load(open('$out/summary.json'));print({k:d.get(k) for k in ('builtin_returns','nif_returns','messages','r23','probe_errors')})"
python3 - $out/orc.jsonl <<'P'
import json,sys
for l in open(sys.argv[1]):
    r=json.loads(l)
    s=json.dumps(r)
    if '"float"' in s and r["t"] in ("B","M","N"): print(r["t"], r.get("key"), s[:300])
P
echo "binary_to_term returned:"; grep -c "binary_to_term" $out/r1-cases.txt; grep "binary_to_term" $out/r1-cases.txt | head
