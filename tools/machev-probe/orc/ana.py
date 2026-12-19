"""ana.py orc.jsonl hello88.exe repo hello88.txt outdir  -> R1 cases file for erl, R2/R3/A1/F summaries."""
import json, os, re, struct, subprocess, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from atoms_lib import atom_names
orc, exe, repo, h88, out = sys.argv[1:6]
os.makedirs(out, exist_ok=True)
atoms = atom_names(exe)
src = open(os.path.join(repo, "crates/beamc-core/src/abi_names/direct_bif.rs")).read()
dbif = {int(m.group(1)): (m.group(2), m.group(3), int(m.group(4))) for m in re.finditer(r'(\d+) => "([^"]+)", "([^"]+)", (\d+);', src)}
def aname(i):
    return atoms[i] if i < len(atoms) else None
def q(a):
    return "'" + a.replace("\\", "\\\\").replace("'", "\\'") + "'"
def erl(t):
    """Erlang term text; placeholders for opaque kinds become values of the same type in erl."""
    k = t[0] if isinstance(t, list) else None
    if isinstance(t, dict):
        return "'$trunc'"
    if k == "int": return str(t[1])
    if k == "atom":
        n = aname(t[1]); return q(n) if n is not None else "'$atom_%d'" % t[1]
    if k == "nil": return "[]"
    if k == "cons":
        # flatten proper/improper list iteratively
        items, cur = [], t
        while isinstance(cur, list) and cur and cur[0] == "cons":
            items.append(erl(cur[1])); cur = cur[2]
        tail = "" if cur == ["nil"] else "|" + erl(cur)
        return "[" + ",".join(items) + tail + "]"
    if k == "tuple": return "{" + ",".join(erl(e) for e in t[1]) + "}"
    if k == "float": return "'$float'(%d)" % t[1]
    if k == "bin": return "<<16#%s:%d>>" % (t[2] or "0", t[1]) if t[2] and t[1] <= 512 else "'$bin'(%d)" % t[1]
    if k == "bin?": return "'$bin'(8)"
    if k == "map": return "#{" + ",".join("%s=>%s" % (erl(a), erl(b)) for a, b in zip(t[1], t[2])) + "}"
    if k == "hamt": return "'$hamt'()"
    if k == "pid": return "'$pid'()"
    if k == "port": return "'$port'()"
    if k == "ref": return "'$ref'()"
    if k == "fun": return "'$fun'(%d)" % ((t[1] or {}).get("arity", 0))
    if k == "export": return "'$fun'(%d)" % ((t[3] >> 4) if t[3] and t[3] & 0xF == 0xF else 0)
    return "'$bad'"
def bad_nodes(t, acc):
    """R2 / R3 / R4 violations inside a decoded value."""
    work = [t]
    while work:
        x = work.pop()
        if not isinstance(x, list) or not x:
            if isinstance(x, dict): acc["trunc"] += 1
            continue
        k = x[0]
        if k in ("raw", "hdr", "imm", "unreadable"): acc["R3:" + k] += 1
        elif k == "fun":
            fe = x[1]
            if fe is None: acc["R2:fun-no-entry"] += 1
            elif not fe["code"]: acc["R2:fun-code0(remote/legacy)"] += 1
            elif not (fe["code_sym"] or "").startswith("beamx"): acc["R2:fun-code-not-xentry"] += 1
            work += x[2]
        elif k == "float":
            acc["floats"] += 1
            if x[1] is None: acc["R4:float-unreadable"] += 1
            elif (x[1] >> 52) & 0x7FF == 0x7FF: acc["R4:float-nonfinite"] += 1
        elif k == "cons": work += [x[1], x[2]]
        elif k == "tuple": work += x[1]
        elif k == "map": work += x[1] + x[2]
mfa_of = {}
cases = open(os.path.join(out, "r1-cases.txt"), "w")
r23 = collections.Counter(); r23_by = collections.defaultdict(collections.Counter)
nB = nM = nN = 0; nifc = collections.Counter(); nifblock = 0; niferr = 0; waits = collections.Counter(); funs = collections.Counter(); errs = 0
INF = None
for ln in open(orc):
    r = json.loads(ln)
    if r["t"] == "B":
        nB += 1
        if r["k"] == "D":
            m, f, a = dbif.get(r["key"], ("?", "?", -1)); args = r["args"][:a] if a >= 0 else r["args"]
        else:
            v = r["key"]; m, f, a = aname(v & 0xFFFF), aname((v >> 16) & 0xFFFF), (v >> 32) & 0xFFFF; args = r["args"]
        mfa = "%s:%s/%d" % (m, f, a)
        acc = collections.Counter(); bad_nodes(r["res"], acc)
        for k, n in acc.items(): r23[k] += n; r23_by[mfa][k] += n
        if m and f and m != "?":
            cases.write("{%s,%s,[%s],%s}.\n" % (q(m), q(f), ",".join(erl(x) for x in args), erl(r["res"])))
    elif r["t"] == "N":
        nN += 1
        m, f, a = aname(r["m"]), aname(r["f"]), r["a"]
        mfa = "nif %s:%s/%d%s" % (m, f, a, " (after BLOCK)" if r.get("via") == "step_nif" else "")
        acc = collections.Counter(); bad_nodes(r["res"], acc)
        for k, n in acc.items(): r23[k] += n; r23_by[mfa][k] += n
        nifc[mfa] += 1
        if m and f:
            cases.write("{%s,%s,[%s],%s}.\n" % (q(m), q(f), ",".join(erl(x) for x in r["args"]), erl(r["res"])))
    elif r["t"] == "NB":
        nifblock += 1
    elif r["t"] == "NE":
        niferr += 1
    elif r["t"] == "M":
        nM += 1; acc = collections.Counter(); bad_nodes(r["msg"], acc)
        for k, n in acc.items(): r23[k] += n; r23_by["<message>"][k] += n
    elif r["t"] == "W":
        to = r["timeout"]; inf = to == 0x13 or (to & 0x3F == 0x0B and aname(to >> 6) == "infinity")
        waits[("infinite" if inf else "finite", "timeout-branch" if r["ret"] == 1 else ("block" if r["ret"] not in (0, 1) else "message"))] += 1
    elif r["t"] == "F":
        fv = r["fun"]
        if fv and fv[0] == "export":
            mm, ff, aa = fv[1], fv[2], fv[3]
            name = "%s:%s/%s" % (aname(mm >> 6) if mm & 0x3F == 0x0B else "?", aname(ff >> 6) if ff & 0x3F == 0x0B else "?", aa >> 4 if aa & 0xF == 0xF else "?")
            funs[name] += 1
    else:
        errs += 1
cases.close()
json.dump({"nif_error_returns": niferr, "nif_block_returns": nifblock, "nif_returns": nN, "nif_by_mfa": nifc, "builtin_returns": nB, "messages": nM, "r23": r23, "r23_by_mfa": r23_by, "waits": {"%s/%s" % k: n for k, n in waits.items()},
           "export_funs": funs, "probe_errors": errs}, open(os.path.join(out, "summary.json"), "w"), indent=1)
print(json.dumps({"nif_error_returns": niferr, "nif_block_returns": nifblock, "nif_returns": nN, "nif_by_mfa": nifc, "builtin_returns": nB, "messages": nM, "r23": r23, "waits": {"%s/%s" % k: n for k, n in waits.items()}, "export_funs": funs, "errors": errs}, indent=1))
