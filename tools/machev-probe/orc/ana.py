"""ana.py orc.jsonl hello88.exe repo hello88.txt outdir [no-return MFAs]  -> R1 cases file for erl, R2/R3/A1/F summaries.
Every returned builtin / NIF result becomes a case of r1-cases.txt or is counted in `undecided`
(by reason): a direct id with no row, a name not in the image's atom table, an argument or a
result that could not be read, a dispatch that returned neither a builtin's answer nor a function
entry of the image, a call whose return was not seen and that is not one of the comma-separated
no-return MFAs (`m:f/a`, each once: halt/2, a call its process is killed in). An argument too large to decode is the type `any` (`widened`,
counted: the return type is then the one for any such argument, never narrower). exit 2 when
anything is undecided, the probe recorded an error or did not reach its end, or no builtin
returned (never an empty green). exit 4, whatever else it found, when a builtin's or NIF's result
or argument or a message holds a float that is not finite (R-RT-FLOAT-FINITE); a float it cannot read,
a message over the node limit and one with any node it cannot read are undecided. Not looked at for floats:
what a builtin raised, the arguments of a call that raised or did not return, an argument too large to decode."""
import json, os, re, struct, subprocess, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from atoms_lib import atom_names
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)   # sfrows' bignums reach the 65535-limb limit
orc, exe, repo, h88, out = sys.argv[1:6]
noret = collections.Counter(x for x in (sys.argv[6] if len(sys.argv) > 6 else "").split(",") if x)
os.makedirs(out, exist_ok=True)
atoms = json.load(open(exe)) if exe.endswith(".json") else atom_names(exe)   # (.json: test_calltypes.py)
src = open(os.path.join(repo, "crates/beamc-core/src/abi_names/direct_bif.rs")).read()
dbif = {int(m.group(1)): (m.group(2), m.group(3), int(m.group(4))) for m in re.finditer(r'(\d+) => "([^"]+)", "([^"]+)", (\d+);', src)}
def aname(i):
    return atoms[i] if i < len(atoms) else None
def q(a):
    return "'" + a.replace("\\", "\\\\").replace("'", "\\'") + "'"
def erl(t):
    """Erlang term text; placeholders for opaque kinds become values of the same type in erl."""
    k = t[0] if isinstance(t, list) else None
    if k == "int": return str(t[1]) if abs(t[1]) < 1 << 64 else "%s16#%x" % ("-" if t[1] < 0 else "", abs(t[1]))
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
    if k == "bin": return "<<16#%s:%d>>" % (t[2], t[1]) if t[2] is not None else "'$bin'(%d)" % t[1]
    if k == "map": return "#{" + ",".join("%s=>%s" % (erl(a), erl(b)) for a, b in zip(t[1], t[2])) + "}"
    if k == "pid": return "'$pid'()"
    if k == "port": return "'$port'()"
    if k == "ref": return "'$ref'()"
    if k == "fun" and t[1] is not None: return "'$fun'(%d)" % t[1]["arity"]
    if k == "export" and t[3] is not None and t[3] & 0xF == 0xF: return "'$fun'(%d)" % (t[3] >> 4)
    if k == "big": return "'$any'()"
    raise Unread(k)
class Unread(Exception):
    pass
undecided, widened = collections.Counter(), collections.Counter()
def case(name, m, f, args, res):
    """One R1 case, or an undecided return with its reason. erlang:apply/2,3 is the call it
    unwraps to (`resolve_call`): the builtin whose result came back."""
    while m == "erlang" and f == "apply":
        l = args[-1] if args else None
        xs = []
        while l is not None and l[0] == "cons":
            xs.append(l[1]); l = l[2]
        if l != ["nil"]:
            undecided["%s: apply's argument list not read" % name] += 1; return
        if len(args) == 3 and args[0][0] == "atom" and args[1][0] == "atom":
            m, f, args = aname(args[0][1]), aname(args[1][1]), xs
        elif len(args) == 2 and args[0][0] == "export" and None not in args[0][1:3]:
            m, f, args = aname(args[0][1] >> 6), aname(args[0][2] >> 6), xs
        else:
            undecided["%s: apply's target not read" % name] += 1; return
    if m is None or f is None or m == "?":
        undecided["%s: not named" % name] += 1; return
    if res[0] == "big":
        undecided["%s: result over the node limit" % name] += 1; return
    try:
        text = "{%s,%s,[%s],%s}.\n" % (q(m), q(f), ",".join(erl(x) for x in args), erl(res))
    except Unread as e:
        undecided["%s: a %s node not read" % (name, e)] += 1; return
    if any(x[0] == "big" for x in args):
        widened["%s:%s/%d" % (m, f, len(args))] += 1
    cases.write(text)
def bad_nodes(t, acc):
    """R2 / R3 / R4 violations inside a decoded value."""
    work = [t]
    while work:
        x = work.pop()
        if not isinstance(x, list) or not x:
            continue
        k = x[0]
        if k in ("raw", "hdr", "imm", "unreadable"): acc["R3:" + k] += 1
        elif k == "fun":
            fe = x[1]
            if fe is None: acc["R2:fun-no-entry"] += 1
            elif not fe["code"]: acc["R2:fun-code0(remote/legacy)"] += 1
            elif not (fe["code_sym"] or "").startswith("beamx"): acc["R2:fun-code-not-xentry"] += 1
            work += x[2] if len(x) > 2 else []
        elif k == "float":
            acc["floats"] += 1
            if x[1] is None: acc["R4:float-unreadable"] += 1
            elif (x[1] >> 52) & 0x7FF == 0x7FF: acc["R4:float-nonfinite"] += 1
        elif k == "cons": work += [x[1], x[2]]
        elif k == "tuple": work += x[1]
        elif k == "map": work += x[1] + x[2]
floats, nonfinite = collections.Counter(), collections.Counter()
def tally(where, name, acc):
    """Counts the floats `bad_nodes` found in one value: how many, and those not finite."""
    floats[where] += acc["floats"]
    if acc["R4:float-nonfinite"]: nonfinite["%s of %s" % (where, name)] += acc["R4:float-nonfinite"]
    if acc["R4:float-unreadable"]: undecided["%s of %s: a float not read" % (where, name)] += acc["R4:float-unreadable"]
def tally_args(name, args):
    acc = collections.Counter()
    for x in args: bad_nodes(x, acc)
    tally("argument", name, acc)
mfa_of = {}
cases = open(os.path.join(out, "r1-cases.txt"), "w")
r23 = collections.Counter(); r23_by = collections.defaultdict(collections.Counter)
nB = nM = nMunread = nN = 0; ended = None; raised = 0; by_kind, entries = collections.Counter(), collections.Counter(); unreturned = collections.Counter()
def key_mfa(r):
    """(m, f, a) of a B / L record's key: a direct id, a packed MFA word or [M, F, arity] words."""
    v = r["key"]
    if r["k"] == "D":
        return dbif.get(v, ("?", "?", -1))
    if r["k"] == "P":
        return tuple(aname(w >> 6) if w & 0x3F == 0x0B else None for w in v[:2]) + (v[2],)
    return aname(v & 0xFFFF), aname((v >> 16) & 0xFFFF), (v >> 32) & 0xFFFF
nifc = collections.Counter(); nifblock = 0; niferr = 0; waits = collections.Counter(); funs = collections.Counter(); errs = 0
INF = None
for ln in open(orc):
    r = json.loads(ln)
    if r["t"] == "B":
        nB += 1
        m, f, a = key_mfa(r); args = r["args"]; by_kind[r["k"]] += 1
        mfa = "%s:%s/%d" % (m, f, a)
        acc = collections.Counter(); bad_nodes(r["res"], acc)
        for k, n in acc.items(): r23[k] += n; r23_by[mfa][k] += n
        tally("result", mfa, acc); tally_args(mfa, args)
        if len(args) != a:
            undecided["%s: %d arguments read" % (mfa, len(args))] += 1
        else:
            case(mfa, m, f, args, r["res"])
    elif r["t"] == "R":
        raised += 1
    elif r["t"] == "X":
        entries["%s:%s/%d" % key_mfa(r)] += 1
        if not r["sym"].startswith("beamx") or "+" in r["sym"]:
            undecided["%s:%s/%d returned %s, not a function entry" % (key_mfa(r) + (r["sym"],))] += 1
    elif r["t"] == "L":
        unreturned["%s:%s/%d" % key_mfa(r)] += 1
    elif r["t"] == "end":
        ended = r["bad"]
    elif r["t"] == "N":
        nN += 1
        m, f, a = aname(r["m"]), aname(r["f"]), r["a"]
        mfa = "nif %s:%s/%d%s" % (m, f, a, " (after BLOCK)" if r.get("via") == "step_nif" else "")
        acc = collections.Counter(); bad_nodes(r["res"], acc)
        for k, n in acc.items(): r23[k] += n; r23_by[mfa][k] += n
        tally("result", mfa, acc); tally_args(mfa, r["args"])
        nifc[mfa] += 1
        if len(r["args"]) != a:
            undecided["%s: %d arguments read" % (mfa, len(r["args"]))] += 1
        else:
            case(mfa, m, f, r["args"], r["res"])
    elif r["t"] == "NB":
        nifblock += 1
    elif r["t"] == "NE":
        niferr += 1
    elif r["t"] == "M":
        nM += 1; acc = collections.Counter(); bad_nodes(r["msg"], acc)
        for k, n in acc.items(): r23[k] += n; r23_by["<message>"][k] += n
        tally("message", "a receive", acc)
        unread = ["over the node limit"] if r["msg"][0] == "big" else ["%s not read" % k for k in sorted(acc) if k.startswith("R3:") or k == "R2:fun-no-entry"]
        for why in unread: undecided["message of a receive: " + why] += 1
        nMunread += bool(unread)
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
for name, n in (unreturned - noret).items():
    undecided["%s: return not seen" % name] += n
cases.close()
json.dump({"nif_error_returns": niferr, "nif_block_returns": nifblock, "nif_returns": nN, "nif_by_mfa": nifc, "builtin_returns": nB, "messages": nM, "messages_not_read": nMunread, "r23": r23, "r23_by_mfa": r23_by, "waits": {"%s/%s" % k: n for k, n in waits.items()},
           "export_funs": funs, "probe_errors": errs, "undecided": undecided, "widened": widened,
           "builtin_raised": raised, "calls_not_returned": unreturned, "floats": floats, "nonfinite": nonfinite, "end": ended}, open(os.path.join(out, "summary.json"), "w"), indent=1)
print(json.dumps({"nif_error_returns": niferr, "nif_block_returns": nifblock, "nif_returns": nN, "nif_by_mfa": nifc, "builtin_returns": nB, "messages": nM, "r23": r23, "waits": {"%s/%s" % k: n for k, n in waits.items()}, "export_funs": funs, "errors": errs}, indent=1))
print("#ORC builtin results %d (direct %d, packed %d, dynamic %d; resolved to a function of the image %d: %s; raised %d, calls not returned %d: %s), NIF results %d, undecided %d%s, arguments widened to any %d (%s), probe errors %d, end %s" % (
    nB, by_kind["D"], by_kind["A"], by_kind["P"], sum(entries.values()), ", ".join("%s %d" % kv for kv in sorted(entries.items())) or "none", raised, sum(unreturned.values()), ", ".join("%s %d" % kv for kv in sorted(unreturned.items())) or "none", nN, sum(undecided.values()),
    " (%s)" % "; ".join("%s x%d" % kv for kv in sorted(undecided.items())) if undecided else "", sum(widened.values()),
    ", ".join("%s %d" % kv for kv in sorted(widened.items())) or "none", errs, "reached" if ended == 0 else ended))
print("#FLOATS %d read (results %d, arguments %d, messages %d), not finite %d%s; messages received %d, not read whole %d" % (
    sum(floats.values()), floats["result"], floats["argument"], floats["message"], sum(nonfinite.values()),
    " (%s)" % "; ".join("%s x%d" % kv for kv in sorted(nonfinite.items())) if nonfinite else "", nM, nMunread))
if nonfinite: sys.exit(4)
sys.exit(0 if nB and not undecided and not errs and ended == 0 else 2)
