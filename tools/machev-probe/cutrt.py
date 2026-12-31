#!/usr/bin/env python3
"""cutrt.sh's tables: what the certified images call of `abi_names/native_thunk.rs`, and what refuses the rest.

usage: cutrt.py image <build> <program> <rows> <dir> <native_thunk.rs>      a line per entry; exit 1 when a call of one of
                                                                            `rows` was not probed, or one was not judged,
                                                                            or a fun, a comparison, a dynamic call, a send or a collection was not decided,
                                                                            or a builtin that yields part-way was not seen to
       cutrt.py summary <cutrt.tsv> <census strict> <census cut> <native_thunk.rs>   a line per entry; exit 1 when one is
                                                                            neither called nor refused by either build,
                                                                            or not called though a function that calls it is taken
"""
import collections
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from nc_rows import NC_BARRIERS  # noqa: E402

# No instruction of the compiler calls these two (README, C33): no function can be written for them.
NO_CALLER = {"BifDiv", "BifRem"}


def entries(path):
    """[(name, symbol)] of the macro's lines `Name => symbol[, helper];`."""
    return re.findall(r"^\s*(\w+) => (beamrt_\w+)[,;]", open(path).read(), re.M)


def callees():
    """entry symbol -> row (probe.py SYMS)."""
    syms = dict(re.findall(r'^\s*"(beamrt_\w+)": "([\w.]+)",', open(os.path.join(HERE, "probe.py")).read(), re.M))
    return {**syms, **{sym: callee for callee, sym in NC_BARRIERS.values()}}


# check.py's counts of what C16 / C17 could not decide of a fun, by the words in their names (check.py puts some of the names
# together, `repr_note`), not by its table OBSERVED, which can lose one: none of them fails a clause
NOT_DECIDED = re.compile("undecided|incomplete|not-covered|beyond-max-args|listed-undef")


def funs_not_decided(check, calls, returns):
    """What check.txt leaves open of the funs the image made or applied: a count whose name NOT_DECIDED finds, a return of MakeFun that
    C16 did not compare with the image's row and with the arity of its function, or a call of MakeFun that did not return
    (it always does, but where the runtime ends the instance: certified::gate_local_fun)."""
    out = []
    for clause, callee in (("C16", "rt.MakeFun"), ("C17", "rt.ApplyFun")):
        line = re.search(r"^- %s %s: (.*)$" % (clause, re.escape(callee)), check, re.M)
        n = {k: int(v) for k, v in (kv.rsplit(" ", 1) for kv in line.group(1).split(", "))} if line else {}
        out += ["%s %s %d" % (callee, k, n[k]) for k in sorted(n) if n[k] and NOT_DECIDED.search(k)]
        if callee == "rt.MakeFun":
            out += ["%s: %d calls, %d returns" % (callee, calls[callee], returns[callee])] if calls[callee] != returns[callee] else []
            out += ["%s: %d returns, %s %d" % (callee, returns[callee], k, n.get(k, 0))
                    for k in ("c16-checked", "funidx-checked", "funidx-arity-checked") if n.get(k, 0) != returns[callee]]
    return out


# a program that compares -> the answers of C29's line it is there for; one that is not here fails
CMP_ANSWERS = {"cutcmp": {"exact": ("eq", "ne")}, "cutord": {"order": ("lt", "eq", "gt")}}


def cmps_not_decided(program, check, calls):
    """What check.txt leaves open of the image's BifCmp calls (C29's line): a call without a model answer to compare, an operand or a
    stack not read, an answer the program is there for (CMP_ANSWERS) that no call gave, or no call on the slow path. C29 fails no
    clause for any of them."""
    if not calls["rt.BifCmp"]:
        return []
    line = re.search(r"^- C29 termCmp rt\.BifCmp +calls (\d+): order (\d+) \((.*?)\), exact (\d+) \((.*?)\), slow path (\d+), .*$", check, re.M)
    if not line:
        return ["rt.BifCmp: no C29 line"]
    n, order, exact, slow = (int(line.group(i)) for i in (1, 2, 4, 6))
    answers = {kind: {k: int(v) for k, v in (kv.split(" ") for kv in line.group(i).split(", "))} for kind, i in (("order", 3), ("exact", 5))}
    out = ["rt.BifCmp: %d calls, %d returns judged" % (calls["rt.BifCmp"], order + exact)] if not calls["rt.BifCmp"] == n == order + exact else []
    out += [] if program in CMP_ANSWERS else ["rt.BifCmp: CMP_ANSWERS does not say which answers"]
    out += ["rt.BifCmp: no %s answer %s" % (kind, k) for kind, ks in CMP_ANSWERS.get(program, {}).items() for k in ks if not answers[kind].get(k)]
    out += [] if slow else ["rt.BifCmp: no slow path"]
    return out + ["rt.BifCmp: undecided %s" % u for u in re.findall(r"undecided (\d+)", line.group(0)) if int(u)]


# a program that makes dynamic calls -> the answers of C26's line it is there for, how many; one that is not here fails
DYN_ANSWERS = {"cutdyn": {"export entry": 3, "admitted builtin": 2}, "cutdynbad": {"badarg": 1}, "cutdynundef": {"exportOf = none undef": 1},
               "cutdynexit": {"raised": 1}, "cutdynnone": {"undef by an atom outside the linked table": 1}, "cutdynname": {}}
# the one whose last call ends the instance, and what beamrt says there
DYN_GATED = {"cutdynname": "beamrt: fail-stop: certified image: builtin erlang:whereis/1 is not admitted"}


def applies_not_decided(program, check, calls, returns, log):
    """What check.txt leaves open of the image's ApplyMfa calls (C26's line): a call that did not return but the one the program is
    there to end at (DYN_GATED, with beamrt's line in gdb's `log`), an answer other than the ones the program is there for
    (DYN_ANSWERS), or a return without a decided answer. C26 fails no clause for any of them."""
    c = "rt.ApplyMfa"
    if not calls[c]:
        return []
    if program not in DYN_ANSWERS:
        return ["%s: DYN_ANSWERS does not say which answers" % c]
    out, gated = [], program in DYN_GATED
    if calls[c] != returns[c] + gated:
        out.append("%s: %d calls, %d returns" % (c, calls[c], returns[c]))
    if gated and DYN_GATED[program] not in open(log, errors="replace").read():
        out.append("%s: beamrt did not say: %s" % (c, DYN_GATED[program]))
    line = re.search(r"^- C26 applyMfa undef / terms .*?; rt\.ApplyMfa calls (\d+): (.*)$", check, re.M)
    if not line:
        return out + ([] if gated and not returns[c] else ["%s: no C26 line" % c])
    n = collections.Counter()  # "undecided" is there twice
    for k, v in re.findall(r"([^\d()]+(?:\(not covered\) )?)(\d+)", line.group(2)):
        n[k.strip(" (,)")] += int(v)
    want = DYN_ANSWERS[program]
    if not int(line.group(1)) == returns[c] == sum(want.values()):
        out.append("%s: %d returns, %s compared, %d expected" % (c, returns[c], line.group(1), sum(want.values())))
    return out + ["%s: %s %d, not %d" % (c, k, n.get(k, 0), want.get(k, 0)) for k in sorted({*n, *want}) if n.get(k, 0) != want.get(k, 0)]


def sends_not_decided(check, calls, returns):
    """What check.txt leaves open of the image's Send calls: one that did not return, or one whose destination or message was not read (C9)."""
    c = "rt.Send"
    if not calls[c]:
        return []
    line = re.search(r"^- C9 arguments of rt\.Send: destination and message judged at (\d+) calls \(undecided (\d+)\)$", check, re.M)
    out = ["%s: %d calls, %d returns" % (c, calls[c], returns[c])] if calls[c] != returns[c] else []
    return out + (["%s: no C9 line" % c] if not line else [] if line.groups() == (str(calls[c]), "0") else
                  ["%s: %d calls, C9 judged %s, undecided %s" % (c, calls[c], *line.groups())])


def saved_undecided(check, c):
    """C10: the roots of `c`'s callers in a younger frame's save slot that were not decided."""
    n = re.search(r"^- %s .* c10-roots \d+ \(.*undecided (\d+)\)$" % re.escape(c), check, re.M)
    return ["%s: no C10 count" % c] if not n else ["%s: C10 undecided %s" % (c, n.group(1))] if int(n.group(1)) else []


def gc_not_decided(check, calls, returns, collected, sample=True):
    """What the image's GcAlloc calls leave open: one that did not return, none that collected (`collected`: those that did), no root in a
    stack slot or none in a register across a collection, none that moved (these three only of a program that is there for
    GcAlloc, `sample`), or a root (C21, C10) or a stack word (C18) that was not read."""
    c = "rt.GcAlloc"
    if not calls[c]:
        return []
    out = ["%s: %d calls, %d returns" % (c, calls[c], returns[c])] if calls[c] != returns[c] else []
    if sample and not collected:
        return out + ["%s: no call collected" % c]
    roots = re.search(r"^- C21 rt\.GcAlloc at its calls that collected: (stack slots) (\d+), (registers) (\d+); at all its calls: (moved) (\d+), (undecided) (\d+), (truncated) (\d+)$", check, re.M)
    stack = re.search(r"^- C18 rt\.GcAlloc +calls (\d+) .* undecided (\d+)  truncated (\d+)  chain-incomplete (\d+)  red", check, re.M)
    if not roots or not stack:
        return out + ["%s: no %s line" % (c, "C18" if roots else "C21")]
    g = roots.groups()
    n = {k: int(v) for k, v in zip(g[::2], g[1::2])}
    out += ["%s: C21 %s 0" % (c, k) for k in ("stack slots", "registers", "moved") if sample and not n[k]]
    out += ["%s: C21 %s %d" % (c, k, n[k]) for k in ("undecided", "truncated") if n[k]]
    compared, *left = map(int, stack.groups())
    out += ["%s: C18 compared %d of %d calls" % (c, compared, calls[c])] if compared != calls[c] else []
    return out + ["%s: C18 %s %d" % (c, k, v) for k, v in zip(("undecided", "truncated", "chain-incomplete"), left) if v] + saved_undecided(check, c)


# Only sfrows (run.sh, C11) exercises these switches: no certified program can come to one.
# - The nine of ETS yield on Busy alone. A publisher holds every store write lock when setting Busy. Even
#   after dropping those locks its process cannot start another call until the batch completes and the table
#   is Live again (or the process exits). The certified programs cannot spawn a second process to meet it.
# - get/1 yields in the comparison with a large key that the dictionary has. put/2 is not ADMITTED, so the
#   dictionary of a certified program is empty.
SFROWS_ONLY = {"ets:member/2", "ets:lookup/2", "ets:lookup_element/3", "ets:first/1", "ets:next/2",
               "ets:delete/2", "ets:delete_object/2", "ets:take/2", "ets:info/2", "erlang:get/1"}

# Certified programs and the calls in which each must see a switch.
# test_cutrt.py checks both groups against every pausing ADMITTED row.
SWITCHED = {"cutyield": ("erlang:++/2", "erlang:--/2", "erlang:length/1", "lists:member/2", "lists:keyfind/3", "lists:keymember/3", "lists:reverse/2",
                         "erlang:list_to_binary/1", "erlang:binary_to_list/1",
                         "erlang:iolist_to_binary/1", "lists:keysearch/3", "maps:from_list/1", "maps:keys/1", "maps:merge/2",
                         "erlang:setelement/3", "erlang:insert_element/3", "erlang:delete_element/2", "erlang:list_to_float/1", "erlang:binary_to_float/1",
                         "erlang:float_to_list/2", "erlang:float_to_binary/2", "ets:new/2", "ets:insert/2", "erlang:alias/1", "erlang:error/3"),
            "cutint": ("erlang:bsl/2", "erlang:bsr/2", "erlang:div/2", "erlang:integer_to_list/1",
                       "erlang:rem/2", "erlang:*/2", "erlang:integer_to_list/2", "erts_internal:binary_to_integer/2", "erlang:monotonic_time/1", "os:system_time/1",
                       "erlang:integer_to_binary/1", "erlang:integer_to_binary/2", "erlang:system_time/1", "unicode:bin_is_7bit/1",
                       "binary:decode_unsigned/1", "binary:decode_unsigned/2"),
            "cutwide": ("erlang:==/2", "erlang:/=/2", "erlang:=:=/2", "erlang:=/=/2", "erlang:</2", "erlang:=</2", "erlang:>/2", "erlang:>=/2", "erlang:max/2", "erlang:min/2", "erts_internal:cmp_term/2",
                        "maps:get/2", "erlang:map_get/2", "maps:find/2", "maps:is_key/2", "erlang:is_map_key/2", "maps:put/3", "maps:update/3", "maps:take/2", "maps:remove/2",
                        "erlang:display/1"),
            "cutlate": ("erlang:length/1",)}
# the program in which one of them has to raise after that
RAISES_LATE = "cutlate"


def yields_not_decided(program, check, calls, returns):
    """What check.txt leaves open of a program of SWITCHED: a builtin in no call of which the process was switched out (C11's line); of its
    direct builtin calls one that did not return, a result that was not judged (C9), a root that was not compared (C21, C10) or a stack
    word that was not read (C18)."""
    if program not in SWITCHED:
        return []
    c = "thunk.bifDirect"
    line = re.search(r"^- C11 admitted builtins that yield part-way \(.*?\): (.*); processes ended", check, re.M)
    seen = dict(re.findall(r"(\S+) (\d+) \(\d+\)", line.group(1))) if line else {}
    out = ["%s: never switched out in a call" % m for m in SWITCHED[program] if not int(seen.get(m, 0))]
    out += ["%s: %d calls, %d returns" % (c, calls[c], returns[c])] if calls[c] != returns[c] else []
    # each line's words, and the numbers they have to say, in their order
    for clause, text, names, want in (
            ("C9", r"^- thunk\.bifDirect .* c9-results (\d+) \(undecided (\d+)\)", ("results", "undecided"), (calls[c], 0)),
            ("C21", r"^- C21 roots checked: .* undecided (\d+);.* cut short (\d+)$", ("undecided", "truncated"), (0, 0)),
            ("C18", r"^- C18 thunk\.bifDirect +calls (\d+) .* undecided (\d+)  truncated (\d+)  chain-incomplete (\d+)  red",
             ("compared", "undecided", "truncated", "chain-incomplete"), (calls[c], 0, 0, 0))):
        n = re.search(text, check, re.M)
        out += ["%s: no %s line" % (c, clause)] if not n else ["%s: %s %s %s, not %d" % (c, clause, k, v, w) for k, v, w in zip(names, n.groups(), want) if int(v) != w]
    return out + saved_undecided(check, c)


def raised_late(e, non_value):
    """Whether this direct builtin call raised (it returned THE_NON_VALUE) and the process was switched out in it."""
    if e["callee"] != "thunk.bifDirect" or e["post"] is None or e["post"]["regs"]["rax"] != non_value:
        return False
    was, now = (e[k]["rt"]["context_switches"] for k in ("pre", "post"))
    return was != now


def image(build, program, rows, d, src):
    names = {l.split()[-1] for l in subprocess.run(["nm", os.path.join(d, "symfile")], capture_output=True, text=True, check=True).stdout.splitlines()}
    calls, returns, collected, late = collections.Counter(), collections.Counter(), 0, 0
    non_value = int(json.load(open(os.path.join(HERE, "rows.json")))["consts"]["theNonValue"], 0)
    for l in open(os.path.join(d, "events.jsonl")):
        e = json.loads(l)
        # the probe stops at the thunk and at the function it runs for Yield and Raise: the thunk's own call is no call of the image
        if "callee" in e and not e["site"].startswith("beamrt_"):
            calls[e["callee"]] += 1
            returns[e["callee"]] += e["post"] is not None
            collected += e["callee"] == "rt.GcAlloc" and bool((e["post"] or {}).get("c21_collected"))
            late += program == RAISES_LATE and raised_late(e, non_value)
    check = open(os.path.join(d, "check.txt")).read()
    failed = {c: n for c, n in re.findall(r"^- (\S+)\s+events\s+\d+.*?hard-failures (\d+)", check, re.M)}
    row = callees()
    for name, sym in entries(src):
        c = row.get(sym)
        print("\t".join((build, program, name, "linked" if sym in names else "absent", *(
            ("not probed", "-", "-") if c is None else (str(calls[c]), str(returns[c]), failed.get(c, "not judged") if calls[c] else "-")))))
    unjudged = sorted(c for c in calls if calls[c] and c in row.values() and c not in failed)
    if unjudged:
        print("cutrt: %s: check.txt has no verdict on %s" % (program, ", ".join(unjudged)), file=sys.stderr)
    missing = [r for r in rows.split(",") if not calls[r]]
    if missing:
        print("cutrt: %s is there for %s, which it did not call" % (program, ", ".join(missing)), file=sys.stderr)
    undecided = funs_not_decided(check, calls, returns) + cmps_not_decided(program, check, calls) + sends_not_decided(check, calls, returns) + \
        gc_not_decided(check, calls, returns, collected, "rt.GcAlloc" in rows.split(",")) + yields_not_decided(program, check, calls, returns) + \
        applies_not_decided(program, check, calls, returns, os.path.join(d, "gdb.log")) + \
        (["no builtin raised after the process was switched out in it"] if program == RAISES_LATE and not late else [])
    if undecided:
        print("cutrt: %s: not decided: %s" % (program, "; ".join(undecided)), file=sys.stderr)
    return 1 if missing or unjudged or undecided else 0


def census(path):
    """entry symbol -> [(function, what refuses it)] of cutnot.erl's functions (b2-census)."""
    lines = [l.rstrip("\n").split("\t") for l in open(path)]
    at = {k: i for i, k in enumerate(next(l for l in lines if l[0] == "name"))}
    out = collections.defaultdict(list)
    for l in lines:
        if l[0].startswith("cutnot:") and l[at["module_info"]] == "0":
            why = [k + " " + l[at[k]] for k in ("narrow", "lower_rt", "selection", "unmodeled_relocs") if l[at[k]] not in ("-", "accept")]
            for sym in l[at["thunks"]].split(";"):
                out[sym].append((l[0].split(":", 1)[1], why))
    return out


def summary(tsv, strict, cut, src):
    called, programs, row = collections.defaultdict(list), collections.defaultdict(list), callees()
    for l in open(tsv):
        build, program, name, state, calls, returns, failed = l.rstrip("\n").split("\t")
        if state == "refused":
            for r in name.split(","):
                programs[build, r].append("%s.erl: %s" % (program, calls))
        elif calls.isdigit() and int(calls):
            called[build, name].append("%s: %s calls, %s returns, %s failed" % (program, calls, returns, failed))
    rc, refused = 0, {"strict": census(strict), "cut": census(cut)}
    for name, sym in entries(src):
        for build in ("strict", "cut"):
            why = sorted(refused[build][sym], key=lambda w: len("".join(w[1])))
            if called[build, name]:
                said = "called\t" + "; ".join(called[build, name])
            elif why and not why[0][1]:
                said, rc = "unknown\tnot called, and the build takes cutnot:%s" % why[0][0], 1
            elif programs[build, row.get(sym)]:
                said = "refused\t" + "; ".join(programs[build, row[sym]])
            elif why:
                said = "refused\tcutnot:%s: %s" % (why[0][0], "; ".join(why[0][1]))
            elif name in NO_CALLER:
                said = "no caller\tno instruction of the compiler calls it"
            else:
                said, rc = "unknown\tneither called nor refused", 1
            print("%s\t%s\t%s" % (name, build, said))
    return rc


if __name__ == "__main__":
    sys.exit({"image": image, "summary": summary}[sys.argv[1]](*sys.argv[2:]))
