"""Census of what the top-level theorem (`BeamcProofs/Top.lean`) still assumes.

Run through `proofs/scripts/top-obligations.sh`. Two parts:

1. Lean census (mechanical). Each field of `EndToEndObligations`, `OpenObligations`,
   `OptimizerParts`, `BackendParts` and `BackendSim` (`BeamcProofs/Top/Obligations.lean`) must
   start its docstring with a tag:
     [O] obligation   [G] sub-goal (only feeds `BACKEND-COMPOSE`; does not lower what remains)
     [W] witness      [S] sub-structure (must name a registered structure)
     [D] deliverable of `BACKEND-COMPOSE` (only in `BackendSim`)
   An untagged or unparsable field, `extends`, a misplaced `[D]` or an unregistered `[S]` fails.

2. Layered count of open items (the scoreboard number). Lean fields are expanded where one field
   stands for many items; rows marked `non-mechanical` come from the explicit lists in `proofs/scoreboard/`
   (agreed across the lines), not from Lean.
"""
import json
import os
import re
import sys

# The scoreboard's data (every list, table and text the layers below count or print) lives in
# proofs/scoreboard/<NAME>.jsonl, one entry per line, so that two PRs adding entries touch
# different lines: .gitattributes merges these files by entry id with the `jsonl-id` driver
# (proofs/scripts/jsonl-id-merge.py; local git only: GitHub's merge and conflict check ignore it,
# so rebase locally and never use the web "Update branch").
# A file starts with comment lines ('#') and a '#kind' line:
#   `scalar`       one JSON value;
#   `list`         one token per line (no spaces): the token is the entry's id;
#   `list keyed`   one [id, text] per line: the value is the text;
#   `list tuple`   one array per line, read as a tuple: its first element is the id;
#   `dict` / `dict tuple`   one [key, value] per line (value read as a tuple with `tuple`).
# Every entry has an id. The loader fails closed on what a line-wise merge of two edits of one
# entry leaves behind (a repeated id or line) and on a malformed line; the set of files is the
# directory's (SCOREBOARD_FILES). A line-wise merge can also bring back a line one side deleted; that is caught
# by proofs/scripts/scoreboard-merge-check.sh on every merge commit (ids(merge) = ids(main before)
# + added(PR) - removed(PR)). `--ids` prints every entry id.
SCOREBOARD = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scoreboard"))
# Every *.jsonl of proofs/scoreboard is a file; each must carry a '#kind' line (a stray file fails
# closed on that), code that reads a name the directory lacks fails with a KeyError, and a file no
# column or check reads fails too (`_check_scoreboard_read`).
SCOREBOARD_FILES = sorted(fn[:-len(".jsonl")] for fn in os.listdir(SCOREBOARD) if fn.endswith(".jsonl"))
TOKEN = re.compile(r"^[A-Za-z0-9_.-]+$")


def _tuples(v):
    return tuple(_tuples(x) for x in v) if isinstance(v, list) else v


def _sb_fail(msg):
    sys.exit("top-obligations: " + msg)


def load_scoreboard():
    data, ids = {}, []
    for name in SCOREBOARD_FILES:
        where = "scoreboard/%s.jsonl" % name
        kind, entries, seen = None, [], set()
        for n, line in enumerate(open(os.path.join(SCOREBOARD, name + ".jsonl"), encoding="utf-8").read().splitlines(), 1):
            if line.startswith("#kind "):
                kind = line.split()[1:]
                continue
            if not line.strip() or line.startswith("#"):
                continue
            if line in seen:
                _sb_fail("%s:%d repeats a line (a union merge of one entry?)" % (where, n))
            seen.add(line)
            try:
                entries.append((n, json.loads(line)))
            except ValueError as e:
                _sb_fail("%s:%d is not JSON: %s" % (where, n, e))
        if kind is None:
            _sb_fail("%s has no '#kind' line" % where)
        byid = {}

        def entry_id(n, eid):
            if not isinstance(eid, str) or not eid:
                _sb_fail("%s:%d: the entry id must be a non-empty string, got %r" % (where, n, eid))
            if eid in byid:
                _sb_fail("%s:%d repeats id %r of line %d (two edits of one entry?)" % (where, n, eid, byid[eid]))
            byid[eid] = n
            ids.append("%s:%s" % (name, eid))

        if kind == ["scalar"]:
            if len(entries) != 1:
                _sb_fail("%s must hold one value, has %d" % (where, len(entries)))
            data[name] = entries[0][1]
            ids.append(name)
        elif kind == ["list"]:
            for n, v in entries:
                if not (isinstance(v, str) and TOKEN.match(v)):
                    _sb_fail("%s:%d: a `list` entry is one token without spaces, got %r" % (where, n, v))
                entry_id(n, v)
            data[name] = [v for _, v in entries]
        elif kind == ["list", "keyed"]:
            for n, v in entries:
                if not (isinstance(v, list) and len(v) == 2 and isinstance(v[1], str)):
                    _sb_fail("%s:%d: a `list keyed` entry is [id, text]" % (where, n))
                entry_id(n, v[0])
            data[name] = [v[1] for _, v in entries]
        elif kind == ["list", "tuple"]:
            for n, v in entries:
                if not (isinstance(v, list) and v):
                    _sb_fail("%s:%d: a `list tuple` entry is a non-empty array" % (where, n))
                entry_id(n, v[0])
            data[name] = [_tuples(v) for _, v in entries]
        elif kind in (["dict"], ["dict", "tuple"]):
            d = {}
            for n, kv in entries:
                if not (isinstance(kv, list) and len(kv) == 2):
                    _sb_fail("%s:%d is not [key, value]" % (where, n))
                entry_id(n, kv[0])
                d[kv[0]] = _tuples(kv[1]) if kind == ["dict", "tuple"] and isinstance(kv[1], list) else kv[1]
            data[name] = d
        else:
            _sb_fail("%s: unknown kind %r" % (where, " ".join(kind)))
    # The F0 tables (proofs/F0/*.md, one row per line, edited in place and merged without `union`):
    # a row number may appear once per table.
    f0dir = os.path.join(os.path.dirname(SCOREBOARD), "F0")
    tables = sorted(fn for fn in os.listdir(f0dir) if fn.endswith(".md")) if os.path.isdir(f0dir) else []
    if tables != ["closure.md", "rows.md"]:
        _sb_fail("proofs/F0 must hold closure.md and rows.md, holds %s" % tables)
    for fn in tables:
        rows = {}
        for n, line in enumerate(open(os.path.join(f0dir, fn), encoding="utf-8").read().splitlines(), 1):
            m = re.match(r"^\| *([^|]*?) *\|", line)
            if not m or m.group(1) in ("#", "") or set(m.group(1)) <= set("-"):
                continue
            if m.group(1) in rows:
                _sb_fail("F0/%s:%d repeats row %r of line %d" % (fn, n, m.group(1), rows[m.group(1)]))
            rows[m.group(1)] = n
            ids.append("F0/%s:%s" % (fn, m.group(1)))
    # WEIGHTS entries {"count_of": L, "prefix", "suffix"} weigh one per entry of list L.
    for k, v in data["WEIGHTS"].items():
        if isinstance(v, dict):
            if v.get("count_of") not in data or not isinstance(data[v["count_of"]], list):
                _sb_fail("scoreboard/WEIGHTS.jsonl: %r counts %r, which is not a list" % (k, v.get("count_of")))
            items = data[v["count_of"]]
            data["WEIGHTS"][k] = (len(items), v.get("prefix", "") + "; ".join(items) + v.get("suffix", ""))
    return data, ids


_SCOREBOARD, SCOREBOARD_IDS = load_scoreboard()
globals().update(_SCOREBOARD)


def _check_scoreboard_read():
    # SCOREBOARD_FILES is the directory's, so a new file loads without a script edit; it must also be
    # read by some column or check, or its rows would be silently uncounted. A file is read when its
    # name appears in this script outside the loader (globals().update makes it a global) or a
    # WEIGHTS entry counts it (`count_of`).
    src = open(os.path.abspath(__file__), encoding="utf-8").read()
    src = src.replace(src[src.index("def load_scoreboard():"):src.index("def _check_scoreboard_read():")], "")
    counted = set()
    for line in open(os.path.join(SCOREBOARD, "WEIGHTS.jsonl"), encoding="utf-8"):
        if line.strip() and not line.startswith("#"):
            v = json.loads(line)[1]
            if isinstance(v, dict) and "count_of" in v:
                counted.add(v["count_of"])
    unread = [n for n in SCOREBOARD_FILES
              if n not in counted and not re.search(r"(?<![A-Za-z0-9_])%s(?![A-Za-z0-9_])" % re.escape(n), src)]
    if unread:
        _sb_fail("loaded but read by no column or check: %s (wire each into the census or a check)"
                 % ", ".join("scoreboard/%s.jsonl" % n for n in unread))


_check_scoreboard_read()

GROUPS = ["EndToEndObligations", "OpenObligations", "OptimizerParts", "BackendParts"]
ALL = GROUPS + ["BackendSim"]

# Layer 3: optimizer stages expanded. The input premises of proved passes are read from
# `Top/OptimizerInputs.lean` (mechanical: every row names a Lean field resolved at build time);
# the Route B validators and the forward wiring are still an explicit list (non-mechanical).
OPTIMIZER_ITEMS = (
    ["Route B validator soundness: " + p for p in
     ["schedule", "inline", "dual_abi + redirect_all", "spec_loops", "spec_return", "remat", "unroll"]]
    + ["forward: wire ForwardAlias.forward_sound into the default finish stage"]
)


# Their meaning is part of MachEv (G1); one row per (op, ISA) for the byte facts MachEv needs.
# Fixups: func_fixups / branch islands (CallFunc, TailJmpFunc) and switch tables (TailJmpInd,
# B3's SWITCH-TABLE) are checked by verify_encoded itself (ENCODE, V1.9); B2's opaque rows
# rt-thunk, grow, sites and shared stubs cover the unextracted expected bytes.
# MachEv ops whose production bytes have ISA-level facts (EncodedEv*, Front B V1.2 Trap, V1.4).
# Production is encode_function, not emit_op alone: CallRt is emitted as a CallFunc to its native
# thunk (native::runtime_call), so its lemmas are the CallFunc ones; GrowStack goes to a shared
# setup stub, and its lemmas follow that path (V1.6b: X86GrowSite / X86GrowMachEv / A64GrowMachEv).
EV_COVERED = {}
# The source semantics' own gaps, counted from the spec (mechanical): `.malformed` results make a
# step stuck, and SafeFrom excludes stuck runs as undefined behavior, so a place where the spec is
# merely unwritten makes the theorem easier. Front C / P1 split them into .undefined (OTP leaves it
# undefined; stays) and .unmodeled (counted, closes by writing the spec); until then all count as
# one row. The number shown is only the textual occurrences of `.malformed` in every Spec/*.lean
# file: it also counts the constructor declaration, branches that only pass it on, predicates and
# comments, and it misses places that return `.stuck` directly (for example LiftGuard's
# missingClosure, FullBeamSpec's decode branches). Producing sites are counted once the split
# gives them a constructor of their own (`.unmodeled`).
SPEC_MALFORMED_DIR = "Spec"
# Known spec / OTP disagreements recorded by SpecFuzz (mechanical: one row per discrepancy class of
# proofs/SpecFuzz/corpus/known.tsv; owner F-B; a row closes when its class has no case left there).
KNOWN_TSV = "SpecFuzz/corpus/known.tsv"


CONCLUSION_PREMISES = [(k, v[1]) for k, v in CONCLUSION_ANTECEDENTS.items() if v[0] == "premise"]


def fail(msg):
    sys.exit("top-obligations: " + msg)


def fields(src, struct):
    m = re.search(r"^structure %s\b(.*?)where\n(.*?)(?=^\S)" % struct, src, re.S | re.M)
    if not m:
        fail("structure %s not found" % struct)
    if re.search(r"\bextends\b", m.group(1)):
        fail("%s uses extends; inherited fields would be uncounted" % struct)
    body = m.group(2)
    lines = body.split("\n")
    out, doc = [], None
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("  /--"):
            j = i
            while "-/" not in lines[j]:
                j += 1
            doc = " ".join(l.strip() for l in lines[i:j + 1])[4:-2].strip()
            i = j + 1
            continue
        if line.startswith("  --") or not line.strip():
            i += 1
            continue
        if re.match(r"^  \S", line):
            fm = re.match(r"^  ([A-Za-z_][A-Za-z_0-9']*)\s*(?=[:({\[])", line)
            if not fm:
                fail("%s: cannot parse field line: %s" % (struct, line.strip()))
            name = fm.group(1)
            if not doc or not re.match(r"\[[OGWSD]\]", doc):
                fail("%s.%s has no [O]/[G]/[W]/[S]/[D] tag" % (struct, name))
            tag = doc[1]
            if tag == "D" and struct != "BackendSim":
                fail("%s.%s: [D] outside BackendSim" % (struct, name))
            if struct == "BackendSim" and tag != "D":
                fail("BackendSim.%s must be [D]" % name)
            if tag == "S":
                j = i + 1
                text = line
                while j < len(lines) and lines[j].startswith("    "):
                    text += " " + lines[j].strip()
                    j += 1
                typ = text.split(":", 1)[1]
                used = [g for g in GROUPS if re.search(r"\b%s\b" % g, typ)]
                if len(used) != 1:
                    fail("%s.%s: [S] must have exactly one registered structure in its type" % (struct, name))
            ident = re.search(r"`([A-Z][A-Z0-9]*(?:-[A-Z0-9]+)*)`", doc)
            out.append((struct, name, tag, ident.group(1) if ident else "-", doc[:150]))
            doc = None
        i += 1
    return out


def input_premises(root):
    src = open(root + "/BeamcProofs/Top/OptimizerInputs.lean").read()
    body = re.search(r"def optimizerInputPremises : List InputPremise := \[(.*?)\n\]", src, re.S)
    if not body:
        fail("optimizerInputPremises not found")
    rows = re.findall(r"⟨(\d+), ``([\w.']+),\s*\"([^\"]*)\"⟩", body.group(1))
    # Every entry names its field with a double backquote, whatever its syntax (anonymous
    # constructor or structure instance): an entry the regex misses fails here.
    if len(rows) != body.group(1).count("``"):
        fail("optimizerInputPremises has an entry the census cannot parse")
    guard = re.search(r"^#guard optimizerInputPremises\.length = (\d+)$", src, re.M)
    if not guard or int(guard.group(1)) != len(rows):
        fail("optimizerInputPremises: parsed %d rows, Lean guard says %s"
             % (len(rows), guard.group(1) if guard else "nothing"))
    if len({r[1] for r in rows}) != len(rows) or len({r[0] for r in rows}) != len(rows):
        fail("optimizerInputPremises lists a field or a row number twice")
    return rows


def effect_ops(root, name="EffectOp"):
    src = open(root + "/BeamcProofs/Top/Obligations.lean").read()
    d = re.search(r"^def %s : .*?\n(.*?)\n  \| _ => False" % name, src, re.S | re.M)
    if not d:
        fail("%s not found in Top/Obligations.lean" % name)
    return re.findall(r"\.(\w+) \.\.", d.group(1))


def encode_opaque_rules(root):
    """Rows of OPAQUE_RULES in scripts/check-verify-extractable.sh (mechanical): the step kinds /
    rules `encode::verify` still checks by calling production code instead of extracted or
    checker-owned definitions, counted per rule (not per module). Columns: id, what, Lean names of
    the opaque functions used, opaque Rust items."""
    path = root.rsplit("/", 1)[0] + "/scripts/check-verify-extractable.sh"
    body = re.search(r"^OPAQUE_RULES=\((.*?)^\)", open(path).read(), re.S | re.M)
    if body is None:
        fail("no OPAQUE_RULES array in %s" % path)
    rows = [r.split("|") for r in re.findall(r'^\s*"([^"]+)"\s*$', body.group(1), re.M)]
    if not rows or any(len(r) != 4 or not r[2].split() for r in rows):
        fail("OPAQUE_RULES rows must be id|what|opaque Lean functions|opaque items")
    return rows


def fragment_fields(root):
    src = open(root + "/BeamcProofs/Top/Fragment.lean").read()
    body = re.search(r"^structure InFragment .*?where\n(.*?)\n(?:end|\S)", src, re.S | re.M)
    if not body:
        fail("structure InFragment not found in Top/Fragment.lean")
    fields = re.findall(r"^\s+(\w+)\s*:(?!=)", body.group(1), re.M)
    missing = sorted(set(fields) - set(SCOPE_FRAGMENT_OWNERS))
    stale = sorted(set(SCOPE_FRAGMENT_OWNERS) - set(fields))
    if missing or stale:
        fail("SCOPE_FRAGMENT_OWNERS out of sync with InFragment: missing %s, stale %s" % (missing, stale))
    # The premise counts only the fields the certified build does not decide (InFragmentRest,
    # Top/FragmentDecide.lean), and only while the top premise InFragmentAll is stated with it.
    decide = open(root + "/BeamcProofs/Top/FragmentDecide.lean").read()
    rest_body = re.search(r"^structure InFragmentRest .*?where\n(.*?)\n(?:end|\S)", decide, re.S | re.M)
    if not rest_body:
        fail("structure InFragmentRest not found in Top/FragmentDecide.lean")
    rest = re.findall(r"^\s+(\w+)\s*:(?!=)", rest_body.group(1), re.M)
    if sorted(set(rest) - set(fields)):
        fail("InFragmentRest fields not in InFragment: %s" % sorted(set(rest) - set(fields)))
    top = open(root + "/BeamcProofs/Top.lean").read()
    premise = re.search(r"^def InFragmentAll .*?(?=\n\n)", top, re.S | re.M)
    if not premise:
        fail("def InFragmentAll not found in Top.lean")
    if "InFragmentRest link m" not in premise.group(0):
        return fields, []
    decided = [f for f in fields if f not in rest]
    # Cross-check against the proof (fail closed): inFragment_of_rest rebuilds InFragment field by
    # field; exactly the fields taken from `rest` (`r.<field>`) are counted, the others are the
    # ones inFragment_decided gives. A field the regexes above missed would show up here.
    proof = re.search(r"^theorem CompileSpec\.inFragment_of_rest .*?exact \{(.*?)\}", decide, re.S | re.M)
    if not proof:
        fail("CompileSpec.inFragment_of_rest's structure literal not found in Top/FragmentDecide.lean")
    built = dict(re.findall(r"(\w+)\s*:=\s*([\w.]+)", proof.group(1)))
    from_rest = sorted(k for k, v in built.items() if v == "r." + k)
    if sorted(built) != sorted(fields) or from_rest != sorted(rest):
        fail("InFragment fields out of sync with inFragment_of_rest: built %s, from rest %s, "
             "InFragment %s, InFragmentRest %s" % (sorted(built), from_rest, sorted(fields), sorted(rest)))
    return rest, decided


def theorem_binders(root):
    src = open(root + "/BeamcProofs/Top.lean").read()
    names = set()
    seen_antecedents = set()
    for thm in ("compile_program_sound_x86_64", "compile_program_sound_aarch64"):
        m = re.search(r"^theorem %s (.*?):=" % thm, src, re.S | re.M)
        if not m:
            fail("%s not found in Top.lean" % thm)
        for group in re.findall(r"\(([\w ]+?) :", m.group(1)):
            names |= set(group.split())
        # every hypothesis inside the conclusion (a line ending in an implication) is classified
        for line in m.group(1).splitlines():
            if line.rstrip().endswith("→"):
                text = line.strip().lstrip("(")
                if text.startswith("∀"):  # `∀ call process native, model.boot … →`
                    text = text.split(",", 1)[1].strip()
                head = text.split()[0]
                if head not in CONCLUSION_ANTECEDENTS:
                    fail("unclassified hypothesis in the conclusion of %s: %s" % (thm, line.strip()))
                seen_antecedents.add(head)
    stale = sorted(set(CONCLUSION_ANTECEDENTS) - seen_antecedents)
    if stale:
        fail("CONCLUSION_ANTECEDENTS lists hypotheses the theorems no longer have: %s" % ", ".join(stale))
    unknown = sorted(names - set(THEOREM_BINDERS))
    if unknown:
        fail("unclassified binders of the top theorems: %s (add them to THEOREM_BINDERS)" % ", ".join(unknown))
    return sorted(names)


PATCHED = {}


def mach_ops(root):
    types = open(root + "/BeamcCore/Encode/Types.lean").read()
    body = re.search(r"^inductive mach\.MachOp where\n(.*?)\n\n", types, re.S | re.M).group(1)
    ctors = re.findall(r"^\| (\w+)", body, re.M)
    covered = {}
    # Encoded* (Front B V1.2a) are the ops with a block lemma on the extracted emit_op; Frag* is
    # the frozen set of the legacy emit_ops path, used until Encoded* lands.
    # EncodedPatched* (B3 V1.3) are the ops whose block lemma runs on the bytes after the
    # encoder's fixups are patched (the field values `verify_encoded` checks), with the Mach env
    # agreement as the enabling premise. Top's `block` (position-free, `EffPre` only) cannot use
    # them yet, so they are parsed and reported but not counted as covered until V5 generalizes
    # `x86Block` / `a64Block`.
    for isa, path, names, patched in [
            ("x86_64", "/BeamcProofs/Sim/MachToIsa/X86EmitOp.lean", ("EncodedX86", "FragX86"), "EncodedPatchedX86"),
            ("aarch64", "/BeamcProofs/Sim/MachToIsa/A64EmitOp.lean", ("EncodedA64", "FragA64"), "EncodedPatchedA64")]:
        src = open(root + path).read()
        d = None
        for name in names:
            if re.search(r"^def %s\b" % name, src, re.M) is None:
                continue
            d = re.search(r"^def %s : .*?\n(.*?)\n\n" % name, src, re.S | re.M)
            if d is None:
                fail("%s is defined in %s but the census cannot parse it" % (name, path))
            break
        if not d:
            fail("neither %s found in %s" % (" nor ".join(names), path))
        def arms(body):
            found = set()
            for arm in re.findall(r"^  \|(.*?)=>\s*(.*)$", body, re.M):
                if arm[1].strip() == "False":
                    continue
                found.update(re.findall(r"\.(\w+)", arm[0]))
            return found
        names = arms(d.group(1))
        covered[isa] = [c for c in ctors if c in names]
        if re.search(r"^def %s\b" % patched, src, re.M) is not None:
            pd = re.search(r"^def %s : .*?\n(.*?)\n\n" % patched, src, re.S | re.M)
            if pd is None:
                fail("%s is defined in %s but the census cannot parse it" % (patched, path))
            PATCHED[isa] = [c for c in ctors if c in arms(pd.group(1))]
    for isa, path, name in [
            ("x86_64", "/BeamcProofs/Sim/MachToIsa/X86Frame.lean", "EncodedEvX86"),
            ("aarch64", "/BeamcProofs/Sim/MachToIsa/A64Grow.lean", "EncodedEvA64")]:
        src = open(root + path).read()
        d = re.search(r"^def %s : .*?\n(.*?)\n\n" % name, src + "\n\n", re.S | re.M)
        if d is None:
            fail("cannot parse %s in %s" % (name, path))
        found = set()
        for arm in re.findall(r"^  \|(.*?)=>\s*(.*)$", d.group(1), re.M):
            if arm[1].strip() != "False":
                found.update(re.findall(r"\.(\w+)", arm[0]))
        allsrc = "".join(open(root + "/BeamcProofs/Sim/MachToIsa/" + f).read() for f in EV_LEMMA_FILES[isa])
        for c in found:
            for thm in EV_LEMMAS[isa].get(c, ["<none>"]):
                if re.search(r"^theorem %s\b" % re.escape(thm), allsrc, re.M) is None:
                    fail("%s lists %s but its lemma %s is not a theorem in %s" % (name, c, thm, EV_LEMMA_FILES[isa]))
        EV_COVERED[isa] = [c for c in MACH_EVENT_OPS if c in found]
    return ctors, covered


def spec_malformed(root):
    import glob
    paths = sorted(glob.glob(root + "/BeamcProofs/" + SPEC_MALFORMED_DIR + "/*.lean"))
    if not paths:
        fail("no Lean files under BeamcProofs/" + SPEC_MALFORMED_DIR)
    out = []
    for path in paths:
        n = open(path).read().count(".malformed")
        if n:
            out.append((path.rsplit("/BeamcProofs/", 1)[1], n))
    return out


def known_classes(root):
    import glob
    path = root + "/" + KNOWN_TSV
    if not os.path.exists(path):
        fail("cannot read " + path)
    counts = {}
    for f in [path] + sorted(p for p in glob.glob(os.path.join(os.path.dirname(path), "known*.tsv")) if p != path):
        label = "" if f == path else os.path.basename(f) + ": "
        for line in open(f).read().splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            cols = line.split("\t")
            # Module-level lists (id, OTP, Lean, beamc, label): a row where Lean agrees with
            # OTP is a beamc-only discrepancy, counted by runtime_classes (RT-OTP).
            if f != path and len(cols) == 5 and cols[1] == cols[2]:
                continue
            if f != path and len(cols) != 5:
                fail("%s: a module-level list row has 5 tab-separated columns (id, OTP, Lean, beamc, label): %r"
                     % (f, line[:80]))
            if f == path and len(cols) != 6:
                fail("%s: expected 6 tab-separated columns: %r" % (KNOWN_TSV, line[:80]))
            if len(cols) < 2 or not cols[-1].strip():
                fail("%s: the last column must name the discrepancy class: %r" % (f, line[:80]))
            key = label + cols[-1]
            counts[key] = counts.get(key, 0) + 1
    # No case left closes the classes, but only where the lists are those of a run that compared something
    # (scripts/refsem-check.sh fails when they are not what it finds): an emptied or cut file is no such list.
    if not counts:
        for name, header in (("known.tsv", r"# id\t"), ("known_module.tsv", r"#SF executed=[1-9]"),
                             ("known_module_v1.tsv", r"#SF v1=[1-9]\d* executed=[1-9]")):
            f = os.path.join(os.path.dirname(path), name)
            if not os.path.exists(f) or not re.search("^" + header, open(f).read(), re.M):
                fail("%s has no case and no header of a run: SPEC-OTP would read as closed" % f)
    landed = {key.split(": ", 1)[-1] for key in counts}
    for cls, _ in SPEC_OTP_PENDING:
        if cls in landed:
            fail("SPEC_OTP_PENDING class %r is now in a known*.tsv: drop the hand row" % cls)
    return sorted(counts.items(), key=lambda kv: -kv[1])


def runtime_classes(root):
    """RT-OTP: rows of the module-level known*.tsv lists (id, OTP, Lean, beamc, label) where
    Lean agrees with OTP and beamc does not: the compiled program or the runtime is wrong, so
    for these programs an obligation of the top theorem is false or META-RT does not hold."""
    import glob
    path = root + "/" + KNOWN_TSV
    counts = {}
    for f in sorted(p for p in glob.glob(os.path.join(os.path.dirname(path), "known*.tsv")) if p != path):
        for line in open(f).read().splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            cols = line.split("\t")
            if len(cols) == 5 and cols[1] == cols[2]:
                if cols[3] == cols[1]:
                    fail("%s: beamc, Lean and OTP agree, which is no discrepancy: %r" % (f, line[:80]))
                key = os.path.basename(f) + ": " + cols[-1]
                counts[key] = counts.get(key, 0) + 1
    return sorted(counts.items(), key=lambda kv: -kv[1])


def evidence_check(root):
    import glob
    repo = root.rsplit("/", 1)[0]
    theorems = set()
    for path in glob.glob(root + "/BeamcProofs/**/*.lean", recursive=True):
        theorems.update(re.findall(r"^(?:private |protected )?theorem ([\w.'?!]+)", open(path).read(), re.M))
    bad = []
    rows = list(EVIDENCE.items()) + [("PREMISE " + k, (w, None)) for k, (w, _) in PREMISE_EVIDENCE.items()]
    for key, (wit, path) in rows:
        if wit is not None and wit.split(".")[-1] not in {t.split(".")[-1] for t in theorems}:
            bad.append("%s: witness %s is not a theorem in proofs/" % (key, wit))
        if path is not None:
            for hop in path.split("->"):
                m = re.match(r"\s*([\w./-]+):(\d+)\s*$", hop)
                if m is None:
                    bad.append("%s: on-path hop %r is not path:line" % (key, hop))
                    continue
                f = repo + "/" + m.group(1)
                if not os.path.exists(f) or int(m.group(2)) > len(open(f).read().splitlines()):
                    bad.append("%s: on-path hop %s does not exist" % (key, hop.strip()))
    if bad:
        fail("EVIDENCE: " + "; ".join(bad))


def _binder_groups(text):
    """The top-level bracket groups `(...)`, `{...}`, `[...]` of a binder list, in order."""
    out, depth, start, opener = [], 0, None, None
    pairs = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    closing = set(pairs.values())
    i = 0
    while i < len(text):
        c = text[i]
        if c in pairs:
            if depth == 0:
                start, opener = i, c
            depth += 1
        elif c in closing:
            depth -= 1
            if depth == 0:
                out.append((opener, text[start + 1:i], start))
        elif depth == 0 and not c.isspace() and text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                break
        elif depth == 0 and not c.isspace():
            fail("f0_end_to_end: unexpected %r between binders" % text[i:i + 30])
        i += 1
    return out


# The binders of f0_end_to_end outside the open-field block, by their exact text (whitespace
# normalized): the run, the model and the premises. A change of any of them fails the census until
# this list is updated with it in review.
E2E_FIXED = {
    "World : Type", "img obj : Image", "bootRet : BitVec 64", "literals : ConstArea", "model : NativeModel (X86StOf obj.text obj.relocs) World",
    "prod : Production", "trace : RunTrace prod rawF0 .LinuxX86_64 witnessF0 stF0 planF0 CompiledData.tablesF0 img obj",
    "coherent : model.Coherent",
    "inFragment : ∀ i m, stF0.beam.modules.val[i]? = some m → Fragment.InFragment model.link m (moduleLiterals model.link stF0.beam.modules.val i)",
    "interned : model.InternedAtomsAgree",
    "linkTable : model.link.names = stF0.core.atom_table.val",
    "linkBuiltins : model.link.builtin 25 34 1 = true ∧ model.link.builtin 25 34 2 = true",
    "arrivals : model.runtime.ArrivalsOk (BeamcProofs.Sim.MachEv.linkF0Adm model.link.names)",
    "_booting : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet (funSignatures LinksWitness.f0Input.funs) bootRet (fun _ args process s => BootEntered.BootEnteredX86 F0.AbiWitness.abiReal literals args process s) obj.text.length",
}
# Fixed binders that are not premises (the run's parameters) and those that are the top theorems'
# own premises under another name; every other fixed binder must be in E2E_OPEN_PREMISES, so a
# stronger premise added to E2E_FIXED alone fails instead of leaving the headline unchanged.
E2E_STRUCTURAL = {"World", "img", "obj", "bootRet", "literals", "model", "prod", "trace"}
E2E_TOP_PREMISE = {"coherent": "coherent", "inFragment": "fragment", "interned": "interned",
                   "linkTable": "linked", "_booting": "booting"}
# Sub-parameters that no CLOSED line may close (lead ruling on #1157): they stay open whatever is
# written, until the named work lands.
E2E_UNCLOSABLE = {
    "compose.traces": "TraceReprTotal abiS holds only once abiS's traceRepr has a source",
}
# Fields that F0 splits into sub-parameters (`-- SPLIT: <field> <theorem>...` in the block): the
# theorems build the field from them, and each sub-parameter is then a parameter of its own, open
# unless closed by `-- CLOSED: <field>.<sub> <theorem>`. Reviewed registry: "witness" sub-parameters
# are data ([W], not counted), "open" ones count in the headline instead of the field.
E2E_SPLITS = {
    "compose": {
        # name -> the parameter's exact text (whitespace normalized), compared like E2E_FIXED
        "witness": {
            "abi": "abi : Sim.MachEv.Abi",
            "prog": "prog : Sim.MachEv.Prog",
            "cert": "cert : Sim.MachRel.Cert",
            "thunkOf": "thunkOf : Nat → Option Sim.MachEv.ThunkKind",
            "unpack": "unpack : BitVec 64 → Option (Nat × Nat × Nat)",
            "exportOf": "exportOf : Nat → Nat → Nat → Option (BitVec 64)",
        },
        "open": {
            # progS's er, the return word beamrt pushes at boot (F0-HAND-WITNESS; META-RT, R-RT-BOOT-RET): a
            # counted open parameter until the wiring PR after #1200 ties it to BootsAtExports' bootRet
            "entryRet": "entryRet : BitVec 64",
            # hopOk is Sim.F0.WitnessStF0.hopOkS hv functional notNonValue: open are B3's three premises
            "hv": "hv : Sim.F0.HeapViewWriteOutside",
            "functional": "functional : Sim.F0.FullReprFunctional",
            "notNonValue": "notNonValue : Sim.F0.FullReprNotNonValue",
            "traces": "traces : Sim.F0.TraceReprTotal Sim.F0.WitnessStF0.abiS",
            "progFuncs": "progFuncs : prog.funcs = Sim.F0.f0Funcs",
            "firstHop": "firstHop : FirstHop (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj Sim.F0.WitnessStF0.abiS (Sim.F0.WitnessStF0.progS entryRet literals) Sim.F0.WitnessStF0.thunkOfS Sim.F0.WitnessStF0.unpackS Sim.F0.WitnessStF0.exportOfS",
            # BootStart is BootEntry.bootStart_of_native of its native side (F0-BOOT's lowered side is proved)
            "bootNative": "bootNative : BootEntry.BootNative entryRet firstHop",
            "firstLocal": "firstLocal : FirstHopLocal firstHop",
        },
        # witness sub-parameter -> the definitions allowed to close it, with the source of their
        # constants. Each must be defined in E2E_WITNESS_FILE (pinned whole by its hash). A definition
        # without a source cannot close (lead ruling on #1157).
        "defs": {
            "prog": {"BeamcProofs.Sim.F0.WitnessStF0.progS": "progS er lits, for every er and lits (not some): the run's selected "
                     "functions (stF0.mach); xret the run's beamc_xret offset (RunData xretOffF0); entryRet the "
                     "parameter er, supplied by META-RT (F0-HAND-WITNESS, R-RT-BOOT-RET); retAddr from the run's steps "
                     "(RetAddr.lean, F0-RETADDR-BYTES); literals the parameter lits, f0_end_to_end's own "
                     "constant data (the one _booting names); funcAt, bifOfKey, consts are the model's own "
                     "choices (F0-HAND-WITNESS, F0_HOP_PREMISES comment)"},
            "cert": {"BeamcProofs.Sim.F0.WitnessStF0.certS": "the run's lowered program (pS = loweredProgram stF0.optimized stF0.low); "
                     "the certificate fcA / fcB / fcC is modelled: F0-HAND-WITNESS (1)"},
            "unpack": {"BeamcProofs.Sim.F0.WitnessStF0.unpackS": "packed_mfa, crates/beamc-core/src/mach_verify/linear/matcher.rs packed_mfa "
                       "(mid | fid << 16 | arity << 32, each <= 0xFFFF); modelled (decoding written by hand): F0-HAND-WITNESS (5)"},
            # sources given by V2 (main bcc17ed5) and checked by V5
            "abi": {"BeamcProofs.Sim.F0.WitnessStF0.abiS": "abiReal (Sim/F0/AbiWitness.lean, pinned): ProcessCtx offsets "
                    "crates/beamc-core/src/abi.rs:95-109 (locked by offset_of! in crates/beamrt/src/process.rs), EXC_* "
                    "abi.rs:122-125, stackGuard exports.rs:875 + abi.rs:118, growExit atom 17 abi.rs:63; traceRepr is "
                    "modelled (no runtime source), which is why traces stays unclosable"},
            "thunkOf": {"BeamcProofs.Sim.F0.WitnessStF0.thunkOfS": "4294967292 = u32::MAX - 3 = ApplyMfaPacked's func_id: "
                        "crates/beamc-core/src/abi_names/native_thunk.rs:30-33,51,64-66 (three thunks after it); emitted "
                        "by mach.rs:3057-3068, decoded by crates/beamrt/src/asm_ctx.rs:3437-3475; modelled (one id): "
                        "F0-HAND-WITNESS (4)"},
            "exportOf": {"BeamcProofs.Sim.F0.WitnessStF0.exportOfS": "none: the runtime resolves a BIF before a "
                         "compiled export (crates/beamrt/src/exports.rs:665-677 lookup_target_miss::<true>), F0's "
                         "external calls are BIFs (bif.rs:4353) and F0 links no NIF (a NIF export is looked up "
                         "first, exports.rs ~1440)"},
        },
    },
}
# The one file whose definitions may close witness sub-parameters (lead ruling on #1157), pinned
# whole by its SHA-256 so everything its closing definitions reach inside it (mfs, pS, stackRootsS,
# fcOf, ...) is pinned too, and the only modules it may import. An imported module that holds data
# the closing definitions reach (abiS := abiReal) is pinned the same way (E2E_PINNED). Any change
# to a pinned file fails the census until its hash is re-registered, which is an interface change:
# lead + independent review, reading the whole file.
E2E_WITNESS_FILE = {
    "path": "BeamcProofs/Sim/F0/WitnessStF0.lean",
    "namespace": "BeamcProofs.Sim.F0.WitnessStF0",
    "sha256": "471cf09e624d05f41bf9245fc4ad84848a78fd005532dd451f4144a93b799f83",  # HEAPWF #2148 (V5; lead approval 12-22 01:43, Fable whole-file review 12-22 01:45): progS takes the constant data as a parameter (progS er lits). Before: nparams #1648 (L1/V2) on #2079: MovesOk with the x_extra pointer load and MachRel.xplace (lead 12-20 13:23); #2079 (lead approval 12-21 07:50): RowCert's tail row is TailMfaRowOk ∨ TailBifDirectRowOk, the witness's two tail rows wrapped in `.inl`. Before: FunT switch #1823 (C2 e7d1d8ec1)
    "imports": {"BeamcProofs.Top.F0.RunData", "BeamcProofs.Top.F0.LinksWitness",
                "BeamcProofs.Sim.F0.Hop", "BeamcProofs.Sim.F0.AbiWitness",
                "BeamcProofs.Sim.F0.RetAddr"},
}
E2E_PINNED = [
    {"path": "BeamcProofs/Sim/F0/AbiWitness.lean",
     "sha256": "9c76ec4d94f124399715247e5815502a64abf0e5fa7ccd56cf95c0c04356e87b",  # nparams #1648: abiOk_real gains xExtraOff / xMaxSmall (AbiOk fields)
     "imports": {"BeamcProofs.Sim.F0.Moves", "BeamcProofs.Sim.MachToIsa.AbiReal"}},
    # abiReal itself (moved out of AbiWitness.lean by #1210 so that the top theorems can name it).
    {"path": "BeamcProofs/Sim/MachToIsa/AbiReal.lean",
     "sha256": "58e15b4f4551d0ae43bfb5e91ae170a1f4b01a5f007c7c77717e295bd1f71425",
     "imports": {"BeamcProofs.Sim.MachEv"}},
    # retAddrX86 / retAddrOf / stepOf (progS.retAddr; review of #1155: unpinned, retAddrOf could
    # become constant 0 without touching the witness file).
    {"path": "BeamcProofs/Sim/F0/RetAddr.lean",
     "sha256": "7ae0109516e9a7ae5aa0c532bd87c8a09059ede45a0e047c5ac41c1f9e3a4b2f",
     "imports": {"BeamcProofs.Top.F0.RunData", "BeamcProofs.Top.F0.RunDataA64"}},
    # f0Lowered (codeS). Re-pinned by FUNINDEX-DEFAULT-DELETE: six translations name `(funIndex := none)`,
    # the deleted default, so the file means the same.
    {"path": "BeamcProofs/Top/F0/LinksWitness.lean",
     "sha256": "520238addc7281b2e770f2ed76573d253cdd82ee7ca61a354bf25a68a96c749d",
     "imports": {"BeamcProofs.Top.F0.RunData", "BeamcProofs.Top.F0.External",
                 "BeamcProofs.Opt.Extracted.CoreToFullSsaExt"}},
]
# Rule (lead, review of #1155): every project module (`BeamcProofs.*`) a pinned file imports is
# pinned itself (E2E_WITNESS_FILE / E2E_PINNED) or registered here with why its content cannot
# change a witness unseen; anything else fails. Library imports (Aeneas, Mathlib, the extracted
# `BeamcCore`) are not project modules. Kinds:
# * "generated": written by `scripts/f0-rundata.sh` from the Rust run and compared by its
#   `--check` (the merge train, when beamc-core, the extracted model or the extraction tools change);
# * "proofs": imported for theorems and properties only: the script checks that no def / abbrev /
#   structure / inductive / instance the module declares is named in a pinned file's def / abbrev
#   bodies;
# * "model": the semantics and pipeline definitions the top theorems are stated with; changing
#   them changes the statement, reviewed as such.
E2E_IMPORT_BASIS = {
    "BeamcProofs.Top.F0.RunData": ("generated", "scripts/f0-rundata.sh --check"),
    "BeamcProofs.Top.F0.RunDataA64": ("generated", "scripts/f0-rundata.sh --check"),
    "BeamcProofs.Sim.F0.Hop": ("proofs", "f0_hop / f0_simulates; brings the MachEv model types"),
    "BeamcProofs.Sim.F0.Moves": ("proofs", "AbiOk, proved of abiReal (abiOk_real)"),
    "BeamcProofs.Sim.MachEv": ("model", "Abi / CtxField: the types abiReal (AbiReal.lean) fills"),
    "BeamcProofs.Top.F0.External": ("model", "linkExternal: the link's imports, as the fields "
                                    "inputLinks / lowLinks state them"),
    "BeamcProofs.Opt.Extracted.CoreToFullSsaExt": ("model", "programExt: the SSA -> FullSsa "
                                                   "translation the fields inputLinks / lowLinks state"),
}
# Fields whose closing on F0 also needs non-emptiness (review of #1151; an empty annotation meets
# them trivially), stated in the proof as this exact `have`, which Lean checks.
E2E_NONEMPTY = {"redsSites": "have redsSitesNonempty : ∃ pc c, obj.redsSites pc = some c :="}
# The conclusion of f0_end_to_end (whitespace normalized) and the head of its proof.
E2E_CONCLUSION = ("∃ source, SourceProgramOf model.link stF0.beam source ∧ "
                  "EndToEndRefines (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model obj source")
E2E_PROOF_HEAD = "RunTrace.sound (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model x86Block trace"
# Instance premises stronger than the top theorems' and not yet weakened to what holds for the real
# runtime: each counts as one open item of the headline until it is replaced.
E2E_OPEN_PREMISES = {
    "linkBuiltins": "linkBuiltins : model.link.builtin 25 34 1 = true ∧ model.link.builtin 25 34 2 = true: "
                    "the runtime registers erlang:get_module_info/1 and /2 (atoms 25 / 34), which F0's "
                    "tail_mfa rows need as .builtin exports of f0LoweredAt model.link (HopRows RowCert); "
                    "an F0 instance premise beyond the top theorems' (replaced linkF0, lead 06:44), the "
                    "same binder as #1191's SourceWitness",
    "arrivals": "arrivals : model.runtime.ArrivalsOk (linkF0Adm model.link.names): the general "
                "statement's LoadsImage.arrivals (SIGNAL-FETCH-COMMUTE, message half; since F2 step 5, "
                "lead 12-15 16:36, it replaced F0-ONE-PROCESS here too): the admitted BIFs answer the "
                "same after an early drain (R-RT-FETCH-LOCAL, TCB-ORACLE); messages and exit signals may "
                "arrive (NO-EXIT-SIGNAL left it on both targets: a certified call ends the process inside it on "
                "a fetched exit, THUNK-RETURN-EXIT). Strictly weaker than the OneProcess it replaced "
                "(Runtime.OneProcess.arrivalsOk, Runtime.arrivalWitness_not_oneProcess, "
                "Runtime.exitWitness_arrivalsOk)",
}


def e2e_pinned(root, entry):
    """The pinned file `entry`, if present, has its registered hash and imports only the listed
    modules. Returns its source (None when absent)."""
    import hashlib
    path = os.path.join(root, entry["path"])
    if not os.path.exists(path):
        return None
    raw = open(path, "rb").read()
    if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
        fail("f0_end_to_end: %s differs from its registered hash (E2E_WITNESS_FILE / E2E_PINNED): "
             "re-registering it is an interface change (lead + independent review of the whole file)"
             % entry["path"])
    src = raw.decode()
    extra = set(re.findall(r"^import\s+(\S+)", src, re.M)) - (entry["imports"] or set())
    if entry["imports"] is not None and extra:
        fail("f0_end_to_end: %s imports unregistered modules: %s" % (entry["path"], sorted(extra)))
    return src


def e2e_decl_names(src):
    """Names of the defs / abbrevs / structures / inductives / instances `src` declares (last
    component)."""
    return set(n.split(".")[-1] for n in re.findall(
        r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
        r"(?:def|abbrev|structure|inductive|class|instance)\s+([A-Za-z_][A-Za-z0-9_.'!?]*)",
        src, re.M))


def e2e_def_bodies(src):
    """The text of `src`'s def / abbrev declarations (up to the next top-level declaration)."""
    starts = [m.start() for m in re.finditer(
        r"^(?:@\[|/--|(?:private |protected |noncomputable )*(?:def|abbrev|theorem|lemma|"
        r"structure|inductive|instance|class|example|namespace|end|section|open|set_option|#)\b)",
        src, re.M)] + [len(src)]
    out = []
    for a, b in zip(starts, starts[1:]):
        chunk = src[a:b]
        if re.match(r"(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev)\b", chunk):
            out.append(re.sub(r"--[^\n]*", "", chunk))
    return "\n".join(out)


def e2e_witness_file(root):
    """E2E_WITNESS_FILE's source (None when absent, before it lands), every pinned file checked,
    and every project import of a pinned file pinned or registered in E2E_IMPORT_BASIS."""
    src = e2e_pinned(root, E2E_WITNESS_FILE)
    pinned_src = {E2E_WITNESS_FILE["path"]: src} if src is not None else {}
    for entry in E2E_PINNED:
        s = e2e_pinned(root, entry)
        if s is None:
            fail("f0_end_to_end: pinned %s not found" % entry["path"])
        pinned_src[entry["path"]] = s
    pinned_mods = {e["path"][:-len(".lean")].replace("/", ".")
                   for e in [E2E_WITNESS_FILE] + E2E_PINNED}
    for path, s in pinned_src.items():
        bodies = e2e_def_bodies(s)
        for mod in re.findall(r"^import\s+(\S+)", s, re.M):
            if not mod.startswith("BeamcProofs.") or mod in pinned_mods:
                continue
            if mod not in E2E_IMPORT_BASIS:
                fail("f0_end_to_end: pinned %s imports %s, a project module neither pinned "
                     "(E2E_PINNED) nor registered in E2E_IMPORT_BASIS" % (path, mod))
            kind, _ = E2E_IMPORT_BASIS[mod]
            if kind == "proofs":
                mpath = os.path.join(root, mod.replace(".", "/") + ".lean")
                if not os.path.exists(mpath):
                    fail("f0_end_to_end: E2E_IMPORT_BASIS module %s not found" % mod)
                used = sorted(n for n in e2e_decl_names(open(mpath).read())
                              if re.search(r"(?<![A-Za-z0-9_.'])(?:[A-Za-z0-9_]+\.)*%s(?![A-Za-z0-9_'])"
                                           % re.escape(n), bodies))
                if used:
                    fail("f0_end_to_end: pinned %s's definitions use %s from %s, registered as "
                         "proofs only: pin %s instead" % (path, used, mod, mod))
    return src


def e2e_witness_def(root, qualified):
    """The closing definition `qualified` is a def / abbrev of E2E_WITNESS_FILE."""
    src = e2e_witness_file(root)
    ns, short = qualified.rsplit(".", 1)
    if src is None or ns != E2E_WITNESS_FILE["namespace"]:
        fail("f0_end_to_end: %s is not in %s" % (qualified, E2E_WITNESS_FILE["path"]))
    if not re.search(r"^namespace %s\s*$" % re.escape(ns), src, re.M) or \
       not re.search(r"^(?:noncomputable )?(?:def|abbrev) %s\b" % re.escape(short), src, re.M):
        fail("f0_end_to_end: definition %s not found in %s" % (qualified, E2E_WITNESS_FILE["path"]))

def f0_end_to_end(root, census):
    """The headline (lead ruling of the 12-hour review): the [O] / [G] fields of OpenObligations
    and BackendParts that `f0_end_to_end` (Top/F0/EndToEnd.lean), the top theorem on the F0 sample
    under F0-RUN-TRACE, still takes as parameters. Read from the whole binder list: outside the
    `-- OPEN-FIELDS-BEGIN` / `-- OPEN-FIELDS-END` block only the run, the model and the premises
    (E2E_FIXED) may appear; inside it, one `(field : ...)` per group. A field closed on F0 is
    recorded in the block as `-- CLOSED: <field> <theorem>`, and the theorem must occur in the
    proof. Open + closed must be exactly the [O] / [G] fields of the two structures."""
    path = root + "/BeamcProofs/Top/F0/EndToEnd.lean"
    if not os.path.exists(path):
        fail("Top/F0/EndToEnd.lean (f0_end_to_end) not found")
    e2e_witness_file(root)  # pinned files are checked whether or not a witness is closed
    src = open(path).read()
    if re.search(r"^\s*variable\b", src, re.M):
        fail("Top/F0/EndToEnd.lean: no `variable` (every parameter must be a binder of f0_end_to_end)")
    m = re.search(r"^theorem f0_end_to_end\b(.*?)^    :\s*$(.*?)\n(?=\S)", src, re.S | re.M)
    if not m:
        fail("Top/F0/EndToEnd.lean: theorem f0_end_to_end with its conclusion on a line `    :` not found")
    binders, rest = m.group(1), m.group(2)
    blk = re.search(r"-- OPEN-FIELDS-BEGIN\n(.*?)\n\s*-- OPEN-FIELDS-END", binders, re.S)
    if not blk:
        fail("Top/F0/EndToEnd.lean: no OPEN-FIELDS-BEGIN / OPEN-FIELDS-END block")
    inside = (blk.start(1), blk.end(1))
    tags = {f[1]: f[2] for g in ("OpenObligations", "BackendParts") for f in census[g]}
    owed = {n for n, t in tags.items() if t in "OG"}
    open_, wit, fixed_seen, split_params = [], [], set(), []
    for opener, body, pos in _binder_groups(binders):
        nm = re.match(r"^\s*([A-Za-z_][A-Za-z_0-9']*(?:\s+[A-Za-z_][A-Za-z_0-9']*)*)\s*:", body)
        names = nm.group(1).split() if nm else []
        if inside[0] <= pos < inside[1]:
            if opener != "(" or len(names) != 1:
                fail("f0_end_to_end: the open-field block takes one `(field : ...)` per group, got %s%s"
                     % (opener, body.strip()[:40]))
            n = names[0]
            sub = [(f, k) for f, d in E2E_SPLITS.items() for k in ("witness", "open") if n in d[k]]
            if sub:
                f, k = sub[0]
                if " ".join(body.split()) != E2E_SPLITS[f][k][n]:
                    fail("f0_end_to_end: split sub-parameter `%s` differs from its registered text in E2E_SPLITS"
                         % " ".join(body.split())[:90])
                split_params.append((f, n, k))
                continue
            if n not in tags:
                fail("f0_end_to_end: parameter %s is not a field of OpenObligations / BackendParts"
                     " nor a registered split sub-parameter (E2E_SPLITS)" % n)
            (open_ if tags[n] in "OG" else wit).append(n)
        else:
            text = " ".join(body.split())
            if text not in E2E_FIXED:
                fail("f0_end_to_end: binder `%s` outside the open-field block is not one of the fixed binders (E2E_FIXED)" % text[:80])
            fixed_seen.add(text)
    for text in E2E_FIXED:
        for n in text.split(":")[0].split():
            if n in E2E_STRUCTURAL or n in E2E_OPEN_PREMISES:
                continue
            if E2E_TOP_PREMISE.get(n) not in THEOREM_BINDERS:
                fail("f0_end_to_end: fixed binder %s is neither a top-theorem premise (E2E_TOP_PREMISE, "
                     "registered in THEOREM_BINDERS) nor an instance premise counted open (E2E_OPEN_PREMISES)" % n)
    if fixed_seen != E2E_FIXED:
        fail("f0_end_to_end: fixed binders missing: %s" % sorted(E2E_FIXED - fixed_seen))
    code = re.sub(r"/-.*?-/", " ", rest, flags=re.S)
    code = re.sub(r"--[^\n]*", " ", code)
    # names the theorem itself uses: its binders' types and its proof, comments stripped
    used = re.sub(r"--[^\n]*", " ", re.sub(r"/-.*?-/", " ", binders, flags=re.S)) + " " + code
    # The conclusion is the registered one, and the proof is RunTrace.sound on the run (optionally
    # after the non-emptiness `have` of E2E_NONEMPTY, which the proof must then use).
    concl, sep, proof = code.partition(":=")
    if not sep or " ".join(concl.split()) != E2E_CONCLUSION:
        fail("f0_end_to_end: the conclusion differs from E2E_CONCLUSION")
    pnorm = " ".join(proof.split())
    have = " ".join(E2E_NONEMPTY["redsSites"].split())
    has_have = pnorm.startswith(have)
    if has_have:
        call = pnorm.find(E2E_PROOF_HEAD)
        if call < 0 or "redsSitesNonempty" not in pnorm[call:]:
            fail("f0_end_to_end: the non-emptiness `have` must be followed by %s ... using redsSitesNonempty" % E2E_PROOF_HEAD)
    elif not pnorm.startswith(E2E_PROOF_HEAD):
        fail("f0_end_to_end: the proof must be `%s ...`" % E2E_PROOF_HEAD)
    closed = {}
    for c in re.finditer(r"^\s*-- CLOSED: (\S+) (\S+)\s*$", blk.group(1), re.M):
        field, thm = c.group(1), c.group(2)
        # redsSites is stated on the model's annotation obj.redsSites, which the empty annotation
        # meets trivially: closing it also needs a theorem that the F0 annotation is non-empty.
        if field in E2E_NONEMPTY and not has_have:
            fail("f0_end_to_end: CLOSED %s needs the proof to start with the Lean `have` `%s`"
                 % (field, E2E_NONEMPTY[field]))
        # a field closed by a theorem: the field's value in the structure is it applied (`field := (?thm ...`),
        # or a one-line tactic block whose last tactic is `exact thm ...`
        if "." not in field and not re.search(r"(?<![\w.])%s := (?:by [^\n]*?(?:^|; )exact )?\(?%s(?![\w.'])[^;\n]*$"
                                               % (re.escape(field), re.escape(thm)), proof, re.M):
            fail("f0_end_to_end: CLOSED %s: the proof does not fill `%s :=` with %s" % (field, field, thm))
        base_field = field.split(".")[0]
        if field not in owed and not ("." in field and base_field in E2E_SPLITS
                                      and field.split(".", 1)[1] in list(E2E_SPLITS[base_field]["witness"]) + list(E2E_SPLITS[base_field]["open"])):
            fail("f0_end_to_end: CLOSED %s is not an [O] / [G] field or a registered split sub-parameter" % field)
        if not re.search(r"(?<![\w.])%s(?![\w'])" % re.escape(thm), used) or thm in open_ + wit:
            fail("f0_end_to_end: CLOSED %s names %s, which the proof does not use" % (field, thm))
        closed[field] = thm
    split = {}
    for c in re.finditer(r"^\s*-- SPLIT: (\S+)((?: \S+)+)\s*$", blk.group(1), re.M):
        field, thms = c.group(1), c.group(2).split()
        if field not in E2E_SPLITS or field not in owed:
            fail("f0_end_to_end: SPLIT %s is not a registered split of an [O] / [G] field" % field)
        for thm in thms:
            if not re.search(r"(?<![\w.])%s(?![\w'])" % re.escape(thm), code):
                fail("f0_end_to_end: SPLIT %s names %s, which the proof does not use" % (field, thm))
        split[field] = " ".join(thms)
    sub_open = []
    for field in split:
        given = {n for f, n, _ in split_params if f == field}
        for kind in ("witness", "open"):
            for n in E2E_SPLITS[field][kind]:
                key = "%s.%s" % (field, n)
                if n not in given and key not in closed:
                    fail("f0_end_to_end: split %s: sub-parameter %s is neither a parameter nor CLOSED" % (field, n))
                # a "witness" sub-parameter left as a parameter counts open too: it closes only by a
                # CLOSED line naming a definition / theorem on stF0's data (lead ruling).
                if n in given:
                    sub_open.append(key)
    stray = [n for f, n, _ in split_params if f not in split]
    if stray:
        fail("f0_end_to_end: split sub-parameters %s without their SPLIT line" % stray)
    for key in [k for k in closed if "." in k]:
        field, sub_name = key.split(".", 1)
        if field not in split:
            fail("f0_end_to_end: CLOSED %s without its SPLIT line" % key)
        if sub_name in E2E_SPLITS[field]["witness"]:
            allowed = E2E_SPLITS[field]["defs"].get(sub_name, {})
            full = [q for q in allowed if q.endswith("." + closed[key]) or q == closed[key]]
            if len(full) != 1:
                fail("f0_end_to_end: CLOSED %s names %s, not a definition registered for it in E2E_SPLITS"
                     % (key, closed[key]))
            e2e_witness_def(root, full[0])
        if key in E2E_UNCLOSABLE:
            fail("f0_end_to_end: %s cannot be closed: %s" % (key, E2E_UNCLOSABLE[key]))
    open_ = open_ + sub_open
    split_open = sorted(f for f in split if any(k.startswith(f + ".") for k in sub_open))
    dup = (set(open_) & set(closed)) | {n for n in open_ if open_.count(n) > 1}
    if dup:
        fail("f0_end_to_end: fields both open and closed, or twice: %s" % sorted(dup))
    fields_open = {n for n in open_ if "." not in n}
    fields_closed = {n for n in closed if "." not in n}
    if fields_open | fields_closed | set(split) != owed or (fields_open | fields_closed) & set(split):
        fail("f0_end_to_end: open (%d) + closed (%d) fields are not the %d [O] / [G] fields of OpenObligations"
             " / BackendParts (split: %s); missing %s, extra %s" % (len(fields_open), len(fields_closed), len(owed),
                                                       sorted(split), sorted(owed - fields_open - fields_closed - set(split)),
                                                       sorted((fields_open | fields_closed) - owed)))
    return open_, wit, closed, split_open

def runtrace_fields(root):
    """The field names of `structure RunTrace` (Top/F0/RunTrace.lean), checked against
    RUNTRACE_FIELDS: the same set, each with a status."""
    src = open(os.path.join(root, "BeamcProofs/Top/F0/RunTrace.lean"), encoding="utf-8").read()
    m = re.search(r"^structure RunTrace\b.*?\bwhere\n(.*?)(?=^\S)", src, re.S | re.M)
    if not m:
        fail("Top/F0/RunTrace.lean: no `structure RunTrace ... where`")
    names = re.findall(r"^  ([a-zA-Z_][A-Za-z0-9_']*) :", m.group(1), re.M)
    if sorted(names) != sorted(RUNTRACE_FIELDS):
        fail("RUNTRACE_FIELDS must name exactly the fields of RunTrace: %s (has %s)"
             % (", ".join(names), ", ".join(sorted(RUNTRACE_FIELDS))))
    bad = [n for n in names if RUNTRACE_FIELDS[n][0] not in ("landed", "partial", "not landed")]
    if bad:
        fail("RUNTRACE_FIELDS status must be landed / partial / not landed: %s" % ", ".join(bad))
    return names


def main(obligations_file):
    obligations_file = os.path.abspath(obligations_file)
    src = open(obligations_file).read()
    root = obligations_file.rsplit("/BeamcProofs/", 1)[0]
    census = {g: fields(src, g) for g in ALL}
    flat = [f for g in GROUPS for f in census[g]]
    count = lambda t: [f for f in flat if f[2] == t]
    obl, sub, wit = count("O"), count("G"), count("W")
    deliver = census["BackendSim"]

    print("== Lean census (mechanical) ==")
    print("obligation fields [O]: %d   sub-goals [G]: %d   witnesses [W]: %d   compose deliverables [D]: %d"
          % (len(obl), len(sub), len(wit), len(deliver)))
    for g in GROUPS:
        fs = census[g]
        print("  %-20s [O] %2d  [G] %2d  [W] %2d" % (
            g, sum(f[2] == "O" for f in fs), sum(f[2] == "G" for f in fs), sum(f[2] == "W" for f in fs)))
    for f in obl:
        print("  O %-20s %-18s %-24s %s" % (f[0], f[1], f[3], f[4]))
    for f in sub:
        print("  G %-20s %-18s %-24s %s" % (f[0], f[1], f[3], f[4]))
    for f in deliver:
        print("  D %-20s %-18s %s" % (f[0], f[1], f[4]))
    for f in wit:
        print("  W %-20s %-18s %s" % (f[0], f[1], f[4]))

    ctors, covered = mach_ops(root)
    premises = input_premises(root)
    effect = effect_ops(root)
    fragment, fragment_decided = fragment_fields(root)
    env_ops = effect_ops(root, "EnvEffectOp")
    parts = [set(effect), set(env_ops), set(MACH_CONTROL), set(MACH_EVENT_OPS), set(MACH_DATA_NO_EFFECT)]
    if sum(len(x) for x in parts) != len(ctors) or set().union(*parts) != set(ctors):
        fail("MachOp split (EffectOp / EnvEffectOp / control / MachEv / no effOp meaning) is not a partition of %s"
             % " ".join(ctors))
    opaque_rules = encode_opaque_rules(root)
    malformed = spec_malformed(root)
    known = known_classes(root)
    runtime_known = runtime_classes(root)

    expanded = {"compose", "driver"} | {f[1] for f in census["OptimizerParts"]}
    plain = [f for f in obl if f[1] not in expanded]
    weighted = {f[1] for f in plain} | {f[1] for f in deliver}
    stale = sorted(set(WEIGHTS) - weighted)
    if stale:
        fail("WEIGHTS names fields that are not counted [O] / [D] fields: %s" % ", ".join(stale))
    weight = lambda name: WEIGHTS.get(name, (1, ""))[0]
    # BACKEND-COMPOSE's [D] deliverables the headline proves (lead 12-18 10:21, V5): BackendSim's simulates /
    # progress are fields of Stmt.compose, which compose_all proves on the F0 route (endToEnd_all := ...
    # generalObligations, compose := compose_all; 0 axioms beyond the three standard ones). Not counted.
    proved_deliver = {"simulates", "progress"}
    unknown = sorted(proved_deliver - {f[1] for f in deliver})
    if unknown:
        fail("proved_deliver names fields that are not BackendSim [D] fields: %s" % ", ".join(unknown))
    open_deliver = [f for f in deliver if f[1] not in proved_deliver]
    # Env-premise ops the headline covers by instance on an ISA (lead 12-18 10:21, V5): on x86-64 the first hop takes
    # DivRem / LeaSym / PrimDesc / FloatNeg under the instance's env (Top/NativeDispatchX86.lean:386-388 envOp_plan with
    # X86OpFacts.envLayout / envConsts :84-90; Top/NativeInstX86.lean:40-47 x86ConstsOf; Top/NativeStmtX86.lean:160
    # leaSym_instX86; all reachable from endToEnd_all). The AArch64 half stays (A64, paused).
    env_instance_isas = {"x86_64"}
    env_open_isas = [isa for isa in covered if isa not in env_instance_isas]
    layers = [
        ("top-level [O] fields, weighted (%d fields)" % len(plain), sum(weight(f[1]) for f in plain),
         "fields mechanical, weights from WEIGHTS"),
        ("BACKEND-COMPOSE: [D] deliverables not proved by the headline, weighted (%d fields; proved: %s)"
         % (len(open_deliver), " ".join(sorted(proved_deliver)) or "-"),
         sum(weight(f[1]) for f in open_deliver),
         "fields mechanical, weights from WEIGHTS; the proved set is marked by hand (lead 12-18 10:21) and checked to be [D] fields"),
        ("SCOPE-CUTSWITCH: what the CUT headline still lacks (composeCut_of premises, #1663 CutPremises open fields)",
         len(CUT_COMPOSE_PREMISES), "non-mechanical"),
        ("BACKEND-COMPOSE: premises not statable on main", len(COMPOSE_PREMISES), "non-mechanical"),
        ("ENCODE: EffectOp ops x ISA without a block lemma (%s)" % ", ".join(
            "%s %d/%d" % (isa, len([o for o in effect if o in c]), len(effect)) for isa, c in covered.items()),
         sum(len([o for o in effect if o not in c]) for c in covered.values()),
         "mechanical (EffectOp from Top/Obligations.lean, lemmas from Encoded* (Frag* before V1.2a))"),
        ("Mach data ops with an env-premise block lemma, not yet taken by Top's block x ISA (%s; ISAs: %s; covered by"
         " instance: %s)" % (" ".join(env_ops), " ".join(env_open_isas) or "-", " ".join(sorted(env_instance_isas))),
         len(env_ops) * len(env_open_isas), "mechanical (EnvEffectOp from Top/Obligations.lean)"),
        ("Mach data ops without an effOp meaning x ISA (%s)" % " ".join(MACH_DATA_NO_EFFECT),
         len(MACH_DATA_NO_EFFECT) * len(covered), "mechanical (constructor partition)"),
        ("MachEv (G1) byte facts: call / runtime / frame ops x ISA without ISA lemmas (%s)" % ", ".join(
            "%s %d/%d" % (isa, len(EV_COVERED.get(isa, [])), len(MACH_EVENT_OPS)) for isa in covered),
         sum(len(MACH_EVENT_OPS) - len(EV_COVERED.get(isa, [])) for isa in covered),
         "mechanical (constructor partition, lemmas from EncodedEv*)"),
        ("ENCODE gaps of the production encoder (branch relaxation, fusion, lemma side conditions)",
         len(ENCODE_GAPS), "non-mechanical"),
        ("optimizer: input premises of proved passes (Top/OptimizerInputs.lean)", len(premises),
         "mechanical"),
        ("optimizer: 7 Route B validators + forward wiring", len(OPTIMIZER_ITEMS), "non-mechanical"),
        ("optimizer: items absorbed by the stage instances (OPT-BLOCK, OPT-OUT-LINK x4, RESUME-SCOPE by family x10)",
         len(OPTIMIZER_ABSORBED), "non-mechanical"),
        ("OPT-EXT: optimizer pass theorems restricted to reference programs", len(OPT_EXT_ITEMS),
         "non-mechanical, rows with file:line"),
        ("lower_rt: stages the certified build rejects or skips (L1, L4, L6b and their lowLinks forms), and lower-side proofs only the default build owes",
         len(LOWER_DEFAULT_ONLY), "non-mechanical, rows with the certified-build basis"),
        (LIFT_BRIDGE.split(":")[0] + ": caughtCall encoding bridge (next to liftHop)", 1, "non-mechanical"),
        ("DRIVER", len(DRIVER_ITEMS), "non-mechanical"),
        ("SCOPE-VERIFY: validators the conclusion relies on that are off by default", len(SCOPE_VERIFY), "non-mechanical"),
        ("SCOPE-FRAGMENT: InFragment fields the certified build does not decide (reference semantics fragment)", len(fragment), "mechanical (fields of InFragmentRest, Top/FragmentDecide.lean)"),
        ("SPEC-MISMATCH: Lean semantics disagrees with production", len(SPEC_MISMATCH), "non-mechanical"),
        ("FAILSTOP: fail-stop model gaps", len(FAILSTOP_GAPS), "non-mechanical"),
        ("F0-HOP: named premises of the F0 hops (native -> MachEv, MachEv -> FullSsa)", len(F0_HOP_PREMISES), "non-mechanical"),
        ("PER-PROCESS: whole-system properties the per-process conclusion does not give", len(PER_PROCESS_GAPS), "non-mechanical"),
        ("SPEC-OTP: known spec / OTP disagreement classes (SpecFuzz known*.tsv, %d cases)" % sum(n for _, n in known),
         len(known) + len(SPEC_OTP_PENDING),
         "mechanical (classes of known*.tsv) + %d pending (by hand)" % len(SPEC_OTP_PENDING)),
        ("RT-OTP: beamc disagrees with both the spec and OTP (runtime / compiler bug; owner RC, #1001) "
         "(module-level known*.tsv rows with Lean = OTP, %d cases)" % sum(n for _, n in runtime_known),
         len(runtime_known), "mechanical (classes of the Lean = OTP != beamc rows of known*.tsv)"),
        ("SPEC-UNMODELED: spec gaps that make a step stuck, not yet split into undefined / unmodeled (%d textual .malformed occurrences)"
         % sum(n for _, n in malformed), 1, "mechanical count, one row"),
        ("IMAGE-DATA: compiler data sections outside Image", 1, "non-mechanical"),
        ("RT-RECVWAIT: native wait agrees with Runtime.wait, one fetch read with runtime.expired (moved out of TCB-ORACLE)", 1, "non-mechanical"),
        ("BOOT-CLOSURE: processes started with a closure value (spawn/1, spawn/3 with a fun)", 1,
         "non-mechanical"),
        ("META removable by extraction", len(META_REMOVABLE), "non-mechanical"),
        ("encode opaque rules: verify_encoded checks by calling production code (owner B2; closes"
         " when the rule becomes a checker-owned sequence or an extraction; consumed by V1.9)",
         len(opaque_rules), "mechanical (OPAQUE_RULES in scripts/check-verify-extractable.sh)"),
    ]
    for x in DEFAULT_BUILD_LAYERS:
        if len([1 for label, _, _ in layers if label.startswith(x)]) != 1:
            fail("DEFAULT_BUILD_LAYERS entry %r does not match exactly one layer" % x)
    default_layers = [l for l in layers if any(l[0].startswith(x) for x in DEFAULT_BUILD_LAYERS)]
    layers = [l for l in layers if l not in default_layers]
    total = sum(n for _, n, _ in layers)
    default_total = sum(n for _, n, _ in default_layers)
    fields_total = len(plain) + len(open_deliver)
    print("\n== Open items, layered (scoreboard) ==")
    print("OPEN TOTAL (weighted, authoritative; certified build): %d   FIELDS (Lean fields and rows,"
          " mechanical; without the optimizer input premise rows): %d" % (total, fields_total))
    print("DEFAULT-BUILD (owed only by a build that runs a stage the certified build skips or rejects;"
          " outside the certified build by SCOPE-PROOFMODE, a scope choice, not progress): %d"
          "   (optimizer input premise rows: %d)"
          % (default_total, len(premises)))
    print("OPEN TOTAL + DEFAULT-BUILD (comparable with the totals before the split): %d"
          % (total + default_total))
    binders = theorem_binders(root)
    premises_list = [b for b in binders if THEOREM_BINDERS[b][0] == "premise"]
    print("ASSUMED-DRIVER (driver assertions argued and tested, not proved in Lean): %d   TCB (trusted, permanent): %d"
          % (len(ASSUMED_DRIVER), len(TCB)))
    trusted_ids = {i for i, _ in TCB} | {i for i, _ in META_REMOVABLE}
    for row in TCB_UNTESTED:
        if len(row) != 3 or row[1] not in trusted_ids:
            fail("TCB_UNTESTED %s: rows are [id, the TCB / META row it is part of, what checks nothing and "
                 "what closes it]; %r is not a TCB or META_REMOVABLE id" % (row[0], row[1] if len(row) > 1 else None))
    print("TCB-UNTESTED (trusted clauses no executable differential checks; not in OPEN TOTAL): %d"
          % len(TCB_UNTESTED))
    for row in HELLO_VACUOUS:
        if len(row) != 5 or not all(isinstance(x, str) and x for x in row):
            fail("HELLO_VACUOUS %s: rows are [id, what fails for hello88, owner, closes, evidence]" % (row[0],))
    untested_ids = [r[0] for r in TCB_UNTESTED]
    for i, _ in HELLO_VACUOUS_EXCLUDED:
        if i not in untested_ids:
            fail("HELLO_VACUOUS_EXCLUDED %s is not a TCB_UNTESTED id" % i)
    hv_untested = [i for i in untested_ids if i not in {i for i, _ in HELLO_VACUOUS_EXCLUDED}]
    print("HELLO-VACUOUS (rows false for hello88's real run or making the headline vacuous for it; lead 12-15: "
          "the milestone needs b1 = yes and 0): %d   (%s; + %d TCB-UNTESTED, fail closed)"
          % (len(HELLO_VACUOUS) + len(hv_untested), " ".join(r[0] for r in HELLO_VACUOUS), len(hv_untested)))
    print("SCOPE (statements of what the conclusion leaves out by choice; not in OPEN TOTAL): %d   (%s)"
          % (len(SCOPE_STATEMENTS), " ".join(x.split(" ", 1)[0] for x in SCOPE_STATEMENTS)))
    rt_fields = runtrace_fields(root)
    print("RUNTRACE FIELDS (fields of the F0-RUN-TRACE premise by the status of their --check line): %d   (%s)"
          % (len(rt_fields), ", ".join("%s %d" % (k, sum(RUNTRACE_FIELDS[n][0] == k for n in rt_fields))
                                       for k in ("landed", "partial", "not landed"))))
    if any(RUNTRACE_FIELDS.get(n, ["not landed"])[0] != "landed" for n in ("ran", "compiled", "agrees")):
        print("  *All GATE (from LIFT-REAL-NONEMPTY, its real-object half): no *All row counts as closed"
              " until ran / compiled / agrees are landed (a CertifiedRun on a real object)")
    print("PREMISES (explicit premises of the top theorems, guaranteed outside the proof): %d"
          % (len(premises_list) + len(CONCLUSION_PREMISES)))
    evidence_check(root)
    premise_names = premises_list + [k for k, _ in CONCLUSION_PREMISES]
    if sorted(PREMISE_EVIDENCE) != sorted(premise_names):
        fail("PREMISE_EVIDENCE must name exactly the premises: %s" % ", ".join(premise_names))
    print("PREMISES witnessed on a real object (R10): %d / %d" % (
        sum(PREMISE_EVIDENCE[k][0] is not None for k in premise_names), len(premise_names)))
    proved = (["ENCODE %s %s" % (isa, o) for isa, c in covered.items() for o in effect if o in c]
              + ["ENCODE-ENV %s %s" % (isa, o) for isa in covered for o in env_ops if o in PATCHED.get(isa, [])]
              + ["MACHEV %s %s" % (isa, o) for isa in covered for o in EV_COVERED.get(isa, [])]
              + ["FIELD %s" % f for f in PROVED_FIELDS])
    stale_ev = sorted(k for k in EVIDENCE if not k.startswith("SPINE ") and k not in proved)
    if stale_ev:
        fail("EVIDENCE names rows that are not proved rows: %s" % ", ".join(stale_ev))
    ev = lambda k: EVIDENCE.get(k, (None, None))
    full = [k for k in proved if ev(k)[0] is not None and ev(k)[1] is not None]
    e2e_open, e2e_wit, e2e_closed, e2e_split_open = f0_end_to_end(root, census)
    fields_open = [n for n in e2e_open if "." not in n] + e2e_split_open
    fields_closed = [n for n in e2e_closed if "." not in n]
    print("F0 END TO END (headline; f0_end_to_end under F0-RUN-TRACE, 0 = the F0 instance is done): %d by field, %d expanded"
          "   (fields %d open of %d, closed on F0: %d; split fields' open sub-parameters: %d; instance premises: %d; [W] parameters, not counted: %d)"
          % (len(fields_open) + len(E2E_OPEN_PREMISES), len(e2e_open) + len(E2E_OPEN_PREMISES),
             len(fields_open), len(fields_open) + len(fields_closed), len(fields_closed),
             len(e2e_open) - len(fields_open) + len(e2e_split_open), len(E2E_OPEN_PREMISES), len(e2e_wit)))
    print("  open: " + " ".join(e2e_open + sorted(E2E_OPEN_PREMISES)))
    for k, v in sorted(E2E_OPEN_PREMISES.items()):
        print("  instance premise %s: %s" % (k, v))
    if e2e_closed:
        print("  closed: " + " ".join("%s (%s)" % kv for kv in sorted(e2e_closed.items())))
    print("PROVED ROWS witnessed and on-path (R10 / R11; per-op lemma rows, side evidence, not the headline): %d / %d   (witnessed %d, on-path %d)"
          % (len(full), len(proved), sum(ev(k)[0] is not None for k in proved), sum(ev(k)[1] is not None for k in proved)))
    print("(sub-goals, not counted: %d)" % len(sub))
    for label, n, kind in layers:
        print("  %3d  %-70s [%s]" % (n, label, kind))
    print("  DEFAULT-BUILD layers (not in OPEN TOTAL):")
    for label, n, kind in default_layers:
        print("  %3d  %-70s [%s]" % (n, label, kind))
    field_names = {f[1] for f in plain + deliver}
    missing = [x for x in SPINE_FIELDS if x not in field_names]
    if missing:
        fail("SPINE_FIELDS names fields that are not counted: %s" % ", ".join(missing))
    spine_fields = sum(weight(f[1]) for f in plain + open_deliver if f[1] in SPINE_FIELDS)
    spine_layers = 0
    for x in SPINE_LAYERS:
        hits = [n for label, n, _ in layers if x in label]
        if len(hits) != 1:
            fail("SPINE_LAYERS entry %r matches %d layers, not exactly one" % (x, len(hits)))
        spine_layers += hits[0]
    spine = spine_fields + spine_layers
    print("\n  SPINE %d / LEAF %d  (spine: %s, %s; %s)" % (
        spine, total - spine, ", ".join(SPINE_FIELDS), ", ".join(SPINE_LAYERS), SPINE_CLOSURE))
    print("\n  top-level [O] fields:")
    for f in plain + deliver:
        big = LARGE.get(f[1])
        w, why = WEIGHTS.get(f[1], (1, ""))
        if f[1] in proved_deliver:
            w, why = 0, "proved by compose_all on the F0 route; the CUT build owes it again: SCOPE-CUTSWITCH premises"
        print("    %-18s %-24s weight %d%s%s" % (f[1], f[3], w, (" (" + why + ")") if why else "",
                                                ("  LARGE: " + big) if big else ""))
    print("  evidence (witnessed / on-path; 'no' = not shown):")
    for k in [("SPINE %s" % f) for f in SPINE_FIELDS] + proved:
        w, p_ = ev(k)
        print("    %-34s witnessed: %-40s on-path: %s" % (k, w or "no", p_ or "no"))
    print("  BACKEND-COMPOSE premises:")
    for p in COMPOSE_PREMISES:
        print("    " + p)
    print("  EffectOp ops without a block lemma:")
    for isa, c in covered.items():
        print("    %-8s %s" % (isa, " ".join(x for x in effect if x not in c) or "-"))
    print("  env-premise ops (block lemma enabled by the Mach env agreeing with the image; EncodedPatched*):")
    for isa in covered:
        have = PATCHED.get(isa, [])
        print("    %-8s with lemma: %s; without: %s" % (isa, " ".join(o for o in env_ops if o in have) or "-",
              " ".join(o for o in env_ops if o not in have) or "-"))
    print("  data ops without an effOp meaning (per ISA): " + " ".join(MACH_DATA_NO_EFFECT))
    for isa in covered:
        print("  MachEv byte facts %-8s with lemma: %s; without: %s" % (isa,
              " ".join(EV_COVERED.get(isa, [])) or "-",
              " ".join(o for o in MACH_EVENT_OPS if o not in EV_COVERED.get(isa, [])) or "-"))
    print("  ENCODE gaps:")
    for p in ENCODE_GAPS:
        print("    " + p)
    print("  optimizer input premises (Top/OptimizerInputs.lean):")
    for row, name, subject in premises:
        print("    row %-3s %-70s %s  [owner: %s]" % (row, name, subject, INPUT_OWNERS.get(row, "K2")))
    print("  optimizer items:")
    for p in OPTIMIZER_ITEMS:
        print("    " + p)
    print("  OPT-EXT rows:")
    for name, kind, where in OPT_EXT_ITEMS:
        print("    %-46s [%s] %s" % (name, kind, where))
    print("  " + LIFT_BRIDGE)
    print("  DRIVER items:")
    for p in DRIVER_ITEMS:
        print("    " + p)
    print("  SCOPE-FRAGMENT rows (InFragmentRest fields):")
    for f in fragment:
        print("    %-16s %s" % (f, SCOPE_FRAGMENT_OWNERS[f]))
    print("  InFragment fields decided by the certified build (CompileSpec.inFragment_decided, not counted):")
    for f in fragment_decided:
        print("    %-16s %s" % (f, SCOPE_FRAGMENT_OWNERS[f]))
    print("  SCOPE-VERIFY items:")
    for p in SCOPE_VERIFY:
        print("    " + p)
    print("  SCOPE-REJECT (inputs the certified build rejects; coverage, not in OPEN TOTAL): %d"
          % len(SCOPE_REJECT))
    for p in SCOPE_REJECT:
        print("    " + p)
    print("  SPEC-MISMATCH items:")
    for p in SPEC_MISMATCH:
        print("    " + p)
    print("  SCOPE-CUTSWITCH: what the CUT headline still lacks:")
    for p in CUT_COMPOSE_PREMISES:
        print("    " + p)
    print("  FAILSTOP items:")
    for p in FAILSTOP_GAPS:
        print("    " + p)
    print("  F0-HOP premises:")
    for p in F0_HOP_PREMISES:
        print("    " + p)
    print("  PER-PROCESS gaps:")
    for p in PER_PROCESS_GAPS:
        print("    " + p)
    print("  SPEC-OTP classes (owner F-B; a class closes when known.tsv has no case of it):")
    for cls, n in known:
        print("    %4d  %s" % (n, cls))
    for _, p in SPEC_OTP_PENDING:
        print("     pending  " + p)
    print("  RT-OTP classes (owner RC, #1001; a class closes when no known*.tsv row of it is left):")
    for cls, n in runtime_known:
        print("    %4d  %s" % (n, cls))
    print("  SPEC-UNMODELED (textual .malformed occurrences per file, not producing sites; see SPEC_MALFORMED_DIR):")
    for rel, n in malformed:
        print("    %4d  %s" % (n, rel))
    print("  " + IMAGE_DATA)
    print("  " + RT_RECVWAIT)
    print("  encode opaque rules (verify_encoded):")
    for rid, what, funs, items in opaque_rules:
        print("    %-18s %s: %s  [%s]" % (rid, what, funs, items))
    print("  META removable:")
    for i, d in META_REMOVABLE:
        print("    %-20s %s" % (i, d))
    print("\n== SCOPE (what the conclusion leaves out by choice; not counted) ==")
    for p in SCOPE_STATEMENTS:
        print("  " + p)
    print("\n== RUNTRACE FIELDS (F0-RUN-TRACE, Top/F0/RunTrace.lean; each with its --check line) ==")
    for n in rt_fields:
        print("  %-12s [%s] %s" % (n, RUNTRACE_FIELDS[n][0], RUNTRACE_FIELDS[n][1]))
    print("\n== ASSUMED-DRIVER (driver code not extracted; argued and tested, not proved; not counted) ==")
    for i, d, need in ASSUMED_DRIVER:
        print("  %-20s %s\n  %-20s to prove: %s" % (i, d, "", need))
    print("\n== PREMISES of compile_program_sound_x86_64 / _aarch64 (explicit, guaranteed outside the proof) ==")
    for n, d in [(b, THEOREM_BINDERS[b][1]) for b in premises_list] + CONCLUSION_PREMISES:
        w, why = PREMISE_EVIDENCE[n]
        print("  %-20s %s\n  %-20s R10: %s" % (n, d, "", ("witness " + w) if w else why))
    print("\n== TCB (trusted, permanent, not counted) ==")
    for i, d in TCB:
        print("  %-20s %s" % (i, d))
    print("\n== TCB-UNTESTED (trusted, and no executable differential behind it) ==")
    for i, part, d in TCB_UNTESTED:
        print("  %-20s [%s] %s" % (i, part, d))

    print("\nreference only: OptimizerStaticRoute.refines (proved) is the default optimizer chain; its"
          " premises are false whenever one of eight passes changes reachable code.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--ids"]:
        print("\n".join(SCOREBOARD_IDS))
    else:
        main(sys.argv[1])
