#!/usr/bin/env python3
"""A compiled program as the proofs read it (`Image.ofProgram`, run by `proofs/DiffFuzzMain/ImageRunner.lean`)
against the object the driver writes, as the runtime reads it (`U-ENCODE-ENDS`, `META-EXTRACT-ENCODE`).

  BEAMC_IMAGE_TRACE=T cargo test -p beamc-driver --test image_read_tests
  image-diff.py cases   --trace T --dir D
  (cd proofs && lake env lean --run DiffFuzzMain/ImageRunner.lean D/cases.jsonl D/lean.jsonl)
  image-diff.py compare --dir D
  image-diff.py --self-test
(scripts/image-check.sh runs all of it.)

Each program is read as it is, and once with one change to each part of it (`CHANGES`); the expected
fields are always the unchanged object's, so a changed program must differ in exactly the fields that
show the change. An object holds no reduction sites and no function table: `redsSites` and `funcs` are
compared with the program's own rows, and so are the places of the literal symbols (`dataSyms`; the
startup glue may move an area in the object, image_read_tests compares the places within it).
`text`: the object pads the code, so the code must be its start. `litProg` is the program itself.
exit: 0 all as expected; 3 a difference; 2 unreadable input, or a field empty in every program.
"""
import argparse, copy, json, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rust_debug import parse, struct_names, where  # noqa: E402

SECTION = {"Text": 0, "Rodata": 1, "Relro": 2, "Bss": 3}
XRET = "beamc_xret"


def symbol(p, name):
    return next((s for s in p["symbols"] if s["name"] == name), None)


def is_data(name):
    return name.startswith("beamc_lit_") or name in ("beamc_pure_literals", "beamc_literal_storage")


def rd32(b, at):
    return int.from_bytes(bytes(b[at:at + 4]), "little")


def add32(b, at, n):
    b[at:at + 4] = list(((rd32(b, at) + n) % 2 ** 32).to_bytes(4, "little"))


def fun_table(p):
    """Where the first local fun row lies in `.rodata`, or None"""
    ro, at = p["rodata"], symbol(p, "beamc_export_table")["offset"]
    fmt = rd32(ro, at + 4)
    if not fmt & 1:
        return None
    tail = at + (fmt & 0x7FFFFFF8)
    blobs = tail + 8 + 32 * rd32(ro, tail) + rd32(ro, tail + 4)
    return blobs + (tail - blobs) % 8 + 8


def change(p, part):
    """Makes the change `part` to the program; False when it has nothing of the kind."""
    if part == "text":
        p["text"][len(p["text"]) // 2] ^= 1
    elif part == "stack map":
        p["stack_maps"][-1]["frame_size"] ^= 8
    elif part == "reduction site":
        p["reds_sites"][-1][1] += 1
    elif part == "export":
        table = symbol(p, "beamc_export_table")["offset"]
        add32(p["rodata"], table + 8 + 24 * (rd32(p["rodata"], table) - 1) + 20, 1)
    elif part == "relocation":
        p["relocs"][-1]["addend"] += 1
    elif part == "atom":
        p["atom_table"][-1] += "x"
    elif part == "function":
        p["funcs"][-1]["mod_atom"] += 1
    elif part == "xret":
        symbol(p, XRET)["offset"] += 1
    elif part == "literal symbol":
        lits = [s for s in p["symbols"] if s["name"].startswith("beamc_lit_")]
        if not lits:
            return False
        lits[-1]["offset"] += 8
    else:
        at = fun_table(p)
        if at is None:
            return False
        add32(p["rodata"], at + {"fun index": 20, "fun entry": 0}[part], 1)
    return True


# the part changed -> the fields of the image that show it
CHANGES = {"text": {"text"}, "stack map": {"stackMap"}, "reduction site": {"redsSites"}, "export": {"entries"},
           "relocation": {"relocs"}, "atom": {"atoms"}, "function": {"funcs"}, "xret": {"xret"},
           "literal symbol": {"dataSyms"}, "fun index": {"funs", "localFuns"}, "fun entry": {"funs", "localFuns"}}


def first(rows, key):
    return next((r for r in rows if key(r)), None)


def tuples(rows):
    """nested pairs as flat lists"""
    def flat(r):
        return [r[0]] + flat(r[1]) if isinstance(r, list) and len(r) == 2 and isinstance(r[1], list) else r
    return [flat(r) for r in rows]


def expected(p, got):
    """(questions, answers): where Lean is asked about the fields that are functions, and what the object says"""
    rows, exports = got["ROWS"], tuples(got["EXPORTS"])
    funs = [[r[0][0], r[0][1][0], r[0][1][1], r[1]] for r in got["LOCALFUNS"]]  # xentry, free, module, index
    signature = {(s[0][0], s[0][1]): s[1] for s in got["FUNT"]}
    sites = p["reds_sites"]
    pcs = sorted({x + d for x in [r["pc_offset"] for r in rows] + [s[0] for s in sites] for d in (0, 1)})
    keys = sorted({(m, f, a + d) for m, f, a, _ in exports for d in (0, 1)})
    ask = sorted({(m, i + d) for m, i in list(signature) + [(e[0], 0) for e in exports] for d in (0, 1)})
    names = sorted({s["name"] for s in p["symbols"]} | {"beamc_lit_4294967295"})

    def entry(k):
        e = first(exports, lambda e: tuple(e[:3]) == k)
        return e[3] if e and e[3] else None

    def place(n):
        s = first(p["symbols"], lambda s: s["name"] == n and s["section"] != "Text") if is_data(n) else None
        return [SECTION[s["section"]], s["offset"]] if s else None

    here = {(f[2], f[3]) for f in funs}
    answers = {
        "text": got["TEXT"],
        "stackMap": [first(rows, lambda r: r["pc_offset"] == pc) for pc in pcs],
        "redsSites": [(first(sites, lambda s: s[0] == pc) or [0, None])[1] for pc in pcs],
        "entries": [entry(k) for k in keys],
        "relocs": got["RELOCS"], "atoms": got["ATOMS"], "xret": got["XRET"],
        "funcs": [[f["xentry"], [f["mod_atom"], f["arity"]]] for f in p["funcs"]],
        "funs": [signature[k] if k in here else None for k in ask],
        "localFuns": [[[f[0], [f[1], f[2]]], f[3]] for f in funs],
        "dataSyms": [place(n) for n in names]}
    return {"pcs": pcs, "entries": [[m, [f, a]] for m, f, a in keys], "funs": [list(k) for k in ask], "syms": names}, answers


def make_cases(a):
    structs = struct_names()
    os.makedirs(a.dir, exist_ok=True)
    n = {}
    with open(f"{a.dir}/cases.jsonl", "w") as cases, open(f"{a.dir}/object.jsonl", "w") as objects:
        for block in ("\n" + open(a.trace).read()).split("\nCASE ")[1:]:
            name, *lines = block.splitlines()
            got = {k: parse(v, structs) for k, _, v in (line.partition(" ") for line in lines)}
            program = got["PROGRAM"]
            questions, answers = expected(program, got)
            for part in [None, *CHANGES]:
                p = copy.deepcopy(program)
                if part and not change(p, part):
                    continue
                case = f"{name}:{part}" if part else name
                cases.write(json.dumps({"id": case, "program": p, **questions}) + "\n")
                objects.write(json.dumps({"id": case, "part": part, "codeLength": len(p["text"]), **answers}) + "\n")
                n[part] = n.get(part, 0) + 1
    print(f"{sum(n.values())} cases: " + ", ".join(f"{k or 'unchanged'} {v}" for k, v in n.items()))


def compare(objects, lean):
    """(complaints, what each kind of program had) of the two runs"""
    bad, count, seen = [], {"certified": 0, "production": 0}, {}
    if [o["id"] for o in objects] != [r["id"] for r in lean]:
        return [f"the runs have different cases ({len(objects)} / {len(lean)})"], count, seen
    changed = {k: 0 for k in CHANGES}
    for o, r in zip(objects, lean):
        want = {k: v for k, v in o.items() if k not in ("id", "part", "codeLength")}
        have = {k: v for k, v in r.items() if k != "id"}
        want["text"] = want["text"][:o["codeLength"]]
        if want.keys() != have.keys():
            bad.append(f"{o['id']}: fields {sorted(want)} / {sorted(have)}")
            continue
        diff = {k for k in want if want[k] != have[k]}
        if diff != (CHANGES[o["part"]] if o["part"] else set()):
            at = "; ".join(f"{k}{where(want[k], have[k])}" for k in sorted(diff))
            bad.append(f"{o['id']}: object / Lean differ in {sorted(diff) or 'nothing'} {at[:300]}")
        if o["part"]:
            changed[o["part"]] += 1
            continue
        kind = o["id"].partition(":")[0]
        count[kind] += 1
        for k, v in have.items():
            rows = sum(x is not None for x in v) if isinstance(v, list) else v is not None
            seen.setdefault(k, {}).setdefault(kind, 0)
            seen[k][kind] += rows
    empty = [k for k in seen if not any(seen[k].values())] + [k for k, v in changed.items() if not v]
    if empty or not all(count.values()):
        bad.append(f"never seen: {empty or [k for k, v in count.items() if not v]}")
    return bad, count, seen


def self_test():
    ro = bytearray(16 + 24 + 8 + 32 + 4 + 8 + 28 + 4)
    ro[8:12], ro[12:16] = (1).to_bytes(4, "little"), (0x80000001 | 32).to_bytes(4, "little")
    ro[16:40] = b"".join(x.to_bytes(4, "little") for x in (0, 1, 2, 0, 0, 64))
    ro[40:48], ro[80:84] = b"".join(x.to_bytes(4, "little") for x in (1, 4)), b"blob"
    ro[88:96] = (1).to_bytes(8, "little")
    ro[96:124] = b"".join(x.to_bytes(4, "little") for x in (128, 1, 0, 1, 0, 5, 9))
    program = {"text": [1, 2, 3], "stack_maps": [{"pc_offset": 2, "frame_size": 16, "roots": []}], "reds_sites": [[1, 7]],
               "rodata": list(ro), "relocs": [{"offset": 0, "addend": -4}], "atom_table": ["m", "f"],
               "funcs": [{"xentry": 64, "mod_atom": 0, "arity": 2}, {"xentry": 128, "mod_atom": 0, "arity": 3}],
               "symbols": [{"name": "beamc_export_table", "section": "Rodata", "offset": 8}, {"name": XRET, "section": "Text", "offset": 2},
                           {"name": "beamc_lit_0", "section": "Bss", "offset": 0}]}
    assert fun_table(program) == 96, fun_table(program)
    got = {"TEXT": [1, 2, 3, 144], "ROWS": program["stack_maps"], "EXPORTS": [[0, [1, [2, 64]]]], "RELOCS": program["relocs"],
           "ATOMS": ["m", "f"], "XRET": 2, "LOCALFUNS": [[[128, [1, 0]], 5]], "FUNT": [[[0, 5], [2, 1]]]}
    questions, answers = expected(program, got)
    assert answers["entries"] == [64, None] and answers["funs"] == [None, None, [2, 1], None], answers
    assert answers["stackMap"][1:] == [program["stack_maps"][0], None] and answers["redsSites"] == [7, None, None], answers
    assert answers["dataSyms"] == [None, [3, 0], None, None], answers

    def read(part):
        """What a right reading of the program with the change `part` gives, by the fields that show it"""
        out = {k: copy.deepcopy(v) for k, v in answers.items()}
        out["text"] = out["text"][:3]
        for k in CHANGES.get(part, ()):
            out[k] = None
        return out
    parts = [None, None, *CHANGES]
    names = ["certified:a", "production:b"] + [f"certified:a:{p}" for p in CHANGES]
    objects = [{"id": n, "part": p, "codeLength": 3, **answers} for n, p in zip(names, parts)]
    lean = [{"id": n, **read(p)} for n, p in zip(names, parts)]
    assert compare(objects, lean)[0] == [], compare(objects, lean)[0]
    for k in answers:  # a field read wrong, in an unchanged program and in a changed one
        for i in (0, 2 if k != "text" else 3):
            wrong = copy.deepcopy(lean)
            wrong[i][k] = "wrong"
            assert compare(objects, wrong)[0], (k, i)
    for i, p in enumerate(parts[2:], 2):  # a change that is not seen
        assert compare(objects, lean[:i] + [{"id": names[i], **read(None)}] + lean[i + 1:])[0], p
    assert compare(objects, lean[:-1])[0] and compare(objects[:-1], lean[:-1])[0]
    for part in CHANGES:
        p = copy.deepcopy(program)
        assert change(p, part) and p != program, part
    print(f"image-diff self-test: ok ({len(answers)} fields, {len(CHANGES)} changes)")


def main():
    if sys.argv[1:] == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("cases")
    c.add_argument("--trace", required=True)
    c.add_argument("--dir", required=True)
    sub.add_parser("compare").add_argument("--dir", required=True)
    a = ap.parse_args()
    if a.cmd == "cases":
        return make_cases(a)
    objects, lean = ([json.loads(line) for line in open(f"{a.dir}/{f}.jsonl")] for f in ("object", "lean"))
    bad, count, seen = compare(objects, lean)
    print(f"#IMAGEDIFF cases {len(objects)}, programs certified {count['certified']} production {count['production']}, complaints {len(bad)}")
    for k, v in seen.items():
        print(f"  {k}: rows seen certified {v.get('certified', 0)}, production {v.get('production', 0)}")
    for b in bad[:40]:
        print("  " + b)
    if bad:
        sys.exit(2 if any(b.startswith("never seen") for b in bad) else 3)


if __name__ == "__main__":
    main()
