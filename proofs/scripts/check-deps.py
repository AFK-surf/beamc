#!/usr/bin/env python3
"""The Lean dependencies a proof run reads are the pinned ones, file by file.

usage: check-deps.py [--json] <proofs>           the installed packages, `.deps/aeneas` and the manifest
       check-deps.py [--json] --static <proofs>  only `deps-expected.json` against the manifest and `AENEAS_REV`
       check-deps.py --write <proofs>            rewrite `deps-expected.json` (after a dependency bump; network)
       check-deps.py --selftest                  every change it must refuse, on a small made-up tree
exit:  0 all as pinned; 1 anything else, including anything that cannot be read (never skipped).

`audit.sh` and `scripts/headline/proved.py` run it before they build: a commit id in the manifest
says nothing about the files on disk, and a manifest of local paths does not even name a commit.

`deps-expected.json` holds what is needed to check offline: the manifest itself, for each git
package the raw commit object of its `rev` (it must hash to `rev`; its first line names the tree),
and for Aeneas the raw commit of the release (`AENEAS_REV`) with the listings of the two trees on
the way to `backends/lean`, each of which must hash to the id its parent gives. The tree of what is
on disk is then recomputed in here, as git would (names, modes, contents, symbolic links), so
neither git nor a `.git` directory is needed. A changed, missing or extra file changes the tree.

Left out of a package's tree: its own `.lake` (build output: `lake build --rehash` reads it) and
`.git`, both only at its root, and the file of `GENERATED`.

The manifest must be the pinned one or its local-path form (`local_form`), which the build machines
use so that Lake runs no git; and there must be no `.lake/package-overrides.json`, which Lake would
follow in place of the manifest. The local-path form names no `rev`, so only on the repository's own
manifest does `--static` see a bump that forgot `deps-expected.json`: run it there before landing.
"""
import base64, copy, hashlib, json, os, re, stat, subprocess, sys, tempfile

EXPECTED = "scripts/deps-expected.json"
SETUP = "scripts/setup-aeneas.sh"
AENEAS_PATH = ["backends", "lean"]
AENEAS_URL = "https://github.com/AeneasVerif/aeneas"
# Written by proofwidgets' lakefile next to the file it hashes; the only file allowed beside the tree.
GENERATED = {("proofwidgets", "widget/package-lock.json.hash")}


class Bad(Exception):
    pass


def git_hash(kind, data):
    return hashlib.sha1(b"%s %d\0" % (kind.encode(), len(data)) + data).hexdigest()


def tree_hash(entries):
    """entries: (mode, name bytes, hex id); git sorts a directory as if its name ended in `/`."""
    key = lambda e: e[1] + (b"/" if e[0] == "40000" else b"")
    return git_hash("tree", b"".join(m.encode() + b" " + n + b"\0" + bytes.fromhex(h)
                                     for m, n, h in sorted(entries, key=key)))


def disk_tree(package, top):
    """The git tree id of the directory `top`, and its number of files."""
    count = 0

    def walk(path, rel):
        nonlocal count
        entries = []
        for name in os.listdir(path):
            full = os.path.join(path, name)
            sub = rel + os.fsdecode(name)
            if (not rel and name in (b".lake", b".git")) or (package, sub) in GENERATED:
                continue
            mode = os.lstat(full).st_mode
            if stat.S_ISLNK(mode):
                entries.append(("120000", name, git_hash("blob", os.readlink(full))))
            elif stat.S_ISDIR(mode):
                child = walk(full, sub + "/")
                if child is None:  # git keeps no empty directory
                    continue
                entries.append(("40000", name, child))
                continue
            elif stat.S_ISREG(mode):
                with open(full, "rb") as f:
                    entries.append(("100755" if mode & 0o100 else "100644", name, git_hash("blob", f.read())))
            else:
                raise Bad(f"{sub} is not a file, a directory or a symbolic link")
            count += 1
        return tree_hash(entries) if entries else None

    if not os.path.isdir(top):
        raise Bad("directory missing")
    tree = walk(os.fsencode(top), "")
    if tree is None:
        raise Bad("directory empty")
    return tree, count


def load(path):
    def unique(pairs):
        if len({k for k, _ in pairs}) != len(pairs):
            raise Bad(f"{os.path.basename(path)} repeats a key")
        return dict(pairs)
    with open(path, encoding="utf-8") as f:
        return json.load(f, object_pairs_hook=unique)


def same(a, b):
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def local_form(manifest):
    """The manifest with every git package read from the directory Lake keeps it in."""
    out = copy.deepcopy(manifest)
    for p in out["packages"]:
        if p["type"] == "git":
            for k in ("url", "rev", "inputRev", "subDir"):
                p.pop(k, None)
            p["type"], p["dir"] = "path", f"{out['packagesDir']}/{p['name']}"
    return out


def commit_tree(raw, rev):
    data = base64.b64decode(raw, validate=True)
    if git_hash("commit", data) != rev:
        raise Bad(f"the recorded commit object is not {rev}")
    return re.match(rb"tree ([0-9a-f]{40})\n", data)[1].decode()


def pinned(proofs):
    """name -> {rev, dir, tree}, from `deps-expected.json` alone, every hash in it checked."""
    exp = load(os.path.join(proofs, EXPECTED))
    man, out = exp["manifest"], {}
    for p in man["packages"]:
        name = p["name"]
        if p["type"] == "git":
            if p.get("subDir") is not None:
                raise Bad(f"{name}: subDir is not supported")
            out[name] = {"rev": p["rev"], "dir": f"{man['packagesDir']}/{name}",
                         "tree": commit_tree(exp["commits"][name], p["rev"])}
        elif name == "aeneas" and p["type"] == "path":
            a = exp["aeneas"]
            tree = commit_tree(a["commit"], a["rev"])
            if len(a["trees"]) != len(AENEAS_PATH):
                raise Bad(f"aeneas: {len(a['trees'])} recorded tree listings, not {len(AENEAS_PATH)}")
            for listing, part in zip(a["trees"], AENEAS_PATH):
                if tree_hash([(m, n.encode(), h) for m, n, h in listing]) != tree:
                    raise Bad(f"aeneas: a recorded tree listing is not {tree}")
                [tree] = [h for m, n, h in listing if n == part and m == "40000"]
            out[name] = {"rev": a["rev"], "dir": p["dir"], "tree": tree}
        else:
            raise Bad(f"{name}: a {p['type']} package this check does not know")
    if "aeneas" not in out or set(exp["commits"]) != set(out) - {"aeneas"}:
        raise Bad("the recorded commits are not those of the manifest's packages")
    return man, out


def aeneas_pin(proofs):
    with open(os.path.join(proofs, SETUP), encoding="utf-8") as f:
        text = f.read()
    [tag], [rev] = (re.findall(rf'^{k}="([^"]+)"$', text, re.M) for k in ("AENEAS_TAG", "AENEAS_REV"))
    if not re.fullmatch(r"[0-9a-f]{7,40}", rev) or not tag.endswith("-" + rev):
        raise Bad(f"{SETUP}: AENEAS_TAG {tag} does not end in AENEAS_REV {rev}")
    return tag, rev


def check(proofs, static=False):
    r = {"ok": False, "static": static, "manifest": None, "packages": {}, "errors": []}

    def step(label, f):
        try:
            return f()
        except Exception as e:  # whatever cannot be checked is an error, never a skip
            r["errors"].append(f"{label}: {e if isinstance(e, Bad) else repr(e)}")

    def manifest(man):
        path = os.path.join(proofs, "lake-manifest.json")
        got = load(path)
        if same(got, man):
            r["manifest"] = "repository"
        elif same(got, local_form(man)):
            r["manifest"] = "local-path"
        else:
            raise Bad(f"not the manifest {EXPECTED} records, nor its local-path form")

    def aeneas(rev):
        pin = aeneas_pin(proofs)[1]
        if not rev.startswith(pin):
            raise Bad(f"{SETUP} pins {pin}, {EXPECTED} records {rev}")

    def installed(name, p, out):
        out["tree"], out["files"] = disk_tree(name, os.path.join(proofs, p["dir"]))
        out["match"] = out["tree"] == p["tree"]
        if not out["match"]:
            raise Bad(f"{p['dir']} has tree {out['tree']}, not {p['tree']} of commit {p['rev']} "
                      "(a file changed, missing or extra)")

    def overrides():
        if os.path.lexists(os.path.join(proofs, ".lake/package-overrides.json")):
            raise Bad("present: Lake would read it in place of the manifest")

    pins = step(EXPECTED, lambda: pinned(proofs))
    if pins:
        man, packages = pins
        step("lake-manifest.json", lambda: manifest(man))
        step("aeneas", lambda: aeneas(packages["aeneas"]["rev"]))
        for name, p in packages.items():
            out = r["packages"][name] = {"rev": p["rev"], "expected_tree": p["tree"]}
            if not static:
                out["match"] = False
                step(name, lambda: installed(name, p, out))
    if not static:
        step(".lake/package-overrides.json", overrides)
    r["ok"] = not r["errors"]
    return r


def write(proofs):
    def git(d, *a):
        return subprocess.run(["git", "-C", d, *a], check=True, stdout=subprocess.PIPE).stdout

    def fetch(d, url, ref):
        git(d, "init", "-q", "--bare")
        git(d, "fetch", "-q", "--depth", "1", "--filter=blob:none", url, ref)
        rev = git(d, "rev-parse", "FETCH_HEAD^{commit}").decode().strip()
        return rev, base64.b64encode(git(d, "cat-file", "commit", rev)).decode()

    man = load(os.path.join(proofs, "lake-manifest.json"))
    commits = {}
    for p in man["packages"]:
        if p["type"] == "git":
            with tempfile.TemporaryDirectory() as d:
                commits[p["name"]] = fetch(d, p["url"], p["rev"])[1]
    with tempfile.TemporaryDirectory() as d:
        rev, commit = fetch(d, AENEAS_URL, "refs/tags/" + aeneas_pin(proofs)[0])
        trees, at = [], rev + ":"
        for part in AENEAS_PATH:
            rows = [e.split("\t", 1) for e in git(d, "ls-tree", "-z", at).decode().split("\0") if e]
            trees.append([[m.split()[0].lstrip("0"), n, m.split()[2]] for m, n in rows])
            at += part + "/"
    with open(os.path.join(proofs, EXPECTED), "w", encoding="utf-8") as f:
        json.dump({"manifest": man, "commits": commits,
                   "aeneas": {"rev": rev, "commit": commit, "trees": trees}}, f, indent=1)
        f.write("\n")


def selftest():
    def put(root, rel, text):
        path = os.path.join(root, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as f:
            f.write(text)

    def edit_manifest(root, f):
        man = load(os.path.join(root, "lake-manifest.json"))
        put(root, "lake-manifest.json", json.dumps(f(man) or man))

    def commit(tree):
        data = f"tree {tree}\nauthor a\n\nm\n".encode()
        return git_hash("commit", data), base64.b64encode(data).decode()

    def build(root):
        """A tree with one git package named like the one with an allowed file, and Aeneas."""
        pw, ae = os.path.join(root, ".lake/packages/proofwidgets"), os.path.join(root, ".deps/aeneas")
        for f in ("A.lean", "A/B.lean", "A-b/C.lean", "widget/package-lock.json"):
            put(pw, f, f"-- {f}\n")
        os.symlink("A.lean", os.path.join(pw, "link"))
        put(ae, "Aeneas.lean", "-- aeneas\n")
        rev, raw = commit(disk_tree("proofwidgets", pw)[0])
        lib = [["40000", "lean", disk_tree("aeneas", ae)[0]]]
        top = [["40000", "backends", tree_hash([(m, n.encode(), h) for m, n, h in lib])]]
        arev, araw = commit(tree_hash([(m, n.encode(), h) for m, n, h in top]))
        man = {"packagesDir": ".lake/packages", "packages": [
            {"type": "path", "name": "aeneas", "dir": ".deps/aeneas"},
            {"type": "git", "name": "proofwidgets", "url": "u", "rev": rev, "inputRev": "v", "subDir": None}]}
        put(root, "lake-manifest.json", json.dumps(man))
        put(root, EXPECTED, json.dumps({"manifest": man, "commits": {"proofwidgets": raw},
                                        "aeneas": {"rev": arev, "commit": araw, "trees": [top, lib]}}))
        put(root, SETUP, f'AENEAS_TAG="nightly-{arev[:7]}"\nAENEAS_REV="{arev[:7]}"\n')

    P, A = ".lake/packages/proofwidgets/", ".deps/aeneas/"
    rm = lambda rel: lambda t: os.unlink(os.path.join(t, rel))
    mv = lambda rel: lambda t: os.rename(os.path.join(t, rel), os.path.join(t, "gone"))

    def pin(**kw):
        def f(t):
            exp = load(os.path.join(t, EXPECTED))
            exp["aeneas"].update(kw)
            put(t, EXPECTED, json.dumps(exp))
        return f

    def other_rev(man):
        man["packages"][1]["rev"] = "0" * 40

    def other_dir(man):
        local = local_form(man)
        local["packages"][1]["dir"] = "elsewhere"
        return local

    def relink(t):
        os.unlink(os.path.join(t, P + "link"))
        os.symlink("A/B.lean", os.path.join(t, P + "link"))

    # what is done to the tree, whether it must then pass, and whether --static must
    cases = {
        "as pinned": (lambda t: None, True, True),
        "local-path manifest": (lambda t: edit_manifest(t, local_form), True, True),
        "the generated file, .lake and .git": (lambda t: [put(t, P + f, "x") for f in (
            "widget/package-lock.json.hash", ".lake/build/x", ".git/HEAD")], True, True),
        "a changed .lean": (lambda t: put(t, P + "A/B.lean", "-- a/B.lean\n"), False, True),
        "an extra .lean": (lambda t: put(t, P + "A/D.lean", ""), False, True),
        "a missing .lean": (rm(P + "A/B.lean"), False, True),
        "a changed mode": (lambda t: os.chmod(os.path.join(t, P + "A.lean"), 0o755), False, True),
        "a changed link": (relink, False, True),
        "a .lake below the root": (lambda t: put(t, P + "A/.lake/D.lean", ""), False, True),
        "the generated name elsewhere": (lambda t: put(t, P + "package-lock.json.hash", ""), False, True),
        "a manifest with another rev": (lambda t: edit_manifest(t, other_rev), False, False),
        "a local-path manifest with another directory": (lambda t: edit_manifest(t, other_dir), False, False),
        "no manifest": (rm("lake-manifest.json"), False, False),
        "one byte of aeneas": (lambda t: put(t, A + "Aeneas.lean", "-- Aeneas\n"), False, True),
        "no aeneas": (mv(".deps/aeneas"), False, True),
        "no package": (mv(P[:-1]), False, True),
        "no expected values": (rm(EXPECTED), False, False),
        "unreadable expected values": (lambda t: put(t, EXPECTED, "{"), False, False),
        "a recorded aeneas tree that is not the commit's": (
            pin(trees=[[["40000", "backends", "0" * 40]], [["40000", "lean", "0" * 40]]]), False, False),
        "another AENEAS_REV": (lambda t: put(t, SETUP, 'AENEAS_TAG="n-0000000"\nAENEAS_REV="0000000"\n'), False, False),
        "a package-overrides.json": (lambda t: put(t, ".lake/package-overrides.json", "{}"), False, True),
    }
    bad = 0
    for name, (change, full, static) in cases.items():
        with tempfile.TemporaryDirectory() as t:
            build(t)
            change(t)
            got = check(t)["ok"], check(t, static=True)["ok"]
        if got != (full, static):
            print(f"check-deps: selftest: {name}: passes (full, --static) {got}, expected {(full, static)}",
                  file=sys.stderr)
            bad += 1
    print(f"check-deps: selftest: {len(cases) - bad}/{len(cases)}")
    return 1 if bad else 0


def main(argv):
    flags = {a for a in argv if a.startswith("--")}
    dirs = [a for a in argv if not a.startswith("--")]
    if flags == {"--selftest"} and not dirs:
        return selftest()
    if len(dirs) != 1 or not flags <= {"--json", "--static"} and flags != {"--write"}:
        print("usage: check-deps.py [--json] [--static] <proofs> | --write <proofs> | --selftest", file=sys.stderr)
        return 2
    if "--write" in flags:
        write(dirs[0])
        flags = {"--static"}
    r = check(dirs[0], static="--static" in flags)
    if "--json" in flags:
        print(json.dumps(r))
    else:
        for e in r["errors"]:
            print(f"check-deps: {e}", file=sys.stderr)
        what = ("expected values" if r["static"] else "installed files") + f", {r['manifest']} manifest"
        print(f"check-deps: {what}: " + (f"OK ({len(r['packages'])} packages)" if r["ok"] else "FAILED"))
    return 0 if r["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
