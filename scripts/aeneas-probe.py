#!/usr/bin/env python3
"""Run Aeneas on just the `beamc-core` functions a change touches, in about a minute.

    python3 scripts/aeneas-probe.py                  # functions changed since merge-base with origin/main
    python3 scripts/aeneas-probe.py --base REF       # ... since merge-base with REF
    python3 scripts/aeneas-probe.py crate::opt::fold::rederive crate::opt::cfg::Cfg::reachable

A full slice extraction (`proofs/scripts/extract.sh --slice opt`) runs Aeneas on every function of
the slice and takes 30+ minutes, so a function Aeneas cannot translate (for instance
`Could not match the contexts` on a loop) is found only at the end. This probe translates only the
changed functions: Charon starts from them, every other crate function is opaque (its signature is
kept, its body is not translated), and Aeneas symbolically executes and translates the bodies, which
is where such errors arise. Types stay transparent, so field and index projections are checked as in
the real slice.

By default it runs Aeneas's full Lean translation (`-backend lean -split-files`, the flags of
`extract.sh`'s ordinary slices), so the pure micro-passes run too: some internal errors
(`simplify_let_branching` on a `let` whose value is an `if` / `match` with calls in its branches)
are raised only there. It fails as `extract.sh` does: on a non-zero exit or any `Error` in the log.
`--borrow-check` runs only `-borrow-check` (about 3x faster: 122 s against 382 s on five
`certcheck_mach` functions; it finds `Could not match the contexts`, not the micro-pass crashes).
`--loops-to-rec` adds that flag, for the slices `extract.sh` translates with it (`beam`,
`lift-rec`, the template walk).

It is a fast pre-check, not a gate: a pass does not replace `extract.sh` (a slice may still need
`--opaque` changes or new external models), and it needs the toolchain `setup-aeneas.sh` installs.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CRATE = ROOT / "crates/beamc-core"
SRC = CRATE / "src"
DEPS = ROOT / "proofs/.deps"


def blank(src):
    """Blank comments and string/char literals, keeping offsets and line numbers."""
    return re.sub(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\\n])\'',
                  lambda m: re.sub(r"[^\n]", " ", m[0]), src, flags=re.S)


def match_brace(s, i):
    depth = 0
    for j in range(i, len(s)):
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return j
    return len(s)


def module_path(path):
    rel = path.relative_to(SRC).with_suffix("")
    parts = list(rel.parts)
    if parts[-1] in ("mod", "lib"):
        parts.pop()
    return ["crate"] + parts


def functions(path):
    """(charon path, first line, last line) of every free function and inherent method."""
    s = blank(path.read_text())
    out = []

    def scan(lo, hi, prefix):
        i = lo
        item = re.compile(r"\b(mod\s+(\w+)\s*\{|impl\b[^{;]*\{|fn\s+(\w+))")
        while True:
            m = item.search(s, i, hi)
            if not m:
                return
            if m[2]:  # inline module
                end = match_brace(s, m.end() - 1)
                if not re.search(r"#\[cfg\(test\)\]\s*$", s[max(0, m.start() - 40):m.start()]):
                    scan(m.end(), end, prefix + [m[2]])
                i = end + 1
            elif m[0].startswith("impl"):
                end = match_brace(s, m.end() - 1)
                header = m[0][4:-1]
                if " for " not in header:  # inherent impl: methods are `Type::method`
                    header = re.sub(r"^\s*<[^{]*?>\s*", "", header)
                    ty = re.match(r"\s*([A-Za-z_]\w*)", header)
                    if ty:
                        scan(m.end(), end, prefix + [ty[1]])
                i = end + 1
            else:
                brace = s.find("{", m.end(), hi)
                semi = s.find(";", m.end(), hi)
                if brace < 0 or (0 <= semi < brace):
                    i = m.end()
                    continue
                end = match_brace(s, brace)
                out.append(("::".join(prefix + [m[3]]),
                            s.count("\n", 0, m.start()) + 1, s.count("\n", 0, end) + 1))
                i = end + 1

    scan(0, len(s), module_path(path))
    return out


def changed_functions(base):
    merge_base = subprocess.check_output(["git", "merge-base", base, "HEAD"], cwd=ROOT, text=True).strip()
    diff = subprocess.check_output(
        ["git", "diff", "--unified=0", merge_base, "--", str(SRC.relative_to(ROOT))], cwd=ROOT, text=True)
    touched = {}
    current = None
    for line in diff.splitlines():
        if line.startswith("+++ "):
            current = None if line.endswith("/dev/null") else ROOT / line[6:]
        elif line.startswith("@@") and current is not None:
            m = re.search(r"\+(\d+)(?:,(\d+))?", line)
            start, count = int(m[1]), int(m[2] or "1")
            touched.setdefault(current, []).append((start, start + max(count, 1) - 1))
    names = []
    for path, ranges in touched.items():
        if path.suffix != ".rs" or not path.exists():
            continue
        for name, lo, hi in functions(path):
            if any(a <= hi and lo <= b for a, b in ranges):
                names.append(name)
    return sorted(set(names))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("functions", nargs="*", help="Charon paths (default: functions changed since --base)")
    ap.add_argument("--base", default="origin/main")
    ap.add_argument("--keep", help="keep the LLBC and logs in this directory")
    ap.add_argument("--borrow-check", action="store_true",
                    help="run only aeneas -borrow-check (faster; misses micro-pass crashes)")
    ap.add_argument("--loops-to-rec", action="store_true",
                    help="translate with -loops-to-rec, as extract.sh does for beam / lift-rec / templates")
    args = ap.parse_args()

    targets = args.functions or changed_functions(args.base)
    if not targets:
        print("aeneas-probe: no changed beamc-core functions")
        return 0
    # Only what the targets name can be reached: naming every function of the crate makes an argument
    # longer than the system takes.
    everything, words = set(), {"clone", "default", "drop", "eq", "from", "ne"}
    for path in sorted(SRC.rglob("*.rs")):
        lines = None
        for name, lo, hi in functions(path):
            everything.add(name)
            if name in targets:
                lines = lines or blank(path.read_text()).split("\n")
                words.update(re.findall(r"\w+", "\n".join(lines[lo - 1:hi])))
    opaque = sorted(name for name in everything - set(targets) if name.rsplit("::", 1)[1] in words)

    channel = re.search(r'channel = "(.*)"', (DEPS / "rust-toolchain").read_text())[1]
    env = dict(os.environ, RUSTUP_TOOLCHAIN=channel,
               PATH=f"{DEPS / 'bin'}:{Path.home() / '.cargo/bin'}:{os.environ['PATH']}")
    work = Path(args.keep or tempfile.mkdtemp(prefix="aeneas-probe."))
    work.mkdir(parents=True, exist_ok=True)
    llbc, charon_log, aeneas_log = work / "probe.llbc", work / "charon.log", work / "aeneas.log"

    print(f"aeneas-probe: {len(targets)} function(s): {' '.join(targets)}")
    t0 = time.time()
    cmd = ["charon", "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", str(llbc)]
    for name in targets:
        cmd += ["--start-from", name]
    for name in opaque:
        cmd += ["--opaque", name]
    with open(charon_log, "w") as log:
        rc = subprocess.call(cmd, cwd=CRATE, env=env, stdout=log, stderr=subprocess.STDOUT)
    t1 = time.time()
    if rc != 0:
        sys.stderr.write(charon_log.read_text()[-4000:])
        print(f"aeneas-probe: charon failed ({t1 - t0:.0f} s); log {charon_log}")
        return 1
    with open(aeneas_log, "w") as log:
        if args.borrow_check:
            aeneas = ["aeneas", "-borrow-check", str(llbc)]
        else:
            aeneas = ["aeneas", "-backend", "lean", "-split-files", "-no-progress-bar", "-sequential"]
            if args.loops_to_rec:
                aeneas.append("-loops-to-rec")
            aeneas += ["-dest", str(work / "lean"), str(llbc)]
        rc = subprocess.call(aeneas, env=env, stdout=log, stderr=subprocess.STDOUT)
    t2 = time.time()
    text = re.sub(r"\x1b\[[0-9;?]*[A-Za-z]", "", aeneas_log.read_text()).replace("\r", "\n")
    errors = [m.group(0) for m in re.finditer(r"\[Error\][^\n]*(?:\n(?!\[)[^\n]*)*", text)]
    for e in errors:
        print(e)
    if not errors and not args.borrow_check and "Error" in text:
        # `extract.sh`'s criterion: show the lines that tripped it.
        print("\n".join(l for l in text.splitlines() if "Error" in l)[-4000:])
    if rc != 0 and not errors:
        # An internal failure (an uncaught exception in a micro-pass) prints no `[Error]` line.
        print("\n".join(text.strip().splitlines()[-12:]))
    # As `extract.sh`: any `Error` in the log fails the translation.
    status = "FAILED" if rc != 0 or errors or (not args.borrow_check and "Error" in text) else "ok"
    print(f"aeneas-probe: {status} (charon {t1 - t0:.0f} s, aeneas {t2 - t1:.0f} s); logs in {work}")
    return 0 if status == "ok" else 1


if __name__ == "__main__":
    sys.exit(main())
