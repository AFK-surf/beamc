"""C1 / C2 / C3 / C4 / C5 on the entries of rows.json's `others` (a send, the receives, the dynamic apply):
a synthetic event file through check.py, no gdb. `python3 tools/machev-probe/test_frame_check.py` (run.sh runs it first)."""
import json, os, struct, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(here, "rows.json")))
OFF, OTHERS = R["abi"]["ctxOff"], R["others"]
REGS = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp"] + ["r%d" % i for i in range(8, 16)] + ["rip"]


def event(callee, reg=None, field=None):
    ctx = [0x1000 + 0x10 * i for i in range(max(OFF.values()) // 8 + 1)]
    a = {r: 0x5000 + 0x100 * i for i, r in enumerate(REGS)}
    b = dict(a, rip=0x9000, rsp=a["rsp"] + 8)
    if reg:
        b[reg] += 8
    after = list(ctx)
    if field:
        after[OFF[field] // 8] += 8
    side = lambda r, c: {"regs": r, "ctx": struct.pack("<%dQ" % len(c), *c).hex()}
    return {"id": 1, "callee": callee, "site": "t", "ra": 0x9000, "pre": side(a, ctx), "post": side(b, after)}


def red(e, *flags):
    """The C1..C5 classes check.py prints for a run of this one call, its exit status and output."""
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl") as f:
        f.write(json.dumps(e) + "\n"); f.flush()
        p = subprocess.run([sys.executable, os.path.join(here, "check.py"), os.path.join(here, "rows.json"), f.name, *flags], capture_output=True, text=True)
    if "Traceback" in p.stderr:
        sys.exit(p.stderr)
    return sorted({l.split(" / ")[1].rsplit(":", 1)[0] for l in p.stdout.splitlines() if l.startswith("## ") and l.split(" / ")[1][:2] in ("C1", "C2", "C3", "C4", "C5") and l.split(" / ")[1][2] == " "}), p.returncode, p.stdout


def main():
    bad = n = 0
    for c, row in sorted(OTHERS.items()):
        kept = next(f for f in ("stackLimit", "excClass") if f in OFF and f not in row["ctxWrites"])
        cases = [({}, []), ({"reg": "rip"}, ["C1 resume"]), ({"reg": "rsp"}, ["C1 resume"]), ({"reg": "r15"}, ["C2 ctxReg"]),
                 ({"field": kept}, ["C5 ctxFrame"]), ({"field": row["ctxWrites"][0]}, []),
                 ({"reg": "rbx"}, ["C3 csr-moved (collects; needs --stackmap)" if row["collects"] else "C3 csrs"])]
        for kw, want in cases:
            got, rc, _ = red(event(c, **kw)); n += 1
            if got != want or ("C2 ctxReg" in want or "C5 ctxFrame" in want) and rc != 4:
                print("FAIL %s %s: %s, exit %d, expected %s" % (c, kw, got, rc, want)); bad += 1
    out = red(event("rt.RecvPeek"), "--recv-rows")[2]
    if "FRAME not observed: probe error (no return of rt.RecvNext, rt.RecvRemove, rt.RecvWait)" not in out:
        print("FAIL a run that reaches RecvPeek only is no probe error"); bad += 1
    if bad or not n:
        sys.exit(1)
    print("test_frame_check: %d calls of %d entries" % (n, len(OTHERS)))


if __name__ == "__main__":
    main()
