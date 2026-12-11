#!/usr/bin/env python3
"""Links, monitors and a killed distribution connection between two beamc executables linked
with the `runtime` archive (`panic = "abort"`).

Node `b` connects to node `a` over loopback (the fixture is its own epmd module, so no epmd is
needed). Links and monitors between processes of the two nodes end in each way OTP has: an exit,
`unlink/1`, `demonitor/1`, `exit/2`, a process or registered name that does not exist; and a
message goes to an alias. `b` spawns a process on `a` with `link` and `monitor`. `b` then writes a control message `a` cannot act on under the
distribution layer: `a` takes the connection down (both see `nodedown`) and `b` connects again.
Then `a` kills the connection's controller with `exit(Ctrl, kill)`:
the link and monitor left end with `noconnection`, and both nodes see the connection end cleanly
(`nodedown`, no node left, the processes that served the connection gone, among them the
runtime's Rust process reading the socket) and exit normally, not with an abort. The expected
lines are what OTP 29.1.2 prints for the same module. The pair runs three times: both nodes
beamc, then an OTP node with a beamc node in each role, so the control messages and the
references they carry are the ones OTP sends and reads. Only the fixture's own lines (`a ...`,
`b ...`) are compared: OTP's logger reports the bad control message on standard output. Requires OTP 29 (`erlc`, `erl`) on PATH or
`BEAMC_OTP29`.
"""

import argparse
import importlib.util
import os
from pathlib import Path
import socket
import subprocess
import sys
import threading
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = ROOT / "crates/beamc-driver/tests/e2e_fixtures/e2e_dist_kill.erl"
EXPECTED = {
    "a": ["a up", "a: nodeup true", "a: link exit from_b", "a: down from_b",
          "a: bad frame nodedown", "a: nodeup again", "a: nodedown",
          "a: nodes []", "a: dist_ctrl []", "a: processes back true", "a: done"],
    "b": ["b: pong", "b: link exit boom", "b: down bye", "b: name down named_bye",
          "b: no name down noproc", "b: dead link exit noproc", "b: after unlink none",
          "b: exit/2 killed", "b: spawn link exit spawned_boom", "b: spawn down spawned_boom",
          "b: spawn badopt", "b: spawn_link/4 true linked_boom",
          "b: spawn_monitor/4 true monitored_boom", "b: spawn/4 true",
          "b: spawn_opt/5 true opt_boom", "b: spawn_opt/5 badarg",
          "b: spawn_link/4 nonode true noconnection", "b: alias ok", "b: bad frame link exit noconnection",
          "b: bad frame nodedown", "b: pong again", "b: connection link exit noconnection",
          "b: connection down noconnection", "b: nodedown", "b: noconnect noconnect", "b: done"],
}
TIMEOUT = 120
OTP_VERSION = "29.1.2"


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("wasm_corpus", ROOT / "scripts/test-beamc-wasm.py")
    corpus = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(corpus)
    target_dir = (ROOT / os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
    if not args.no_build:
        corpus.build("release")
    beamc = target_dir / "release/beamc"
    runtime = corpus.runtime_archive(target_dir, "native", "release")
    otp = os.environ.get("BEAMC_OTP29")
    erlc = str(Path(otp) / "bin/erlc") if otp else "erlc"
    erl = str(Path(otp) / "bin/erl") if otp else "erl"
    root = Path(subprocess.run(
        [erl, "-noshell", "-eval", 'io:format("~n~s~n", [code:root_dir()]), halt().'],
        check=True, capture_output=True, text=True).stdout.strip().splitlines()[-1])
    lib = root / "lib"
    beams = [p for app in ("erts", "kernel", "stdlib") for p in sorted(lib.glob(f"{app}-*/ebin/*.beam"))
             if p.name != "zstd.beam"]  # zstd's on_load needs its NIF library
    boot = root / "bin/start_clean.boot"
    with TemporaryDirectory(prefix="beamc-dist-kill-") as temp:
        scratch = Path(temp)
        subprocess.run([erlc, "-o", scratch, FIXTURE], check=True)
        exe = scratch / "e2e_dist_kill"
        subprocess.run([beamc, "--emit", "exe", "--entry", "init:boot/1", "--keep-boot", boot,
                        "--keep-module", "e2e_dist_kill", "--boot-arg", "-noshell",
                        "--runtime", runtime, "--cache-dir", scratch / "cas", "-o", exe,
                        scratch / "e2e_dist_kill.beam", *beams], check=True)
        # The mixed pairings compare against OTP 29.1.2's own behaviour; with another OTP they
        # are skipped, and the skip is printed, never passed silently.
        release = subprocess.run([erl, "-noshell", "-eval", 'io:format("~n~s~n", [erlang:system_info(otp_release)]), halt().'],
                                 check=True, capture_output=True, text=True).stdout.strip().splitlines()[-1]
        version_file = root / "releases" / release / "OTP_VERSION"
        version = version_file.read_text().strip() if version_file.exists() else "unknown"
        pairings = [("beamc", "beamc")]
        if version == OTP_VERSION:
            pairings += [("otp", "beamc"), ("beamc", "otp")]
        else:
            print(f"SKIPPED mixed pairings (OTP a + beamc b, beamc a + OTP b): "
                  f"they need OTP {OTP_VERSION}, found {version} at {root}")
        failed = False
        for kinds in pairings:
            failed |= not run_pair(dict(zip("ab", kinds)), exe, erl, scratch)
        if failed:
            sys.exit(1)


def own_lines(out):
    return [line for line in out.splitlines() if line == "a up" or line[:3] in ("a: ", "b: ")]


def run_pair(kinds, exe, erl, scratch):
    """Runs node `a` and node `b`, each a beamc executable or OTP (`kinds`); true if both
    print the expected lines and exit 0."""
    env = {**os.environ, "E2E_DIST_PORT_a": str(free_port()), "E2E_DIST_PORT_b": str(free_port())}
    args = ["-setcookie", "e2e_dist_kill", "-run", "e2e_dist_kill", "main"]
    command = lambda name: ([exe] if kinds[name] == "beamc"
                            else [erl, "-noshell", "-pa", scratch]) + args + [name]
    a = subprocess.Popen(command("a"), env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True)
    try:
        # `a up`: listening, so `b` can connect. Read with a deadline: a node that hangs
        # before printing it must fail the test, not stall it (OTP may print warnings first).
        early = []
        def wait_up():
            for line in a.stdout:
                early.append(line)
                if line.strip() == "a up":
                    return
        reader = threading.Thread(target=wait_up, daemon=True)
        reader.start()
        reader.join(TIMEOUT)
        if not early or early[-1].strip() != "a up":
            a.kill()
            print(f"FAIL {kinds}: node a did not start: {''.join(early)!r}{a.communicate()}")
            return False
        b = subprocess.run(command("b"), env=env, capture_output=True, text=True,
                           timeout=TIMEOUT)
        out_a, err_a = a.communicate(timeout=TIMEOUT)
    finally:
        if a.poll() is None:
            a.kill()
    results = {"a": (a.returncode, "".join(early) + out_a, err_a),
               "b": (b.returncode, b.stdout, b.stderr)}
    ok = True
    for name, (code, out, err) in results.items():
        lines = own_lines(out)
        if code != 0 or lines != EXPECTED[name]:
            ok = False
            print(f"FAIL {kinds} node {name}: exit {code}\nstdout:\n{out}\nstderr:\n{err}")
        else:
            print(f"ok {kinds} node {name}: {' / '.join(lines)}")
    return ok

if __name__ == "__main__":
    t = time.monotonic()
    main()
    print(f"dist link/monitor/kill e2e passed in {time.monotonic() - t:.1f}s")
