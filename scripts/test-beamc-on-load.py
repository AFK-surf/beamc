#!/usr/bin/env python3
"""Check on-load functions on the host target, the Wasm reactor and WASI.

A program runs its entry only if every linked on-load function returned `ok`. Otherwise it
ends with `{on_load_function_failed, Module, Result}` before the entry and before any later
on-load function, as a module loaded at boot does in OTP 29.1.2 (`init:run_on_load_handler/2`
in `lib/erts-17.1.1/src/init.erl`). A program that links OTP's `prim_file` and `erl_tracer`
runs their `on_load/0` first, as `erl_init:start/2` does, which loads their libraries and
starts `prim_file`'s helper process. Requires Node 24, OTP 29 (`erl`, `erlc`) and both Rust Wasm targets.
"""

import argparse
import importlib.util
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "crates/beamrt/tests/wasm/on_load"
# (entry module, OTP modules linked from erts's ebin, expected stdout): prim_file's helper runs;
# erl_tracer:enabled/3 gives remove for a dead tracer's trace_status, discard for a tracer that
# is the tracee; erl_tracer:trace/5 sends {trace, Tracee, Tag, Term, Extra}.
ERL_INIT_CASES = [("ei_static_nifs", ["prim_file", "erl_tracer"],
                   "[{prim_file,start,0}]\nremove\ndiscard\ntrue\n")]
FAILED = "beamrt: init process exited: {on_load_function_failed,"
# (modules after on_load_main, in link order; expected stdout; expected stderr pattern)
CASES = [
    (["ol_first", "ol_second"], "{on_load_ran,ol_first}\n{on_load_ran,ol_second}\nmain_runs\n", None),
    (["ol_first", "ol_exit_ok", "ol_second"],
     "{on_load_ran,ol_first}\n{on_load_ran,ol_second}\nmain_runs\n", None),
    (["ol_first", "ol_error_tuple", "ol_second"], "{on_load_ran,ol_first}\n",
     re.escape(FAILED + "ol_error_tuple,{error,refused}}") + r"\n"),
    (["ol_first", "ol_error", "ol_second"], "{on_load_ran,ol_first}\n",
     re.escape(FAILED + "ol_error,{boom,[{ol_error,init,0,") + r".*\]}}\n"),
    (["ol_first", "ol_throw", "ol_second"], "{on_load_ran,ol_first}\n",
     re.escape(FAILED + "ol_throw,{{nocatch,boom},[{ol_throw,init,0,") + r".*\]}}\n"),
    (["ol_first", "ol_error_ok", "ol_second"], "{on_load_ran,ol_first}\n",
     re.escape(FAILED + "ol_error_ok,{ok,[{ol_error_ok,init,0,") + r".*\]}}\n"),
    (["ol_first", "ol_throw_ok", "ol_second"], "{on_load_ran,ol_first}\n",
     re.escape(FAILED + "ol_throw_ok,{{nocatch,ok},[{ol_throw_ok,init,0,") + r".*\]}}\n"),
    (["ol_first", "ol_exit", "ol_second"], "{on_load_ran,ol_first}\n",
     re.escape(FAILED + "ol_exit,boom}") + r"\n"),
    (["ol_first", "ol_nif", "ol_second"], "{on_load_ran,ol_first}\n",
     re.escape(FAILED + "ol_nif,{error,{load_failed,") + r".*}}}\n"),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("wasm_corpus", ROOT / "scripts/test-beamc-wasm.py")
    corpus = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(corpus)
    target_dir = (ROOT / os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
    host = target_dir / "release"
    if not args.no_build:
        corpus.build("release")
    otp = os.environ.get("BEAMC_OTP29")
    erlc = Path(otp) / "bin/erlc" if otp else "erlc"
    erl = Path(otp) / "bin/erl" if otp else "erl"
    root = Path(subprocess.run(
        [erl, "-noshell", "-eval", 'io:format("~n~s~n", [code:root_dir()]), halt().'],
        check=True, capture_output=True, text=True).stdout.splitlines()[-1])
    erts_ebin = next((root / "lib").glob("erts-*/ebin"))
    with TemporaryDirectory(prefix="beamc-on-load-") as temp:
        scratch = Path(temp)
        abi = corpus.generate_abi(scratch, host)
        subprocess.run([erlc, "-o", scratch, *sorted(FIXTURES.glob("*.erl"))], check=True)
        cases = [(f"{'-'.join(modules)}", "on_load_main",
                  [scratch / f"{m}.beam" for m in ["on_load_main", *modules]], stdout, stderr)
                 for modules, stdout, stderr in CASES]
        cases += [(entry, entry, [scratch / f"{entry}.beam", *(erts_ebin / f"{m}.beam" for m in mods)],
                   stdout, None) for entry, mods, stdout in ERL_INIT_CASES]
        for name, entry, beams, stdout, stderr in cases:
            for target in ("host", "wasm32-unknown-unknown", "wasm32-wasip1"):
                out = scratch / f"{name}-{target}{'' if target == 'host' else '.wasm'}"
                flags = [] if target == "host" else ["--target", target]
                runtime = corpus.runtime_archive(target_dir, target, "release")
                subprocess.run(
                    [host / "beamc", *flags, "--emit", "exe", "--entry", f"{entry}:main/0",
                     "--runtime", runtime, "--cache-dir", corpus.cache_dir(scratch), "-o", out, *beams],
                    cwd=ROOT, check=True, timeout=600, stdout=subprocess.DEVNULL,
                )
                command = [out] if target == "host" else [
                    "node", "--no-warnings", ROOT / "scripts/run-wasm-corpus.mjs", abi, target, "normal", out]
                run = subprocess.run(command, capture_output=True, timeout=120,
                                     env={**os.environ, "BEAMRT_SCHEDULERS": "1"})
                got = (run.returncode, run.stdout.decode(), run.stderr.decode())
                code = 0 if stderr is None else 1
                ok = got[0] == code and got[1] == stdout and (
                    got[2] == "" if stderr is None else re.fullmatch(stderr, got[2], re.S))
                if not ok:
                    raise SystemExit(f"{name} on {target}: got {got!r}, want ({code}, {stdout!r}, {stderr!r})")
                print(f"ok {name} on {target}")


if __name__ == "__main__":
    main()
