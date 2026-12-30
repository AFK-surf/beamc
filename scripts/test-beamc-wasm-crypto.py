#!/usr/bin/env python3
"""Check the Wasm targets' `crypto` subset against OTP 29's crypto.

Runs crates/beamrt/tests/wasm/crypto_subset.erl on the reactor and on WASI: digests, MACs,
streaming, hash_equals, exor, strong_rand_bytes and their errors byte-for-byte against `erl`;
ML-DSA-87 against OTP's recorded results; the subset's notsup and bad-state errors;
low_entropy from a failing host source; reactor steps under 50 ms
over 64 MiB inputs; a program linked with OTP's crypto modules (which beamc leaves out) and
gleam_crypto's own tests. Requires Node 24, OTP 29 (erl, erlc), both Rust Wasm targets
and, for gleam_crypto, gleam.
"""

import argparse
from functools import cache
import importlib.util
import os
import platform
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "crates/beamrt/tests/wasm"
TARGETS = ("wasm32-unknown-unknown", "wasm32-wasip1")
CORPUS_HOST = ROOT / "scripts/run-wasm-corpus.mjs"
CRYPTO_HOST = FIXTURES / "crypto_host.mjs"
OTHER_ALGS = ("sha3_256", "md4", "ripemd160", "blake2b", "sha512_256")
ALGS = ("sha", "sha224", "sha256", "sha384", "sha512", "md5")
APP_MODULES = {
    "erts": ("prim_file", "prim_buffer"),
    "kernel": ("application", "application_controller", "application_master", "error_logger",
               "logger", "logger_backend", "logger_config", "logger_filters", "logger_server"),
    "stdlib": ("lists", "rand", "gen_server", "gen", "proc_lib", "sys", "maps", "proplists",
               "filename", "erl_scan", "erl_parse", "erl_anno", "erl_features"),
}
GLEAM_OTP_MODULES = ("lists", "string", "unicode", "unicode_util", "base64", "maps", "binary")


def notsup(file, line, message):
    return f'{{error,{{notsup,{{"{file}",{line}}},"{message}"}}}}'


# What OTP 29.1.3 prints for crypto_subset:main(["mldsa"]) with its crypto built on OpenSSL 3.5.
# The OTP that runs this script may have an older OpenSSL, without ML-DSA.
MLDSA = r"""
{mldsa_sizes,{2592,4896,false}}
{mldsa_random,{4627,true}}
{mldsa_keys,[4627,4627,4627]}
{{mldsa_verify,1},{ok,true}}
{{mldsa_verify,2},{ok,true}}
{{mldsa_verify,3},{ok,true}}
{{mldsa_verify,4},{ok,false}}
{{mldsa_verify,5},{ok,false}}
{{mldsa_verify,6},{ok,false}}
{{mldsa_verify,7},{ok,false}}
{{mldsa_verify,8},{ok,false}}
{{mldsa_verify,9},{ok,false}}
{{mldsa_verify,10},{ok,false}}
{{mldsa_verify,11},{error,{badarg,{"pkey.c",1041},"Expected a binary"}}}
{{mldsa_verify,12},{error,{error,{"pkey.c",649},"Can't create PKEY fromdata"}}}
{{mldsa_verify,13},{error,{error,{"pkey.c",621},"Invalid public key"}}}
{{mldsa_verify,14},{error,{badarg,{"pkey.c",346},"Expected a binary or a list"}}}
{{mldsa_verify,15},{error,{badarg,{"pkey.c",346},"Expected a binary or a list"}}}
{{mldsa_verify,16},{error,{badarg,{"pkey.c",331},"Expected 'digest' as head"}}}
{{mldsa_verify,17},{error,{badarg,{"pkey.c",329},"Bad list"}}}
{{mldsa_sign_error,1},{error,{error,{"pkey.c",649},"Can't create PKEY fromdata"}}}
{{mldsa_sign_error,2},{error,{error,{"pkey.c",649},"Can't create PKEY fromdata"}}}
{{mldsa_sign_error,3},{error,{error,{"pkey.c",649},"Can't create PKEY fromdata"}}}
{{mldsa_sign_error,4},{error,{error,{"pkey.c",621},"Invalid public key"}}}
{{mldsa_sign_error,5},{error,{badarg,{"pkey.c",556},"Invalid key tuple format"}}}
{{mldsa_sign_error,6},{error,{error,{"pkey.c",621},"Invalid public key"}}}
{{mldsa_sign_error,7},{error,{badarg,{"pkey.c",346},"Expected a binary or a list"}}}
{{mldsa_sign_error,8},{error,{badarg,{"pkey.c",346},"Expected a binary or a list"}}}
{{mldsa_sign_error,9},{error,{badarg,{"pkey.c",278},"Bad digest type"}}}
{{mldsa_sign_error,10},{error,{badarg,{"pkey.c",278},"Bad digest type"}}}
{mldsa_params,{error,function_clause}}
"""


def expected_wasm_only():
    """What crypto_subset:main(["wasm_only"]) prints on Wasm (OTP's NIF has these algorithms)."""
    lines = MLDSA.strip().splitlines()
    lines.append(f"{{notsup_generate_key,{notsup('evp.c', 259, 'Unsupported key type')}}}")
    for op in ("sign", "verify"):
        lines.append(f"{{notsup_{op},{notsup('pkey.c', 230, 'Unsupported algorithm')}}}")
    for alg in OTHER_ALGS:
        for size in (0, 3, 20000, 20001, 100000):
            reply = (notsup("hash.c", 115, "Digest type not supported in this cryptolib") if size <= 20000
                     else notsup("hash.c", 180, "Unsupported digest type"))
            lines.append(f"{{{{notsup_hash,{alg},{size}}},{reply}}}")
        lines.append(f"{{{{notsup_hash_iolist,{alg}}},{notsup('hash.c', 180, 'Unsupported digest type')}}}")
        lines.append(f"{{{{notsup_init,{alg}}},{notsup('hash.c', 180, 'Unsupported digest type')}}}")
        lines.append(f"{{{{notsup_hmac,{alg}}},{notsup('mac.c', 297, 'Unsupported digest algorithm')}}}")
    for mac in ("cmac", "poly1305"):
        lines.append(f"{{notsup_{mac},{notsup('mac.c', 391, 'Unsupported mac algorithm')}}}")
    for alg in ALGS:
        for kind in ("random", "truncated", "half", "extended", "atom"):
            for op, line in (("update", 219), ("final", 253)):
                lines.append(f'{{{{bad_state_{op},{alg},{kind}}},{{error,{{badarg,{{"hash.c",{line}}},"Bad state"}}}}}}')
    return "".join(f"{line}\n" for line in lines).encode()


def compare(actual, expected, what):
    if actual == expected:
        return
    at = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b), min(len(actual), len(expected)))
    start = actual.rfind(b"\n", 0, at) + 1
    raise SystemExit(f"{what}: output differs at byte {at} ({len(actual)} vs {len(expected)} bytes)\n"
                     f"  got:      {actual[start:at + 200]!r}\n"
                     f"  expected: {expected[start:at + 200]!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true")
    parser.add_argument("--require-gleam", action="store_true")
    parser.add_argument("--defer-soft-rt", type=Path, metavar="DIR",
                        help="export inputs to a new directory for a separate, idle-runner crypto_host.mjs soft-rt gate")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("wasm_corpus", ROOT / "scripts/test-beamc-wasm.py")
    corpus = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(corpus)
    target_dir = (ROOT / os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
    host = target_dir / "release"
    if not args.no_build:
        corpus.build("release")
    otp = os.environ.get("BEAMC_OTP29")
    erl, erlc = (Path(otp) / "bin/erl", Path(otp) / "bin/erlc") if otp else ("erl", "erlc")
    env = {k: v for k, v in os.environ.items() if not k.startswith("BEAMC_WASM_")}
    gleam = shutil.which("gleam")
    if gleam is None and args.require_gleam:
        raise SystemExit("gleam is not installed (--require-gleam)")

    def run(command, timeout=300, **kwargs):
        kwargs.setdefault("cwd", ROOT)
        out = subprocess.run(command, timeout=timeout, stdin=subprocess.DEVNULL,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs)
        if out.returncode != 0:
            raise SystemExit(f"{' '.join(map(str, command))[:300]} exited {out.returncode}\n"
                             f"{out.stderr.decode(errors='replace')[-5000:]}")
        return out

    @cache
    def lib_dir(app):
        return Path(run([erl, "-noshell", "-eval", f"io:format(\"~s\", [code:lib_dir({app})]), halt()."])
                    .stdout.decode()) / "ebin"

    def native(paths, call):
        flags = [arg for path in paths for arg in ("-pa", path)]
        return run([erl, "-noshell", *flags, "-eval", f"{call}, halt()."]).stdout

    with TemporaryDirectory(prefix="beamc-wasm-crypto-") as temp:
        scratch = Path(temp)
        abi = corpus.generate_abi(scratch, host)

        def link(beams, entry, target, output):
            out = run([host / "beamc", "--target", target, "--emit", "exe", "--entry", entry,
                       "--runtime", corpus.runtime_archive(target_dir, target, "release"),
                       "--cache-dir", corpus.cache_dir(scratch), "-o", output, *beams], env=env)
            return out.stderr.decode()

        def wasm(target, file, *guest_args, extra_env=None):
            return run(["node", "--no-warnings", CORPUS_HOST, abi, target, "normal", file, *guest_args],
                       env={**os.environ, **(extra_env or {})})

        def subset(mode):
            return native([scratch], f'crypto_subset:main(["{mode}"])')

        run([erlc, "-o", scratch, FIXTURES / "crypto_subset.erl", FIXTURES / "gleam_crypto_runner.erl"])
        stdlib = lib_dir("stdlib")
        programs = {}
        for target in TARGETS:
            programs[target] = scratch / f"crypto_subset.{target}.wasm"
            link([scratch / "crypto_subset.beam", stdlib / "rand.beam", stdlib / "lists.beam"],
                 "crypto_subset:main/1", target, programs[target])

        # 1-3. Digests, MACs, streams, iodata shapes, errors and immutability against OTP 29.
        reference = subset("diff")
        text = reference.decode()
        counts = {kind: len(re.findall(rf"(?m)^\{{\{{{kind},", text))
                  for kind in ("vector", "boundary", "hmac", "random", "equals", "exor", "strong_rand_bytes",
                               "error", "immutable")}
        assert all(counts.values()), counts
        for target in TARGETS:
            started = time.monotonic()
            compare(wasm(target, programs[target], "diff").stdout, reference, f"{target} diff")
            print(f"ok {target} matches OTP 29 byte for byte ({len(reference)} bytes, "
                  + ", ".join(f"{n} {kind}" for kind, n in counts.items())
                  + f") in {time.monotonic() - started:.1f} s")

        # Digests OTP's NIF has and the subset does not, and corrupt state binaries.
        expected = expected_wasm_only()
        for target in TARGETS:
            compare(wasm(target, programs[target], "wasm_only").stdout, expected, f"{target} wasm_only")
            print(f"ok {target} ML-DSA-87 as OTP 29 over OpenSSL 3.5; notsup for {len(OTHER_ALGS)} other digests, cmac and poly1305; "
                  f"Bad state for {len(ALGS) * 5} corrupt states ({len(expected.splitlines())} results)")

        # 4. A failing host random source raises error:low_entropy.
        expected = b"armed\n" + b"".join(b"{{low_entropy,%d},{error,low_entropy}}\n" % n for n in (1, 16, 65537))
        for target in TARGETS:
            out = run(["node", "--no-warnings", CRYPTO_HOST, abi, "low-entropy", target, programs[target]])
            compare(out.stdout, expected, f"{target} low_entropy")
            failed = int(re.search(rb"beamc_failed_random_calls=(\d+)", out.stderr)[1])
            assert failed >= 3, failed
            source = "random_bytes returning 1" if target == TARGETS[0] else "random_get returning EIO"
            print(f"ok {target} {source} raises error:low_entropy ({failed} failed host calls)")

        # 5. Soft real-time over 64 MiB inputs on the reactor.
        baseline = scratch / "soft_rt.out"
        baseline.write_bytes(subset("soft_rt"))
        if args.defer_soft_rt:
            # Preserve the exact guest tested above and its OTP reference for the isolated step.
            dest = args.defer_soft_rt
            dest.mkdir()
            shutil.copyfile(abi, dest / "abi.mjs")
            shutil.copyfile(programs[TARGETS[0]], dest / "reactor.wasm")
            shutil.copyfile(baseline, dest / "soft_rt.out")
        else:
            out = run(["node", "--no-warnings", CRYPTO_HOST, abi, "soft-rt", programs[TARGETS[0]], baseline])
            print(out.stdout.decode(), end="")

        # 6. OTP's crypto modules among the inputs are left out; crypto.app still starts.
        crypto = lib_dir("crypto")
        beams = [scratch / "crypto_subset.beam", crypto / "crypto.beam", crypto / "crypto_ec_curves.beam"]
        beams += [lib_dir(app) / f"{module}.beam" for app, modules in APP_MODULES.items() for module in modules]
        reference = subset("app")
        for target in TARGETS:
            output = scratch / f"crypto_app.{target}.wasm"
            notes = [line for line in link(beams, "crypto_subset:main/1", target, output).splitlines()
                     if line.startswith("beamc: ") and "crypto_ec_curves" in line and "crypto" in line]
            assert len(notes) == 1, notes
            out = wasm(target, output, "app")
            compare(out.stdout, reference, f"{target} crypto app")
            assert not re.search(rb"load_nif|on_load|nif_not_loaded", out.stderr), out.stderr
            print(f"ok {target} links OTP's crypto ebin without its modules ({notes[0]!r}); "
                  "application:ensure_all_started(crypto) and the calls match OTP 29")

        # 7b. Calls outside the subset are listed at link time; native targets stay silent.
        (scratch / "crypto_outside.erl").write_text(
            "-module(crypto_outside).\n-export([main/0]).\n"
            "main() ->\n    _ = crypto:hash(sha256, <<>>),\n"
            "    try crypto:pbkdf2_hmac(sha256, <<\"p\">>, <<\"s\">>, 1, 32) catch error:undef -> ok end,\n"
            "    try crypto:compute_key(ecdh, <<>>, <<>>, x25519) catch error:undef -> ok end.\n")
        run([erlc, "-o", scratch, scratch / "crypto_outside.erl"])
        outside = re.compile(r"(?m)^beamc: \S+: crypto:(\S+) is outside the runtime's crypto subset "
                             r"and raises undef if called \(imported by crypto_outside; from import "
                             r"tables, without reachability pruning\)$")
        for target in TARGETS:
            listed = outside.findall(link([scratch / "crypto_outside.beam"], "crypto_outside:main/0", target,
                                          scratch / f"crypto_outside.{target}.wasm"))
            assert listed == ["compute_key/4", "pbkdf2_hmac/5"], listed
            print(f"ok {target} lists crypto calls outside the subset at link time: {', '.join(listed)}")
        machine = {"x86_64": "x86_64", "amd64": "x86_64", "arm64": "aarch64", "aarch64": "aarch64"}[
            platform.machine().lower()]
        native_target = f"{'macos' if sys.platform == 'darwin' else sys.platform.rstrip('0123456789')}-{machine}"
        out = run([host / "beamc", "--target", native_target, "--emit", "obj", "--cache-dir", corpus.cache_dir(scratch),
                   "-o", scratch / "crypto_outside.o", scratch / "crypto_outside.beam"], env=env)
        assert "crypto subset" not in out.stderr.decode(), out.stderr
        print(f"ok {native_target} links the same module without the Wasm crypto note")

        # 7. gleam_crypto v1.6.0's own test suite.
        if gleam is None:
            print("skip gleam_crypto: gleam is not installed (pass --require-gleam to fail instead)")
            return
        project = scratch / "gleam_crypto"
        shutil.copytree(FIXTURES / "gleam_crypto", project)
        (project / "src").mkdir(exist_ok=True)
        run([gleam, "build", "--target", "erlang"], cwd=project)
        build = project / "build/dev/erlang"
        ebins = [build / app / "ebin" for app in ("gleam_stdlib", "gleam_crypto", "gleeunit", "beamc_gleam_crypto")]
        reference = native([scratch, *ebins], "gleam_crypto_runner:main()")
        tests = int(re.fullmatch(rb"ok (\d+) tests\n", reference)[1])
        beams = [scratch / "gleam_crypto_runner.beam", build / "beamc_gleam_crypto/ebin/gleam@crypto_test.beam",
                 build / "gleeunit/ebin/gleeunit@should.beam"]
        beams += sorted((build / "gleam_stdlib/ebin").glob("*.beam")) + sorted((build / "gleam_crypto/ebin").glob("*.beam"))
        beams += [stdlib / f"{module}.beam" for module in GLEAM_OTP_MODULES]
        for target in TARGETS:
            output = scratch / f"gleam_crypto.{target}.wasm"
            link(beams, "gleam_crypto_runner:main/0", target, output)
            compare(wasm(target, output).stdout, reference, f"{target} gleam_crypto")
            print(f"ok {target} gleam_crypto v1.6.0: {tests} tests pass")


if __name__ == "__main__":
    main()
