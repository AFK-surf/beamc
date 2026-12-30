#!/usr/bin/env python3
"""CI benchmark & regression-gate harness for beamc.

Measures three dimensions using deterministic, in-repo OTP 29.1.2 `.beam` fixtures:
  1. Binary size (deterministic, 0% noise):
     - Standalone stripped executable for 26 real OTP 29 + Cowboy/Cowlib/JSX/Ra modules (`pa_ci`)
     - Standalone stripped executables for all 10 official CLBG programs (total + per-program)
     - Cross-target `.o` `.text` & `.rodata` across linux-x86_64, linux-aarch64, and macos-aarch64
       on a 40-module real-world + stress (`select600`/`eex_like`/`wide_ops`) corpus
  2. Compile speed (interleaved ABBA on same runner in A/B mode; wall + user/sys CPU):
     - Cold closed-world compile (`--emit obj`, no cache) of the 40-module corpus
     - Warm 0-change rebuild (`--cache-dir`)
     - Warm 1-module body-edit rebuild (`--cache-dir`, fresh clone of warmed cache per sample)
  3. Runtime speed (interleaved ABBA on same runner in A/B mode):
     - All 10 official CLBG programs, first verified byte-for-byte against `expected/<task>.out`,
       then timed on calibrated CI workloads with output-hash equivalence checks

Usage (single baseline):
  python3 scripts/ci-bench.py --beamc target/release/beamc --beamrt target/runtime/libbeamrt.a

Usage (PR A/B regression gate on the same runner):
  python3 scripts/ci-bench.py \
      --base-beamc base/beamc --base-beamrt base/libbeamrt.a \
      --beamc head/beamc --beamrt head/libbeamrt.a \
      --json-out bench.json --md-out bench.md
"""

from __future__ import annotations

import argparse
import concurrent.futures
import glob
import hashlib
import json
import math
import os
import platform
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parent.parent

# Regression thresholds (PR A/B mode on the same runner).
SIZE_WARN_PCT = 1.0
SIZE_FAIL_PCT = 2.0

COLD_CPU_FAIL_MED_PCT = 12.0
COLD_CPU_FAIL_MIN_PCT = 8.0
WARM_CPU_FAIL_MED_PCT = 25.0
WARM_CPU_FAIL_MIN_PCT = 15.0

RT_FAIL_MED_PCT = 15.0
RT_FAIL_MIN_PCT = 10.0
RT_GEOMEAN_FAIL_PCT = 8.0

CROSS_TARGETS = ("linux-x86_64", "linux-aarch64", "macos-aarch64")

# CLBG tasks: (name, correctness_arg, bench_arg, stdin_fasta_n_or_None)
CLBG_TASKS: list[tuple[str, str, str, int | None]] = [
    ("binarytrees", "10", "15", None),
    ("fannkuchredux", "7", "9", None),
    ("fasta", "1000", "500000", None),
    ("mandelbrot", "200", "1000", None),
    ("nbody", "1000", "150000", None),
    ("pidigits", "30", "2500", None),
    ("spectralnorm", "100", "600", None),
    ("knucleotide", "0", "0", 100000),
    ("regexredux", "0", "0", 150000),
    ("revcomp", "0", "0", 250000),
]

CLBG_OTP_BASE = ("lists", "io_lib", "io_lib_format", "io_real")
CLBG_OTP_PRETTY = ("io_lib_pretty", "epp")
CLBG_USES_PRETTY = {"fannkuchredux", "regexredux"}
CLBG_USES_FILE = {"revcomp"}
CLBG_USES_RPC = {"binarytrees"}


@dataclass(frozen=True)
class Toolchain:
    label: str
    beamc: Path
    beamrt: Path


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def fmt_bytes(n: int) -> str:
    abs_n = abs(n)
    sign = "-" if n < 0 else ""
    if abs_n >= 1024 * 1024:
        return f"{sign}{abs_n / (1024 * 1024):.2f} MB"
    if abs_n >= 1024:
        return f"{sign}{abs_n / 1024:.1f} KB"
    return f"{n} B"


def fmt_signed_bytes(delta: int) -> str:
    prefix = "+" if delta > 0 else ""
    return f"{prefix}{fmt_bytes(delta)}"


def fmt_pct(pct: float) -> str:
    return f"{pct:+.2f}%"


def pct_delta(base: float, head: float) -> float:
    if base == 0:
        return 0.0 if head == 0 else 100.0
    return (head - base) * 100.0 / base


def read_elf64_sections(data: bytes) -> dict[str, int]:
    """Minimal pure-Python ELF64 section-header size reader."""
    if len(data) < 64 or data[:4] != b"\x7fELF" or data[4] != 2:
        return {}
    endian = "<" if data[5] == 1 else ">"
    e_shoff = struct.unpack_from(f"{endian}Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(f"{endian}HHH", data, 58)
    if e_shoff == 0 or e_shnum == 0 or e_shstrndx >= e_shnum:
        return {}
    shstr_hdr = e_shoff + e_shstrndx * e_shentsize
    shstr_off, shstr_size = struct.unpack_from(f"{endian}QQ", data, shstr_hdr + 24)
    shstr = data[shstr_off : shstr_off + shstr_size]
    out: dict[str, int] = {}
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        sh_name = struct.unpack_from(f"{endian}I", data, off)[0]
        sh_size = struct.unpack_from(f"{endian}Q", data, off + 32)[0]
        end = shstr.find(b"\x00", sh_name)
        name = shstr[sh_name:end].decode("ascii", errors="replace") if end != -1 else ""
        if name:
            out[name] = out.get(name, 0) + sh_size
    return out


def read_macho64_sections(data: bytes) -> dict[str, int]:
    """Minimal pure-Python 64-bit Mach-O section size reader (supports .o and executables)."""
    if len(data) < 32:
        return {}
    magic = struct.unpack_from("<I", data, 0)[0]
    if magic == 0xFEEDFACF:
        endian = "<"
    elif magic == 0xCFFAEDFE:
        endian = ">"
    else:
        return {}
    ncmds = struct.unpack_from(f"{endian}I", data, 16)[0]
    off = 32
    out: dict[str, int] = {}
    LC_SEGMENT_64 = 0x19
    for _ in range(ncmds):
        if off + 8 > len(data):
            break
        cmd, cmdsize = struct.unpack_from(f"{endian}II", data, off)
        if cmd == LC_SEGMENT_64 and off + 72 <= len(data):
            nsects = struct.unpack_from(f"{endian}I", data, off + 64)[0]
            sec_off = off + 72
            for _ in range(nsects):
                if sec_off + 80 > len(data):
                    break
                sectname = data[sec_off : sec_off + 16].split(b"\x00", 1)[0].decode("ascii", errors="replace")
                segname = data[sec_off + 16 : sec_off + 32].split(b"\x00", 1)[0].decode("ascii", errors="replace")
                size = struct.unpack_from(f"{endian}Q", data, sec_off + 40)[0]
                key = f"{segname},{sectname}"
                out[key] = out.get(key, 0) + size
                sec_off += 80
        off += cmdsize
    return out


def inspect_binary_sections(path: Path) -> dict[str, int]:
    data = path.read_bytes()
    file_bytes = len(data)
    if data[:4] == b"\x7fELF":
        secs = read_elf64_sections(data)
        text = secs.get(".text", 0)
        rodata = secs.get(".rodata", 0)
    else:
        secs = read_macho64_sections(data)
        text = secs.get("__TEXT,__text", 0)
        rodata = secs.get("__TEXT,__const", 0) + secs.get("__TEXT,__cstring", 0)
    return {
        "file_bytes": file_bytes,
        "text_bytes": text,
        "rodata_bytes": rodata,
    }


def run_timed(
    cmd: list[str],
    *,
    stdin_path: Path | None = None,
    capture_stdout: bool = False,
    cwd: Path | None = None,
) -> tuple[float, float, bytes]:
    """Run command and return (wall_ms, cpu_ms, stdout_bytes) using wait4 for exact child CPU."""
    t0 = time.perf_counter()
    stdin_f = open(stdin_path, "rb") if stdin_path is not None else subprocess.DEVNULL
    with tempfile.TemporaryFile() as stderr_f:
        try:
            proc = subprocess.Popen(
                cmd,
                stdin=stdin_f,
                stdout=subprocess.PIPE if capture_stdout else subprocess.DEVNULL,
                stderr=stderr_f,
                cwd=str(cwd) if cwd else None,
            )
            stdout_bytes = proc.stdout.read() if (capture_stdout and proc.stdout is not None) else b""
            _, status, rusage = os.wait4(proc.pid, 0)
            wall_ms = (time.perf_counter() - t0) * 1000.0
            cpu_ms = (rusage.ru_utime + rusage.ru_stime) * 1000.0
            proc.returncode = os.waitstatus_to_exitcode(status)
            if proc.returncode != 0:
                stderr_f.seek(0)
                err = stderr_f.read().decode("utf-8", errors="replace")
                raise RuntimeError(f"command failed (rc={proc.returncode}): {' '.join(cmd)}\n{err}")
            return wall_ms, cpu_ms, stdout_bytes
        finally:
            if stdin_path is not None and hasattr(stdin_f, "close"):
                stdin_f.close()


def collect_corpora() -> dict[str, list[Path]]:
    pop_eunit = sorted(Path(p) for p in glob.glob(str(ROOT / "crates/beamc-driver/tests/popular_apps_fixtures/eunit/*.beam")))
    pop_otp = sorted(Path(p) for p in glob.glob(str(ROOT / "crates/beamc-driver/tests/popular_apps_fixtures/otp/*.beam")))
    clbg_otp = [
        Path(p)
        for p in sorted(glob.glob(str(ROOT / "crates/beamc-driver/tests/clbg_fixtures/otp29/*.beam")))
        if not p.endswith("/lists.beam")
    ]
    t10a = sorted(Path(p) for p in glob.glob(str(ROOT / "crates/beamc-driver/tests/t10a_fixtures/*.beam")))
    fixtures = sorted(Path(p) for p in glob.glob(str(ROOT / "tests/fixtures/*.beam")))

    popular_exe = pop_eunit + pop_otp
    corpus_40 = popular_exe + clbg_otp + t10a + fixtures
    assert len(popular_exe) == 26, f"expected 26 popular_apps modules, got {len(popular_exe)}"
    assert len(corpus_40) == 40, f"expected 40 corpus modules, got {len(corpus_40)}"
    return {
        "popular_exe": popular_exe,
        "corpus_40": corpus_40,
    }


def clbg_world(task: str) -> list[Path]:
    base = ROOT / "crates/beamc-driver/tests/clbg_fixtures"
    files = [base / f"{task}.beam"]
    otp = list(CLBG_OTP_BASE)
    if task in CLBG_USES_PRETTY:
        otp.extend(CLBG_OTP_PRETTY)
    if task in CLBG_USES_FILE:
        otp.append("file_real")
    for mod in otp:
        files.append(base / "otp29" / f"{mod}.beam")
    if task in CLBG_USES_RPC:
        files.append(base / "shim" / "rpc.beam")
    return files


def build_popular_exe(tc: Toolchain, beams: list[Path], out_exe: Path) -> dict[str, int]:
    cmd = [
        str(tc.beamc),
        "--emit",
        "exe",
        "--entry",
        "pa_ci:main/1",
        "--runtime",
        str(tc.beamrt),
        "-o",
        str(out_exe),
        *[str(b) for b in beams],
    ]
    run_timed(cmd)
    # Smoke-verify the compiled real-world bundle actually executes cleanly.
    _, _, out = run_timed([str(out_exe), "cow_uri"], capture_stdout=True)
    if not out.strip():
        raise RuntimeError(f"popular_apps smoke produced empty output ({tc.label})")
    return inspect_binary_sections(out_exe)


def build_and_verify_one_clbg(
    tc: Toolchain,
    task: str,
    check_arg: str,
    work_dir: Path,
) -> tuple[Path, dict[str, int]]:
    clbg_dir = ROOT / "crates/beamc-driver/tests/clbg_fixtures"
    exe = work_dir / f"{tc.label}_{task}"
    beams = clbg_world(task)
    cmd = [
        str(tc.beamc),
        "--emit",
        "exe",
        "--entry",
        f"{task}:main/1",
        "--runtime",
        str(tc.beamrt),
        "-o",
        str(exe),
        *[str(b) for b in beams],
    ]
    run_timed(cmd)
    # Verify byte-for-byte correctness against official OTP 29.1.2 expected output.
    expected = (clbg_dir / "expected" / f"{task}.out").read_bytes()
    stdin_path = (clbg_dir / f"{task}-input.txt") if check_arg == "0" else None
    _, _, got = run_timed([str(exe), check_arg], stdin_path=stdin_path, capture_stdout=True)
    if got != expected:
        raise RuntimeError(
            f"CLBG correctness mismatch on {task} ({tc.label}): "
            f"got {len(got)} bytes vs expected {len(expected)} bytes"
        )
    return exe, inspect_binary_sections(exe)


def build_and_verify_clbg(tc: Toolchain, work_dir: Path) -> tuple[dict[str, Path], dict[str, dict[str, int]]]:
    exes: dict[str, Path] = {}
    sizes: dict[str, dict[str, int]] = {}
    for task, check_arg, _, _ in CLBG_TASKS:
        exe, sz = build_and_verify_one_clbg(tc, task, check_arg, work_dir)
        exes[task] = exe
        sizes[task] = sz
    return exes, sizes


def measure_one_cross_obj_size(
    tc: Toolchain,
    target: str,
    beams: list[Path],
    work_dir: Path,
) -> dict[str, int]:
    obj = work_dir / f"{tc.label}_corpus40_{target}.o"
    cmd = [
        str(tc.beamc),
        "--emit",
        "obj",
        "--target",
        target,
        "-o",
        str(obj),
        *[str(b) for b in beams],
    ]
    run_timed(cmd)
    return inspect_binary_sections(obj)


def measure_cross_obj_sizes(tc: Toolchain, beams: list[Path], work_dir: Path) -> dict[str, dict[str, int]]:
    out: dict[str, dict[str, int]] = {}
    for target in CROSS_TARGETS:
        out[target] = measure_one_cross_obj_size(tc, target, beams, work_dir)
    return out


def _is_immutable_cache_file(rel: Path) -> bool:
    """True only for content-addressed files written via temp+rename and never mutated in place."""
    parts = rel.parts
    if len(parts) != 2:
        return False
    parent, name = parts
    if name.startswith(".tmp-"):
        return False
    if parent == "packs" and name.endswith(".pack"):
        return True
    if len(parent) == 2 and name.endswith(".o") and len(name) == 64:
        stem = parent + name[:-2]
        return all(c in "0123456789abcdef" for c in stem)
    return False


def _clone_cache_dir(src: Path, dst: Path) -> None:
    """Clone a beamc cache directory, hardlinking immutable content files and copying the rest."""
    def _copy_entry(src_file: str, dst_file: str) -> None:
        rel = Path(src_file).relative_to(src)
        if _is_immutable_cache_file(rel) and not os.path.islink(src_file):
            try:
                os.link(src_file, dst_file)
                return
            except OSError:
                pass
        shutil.copy2(src_file, dst_file)

    shutil.copytree(src, dst, copy_function=_copy_entry)


def measure_binary_sizes_parallel(
    arms: list[tuple[str, Toolchain]],
    corpora: dict[str, list[Path]],
    work_dir: Path,
    *,
    skip_cross_obj: bool = False,
    skip_exe: bool = False,
    native_objs: dict[str, Path] | None = None,
) -> tuple[dict[str, Any], dict[str, dict[str, Path]]]:
    """Run all deterministic (0% noise) binary_size builds/verifications concurrently."""
    max_workers = min(4, max(1, os.cpu_count() or 1))
    host_target = host_target_name()
    pop_futs: dict[str, concurrent.futures.Future[dict[str, int]]] = {}
    clbg_futs: dict[tuple[str, str], concurrent.futures.Future[tuple[Path, dict[str, int]]]] = {}
    cross_futs: dict[tuple[str, str], concurrent.futures.Future[dict[str, int]]] = {}

    if not skip_cross_obj or not skip_exe:
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            for arm, tc in arms:
                if not skip_exe:
                    pop_futs[arm] = pool.submit(
                        build_popular_exe,
                        tc,
                        corpora["popular_exe"],
                        work_dir / f"{arm}_popular_apps",
                    )
                if not skip_cross_obj:
                    for target in CROSS_TARGETS:
                        if target == host_target and native_objs and arm in native_objs:
                            continue
                        cross_futs[(arm, target)] = pool.submit(
                            measure_one_cross_obj_size,
                            tc,
                            target,
                            corpora["corpus_40"],
                            work_dir,
                        )
                if not skip_exe:
                    for task, check_arg, _, _ in CLBG_TASKS:
                        clbg_futs[(arm, task)] = pool.submit(
                            build_and_verify_one_clbg,
                            tc,
                            task,
                            check_arg,
                            work_dir,
                        )

    size_report: dict[str, Any] = {}
    clbg_exes: dict[str, dict[str, Path]] = {}
    for arm, _ in arms:
        if skip_exe:
            pop_sz: dict[str, Any] = {"skipped": "identical_binaries"}
            clbg_total: dict[str, Any] = {"skipped": "identical_binaries"}
            clbg_sz: dict[str, Any] = {}
            exes: dict[str, Path] = {}
        else:
            pop_sz = pop_futs[arm].result()
            exes = {}
            clbg_sz = {}
            for task, _, _, _ in CLBG_TASKS:
                exe, sz = clbg_futs[(arm, task)].result()
                exes[task] = exe
                clbg_sz[task] = sz
            clbg_total = {
                "file_bytes": sum(v["file_bytes"] for v in clbg_sz.values()),
                "text_bytes": sum(v["text_bytes"] for v in clbg_sz.values()),
                "rodata_bytes": sum(v["rodata_bytes"] for v in clbg_sz.values()),
            }
        clbg_exes[arm] = exes
        if skip_cross_obj:
            cross_obj: dict[str, Any] = {
                target: {"skipped": "identical_beamc"} for target in CROSS_TARGETS
            }
        else:
            cross_obj = {
                target: (
                    inspect_binary_sections(native_objs[arm])
                    if target == host_target and native_objs and arm in native_objs
                    else cross_futs[(arm, target)].result()
                )
                for target in CROSS_TARGETS
            }
        size_report[arm] = {
            "popular_exe": pop_sz,
            "clbg_total": clbg_total,
            "clbg_each": clbg_sz,
            "cross_obj": cross_obj,
        }
    return size_report, clbg_exes


def summarize_samples(samples: list[float]) -> dict[str, float]:
    s = sorted(samples)
    return {
        "median_ms": round(statistics.median(s), 3),
        "min_ms": round(s[0], 3),
        "max_ms": round(s[-1], 3),
        "mean_ms": round(statistics.fmean(s), 3),
        "samples": [round(x, 3) for x in samples],
    }


def interleave_order(pairs: int, has_base: bool) -> list[str]:
    if not has_base:
        return ["head"] * (pairs * 2)
    seq: list[str] = []
    for _ in range(pairs):
        seq.extend(["base", "head", "head", "base"])
    return seq


def measure_compile_speed(
    base_tc: Toolchain | None,
    head_tc: Toolchain,
    corpus_40: list[Path],
    work_dir: Path,
    pairs: int,
) -> tuple[dict[str, Any], float, float, dict[str, Path]]:
    tcs = {"head": head_tc}
    if base_tc is not None:
        tcs["base"] = base_tc

    order = interleave_order(pairs, base_tc is not None)
    warm_base_mod = ROOT / "crates/beamc-driver/tests/warm_fixtures/base/warm_mod.beam"
    warm_body_mod = ROOT / "crates/beamc-driver/tests/warm_fixtures/body/warm_mod.beam"
    corpus_41_base = corpus_40 + [warm_base_mod]
    corpus_41_body = corpus_40 + [warm_body_mod]

    # Pre-warm a seed cache directory per toolchain for warm_noop and warm_body_edit.
    # This non-timed setup may run concurrently; the pool exits completely before any timed loop.
    t_seed0 = time.perf_counter()
    seed_caches: dict[str, Path] = {}

    def _warm_seed(arm: str, tc: Toolchain) -> tuple[str, Path]:
        cdir = work_dir / f"seed_cache_{arm}"
        cdir.mkdir(parents=True, exist_ok=True)
        run_timed([
            str(tc.beamc),
            "--emit",
            "obj",
            "--cache-dir",
            str(cdir),
            "-o",
            str(work_dir / f"seed_{arm}.o"),
            *[str(b) for b in corpus_41_base],
        ])
        return arm, cdir

    if len(tcs) > 1:
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            futs = [pool.submit(_warm_seed, arm, tc) for arm, tc in tcs.items()]
            for fut in futs:
                arm_k, cdir = fut.result()
                seed_caches[arm_k] = cdir
    else:
        for arm, tc in tcs.items():
            arm_k, cdir = _warm_seed(arm, tc)
            seed_caches[arm_k] = cdir
    seed_s = time.perf_counter() - t_seed0

    t_compile0 = time.perf_counter()
    results: dict[str, dict[str, dict[str, list[float]]]] = {
        "cold_40mod": {arm: {"wall": [], "cpu": []} for arm in tcs},
        "warm_noop": {arm: {"wall": [], "cpu": []} for arm in tcs},
        "warm_body_edit": {arm: {"wall": [], "cpu": []} for arm in tcs},
    }

    # 1. Cold 40-module closed-world compile (--emit obj, no cache)
    native_objs: dict[str, Path] = {}
    for idx, arm in enumerate(order):
        tc = tcs[arm]
        out_o = work_dir / f"cold_{arm}_{idx}.o"
        w, c, _ = run_timed([
            str(tc.beamc),
            "--emit",
            "obj",
            "-o",
            str(out_o),
            *[str(b) for b in corpus_40],
        ])
        native_objs.setdefault(arm, out_o)
        results["cold_40mod"][arm]["wall"].append(w)
        results["cold_40mod"][arm]["cpu"].append(c)

    # 2. Warm 0-change rebuild (--cache-dir)
    for idx, arm in enumerate(order):
        tc = tcs[arm]
        out_o = work_dir / f"warm_noop_{arm}_{idx}.o"
        w, c, _ = run_timed([
            str(tc.beamc),
            "--emit",
            "obj",
            "--cache-dir",
            str(seed_caches[arm]),
            "-o",
            str(out_o),
            *[str(b) for b in corpus_41_base],
        ])
        results["warm_noop"][arm]["wall"].append(w)
        results["warm_noop"][arm]["cpu"].append(c)

    # 3. Warm 1-module body-edit rebuild (fresh clone of warmed seed cache per run)
    for idx, arm in enumerate(order):
        tc = tcs[arm]
        run_cache = work_dir / f"warm_body_cache_{arm}_{idx}"
        _clone_cache_dir(seed_caches[arm], run_cache)
        out_o = work_dir / f"warm_body_{arm}_{idx}.o"
        w, c, _ = run_timed([
            str(tc.beamc),
            "--emit",
            "obj",
            "--cache-dir",
            str(run_cache),
            "-o",
            str(out_o),
            *[str(b) for b in corpus_41_body],
        ])
        shutil.rmtree(run_cache, ignore_errors=True)
        results["warm_body_edit"][arm]["wall"].append(w)
        results["warm_body_edit"][arm]["cpu"].append(c)

    formatted: dict[str, Any] = {}
    for metric, arms in results.items():
        formatted[metric] = {}
        for arm, series in arms.items():
            formatted[metric][arm] = {
                "wall": summarize_samples(series["wall"]),
                "cpu": summarize_samples(series["cpu"]),
            }
    compile_s = time.perf_counter() - t_compile0
    return formatted, seed_s, compile_s, native_objs


def measure_runtime_speed(
    base_exes: dict[str, Path] | None,
    head_exes: dict[str, Path],
    work_dir: Path,
    pairs: int,
) -> dict[str, Any]:
    # Generate deterministic FASTA inputs for stdin benchmarks using head's verified fasta exe.
    fasta_inputs: dict[int, Path] = {}
    for _, _, _, fasta_n in CLBG_TASKS:
        if fasta_n is not None and fasta_n not in fasta_inputs:
            path = work_dir / f"fasta_{fasta_n}.txt"
            _, _, data = run_timed([str(head_exes["fasta"]), str(fasta_n)], capture_stdout=True)
            path.write_bytes(data)
            fasta_inputs[fasta_n] = path

    order = interleave_order(pairs, base_exes is not None)
    out: dict[str, Any] = {}

    for task, _, bench_arg, fasta_n in CLBG_TASKS:
        stdin_path = fasta_inputs[fasta_n] if fasta_n is not None else None
        exes = {"head": head_exes[task]}
        if base_exes is not None:
            exes["base"] = base_exes[task]

        # Warmup + output hash verification across base & head.
        hashes: dict[str, str] = {}
        for arm, exe in exes.items():
            _, _, stdout_b = run_timed([str(exe), bench_arg], stdin_path=stdin_path, capture_stdout=True)
            hashes[arm] = hashlib.sha256(stdout_b).hexdigest()
        if "base" in hashes and hashes["base"] != hashes["head"]:
            raise RuntimeError(
                f"Runtime benchmark output mismatch on {task}({bench_arg}): "
                f"base={hashes['base'][:12]} head={hashes['head'][:12]}"
            )

        wall_samples: dict[str, list[float]] = {arm: [] for arm in exes}
        cpu_samples: dict[str, list[float]] = {arm: [] for arm in exes}
        for arm in order:
            w, c, _ = run_timed([str(exes[arm]), bench_arg], stdin_path=stdin_path, capture_stdout=False)
            wall_samples[arm].append(w)
            cpu_samples[arm].append(c)

        out[task] = {
            "arg": f"fasta({fasta_n})" if fasta_n is not None else bench_arg,
            "sha256": hashes["head"][:12],
        }
        for arm in exes:
            out[task][arm] = {
                "wall": summarize_samples(wall_samples[arm]),
                "cpu": summarize_samples(cpu_samples[arm]),
            }
    return out


def evaluate_and_render(
    report: dict[str, Any],
    *,
    is_ab: bool,
) -> tuple[str, list[str], list[str]]:
    failures: list[str] = []
    warnings: list[str] = []
    lines: list[str] = []

    host = report["host"]
    mode_str = "PR A/B (`base` vs `head`, interleaved ABBA on same runner)" if is_ab else "Baseline (`main`)"
    lines.append(f"## beamc CI Benchmark — `{host['target']}` ({mode_str})")
    lines.append("")
    lines.append(
        f"- **Host**: `{host['os']}` `{host['arch']}` ({host['cpus']} vCPU) | "
        f"**head**: `{host['head_version']}`"
        + (f" | **base**: `{host['base_version']}`" if is_ab else "")
    )
    lines.append("")

    # 1. Binary Size
    lines.append("### 1. Binary Size (Deterministic)")
    lines.append("")
    sz = report["binary_size"]
    if is_ab:
        lines.append("| Target / Binary | Base | Head | Delta | Delta % | Status |")
        lines.append("|---|---:|---:|---:|---:|---|")
    else:
        lines.append("| Target / Binary | Size | `.text` | `.rodata` |")
        lines.append("|---|---:|---:|---:|")

    size_rows: list[tuple[str, dict[str, int], dict[str, int] | None, str]] = [
        (
            "popular_apps exe (26 mods, stripped)",
            sz["head"]["popular_exe"],
            sz["base"]["popular_exe"] if is_ab else None,
            "file_bytes",
        ),
        (
            "popular_apps exe `.text`",
            sz["head"]["popular_exe"],
            sz["base"]["popular_exe"] if is_ab else None,
            "text_bytes",
        ),
        (
            "CLBG 10 exes total (stripped)",
            sz["head"]["clbg_total"],
            sz["base"]["clbg_total"] if is_ab else None,
            "file_bytes",
        ),
        (
            "CLBG 10 exes `.text` total",
            sz["head"]["clbg_total"],
            sz["base"]["clbg_total"] if is_ab else None,
            "text_bytes",
        ),
    ]
    for tgt in CROSS_TARGETS:
        size_rows.append((
            f"40-mod corpus `.o` `.text` ({tgt})",
            sz["head"]["cross_obj"][tgt],
            sz["base"]["cross_obj"][tgt] if is_ab else None,
            "text_bytes",
        ))

    for label, h_rec, b_rec, key in size_rows:
        if "skipped" in h_rec or (b_rec is not None and "skipped" in b_rec):
            reason = h_rec.get("skipped") or (b_rec.get("skipped") if b_rec is not None else "skipped")
            if is_ab:
                lines.append(f"| {label} | — | — | — | — | SKIP ({reason}) |")
            else:
                lines.append(f"| {label} | — | — | SKIP ({reason}) |")
            continue
        hv = h_rec[key]
        if is_ab:
            assert b_rec is not None
            bv = b_rec[key]
            d = hv - bv
            p = pct_delta(bv, hv)
            status = "OK"
            if p > SIZE_FAIL_PCT:
                status = f"FAIL (> +{SIZE_FAIL_PCT:.1f}%)"
                failures.append(f"Binary size regression: {label}: {fmt_bytes(bv)} -> {fmt_bytes(hv)} ({fmt_pct(p)})")
            elif p > SIZE_WARN_PCT:
                status = f"WARN (> +{SIZE_WARN_PCT:.1f}%)"
                warnings.append(f"Binary size warning: {label}: {fmt_bytes(bv)} -> {fmt_bytes(hv)} ({fmt_pct(p)})")
            lines.append(
                f"| {label} | {fmt_bytes(bv)} ({bv:,} B) | {fmt_bytes(hv)} ({hv:,} B) | "
                f"{fmt_signed_bytes(d)} | {fmt_pct(p)} | {status} |"
            )
        else:
            if key == "file_bytes":
                lines.append(
                    f"| {label} | {fmt_bytes(hv)} ({hv:,} B) | "
                    f"{fmt_bytes(h_rec['text_bytes'])} | {fmt_bytes(h_rec['rodata_bytes'])} |"
                )
            elif label.startswith("40-mod"):
                lines.append(
                    f"| {label} | {fmt_bytes(h_rec['file_bytes'])} | "
                    f"{fmt_bytes(h_rec['text_bytes'])} ({hv:,} B) | {fmt_bytes(h_rec['rodata_bytes'])} |"
                )
    lines.append("")

    # 2. Compile Speed
    lines.append("### 2. Compile Speed")
    lines.append("")
    cs = report["compile_speed"]
    if "skipped" in cs:
        lines.append(f"Skipped (`{cs['skipped']}`): base and head `beamc` are byte-identical (`--emit obj` does not read `libbeamrt.a`).")
        lines.append("")
    else:
        compile_meta = [
            ("cold_40mod", "Cold 40-mod closed-world (`--emit obj`)", COLD_CPU_FAIL_MED_PCT, COLD_CPU_FAIL_MIN_PCT),
            ("warm_noop", "Warm 0-change rebuild (`--cache-dir`)", None, None),
            ("warm_body_edit", "Warm 1-mod body edit (`--cache-dir`)", WARM_CPU_FAIL_MED_PCT, WARM_CPU_FAIL_MIN_PCT),
        ]
        if is_ab:
            lines.append("| Workload | Base Wall (med) | Head Wall (med) | Wall % | Base CPU (med / min) | Head CPU (med / min) | CPU Med % | Status |")
            lines.append("|---|---:|---:|---:|---:|---:|---:|---|")
        else:
            lines.append("| Workload | Wall med (min..max) | CPU med (min..max) |")
            lines.append("|---|---:|---:|")

        for key, label, fail_med, fail_min in compile_meta:
            h = cs[key]["head"]
            if is_ab:
                b = cs[key]["base"]
                w_pct = pct_delta(b["wall"]["median_ms"], h["wall"]["median_ms"])
                c_med_pct = pct_delta(b["cpu"]["median_ms"], h["cpu"]["median_ms"])
                c_min_pct = pct_delta(b["cpu"]["min_ms"], h["cpu"]["min_ms"])
                status = "OK"
                if fail_med is not None and fail_min is not None and c_med_pct > fail_med and c_min_pct > fail_min:
                    status = f"FAIL (med > +{fail_med:.0f}% & min > +{fail_min:.0f}%)"
                    failures.append(
                        f"Compile speed regression: {label}: CPU med {b['cpu']['median_ms']:.1f} -> "
                        f"{h['cpu']['median_ms']:.1f} ms ({fmt_pct(c_med_pct)}), min {fmt_pct(c_min_pct)}"
                    )
                elif fail_med is not None and c_med_pct > fail_med * 0.5:
                    status = "WARN"
                    warnings.append(
                        f"Compile speed warning: {label}: CPU med {fmt_pct(c_med_pct)} (min {fmt_pct(c_min_pct)})"
                    )
                lines.append(
                    f"| {label} | {b['wall']['median_ms']:.1f} ms | {h['wall']['median_ms']:.1f} ms | "
                    f"{fmt_pct(w_pct)} | {b['cpu']['median_ms']:.1f} / {b['cpu']['min_ms']:.1f} ms | "
                    f"{h['cpu']['median_ms']:.1f} / {h['cpu']['min_ms']:.1f} ms | {fmt_pct(c_med_pct)} | {status} |"
                )
            else:
                lines.append(
                    f"| {label} | {h['wall']['median_ms']:.1f} ms ({h['wall']['min_ms']:.1f}..{h['wall']['max_ms']:.1f}) | "
                    f"{h['cpu']['median_ms']:.1f} ms ({h['cpu']['min_ms']:.1f}..{h['cpu']['max_ms']:.1f}) |"
                )
        lines.append("")

    # 3. Runtime Speed
    lines.append("### 3. Runtime Speed (10 Official CLBG Benchmarks)")
    lines.append("")
    rt = report["runtime_speed"]
    if "skipped" in rt:
        lines.append(f"Skipped (`{rt['skipped']}`): base and head `beamc` and `libbeamrt.a` are byte-identical.")
        lines.append("")
    else:
        if is_ab:
            lines.append("| Benchmark | Input | Base Med (min) | Head Med (min) | Med % | Min % | Status |")
            lines.append("|---|---|---:|---:|---:|---:|---|")
        else:
            lines.append("| Benchmark | Input | Wall Med (min..max) | CPU Med | Stripped Exe |")
            lines.append("|---|---|---:|---:|---:|")

        ratios: list[float] = []
        for task, _, _, _ in CLBG_TASKS:
            rec = rt[task]
            h = rec["head"]
            if is_ab:
                b = rec["base"]
                m_pct = pct_delta(b["wall"]["median_ms"], h["wall"]["median_ms"])
                min_pct = pct_delta(b["wall"]["min_ms"], h["wall"]["min_ms"])
                if b["wall"]["median_ms"] > 0:
                    ratios.append(h["wall"]["median_ms"] / b["wall"]["median_ms"])
                status = "OK"
                if m_pct > RT_FAIL_MED_PCT and min_pct > RT_FAIL_MIN_PCT:
                    status = f"FAIL (med > +{RT_FAIL_MED_PCT:.0f}% & min > +{RT_FAIL_MIN_PCT:.0f}%)"
                    failures.append(
                        f"Runtime regression: {task}({rec['arg']}): med {b['wall']['median_ms']:.1f} -> "
                        f"{h['wall']['median_ms']:.1f} ms ({fmt_pct(m_pct)}), min {fmt_pct(min_pct)}"
                    )
                elif m_pct > RT_FAIL_MED_PCT * 0.6:
                    status = "WARN"
                    warnings.append(
                        f"Runtime warning: {task}({rec['arg']}): med {fmt_pct(m_pct)} (min {fmt_pct(min_pct)})"
                    )
                lines.append(
                    f"| `{task}` | `{rec['arg']}` | {b['wall']['median_ms']:.1f} ms ({b['wall']['min_ms']:.1f}) | "
                    f"{h['wall']['median_ms']:.1f} ms ({h['wall']['min_ms']:.1f}) | "
                    f"{fmt_pct(m_pct)} | {fmt_pct(min_pct)} | {status} |"
                )
            else:
                exe_b = sz["head"]["clbg_each"][task]["file_bytes"]
                lines.append(
                    f"| `{task}` | `{rec['arg']}` | {h['wall']['median_ms']:.1f} ms "
                    f"({h['wall']['min_ms']:.1f}..{h['wall']['max_ms']:.1f}) | "
                    f"{h['cpu']['median_ms']:.1f} ms | {fmt_bytes(exe_b)} |"
                )

        if is_ab and ratios:
            geomean = math.exp(sum(math.log(r) for r in ratios) / len(ratios))
            geo_pct = (geomean - 1.0) * 100.0
            geo_status = "OK"
            if geo_pct > RT_GEOMEAN_FAIL_PCT:
                geo_status = f"FAIL (> +{RT_GEOMEAN_FAIL_PCT:.0f}%)"
                failures.append(f"Runtime geomean regression across 10 CLBG tasks: {fmt_pct(geo_pct)}")
            lines.append(f"| **Geomean (10 CLBG)** | — | — | — | **{fmt_pct(geo_pct)}** | — | **{geo_status}** |")
        lines.append("")

    if failures:
        lines.append("### Regression Gate: FAILED")
        for f in failures:
            lines.append(f"- {f}")
        lines.append("")
    elif warnings:
        lines.append("### Regression Gate: PASSED (with warnings)")
        for w in warnings:
            lines.append(f"- {w}")
        lines.append("")
    else:
        lines.append("### Regression Gate: PASSED")
        lines.append("")

    return "\n".join(lines), failures, warnings


def beamc_version(beamc: Path) -> str:
    try:
        _, _, out = run_timed([str(beamc), "--version"], capture_stdout=True)
        return out.decode("utf-8", errors="replace").strip()
    except RuntimeError:
        return "unknown"


def host_target_name() -> str:
    sys_name = platform.system().lower()
    mach = platform.machine().lower()
    arch = "x86_64" if mach in ("x86_64", "amd64") else ("aarch64" if mach in ("aarch64", "arm64") else mach)
    if sys_name == "darwin":
        return f"macos-{arch}"
    return f"{sys_name}-{arch}"


def main() -> int:
    ap = argparse.ArgumentParser(description="beamc CI benchmark and regression gate")
    ap.add_argument("--beamc", required=True, type=Path, help="Path to head beamc binary")
    ap.add_argument("--beamrt", required=True, type=Path, help="Path to head libbeamrt.a")
    ap.add_argument("--base-beamc", type=Path, default=None, help="Path to base beamc binary (enables PR A/B gate)")
    ap.add_argument("--base-beamrt", type=Path, default=None, help="Path to base libbeamrt.a")
    ap.add_argument("--pairs", type=int, default=3, help="ABBA pair count (default 3 => 6 samples per arm)")
    ap.add_argument("--json-out", type=Path, default=None, help="Write structured JSON report here")
    ap.add_argument("--md-out", type=Path, default=None, help="Write Markdown summary here")
    ap.add_argument(
        "--no-skip",
        action="store_true",
        help="Run all benchmarks even when base and head binaries are byte-identical",
    )
    ap.add_argument(
        "--allow-regression",
        action="store_true",
        default=os.environ.get("BEAMC_BENCH_ALLOW_REGRESSION") == "1",
        help="Report regressions without returning non-zero exit code",
    )
    args = ap.parse_args()

    if (args.base_beamc is None) != (args.base_beamrt is None):
        ap.error("--base-beamc and --base-beamrt must be passed together")

    head_tc = Toolchain("head", args.beamc.resolve(), args.beamrt.resolve())
    base_tc = (
        Toolchain("base", args.base_beamc.resolve(), args.base_beamrt.resolve())
        if args.base_beamc is not None
        else None
    )
    is_ab = base_tc is not None

    same_beamc = base_tc is not None and file_sha256(base_tc.beamc) == file_sha256(head_tc.beamc)
    same_beamrt = base_tc is not None and file_sha256(base_tc.beamrt) == file_sha256(head_tc.beamrt)
    skip_compile = is_ab and same_beamc and not args.no_skip
    skip_runtime = is_ab and same_beamc and same_beamrt and not args.no_skip

    corpora = collect_corpora()
    with tempfile.TemporaryDirectory(prefix="beamc-ci-bench-") as tmp:
        work = Path(tmp)

        arms: list[tuple[str, Toolchain]] = ([("base", base_tc)] if base_tc else []) + [("head", head_tc)]
        if skip_compile:
            compile_report: dict[str, Any] = {"skipped": "identical_beamc"}
            seed_caches_s = 0.0
            compile_speed_s = 0.0
            native_objs: dict[str, Path] = {}
        else:
            compile_report, seed_caches_s, compile_speed_s, native_objs = measure_compile_speed(
                base_tc, head_tc, corpora["corpus_40"], work, args.pairs
            )

        t_size0 = time.perf_counter()
        size_report, clbg_exes = measure_binary_sizes_parallel(
            arms,
            corpora,
            work,
            skip_cross_obj=skip_compile,
            skip_exe=skip_runtime,
            native_objs=native_objs,
        )
        binary_size_s = time.perf_counter() - t_size0

        if skip_runtime:
            runtime_report: dict[str, Any] = {"skipped": "identical_binaries"}
            runtime_speed_s = 0.0
        else:
            t_rt0 = time.perf_counter()
            runtime_report = measure_runtime_speed(
                clbg_exes.get("base"),
                clbg_exes["head"],
                work,
                args.pairs,
            )
            runtime_speed_s = time.perf_counter() - t_rt0

        skipped_parts: list[str] = []
        if skip_compile:
            skipped_parts.append("compile+cross_obj=identical_beamc")
        if skip_runtime:
            skipped_parts.append("exe+runtime=identical_binaries")
        skip_suffix = f" skipped={','.join(skipped_parts)}" if skipped_parts else ""
        print(
            f"[ci-bench] binary_size={binary_size_s:.1f}s seed_caches={seed_caches_s:.1f}s "
            f"compile_speed={compile_speed_s:.1f}s runtime_speed={runtime_speed_s:.1f}s{skip_suffix}",
            file=sys.stderr,
        )

    head_version = beamc_version(head_tc.beamc)
    if base_tc is None:
        base_version = None
    elif same_beamc:
        base_version = head_version
    else:
        base_version = beamc_version(base_tc.beamc)

    report = {
        "host": {
            "os": platform.system(),
            "arch": platform.machine(),
            "target": host_target_name(),
            "cpus": os.cpu_count() or 1,
            "head_version": head_version,
            "base_version": base_version,
            **(
                {
                    "same_beamc": same_beamc,
                    "same_beamrt": same_beamrt,
                    **({"no_skip": True} if args.no_skip else {}),
                }
                if is_ab
                else {}
            ),
        },
        "binary_size": size_report,
        "compile_speed": compile_report,
        "runtime_speed": runtime_report,
    }

    md, failures, warnings = evaluate_and_render(report, is_ab=is_ab)
    report["gate"] = {
        "passed": len(failures) == 0,
        "failures": failures,
        "warnings": warnings,
    }

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if args.md_out is not None:
        args.md_out.parent.mkdir(parents=True, exist_ok=True)
        args.md_out.write_text(md, encoding="utf-8")

    print(md)
    if failures and not args.allow_regression:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
