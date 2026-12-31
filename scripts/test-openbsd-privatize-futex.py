#!/usr/bin/env python3
"""Unit tests for scripts/openbsd-privatize-futex.sh.

Exercises:
1. Rewriting `futex` inside an archive to `__beamrt_openbsd_private_futex`
   without touching an external NIF object's `futex` reference.
2. Appending `beamrt_openbsd_futex_stub.o` which defines `__beamrt_openbsd_private_futex`
   and calls real `futex(uaddr, op | 0x80, ...)`.
3. Idempotency when `apply` runs twice on the same archive.
4. `verify` rejecting an archive with an unrewritten `futex` reference outside the stub.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts" / "openbsd-privatize-futex.sh"
STUB_SYM = "__beamrt_openbsd_private_futex"


def find_llvm_tool(name: str) -> str:
    host = None
    for line in subprocess.check_output(["rustc", "-vV"], text=True).splitlines():
        if line.startswith("host:"):
            host = line.split(":", 1)[1].strip()
            break
    if host:
        sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
        candidate = Path(sysroot) / "lib" / "rustlib" / host / "bin" / name
        if candidate.is_file() and os.access(candidate, os.X_OK):
            return str(candidate)
    found = shutil.which(name)
    if found:
        return found
    raise unittest.SkipTest(f"missing {name} (install llvm-tools via rustup)")


def run(cmd, **kwargs):
    return subprocess.run(cmd, text=True, capture_output=True, **kwargs)


class OpenBsdPrivatizeFutexTest(unittest.TestCase):
    def setUp(self):
        self.llvm_ar = find_llvm_tool("llvm-ar")
        self.llvm_nm = find_llvm_tool("llvm-nm")
        find_llvm_tool("llvm-objcopy")
        self.host_triple = None
        for line in subprocess.check_output(["rustc", "-vV"], text=True).splitlines():
            if line.startswith("host:"):
                self.host_triple = line.split(":", 1)[1].strip()
                break
        if not self.host_triple or "linux" not in self.host_triple:
            self.skipTest("requires ELF host with rustc core rlib for stub compilation")
        sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
        self.deps_dir = Path(sysroot) / "lib" / "rustlib" / self.host_triple / "lib"
        if not list(self.deps_dir.glob("libcore-*.rlib")):
            self.skipTest(f"no libcore-*.rlib in {self.deps_dir}")

    def test_apply_verify_idempotent_and_nif_isolated(self):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            caller_rs = t / "caller.rs"
            caller_rs.write_text(
                """#![no_std]
use core::ffi::{c_int, c_void};
unsafe extern "C" {
    fn futex(uaddr: *mut u32, op: c_int, val: c_int, timeout: *const c_void, uaddr2: *mut u32) -> c_int;
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn runtime_wait(uaddr: *mut u32) -> c_int {
    unsafe { futex(uaddr, 1, 0, core::ptr::null(), core::ptr::null_mut()) }
}
"""
            )
            nif_rs = t / "user_nif.rs"
            nif_rs.write_text(
                """#![no_std]
use core::ffi::{c_int, c_void};
unsafe extern "C" {
    fn futex(uaddr: *mut u32, op: c_int, val: c_int, timeout: *const c_void, uaddr2: *mut u32) -> c_int;
}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn user_nif_shared_wait(uaddr: *mut u32) -> c_int {
    unsafe { futex(uaddr, 1, 0, core::ptr::null(), core::ptr::null_mut()) }
}
"""
            )
            caller_obj = t / "caller.o"
            nif_obj = t / "user_nif.o"
            for src, obj in ((caller_rs, caller_obj), (nif_rs, nif_obj)):
                res = run([
                    "rustc", "--edition=2024", "--crate-type=lib", "--emit=obj",
                    "-C", "opt-level=2", "-C", "panic=abort",
                    "-o", str(obj), str(src),
                ])
                self.assertEqual(res.returncode, 0, res.stderr)

            archive = t / "libbeamrt.a"
            res = run([self.llvm_ar, "rcs", str(archive), str(caller_obj)])
            self.assertEqual(res.returncode, 0, res.stderr)

            # Before apply, verify must fail because `caller.o` has raw `futex`.
            res = run(["bash", str(SCRIPT), "verify", str(archive)])
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("unrewritten `futex`", res.stderr)

            # Apply and check symbols.
            res = run(["bash", str(SCRIPT), "apply", self.host_triple, str(archive), str(self.deps_dir)])
            self.assertEqual(res.returncode, 0, res.stderr + res.stdout)

            # Re-running apply is idempotent.
            res = run(["bash", str(SCRIPT), "apply", self.host_triple, str(archive), str(self.deps_dir)])
            self.assertEqual(res.returncode, 0, res.stderr + res.stdout)

            # External NIF object stays completely untouched (`U futex`, no private stub ref).
            nif_nm = run([self.llvm_nm, str(nif_obj)])
            self.assertEqual(nif_nm.returncode, 0, nif_nm.stderr)
            self.assertIn("U futex", nif_nm.stdout)
            self.assertNotIn(STUB_SYM, nif_nm.stdout)

            # Tampering by adding an unrewritten `futex` member must make `verify` fail.
            res = run([self.llvm_ar, "rcs", str(archive), str(nif_obj)])
            self.assertEqual(res.returncode, 0, res.stderr)
            res = run(["bash", str(SCRIPT), "verify", str(archive)])
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("unrewritten `futex`", res.stderr)


if __name__ == "__main__":
    unittest.main()
