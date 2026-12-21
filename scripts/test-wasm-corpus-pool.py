#!/usr/bin/env python3
"""Exercise the corpus host and its failure boundaries without building beamc."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile
import threading
import unittest
from unittest.mock import Mock

if __package__:
    from .wasm_corpus_pool import CorpusPool
else:
    from wasm_corpus_pool import CorpusPool


HOST = Path(__file__).with_name("run-wasm-corpus.mjs").resolve()

# A second invocation of the same instance would trap. The fatal case
# reports the same four-word block as the runtime after an allocation fails.
GUEST = r"""
__attribute__((import_module("wasi_snapshot_preview1"), import_name("fd_write")))
extern int emit(int, const void *, int, int *);
static int mode, started;
int beamrt_wasm_set_stress(int value) { mode = value; return 0; }
int *beamrt_wasm_fatal(void) {
    static int block[] = {42, 2, 17, 23};
    return block;
}
void _start(void) {
    if (started++ || mode == 2) __builtin_trap();
    if (mode == 1) {
        struct { const char *ptr; int len; } bytes = {"\0\xff\n", 3};
        int n;
        emit(1, &bytes, 1, &n);
        emit(2, &bytes, 1, &n);
    }
}
"""


class CorpusPoolTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_shutdown_preserves_original_exception(self):
        worker = Mock()
        worker.close.return_value = -9
        original = ValueError("case failed")
        with self.assertRaises(ValueError) as caught:
            with CorpusPool(HOST) as pool:
                pool.workers.add(worker)
                raise original
        self.assertIs(caught.exception, original)
        worker.close.assert_called_once_with(abort=True)

        worker.reset_mock()
        with self.assertRaisesRegex(RuntimeError, "shutdown failed"):
            with CorpusPool(HOST) as pool:
                pool.workers.add(worker)
        worker.close.assert_called_once_with(abort=False)

    def test_worker_failure_is_not_a_guest_status(self):
        host = self.root / "fake.mjs"
        host.write_text("""
import { createInterface } from 'node:readline';
import { writeFileSync } from 'node:fs';
for await (const line of createInterface({ input: process.stdin })) {
  const [id, dir, [op]] = JSON.parse(line);
  writeFileSync(dir + '/stdout', String(process.pid));
  writeFileSync(dir + '/stderr', '');
  if (op === 'exit') process.exit(3);
  if (op === 'partial') { process.stdout.write('['); continue; }
  if (op === 'ok') console.log(JSON.stringify([id, 0]));
  else if (op === 'bad') console.log('bad');
  else console.log(JSON.stringify([id, JSON.parse(op)]));
}
""")
        with CorpusPool(host) as pool:
            previous = pool.run(["ok"], 5).stdout
            for bad in ("bad", "true", "-1", "256", "exit", "partial"):
                with self.subTest(bad=bad):
                    if bad == "partial":
                        with self.assertRaises(subprocess.TimeoutExpired):
                            pool.run([bad], 0.25)
                    else:
                        with self.assertRaises(ValueError):
                            pool.run([bad], 5)
                    current = pool.run(["ok"], 5).stdout
                    self.assertNotEqual(current, previous)
                    previous = current

    def test_isolation_binary_output_and_fatal(self):
        abi = self.root / "abi.mjs"
        abi.write_text("export const HOST_OK=0, STRESS_GC=1, STRESS_STACK=2, FATAL_MAGIC=42;")
        obj = self.root / "guest.o"
        wasm = self.root / "guest.wasm"
        subprocess.run([os.getenv("WASM_CLANG", "clang"), "--target=wasm32-wasip1",
                        "-c", "-x", "c", "-", "-o", obj], input=GUEST, text=True, check=True)
        subprocess.run([os.getenv("WASM_LD", "wasm-ld"), "--export=beamrt_wasm_set_stress",
                        "--export=beamrt_wasm_fatal", obj, "-o", wasm], check=True)
        with CorpusPool(HOST) as pool:
            for mode, flags, code, out, err in [
                ("gc", (), 0, b"\0\xff\n", b"\0\xff\n"),
                ("normal", ("--liftoff-only", "--stack-size=96"), 0, b"", b""),
                ("stack", (), 3, b"", b"beamc_wasm_fatal=2,17,23\n"),
                ("normal", (), 0, b"", b""),
            ]:
                child = pool.run([abi, "wasm32-wasip1", mode, wasm], 5, flags=flags)
                self.assertEqual((child.returncode, child.stdout, child.stderr), (code, out, err))
            self.assertEqual(len(pool.workers), 2)

            barrier = threading.Barrier(2, timeout=5)

            def measure():
                barrier.wait()
                result = pool.run([abi, "wasm32-wasip1", "normal", wasm], 5,
                                  env=dict(os.environ, BEAMC_WASM_REPORT_MEMORY="1"))
                self.assertEqual(result.returncode, 0)
                self.assertRegex(result.stderr, rb"^\nbeamc_wasm_peak_bytes=\d+\n$")

            with ThreadPoolExecutor(2) as threads:
                futures = [threads.submit(measure) for _ in range(2)]
                for future in futures:
                    future.result()
            self.assertEqual(len(pool.workers), 4)


if __name__ == "__main__":
    unittest.main()
