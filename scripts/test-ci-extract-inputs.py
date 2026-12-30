"""End-to-end tests with a tiny extractor and a fake Charon, no toolchain."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = "scripts/ci-extract-inputs.py"

EXTRACT = r"""
set -eu
test "$1" = --check-inputs
export RUSTUP_TOOLCHAIN=fixture
export EXTRACT_INPUTS_PY="$PWD/proofs/scripts/extract-inputs.py"
log="$PWD/proofs/.lake/extract/inputs.log"
mkdir -p "$(dirname "$log")"
for name in warm first last; do
    export EXTRACT_SLICE=$name
    if [[ $name = last && ${DROP:-} = slice ]]; then continue; fi
    file="$PWD/$name-original.llbc"
    (cd scripts && charon cargo "$name" --dest-file "$file")
    test -f "$file"
    if [[ $name = last && ${DROP:-} = digest ]]; then continue; fi
    command python3 "$EXTRACT_INPUTS_PY" digest "$file" "$PWD/proofs/.deps/bin/aeneas" -- "one arg" "$file"
done
command python3 "$EXTRACT_INPUTS_PY" check "$PWD/proofs/BeamcCore/extract-inputs.json" "$log" warm first last
"""

CHARON = r"""#!/bin/bash
set -eu
[[ $PWD = */scripts && $RUSTUP_TOOLCHAIN = fixture ]]
[[ $CARGO_INCREMENTAL = 1 && $CARGO_PROFILE_DEV_DEBUG = 0 && $RUSTFLAGS = -Copt-level=0 ]]
if [[ $2 = warm ]]; then
    mkdir -p "$CARGO_TARGET_DIR"
    touch "$CARGO_TARGET_DIR/warm"
else
    test -f "$CARGO_TARGET_DIR/warm"
    if [[ -n ${BARRIER:-} && $2 = last ]]; then
        [[ $CARGO_TARGET_DIR != "$(dirname "$PWD")/target" ]]
    fi
fi
if [[ $2 = last && -n ${FAIL:-} ]]; then echo "last failed" >&2; exit 9; fi
if [[ -n ${BARRIER:-} ]]; then
    if [[ $2 = first ]]; then read -r line < barrier; fi
    if [[ $2 = last ]]; then echo ready > barrier; fi
fi
echo "$2" > "$4"
"""

CHECKER = r"""
import sys
def expand(slices):
    return set(slices)
def short_runs(keys, slices):
    return set(slices) - {key.split('/')[0] for key in keys}
if __name__ == "__main__":
    if sys.argv[1] == "digest":
        name = open(sys.argv[2]).read().strip()
        assert sys.argv[4:6] == ["--", "one arg"]
        assert sys.argv[6].endswith(name + "-original.llbc")
        print("temporary cache", name)
    else:
        assert sys.argv[1] == "check"
        assert open(sys.argv[3]).read() == "".join(f"{s}/{s}-original {s}\n" for s in sys.argv[4:])
        print("checked")
"""


class TestReplay(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        for d in ("scripts", "proofs/.deps/bin", "proofs/scripts", "proofs/BeamcCore"):
            (self.root / d).mkdir(parents=True)
        shutil.copy(ROOT / SCRIPT, self.root / SCRIPT)
        scripts = self.root / "proofs/scripts"
        (scripts / "extract.sh").write_text(EXTRACT)
        (scripts / "extract-inputs.py").write_text(CHECKER)
        (scripts / "setup-aeneas.sh").write_text('AENEAS_TAG="test"\n')
        tools = self.root / "proofs/.deps/bin"
        (tools / "TAG").write_text("test")
        for name in ("charon", "aeneas"):
            (tools / name).write_text(CHARON)
            (tools / name).chmod(0o700)
        rows = {f"{s}/{s}-original": s for s in ("warm", "first", "last")}
        (self.root / "proofs/BeamcCore/extract-inputs.json").write_text(json.dumps(rows))

    def invoke(self, jobs, **env):
        return subprocess.run([sys.executable, SCRIPT, "--jobs", str(jobs)], cwd=self.root,
                              env=dict(os.environ, **env), capture_output=True, text=True, timeout=10)

    def test_parallel_matches_serial(self):
        log = self.root / "proofs/.lake/extract/inputs.log"
        serial = self.invoke(1)
        self.assertEqual(serial.returncode, 0, serial.stderr)
        expected = log.read_bytes()
        os.mkfifo(self.root / "scripts/barrier")
        parallel = self.invoke(4, BARRIER="1")
        self.assertEqual(parallel.returncode, 0, parallel.stderr)
        self.assertIn("checked", parallel.stdout)
        self.assertEqual(log.read_bytes(), expected)

    def test_worker_failure(self):
        result = self.invoke(4, FAIL="1")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("last failed", result.stderr)
        self.assertNotIn("checked", result.stdout)

    def test_missing_records(self):
        for kind in ("slice", "digest"):
            with self.subTest(kind=kind):
                result = self.invoke(4, DROP=kind)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("incomplete", result.stderr)
                self.assertFalse((self.root / "target").exists())


class TestWorkflow(unittest.TestCase):
    def test_inputs(self):
        workflow = (ROOT / ".github/workflows/extract-inputs.yml").read_text()
        inputs = workflow.split("  linux-models:")[0]
        self.assertIn("python3 " + SCRIPT, inputs)
        self.assertIn("if: github.event_name != 'pull_request'", inputs)
        self.assertIn("key: extract-cargo-v2-${{ env.AENEAS_TAG }}\n", inputs)
        jobs = workflow.split("\njobs:\n", 1)[1]
        self.assertNotRegex(jobs, r"(?m)^\s*(?:- )?(?:run: )?(?:bash )?"
                                  r"(?:(?:lean|lake|elan)\b|\S*setup-aeneas\.sh\b|uses: .*lean-action)")
        checker = runpy.run_path(str(ROOT / "proofs/scripts/extract-inputs.py"))
        tooling = checker["tooling_files"]()
        self.assertNotIn(str(ROOT / SCRIPT), tooling)
