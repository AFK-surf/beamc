#!/usr/bin/env bash
# Mechanical audit of the Lean proofs (`proofs/BeamcProofs.lean`, `proofs/BeamcProofs/**`).
#
#   bash proofs/scripts/audit.sh            # static scan + build + `#print axioms` audit
#   bash proofs/scripts/audit.sh --static [Module...] # no build; cap heartbeat settings in the proof tree or listed modules
#   bash proofs/scripts/audit.sh --built [Module...] # audit existing build artifacts
#   bash proofs/scripts/audit.sh --verbose  # also list every theorem with its axioms
#
# 1. Static: outside comments and string literals, proof files must not contain `sorry`,
#    `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `extern`,
#    `#eval`, `ofReduceBool`, `sorryAx`, `trustCompiler`, or `decide +native`. Generated
#    models in `proofs/BeamcCore/**` also forbid those constructs except `#eval`.
# 2. The default root `BeamcProofs` imports exactly `BeamcProofs.Top` (`scripts/split-roots.py
#    --check`); `BeamcProofsExtra` globs every proof module, so all of them are built and the full
#    audit loads them all. Static and full audits
#    cap explicit heartbeat settings at 3,000,000 for the proof tree or selected modules.
#    Both also run the Top obligation census (`top_obligations.py`, no build): a PR that changes
#    `Prog`, a pinned witness file or a registered obligation fails here, in its own R12, not first
#    at the gate.
# 3. Post-build: declarations in the loaded project modules may only depend on `propext`, `Classical.choice`,
#    `Quot.sound` (`Lean.collectAxioms`, the machinery behind `#print axioms`).
# 0. Before all of it, `check-deps.py`: the installed Mathlib & co., `.deps/aeneas` and the manifest are
#    the pinned ones, file by file (`--static`, which needs none of them installed: only that the
#    recorded values are those of `lake-manifest.json` and `setup-aeneas.sh`). The build of a full
#    audit hashes every artifact again (`--rehash`) instead of believing the `.hash` files beside them.
#
# R10 witness exceptions (allow-list; each entry is a ruling, add one only with it): a witness of a
# Top premise on a real compiled object may evaluate with `cbv` when the kernel cannot reduce the
# extracted code by `decide` / `rfl` alone, provided that
#   - the file is a witness file outside the Top import closure (`lake build BeamcProofs` does not
#     load it) and no module of the closure imports it;
#   - its declarations still depend only on the three axioms above (step 3; no native_decide).
# Entries:
#   - the `InFragment` witness on the decoded `f0.beam` (E1, scoreboard PREMISE_EVIDENCE "fragment").
#   - `RouteB/Checker/HopMachWitness.lean` (HOP-OF-MACH, lead 2026-12-25): `cut_abi`, `check_mach` and its two paths,
#     `check_segment` and `produce`, evaluated on the machine code of `max(a, b)` on x86-64.
#   - `CertCheck/IdProgram.lean` with its table rules `CertCheck/ArenaTab.lean`, and `Top/MacroFactsWitness.lean`
#     (MACRO-FACTS, lead 2026-12-25): `check_program_cut` and its parts evaluated on `f(a) = a` on x86-64, and
#     `verify_code` on `f`.
#   - `Top/F0/CutAccepted.lean`, `Top/F0/CutSrcChecked.lean`: the CUT checker's acceptance of the compiled
#     `f0.beam` and the optimizer's checks of its lowered functions (R10 of the CUT build's static facts).
#   - `Top/R10/Accepted.lean`, `Top/R10/SrcChecked.lean`: the same two of the second sample (`r10.erl`), which has a
#     call that may raise, a raise, a stack growth and a direct builtin call (ruled 2026-12-25 05:22Z, on the
#     terms above and `maxHeartbeats` at most 3M).
#   - `Top/R10/DynTailAccepted.lean`, `Top/R10/DynTailSrcChecked.lean`: the same two of the dynamic tail call sample
#     (`dyn_tail.erl`), which has the `CallRt ApplyMfa` calls the other samples lack, on the same terms (ruled
#     2026-12-27 02:43Z).
#   - `CertCheck/RaiseData.lean`, `RaiseEvalG.lean`, `RaisePathF0.lean`, `RaisePathF1.lean`, `RaiseEvalF.lean` and
#     `RaiseAccepted.lean`, with the rules of `CertCheck/VecFold.lean` (vectors; bound proofs as lemmas), and
#     `Top/RaiseWitness.lean` (CUT-WITNESS: STEP-RAISED, WHOLE-STEP, lead 2026-12-25): the same of
#     `g(a) -> a. f(X) -> g(X), ok.`, whose run on `f(error)` raises.
#   - `Top/Rt/Atoms32A.lean`, `Top/Rt/Atoms32B.lean`, `Top/Rt/Atoms32C.lean`, `Top/Rt/Atoms64A.lean`,
#     `Top/Rt/Atoms64B.lean`, `Top/Rt/Atoms64C.lean`, `Top/Rt/DecodeChunks.lean`, `Top/Rt/DecodeCode.lean`,
#     `Top/Rt/DecodeTerms.lean`, `Top/Rt/DecodeValid.lean`, `Top/Rt/F0.lean`, `Top/Rt/F0Analysis.lean`,
#     `Top/Rt/F0Effects.lean`, `Top/Rt/F0EmitA.lean`, `Top/Rt/F0EmitB.lean`, `Top/Rt/F0Verify.lean`, `Top/Rt/F1.lean`,
#     `Top/Rt/F2.lean`, `Top/Rt/F3.lean`, `Top/Rt/Lift.lean`, `Top/Rt/Prepare.lean`, `Top/Rt/Run.lean` and
#     `Top/Rt/Tables.lean`, with the rule of `Top/Rt/Bifs.lean` (LIFT-HOP, lead 2026-12-26: these files only, not the
#     directory), for `Top/LiftHopReceiveWitness.lean`: `decode_module`, `lift_prepare`, `lift_program` and `scan_functions` evaluated
#     on `rt.beam` (`f(X) -> try g(X) catch _:_ -> receive M -> M after 10 -> ok end end. g(a) -> ok.`), which meets
#     every premise of `liftHop_of_shape`.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"

MODE=full
VERBOSE=0
modules=()
for a in "$@"; do
  case "$a" in
    --static) MODE=static ;;
    --built) MODE=built ;;
    --verbose) VERBOSE=1 ;;
    *)
      if [[ "$MODE" != full && "$a" =~ ^[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*$ ]]; then
        modules+=("$a")
      else
        echo "audit.sh: unknown argument $a" >&2
        exit 2
      fi ;;
  esac
done

python3 "$HERE/scripts/check-deps.py" --selftest >/dev/null
if [ "$MODE" = static ]; then
  python3 "$HERE/scripts/check-deps.py" --static "$HERE"
else
  python3 "$HERE/scripts/check-deps.py" "$HERE"
fi
python3 - "$HERE" "$MODE" ${modules[@]+"${modules[@]}"} <<'PY'
import json, os, pathlib, re, sys
root = pathlib.Path(sys.argv[1])
mode = sys.argv[2]
heartbeat_modules = set(sys.argv[3:]) if mode == 'static' else set()
check_all_heartbeats = mode == 'full' or (mode == 'static' and not heartbeat_modules)
heartbeat_limit = 3_000_000
heartbeat_option = re.compile(
    r'(?<!\w)set_option\s+(?:maxHeartbeats|«maxHeartbeats»)\s+(0[xX][\da-fA-F_]+|\d[\d_]*)')

def strip(src: str) -> str:
    """Drop comments (nested `/- -/`, `--`) and string literals, keep line structure."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        c = src[i]
        if depth == 0 and src.startswith('"', i):
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append('""'); i = j + 1; continue
        if src.startswith('/-', i):
            if depth == 0: out.append(' ')
            depth += 1; i += 2; continue
        if depth > 0 and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth == 0 and src.startswith('--', i):
            while i < n and src[i] != '\n': i += 1
            continue
        if depth > 0:
            if c == '\n': out.append('\n')
            i += 1; continue
        out.append(c); i += 1
    return ''.join(out)

banned = (r'(?<![\w.])(sorry|admit|axiom|native_decide|bv_decide|unsafe|implemented_by|extern)(?![\w])'
          r'|(?<![\w])(ofReduceBool|sorryAx|trustCompiler)(?![\w])|decide\s*\+native'
          # a theorem the kernel did not check: `#print axioms` shows nothing of it. This finds the names as
          # written, not one put together from strings; `kernel-recheck.py` checks the headline's proof itself
          r'|skipKernelTC|addDeclWithoutChecking|addDeclCore')
proof_bad = re.compile(banned + r'|#eval')
model_bad = re.compile(banned)
mach_model = root / 'BeamcCore/Mach/FunsExternal.lean'
mach_model_bad = re.compile(banned + r'|(?<![\w.])opaque(?![\w])')
files = [root / 'BeamcProofs.lean'] + sorted((root / 'BeamcProofs').rglob('*.lean'))
proof_files = set(files)
models = sorted((root / 'BeamcCore').rglob('*.lean'))
runners = sorted((root / 'DiffFuzzMain').rglob('*.lean')) + sorted((root / 'SpecFuzz').rglob('*.lean'))
known = set(files + models + runners)
bad = 0
imports = {}
import_line = re.compile(r'^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([^\n]+)', re.M)
for directory, subdirs, filenames in os.walk(root):
    if pathlib.Path(directory) == root:
        subdirs[:] = [name for name in subdirs if name not in {'.lake', '.deps'}]
    for filename in sorted(filenames):
        unexpected = pathlib.Path(directory) / filename
        if unexpected.suffix != '.lean' or unexpected in known:
            continue
        print(f'audit: unexpected Lean source {unexpected.relative_to(root)}')
        bad += 1
for group, pat in ((files + runners, proof_bad), (models, model_bad)):
    for f in group:
        source = strip(f.read_text())
        module = '.'.join(f.relative_to(root).with_suffix('').parts)
        if module in heartbeat_modules or (check_all_heartbeats and f in proof_files):
            heartbeat_modules.discard(module)
            for option in heartbeat_option.finditer(source):
                literal = option[1].replace('_', '')
                limit = int(literal, 16 if literal.lower().startswith('0x') else 10)
                if limit == 0 or limit > heartbeat_limit:
                    ln = source.count('\n', 0, option.start()) + 1
                    print(f'audit: {f.relative_to(root.parent)}:{ln}: maxHeartbeats must be in 1..{heartbeat_limit}')
                    bad += 1
        imports[module] = {name for line in import_line.findall(source) for name in line.split()}
        for ln, line in enumerate(source.splitlines(), 1):
            m = (mach_model_bad if f == mach_model else pat).search(line)
            if m:
                print(f'audit: {f.relative_to(root.parent)}:{ln}: forbidden `{m.group(0)}`')
                bad += 1
for ln, line in enumerate((root / 'lakefile.toml').read_text().splitlines(), 1):
    if 'skipKernelTC' in line.split('#')[0]:
        print(f'audit: proofs/lakefile.toml:{ln}: forbidden `skipKernelTC`')
        bad += 1
for module, dependencies in imports.items():
    for dep in sorted(dependencies - imports.keys()):
        if dep.startswith(('BeamcProofs', 'BeamcCore', 'DiffFuzzMain', 'SpecFuzz')):
            print(f'audit: {module} imports missing project module {dep}')
            bad += 1
for module in sorted(heartbeat_modules):
    print(f'audit: unknown module {module}')
    bad += 1
print(f'audit: static scan of {len(files)} proof files + {len(models)} model files + {len(runners)} runner files: '
      f'{"OK" if bad == 0 else f"{bad} violation(s)"}')
# `BeamcProofsExtra` globs every proof module, so each one is built and loaded by the full audit;
# the default root `BeamcProofs` must import exactly `BeamcProofs.Top` (`split-roots.py --check`).
reachable, pending = set(), ['BeamcProofs'] + [m for m in imports if m.startswith('BeamcProofs.')]
while pending:
    module = pending.pop()
    if module in imports and module not in reachable:
        reachable.add(module)
        pending.extend(imports[module])
orphans = sorted(name for name in imports if name.startswith('BeamcProofs.') and name not in reachable)
for name in orphans:
    print(f"audit: unreachable proof module {name.replace('.', '/')}.lean")
print(f'audit: proof root reachability {len(files) - len(orphans)}/{len(files)}')
if graph := os.environ.get('AUDIT_IMPORT_GRAPH'):
    pathlib.Path(graph).write_text(json.dumps({mod: sorted(deps) for mod, deps in imports.items()}))
sys.exit(1 if bad or orphans else 0)
PY
python3 "$HERE/scripts/split-roots.py" --check
python3 "$HERE/scripts/top_obligations.py" "$HERE/BeamcProofs/Top/Obligations.lean" >/dev/null
python3 "$HERE/scripts/gen-direct-bif.py" --check
python3 "$HERE/scripts/funindex-explicit.py" --selftest >/dev/null
python3 "$HERE/scripts/funindex-explicit.py"

[ "$MODE" = static ] && exit 0

if [ "${#modules[@]}" -eq 0 ]; then
  # Every proof module: the default root plus everything `BeamcProofsExtra` globs.
  if [ "$MODE" = full ]; then lake build --rehash BeamcProofs BeamcProofsExtra >/dev/null; fi
  modules=(BeamcProofs $(cd "$HERE" && find BeamcProofs -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort))
elif [ "$MODE" = full ]; then
  lake build --rehash "${modules[@]}" >/dev/null
fi
mkdir -p .lake/audit
# BSD mktemp (macOS) only substitutes trailing X's, so make a unique directory instead.
audit_dir=$(mktemp -d .lake/audit/run.XXXXXX)
audit_file="$audit_dir/Audit.lean"
trap 'rm -rf -- "$audit_dir"' EXIT
printf 'import %s\n' Lean "${modules[@]}" > "$audit_file"
cat >> "$audit_file" <<'LEAN'
open Lean Meta

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure AuditState where
  thms : Nat := 0
  defs : Nat := 0
  bad : List Name := []
  used : List Name := []
  lines : List String := []

def auditOne (env : Environment) (st : AuditState) (entry : Name × ConstantInfo) :
    CoreM AuditState :=
  let nm := entry.1
  match env.getModuleIdxFor? nm with
  | none => pure st
  | some idx =>
    let mod := env.header.moduleNames[idx.toNat]!
    let audited := (`BeamcProofs).isPrefixOf mod || (`BeamcCore).isPrefixOf mod
    if !audited then pure st else
    Lean.collectAxioms nm >>= fun axs =>
      let off := axs.toList.filter (fun a => !allowedAxioms.contains a)
      let used := axs.toList.foldl (fun u a => if u.contains a then u else a :: u) st.used
      let st := { st with used := used, bad := if off.isEmpty then st.bad else nm :: st.bad }
      let aux := match nm with
        | .str _ s => s.startsWith "eq_" || s == "congr_simp"
        | _ => false
      pure (if entry.2.isTheorem && !aux then
        { st with thms := st.thms + 1, lines := s!"{nm}: {axs.toList}" :: st.lines }
      else { st with defs := st.defs + 1 })

def auditMain : CoreM Unit :=
  getEnv >>= fun env =>
  IO.getEnv "AUDIT_VERBOSE" >>= fun verbose =>
  env.constants.toList.foldlM (auditOne env) {} >>= fun st =>
  (if verbose == some "1" then
    (st.lines.toArray.qsort (· < ·)).toList.forM (fun l => IO.println l)
  else pure ()) *>
  IO.println s!"audit: {st.thms} theorems + {st.defs} definitions in the loaded BeamcProofs and BeamcCore modules; axioms used: {st.used}" *>
  (if st.bad.isEmpty then
    IO.println "audit: #print axioms OK (only propext, Classical.choice, Quot.sound)"
  else throwError m!"audit: non-standard axioms in {st.bad}")

#eval auditMain
LEAN
AUDIT_VERBOSE=$VERBOSE lake env lean "$audit_file"
