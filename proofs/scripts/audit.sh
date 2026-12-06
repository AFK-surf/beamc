#!/usr/bin/env bash
# Mechanical audit of the Lean proofs (`proofs/BeamcProofs.lean`, `proofs/BeamcProofs/**`).
#
#   bash proofs/scripts/audit.sh            # static scan + build + `#print axioms` audit
#   bash proofs/scripts/audit.sh --static   # static scan only (no build)
#   bash proofs/scripts/audit.sh --verbose  # also list every theorem with its axioms
#
# 1. Static: outside comments and string literals, proof files must not contain `sorry`,
#    `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `extern`,
#    `#eval`, `ofReduceBool`, `sorryAx`, `trustCompiler`, or `decide +native`. Generated
#    models in `proofs/BeamcCore/**` also forbid those constructs except `#eval`.
# 2. Post-build: constants in `BeamcProofs.*`, the Mach external models and the
#    four production selector entry points may only depend on `propext`, `Classical.choice`,
#    `Quot.sound` (`Lean.collectAxioms`, the machinery behind `#print axioms`).
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"

MODE=full
VERBOSE=0
for a in "$@"; do
  case "$a" in
    --static) MODE=static ;;
    --verbose) VERBOSE=1 ;;
    *) echo "audit.sh: unknown argument $a" >&2; exit 2 ;;
  esac
done

python3 - "$HERE" <<'PY'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])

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
          r'|(?<![\w])(ofReduceBool|sorryAx|trustCompiler)(?![\w])|decide\s*\+native')
proof_bad = re.compile(banned + r'|#eval')
model_bad = re.compile(banned)
mach_model = root / 'BeamcCore/Mach/FunsExternal.lean'
mach_model_bad = re.compile(banned + r'|(?<![\w.])opaque(?![\w])')
files = [root / 'BeamcProofs.lean'] + sorted((root / 'BeamcProofs').rglob('*.lean'))
models = sorted((root / 'BeamcCore').rglob('*.lean'))
bad = 0
for group, pat in ((files, proof_bad), (models, model_bad)):
    for f in group:
        if not f.exists(): continue
        for ln, line in enumerate(strip(f.read_text()).splitlines(), 1):
            m = (mach_model_bad if f == mach_model else pat).search(line)
            if m:
                print(f'audit: {f.relative_to(root.parent)}:{ln}: forbidden `{m.group(0)}`')
                bad += 1
print(f'audit: static scan of {len(files)} proof files + {len(models)} model files: '
      f'{"OK" if bad == 0 else f"{bad} violation(s)"}')
sys.exit(1 if bad else 0)
PY

[ "$MODE" = static ] && exit 0

lake build BeamcProofs BeamcProofs.Mach.SelectWitness BeamcCore.Mach.FunsExternal >/dev/null
mkdir -p .lake/audit
cat > .lake/audit/Audit.lean <<'LEAN'
import BeamcProofs
import BeamcProofs.Mach.SelectWitness
import BeamcCore.Mach.Funs
import BeamcCore.Mach.FunsExternal
open Lean Meta

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def machSelectorRoots : List Name :=
  [ ``BeamcCore.Mach.mach.sel_instr, ``BeamcCore.Mach.mach.sel_term,
    ``BeamcCore.Mach.mach.select_function, ``BeamcCore.Mach.mach.select_and_validate ]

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
    let audited := (`BeamcProofs).isPrefixOf mod || mod == `BeamcCore.Mach.FunsExternal ||
      machSelectorRoots.contains nm
    if !audited || nm.isInternal then pure st else
    Lean.collectAxioms nm >>= fun axs =>
      let off := axs.toList.filter (fun a => !allowedAxioms.contains a)
      let used := axs.toList.foldl (fun u a => if u.contains a then u else a :: u) st.used
      let st := { st with used := used, bad := if off.isEmpty then st.bad else nm :: st.bad }
      let aux := match nm with
        | .str _ s => s.startsWith "eq_" || s == "congr_simp"
        | _ => false
      pure (if entry.2.isTheorem && !aux then
        { st with thms := st.thms + 1, lines := s!"{nm}: {axs.toList}" :: st.lines }
      else if machSelectorRoots.contains nm then
        { st with defs := st.defs + 1, lines := s!"{nm}: {axs.toList}" :: st.lines }
      else { st with defs := st.defs + 1 })

def auditMain : CoreM Unit :=
  getEnv >>= fun env =>
  IO.getEnv "AUDIT_VERBOSE" >>= fun verbose =>
  env.constants.toList.foldlM (auditOne env) {} >>= fun st =>
  (if verbose == some "1" then
    (st.lines.toArray.qsort (· < ·)).toList.forM (fun l => IO.println l)
  else pure ()) *>
  IO.println s!"audit: {st.thms} theorems + {st.defs} definitions in BeamcProofs.*, Mach external models and selector roots; axioms used: {st.used}" *>
  (if st.bad.isEmpty then
    IO.println "audit: #print axioms OK (only propext, Classical.choice, Quot.sound)"
  else throwError m!"audit: non-standard axioms in {st.bad}")

#eval auditMain
LEAN
AUDIT_VERBOSE=$VERBOSE lake env lean .lake/audit/Audit.lean
