#!/usr/bin/env python3
"""The workflows' path filters stay in step with what they guard (run by Proofs split, on every PR).

- Every file of the extraction tooling (`proofs/scripts/extract-inputs.py tooling-files`, the one
  list the input digests cover) is matched by the `paths` of `extract-inputs.yml`.
- Each workflow lists the same `paths` for `push` and `pull_request`, except `PR_NARROWER_THAN_PUSH`
  (`linkrest-a64.yml` keeps `machev-probe.yml`'s wide `push` coverage on `main` while filtering PRs
  narrowly), where every positive PR pattern must be covered by `push` and exclusions stay aligned.
"""
import re
import subprocess
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
WF = ROOT / '.github/workflows'
PR_NARROWER_THAN_PUSH = {'linkrest-a64.yml'}


def representative_paths(pattern):
    """Concrete paths matching a workflow glob pattern (used to check subset coverage)."""
    return (
        pattern.replace('**', 'a/b').replace('*', 'x').replace('?', 'x'),
        pattern.replace('**', 'x').replace('*', 'x').replace('?', 'x'),
    )


def glob_re(pattern):
    out, i = '', 0
    while i < len(pattern):
        if pattern.startswith('**', i):
            out += '.*'
            i += 2
        elif pattern[i] == '*':
            out += '[^/]*'
            i += 1
        elif pattern[i] == '?':
            out += '[^/]'
            i += 1
        else:
            out += re.escape(pattern[i])
            i += 1
    return re.compile(out + '$')


def matches(path, patterns):
    """GitHub's `paths` semantics: patterns in order, a `!` pattern excludes again."""
    hit = False
    for p in patterns:
        if p.startswith('!'):
            if glob_re(p[1:]).match(path):
                hit = False
        elif glob_re(p).match(path):
            hit = True
    return hit


def triggers(name):
    doc = yaml.safe_load((WF / name).read_text())
    on = doc.get('on', doc.get(True))  # YAML 1.1 reads a bare `on` as True
    return {ev: (on.get(ev) or {}).get('paths') for ev in ('push', 'pull_request') if ev in on}


def main():
    bad = []
    for wf in sorted(WF.glob('*.yml')):
        t = triggers(wf.name)
        if 'push' in t and 'pull_request' in t and t['push'] != t['pull_request']:
            if wf.name not in PR_NARROWER_THAN_PUSH:
                bad.append(f'{wf.name}: push and pull_request list different paths')
                continue
            push, pr = t['push'], t['pull_request']
            if not push or not pr:
                bad.append(f'{wf.name}: push and pull_request paths must both be non-empty')
                continue
            for p in pr:
                if p.startswith('!'):
                    if p not in push:
                        bad.append(f'{wf.name}: pull_request exclusion {p} missing from push')
                elif p not in push and not all(matches(rep, push) for rep in representative_paths(p)):
                    bad.append(f'{wf.name}: pull_request pattern {p} is not covered by push paths')
            for p in push:
                if p.startswith('!') and any(matches(rep, push) for rep in representative_paths(p[1:])):
                    bad.append(f'{wf.name}: push exclusion {p} is overridden by a later pattern')
    inputs = triggers('extract-inputs.yml')['pull_request']
    tooling = subprocess.check_output(
        [sys.executable, str(ROOT / 'proofs/scripts/extract-inputs.py'), 'tooling-files'], text=True).split()
    for f in tooling:
        if not matches(f, inputs):
            bad.append(f'extract-inputs.yml: paths do not match extraction tooling file {f}')
    for b in bad:
        print(f'check-workflow-paths: {b}')
    print(f'check-workflow-paths: {len(tooling)} tooling files, {len(list(WF.glob("*.yml")))} workflows: '
          + ('OK' if not bad else f'{len(bad)} problem(s)'))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
