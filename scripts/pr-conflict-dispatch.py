#!/usr/bin/env python3
"""Run the PR workflows on a pull request that is in conflict with its base (PR conflict CI).

GitHub runs no `pull_request` workflow while a pull request is in conflict (it builds no merge
ref), so a head pushed then has no check run at all and the merge gate cannot take it. This is
called by `pr-conflict-ci.yml` (on a push to the head branch) with the pull
request's number. Once GitHub has computed mergeability:

- mergeable: nothing to do, the `pull_request` workflows run as usual (on the merge ref);
- in conflict, or still unknown after MERGEABLE_WAIT_SECS (one run too many rather than none):
  each workflow of TARGETS whose `pull_request` paths match the files the pull
  request changes (merge-base -> head, as GitHub filters) is started with `workflow_dispatch`
  on the head branch, so its check runs land on the head SHA.

Only the GitHub API is used: no code of the pull request runs here.
"""
import importlib.util
import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# Not bench.yml (it compares with the base binary, a PR-only path) nor extract-inputs.yml (its
# jobs do not run on pull requests).
TARGETS = ['ci.yml', 'f0-trace.yml', 'proofs-split.yml', 'machev-probe.yml', 'linkrest-a64.yml']
MERGEABLE_WAIT_SECS = 90  # re-read every 10 s while GitHub has not computed it (null)

spec = importlib.util.spec_from_file_location('wfpaths', ROOT / 'scripts/check-workflow-paths.py')
wfpaths = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wfpaths)


def api(path, *args):
    out = subprocess.run(['gh', 'api', *args, path], check=True, capture_output=True, text=True)
    return out.stdout


def main():
    dry_run = '--dry-run' in sys.argv  # report what it would start, start nothing
    args = [a for a in sys.argv[1:] if a != '--dry-run']
    repo, number = os.environ['GITHUB_REPOSITORY'], args[0]
    # The event's head: right after a push GitHub may still answer for the previous head.
    event_head = args[1] if len(args) > 1 else None
    deadline = time.monotonic() + MERGEABLE_WAIT_SECS
    while True:
        pr = json.loads(api(f'repos/{repo}/pulls/{number}'))
        if pr['state'] != 'open':
            print(f'#{number} is {pr["state"]}: nothing to do')
            return
        if pr['mergeable'] is not None and event_head in (None, pr['head']['sha']):
            break
        if time.monotonic() > deadline:
            # Better one run too many than a head with none: treat it as in conflict.
            print(f'#{number}: GitHub computed no mergeability of the head in {MERGEABLE_WAIT_SECS}s, '
                  'treated as in conflict')
            pr['mergeable'] = None
            break
        time.sleep(10)
    head = pr['head']['sha']
    if pr['draft']:
        print(f'#{number} is a draft: its checks run when it is marked ready')
        return
    if pr['mergeable'] is True:
        print(f'#{number} {head[:8]} is mergeable: the pull_request workflows run on it')
        return
    if (pr['head']['repo'] or {}).get('full_name') != repo:  # a deleted fork has no repo
        print(f'#{number} is in conflict but comes from a fork: workflow_dispatch cannot run there')
        return
    try:
        files = api(f'repos/{repo}/compare/{pr["base"]["sha"]}...{head}', '--paginate',
                    '--jq', '.files[].filename').split()
    except subprocess.CalledProcessError as e:
        print(f'could not list the changed files ({e.stderr.strip()}): starting every workflow')
        files = None
    if files is not None and len(files) >= 300:  # compare lists at most 300 files
        print(f'{len(files)} changed files (the compare API stops at 300): starting every workflow')
        files = None
    ref = pr['head']['ref']
    failed = []
    for wf in TARGETS:
        paths = wfpaths.triggers(wf).get('pull_request')
        if files is not None and paths and not any(wfpaths.matches(f, paths) for f in files):
            print(f'{wf}: none of the {len(files)} changed files is in its paths, not started')
            continue
        if not dry_run:
            try:
                api(f'repos/{repo}/actions/workflows/{wf}/dispatches', '-X', 'POST', '-f', f'ref={ref}')
            except subprocess.CalledProcessError as e:
                detail = (e.stderr or '').strip() or str(e)
                print(f'{wf}: failed to start on {ref} (#{number} in conflict, head {head[:8]}): {detail}')
                failed.append(wf)
                continue
        print(f'{wf}: {"would start" if dry_run else "started"} on {ref} (#{number} in conflict, head {head[:8]})')
    if failed:
        print(f'failed to dispatch: {", ".join(failed)}')
        sys.exit(1)


if __name__ == '__main__':
    main()
