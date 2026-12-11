#!/usr/bin/env python3
"""Digests of the extraction inputs (`proofs/BeamcCore/extract-inputs.json`).

An Aeneas run reads exactly one `.llbc` file (Charon's output) plus its own binary and flags,
and its Lean output is then post-processed by `aeneas-normalize.sh`. The digest covers all of
it: the normalized `.llbc`, the Aeneas binary (sha256) and version, the flags except `-dest`,
and the contents of `aeneas-normalize.sh` and of this file. The `.llbc` is normalized first:
the embedded copies of the Rust source files are dropped, and every Charon source span
(`{file_id, beg, end}`) keeps its file name but loses its line and column numbers (the generated
Lean keeps `Source: '<file>'` and drops the line numbers likewise). Moving lines or editing code
outside the extracted call graph does not change the digest; changing an extracted item, or
moving it to another file, does.

    extract-inputs.py digest <llbc> <aeneas binary> -- <aeneas args...>
        print "<slice>/<llbc name> <digest> <portable digest>" ($EXTRACT_SLICE names the
        slice); the output cache keys on the first, the manifest records the second
    extract-inputs.py update <manifest> <log> <slice...>
        replace the manifest rows of the given slices with the ones in <log>
    extract-inputs.py check <manifest> <log> <slice...>
        compare; on a difference, name each stale slice and how to regenerate it
    extract-inputs.py affected <base log> <head log> <base name> <slice...>
        name each slice whose inputs differ between the two logs (`extract.sh --affected-since`)
"""
import hashlib
import json
import os
import subprocess
import sys


HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))

# The scripts that choose the slices' start points, opaque lists, flags and Aeneas release, and
# that turn Aeneas output into the committed models. A change to any of them changes every
# digest: conservative, but no tooling or post-processing change can leave a model stale unnoticed.
TOOLING = ('proofs/scripts/extract.sh', 'proofs/scripts/extract-inputs.py',
           'proofs/scripts/aeneas-normalize.sh', 'proofs/scripts/setup-aeneas.sh',
           'proofs/BeamcCore/LowerRt/extract.sh', 'scripts/check-verify-extractable.sh')

# Extraction runs (llbc files) each slice must produce; fewer means Charon failed part-way.
EXPECTED_RUNS = {'lift': 2, 'lower-rt': 3, 'mach': 16}


def tooling_files():
    """The extraction scripts plus every projection script (`proofs/scripts/project-*.py`,
    `proofs/BeamcCore/**/project*.py`)."""
    out = [os.path.join(REPO, rel) for rel in TOOLING if os.path.exists(os.path.join(REPO, rel))]
    for d, subdirs, files in os.walk(os.path.join(REPO, 'proofs')):
        subdirs[:] = sorted(x for x in subdirs if x not in ('.lake', '.deps', '__pycache__'))
        out += [os.path.join(d, f) for f in sorted(files) if f.startswith('project') and f.endswith('.py')]
    return out


def tooling_digest():
    h = hashlib.sha256()
    for path in tooling_files():
        h.update(os.path.relpath(path, REPO).encode() + b'\0' + sha256_file(path).encode() + b'\0')
    return h.hexdigest()


def expand(slices):
    """`--slice opt` also translates the opt-stages drivers (keyed `opt-stages/...`)."""
    slices = set(slices)
    if 'opt' in slices:
        slices.add('opt-stages')
    return slices


def short_runs(rows, slices):
    """Slices that produced fewer extraction runs than they must."""
    count = {}
    for k in rows:
        count[k.split('/', 1)[0]] = count.get(k.split('/', 1)[0], 0) + 1
    return {s: count.get(s, 0) for s in slices if count.get(s, 0) < EXPECTED_RUNS.get(s, 1)}


# What `aeneas-normalize.sh` records for a run whose digest could not be computed: such a run is
# broken, never equal to anything, and makes `check`, `update` and `affected` fail.
DIGEST_FAILED = '!digest-failed'


def failed_runs(rows):
    return sorted(k for k, v in rows.items() if v == DIGEST_FAILED)


def normalize(node, files, spans=None, key=None):
    """Charon writes a span once as `"span": {"Value": [id, span]}` and its later uses as
    `"span": {"Deduplicated": id}`. The ids follow the order Charon happened to visit things in and
    differ between two runs on the same sources, so both forms become the normalized span itself."""
    if spans is None:
        spans = {}
    if isinstance(node, dict):
        if set(node) == {'file_id', 'beg', 'end'}:  # a Charon RawSpan
            return {'file': files.get(node['file_id'], node['file_id'])}
        if key == 'span' and set(node) == {'Value'}:
            if not (isinstance(node['Value'], list) and len(node['Value']) == 2 and
                    isinstance(node['Value'][0], int)):
                sys.exit(f"extract-inputs: unexpected span definition {str(node)[:200]}")
            span_id, span = node['Value']
            spans[span_id] = normalize(span, files, spans)
            return spans[span_id]
        if key == 'span' and set(node) == {'Deduplicated'}:
            if node['Deduplicated'] not in spans:
                sys.exit(f"extract-inputs: span {node['Deduplicated']} is used before it is defined")
            return spans[node['Deduplicated']]
        return {k: normalize(v, files, spans, k) for k, v in node.items()}
    if isinstance(node, list):  # only a dict value carries its field name
        return [normalize(v, files, spans) for v in node]
    return node


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def digests(llbc, aeneas, args):
    """(cache digest, portable digest). The portable one leaves out the Aeneas binary's own hash
    (keeping its version): the Linux and macOS release binaries of one tag differ as files but
    extract identical models, and the manifest is compared across both (CI on Linux, extractions
    on the tha machines). The output cache keys on the full one."""
    with open(llbc, 'rb') as f:
        data = json.load(f)
    translated = data.get('translated', {})
    raw_files = translated.pop('files', [])
    files = {f['id']: json.dumps(f['name'], sort_keys=True) for f in raw_files}
    expect = os.environ.get('EXTRACT_EXPECT_SRC')
    if expect:
        # `--affected-since`: the base side must really have been extracted from the base checkout:
        # every crate source Charon embedded must be that checkout's file, byte for byte.
        ours = [f for f in raw_files if f.get('crate_name') == 'beamc_core' and
                isinstance(f.get('contents'), str) and 'Local' in f.get('name', {})]
        def same(f):
            path = os.path.join(expect, f['name']['Local'])
            return os.path.exists(path) and open(path, encoding='utf-8').read() == f['contents']
        if not ours or not all(same(f) for f in ours):
            sys.exit(f'extract-inputs: {llbc} was not produced from the sources under {expect}')
    h = hashlib.sha256()
    h.update(json.dumps(normalize(data, files), sort_keys=True, separators=(',', ':')).encode())
    version = subprocess.run([aeneas, '-version'], capture_output=True, text=True).stdout.strip()
    h.update(f'\0aeneas {version}'.encode())
    h.update(f'\0tooling {tooling_digest()}'.encode())
    kept, skip = [], False
    for a in args:
        if skip:
            skip = False
            continue
        if a == '-dest':
            skip = True
            continue
        kept.append(os.path.basename(a) if a.endswith('.llbc') else a)
    h.update(b'\0' + '\0'.join(kept).encode())
    portable = h.copy()
    h.update(f'\0aeneas binary {sha256_file(aeneas)}'.encode())
    return h.hexdigest()[:32], portable.hexdigest()[:32]


def read_log(path):
    rows = {}
    if os.path.exists(path):
        for line in open(path):
            if line.strip():
                key, value = line.split()
                rows[key] = value
    return rows


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'digest':
        llbc, aeneas = sys.argv[2], sys.argv[3]
        args = sys.argv[sys.argv.index('--') + 1:]
        key = f"{os.environ.get('EXTRACT_SLICE', '?')}/{os.path.basename(llbc)[:-5]}"
        print(key, *digests(llbc, aeneas, args))
        return 0
    if cmd == 'tooling-files':
        print('\n'.join(os.path.relpath(p, REPO) for p in tooling_files()))
        return 0
    if cmd == 'affected' and len(sys.argv) >= 5:
        # exit 0: nothing affected; 1: affected slices listed; 2: an incomplete run (cannot tell)
        base, head, name = read_log(sys.argv[2]), read_log(sys.argv[3]), sys.argv[4]
        slices = expand(sys.argv[5:])
        broken = {**{f'{s} at {name}': n for s, n in short_runs(base, slices).items()},
                  **{f'{s} in the work tree': n for s, n in short_runs(head, slices).items()}}
        bad = [f'{k} at {name}' for k in failed_runs(base)] + [f'{k} in the work tree' for k in failed_runs(head)]
        if broken or bad:
            for where, n in sorted(broken.items()):
                print(f'extract-inputs: {where}: only {n} extraction run(s) recorded; Charon failed '
                      f'part-way (see .lake/extract/inputs-*.out): the affected set is unknown')
            for where in bad:
                print(f'extract-inputs: {where}: the input digest could not be computed '
                      f'(see .lake/extract/inputs-*.out): the affected set is unknown')
            return 2
        changed = {}
        for key in sorted(set(base) | set(head)):
            if base.get(key) != head.get(key):
                why = (f'no longer extracted (was at {name})' if key not in head else
                       f'new extraction run (not at {name})' if key not in base else 'input changed')
                changed.setdefault(key.split('/', 1)[0], []).append(f'{key}: {why}')
        if not changed:
            print(f'extract-inputs: no slice input differs from {name} ({len(head)} extraction runs compared)')
            return 0
        print(f'extract-inputs: slices whose extraction inputs differ from {name}:')
        for s, rows in sorted(changed.items()):
            print(f'  {s}')
            for r in rows:
                print(f'    {r}')
        regen = sorted({'opt' if s == 'opt-stages' else s for s in changed})
        print('regenerate (or --check) each: ' + ' '.join(f'--slice {s}' for s in regen))
        return 1
    if cmd not in ('update', 'check') or len(sys.argv) < 4:
        sys.exit(__doc__)
    manifest_path, log, slices = sys.argv[2], sys.argv[3], expand(sys.argv[4:])
    manifest = json.load(open(manifest_path)) if os.path.exists(manifest_path) else {}
    new = read_log(log)
    mine = lambda rows: {k: v for k, v in rows.items() if k.split('/', 1)[0] in slices}
    if cmd == 'update':
        if failed_runs(mine(new)):
            print('extract-inputs: no digest recorded, these runs have none: ' + ' '.join(failed_runs(mine(new))))
            return 1
        merged = {k: v for k, v in manifest.items() if k.split('/', 1)[0] not in slices}
        merged.update(mine(new))
        with open(manifest_path, 'w') as f:
            json.dump(dict(sorted(merged.items())), f, indent=1)
            f.write('\n')
        print(f'extract-inputs: {len(mine(new))} digests recorded in {os.path.basename(manifest_path)}')
        return 0
    old, cur = mine(manifest), mine(new)
    stale = {s: [f'{s}: only {n} extraction run(s) recorded (Charon failed part-way? see the log)']
             for s, n in short_runs(cur, slices).items()}
    for key in sorted(set(old) | set(cur)):
        if cur.get(key) == DIGEST_FAILED or old.get(key) != cur.get(key):
            why = ('not run (Charon failed? see the log)' if key not in cur else
                   'the input digest could not be computed (see the log)' if cur[key] == DIGEST_FAILED else
                   'new input, not in the manifest' if key not in old else 'input changed')
            stale.setdefault(key.split('/', 1)[0], []).append(f'{key}: {why}')
    if not stale:
        print(f'extract-inputs: the inputs of {len(cur)} extraction runs match the manifest '
              f'({", ".join(sorted(slices))})')
        return 0
    for s, rows in sorted(stale.items()):
        print(f'extract-inputs: slice {s} is stale:')
        for r in rows:
            print(f'  {r}')
        print(f'  regenerate: bash proofs/scripts/extract.sh --slice {"opt" if s == "opt-stages" else s}'
              '  (commits the models and the manifest)')
    return 1


if __name__ == '__main__':
    sys.exit(main())
