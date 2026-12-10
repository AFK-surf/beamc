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
        print "<slice>/<llbc name> <digest>" ($EXTRACT_SLICE names the slice)
    extract-inputs.py update <manifest> <log> <slice...>
        replace the manifest rows of the given slices with the ones in <log>
    extract-inputs.py check <manifest> <log> <slice...>
        compare; on a difference, name each stale slice and how to regenerate it
"""
import hashlib
import json
import os
import subprocess
import sys


HERE = os.path.dirname(os.path.abspath(__file__))


def normalize(node, files):
    if isinstance(node, dict):
        if set(node) == {'file_id', 'beg', 'end'}:  # a Charon RawSpan
            return {'file': files.get(node['file_id'], node['file_id'])}
        return {k: normalize(v, files) for k, v in node.items()}
    if isinstance(node, list):
        return [normalize(v, files) for v in node]
    return node


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def digest(llbc, aeneas, args):
    with open(llbc, 'rb') as f:
        data = json.load(f)
    translated = data.get('translated', {})
    files = {f['id']: json.dumps(f['name'], sort_keys=True) for f in translated.pop('files', [])}
    h = hashlib.sha256()
    h.update(json.dumps(normalize(data, files), sort_keys=True, separators=(',', ':')).encode())
    version = subprocess.run([aeneas, '-version'], capture_output=True, text=True).stdout.strip()
    h.update(f'\0aeneas {version} {sha256_file(aeneas)}'.encode())
    for script in ('aeneas-normalize.sh', 'extract-inputs.py'):
        h.update(f'\0{script} {sha256_file(os.path.join(HERE, script))}'.encode())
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
    return h.hexdigest()[:32]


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
        print(key, digest(llbc, aeneas, args))
        return 0
    if cmd not in ('update', 'check') or len(sys.argv) < 4:
        sys.exit(__doc__)
    manifest_path, log, slices = sys.argv[2], sys.argv[3], set(sys.argv[4:])
    manifest = json.load(open(manifest_path)) if os.path.exists(manifest_path) else {}
    new = read_log(log)
    mine = lambda rows: {k: v for k, v in rows.items() if k.split('/', 1)[0] in slices}
    if cmd == 'update':
        merged = {k: v for k, v in manifest.items() if k.split('/', 1)[0] not in slices}
        merged.update(mine(new))
        with open(manifest_path, 'w') as f:
            json.dump(dict(sorted(merged.items())), f, indent=1)
            f.write('\n')
        print(f'extract-inputs: {len(mine(new))} digests recorded in {os.path.basename(manifest_path)}')
        return 0
    old, cur = mine(manifest), mine(new)
    stale = {}
    for key in sorted(set(old) | set(cur)):
        if old.get(key) != cur.get(key):
            why = ('not run (Charon failed? see the log)' if key not in cur else
                   'new input, not in the manifest' if key not in old else 'input changed')
            stale.setdefault(key.split('/', 1)[0], []).append(f'{key}: {why}')
    for s in sorted(slices - {k.split('/', 1)[0] for k in cur}):
        if s not in stale:
            stale[s] = [f'{s}: Charon produced no input (see the log)']
    if not stale:
        print(f'extract-inputs: the inputs of {len(cur)} extraction runs match the manifest '
              f'({", ".join(sorted(slices))})')
        return 0
    for s, rows in sorted(stale.items()):
        print(f'extract-inputs: slice {s} is stale:')
        for r in rows:
            print(f'  {r}')
        print(f'  regenerate: bash proofs/scripts/extract.sh --slice {s}  (commits the models and the manifest)')
    return 1


if __name__ == '__main__':
    sys.exit(main())
