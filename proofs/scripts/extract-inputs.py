#!/usr/bin/env python3
"""Digests of the extraction inputs (`proofs/BeamcCore/extract-inputs.json`).

An Aeneas run reads exactly one `.llbc` file (Charon's output) plus its own version and flags,
so the digest of those three is the input of a generated model. The `.llbc` is normalized
first: the embedded copies of the Rust source files and every source position are dropped, so
moving lines or editing code outside the extracted call graph does not change the digest,
while any change to an extracted item does.

    extract-inputs.py digest <llbc> <aeneas version> -- <aeneas args...>
        print "<slice>/<llbc name> <digest>" ($EXTRACT_SLICE names the slice)
    extract-inputs.py update <manifest> <log> <slice...>
        replace the manifest rows of the given slices with the ones in <log>
    extract-inputs.py check <manifest> <log> <slice...>
        compare; on a difference, name each stale slice and how to regenerate it
"""
import hashlib
import json
import os
import sys


def normalize(node):
    if isinstance(node, dict):
        if 'beg' in node and 'end' in node:
            return None  # a source position
        return {k: normalize(v) for k, v in node.items() if k not in ('span', 'spans')}
    if isinstance(node, list):
        return [normalize(v) for v in node]
    return node


def digest(llbc, version, args):
    with open(llbc, 'rb') as f:
        data = json.load(f)
    data.get('translated', {}).pop('files', None)
    h = hashlib.sha256()
    h.update(json.dumps(normalize(data), sort_keys=True, separators=(',', ':')).encode())
    h.update(b'\0aeneas ' + version.encode())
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
        llbc, version = sys.argv[2], sys.argv[3]
        args = sys.argv[sys.argv.index('--') + 1:]
        key = f"{os.environ.get('EXTRACT_SLICE', '?')}/{os.path.basename(llbc)[:-5]}"
        print(key, digest(llbc, version, args))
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
