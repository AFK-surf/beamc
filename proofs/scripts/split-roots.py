#!/usr/bin/env python3
"""The default target is the import closure of the top-level theorem.

`lake build BeamcProofs` (the default target) builds the root module `BeamcProofs.lean`, which
must import exactly `BeamcProofs.Top`, and therefore exactly the import closure of the top-level
theorem. `BeamcProofsExtra` globs every proof module (`lakefile.toml`), so building it after the
default target compiles the modules outside that closure; there is no generated list to keep up
to date.

    python3 proofs/scripts/split-roots.py           # print the sizes of the two sets
    python3 proofs/scripts/split-roots.py --check   # also fail unless the root imports only Top
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TOP = 'BeamcProofs.Top'
IMPORT = re.compile(r'^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([^\n]+)', re.M)


# A line comment consumes the rest of its line only outside a block comment.
# Inside a block, look for either nesting delimiter (even after "--").
OUTSIDE = re.compile(r'/-|--')
INSIDE = re.compile(r'/-|-/')


def strip_comments(src):
    out, depth, i = [], 0, 0
    while match := (INSIDE if depth else OUTSIDE).search(src, i):
        if not depth:
            out.append(src[i:match.start()])
        i = match.end()
        if match[0] == '--':
            i = src.find('\n', i)
            if i < 0:
                return ''.join(out)
        elif match[0] == '/-':
            depth += 1
        else:
            depth -= 1
    if not depth:
        out.append(src[i:])
    return ''.join(out)


def imports_of(path):
    return {name for line in IMPORT.findall(strip_comments(path.read_text())) for name in line.split()}


def main():
    if sys.argv[1:] not in ([], ['--check']):
        sys.exit('usage: split-roots.py [--check]')
    files = sorted((ROOT / 'BeamcProofs').rglob('*.lean')) + sorted((ROOT / 'BeamcCore').rglob('*.lean'))
    mods = {'.'.join(f.relative_to(ROOT).with_suffix('').parts): f for f in files}
    graph = {m: imports_of(f) & mods.keys() for m, f in mods.items()}
    seen, todo = set(), [TOP]
    while todo:
        m = todo.pop()
        if m in seen or m not in graph:
            continue
        seen.add(m)
        todo.extend(graph[m])
    root_imports = imports_of(ROOT / 'BeamcProofs.lean')
    ok = root_imports == {TOP} and TOP in graph
    nproof = sum(1 for m in mods if m.startswith('BeamcProofs.'))
    print(f'split-roots: default target = closure of {TOP}: {len(seen)} modules '
          f'({sum(1 for m in seen if m.startswith("BeamcProofs."))}/{nproof} proof modules); '
          f'outside it (BeamcProofsExtra only): {len(mods) - len(seen)}; {"OK" if ok else "FAILED"}')
    if not ok:
        print(f'split-roots: BeamcProofs.lean must import exactly {TOP} (it imports {sorted(root_imports)[:5]})')
    sys.exit(0 if ok or sys.argv[1:] != ['--check'] else 1)


if __name__ == '__main__':
    main()
