#!/usr/bin/env python3
"""Check the Lean import impact of a worktree change before building."""

import argparse
import json
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path


PROOF_ROOTS = {"BeamcProofs", "BeamcCore", "DiffFuzzMain", "SpecFuzz"}
PATHS = tuple(
    path for root in sorted(PROOF_ROOTS) for path in (f"proofs/{root}.lean", f"proofs/{root}")
)
NAME_PART = r"(?:«[^»\n]+»|\w[\w'!?]*)"
NAME = rf"{NAME_PART}(?:\.{NAME_PART})*"
TOKEN = re.compile(rf"\s+|--[^\n]*|/-|{NAME}|.", re.DOTALL)
BLOCK_DELIMITER = re.compile(r"/-|-/")


@dataclass(frozen=True)
class Import:
    name: str
    exported: bool
    include_private: bool


@dataclass(frozen=True)
class Header:
    module: bool
    imports: tuple[Import, ...]


def header_tokens(source):
    """Yield the tokens needed by an import header, skipping nested comments."""
    pos = 0
    while token := TOKEN.match(source, pos):
        pos = token.end()
        value = token.group()
        if value == "/-":
            depth = 1
            for delimiter in BLOCK_DELIMITER.finditer(source, pos):
                depth += 1 if delimiter.group() == "/-" else -1
                if depth == 0:
                    pos = delimiter.end()
                    break
            else:
                raise ValueError("unterminated block comment in import header")
        elif not value.isspace() and not value.startswith("--"):
            yield value


def read_header(source):
    tokens = iter(header_tokens(source))
    token = next(tokens, "")
    is_module = token == "module"
    if is_module:
        token = next(tokens, "")
    if token == "prelude":
        token = next(tokens, "")

    imports = []
    while token in {"public", "meta", "import"}:
        public = token == "public"
        if public:
            token = next(tokens, "")
        if token == "meta":
            token = next(tokens, "")
        if token != "import":
            break  # A command such as `public section` ends the header.
        token = next(tokens, "")
        import_all = token == "all"
        if import_all:
            token = next(tokens, "")
        if not re.fullmatch(NAME, token):
            raise ValueError("expected a module name following import")
        imports.append(Import(
            token.replace("«", "").replace("»", ""), public or not is_module, import_all
        ))
        token = next(tokens, "")
    return Header(is_module, tuple(imports))


def module_name(path):
    return ".".join(Path(path).relative_to("proofs").with_suffix("").parts)


def visible_imports(graph, name):
    """Follow all imports in a legacy file and visible imports in a module."""
    legacy = not graph[name].module
    pending = [(name, True)]
    visited = set()
    while pending:
        parent, include_private = pending.pop()
        if (parent, include_private) in visited:
            continue
        visited.add((parent, include_private))
        if parent in graph:
            pending.extend(
                (edge.name, legacy or (include_private and edge.include_private))
                for edge in graph[parent].imports
                if include_private or edge.exported
            )
    return {module for module, _ in visited} - {name}


def git(repo, *arguments, input=None):
    return subprocess.run(
        ["git", "-C", str(repo), *arguments],
        input=input, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    ).stdout


def paths_from_git(raw):
    return {path for path in raw.decode().split("\0") if path.endswith(".lean")}


def baseline_headers(repo, revision, paths):
    if not paths:
        return {}
    requests = [f"{revision}:{path}" for path in paths]
    result = git(repo, "cat-file", "--batch", input=("\n".join(requests) + "\n").encode())
    headers = {}
    pos = 0
    for path in paths:
        end = result.index(b"\n", pos)
        line = result[pos:end]
        pos = end + 1
        if line.endswith(b" missing"):
            continue
        _, kind, size = line.split()
        if kind != b"blob":
            raise ValueError(f"expected a Lean source blob at {path}")
        size = int(size)
        headers[module_name(path)] = read_header(result[pos:pos + size].decode())
        pos += size + 1  # The batch protocol terminates each blob with a newline.
    return headers


def import_impact(repo, base):
    revision = git(repo, "rev-parse", "--verify", "--end-of-options",
                   f"{base}^{{commit}}").decode().strip()
    modified = paths_from_git(git(repo, "diff", "--no-renames", "--name-only",
                                  "-z", revision, "--", *PATHS))
    untracked = paths_from_git(git(repo, "ls-files", "--others", "--exclude-standard",
                                   "-z", "--", *PATHS))
    tracked = paths_from_git(git(repo, "ls-files", "--cached", "-z", "--", *PATHS))
    modified |= untracked
    current = {
        module_name(path): read_header((repo / path).read_text(encoding="utf-8"))
        for path in tracked | untracked
        if (repo / path).is_file()
    }
    changed = {module_name(path) for path in modified}
    baseline = {name: header for name, header in current.items() if name not in changed}
    baseline.update(baseline_headers(repo, revision, sorted(modified)))

    clients = sorted(
        name for name, header in current.items()
        if name not in changed and any(edge.name in changed for edge in header.imports)
    )
    # A deleted module cannot be imported any more. Clients that still need
    # one of its declarations fail to build, so only surviving modules count.
    # Deeper modules that saw it through other imports must build as well.
    removed = changed - current.keys()
    indirect = sorted(
        name for name in current
        if name not in changed and name not in clients and visible_imports(baseline, name) & removed
    ) if removed else []
    lost = {}
    if current != baseline:
        lost = {
            name: sorted(visible_imports(baseline, name) - visible_imports(current, name) - removed)
            for name in clients
        }
    missing = {}
    for name, header in sorted(current.items()):
        absent = {
            edge.name for edge in header.imports
            if edge.name.split(".", 1)[0] in PROOF_ROOTS and edge.name not in current
        }
        if absent:
            missing[name] = sorted(absent)
    targets = changed & current.keys()
    return {
        "changed": sorted(targets),
        "removed": sorted(removed),
        "clients": clients,
        "indirect_clients": indirect,
        "lost_imports": {name: lost.get(name, []) for name in clients},
        "missing_imports": missing,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", help="Git revision to compare with the worktree")
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2],
                        help="checkout to inspect (defaults to this checkout)")
    parser.add_argument("--format", choices=("json", "targets"), default="json",
                        help="JSON report or one proof-library gate target per line")
    args = parser.parse_args()
    try:
        impact = import_impact(args.repo, args.base)
    except subprocess.CalledProcessError as error:
        print(error.stderr.decode().strip(), file=sys.stderr)
        return 2
    except (OSError, ValueError) as error:
        print(f"lean-import-impact: {error}", file=sys.stderr)
        return 2

    failed = any(impact["lost_imports"].values()) or bool(impact["missing_imports"])
    if args.format == "json":
        print(json.dumps(impact, indent=2))
    elif failed:
        for kind, label in (("lost_imports", "loses"), ("missing_imports", "imports missing")):
            for client, modules in impact[kind].items():
                for name in modules:
                    print(f"{client} {label} {name}", file=sys.stderr)
    else:
        for name in sorted(set(impact["changed"] + impact["clients"] + impact["indirect_clients"])):
            if name.split(".", 1)[0] in {"BeamcProofs", "BeamcCore"}:
                print(name)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
