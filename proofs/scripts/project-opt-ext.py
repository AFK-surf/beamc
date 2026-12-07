"""Project lightweight incremental Opt slices reusing canonical BeamcCore.Opt declarations."""

from pathlib import Path
import re
import sys


DECL = re.compile(
    r"^(?:@\[[^\n]+\] )?"
    r"(?:def|impl_def|structure|inductive|abbrev|instance)\s+([^\s:{(]+)",
    re.M,
)
EXTERNAL = re.compile(r"^axiom\s+([^\s:{(]+)", re.M)


def split_groups(body):
    groups = []
    mutual = False
    for chunk in re.split(r"(?=^/--)", body, flags=re.M):
        if mutual:
            groups[-1] += chunk
        elif chunk.strip():
            groups.append(chunk)
        for line in chunk.splitlines():
            if line == "mutual":
                mutual = True
            elif line == "end":
                mutual = False
    if mutual:
        raise SystemExit("Unclosed mutual declaration group")
    return groups


def declarations(group):
    matches = list(DECL.finditer(group))
    for i, match in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(group)
        body = group[match.start():end]
        yield match[1], " ".join(body.replace("_root_.Bool", "Bool").split())


def canonical_declarations(opt_dir):
    files = ("Types", "FunsExternal", "Funs")
    canonical = {}
    for name in files:
        source = (opt_dir / f"{name}.lean").read_text()
        source = re.sub(r"^end [\w.]+\n?\Z", "", source, flags=re.M)
        for group in split_groups(source):
            for symbol, body in declarations(group):
                canonical[symbol] = body
    return canonical


def project(generated, opt_dir, dest_file, namespace, allow_changed):
    canonical = canonical_declarations(opt_dir)
    for template in generated.glob("*_Template.lean"):
        missing = set(EXTERNAL.findall(template.read_text())) - canonical.keys()
        if missing:
            raise SystemExit(f"Unresolved externals in {template.name}: {sorted(missing)}")

    ns_header = f"namespace {namespace}\n"
    ns_end = f"end {namespace}\n"
    funs_text = (generated / "Funs.lean").read_text()
    header, body = funs_text.split("\n" + ns_header, 1)
    if not body.endswith(ns_end):
        raise SystemExit(f"Unexpected namespace boundary in Funs.lean for {namespace}")

    groups = split_groups(body.removesuffix(ns_end))
    parsed = []
    for group in groups:
        declared = dict(declarations(group))
        if not declared:
            raise SystemExit(f"Unexpected declaration fragment: {group[:100]}")
        parsed.append((group, declared))

    if not allow_changed:
        kept_indices = set()
        for idx, (group, declared) in enumerate(parsed):
            reused = declared.keys() & canonical.keys()
            if reused:
                if reused != declared.keys():
                    raise SystemExit(f"Mixed canonical and new declarations: {sorted(declared)}")
                for name in reused:
                    if declared[name] != canonical[name]:
                        raise SystemExit(f"Declaration differs from canonical {name}")
                continue
            kept_indices.add(idx)
    else:
        kept_indices = set()
        kept_symbols = set()
        for idx, (group, declared) in enumerate(parsed):
            reused = declared.keys() & canonical.keys()
            if reused == declared.keys() and all(declared[n] == canonical[n] for n in reused):
                continue
            kept_indices.add(idx)
            kept_symbols.update(declared.keys())
        # Reverse-reference fixed-point closure: any group whose declaration bodies
        # reference a kept symbol must also be retained in the child namespace so
        # callers bind to the updated definitions rather than falling back to canonical.
        decl_texts = [
            " ".join(declared.values()) for _, declared in parsed
        ]
        changed = True
        while changed and kept_symbols:
            changed = False
            pat = re.compile(
                r"(?<![A-Za-z0-9_'.])(?:"
                + "|".join(re.escape(sym) for sym in sorted(kept_symbols, key=len, reverse=True))
                + r")(?![A-Za-z0-9_'.])"
            )
            for idx, (_, declared) in enumerate(parsed):
                if idx in kept_indices:
                    continue
                if pat.search(decl_texts[idx]):
                    kept_indices.add(idx)
                    kept_symbols.update(declared.keys())
                    changed = True

    kept = [
        "\n".join(line.rstrip() for line in parsed[idx][0].rstrip().splitlines())
        for idx in sorted(kept_indices)
    ]
    if allow_changed:
        # Keep the BsmExt proof-facing names when their bodies move into Opt.
        aliases = sorted(
            name.removeprefix("opt.bsm.")
            for idx, (_, declared) in enumerate(parsed)
            if idx not in kept_indices
            for name in declared
            if name.startswith("opt.bsm.")
        )
        if aliases:
            kept.append(
                "namespace opt.bsm\n\n"
                "export BeamcCore.Opt.opt.bsm (\n  " + "\n  ".join(aliases)
                + ")\n\nend opt.bsm"
            )

    # Replace generated Types/FunsExternal imports with canonical BeamcCore.Opt.Funs.
    lines = []
    for line in header.splitlines():
        if line.startswith("public import BeamcCore."):
            continue
        if line == "public import Aeneas":
            lines.append("public import BeamcCore.Opt.Funs")
            continue
        lines.append(line)
    clean_header = "\n".join(lines).rstrip()

    open_line = "\nopen BeamcCore.Opt\n" if namespace != "BeamcCore.Opt" else ""
    dest_file.write_text(
        clean_header + "\n\n" + ns_header + open_line + "\n" + "\n\n".join(kept) + "\n\n" + ns_end
    )


if __name__ == "__main__":
    gen, opt_d, dst, ns, mode = sys.argv[1:6]
    project(Path(gen), Path(opt_d), Path(dst), ns, mode == "allow-changed")
