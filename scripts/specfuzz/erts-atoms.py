#!/usr/bin/env python3
"""Writes crates/beamrt/src/erts_atoms.txt: atoms OTP's emulator makes before anything runs, sorted, one a line:
those of atom.names and bif.tab (what utils/make_tables puts into erl_atom_names), the names of HTTP headers and
methods (packet_parser.c), and those of the network driver (inet_drv.c, but what is for SCTP only).
usage: scripts/specfuzz/erts-atoms.py OTP_SOURCE_ROOT [--check]     (--check: exit 1 if the file is another)"""
import pathlib, re, sys

emulator = pathlib.Path(sys.argv[1]) / "erts/emulator"
beam = emulator / "beam"
atoms = set()


def add(token):
    quoted = re.fullmatch(r"(?:\w+=)?'(.*)'", token)
    atoms.add(quoted.group(1) if quoted else token)


for line in (beam / "atom.names").read_text().splitlines():
    if line.startswith("atom "):
        for token in re.findall(r"(?:\w+=)?'[^']*'|\S+", line[5:]):
            add(token)
for line in (beam / "bif.tab").read_text().splitlines():
    entry = re.match(r"(?:bif|ubif|hbif)\s+(\w+):(.+)/\d+", line)
    if entry:
        add(entry.group(1))
        add(entry.group(2))
parser = (beam / "packet_parser.c").read_text()
for table in ("http_hdr_strings", "http_meth_strings"):
    strings = re.search(table + r"\[\] = \{(.*?)NULL", parser, re.S).group(1)
    atoms.update(re.findall(r'"([^"]+)"', strings))
within = []  # the conditions around a line
for line in (emulator / "drivers/common/inet_drv.c").read_text().splitlines():
    directive = re.match(r"#\s*(if|ifdef|ifndef|endif)\b\s*(.*)", line)
    if directive and directive.group(1) == "endif":
        within.pop()
    elif directive:
        within.append(directive.group(2))
    atom = re.match(r"\s+INIT_ATOM\((\w+)\);", line)
    if atom and not any("HAVE_SCTP" in condition for condition in within):
        atoms.add(atom.group(1))
text = "".join(atom + "\n" for atom in sorted(atoms))
out = pathlib.Path(__file__).resolve().parents[2] / "crates/beamrt/src/erts_atoms.txt"
if "--check" in sys.argv[2:]:
    sys.exit(out.read_text() != text)
out.write_text(text)
print(len(atoms), "atoms,", len(text), "bytes")
