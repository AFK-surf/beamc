#!/usr/bin/env python3
"""The DERIVE boundary (RULES.md "DERIVE" §3): `certcheck_derive.rs` (outside its tests) refers to
no segment, Mach, certificate, walk or program type. It may use the arena (`ssa_sym::sym`), the
src op codes (`ssa_sym::ssa::OP_*`), the word module (`certcheck_word`) and `abi` constants."""
import re, sys
from pathlib import Path

SRC = Path(__file__).resolve().parent.parent / "crates/beamc-core/src/certcheck_derive.rs"
ALLOWED = ("ssa_sym::sym", "ssa_sym::ssa::OP_", "certcheck_word", "abi")
text = SRC.read_text()
body = text.split("#[cfg(test)]")[0]
bad = []
for n, line in enumerate(body.splitlines(), 1):
    code = line.split("//")[0]
    for m in re.finditer(r"crate::([A-Za-z_][A-Za-z0-9_:]*)(\{[^}]*\})?", code):
        path = m.group(1)
        group = m.group(2)
        if path == "ssa_sym::ssa::" and group:
            names = [x.strip() for x in group.strip("{}").split(",") if x.strip()]
            if all(x.startswith("OP_") for x in names):
                continue
        if not path.startswith(ALLOWED):
            bad.append(f"{SRC.name}:{n}: crate::{path}")
    if re.search(r"\b(super|self)::", code) and "use super" in code:
        bad.append(f"{SRC.name}:{n}: {code.strip()}")
if bad:
    print("DERIVE boundary violated (only arena, OP_* codes, certcheck_word, abi):")
    print("\n".join(bad))
    sys.exit(1)
print("OK: certcheck_derive stays inside the DERIVE boundary.")
