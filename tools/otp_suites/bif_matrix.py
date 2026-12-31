#!/usr/bin/env python3
"""Join the live Rust BIF registry with direct imports from a suite run."""

import argparse
from collections import defaultdict
import csv
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("registry", type=Path, help="output of otp29_bif_registry --nocapture")
    parser.add_argument("results", type=Path, help="results.json from run_otp_suites.py")
    parser.add_argument("output", type=Path, help="output TSV path")
    args = parser.parse_args()

    registry = {}
    for line in args.registry.read_text().splitlines():
        if not line.startswith("beamc-bif\t"):
            continue
        _, module, function, arity, registered = line.split("\t")
        mfa = (module, function, int(arity))
        if mfa in registry or registered not in {"true", "false"}:
            parser.error(f"invalid registry row for {mfa}")
        registry[mfa] = registered
    if not registry:
        parser.error("the registry contains no BIF rows")

    importers = defaultdict(list)
    for suite in json.loads(args.results.read_text())["suites"]:
        for item in suite.get("imports", []):
            module, function, arity = item.split("\t")
            importers[(module, function, int(arity))].append(suite["name"])

    with args.output.open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["module", "function", "arity", "beamrt_registry", "direct_suite_imports"])
        for mfa, registered in sorted(registry.items()):
            writer.writerow([*mfa, registered, ",".join(sorted(importers[mfa]))])


if __name__ == "__main__":
    main()
