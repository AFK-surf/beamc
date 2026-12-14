#!/bin/bash
set -uo pipefail
export PATH=$HOME/.cargo/bin:$PATH
cargo rustc -q -p beamrt --lib -- --emit=llvm-ir -C opt-level=0 -C codegen-units=1 || exit 1
ll=$(find target -name "beamrt*.ll" -printf '%T@ %p\n' | sort -nr | head -1 | cut -d' ' -f2)
[ -n "$ll" ] || { echo "no .ll"; find target -name "*.ll" | head; exit 1; }
ll=$(realpath $ll); ls -la $ll
cd rcx/cg && python3 parse_ir.py $ll graph.json && gzip -f graph.json && ls -la graph.json.gz
