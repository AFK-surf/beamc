#!/usr/bin/env python3
"""Check, without Lean, the hand-written text of the F0 run data: the `cat <<'H'` header and the
`cat <<'F'` footer that proofs/scripts/f0-rundata.sh writes around the generated part of
RunData.lean and RunDataA64.lean (the footer with the `echo` line after it) must open and close
those files, verbatim.
`f0-rundata.sh --check` (needs Lean) checks the whole files; this catches an edit of either file's
hand-written text that is not made in the script too, on every PR."""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parents[2]
script = (root / 'proofs/scripts/f0-rundata.sh').read_text()
# Each H heredoc, then each F heredoc with the one `echo` line the script writes after it.
blocks = re.findall(r"cat <<'([HF])'\n(.*?)\n\1\n(?:  echo \"([^\"\n]*)\"\n)?", script, re.S)
outs = ['proofs/BeamcProofs/Top/F0/RunData.lean', 'proofs/BeamcProofs/Top/F0/RunDataA64.lean']
if [k for k, _, _ in blocks] != ['H', 'F'] * len(outs) or not all(e for k, _, e in blocks if k == 'F'):
    sys.exit(f'f0-rundata-text: expected per output an H heredoc and an F heredoc followed by one echo line in f0-rundata.sh, found {[k for k, _, _ in blocks]}')
bad = 0
for i, out in enumerate(outs):
    text = (root / out).read_text()
    head = blocks[2 * i][1] + '\n'
    foot = blocks[2 * i + 1][1] + '\n' + blocks[2 * i + 1][2] + '\n'
    if not text.startswith(head):
        print(f'{out}: its header is not the H heredoc of proofs/scripts/f0-rundata.sh', file=sys.stderr)
        bad = 1
    if not text.endswith('\n' + foot):
        print(f'{out}: its footer is not the F heredoc of proofs/scripts/f0-rundata.sh', file=sys.stderr)
        bad = 1
if bad:
    sys.exit('f0-rundata-text: change the hand-written text in proofs/scripts/f0-rundata.sh and rerun it')
print('f0-rundata-text: RunData.lean and RunDataA64.lean header and footer match f0-rundata.sh')
