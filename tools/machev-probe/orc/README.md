# orc: oracle-answer probe (SAFEFROM-ORACLE-STUCK)

The reference semantics' stuck branches an oracle answer can reach (A1 / R1 / R2 / R3, listed in
`proofs/scoreboard/HELLO_VACUOUS.jsonl`'s Closed note for SAFEFROM-ORACLE-STUCK) are excluded by
the runtime answering with OTP-typed language values (TCB-ORACLE). This probe checks that on a
real run.

```sh
# 1. production build of the program with --keep-symbols (symbol table only), e.g. hello88.exe
# 2. record builtin results, apply-builtin results, installed-NIF results (call_nif_xregs_ref, and
#    step_nif for a call parked with BLOCK), received messages and waits
ORC_OUT=orc.jsonl gdb -q -batch -x tools/machev-probe/orc/orc.py --args hello88.exe
# 3. R2 / R3 / A1 counts and the R1 case file (paths: orc.jsonl exe repo module-list outdir)
python3 tools/machev-probe/orc/ana.py orc.jsonl hello88.exe . hello88.txt out
# 4. R1 per MFA with OTP 29.1.2's beam_call_types (types from each call's argument values)
escript tools/machev-probe/orc/r1.escript out/r1-cases.txt out/summary.json hello88.txt
```

Approximations (may under-count): HAMT maps (more than 32 keys) and refc / sub binaries are not
walked and enter R1 as a generic map / binary; atoms created at run time are placeholders.
