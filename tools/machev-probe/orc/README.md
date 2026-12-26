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

## calltypes.sh: every called builtin's results against `beam_call_types`

`calltypes.sh [sfrows] [hello88] [sffloat]` (called by `../run.sh`, so by the MachEv row check in CI) runs the
steps above on `sfrows`, on hello88 (the headline's module list, a production build) and on
`float/sffloat.erl` and gates
them: a value a builtin or NIF returned must lie in the return type OTP 29.1.2's
`beam_call_types:types/3` gives for the types of that call's arguments, and each argument in the
argument type it gives (`erlc` narrows an argument to it once the call has returned). `erlc` drops
operand checks on those types, so a value outside them is a stuck source run (closed `TCB_UNTESTED`
`U-ORACLE-CALLTYPES`).

- What is measured: results that come back through a runtime entry. Calls recorded:
  `beamrt_call_bif_direct`, `beamrt_apply_mfa_packed_thunk`, a dynamic `beamrt_apply_mfa_thunk`, an
  export fun through `beamrt_apply_fun_thunk`, and installed NIFs (every way a compiled `CallBif` /
  `TailCallBif` reaches the runtime). A builtin behind `erlang:apply/2,3` is judged as the builtin
  it unwraps to.
- Not recorded: a builtin the native selector answers in machine code, without a runtime entry
  (`mach/inline_bif.rs` `inline_call`: `self/0`, `hd/1`, `tl/1`, `not/1`, `map_size/1`,
  `maps:size/1`, `binary_part/3`, `binary:part/3`, `integer_to_binary/1`, `binary_to_integer/1`,
  `element/2`, `tuple_size/1`, `is_map_key/2`, `maps:is_key/2`, `maps:find/2`, `map_get/2`,
  `maps:get/2,3`, `maps:put/3`, `maps:update/3`, `min/2`, `max/2`, `abs/1`, `is_integer/3`, `<`,
  `=<`, `>`, `>=`) or through a flat-map thunk. Of the builtins the certified gate admits
  (`ADMITTED`) only `self/0` and `hd/1` are in `inline_call`, and the certified build calls these two.
- Values are read whole: maps through the HAMT, a binary of any layout by its bit size, a NIF
  resource as a reference.
- Floats (R-RT-FLOAT-FINITE, `TCB-ORACLE`): no result, argument or received message may hold a float that
  is not finite (exponent all ones), at any depth, a fun's captures included; `ana.py` counts the floats
  it read by place (`#FLOATS`) and exits 4 on one that is not. `sffloat` makes floats at their limits by
  every way it can (conversions, arithmetic, `math`, external terms, float segments, a message), passes
  each through the process dictionary so that one made in machine code is read too, and checks that OTP's
  refusals are refusals; a run that does not end normally, or gives fewer than 40 floats, exits 2.
  A message must be read whole: one over the node limit (`ORC_LIMIT`), or with a node not read, exits 2.
  Not looked at for floats: what a builtin raised and an exit reason, the arguments of a call that raised or did
  not return, and an argument of more than `ORC_ARG_LIMIT` nodes.
- exit 4: a result outside its type, or such a float. exit 2: a result not read, not named or not judged, a probe
  error, a run that did not reach its end, a program with no judged result, or another OTP version.
  `test_calltypes.py` (run first) is the negative control.
- Also exit 2: a dispatch that returned neither a builtin's answer nor a function entry of the image
  (a wrong `beamc_xret` would otherwise hide every packed result), and a call whose return was not
  seen, except the ones `calltypes.sh` names (`halt/2`; in sfrows the `erlang:apply/3` and the
  `erlang:length/1` a process of its own is killed in).
- Counted, not judged: a call that raised; a call that resolved to a function of the image; a function
  `beam_call_types` gives no return type (`any`: erlc drops no check on it), listed by name.

Approximations: an argument of more than `ORC_ARG_LIMIT` (20000) nodes counts as the type `any`
(listed as widened: the return type is then the one for every argument, so a result is never judged
against a type narrower than its own). An atom created at run time stands for a name in no type.
