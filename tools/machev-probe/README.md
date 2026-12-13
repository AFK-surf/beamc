# MachEv row check: the machine model's runtime rows against beamrt

`MachEv` (`proofs/BeamcProofs/Sim/MachEv.lean`) gives every runtime call one row of
`abiTable` and a single edge whose premise is `RowSat`: the step from the call to the op after it
satisfies the row. This tool checks that premise against the real runtime, one transition at a
time, so that a row the runtime does not satisfy is found by running code rather than by reading
definitions.

- `probe.py` (gdb): breakpoints on the entries of the five modelled rows
  (`beamrt_yield`/`beamrt_yield_thunk`, `beamrt_raise`/`beamrt_raise_thunk`,
  `beamrt_call_bif_direct`, `beamrt_apply_mfa_packed_thunk`, `beamrt_grow_stack_thunk`) and on each
  return address; it records the registers, the `ProcessCtx` words and the top of the stack before
  the call and after it returns. The program under test is the production build; `--keep-symbols`
  only keeps the symbol table so the probe can find the entries.
- `RowExport.lean`: prints `rows.json` from Lean itself (`abiTable Arch.x86`, `abiReal`,
  `theNonValue`, `termNil`, each row's `liveX` on a sample state, and whether `machRoots` drops the
  fields a row writes). Regenerate it whenever `MachEv.lean` or `AbiReal.lean` changes:
  `cd proofs && lake build BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachToIsa.AbiReal && lake env lean ../tools/machev-probe/RowExport.lean > ../tools/machev-probe/rows.json`
  (commit the output as printed: the Lean gate compares it byte for byte; GitHub CI runs no Lean)
- `sm-dump` (`crates/beamc-bench/src/bin/sm-dump.rs`) + `sm-extract.py`: the executable's
  `beamc_stackmap_table`, decoded by the extracted `objtab::decode_stack_maps`.
- `check.py`: the clauses of `RowSat` decidable from the snapshots.

| clause | `RowSat` |
|---|---|
| C1 | `resumes = next`: pc = the return address, SP back to the caller's |
| C2 | `ctx` register unchanged |
| C3 | CSRs unchanged; on a collecting row, only CSRs that are `machRoots` may move: StackMap `PhysReg` roots of the call site and of every caller frame. A move that RowSat allows but the runtime's own semantics does not (a caller's root that a younger frame saved, machRoots' F1 gap) is reported apart as `csrs-real` |
| C4 | `regsKept` unchanged |
| C5 | `ctx` frame rule: a field the row does not write is unchanged (a collecting row may move `excReason`, `excTrace`, x registers) |
| C6 | `RowSem.raise` |
| C7 | `RowSem.grow`: `stack_limit` does not rise (the lowering by the frame and the guard bound are not checked yet) |
| C8 | `Relocated` on immediate roots: an immediate represents the same value in every view, so a collecting row leaves an immediate root unchanged (`machRoots`' `ctx` part with the exported `liveX` and written-field rule) |

Not checked yet: the `restart` resume, the heap / mailbox / dictionary parts of `Relocated`,
`FullRepr` of results, AArch64. An immediate-tagged word that names no atom (an out-of-range atom
index) represents no value, so C8 would report it although the model does not constrain it; none
has been seen.

`run.sh` builds `sfrows.erl` (a corpus that reaches all five rows) and runs the probe and the
checker. CI runs it in report mode (`.github/workflows/machev-probe.yml`): failing clauses become a warning annotation and the job stays green; `MACHEV_PROBE_STRICT=1` makes them fail it (for when it becomes a gate).

Found so far: on main `5dfc4b21`, C8 fails on `applyMfaPacked` (the builtin branch's result in x0,
RELOCATED-WRITTEN-ROOTS P0#2) and on the raised branch of the collecting BIF rows (`excReason`,
P0#3); with the fix's rows (`machRootsMinusWrites`, `liveX = 0`) every clause holds on hello and
on `sfrows`.
