# `abiTable` rows × outcomes: does the real beamrt path have a `RowSat` successor?

Scoreboard of the MachEv runtime-row model (lead 12-13 21:40, P0). One line per `abiTable` row
(`Sim/MachEv.lean` `abiTable`) and per way the real runtime call ends. "Successor" means the state
beamrt actually produces satisfies `RowSat` for that row (so the trusted / proved row is not
vacuous on that path). Re-check this table on every change to `abiTable`, `RowSat`, `RowSem`,
`machRoots` or `Relocated`.

Base: K2 `feat/k2-statement-main` `1e748a1d`: THUNK-RETURN call-site premises (`4199c61e`;
`CurRootsInStack` / `RootsInStack`, `a2fb1f0a`: the current frame's root slots lie below
`stackTop` at the call, else a slot could wrap onto `ctx.x_regs[0]`), applyMfaPacked
`liveX := 0` (`b87e1535`), V2's written-fields roots (`e620ac86`: `machRoots` / `Relocated` take
the row's written ctx fields, `RowSat` passes `row.ctxWrites`), and the non-degenerate
THUNK-RETURN witness `thunkReturn_live` (`955a27f4`, `Top/ThunkReturnLive.lean`: `get_module_info/1`
through `apply_mfa_packed` returns and satisfies `ThunkReturnAllX86`; since #1501 `dcc4372b` / `f20d4898` its BIF returns `ok` over the argument in `x_regs[0]` (`live_returns`) and raises `error:badarg` over an earlier exception (`live_raises`), so the written-x0 and written-exc paths and `CurRootsInStack` are exercised; OPEN, low priority: `ABI-ROWS-NONDEGENERATE`, the Yield / Raise / grow rows have no Lean witness yet, SF's machev-probe covers them on real runs (756 yield / 2 raise / 9 grow, all pass), owner G4-try after the first OTP module). beamrt references are `crates/beamrt/src` @ main
`41dbf77e`. Columns: **before** = on `475a9193` (without the written-fields roots); **after** = on `1e748a1d`.

Scope clauses used below (not gaps of a row, recorded once):
* **S1 single process** — the concrete `signals` is `msgs = [] ∧ exit = none ∧ w' = w`
  (`abiTable`): no message, no exit signal arrives during a row. F2 (`Runtime.fetch`,
  SIGNAL-FETCH-COMMUTE) replaces it; until then every `mayExhaust` row is modelled only for runs
  where no other process signals this one.
* **S2 halting paths** — a path that ends the process (pending exit acted on, `system_limit`) is
  not a `RowSat` successor by design: it is a `Halts` edge (`mayExit`), checked in the ends.

| row | outcome / beamrt path | before | after | basis (file:line) | if no: fix |
|---|---|---|---|---|---|
| `rt Yield` — osBody(collects, mayExit, writes `[]`, liveX 0), `.yield` | resumed after a reduction yield (`beamrt_yield` → BLOCK → scheduler → resume at pc+1) | yes (S1) | yes (S1) | `exports.rs:881-893`; GC at suspend `gc.rs:1398` (`collect_at_suspend`, stack maps + `exc_reason`/`exc_trace` `gc.rs:1917`); `RowSem.yield` | — |
| | GC during the suspend | yes | yes | roots = stack map + exc (Yield does not write exc, so they stay roots and the collector moves them: `Relocated` holds); x regs are not roots (liveX 0; x0..: written) | — |
| | killed / exit signal while suspended | S1 / S2 | S1 / S2 | `beamrt_yield` checks `pending_exit` → `exit_helper` (`exports.rs:884`): Halts | F2 for arrival |
| `rt Raise` — osBody(no collect, writes exc*), `.raise` | records `(class, reason)`, trace NIL, returns NON_VALUE | yes | yes | `exports.rs:1049-1057` (`raise_impl`, `record_exception` `:58-76`); no allocation (`raw_trace` is a Rust `Vec`) → `ReprKept`, `youngLo` kept | — |
| | class 0 (keep pending) | yes | yes | `exports.rs:1051-1054`; `RowSem.raise` class-0 branch | — |
| `thunk bifDirect` — osBody(collects, mayExit, writes exc*, liveX 0), `.bifDirect` | returned `v` | yes | yes | result in `retReg`; GC `collect_at_call` relocates stack roots and exc (`gc.rs:1352`); exc not written on success | — |
| | raised `e` with a **stale** exception in `exc_reason`/`exc_trace` (any earlier caught exception: catch clears only `exc_class`, `prim.rs:1584-1607`) | **no (P0#3)** | yes | `record_exception` overwrites reason/trace (`exports.rs:58-76`), `attach_bif_stacktrace` may rewrite trace (`:1240-1323`); before: `machRoots` always held exc (`MachEv.lean` `machRoots`), `Relocated` demanded the old values | fixed: exc ∈ `row.ctxWrites` ⇒ not a root of this row; `ExcOf` pins the new values |
| | raised `e`, no stale exception | yes | yes | old exc words NIL (immediates) | — |
| | trapping BIF (`EXC_TRAP` / `EXC_WAIT` / `EXC_HIBERNATE`: thunk loops) | **no** (no branch) | **no** | `exports.rs:1196-1222` (`bif_failure_with`) | out of the admitted BIF set: only non-trapping BIFs are admitted (F0 builtins; BIF-oracle step 1 = pure BIFs, lead 21:27). Runtime gate fail-stops others |
| | exit while in the BIF | S2 | S2 | `mayExit` | — |
| | `erlang:halt/0,1` (F0 c8-terminal, P1 12-13 23:24), legal argument: the instance ends | S2 | S2 | `bif.rs:3215-3232`: all three exits are `-> !`; a `Halts` end (`failStopAt` / `MachEv.Halts`), not a `RowSat` successor. The row's `returned` branch is an over-approximation for `halt` (the runtime never returns): sound, never taken | — |
| | `erlang:halt/0,1`, illegal argument | yes | yes | raises `badarg`: the `raised` branch (`ExcOf`), as any raising BIF after the fix | — |
| `thunk applyMfaPacked` — osBody(collects, mayExit, writes exc*, liveX 0 [K2]), `.applyMfa` | builtin returned `v` (`x0 := v`, `retReg := xret`) | **no (P0#2)** while liveX = arity | yes | `exports.rs:1404-1453` (`run_bif_xregs`, `x_regs[0] = result` `:1427`); K2 `liveX := 0` and the fix (xReg ∈ `osBodyWrites`) both drop x0 from the roots | fixed (K2 + V2; kept both: K2's `liveX := 0` states the builtin arguments are no roots, V2's filter is the general rule) |
| | builtin raised `e` (stale exception present) | **no (P0#3)** | yes | as bifDirect raised; `retReg := 0`, `ExcOf` | fixed |
| | export `entry` (`retReg := entry`, args kept) | yes | yes | `RowSem.applyMfa` export branch keeps `x_i`, `i < arity`; `collect_at_call(p, arity)` relocates them (`gc.rs:1352`, `exports.rs:1507`) | — |
| | no export, not a builtin (`error:undef`) | **no** (`exportOf = none` ⇒ `False`) | **no** | `resolve_call` raises `undef` | out of the narrow build: the certified tail MFA targets are F0 builtins (`tailMfaRow` / `isF0Builtin`, `Sim/F0/CertCheck.lean:1400`). Widening: add a raised branch |
| | `arity > xRegs` (args in `x_extra`) | **no** | **no** | `RowSem.applyMfa` `arity ≤ abi.xRegs` | out of scope (F0: arity ≤ X bank, CALL-ARITY-BELOW) |
| | exit while resolving | S2 | S2 | `mayExit` | — |
| `grow` — no collect, writes `stackLimit`/`savedSp`, `.grow` | limit lowered in place | yes | yes | `exports.rs:952-970` (`grow_stack_impl`: O(1), no copy, `asm_ctx.rs:13`), SP unchanged | — |
| | `system_limit` | S2 | S2 | `exports.rs:975-985` (`stack_exhausted` → `exit_helper`) | — |
| `unmodeledRow` (every other callee: `GcAlloc`, `Send`, `Recv*`, `Bif*`, `Prim`, `Bs*`, `recvNext`, `flatMap*`, …) | any | **no** (`sem = unmodeled` ⇒ `False`) | **no** | `abiTable` `| _ => unmodeledRow`; `RowSem.holds .unmodeled = False` | sound only where no certified object calls them: the narrow build's objects call only `apply_mfa_packed` and `yield` (G4-try: objF0 has 8 relocations each). Each widening row is written and added here before its callees are admitted |

**Findings.** Before the fix two cells had no successor on reachable F0 paths: P0#2
(`apply_mfa_packed` builtin return: on objF0 `module_info/0,1` → `erlang:get_module_info/1,2`, relocations 38 / 113, returns a list ≠ its argument; G4-try) and P0#3 (any collecting BIF row
raising after an earlier caught exception). Both are fixed by the single rule "a row's roots exclude
the ctx fields it writes". The remaining "no" cells are outside the narrow build's admitted set
(trapping BIFs, undefined MFAs, `x_extra` arguments, unmodelled callees) and are listed as widening
work; S1 is the F2 boundary.

Runtime check (SF, MachEv ↔ beamrt differential probe at the runtime entries, every `RowSat`
clause per transition): on main `5dfc4b21` the root-preservation clause reproduces P0#2
(hello82: 443) and P0#3 (hello82: 7; sfrows throw / error / exit: 3); on K2 `f477b9d2` both are 0
and C1–C7 (resume point, ctxReg, CSRs, regsKept, ctx frame rule, raise / grow semantics) pass on
both. SF's second pass (12-13 23:16) checked the 11 CSR changes on collecting rows against the decoded
`beamc_stackmap_table`: all are `PhysReg` roots (8 of the site's own row, 3 of a caller frame's row
whose CSR no younger frame saved, `machRoots`' `s.frames` part); C1–C8 hard failures are 0 on
hello82 and sfrows under the `1e748a1d` model.

Sources: V2 (beamrt reading), RC (`exc_*` facts, `chat:c-a7ecaf41fc`), G4-try (row review on
`475a9193`, `chat:c-a01c6c42f3`).

**Why the out-of-scope "no" cells are unreachable for every certified program, not just objF0**
(V5 12-13 22:36). The fail-closed checks, from the certified build down to the rows:
1. Rust, linear checker (`crates/beamc-core/src/mach_verify/linear`): every Mach op of a function
   must match a template of the row table; the only runtime-call patterns in the table are
   `Pat::CallRt(RtSym::Raise, _)` / `Pat::CallRt(RtSym::Yield, _)` (`table.rs:343`, `:365`,
   `:399-405`), the `CallFunc ApplyMfaPacked` of `tail_mfa` (`tailMfaRow`, Lean mirror
   `Sim/F0/CertCheck.lean:1398-1405`, which also requires `isF0Builtin` of the target, `:1312`)
   and the entry's `GrowStack`; frameless functions are restricted further (`mod.rs:366-386`).
   An op matching no template rejects the function.
2. Lean: `checkRow_sound` (`Sim/F0/CertCheck.lean:2013`) turns an accepted row into a `RowCert`
   (`Sim/F0/HopRows.lean:71`), and `F0Rows` (`HopRows.lean:108`) says every certified boundary is a
   `RowCert`. Each `RowCert` alternative is simulated by a flight lemma that names its callee:
   `.rt .Yield` (`Sim/F0/RedsCold.lean:161`), `.rt .Raise` (`Sim/F0/Raise.lean:115`),
   `.thunk .applyMfaPacked` (`Sim/F0/TailMfa.lean` `tail_mfa_top`, `HopRows.lean:775`
   `flight_tail`), `.grow` (`Sim/F0/EntryProbe.lean:147`). The narrow hop (`machSim_narrow_lc`) is
   built from these flights only, so a reachable state of a certified program is never at a
   `CallRt` / `CallFunc` whose row is `unmodeledRow`, and the `tail_mfa` target is an F0 builtin
   (never an undefined MFA; arity within the X bank by CALL-ARITY-BELOW; no trapping BIF among
   the F0 builtins).
THUNK-RETURN quantifies over every `ms1`, not only reachable states, so its satisfiability on the
real runtime also needs that a certified object has no relocation / call site to a callee outside
these four; the same linear-checker templates (stricter for frameless functions) give that (V5
12-13 22:38).
There is no single stand-alone lemma "certified ⇒ callees ⊆ {Yield, Raise, applyMfaPacked,
grow}"; it is discharged inside the narrow hop by the per-row flights above. Widening adds a row,
its flight, and a line of this table before admitting a new callee.
