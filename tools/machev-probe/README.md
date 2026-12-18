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
| C9 | the result is a `FullRepr` (`RowSem.bifDirect` / `.applyMfa`): `bifDirect` returned → `rax`, raised (`rax` = `theNonValue`) → `excReason`; `applyMfa` builtin returned (`rax` = `xret`) → `x0`, raised (`rax` = 0) → `excReason`, export (`rax` a function's entry) → none. The probe decodes the term from the live heap at the return (node kinds: immediates, cons, tuple, float, bignum, heap / refc / sub binary, map, fun, …); which kinds `FullRepr` covers, and whether a cell may hold a binary, comes from `FullRepr`'s and `RefinesVal`'s constructors as Lean has them (`rows.json` `fullRepr`, `RowExport.lean`), not from a list written here (the kind names are the constructor names; a renamed constructor turns every such result red, never green). A local fun (`HDR_FUN`) is `FullRepr.closure` (`rows.json` `fullRepr` has `closure`, #1631) when its descriptor's code word is non-zero, its module word an atom and its arity word's upper half (`num_free`) the cell's capture count; its captures are walked as nested nodes (`sfrows:fun_rows/0`: `element/2` returning `{Fun, Args}`); an exported fun has no constructor. An `applyMfa` return whose `rax` is neither 0, `beamc_xret` nor a function's entry is counted undecided |
| C10 | `R-GC-CSR`, `machRoots`' `frameLoc`: a caller frame's CSR root (StackMap `PhysReg`) that a younger frame saved lives in that frame's save slot (`saveSlot`: body SP + frame − 8·(n − i), `Arch.x86.csrSaveSlotOffset`), and a collection relocates it there. At every collecting call (including `beamrt_gc_alloc_thunk`, the collection on a failed heap check, R-RT-GcAlloc since #1603: moving collections happen there in practice) the probe walks the frame chain with the StackMap (`PROBE_SM`), locates each such slot and fingerprints the term in it before and after (contents: immediates, cells, tuples, binary bytes; not addresses). Red: the term changed; the word was readable before and is not after; or **a collection of this process ran** (the collector entries counted per `Process`, their first argument) and the slot still holds a word inside the block it evacuated (young `[ptr, heap_top)`, or the old block when that block changed): a stale root. `moved`: the word changed and the term is the same; `kept`: unchanged and outside the evacuated block; `weak`: maps, funs, refs, resources and other boxes whose payload layout the decoder does not read are compared by kind and size only, so a wrong pointer inside them is not seen. The `Process` offsets (young and old block) come from `layout.py`, which reads them from the same runtime built with debug info (`target/machev-dw`); the probed program links the plain build (debug info changes the runtime's `.text`, 7,208,928 vs 7,205,792 bytes on sfrows, but not type layout). The restore: a one-shot breakpoint at the return address of the frame that saved the CSR (matched by landing SP and `ctx`) checks that the register its `FrameExit` reloaded stands for the same term, and is not the pre-collection word of a slot the collection relocated; the slot's memory there is informational (a frame a tail call reused may have overwritten it); a frame that leaves another way is counted, not checked. A caller's CSR root no younger frame saved (it stays in the register, `frameLoc`'s `.reg` case) is C21's |
| C11 | rt-row family §6, the combined test (as C12b; `call_suspends(t, b) = t.suspends ∨ b.suspends`, P1 12-15 / 12-16): on a result row's builtin branch (`bifDirect`; `applyMfa` returned through `beamc_xret` or raised), the process's `context_switches` may change during the call only when the thunk row (`RT_ENTRIES`: `CallBifDirect`, `ApplyMfaPacked`) or the builtin's row (`ADMITTED` `suspends`) says `suspends: true`; a builtin without a row (not admitted, or not named) counts as suspending. The probe reads the count, and the other §6 words below, from the `Process` (offsets from `layout.py`) at each such call's entry and return. A switch inside an admitted builtin whose row says false is a gate failure: `check.py` exits 4 and `run.sh` fails in report mode too (SPEC_MISMATCH `BIFDIRECT-SUSPENDS`) |
| C12 | exit signals as the environment's end (lead 12-15 12:01). (a) Every pending exit is set inside `beamrt::scheduler::fetch_signals` (the machine takes the exit signal there). A change of `pending_exit` between two fetches of a process, or a pending exit consumed by `mark_exit` / `exit_helper` / `die_now` that no fetch set, fails, unless grow's `system_limit` set it (STACK-EXIT, a scoped end). (b) A killed compiled process's last runtime entry (breakpoints on every `native_thunks!` symbol, read per process from `r15`) is a row that suspends: `RT_ENTRIES` `suspends: true`, read from `table.rs`; for a dispatch thunk (CallBifDirect, ApplyMfaPacked, ApplyMfa, ApplyFun) the call's value is the thunk row or the builtin's row (`call_suspends(t, b) = t.suspends || b.suspends`, P1 12-15), and a builtin with no row (not in `ADMITTED`, or not named from the entry's key) counts as suspending: a kill during an unadmitted `term_to_binary` is allowed, one during an admitted builtin fails. (b) is not checked while main has no `RT_ENTRIES`. A process that never entered the runtime from compiled code (a native Rust `Proc`) is listed as not compiled: neither a failure nor coverage |
| C15 | rt-row family §6, Spec kinds (`RtKind.specValue`, `MachEv.specFnOf`: `CallRt BifAdd / BifSub / BifMul`; P1 12-16 03:50). (i) The answer at the final return (rax, or `THE_NON_VALUE` with the pending class and reason; the trace is not compared, the Raise row's reading, `ret_excOf`) equals `Prim.eval .add / .sub / .mul` on the operands decoded at the **first** entry: `c15.py cases` writes them as sfterm lines (`scripts/specfuzz/sfterm.py`), `proofs/SpecFuzz/Main.lean` evaluates the specification itself (no Python copy of the rule; `MACHEV_PROBE_SPEC`), `c15.py check` compares; a stuck specification (`S`) or a parse error is red. A re-entry of a call in flight (the resume continuation after a trap) is not paired: its raw words may be stale after a collection and the runtime resumes the job captured at the first entry (`soft_rt.rs:36`). (ii) Every suspension while the call is in flight (`beamrt_t2_suspend`, `beamrt_ctx_switch_out`) has `Process::yield_reason = Y_YIELD`: a reduction trap only (R-RT-SpecTrap). Operands the decoder does not render (binaries, maps, funs, ...) go as a placeholder atom: `+ - *` raise `badarith` on any non-number (`mixedArithmetic_none_of_nonNumber`). Corpus: `sfrows:spec_arith/0` |
| C16 | `R-RT-MakeFun`, `RowSem.makeFun` (Front B #1631; `TCB_UNTESTED` `U-RT-FUN-ROWS`). The row's facts (`osBodyRow`: resumes next, `ctx` kept, CSRs only as `machRoots`, `ctxWrites`, Relocated) are C1-C5 / C8 / C10 like the other rows: `rows.json` exports `.rt .MakeFun` and `.rt .ApplyFun`. At the return of `beamrt_make_fun_thunk(ctx, xentry, arity, nfree)` the return register is a boxed `HDR_FUN` cell (`probe.py` `fun_cell`) with header arity `1 + nfree`; its `FunEntry` (the words `program.rs:209-217` asserts: code +0, module +8, arity u32 +24, num_free u32 +28, index +32) has `code = xentry ≠ 0` (`FullRepr.closure`), `arity` and `num_free` equal to the arguments; the captures equal `x0..x(nfree-1)` at the call, compared as decoded terms (`nfree > 16`: counted, the row has no behaviour there); the descriptor's module word is the atom of the module the x-entry belongs to (`prog.modAtom f`, named by the executable's `beamx__<mod>__...` symbol for it); every call with the same x-entry gives the same module and index (`Prog.funIndexAt` is a function of the x-entry); **image index** (`C16 funIndexAt image`, `Image.funIndexOf`): the image's local fun table, read from the executable's bytes by `funtab-extract.py` (`beamc_export_table` → reflection tail → `LocalFunEntry` rows), not through the runtime's `program::local_fun`, has a row keyed by the descriptor's (x-entry − `beamc_code_start`, `num_free`), and the descriptor's module, name and index (`u32` at `+32`) are that row's `mod_atom`, `fun_atom` and `new_index` (row `+20`); no row is red (the runtime's fallback, index 0 under `fun_owner`'s names); the table is read the way Lean's `localFunRows` reads it (rows only when the export header's `extra % 8 = 1`, no PACKED / COMPACT flag) and must hold one row per x-entry (strictly increasing) and per (`mod_atom`, `new_index`), the two uniquenesses the runtime's lookup by entry and Lean's by identity rely on; without the table the call counts `funidx-undecided`, which `run.sh` turns red; **OffSeparated**: the 40 descriptor bytes lie apart from `ctx`, the young block `[ptr, ptr + 8·words)`, the old block and the stack reservation `[Process.stack_lo, stack_hi)` (layout.py; `fun-regions-incomplete` counts calls where a bound was not read). Corpus: `sfrows:fun_rows/0` (local closures with 0, 1 and 3 captures) and every closure `sfrows` builds elsewhere |
| C17 | `R-RT-ApplyFun`, `RowSem.applyFun`. At the call of `beamrt_apply_fun_thunk(ctx, Fun, Arity)` the probe classifies `Fun`: **local closure of that arity** (`arity + nfree ≤ 16`, the row's x-register bound): the return is the descriptor's code word, `x0..x(arity-1)` are unchanged, `x(arity)..` hold the captures in cell order, the heap top and the collection count are unchanged (the success path does not allocate) the descriptor is apart as in C16 and carries the image's row (`C17 funIndexAt image`, as in C16); **wrong arity**: return `0`, `excClass` the error class (`rows.json` `consts.excError`, from `abiReal.excClassOf`), `excReason` is `{badarity, {Fun, Args}}` with `Args` the list of `x0..x(arity-1)` and `Fun` the applied closure (read as a cell: same descriptor, same captures); **not a fun**: return `0`, class error, `{badfun, Fun}`; **an `HDR_FUN` without a `FullRepr`** (descriptor unreadable, or `code = 0`, a remote descriptor the ETF decoder interned): counted as `c17-fun-no-repr-row-not-covered`, not checked; **exported fun** (`HDR_EXPORT`): counted as `c17-export-row-not-covered`, not checked (`RowSem.applyFun`'s `.fn _ _` case is `False`: no behaviour until G7's row). Corpus: `sfrows:fun_rows/0` (arity 0, 1, 2 calls, a badarity, a badfun, an exported fun). `test_fun_check.py` (run by `run.sh` before the probe, no gdb) feeds C16 / C17 recorded events (`fun-fixture.jsonl`) and altered copies of them: every alteration must turn its clause red |
| C18 | `RT-COLLECT-CONTRACT` (I), `RtWritable` (`Sim/MachToIsa/RtCollect.lean`; the x86-64 measurement for `TCB_UNTESTED` `RT-COLLECT-DIFF`). At every call of a collecting row (`rows.json` `collects`, `rt.GcAlloc` included; not the Spec rows, whose resume may land on another SP) the probe copies the process stack from the call's SP (entry `rsp` + 8) up to `Process.stack_hi` (`layout.py`; at most `PROBE_C18_MAX` bytes, default 1 MiB, `c18-truncated` counts a shorter copy) and lists the `machRoots` slots: each frame's StackMap `StackSlot` roots on that frame's SP (the call's SP, then each caller's SP + frame + 8, walked with `PROBE_SM` until the return address leaves compiled code) and the save slots of caller CSR roots a younger frame saved (`frameLoc`, as C10; this walk too counts in `c18-chain-incomplete` when it stops early). The upper bound `Process.stack_hi` stands for the model's `stackTop`: a trusted reading. At the return (same `ctx`, same SP) it reads the same bytes again: a changed 8-byte word at any other address is red. Writes below the call's SP (the pushed return address, `beamrt_t2_suspend`'s switch frame) are `RtWritable`'s first disjunct and not compared; the `ctx` words are C5; memory outside the process stack and `ctx` is unconstrained. With C1 (RSP back), C2 / C3 (`ctx` and the non-root CSRs kept, `rtKept`) it compares a real thunk's effect with every clause of (I) on x86-64, on the probe's corpus only: a measurement, not a proof. `c18-undecided` counts a call with no layout, no stack map, an unreadable stack or a return on another SP; `c18-chain-incomplete` a walk that stopped before the boot frame, with its reason (`deeper than PROBE_C18_DEPTH frames`, default 4,096, or an unreadable return address): roots of the frames above may be missing from the allowed set, so a red there may be a missing root rather than a stray write; the words compared are the same. Negative control on a real run: the workflow_dispatch input `c18_drop_root` (`MACHEV_PROBE_C18_DROP_ROOT=1`) leaves the first root slot each call writes out of the allowed set, and the run must report C18 red. `test_c18_check.py` (run by `run.sh`) is the checker's negative control; a run that compares no call at all is the probe not running (`run.sh` status 2, red), never an empty green. The summary line gives the calls and words where root slots were written. (II) (`Relocated` beyond immediates, the scheduler state) is out of its reach |
| C20 | `R-RT-SEPARATED` (`RowSat`'s `Separated` and `OffInMem` for the blocks; `TCB_UNTESTED` `U-RT-SEPARATED`): at every probed call's return, the young words `[young start, heap_limit)`, the old block, the stack reservation `[Process.stack_lo, stack_hi)` and the `ctx` words are pairwise apart, and the old block's first and last words are readable (layout.py; without it the return counts undecided). Not checked: `BinsInMem` / `BinsSeparated` (the refc binaries a call leaves reachable) |
| C21 | `R-GC-1` (`TCB_UNTESTED` `U-RT-GC`, with C10 for `R-GC-CSR`): at every collecting call the probe walks the frame chain with the StackMap as the collector does (`walk_frame_views`: the row at each frame's return address, then that frame's return address) and records every `StackSlot` root (tagged term) of every frame, and every CSR root held in its register across the call (a `PhysReg` root of some frame that no younger frame saved, the current frame's own included); after the call each must stand for the same term (fingerprint, as C10), and when a collection of this process ran, no such word may still point into the block it evacuated (a stale root: the collector read a wrong row, skipped a frame or did not update the register). `RawHeapPtr` / `BinaryMatchBase` slots are counted, not compared. The run also counts `ROWPRE-NONDEGENERATE` witnesses (META-RT, #1873): `applyMfa` calls whose state meets the row's precondition (the packed key unpacks to atoms of the image, arity ≤ `xRegs`, an admitted builtin, `x0..x(n-1)` FullRepr) and that returned through `beamc_xret` |
| ETF | `RT-MODULE-INFO-ETF` (META-RT, #1732; `TCB_UNTESTED` `U-MODULE-INFO-ETF`): `etf_attr.py` rewrites `sfrows.beam`'s `Attr` chunk to one attribute, `{sf_etf_tags, V}`, whose ETF holds every tag of the certified build's reflection-ETF allowlist (`reflection_etf.rs` `tag_step`, read from the source; small / large integers and bignums, new float, the four atom encodings, nil, string, proper and improper lists, small and large tuples, binaries, bit binaries with 1, 3 and 7 bits in the last byte). `sfrows:etf_tags/0` reads it with `erlang:get_module_info(?MODULE, attributes)` (C9 on the call) and prints it; `run.sh` compares the line with OTP's for the same `.beam` (exit 4 on a difference). An allowlisted tag beamc's own BEAM decoder refuses (`beam/etf.rs` `=> Err(`: 99, the legacy textual FLOAT_EXT) never reaches the runtime: `run.sh` builds a copy whose `Attr` holds it and requires beamc to refuse it (`beam_etf`) |

**rt-rows report** (`rt-rows.tsv`, `check.py --rt-rows`): per MFA reached through a result row's builtin branch, what §6 needs to fill or check a row of `RT_ENTRIES`. The MFA is named through the executable's atom table (`applyMfa`, `--atoms`) or `direct_bif.rs` (`bifDirect`). Columns:
- calls, returned or raised;
- `collected`: GC count, collection hits or young block changed during the call (`collects`);
- `switched`, `mbox_changed`, `pending_exit_set`;
- `signals(calls/hits)`: on the calling thread during the call, breakpoint hits of every `beamrt::scheduler::send*` function and of `SignalQueue::push`, wherever these have a symbol of their own (the list is printed in `check.txt`). This is a lower bound. `calls` counts the calls with at least one hit; `hits` counts nested functions once each. A call the process was switched out of is `unmeasured`;
- `self_changed`: `dict_len`, `monitors_len`, `trap_exit`, `name`;
- `world_changed`: dynamic atom count, pterm `RETIRED_GEN`, ETS `NEXT_TID`; global addresses come from `nm` of the probed executable (`globals.json`);
- `ctx_fields_written`: the `ProcessCtx` fields whose word changed, by `rows.json` name (`ctx_writes`);
- `c9_args_not_fullrepr`: argument nodes no `FullRepr` constructor covers, decoded at the entry for the MFA's arity.

The report decides nothing by itself: the expected values are `RT_ENTRIES`' rows, and the per-MFA admission is the admitting PR's to read against it.

Not checked yet: the `restart` resume, the heap / mailbox / dictionary parts of `Relocated`,
`FullRepr` of the values a collection relocates (C9 checks the results only), AArch64 (C18's AArch64 half of `RT-COLLECT-DIFF` included). C9 checks
the kinds of a result's nodes, not the bytes of its binaries or that a term is acyclic; a result
larger than `PROBE_DECODE_LIMIT` nodes (20,000) is counted as undecided, not passed. An immediate-tagged word that names no atom (an out-of-range atom
index) represents no value, so C8 would report it although the model does not constrain it; none
has been seen.

`run.sh` builds `sfrows.erl` (a corpus that reaches all seven rows; for C9 results with a binary inside a cell: `module_info/0`, `erlang:get_module_info/1`; for C10 `csr_caller` / `csr_callee`: caller terms live across a callee that collects) and runs the probe and the
checker. CI runs it in report mode (`.github/workflows/machev-probe.yml`): failing clauses become a warning annotation and the job stays green (exit 3), except a gate failure (exit 4: an admitted builtin fails C11, C15 red), which stays red; `MACHEV_PROBE_STRICT=1` makes them fail it (for when it becomes a gate). The probe not running (gdb missing, a breakpoint not found, no event recorded, a clause left undecided such as `funidx-undecided`, or `gcrun.sh` comparing no case / seeing no collection) is any other non-zero status and turns the run red: the job has no `continue-on-error`.

Found so far: on main `5dfc4b21`, C8 fails on `applyMfaPacked` (the builtin branch's result in x0,
RELOCATED-WRITTEN-ROOTS P0#2) and on the raised branch of the collecting BIF rows (`excReason`,
P0#3); with the fix's rows (`machRootsMinusWrites`, `liveX = 0`) every clause holds on hello and
on `sfrows`.

C9 on main `65718c54` (`FullRepr` = `legacy`, `binary`, `subBinary`): fails twice on
`applyMfaPacked`, `module_info/0` and `erlang:apply(erlang, get_module_info, [M])`: the result list
holds `{md5, <<...>>}`, a heap binary inside a cell, which no `FullRepr` derivation covers
(FULLREPR-NESTED-BIN). With `FullRepr`'s own `cons` / `tuple` constructors (#1583, on main from
`044ba22a`; `rows.json` carries them) the same events pass.

C10 on main (`run.sh`, sfrows): 492 caller CSR roots in a younger frame's save slot at collecting calls, 84 moved (all at `rt.GcAlloc`), 39 kept outside the evacuated block, 0 red; 43 restores, 0 red. hello82: 562 roots, 228 moved (34 weak), 76 kept, 0 red; 1806 restores, 0 red. Negative control (a local beamrt patch, not committed, making `scan_stack_roots` skip `PhysReg` roots held in a save slot): C10 reports the stale root at the first collection, and the program's own comparison fails (`csr_mismatch`).

C11 on main `d0c0dfa9` (`run.sh`, sfrows): red 16 times on `thunk.bifDirect`, all `erlang:length/1` on the 3,000,000-element list of `csr_caller`. The process's context-switch count goes up by one during the call: `length/1` yields part-way, as OTP's does, so `CallBifDirect`'s `suspends: false` does not hold for it. The 29 other bifDirect and 9 applyMfa builtin calls hold. On hello88 (the 88-module boot), C11 is red on `erlang:process_info/2` (17 of 57 calls), `is_process_alive/1` and `erts_internal:scheduler_wall_time/1`, all requests to another process that wait for its reply. No admitted builtin is red. With the combined test (P1 12-16) none of these is red: `length/1`, `process_info/2` and the others are not admitted, have no row and count as suspending; replayed on the hello88 events of 12-14 (`h88-rt1`), the 19 C11 failures of the old test become `c11-suspends-allowed` and no admitted builtin switches.

C12 on hello88 (main `d0c0dfa9`): 12 exits, all set in `fetch_signals` (11 from `Scheduler::run_loop`, 1 from `recv_wait_body`), none elsewhere. One process is not compiled (a native Rust `Proc`). The prototype run recorded the last runtime entries: of the 11 compiled processes killed, every one was blocked in `beamrt_recv_wait`, none at the yield thunk. Once `RT_ENTRIES` lands, (b) holds only when RecvWait is a `suspends: true` row.

## x-entry check (`xrun.sh`)

`ExportBoot.entered` (`proofs/BeamcProofs/Top/Boot.lean`) and G1 (`BootEnteredCore`,
`BootEnteredX86`, `proofs/BeamcProofs/Sim/MachToIsa/BootEntered.lean`) say what state beamrt
enters an exported function with. `xprobe.py` (gdb) stops at `beamrt_call_xentry`, records the
`ctx` it was given, the entry and the caller (`apply_entry`, `boot_entry` or `stdio::user_entry`),
then stops again at the entry's first instruction and records the registers, the `ProcessCtx`
words and the mapping that holds SP (`/proc/<pid>/maps`); the `ProcessCtx` offsets and the stack
guard are read from `rows.json`. `xcheck.py` counts the entries per caller and reports every
decidable clause that failed; no entry, an expected caller with no entry (`--expect`) or a probe
error fails it outright (exit 1), not as a clause:

| clause | checked as |
|---|---|
| `entered_pc`, `entered_ret` | pc = the entry; the return word is inside `beamrt_call_xentry` |
| `ctx` | r15 = the `ctx` passed to `beamrt_call_xentry` |
| heap register, `hpAlign` | r13 = `ctx.heap_top`, 8-aligned |
| `align` | `rsp + 8 ≡ 0 (mod 16)` |
| `lo`, `spLo`, `spHi`, `limitLo` | against the process's reservation `[stackLo, stackTop)` = `[stack_lo + CTX_X_EXTRA_COUNT·8, stack_hi)`, read from the `Process` (`stack_exact`); without a layout, against the mapping that holds SP |
| `noExit` | the `Process`'s `pending_exit` discriminant is `NO_PENDING_EXIT` (0) at the entry |
| `limitHi` | `ctx.stack_limit ≤ rsp` |
| `noWrap` | `heap_limit + 8·2^24 < 2^64` |
| `sep` (young heap) | `[heap_top, heap_limit)` apart from the stack (reservation, or mapping without a layout) and from `ProcessCtx` |
| `entered_args`, `args` (shape) | arity (from the symbol table; a name with several arities is unresolved and listed) ≤ `maxEntryArgs` = 255; `x0..x(n-1)` are words whose primary tag is not 00 |
| `youngHp`, `sep` (young block) | the young block's start (`Process.heap.young`, layout) ≤ r13; `[young start, heap_limit)` apart from the stack reservation and `ProcessCtx` |
| `args`, `entered_valid`, `fresh`, `offMem`, `literalsMem`, `offSep`, `binsMem`, `binsSep` | the term graph of `x0..x(n-1)` walked from memory (`heap_walk`: an object is `[header][arity words]`, its term children the payload words `boxed_child_words` names, `heap.rs:2458-2470`; a cons is two words; at most `XPROBE_WALK_LIMIT` objects, else undecided). The ghost heaps are instantiated by memory: an object inside `[young start, heap_limit)` is young and must end at or below `heap_top` (`fresh`); every other object is `proc.off` or, in a file-backed mapping of the executable, the constant area, read from memory (`offMem` / `literalsMem`) and apart from the young words, the stack and `ProcessCtx` (`offSep`); a refc binary's `RcBinary` (40 bytes, `data` at +32) and its payload are readable and apart (`binsMem` / `binsSep`); a header word as a term (`args`), a match context or a closure whose descriptor is not a linked lambda of its capture count (`entered_valid`, `ValidEntryValue`) fails. A closure among the arguments must carry the image's local fun row for its (x-entry, `num_free`) (`funtab-extract.py` on `otpboot.exe`, as C16's index clause); on an image whose export table Lean's `localFunRows` does not read (packed or compact reflection) the closures are counted, not decided. The entry's arity is the one in its raw symbol `beamx__<mod>__<fun>__<N>` (nm) |
| `world`, `mailbox` | the `Process` id at the entry equals the one at `beamrt_call_xentry` (the process entered is the one booted); `Process.mbox` is empty, so `mailbox` is `ArgsRepr [] []` (a non-empty mailbox is reported undecided, not checked) |

The `Process` fields come from `layout.py` on the same program linked against the runtime built
with debug info (`otpboot-dw.exe`, `xlayout.json`); `xcheck.py --expect-layout` fails the probe
if any entry was checked without them. The clauses it cannot decide are rows of
`proofs/scoreboard/TCB_UNTESTED.jsonl` (`U-LOAD-*`).
`xrun.sh` builds OTP's boot (erts, kernel, stdlib and `xhello.erl`, entry `init:boot/1`,
`start.boot`): `boot_entry` reaches the on-load functions and `init:boot/1`, `apply_entry` every
spawn. CI runs it after `run.sh`, in the same report mode.
Then it builds `xuser.erl` without OTP's boot (entry `xuser:main/0`): its group leader is beamrt's
native I/O server, and a `{put_chars, unicode, xuser, chars, Args}` request makes the server enter
`xuser:chars/1` through `beamrt_call_xentry` from `stdio::user_entry`; `xcheck.py --expect user_entry`
checks that entry with the same clauses (`U-LOAD-USER-ENTRY`).

**Literal data** (`linkdata.py`, on the same `otpboot.exe`; it closed `LINK-DATA-PROBE`, and it measures
B3's `LIT-AREA-LOADED`). `xrun.sh` links the image with `ld-map.sh` as `cc` first on `PATH`
(beamc's own linker choice and arguments, passed through unchanged, plus `-Wl,-Map` and a copy of
beamc's object as linked) and has the driver write the literal areas as the checker's `lits::decode` reads them
(`BEAMC_DUMP_LITERAL_AREAS`, at the compiled image before the entry glue). Under gdb, stopped at the
first `beamrt_call_xentry` (the runtime has started):
- **LINK-DATA** (`TCB-LINK-DATA`, `NativeModel.LinkData`): every `beamc_lit_<n>` of the object is at
  the map's address of its input section (`.rodata`, or `.bss.beamc_literals`) plus its `st_value`
  plus the load bias; the object's `.rodata` bytes are at that address, every 8-byte word no
  relocation covers. Red when either section has no literal symbol (nothing measured,
  LINK-DATA-NONDEGENERATE).
- **LIT-AREA-LOADED**: the words at `&beamc_pure_literals + 8i` are `ro[i]`, and at
  `&beamc_literal_storage + 8i` `storage[i]`: an immediate as it is, a reference as its place's
  address (`readonly`: the read-only area, else storage) plus its offset (tag included).
`otpboot.exe` is a production build: a certified build links no extra linker input and accepts no
`BEAMC_` variable, and its literals are refused today (`SCOPE_REJECT` cert-69). The literal areas'
layout and the runtime's initialisation of them are the same in both builds; the linker is lld in
both when `ld.lld` is on `PATH` (the certified build runs the baked `ld.lld` through clang).

**On the certified image** (`twin.sh`, `twin_gate.py`; for `LINK-DATA-PROBE` and
`LIT-AREA-LOADED-CERT` on hello88, lead's rulings 12-18 14:02 / 22:38). The certified driver is
not loosened (no symbols, map, object or dump from it). `twin.sh` builds beamc twice from the same
tree with the same baked runtime and clang: `beamc-cert` with the real `ld.lld`, `beamc-twin` with a
wrapper baked as its `ld.lld` that execs the same `ld.lld` twice: the **twin image** with the
certified link's own arguments plus `-Map` (the probe runs this image), and a **symbol file** with
the same arguments minus `--strip-all` (gdb's symbol lookup only, never run); it keeps the object
the link read (`program.o`). `twin_gate.py` must pass, else nothing is measured (exit 1):
- the twin image's `PT_LOAD` headers (`p_vaddr`, `p_memsz`, `p_filesz`, `p_flags`, `p_align`) and
  bytes are the certified image's;
- the symbol file's loaded bytes differ from the certified image's only in `e_shoff`, `e_shnum`,
  `e_shstrndx` (the section header table grows with `.symtab` / `.strtab`, and segment 0 maps the
  file header) and in the build-id descriptor (`ld.lld` hashes the whole file);
- every `beamc_lit_<n>`, `beamc_pure_literals` and `beamc_literal_storage` of the symbol file is at
  one address inside a segment the twin and the certified image share.
The literal areas come from `program.o` through the checker's own decoder (`beamc-bench`
`obj-lit-areas`: it rebuilds `.rodata`, `.data.rel.ro`, its relocations, the literal BSS size and
the symbols from the ELF object, and calls `encode::verify::literal_areas`; a header relocation naming
no symbol is an error). Before it is trusted, `twin.sh` checks it on a production build of
`twinlit.erl` (small enough that its literal stream stays unpacked): the areas decoded from the
linked object must equal the driver's own `BEAMC_DUMP_LITERAL_AREAS`, both areas non-empty. `linkdata.py --symfile`
then runs the twin image. `twin.sh` exits 4 (unreached, the rows stay open) only when the certified
build refuses the program, the gate counts no literal symbol, or a decoded area is empty; any other
failure after that is an error (exit 2).
Readings at `7980bb31` (12-18): the gate passes on `f0` (4 segments; no literal symbol, so
unreached); hello88 is refused by the certified build (`ssa_lift`: `application:load1/2`
`call_ext`), so both rows wait for the +87 chain.

## Nested-binary collection check (`gcrun.sh`)

`Relocated` (RT-COLLECT-CONTRACT (II)) says every root represents the same value after a
collection; with `FullRepr`'s cons / tuple cells holding any representation, that includes
binaries at any depth. `sfgc.erl` keeps conses, tuples and maps holding heap binaries, ProcBins,
sub-binaries of both and non-byte bitstrings live across collections (`erlang:garbage_collect/0`
and allocation pressure, twice, meant to take them into the old generation; not checked), and prints for each case
whether its rendering (`fp/1`: bit sizes and bytes, no addresses) and its external term format
are the same as before. `gcrun.sh` requires every case unchanged, the printed lines equal to
OTP's, sfgc.exe exiting normally (a crash or a signal is a failure, with its status), and at
least one collection after the values were taken (`gccount.py` counts `beamrt::gc::collect` from
the first `erlang:garbage_collect/0` request on; otherwise the case proves nothing). Same report
mode as `run.sh`; it writes `gccheck.txt` itself, and exits non-zero (not 3) when erlc, beamc or
the gdb probe fails.
This checks the value the roots represent, not the heap words: a collector that copied a binary
child to a wrong but equal-looking place would pass.

## Trusted assertions and their probes (`hv_probe.py`)

`hv_probe.py` lists, mechanically, what a real run of hello88 could falsify: the fields of
`NativeModel.LoadsImage` (Top/General.lean), the top-level conjuncts of every `RowSem.holds` branch and
of `RowSat` (Sim/MachEv.lean), and the rows of `proofs/scoreboard/TCB.jsonl`. Each gets a verdict
pinned to its text: `probe:<clauses>` (a probe decides it on hello88), `hv:<id>` (decided false, a
HELLO_VACUOUS row), `untested:<id>` (no probe; a TCB_UNTESTED row registers it, so hello-vacuous counts
it), `untested` (no probe and no row: hello-vacuous should count it and does not yet) or `model`
(the model's own bookkeeping, nothing a run could falsify). `--check` fails on an assertion without a
verdict (new, or its text changed) and on a verdict citing an id that does not exist; `--tsv` writes
the table. Conjuncts are split by Lean's precedence: a top-level `→` / `↔` / `∨` keeps the whole
statement one assertion, and a conjunct starting with `if` / `match` / `∀` / `∃` / `fun` / `let` runs to
the end. On #1693's tree: 60 assertions, probe 20, hv 10, untested 25 (each under its TCB_UNTESTED
row; U-N-CLOSED and U-RT-SEPARATED added here), model 5.
