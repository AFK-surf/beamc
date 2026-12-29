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
through `apply_mfa_packed` returns and satisfies `ThunkReturnAllX86`; since #1501 `dcc4372b` / `f20d4898` its BIF returns `ok` over the argument in `x_regs[0]` (`live_returns`) and raises `error:badarg` over an earlier exception (`live_raises`), so the written-x0 and written-exc paths and `CurRootsInStack` are exercised; `loadsImage_live` (`79748e05d`) is the joint `LoadsImageX86` witness, its yield thunk suspending and resuming (`live_yield`); the Raise, grow and bifDirect rows return in `ThunkReturnAll.ret_thunk`'s model, on the CUT object in `R10/CutObjectReturns.lean`; SF's machev-probe covers Raise and grow on real runs (2 raise / 9 grow, all pass); what is left: `ABI-ROWS-NONDEGENERATE`). beamrt references are `crates/beamrt/src` @ main
`41dbf77e`. Columns: **before** = on `475a9193` (without the written-fields roots); **after** = on `1e748a1d`.

Since the runtime-row family R1 (K2, P1's design v2.1), `abiTable` reads every row from the
runtime-entry table (`rowOf ∘ entryOf`, `Sim/MachEv.lean`). Each entry carries its kind, footprint
mask and machine fields (`collects`, `ctxWrites`, `suspends`, `mayExit`). `abiTable_row_v0`
(`Sim/RtTableCheck.lean`) shows every row equals the hand-written row it replaced, so the cells
below are unchanged. A new row is a new table entry plus its cells here.

Scope clauses used below (not gaps of a row, recorded once):
* **S1 arrivals** — since F2 step 4 the concrete `signals` is `Runtime.Fetches` (R-RT-FETCH:
  zero or more `Runtime.fetch` requests, each kept message on its lane, the first exit); the receive
  rows fetch inside their `holds`, and RowSat's `mbox.ctl` clause moves the mailbox's bookkeeping
  only by those arrivals. Until F2 step 5 every cell was checked under `F0-ONE-PROCESS` (nothing
  arrives), which left three `RowSat` clauses vacuous. Step 5 replaced that premise by
  `LoadsImage.arrivals` (then `NO-EXIT-SIGNAL` + `FETCH-LOCAL`; since #1947 only `FETCH-LOCAL`, exits handled by the per-row exit clause), so
  messages may arrive in a row and the three clauses carry the proof. **Re-audit with messages
  arriving (Front C, 12-15, beamrt @ `ecfa93b0`'s tree):**
  * **Where beamrt fetches on the five F0 rows.** Only at Yield's resume: `prepare_slice`
    (`scheduler.rs:2319`) calls `fetch_signals` when the scheduler resumes the process, after the
    suspend (and its `collect_at_suspend`, `gc.rs:1398`) and before compiled code runs again. No
    other F0 row path calls `fetch_signals` (the 57 call sites, `grep -rn fetch_signals
    crates/beamrt/src`): not `raise_impl` (`exports.rs:1049`), `grow_stack_impl` (`:952`),
    `call_direct` / `dispatch_direct` (`bif_fast.rs:157-215`), `resolve_mfa_impl` (`exports.rs:1534`),
    `run_bif_xregs` (`:1451`), `bif::call`, `collect_at_call` (`gc.rs:1352`), nor the five admitted
    BIF bodies (`b_display` writes stdout directly, `bif.rs:2996`; `b_halt`, `b_load_nif`,
    `b_get_module_info`, `bif.rs:2951-3330`; the Fable seat read the same bodies). The boot entry
    fetches once (`call_xentry`, `exports.rs:1021`), which `BootOk.ahead` carries.
    **Since the eighth builtin batch (12-25)** the scheduler also fetches while one of the builtins that yield
    part-way (`Admitted.suspends`: `++/2`, `lists:member/2`, `lists:reverse/2`, `lists:keyfind/3`, `length/1`,
    `integer_to_list/1`; since the ninth batch, 12-26, also `--/2`, `bsl/2`, `bsr/2`, `div/2`, `maps:merge/2`,
    `lists:keymember/3`, `binary_to_list/1`, `list_to_binary/1`; since the twelfth, also `rem/2`, `iolist_to_binary/1`,
    `integer_to_list/2`, `maps:keys/1`, `maps:from_list/1`, `lists:keysearch/3`) is switched out in a bifDirect / applyMfaPacked call: `prepare_slice` again, once before each
    turn; the builtin's own code fetches nothing.
  * **Clause 1, arrivals come after the row's own effect** (`signals runtime w₁ …`,
    `MachEv.lean:929`). On Yield the fetch is after the suspend's effect, as the clause orders it;
    on Raise, GrowStack, bifDirect and applyMfaPacked there are zero fetches (`Fetches.done`), so
    the order is moot; so it is for a builtin that yields part-way, which changes nothing in the world
    (`footprint = 0`) and whose answer depends on its arguments alone: its fetches count as made after it. No row needs FETCH-LOCAL to reorder a fetch around its BIF, so FETCH-LOCAL
    states only the answer (`Runtime.FetchLocal`), not the worlds after.
  * **Clause 2, old words stay a prefix, new ones follow in arrival order** (`Rows.Arrived`). On
    Yield, `handle_signal` (`scheduler.rs:3892`) appends each kept message to the mailbox in drain
    order (`enqueue_msg` → `mbox.push`, `process.rs:1038`, on its lane; an `InlineMsg` is materialized on the process heap or in a fragment, a
    `MsgBatch` attaches its fragment), never reorders or drops an existing one (messages are dropped
    only while an exit is pending, excluded by `NO-EXIT-SIGNAL`). Old words were relocated by the
    suspend's collection before the fetch; a later collection in the same resume (a system task
    `Collect` a `garbage_collect/1,2` request queued, run at `scheduler.rs:2336`; a literal sweep,
    asked for when a `persistent_term` value the process has borrowed is replaced or erased) moves old and new words alike, which Yield (`collects`) allows.
    The fetch's process requests (`process_request.rs`: `process_info`, `group_leader`,
    `suspend_process` / `resume_process`, `garbage_collect`, `is_process_alive`) read this process
    or change fields outside the ctx, stack and heap words (world), except the collection above.
  * **Clause 3, a non-collecting row keeps every representation with messages arriving.** Raise and
    GrowStack fetch nothing, so nothing arrives in them; their `ReprKept` cells below are unchanged.
  * **Result:** every cell below stays as it was; the three clauses are faithful on the five F0
    rows with messages arriving. Not checked here: the exit half (an exit arriving, S2 / ENV-END),
    and the Send / receive rows (not on a certified path yet).
* **S2 ending paths** — a path that ends the process or the instance is not a `RowSat` successor;
  which end it is depends on the path (checked per cell, 12-14 00:40 correction):
  * a pending exit already set at the call acted on: `MachEv.Killed` (ENV-END; was `Ends.exited`; `mayExit`, needs
    `pendingExit = some r` *at the call site*);
  * the instance ends (`halt`, OOM, panic): `MachEv.Halts` (`mayExhaust`), `failStopAt` on the target;
  * an exit the runtime decides *during* the call is neither: the only one on a modelled row is
    `grow`'s `system_limit`, which is `MachEv.StackExit` ("Not an `Ends`, not a `Halts`",
    `Sim/MachEv.lean:1155-1168`); see the `grow` row.

| row | outcome / beamrt path | before | after | basis (file:line) | if no: fix |
|---|---|---|---|---|---|
| `rt Yield` — osBody(collects, mayExit, writes `[]`, liveX 0), `.yield` | resumed after a reduction yield (`beamrt_yield` → BLOCK → scheduler → resume at pc+1) | yes (S1) | yes (S1) | `exports.rs:881-893`; GC at suspend `gc.rs:1398` (`collect_at_suspend`, stack maps + `exc_reason`/`exc_trace` `gc.rs:1917`); `RowSem.yield` | — |
| | GC during the suspend | yes | yes | roots = stack map + exc (Yield does not write exc, so they stay roots and the collector moves them: `Relocated` holds); x regs are not roots (liveX 0; x0..: written) | — |
| | killed / exit signal while suspended | S1 / S2 | S1 / S2 | `beamrt_yield` checks `pending_exit` → `exit_helper` (`exports.rs:884`): `MachEv.Killed` (ENV-END) when the exit was pending at the call; one arriving during the call is excluded by S1 and needs an exit-by-signal end with F2 (not `Halts`) | F2 for arrival |
| `rt Raise` — osBody(no collect, writes exc*), `.raise` | records `(class, reason)`, trace NIL, returns NON_VALUE | yes | yes | `exports.rs:1049-1057` (`raise_impl`, `record_exception` `:58-76`); no allocation (`raw_trace` is a Rust `Vec`) → `ReprKept`, `youngLo` kept | — |
| | class 0 (keep pending) | yes | yes | `exports.rs:1051-1054`; `RowSem.raise` class-0 branch | — |
| `thunk bifDirect` — osBody(collects, mayExit, writes exc*, liveX 0), `.bifDirect` | returned `v` | yes | yes | result in `retReg`; GC `collect_at_call` relocates stack roots and exc (`gc.rs:1352`); exc not written on success | — |
| | raised `e` with a **stale** exception in `exc_reason`/`exc_trace` (any earlier caught exception: catch clears only `exc_class`, `prim.rs:1584-1607`) | **no (P0#3)** | yes | `record_exception` overwrites reason/trace (`exports.rs:58-76`), `attach_bif_stacktrace` may rewrite trace (`:1240-1323`); before: `machRoots` always held exc (`MachEv.lean` `machRoots`), `Relocated` demanded the old values | fixed: exc ∈ `row.ctxWrites` ⇒ not a root of this row; `ExcOf` pins the new values |
| | raised `e`, no stale exception | yes | yes | old exc words NIL (immediates) | — |
| | BIF that yields part-way (`EXC_TRAP`, `Y_YIELD`) and whose answer depends on its arguments alone | **no** (no branch) | yes (S1) | one `bifStep`, `signals` = the scheduler's fetches meanwhile; no collection until it has answered (`gc.rs` `mapped_stack`, `collect_at_suspend`), then `collects`; the switch frame is below the caller's SP (`bif_fast.rs` `suspend_direct`) | admitted since the eighth batch, with `suspends: true` and `footprint: 0` (`rt_entries_invariants`); an exit fetched meanwhile: S2 |
| | any other trapping BIF (`EXC_TRAP` / `EXC_WAIT` / `EXC_HIBERNATE`: thunk loops) | **no** (no branch) | **no** | `exports.rs:1196-1222` (`bif_failure_with`) | out of the admitted BIF set. Runtime gate fail-stops others |
| | exit while in the BIF | S2 | S2 | `mayExit` | — |
| | `erlang:load_nif/2` (N-CLOSED batch), built-in library bound: `ok`, or `{error, {reload, _}}` on a second load | — | yes (S1) | `b_load_nif` `bif.rs:2951-2970` returns both as values (`Ok(..)`), `nif.rs:735/753` `Reload`; installs into the NIF table (`Runtime.nifLoaded`, world), no signal. Its other effects (`nif.rs:754-837`): the library's built-in `load` callback (inside beamrt, N-CLOSED), the resource-type table, `NIF_GEN += 1`, the cleared call cache: beamrt-internal state compiled code observes only through `nifLoaded` and the `NifStart` lookup, so no further world component. Every installed function is a `gated_nif` stub in a certified image (no NIF function admitted yet) | — |
| | `erlang:load_nif/2`, library not built in / function not admitted | — | S2 | certified gate `nif::load_certified` / `gated_nif` + `check_gated` → `fatal::gated` `_exit(78)` (#1594 E3): a `Halts` end, not a `RowSat` successor | — |
| `thunk applyMfaPacked` — osBody(collects, mayExit, writes exc*, liveX = the packed arity [#1949; was 0, K2]), `.applyMfa` | builtin returned `v` (`x0 := v`, `retReg := xret`) | **no (P0#2)** while liveX = arity and the ctx x registers were roots | yes | `exports.rs:1404-1453` (`run_bif_xregs`, `x_regs[0] = result` `:1427`). Fixed first by K2's `liveX := 0` and V2's filter (xReg ∈ `osBodyWrites`, `machRoots` drops the fields a row writes). #1949 sets `liveX` back to the packed arity (the runtime's `live_x` at `collect_at_call`), and P0#2 does not come back: every ctx x register is in the row's written fields (`osBodyWrites`), so `machRoots` excludes `x0..x15` whatever `liveX` is; `liveX` now only makes the buffer words past `x15`, `x_extra[0..arity-16)`, roots (`Relocated`'s buffer conjunct, under `XExtraSep`). x0's new value is pinned by `FullRepr` of `v`, not by `Relocated` | fixed (V2's filter is the rule that keeps it closed; K2's `liveX := 0` superseded by #1949) |
| | builtin raised `e` (stale exception present) | **no (P0#3)** | yes | as bifDirect raised; `retReg := 0`, `ExcOf` | fixed |
| | `erlang:nif_error/1` (NIF-ERROR batch): always the raised branch, `error:Reason` | — | yes | `b_nif_error` `bif.rs:2985-2987` (`Err(Exc::error(a[0]))`, `Reason` by reference); the failure branch `exports.rs:1238-1242` → `attach_bif_stacktrace` (`:1295-1375`) allocates the BIF frame (fixed size, none at `backtrace_depth` 0, `:1340`) and sets `exc_trace` to that frame's tuple (`:1373`), not NIL as `Raise` does: both reach the model only through `abi.traceRepr`; `retReg := 0`, `ExcOf` (`Sim/MachEv.lean:867-875`). Never the returned branch | — |
| | export `entry` (`retReg := entry`, args kept) | yes | yes | `RowSem.applyMfa` export branch keeps `x_i`, `i < arity`; `collect_at_call(p, arity)` relocates them (`gc.rs:1352`, `exports.rs:1507`) | — |
| | no export, not a builtin (`error:undef`) (ROW-APPLY-UNDEF) | yes | yes | `undef` (`exports.rs:1405`): `error:undef`, `retReg := 0`, no event, world unchanged; `RowSem.applyMfa` `exportOf = none` branch (`ExcOf … error undef`), for a name that is not BIF first (`Prog.bifFirst`), and for both sources (packed and `.terms`) an arity `≥ xMax` (`CTX_X_MAX_ARGS`, `exports.rs:1624-1625`; a certified packed call's arity is at most `xRegs`, below it by `TailMfaRowOk.xlt` (16 < 256, `decide` on `abiReal`)); the pushed trace frame is not modelled (`Abi.traceRepr`) | closed (R2c-a, #1773) |
| | an installed NIF of the MFA (`nifLoaded = true`), callable (`can_call_nif`) (ROW-APPLY-NIF) | **no** | **no** | `exports.rs:1612`: the runtime calls the NIF first. Reachable in a certified image: the preloaded modules' `on_load/0` functions (ordinary exports `erl_init:start/2` calls, not `-on_load` hooks, so `gate_on_load_hooks` does not stop them) call the admitted `load_nif/2`, which installs beamrt's built-in libraries (`nif.rs` `builtin_library`: `prim_tty`, `erl_tracer`, `prim_file`, `prim_buffer`, `zlib`). Today each of their functions is installed as the `gated_nif` stub (`nif.rs:801-809`: admitted only if `certified::admitted`, i.e. an F0 builtin, all of module `erlang`), so the call ends the instance (`check_gated` → exit 78), a `Halts` end that `THUNK-RETURN` allows; the row's missing behaviour costs nothing until a NIF function is admitted | **OPEN** ROW-APPLY-NIF: owner K2, Draft 12-18 06:00; closes when `RowSem.applyMfa` has a NIF branch (or names the gated stub's `Halts`); must close before the first NIF function is admitted |
| | `erlang:apply/2,3` (APPLY-ERLANG-STUB) | `.terms`: yes; packed: **no** | `.terms`: yes (`ApplyUnwrapRow`, TAIL-APPLY-RUN, CALL-APPLY-RUN); packed: no | `is_apply` unwraps them before any lookup (`exports.rs:1626`), again and again while the result is one of the two; `RowSem.applyMfa .terms` states it by the source's own `FullMachine.unwrapApplyBy` on the arguments, and calls the result (`resolveUnwrapped`: a builtin, an export, a local fun, or the unwrap's own exception) | modelled at `.terms` (owner G7), and the checker admits the two counts. The packed key is never `erlang:apply/2,3` on a certified image (C35) |
| | `xRegs < arity < xMax` (17–255 arguments, from the 17th on in `x_extra`) | yes (#1949) | yes | `RowSem.applyMfa` reads the arguments through `xWord` (`ctx.x_regs[i]` below `xRegs`, `ctx.x_extra[i - 16]` from there; `Process::x`, `process.rs:1132-1149`) up to `abi.xMax` (`CTX_X_MAX_ARGS`, 256); the MFA loop collects with `live_x = arity` (`collect_at_call`), so `x_extra[0..arity-16)` are roots (`liveX` = the packed arity, `Relocated`'s buffer conjunct under `XExtraSep`); the row writes no buffer word (`bufWrites` false: the words past the roots are unchanged) | widens an admitted row (APPLY-ARITY-XREGS closed by #1949); probed by C25 on sfxx (`tools/machev-probe/xxrun.sh`: 17 and 20 arguments, an OTP boot calling an `-on_load` module; hello88 and sfrows make no such call). F0's certified tail MFA calls stay at arity ≤ X bank (CALL-ARITY-BELOW). Consumers: `rowSat_callBack` takes `XExtraSep`; a `RelocFn` user at an `applyMfaPacked` site must show arity ≤ 16 or carry `XExtraSep` (RULES `RELOC-FN`) |
| | `erlang:halt/2` (F0 c8-terminal, the only `halt` BIF in OTP 29; `halt/0,1` are Erlang functions of `erlang`), legal arguments: the instance ends | S2 | S2 | native `b_halt`, `bif.rs:3244-3262`: all three exits (`exit` / `abort` / slogan + `exit(1)`) are `-> !`; a `Halts` end (`failStopAt` / `MachEv.Halts`), not a `RowSat` successor. The row's `returned` branch is an over-approximation for `halt` (the runtime never returns): sound, never taken. (The Wasm `b_halt`, `:3216`, returns and is not certified.) | — |
| | `erlang:halt/2`, illegal argument or option list | yes | yes | `parse_halt_args` (`bif.rs:3153-3213`) raises `badarg`: the `raised` branch (`retReg := 0`, `ExcOf`), as any raising builtin | — |
| | exit while resolving | S2 | S2 | `mayExit` | — |
| `grow` — no collect, writes `stackLimit`/`savedSp`, `.grow` | limit lowered in place | yes | yes | `exports.rs:952-970` (`grow_stack_impl`: O(1), no copy, `asm_ctx.rs:13`), SP unchanged | — |
| `rt GcAlloc` — osBody(collects, mayExit, writes `[]`, liveX 0), `.gcAlloc` | room already there or made by a collection: returns with `heap_top + 8·need ≤ heap_limit` | — (unmodelled) | yes | `exports.rs:895-921` (`gc_alloc_impl`): `live_x = 0`, `x_regs := NIL` before any collection (x regs written, `osBodyWrites`), `gc::collect` driven by the stack maps (`Relocated`), OSBODY writes `heap_top` back and the thunk reloads `r13` / `x26`: `RowSem.gcAlloc` reads `heapReg` | — |
| | pending exit after the collection | — | S2 | `exports.rs:909-911` `exit_helper`: `Ends.exited` when pending at the call (`mayExit`); one set during the collection is excluded by S1 | F2 |
| | collector cannot get its spaces / room still short | — | S2 | `fatal::out_of_memory` / `collection_short` (`exports.rs:912-917`): `Halts` (`mayExhaust`), fail-stop | — |
| | `system_limit` (reservation exhausted) | **no** | **no** | `exports.rs:960-961` → `stack_exhausted` `:976-987`: beamc code (`sched_os_sp` set) gets `pending_exit := system_limit` *inside* the call, then `exit_helper` (process ends, instance continues). Middle: `MachEv.StackExit`, not `Ends` (`Ends.exited` needs the pending exit before the call) and not `Halts`. `THUNK-RETURN` marks it `abi.envEndAt .stackExhausted` at the thunk entry (neither an exit nor a fail-stop), and its grow clause trusts that only where `MachEv.StackExit` holds; its progress stops there (`x86Halt` / `a64Halt`), and the second hop's `MidStop` lists `StackExit`. The row is trusted only from `LimitOk` (`stack_limit ≥ stack_lo + STACK_GUARD`, `Sim/LimitKeep.lean`), below which `grow_stack_impl` would return with the limit under the guard | closed: `GrowStack` is back in the certified runtime callees (`RT_ENTRIES` `admitted = true`), STACK-EXIT / THUNK-RETURN-GROW-GUARD / THUNK-RETURN-GROW-STACKEXIT closed |
| `rt MakeFun` — osBody(collects, mayExit, liveX 0), `.makeFun` (R-RT-MakeFun, Front B) | closure returned | yes | yes | `exports.rs` `make_fun_impl` → `heap::make_fun_from_x` (`HDR_FUN` cell: header `1 + nfree`, `FunEntry` pointer, captures from `x_regs[0..nfree)`); `fun_entry` interns the descriptor from `program::local_fun` (module, `new_index` = FunT index, `Prog.funIndexAt`); result `FullRepr.closure` in `retReg`. Never raises (`mach.rs` `sel_make_fun`) | — |
| | x-entry not a lambda (`funcAt` / `funIndexAt` none) | **no** | **no** | `local_fun` miss: `fun_owner`, index 0; a certified instance ends (`certified::gate_local_fun`) | out of the certified set: `MakeFun` names a lifted lambda (`CoreToFullSsa` `closureEntries`, `MAKE-FUN-LINK`); `ProgOfImage.funIndexAt` binds `Prog.funIndexAt` to the object's lambda table (`Image.funIndexOf`: the linked row's `new_index` at the x-entry, what `program::local_fun` returns), as `ProgOfImage.csrMask` binds the saved CSRs; that `new_index` is the lift's FunT index by `check_linked_indices` (`Finished.LinkedRowsChecked`). The row witness and the remote closure stay on `FUNINDEX-OF-IMAGE` |
| | exit while allocating | S2 | S2 | `mayExit` | — |
| `rt ApplyFun` — osBody(collects, mayExit, writes exc*, bufWrites every word, liveX = `Arity` [#1949]), `.applyFun` (R-RT-ApplyFun, Front B) | local closure, arity matches: x-entry returned, captures in `x_regs[arity..]` | yes | yes | `exports.rs` `resolve_fun_impl` → `resolve_local_fun` (`fe.arity == arity`, `set_x(arity + i, free_i)`, returns `fe.code()`); the success path neither allocates nor collects, so the arguments and captures still represent their values in the view after the call (as `applyMfa`'s export branch; confirmed by the facts audit below). Known gap, to close when `ApplyFun` is admitted: an arity-matching closure whose `fe.code() == 0` (an ETF-decoded lambda with no code in the image) raises `badfun` / `undef` natively (`exports.rs:1873-1885`), but the row's success arm needs `∃ f, funIndexAt f = some index`, so the model has no successor there (unreachable today: `binary_to_term` is not admitted in certified builds, nor `ApplyFun`; B on #1999) | — |
| | wrong arity (`badarity`) / not a closure (`badfun`) | yes | yes | `badarity` (`{badarity, {Fun, Args}}`) / `resolve_call` badfun; `retReg := 0`, `ExcOf` | — |
| | export fun (`HDR_EXPORT`, `FullRepr.exportFun`), arity matches: `M:F/A` through `resolveMfa` — admitted builtin (result in `x0`, `beamc_xret`, or `0` + exception), else the export's x-entry (arguments kept as `FullRepr`), else `undef` | yes | yes | native (x86-64 / AArch64): `beamrt_apply_fun_thunk` reads the three words and tail-jumps to `apply_mfa_or_arg_row` (`asm_ctx.rs:3516-3576`, `:3635-3651`): fast MFA cache, else `resolve_mfa_impl` (`collect_at_call`, `exports.rs:1558-1584`) → `resolve_call`'s MFA loop (`:1622-1750`: NIF `:1637`, `is_apply` `:1650`, `on_load` `:1668-1723`, builtin / export / `Missing` → `undef` `:1748`); `resolveMfa` is that loop's one definition (`applyMfa` takes it over with #1773). Builtin before export holds for `bif_first` names (`:698-727`), which every F0 builtin is | — |
| | export fun, wrong arity (`badarity`) | yes | yes | the thunk falls to `resolve_fun_impl` → `resolve_call` `CallTarget::Fun`, `exports.rs:1616` `badarity(p, fun, arity)`: `{badarity, {Fun, Args}}`, `retReg := 0`, `ExcOf`, no event, the world unchanged | — |
| | export fun naming `erlang:apply/2,3` (APPLY-VIA-CALLFUN-MACH) | **no** | **no** | `is_apply` unwraps it before any lookup (`exports.rs:1650`) | open: owner L1. The lift already unwraps it (`Resolution.closureUnwrap`, APPLY-VIA-CALLFUN, G7); `resolveMfa` has no successor for these names (as `applyMfa`, APPLY-ERLANG-STUB), so a real run past such a call is outside `MachEv` and the trust chain does not cover that program (the call site's `Halts` / `exited` ends stay); `ApplyFun` cannot enter `CERTIFIED_RT_THUNKS` before this is modelled or excluded (`U-RT-FUN-ROWS`). Closes when `resolveMfa` models the unwrap, or the certified build refuses an export fun of `erlang:apply/2,3`. Measured (lead 12-16 21:18): **0** of the OTP standard boot's 297 `CallRt ApplyFun` calls (248 local closures, 49 export funs, none of them `erlang:apply/2,3`; machev-probe `otpboot.exe`, erts / kernel / stdlib + `start.boot`, `-s xhello main -s init stop`, run 49906030979): OPEN, not on b1's path |
| | export fun of an installed NIF (ROW-APPLY-NIF) | **no** | **no** | `exports.rs:1637` NIF first | as `applyMfa` (ROW-APPLY-NIF) |
| | export fun of a builtin outside `ADMITTED`, or of an `on_load` control call | yes (`resolveMfa`'s export / `undef` arms) for an exported name or an `on_load` control call; for a name that is BIF first (`Prog.bifFirst`) and not exported the row has no successor (`RowSem.gate`) | yes | a certified image fail-stops on it before returning (R-RT-BIF-GATE, `certified.rs`, exit 78; `gate_on_load_control`), so the row holds there; in an uncertified image the runtime runs the builtin and these arms are false for it | probe: `c17-export-nonadmitted-builtin-row-not-covered` |
| | any `Fun` with `Arity > xRegs`, or captures past `x15` | yes | yes | x registers from `CTX_X_REG_COUNT` (16) on are `x_extra` (`process.rs:1132-1149` `x` / `set_x`): the row reads the arguments and captures through `xWord` (`ctx.x_extra`, #1702); captures written past `x15` go to `x_extra` (the row's `bufWrites`; the MFA loop's collection roots the arguments, `liveX` the arity; `RowSat`'s heap clauses under `XExtraSep`, `AbiRow.TouchesBuf`: APPLYFUN-XEXTRA-WRITE and `XEXTRA-GUARD-SCOPE` closed by the write-buffer PR, L1) | — (lead 12-17 06:22: modelled, not refused; 17:28: the write half is a named premise; hello88's lambda table has 12 entries with arity + nfree past 16, all `erl_eval`); probe `c17-xextra`, `x_extra` read through `ctx.x_extra` |
| | export cell without a `FullRepr.exportFun` (arity word ≥ 256, a non-atom name) | **no** | **no** | `make_export` / `LitNode::ExternalFun` never build one (`make_fun/3` badargs past 255) | — |
| | `arity + nfree > CTX_X_MAX_ARGS` (256) | yes | yes | `resolve_local_fun` (`exports.rs:1810-1813`): `system_limit`, `retReg := 0`, `ExcOf`, no event, the world unchanged | erlc refuses a lambda of more than 255 arguments and captures, so no compiled closure reaches it; `test_fun_check.py` covers the arm (`c17-system-limit`) |
| | exit while resolving | S2 | S2 | `mayExit` | — |
| `rt Prim` — osBody(collects, mayExit, liveX 0), `.prim` (R-RT-GetException / R-RT-ReRaise, P2) | `GetException`, an exception pending | yes | yes | `prim.rs` `OP_GET_EXCEPTION`: 1 in the return register; class atom, reason and raw trace in `x_regs[0..3]`; a collection asked for runs first | cut route only; machev-probe C37, on the production build's image (`U-RT-EXC-PRIMS`) |
| | `ReRaise`, a raw trace in `x0`, a term in `x1` | yes | yes | `prim.rs` `re_raise_raw`: 0, and the exception pending; no collection, no exit (the row allows both) | as above |
| | `GetException` with none pending; `ReRaise` of a word that is no raw trace; any other primitive | **no** | **no** | `class_atom` of 0; `unpack_raw`; `dispatch` | out of the row's `pre`: excluded by `SafeFrom` (`CaughtPos.Held`), by EXC-RAW, by the producer's `prim_row` |
| `unmodeledRow` (every other callee: `Send`, `Recv*`, `Bif*`, `Bs*`, `recvNext`, `flatMap*`, …) | any | **no** (`sem = unmodeled` ⇒ `False`) | **no** | `abiTable` `| _ => unmodeledRow`; `RowSem.holds .unmodeled = False` | sound only where no certified object calls them: the narrow build's objects call only `apply_mfa_packed` and `yield` (G4-try: objF0 has 8 relocations each). Each widening row is written and added here before its callees are admitted |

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
both. The 11 CSR changes on collecting rows are all roots: 8 are the site's StackMap `PhysReg`
roots, 3 a caller frame's `PhysReg` roots (unsaved by the current frame, so still in the
register), the `s.frames` part of `machRoots` (SF second pass; checker C3 now walks the frame
chain). No further mismatch. Re-run on #1517's head (`84471a42`, rows re-exported from Lean, SF 12-14 00:41): C1–C8 0 violations on hello82 and sfrows; every CSR change on a collecting row is a `PhysReg` root.

CSR roots in save slots (K2 `feat/k2-csr-roots`, M1): a caller frame's `PhysReg` root that a
younger frame saved is no longer read from the register but from the first younger frame's save
slot (`saveSlot` / `youngerFrames` / `frameLoc` in `machRoots`; the current activation counts as
younger only once `entered`). `RootsInStack` bounds those save slots too. Rows, `RowSat`,
`RowSem` are unchanged, but the three `RowSat` clauses that read `machRoots` change with it:
`Relocated`'s root set (a saved caller CSR root moves from the register to the save slot), the
stack bytes the runtime may write (looser: those save slots), and the non-root CSRs it must keep
(tighter: such a register is no longer a root). `ProgOfImage.csrMask` binds the saved CSRs to the
object's row (`SavedCsrMask`, what the collector reads), and `ProgOfImage.safepoint` makes that bind at every
return point with roots. On F0 / objF0 `s.frames = []` at every
call (`machRoots_frames_nil`), so the table above is unchanged. SF's machev-probe verdicts on this
head equal main's (#1586 changes no Rust; `RowExport` prints main's `rows.json`); its C3 / C8 CSR
root set moves to the save-slot reading after merge; the runtime side is decided on hello88's run by machev-probe C10 (save slots and restores) and C21 (every stack-slot and register-held root across a collection), which closed TCB_UNTESTED `U-RT-GC` (SF).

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

**CLOSED OSBODY-XREG-WRITES** (was `SPEC_MISMATCH.jsonl`, owner V2; closed by #1949): `osBodyWrites`
(`Sim/MachEv.lean`) takes the x registers a row writes (`xw`, every one by default). Only one of
the three collecting rows with live x registers, `applyMfaPacked` (the packed arity), writes `x0`
only (`xWritesX0`), so its live ctx x registers `x1..x(min(liveX,16)-1)` are roots of that
collection and `Relocated` keeps them, as beamrt's `collect_at_call` does (RT-COLLECT-CONTRACT,
`TCB.jsonl`); `x0` is the builtin's result or the callee's first argument, which `RowSem` states
itself. The other two, `CallRt ApplyMfa` and `CallRt ApplyFun` (`Arity`), write every x register and
buffer word (`bufWrites := true`): they unwrap `erlang:apply/2,3` and write the unwrapped arguments
over them, and `RowSem.applyMfa .terms`
states what they hold at the return (APPLY-ERLANG-STUB). At `applyMfaPacked` the resolver paths that rewrite `x[0..)` (`erlang:apply/2,3`
unwrapped, `apply_past_max_arity`, `resolve_unloaded_export`) are where `RowSem` has no successor
or a certified image never goes (`certified::gate_on_load_hooks`). Every other row keeps
`liveX 0` and its x registers written. The tripwire `abiTable_collect_xWrites` (`Sim/MachEv.lean`,
replacing `abiTable_collect_liveX0`) checks that a collecting row writing an x register `i > 0`
has `liveX = 0`, at every callee but `CallRt ApplyMfa` and `CallRt ApplyFun`.

## C2 facts audit of `MakeFun` / `ApplyFun` (K2, `U-RT-FUN-ROWS`)

Each clause of `RowSem.makeFun` / `applyFun` against both paths of its thunk (`asm_ctx.rs`
`beamrt_make_fun_thunk` / `beamrt_apply_fun_thunk` on the process stack, x86-64 and AArch64;
`exports.rs` `make_fun_impl` / `resolve_call` on the OS stack), read on `1a428065`. No clause is
contradicted inside the row's `pre`; what the runtime does outside it, and what no probe reads, is
listed below. C16 / C17 / C26: `tools/machev-probe/README.md`; `rt_calls`: `crates/beamrt/src/rt_calls/tests.rs`.

| Clause | Runtime | Evidence |
|---|---|---|
| `makeFun`: the cell is `FullRepr.closure`: header `1 + nfree` / `HDR_FUN`, descriptor, captures `x0..x(nfree-1)` in order | fast path (`nfree <= 16`, room in the young heap, descriptor cached under the same x-entry, arity and count) and `heap::make_fun_from_x` write the same words; past `x15` the captures come from `x_extra` | C16, both sides of `x15` |
| `makeFun`: descriptor words (code +0, module +8, arity +24, num_free +28, index +32); the code word is the call's x-entry, and the image has the lambda (module, index, arity, `nfree`) at that x-entry (`ConstArea.lambda`, `LoadsImage.lambdas`) | `intern_fun_entry` fills them from `program::local_fun`; both caches compare code, arity and count before use | C16, C16 image index |
| `makeFun`: `arity < 2^32`, `nfree <= 256` | `make_fun_impl` truncates the arity to `u32` and clamps `nfree` to 256, and returns | outside the row; the `pre` has both; `nfree > 256` counted |
| `makeFun`: the call's arity is the parameter count of the x-entry's function less `nfree` | not checked: `make_fun_impl` interns a descriptor with the arity it is given | outside the row: `pre` asks the image's lambda table for the row at this arity (`Image.lambdaCode` compares it with the function table's parameter count). C16 compares the descriptor's arity with the call's argument and with the image: the parameters the x-entry's symbol gives, or in an image without one the line table (`linetab.py`), less `nfree` (`funtab-extract.py`; `U-RT-FUN-ROWS`) |
| `makeFun`: `funIndexAt f = some index` | a miss of `(x-entry, nfree)` interns index 0 and returns; in a certified image it ends the instance (`certified::gate_local_fun`) | outside the row: `pre` asks the image's lambda table for the row with these captures (`ConstArea.lambda`, `LoadsImage.lambdas`), at the call's x-entry; C16 image index red on a miss |
| `makeFun`: collects, may exit | neither path collects (a full heap spills into a fragment): the row allows more than the runtime does | C10 / C21 |
| `applyFun`: not a fun, then arity, then arguments + captures past 256 (`badfun`, `badarity`, `system_limit`) | the same order in `resolve_call` / `resolve_local_fun`; the fast path leaves each of them to it | C17, `rt_calls` `apply_fun_does_nothing_else` (exactly 256 called, 257 and 300 `system_limit`) |
| `applyFun`: a closure of that arity: captures to `x[Arity..)` in order, arguments kept, the descriptor's code returned | fast path when `nfree <= 16` and `arity + nfree <= 16`, else `set_x`; neither allocates nor collects | C17 (registers, heap top, collection count) |
| `applyFun`: an export fun of that arity is `resolveMfa` | the fast path tail-jumps into `apply_mfa_or_arg_row` with the cell's atoms; nothing of the cell is read after it, so the collection there needs no root for it | C17 export arm |
| `resolveMfa`: `exportOf` is the image's export table | `Exports::lookup` asks the `dynamic` table first; it is filled only by `register_export` (its callers are tests; linked C code could call `beamrt_register_export`) and by an image without code offsets, so a beamc image answers from its own rows; per-scheduler caches are dropped with `EXPORT_GENERATION` | `exporttab.py`: every row; C17 / C26 export entry address: every answer that returned an export entry; a row in the table answered `undef` is red |
| `OffSeparated` of the descriptor | a leaked `Box`, never freed or written | C16 / C17: young, old, stack, ctx, literal areas |
| no event, the world unchanged | as `rt_calls` compares it | `rt_calls` `make_fun_does_nothing_else`, `apply_fun_does_nothing_else` |

Not covered: (a) `erlang:apply/2,3`, an installed NIF, a builtin outside `ADMITTED`, a descriptor
with code 0 (the cells above); (b) a pending `nif_call` / `apply_resume` answers before the
arguments are read (`resolve_call`): the row does not name that state. `apply_resume` is set only when
a builtin blocks, `nif_call` when a NIF goes to a dirty thread, comes back from one or schedules its
next step (`nif_bridge.rs`); both are taken when the same call is retried, by reading, no probe; (c) the AArch64
fast paths: C16 / C17 run on x86-64, AArch64 has `rt_calls` only;
(d) the image index clause on an image with compact export rows (sfxx, an OTP boot: every closure
`funidx-undecided`; sfrows decides all of them).

Measured (CI run 51200891856, x86-64): `exporttab.py` sfrows 21 rows, sfxx 5,140, each its own
function's x-entry and no exported x-entry without a row; entries returned against their row: sfrows
2, sfxx 243 (`ApplyFun` 40, `ApplyMfa` 124, packed 79), none wrong, none undecided; descriptors apart
from the literal areas: 88 on sfrows.
