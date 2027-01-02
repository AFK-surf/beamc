import BeamcProofs.Spec.FullValue

/-
The builtins the F0 fragment may call (`call_ext_only` of a builtin, F0 ledger `proofs/F0.md`).

One definition, used by the F0 fragment predicate (V5, `Top`) and by `MachEv`'s BIF rows
(`RowSem.bifDirect`, the BIF branch of `RowSem.applyMfa`): a BIF outside the list has no `MachEv`
behaviour. The list holds no BIF that sends a signal, links, monitors, spawns, registers or
hibernates, so an F0 run never receives a signal it caused itself (the concrete ABI table admits
no signal arrival; from F2 on, `signals` is written with `Runtime.fetch`).

The linear checker and the runtime gate (`beamrt` `certified::admitted`) both call
`mach_verify::linear::table::f0_builtin`, a scan of `ADMITTED`; the extracted scan agrees with this
list by the theorem `f0_builtin_ok` (`Sim/F0/CertBridgeRows.lean`), so a mismatch fails the build.
That theorem says only which names are admitted, not that a name's runtime behaviour matches its
row: entries are added in audited batches, each with its runtime row checked against RC's
`proofs/rt-rows/rt-rows.tsv` (on branch `data/rc-rt-rows`, not on main; columns `collects`,
`suspends`, `may_exit`, `ctx_writes`, `footprint`, `unrepr`, `raises`, with their `file:line`
sources). The checked values are the builtin columns of `ADMITTED`
(`mach_verify::linear::table`):
* `erlang:get_module_info/1,2` (`beamrt/src/bif.rs` `b_get_module_info`): reads the export table,
  and for `attributes` / `compile` decodes the module's `Attr` / `CInf` chunk with the generic
  external-term decoder (`module_info_etf`), which would build funs from `NEW_FUN_EXT` /
  `EXPORT_EXT`; the certified build accepts only `Attr` / `CInf` ETF of the allowlisted tags, none
  of them a fun (#1732, `reflection_etf`, `compileProgram_etfAllowed`; META-RT
  RT-MODULE-INFO-ETF), so in a certified image its result holds no fun (APPLY-VIA-CALLFUN-MACH).
* `erlang:display/1` (`b_display`): writes the term's ERTS `display` text and a newline to stdout
  and returns `true`; it never raises. The write is a world effect the oracle answers, observed as
  the call's `evBif` (it is not a pure-BIF table MFA). It charges reductions by text length
  (`ctx.reds_left`, a field every OSBODY row may write) and sends no signal, links, monitors,
  spawns, registers or hibernates. It has no direct-BIF key: a tail call reaches it through
  `ApplyMfaPacked` (`resolve_mfa_impl`), the row `module_info/0,1` already use.
* `erlang:halt/2` (`b_halt`, `bif.rs:3244-3262, native`; class c8-terminal, lead 12-13). Only `halt/2` is a
  BIF (OTP 29 `bif.tab`; `ssa::bifs::BIFS` lists `("erlang", "halt", 2)` alone): `halt/0,1` are
  Erlang functions of the `erlang` module that call it, reached by a cross-module call. An illegal
  argument or option list (`parse_halt_args`, `bif.rs:3153-3213`) raises `badarg`, an ordinary `raised` outcome
  of the BIF rows. A legal one flushes stdout / stderr when `flush` is true (the default; errors ignored) and ends the **whole
  instance** (`std::process::exit` / `abort`, all `-> !`): control never returns to compiled
  code, so the rows' `returned` branch is never taken there (an over-approximation, harmless for
  soundness). That end is a fail-stop state (`EventABI.failStopAt`, `MachEv.Halts`: the BIF rows
  `mayExhaust`), README `FAILSTOP-HALT`. The theorem then says only that the events before the
  halt are a prefix of the source's: it does not tell `halt(0)` from a crash and says nothing of
  the exit status (OPEN `HALT-EXIT-STATUS`). It sends no signal, links, monitors, spawns,
  registers or hibernates.

An entry must also keep the exit signal its caller has fetched
(`Runtime.ArrivalsOk.bifKeepsExit`, `SCOPE-LANDING-PENDING`): its code writes no `pending_exit`,
sets no heap limit (`max_heap_size`; what a collection over one writes is not in
`Runtime.fetchedExit`), and does not fetch signals and then return. Checked for all 154 entries: the
two of the fifth batch and those of the sixth to the nineteenth where they are listed below,
the other 18 at `main` `63289423c` (Front C and Fable 12-25, #2379), native build: the entry function of each, all non-test
code that sets `Process.pending_exit` (`kill_with`, `stack_exhausted`, `Proc::exit`,
`MaxHeap::allow_collection`) and the callers of `fetch_signals`; no entry function calls one. Not
followed to the end: the `load` callbacks of the built-in NIF libraries (`load_nif/2`), the inside
of the tables (`ets:insert/2`) and resource destructors. Whoever adds an entry does this check for
it and says so in its batch. The law is asked per module, function and arity, for every argument: an
entry admitted by its arguments (#2102, `process_flag/2`) needs it restated over the arguments first,
or shown for the ones admitted.

Closed-world loading (N-CLOSED batch; the three runtime-reconfiguring BIFs `hello`'s OTP boot calls,
measured runs: `load_nif` ×8 (`prim_tty:load/0` ×2, `zlib:on_load/0`, `erl_tracer:on_load/0`, …,
P1 / RC rt-rows), `finish_loading([])` ×1, `system_flag(system_logger, Pid)` ×1, the last not admitted). Each is a world effect the oracle answers (an `evBif`);
argument-level admission is a runtime gate (RC, after #1594, V5 ruling), an argument outside it fail-stops
(`fatal::gated`), not a modelled exception. The native code they can reach is N-CLOSED's (TCB).
Admitted by name: `load_nif/2` (its probe clauses below). `finish_loading/1` is admitted
for some arguments only, by the argument rows of RC's per-argument gate (`ARG_ADMITTED`,
`mach_verify::linear::table`; row family §4/§6, no name-only admission), and enters as `RT_ENTRIES` rows (K2's
R2b), not as per-name files.
* `load_nif/2` probe clauses (evidence: SF): (1) the binding depends only on the calling module, a
  compile-time constant (`module_at(saved_pc)`, `bif.rs:2968`; the library is a compile-time `match`,
  `nif.rs:599-610`, `net/mod.rs:1028-1034`), never on `Path`, and no `dlopen` runs; (2) for a `Path` that is a
  proper character list (otherwise `badarg`, `bif.rs:2963-2965`) the result is a function of the calling
  module and of whether `Runtime.nifLoaded` already has that module's library (`ok` on the first load,
  `{error, {reload, _}}` after it, `{error, {load, _}}` if the built-in library's `load` callback fails,
  `nif.rs` `install`), never of the path's contents; the NIF table changes only
  through a successful `load_nif/2`, itself an `invokeBif` request (TCB-ORACLE); (3) a library outside the built-in list ends the instance (`nif.rs:539-548`) and an
  unadmitted NIF function is installed as the `gated_nif` stub (`nif.rs:806-812`), fail-stopping when called.
  The admitted NIF functions are none yet (the NIF-replaced function package is V5's, not landed): every
  function `load_nif/2` installs in a certified image is a `gated_nif` stub, so this batch opens `load_nif`
  and no NIF behaviour.
* `erlang:load_nif/2` (`b_load_nif`, `bif.rs:2951`; certified path `nif::load_certified`, #1594):
  binds the calling module (`program::module_at` of the saved PC, the request's caller module) to a
  beamrt built-in library (`nif::builtin_library`, `net::builtin`) and installs **every** function of
  the library in the NIF table, the unadmitted ones as `gated_nif` stubs (`certified::admitted`, the same
  `ADMITTED` table as the builtins): the world component `Runtime.nifLoaded` reads (the NIF-first branch of
  the apply row) then holds for the stubbed functions too, where the source asks the oracle and the native
  side fail-stops (sound). Since one table admits both, a row `M:F/A` ungates a builtin of that name and a
  NIF function of a carried library of that name: the audit of a row covers every implementation it
  ungates. A library outside the built-in list fail-stops (E3). A second load of the same
  module returns `{error, {reload, _}}` (`nif.rs:735` / `:753` `NifLoadError::Reload`, the `Err` arm
  of `b_load_nif` builds the tuple: an ordinary return, which `prim_tty:load/0` treats as `ok`).
  E4's three on-load control names stay gated: a certified image has no `on_load` hook (exit 78 at startup).
* `erlang:finish_loading/1` (`closed_world_bifs.rs:50`, argument row `[Nil]`): admitted for `[]` only, which returns
  `ok` and leaves the world unchanged (`init:do_load_modules/3` after filtering the image's loaded
  modules). A prepared-code list or any other argument fail-stops at the gate.
* `erlang:system_flag/2` (`b_system_flag`, `bif.rs:3873`): **not admitted** (lead ruling 12-21 20:01,
  SCOPE_REJECT `SYSTEM-LOGGER-F2`, owner Front C). `system_logger::set` (`system_logger.rs:23-31`) swaps
  the runtime's log target; the target then receives the runtime's own error reports of **other**
  processes (`report_error`, `scheduler::send_external`, from `process_error`, `max_heap_reached` and
  `too_many_processes`, none of them gated): `logger_proxy` installs its own pid, so these are
  arrivals the caller caused, which F0 excludes (as `os:set_signal`). Every `system_flag/2` call
  fail-stops at the gate.

NIF stubs (lead 12-17 23:26, NIF-ERROR batch; hello88 census pre-read on main `6f6bcc324`: b2 668 → 780 (+112), fn_only 726 → 1109: the bodies of the NIF stubs
of `ets`, `binary`, `maps`, `os`, `lists`, `prim_file`, … are `erlang:nif_error(Reason)` tail calls):
* `erlang:nif_error/1` (`b_nif_error`, `beamrt/src/bif.rs:2985-2987`): always raises `error:Reason`
  with `Reason` its argument, by reference (`Exc::error(a[0])`: the term is not copied, whatever its
  size or kind). It never returns, sends no signal, links, monitors, spawns, registers or hibernates,
  reads no mailbox. The raise **allocates**: the error path
  (`exports.rs:1240`, `attach_bif_stacktrace` `:1295-1372`; `bif_frame_on_error` is true for it,
  `:1266-1277`) builds the BIF frame `{erlang, nif_error, [Reason], [{error_info, #{module =>
  erl_erts_errors}}]}` on the process heap (`bif_error_module`, `:1282-1293`; a fixed number of words,
  independent of `Reason`; none when `backtrace_depth` is 0). The rest of the trace stays raw as for
  `Raise`, but unlike `Raise` (`exc_trace` NIL) the `exc_trace` word is that frame's tuple
  (`exports.rs:1373`); both reach the model only through `abi.traceRepr`. So the row says `collects`. OTP 29.1.2 probe
  (V2, 12-17 23:20): `erlang:nif_error(R)` raises `error:R` whose stack trace starts with exactly that
  frame, for `R` an atom, a 200,000-element list (the frame holds the same list: `flat_size` 400,000,
  not copied), a fun and a pid; a stub `f(_) -> erlang:nif_error(undef)` raises `error:undef` with
  the frame on top of `{q, f, 1, _}`. `nif_error/2` (OTP: frame args `[Reason, Args]`) is not admitted.
Tail-called BIFs (CALLBIFDIRECT batch, lead 12-21 05:02; hello88 functions whose only refusal was
the tail call: `erlang:exit/1` 3, `monotonic_time/1` 2). Each has a direct-BIF
key, so a tail call reaches it through `CallBifDirect` (`RowSem.bifDirect`, the `tail_bif_direct`
template). Probe evidence: `tools/machev-probe/sfrows.erl` `bif_direct_rows/0` (each in a tail
position). RC's rt-rows (`data/rc-rt-rows`):
* `erlang:exit/1` (`b_exit1`, `bif.rs:2648-2650`): always `Err(Exc::exit(Reason))`, an exception of
  the **calling** process (class `exit`, by reference); it builds nothing, sends no exit signal
  (that is `exit/2`, `exit_signal`), links, monitors, spawns, registers or hibernates, reads no
  mailbox. rt-rows: collects 0, suspends no, may_exit 0, raises 1, footprint none.
* `erlang:monotonic_time/1` (`b_monotonic_time`, `bif.rs:2881-2884`, `bif_apps::native_time_in`):
  reads the clock (a world read the oracle answers) and converts to the unit asked for; a bad unit
  raises `badarg`. rt-rows: collects 0, suspends no, may_exit 0, footprint world (the clock).
Not admitted: `erlang:group_leader/0` (not fetch-local: `erts_internal:group_leader/3` sets the
target's leader through a `Signal::ProcessRequest` the target runs when it drains its inbound
queue, `process_request.rs:106-130`, `scheduler.rs` `handle_signal`; so the answer differs before
and after an early drain; lead 12-21 08:05 on E's review); `erlang:system_info/1` (rt-rows footprint `world,mailbox`: `memory_internal` enqueues
aux-thread replies to the caller; results with references; a per-key row is needed).
Tail-called BIFs, second batch (lead 12-21 17:45 / 23:16; hello88 functions whose only refusal was
the tail call: `ets:safe_fixtable/2` 2, `ets:whereis/1` 1, `erlang:alias/1` 1, `os:system_time/1` 1).
Each has a direct-BIF key and is reached by `CallBifDirect` as the first batch. Probe evidence:
`sfrows.erl` `bif_direct_rows2/0`. Each returns a value of a fixed shape (R-RT-BIF-APPLYFREE), and
none reads a map argument's structure:
* `ets:whereis/1` (`ets_whereis`): reads the named-table registry, the table id or `undefined`,
  `badarg` on a non-atom. rt-rows: collects 0, suspends no, may_exit 0. The id is a reference, as in
  OTP (#2157; rt-rows is older), built on the caller's heap as `erlang:alias/1` builds its own.
* `ets:safe_fixtable/2` (`ets_safe_fixtable`): checks the table and the flag and returns `true`
  (tables are never rehashed under a traversal here), `badarg` otherwise. Not in rt-rows (no
  probed call): read from the code, collects 0, suspends no, may_exit 0, a world read. Unlike OTP
  it records no fixation (`ets:info(T, fixed)` stays `false`) and does not check the caller's
  access: on another process's `private` table it returns `true`, OTP raises `badarg`.
* `erlang:alias/1` (`b_alias`, `scheduler::alias`): pushes a new alias on the calling process and
  returns a fresh local reference. The alias table is the process's own, but its footprint is
  `world`, as rt-rows counts `monitor/3`'s alias: other processes send through it. Not in rt-rows:
  read from the code, collects 0 (one ref), suspends no, may_exit 0; reads no inbound queue. An
  unknown option, an improper list or a non-list raises `badarg`, as in OTP (#2138).
* `os:system_time/1` (`b_system_time`, `bif_apps::native_time_in`): reads the system clock and
  converts to the unit asked for, `badarg` on a bad unit. Not in rt-rows: read from the code, the
  same as `monotonic_time/1`.
The differences from OTP 29.1.2 are beamrt's own, older than these rows
(`docs/OTP29_CONFORMANCE.md`, "ETS and BIFs without side effects at the edges of their
arguments"); the theorem is about
beamrt's answers.
Tail-called BIFs, third batch (lead 12-22; +6 in hello88: `persistent_term:put/2` 3, `maps:remove/2`,
`ets:insert/2`, `ets:member/2` 1 each). They read a map's structure (the map argument, or a map inside
a key, hashed and compared), which waited for `FullRepr` to say how beamrt lays a map out (`HEAPWF`,
#2148). None puts a signal on its caller's own inbound queue nor changes how a queued one is handled
(`fetch_commutes`, SF's audit 12-24, on #2294). That is for certified programs: `NifStart` only
queries whether a NIF is loaded, and actual NIF calls remain gated by `certified::admitted` /
`gated_nif` (fail-stop exit 78), so no stored term holds a resource with a destructor. Dropping the
last reference to one, as `ets:insert/2` and `persistent_term:put/2` may, runs the destructor in
the caller, and it may send to it: whoever admits a concrete NIF that can create a resource looks at
the two again (RC on #2294).
Probe evidence: `sfrows.erl` `bif_direct_rows3/0`, with flat and
hashed maps, as argument and in keys; answers against OTP 29.1.2: `oracle_world`, no difference.
* `maps:remove/2` (`b_maps_remove`, `map::remove`): the map without the key, the same map if it is not
  there, `{badmap, M}` on a non-map. A map beamrt builds, with beamrt's layout: at 32 keys left a
  hashed one becomes flat. rt-rows: collects 0, suspends no, may_exit 0, footprint none.
* `ets:insert/2` (`ets_insert`): writes the table, one tuple or a list of them (none of a list with a
  bad one), returns `true`; `badarg` on a bad table, object or access. The caller keeps nothing of the
  copy. rt-rows: collects 0, suspends no, may_exit 0, footprint world.
* `ets:member/2` (`ets_member`): reads the table, a boolean or `badarg`. rt-rows: collects 0, suspends
  no, may_exit 0, a world read.
* `persistent_term:put/2` (`pt_put`, `ets/pterm.rs` `put_term`): replaces the global snapshot with a
  copy, returns `ok`. If it replaces a value in shared storage, every **other** process that borrowed
  one gets `Signal::LiteralSweep`, the caller itself only a flag (#2200); only `persistent_term:get`
  (fifth batch) borrows. rt-rows: collects 0, suspends no,
  may_exit 0, footprint world.
What they store is what `R-RT-BIF-APPLYFREE` says of the caller's arguments (`StartsApplyFree`).
Fourth batch (+2 in hello88, one each): BIFs that answer a term kept in the world. The clause that
covers their answers is `StartsApplyFree`; `fetch_commutes`: SF's audit 12-22 (#2202). Probe evidence:
`sfrows.erl` `bif_direct_rows4/0`; answers against OTP 29.1.2: `oracle_world`, no difference.
* `ets:lookup/2` (`ets_lookup`): the list of the objects under the key, copied to the caller's heap
  (`copy_objects`; a binary off the heap is shared by reference count, and a literal of the program is
  not copied, neither when it is stored nor here: `heap.rs` `needs_copy`, so the answer may point into
  the constant area), in a bag in the order they were put in; `badarg` on a bad table or access.
  rt-rows: collects 0, suspends no, may_exit 0.
* `ets:lookup_element/3` (`ets_lookup_element`): a copy of one element, a list of them for a bag
  (shared binaries and literals as above); `badarg` as well for no object or no such position.
  rt-rows: as `ets:lookup/2`.
Fifth batch (+3 in hello88: `persistent_term:get/1` 2, `get/2` 1): the answer is a term kept in the
world, as in the fourth, but **the stored words themselves, not a copy**. Probe evidence: `sfrows.erl`
`bif_direct_rows5/0`; answers against OTP 29.1.2: `oracle_world`, no difference.
* `persistent_term:get/1,2` (`pt_get`, `ets/pterm.rs` `get_for_process`): hashes and compares the key
  (`HEAPWF`, as the third batch) and returns the value in its slab, a heap fragment frozen when it was
  published; `badarg` (`get/1`) or the second argument (`get/2`) if there is none. From then on the slab
  is part of the process's heap outside the young generation (`MachEv`'s `proc.off`, README
  `R-RT-SEPARATED`): the process is recorded as a borrower, and a slab that it or another process replaces
  or erases is kept until a full collection of every borrower has copied what it still uses. rt-rows: collects 0,
  suspends no, may_exit 0, a world read. `fetch_commutes`: SF's audit 12-22 (#2202); the record is the
  caller's own, no signal.
  A fetched exit the caller still holds (`Process.pending_exit`) stays as it was (read at `main`
  3935b2a6c): neither `pt_get` nor the borrow writes it, sets `max_heap_size` or fetches signals. A
  `Signal::LiteralSweep` another process sends the borrower only waits in its queue; the fetch that takes
  it sets `literal_sweep_requested`, no exit.
Sixth batch (names, the process dictionary, nodes, bitwise operations; lead 12-25). None fetches signals, puts one
in its caller's queue, writes `pending_exit`, sets a heap limit or yields. rt-rows of all:
collects 0, suspends no, may_exit 0. Probe evidence: `sfrows.erl` `bif_direct_rows6/0`; answers against OTP 29.1.2:
`oracle_world`, one difference (`band/2`, below).
* `erlang:whereis/1` (`b_whereis`, `scheduler::whereis`): the pid or port under the name, or `undefined`; `badarg` for
  what is no atom. A name goes away when its process or port ends, or by `unregister/1`: a process's own names stay
  while it takes its signals (an exit it takes only sets `pending_exit`; the name goes in `finalize`), so taking them
  earlier leaves the answer.
* `erlang:get/1` (`b_get1`, `proc_dict.rs`): the term stored under the key in the caller's own dictionary, **the word
  itself, not a copy**, or `undefined`; never raised. It hashes and compares the key (`HEAPWF`). Unlike
  `persistent_term:get`'s, the answer needs no borrow: a value of the dictionary is a root of the process, so what it
  points to is in the young generation, in `proc.off` or a constant already (`Relocated`'s `WordsKeep` over
  `proc.dict`, C36). Only the process itself writes its dictionary, by `put/2` and `erase/0,1`, no signal does.
* `erlang:node/0`, `erlang:node/1` (`b_node0`, `b_node1`): atoms: this node's name, or the one in an external pid, port
  or reference; `node/1` raises `badarg` for another term. This node's name changes only by `setnode/2`, not admitted.
* `erlang:nodes/0` (`dist::control::nodes`): a list of atoms, built on the heap without a collection; never raised. A
  certified image has no connection (`Spec/ApplyFree.lean`), so there it is `[]`. Compiled code reaches it by
  `ApplyMfaPacked` only: `direct_bif` has no key for it.
* `erlang:'band'/2`, `'bor'/2`, `'bxor'/2` (`bignum::bitop_terms`): an integer; `badarith` for another term,
  `system_limit` for a result wider than the widest integer (of `bxor/2`, and of `band/2` of two negative integers;
  `bor/2` has none). They read their arguments alone and do not yield, however wide these are. They are the first
  admitted builtins of the pure table (`pureBif`, `Spec/PureBif.lean`): `Runtime.bifStep` gives `inlineBifOutcome` as
  their answer and asks no oracle, the world stays and there is no `evBif`, so the row holds of beamrt only if it
  answers just that (`TCB-ORACLE`; measured by `scripts/refsem-check.sh bif`, whose first green run is of main
  a2a07ed8c, 12-23). OTP 29.1.2 does not answer `system_limit` for the `band/2` above: it raises `badarith` or gives a
  malformed term (`docs/OTP29_CONFORMANCE.md`, Integer size limit).
A fetched exit the caller still holds (`Process.pending_exit`) stays as it was, for each of the eight (their entry
functions read at `main` `a9abb4325`, native build): `whereis/1` looks the name up under the registry's lock; `get/1` hashes
and compares keys in the caller's dictionary (`ProcDict::get`, which takes it `&self`); `node/0` reads one atomic and
`node/1` at most a word of its argument besides; `nodes/0` reads the table of peers under its lock and builds a list;
`band/2`, `bor/2` and `bxor/2` compute on their two arguments and allocate the integer. An allocation does not collect
(`Process::alloc_words` goes to a fragment). None of these functions calls `kill_with`, `stack_exhausted`, `Proc::exit`
or `fetch_signals`, writes `Process.max_heap` or asks to be suspended; nor does the non-test code of `map.rs`,
`bignum.rs`, `heap.rs`, `term.rs`, `dist.rs` or `proc_dict.rs`, which they call, name any of the first four.
Not admitted: `erlang:system_info/1` (some keys go through the mailbox: it needs argument rows), `erlang:raise/3` (beamrt
drops the stack trace given; `docs/OTP29_CONFORMANCE.md`).
Seventh batch (exceptions, `atom_to_list/1`, exact equality; lead 12-25): builtins that #2384's check of
direct calls refuses, calls in any position. None puts a signal in its caller's queue or reads it, and none
reads or writes the world. Probe evidence: `sfrows.erl` `bif_direct_rows7/0`; answers against OTP 29.1.2:
`oracle_world` (one difference: `error/2` with an improper list, below). Read for each: it writes no
`pending_exit`, sets no heap limit and fetches no signals (`bifKeepsExit`, above); it does not yield.
* `erlang:error/1` (`b_error`) and `erlang:throw/1` (`b_throw`): always `Err`, an exception of the calling
  process with the argument as its reason, by reference, no frame of the builtin's own
  (`bif_frame_on_error`); the trace stays raw. They allocate nothing.
* `erlang:error/2,3` (`b_error`, then `exports.rs` `attach_bif_stacktrace`): the same exception, but the trace
  is built at the call (`gc::build_stacktrace`, a list on the process heap): the top frame has the second
  argument in place of the arity when it is a proper list (OTP: any list) and, for `error/3`, the
  `{error_info, Map}` of the options beside its location. It reaches the model only through
  `abi.traceRepr`, as `nif_error/1`'s frame. The heap grows without a collection.
* `erlang:atom_to_list/1` (`b_atom_to_list`): the code points of the atom's name, at most 255, built on the heap;
  `badarg` on another term.
* `erlang:'=:='/2`, `erlang:'=/='/2` (`b_eqx`, `b_nex`, `term::eq_exact`): a boolean, never raised; they read both
  terms, maps included (`HEAPWF`), without recursion on their depth and allocate nothing on the process heap.
  `beamrt_call_bif_direct` decides two equal words and an immediate against any word itself, before the
  runtime gate and without an entry into the runtime (it charges the same reduction and writes only the
  return register and scratch registers).
A fetched exit the caller still holds (`Process.pending_exit`) stays as it was, for each of the seven (the entry
functions and what they call, the raise included, read at `main` `a9abb4325`, native build; no probe run entered one
with an exit pending): `error/1,2,3` and `throw/1` do not use the process, only return `Err`; `=:=/2` and `=/=/2` do
not use it either, and `term::eq_exact` takes the two terms alone; `atom_to_list/1` reads the atom's name and builds
a list. A raise (`exports.rs` `bif_failure_with`) writes `exc_class`, `exc_reason`, `exc_trace` and `raw_trace`, and
allocates for `error/2,3`'s trace and for the frame of `atom_to_list/1`'s `badarg`. An allocation does not collect
(`Process::alloc_words`, as above). None of these functions calls `kill_with`, `stack_exhausted`, `Proc::exit` or
`fetch_signals`, writes `Process.max_heap` or asks to be suspended.
Eighth batch (builtins that yield part-way; lead 12-25): `++/2`, `lists:member/2`, `lists:reverse/2`,
`lists:keyfind/3`, `length/1` and `integer_to_list/1` give up the processor on a long list or a large integer
(`Err(EXC_TRAP)`, reason `Y_YIELD`) and go on where they stopped: the first rows with `suspends = true`. **The rule for such
a row**: the builtin's answer and its exception depend on its arguments alone (`footprint = 0`), it reads and writes no
world and no signal queue. So what other processes do while it is out changes nothing in it: the call is one
`Runtime.bifStep`, and what the scheduler fetches meanwhile is the row's own `Runtime.Fetches`, as at a `Yield`. Read
for all six:
* **what is kept while it is out** (`Process.trap`): where it is in the list, the part of the answer built so far, for a large
  integer its magnitude. These point into the heap, so no collection runs until the builtin has answered
  (`gc.rs` `mapped_stack`, `collect_at_suspend`, the sweep of persistent terms; `scheduler.rs` `prepare_slice` keeps the system
  tasks). The arguments wait in the x registers and are given again.
* **the caller**: the thunk gives up the processor as `Yield` does (`bif_fast.rs` `suspend_direct`, `beamrt_t2_suspend`): the
  switch frame lies below the caller's SP, the callee-saved registers are put back before the return.
* **an exit**: the builtin fetches nothing. The scheduler fetches before each turn (`prepare_slice`) and ends the process
  there if the fetch brought an exit: the call does not return (`Killed`, the row's exit clause).
  The builtins themselves leave a fetched exit as it was (`bifKeepsExit`): none writes `Process.pending_exit`, sets a
  heap limit or calls `fetch_signals`.
The builtins:
* `erlang:'++'/2` (`b_append`): a copy of the left list in front of the right operand, whatever that is; the left list itself if the
  right one is `[]`; `badarg` if the left one is no proper list.
* `lists:member/2` (`b_member`): whether an element is exactly equal; `badarg` on an improper list with none.
* `lists:reverse/2` (`b_reverse2`): the elements in reverse order in front of the second argument; `badarg` if the first is no
  proper list.
* `lists:keyfind/3` (`b_keyfind`): the first tuple whose element at the position is equal (`==`), or `false`; `badarg` on a position
  that is no positive small integer, and on an improper list with no such tuple.
* `erlang:length/1` (`b_length`): the number of elements; `badarg` on what is no proper list.
* `erlang:integer_to_list/1` (`b_integer_to_list`; a large integer: `bignum::to_list`, division by a power of ten in steps): the
  decimal digits; `badarg` on what is no integer.
Evidence: `rt_calls::tests` `a_builtin_that_yields_part_way_does_nothing_else` (a collection wanted meanwhile included),
`signals_that_come_while_a_builtin_yields_change_nothing_in_its_answer` and
`an_exit_that_comes_while_a_builtin_yields_ends_the_process_there`; `sfrows.erl` `bif_direct_rows8/0` (C11: each of them has to yield
in a probed call); answers against OTP 29.1.2: `oracle_world`.
Ninth batch (eight more that yield part-way, by the same rule; lead 12-26): `'--'/2`, `bsl/2`, `bsr/2`, `div/2`, `maps:merge/2`,
`lists:keymember/3`, `binary_to_list/1` and `list_to_binary/1`. (`maps:to_list/1` and `list_to_integer/1` yield so too, but OTP has
them in Erlang: no builtins by `erlang:is_builtin/3`, `f0_builtins_are_otp_bifs`.) Each keeps its state in
`Process.trap` (`bif.rs` `set_trap` / `take_trap`) and yields through nothing else, so what is said of the eighth batch about what is
kept, the caller and an exit holds for them. None reads or writes the world or the signal queue, writes `Process.pending_exit`, sets a
heap limit or calls `fetch_signals`.
* `erlang:'--'/2` (`b_subtract`): the left list without, for each element of the right one, the first that is exactly equal; `badarg`
  if either is no proper list. The right list is counted first, in a table outside the heap that is part of the state.
* `erlang:'bsl'/2`, `'bsr'/2`, `'div'/2` (`b_bsl`, `b_bsr`, `b_div`; `bignum::arithmetic`): small operands at once, large ones in steps of
  a limb over an output outside the heap; `badarith` on what is no integer and on a division by 0, `system_limit` on a result wider
  than the widest integer.
* `maps:merge/2` (`b_maps_merge`): the keys of both, with the right one's value where both have it; `{badmap, X}` on the first argument
  that is no map. Large maps are built outside the heap in steps (`map::MapBuilder`) and then put on it.
* `lists:keymember/3` (`b_keymember`): `b_keyfind` with `true` for a tuple; its yields are `b_keyfind`'s.
* `erlang:binary_to_list/1` (`b_binary_to_list`): the bytes; `badarg` on what is no binary.
* `erlang:list_to_binary/1` (`b_list_to_binary`): the bytes of a nested list of bytes and binaries; `badarg` on anything else. What it has
  written so far is outside the heap; the result, if long, is a binary counted by references, which the process owns.
Evidence: the same three tests of `rt_calls`; `sfrows.erl` `bif_direct_rows9/0`; `oracle_world`.
Tenth batch (terms, a subtraction, the keys of an ETS table, new tables and references; lead 12-26). None yields, fetches signals, puts
one in its caller's queue, writes `pending_exit` or sets a heap limit (read at the head of the ninth batch, native build). Answers against
OTP 29.1.2: `oracle_world`. Probe evidence: `sfrows.erl` `bif_direct_rows10/0`.
* `erlang:list_to_atom/1` (`b_list_to_atom`, `atom::try_intern`): the atom of that name, made if there is none; `badarg` on what is no
  list of characters, `system_limit` on a name of more than 255. The atom table only grows and gives a name the same atom each time.
* `erlang:is_atom/1` (`b_is_atom`): a boolean, never raised. `erlang:byte_size/1` (`b_byte_size`): the bytes of a bitstring, a part of one
  counted as a whole; `badarg` on another term. They read a word, or the header of the argument.
* `erlang:'-'/1`, `erlang:'-'/2` (`neg`, `sub`): of small integers, large ones and floats; `badarith` on another term and on a float that
  is not finite, `system_limit` on an integer wider than the widest. They do not yield, however wide the operands are.
* `byte_size/1` and `'-'/2` are of the pure tables (`pureBif`, `pureArith`, `Spec/PureBif.lean`), as the sixth batch's bitwise
  operations: `Runtime.bifStep` gives the model's answer, no oracle is asked and the world stays, so their rows hold of beamrt only if
  it answers just that (`TCB-ORACLE`). `is_atom/1` and `'-'/1` are not: the oracle answers them.
* `erlang:float_to_list/1` (`bif_apps::float_to_list`): the 20 digits after the point in a list; `badarg` on what is no float.
* `erts_internal:binary_to_integer/2` (`binary_to_integer_small`): the integer of a few digits, or an atom in its place: `badarg` on what is
  no number in that base, `big` on more digits than it does itself (then `erlang.erl` goes on). It never raises.
* `ets:first/1`, `ets:next/2` (`ets_first`, `ets_next`): a copy of a key, or `'$end_of_table'`; `badarg` for no table, one the caller may
  not read, and in a table that is not ordered for a key that is not there. The key is copied under the table's lock.
* `ets:delete/2`, `ets:delete_object/2` (`ets_delete`, `ets_delete_object`): `true`, with the objects under the key, or those equal to the one
  given, out of the table; `badarg` for no table and one the caller may not write. What was in them goes with them: nothing on the
  heap of a process points into a table, readers hold copies. `ets:delete/1` is another function (`ets_delete_table`, it yields
  part-way through a large table) and is not admitted.
* `ets:new/2` (`ets_new`): a table of the caller's, by its name or a new reference; `badarg` on unknown options and on a name in use. The table goes
  when its owner ends (`finalize`), which no fetched signal does by itself.
* `erlang:make_ref/0` (`b_make_ref`): a reference no other has, from the one counter; never raised.
Of these, the tables, the atom table and the counter are the world; taking the caller's signals first changes none of them
(`Spec/FetchCommute.lean`): a table changes by a call of some process, not by a signal its owner takes.
Not admitted: `erlang:put/2`, `erlang:erase/0,1`: the contract of a collecting call keeps every entry of the caller's dictionary at its place
(`Sim/MachEv.lean`, `Relocated`, `WordsKeep`), which these do not (`proofs/scoreboard/TCB_UNTESTED.jsonl`).
Evidence: `rt_calls::tests` `builtins_answer_through_the_thunks` and the `COMMUTE` cases.
Eleventh batch (six more that yield part-way, by the rule of the eighth and ninth; lead 12-26): `rem/2`, `iolist_to_binary/1`,
`integer_to_list/2`, `maps:keys/1`, `maps:from_list/1` and `lists:keysearch/3`. What is said of the ninth
batch holds of them: the state is in `Process.trap`, they yield through nothing else, and none reads or writes the world or the signal
queue, writes `Process.pending_exit`, sets a heap limit or calls `fetch_signals`.
* `erlang:'rem'/2` (`b_rem`; `bignum::arithmetic`): as `'div'/2`; `badarith` on what is no integer and on 0. It is of the pure table
  (`pureBif`), as `'div'/2` is: `Runtime.bifStep` gives the model's answer (`TCB-ORACLE`).
* `erlang:iolist_to_binary/1` (`b_iolist_to_binary`): as `list_to_binary/1`, but for a binary, which is itself the answer.
* `erlang:integer_to_list/2` (`b_integer_to_list`): as `integer_to_list/1` in a base of 2 to 36; `badarg` on another base.
* `maps:keys/1` (`b_maps_keys`): the keys in the order the map holds them; `{badmap, X}` on what is no map. That order is a matter of the
  term on the heap, not of the map's value: equal maps built in two ways may give two orders (more than 32 keys, one of them a literal of
  the module), and OTP's order is another one (`docs/OTP29_CONFORMANCE.md`). So its answer is the oracle's at each call, as what
  `erlang:display/1` prints of a map is, and no model function of the value; a collection keeps the order.
* `maps:from_list/1` (`b_maps_from_list`): the map of a list of pairs, a key's last value; `badarg` on anything else. Large ones are
  built as `maps:merge/2` builds them.
* `lists:keysearch/3` (`b_keysearch`): `{value, Tuple}` for what `b_keyfind` finds, else `false`; its yields are `b_keyfind`'s.
Not admitted: `unicode:characters_to_list/2`: in UTF-16 and UTF-32 the rest it answers beside an error is nested in another way than OTP's.
Evidence: the same three tests of `rt_calls`; `sfrows.erl` `bif_direct_rows11/0`; `oracle_world`.
Thirteenth batch (pure tuple and map reads, term order comparisons, non-yielding map updates; lead 12-27).
None yields, fetches signals, puts one in its caller's queue, writes `pending_exit` or sets a heap limit.
All 10 that also have an `INLINE_BIFS` entry are routed through `CallBifDirect` in the certified build; `maps:take/2` is always direct.
* `erlang:element/2` (`b_element`), `erlang:tuple_size/1` (`b_tuple_size`): pure tuple reads; `badarg` on wrong term or out-of-range index.
* `erlang:map_size/1` (`b_map_size`), `erlang:map_get/2` (`b_map_get` -> `b_maps_get`), `erlang:is_map_key/2` (`b_is_map_key`), `maps:find/2` (`b_maps_find`): pure map reads; `{badmap, X}` or `{badkey, K}`.
* `maps:put/3` (`b_maps_put`), `maps:take/2` (`b_maps_take`): allocate the new map (and result tuple for `take`) on the process heap (`map::put`, `map::take`); `{badmap, X}`; never yield.
* `erlang:>=/2` (`b_ge`), `erlang:max/2` (`b_max`), `erlang:min/2` (`b_min`): term order comparison (`term::cmp`); never yield or allocate.
Evidence: the same three tests of `rt_calls`; `sfrows.erl` `bif_direct_rows13/0`; `oracle_world`.
Port family (family 11; lead ruling 12-17 12:08 (a), RC): **audited, not admitted.** `hello`'s OTP boot
makes 13 port calls (hello88, measured 12-16): `erlang:open_port/2` ×2, `erts_internal:port_control/3`
×7, `erts_internal:port_command/3` ×1, `erlang:port_close/1` ×1, `erlang:port_set_data/2` ×1,
`erlang:ports/0` ×1. Their values are representable (`FullRepr.port`, L1's port constructor), but the
family is outside this list's premise: `open_port/2` links the caller and the new port
(`beamrt/src/port.rs:195` `links: vec![owner]`; `p.add_link(port, None)` per driver kind, `:802` /
`:884` / `:937` / `:970` / `:1023` / `:1398`), and the port then delivers `{Port, {data, _}}` to its
owner (`deliver_data`, `:2283`) and `{'EXIT', Port, Reason}` to its links (`exit_signal`, `:2132`, through
`close_with`, `:2171`, and `driver_exit`, `:2103`): signals and arrivals the caller caused, which
F0 excludes (above). Admission waits for F2's arrival / signal model with a peer that may be a port
(Front C, with NO-EXIT-SIGNAL) and is the SCOPE-REJECT row `PORT-FAMILY-F2`. Until then a certified
image ends the instance at the first of these calls (`fatal::gated`). Measured shapes (beamc and OTP
29.1.2 on the same arguments; 13 of 13 equal since #1822 gave `inet_gethost` its aliases):
* `open_port({spawn_driver, "udp_inet"}, [binary])` and
  `open_port({spawn_executable, ".../inet_gethost"}, [overlapped_io, {args, ["4"]}, {packet, 4}, eof, binary])`:
  a port;
* `port_set_data(UdpPort, inet_udp)`: `true`;
* `port_control(UdpPort, Op, Args)` for the seven `udp_inet` operations `hello` uses
  (`66167553 [1,2,[2]]`, `66167558 [1,[0,0],0,0,0,0]`, `66167559 [22,[0,0,0,1]]` and `[]`,
  `66167560 [3,[]]`, `66167564 []`, `66167576 [1]`): a byte list whose first byte is the reply tag
  (`1` = ok, followed by the reply bytes);
* `ports()`: a list of ports;
* `port_close(UdpPort)`: `true`, no `'EXIT'` to the caller (it is unlinked first, `port.rs:1931-1948`);
* `port_command(GethostPort, [<<0,0,0,1,1,1>>, "localhost", 0], [])`: `true`; the reply arrives as
  `{GethostPort, {data, Bin}}`.
Two argument shapes of hello's boot (#1772) subscribe the caller to later messages (C2's analysis, 12-17
14:20; corrected from this PR's first text):
* `process_flag(monitor_nodes | {monitor_nodes, _}, true)` subscribes to `nodeup` / `nodedown`, but in a
  certified image no node event can be sent: every one comes from `dist::control` `Table::node_event`,
  whose only callers are `erlang:setnode/2`, `erts_internal:create_dist_channel/3` and the exit of a
  connection those created, and none of those builtins is admitted (a run started with `-sname` stops at
  `setnode/2`). This is a statement about the gate, checked in Lean by C2's `node_event_sources_gated`
  (#1790).
* `os:set_signal(sigcont | sigwinch, handle)`: hello calls it from `prim_tty_sighandler:init/1`, a
  gen_event handler running inside `erl_signal_server`, so the caller is `erl_signal_server` itself, and
  a later SIGCONT / SIGWINCH is forwarded to it (`os_signals.rs` `forward`): **a caller-caused arrival,
  which F0 excludes.** Lead ruling 12-17 14:27: the runtime gate does not admit them (`ARG_ADMITTED`
  has 8 rows); their row shape and this argument wait for F2's arrival model in the open row
  `PORT-FAMILY-F2`. A certified hello stops at these calls, as on main before #1772.
**Exclusion clause** (a precondition of the admission, stated now): no term that reaches compiled code
through a port may be an export fun naming `erlang:apply/2,3` or a fun of a module outside the image
(its code is not in the closed world). The only decoding of port-supplied bytes into terms is the
`inet` driver's send tag (`beamrt/src/net/prim_inet.rs:458` `build_write_reply`, `:505`
`decode_send_tag`, `dist::etf::decode`). **That decoder accepts both today** (`dist/etf.rs:1276`
`EXPORT_EXT`, `:1367` `NEW_FUN_EXT`), so the clause does not hold by construction: the admission must
first make `decode_send_tag` refuse a tag holding either in a certified image (`badarg`, the answer
it already gives to a malformed tag), with an OTP 29.1.2 probe of what OTP does with such a tag and a
`docs/OTP29_CONFORMANCE.md` row if it differs. The tag is the caller's own term echoed back, so the
refusal changes only programs that send a fun as an `inet` send tag. On hello88 the path is not
reached (`hello`'s one `port_command` is on the `inet_gethost` spawn port, not on an `inet` driver
port).
Tenth batch (`hd/1`, `self/0`; lead 12-26). Read for both: it writes no `pending_exit`, sets no heap limit and
fetches no signals (`bifKeepsExit`, above), puts none in its caller's queue, allocates nothing and does not
yield. The certified build calls both (`mach/inline_bif.rs` `inline_call`, `no_tables`); the default build has them inline. Probe evidence: `cuthd.S`
(`cutrt.sh`, a certified image) and `sfrows.erl` `bif_direct_rows10/0` (a default build, so only the calls it does not
have inline: `self/0` and the raising `hd/1`); answers against OTP 29.1.2: `oracle_world`.
* `erlang:hd/1` (`b_hd`): the head of a non-empty list, **the word in the cell, not a copy**, so a term the argument
  already reaches; `badarg` for any other term. In the pure table (`pureBif`), as the bitwise operations: `Runtime.bifStep`
  gives `inlineBifOutcome`, asks no oracle, the world stays and there is no `evBif`.
* `erlang:self/0` (`b_self`): the caller's own pid, set at its spawn and written by nothing after; never raised.
**beamrt answers both without entering its OS stack.** `beamrt_call_bif_direct` (`asm_ctx.rs`) has paths of its own for them,
taken when no collection is pending (`heap_top ≠ heap_limit`) and no NIF replaces a function of the module: `self/0` loads
`ctx.pid`, `hd/1` of a cons loads the head; `hd/1` of another term goes on to the common path and raises there. These paths
return the same word as `b_self` and `b_hd`, charge one reduction in the pinned register, write no memory (no `ctx` word, no
heap word, nothing on the stack or below SP), do not collect, raise or suspend, and change caller-saved registers only,
which is less than the row allows (`osBodyRow`). They do not pass `R-RT-BIF-GATE`, which admits both; nor do the thunk's
three other paths of this kind in a certified image, `=:=/2`, `=/=/2` and a short `length/1`, admitted too. In a certified
image the thunk sends every other key to the common path, and so to the gate.
-/
namespace BeamcProofs.Spec

/-- `(module, function, arity)` of every builtin F0 may call. -/
def f0Builtins : List (String × String × Nat) :=
  [("erlang", "get_module_info", 1), ("erlang", "get_module_info", 2), ("erlang", "display", 1),
    ("erlang", "halt", 2), ("erlang", "load_nif", 2), ("erlang", "nif_error", 1),
    ("erlang", "exit", 1), ("erlang", "monotonic_time", 1),
    ("ets", "whereis", 1), ("ets", "safe_fixtable", 2), ("erlang", "alias", 1),
    ("os", "system_time", 1),
    ("maps", "remove", 2), ("ets", "insert", 2), ("ets", "member", 2), ("persistent_term", "put", 2),
    ("ets", "lookup", 2), ("ets", "lookup_element", 3),
    ("persistent_term", "get", 1), ("persistent_term", "get", 2),
    ("erlang", "whereis", 1), ("erlang", "get", 1), ("erlang", "node", 0), ("erlang", "nodes", 0),
    ("erlang", "node", 1), ("erlang", "band", 2), ("erlang", "bor", 2), ("erlang", "bxor", 2),
    ("erlang", "error", 1), ("erlang", "error", 2), ("erlang", "error", 3), ("erlang", "throw", 1),
    ("erlang", "atom_to_list", 1), ("erlang", "=:=", 2), ("erlang", "=/=", 2),
    ("erlang", "++", 2), ("lists", "member", 2), ("lists", "reverse", 2), ("lists", "keyfind", 3),
    ("erlang", "length", 1), ("erlang", "integer_to_list", 1),
    ("erlang", "--", 2), ("erlang", "bsl", 2), ("erlang", "bsr", 2), ("erlang", "div", 2),
    ("maps", "merge", 2), ("lists", "keymember", 3), ("erlang", "binary_to_list", 1),
    ("erlang", "list_to_binary", 1), ("erlang", "hd", 1), ("erlang", "self", 0),
    ("erlang", "list_to_atom", 1), ("erlang", "is_atom", 1), ("erlang", "byte_size", 1), ("erlang", "-", 1),
    ("erlang", "-", 2), ("erlang", "float_to_list", 1), ("erts_internal", "binary_to_integer", 2),
    ("ets", "first", 1), ("ets", "next", 2), ("ets", "delete", 2), ("ets", "delete_object", 2), ("ets", "new", 2),
    ("erlang", "make_ref", 0),
    ("erlang", "rem", 2), ("erlang", "iolist_to_binary", 1), ("erlang", "integer_to_list", 2),
    ("maps", "keys", 1), ("maps", "from_list", 1), ("lists", "keysearch", 3),
    ("erlang", "element", 2), ("erlang", "map_get", 2), ("erlang", ">=", 2),
    ("maps", "find", 2), ("erlang", "is_map_key", 2), ("erlang", "map_size", 1),
    ("maps", "put", 3), ("erlang", "tuple_size", 1), ("erlang", "max", 2),
    ("erlang", "min", 2), ("maps", "take", 2),
    ("erlang", "+", 2), ("erlang", "*", 2), ("erlang", "not", 1),
    ("erlang", "split_binary", 2),
    ("ets", "take", 2),
    ("erlang", "abs", 1), ("erlang", "monotonic_time", 0), ("ets", "info", 2),
    ("erlang", "tl", 1), ("erlang", "bit_size", 1), ("erlang", "setelement", 3),
    ("maps", "is_key", 2), ("maps", "update", 3),
    ("erlang", "bnot", 1), ("erlang", "and", 2), ("erlang", "or", 2), ("erlang", "xor", 2),
    ("erlang", "float", 1), ("erlang", "trunc", 1), ("erlang", "round", 1),
    ("erlang", "ceil", 1), ("erlang", "floor", 1), ("erlang", "size", 1),
    ("erlang", "==", 2), ("erlang", "/=", 2), ("erlang", "<", 2),
    ("erlang", "=<", 2), ("erlang", ">", 2),
    ("erlang", "is_binary", 1), ("erlang", "is_bitstring", 1), ("erlang", "is_boolean", 1),
    ("erlang", "is_float", 1), ("erlang", "is_function", 1), ("erlang", "is_integer", 1),
    ("erlang", "is_list", 1), ("erlang", "is_map", 1), ("erlang", "is_number", 1),
    ("erlang", "is_pid", 1), ("erlang", "is_port", 1), ("erlang", "is_reference", 1),
    ("erlang", "is_tuple", 1),
    ("erlang", "is_function", 2), ("erlang", "is_record", 2), ("erlang", "is_record", 3),
    ("erlang", "is_integer", 3), ("erlang", "+", 1), ("erlang", "/", 2),
    ("erlang", "binary_part", 3), ("erlang", "insert_element", 3), ("erlang", "delete_element", 2),
    ("maps", "get", 2), ("binary", "first", 1), ("binary", "last", 1),
    ("binary", "at", 2), ("binary", "part", 2), ("binary", "part", 3),
    ("erts_internal", "cmp_term", 2),
    ("math", "sqrt", 1), ("math", "floor", 1), ("math", "ceil", 1),
    ("math", "log", 1), ("math", "log2", 1), ("math", "log10", 1),
    ("math", "exp", 1), ("math", "pow", 2),
    ("erlang", "binary_part", 2),
    ("erlang", "float_to_binary", 1), ("erlang", "float_to_binary", 2),
    ("erlang", "float_to_list", 2),
    ("erlang", "binary_to_float", 1), ("erlang", "list_to_float", 1),
    ("erts_internal", "time_unit", 0), ("erts_internal", "perf_counter_unit", 0),
    ("erlang", "integer_to_binary", 1), ("erlang", "integer_to_binary", 2),
    ("erlang", "atom_to_binary", 2),
    ("binary", "encode_unsigned", 1), ("binary", "encode_unsigned", 2),
    ("binary", "decode_unsigned", 1), ("binary", "decode_unsigned", 2),
    ("binary", "referenced_byte_size", 1), ("unicode", "bin_is_7bit", 1),
    ("erlang", "binary_to_atom", 2), ("erlang", "binary_to_existing_atom", 2),
    ("erlang", "list_to_existing_atom", 1),
    ("erlang", "system_time", 0), ("erlang", "system_time", 1),
    ("os", "system_time", 0), ("erlang", "timestamp", 0),
    ("erlang", "time_offset", 0), ("erlang", "time_offset", 1),
    ("os", "timestamp", 0), ("os", "perf_counter", 0),
    ("erlang", "iolist_size", 1), ("erlang", "iolist_to_iovec", 1),
    ("binary", "list_to_bin", 1), ("erlang", "binary_to_list", 3),
    ("erlang", "bitstring_to_list", 1), ("maps", "values", 1),
    ("erlang", "md5", 1), ("erlang", "crc32", 1), ("erlang", "crc32", 2),
    ("erlang", "adler32", 1), ("erlang", "adler32", 2),
    ("erlang", "tuple_to_list", 1),
    ("erlang", "unique_integer", 0), ("erlang", "get", 0),
    ("ets", "is_compiled_ms", 1),
    ("maps", "from_keys", 2), ("erlang", "make_tuple", 2), ("erlang", "make_tuple", 3),
    ("binary", "copy", 1), ("binary", "copy", 2),
    ("erlang", "phash2", 1), ("erlang", "phash2", 2), ("erlang", "phash", 2),
    ("erlang", "external_size", 1), ("erlang", "external_size", 2),
    ("ets", "info", 1), ("ets", "last", 1), ("ets", "prev", 2),
    ("ets", "first_lookup", 1), ("ets", "last_lookup", 1),
    ("ets", "next_lookup", 2), ("ets", "prev_lookup", 2),
    ("ets", "rename", 2), ("ets", "setopts", 2),
    ("atomics", "get", 2), ("atomics", "put", 3), ("atomics", "add", 3),
    ("atomics", "add_get", 3), ("atomics", "exchange", 3),
    ("erts_internal", "counters_get", 2), ("erts_internal", "counters_put", 3),
    ("ets", "insert_new", 2),
    ("ets", "update_counter", 3), ("ets", "update_element", 3),
    ("ets", "slot", 2), ("ets", "match_spec_compile", 1),
    ("erts_internal", "counters_add", 3),
    ("erts_internal", "map_next", 3), ("erlang", "unique_integer", 1),
    ("erlang", "append_element", 2), ("erlang", "decode_packet", 3),
    ("binary", "split", 2), ("binary", "split", 3),
    ("binary", "match", 2), ("binary", "match", 3),
    ("binary", "matches", 2), ("binary", "matches", 3),
    ("binary", "compile_pattern", 1), ("ets", "match_spec_run_r", 3),
    ("erlang", "term_to_binary", 1), ("erlang", "term_to_binary", 2),
    ("erlang", "term_to_iovec", 1), ("erlang", "term_to_iovec", 2),
    ("erlang", "system_info", 1), ("os", "getenv", 1),
    ("erlang", "module_loaded", 1), ("file", "native_name_encoding", 0),
    ("erlang", "registered", 0), ("erlang", "processes", 0),
    ("erlang", "ports", 0),
    ("erlang", "has_prepared_code_on_load", 1), ("erlang", "display_string", 2),
    ("erlang", "list_to_tuple", 1), ("unicode", "characters_to_list", 2),
    ("erlang", "function_exported", 3), ("unicode", "characters_to_binary", 2),
    ("erlang", "pid_to_list", 1), ("erlang", "port_to_list", 1),
    ("erlang", "is_builtin", 3), ("erlang", "md5_update", 2),
    ("erlang", "nodes", 1), ("erts_internal", "list_to_integer", 2),
    ("erlang", "loaded", 0), ("erlang", "md5_final", 1),
    ("erlang", "md5_init", 0), ("erlang", "nodes", 2),
    ("erlang", "pre_loaded", 0), ("erlang", "ref_to_list", 1),
    ("os", "getpid", 0), ("net_kernel", "dflag_unicode_io", 1),
    ("io", "printable_range", 0), ("error_logger", "warning_map", 0),
    ("string", "list_to_float", 1),
    ("re", "run", 3), ("re", "run", 2)]

/-- `(module, function, arity)` of every non-suspending `Runtime.Sync`-admitted (`fetch_local: false`)
builtin: rows that break `fetch_commutes` (`Spec/FetchApart.lean`'s `fetchCommuteBreakers`) and are
sound after an explicit source-side prefix catch-up (`Runtime.Sync` / `drainPrefix` /
`effectAhead_sync`). Kept separate from `f0Builtins` so `f0Builtins_no_breaker` and all existing
`Runtime.Apart` theorems remain unchanged.

Row for row equal to `SYNC_ADMITTED` in `crates/beamc-core/src/mach_verify/linear/table.rs`
(`sync_builtins_match_the_lean_spec`). -/
def f0SyncBuiltins : List (String × String × Nat) :=
  [("erlang", "group_leader", 0),
    ("erlang", "unlink", 1),
    ("erlang", "monitor", 2),
    ("erlang", "link", 1),
    ("erlang", "send", 3),
    ("erlang", "send", 2),
    ("erlang", "monitor", 3)]

/-- Predicate form of `f0SyncBuiltins`. -/
def F0SyncBuiltin (m f : String) (n : Nat) : Prop := (m, f, n) ∈ f0SyncBuiltins

instance (m f : String) (n : Nat) : Decidable (F0SyncBuiltin m f n) :=
  inferInstanceAs (Decidable ((m, f, n) ∈ f0SyncBuiltins))

/-- A pattern of an argument row (`ARG_ADMITTED`'s `ArgPat`). -/
inductive F0ArgPat where
  | any
  | nil
  | atom (name : String)
  /-- The calling process's own pid (`self()`). -/
  | selfPid
  /-- A 2-tuple whose first element is the atom named (`{Name, _}`). -/
  | pair (name : String)
  deriving DecidableEq, Repr

/-- `(module, function, arity, patterns)` of every builtin F0 admits for some arguments only: the
call runs when argument `k` matches pattern `k` for every `k < arity` (one pattern per argument),
and fail-stops at the gate otherwise. The extracted `ARG_ADMITTED` is this list row for row
(`arg_row_from_ok`, `Sim/F0/CertBridgeRows.lean`).

What "matches" means is `F0ArgPat.Admits` below, beamrt's `arg_matches` (`certified.rs:64-76`) case
for case on atoms of the linked atom table (its comment has the scope);
`arg_matches` itself is not extracted and is trusted under R-RT-BIF-GATE. The interface
`RowSem` consumes is `F0ArgCall`, through `MachEv.F0BifCall` (`Sim/MachEv.lean`).

Rows that subscribe the caller to later messages (F0's concrete table admits no arrival,
`MachEv.AbiTable.signals`):
* `process_flag(monitor_nodes | {monitor_nodes, _}, true)`: no `nodeup` / `nodedown` can arrive in
  a certified run. beamrt sends them to `monitor_nodes` subscribers only from `Table::node_event`
  (`dist/control.rs`), reached from
  `setnode/2` (`erlang:setnode/2`), `create_channel` (`erts_internal:create_dist_channel/3`) and
  `owner_exited`, which acts only on what those and `erts_internal:new_connection/1` created; none
  of the three is admitted (`node_event_sources_gated`), so a run that tries to start distribution
  (a `-sname` boot argument included) fail-stops at `setnode/2` before any node event.

Not admitted, for the same reason as the port family (lead 12-17 14:25; open row of the port family
that waits for F2's arrival model, owner RC): `os:set_signal(sigcont | sigwinch, handle)`, row shape
`[atom sigcont | atom sigwinch, atom handle]`. Its caller in `hello` is `prim_tty_sighandler:init/1`
(OTP 29 kernel `prim_tty_sighandler.erl:28-31`), a gen_event handler of `erl_signal_server`
(`prim_tty.erl:292-294`) whose `init/1` runs in the event manager: the caller is `erl_signal_server`
itself, and a later SIGCONT / SIGWINCH sends it `{notify, Signal}` (`beamrt/src/os_signals.rs`
`forward`). That is an arrival the caller caused, which F0's concrete table does not model; a
certified build stops at the call (`fatal::gated`). Likewise `system_flag(system_logger, Pid)`
(lead 12-21 20:01, `SYSTEM-LOGGER-F2`): the receiver gets the runtime's error reports, arrivals the
caller caused.

A row must also leave a fetched exit alone, for the arguments it admits (`MachEv.F0ArgKeepsExit`,
trusted, `TCB-ORACLE`; a premise of `landing_alive_x86` and `landing_alive_x86_cut`, not of the headline).
`bifKeepsExit`, above, does not give it: it speaks of names, and `process_flag/2` as a whole does not keep the exit: with `max_heap_size`
it sets a heap limit, for which a later collection may end the process. The headline trusts
of these calls, besides, `RowSat`'s exit clause (`Sim/MachEv.lean`, THUNK-RETURN-EXIT): entered with no
exit pending they return with none. Read for these 8 rows on `main` `a9abb4325` (native build; `bif.rs`
`b_process_flag`): `finish_loading([])` answers `ok`; `trap_exit`, `async_dist` and
`priority` swap one field; `message_queue_data` changes the mode and copies mailbox messages (`mailbox.rs`
`set_data`); `monitor_nodes` counts a subscription (`dist/node_monitor.rs` `subscribe`). None writes
`pending_exit`, sets a heap limit or fetches signals.
* **Entered with no exit pending**: probed, machev-probe A1 on `sfrows:arg_rows/0`, every row.
* **Entered with an exit already pending** (`pending_exit`): **not covered by the probe**; it rests on unit
  tests and on reading the code only. `scheduler.rs`
  `argument_admitted_calls_answer_the_same_before_and_after_a_drain` calls every row on a process that holds
  an exit and checks that it holds one with the same reason after; it calls the BIF's body, not the runtime
  entry (`bifDirect`, `applyMfa`). `rt_calls/tests.rs` `a_pending_exit_stays` enters with an exit
  pending and checks its reason, but by `bifDirect` with `monotonic_time/1`, and by `ApplyMfa` and
  `applyMfaPacked` with an export (`lists:map/2`): none of these rows, and no builtin through the resolver.

Whoever adds a row does the probe, the test and the reading for it first. -/
def f0ArgBuiltins : List (String × String × Nat × List F0ArgPat) :=
  [("erlang", "finish_loading", 1, [.nil]),
    ("erlang", "process_flag", 2, [.atom "trap_exit", .atom "true"]),
    ("erlang", "process_flag", 2, [.atom "priority", .atom "max"]),
    ("erlang", "process_flag", 2, [.atom "priority", .atom "high"]),
    ("erlang", "process_flag", 2, [.atom "message_queue_data", .atom "off_heap"]),
    ("erlang", "process_flag", 2, [.atom "async_dist", .atom "true"]),
    ("erlang", "process_flag", 2, [.atom "monitor_nodes", .atom "true"]),
    ("erlang", "process_flag", 2, [.pair "monitor_nodes", .atom "true"])]

/-- The name `(module, function, arity)` of an argument row. -/
def argRowName (t : String × String × Nat × List F0ArgPat) : String × String × Nat :=
  (t.1, t.2.1, t.2.2.1)

/-- The index (counted from `i`) of the first row of `ts` named `m:f/n`. -/
def argRowFrom (m f : String) (n : Nat) : Nat → List (String × String × Nat × List F0ArgPat) → Option Nat
  | _, [] => none
  | i, t :: ts => if argRowName t = (m, f, n) then some i else argRowFrom m f n (i + 1) ts

/-- The first argument row of `m:f/n` at or after `start` in `f0ArgBuiltins`, if any (a builtin
may have several rows; a call runs when one of them matches). -/
def f0ArgRowFrom (m f : String) (n start : Nat) : Option Nat :=
  argRowFrom m f n start (f0ArgBuiltins.drop start)

/-- The builtin `m:f/n` has an argument row: it runs for some arguments only. -/
def F0ArgBuiltin (m f : String) (n : Nat) : Prop := (m, f, n) ∈ f0ArgBuiltins.map argRowName

instance (m f : String) (n : Nat) : Decidable (F0ArgBuiltin m f n) :=
  inferInstanceAs (Decidable ((m, f, n) ∈ f0ArgBuiltins.map argRowName))

theorem f0ArgBuiltin_iff {m f : String} {n : Nat} :
    F0ArgBuiltin m f n ↔ ∃ pats, (m, f, n, pats) ∈ f0ArgBuiltins := by
  unfold F0ArgBuiltin argRowName
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨m', f', n', pats⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨pats, h⟩
  · rintro ⟨pats, h⟩
    exact ⟨(m, f, n, pats), h, rfl⟩

/-- Pattern `p` admits argument `v` of a call by the process `self`: beamrt's `arg_matches`
(`certified.rs:64-71`) case for case, **for the atoms of the linked atom table**. An atom is compared by
name, through `atomName` (MachEv's `Prog.atomName`, FullSsa's `Runtime.atomNames`), as `is_atom_named`
compares `atom::name`; but `atomName` answers `""` for an id past the table (`Prog.atomCount`), and
`atom::name` knows the atoms made at run time too. A module attribute can hold a name the table lacks
(`encode/mod.rs` `reflection_atoms`, made an atom by `get_module_info`): passed as `process_flag/2`'s flag,
beamrt runs the call and no row here admits it. Nothing is claimed of such a call, nor of the run
from it on (R-RT-BIF-GATE). -/
def F0ArgPat.Admits (atomName : Nat → String) (self : EntityId) : F0ArgPat → FullVal → Prop
  | .any, _ => True
  | .nil, v => v = .nil
  | .atom name, v => ∃ a, v = .atom a ∧ atomName a = name
  | .selfPid, v => v = .pid self
  | .pair name, v => ∃ a x, v = .tuple [.atom a, x] ∧ atomName a = name

/-- Each pattern admits its argument, one pattern per argument (beamrt `row_admits`). -/
def F0ArgPat.AdmitsAll (atomName : Nat → String) (self : EntityId) :
    List F0ArgPat → List FullVal → Prop
  | [], [] => True
  | p :: ps, v :: vs => F0ArgPat.Admits atomName self p v ∧ F0ArgPat.AdmitsAll atomName self ps vs
  | _, _ => False

/-- **The call `m:f(vals)` by `self` is admitted by an argument row** (beamrt `arg_admitted`,
`certified.rs:89-91`: some row of `m:f/length vals` admits every argument). The interface for
`RowSem.bifDirect` / `RowSem.applyMfa` and `gate` (`MachEv.F0BifCall`, ARG-ROW-NOT-IN-ROWSEM closed): a BIF call has a
behaviour when `F0Builtin m f n ∨ F0ArgCall atomName self m f vals`, and fail-stops otherwise. -/
def F0ArgCall (atomName : Nat → String) (self : EntityId) (m f : String) (vals : List FullVal) :
    Prop :=
  ∃ pats, (m, f, vals.length, pats) ∈ f0ArgBuiltins ∧
    F0ArgPat.AdmitsAll atomName self pats vals

/-- Every argument row has one pattern per argument. -/
theorem f0ArgBuiltins_arity : ∀ t ∈ f0ArgBuiltins, t.2.2.2.length = t.2.2.1 := by decide

theorem F0ArgCall.argBuiltin {atomName : Nat → String} {self : EntityId} {m f : String}
    {vals : List FullVal} (h : F0ArgCall atomName self m f vals) : F0ArgBuiltin m f vals.length :=
  f0ArgBuiltin_iff.mpr (h.elim fun pats hp => ⟨pats, hp.1⟩)

/-- The builtins from which beamrt can send `nodeup` / `nodedown` (`dist/control.rs`
`Table::node_event`: `setnode/2`, `create_channel`, and `owner_exited` on what they and
`new_connection` made) are gated: neither name- nor argument-admitted. So is `monitor_node/2,3`
(`bif_apps.rs` `monitor_node`), which sends its caller `{nodedown, Node}` directly, not through
`node_event`. The `monitor_nodes` argument
rows rest on it; admitting one of these breaks this theorem. -/
theorem node_event_sources_gated :
    ∀ t ∈ [("erlang", "setnode", 2), ("erts_internal", "create_dist_channel", 3),
      ("erts_internal", "new_connection", 1), ("erlang", "monitor_node", 2),
      ("erlang", "monitor_node", 3)],
      ¬ (t.1, t.2.1, t.2.2) ∈ f0Builtins ∧ ¬ (t.1, t.2.1, t.2.2) ∈ f0ArgBuiltins.map argRowName := by
  decide

/-- The builtin `m:f/n` is in the F0 fragment. -/
def F0Builtin (m f : String) (n : Nat) : Prop := (m, f, n) ∈ f0Builtins

instance (m f : String) (n : Nat) : Decidable (F0Builtin m f n) :=
  inferInstanceAs (Decidable ((m, f, n) ∈ f0Builtins))

/-- The calls beamrt's resolver sends to the program's own export before the BIF index during the
OTP boot (`beamc_core::abi_names::BOOT_EXPORT_FIRST`, `exports.rs` `boot_export_first`; the Rust
test `boot_export_first_matches_the_lean_list` reads this list). -/
def bootExportFirst : List (String × String × Nat) :=
  [("init", "get_argument", 1), ("init", "get_arguments", 0), ("init", "get_plain_arguments", 0),
    ("code", "get_mode", 0)]

/-- **No boot export-first name is an F0 builtin** (B2): `RowSem.applyMfa` runs a builtin before
the exports, which is the runtime's order in an OTP boot image too, since the names the boot sends
to the export first are none of them. A builtin row added in one of these names fails here. -/
theorem bootExportFirst_not_f0Builtin : ∀ t ∈ bootExportFirst, ¬ F0Builtin t.1 t.2.1 t.2.2 := by
  decide

/-- `erlang:display/1` is an F0 builtin (the call of the certified hello world,
`main() -> erlang:display(hello).`). -/
theorem f0Builtin_display : F0Builtin "erlang" "display" 1 := by decide

/-- The primitives `CallRt Prim` may run (R-RT-ROW-DATA's `ADMITTED_PRIMS`, the A0 mechanism of the F0 builtins): their
serialized opcodes (`beamc_core::encode::serialize_prim`'s return value). The Rust table is
`mach_verify::linear::table::ADMITTED_PRIMS`, compared code by code by
`admitted_prims_match_the_lean_spec`; its readers are the E2 producer (`segprod::rt_row_call`) and
the source side of the pairing (`certcheck_mach::path_check::prim_query_key`). beamrt has no
certified-mode gate on primitives. Admitted in audited batches (SF's
per-opcode differential classes, linked from R-RT-ROW-DATA); a primitive outside the list has no
`MachEv` behaviour. One line per opcode, ascending, `code, -- PrimOp::Variant (owner)`; the
convention is at `ADMITTED_PRIMS`. -/
def primAdmitted : List Nat := [
  2, -- PrimOp::IsFunctionArity (V1b)
  8, -- PrimOp::HasMapFields (P3)
  10, -- PrimOp::UpdateRecord (P4)
  11, -- PrimOp::MapGetElements (P3)
  12, -- PrimOp::MapPutAssoc (P3)
  13, -- PrimOp::MapPutExact (P3)
  18, -- PrimOp::GetException (P2)
  22, -- PrimOp::ReRaise (P2)
  48, -- PrimOp::BsCreateBin (P2)
  49, -- PrimOp::NifStart (V1b)
]

end BeamcProofs.Spec
