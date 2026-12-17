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
`proofs/rt-rows/rt-rows.tsv` (columns `collects`, `suspends`, `may_exit`, `ctx_writes`,
`footprint`, with their `file:line` sources):
* `erlang:get_module_info/1,2` (`beamrt/src/bif.rs` `b_get_module_info`): reads the export table.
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

Closed-world loading (N-CLOSED batch; the three runtime-reconfiguring BIFs `hello`'s OTP boot calls,
measured runs: `load_nif` ×8 (`prim_tty:load/0` ×2, `zlib:on_load/0`, `erl_tracer:on_load/0`, …,
P1 / RC rt-rows), `finish_loading([])` ×1, `system_flag(system_logger, Pid)` ×1). Each is a world effect the oracle answers (an `evBif`);
argument-level admission is a runtime gate (RC, after #1594, V5 ruling), an argument outside it fail-stops
(`fatal::gated`), not a modelled exception. The native code they can reach is N-CLOSED's (TCB).
Admitted by name: `load_nif/2` (its probe clauses below). `finish_loading/1` and `system_flag/2` are admitted
for some arguments only, by the argument rows of RC's per-argument gate (`ARG_ADMITTED`,
`mach_verify::linear::table`; row family §4/§6, no name-only admission), and enter as `RT_ENTRIES` rows (K2's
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
* `erlang:system_flag/2` (`b_system_flag`, `bif.rs:3873`, argument row `[Atom system_logger, Any]`): admitted for `system_logger` only.
  `system_logger::set` (`system_logger.rs:23-31`) swaps the runtime's log target and returns the
  old one (`logger` initially); a receiver that is not `logger`, `undefined` or a local pid raises
  `badarg` (`:28`). The target receives the runtime's own error reports of **other** processes:
  `report_error` skips a report about the receiver itself (`system_logger.rs:76`), so the call
  causes no signal to the calling process; reports from other processes are arrivals (S1 / F2).
  Other flags fail-stop at the gate.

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
  has 9 rows); their row shape and this argument wait for F2's arrival model in the open row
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
-/
namespace BeamcProofs.Spec

/-- `(module, function, arity)` of every builtin F0 may call. -/
def f0Builtins : List (String × String × Nat) :=
  [("erlang", "get_module_info", 1), ("erlang", "get_module_info", 2), ("erlang", "display", 1),
    ("erlang", "halt", 2), ("erlang", "load_nif", 2)]

/-- The builtin `m:f/n` is in the F0 fragment. -/
def F0Builtin (m f : String) (n : Nat) : Prop := (m, f, n) ∈ f0Builtins

instance (m f : String) (n : Nat) : Decidable (F0Builtin m f n) :=
  inferInstanceAs (Decidable ((m, f, n) ∈ f0Builtins))

/-- `erlang:display/1` is an F0 builtin (the call of the certified hello world,
`main() -> erlang:display(hello).`). -/
theorem f0Builtin_display : F0Builtin "erlang" "display" 1 := by decide

end BeamcProofs.Spec
