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
-/
namespace BeamcProofs.Spec

/-- `(module, function, arity)` of every builtin F0 may call. -/
def f0Builtins : List (String × String × Nat) :=
  [("erlang", "get_module_info", 1), ("erlang", "get_module_info", 2), ("erlang", "display", 1),
    ("erlang", "halt", 2)]

/-- The builtin `m:f/n` is in the F0 fragment. -/
def F0Builtin (m f : String) (n : Nat) : Prop := (m, f, n) ∈ f0Builtins

instance (m f : String) (n : Nat) : Decidable (F0Builtin m f n) :=
  inferInstanceAs (Decidable ((m, f, n) ∈ f0Builtins))

/-- `erlang:display/1` is an F0 builtin (the call of the certified hello world,
`main() -> erlang:display(hello).`). -/
theorem f0Builtin_display : F0Builtin "erlang" "display" 1 := by decide

end BeamcProofs.Spec
