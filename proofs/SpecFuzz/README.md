# SpecFuzz: differential tests of the reference semantics

`SpecFuzz/Main.lean` evaluates primitive cases with `Spec.Prim.eval` and nothing else: it
parses cases, prints results and chains the primitives of one `bs_match`. The same cases
run on OTP 29.1.2 and on a beamc-compiled program, each through the Erlang source form that
compiles to the instruction the frontend lowers to that primitive.

| File | Content |
|---|---|
| `corpus/cases.txt` | Seeded corpus: `Id\tPrim\tArgs` (term syntax in `scripts/specfuzz/sfterm.py`). |
| `corpus/otp.txt` | OTP 29.1.2 results (the golden file). |
| `corpus/known_module.tsv` | Module-level spec mismatches accepted by `tools/diff-fuzz/diff_beam.py --known` (seed 20261201, 1080 modules): the executed/skipped counts and, per mismatch, id, OTP, Lean and beamc results, label. |
| `corpus/bif_answers.txt` | OTP 29.1.2's answers to the module-level corpus's BIF calls (`id k mod fun n args… \| outcome`, from `tools/diff-fuzz/bif_oracle.py`). Each answer names its request; the runner reports `ORACLE_DESYNC` when one no longer matches, and a grown corpus leaves `PEND` lines until the loop below extends the file. |
| `corpus/known_module_v1.tsv` | The v1 section (ids from 100000) for `--count 1080 --v1-count 240`, used together with `known_module.tsv` (`--known` twice): its `#SF v1=240` line holds the executed/skipped counts and the skipped ids. It also records OTP/beamc mismatches of programs the runner skips (Lean column `null`), and beamc-only ones (Lean agrees with OTP), labelled with the runtime owner. |
| `corpus/known.tsv` | Open spec discrepancies: id, prim, OTP / spec / beamc results, label. |
| `corpus/switch_golden.tsv` | OTP 29.1.2 output (line count, sha256) of each dense-switch module of `scripts/specfuzz/switchgen.py`. |

Prim keys `bif …` and `guard …` are BIFs the spec leaves to `Runtime.invokeBif`; they are
compared between OTP and beamc only.

```sh
# Regenerate the corpus and the golden file (needs OTP 29.1.2).
python3 scripts/specfuzz/gen.py -o proofs/SpecFuzz/corpus/cases.txt
python3 scripts/specfuzz/run_otp.py proofs/SpecFuzz/corpus/cases.txt -o proofs/SpecFuzz/corpus/otp.txt

# Spec side (from proofs/, with built BeamcProofs.Spec.FullPrim; no OTP needed).
lake env lean --run SpecFuzz/Main.lean SpecFuzz/corpus/cases.txt > SpecFuzz/corpus/spec.txt

# Runtime side: `cargo build --release -p beamc-driver`, `cargo build --profile runtime -p
# beamrt-static` (libbeamrt.a comes from it), and OTP for erlc and stdlib.
python3 scripts/specfuzz/run_beamc.py proofs/SpecFuzz/corpus/cases.txt -o proofs/SpecFuzz/corpus/beamc.txt --chunk 800

# Compare. With --known the exit status is 1 unless the spec disagreements are exactly the
# recorded (id, OTP result, spec result) triples: a new or changed result fails, and so does
# a listed case that now agrees (refresh the list with --write-known after a spec fix).
python3 scripts/specfuzz/compare.py proofs/SpecFuzz/corpus/{cases,otp,spec}.txt \
  --beamc proofs/SpecFuzz/corpus/beamc.txt --known proofs/SpecFuzz/corpus/known.tsv -o diff.tsv
```

**A PR that changes the spec so that recorded cases now agree with OTP removes them from
`known.tsv` / `known_module.tsv` in the same PR**; the lists only shrink. `compare.py --known`
prints the `grep -vP … && mv …` command for the FIXED ids, `diff_beam.py --known` the
`--write-known` rerun.

`python3 scripts/specfuzz/sfterm.py` runs the term codec self-test (every pair of term kinds
compares unequal; malformed maps, bitstrings and floats are rejected).

`scripts/refsem-check.sh` runs both differentials with their `--known` lists (the spec side
against `otp.txt`, and the module-level run below), checks that the OTP it uses is 29.1.2, and
exits non-zero on any new, changed or fixed mismatch (it closed `U-REFSEM-CI`; first green run main `35de4c77`, tha-1).
V5's station health check runs it, at most once a day and when its inputs changed on main (first green
run main `a2a07ed8c`, 12-23); the merge gate, its main backstop and GitHub Actions do not.
Its third part, `bif`, runs the BIF differentials against beamrt below ("beamrt's BIFs").

## Inline-BIF outcomes

`scripts/specfuzz/inlinebif.sh <OTP root>` checks `inlineBifOutcome`
(`BeamcProofs/Opt/FullPassSound/Fold/InlineBifOutcome.lean`), the reference outcome of the 16
BIFs beamc inlines, success and error alike, against OTP. `inlinebif_gen.py` takes every
`bif_answers.txt` answer of those BIFs and adds edge cases (`element` out of range or with a
non-integer index, `hd` / `tl` of `[]` and non-lists, the size BIFs on the wrong type, `trunc` of
integers and non-numbers, `math:sqrt` of negatives, non-numbers and integers too big for a
double, the bitwise BIFs, `div` and `rem` on non-integers and by zero, `bsl` / `bsr` by bignum and
negative amounts including `0 bsl` a bignum, and by 4194239, the last amount below the bound, where
`±1` fit and `±2` raise `system_limit`), all evaluated by OTP (`ibev.erl`; the generator refuses an
OTP whose `OTP_VERSION` is not 29.1.2). `spec_fuzz` evaluates `inlineBif <name>` cases with
`inlineBifOutcome`, and `inlinebif_compare.py` compares the two byte for byte. Both sides render a
returned integer of more than 100000 bits as `I~[-]<bits>:<low 64 bits>:<top 64 bits>` instead of
decimal. The check fails (exit 1) on any MISMATCH, counting a missing or unevaluated result as one,
and (exit 2) on malformed input or when one of the 16 BIFs lacks an agreeing success case or an
agreeing error case.

The same run covers `erlang:'+'/2`, `'-'/2` and `'*'/2` as calls, against `arithBifOutcome`
(`BeamcProofs/Spec/PureBif.lean`): integers around the fixnum, 64-bit and bignum limits, mixed integer and
float operands, non-finite results, integers without a double, wrong operands, and the size limit from both
sides (`2^4194240 - 1` is the largest integer; the term `P<k>:<d>` is `2^k + d`).

It covers `map_size/1`, `is_map_key/2`, `round/1`, `ceil/1` and `floor/1` too, against `typedBifOutcome` (same
file): halves and their neighbours, doubles past 2^52, subnormals and the largest double in both signs; maps with
keys that differ only in type or in the sign of zero, compound keys, a 40-key map, and operands that are no map.

## beamrt's BIFs

`scripts/specfuzz/bifrt.py` answers BIF requests on beamrt: a beamc-compiled program (`bifrt.erl`)
built with and without the optimizer (`opt`, where the 16 inline BIFs become `PrimOp::Bif`, an
inline fast path with a cold call, and `noopt`) evaluates each request as a call whose result is
used (`S`), a tail call (`T`) and through `erlang:apply/3` with the module and function known only
at run time (`A`), six outcomes per request; a call that leaves the process dictionary or the
mailbox changed answers `W`. `bifrt_compare.py` compares each outcome with the expected one and
fails on any mismatch, missing outcome or crash. The one tolerance is the iteration order of a map,
which OTP leaves unspecified (the module level below sorts it too): a `maps:keys/1` or
`maps:to_list/1` result with the expected elements in another order is counted as `order`, apart.
That is a known observable divergence between beamc and OTP 29.1.2, not only a tolerance of the
check: for a map with atom keys OTP lists the keys in atom-index order and beamrt in term order (on
`corpus/bif_answers.txt`, 41 requests, 10 `maps:keys/1` and 31 `maps:to_list/1`, 246 outcomes), so a
program that prints such a list unsorted prints it differently. OTP documents the order as
unspecified.
`refsem-check.sh bif` runs it twice, and one more check:

- `inlinebif.sh <OTP root> --beamrt <beamc build dir>`: the Inline-BIF-outcome cases above, beamrt
  against `inlineBifOutcome` (it closed `U-INLINE-BIF-OUTCOME`; first green run on main `316032df`, tha-1, 84 s);
- every request the module level's BIF oracle answered (`corpus/bif_answers.txt`, plus those
  `bif_oracle.py` added in the same run), beamrt against the oracle's answer, the one the Lean
  runner used (TCB-ORACLE, the `invokeBif` half).
- the three-way resolution check of a dynamic call `M:F/A` (`scripts/bif-resolution.py` on
  `bif-resolution-dump`: the compiler's tables, beamrt's registry and OTP 29.1.2; `R-RT-BIFTABLE`
  in `proofs/README.md`).

## Module level

`tools/diff-fuzz/diff_beam.py` compiles generated modules with OTP, runs them on OTP and as
beamc executables, and runs the same `.beam` bytes through the top-level theorem's source
program (`Top/Pipeline.lean` `SourceOfModules`: the extracted `decode_module` and
`lift_prepare`, `Frontend.literalValues`, `LiftSourceNames.projectModules` and
`canonicalModules`, stepped by `LiftGuard.sourceStep`; `DiffFuzz/BeamRunner.lean`). Each module
is a one-module program; the run is bounded `TracedStep.run`, where the theorem observes
`resumeStep`. `--known` fails on a new or changed mismatch, on a recorded one that is not
reproduced, and when the executed or skipped counts change. The Lean side can run on another
machine:

The runner takes OTP's answers to BIF calls (`SF_BIF_ANSWERS`, see v1 below), in v0 too:
`corpus/bif_answers.txt` holds them for the recorded corpus (v0 and v1 ids alike). Without
it every BIF-calling program ends `PEND`.

```sh
python3 tools/diff-fuzz/diff_beam.py --count 1080 ... --dump-decoded decoded.txt   # Linux
(cd proofs && SF_BIF_ANSWERS=SpecFuzz/corpus/bif_answers.txt \
   lake env lean --run DiffFuzzMain/BeamRunner.lean < ../decoded.txt > ../lean.txt)
python3 tools/diff-fuzz/diff_beam.py --count 1080 ... --lean-out lean.txt \
  --known proofs/SpecFuzz/corpus/known_module.tsv
```

### v1: arguments, send traces, stdlib, OTP as the BIF oracle

`--v1-count N` adds N programs (ids from 100000, their own random stream, so the v0 section
and its known entries do not move). Each entry is `run(Sink, Args…)`: the first argument is a
sink process, and the observed result is `{Result, Sends}` with `Sends` the messages sent to
the sink in order (OTP and beamc: a collector process; the runner: the trace's `evSend`
events to the sink pid). Categories: send loops, branches and sends around exceptions,
first-order `lists`/`maps` calls, a call into a second module, and a private native record of
another module (local and remote field access, update). A program may hold several modules
(`RAW id entry mod1,mod2 args…`; `P` is the sink pid). Fixed programs follow: cross-module native
records (ids from 101000) and receive shapes (ids from 102000: no clause / hit / miss with
`after 0`, `after 5`, a variable timeout, `infinity`; selective, guarded, nested, in a loop),
each with 0, 1 or 3 messages sent to self first, the mailbox drained and reported afterwards.
Twelve more (ids from 106000) get their messages by `erlang:send_after/3` only while they wait: with and without
a timeout, taken, not taken or refused by a guard, behind older messages, in another order than they
came, with a receive marker, and after a wait that timed out. In the runner only a wait's fetch
brings these messages, after a poll that found nothing, so the program goes through a suspended
poll and through `Runtime.wait`'s `arrived`. A timeout racing a message (either order possible, with
different results; a timeout that comes with messages, `timedOut` of a list that is not empty) and
a priority message that comes during the wait are not covered.
Shape programs follow (ids from 103000), added where the mutation test below found
the generators blind: type tests on edge values (`{}`, `[]`, `<<>>`, `<<1:1>>`, `#{}`, `-0.0`,
`''`, a fun; written as guards of an exported helper called through `?MODULE:`, so that erlc
emits test instructions and not BIF calls), `case` and `=` on 3- and 4-tuples, map updates of
existing keys (`=>`, `:=`, and `:=` on a missing key), a receive after a timeout, and
`erlang:get_module_info/1,2` (`module`, `exports`, an invalid key). The runner answers
`get_module_info` from the program's own modules and export tables, the F0 contract
(`Spec/F0Builtins.lean`); OTP's answer is not used for it.

Pure BIFs, and the stdlib functions of `stdlibPure` (`DiffFuzz/BeamRunner.lean`), which the
linkage makes builtins, are answered by OTP itself, except the calls that are values of the
specification (`pureOutcome`, `Spec/PureBif.lean`): those the runner evaluates by the specification
and skips their lines in the answers file, which `refsem-check.sh bif` still uses. The runner answers a call it has no OTP
answer for speculatively and prints a `REQ` line, `tools/diff-fuzz/bif_oracle.py` asks OTP
29.1.2 and appends the answers up to the first wrong speculation, and the runner is rerun
until no `PEND` line is left. A speculative exception halts the run, so a wrong guess never
steers control flow. beamc links the real stdlib (`--tree-shake`). Each answer line carries
the request it answers (`id k mod fun n args… | outcome`); an answer given for another request
(an answers file from another corpus, spec or runner) is reported as `ORACLE_DESYNC`.

What this checks and what it does not:

- The Lean column's BIF results are OTP's answers, for every pure BIF of `supportedBif` that is no
  value of the specification (`pureOutcome`) and the 33 `lists`/`maps` functions of `stdlibPure`, in
  v0 and v1 alike. The spec is checked around
  them: control flow, exception propagation, the order of sends, term construction. Where the
  spec agrees with OTP, it agrees given OTP's BIF answers; the `v1_stdlib_*` programs agree on
  the Lean side by construction and test beamc against OTP.
- The linkage is a test linkage. The top-level theorem's `Linkage.builtin` is the runtime's
  builtin registry (`Top/F0/External.lean`), where `lists`/`maps` are not builtins: beamc
  compiles them from the stdlib. Running the stdlib modules as part of the source program
  is open (most stdlib modules do not project yet).
- `bif_oracle.py` cannot send operands without term syntax (pids, funs, references) to OTP;
  such a request keeps the runner's own answer and is counted as `unverified`.

```sh
python3 tools/diff-fuzz/diff_beam.py --count 1080 --v1-count 240 ... --dump-decoded decoded.txt
cp proofs/SpecFuzz/corpus/bif_answers.txt answers.txt   # extend it when the corpus grows
while (cd proofs && SF_BIF_ANSWERS=../answers.txt \
         lake env lean --run DiffFuzzMain/BeamRunner.lean < ../decoded.txt > ../lean.txt) &&
      grep -q '^PEND' lean.txt; do
  python3 tools/diff-fuzz/bif_oracle.py --lean-out lean.txt --answers answers.txt --otp-bin …
done
python3 tools/diff-fuzz/diff_beam.py --count 1080 --v1-count 240 ... --lean-out lean.txt \
  --known proofs/SpecFuzz/corpus/known_module.tsv --known proofs/SpecFuzz/corpus/known_module_v1.tsv
```

The OTP dispatcher loads a program's modules before calling it (OTP loads modules on first
call, and creating another module's native record needs that module loaded); map iteration
order is unspecified, so the generated programs sort `maps:keys`/`maps:to_list` results.

Stack traces are not compared: the spec's stack trace is always empty while OTP's is the call
stack, and the comparison (`norm_term_for_compare` in `diff_beam.py`) drops the stack of
`{'EXIT', {Reason, Stack}}`. This is the open SPEC-OTP row `STACKTRACE-NIL`
(`proofs/scoreboard/SPEC_OTP_PENDING.jsonl`). The removed F0 hop premise `F0-STACKTRACE` was a different
item: a proof premise of the F0 hop (the hop now matches exits up to their stack trace), not this
differential's scope.

## Inline-BIF check

`SpecFuzz/BifCheck.lean` checks OTP's answers for the BIFs beamc inlines against the Lean
definitions the proofs assume: `BifCallResult` (`Opt/FullPassSound/Fold/BitwiseFacts.lean`) for
`band`/`bor`/`bxor`/`bnot`/`bsl`/`bsr`, and the spec's `Prim.eval` for `div`/`rem`. Its input
(`scripts/specfuzz/bifcheck-gen.py`) is the integer answers of `corpus/bif_answers.txt`, edge
cases and non-integer operands, each evaluated by OTP.

```sh
scripts/specfuzz/bifcheck.sh <OTP 29.1.2 root>   # exit 0: all AGREE or UNCONSTRAINED; 1: otherwise; 2: bad or empty input
```

Verdicts: `AGREE`; `MISMATCH`; `UNCONSTRAINED` (OTP raises, and `BifCallResult` describes
successful returns only); `NOT-EVALUATED` (a left shift of a non-zero operand by more than 2^21
bits: OTP raises `system_limit` for every such case in the corpus; none should reach this verdict,
so it fails the check like `MISMATCH`). An input with no `AGREE` verdict is an error (exit 2). Shifts are computed by
`shift` (`Int.shiftRight`, and the `Nat` power for left shifts), proved equal to
`erlangShiftLeft` by `shift_sound` in the same file. This check is the acceptance test for
moving these definitions and their error paths into `Spec/`, where `UNCONSTRAINED` should become
`AGREE`.

The `element`, `tl`, `byte_size` and `trunc` shape programs (103012-103015) do not test the
spec: on the Lean side these are BIF calls answered by OTP. They test beamc's inlined code
against OTP and the exception control flow around the calls.

## Processes killed by a signal

`kill/sfk.erl` kills a process while it waits in `receive` (with and without `after`, trapping
exits or not) or while it runs a long loop, plus `exit(self(), normal)` and `exit(self(), kill)` (trapping exits or not): `kill/otp.txt` and
`kill/beamc.txt` are its results on OTP 29.1.2 and beamc (equal except a pid). The spec has no
outcome for a process killed by a signal, so the victims' bodies run alone on the Lean side
(`scripts/specfuzz/kill-victims.py`, programs 105000-105005, answers `kill/answers.txt`):
`kill/lean-main.txt` on main, `kill/lean-wait25.txt` with `wait` 25 (receive without `after`).

| Victim | OTP = beamc | Lean |
|---|---|---|
| `receive` without `after` | events [ready]; `killed` / custom reason; `normal` is ignored | blocked after [ready] (main: skipped, opcode 25) |
| `receive ... after` (2000 in `sfk.erl`, 5000 in the victim program) | events [ready]; `killed` | [ready, timeout], returns: the runner times out at once |
| trap_exit, then `receive` | custom: gets `{'EXIT', _, custom}`; `kill`: `killed` | `error:undef` before any event: `process_flag` is not a builtin (main: skipped, opcode 25) |
| long loop | events [a]; `killed` / custom reason, no b | [a, b], returns (one yield) |
| `exit(self(), normal \| kill)` | events [before]; exits `normal` / `killed` (`kill` also when trapping exits) | [before], then `error:undef`: `exit/2` is not a builtin |

Events before the kill agree wherever the spec runs. The outcomes cannot: the runner's world
has one process, `wait` only returns arrived/timedOut/blocked, and `spawn*`, `exit/2`, `link`,
`monitor` and `process_flag` are not builtins of the runner. `exit(self(), _)` is the one
single-process form.

## Code-generation decision points

**Rule: every code-generation decision point has at least one case that selects that path and
executes each of its branches.** A decision point is a place where the compiler picks one of
several lowerings for the same instruction: `switch_opt::select` choosing a dense jump table, a
value table, a binary search table, a compare tree or linear compares; each bit-syntax read
template; each inline BIF fast path. A corpus generated from the source language reaches only
the paths its shapes happen to select. The module-level corpus never produced a `select_val`
with six or more integer keys, so the dense jump table (`switch_opt::jump_table`) was never
selected, and a peephole that dropped the table index (`MovRR s0, key` before `TailJmpInd`,
whose implicit read of `s0` the liveness check did not count) miscompiled every such switch
with smallest key 0 on raw bit-syntax integers and tuple arities without being seen. A new
lowering, or a new condition on an existing one, comes with a generated corpus for it.

### Dense switches

`scripts/specfuzz/switchgen.py` writes one module per switch (350): key source (raw `bs_match`
integer of 8, 16 or 32 bits, signed and little-endian included; plain integer; tuple arity;
atom) x smallest key (0, positive, negative) x 5, 6, 7 or 12 clauses, and the one-hole variants
of 6, 7 and 12. Raw keys also come as a body `case B of <<K:8, _/binary>>`, a parser loop
`loop(<<K:8, R/binary>>, ...)` and an unaligned read after a 3-bit prefix. Each module runs
every key ascending, descending, then shuffled together with the keys outside the table
(smallest − 1, largest + 1, the hole, the width's extremes, and terms of another type).
`scripts/specfuzz/switchdiff.sh` builds one executable per module, so a crash cannot hide the
others, checks OTP's output against `corpus/switch_golden.tsv` and beamc's against OTP's byte
for byte; any difference, crash or compile failure exits 1.

```sh
cargo build --release -p beamc-driver && cargo build --profile runtime -p beamrt-static
scripts/specfuzz/switchdiff.sh <OTP 29.1.2 root> target/release/beamc target/runtime/libbeamrt.a
scripts/specfuzz/switchdiff.sh <OTP 29.1.2 root> target/release/beamc target/runtime/libbeamrt.a --no-opt
```

## Mutation test

The mutation test checks the differential itself: a single-point change of the reference
semantics should be caught by at least one layer. `scripts/specfuzz/mutate.py` holds the
mutations; `scripts/specfuzz/mutate-loop.sh` (run inside `proofs/`) applies each alone,
replaces the proofs it breaks by `sorry` (the runners execute definitions only), and runs the
primitive corpus and the module-level stream; `scripts/specfuzz/mutate-report.py` compares each
mutation's outputs with the unmutated baseline. Mutations are never committed: the loop
restores the sources on any exit, and refuses to start unless `BeamcProofs/` matches the
commit (so an interrupted run is noticed, not built on).

```sh
python3 tools/diff-fuzz/diff_beam.py --count 1080 --v1-count 240 ... --dump-decoded decoded.txt
(cd proofs && DECODED=../decoded.txt bash ../scripts/specfuzz/mutate-loop.sh M00_base M01_add …)
python3 scripts/specfuzz/mutate-report.py proofs/.lake/mut
```

| Mutation | Change | Primitive cases changed | Module programs changed | Module programs changed only before normalisation |
|---|---|---|---|---|
| M01_add | `+` adds 1 when both operands are equal | 4 | 32 | 0 |
| M02_cmp_lt | `<` also holds on equal terms | 44 | 3 | 0 |
| M03_is_tuple | type test `tuple` fails on `{}` | 1 | 0 | 0 |
| M04_tuple_get | `tupleGet` reads 3-tuples reversed | 8 | 2 | 0 |
| M05_map_put | `=>` on an existing key keeps the old value | 75 | 2 | 0 |
| M06_exc_class | raised class `exit` read as `error` | 0 | 3 | 0 |
| M07_catch_exit | `catch` of an `exit` loses the `'EXIT'` wrapper | 0 | 7 | 0 |
| M08_stacktrace | `catch` of an `error` drops the stack trace | 0 | 0 (equivalent: the spec's stack trace is already empty, see `STACKTRACE-NIL` above) | 0 |
| M09_recv_order | messages enqueued in reverse order | 0 | 5 | 0 |
| M10_timeout_reset | a timeout does not reset the mailbox cursor | 0 | 0 (equivalent: erlc always follows `wait_timeout` with `timeout`, which resets it) | 0 |
| M11_select_val | `select_val` skips its first arm | 0 | 17 | 0 |
| M12_bs_signed | signed integer segments matched as unsigned | 14 | 33 | 0 |
| M13_record_vis | record field read ignores visibility | 42 | 15 | 0 |

All 11 non-equivalent mutations are caught; 5 by one layer only, so both layers stay. No mutation changes a
result only before normalisation (`mutate-report.py` "hidden by normalisation": 0 for each).
