# Adding a template class to the linear checker

This is the procedure for adding one template class (one SSA form, or one fused group of forms)
to `mach_verify::linear`, together with the Lean side it needs. Several lines of work add
classes in parallel. Each class is a separate PR that touches the files listed here and nothing
shared beyond them. A change to the shared matcher state (`AState`, `Av`, `Flags`) follows the
interface section at the end, whose owner is V2.

Coverage is always counted against the closed set: every variant of `SsaInstr`, `PrimOp`
(with `TypeTest` / `CmpOp` split), `SsaTerm` (with `SwitchKind`), `ValType` and `LitNode`, plus
the structural items. That gives about 132 classes, 9 of them covered by F0. The OTP corpus
only orders the work.

## 1. Rust: the table entry (`table.rs`)

1. Add a `Form` variant, its `form_index` and `form_label`, and bump `FORM_COUNT`.
2. Add a `Template { form, elems, note }`. `elems` is the op sequence the selector emits, in
   `Pat`s. Add a new `Pat` only when no existing pattern describes the op. A `Pat` that moves data
   belongs in `Moves`; do not give it a pattern of its own.
3. `note` states, in one line, the synchronisation obligation of each sync pattern: what holds in
   which register, slot or `X(i)`, and what holds afterwards. It is the informal statement of the
   Lean template lemma and must say the same thing.
4. The template describes the selector's output **after** peephole, layout and regalloc, which
   is the Mach that is encoded. Read the selector's arm (`mach.rs` `sel_instr` / `sel_term` /
   `sel_prim` ...) and the peephole rules that can touch these ops. The CI gate
   "peephole on/off verdicts identical" must stay green.

## 2. Rust: the matcher (`matcher.rs`)

1. **`classify_instr` / `classify_term`.** Return `Some(form)` exactly when the form's side
   conditions hold: operand value types, callee signature, arity bounds, and the absence of
   match-context parameters. These conditions must be decidable from the SSA function and the
   lowered program alone. Anything outside returns `None` (`Uncovered`). Never accept by default.
2. **`step`.** One arm `(Pat::X, MachOp::Y { .. })` per new pattern. A sync pattern checks its
   obligation on `Walk.st` and fails with a named `why` (`Mismatch`). Cost stays O(1) per op;
   anything bounded by a constant goes through `steps` / `budget`.
3. **`is_sync_op`-style whitelists** (the op kinds a `Moves` run must stop at) get the new op
   kinds.
4. **`uncovered_reason`** and the bench's `instr_class` / `term_class` get the same split as
   `classify_*`, so that the closed-set table counts the class.
5. **Aeneas subset.** The `AGENTS.md` rules apply: index loops, no closures, no early return in
   loops, no `Vec::pop`. Check with `bash scripts/check-aeneas-subset.sh`; before the slice is
   extracted, also run `python3 scripts/aeneas-probe.py`.
6. **Tests** (`linear/tests.rs`): one accepted sample per selector shape; one `Mismatch` per
   sync obligation (drop a move, swap an operand, wrong callee or label); one `Uncovered` per
   side condition.

## 3. Lean: the template lemma

- **File**: `proofs/BeamcProofs/Sim/F0/<Form>.lean`. Models: `Return.lean`, `Raise.lean`,
  `TailMfa.lean`, `Jump` in `HopRows.lean`.
- **Statement**: from the block-entry or cursor state that `MachRel` gives at the form's
  boundary, every `MachEv` run of the template's ops (`Run`, deterministic `Det`) reaches the
  next boundary or terminal. The facts it establishes there are what `note` says. Source-side
  facts the form needs (for example "`t` is a tuple of arity > i" for `TupleGet`) come from the
  source's safety (`SafeFrom`: a stuck source step is excluded). They are not checker facts.
- Moves go through `Moves.lean`; local ops through `Det.lean` (`step_local` / `step_localK`, the
  latter for stores, with their `OffKeep`); runtime calls through `FinishMach.lean`
  (`MFlight.atCall`, `RowSat`).

## 4. Lean: the second-hop row (`HopRows.lean` style)

- Add `flight_<form>`. It takes `At ... s t fc` and the row (`RowOk` mirror), and returns
  `HopFlight ... (rank, b) s t owed` up to the next boundary: `MFlight.ofRun*` over the
  template run, then `ih` (same function, smaller rank) or `Completes` (when the source took a
  step).
- Wire it into `boundary_flight`'s case split (`Hop.lean`).
- `Guard` must be kept along the way: `CallSiteOk` at runtime calls, `OffInMem` /
  `OffSeparated` (`OffKeep`), and `LandingVal` at a stop.
- The `RowOk` mirror is the `Cert.WellFormed` field that `linear_check` acceptance gives for
  this form (VERIFY-LINEAR-ROWS).
- **No new trusted premise.** A fact that cannot be proved becomes a named OPEN row in
  `proofs/scoreboard/*.jsonl`, reported in the PR.

## 5. Bench: the closed-set table

`verify-selection` prints one row per closed-set class: count in the corpus (0 included), and
whether the class has a template. When the class's `Form` lands, flip its "has a template" flag
in the bench's class list. The exhaustive `match` (no wildcard) makes a new IR variant a compile
error until it is classified.

## 6. Acceptance (every class PR)

```sh
cargo test -p beamc-core mach_verify && cargo clippy -p beamc-core --all-targets -- -D warnings
bash scripts/check-aeneas-subset.sh
# OTP 29.1.2, certified mode (no optimizer), all three targets:
CERTIFIED=1 ALL_REASONS=1 target/release/verify-selection --threads $(nproc) /tmp/otp/lib/*/ebin/*.beam > allr.tsv
python3 analyze.py allr.tsv          # accepted / uncovered / mismatch per target
CERTIFIED=1 target/release/verify-selection --mutate 2000 --threads $(nproc) /tmp/otp/lib/*/ebin/*.beam
bash proofs/scripts/audit.sh         # full Lean build, standard axioms only
```

Report in the PR, per target and before/after (absolute numbers and %):
- accepted functions;
- Mismatch, which must be 0;
- accepted mutants, which must not exceed the base;
- the closed-set row of the class;
- new OPEN rows.

## 7. Shared matcher state: interfaces (owner V2)

These are the S1–S3 extensions the classes of groups B and C need. They are written as
symbolic terms over SSA names, so that a symbolic co-execution checker can reuse them unchanged
(abstract values are SSA-name terms, memory writes are an explicit list, flags are a relation
over abstract values).

### S2: Bool values and comparison flags (group B; owner of the implementation: Front B)

- `Av::Val(v)` keeps meaning "the representation of SSA value `v` under its type". A Bool
  value is the 0/1 word of `LaneRepr .bool`, so no new `Av` constructor is needed for a Bool
  held in a register or slot. `ValType::Bool` leaves `uncovered_reason`'s type filter.
- `Flags` gets two variants:
  - `Flags::Cmp { a: Av, b: Av }`: the machine flags are those of comparing the words `a` and
    `b`, as set by `CmpRR` / `CmpRI` (`b = Imm`);
  - `Flags::Test { a: Av, mask: u64 }`: the machine flags are those of `a & mask`, as set by
    `TestRI` (tag tests).

  Invariant: whenever `st.flags` is one of these, `MachRel`'s flag component says exactly
  that (Lean: `FlagsRel`). Any op that writes flags and is not one of these sets
  `Flags::None`.
- Lean: `LaneRepr` already has `.bool`. Add `FlagsRel (Flags.cmp a b) m` and
  `FlagsRel (Flags.test a mask) m`, stated with `MachStep`'s existing flag effect of
  `CmpRR` / `CmpRI` / `TestRI`.

### S1: fused test-and-branch templates (group B)

- A fused form covers an instruction `k` together with its block's terminator. Its condition:
  `k` is the last instruction of block `b`, it defines a Bool `v`, `b`'s terminator is
  `Branch { cond: v }`, and `v` has no other use and is not live out.
- New `classify_fused(f, b) -> Option<Form>`. The matcher, walking block `b`, asks it first.
  On `Some`, instruction `k` gets no template of its own, and the fused template is matched at
  the terminator.
- Template shape: `[Moves, <test pattern(s)>, JccEdge(cond), Edge-or-JmpEdge, Barrier]`.
  - `JccEdge(cond)` checks that `st.flags` together with `cond` decides "`v` = true" for the
    test the form names (one entry per `PrimOp` test kind and `CmpOp`), and compares the state
    with `E(then)` / `E(else)`. Fall-through goes into the other edge, as `Edge` does today.
  - Edges never enumerate paths.
- Lean: one lemma per fused form. Source: `Prim` step, then `Branch` step. Mach: test op(s)
  then `Jcc`. The bridge is `FlagsRel` together with the `PrimOp`'s spec (`FullPrim`).

### S3: heap writes, heap budget and allocation (group C; owner of the implementation: B3)

- `AState` gets three new fields:
  - `hp: Av`: the abstract heap-top register value. Its new constructor
    `Av::HeapTop(words: u32)` means "heap top at the last `HeapCheck`, plus `words`".
  - `avail: u32`: words guaranteed free by the last `HeapCheck` (fast path: the
    `heap_top + need <= heap_limit` compare, otherwise the cold GC call). Allocation templates
    require `avail >= size` and decrease it. A runtime call or yield resets it to 0.
  - `writes: Vec<(u32, Av)>`: words written at `HeapTop(off)` since that `HeapCheck`, as
    (word offset, abstract word).
- `MakeTuple` / `MakeCons` templates:
  - the stores of the header and fields go into `writes`;
  - the tagged pointer `HeapTop(off) | tag` becomes `Av::Val(dst)` once every word of the
    object is in `writes` with the right `Av::Val(arg i)` (header word: an `Imm`);
  - obligation (Lean): `FullRepr (heapView arch prog s') word (tuple / cons of the args)`, from
    B3's `heapView_write_outside` and `FullReprFacts`, and the writes stay inside
    `[heap_top, heap_limit)` (`Separated`, `OffSeparated`).
- `TupleGet` / `ConsHead` / `ConsTail` templates: `Load dst, [LOC(t) + off]`, where `off` is
  the field's untagged byte offset; the result is `Av::Val(dst)`. The shape of `t` comes from
  the source's safety, not from the checker. Lean: a `FullRepr` field-read lemma (B3).
- `HeapCheck` template: fast-path compare and `JccCold(GcAlloc)`. The cold fragment is a
  runtime call with roots (the existing call obligations), and it rejoins with a meet. After the
  template, `avail = need` and `writes` is empty.
- Symbolic reuse: `writes` is the symbolic memory of the young generation since the last GC
  point; `HeapTop(off)` is a symbolic pointer.

### Not in this round

- S4 (second hop beyond the top frame, non-tail calls): V2, after the certified-build wiring.
- S5 (exception landing edges): after C1a/C1b.
- S6 (match-context register webs).
