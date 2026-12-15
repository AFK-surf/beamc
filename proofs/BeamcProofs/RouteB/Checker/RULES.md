# CheckMachSound, rule by rule, and the cut route's obligations (P1; started 2026-12-13, B-reviewed 2026-12-14)

Basis: main `cbb19f8a`. Rust source: `crates/beamc-core/src/certcheck_mach.rs` (functions `path_check::*` and the walk functions above it). Extracted names follow the Rust paths (`certcheck_mach.path_check.check_mach` …), as in B3's `feat/b3-certcheck-extractable` / main `1a4fbc53`. Target: `RouteB/Checker/MachSim.lean:90`, `CheckMachSound.sound`, which unfolds into `Checked machSem` + `Obligations` (`rank` / `start` / `determined` / `step` / `exit_final`) + `ends` + `start`.

"Group" is your three loop classes: **scan**, **build**, **arena** (rewrites the arena).

| # | Rule (obligation) | Extracted function(s) | Reusable as is (lemma — file) | To write | Group |
|---|---|---|---|---|---|
| 1 | Format / structure: `segs.len = cuts.len = contracts.len = cut_rank.len`, cuts sorted, `check_segment` (step indices increase), `locs_sorted` | `check_mach_listed` (header loop), `check_segment`, `locs_sorted` | — | `listed_ok`: on VALID, these equalities hold plus every segment's `next > idx` (later used by the termination of `arms_reach_end` and `next_event`). Mechanical. | scan |
| 2 | **Rank** `RankOk M cutRank p` (`cut_rank` decreases, `len < M`) → `ob.rank` | `path` (`CC_RANK` branch), `cut_rank` | `RankOk`, `rk_step`, `rk_start_lt`, `rk_cross`, `rkMax_*` — `RouteB/CutRank.lean` | `rank_of_path`: on VALID, the `CC_RANK` comparison → `RankOk`. A small lemma on one comparison. **Comparison done (LV): `CertCheck/PathRank.lean` `path_valid`; `RankOk` assembly → walk interface** — on VALID, the src walk's result, and for an `Edge` end the end cut `ec` (`cuts[ec].2` = the path's end block) with `f_blocks = [] → cut_rank[ec] < cut_rank[ci]`; the `RankOk` assembly (`M` above every length, `src` from the walks) is the walk interface's. | scan |
| 3 | **Prefix-determined** (a)(b)(c): same choice, same src progress, end, end cut → `ob.determined` | `path` (`CC_END` ×7), `next_dec`, `arms_reach_end`, `is_prefix` | — (generic L3 only consumes it) | `determined_of_paths`: decisions are read by index from `PathExt.decisions` (no search), and `CC_END` forbids passing a cut. The crux is `arms_reach_end` + `is_prefix` (prefix-free per cut). Medium. **Core done (LV): `CertCheck/ArmsReach.lean`** (`ArmRun`, `arms_reach_end_sound`, `ArmRun.det`); per-path runs and path uniqueness from rule 4 (`TgtCover`); (a) src progress → walk interface. | scan |
| 4 | **Coverage** (decision-tree completeness, gate (a)) → the `∃ p ∈ paths, Extends …` in `ob.step` / `ob.start` | `tgt_cover`, `has_handler`, `handler_step`, `path_of_cut` (B3's loop-free helpers) | — | `cover_complete`: `tgt_cover = VALID` ⇒ for every target arm sequence from a cut there is a path with that prefix. The inner loops are B3's helpers, which have no loops, so they reduce to case analysis. Medium. **Done (LV): `CertCheck/TgtCover.lean` `tgt_cover_sound`** (no handler; per cut: a path, every path's `ArmRun`, every sibling arm listed, paths unique by arms). | scan |
| 5 | **Target walk** (`next_event`: one tgt `MachEvStep` ↔ one `SymStep` row, `subst` / `mem_read` = the last write, disjoint or rejected) → the tgt half of `ob.step` | `next_event`, `subst`, `rebuild`, `memo_*`, `mem_read`, `base_off`, `disjoint`, `is_region`, `apply_writes`, `write_val`, `write_addr`, `reg_get` / `reg_set` / `find_reg` | `DenoteW`, `FlagsW`, `HoldsW`, `Reads.ofState`, `ofExtracted` — `SsaSym/DenoteW.lean` (main). **L1 is writing the per-op `SymStep` soundness** (37 MachOps, branch); `costs_none_of_not_debit` — `Sim/MachToIsa/VerifyRedsSites.lean` | `walk_sound`: the `MState` invariant `HoldsW` over regs / flags / memory versions is preserved by `apply_writes`. `subst` is a memoized rebuild: one invariant `memo ⊆ DenoteW`-preserving. `mem_read`: the latest write at the same `base_off`, earlier ones `disjoint` (needs `disjoint_sound`: modular `base_off` arithmetic). **The largest item.** | arena (subst / rebuild / apply_writes) + scan (find_reg, mem_read, memo_find) |
| 6 | **Barriers** (`finish_barrier`: results rebound, new epoch; `CC_SYNC` pairing with the src barrier) → the barrier case of `ob.step` | `finish_barrier`, `new_epoch`, `tgt_event`, `result_count`, `barrier_key`, `bar_args_ok`, `arg_word` | `barrier_prim`, `barrier_values`, `barrier_failed`, `barrier_prim_same`, `marker_step` — `RouteB/CutBarrier.lean`; `execExt_barrier` — `SsaSym/ExtBarrier.lean` | `barrier_pair`: same `barrier_key` ⇒ same runtime call with equal argument words; after the call both sides agree on the results (new `Fresh` / `CallRet` nodes). | arena (finish_barrier) + scan (key) |
| 7 | **GC** (`apply_gc`: only value nodes survive at roots; `kept` locs unchanged) → the `Gc` case of `ob.step` | `apply_gc`, `is_value_node`, `loc_in` | `isValueNode` — `DenoteW.lean`; GC model: V5's `GCBridge` / `GcPoint` (main) | `gc_sound`: a value node denotes the same `FullVal` after a move (representation up to relocation). Depends on how `MachEv` models GC; align with V5. | arena + scan |
| 8 | **Source walk** (`src_walk` / `src_block` / `src_row` / `src_term`: SSA rows symbolically, `bind_params`, `block_params`) → the src half of `ob.step` (`SrcPlus`) | `src_walk`, `src_block`, `src_row`, `src_term`, `row_left`, `fail_rows`, `bind_params`, `block_params`, `src_val`, `syms` | **Mostly there.** `sound_*` (≈20 row lemmas: `sound_move`, `sound_opRow`, `sound_Add`/`Sub`/`Mul`, `sound_Cmp*`, `sound_tupleGet`, `sound_Cons*`, `sound_const*`, `sound_line`, `sound_redsCheck`) — `SsaSym/Instr.lean`; `float_row`, `guarded_row`, `marker_row`, `EnvInv.*` — `RouteB/CutRow.lean`; `seg_run`, `SymInv.*` — `RouteB/BlockSeg.lean`; `denote_prefix`, `intern_*` — `SsaSym/Arena.lean`, `Intern.lean` | `src_walk_sound`: glue from the extracted `src_row` to the mirror `instrSym` (the mirror ↔ extracted swap, still owed since #973: SsaSym L2 is on the mirror). Small-to-medium per row, plus the swap. | build (block_params, syms) + scan |
| 9 | **Decisions** (`justifies`, `word_rule`, `lit_says`, `tag_rule`, `negate`, `premises`, `lit_of`; word rules W_*) → the branch choice in `ob.step` matches the src condition | `justifies`, `word_rule`, `lit_says`, `tag_rule`, `negate`, `premises`, `lit_of`, `certcheck_word.wexpand` | `NormSound`, `fromTgt_value`, `fromTgt_fails`, `fromTgt_negated`, `const_value` — `RouteB/CutDecide.lean`. B3's L2 rule table (batch 1: 11 rules) is in progress | `rule_sound` per word rule (W_CONST, W_I64_ARITH, W_TERM_ADD/SUB, W_I64_CMP, W_TUPLE_GET, W_CONS_GET, W_UNBOX, W_BOX_SMALL, W_TERM_ORDER, W_EXACT_EQ_IMM, W_TAG_BITS, plus premises): one lemma each, on `DenoteW` + `FullRepr` — **B3's L2 batch** | scan (premises) + arena (wexpand interns) |
| 10 | **Exits** `Return` / `TailCall` / `Unreachable` / `Raise` → `ends` and `ob.exit_final` | `exit_ok`, `raise_ok`, `words_equal`, `end_loc`, `want_word`, `resolve_end`, `resolve_all`, `end_of` | `MachEv.Ends` (main); the `FullSsa` raise row; ERASED-STRIP #1468 (`EndsUpTo`) | `exit_sound`: per kind, equal words ⇒ equal `FullVal` via `FullRepr` (DenoteW). For `Raise`, `(class, reason)` with the trace stripped (now `EndsUpTo`, #1468). | scan + arena (resolve) |
| 11 | **Contracts at cut ends** (`end_loc` over the contract's `(MachLoc, LocMeaning)`) → `C.Contract endCut` in `ob.step` | `end_loc`, `want_word`, `meaning_node`, `loc_node`, `val_expr`, `const_node` | `EnvInv` — `RouteB/CutRow.lean` | `contract_sound`: `Contract c` := every loc holds the word of its meaning (`HoldsW`). The same predicate is used by rule 12. | arena (meaning_node / const_node intern) |
| 12 | **Boot** (`entry_ok` + `start_loc` / `start_facts`) → `start`: the boot state is at the entry cut's contract with `State.initial` | `entry_ok`, `start_loc`, `start_facts`, `fixnum_fact`, `fix_lit`, `mark_readable` | `BootOk`, `regsTyped_of_entryParamsTerm`, `bootOk_of_entryParamsTerm` — `Sim/F0/NarrowAhead.lean` | `start_sound`: `BootOk` ⇒ the entry contract (params in `cArgs`, `Term`). Facts (`ValFact`) are re-checked as literals. | scan + arena (fix_lit) |
| 13 | Work budget (`MAX_WORK_FACTOR`) | `path_code`, `seg_work`, `walk_work` | — | Nothing for soundness: exceeding the budget only rejects. | scan |

## The `Arena` foundation (`ssa_sym.sym.Arena`: `get` / `intern` / `grow`)

**Already stated (mirror, `List Node`)**, in `SsaSym/Arena.lean` and `SsaSym/Intern.lean`:
- `intern_prefix`: the old arena is a prefix of the new one;
- `intern_get`: the returned id gets `n`;
- `getElem?_of_prefix`;
- `denote_prefix` / `denoteFails_prefix`: denotation is stable under growth;
- `intern_index`;
- `intern_wf`.

**Not stated on the extracted `ssa_sym.sym.Arena`** (no Lean lemma mentions it). What soundness needs is small, and the hash table does not have to be correct:
1. `intern_ok`: `intern ar n = ok (id, ar')` gives
   - `ar.nodes.val <+: ar'.nodes.val`;
   - `ar'.overflow = true ∨ ar'.nodes.val[id]? = some n`;
   - if `ar.overflow` then `ar'.overflow`.
   The probe loop only reads `nodes`. It leaves `nodes` alone, or pushes `n`, or sets `overflow`. `grow` only rewrites `table`. Loop invariant: `nodes` unchanged. Termination is not needed, because we reason from `= ok`.
2. `get_ok`: `get ar id = ok x → ar.nodes.val[id]? = some x`.
3. Refinement: `ar.nodes.val.map ofExtracted` is the `WArena` of `DenoteW` (`ofExtracted` exists in `DenoteW.lean`). Then `denote_prefix`, carried over to `DenoteW`, covers every function that only interns.
4. **Overflow — a soundness bug I found while writing this table, and am fixing.** `certcheck_mach.rs` **never reads `ar.overflow`**. `certcheck.rs:409` rejects on it (`REJECT_SIZE`), and so does `certcheck_word.rs:353`, but the Mach checker does not. Once the arena hits `MAX_NODES`, every new node is interned as id 0, so two different expressions compare equal and an invalid certificate can be accepted. It is not reachable in production today, because the certified build does not call `check_mach` yet (it is the cut switch). Fix: `check_mach_listed` / `check_mach` return `REJECT_SIZE` whenever `ar.overflow` is set after a path. I am sending it as a small PR. With that fix, the proof needs only `¬ overflow` at VALID, and from that `nodes[id] = n` for every intern.

Hash-consing uniqueness (no duplicate nodes) is **not** needed for soundness; only completeness and performance depend on it. So all arena-class loops share one frame lemma: "nodes only grows by `intern`". It needs no hash invariant.

## Size estimate (for your calibration)
- **Large**: rule 5 (walk / subst / mem_read; the bulk of the arena-class loops) and rule 9 (B3's word rules, already planned).
- **Medium**: rules 3, 4, 6, 7, 10, 11, 12.
- **Small**: rules 1, 2, 13, and the Arena foundation (items 1–3).
- Rule 8 is mostly reuse, but it waits on the mirror → extracted swap of SsaSym.

## Dependency (22:22): source safety
- W_HDR_ARITY (`TestArity`, `IsTaggedTuple`; #1495) and every fused test whose source side can reach `.malformed` (`FullSsaSpec.lean:114-117`) depend on: **boot clause `SafeFrom` (#1497, P2)**. `CheckMachSound`'s boot clause takes `SafeFrom (resumeStep (FullSsa.step runtime code)) (State.initial …)`; `Inv` is instantiated with `SafeFrom σs` (kept along source steps); discharged at the top by the SafeHop chain's source safety (`hop_noBadAhead`).

## Barrier result node (22:56, P1 ruling for V1b)
- A paired barrier's (CallBif / CallApply / CallDirect) result is the value node `Val(dst)` (`dst` the call's SSA ValId, defined once per cut path; a path that redefines it is rejected fail-closed), not an `Arena::fresh` word: `env[dst] = Val(dst)`, the target's `cret` word is `Val(dst)`. It then survives GC exactly as `Val` does (`is_value_node`). Lean: the barrier step gives `FullRepr (heap after) cret v` with the source's `env[dst] := v` (`BarrierBif.applyMfa_builtin_agrees`), which is `DenoteW`'s `Val` case; no new leaf.

## E2 producer obligations (owed by the production `mach_verify` segment producer; none written yet)
- **E2-PPROP** (23:45, P1 ruling (B) for V1b): a call (BIF / direct / `CallInd` / `Send`) followed by `CmpRI cret, 19` (resolver: `0`) and `Jcc Eq L`, where `L` is exactly `MovRI cret, 19; FrameExit{current frame}; Ret` (a shared propagate label checked the same way), is folded into `Barrier{exit: NONE}`; anything else is not folded (explicit exception arm, fail-closed). Lean: one translation lemma: raised ⇒ the target runs P_prop to `ret` with cret = 19 and the ctx exception fields unchanged (no instruction of P_prop writes ctx); with the Barrier `exit = NONE` clause that is the whole exception-propagation case. `certcheck_mach` reads only the segment (`certcheck_mach.rs:5-7`), so this is the producer's obligation, not the checker's. The census prototype (`machcut.rs` `after_bif_call`) follows the same rule.
- (00:10, V2) MachTree: an `InMem(a, w)` read leaf has `w ∈ {1,2,4,8}`, else `check_segment` rejects (fail-closed): `Memory.readSized` treats any other width as `read64` (`Sim/MachToIsa/Memory.lean:23-27`) while `disjoint` compares the declared width. Rust V1b, Lean `allowedW` V2.
- (00:15) E2-PPROP shape variants: (a) framed `MovRI cret,19; FrameExit{frame}; Ret`; (b) frameless `MovRI cret,19; Ret`, only when the function has no frame (frame = none, no `FrameEnter`); non-cut labels inside the block are skipped (T4: a non-cut label is straight-line code). V1b `segprod` = machcut on hello82 (2347 accepted, identical per function).
- (00:25, V2) Flags in `HoldsM` / `GoodV` are related condition-wise: `∀ c, R'.flagState.condition c = (φ fl).condition c` (flags are only read through `condition`: SetCC, `FlagsVal.cond`); needed because hash-consing reuses a `Sub` node across steps while `FlagsW.cmp` does not constrain `xflags`. `StepEffect.flagsK` (equality) is stronger and fits. `PathVal.loadNarrow` (Opaque narrow load, k ∈ [279773184, +256)) added with `MemLeafOK` (`b38cbbb8`).
- (01:10, V1b) **W_TYPE_SET** replaces W_TAG_BITS / W_HDR_SUBTAG: one table `type_shape(code)` = (immediate tests (mask, imm), boxed subtag set S) per type; true iff an immediate test holds or boxed ∧ subtag ∈ S; false iff all immediate tests fail and (S = ∅ ∨ not boxed ∨ every s ∈ S excluded). Binary/Bitstring not in the table (fail-closed). Lean obligation: one `typeShape` per row agreeing with `TypeTest.check` under `FullRepr`'s boxed cases; RESOURCE_BIN ∈ S(Reference) is sound only if FullRepr maps RESOURCE_BIN objects to `.ref _` or to nothing. hello82: 2375 → 2488.

## E2 interface decisions (01:30, P1 on LV's pattern table)
- (a) `HoldsM.pins`: `R.reg sp = E.spEntry + d ∧ R.reg ctx = E.ctx` (`d` = producer's sp offset, segment data); `StepEffect.regK` excludes sp/ctx; T5 re-establishes pins. Owner V2.
- (b) `Relocated` reflexive (identity collection) so T6's Gc step holds when the stub is not entered. Owner V2.
- (c) T6 Gc clobbers every caller-saved register the stub does not restore, regardless of type (fail-closed). Owner V1b.
- (d) T8 first version: only `ApplyMfaPacked` resolving an F0 builtin (+ `CallInd` / TailMfa); general `CallInd` / `TailJmpInd` stay refused (funs/apply package).
- (e) `E.opaqueOp` defined as the ISA (`ExecX86`) functions (Ror, Bswap, Float*, DivRem), no `OpaqueSem` premise. Owner LV.
- Producer fixes (V1b, fail-closed): `LoadIdx` reads memory (epoch / InMem, not pure Opaque); `DivRem` writes RSP-8/16; `FloatNeg` clobbers scratch; `FrameEnter` / `FrameExit` effects (SP, flags, CSR save/reload, frame words arbitrary).
- (01:55) Heap region in region separation (option A, V1b): an address whose base is the current epoch's heap top `ps.heap0` with offset in [0, bytes allocated this epoch) is disjoint from the stack (`SpEntry` region) and ctx; upper bound from the epoch's HeapCheck / GcAlloc (`heap_top + words ≤ heap_limit`), else fail-closed. Lean (V2): `[heap0, heap0+n) ⊆ [youngLo, heap_limit)` and `MachEv.Separated` ⇒ disjoint from stack / ctx. Needed after E2 fix ⑤ (FrameExit reloads CSRs from save slots): −91 accepts until it lands.
- **E2-ROOM** (02:25, P1 for #1531): T6's `Gc.room` = n only for the exact hot path `Lea t,[heap+n]; Load l,[ctx+HEAP_LIMIT]; CmpRR t,l; Jcc Ugt stub` with stub `GcAlloc` (`MovRI n/8`); E2's T6 lemma concludes `heap_top' + room ≤ heap_limit'` (not taken: the compare; taken: R-RT-GcAlloc). The checker trusts it as it trusts roots / exit / args: segments are E2's (extracted) translation, composed by `segprod_sound` + `check_mach` ⇒ `CheckMachSound`. Owner LV (Lean) / V1b (Rust).
  - E2-ROOM addenda (B, 02:22): (1) **wiring gate**: production calls `check_mach` only on segs computed in-process by `segprod.produce` from the function's Mach code (`cut_sound`'s premise); segments from a certificate or an external file are never accepted; the cut switch-over PR delivers this together with recording `check_mach` acceptance in `CompileSpec`. (2) **SegSound's Gc branch** gives both `Relocated ∨ Relocated.refl` and `heap_top' + room ≤ heap_limit'`: stub not entered → `Relocated.refl` + the compare's bound; entered → R-RT-GcAlloc (`README.md:134`, `exports.rs:837-861`).
- (02:48) Opaque op codes (Ror / Bswap / DivRem / Float*) stay outside `mach_tree_ok`'s allowed set: hello82 has 52 functions containing one, 0 blocked only by them, 0 with them as first reject (DivRem absent: `div`/`rem` go through `CallRt BifDiv/BifRem`). The producer emits them as deterministic opaque nodes. Revisit when they become a blocker.
- E2 producer: #1533 (`feat/v1b-e2` `1a9b0581`, on #1531), aeneas-probe ok on 44 segprod functions; extraction slice pending (must share the CertCheck slice's `ssa_sym` types).
- (03:07) **FLAGS-VAL-NOT-FRESH**: segment well-formedness checked by `check_segment` (fail-closed; on main: `opt_verify/seg.rs:224` calls `flags_shape_ok`, `:419-445` `flags_shape_ok` / `flags_write_ok` admit only NONE, `Sub`, `Add`, `in_flags()`): a write to `Loc::Flags` has value NONE or a non-Fresh node (an old Fresh node returned by `subst` has a fixed φ). Lean: premise of V2's step lemma, discharged from `check_segment` acceptance. Rust V1b.

## Lean obligations from BifCmp / W_TERM_CMP (#1595, 12-14)
- **R-RT-BifCmp (symbolic semantics)**: `TermCmp(exact, a, b, e, n)` denotes `termCmpWord exact (applyWrites ρ (memAt e) (first n writes of epoch e on this path)) (ρ a) (ρ b)`; the runtime row R-RT-BifCmp states that `beamrt_bif_cmp(ctx, a, b, exact)` returns a word whose sign is the term order of the two terms in the current heap (`exact ≠ 0`: `=:=` as 0 / non-zero), and that it neither allocates, collects, raises nor suspends. Lean `PathVal.termCmp` (V2).
- **TAG-EXACT**: two exactly-equal (`=:=`) values have the same primary tag in every representation. Proved from `FullRepr` (V2 / L1). It rests on **bignum canonicity**: an integer in the small range is never represented by a bignum (and a bignum's highest limb is non-zero, `crates/beamrt/src/term.rs` header table). If `FullRepr`'s integer case does not already force this, it is a runtime fact to state as a TCB row (beamrt only builds normalized bignums); P-REPR (README) already records the spec-side gap (1) for `RefinesVal.bignum`. Owner of the decision: V2 (prove from `FullRepr`, or add the row with V5's wording).
- **LIT-NONIMM**: `E.literal n` has primary tag LIST or BOXED, never immediate (LitC #1496 emits immediates as `Imm`; `verify/lits.rs:28,303-306`). Owner LV (T3).
- **E2-T13**: the producer maps `CallRt BifCmp` (stub not folded; `exact` from the preceding `MovRI`) to one step `cret := TermCmp(exact, a, b, e, n)`, flags / other caller-saved := NONE, no epoch change. Owner LV / L1 (Lean), V1b (Rust).
- Scope: #1537 `certified_noCmp` shows today's certified x86 build has no `CallRt BifCmp`, so these obligations serve the cut route only and do not touch the current headline.

## R3 rules (Route B checker, third Rust hand; lead P1)

### D5 `W_TYPE_SET` binary rows (`is_binary` / `is_bitstring`, codes 8 / 9; Lean owner F-A)

**Target shape** (`mach/type_guard.rs` `binary`): boxed tag test, then the header subtag `h = [w - 2] & HDR_SUBTAG_MASK`: `REFC_BIN` ⇒ yes; `HEAP_BIN` ⇒ (bitstring: yes; binary: the size test); `SUB_BIN` ⇒ the match-context test `f = ([w + 14] >> 62) & 1` (`SUB_BIN_OFFSET`, `MATCH_CTX_FLAG_BIT`), `f ≠ 0` ⇒ no, else (bitstring: yes; binary: the size test); any other subtag ⇒ no. The size test is `s = [w + 6] & 7` (`SUB_BIN_SIZE` = the heap binary's bit-size word, `HEAP_BIN_DATA - 1`), `s = 0` ⇒ yes, else no. One `type_shape` row cannot say this (subtags with extra word conditions), so codes 8 / 9 get their own branch of `type_set_rule`; the other rows are unchanged.

**Checker** (`type_set_rule` → `binary_rule`; literals `l` = the decision's premises of its own epoch `ep` plus the decision's own literal, as for every `W_TYPE_SET` row). With `boxed` (`w & 3 = 2` said equal), `h = s₀` (a literal says the header subtag operand, a `Load(w - 2, ep)` read, equals `s₀`), `h ∉ S` (one header operand said different from each of `S`), `flag clear` / `flag set` (a literal says `And(Shift(Shr, Load(w + 14, ep), 62), 1)` equals / differs from 0), `bytes` / `odd bits` (a literal says `And(Load(w + 6, ep), 7)` equals / differs from 0):
- bitstring (9) **true** iff `boxed` ∧ (`h = REFC` ∨ `h = HEAP` ∨ (`h = SUB` ∧ `flag clear`));
- bitstring (9) **false** iff `not boxed` ∨ (`boxed` ∧ `h ∉ {REFC, HEAP, SUB}`) ∨ (`boxed` ∧ `h = SUB` ∧ `flag set`);
- binary (8) **true** iff `boxed` ∧ (`h = REFC` ∨ (`h = HEAP` ∧ `bytes`) ∨ (`h = SUB` ∧ `flag clear` ∧ `bytes`));
- binary (8) **false** iff the bitstring-false cases ∨ (`boxed` ∧ (`h = HEAP` ∨ `h = SUB`) ∧ `odd bits`).
  (`h = SUB` ∧ `odd bits` is false without a flag literal: a match context is not a binary either way.)
Every word read is a `Load` of the literal's own epoch (`word_at` / `header_subtag_of`: `e == ep`).

**NODE-ID self-check.** (1) no new node kind or hash-consing key: the rule only matches `SetCC` / `And` / `Shift` / `Load` / `Imm` nodes the walk already interns, and interns `SetCC` / `And` / `Imm` keys the walk would intern for the same instructions; (2) nothing crosses an epoch: every load is of the decision's epoch `ep`, premises are filtered to `ep` (`premises`, NODE-ID 4); (3) no rebinding, no state change: a pure read of literals; (4) no new kept literal form at boundaries. Fail-closed: any missing literal ⇒ the rule does not justify the decision.

**Lean (F-A), `binaryShape` per code under `FullRepr h w v`** (memory `h.stable`, the words `FullRepr` reads):
1. `w & 3 ≠ 2` ⇒ `v` is not `.bitstring _` (`binary` / `subBinary` give `p + 2` with `p % 8 = 0`; `legacy` gives no bitstring — header / tag injectivity);
2. boxed, header subtag `REFC_BIN` ⇒ `v = .bitstring s` with `s.length % 8 = 0` (`BinRoot.refc`: `ofBytes`);
3. boxed, `HEAP_BIN` ⇒ `v = .bitstring s`, `s.length = [w + 6]` (`BinRoot.heap`, `bits ≤ 64 · n`, `take bits`);
4. boxed, `SUB_BIN`, bit 62 of `[w + 14]` clear ⇒ `v = .bitstring s`, `s.length = [w + 6]` (`subBinary`: `extract off size`); bit 62 set ⇒ `v` is not `.bitstring _` (`subBinary` needs `off < 2^62`; no other constructor has a `SUB_BIN` header);
5. any other subtag ⇒ `v` is not `.bitstring _`;
so `TypeTest.check .bitstring v` / `.binary v` (`s.length % 8 = 0`) agree with the table. Premises: (a) as for every `W_TYPE_SET` row, the loads are of the current epoch; (b) **a match context's flag bit never clears in place**, in two parts (B, 09:01): **R-RT-MATCH-CTX-FLAG-STICKY** (runtime, TCB row): beamrt's writers of a `SUB_BIN` offset word are `heap.rs:2416` `make_sub_binary` (fresh object, flag clear), `prim.rs:588` `start_match` (sets the flag on the object it just made), `prim.rs:546` `mc_set` (writes `pos | MATCH_CTX_FLAG`); none clears the flag. **C-MATCH-CTX-POS-BOUND** (compiled code, a compiler invariant, not a permanent TCB entry: a candidate for a checker rule or lemma): compiled `match_segment.rs:107` `write_offset` writes a fresh object; `hot_path.rs:253` `heap_bs_advance` and `byte_scan.rs:684` `update_scan_context` add a bit count to the flagged word, with positions kept below `MATCH_CTX_FLAG` (`binary_part.rs:84`), so the add never carries into or out of bit 62. Compiled-code writes on the checked path are also in the checker's own memory model (a store before the load makes the load resolve to the stored node, so the rule does not match: fail-closed); both parts are about memory at the epoch's start. Only a match context (flag set) rewrites its size / offset words in place, and on a set flag the rule answers "no" whatever those words say; so a `SUB_BIN` with the flag clear is an immutable sub-binary (its size / offset words are `h.stable`, `FullRepr.subBinary`), and (b) is the only fact about mutation the proof needs (P1, 08:07).

## DERIVE: rule 9 by derivation from a fact set (replaces the per-shape decision rules; R3 statement, 12-15)

Ruling: main control approved mechanism 1 (Fable review `routeb-rules-review.md`) on the oracle measurement of 12-15 09:25 (hello88: 2428 → 2900 derive only → 3032 derive + fork, 0 lost; decisions unblocked: D3 396/456, D4 61/72, D6 73/88). This section replaces rule 9's one-literal shape matching (`justifies` → `word_rule` → `lit_says` per `W_*` code). The word-expansion rows (`wexpand`: `W_CONST`, `W_TUPLE_GET`, `W_CONS_GET`, `W_BOX_SMALL`, `W_SMALL_TAG_AND`, `W_TERM_SUB`, B3's `WexpandRows.lean`) are not decision rules and stay as they are: DERIVE consumes their output (the word of a value in epoch `e`).

### 1. What the checker decides

At a src decision `c` (a `Branch` condition, a fallible row's `Fails` predicate, a switch key compare) with required value `b`, the certificate gives `Decision::Derive { epoch, first, count }`: a derivation `px.steps[first .. first + count]`. The checker replays it over the fact set `Γ` and accepts iff the last step concludes `c = b`. The checker searches nothing except the closed word fragment (§4), which is a decision procedure, not a search over rules.

### 2. The fact set Γ: four sources, two layers

**Word layer, epoch `e`** (facts about `ρ_e`, NODE-ID 4; each a `(SetCC node, polarity)` read as `ρ_e(node) = boolWord(pol)`, Lean `LitTrue ρ_e`):
1. **target literals of epoch `e`** on this path (`ps.lit_at` entries whose epoch is `e`; never a literal of another epoch: a word of epoch `e' ≠ e` may name a moved object);
2. **start literals**: the literals the checker itself makes at the path start from verified data. **Today none**: certificate cut facts are refused (`check_mach_listed`, R3 `f4cf52df`: nothing checked them, `start_facts` read them as literals; latent, unreachable while producers emit no facts).

**Value layer** (facts about values under the src environment `V`; epoch-free, a value does not move):
3. **decided src conditions** of this path: `(cond, b)` for every earlier decision the checker accepted on the path (Lean: `CondIs E cond b`, the decision's own conclusion; `WordPremise::Decided` is this source, now in use);
4. **verified type facts**: `facts.vals[f][v]` of `facts::check` on the stage input, **read by the checker directly, never through the certificate** (Route A's `facts_ok` compares certificate facts with the same result; here the certificate carries none). Lean: the soundness of `facts::check` (owner to be named, see §9).

A derivation step may conclude a fact of either layer; a word-layer conclusion is a fact about `ρ_e` of the decision's epoch `e` only. **Bridging rows** (§3, group R) are the only rows that connect the layers: they relate a value `v` to its word `wexpand(v, e)` in the view of epoch `e` (`FullRepr` / `LaneRepr` under `E.view`, `PathVal`), and every memory word they read is a `Load` of epoch `e` (as `word_at` / `header_subtag_of` today).

### 3. The axiom table

Each row has a Rust id (`AX_*`, one `u16`) and a Lean theorem; **a row whose id has no Lean theorem in the table below is not enabled** (the checker rejects a step citing it). Mechanical check: `scripts/check-axiom-table.py` (new) reads the enabled ids from `certcheck_mach.rs` (`AX_ENABLED`) and this table, and fails when an enabled id has no row here, or its Lean name is not a `theorem` in `proofs/` (`git grep -w "theorem <name>"`); it runs with `check-aeneas-subset.sh` on every PR. Rows whose theorem is still owed are listed with `owed` and stay disabled until the theorem lands. **Every row is a fact about representations or about word arithmetic; no row mentions an instruction or a code shape.**

Group W, words only (no values):
| id | row | Lean | owner |
|---|---|---|---|
| `AX_LIT` | a literal of Γ_e: `ρ_e(SetCC(c, x, y)) = boolWord pol` ⇒ `cond_c(ρ x, ρ y) = pol` | `says_eq_sound` / `says_ne_sound` (`WordSays.lean`), `lit_says_spec` | B3 (exists) |
| `AX_NEG` | `cond_c(x, y) = p` ⇔ `cond_{negate c}(x, y) = ¬p`; swapped operands (`Lt(x,y)` ⇔ `Gt(y,x)` …) | `negate_spec`, `negPairs_sem` (`WordRule.lean`) | B3 (exists) |
| `AX_MASK` | `x & m = v`, `m' ⊆ m` ⇒ `x & m' = v & m'`; `x & m = v`, `x & m' = v'`, disagreeing on `m ∩ m'` ⇒ contradiction (closes the path) | `mask_sub`, `mask_clash` | owed, B3 |
| `AX_AND_ALL` | `(x & y) & m = m` ⇒ `x & m = m` | `and_and_all` | owed, B3 |
| `AX_EVAL` | constant folding of `And` / `Or` / `Xor` / `Add` / `Shift` of `Imm` nodes | `DenoteW` evaluation (`denoteW_imm` family) | B3 (exists) |

Group R, representation (bridging; `w = wexpand(v, e)`, view of epoch `e`):
| id | row | Lean | owner |
|---|---|---|---|
| `AX_TYPE(code)` | type test `code` of `v` ⇔ its row of `type_shape` (an immediate test, or boxed with header subtag in `S`) | `typeShape_sound` (`Sim/ReprRules/TypeShape.lean:313`) | B3 (exists) |
| `AX_BINARY` | `is_binary` / `is_bitstring` rows (D5: REFC; HEAP + `[w+6]&7`; SUB + match-ctx flag + `[w+6]&7`) | F-A's 5 shape lemmas (`Sim/ReprRules/`, with `typeShape_sound`) | F-A (Draft 12:00) |
| `AX_HDR` | `w` boxed: `[w−2] = make_header(HDR_TUPLE, n)` ⇔ `v` is a tuple of arity `n`; subtag / arity from the header and back (`hdr >> 6`). Without a boxed premise only the negative half: `[w−2] ≠ make_header(HDR_TUPLE, n)` ⇒ `v` is not a tuple of arity `n` (if `w` is not boxed, `v` is no tuple at all: `classify`) | `fullRepr_boxed_header`, `hdr_iff`, `classify` (`TypeShape.lean`) | B3 (exists) |
| `AX_FIELD` | `v` a tuple, `w` its word: `wexpand(element i)` = `Load(w + 8i + 6, e)` | `W_TUPLE_GET` row of `wexpand_sound` (`WexpandRows.lean`) | B3 (exists) |
| `AX_WEQ` | Term lane: `FullRepr E.view (ρ_e wa) va` and `FullRepr E.view (ρ_e wb) vb`; then `ρ_e(wa) = ρ_e(wb)` ⇒ `va = vb`, hence `va =:= vb` and `va == vb` (I64-lane equality says nothing here) | `FullRepr.functional` (`Sim/FullReprFacts.lean:304`, main) for `va = vb`; `exactEq_refl` / `compareTerm_refl` (well-formed values) owed | L1 (functional exists; refl owed) |
| `AX_IMM_NE` | Term lane: `wa & 3 = 3` or `wb & 3 = 3`, `ρ_e(wa) ≠ ρ_e(wb)` ⇒ `¬(va =:= vb)`. Rests on the registered rows TAG-EXACT and immediate canonicity (and `RT-NO-LOCAL-EXT`) | `imm_exactEq_iff` (`Sim/ReprRules/TermCmp.lean`, #1686, in the gate train), from `tag_exact` (`:112`), `imm_word`, `exactEq_imm_eq` | L1 (exists with #1686) |
| `AX_TAG_NE` | Term lane: primary tags of `wa`, `wb` differ ⇒ `¬(va =:= vb)` | `exactEq_false_of_tag_ne` (`Sim/ReprRules/TermCmp.lean:117`, main), from `tag_exact` (`:112`); the `(wa ^ wb) & 3 ≠ 0` shape: `xor_and3_eq_zero` | L1 (exists) |
| `AX_IMM_ARITH` | Term lane: `wa & 3 = 3`, `wb & 3 = 3`, words differ ⇒ `¬(va == vb)` (`compareTerm va vb ≠ some .eq`; floats and bignums are boxed, `fullRepr_tag`) | `imm_ne_arith` (`Sim/ReprRules/TermCmp.lean`), owed: `imm_word` on both sides, `compareTerm = some .eq` ⇒ equal for int/atom/nil/pid, `wordU` injective | L1 (L1 10:10; owed) |
| `AX_SMALL_ORD` | `wa & 15 = 15`, `wb & 15 = 15` ⇒ `va < vb` ⇔ `ρ wa <ₛ ρ wb` | `rule_term_order` (`Small.lean:93`) | B3 (exists) |
| `AX_SMALL_ARITH` | both small, no overflow of the word add / sub ⇒ `¬Fails(ADD_TERM / SUB_TERM)` | `rule_term_add_noOvf` / `rule_term_sub_noOvf` (`Small.lean:204/211`) | B3 (exists) |
| `AX_UNBOX` | `w` small ⇒ `¬Fails(UNBOX_I64)` | `rule_unbox` (`Small.lean:99`) | B3 (exists) |
| `AX_I64` | I64 lane: `EQ_I64` / `LT_I64` ⇔ word compare; `ADD_I64` / `SUB_I64` fail ⇔ signed overflow | `rule_sound_W_I64_CMP`, `rule_sound_W_I64_ARITH` (cores) | B3 (exists) |
| `AX_TERMCMP` | `TermCmp(exact, wa, wb, e, n)` sign ⇔ term order / `=:=` (R-RT-BifCmp) | `PathVal.termCmp` | owed, V2 |
| `AX_LIT_TAG` | literal-pool term `n` (src `LitC n`, word `Literal n`): its primary tag is the tag of its value's kind (tuple / map / float / bignum / binary / fun / ref: boxed; cons: list; never immediate) | `classify` + LIT-NONIMM | owed, LV (T3) / B3 |

Group V, values only:
| id | row | Lean | owner |
|---|---|---|---|
| `AX_DECIDED` | `(cond, b)` ∈ source 3 ⇒ `cond = b` | `CondIs` (the decision's own conclusion) | B3 (trivial) |
| `AX_FACT` | `facts::check` says `v : T` ⇒ type test `T` of `v` holds | `facts_check_sound` | owed, §9 |

Every old decision code becomes rows: `W_TYPE_SET` = `AX_TYPE` (+ `AX_BINARY`); `W_HDR_ARITY` = `AX_HDR` + `AX_FIELD` (+ `AX_WEQ` for the field atom); `W_EXACT_EQ_IMM` = `AX_WEQ` + `AX_IMM_NE`; `W_TERM_ORDER` = `AX_SMALL_ORD`; `W_TERM_CMP` = `AX_TERMCMP` + `AX_SMALL_ORD` + `AX_WEQ` + `AX_IMM_NE` + `AX_TAG_NE` + `AX_LIT_TAG` (the `Literal` case); `W_TERM_ADD` = `AX_SMALL_ARITH`; `W_UNBOX` = `AX_UNBOX`; `W_I64_CMP` / `W_I64_ARITH` = `AX_I64`. No second path ("fallback") keeps the old `word_rule`; B3's nine `rule_sound_W_*` proofs are re-cut along these rows (the representation halves, e.g. `typeShape_sound`, carry over unchanged; the `lit_says` shape-matching halves go away).

**Upper bound on the rows.** The table is indexed by: the word operations (`And` / `Or` / `Xor` / `Add` / `Shift` / compares: the fixed `Node` kinds), the term constructors of `FullRepr` (small, atom, nil, pid, port, ref, cons, tuple, float, bignum, binary (3 subtags), fun, export, map, native record: the `HDR_*` subtags plus the immediate tags, ≤ 16 + 4), the src type tests (`TypeTest`, 17 codes), the compare kinds (`OP_CMP + 0..5`, 6) and the src fallible primitives (`OP_*` with a `Fails` form: ADD/SUB_TERM, UNBOX, ADD/SUB_I64). So #rows ≤ |word ops| + |type tests| + |constructors| + |compare kinds| × |{WEQ, IMM_NE, TAG_NE, IMM_ARITH, SMALL_ORD, TERMCMP}| + |fallible prims| — about 60 at most, set by the term representation, the SSA instruction set and the ISA, not by any program. A new row is admitted only for a new constructor, type test, compare kind or fallible primitive, or a new runtime entry (TERMCMP-like), and only with its Lean theorem.

### 4. The word fragment (no certificate)

For one word node `x` and constants: the checker collects from Γ_e the facts `x ⋈ k` (`⋈` ∈ `=`, `≠`, `<ₛ ≤ₛ >ₛ ≥ₛ`, `<ᵤ ≤ᵤ >ᵤ ≥ᵤ`; either operand order) and `x & m ⋈ v` (through `AX_MASK`), and decides `x = k`, `x <ₛ k`, `x <ᵤ k`, `x & m = v` by: a signed interval `[slo, shi]`, an unsigned interval `[ulo, uhi]`, the set of excluded points; an excluded point at an interval end moves the end inward (bounded: at most |excluded| moves); an empty interval closes the path (`⊥`). It is complete for these forms and nothing else. Lean: `wordFrag_sound` (one theorem: if every collected fact is true of `ρ_e x`, the answer is true of `ρ_e x`), owner B3.

### 5. Derivation format and replay

`Step { row: u16, args: [u32; 3], k: u64 }`. The checker computes the step's conclusion from the row and its arguments (node ids, a constant), checks each premise the row needs is in Γ or concluded by an earlier step of the same derivation, and appends the conclusion. Conclusions are word facts `(SetCC(c, x, y), pol)` of epoch `e` (interned with the walk's own keys) or value facts `(cond node, b)`. A derivation is local to one decision (nothing it concludes outlives the decision, except the decision itself, which enters source 3). Length bound: `MAX_DERIVE_STEPS` per decision (a work budget, `MAX_WORK_FACTOR`; exceeding it rejects). Lean: `derive_sound`, by induction on the steps, from the rows' theorems (one theorem, written once), owner B3 / P1.

### 6. The src fork (only where Γ decides nothing)

When neither `c` nor `¬c` is derivable at a src `Branch` (a `Branch` only: no fork at a fallible row or a switch), the certificate may give `Decision::Fork { merge }`. The checker:
1. walks **both** arms, each with its assumption (`c` resp. `¬c`) added to source 3, through **pure rows only** (no barrier, no `Gc`, no exit, no raise: the first event or exit refuses the fork), deciding every condition inside by derivation (no nested fork), up to `MAX_FORK_BLOCKS`;
2. requires both arms to enter the same block `merge` with **the same block-parameter binding, node by node**, and the src environment (`ValId → node`) at `merge` equal to the one before the fork on every value the fork did not define (values an arm defines are not live at `merge`: they do not dominate it);
3. continues along the certificate's arm; at `merge` it **cuts source 3 back to its state before the fork** (both assumptions and every fact derived from them are dropped); a path that ends or meets an event before `merge` is refused.
Nodes the arms interned stay in the arena; after `merge` no location refers to them (the binding and environment are equal and contain none of them). Lean: `fork_sound`: both arms are checked and merge with equal bindings, so for whichever arm the source actually takes, the state after `merge` is the checked one; it stays inside the source walk (`Obligations.determined` is indexed by target choices, and a fork adds no target path). Owner: to be named (P1 / LV), see §9.

### 7. NODE-ID self-check

1. **A node means one thing.** No new node kind. Derived word facts are `SetCC` nodes interned with the walk's key (`cond`, operands), so a derived fact node equals the node the walk would build for the same compare; value facts reuse the src condition nodes (`Op` / `Fails`) as `instr_sym` builds them, whose keys already include the result lane (`OP_BOX_BOOL` stays distinct).
2. **Moves end an epoch.** Γ_e holds only literals of epoch `e` (clause 4); every word a bridging row reads is `wexpand(v, e)` or a `Load` of epoch `e`; value-layer facts (sources 3, 4) are about values, which do not move. Nothing derived is carried across a boundary: derivations are per decision, and only `(cond, b)` (value layer) enters source 3.
3. **Dead nodes are never read.** Rows read words through `wexpand` (which keeps every value leaf, `value_leaves_kept`) and live literals (`LiveSub` / `LitsLive`, as `RuleSound` today); a fork's arm-local nodes are unreachable after `merge` (§6.2).
4. **Literals are facts about their epoch.** No new kept literal form at a boundary: the boundary filter (clause 4 (a)/(b)) is unchanged; DERIVE reads, it does not keep.

### 8. Where each measured class lands
- D3: `AX_HDR` (header ≠ hdr ⇒ `is_tagged_tuple` false, by cases on boxed), fork for the undecided header branch; the remaining 45 (true without a boxed literal) need source 4 (`ValFact::Tuple`).
- D4 / U2: switch keys become word equalities (`AX_WEQ` / `AX_IMM_NE` on `Imm` key words) decided by the word fragment in any target order; U2 (TupleArity switch) additionally needs `src_switch` to read a TupleArity key as `AX_HDR`; measured after landing, no special case (P1 09:24).
- D5: `AX_BINARY`. D6: `AX_WEQ` / `AX_IMM_NE` / `AX_IMM_ARITH` with two premises. D7: `AX_LIT_TAG` (and the inline immediate-tuple compare is a derivation from `AX_HDR` + `AX_FIELD` + `AX_WEQ`, not a row). S4: not here (src `CallBif` expansion by K2's entry rows), measured after landing.

### 9. Owners to name (P1)
- `facts_check_sound` (`AX_FACT`, source 4): the soundness of `facts::check` (Route A uses its result through `facts_ok`; is there a Lean statement already?).
- `fork_sound` (§6).
- `derive_sound` (§5), `wordFrag_sound` (§4), the owed rows of §3.
