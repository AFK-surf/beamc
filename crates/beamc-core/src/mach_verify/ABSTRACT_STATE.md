# Selection checker: shared abstract state (S1–S3)

The selection side now goes through the symbolic co-execution / cut engine (lead ruling
2026-12-11 13:18): per-class templates are dropped except `TailCallDirect`. What stays from the
template work is the abstract state below. It is the input for the Mach-side fields of the
engine's `SymStep` format (`opt_verify/seg.rs`) and for the Mach-side producer (`mach_verify`,
E2): abstract values are SSA-name terms, memory writes are an explicit list, flags are a
relation over abstract values. Owner of this document: V2.

### S2: Bool values and comparison flags (group B; owner of the implementation: Front B)

- `Av::Val(v)` keeps meaning "the representation of SSA value `v` under its type". A Bool
  value is the 0/1 word of `LaneRepr .bool`, so no new `Av` constructor is needed for a Bool
  held in a register or slot. `ValType::Bool` leaves `uncovered_reason`'s type filter.
- `Flags` gets one variant, `Flags::Cmp { a: Av, b: Av }`: the machine flags are those of
  comparing the words `a` and `b`, as set by `CmpRR` / `CmpRI` (`b = Imm`). There is no `TestRI`
  in `MachOp`. Derived words, such as the tag tests' `AluRI And d, mask; CmpRI d, k`
  (`equality_tests`, `type_guard`), are not represented in `AState`. A template matches such a
  sequence as one whole *test pattern*, and Lean has one lemma per test pattern; whether `And`
  sets flags (`env.logicFlags`) is part of that lemma. A symbolic checker can add derived words
  later.
- Invariant: whenever `st.flags` is `Cmp { a, b }`, `MachRel`'s flag component says exactly
  that (Lean: `FlagsRel`).
- How it coexists with the existing variants (`matcher.rs` `Flags`):
  - `Reds` (after `RedsSub`) and `Probe` (after the stack-probe compare) stay as they are.
  - `CretZero` is `Cmp { a: Res, b: Imm(0) }`, and the S2 PR replaces it by that. Its users
    (`CmpCretZero`, `JccCold` after a call) then read `Cmp`, and the Lean lemmas that name
    `CretZero` are restated, with no change of meaning.
  - An op that writes flags and is matched by none of these patterns sets `Flags::None`, as
    today.

### S1: fused test-and-branch templates (group B)

- A fused form covers an instruction `k` together with its block's terminator. Its condition is
  the selector's `fused_block_instr`: `k` is the last semantic instruction of block `b`, it
  defines a Bool `v`, `b`'s terminator is `Branch { cond: v }`, and `total[cond] == 1`, so `v`
  has no other use and is not live out.
- New `classify_fused(f, b) -> Option<Form>`. The matcher, walking block `b`, asks it first.
  On `Some`, instruction `k` gets no template of its own, and the fused template is matched at
  the terminator. `v` is never materialised, and it occurs in neither `E(then)` nor `E(else)`.
- Template shape: a **test chain**. It starts with `Moves`, followed by any number of
  `[test pattern, JccEdge(cond, then | else)]` steps, and ends with `Edge`
  (fall-through / `Jmp`) or `JccCold`.
  - Each `JccEdge` decides, from `st.flags` at that point and `cond`, the value of `v` that the
    taken edge stands for, and compares the state with `E(then)` or `E(else)`.
  - This covers three shapes: `CmpRR; Jcc Eq`; the `equality_tests` chains with several exits;
    and the cold `BifCmp` path (`Label slow; CallRt BifCmp; CmpRI cret, 0; Jcc Eq -> then;
    Jmp else`).
  - Edges never enumerate paths.
- **Materialised `v`** (several uses, or live out): `Prim` followed by `SetCC` gives `v` as
  `Av::Val(v)` under S2. This is its own template, so the multi-use case is not left
  `Uncovered`.
- **Order of work**:
  - The first slice is `Cmp.EqExact` in its immediate shape (`small_before`: `CmpRR; Jcc`) and
    its constant-immediate-tuple shape.
  - The general shape needs the `CallRt BifCmp` runtime row, which is `unmodeledRow` in
    `abiTable` today. V2 drafts `R-RT-BifCmp` and C2 audits it.
  - `TypeTest.Tuple` / `IsTaggedTuple` / `TestArity` read the header word (`Load`), so they wait
    for group C's field-read lemma.
- Lean: one lemma per (fused form, test pattern). The source takes the `Prim` step and then
  the `Branch` step; Mach runs the test chain. The bridge is `FlagsRel` plus the `PrimOp`'s
  spec (`FullPrim`).

### S3: heap writes, heap budget and allocation (group C; owner of the implementation: B3)

- `AState` gets three new fields:
  - `hp: Av`: the abstract value of the pinned heap-top register `ri.heap` (x86-64 r13,
    AArch64 x26; `mach.rs` `RegInfo`). Its value is already part of `regs[ri.heap]`; `hp` names
    it. Across a runtime call the runtime keeps the heap top in `ctx` (`CTX_OFF_HEAP_TOP`) and
    the thunk reloads the register, so after the call it is `Unknown` (see below). Its new constructor
    `Av::HeapTop(words: u32)` means "heap top at the last `HeapCheck`, plus `words`".
  - `avail: u32`: words guaranteed free by the last `HeapCheck` (fast path: the
    `heap_top + need <= heap_limit` compare, otherwise the cold GC call). Allocation templates
    require `avail >= size` and decrease it. A runtime call or yield resets it to 0, and also sets `hp := Unknown`
    and `writes := []`: a collection moves the young generation, so old `HeapTop` offsets mean
    nothing afterwards. Values already given as `Val` are kept by the existing root-relocation
    obligation. The `HeapCheck` cold path's rejoin is the same case: after the meet,
    `hp = HeapTop(0)`.
  - `writes: Vec<(u32, Av)>`: words written at `HeapTop(off)` since that `HeapCheck`, as
    (word offset, abstract word).
- `MakeTuple` / `MakeCons` templates (selector order, `mach.rs` `MakeCons`: `Store [hp+0]`,
  `Store [hp+8]`, `Lea d, [hp+tag]`, `AluRI Add hp, size`):
  - **Writes are confined to the current allocation.** A store may only write
    `[hp_cur, hp_cur + size)`, where `hp_cur` is the current `HeapTop`. After the bump no store
    may write a lower offset. `writes` holds only the current allocation and is cleared at the
    bump; finished objects are remembered by their `Val`.
  - **When `dst` becomes `Val`.** After the `Lea`, the register holds `HeapTop(off) | tag`, not
    yet `Av::Val(dst)`: the object is still outside `heapView`, which reads only
    `[youngLo, hp)`. It becomes `Av::Val(dst)` only once `AluRI Add hp, size` has moved `hp`
    past the object's end, with every word of the object in `writes`. If `hp` has not passed the
    object's end when the template ends, the template is rejected.
  - **Header and alignment.** The header word must be exactly the `Imm` of
    `makeHeader hdrTuple n` with `n < 2^58` (cons: no header). `hp` stays 8-aligned (an existing
    invariant, cited in the lemma: `FullRepr` needs `p % 8 = 0`). `stack_alloc: true` is
    rejected; it is off in the certified build.
  - **Obligation (Lean).** `FullRepr (heapView arch prog s') word (tuple / cons of the args)`,
    from B3's `Sim/FullReprAlloc.lean` (`WordsAt`, `FullRepr.alloc_tuple` / `alloc_cons`,
    `MachEv.heapView_le_bump`) and `heapView_write_outside`. Together these cover the whole
    "write `[hp+k]`, then bump" sequence. The writes stay inside `[heap_top, heap_limit)`
    (`Separated`, `OffSeparated`).
- `TupleGet` / `ConsHead` / `ConsTail` templates: `Load dst, [LOC(t) + off]`, where `off` is
  the field's untagged byte offset; the result is `Av::Val(dst)`. The shape of `t` comes from
  the source's safety, not from the checker. Lean: B3's field-read lemma (if `w` represents a
  tuple `vs`, then `mem (p + 8 + 8i)` represents `vs[i]`), after 19:00.
- `HeapCheck` template: fast-path compare and `JccCold(GcAlloc)`. The cold fragment is a
  runtime call with roots (the existing call obligations), and it rejoins with a meet. After the
  template, `avail = need` and `writes` is empty.
- **Meet** (`matcher.rs` `meet`, at a cold fragment's rejoin): `hp` survives only if equal on
  both sides (else `Unknown`); `avail` takes the minimum; `writes` survives only if equal on both
  sides, else the meet fails (`None`), because a half-written object cannot rejoin. After a
  `HeapCheck` cold path both sides are `hp = HeapTop(0)`, `avail = need`, `writes = []`.
- Symbolic reuse: `writes` is the symbolic memory of the young generation since the last GC
  point; `HeapTop(off)` is a symbolic pointer.

### Not in this round

- S4 (second hop beyond the top frame, non-tail calls): V2, after the certified-build wiring.
- S5 (exception landing edges): after C1a/C1b.
- S6 (match-context register webs).
