# CUT-RT-EVIDENCE: the MachEv row check on certified images

`SCOPE-CUTSWITCH` (#1923): a `--cut-switch` image reaches runtime rows that the strict build's images do not. `cutrt.sh`
measures those rows on images the certified driver wrote. It builds small programs with `beamc --certified`, strict and
with `--cut-switch`, probes a twin of each image whose `PT_LOAD` segments `twin_gate.py` found equal to the certified
image's, and has `check.py` judge every call. An entry of `abi_names/native_thunk.rs` that no image calls is **untested,
never passed**; for each, `cutnot.erl` has a function that needs it, and `b2-census` says what refuses that function.

It is evidence on these few calls, not a proof, and not a corpus: on real programs the rows are measured on the
production build's images (`run.sh`). x86-64 only.

## Reading

Run 51777054817 (2026-12-25), on main `d4d0fd288`; the lines of `cutcmp`: run 51930169330 (2026-12-26), on main
`e6cbd4594` with `BifCmp` admitted (#2406); the lines of `cutord`: run 52010362012 (2026-12-26), on the change that admits
`is_lt` and `is_ge` (#2429). Calls are the ones compiled code makes.

| entry | strict | `--cut-switch` | program |
|---|---|---|---|
| `GrowStack` | refused | 6 calls, 6 returns | `cutrows` (1,024 frames deep) |
| `GrowStack` | refused | 6, 6 | `cutheap` (the same, with a list on the heap) |
| `Yield` | refused | 1, 1 | `cutrows` (over 4,000 reductions) |
| `Raise` | 1, 1 | 1, 1 | `cutraise` (no clause matches) |
| `Raise` | refused | 1, 1 | `cutheap` (the same, with a list as the argument) |
| `CallBifDirect` | 1, 1 | 1, 1 | `cutbif` (`erlang:monotonic_time/1`) |
| `CallBifDirect` | refused | 1, 1 | `cutret` (the same, returning to a frame) |
| `CallBifDirect` | refused | 1, 1 | `cutexit` (`erlang:exit/1`, raising to a frame) |
| `ApplyMfaPacked` | 1, 1 | 1, 1 | `cutpacked` (`erlang:display/1`) |
| `ApplyMfaPacked` | refused | 1, 1 | `cutret` (the same, returning to a frame) |
| `ApplyMfaPacked` | refused | 64, 64 | `cutheap` (`erlang:get_module_info/2`, returning to a frame) |
| `ApplyMfaPacked` | refused | 70, 70 | `cutdeep` (the same, with six lists live in the frames) |
| `ApplyMfaPacked` | refused | 1, 1 | `cutbad` (the same builtin, raising `badarg` to a frame) |
| `ApplyMfaPacked` | refused | 1, 0 | `cutrows` (`erlang:halt/2`) |
| `ApplyMfaPacked` | refused | 6, 5 | `cutcmp` (`erlang:get_module_info/2` 5 times, `erlang:halt/2`) |
| `ApplyMfaPacked` | refused | 3, 2 | `cutord` (the same: twice, `erlang:halt/2`) |
| `BifCmp` | refused | 3, 3 | `cutcmp` (`=:=`) |
| `BifCmp` | refused | 6, 6 | `cutord` (`<` 3 times, `>=` 3 times) |

0 failed clauses. What is judged at a return: C1, C2, C4, C5 (SP, ctx, saved registers), C20, C22, C24, C27, C31, C33, and A1
(no exit pending); at `Yield` and the two builtin thunks also C18 (the stack outside the root slots) and C36; at
`GrowStack`, `Raise` and `BifCmp` C28 (the heap is as it was); at `BifCmp` C29 (the answer); at the builtin thunks C35 and,
for the result, C9 and C11.

**A builtin that returns into compiled code** is what `--cut-switch` adds. Both builds admit a builtin only as a function's last
call (`CERTIFIED_OPCODES` has `call_ext_only`, not `call_ext` or `call_ext_last`), so in `cutret`, `cutheap` and `cutdeep` a
small function ends in it and is called from a frame, which holds a value in every call but the first of the last two.

**A builtin that raises** returns to compiled code too, with the exception in ctx: `cutexit` by the direct thunk (class exit) and
`cutbad` by the packed one (class error). The clauses are the same, C9 on the reason in place of the result. The frame there has
no handler, so the code leaves it. **A raise into a handler of the calling function is not measured**: no build takes one
(`cuttry`; `CERTIFIED_OPCODES` has no `try`), though the cut checker has rules for its exception edge.

**What had something to compare**
- A collection ran in 3 of `cutdeep`'s 70 `ApplyMfaPacked` calls, in 3 of `cutheap`'s 64, and in no other call. In `cutdeep` it
  rewrote 12 stack words, root slots only (C18); C21 compared 21 roots across it, 12 in stack slots and 9 in registers, 8 of them
  moved; of the caller's registers in a younger frame's save slot 6 had moved, and the 3 read back from one were right (C10).
- C28 compared 120 heap words at each `GrowStack` and `Raise` of `cutheap`; in `cutrows` and `cutraise` the heap is empty.
- Nothing for C31 (no off-heap binary) and C36 (no message, dictionary entry, link or monitor) in any call.
- `halt/2`, which ends `cutrows`, does not return, so nothing is judged on that call.

**What `BifCmp` is measured on.** `cutcmp` makes 3 calls, all `=:=` on terms on the heap: two lists of one value (tuples, a float, a
binary, bignums, an improper list), two lists whose first pairs differ, two binaries of one value. C29 compared each answer with the
model's: 2 equal, 1 not, none undecided. The two calls on lists took the slow path (on the scheduler's stack); the one on binaries is
answered before it. `cutord` makes 6 calls, `<` and `>=` each on two such lists of one value, on `{List, 1}` and `{List, 2}`, and on
these the other way round, so the answer comes after the whole lists. C29 compared each answer with the model's: 2 less, 2 equal,
2 greater, none undecided; all 6 took the slow path. No order here is decided by two atoms: C29 cannot order an atom whose name
is not in the image's atom table. An answer that C29 leaves undecided, or one the program is there for that no call gave
(`cutrt.py`, `CMP_ANSWERS`: equal and unequal for `cutcmp`; less, equal and greater for `cutord`), makes the program not
measured (exit 2).
One thing is **not measured on a certified image**:
- **A map.** Run (51928905048): `--cut-switch` refuses a function that takes a literal's address, a map's too (`cut_check`, code 73).
  Read in the source: no instruction that makes a map is in `CERTIFIED_OPCODES`, and a map in a module's attributes is refused
  (`reflection_etf::allowed`). Two maps, flat and hashed, equal and not, are compared on the production build's image only
  (`sfrows`, `run.sh`).

## What no image calls

| entry | the build refuses a function that needs it for |
|---|---|
| `GcAlloc` | strict only: `linear_check` refuses a function that allocates. With `--cut-switch` the build accepts one (`crates/beamc-bench/tests/cut_gc_alloc.rs`); no image of this probe calls it yet (`cutord` has the call, and the room was there each time) |
| `MakeFun` | on that run, the relocation, and an instruction outside the allowlist (`narrow:instr`). Since then both are admitted; see below |
| `BifAdd`, `BifSub` | a relocation to the entry's thunk that the machine model does not have (`unmodeled_relocs`), and an instruction outside the allowlist (`narrow:instr`). With `--cut-switch` the selection check accepts the function itself |
| `ApplyFun`, `ApplyMfa`, `BifMul`, `RecvPeek`, `RecvNext`, `RecvWait`, `RecvRemove`, `Prim`, `BsStartMatch`, `BsMatch` | the relocation, and with `--cut-switch` no certificate for the call (`no-cert:op:CallRt`) |
| `Send`, `FlatMapPut1`, `FlatMapGet1` | the relocation, and with `--cut-switch` no certificate (`check_mach:END`, `native-thunk`) |
| `BifDiv`, `BifRem` | nothing: no instruction of the compiler calls them (`div` and `rem` go through `CallBifDirect`) |
| `BifCmp` | strict only: `linear_check` refuses `cutcmp.erl` and `cutord.erl` (`CallDirect`), and a function that compares by itself (`Prim`) |
| `GrowStack`, `Yield` | strict only: `linear_check` refuses `cutrows.erl` (`Prim`) and, for `GrowStack`, `cutheap.erl` (`CallDirect`) |

**`MakeFun` is admitted with `--cut-switch` and was not on the run above.** `cutfun.erl` makes local funs and never calls
one; the `--cut-switch` build has to take it, the strict one refuses it. Run 51949113122: three calls, with 0, 1 and 3 free
variables, all returned and decided, none wrong. C16 compares each fun with its row in the image's own table of local funs.
A certified image keeps no symbol for an x-entry, so the fun's module and its function's parameter count come from the
image's bytes: the x-entry's code ends in a jump to its function, whose row in the line table names both (`linetab.py`,
`funtab-extract.py`). A fun it did not decide, or did not compare, or a call of `MakeFun` that did not return, makes the
program not measured (exit 2; `test_cutrt.py`).

`cutrt.sh` prints the reasons line by line (`census.tsv`) and fails when an entry is neither called nor refused, so a build
that starts to take one of these functions makes the run ask for a program here.
