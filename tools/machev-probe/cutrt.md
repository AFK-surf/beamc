# CUT-RT-EVIDENCE: the MachEv row check on certified images

#1923: a `--cut-switch` image reaches runtime rows that the strict build's images do not. `cutrt.sh`
measures those rows on images the certified driver wrote. It builds small programs with `beamc --certified`, strict and
with `--cut-switch`, probes a twin of each image whose `PT_LOAD` segments `twin_gate.py` found equal to the certified
image's, and has `check.py` judge every call. An entry of `abi_names/native_thunk.rs` that no image calls is **untested,
never passed**; for each, `cutnot.erl` has a function that needs it, and `b2-census` says what refuses that function.

It is evidence on these few calls, not a proof, and not a corpus: on real programs the rows are measured on the
production build's images (`run.sh`). x86-64 only.

## Reading

Run 51777054817 (2026-12-25), on main `d4d0fd288`; the lines of `cutcmp`: run 51930169330 (2026-12-26), on main
`e6cbd4594` with `BifCmp` admitted (#2406); the lines of `cutord`: run 52010362012 (2026-12-26), on the change that admits
`is_lt` and `is_ge` (#2429); the lines of `cutalloc`: run 52016344428 (2026-12-26), on the change that
admits `call_ext` (`8deb9a23a`); the lines of `cutyield`, `cutint` and `cutmap`: run 52051969182 (2026-12-27), on the twelfth batch
(`5d19225ce`). The `cuthd`
lines: run 52019604831, 12-26; the `ApplyMfa` lines and those of the `cutdyn` programs: run 52042813331, 12-27; the line of `cutlate`:
run 52020937229 (2026-12-26), on the change that adds it. Calls are the ones compiled code makes.

| entry | strict | `--cut-switch` | program |
|---|---|---|---|
| `GrowStack` | refused | 6 calls, 6 returns | `cutrows` (1,024 frames deep) |
| `GrowStack` | refused | 6, 6 | `cutheap` (the same, with a list on the heap) |
| `GcAlloc` | refused | 3, 3 | `cutalloc` (tuples and lists, until the heap is full) |
| `GcAlloc` | refused | 1, 1 | `cutyield` (one-pair lists after long ones) |
| `GcAlloc` | refused | 7, 7 | `cutmap` (1,295-key map pairs and copies) |
| `Yield` | refused | 1, 1 | `cutrows` (over 4,000 reductions) |
| `Yield` | refused | 1, 1 | `cutyield` (the same) |
| `Raise` | 1, 1 | 1, 1 | `cutraise` (no clause matches) |
| `Raise` | refused | 1, 1 | `cutheap` (the same, with a list as the argument) |
| `CallBifDirect` | 1, 1 | 1, 1 | `cutbif` (`erlang:monotonic_time/1`) |
| `CallBifDirect` | refused | 1, 1 | `cutret` (the same, returning to a frame) |
| `CallBifDirect` | refused | 1, 1 | `cutexit` (`erlang:exit/1`, raising to a frame) |
| `CallBifDirect` | refused | 730, 730 | `cutyield` (eleven builtins on lists and bytes, returning into the middle of a function) |
| `CallBifDirect` | refused | 708, 708 | `cutint` (six builtins on large integers, the same) |
| `CallBifDirect` | refused | 178, 178 | `cutmap` (three builtins on 1,295-key maps, the same) |
| `CallBifDirect` | refused | 3, 3 | `cuthd` (`self/0`, `hd/1` of a list, `hd/1` of an atom, raising `badarg`) |
| `CallBifDirect` | refused | 20, 20 | `cutlate` (`++` 14 times, `length/1` 6 times, the last raising `badarg` to a frame) |
| `ApplyMfaPacked` | 1, 1 | 1, 1 | `cutpacked` (`erlang:display/1`) |
| `ApplyMfaPacked` | refused | 1, 1 | `cutret` (the same, returning to a frame) |
| `ApplyMfaPacked` | refused | 64, 64 | `cutheap` (`erlang:get_module_info/2`, returning to a frame) |
| `ApplyMfaPacked` | refused | 70, 70 | `cutdeep` (the same, with six lists live in the frames) |
| `ApplyMfaPacked` | refused | 1, 1 | `cutbad` (the same builtin, raising `badarg` to a frame) |
| `ApplyMfaPacked` | refused | 1, 1 | `cuthd` (`erlang:get_module_info/2`, for the list) |
| `ApplyMfaPacked` | refused | 1, 0 | `cutrows`, `cutalloc`, `cutyield`, `cutint` (`erlang:halt/2`), each |
| `ApplyMfaPacked` | refused | 6, 5 | `cutcmp` (`erlang:get_module_info/2` 5 times, `erlang:halt/2`) |
| `ApplyMfaPacked` | refused | 3, 2 | `cutord` (the same: twice, `erlang:halt/2`) |
| `ApplyMfaPacked` | refused | 1, 1 | `cutdynname`, `cutdynnone` (`erlang:get_module_info/2`), each |
| `ApplyMfa` | refused | 5, 5 | `cutdyn` (3 exports with 0, 1 and 4 arguments; `erlang:display/1`, `erlang:get_module_info/1`) |
| `ApplyMfa` | refused | 1, 1 | `cutdynbad` (the module is `[]`: `badarg`) |
| `ApplyMfa` | refused | 1, 1 | `cutdynundef` (a function that is no export and no builtin: `undef`) |
| `ApplyMfa` | refused | 1, 1 | `cutdynexit` (`erlang:exit/1`, raising to a frame) |
| `ApplyMfa` | refused | 1, 1 | `cutdynnone` (a name outside the linked atom table, no builtin's: `undef`) |
| `ApplyMfa` | refused | 1, 0 | `cutdynname` (a name outside the linked atom table, `whereis`: the instance ends) |
| `BifCmp` | refused | 3, 3 | `cutcmp` (`=:=`) |
| `BifCmp` | refused | 6, 6 | `cutord` (`<` 3 times, `>=` 3 times) |

0 failed clauses. What is judged at a return: C1, C2, C4, C5 (SP, ctx, saved registers), C20, C22, C24, C27, C31, C33, and A1
(no exit pending); at `GcAlloc`, `Yield` and the two builtin thunks also C18 (the stack outside the root slots) and C36; at
`GrowStack`, `Raise` and `BifCmp` C28 (the heap is as it was); at `BifCmp` C29 (the answer); at the builtin thunks C35 and,
for the result, C9 and C11; at `ApplyMfa` C18 and the answer, C26.

**A builtin that returns into compiled code** is what `--cut-switch` adds. In `cutret`, `cutheap` and `cutdeep` a small function
ends in it and is called from a frame, which holds a value in every call but the first of the last two. In `cutyield` and
`cutint` a function goes on after the builtin (`call_ext`, `gc_bif`) and holds the arguments of the next call meanwhile.

**A builtin that raises** returns to compiled code too, with the exception in ctx: `cutexit` by the direct thunk (class exit) and
`cutbad` by the packed one (class error). The clauses are the same, C9 on the reason in place of the result. The frame there has
no handler, so the code leaves it. **A raise into a handler of the calling function is not measured**: no build takes one
(`cuttry`; `CERTIFIED_OPCODES` has no `try`), though the cut checker has rules for its exception edge.

**The thunk's own paths.** `beamrt_call_bif_direct` answers `self/0` and `hd/1` of a cons by itself. In `cuthd` both calls
returned with ctx as it was, `saved_pc` included, which the common path writes (as at `hd/1` of the atom). The program is
assembly, for it calls the two as a function's last call, which erlc writes as a `bif` instruction and a return.

**A full heap (`GcAlloc`).** `cutalloc` puts tuples and lists on the heap until compiled code's own check for room fails, while six
terms made before are held in a frame and in callee-saved registers. All 3 calls collected and returned. C21 compared the roots
across them: 15 in stack slots, 9 in registers; 9 moved, 3 lay outside the block that was evacuated. C18 compared 294 stack words;
12 were rewritten, in 2 calls, root slots only. C10 found 9 roots of the callers in a younger frame's save slot, 6 of them
moved. None of these was undecided. A wrong term at the end raises, and then the `halt/2` that ends the program is not called, which
makes it not measured (exit 2); so too in the next two programs. `cutrt.py` (`gc_not_decided`) makes the program not measured (exit 2) when no call collects,
when no root is in a stack slot, in a register or moved, or when one is undecided.

**The builtins that yield part-way.** Those that `ADMITTED` marks `suspends: true` may give up the processor inside the call. A slice
is 4,000 reductions, so each is called at least 64 times on a list of 2,049 pairs, 8,192 bytes or an integer of up to 1,000,000
bits, and the process is switched out in some of the calls (C11):

| builtin | switched out in | program |
|---|---|---|
| `++/2` | 3 (0 with fetch) | `cutyield` |
| `--/2` | 2 (0) | `cutyield` |
| `length/1` | 2 (0), 13 (0), 1 (0) | `cutyield`, `cutint`, `cutmap` |
| `lists:member/2` | 2 (0) | `cutyield` |
| `lists:keyfind/3` | 2 (1) | `cutyield` |
| `lists:keymember/3` | 1 (0) | `cutyield` |
| `lists:keysearch/3` | 2 (0) | `cutyield` |
| `lists:reverse/2` | 2 (0) | `cutyield` |
| `list_to_binary/1` | 8 (1) | `cutyield` |
| `iolist_to_binary/1` | 8 (1) | `cutyield` |
| `binary_to_list/1` | 2 (0) | `cutyield` |
| `bsl/2` | 8 (1) | `cutint` |
| `bsr/2` | 54 (6) | `cutint` |
| `div/2` | 64 (12) | `cutint` |
| `rem/2` | 64 (11) | `cutint` |
| `integer_to_list/1` | 50 (11) | `cutint` |
| `integer_to_list/2` | 52 (23) | `cutint` |
| `maps:from_list/1` | 6 (0) | `cutmap` |
| `maps:keys/1` | 3 (1) | `cutmap` |
| `maps:merge/2` | 5 (0) | `cutmap` |

C9 judged every result, and C21 and C10 every root: none undecided. A collection ran in some of these calls too: C21 compared 199
CSR roots across one in `cutyield`, 389 in `cutint` and 48 in `cutmap` (plus 450 and 44 stack slots in `cutint` and `cutmap`), of which 11, 14 and 21 moved. How often a call is switched out is this run's; that each builtin is, at least
once, is what `cutrt.py` asks for (`SWITCHED`, which `test_cutrt.py` holds against `ADMITTED`; exit 2). Two things are **not measured
on a certified image**:
- **A signal that ends the process** while it is switched out in the call: no process here is sent one. `sfrows` has one, as above.

**One that raises after the process was switched out in it.** `cutlate` calls `length/1` on 8,192 elements five times, then on
the same list with an atom as its tail. That last call begins with 371 of the 4,000 reductions, needs 513, is switched out, and
raises `badarg` to a frame. All 20 calls were judged as above, C9 on the reason of the last; none undecided. The heap was
collected in five calls, the last one too: C21 compared one root across that, in a register, and it had moved. `cutrt.py`
(`raised_late`) makes the program not measured (exit 2) unless the call that raises is itself one the process was switched out
in; the number of calls before it is chosen for that, so a change of what a builtin costs can ask for another number.

**What had something to compare**
- Of the programs not named above, a collection ran in 3 of `cutdeep`'s 70 `ApplyMfaPacked` calls, in 3 of `cutheap`'s 64, and in no other
  call. In `cutdeep` it rewrote 12 stack words, root slots only (C18); C21 compared 21 roots across it, 12 in stack slots and 9 in
  registers, 8 of them moved; of the caller's registers in a younger frame's save slot 6 had moved, and the 3 read back from one
  were right (C10).
- C28 compared 120 heap words at each `GrowStack` and `Raise` of `cutheap`; in `cutrows` and `cutraise` the heap is empty.
- C31 checked 1373 off-heap binaries in `cutyield`, and none in the other programs' calls. Nothing for C36 (no message,
  dictionary entry, link or monitor) in any call.
- `halt/2`, which ends `cutrows` and others, does not return, so nothing is judged on that call.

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

**What `ApplyMfa` is measured on.** Only a tail call `M:F(Args)` is built, and none with two or three arguments (`segprod.rs`,
`apply_mfa_tail`: that may be `erlang:apply`, of which the model has no step) or more than 16. C26 compared the answer of all 9 calls that returned:
an export's x-entry 3 times, `beamc_xret` twice, an exception 4 times. A certified image keeps no symbol for compiled code, so the
x-entry is decided by its address in the image's own export table alone; the arguments in the x registers were unchanged. The
resolver reads that same table, so C26 cannot see a row that names the wrong function. `cutdyn` matches the result of each export
call before it makes the next call, so an unexpected result changes the counts `DYN_ANSWERS` asks for; the proof has
`Top/ExportsAgree.lean` (APPLY-CALLEE-AGREE). A name
that only a module attribute holds is not in the linked atom table, and the model has no name for it: it says `undef`. beamrt knows
the name and would run the builtin; a certified image ends there instead (`bif::gate_by_name`), which `cutdynname` shows for
`erlang:whereis/1`, a builtin that is admitted (`fail-stop: certified image: builtin erlang:whereis/1 is not admitted`). An answer other than the ones a program is there for (`cutrt.py`, `DYN_ANSWERS`), one C26 leaves
undecided or does not cover, or another end than that line, makes the program not measured (exit 2). **Not measured on a certified
image**: a collection in the call (none ran in these, so C21 moved nothing), a builtin that yields part-way called this
way, and a builtin whose name is in the linked atom table but which is not admitted (the image is to end at `bif::gate_by_name`,
R-RT-BIF-GATE; `cutdynname` is the case of a name that is not in the table).

## What no image calls

| entry | the build refuses a function that needs it for |
|---|---|
| `GcAlloc` | strict only: `linear_check` refuses a function that allocates. With `--cut-switch` the build accepts one (`crates/beamc-bench/tests/cut_gc_alloc.rs`); `cutalloc.erl` calls it |
| `MakeFun` | on that run, the relocation, and an instruction outside the allowlist (`narrow:instr`). Since then both are admitted; see below |
| `BifAdd`, `BifSub` | a relocation to the entry's thunk that the machine model does not have (`unmodeled_relocs`). With `--cut-switch` the selection check accepts the function itself |
| `ApplyMfa` | strict only: `linear_check` refuses each `cutdyn` program (`CallDirect`, `CallBif`) |
| `ApplyFun`, `BifMul`, `RecvPeek`, `RecvNext`, `RecvWait`, `RecvRemove`, `Prim`, `BsStartMatch`, `BsMatch` | the relocation, and with `--cut-switch` no certificate for the call (`no-cert:op:CallRt`) |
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

`cutrt.sh` prints the reasons line by line (`census.tsv`) and fails when an entry is neither called nor refused, or when no image
calls it and the build takes one of the functions here that do, so a build that starts to take one makes the run ask for a program.
