# CUT-RT-EVIDENCE: the MachEv row check on certified images

`SCOPE-CUTSWITCH` (#1923): a `--cut-switch` image reaches runtime rows that the strict build's images do not. `cutrt.sh`
measures those rows on images the certified driver wrote. It builds small programs with `beamc --certified`, strict and
with `--cut-switch`, probes a twin of each image whose `PT_LOAD` segments `twin_gate.py` found equal to the certified
image's, and has `check.py` judge every call. An entry of `abi_names/native_thunk.rs` that no image calls is **untested,
never passed**; for each, `cutnot.erl` has a function that needs it, and `b2-census` says what refuses that function.

It is evidence on these few calls, not a proof, and not a corpus: on real programs the rows are measured on the
production build's images (`run.sh`). x86-64 only.

## Reading

Run 51770554487 (2026-12-25), on main `424f34670`. Calls are the ones compiled code makes.

| entry | strict | `--cut-switch` | program |
|---|---|---|---|
| `GrowStack` | refused | 6 calls, 6 returns | `cutrows` (1,024 frames deep) |
| `GrowStack` | refused | 6, 6 | `cutheap` (the same, with a list on the heap) |
| `Yield` | refused | 1, 1 | `cutrows` (over 4,000 reductions) |
| `Raise` | 1, 1 | 1, 1 | `cutraise` (no clause matches) |
| `Raise` | refused | 1, 1 | `cutheap` (the same, with a list as the argument) |
| `CallBifDirect` | 1, 1 | 1, 1 | `cutbif` (`erlang:monotonic_time/1`) |
| `CallBifDirect` | refused | 1, 1 | `cutret` (the same, returning to a frame) |
| `ApplyMfaPacked` | 1, 1 | 1, 1 | `cutpacked` (`erlang:display/1`) |
| `ApplyMfaPacked` | refused | 1, 1 | `cutret` (the same, returning to a frame) |
| `ApplyMfaPacked` | refused | 64, 64 | `cutheap` (`erlang:get_module_info/2`, returning to a frame) |
| `ApplyMfaPacked` | refused | 1, 0 | `cutrows` (`erlang:halt/2`) |

0 failed clauses. What is judged at a return: C1, C2, C4, C5 (SP, ctx, saved registers), C20, C22, C24, C27, C31, C33, and A1
(no exit pending); at `Yield` and the two builtin thunks also C18 (the stack outside the root slots) and C36; at
`GrowStack` and `Raise` C28 (the heap is as it was); at the builtin thunks C35 and, for the result, C9 and C11.

**A builtin that returns into compiled code** is what `--cut-switch` adds. Both builds admit a builtin only as a function's last
call (`CERTIFIED_OPCODES` has `call_ext_only`, not `call_ext` or `call_ext_last`), so in `cutret` and `cutheap` a small function
ends in it and is called from a frame, which holds a value in every call but `cutheap`'s first. No builtin raises there: `Raise` is only a clause that does not match.

**What had something to compare**
- A collection ran in 3 of `cutheap`'s 64 `ApplyMfaPacked` calls and in no other call. C21 compared 12 roots across it, 3 in
  stack slots and 9 in saved registers; 2 of them, both in registers, had moved. No collection rewrote a stack slot (C18), and
  no saved register was read back from a younger frame's save slot (C10 compared 0).
- C28 compared 120 heap words at each `GrowStack` and `Raise` of `cutheap`; in `cutrows` and `cutraise` the heap is empty.
- Nothing for C31 (no off-heap binary) and C36 (no message, dictionary entry, link or monitor) in any call.
- `halt/2`, which ends `cutrows`, does not return, so nothing is judged on that call.

## What no image calls

| entry | the build refuses a function that needs it for |
|---|---|
| `GcAlloc`, `MakeFun`, `BifCmp` | a relocation to the entry's thunk that the machine model does not have (`unmodeled_relocs`); the first two also an instruction outside the allowlist (`narrow:instr`). With `--cut-switch` the selection check accepts the function itself |
| `ApplyFun`, `ApplyMfa`, `BifAdd`, `BifSub`, `BifMul`, `RecvPeek`, `RecvNext`, `RecvWait`, `RecvRemove`, `Prim`, `BsStartMatch`, `BsMatch` | the relocation, and with `--cut-switch` no certificate for the call (`no-cert:op:CallRt`) |
| `Send`, `FlatMapPut1`, `FlatMapGet1` | the relocation, and with `--cut-switch` no certificate (`check_mach:END`, `native-thunk`) |
| `BifDiv`, `BifRem` | nothing: no instruction of the compiler calls them (`div` and `rem` go through `CallBifDirect`) |
| `GrowStack`, `Yield` | strict only: `linear_check` refuses `cutrows.erl` (`Prim`) and, for `GrowStack`, `cutheap.erl` (`CallDirect`) |

`cutrt.sh` prints the reasons line by line (`census.tsv`) and fails when an entry is neither called nor refused, so a build
that starts to take one of these functions makes the run ask for a program here.
