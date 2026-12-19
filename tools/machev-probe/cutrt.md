# CUT-RT-EVIDENCE: the MachEv row check on certified images

`SCOPE-CUTSWITCH` (#1923) asks which runtime rows a certified image (strict, and the CUT build)
reaches, and whether they hold there. `cutrt.sh` answers it on objects the certified driver
produced: it relinks each object with symbols, probes it only when the relinked `.text` is
byte-identical to the certified executable's, and lists every runtime entry of
`abi_names/native_thunk.rs` as linked or absent. An entry absent from an image, linked but never
called, or not probed at all, is **not reached: untested, never passed**.

## Reading of 2026-12-19 (SF)

Images: C2, tree `608d37b06` + measurement-only commits (`measure/c2-cut-rt-evidence` `0c63b423`:
`--cut-switch` under `--certified`, the driver keeps `program.o` and the link command; it names an
unmodelled runtime relocation in a refusal). Runtime `libbeamrt.a` sha256 `27f31671…5ad52`, Debian
clang / LLD 19.1.7, x86_64-linux. `cutrt.sh` run from that tree on pvg-office-2.

| build | result | `.text` sha256 (certified = relinked) |
|---|---|---|
| strict `sfcuty` | refused: `[linear_check] function 1 outside the linear-check fragment (TailCallDirect)` | - |
| CUT `sfcuty` | built, probed (a loop that does not end: stopped after 20 s) | `b31455e6…46a0004` |
| strict `hello` | built, probed, prints `hello` | `c68b7575…ce849843` |
| CUT `hello` | built, probed; `program.o` byte-identical to strict | `c68b7575…ce849843` |

Programs: `sfcuty` (`main() -> loop(sfcuty). loop(X) -> loop(X).`: a certified program has no
arithmetic or test, so a terminating loop is not expressible) and
`scripts/headline/programs/hello.erl` (`erlang:display(hello)`).

### Measured (0 failed clauses)

| row | builds | calls | clauses |
|---|---|---|---|
| `Yield` (`beamrt_yield_thunk`) | CUT only (strict refuses the program) | 5906 calls, 5904 returns (the rest in flight when the program was stopped) | C1-C5, C20, C22, C24: 0 failures |
| `ApplyMfaPacked` (`erlang:display/1`) | strict and CUT (same object) | 1 call, 1 return | C9 (result a FullRepr), C11, C20, C22, C24: 0 failures |

### Not reached (untested; blocker)

| row(s) | blocker |
|---|---|
| `GrowStack` | strict: `[linear_check] … (CallDirect)` refuses a non-tail local call (C2's `sfcut`, 6000 nested calls); CUT: selection accepts it, the encoded verify refuses it: `a runtime relocation outside the machine model's rows: ["beamrt_grow_stack_thunk"]`. Absent from every image. |
| `MakeFun`, `ApplyFun`, `GcAlloc` | strict and CUT: `[ssa_lift] instruction outside the certified build's allowlist [module sfcutf, function mk/1, instruction test_heap]` (a closure). Absent from every image. |
| `Raise`, `BifAdd` / `Sub` / `Mul` / `Div` / `Rem`, `BifCmp`, `Send`, `RecvPeek` / `RecvNext` / `RecvRemove`, `Prim`, `BsStartMatch` / `BsMatch`, `FlatMapPut1` / `FlatMapGet1` | no instruction of `CERTIFIED_OPCODES` produces the call (no raise / catch, arithmetic, test, send, receive, bit syntax, map); absent from every image. |
| `CallBifDirect` | `erlang:display/1` goes through `ApplyMfaPacked` on this tree; absent from every image. |
| `ApplyMfa`, `RecvWait` | linked (referenced by the runtime), not probed: the probe has no breakpoint on them, so their calls are not counted. |
| everything on `sfrows` and hello88 | both programs are refused by both certified builds: sfrows `[ssa_lift] … instruction catch` (`main/0`), hello88 `[certified] the certified build refuses a module with an on_load hook [module zstd, on_load on_load/0]`. |

Rerun `cutrt.sh` on new images when the allowlist or the model's rows widen (C2 #1651c-(a) / (b)).
