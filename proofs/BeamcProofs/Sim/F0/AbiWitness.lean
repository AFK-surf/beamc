/-
# R10 witness: `AbiOk` holds for the real `ProcessCtx` layout

`abiReal` is `beamc_core::abi`'s frozen `#[repr(C)] ProcessCtx` layout (`crates/beamc-core/src/abi.rs`,
cited per field), and `abiOk_real` shows that the template lemmas' ABI premise `AbiOk` holds of it.
Before `CtxReal` (`MachEv.lean`), `AbiOk` quantified over every `CtxField.xReg i` and no layout
could satisfy it; the x registers from `xRegs` on live in `ctx.x_extra` (`Proc.xExtra`).

Modelled, not the runtime's (not used by `AbiOk`): `traceRepr` (the erased trace only; the trace
decoding is opaque in Lean, R-RT-Raise).
-/
import BeamcProofs.Sim.F0.Moves

namespace BeamcProofs.Sim.F0.AbiWitness

open BeamcProofs.Spec MachEv BeamcProofs.Sim.F0

/-! ## The stack trace a recorded trace denotes (beamrt `prim.rs`, `gc.rs`) -/

/-- A symbolic frame, beamrt's `gc::Frame` (`gc.rs:2348-2354`): module and function atoms, arity,
line. -/
structure TraceFrame where
  module : Nat
  function : Nat
  arity : Nat
  line : Nat

/-- The term `gc::build_stacktrace_limited` builds for one frame (`gc.rs:2446-2459`):
`{Module, Function, Arity, [{line, Line}]}`, where `lineAtom` is the runtime's `atom!("line")`
(interned at start-up, no fixed index). -/
def TraceFrame.toVal (lineAtom : Nat) (f : TraceFrame) : FullVal :=
  .tuple [.atom f.module, .atom f.function, .int f.arity,
    .cons (.tuple [.atom lineAtom, .int f.line]) .nil]

/-- **beamrt's trace encoding.** Every reader of a pending exception's trace (the exit,
`exports::uncaught_exit_reason`, `exports.rs:947-948`; a handler, `prim.rs:415-424`
`current_stacktrace` / `prim.rs:430-433` `raw_stacktrace`; `exports.rs:975`
`beamrt_build_stacktrace`) takes an `exc_trace` word with the list tag (`is_list() && !is_nil()`,
that is `Eterm::is_cons`, `term.rs:354-361`) as an already materialized stack trace, denoting the
term it represents (`undef`, `erlang:error/2,3`, the `maps` / `re` builtin errors, a handler's
cached trace: `exports.rs:1148`, `:1197`, `:1273`); any other word (`raise` and `fail` store
`NIL`, `exports.rs:47`, `:926`, `prim.rs:489`) means the trace is built from the raw return
addresses `ws` (`Process::raw_trace`, `gc::record_exception_trace`, `gc.rs:2341`) by
`gc::build_stacktrace` (`gc.rs:2433-2462`): a proper list of frame tuples, empty when there are
no addresses.

Not modelled: which frames `gc::symbolize` resolves `ws` to (the code table lookup, unfolded
inlined frames, `backtrace_depth`), so the frames and the `line` atom are existential; and a
list-tagged word that represents no value (a heap the runtime's invariants exclude) constrains
nothing. Both are harmless only where no handler reads the stack trace: exits are compared
without it (`SCOPE-STACKTRACE`, `Refine/Strip.lean`), but `catch C:R:St` binds it to a value the
program can inspect, and there the existential frames and the unconstrained branch would detach
the native value from the source's. F0 has no handler; before a program with one is in scope,
this must be tightened or the source's stack trace made equally unconstrained (`F0-TRACE-WF`). -/
def traceReprReal (h : HeapView) (w : BitVec 64) (ws : List (BitVec 64)) (st : FullVal) : Prop :=
  if w.toNat % 4 = 1 then FullRepr h w st ∨ ¬ ∃ v, FullRepr h w v
  else ∃ (lineAtom : Nat) (frames : List TraceFrame),
    st = (frames.map (TraceFrame.toVal lineAtom)).foldr FullVal.cons .nil
    ∧ (ws = [] → frames = [])

/-- Every recorded trace denotes some stack trace (`R-RT-Raise`): the materialized term, or the
list built from the raw addresses. -/
theorem traceReprReal_total (h : HeapView) (w : BitVec 64) (ws : List (BitVec 64)) :
    ∃ st, traceReprReal h w ws st := by
  unfold traceReprReal
  split
  · by_cases hv : ∃ v, FullRepr h w v
    · obtain ⟨v, hv⟩ := hv
      exact ⟨v, .inl hv⟩
    · exact ⟨.nil, .inr hv⟩
  · exact ⟨.nil, 0, [], rfl, fun _ => rfl⟩

/-- The `NIL` word (`abi::TERM_NIL`, `abi.rs:21`). -/
def nilWord : BitVec 64 := 0x1B

/-- A `NIL` trace word with no raw addresses denotes exactly the empty stack trace
(`uncaught_exit_reason` builds `[]`). -/
theorem traceReprReal_nil_empty {h : HeapView} {st : FullVal} :
    traceReprReal h nilWord [] st ↔ st = .nil := by
  unfold traceReprReal
  rw [if_neg (by decide)]
  constructor
  · rintro ⟨_, frames, rfl, hf⟩
    rw [hf rfl]
    rfl
  · rintro rfl
    exact ⟨0, [], rfl, fun _ => rfl⟩

/-- **A shape instance, not an R10 witness** (the `raise` / `fail` case): it holds for every `h`
and `pc` and is not bound to a return address of the F0 product. It matches what beamrt does on
F0's one raising path, the builtin tail call of `module_info/1`, `erlang:get_module_info(f0, Item)`
with a bad item: `exc_trace = NIL`, at least one raw address, and the exit carries `{badarg, []}`
(beamrt test `f0_get_module_info_badarg_trace_is_raw`, `crates/beamrt/tests/runtime_tests.rs`:
the addresses are the test's Rust callers, which symbolize to no frame). R10 for `traceReprReal`:
not instantiated (no `exc_trace` word or raw trace taken from a run of the compiled F0 object).
The materialized case does not occur in F0 (no handler, no `undef`, no `erlang:error/2,3`);
beamrt's `t11a_undef_stacktrace_head_is_missing_mfa` exercises it outside F0. -/
theorem traceReprReal_f0_badarg (h : HeapView) (pc : BitVec 64) :
    traceReprReal h nilWord [pc] .nil := by
  unfold traceReprReal
  rw [if_neg (by decide)]
  exact ⟨0, [], rfl, fun _ => rfl⟩

/-- The `ProcessCtx` layout of `crates/beamc-core/src/abi.rs`. -/
def abiReal : Abi where
  ctxOff
    | .heapTop => 0x00      -- abi.rs:95  CTX_OFF_HEAP_TOP
    | .heapLimit => 0x08    -- abi.rs:96  CTX_OFF_HEAP_LIMIT
    | .stackLimit => 0x10   -- abi.rs:97  CTX_OFF_STACK_LIMIT
    | .redsLeft => 0x20     -- abi.rs:99  CTX_OFF_REDS_LEFT
    | .excClass => 0x30     -- abi.rs:101 CTX_OFF_EXC_CLASS
    | .excReason => 0x38    -- abi.rs:102 CTX_OFF_EXC_REASON
    | .excTrace => 0x40     -- abi.rs:103 CTX_OFF_EXC_TRACE
    | .savedPc => 0x50      -- abi.rs:105 CTX_OFF_SAVED_PC
    | .savedSp => 0x58      -- abi.rs:106 CTX_OFF_SAVED_SP
    | .xReg i => 0x68 + 8 * i  -- abi.rs:108 CTX_OFF_X_REGS (x register i at 0x68 + 8 i)
  xRegs := 16  -- abi.rs:109 CTX_X_REG_COUNT
  -- abi.rs:122-125 EXC_NONE 0, EXC_THROW 1, EXC_ERROR 2, EXC_EXIT 3
  excClassOf w :=
    if w = 1 then some .throw else if w = 2 then some .error else if w = 3 then some .exit
    else none
  -- Modelled, not the runtime's: the erased trace only.
  traceRepr _ _ _ st := st = .nil
  -- `exit(system_limit)` (exports.rs:897-899); `system_limit` is the fixed atom 17
  -- (abi.rs:63 ATOM_SYSTEM_LIMIT).
  growExit := ⟨.exit, .atom 17, .nil⟩
  -- exports.rs:875 STACK_GUARD = 16384 + 4096 = 20480, less CTX_X_EXTRA_COUNT * 8 = 1920
  -- (abi.rs:118; README R-STACK)
  stackGuard := 18560

/-- **R10 witness.** The real `ProcessCtx` layout satisfies `AbiOk`. -/
theorem abiOk_real : AbiOk abiReal where
  apart f g hne hf hg := by
    cases f <;> cases g <;> simp_all [abiReal, CtxReal] <;> omega
  small f hf := by
    cases f <;> simp_all [abiReal, CtxReal] <;> omega
  noClassZero := rfl

end BeamcProofs.Sim.F0.AbiWitness
