import BeamcProofs.Spec.FullRuntime

/-!
# The runtime's answer for `process_info(Pid, current_stacktrace)` (STACKTRACE-NIL (4))

The runtime model gives every non-table BIF's answer through the oracle `Runtime.invokeBif`
(`Spec/FullRuntime.lean`). For the `current_stacktrace` key of `erlang:process_info/2` no single
answer is right for both implementations: OTP 29 walks the BEAM frames, beamrt the native ones
(`crates/beamrt/src/process_request.rs`, `gc::build_stacktrace`). So nothing here states which
frames the answer lists. The one thing stated is its **shape** (`WfStacktrace`): a proper list
of `{Module, Function, ArityOrArgs, Location}` frames, one of the shapes OTP's `erlang:raise/3`
raises with (narrower than all it accepts: OTP 29 also raises with 3-tuples and fun frames).
beamrt's frames differ from OTP's (native frames, no file name, another depth): a program that
looks at the value can behave differently from the same program on OTP; that difference is
admitted, not excluded.

A program can hand the answer to `erlang:raise/3` (gen_server's `terminate/9` does), and there a
malformed trace makes OTP return `badarg` instead of raising. `erlang:raise/3` is itself an
oracle BIF (the spec has no model of it), so the contract also states RAISE-ORACLE: with a class
atom and a `WfStacktrace` third argument, `raise/3` raises that class and reason. The raised
exception's own trace is not stated: through it a value of case (4) flows into cases (1)–(3)
of STACKTRACE-NIL (a catch or an `'EXIT'` reads it), where the spec still gives NIL.

**Functionality.** `invokeBif` is a function of the world and the request. For `Pid = self()`
beamrt's answer depends on the caller's own native stack, which is in neither. The trusted
reading (TCB-ORACLE) is that the world carries these answers: the oracle returns a next world
for every call, and no clause of the model fixes the world across this BIF (its runtime row is
not read-only), so two calls at different depths are two different worlds.

`Runtime.StacktraceWf` is the contract on the oracle (TCB-ORACLE, beamrt half probed by
`gc::stacktrace_shape_tests`, `bif::b_raise`). A conclusion drawn under it holds for every answer
of that shape, OTP's and beamrt's alike; it says nothing about which frames are listed.

Scope: only case (4) of the row `STACKTRACE-NIL` (`scoreboard/SPEC_OTP_PENDING.jsonl`). The
traces of a catch, of a raised BIF event and of an `'EXIT'` delivered to another process
(cases (1)–(3)) are not touched: the spec still gives NIL there.
-/

namespace BeamcProofs.Spec

/-- A proper list: a chain of conses ending in NIL. -/
inductive ProperList : FullVal → Prop where
  | nil : ProperList .nil
  | cons (head : FullVal) {tail : FullVal} : ProperList tail → ProperList (.cons head tail)

/-- The third element of a frame: a non-negative arity or the argument list. -/
def WfArityOrArgs : FullVal → Prop
  | .int arity => 0 ≤ arity
  | args => ProperList args

/-- One frame `{Module, Function, ArityOrArgs, Location}`: atoms, an arity or argument list,
and a proper location list. The entries of the location list are not constrained. -/
def WfFrame : FullVal → Prop
  | .tuple [.atom _, .atom _, arityOrArgs, location] =>
      WfArityOrArgs arityOrArgs ∧ ProperList location
  | _ => False

/-- A stack trace in the shape `erlang:raise/3` accepts: a proper list of `WfFrame`s. -/
inductive WfStacktrace : FullVal → Prop where
  | nil : WfStacktrace .nil
  | cons {frame tail : FullVal} : WfFrame frame → WfStacktrace tail →
      WfStacktrace (.cons frame tail)

/-- Every element of a proper list satisfies `p` (no requirement on an improper tail). -/
inductive EveryElem (p : FullVal → Prop) : FullVal → Prop where
  | nil : EveryElem p .nil
  | cons {head tail : FullVal} : p head → EveryElem p tail → EveryElem p (.cons head tail)
  | other {v : FullVal} : (∀ head tail, v ≠ .cons head tail) → EveryElem p v

/-- The atom ids the contract names. They are interned by the program's atom table, so a
program supplies them (as `CallerSensitiveAtoms`). -/
structure StacktraceAtoms where
  erlang : Nat
  processInfo : Nat
  currentStacktrace : Nat
  raise : Nat
  error : Nat
  exit : Nat
  throw : Nat
  deriving Repr

/-- The class an atom names, as `erlang:raise/3` reads its first argument. -/
def StacktraceAtoms.classOf (atoms : StacktraceAtoms) (atom : Nat) : Option ExcClass :=
  if atom = atoms.error then some .error
  else if atom = atoms.exit then some .exit
  else if atom = atoms.throw then some .throw
  else none

/-- A `{current_stacktrace, Trace}` item carries a well-formed trace. -/
def StacktraceItemWf (atoms : StacktraceAtoms) (item : FullVal) : Prop :=
  ∀ trace, item = .tuple [.atom atoms.currentStacktrace, trace] → WfStacktrace trace

/-- STACKTRACE-ORACLE and RAISE-ORACLE.
* `erlang:process_info/2` returning for the `current_stacktrace` key, alone or as an element of
  a key list: the returned item's trace is `WfStacktrace`. Any other answer (`undefined` for a
  dead process, a raised `badarg`) is unconstrained.
* `erlang:raise(Class, Reason, Trace)` with a class atom and a `WfStacktrace` `Trace`: the
  outcome is raised, of that class and reason (its trace is not stated).
Every other request is unconstrained. -/
def StacktraceContract {World : Type} (atoms : StacktraceAtoms) :
    World → BifRequest → BifOutcome → World → Prop
  | _, ⟨_, modAtom, funAtom, [_, key]⟩, outcome, _ =>
      modAtom = atoms.erlang → funAtom = atoms.processInfo → ∀ value, outcome = .returned value →
        (key = .atom atoms.currentStacktrace → StacktraceItemWf atoms value) ∧
        (key ≠ .atom atoms.currentStacktrace → EveryElem (StacktraceItemWf atoms) value)
  | _, ⟨_, modAtom, funAtom, [.atom cls, reason, trace]⟩, outcome, _ =>
      modAtom = atoms.erlang → funAtom = atoms.raise → WfStacktrace trace →
        ∀ c, atoms.classOf cls = some c →
          ∃ stack, outcome = .raised ⟨c, reason, stack⟩
  | _, _, _, _ => True

/-- The oracle keeps STACKTRACE-ORACLE (TCB-ORACLE: beamrt's `build_stacktrace` output). -/
def Runtime.StacktraceWf {World : Type} (atoms : StacktraceAtoms) (runtime : Runtime World) :
    Prop :=
  OracleRefines runtime.invokeBif (StacktraceContract atoms)

/-- Under the contract, a returned `process_info(Pid, current_stacktrace)` item has a
well-formed trace. -/
theorem Runtime.StacktraceWf.single {World : Type} {atoms : StacktraceAtoms}
    {runtime : Runtime World} (h : runtime.StacktraceWf atoms) (world : World)
    (callerMod : Option Nat) (pid : FullVal) {trace : FullVal} {next : World}
    (ret : runtime.invokeBif world
        ⟨callerMod, atoms.erlang, atoms.processInfo, [pid, .atom atoms.currentStacktrace]⟩ =
      (.returned (.tuple [.atom atoms.currentStacktrace, trace]), next)) :
    WfStacktrace trace := by
  have c := h world ⟨callerMod, atoms.erlang, atoms.processInfo,
    [pid, .atom atoms.currentStacktrace]⟩
  rw [ret] at c
  exact (c rfl rfl _ rfl).1 rfl trace rfl

/-- Under the contract, a returned `process_info(Pid, Keys)` for a key list (any second argument
other than the bare `current_stacktrace` atom) has a well-formed trace in every
`{current_stacktrace, Trace}` element of the returned list. -/
theorem Runtime.StacktraceWf.list {World : Type} {atoms : StacktraceAtoms}
    {runtime : Runtime World} (h : runtime.StacktraceWf atoms) (world : World)
    (callerMod : Option Nat) (pid keys : FullVal) {value : FullVal} {next : World}
    (notSingle : keys ≠ .atom atoms.currentStacktrace)
    (ret : runtime.invokeBif world
        ⟨callerMod, atoms.erlang, atoms.processInfo, [pid, keys]⟩ = (.returned value, next)) :
    EveryElem (StacktraceItemWf atoms) value := by
  have c := h world ⟨callerMod, atoms.erlang, atoms.processInfo, [pid, keys]⟩
  rw [ret] at c
  exact (c rfl rfl _ rfl).2 notSingle

/-- Under the contract, `erlang:raise/3` with a class atom and a well-formed trace raises. -/
theorem Runtime.StacktraceWf.raise {World : Type} {atoms : StacktraceAtoms}
    {runtime : Runtime World} (h : runtime.StacktraceWf atoms) (world : World)
    (callerMod : Option Nat) {clsAtom : Nat} {cls : ExcClass} (reason : FullVal)
    {trace : FullVal} (hc : atoms.classOf clsAtom = some cls) (wf : WfStacktrace trace) :
    ∃ stack, (runtime.invokeBif world
        ⟨callerMod, atoms.erlang, atoms.raise, [.atom clsAtom, reason, trace]⟩).1 =
      .raised ⟨cls, reason, stack⟩ :=
  h world ⟨callerMod, atoms.erlang, atoms.raise, [.atom clsAtom, reason, trace]⟩ rfl rfl wf cls hc

/-- The empty trace is well formed: the contract is satisfiable (it does not make a conclusion
under it vacuous). -/
theorem WfStacktrace.nil_wf : WfStacktrace .nil := .nil

/-- A frame of the shape beamrt builds, `{M, F, Arity, [{line, L}]}`, is well formed. -/
theorem WfFrame.beamrt (m f lineAtom : Nat) (arity line : Nat) :
    WfFrame (.tuple [.atom m, .atom f, .int arity,
      .cons (.tuple [.atom lineAtom, .int line]) .nil]) :=
  ⟨Int.natCast_nonneg arity, .cons _ .nil⟩

/-- The oracle of the non-vacuity witness: `raise/3` with a class atom raises that class and
reason with an empty trace, every other request returns `[]`. -/
def stacktraceWitnessOracle (atoms : StacktraceAtoms) : BifOracle Unit
  | w, ⟨_, _, _, [.atom cls, reason, _]⟩ =>
      match atoms.classOf cls with
      | some c => (.raised ⟨c, reason, .nil⟩, w)
      | none => (.returned .nil, w)
  | w, _ => (.returned .nil, w)

/-- Non-vacuity: the witness oracle keeps the contract. -/
theorem stacktraceWf_satisfiable (atoms : StacktraceAtoms) (base : Runtime Unit) :
    ({ base with invokeBif := stacktraceWitnessOracle atoms } : Runtime Unit).StacktraceWf
      atoms := by
  intro world request
  rcases request with ⟨callerMod, modAtom, funAtom, args⟩
  match args with
  | [_, key] =>
    intro _ _ value hv
    simp only [stacktraceWitnessOracle] at hv
    cases hv
    exact ⟨fun _ trace h => (nomatch h), fun _ => EveryElem.nil⟩
  | [.atom cls, reason, trace] =>
    intro _ _ _ c hc
    exact ⟨.nil, by simp [stacktraceWitnessOracle, hc]⟩
  | [] | [_] | [.int _, _, _] | [.floatBits _, _, _] | [.nil, _, _] | [.cons _ _, _, _]
  | [.tuple _, _, _] | [.bitstring _, _, _] | [.map _, _, _] | [.fn _ _, _, _]
  | [.record _ _ _ _, _, _] | [.pid _, _, _] | [.port _, _, _] | [.ref _, _, _]
  | [.matchCtx _, _, _] | [.rawStacktrace _ _, _, _] | [.i64 _, _, _] | [.f64 _, _, _]
  | [.bool _, _, _] | _ :: _ :: _ :: _ :: _ => trivial

end BeamcProofs.Spec
