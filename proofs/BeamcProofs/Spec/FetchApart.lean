import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Spec.F0Builtins

/-!
# `FetchApart`: the machine is some messages ahead, a send to itself included

The compiled code fetches signals at calls where the source has no counterpart (a Yield), so its world may have
fetched `msgs` that the source has not. After a call both make, a BIF's that goes on in compiled code (by its value or by
its exception edge) or a send, the two worlds have to be `msgs` apart again. `Runtime.Fetches` cannot say so of a send to
itself: with `m₁` fetched by the machine only, the source's queue becomes `[m₁, m]` and the machine's `[m]`, and a fetch
from the source's world takes both (`queueWitness_not_fetches`). `Runtime.Apart` says instead how the two worlds came
about: from one world, by the machine's own fetches and by the same calls made on both sides.

On the strict route no BIF call goes on in compiled code (every one is a tail call), so nothing there takes this:
`Runtime.FetchLocal` is enough. `FetchApart` is a premise of the CUT statement only (`CUT-WORLD-AHEAD`), not a part of
`ArrivalsOk`.
-/

namespace BeamcProofs.Spec

variable {World : Type}

/-- **The machine's world `w'` has fetched `msgs` that the source's `w` has not**, for the process `pid`: both came from
one world, by fetches of the machine alone (that bring no exit: one that does ends the process inside the runtime call)
and by calls both made with the same arguments, a builtin among `commutes` or a send. -/
inductive Runtime.Apart (runtime : Runtime World) (pid : EntityId) (commutes : Nat → Nat → Nat → Prop) :
    World → List (Bool × FullVal) → World → Prop
  | same (w : World) : Runtime.Apart runtime pid commutes w [] w
  | fetch {w w' w'' : World} {msgs : List (Bool × FullVal)} {f : Fetched} :
      Runtime.Apart runtime pid commutes w msgs w' → runtime.Drains pid w' f w'' → f.exit = none →
      Runtime.Apart runtime pid commutes w (msgs ++ f.messages) w''
  | builtin {w w' : World} {msgs : List (Bool × FullVal)} (callerMod modAtom funAtom : Nat) (args : List FullVal) :
      commutes modAtom funAtom args.length → Runtime.Apart runtime pid commutes w msgs w' →
      Runtime.Apart runtime pid commutes (runtime.bifStep w callerMod modAtom funAtom args).2.1 msgs
        (runtime.bifStep w' callerMod modAtom funAtom args).2.1
  | send {w w' : World} {msgs : List (Bool × FullVal)} (destination message : FullVal) :
      Runtime.Apart runtime pid commutes w msgs w' →
      Runtime.Apart runtime pid commutes (runtime.send w pid destination message).2 msgs
        (runtime.send w' pid destination message).2

/-- **`FETCH-APART`**, for the process `pid` that makes the calls and the requests `commutes` (the admission rule
`fetch_commutes`): what two worlds `msgs` apart agree on.

* `builtin`: a call among `commutes` answers the same on both (what it emits then agrees too, `bifStep_trace_of_outcome`),
  whether it returns or raises.
* `send`: a send has the same outcome on both. beamrt's `send_impl` fails by its destination alone, and a fetch changes
  no registered name.
* `look`: the source's next look finds `msgs`, then what the machine's next look finds, and both end in one world.
* `nifLoaded`: both worlds agree on whether a NIF is loaded for any MFA (`Drains` and `send` never modify the NIF table,
  and `Runtime.Apart.builtin` runs the same `(callerMod, modAtom, funAtom, args)` on both sides; even though
  `erlang:load_nif/2` is in `f0Builtins`, `b_load_nif`'s update to `nifLoaded` depends only on the caller module and
  current loaded state, never on fetched signals `msgs`, so equality is preserved inductively).

**The admission rule**, read from beamrt per BIF: the call neither puts a signal on its caller's own
inbound queue, nor changes how a signal already there will be handled. Without the second half `look` is false,
because beamrt decides at the fetch: `process_flag(trap_exit, true)` turns a queued exit signal into a
message for the side that has not fetched it yet; `unlink/1`, `demonitor/1,2` and `unalias/1` likewise.
**None of these may be admitted for a call that returns into compiled code under this clause.** A call that breaks the
first half alone, by putting the same signal at the end of both queues, would keep the clause as a send does; none is
admitted, and one that is needs its own audit (a link to a dead process puts one only if the process is dead by then).

**A send** keeps the second half, and what it puts on the sender's own queue is the same on both sides, at the end: beamrt
puts a message to itself behind what the source has there still, and never in the mailbox, whether the destination is its
pid, its registered name or an alias (whether an alias still holds is decided at the fetch, in the queue's order, so a
one-shot alias takes the same message on both sides). So is what a port answers its own sender
(`{Port, closed}`, `{Port, connected}`, the exit signal `badsig`): on a native target `port_message` drops `from`, so a port
reaches the sender by signals only. A host port of the bare Wasm reactor keeps it, so a certified build for that target
has to read this clause again.

**What a fetch and a `World` are here:**
* **a signal another process sends is the fetch's, never the call's**: a world has every such signal
  from the start, the ones sent later or during the call too, in the batches beamrt's drains take in
  this run, and a call moves none to another batch. A drain that finds the queue empty takes an empty
  batch, and the world moves past it. A batch can be fetched from the point of the run where its drain
  is (after which BIF and send requests and looks); a fetch asked earlier brings nothing and leaves the
  world as it is. The batch of a drain inside a call counts as before that call: it can be fetched
  from the call's `w` (`ArrivalsOk.exitFetched` asks for this). `Runtime.pendingExit` agrees: an exit
  that ends the process inside a call from `w` is in `w`'s next batch. What a call may fold in is other
  processes' work on what they share, the ETS tables and persistent terms, the same on both sides; a fetch changes none of it that an admitted BIF reads
  (`FetchLocal`);
* the clock's reading (`monotonic_time/1`, `os:system_time/1`) belongs to the request: a fetch does not
  advance time, so the two sides read the same;
* only worlds a certified image can be in: no process has sent this one a `process_flag(Pid,
  save_calls, N)` request, whose place in the order would show in the call log of every BIF (nothing
  admitted sends one), nor asked for its `process_info/1,2` or `process_display/2`, whose answer or
  printed stack tells how far the process has got: its memory, reductions, place in the code, last
  calls, and whether it has a priority alias yet (`alias/1` makes one). None of the three is admitted;
  admitting any of them needs this clause revisited;
* nor has one asked it for anything a fetch answers (`is_process_alive/1`, `group_leader/2`, `process_flag/3`,
  `suspend_process/1,2`, `garbage_collect/2`, `check_process_code/2`): the answer goes on the asker's queue, so a send to
  the asker would come after it on the side that has fetched the request and before it on the other, and `look` ends in two
  worlds. No admitted builtin asks; one that does needs this clause revisited;
* nobody names a reference beamrt has not given out yet (`list_to_ref/1` and `binary_to_term` are not
  admitted): a signal for the alias an `alias/1` call makes is sent after that call, so its batch
  cannot be fetched before the call and is never in `msgs` (`alias/1` drains nowhere inside: only the builtins that yield part-way are out while the scheduler fetches);
* only fetches that bring no exit: one that does ends the process inside the runtime call.

**For a call that raises as for one that returns.** A builtin's call with an exception edge is admitted
on the CUT route (U1): after it raised, the same frame runs on at the edge's block, and the two worlds
have to be the same fetches apart there too. The rule above is asked of the call whatever its outcome:
the audit of an admitted BIF reads its raising paths too. An exception that leaves the frame needs no clause: it leaves every compiled frame (`RULES.md` EXC-UNWIND-MULTI).

**`pid` is a parameter, not "every process"**: `bifStep` names no caller, and the rule speaks of the
caller's queue only. A BIF that keeps the rule may still send to another process, and of that one's
queue the clause would be false. A statement takes it at the pid of the process it runs.

A runtime clause meant to hold of beamrt for good, like `FETCH-LOCAL`. -/
structure Runtime.FetchApart (runtime : Runtime World) (pid : EntityId) (commutes : Nat → Nat → Nat → Prop) :
    Prop where
  builtin : ∀ {w w' msgs} callerMod modAtom funAtom args, commutes modAtom funAtom args.length →
    runtime.Apart pid commutes w msgs w' →
    (runtime.bifStep w' callerMod modAtom funAtom args).1 = (runtime.bifStep w callerMod modAtom funAtom args).1
  send : ∀ {w w' msgs} destination message, runtime.Apart pid commutes w msgs w' →
    (runtime.send w' pid destination message).1 = (runtime.send w pid destination message).1
  look : ∀ {w w' msgs}, runtime.Apart pid commutes w msgs w' →
    runtime.look w pid = (runtime.look w' pid).map fun (ms, next) => (msgs ++ ms, next)
  nifLoaded : ∀ {w w' msgs} modAtom funAtom arity, runtime.Apart pid commutes w msgs w' →
    runtime.nifLoaded w' modAtom funAtom arity = runtime.nifLoaded w modAtom funAtom arity

/-- **The premise the CUT statement takes**: `FetchApart` for the builtins admitted by name
(`F0Builtin`, `certified.rs` `ADMITTED`), under the linked atom names. **Not** for the calls the
certified gate admits by their arguments (#1772's rows, #2102's `F0BifCall`): `process_flag(trap_exit,
true)` is one and breaks the rule, so the clause would be false of them. They need no clause here: the
CUT route takes a BIF call that goes on in compiled code only for an `F0Builtin`
(`f0_builtin` in `segprod.rs`, at a direct call and at the packed resolver). To admit such a row on that route, `commutes` has to read the arguments too. -/
def Runtime.F0FetchApart (runtime : Runtime World) (pid : EntityId) (names : List String) : Prop :=
  runtime.FetchApart pid fun m f a => F0Builtin (names.getD m "") (names.getD f "") a

/-- BIFs known to break the admission rule `fetch_commutes`, or not yet cleared of it (SF's audit,
12-22; `exit/2,3` and `exit_signal/2,3` to itself, `monitor/2,3` of a dead process or name,
`group_leader/2` against a queued request of the same kind: Fable, E), and those that ask another process for
something a fetch answers, with the `erts_internal` calls they make. **Not complete**: a BIF not listed here may still break the rule, and every
admission has to read it. -/
def fetchCommuteBreakers : List (String × String × Nat) :=
  [("erlang", "process_flag", 2), ("erlang", "process_flag", 3), ("erlang", "link", 1), ("erlang", "link", 2),
    ("erlang", "unlink", 1), ("erlang", "demonitor", 1), ("erlang", "demonitor", 2),
    ("erlang", "unalias", 1), ("erlang", "group_leader", 0),
    ("erlang", "group_leader", 2), ("erlang", "exit", 2), ("erlang", "exit", 3),
    ("erlang", "exit_signal", 2), ("erlang", "exit_signal", 3), ("erlang", "monitor", 2),
    ("erlang", "monitor", 3), ("erlang", "send", 2), ("erlang", "send", 3),
    ("erlang", "!", 2), ("erlang", "is_process_alive", 1), ("erlang", "suspend_process", 1),
    ("erlang", "suspend_process", 2), ("erlang", "garbage_collect", 2), ("erlang", "check_process_code", 2),
    ("erts_internal", "is_process_alive", 2), ("erts_internal", "suspend_process", 2),
    ("erts_internal", "group_leader", 2), ("erts_internal", "group_leader", 3), ("erts_internal", "process_flag", 3),
    ("erts_internal", "request_system_task", 3), ("erts_internal", "request_system_task", 4)]

/-- None of them is admitted by name: admitting one breaks this proof, not the clause silently. -/
theorem f0Builtins_no_breaker : ∀ b ∈ fetchCommuteBreakers, b ∉ f0Builtins := by decide

/-- Every `Runtime.Sync`-admitted (`fetch_local: false`) builtin is deliberately disjoint from
`f0Builtins` and belongs to `fetchCommuteBreakers`. -/
theorem f0SyncBuiltins_disjoint : ∀ b ∈ f0SyncBuiltins, b ∉ f0Builtins := by decide

theorem f0SyncBuiltins_are_breakers : ∀ b ∈ f0SyncBuiltins, b ∈ fetchCommuteBreakers := by decide

theorem Runtime.Fetches.apart {runtime : Runtime World} {pid : EntityId} {commutes : Nat → Nat → Nat → Prop}
    {w₀ w w' : World} {msgs₀ msgs : List (Bool × FullVal)} (a : runtime.Apart pid commutes w₀ msgs₀ w)
    (h : runtime.Fetches pid w msgs none w') : runtime.Apart pid commutes w₀ (msgs₀ ++ msgs) w' := by
  generalize hx : (none : Option FullVal) = x at h
  induction h generalizing msgs₀ with
  | done => simpa using a
  | @fetch w w₁ w' f msgs exit hf _ ih =>
    have hfe : f.exit = none := by
      cases he : f.exit with
      | none => rfl
      | some e => rw [he] at hx; cases hx
    have := ih (.fetch a hf hfe) (by rw [hfe] at hx; simpa using hx)
    simpa [List.append_assoc] using this

/-! ## Runtimes that have it -/

/-- A runtime where nothing arrives has it, for any set of requests: the two worlds are one. -/
theorem Runtime.OneProcess.fetchApart {runtime : Runtime World} (one : runtime.OneProcess)
    {pid : EntityId} {commutes : Nat → Nat → Nat → Prop} : runtime.FetchApart pid commutes := by
  have eq : ∀ {w w' msgs}, runtime.Apart pid commutes w msgs w' → msgs = [] ∧ w' = w := by
    intro w w' msgs h
    induction h with
    | same => exact ⟨rfl, rfl⟩
    | @fetch w w' w'' msgs f _ d _ ih =>
      have e := d.1
      rw [one.1] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨by rw [ih.1]; rfl, ih.2⟩
    | builtin _ _ _ _ _ _ ih => exact ⟨ih.1, by rw [ih.2]⟩
    | send _ _ _ ih => exact ⟨ih.1, by rw [ih.2]⟩
  refine ⟨fun _ _ _ _ _ h => ?_, fun _ _ h => ?_, fun h => ?_, fun _ _ _ h => ?_⟩
  · rw [(eq h).2]
  · rw [(eq h).2]
  · obtain ⟨rfl, rfl⟩ := eq h
    cases runtime.look _ pid <;> simp
  · rw [(eq h).2]

/-- So has one whose calls answer the same in every world, never changes `nifLoaded`, and never looks. -/
theorem Runtime.fetchApart_of_same {runtime : Runtime World}
    (builtin : ∀ w w' callerMod modAtom funAtom args, (runtime.bifStep w' callerMod modAtom funAtom args).1 =
      (runtime.bifStep w callerMod modAtom funAtom args).1)
    (send : ∀ w w' pid destination message,
      (runtime.send w' pid destination message).1 = (runtime.send w pid destination message).1)
    (look : ∀ w pid, runtime.look w pid = none)
    (nifLoaded : ∀ w w' modAtom funAtom arity,
      runtime.nifLoaded w' modAtom funAtom arity = runtime.nifLoaded w modAtom funAtom arity)
    {pid : EntityId} {commutes : Nat → Nat → Nat → Prop} :
    runtime.FetchApart pid commutes :=
  ⟨fun _ _ _ _ _ _ => builtin .., fun _ _ _ => send .., fun _ => by rw [look, look]; rfl,
    fun _ _ _ _ => nifLoaded ..⟩

/-- `arrivalWitness`, where a message does arrive, is one. -/
theorem Runtime.arrivalWitness_fetchApart {pid : EntityId} {commutes : Nat → Nat → Nat → Prop} :
    Runtime.arrivalWitness.FetchApart pid commutes :=
  Runtime.fetchApart_of_same
    (fun _ _ _ modAtom funAtom args => by
      unfold Runtime.bifStep
      cases pureOutcome Runtime.arrivalWitness.atomNames modAtom funAtom args <;> rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)

/-- A process alone with its inbound queue, and the number of BIF calls it has seen, which every call the oracle answers
counts (as `alias/1` adds an alias). A send puts the message at the end of the queue, whomever it names (itself); a fetch and
a look take the whole of it. -/
def Runtime.queueWitness : Runtime (List (Bool × FullVal) × Nat) where
  atoms := ⟨0, 0⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif w _ := (.returned .nil, (w.1, w.2 + 1))
  send w _ _ m := (.returned m, (w.1 ++ [(false, m)], w.2))
  fetch w _ := ({ messages := w.1 }, ([], w.2))
  look w _ := some (w.1, ([], w.2))

/-- Two of its worlds `msgs` apart: the source's queue is `msgs`, then the machine's. -/
theorem Runtime.queueWitness_queue {pid : EntityId} {commutes : Nat → Nat → Nat → Prop}
    {w w' : List (Bool × FullVal) × Nat} {msgs : List (Bool × FullVal)}
    (h : Runtime.queueWitness.Apart pid commutes w msgs w') : w.1 = msgs ++ w'.1 ∧ w.2 = w'.2 := by
  have step : ∀ callerMod modAtom funAtom args, ∃ k, ∀ w,
      (Runtime.queueWitness.bifStep w callerMod modAtom funAtom args).2.1 = (w.1, w.2 + k) := by
    intro callerMod modAtom funAtom args
    unfold Runtime.bifStep
    cases pureOutcome Runtime.queueWitness.atomNames modAtom funAtom args with
    | some i => exact ⟨0, fun _ => rfl⟩
    | none => exact ⟨1, fun _ => rfl⟩
  induction h with
  | same => exact ⟨rfl, rfl⟩
  | @fetch w w' w'' msgs f _ d _ ih =>
    have e := d.1
    simp only [Runtime.queueWitness, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simpa using ih
  | builtin callerMod modAtom funAtom args _ _ ih =>
    obtain ⟨k, hk⟩ := step callerMod modAtom funAtom args
    rw [hk, hk]
    exact ⟨ih.1, by rw [ih.2]⟩
  | send _ m _ ih => exact ⟨by simp only [Runtime.queueWitness]; rw [ih.1, List.append_assoc], ih.2⟩

/-- It has the clause. -/
theorem Runtime.queueWitness_fetchApart {pid : EntityId} {commutes : Nat → Nat → Nat → Prop} :
    Runtime.queueWitness.FetchApart pid commutes where
  builtin callerMod modAtom funAtom args _ _ := by
    unfold Runtime.bifStep
    cases pureOutcome Runtime.queueWitness.atomNames modAtom funAtom args <;> rfl
  send _ _ _ := rfl
  look h := by
    obtain ⟨e₁, e₂⟩ := Runtime.queueWitness_queue h
    simp [Runtime.queueWitness, e₁, e₂]
  nifLoaded _ _ _ _ := rfl

/-- **The send to itself**: the machine fetched `m₁`, then both sent `m`. The worlds are `[m₁]` apart. -/
theorem Runtime.queueWitness_selfSend (pid : EntityId) (commutes : Nat → Nat → Nat → Prop) (m₁ m dest : FullVal) :
    Runtime.queueWitness.Apart pid commutes ([(false, m₁), (false, m)], 0) [(false, m₁)] ([(false, m)], 0) :=
  .send (w := ([(false, m₁)], 0)) (w' := ([], 0)) dest m
    (.fetch (msgs := []) (f := { messages := [(false, m₁)] }) (.same _) ⟨rfl, by simp [Runtime.queueWitness]⟩ rfl)

/-- ... and no fetches lead from one to the other: `Runtime.Fetches` cannot say this. -/
theorem Runtime.queueWitness_not_fetches (pid : EntityId) (m₁ m : FullVal) (msgs : List (Bool × FullVal))
    (exit : Option FullVal) :
    ¬ Runtime.queueWitness.Fetches pid ([(false, m₁), (false, m)], 0) msgs exit ([(false, m)], 0) := by
  have ends : ∀ {w w' msgs exit}, Runtime.queueWitness.Fetches pid w msgs exit w' → w' = w ∨ w'.1 = [] := by
    intro w w' msgs exit h
    induction h with
    | done => exact .inl rfl
    | fetch d _ ih =>
      have e := congrArg Prod.snd d.1
      subst e
      exact .inr (ih.elim (fun e => by rw [e]; rfl) id)
  intro h
  rcases ends h with e | e <;> simp at e

/-! ## `Sync`: explicit source-side prefix catch-up for `fetch_local: false` calls (Wall 1 / A2) -/

/-- **Source-side prefix catch-up** (`Runtime.Sync`, Wall 1 Route A2): when the machine's world
`w'` leads the source's world `w` by `msgs` (`runtime.Apart pid commutes w msgs w'`), an explicit
source-side silent/stuttering `sync` step (`drainPrefix w pid msgs w'`) executes that leading
control batch so both sides stand at the same world `w'` (`Apart.same w'`), leaving any `selfSend`
enqueued behind `msgs` untouched. A subsequent `!commutes` (`fetch_local: false`) atomic BIF
(`put/2`, `erase/0,1`, `group_leader/0`, `link/1`, `unlink/1`, `monitor/2`, `demonitor/1`, `exit/2`,
…) then steps identically on both sides without weakening `COMMUTE`.

**Explicit TCB clauses (Fable pre-review, 2027-01-01)**:
1. **Source-side step extension (not implicit world teleportation)**: `drainPrefix` specifies an
   explicit silent/stuttering `sync` step added to the source semantics when `f.exit = none`, never
   an unstated lemma about unmodified `FullMachine`.
2. **Control-signal side effects and `Trace = []`**: `msgs` records only mailbox arrivals
   (`f.messages`), not replies to other processes (e.g., `process_info` answers sent to `Q`). The
   `sync` step stands for executing the machine's prior fetched control-signal batch at this same
   logical source point, restricted to silent signals (`Trace = []`) so no externally visible trace
   event is dropped.
3. **Excluded `send`-sensitive queries**: preserves the exclusions in `FetchApart.lean:77-81`,
   in particular `process_info(messages | message_queue_len)` (which has a real `0` vs `1`
   counterexample under `self-send`). `dictionary`, `links`, `monitors`, and `exit` signal ordering
   are unaffected because `!commutes` BIFs execute in `w'` after `sync` resets to `Apart.same w'`. -/
structure Runtime.Sync (runtime : Runtime World) (pid : EntityId) (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop) : Prop where
  /-- Every `Apart` lead `msgs` can be caught up to `w'` by an explicit silent source `sync` step. -/
  sync : ∀ {w w' msgs}, runtime.Apart pid commutes w msgs w' → drainPrefix w pid msgs w'
  /-- `drainPrefix` preserves `look` up to the drained prefix `msgs` (non-vacuous: rejects
  `drainPrefix := fun _ _ _ _ => True`). -/
  look_prefix : ∀ {w w' msgs}, drainPrefix w pid msgs w' →
    runtime.look w pid = (runtime.look w' pid).map fun (ms, next) => (msgs ++ ms, next)
  /-- `drainPrefix` preserves `fetchedExit` (no hidden exit signal dropped or injected). -/
  exit_kept : ∀ {w w' msgs}, drainPrefix w pid msgs w' →
    runtime.fetchedExit w' = runtime.fetchedExit w

/-- **Explicit source-side silent/stuttering `sync` step** on `World` (with delivered batch `msgs`
and `Trace = []`): executes `drainPrefix`. Callers with a `Mailbox` (e.g., `CertCheck.WorldAheadRow`)
apply `enqueueAll mb msgs` so priority/ordinary lanes and arrival IDs stay aligned. -/
inductive SyncStep (runtime : Runtime World) (pid : EntityId) (commutes : Nat → Nat → Nat → Prop)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop) :
    World → List (Bool × FullVal) → World → Prop where
  | sync {w w' : World} {msgs : List (Bool × FullVal)} :
      drainPrefix w pid msgs w' →
      SyncStep runtime pid commutes drainPrefix w msgs w'

/-- **R10 witness**: `Runtime.queueWitness` admits `Runtime.Sync` via exact prefix stripping
(`w.1 = msgs ++ w'.1 ∧ w.2 = w'.2`), even in the `self-send` case where `Runtime.Fetches` fails
(`queueWitness_not_fetches`). -/
theorem Runtime.queueWitness_sync {pid : EntityId} {commutes : Nat → Nat → Nat → Prop} :
    Runtime.queueWitness.Sync pid commutes (fun w _ msgs w' => w.1 = msgs ++ w'.1 ∧ w.2 = w'.2) where
  sync h := Runtime.queueWitness_queue h
  look_prefix h := by
    simp [Runtime.queueWitness, h.1, h.2]
  exit_kept _ := rfl

/-- **Non-empty self-send prefix witness (R10)**: `queueWitness_sync` catches up
`[(false, m₁), (false, m)]` past `[(false, m₁)]` to `[(false, m)]`, leaving `self-send` `m` intact. -/
theorem Runtime.queueWitness_sync_selfSend (pid : EntityId) (commutes : Nat → Nat → Nat → Prop)
    (m₁ m dest : FullVal) :
    SyncStep Runtime.queueWitness pid commutes
      (fun w _ msgs w' => w.1 = msgs ++ w'.1 ∧ w.2 = w'.2)
      ([(false, m₁), (false, m)], 0) [(false, m₁)] ([(false, m)], 0) := by
  exact .sync (Runtime.queueWitness_sync.sync (Runtime.queueWitness_selfSend pid commutes m₁ m dest))

end BeamcProofs.Spec
