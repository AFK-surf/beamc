import BeamcProofs.Spec.FullRuntime
import BeamcProofs.Spec.F0Builtins

/-!
# `FetchCommute`: an admitted BIF commutes with earlier fetches

The compiled code fetches signals at calls where the source has no counterpart (a Yield), so its
world may be some fetches ahead of the source's (`MachRel.ahead`). After a BIF call that goes on in
compiled code, by its value or by its exception edge, the two worlds have to be the same fetches
apart again; `Runtime.FetchLocal` says only that the call answers the same on both. On the strict route no BIF call goes on in compiled code
(every one is a tail call), so nothing there takes this: it is a premise of the CUT statement only
(`CUT-WORLD-AHEAD`), not a part of `ArrivalsOk`.
-/

namespace BeamcProofs.Spec

variable {World : Type}

/-- **`FETCH-COMMUTE`**, for the process `pid` that makes the calls and the requests `commutes` (the
admission rule `fetch_commutes`): two worlds
`msgs` apart before a call are `msgs` apart after it, the same messages in the same order, whether it
returns a value or raises. It speaks of the worlds only: that the call answers the same on both is `FetchLocal`.
`Fetches.trans` then adds what the call itself fetches.

**The admission rule**, read from beamrt per BIF: the call neither puts a signal on its caller's own
inbound queue, nor changes how a signal already there will be handled. Without the first half the
clause is false because a fetch empties the queue: the source's later fetch would bring the new signal
together with `msgs` (a send to itself; a link to a dead process). Without the second it is false
because beamrt decides at the fetch: `process_flag(trap_exit, true)` turns a queued exit signal into a
message for the side that has not fetched it yet; `unlink/1`, `demonitor/1,2` and `unalias/1` likewise.
**None of these may be admitted for a call that returns into compiled code under this clause.**

**Of `Runtime.look` and `Runtime.expired` too**: a `Fetches` step says that the next look finds the
messages of the fetch first (`Runtime.Drains`) and that no wait has timed out in the world it leaves.
So the clause also says that the call leaves the next look in step on both sides, and that it does
not make a wait time out. Both hold of a call that keeps the rule: it takes nothing from the queue or
the mailbox, and only a wait's own poll answers "timed out".

**What a fetch and a `World` are here:**
* **a signal another process sends is the fetch's, never the call's**: a world has every such signal
  from the start, the ones sent later or during the call too, in the batches beamrt's drains take in
  this run, and a call moves none to another batch. A drain that finds the queue empty takes an empty
  batch, and the world moves past it. A batch can be fetched from the point of the run where its drain
  is (after which BIF, send and wait requests); a fetch asked earlier brings nothing and leaves the
  world as it is. The batch of a drain inside a call counts as before that call: it can be fetched
  from the call's `w` (`ArrivalsOk.exitFetched` asks for this). `Runtime.pendingExit` agrees: an exit
  that ends the process inside a call from `w` is in `w`'s next batch. (If the call brought the
  signals, the clause would be false: the source's next fetch would bring `msgs` and the new signal
  together.) What a call may fold in is other processes' work on what they share, the ETS tables and
  persistent terms, the same on both sides; a fetch changes none of it that an admitted BIF reads
  (`FetchLocal`);
* the clock's reading (`monotonic_time/1`, `os:system_time/1`) belongs to the request: a fetch does not
  advance time, so the two sides read the same;
* only worlds a certified image can be in: no process has sent this one a `process_flag(Pid,
  save_calls, N)` request, whose place in the order would show in the call log of every BIF (nothing
  admitted sends one), nor asked for its `process_info/1,2` or `process_display/2`, whose answer or
  printed stack tells how far the process has got: its memory, reductions, place in the code, last
  calls, and whether it has a priority alias yet (`alias/1` makes one). None of the three is admitted;
  admitting any of them needs this clause revisited;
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
def Runtime.FetchCommute (runtime : Runtime World) (pid : EntityId) (commutes : Nat → Nat → Nat → Prop) :
    Prop :=
  ∀ w w' msgs callerMod modAtom funAtom args,
    commutes modAtom funAtom args.length →
    runtime.Fetches pid w msgs none w' →
    runtime.Fetches pid (runtime.bifStep w callerMod modAtom funAtom args).2.1 msgs none
      (runtime.bifStep w' callerMod modAtom funAtom args).2.1

/-- **The premise the CUT statement takes**: `FetchCommute` for the builtins admitted by name
(`F0Builtin`, `certified.rs` `ADMITTED`), under the linked atom names. **Not** for the calls the
certified gate admits by their arguments (#1772's rows, #2102's `F0BifCall`): `process_flag(trap_exit,
true)` is one and breaks the rule, so the clause would be false of them. They need no clause here: the
CUT route takes a BIF call that goes on in compiled code only for an `F0Builtin`
(`f0_builtin` in `segprod.rs`, at a direct call and at the packed resolver). To admit such a row on that route, `commutes` has to read the arguments too. -/
def Runtime.F0FetchCommute (runtime : Runtime World) (pid : EntityId) (names : List String) : Prop :=
  runtime.FetchCommute pid fun m f a => F0Builtin (names.getD m "") (names.getD f "") a

/-- BIFs known to break the admission rule `fetch_commutes`, or not yet cleared of it (SF's audit,
12-22; `exit/2,3` and `exit_signal/2,3` to itself, `monitor/2,3` of a dead process or name,
`group_leader/2` against a queued request of the same kind: Fable, E). **Not complete**: a BIF not listed here may still break the rule, and every
admission has to read it. -/
def fetchCommuteBreakers : List (String × String × Nat) :=
  [("erlang", "process_flag", 2), ("erlang", "process_flag", 3), ("erlang", "link", 1), ("erlang", "link", 2),
    ("erlang", "unlink", 1), ("erlang", "demonitor", 1), ("erlang", "demonitor", 2),
    ("erlang", "unalias", 1), ("erlang", "group_leader", 0),
    ("erlang", "group_leader", 2), ("erlang", "exit", 2), ("erlang", "exit", 3),
    ("erlang", "exit_signal", 2), ("erlang", "exit_signal", 3), ("erlang", "monitor", 2),
    ("erlang", "monitor", 3), ("erlang", "send", 2), ("erlang", "send", 3),
    ("erlang", "!", 2)]

/-- None of them is admitted by name: admitting one breaks this proof, not the clause silently. -/
theorem f0Builtins_no_breaker : ∀ b ∈ fetchCommuteBreakers, b ∉ f0Builtins := by decide

/-- A runtime where nothing arrives has it, for any set of requests. -/
theorem Runtime.OneProcess.fetchCommute {runtime : Runtime World} (one : runtime.OneProcess)
    {pid : EntityId} {commutes : Nat → Nat → Nat → Prop} : runtime.FetchCommute pid commutes := by
  intro w w' msgs callerMod modAtom funAtom args _ h
  obtain ⟨rfl, -, rfl⟩ := Runtime.Fetches.of_oneProcess one h
  exact .done _

/-- So has a runtime where a message does arrive. -/
theorem Runtime.arrivalWitness_fetchCommute {pid : EntityId} {commutes : Nat → Nat → Nat → Prop} :
    Runtime.arrivalWitness.FetchCommute pid commutes := by
  intro w w' msgs callerMod modAtom funAtom args _ h
  have same : ∀ w, (Runtime.arrivalWitness.bifStep w callerMod modAtom funAtom args).2.1 = w := by
    intro w
    unfold Runtime.bifStep
    cases hp : pureOutcome Runtime.arrivalWitness.atomNames modAtom funAtom args <;> rfl
  rw [same, same]
  exact h

/-- A runtime with both at once: a world holds whether a message waits, which the next fetch delivers,
and how many BIF calls it has seen, which every call counts (as `alias/1` adds an alias). -/
def Runtime.commuteWitness : Runtime (Bool × Nat) where
  atoms := ⟨0, 0⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif w _ := (.returned .nil, (w.1, w.2 + 1))
  send w _ _ _ := (.returned .nil, w)
  fetch w _ := if w.1 then ({ messages := [(false, .nil)] }, (false, w.2)) else ({}, w)
  look w _ := some (if w.1 then [(false, .nil)] else [], (false, w.2))

theorem Runtime.commuteWitness_fetchCommute {pid : EntityId} {commutes : Nat → Nat → Nat → Prop} :
    Runtime.commuteWitness.FetchCommute pid commutes := by
  intro w w' msgs callerMod modAtom funAtom args _ h
  obtain ⟨k, hk⟩ : ∃ k, ∀ w, (Runtime.commuteWitness.bifStep w callerMod modAtom funAtom args).2.1 =
      (w.1, w.2 + k) := by
    unfold Runtime.bifStep
    cases hp : pureOutcome Runtime.commuteWitness.atomNames modAtom funAtom args with
    | some i => exact ⟨0, fun _ => rfl⟩
    | none => exact ⟨1, fun _ => rfl⟩
  rw [hk, hk]
  generalize (none : Option FullVal) = exit at h ⊢
  induction h with
  | done => exact .done _
  | @fetch w w₁ w' f msgs exit hf _ _ ih =>
    refine .fetch ?_ (fun _ => rfl) ih
    obtain ⟨waits, n⟩ := w
    replace hf := hf.1
    cases waits <;> (cases hf; exact ⟨rfl, rfl⟩)

/-- In it a fetch brings a message, and a BIF call the oracle answers changes the world. -/
theorem Runtime.commuteWitness_moves (pid : EntityId) (request : BifRequest) :
    (Runtime.commuteWitness.fetch (true, 0) pid).1.messages = [(false, .nil)] ∧
      (Runtime.commuteWitness.invokeBif (true, 0) request).2 = (true, 1) := ⟨rfl, rfl⟩

end BeamcProofs.Spec
