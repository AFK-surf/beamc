/-
# `MarksRuntime`: where the native model's ABI marks the runtime (explicit premise, META-RT)

The top theorems quantify over the native model, so its `EventABI` (`model.abi`) says where the
runtime's events, the process's return and exit, and the instance's fail-stop happen. Nothing
constrained it: under an ABI that marks nothing, a run that returns is stuck at the landing and
the conclusion cannot be proved (`abi-nonvacuity`, lead ruling 12-11 10:46 item 3). This premise
writes the clauses of `META-RT` that the proof needs as Lean, for one target (`IsaView`):

* `quiet` (Q1): inside the code section the model has no runtime event, no end and no fail-stop.
  Compiled code enters the runtime only through a relocated branch to a thunk (`R-RT-OSBODY`).
* `landing` (Q2): the boot frame's return landing `bootRet` lies past the text and off every
  thunk address; there the only marks are the return and the exit, one of them always holds
  (`scheduler.rs` `exit_reason_at_exit`: every path finalizes), a return is the value the return
  register represents and an exit the recorded exception's class and reason, or `exit(normal)`.
* `failStopScope` (Q4): the instance fail-stops only at a thunk entry (a relocated branch target):
  only runtime code ends the instance (`fatal::out_of_memory`, `fatal::collection_short`, the
  panic hook). It pins what `failStopAt` means; with `quiet` and `landing` it narrows the
  conclusion's fail-stop escape to runtime calls.

**What Q4 leaves open (`FAILSTOP-SCOPE`, OPEN, V5 with V2; lead ruling 12-11 13:05).** Q4 says
*where* the instance may fail-stop, not *when*: it carries no source condition such as "only when
the host's resources are exhausted". A model whose ABI marks every thunk entry as a fail-stop meets
Q4 as written, and the conclusion is then vacuous after the first runtime call. That gap is the
scoreboard row `FAILSTOP-SCOPE` (`scoreboard/FAILSTOP_GAPS.jsonl`, counted in OPEN TOTAL), which
this premise narrows (fail-stop at a relocated thunk only) but does not close. The thunk-return
clause (a thunk entered from a call site returns along an edge or ends the process) is K2's
`THUNK-RETURN`, not part of this premise.

`landing` relates a native state to any `MachEv` state whose ghost heap is in that state's memory
(`GhostSub`), and asks for uniqueness, not existence: the value (exception) the runtime reports is
the only one the return register (`ctx` exception words) represents in the ghost heap. A word that
represents nothing there constrains nothing; the `MachEv` side then has no end, which is the second
hop's to rule out, not this premise's. Exits compare class and reason only, as the conclusion does
since #1199 (`STRIP`). A process that returns with an exit signal it has fetched is killed there
(`killed`, `SCOPE-LANDING-PENDING`), as on the `MachEv` side (`MachEv.Killed`); the landing reads the
world for it (`Runtime.fetchedExit`). No run of a certified x86-64 program that starts without a
fetched exit gets there with one (`landing_alive_x86`, `landing_alive_x86_cut`); a program with a `RecvPeek` call may.

What is trusted is unchanged (`TCB`): `META-RT` already said these things in prose; this makes
them a premise the proof can use and a reader can check (`PREMISES` 7 → 8).
-/
import BeamcProofs.Top.Pipeline
import BeamcProofs.Sim.MachEv
import BeamcProofs.Top.CalleeSym

namespace BeamcProofs.Top

open BeamcProofs.Spec
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch Abi Outcome ctxWord theNonValue exitOf)

/-- How a target's machine state is read: its program counter, memory and registers (numbered as
`MachEv`'s `regs`). -/
structure IsaView (St : Type) where
  pc : St → Nat
  mem : St → Memory
  reg : St → Nat → BitVec 64

/-- x86-64: `rax` is register 0, `r15` register 15. -/
def x86View : IsaView X86St := ⟨X86St.pc, X86St.mem, X86St.r⟩

/-- AArch64: `x0` .. `x30`. -/
def a64View : IsaView A64St := ⟨A64St.pc, A64St.mem, A64St.x⟩

/-- `MachEv.heapView` with the constant area given as `literals` (the image's, the top theorems'
parameter) instead of through a `Prog`. -/
def landingView {World : Type} (arch : Arch) (literals : ConstArea) (ms : MachEv.State World) :
    HeapView where
  stable a :=
    if (List.range 8).any (fun i => ms.proc.ctxAddrs (a + i)) then none
    else if ms.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ms.m.regs arch.heapReg).toNat then
      Memory.words ms.m.mem a
    else (ms.proc.off a).orElse fun _ => literals a
  bins := ms.proc.bins
  consts := literals

theorem heapView_eq_landingView {World : Type} (arch : Arch) (prog : MachEv.Prog)
    (ms : MachEv.State World) : MachEv.heapView arch prog ms = landingView arch prog.literals ms :=
  rfl

/-- **The ghost heap is in the native memory** (`q2-shape` r3): `ms`'s memory is the native
state's, its `ctx` is at the native `ctx` register, and every word of its heap view (young
generation, `off`, constant area) is the native word at that address, and every off-heap binary
payload `ms` holds (`bins rc`, which `FullRepr.binary` / `subBinary` read for a refc binary) is
the bytes in native memory at that `RcBinary`'s data pointer (`RcBinary.data`, byte offset
`RC_BINARY_DATA_OFFSET` = 32, `crates/beamrt/src/binary.rs:216-237`). Without `bins` two ghost
states that differ only in a payload would both qualify and represent different values, so
`ReturnLanding.repr` could not hold (G4-try, D4). -/
structure GhostSub {St World : Type} (V : IsaView St) (arch : Arch) (mabi : Abi) (literals : ConstArea)
    (ms : MachEv.State World) (s : St) : Prop where
  mem : V.mem s = ms.m.mem
  ctx : ms.proc.ctxAddr = V.reg s arch.ctxReg
  stable : ∀ a x, (landingView arch literals ms).stable a = some x →
    Memory.words (V.mem s) a = some x
  bins : ∀ rc bs, ms.proc.bins rc = some bs → ∃ d : UInt64,
    Memory.words (V.mem s) (rc + 32) = some d ∧
    ∀ i (hi : i < bs.length), V.mem s (BitVec.ofNat 64 (d.toNat + i)) = (bs[i]'hi).toBitVec

/-- The class and reason of the exception recorded in `ms`'s `ctx` (`MachEv.ExcOf` without the
trace, which the conclusion does not compare since #1199). -/
def ExcHead {World : Type} (arch : Arch) (mabi : Abi) (literals : ConstArea) (ms : MachEv.State World)
    (cls : ExcClass) (reason : FullVal) : Prop :=
  mabi.excClassOf (ctxWord mabi ms .excClass) = some cls ∧
    FullRepr (landingView arch literals ms) (ctxWord mabi ms .excReason) reason

/-- `exit(normal)`'s reason, the atom `normal` (atom 18 of the runtime's fixed table;
`MachEv.normalReason` once #1227 lands). -/
def landingNormal : FullVal := .atom 18

/-- **Q1.** Inside the code section the ABI marks nothing. -/
def CodeQuiet {St World : Type} (V : IsaView St) (abi : EventABI St World) (textLength : Nat) :
    Prop :=
  ∀ s, V.pc s < textLength →
    abi.bifAt s = none ∧ (∀ words t, ¬ abi.gcAt s words t) ∧
    (∀ event world next t, ¬ abi.otherEvent s event world next t) ∧
    (∀ e, ¬ abi.exitAt s e) ∧ (∀ v, ¬ abi.returnAt s v) ∧ ¬ abi.failStopAt s

/-- **Q2. The return landing** `ret` (`R-RT-BOOT-RET`; `beamrt_call_xentry`, after `call rsi` /
`blr x1`, on the three call paths of `BootEntered`). -/
structure ReturnLanding {St World : Type} (V : IsaView St) (abi : EventABI St World)
    (runtime : Runtime World) (arch : Arch) (mabi : Abi) (literals : ConstArea)
    (textLength ret : Nat) : Prop where
  outside : textLength ≤ ret
  notThunk : ∀ off, ret ≠ externPc off
  /-- At the landing the only marks are the return and the exit. -/
  quiet : ∀ s, V.pc s = ret →
    abi.bifAt s = none ∧ (∀ words t, ¬ abi.gcAt s words t) ∧
    (∀ event world next t, ¬ abi.otherEvent s event world next t) ∧ ¬ abi.failStopAt s
  /-- At the landing the process returns, exits, or, in a world where it holds an exit signal it has
  fetched, is killed (`scheduler.rs` `exit_reason_at_exit` takes `pending_exit` over the returned
  value and over an uncaught exception; `SCOPE-LANDING-PENDING`). -/
  done : ∀ s w, V.pc s = ret → (∃ v, abi.returnAt s v) ∨ (∃ e, abi.exitAt s e) ∨
    abi.envEndAt s w .killed
  /-- At the landing the process is killed exactly when it holds an exit signal it has fetched
  (`runtime.fetchedExit`, beamrt's `Process.pending_exit`). `exit_reason_at_exit` takes
  `Process.exit_reason` first, which is empty at a return from `ret`: outside wasm32 only
  `mark_exit` and `on_load_failed` set it, and neither process then returns through `ret`. An exit that
  is only queued (`runtime.pendingExit`) does not count: the landing does not fetch. -/
  killed : ∀ s w, V.pc s = ret → (abi.envEndAt s w .killed ↔ (runtime.fetchedExit w).isSome)
  /-- The runtime reports a return only for a term: with `THE_NON_VALUE` in the return register it
  takes the exit path (`scheduler.rs` `exit_reason_at_exit`). -/
  nonValue : ∀ s v, abi.returnAt s v → V.reg s arch.retReg ≠ theNonValue
  /-- A returned value is the only value the return word represents in the ghost heap. -/
  repr : ∀ (ms : MachEv.State World) s v, abi.returnAt s v → GhostSub V arch mabi literals ms s →
    ∀ w, ms.outcome = .returned w → V.reg s arch.retReg = w →
    ∀ v', FullRepr (landingView arch literals ms) w v' → v' = v
  /-- An exit of a state that returned with no pending exit is `THE_NON_VALUE`'s: the recorded
  exception's class and reason (the only ones `ctx` represents) when the class word is not `0`,
  `exit(normal)` when it is (`scheduler.rs:2497-2518`). -/
  exitSound : ∀ (ms : MachEv.State World) s e, abi.exitAt s e → GhostSub V arch mabi literals ms s →
    ms.outcome = .returned (V.reg s arch.retReg) → ms.proc.pendingExit = none →
    V.reg s arch.retReg = theNonValue ∧
      ((ctxWord mabi ms .excClass ≠ 0 ∧
          ∀ cls reason, ExcHead arch mabi literals ms cls reason → e.cls = cls ∧ e.reason = reason) ∨
        (ctxWord mabi ms .excClass = 0 ∧ e = exitOf landingNormal))

/-- **Q4.** The instance fail-stops only at a thunk entry: the target of a relocated branch
(`reloc off sym`: `RelocAtX86` / `RelocAtA64` over the image's relocations). -/
def FailStopScope {St World : Type} (V : IsaView St) (abi : EventABI St World)
    (reloc : Nat → String → Prop) : Prop :=
  ∀ s, abi.failStopAt s → ∃ off sym, V.pc s = externPc off ∧ reloc off sym

/-- The grow thunk's linker symbol, the same name on every target
(`crates/beamc-core/src/abi_names/native_thunk.rs:8`, `GrowStack => beamrt_grow_stack_thunk`; as
`applySym` / `yieldSym` in `ThunkReturnLive`). That `x86CalleeSym .grow` is this name is K2's, with
the grow clause. -/
def growSym : String := "beamrt_grow_stack_thunk"

/-- **Q5 (ENV-END).** The environment or a resource ends this process (`EventABI.envEndAt`, the
instance runs on) only at the target of a relocated call to a runtime thunk that may end it, or at
the boot landing `ret`:
* `stackExhausted` (STACK-EXIT, requester's ruling 12-14 15:13): the grow thunk; that the
  reservation is exhausted there is THUNK-RETURN's grow clause (K2).
* `killed` (ENV-END v4): a thunk whose `abiTable` row `mayExit` (`mayExitSym`), in a world where an
  exit signal OTP kills on has reached the process (`runtime.pendingExit w`: pending, or delivered
  by a fetch the call makes, queued at its entry or arriving while the process is suspended in it;
  the world is the process's own, so no pid is read; R-RT-FETCH). Under
  `NO-EXIT-SIGNAL` this branch is empty (`envEndScope_not_killed`). That the runtime ends the
  process inside such a call rather than return to compiled code is THUNK-RETURN's per-row exit
  clause (`X86RtReturn`, ENV-END v4 P1-2), and the conclusion lets the run stop there.
* `killed` at `ret` (`SCOPE-LANDING-PENDING`): the returned process holds an exit signal it has
  fetched and not acted on (`runtime.fetchedExit w`, beamrt's `Process.pending_exit`):
  `exit_reason_at_exit` takes it over the returned value. The landing does not fetch, so an exit
  that is only queued (`pendingExit`) does not count. A run of a certified x86-64 program from a
  world without a fetched exit does not end so (`landing_alive_x86`, `landing_alive_x86_cut`); `RecvPeek` does return with
  one, and no certified program calls it yet.
Necessary conditions only (at `ret`, `ReturnLanding.killed` has both directions). The site is read off
the image's relocations; both exits are the oracle's, whose faithfulness is trusted (`TCB-ORACLE`,
R-RT-FETCH). Two laws of `Runtime.ArrivalsOk` link them to `Runtime.fetch`: `exitFetched` (the next
fetch delivers what has arrived) and `exitKept` (what a fetch brought stays with the process). It
narrows where, not when (`FAILSTOP-SCOPE`). -/
def EnvEndScope {St World : Type} (V : IsaView St) (abi : EventABI St World)
    (runtime : Runtime World) (reloc : Nat → String → Prop) (ret : Nat) : Prop :=
  ∀ s w e, abi.envEndAt s w e → (V.pc s = ret ∧ e = .killed ∧ (runtime.fetchedExit w).isSome) ∨
    ∃ off, V.pc s = externPc off ∧
    match e with
    | .stackExhausted => reloc off growSym
    | .killed => ∃ sym, reloc off sym ∧ OpFactsX86Cert.mayExitSym sym ∧
        (runtime.pendingExit w).isSome

/-- **ENV-END equivalence** (v4 §2): with no exit signal (`Runtime.NoExitSignal`; no longer a
premise of the headline since #1947 lifted `NO-EXIT-SIGNAL` on x86-64), a scoped model never marks a kill: the conclusion's `envEndAt` branch is
exactly #1630's stack exhaustion. -/
theorem envEndScope_not_killed {St World : Type} {V : IsaView St} {abi : EventABI St World}
    {runtime : Runtime World} {reloc : Nat → String → Prop}
    {ret : Nat} (scope : EnvEndScope V abi runtime reloc ret) (no : runtime.NoExitSignal) (s : St)
    (w : World) : ¬ abi.envEndAt s w .killed := by
  intro h
  obtain ⟨-, -, hf⟩ | ⟨_, _, _, _, _, hp⟩ := scope s w .killed h
  · rw [no.2.2 w] at hf
    cases hf
  rw [no.2.1 w] at hp
  cases hp

/-- **`ENV-END-FETCH-LAW`: a marked kill is the call's fetch.** At a state off the landing the scope
marks `killed` in world `w`, the exit that has reached the process and is not fetched yet is what the
next fetch from `w` delivers (`ArrivalsOk.exitFetched`), so every `Runtime.Fetches` chain from `w`
that fetches at all carries that exit: the ghost `proc.pendingExit` the row sets
(`RowSat`'s signal clause, `pendingExit := pendingExit.orElse exit`) is `some e`. -/
theorem envEndScope_killed_fetched {St World : Type} {V : IsaView St} {abi : EventABI St World}
    {runtime : Runtime World} {reloc : Nat → String → Prop} {admitted : Nat → Nat → Nat → Prop}
    {ret : Nat} (scope : EnvEndScope V abi runtime reloc ret) (arr : runtime.ArrivalsOk admitted)
    {s : St} {w : World} (off : V.pc s ≠ ret) (h : abi.envEndAt s w .killed) (pid : EntityId) :
    ∃ e, runtime.pendingExit w = some e ∧ (runtime.fetch w pid).1.exit = some e ∧
      ∀ {w₁ msgs exit w'}, runtime.fetch w pid = ((runtime.fetch w pid).1, w₁) →
        runtime.Fetches pid w₁ msgs exit w' →
        ((runtime.fetch w pid).1.exit.orElse fun _ => exit) = some e := by
  obtain ⟨at_, -⟩ | ⟨_, _, _, _, _, hp⟩ := scope s w .killed h
  · exact absurd at_ off
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hp
  have hf := arr.exitFetched w pid e he
  exact ⟨e, he, hf, fun _ _ => by rw [hf]; rfl⟩

/-- **The model's ABI marks the runtime as beamrt does** (explicit premise of the top theorems,
`META-RT`): Q1, Q2, Q4 and Q5 (ENV-END) above for the target `V`, the image's text length and relocations, the
boot frame's landing `ret`, the real `ctx` layout `mabi` and the image's constant area. -/
structure NativeModel.MarksRuntime {St World : Type} (model : NativeModel St World) (V : IsaView St)
    (reloc : Nat → String → Prop) (arch : Arch) (mabi : Abi) (literals : ConstArea)
    (textLength ret : Nat) : Prop where
  quiet : CodeQuiet V model.abi textLength
  landing : ReturnLanding V model.abi model.runtime arch mabi literals textLength ret
  failStopScope : FailStopScope V model.abi reloc
  envEndScope : EnvEndScope V model.abi model.runtime reloc ret

end BeamcProofs.Top
