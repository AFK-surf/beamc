import BeamcProofs.Top.LiftHopGeneral
import BeamcProofs.Top.Rt.Decode
import BeamcProofs.Top.Rt.Fragment
import BeamcProofs.Top.Rt.Lift
import BeamcProofs.Top.Rt.Links
import BeamcProofs.Top.Rt.Prepare
import BeamcProofs.Top.Rt.Source
import BeamcProofs.Top.Rt.Tables

/-!
# A concrete program for the lift hop (R10)

`tests/fixtures/rt/rt.beam`, compiled by `erlc +deterministic` of OTP 29:

```erlang
f(X) -> try g(X) catch _:_ -> receive M -> M after 10 -> ok end end.
g(a) -> ok.
```

It has a protected call and a `receive` with an `after` clause, so its lift has no standard form (`not_standard`).
`rt_hop` shows that it meets every premise of `LiftHopGeneral.liftHop_of_shape` at once, and that the source never gets
stuck (`Safe.rt_safeFrom`), so the hop itself holds from `rt:f(v)`, for every term `v`, on every runtime that agrees
with the program's atom table. `rt_hop_concrete` fixes the linkage and a runtime, so nothing is left assumed.

Read from the program, not proved here: `f(a)` returns `ok` through `g/1`; any other argument makes `g/1` raise, the
handler takes the exception, and with no message in the mailbox the program waits for one or for the timeout.

What holds here only for want of an instruction, a table or a second module (as every instruction group of `inFragment`
but `timeout`) is listed in the Scope section of `LiftHopGeneral`.

The decoder and the lifter are evaluated with `cbv` (allow-list of `scripts/audit.sh`); no module of the `Top` closure
imports this file.
-/

namespace BeamcProofs.Top.LiftHopReceiveWitness

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (BifFirstN ApplyNameN BootFirstN BifFirstExactN)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites (ProgramShape)
open BeamcProofs.Top.Rt
open BeamcProofs.Top.Rt.Data (beamModule beamProgram core plan)
open BeamcProofs.Top.Rt.Source (linkWith rawWith namesWith)

section AnyLinkage

variable (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64)

/-- No tail call of a closure: the module has no `call_fun` (75) and no `call_fun2` (178). -/
theorem tailExact (inst : LiftMixed.ProgOf core)
    (named : inst.prog =
      some ⟨beamProgram, linkWith b d e, moduleLiterals (linkWith b d e) beamProgram.modules.val⟩) :
    @TailSitesExact core inst (fun _ => false) := by
  letI := inst
  intro s t site n _ _ call _
  exfalso
  obtain ⟨ins, insAt, op⟩ := call
  obtain ⟨info, _, origin⟩ := site.lifted.preparedRow
  obtain ⟨_, _, _, moduleAt, _⟩ := origin _ named
  have same : site.lifted.input.m = beamModule := Shape.module_eq (List.mem_of_getElem? moduleAt)
  rw [same] at insAt
  have inside := List.mem_of_getElem? insAt
  rcases op with op | op
  · exact Shape.absent (n := 75) (by rw [Shape.ops_eq]; decide) inside (by rw [op]; rfl)
  · exact Shape.absent (n := 178) (by rw [Shape.ops_eq]; decide) inside (by rw [op]; rfl)

/-- **`rt.beam` is a real lifter output**, decoded from its bytes. -/
noncomputable def real : RealLift core where
  link := linkWith b d e
  beam := beamProgram
  plan := plan
  raw := rawWith b d e
  names := namesWith b d e
  decoded := by
    intro m member
    obtain rfl := Shape.module_eq member
    exact ⟨Data.raw, Data.decoded, Decode.decodes, Decode.stripped⟩
  lifts := Lift.certified Prepare.prepared
  prepares := Prepare.prepared
  inFragment := by
    intro i m found
    obtain rfl := Shape.module_eq (List.mem_of_getElem? found)
    exact Fragment.inFragment _ _
  projects := Source.projects b d e
  linkNames := rfl
  tailSites := fun _ => false
  tailExact := tailExact b d e

end AnyLinkage

/-- **`rt.beam` meets every clause of `ProgramShape`.** -/
theorem shape : ProgramShape beamProgram where
  toPlainBytecode := Shape.plain
  tabled := Tables.tabled
  bifImports := Shape.bifImports
  tries := Shape.tries
  untyped := Shape.untyped
  ranges := Tables.ranges
  selectKeys := Shape.selectKeys
  overrides := Tables.overrides
  sends := by
    intro other lifts
    rw [Lift.certified Prepare.prepared] at lifts
    cases Result.ok_injective lifts
    exact Shape.sends_core

/-- `f/1` is a function of the program. -/
theorem f_exported : ∃ id, (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId 31 32 1 =
    some id := by
  have some_ : ((Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId 31 32 1).isSome = true := by
    decide +kernel
  exact Option.isSome_iff_exists.mp some_

/-- The call `rt:f(v)`. -/
def call (v : FullVal) : BeamcProofs.Opt.FullPassSound.ExportedCall := ⟨31, 32, [v]⟩

/-- **The lift hop on a program with a `receive ... after` and a protected call.** For every linkage with the program's
atoms and exactly its BIF-first names, every runtime with those atoms, every term `v` and every process, the full-form
translation has the entry of `rt:f(v)` and refines the source from it. -/
theorem rt_hop {World : Type} (runtime : Runtime World) (b : Nat → Nat → Nat → Bool)
    (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) (atoms : RuntimeAtomsAgree core.atom_table.val runtime)
    (bifs : BifFirstExactN (linkWith b d e) core.atom_table.val) (process : Process World) (v : FullVal)
    (term : CallRep.accepts .term v = true) :
    ∃ s, (call v).entry (Links.full (linkExternal (linkWith b d e))) = some s ∧
      Nonempty (ResumableHop (FullSsa.step runtime (Links.full (linkExternal (linkWith b d e))))
        (LiftGuard.sourceStep runtime (real b d e).canonical) (State.initial s process [v])
        (State.initial ⟨31, 3⟩ process [v])) := by
  obtain ⟨id, exported⟩ := f_exported
  have own : b 31 32 1 = false :=
    LiftFamilySites.exportsNotBuiltin_of_shape (real b d e) shape bifs 31 32 1 id exported
  have boot : SourceBoot (real b d e).canonical (call v) process (State.initial ⟨31, 3⟩ process [v]) :=
    ⟨3, Source.entry_f b d e own, rfl⟩
  obtain ⟨s, entry, hop⟩ := LiftHopGeneral.liftHop_entry_of_shape runtime (real b d e) shape atoms bifs
    (Links.lifted_eq (linkExternal (linkWith b d e))) (Links.full_eq (linkExternal (linkWith b d e))) boot
    (by simp [call, term])
  exact ⟨s, entry, hop (Safe.rt_safeFrom (Source.canonical_shape b d e) runtime (call v) process _ boot)⟩

/-! ## Nothing left assumed -/

/-- The builtins: exactly the BIF-first names other than `erlang:apply/2,3` and OTP's export-first boot names. -/
noncomputable def builtin (m f a : Nat) : Bool := by
  classical exact decide (BifFirstN core.atom_table.val m f a ∧ ¬ ApplyNameN core.atom_table.val m f a ∧
    ¬ BootFirstN core.atom_table.val m f a)

/-- The linkage. -/
noncomputable def link : Frontend.Linkage := linkWith builtin (fun _ => none) (fun _ => 0)

theorem link_bifs : BifFirstExactN link core.atom_table.val := by
  intro m f a
  simp [link, linkWith, builtin]

/-- A runtime with the program's atoms, in which a wait can end by its timer. The atoms the program does not name come
after its 37. The world is a clock: each look moves it by 5, and a timed wait is over once it shows the wait's timeout
(`first_poll_waits`, `second_poll_times_out`). No message arrives: a fetch brings nothing and leaves the clock as it
is. Nothing here is said of the machine on this runtime. -/
def runtime : Runtime Nat where
  atoms := ⟨25, 37⟩
  tryClauseAtom := 27
  exceptionExitAtom := 38
  infinityAtom := 39
  timeoutValueAtom := 40
  allAtom := 28
  badfieldAtom := 41
  novalueAtom := 42
  invokeBif w _ := (.returned .nil, w)
  send w _ _ _ := (.returned .nil, w)
  atomNames := core.atom_table.val
  fetch clock _ := ({}, clock)
  look clock _ := some ([], clock + 5)
  expired clock _ timeout := decide (timeout ≤ clock)

/-- From clock 0, after a scan of an empty mailbox, the first poll of `after 10` finds nothing and suspends the
process. -/
theorem first_poll_waits {process : Process Nat} (scanned : process.mailbox = ({} : Mailbox).setPeeked none)
    (start : process.world = 0) :
    runtime.waitIn process (some 10) = .blocked { process with world := 5 } := by
  obtain ⟨_, _, _, _, _⟩ := process
  cases scanned
  cases start
  rfl

/-- The poll after it answers that the time is over, so the `after` body is run. -/
theorem second_poll_times_out {process : Process Nat} (scanned : process.mailbox = ({} : Mailbox).setPeeked none)
    (later : process.world = 5) :
    runtime.waitIn process (some 10) = .timedOut { process with world := 10, mailbox := {} } := by
  obtain ⟨_, _, _, _, _⟩ := process
  cases scanned
  cases later
  rfl

theorem runtime_atoms : RuntimeAtomsAgree core.atom_table.val runtime where
  erlang := Or.inl (by decide +kernel)
  loadNif := Or.inr ⟨by decide +kernel, by decide +kernel⟩
  tryClause := Or.inl (by decide +kernel)
  exceptionExit := Or.inr ⟨by decide +kernel, by decide +kernel⟩
  infinity := Or.inr ⟨by decide +kernel, by decide +kernel⟩
  timeoutValue := Or.inr ⟨by decide +kernel, by decide +kernel⟩
  all := Or.inl (by decide +kernel)
  badfield := Or.inr ⟨by decide +kernel, by decide +kernel⟩
  novalue := Or.inr ⟨by decide +kernel, by decide +kernel⟩
  names := rfl

/-- **`rt_hop` with every premise discharged**, from `rt:f(ok)`. By the program text (no theorem here says that the run
gets there) the call of `g/1` raises and, with an empty mailbox, the handler waits in the `receive` until the timer. -/
theorem rt_hop_concrete (process : Process Nat) :
    ∃ s, (call (.atom 2)).entry (Links.full (linkExternal link)) = some s ∧
      Nonempty (ResumableHop (FullSsa.step runtime (Links.full (linkExternal link)))
        (LiftGuard.sourceStep runtime (real builtin (fun _ => none) (fun _ => 0)).canonical)
        (State.initial s process [.atom 2]) (State.initial ⟨31, 3⟩ process [.atom 2])) :=
  rt_hop runtime builtin (fun _ => none) (fun _ => 0) runtime_atoms link_bifs process (.atom 2) rfl

/-- The lift of `rt.beam` has no standard form, so `LiftHopGeneric.liftHop_generic` says nothing of it. -/
theorem not_standard :
    (Opt.Extracted.CoreToFullSsa.program core (fun _ _ _ => .undefined) Links.funTable).isSome = false :=
  Links.not_standard

end BeamcProofs.Top.LiftHopReceiveWitness
