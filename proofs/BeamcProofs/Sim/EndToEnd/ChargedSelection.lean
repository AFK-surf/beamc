import BeamcProofs.Sim.EndToEnd.Optimizer
import BeamcProofs.Sim.MachToIsa.ChargedLayout

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std beamc_core
open BeamcProofs.Spec FullMachine
open Opt.FullPassSound (MachOpSelection eraseYields)
open Mach (LTS Star ForwardSim)

/-- A selected fragment can end a Mach group with one check at its
designated reduction node. Other groups consist entirely of quiet ops. -/
inductive MachReductionSuffix (ops : List mach.MachOp) (reg : U8) (index : Nat) (cost : I32) :
    MState → MState → Prop where
  | quiet (m) : MachReductionSuffix ops reg index cost m m
  | check {m n taken} : m.pc = index → MachReduction ops reg cost m taken n →
      MachReductionSuffix ops reg index cost m n

structure MachGroupSplit (ops : List mach.MachOp) (reg : U8) (index : Nat) (cost : I32)
    (first last : MState) where
  middle : MState
  beforeCheck : Star (machLTS ops) first [] middle
  afterPrefix : MachReductionSuffix ops reg index cost middle last

structure MachReductionGroups {World : Type} {ops : List mach.MachOp} {runtime : Runtime World}
    {machStep} (selection : MachOpSelection ops runtime machStep) (reg : U8) where
  index : Nat
  cost : I32
  positive : 0 < cost.val
  split : ∀ {m n w w' tr}, selection.group (m, w) tr (n, w') →
    MachGroupSplit ops reg index cost m n

/-- The charge map uses the emitted address of the selected Mach debit. -/
def MachReductionGroups.costs {World : Type} {ops runtime machStep reg}
    {selection : MachOpSelection (World := World) ops runtime machStep}
    (groups : MachReductionGroups selection reg) (address : Nat → Nat) (pc : Nat) : Option Nat :=
  if pc = address groups.index then some groups.cost.val.toNat else none

theorem MachReductionGroups.costs_pos {World : Type} {ops runtime machStep reg}
    {selection : MachOpSelection (World := World) ops runtime machStep}
    (groups : MachReductionGroups selection reg) (address : Nat → Nat) :
    ∀ pc cost, groups.costs address pc = some cost → 1 ≤ cost := by
  intro pc cost found
  unfold costs at found
  split at found
  · cases Option.some.inj found
    have positive := groups.positive
    omega
  · cases found

/-- The ordinary prefix of a selected Mach group stays clear of the
charged byte until its endpoint. This is an address-separation obligation
about actual raw paths, independent of any `TraceSelection`. -/
def QuietPrefix {I : LTS} (pc : I.St → Nat) (costs : Nat → Option Nat) (start finish : I.St) : Prop :=
  ∀ {before after}, Star I start [] before → I.step before none after → Star I after [] finish →
    costs (pc before) = none

def MachReductionGroups.prefixesQuiet {World : Type} {ops runtime machStep reg} {I : LTS}
    {selection : MachOpSelection (World := World) ops runtime machStep}
    (groups : MachReductionGroups selection reg) (reds : RedsBackend I.St) (address : Nat → Nat)
    (agrees : MState → I.St → Prop) : Prop :=
  ∀ {m n w w' tr first last} (group : selection.group (m, w) tr (n, w')),
    agrees m first → agrees (groups.split group).middle last →
    QuietPrefix reds.pc (groups.costs address) first last

private theorem quiet_prefix_path {World : Type} {I : LTS} {abi : EventABI I.St World}
    {runtime : Runtime World} {reds : RedsBackend I.St} {costs world} {start finish : I.St}
    (path : Star I start [] finish) (quiet : QuietPrefix reds.pc costs start finish) :
    EventPath (EventEdge I abi runtime reds costs) ⟨start, world⟩ [] ⟨finish, world⟩ := by
  have replay {m n events} (steps : Star I m events n) (silent : events = []) :
      ∀ a, Star I a [] m → QuietPrefix reds.pc costs a n →
        EventPath (EventEdge I abi runtime reds costs) ⟨m, world⟩ [] ⟨n, world⟩ := by
    induction steps with
    | refl => exact fun _ _ _ => .refl _
    | @step s mid last event trace raw tail ih =>
      intro a previous safe
      cases event with
      | some _ => simp at silent
      | none =>
        change trace = [] at silent
        have rest : Star I mid [] last := silent ▸ tail
        have edge : EventEdge I abi runtime reds costs ⟨s, world⟩ [] ⟨mid, world⟩ :=
          .instruction (safe previous raw rest) raw
        exact .step edge (ih silent a (star_trans0 previous (star_one raw)) safe)
  exact replay path rfl start (.refl _) quiet

/-- The native selection realizes each selected Mach group at its encoded
addresses. Its trace may include a scheduler yield. -/
structure EmitsChargedSelection {World : Type} {ops runtime machStep} {I : LTS}
    {abi : EventABI I.St World} {reds : RedsBackend I.St} {costs}
    (selection : MachOpSelection ops runtime machStep) (agrees : MState → I.St → Prop)
    (native : TraceSelection I abi runtime reds costs machStep) : Prop where
  group : ∀ {m n cpu trace w w'}, selection.group (m, w) trace (n, w') → agrees m cpu →
    ∃ cpu' events, native.group ⟨cpu, w⟩ events ⟨cpu', w'⟩ ∧ agrees n cpu'
  stop : ∀ {m cpu trace final w}, selection.stops (m, w) trace final → agrees m cpu →
    native.stops ⟨cpu, w⟩ trace final

private def chargedTrace {World : Type} {ops runtime machStep} {I : LTS}
    {abi : EventABI I.St World} {reds : RedsBackend I.St} (costs : Nat → Option Nat)
    (selection : MachOpSelection ops runtime machStep) {agrees : MState → I.St → Prop}
    (links : SelectionABI selection abi agrees) : TraceSelection I abi runtime reds costs machStep where
  represents s cpu := ∃ m, selection.represents s (m, cpu.world) ∧ agrees m cpu.cpu
  group a trace b := ∃ m n, selection.group (m, a.world) [] (n, b.world) ∧
    agrees m a.cpu ∧ agrees n b.cpu ∧ EventPath (EventEdge I abi runtime reds costs) a trace b ∧
    eraseYields trace = []
  stops a trace final := ∃ m, selection.stops (m, a.world) trace final ∧ agrees m a.cpu
  groupPath := by rintro _ _ _ ⟨_, _, _, _, _, path, _⟩; exact path
  stopPath := by
    rintro a trace final ⟨m, stopped, matched⟩
    rcases selection.stopFinal _ _ _ stopped with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨a, [], _, .refl _, .returned (links.returns matched stopped), rfl⟩
    · exact ⟨a, [], _, .refl _, .exited (links.exits matched stopped), rfl⟩
  step := by
    rintro src a trace b ⟨m, represents, initial⟩ ⟨mid, n, group, atStart, atFinish, _, erases⟩
    obtain ⟨src', events, next, related, projected⟩ := selection.step _ _ _ _
      (links.group initial atStart group represents) group
    exact ⟨src', events, next, ⟨n, related, atFinish⟩, erases.trans projected⟩
  finish := by
    rintro _ _ _ _ ⟨_, related, init⟩ ⟨_, stop, last⟩
    exact selection.finish _ _ _ _ (links.stop init last stop related) stop

theorem link_charged_selection {World : Type} {ops runtime machStep reg} {I : LTS}
    {abi : EventABI I.St World} {reds : RedsBackend I.St}
    {selection : MachOpSelection ops runtime machStep} {agrees : MState → I.St → Prop}
    (groups : MachReductionGroups selection reg) (address : Nat → Nat)
    (links : SelectionABI selection abi agrees) (simulation : ForwardSim (machLTS ops) I agrees)
    (quiet : groups.prefixesQuiet reds address agrees)
    (position : ∀ {m cpu}, agrees m cpu → reds.pc cpu = address m.pc)
    (reduction : ∀ {m n cpu taken}, m.pc = groups.index → MachReduction ops reg groups.cost m taken n →
      agrees m cpu → ∃ last, reds.check cpu groups.cost.val.toNat taken last ∧ agrees n last)
    {src : State World} {machine : MState} {cpu : I.St}
    (entry : selection.represents src (machine, src.process.world)) (initial : agrees machine cpu) :
    ∃ native : TraceSelection I abi runtime reds (groups.costs address) machStep,
      native.represents src ⟨cpu, src.process.world⟩ ∧ EmitsChargedSelection selection agrees native := by
  refine ⟨chargedTrace (groups.costs address) selection links, ⟨machine, entry, initial⟩, ?_⟩
  constructor
  · intro m n first tr w w' group matched
    obtain ⟨rfl, rfl, _⟩ := selection.groupPath _ _ _ group
    have safe : ∀ last, agrees (groups.split group).middle last →
        QuietPrefix reds.pc (groups.costs address) first last :=
      fun _ paired => quiet group matched paired
    generalize groups.split group = split at safe
    obtain ⟨middle, path, suffix⟩ := split
    obtain ⟨mid, raw, paired⟩ := simulation.trace_preserved path first matched
    have emittedPrefix := quiet_prefix_path (abi := abi) (runtime := runtime) (world := w) raw (safe mid paired)
    cases suffix with
    | quiet => exact ⟨mid, [], ⟨m, _, group, matched, paired, emittedPrefix, rfl⟩, paired⟩
    | @check _ taken location check =>
      obtain ⟨last, stepped, lastMatch⟩ := reduction location check paired
      have debit : groups.costs address (reds.pc mid) = some groups.cost.val.toNat := by
        simp [MachReductionGroups.costs, position paired, location]
      have event := EventEdge.reduction (I := I) (abi := abi) (runtime := runtime) (world := w) debit stepped
      have lastPath : EventPath (EventEdge I abi runtime reds (groups.costs address))
          ⟨mid, w⟩ (yieldTrace taken) ⟨last, w⟩ := by
        simpa only [List.append_nil] using EventPath.step event (.refl (⟨last, w⟩ : EventState I.St World))
      have consumed := emittedPrefix.trans lastPath
      have silent : eraseYields (yieldTrace taken) = [] := by cases taken <;> rfl
      exact ⟨last, yieldTrace taken, ⟨m, n, group, matched, lastMatch, by simpa using consumed, silent⟩, lastMatch⟩
  · intro m _ _ _ _ stopped matched
    exact ⟨m, stopped, matched⟩

end BeamcProofs.Sim.EndToEnd
