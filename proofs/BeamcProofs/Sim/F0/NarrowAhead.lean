/-
# The guard ahead of a narrow boot state (`nativeMachEv_x86`'s `ahead` input)

From a boot state of a program the certified run checked (`ProgChecked`), whose source never gets
stuck from the initial state of the call (`SafeFrom`), every `MachEv` path ends at a guarded state:
`machSim_of_progChecked` relates the boot state to the source's initial state, every related state
is guarded, and every middle path from a related state is replayed into the source and ends
related (`RankedSimulationRel.replay`). This is the first hop's block invariant (`GuardAhead`,
`X86Ahead` on x86-64), stated here unfolded so that it does not depend on where `GuardAhead` lives.
-/
import BeamcProofs.Sim.F0.NarrowSound
import BeamcProofs.Opt.FullPassSound.Pipeline

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Narrow

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open MachEv MachRel BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck

variable {W : Type}

/-- **Every `MachEv` path from a narrow boot state ends guarded** (`GuardAhead` unfolded): for a
program the certified run checked, a boot state of a certified function whose source is safe from
the call's initial state. -/
theorem guardAhead_of_progChecked {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {prog : Prog} {cert : Cert} {p : ssa.SsaProgram}
    {code : FullSsa.Program} {atoms : List String} {fns : List ssa.SsaFunction}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {e : Exports} {runtime : Runtime W}
    (archOk : ArchOk arch) (real : arch = Arch.x86 ∨ arch = Arch.a64)
    (xretNotEntry : prog.funcAt prog.xret = none)
    (built : programExt p e funIndex = some code)
    (chk : ProgChecked arch prog cert p code atoms fns thunkOf unpack)
    (xretNe : prog.xret ≠ 0) (applyFree : F0ApplyFree runtime prog)
    (exportsFree : ExportsApplyFree runtime code)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch AbiWitness.abiReal prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch AbiWitness.abiReal prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∀ k trace m',
      RelSeg (MachEvStep arch AbiWitness.abiReal prog (abiTable (W := W) arch thunkOf unpack exportOf)
        runtime) s0 k trace m' →
      MachEv.Guard arch AbiWitness.abiReal prog (abiTable (W := W) arch thunkOf unpack exportOf) m' := by
  obtain ⟨hop, related, guard⟩ := machSim_of_progChecked (exportOf := exportOf) (e := e)
    (runtime := runtime) archOk real xretNotEntry built chk xretNe applyFree exportsFree init hfc boot one safe
  intro k trace m' path
  obtain ⟨_, _, _, _, _, related', _, _⟩ := hop.replay path related
  exact guard related'

/-- Every entry parameter of the certificate's function has type `Term` (`entry_body`'s code-67
check, E1; the Bridge hands it over per function). -/
def EntryParamsTerm (fc : FuncCert) : Prop :=
  ∀ id ∈ fc.entry, SsaSym.TyIs fc.fn id .Term

/-- `RegsTyped` at an entry whose parameters are all `Term`, for as many arguments as parameters,
each accepted by a boxed entry (no raw integer, float or boolean). -/
theorem regsTyped_of_entryParamsTerm {fc : FuncCert} {args : List FullVal}
    (term : EntryParamsTerm fc) (count : args.length = fc.entry.length)
    (accepted : args.all (CallRep.accepts .term) = true) :
    SsaSym.RegsTyped fc.fn fc.entry (fun n => args[n]?) := by
  intro id x read
  simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.operand, BeamcProofs.Spec.FullSsa.Operand.read] at read
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.slot at read
  cases hidx : fc.entry.idxOf? id with
  | none =>
    simp only [hidx] at read
    have : args.length ≤ fc.entry.length + id.val := by omega
    rw [List.getElem?_eq_none this] at read
    cases read
  | some i =>
    simp only [hidx] at read
    obtain ⟨hi, hat, -⟩ := List.idxOf?_eq_some_iff.mp hidx
    have mem : id ∈ fc.entry := List.mem_iff_getElem.mpr ⟨i, hi, hat⟩
    refine ⟨.Term, term id mem, ?_⟩
    have hx : x ∈ args := List.mem_of_getElem? read
    have acc := List.all_eq_true.mp accepted x hx
    cases x <;> simp_all [SsaSym.ReprOf, CallRep.accepts]

/-- **`BootOk` from a `Term` boot** (B1 of `nativeMachEv_x86`'s `ahead` input): the boot state's argument registers
hold the call's arguments as `Term` lanes, the entry parameters are all `Term`
(`EntryParamsTerm`), as many arguments as parameters, each accepted by a boxed entry, and the
process's world and mailbox. -/
theorem bootOk_of_entryParamsTerm {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {s0 : MachEv.State W}
    {fc : FuncCert} {process : Process W} {args : List FullVal}
    (term : EntryParamsTerm fc) (count : args.length = fc.entry.length)
    (accepted : args.all (CallRep.accepts .term) = true)
    (argsRepr : ∀ (j r : Nat) (v : FullVal), arch.cArgs[j]? = some r → args[j]? = some v →
      LaneRepr (heapView arch prog s0) .Term (s0.m.regs r) v)
    (world : s0.proc.world = process.world)
    (mailbox : ArgsRepr (heapView arch prog s0) s0.proc.mailbox
      (process.mailbox.messages.map (·.value))) :
    BootOk arch abi prog runtime s0 fc process args where
  count := count
  argsRepr j id r v hid hr hv :=
    ⟨.Term, term id (List.mem_of_getElem? hid), argsRepr j r v hr hv⟩
  typed := regsTyped_of_entryParamsTerm term count accepted
  ahead := ⟨[], by rw [← world]; exact .done _, by simpa using mailbox⟩

/-- An exported call with an entry has arguments a boxed entry accepts. -/
theorem accepted_of_entry {call : BeamcProofs.Opt.FullPassSound.ExportedCall}
    {code : FullSsa.Program} {point : Point} (entered : call.entry code = some point) :
    call.args.all (CallRep.accepts .term) = true := by
  unfold BeamcProofs.Opt.FullPassSound.ExportedCall.entry at entered
  split at entered
  · assumption
  · cases entered

/-- **`nativeMachEv_x86`'s `ahead` input, from an exported call** (A + B1): the boot state of a call whose lowered
entry is `point`, from which the source is safe, with the call's arguments as `Term` lanes in the
argument registers and the process's world and mailbox, has every `MachEv` path ending guarded,
for a program the certified run checked whose certified functions' entry parameters are `Term`.
`entryLink` (ENTRY-LINK, the general `f0_entry_cert`) says the call enters the boot function's
certificate at its base with as many arguments as entry parameters. -/
theorem guardAhead_of_call {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {prog : Prog} {cert : Cert} {p : ssa.SsaProgram}
    {code : FullSsa.Program} {atoms : List String} {fns : List ssa.SsaFunction}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {e : Exports} {runtime : Runtime W}
    (archOk : ArchOk arch) (real : arch = Arch.x86 ∨ arch = Arch.a64)
    (xretNotEntry : prog.funcAt prog.xret = none)
    (built : programExt p e funIndex = some code)
    (chk : ProgChecked arch prog cert p code atoms fns thunkOf unpack)
    (terms : ∀ g fc, cert.funcs g = some fc → EntryParamsTerm fc)
    (xretNe : prog.xret ≠ 0) (applyFree : F0ApplyFree runtime prog)
    (exportsFree : ExportsApplyFree runtime code)
    {call : BeamcProofs.Opt.FullPassSound.ExportedCall} {point : Point} {process : Process W}
    (entered : call.entry code = some point)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code) (State.initial point process call.args))
    {s0 : MachEv.State W} {f : Nat} (init : Init arch AbiWitness.abiReal prog f s0)
    (entryLink : ∃ fc, cert.funcs s0.func = some fc ∧ point = ⟨fc.modAtom, fc.base⟩ ∧
      call.args.length = fc.entry.length)
    (argsRepr : ∀ (j r : Nat) (v : FullVal), arch.cArgs[j]? = some r → call.args[j]? = some v →
      LaneRepr (heapView arch prog s0) .Term (s0.m.regs r) v)
    (world : s0.proc.world = process.world)
    (mailbox : ArgsRepr (heapView arch prog s0) s0.proc.mailbox
      (process.mailbox.messages.map (·.value))) :
    ∀ k trace m',
      RelSeg (MachEvStep arch AbiWitness.abiReal prog (abiTable (W := W) arch thunkOf unpack exportOf)
        runtime) s0 k trace m' →
      MachEv.Guard arch AbiWitness.abiReal prog (abiTable (W := W) arch thunkOf unpack exportOf) m' := by
  obtain ⟨fc, hfc, rfl, count⟩ := entryLink
  exact guardAhead_of_progChecked archOk real xretNotEntry built chk xretNe applyFree exportsFree init hfc
    (bootOk_of_entryParamsTerm (terms _ fc hfc) count (accepted_of_entry entered) argsRepr world
      mailbox) one safe

end BeamcProofs.Sim.F0.Narrow
