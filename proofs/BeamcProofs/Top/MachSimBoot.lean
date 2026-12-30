import BeamcProofs.Top.ComposeX86Narrow
import BeamcProofs.Top.NativeAheadInstX86
import BeamcProofs.Top.ProgCheckedRun

/-!
# The boot bridge of `compose_x86_narrow` (LV)

`compose_x86_narrow`'s `mach` input is `MachSimAtBoot i (guardOf i) …`: from a boot split point
(`MachBoot`, K2) and the call's entry in the lowered program, the narrow `machSim` hop. The hop
(`machSim_narrow_live`, or a guard-strengthened variant of it) asks for an `Init` state of a
certified function, its certificate, F0's `BootOk` and the entry point `⟨fc.modAtom, fc.base⟩`.

* `machBoot_wiring`: all of these for a certified x86-64 run, guard-free: the certificate `certOf`
  of the strict mirror (`strictMirror_of_compileSpec`), `Checked` from `progChecked_of_compileSpec`
  (`sameLen`, `fnsSmall`, `selHeader`, `hexp`, `rechecked` discharged there), the entry point and
  arity (`entryLink_of_compileSpec`), and `BootOk` (`bootOk_of_entryParamsTerm`, entry parameters
  `Term` by code 67), the same wiring as `ahead_instX86`;
* `machSimAtBoot_of_live`: `MachSimAtBoot i G` for any guard `G` from a hop of
  `machSim_narrow_live`'s shape that keeps `G` on related states;
* `machSimAtBoot_run`: the `MachEv.Guard` instance (`machSim_narrow_live`).
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.Narrow
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (OtpBifTableN)
open BeamcProofs.Top

variable {W : Type}

/-- **The boot wiring** of a certified x86-64 run in an instance of it: a checked certificate, and
for every boot split point and export entry, the hop's `Init` / certificate / `BootOk` / entry
point. -/
theorem machBoot_wiring {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image} {i : MachEvInst}
    {link : Frontend.Linkage} {lowered : FullSsa.Program}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img)
    (inst : InstanceOf .LinuxX86_64 st img i)
    (built : programExt (lowOf st) (linkExternal link) funIndex = some lowered)
    (table : OtpBifTableN link st.core.atom_table.val)
    (litSees : LitSees st i.prog) :
    ∃ cert : Cert,
      Checked W i.arch i.abi i.prog cert (lowOf st) funIndex lowered i.thunkOf i.unpack i.exportOf ∧
      ∀ call (process : Process W) s0, MachBoot i st call process s0 → ∀ point,
        call.entry lowered = some point →
        ∃ f fc, Init i.arch i.abi i.prog f s0 ∧ cert.funcs s0.func = some fc ∧
          BootOk i.arch i.abi i.prog runtime s0 fc process call.args ∧ point = ⟨fc.modAtom, fc.base⟩ := by
  obtain ⟨_, _, _, cs, _, _⟩ := run
  have cert := certified_certifiedMode
  have linear := cutSwitch_certifiedMode
  have vals := inst.vals
  have mirror := strictMirror_of_compileSpec cs cert linear vals
  obtain ⟨_mc, -, strict⟩ := cs.strictChecked cert linear
  have atoms := atomsEq_of_compileSpec cs cert
  have table' : OtpBifTableN link (alloc.vec.Vec.deref (lowOf st).atom_table).val := by
    have e0 : (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.optimized.atom_table.val := by
      simp [alloc.vec.Vec.deref, lowOf, loweredProgram]
    rw [e0, atoms.2.2]
    exact table
  have pc := progChecked_of_compileSpec cs cert linear vals built table' litSees
  rw [← inst.arch] at pc
  have chk := checked_of_prog (W := W) (exportOf := i.exportOf) built pc
  have terms := certOf_entryParamsTerm mirror (lowOf st)
    (entryTerm_of_compileSpec cs cert linear (fun h _ hg => CertBridge.entryParamsTerm_of_strict h hg))
  refine ⟨certOf mirror (lowOf st), inst.abi ▸ chk, ?_⟩
  intro call process s0 boot point entered
  obtain ⟨g, hg, init⟩ := boot.init
  have hlt := machFuncOfExport_lt hg
  have hfc0 := certOf_at mirror (lowOf st) hlt
  obtain ⟨hpt, count⟩ := entryLink_of_compileSpec cs mirror cs.functionIds
    (selId_of_compileSpec cs cert linear) (CertBridge.exportArity_of_strict strict) ⟨_, built⟩ entered hg hfc0
  refine ⟨g, _, init, ?_,
    bootOk_of_entryParamsTerm (terms g _ hfc0) count (accepted_of_entry entered) boot.argsRepr
      boot.world boot.mailbox, hpt⟩
  rw [init.1]; exact hfc0

/-- **`MachSimAtBoot` for any guard** `G`, from the boot wiring and a hop of
`machSim_narrow_live`'s shape whose related states satisfy `G`. -/
theorem machSimAtBoot_of_live {st : Stages} {i : MachEvInst} {runtime : Runtime W}
    {lowered : FullSsa.Program} {cert : Cert} {G : MachEv.State W → Prop}
    (wiring : ∀ call (process : Process W) s0, MachBoot i st call process s0 → ∀ point,
        call.entry lowered = some point →
        ∃ f fc, Init i.arch i.abi i.prog f s0 ∧ cert.funcs s0.func = some fc ∧
          BootOk i.arch i.abi i.prog runtime s0 fc process call.args ∧ point = ⟨fc.modAtom, fc.base⟩)
    (live : ∀ {s0 : MachEv.State W} {f : Nat}, Init i.arch i.abi i.prog f s0 → ∀ {fc : FuncCert},
      cert.funcs s0.func = some fc → ∀ {process : Process W} {args : List FullVal},
      BootOk i.arch i.abi i.prog runtime s0 fc process args → runtime.ArrivalsOk i.prog.f0Adm →
      SafeFrom (FullSsa.step runtime lowered) (State.initial ⟨fc.modAtom, fc.base⟩ process args) →
      ∃ hop : RankedSimulationRel (MachEvStep i.arch i.abi i.prog (i.tbl W) runtime)
          (Ends i.arch i.abi i.prog (i.tbl W))
          (stepEdge (resumeStep (FullSsa.step runtime lowered)))
          (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime lowered)))),
        hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
        (∀ {m s owed}, hop.related m s owed → G m) ∧
        ∀ {m s owed}, hop.related m s owed →
          (¬ ∃ trace m', MachEvStep i.arch i.abi i.prog (i.tbl W) runtime m trace m') →
          (¬ ∃ last final, Ends i.arch i.abi i.prog (i.tbl W) m last final) →
          ¬ MidStop i.arch i.abi i.prog (i.tbl W) m →
          ∃ n trace s', Opt.FullPassSound.Segment (resumeStep (FullSsa.step runtime lowered))
            s n trace s' ∧ FullSsa.step runtime lowered s' = .stuck) :
    ComposeX86.MachSimAtBoot i G st runtime lowered := by
  intro call process s0 boot _ point entered one safe
  obtain ⟨f, fc, init, hfc, bootOk, rfl⟩ := wiring call process s0 boot point entered
  exact live init hfc bootOk one safe

/-- **`MachSimAtBoot` with `MachEv.Guard`** for a certified x86-64 run in any instance of it
(`machSim_narrow_live` through the boot wiring). -/
theorem machSimAtBoot_run {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image} {i : MachEvInst}
    {link : Frontend.Linkage} {lowered : FullSsa.Program} {runtime : Runtime W}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img)
    (inst : InstanceOf .LinuxX86_64 st img i)
    (built : programExt (lowOf st) (linkExternal link) funIndex = some lowered)
    (table : OtpBifTableN link st.core.atom_table.val)
    (litSees : LitSees st i.prog)
    (applyFree : Sim.F0.F0ApplyFree runtime i.prog)
    (exportsFree : Sim.F0.ExportsApplyFree runtime lowered) :
    ComposeX86.MachSimAtBoot i (MachEv.Guard i.arch i.abi i.prog (i.tbl W)) st runtime lowered := by
  obtain ⟨cert, chk, wiring⟩ := machBoot_wiring (W := W) run inst built table litSees
  have real : i.arch = Arch.x86 ∨ i.arch = Arch.a64 := by rw [inst.arch]; exact .inl rfl
  have traces : TraceReprTotal AbiWitness.abiReal := fun _ _ _ => ⟨.nil, rfl⟩
  refine machSimAtBoot_of_live wiring ?_
  intro s0 f init fc hfc process args boot one safe
  rw [inst.abi] at init boot chk ⊢
  exact machSim_narrow_live (archOk_of real) AbiWitness.abiOk_real real inst.xretNotEntry chk
    inst.xretNe ⟨_, built⟩ applyFree exportsFree traces init hfc boot one safe

end BeamcProofs.Top.General
