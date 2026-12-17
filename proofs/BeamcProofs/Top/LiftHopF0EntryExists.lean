import BeamcProofs.Top.ExportOrigin
import BeamcProofs.Top.LiftHopF0Entry
import BeamcProofs.Opt.Extracted.ProgramReplace

/-! **`ENTRY-F0` (Front C, G2a on F0).** A booted export of the canonical source of a real lifter
output has an entry in the full-form translation. The source export `(m, n, a)` names an export
entry `e` of a module with module atom `m` (`BootEntryNarrow.source_export_origin`), which is a core
export row (`BootEntryNarrow.export_core_row`), so the linked export id resolves
(`BootExportNarrow.exportId_of_row`) to a function of `core` in module `m`, which the module layout
places (`layout_mem_of_mem`): the translation's export table has a function entry. The arguments
are terms by the premise `call.args.all (CallRep.accepts .term) = true` (a booted process's
arguments are external entry values, `BootsAtExports.boot_valid`, discharged at the top). -/

open private LiftedRows from BeamcProofs.Sim.BeamToSsa.LiftProgram

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound (ExportedCall)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- **`NO-ERLANG-MODULE` (E1, narrow build, fail-closed; `CompileSpec.noErlangModule`).** No module
of the real program is named `erlang`, so no export of it is `erlang:apply/2,3`, the one name the
compiler resolves BIF first that the runtime does not register as a builtin. -/
def NoErlangModuleF0 {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) : Prop :=
  ∀ (k : Nat) (mc : BeamcCore.Opt.ssa.program.ModCtx), real.plan.ctx.mods.val[k]? = some mc →
    (alloc.vec.Vec.deref core.atom_table).val[mc.mod_atom.val]? ≠ some "erlang"

/-- **`ENTRY-F0` (Front C, G2a on F0).** A booted export of the canonical source of an F0 real
lifter output has an entry in the full-form translation. -/
def EntryF0 : Prop :=
  ∀ (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core), F0Only real → F0TailBif real →
    NoErlangModuleF0 real →
    ∀ input, Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input →
    ∀ {World : Type} call (process : Process World) start,
      SourceBoot real.canonical call process start →
      call.args.all (CallRep.accepts .term) = true → ∃ s, call.entry input = some s

/-- A linked export id of a real lifter output names a function of `core` in the requested
module. -/
theorem export_id_function {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    {m n a : Nat} {id : BeamcCore.Opt.ssa.FuncId}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id) :
    ∃ g, g ∈ core.functions.val ∧ g.id.val = id.val ∧ g.mod_atom.val = m := by
  obtain ⟨plan, prepared, _, functionsRun, _, _, ⟨_, exportsRun, visibleRun⟩, _⟩ := LiftProgram.lift_program_tables real.lifts
  have planEq : plan = real.plan := by
    have h := prepared
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  obtain ⟨_, key, info, mc, _, infoAt, mcAt, mcAtom, _, _⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.programLink_export_source_visible exportsRun visibleRun hid
  obtain ⟨lenEq, rows⟩ := LiftProgram.lift_program_functions_rows functionsRun
  have idInside : id.val < core.functions.val.length := by
    rw [lenEq]
    have := (List.getElem?_eq_some_iff.mp infoAt).1
    simpa using this
  obtain ⟨g, gAt⟩ : ∃ g, core.functions.val[id.val]? = some g := ⟨_, List.getElem?_eq_getElem idInside⟩
  obtain ⟨pool, newLits, run, _⟩ := rows (UScalar.cast .Usize id) g (by
    rw [BeamcProofs.Ssa.cast_usize]; exact gAt)
  obtain ⟨info', m', mc', infoAt', _, mcAt', gid, gmod, _⟩ := LiftFunction.lift_function_emission run
  have castBack : UScalar.cast .U32 (UScalar.cast .Usize id) = id := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, BeamcProofs.Ssa.cast_usize]
    exact Nat.mod_eq_of_lt id.hBounds
  rw [castBack] at gid infoAt'
  have infoSame : info' = info := by
    simp only [BeamcProofs.Ssa.deref_val] at infoAt
    exact Option.some.inj (infoAt'.symm.trans infoAt)
  subst infoSame
  have mcSame : mc' = mc := by
    simp only [BeamcProofs.Ssa.deref_val] at mcAt
    exact Option.some.inj (mcAt'.symm.trans mcAt)
  subst mcSame
  exact ⟨g, List.mem_of_getElem? gAt, by rw [gid], by rw [gmod]; exact mcAtom⟩

/-- A linked export id names a function entry of the full-form translation's export table. -/
theorem programExt_export_of_id {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    {input : FullSsa.Program}
    (built : Opt.Extracted.CoreToFullSsa.programExt core (linkExternal real.link) real.funTable = some input)
    {m n a : Nat} {id : BeamcCore.Opt.ssa.FuncId}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id) :
    ∃ pc, input.exports m n a = .function pc := by
  obtain ⟨g, member, gid, gmod⟩ := export_id_function real hid
  obtain ⟨b, placed⟩ := Opt.Extracted.CoreToFullSsa.layout_mem_of_mem member
  rw [gmod] at placed
  obtain ⟨pc, entry⟩ := Opt.Extracted.CoreToFullSsa.findEntry_some_of_mem placed gid
  unfold Opt.Extracted.CoreToFullSsa.programExt at built
  obtain ⟨code, _, built⟩ := Option.bind_eq_some_iff.mp built
  cases Option.some.inj built
  refine ⟨pc, ?_⟩
  have sameExport : (Opt.Extracted.CoreToFullSsa.programLink core real.funTable).exportId m n a =
      (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a := rfl
  simp [sameExport, hid, entry]

/-- **`ENTRY-F0`**, from E1's label uniqueness and unique function ids. -/
theorem entryF0_of (labels : LabelsUniqueF0) (unique : UniqueIds) : EntryF0 := by
  intro core real _ tailBif noErlang input built World call process start boot terms
  obtain ⟨spc, exported, -⟩ := boot
  letI : LiftMixed.ProgOf core := real.progOf
  change real.raw.tables.exports call.modAtom call.funAtom call.args.length = .function spc at exported
  obtain ⟨k, mB, mc, mBAt, mcAt, mcAtom, e, eMem, named, arity⟩ :=
    BootEntryNarrow.source_export_origin real.projects exported
  have planProg : real.plan.prog = real.beam := by
    obtain ⟨plan', prepared, planProg, _⟩ := LiftProgram.lift_program_tables real.lifts
    rw [real.prepares] at prepared
    have e := Result.ok_injective prepared
    injection e with e
    subst e
    exact planProg
  have notBuiltin := (BootEntryNarrow.source_export_not_builtin real.projects exported).1
  have notShadowed : ∀ r : LiftVisibleExports.Row, r.1.val = mc.mod_atom.val → r.2.1.val = call.funAtom →
      r.2.2.1.val = e.arity.val →
      ¬ LiftVisibleExports.Shadowed (alloc.vec.Vec.deref core.atom_table) r := by
    intro r h1 h2 h3 shadowed
    by_cases apply : LiftVisibleExports.ApplyName (alloc.vec.Vec.deref core.atom_table) r
    · have erlang := apply.1
      rw [h1] at erlang
      exact noErlang k mc mcAt erlang
    · have builtin := tailBif.table r shadowed apply
      rw [h1, h2, h3, mcAtom, arity] at builtin
      rw [builtin] at notBuiltin
      cases notBuiltin
  rw [planProg] at mBAt
  obtain ⟨row, member, hm, hn, ha⟩ := BootEntryNarrow.export_core_row labels real.lifts real.prepares
    real.decoded real.projects real.linkNames (unique core real) mBAt mcAt eMem named notShadowed
  rw [mcAtom] at hm
  rw [arity] at ha
  obtain ⟨id, hid⟩ := BootExportNarrow.exportId_of_row member hm hn ha
  obtain ⟨pc, found⟩ := programExt_export_of_id real built hid
  refine ⟨⟨call.modAtom, pc⟩, ?_⟩
  unfold ExportedCall.entry
  rw [if_pos terms, found]

end BeamcProofs.Top.LiftHopGeneric
