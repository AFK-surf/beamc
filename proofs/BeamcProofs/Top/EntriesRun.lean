import BeamcProofs.Top.OrchExports
import BeamcProofs.Top.Boot
import BeamcProofs.Top.Obligations
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Sim.BeamToSsa.LiftFunction
import BeamcProofs.Opt.Extracted.ProgramReplace
import BeamcProofs.Opt.Extracted.ProgramTables

/-!
# `OPT-ENTRY`, the entry-existence half (`entries_of_run`)

A call the loader boots from the object of a certified run has an entry in the lifted program
(`call.entry input = some s`, `input = CoreToFullSsa.programExt st.core _`). The chain, every link a
fail-closed check or the extracted code:

* the model boots through an `ExportBoot` (`NativeModel.BootsAtExports`): the call starts at an entry
  `obj.entries m f a` of the object (`ExportBoot.boot`), with arguments valid for some signature
  table (`entered_valid`), so boxed terms (`CallRep.accepts .term`);
* `DriverAgrees`: `obj.entries = img.entries`;
* `img = Image.ofProgram out` for `finish_checked`'s `out` (`Production.Finished`), whose every entry
  is an export row of `st.mach` (`finish_checked_exports`, V1b IMAGE-EXPORTS-AGREE);
* `CompileSpec.exports`: `st.mach.exports = st.core.exports`, so the row is a core export row and the
  linker's lookup (`programLink.exportId`) selects an id for `(m, f, a)`;
* the core is `lift_program`'s output (`CompileSpec.lifted`): its export table is the visible part of
  `export_rows` (`lift_program_tables`, `visible_exports_filter`), so the id names the `FuncInfo` row
  `id` of a module whose atom is `m` (`ProgramTables.export_rows_in_order`); the lifted function at
  index `id` has that id and module atom (`lift_program_functions_rows`, `lift_function_metadata`),
  so it is placed in module `m`'s layout and `programExt` resolves `(m, f, a)` to its entry.
-/

namespace BeamcProofs.Top.EntriesRun

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink programExt programLink_exportId)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout findEntry)

/-- A boxed entry value is accepted by a boxed (`Term`) parameter. -/
theorem accepts_term_of_valid {funs : FunSignatures} {v : FullVal} (valid : ValidEntryValue funs v) :
    CallRep.accepts .term v = true := by
  cases valid <;> rfl

/-- A row of the core export table is found by the linker's first-match lookup (possibly at an
earlier row with the same key). -/
theorem exportId_of_row {core : ssa.SsaProgram}
    {row : Std.U32 × Std.U32 × Std.U32 × ssa.FuncId} (member : row ∈ core.exports.val)
    {m n a : Nat} (hm : row.1.val = m) (hn : row.2.1.val = n) (ha : row.2.2.1.val = a) :
    ∃ id, (programLink (funIndex := none) core).exportId m n a = some id := by
  rw [programLink_exportId]
  rcases h : core.exports.val.findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with _ | id
  · exfalso
    have none := List.findSome?_eq_none_iff.mp h _ member
    obtain ⟨r1, r2, r3, r4⟩ := row
    simp only at hm hn ha none
    simp [hm, hn, ha] at none
  · exact ⟨id, h⟩

/-- **The id the linker selects for a core export is a function of that module**, for the
lifter's output: the function at index `id` has id `id` and module atom `m`. -/
theorem export_function_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    {m n a : Nat} {id : ssa.FuncId} (selected : (programLink (funIndex := none) core).exportId m n a = some id) :
    ∃ f, core.functions.val[id.val]? = some f ∧ f.id = id ∧ f.mod_atom.val = m := by
  obtain ⟨plan, _, _, functionsRun, _, _, ⟨rows, rowsRun, visibleRun⟩, _⟩ :=
    LiftProgram.lift_program_tables lifts
  -- the selected row is a row of `export_rows`, kept by `visible_exports`
  obtain ⟨len, ordered⟩ := BeamcProofs.Opt.Extracted.ProgramTables.export_rows_in_order rowsRun
  rw [programLink_exportId] at selected
  obtain ⟨⟨moduleAtom, functionAtom, arity, fid⟩, member, selectedRow⟩ :=
    List.exists_of_findSome?_eq_some selected
  rw [LiftVisibleExports.visible_exports_filter visibleRun] at member
  have inRows : (moduleAtom, functionAtom, arity, fid) ∈ rows.val := by
    simpa only [BeamcProofs.Ssa.deref_val] using (List.mem_filter.mp member).1
  change (if moduleAtom.val = m ∧ functionAtom.val = n ∧ arity.val = a
    then some fid else none) = some id at selectedRow
  split at selectedRow
  case isFalse => simp at selectedRow
  rename_i requested
  cases Option.some.inj selectedRow
  obtain ⟨i, inside, atRow⟩ := List.getElem_of_mem inRows
  obtain ⟨key, fid', info, mc, _, infoAt, mcAt, row⟩ := ordered i (len ▸ inside)
  simp only [BeamcProofs.Ssa.deref_val] at infoAt mcAt
  rw [List.getElem?_eq_getElem inside, atRow] at row
  simp only [Option.some.injEq, Prod.mk.injEq] at row
  obtain ⟨hmod, -, -, rfl⟩ := row
  -- the lifted function at index `id`
  obtain ⟨width, lifted⟩ := LiftProgram.lift_program_functions_rows functionsRun
  have below : id.val < core.functions.val.length := by
    rw [width]
    exact (List.getElem?_eq_some_iff.mp infoAt).1
  let index : Usize := UScalar.cast .Usize id
  have number : index.val = id.val := BeamcProofs.Ssa.cast_usize id
  have roundtrip : UScalar.cast .U32 index = id := by
    apply UScalar.eq_of_val_eq
    simp [index]
  have fAt : core.functions.val[index.val]? = some core.functions.val[id.val] := by
    rw [number]; exact List.getElem?_eq_getElem below
  obtain ⟨_, _, run, _⟩ := lifted index _ fAt
  rw [roundtrip] at run
  obtain ⟨info', _, mc', infoAt', _, mcAt', sameId, sameModule, _⟩ :=
    LiftFunction.lift_function_metadata run
  rw [infoAt] at infoAt'
  cases Option.some.inj infoAt'
  rw [mcAt] at mcAt'
  cases Option.some.inj mcAt'
  refine ⟨_, List.getElem?_eq_getElem below, sameId, ?_⟩
  rw [sameModule, ← requested.1, hmod]

/-- **The lifted program resolves a core export** to its function's entry. -/
theorem programExt_export_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    {external : Exports} {input : FullSsa.Program} (built : programExt (funIndex := none) core external = some input)
    {row : Std.U32 × Std.U32 × Std.U32 × ssa.FuncId} (member : row ∈ core.exports.val)
    {m n a : Nat} (hm : row.1.val = m) (hn : row.2.1.val = n) (ha : row.2.2.1.val = a) :
    ∃ pc, input.exports m n a = .function pc := by
  obtain ⟨id, selected⟩ := exportId_of_row member hm hn ha
  obtain ⟨f, fAt, sameId, moduleEq⟩ := export_function_of_lift lifts selected
  obtain ⟨b, placed⟩ :=
    BeamcProofs.Opt.Extracted.CoreToFullSsa.layout_mem_of_mem (List.mem_of_getElem? fAt)
  obtain ⟨pc, found⟩ :=
    BeamcProofs.Opt.Extracted.CoreToFullSsa.findEntry_some_of_mem placed (congrArg (·.val) sameId)
  rw [moduleEq] at found
  refine ⟨pc, ?_⟩
  unfold programExt at built
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at built
  obtain ⟨code, -, built⟩ := built
  cases built
  simp [selected, found]

/-- **`OPT-ENTRY`, entry existence**: a call the loader boots from the object of a certified run
has an entry in the lifted program. -/
theorem entry_of_run {World : Type} {isa : Spec.Mach.LTS} {model : NativeModel isa.St World}
    {prod : Production} {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    {eR e1 : prod.Ends} {img obj : Image} {pc : isa.St → Nat} {ret : isa.St → BitVec 64}
    {funs : FunSignatures} {bootRet : BitVec 64}
    {enteredAt : Nat → List FullVal → Process World → isa.St → Prop} {textLength : Nat}
    (compiled : CompileSpec mode raw target witness extra st)
    (finished : prod.Finished mode eR st.beam st.mach target img e1)
    (agrees : DriverAgrees obj img)
    (booting : model.BootsAtExports pc ret funs bootRet enteredAt textLength)
    {input : FullSsa.Program}
    (full : programExt (funIndex := none) st.core (linkExternal model.link) = some input)
    {call : ExportedCall} {process : Process World} {native : EventState isa.St World}
    (booted : model.boot obj call process native) :
    ∃ s, call.entry input = some s := by
  obtain ⟨⟨b, bootEq⟩, _⟩ := booting
  rw [bootEq] at booted
  obtain ⟨entry, found, entered, _⟩ := booted
  have accepted : call.args.all (CallRep.accepts .term) = true :=
    List.all_eq_true.mpr fun v inside => accepts_term_of_valid (b.entered_valid entered v inside)
  rw [agrees.2.2.1] at found
  obtain ⟨out, finishRun, rfl, -⟩ := finished
  obtain ⟨-, exported⟩ := finish_checked_exports prod.ends eR e1 st.mach target _ out finishRun
  obtain ⟨row, member, rowEq⟩ := exported _ _ _ _ found
  simp only [Prod.mk.injEq] at rowEq
  obtain ⟨hm, hn, ha⟩ := rowEq
  have coreMember : row ∈ st.core.exports.val := compiled.exports ▸ member
  obtain ⟨epc, resolved⟩ := programExt_export_of_lift compiled.lifted full coreMember hm hn ha
  exact ⟨⟨call.modAtom, epc⟩, by simp [ExportedCall.entry, accepted, resolved]⟩

end BeamcProofs.Top.EntriesRun
