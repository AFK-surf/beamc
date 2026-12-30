/-
`FRAGMENT-DECIDE`, first batch: in the certified build the compiler itself decides part of
`Fragment.InFragment` and fails closed outside it. From a `CompileSpec` run in `certifiedMode`:
* `HandlerHeads` and distinct record field names, from the fragment check
  (`beam::check_fragment` → `validate::check_fragment`, `Frontend.FragmentCheck`);
* `U2`–`U5`: distinct export keys, lambda indices, lambda labels and record names, from
  `validate_module`'s `check_conformance`, which every decoded module passed
  (`Frontend.ConformanceUnique`);
* the four `GroupLowers` fields `frame` (`F1`), `typeTests` (`F2`), `timeout` (`F6`) and
  `testHeap` (`S1`), from the loader shapes every compiled module has
  (`CompileSpec.loaderShape`, `Loader.shape_lowers`).
-/
import BeamcProofs.Top.LoaderShapeCompile
import BeamcProofs.Frontend.FragmentCheck
import BeamcProofs.Frontend.ConformanceUnique
import BeamcProofs.Top.FragmentShapes
import BeamcProofs.Top.FragmentLists

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result BeamcCore.Opt

private theorem decoded_member {rs : List (Slice Std.U8)} {ms : List beamc_core.beam.BeamModule}
    (h : List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded) rs ms) :
    ∀ m ∈ ms, ∃ r decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro m inside
    rcases List.mem_cons.mp inside with rfl | later
    · obtain ⟨d, hd, e⟩ := head
      exact ⟨_, d, hd, e⟩
    · exact ih m later

/-- Every compiled module has distinct export keys, lambda indices, lambda labels and record
names (`U2`–`U5`), whatever the build mode. -/
theorem CompileSpec.tables_unique {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val,
      (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup ∧
      (m.funs.val.map fun f => f.index.val).Nodup ∧
      (m.funs.val.map fun f => f.label.val).Nodup ∧
      (m.records.val.map fun r => r.name_atom.val).Nodup := by
  intro m mem
  have mem' : m ∈ st.modules := by rw [← compiled.program]; exact mem
  obtain ⟨r, d, hd, rfl⟩ := decoded_member compiled.decoded m mem'
  -- `stripReflection` keeps the export, lambda and record tables
  have u := Frontend.ConformanceUnique.check_conformance_unique
    (Frontend.ConformanceUnique.validate_module_conformance
      (Frontend.decode_module_validated hd))
  exact u

/-- In the certified build every compiled module passed `validate::check_fragment`. -/
theorem CompileSpec.fragment_checked {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) :
    ∀ m ∈ st.beam.modules.val, beamc_core.beam.validate.check_fragment m = ok (.Ok ()) := by
  have h := compiled.fragment
  rw [(CertMode.certified (mode := bm))] at h
  have all := Frontend.FragmentCheck.check_fragment_all h
  intro m hm
  exact all m (by rw [Frontend.KeysUnique.deref_val]; exact hm)

/-- **`FRAGMENT-DECIDE`, first batch.** Every module of a certified-build run has the handler
heads `G4-try` needs, distinct export keys, lambda indices, lambda labels, record names and
record field names (`U2`–`U5`), and under the premises of
`CompileSpec.loaderShape` its `F1`, `F2`, `F6` and `S1` instructions lower. -/
theorem CompileSpec.inFragment_decided {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) {link : Frontend.Linkage}
    (linked : link.names = st.core.atom_table.val)
    (literalsTotal : ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues link m.literals.val = ok values → ∀ v ∈ values, v.isSome) :
    ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i) Fragment.frameOps ∧
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i)
        Fragment.typeTestOps ∧
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i)
        Fragment.timeoutOps ∧
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i)
        Fragment.testHeapOps ∧
      Fragment.HandlerHeads m ∧
      (m.exports.val.map fun e => (e.fun_atom.val, e.arity.val)).Nodup ∧
      (m.funs.val.map fun f => f.index.val).Nodup ∧
      (m.funs.val.map fun f => f.label.val).Nodup ∧
      ((m.records.val.map fun r => r.name_atom.val).Nodup ∧
        ∀ r ∈ m.records.val, (r.field_atoms.val.map (·.val)).Nodup) := by
  intro i m hm
  obtain ⟨f1, f2, f6, s1⟩ :=
    Loader.shape_lowers (Loader.CompileSpec.loaderShape compiled linked literalsTotal i m hm)
  obtain ⟨heads, fields, -⟩ := Frontend.FragmentCheck.check_fragment_ok
    (compiled.fragment_checked m (List.mem_of_getElem? hm))
  obtain ⟨u2, u3, u4, u5⟩ := compiled.tables_unique m (List.mem_of_getElem? hm)
  exact ⟨f1, f2, f6, s1, heads, u2, u3, u4, u5, fields⟩

/-- **`FRAGMENT-DECIDE`, second batch.** In the certified build, the groups `F3` floats, `F4`
tuples and records, `F5` bit syntax, `S2` `bs_start_match4` and `S3` bit-syntax flags of every
compiled module lower: `check_fragment` checked their operand shapes (`ShapedAll`), and with the
operand kinds and ranges `validate_module` checks, those shapes lower
(`Loader.batch2_of_decoded`). Same premises as `CompileSpec.loaderShape`. -/
theorem CompileSpec.inFragment_decided2 {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) {link : Frontend.Linkage}
    (linked : link.names = st.core.atom_table.val)
    (literalsTotal : ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues link m.literals.val = ok values → ∀ v ∈ values, v.isSome) :
    ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i) Fragment.floatOps ∧
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i)
        Fragment.tupleRecordOps ∧
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i) Fragment.bitOps ∧
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i)
        Fragment.startMatchOps ∧
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i)
        Fragment.bitFlagsOps := by
  intro i m hm
  have mem : m ∈ st.beam.modules.val := List.mem_of_getElem? hm
  have mem' : m ∈ st.modules := by rw [← compiled.program]; exact mem
  have shaped := (Frontend.FragmentCheck.check_fragment_ok (compiled.fragment_checked m mem)).2.2
  obtain ⟨r, d, hd, rfl⟩ := decoded_member compiled.decoded m mem'
  obtain ⟨plan, prepared, _, _, atomsEq, _⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables compiled.lifted
  obtain ⟨ea, col1, y, col2, hseed, hcoll, hfin, fits⟩ :=
    BeamcProofs.Lift.AtomTable.lift_prepare_atoms prepared
  have atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names := by
    intro a am
    have inCol := BeamcProofs.Lift.AtomTable.collect_input_atoms hcoll _ mem a am
    have inNames := BeamcProofs.Lift.AtomTable.finish_names fits hfin a inCol
    rw [linked, atomsEq]
    exact inNames
  obtain ⟨values, hvalues⟩ := compiled.literals_decode link _ mem
  have pick : moduleLiterals link st.beam.modules.val i = values := by
    unfold moduleLiterals
    rw [hm]
    simp only
    rw [dite_cond_eq_true (eq_true ⟨values, hvalues⟩)]
    have := Classical.choose_spec (⟨values, hvalues⟩ : ∃ v, Frontend.literalValues link
      (stripReflection d).literals.val = ok v)
    exact Result.ok_injective (this.symm.trans hvalues)
  rw [pick]
  exact Loader.batch2_of_decoded hd rfl rfl rfl atomsIn (Frontend.literalValues_length hvalues)
    (literalsTotal _ mem values hvalues) hvalues shaped

/-- **`FRAGMENT-DECIDE`, third batch.** In the certified build, the groups `S4` `bs_create_bin`
and `S5` `bs_match` of every compiled module lower: `check_fragment` checked their segment and
command lists (`segments_ok`, `match_commands_ok`), and with the operand kinds and ranges
`validate_module` checks, those lists lower (`Loader.batch3_of_decoded`). Same premises as
`CompileSpec.loaderShape`. -/
theorem CompileSpec.inFragment_decided3 {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) {link : Frontend.Linkage}
    (linked : link.names = st.core.atom_table.val)
    (literalsTotal : ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues link m.literals.val = ok values → ∀ v ∈ values, v.isSome) :
    ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i)
        Fragment.createBinOps ∧
      Fragment.GroupLowers link m (moduleLiterals link st.beam.modules.val i)
        Fragment.bsMatchOps := by
  intro i m hm
  have mem : m ∈ st.beam.modules.val := List.mem_of_getElem? hm
  have mem' : m ∈ st.modules := by rw [← compiled.program]; exact mem
  have shaped := (Frontend.FragmentCheck.check_fragment_ok (compiled.fragment_checked m mem)).2.2
  obtain ⟨r, d, hd, rfl⟩ := decoded_member compiled.decoded m mem'
  obtain ⟨plan, prepared, _, _, atomsEq, _⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables compiled.lifted
  obtain ⟨ea, col1, y, col2, hseed, hcoll, hfin, fits⟩ :=
    BeamcProofs.Lift.AtomTable.lift_prepare_atoms prepared
  have atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names := by
    intro a am
    have inCol := BeamcProofs.Lift.AtomTable.collect_input_atoms hcoll _ mem a am
    have inNames := BeamcProofs.Lift.AtomTable.finish_names fits hfin a inCol
    rw [linked, atomsEq]
    exact inNames
  obtain ⟨values, hvalues⟩ := compiled.literals_decode link _ mem
  have pick : moduleLiterals link st.beam.modules.val i = values := by
    unfold moduleLiterals
    rw [hm]
    simp only
    rw [dite_cond_eq_true (eq_true ⟨values, hvalues⟩)]
    have := Classical.choose_spec (⟨values, hvalues⟩ : ∃ v, Frontend.literalValues link
      (stripReflection d).literals.val = ok v)
    exact Result.ok_injective (this.symm.trans hvalues)
  rw [pick]
  exact Loader.batch3_of_decoded hd rfl rfl rfl atomsIn (Frontend.literalValues_length hvalues)
    (literalsTotal _ mem values hvalues) hvalues shaped

/-- The `InFragment` fields the certified build does not decide yet: after the third batch, the
`GroupLowers` groups `F7` metadata, `S6` `put_record` and `S7` odd-length field lists, and `U1`
(distinct atom names). -/
structure InFragmentRest (link : Frontend.Linkage) (m : beamc_core.beam.BeamModule)
    (literals : List (Option Spec.FullVal)) : Prop where
  metadata : Fragment.GroupLowers link m literals Fragment.metadataOps
  putRecord : Fragment.GroupLowers link m literals Fragment.putRecordOps
  fieldLists : Fragment.GroupLowers link m literals Fragment.fieldListOps
  atomsUnique : m.atoms.val.Nodup

/-- **`Stmt.inFragment`, first batch.** In the certified build, `InFragment` of every compiled
module follows from the fields the compiler does not decide yet (`InFragmentRest`), under the
premises of `CompileSpec.loaderShape`: the other fields are `inFragment_decided`,
`inFragment_decided2` and `inFragment_decided3`. -/
theorem CompileSpec.inFragment_of_rest {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st) {link : Frontend.Linkage}
    (linked : link.names = st.core.atom_table.val)
    (literalsTotal : ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues link m.literals.val = ok values → ∀ v ∈ values, v.isSome)
    (rest : ∀ i m, st.beam.modules.val[i]? = some m →
      InFragmentRest link m (moduleLiterals link st.beam.modules.val i)) :
    ∀ i m, st.beam.modules.val[i]? = some m →
      Fragment.InFragment link m (moduleLiterals link st.beam.modules.val i) := by
  intro i m hm
  obtain ⟨f1, f2, f6, s1, heads, u2, u3, u4, u5⟩ :=
    compiled.inFragment_decided linked literalsTotal i m hm
  obtain ⟨f3, f4, f5, s2, s3⟩ := compiled.inFragment_decided2 linked literalsTotal i m hm
  obtain ⟨s4, s5⟩ := compiled.inFragment_decided3 linked literalsTotal i m hm
  have r := rest i m hm
  exact { frame := f1, typeTests := f2, floats := f3, tupleRecord := f4,
          bits := f5, timeout := f6, metadata := r.metadata, testHeap := s1,
          startMatch := s2, bitFlags := s3, createBin := s4,
          bsMatch := s5, putRecord := r.putRecord, fieldLists := r.fieldLists,
          atomsUnique := r.atomsUnique, exportsUnique := u2, funIndexUnique := u3,
          funLabelUnique := u4, recordsUnique := u5, handlerHeads := heads }

end BeamcProofs.Top
