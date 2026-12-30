import BeamcProofs.Top.Narrow
import BeamcProofs.Top.NarrowLiterals
import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Top.DecodeProj
import BeamcProofs.Sim.BeamToSsa.LiftLiteralValue
import BeamcProofs.Lift.AtomSort
import BeamcProofs.Frontend.DecodeSoundness

/-! # `DECODE-LIT-TOTAL` on the certified build, with literal tables (E1)

The certified build accepts a module's literal table (its narrow code reads literals only through
`move {literal, i} -> x`). Every
literal of every module still converts in the reference front end (`Frontend.literalValues`):
the lifter decoded and converted every chunk (`LiftLiteralArena.prepared_lit_map_complete`,
`prepared_literal_content`: its atoms are names of the lifter's atom table, which the linkage
reads), the decoder's arena is post-ordered (`decoded_children_ordered`), and `check_narrow`'s
literal scan gives no native record and `LiteralShapes`. `LiftLiteralValue.etfValue_total`
then gives each root a value. -/

namespace BeamcProofs.Top.Narrow

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Sim.BeamToSsa

/-- Entry `j` of the reference literal table is the reference value of the decoding of chunk `j`. -/
theorem literalValues_get {link : Frontend.Linkage} :
    ∀ {chunks : List (alloc.vec.Vec Std.U8)} {values : List (Option Spec.FullVal)},
      Frontend.literalValues link chunks = ok values →
      ∀ {j : Nat} {bytes : alloc.vec.Vec Std.U8} {term : beamc_core.beam.etf.EtfTerm},
        chunks[j]? = some bytes → beamc_core.beam.etf.decode_etf bytes.slice = ok (.Ok term) →
        values[j]? = some (Frontend.etfValue link term term.nodes.length term.root.val) := by
  intro chunks
  induction chunks with
  | nil => intro values _ j bytes term at_ _; simp at at_
  | cons entry rest ih =>
    intro values run j bytes term at_ dec
    simp only [Frontend.literalValues] at run
    obtain ⟨decoded, decodeRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨tail, tailRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at_ ⊢
      subst at_
      rw [dec] at decodeRun
      obtain rfl := (Result.ok_injective decodeRun).symm
      rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at at_ ⊢
      exact ih tailRun at_ dec

/-- **`DECODE-LIT-TOTAL` on the certified build**: every literal of every module converts, for a
linkage named by the lifted program's atom table. -/
theorem CompileSpec.literalsTotal {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st)
    (link : Frontend.Linkage) (linked : link.names = st.core.atom_table.val) :
    ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues link m.literals.val = ok values → ∀ v ∈ values, v.isSome := by
  intro m mem values hv v vm
  have narrow := compiled.narrow
  rw [(CertMode.certified (mode := bm))] at narrow
  obtain ⟨plan, prepared, planProg, _, atomTable, _⟩ := LiftProgram.lift_program_tables compiled.lifted
  have preparedWith : BeamcCore.Lift.ssa.program.lift_prepare_with_on_load st.beam false =
      ok (.Ok plan) := by
    have h := prepared
    rw [← planProg] at h
    unfold BeamcCore.Lift.ssa.program.lift_prepare at h
    rw [planProg] at h
    exact h
  obtain ⟨col, _, finished, small, _, _⟩ := LiftAtomMap.prepared_atom_maps preparedWith
  obtain ⟨nodup, _, _⟩ := BeamcProofs.Lift.AtomSort.finish_ids small finished
  have names : link.names = plan.ctx.atoms.names.val := by rw [linked, atomTable]
  -- the module and its context
  obtain ⟨k, hk, atM⟩ := List.getElem_of_mem mem
  have atM' : st.beam.modules.val[k]? = some m := by rw [List.getElem?_eq_getElem hk, atM]
  obtain ⟨mc, atCtx⟩ := DecodeProj.prepared_contexts preparedWith k hk
  -- the entry
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem vm
  have lengths := Frontend.literalValues_length hv
  have hjm : j < m.literals.val.length := by omega
  obtain ⟨id, mapped⟩ := LiftLiteralArena.prepared_lit_map_complete preparedWith atM' atCtx j hjm
  obtain ⟨m', bytes, term, start, atM'', atBytes, decodes, placed⟩ :=
    LiftLiteralArena.prepared_literal_content preparedWith atCtx mapped
  rw [atM'] at atM''
  obtain rfl := Option.some.inj atM''
  have sliceEq : alloc.vec.Vec.deref bytes = bytes.slice := by
    exact Slice.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])
  have dec : beamc_core.beam.etf.decode_etf bytes.slice = ok (.Ok term) := by rw [← sliceEq]; exact decodes
  have got := literalValues_get hv atBytes dec
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at got
  rw [got]
  -- the scan: no native record and the shapes
  obtain ⟨recordFree, shapes⟩ := NarrowLiterals.literalScan_of_narrow narrow m mem bytes (List.mem_of_getElem? atBytes) term decodes
  obtain ⟨base, _, _, nodes⟩ := placed
  have rootInside := LiftLiteralArena.decoded_root_in_bounds decodes
  exact LiftLiteralValue.etfValue_total names nodup (LiftLiteralArena.decoded_children_ordered decodes)
    recordFree shapes (fun k inside => (nodes k inside).imp fun _ found => found.1)
    _ _ rootInside rootInside

/-- The reference literal table decodes when every chunk decodes. -/
theorem literalValues_ok {link : Frontend.Linkage} :
    ∀ {chunks : List (alloc.vec.Vec Std.U8)},
      (∀ bytes ∈ chunks, ∃ r, beamc_core.beam.etf.decode_etf bytes.slice = ok r) →
      ∃ values, Frontend.literalValues link chunks = ok values
  | [], _ => ⟨[], rfl⟩
  | entry :: rest, all => by
    obtain ⟨r, hr⟩ := all entry List.mem_cons_self
    obtain ⟨tail, ht⟩ := literalValues_ok (link := link) (chunks := rest)
      (fun bytes mem => all bytes (List.mem_cons_of_mem _ mem))
    simp only [Frontend.literalValues, hr, ht, bind_ok]
    exact ⟨_, rfl⟩

/-- **Every module literal converts, as the projection reads it** (the literal-move switch): in the
certified build, entry `i` of module `k`'s reference literal table (`moduleLiterals`) is a value
for every literal `i` of the module (`DECODE-LIT-TOTAL`, with every chunk decoded by
`lift_prepare`). -/
theorem CompileSpec.moduleLiteralsTotal {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages} {bm : Std.U64} [CertMode bm] (compiled : CompileSpec bm raw target witness extra st)
    (link : Frontend.Linkage) (linked : link.names = st.core.atom_table.val) :
    ∀ k m, st.beam.modules.val[k]? = some m → ∀ i, i < m.literals.val.length →
      ∃ v, (moduleLiterals link st.beam.modules.val k)[i]? = some (some v) := by
  intro k m atM i hi
  obtain ⟨plan, prepared, planProg, _, _, _⟩ := LiftProgram.lift_program_tables compiled.lifted
  have preparedWith : BeamcCore.Lift.ssa.program.lift_prepare_with_on_load st.beam false =
      ok (.Ok plan) := by
    have h := prepared
    rw [← planProg] at h
    unfold BeamcCore.Lift.ssa.program.lift_prepare at h
    rw [planProg] at h
    exact h
  have hk : k < st.beam.modules.val.length := (List.getElem?_eq_some_iff.mp atM).1
  obtain ⟨mc, atCtx⟩ := DecodeProj.prepared_contexts preparedWith k hk
  -- every chunk decodes
  have decodes : ∀ bytes ∈ m.literals.val, ∃ r, beamc_core.beam.etf.decode_etf bytes.slice = ok r := by
    intro bytes mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨id, mapped⟩ := LiftLiteralArena.prepared_lit_map_complete preparedWith atM atCtx j hj
    obtain ⟨m', bytes', term, _, atM', atBytes, dec, _⟩ :=
      LiftLiteralArena.prepared_literal_content preparedWith atCtx mapped
    rw [atM] at atM'
    obtain rfl := Option.some.inj atM'
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at atBytes
    subst atBytes
    have sliceEq : alloc.vec.Vec.deref m.literals.val[j] = m.literals.val[j].slice :=
      Slice.ext _ _ (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val])
    exact ⟨_, by rw [← sliceEq]; exact dec⟩
  obtain ⟨values, hv⟩ := literalValues_ok (link := link) decodes
  have exists_ : ∃ values, Frontend.literalValues link m.literals.val = ok values := ⟨values, hv⟩
  have chosen : moduleLiterals link st.beam.modules.val k = values := by
    unfold moduleLiterals
    rw [atM]
    simp only
    rw [dif_pos exists_]
    exact Result.ok_injective ((Classical.choose_spec exists_).symm.trans hv)
  rw [chosen]
  have lengths := Frontend.literalValues_length hv
  have inside : i < values.length := by omega
  have total := CompileSpec.literalsTotal compiled link linked m (List.mem_of_getElem? atM) values hv
    values[i] (List.getElem_mem inside)
  obtain ⟨v, hvSome⟩ := Option.isSome_iff_exists.mp total
  exact ⟨v, by rw [List.getElem?_eq_getElem inside, hvSome]⟩

end BeamcProofs.Top.Narrow
