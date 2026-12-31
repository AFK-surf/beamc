/-
# The F0 builtins resolve to the runtime's builtin in a certified run (`hexp`; owner P1)

`ProgChecked.hexp` (the `tail_mfa` rows' builtins): every F0 builtin `m:f/n`
(`f0Builtins`, of any module) is `.builtin` in the full-form translation of the lowered program
linked against the runtime's builtins (`linkExternal`). From the certified run:

* `noShadow_of_compileSpec`: the lowered program exports no shadowed row. The lifter installs
  `visible_exports` (`lift_program_tables`, `visible_exports_filter`); a certified build does not
  optimize (`OptimizeStep`: the optimized program is the lifted one) and `lower_rt` keeps the
  program's tables (`loweredProgram` replaces the functions only).
* `admitted_resolves` (`BeamcProofs.Sim.BeamToSsa.LiftBifSearch.rowFound`): every F0 builtin, of
  any module, resolves BIF first, by one kernel evaluation of the binary search over `BIF_ROWS`.
* `hexp_of_compileSpec`: with the atom tables aligned (P2's `atomsEq_of_compileSpec`, the
  orchestration's fail-closed `CompileSpec.atoms` and `lower_rt` keeping the table) and the
  runtime's BIF table (`OtpBifTable`, TCB row `R-RT-BIFTABLE`), `programExt_exports_builtin_of_shadowed`.
-/
import BeamcProofs.Top.MachSimNarrow
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Sim.BeamToSsa.LiftBifSearch

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.General

open BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (Row Shadowed OtpBifTableN ShadowedN ApplyNameN NamesAt)
open BeamcProofs.Top

/-- A certified build does not optimize: the optimized program is the lifted one. -/
theorem optimized_eq_core {mode : Std.U64} {w : witness.ProgramWitness} {p q : ssa.SsaProgram}
    (h : OptimizeStep mode w p q) (cert : certified mode = true) : q = p := by
  unfold OptimizeStep at h
  rw [if_pos cert] at h
  exact h.2

/-- **The lowered program exports no shadowed row** (a certified run). -/
theorem noShadow_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true) :
    ∀ q ∈ (lowOf st).exports.val,
      ¬ Sim.BeamToSsa.LiftVisibleExports.ShadowedAt mode (alloc.vec.Vec.deref (lowOf st).atom_table) q := by
  have hq : st.optimized = st.core := optimized_eq_core compiled.optimized cert
  obtain ⟨plan, -, -, -, hatoms, -, ⟨rows, -, hvis⟩, -⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables compiled.lifted
  have filt := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.visible_exports_filter hvis
  intro q hmem
  have hmem' : q ∈ st.core.exports.val := by
    have e : (lowOf st).exports = st.core.exports := by
      show st.optimized.exports = _; rw [hq]
    rw [← e]; exact hmem
  rw [filt] at hmem'
  have hn := (List.mem_filter.mp hmem').2
  have names : alloc.vec.Vec.deref (lowOf st).atom_table =
      alloc.vec.Vec.deref plan.ctx.atoms.names := by
    show alloc.vec.Vec.deref st.optimized.atom_table = _
    rw [hq, hatoms]
  rw [names]
  simpa using hn

/-- `deref` of a string literal is the literal's `Str`. -/
private theorem deref_erlang :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "erlang" = .ok (toStr "erlang") := by
  have l1 : (toStr "erlang").val = beamc_core.utf8Bytes "erlang" := by
    first | rfl | decide +kernel
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  rw [dif_pos (by rw [← l1]; exact (toStr "erlang").property)]
  congr 1
  apply Slice.ext
  rw [Slice.from_val]
  exact l1.symm



/-- **`erlang:get_module_info/1,2` are shadowed**: they resolve BIF first. -/
theorem shadowed_getModuleInfo {mode : Std.U64} {names : Slice String} {r : Row}
    (hm : names.val[r.1.val]? = some "erlang") (hf : names.val[r.2.1.val]? = some "get_module_info")
    (hn : r.2.2.1.val = 1 ∨ r.2.2.1.val = 2) :
    Sim.BeamToSsa.LiftVisibleExports.ShadowedAt mode names r := by
  refine ⟨_, _, _, _, hm, hf, deref_erlang,
    BeamcProofs.Sim.BeamToSsa.LiftBifSearch.deref_ok "get_module_info" (by decide +kernel), ?_⟩
  rcases hn with h | h
  · have e : r.2.2.1 = 1#u32 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rw [e]
    exact BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
      (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))
  · have e : r.2.2.1 = 2#u32 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rw [e]
    exact BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
      (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))

/-- `getD` of a non-empty name gives the entry. -/
private theorem getElem?_of_getD {xs : List String} {n : Nat} {s : String}
    (h : xs.getD n "" = s) (ne : s ≠ "") : xs[n]? = some s := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : xs[n]? with
  | none => rw [e] at h; exact absurd h.symm ne
  | some t => rw [e] at h; rw [← h]; rfl

/-- One F0 builtin `sm:s/n` (not `erlang:apply`, resolving BIF first as `ua`) is `.builtin` in
the lowered program's full-form translation: the program does not export it (`noShadow`) and the
runtime's BIF table registers it (`table`). Any module (R2c). -/
private theorem builtin_of_resolves {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    {link : Frontend.Linkage} {code : FullSsa.Program}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt (lowOf st) (linkExternal link) funIndex =
      some code)
    (table : OtpBifTableN link (alloc.vec.Vec.deref (lowOf st).atom_table).val)
    {m f n : Nat} {sm s : String} {dm ds : Str} {ua : U32}
    (nm : (alloc.vec.Vec.deref (lowOf st).atom_table).val[m]? = some sm)
    (nf : (alloc.vec.Vec.deref (lowOf st).atom_table).val[f]? = some s)
    (hm : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = .ok dm)
    (hs : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = .ok ds) (hua : ua.val = n)
    (hres : BeamcCore.Lift.ssa.bifs.resolves_to_bif dm ds ua = .ok true)
    (notApply : ¬ (sm = "erlang" ∧ s = "apply")) :
    code.exports m f n = .builtin := by
  have hnone := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.exportId_none_of_shadowed (m := m)
    (n := f) (a := n) (noShadow_of_compileSpec compiled cert) (fun q h1 h2 h3 => by
      have e : q.2.2.1 = ua := UScalar.eq_of_val_eq (by rw [h3, hua])
      refine ⟨_, _, _, _, ?_, ?_, hm, hs, ?_⟩
      · rw [h1]; exact nm
      · rw [h2]; exact nf
      · rw [e]; exact BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves hres)
  rw [BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.programExt_exports_of_none built hnone]
  apply linkExternal_builtin
  refine table m f n ⟨_, _, ua, ⟨_, _, hua, nm, nf, hm, hs⟩,
    BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves hres⟩ ?_
  rintro ⟨hm', ha, -⟩
  rw [nm] at hm'
  rw [nf] at ha
  exact notApply ⟨Option.some.inj hm', Option.some.inj ha⟩

/-- **Every admitted builtin resolves BIF first** (A0), whatever its module (R2c): one kernel
evaluation of `LiftBifSearch.rowFound` over `f0Builtins` (the binary search over `BIF_ROWS`,
`BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search`). Adding a builtin, of any module,
adds nothing here. -/
theorem admitted_resolves : ∀ t ∈ f0Builtins, t.1 ≠ "" ∧ t.2.1 ≠ "" ∧
    ¬ (t.1 = "erlang" ∧ t.2.1 = "apply") ∧
    ∃ (dm ds : Str) (ua : U32), alloc.string.String.Insts.CoreOpsDerefDerefStr.deref t.1 = .ok dm ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref t.2.1 = .ok ds ∧
      ua.val = t.2.2 ∧
      BeamcCore.Lift.ssa.bifs.resolves_to_bif dm ds ua = .ok true := by
  have all : f0Builtins.all BeamcProofs.Sim.BeamToSsa.LiftBifSearch.rowFound = true := by
    decide +kernel
  intro t mem
  exact BeamcProofs.Sim.BeamToSsa.LiftBifSearch.rowFound_spec (List.all_eq_true.mp all t mem)

private theorem deref_apply :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "apply" = .ok (toStr "apply") := by
  have l1 : (toStr "apply").val = beamc_core.utf8Bytes "apply" := by
    first | rfl | decide +kernel
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  rw [dif_pos (by rw [← l1]; exact (toStr "apply").property)]
  congr 1
  apply Slice.ext
  rw [Slice.from_val]
  exact l1.symm

/-- **No F0 builtin is `erlang:apply/2,3` to a runtime reading a Mach program's names**
(`F0ApplyFree`): every F0 builtin's function name is not `apply` (`admitted_resolves`). -/
theorem f0ApplyFree_of_table {W : Type} {prog : Sim.MachEv.Prog} {table : List String}
    (atomName : ∀ n, prog.atomName n = table.getD n "") {runtime : Runtime W}
    (names : runtime.atomNames = table) :
    Sim.F0.F0ApplyFree runtime prog := by
  intro m f n hb
  unfold F0Builtin at hb
  rw [atomName, atomName] at hb
  obtain ⟨-, -, hnapply, -⟩ := admitted_resolves _ hb
  apply Runtime.isApply_false_of_names names
  rintro ⟨hm, ha, -⟩
  apply hnapply
  simp [List.getD_eq_getElem?_getD, hm, ha]

/-- **The runtime's `erlang:apply/2,3` names are a Mach program's** (`ApplyNamesAgree`) when
the runtime reads the table the program's names are drawn from. -/
theorem applyNamesAgree_of_table {W : Type} {prog : Sim.MachEv.Prog} {table : List String}
    (atomName : ∀ n, prog.atomName n = table.getD n "") {runtime : Runtime W}
    (names : runtime.atomNames = table) :
    Sim.F0.ApplyNamesAgree runtime prog := by
  intro m f n h
  unfold Runtime.isApply at h
  rw [names] at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨hm, hf⟩, hn⟩ := h
  rw [atomName, atomName]
  simp only [List.getD_eq_getElem?_getD, hm, hf, Option.getD_some]
  exact ⟨trivial, trivial, hn⟩

/-- `f0ApplyFree_of_table` at an instance of a certified run (`InstVals.atomName`). -/
theorem f0ApplyFree_of_names {W : Type} {target : Target} {st : Stages} {i : MachEvInst}
    (inst : InstVals target st i) {runtime : Runtime W}
    (names : runtime.atomNames = st.mach.atom_table.val) :
    Sim.F0.F0ApplyFree runtime i.prog :=
  f0ApplyFree_of_table inst.atomName names

/-- A certified run's lowered program has the lifted program's atom table (no optimizer;
`lower_rt` keeps the tables). -/
theorem lowOf_atoms_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true) :
    (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.core.atom_table.val := by
  have hq : st.optimized = st.core := optimized_eq_core compiled.optimized cert
  simp [alloc.vec.Vec.deref, lowOf, loweredProgram, hq]

/-- **No export of a certified run's lowered program is `erlang:apply/2,3` to a runtime reading
its names** (`ExportsApplyFree`): `erlang:apply/2,3` are OTP BIFs (`LiftBifSearch.resolves_of_search`), so the lifter's `visible_exports` drops such a row (`noShadow_of_compileSpec`) and
the lowered program's export table falls through to `linkExternal`, never a function. -/
theorem exportsApplyFree_of_compileSpec {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {W : Type} {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    {link : Frontend.Linkage} {code : FullSsa.Program}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt (lowOf st) (linkExternal link) funIndex =
      some code)
    {runtime : Runtime W} (names : runtime.atomNames = (alloc.vec.Vec.deref (lowOf st).atom_table).val) :
    Sim.F0.ExportsApplyFree runtime code := by
  intro m f n pc exported
  cases h : runtime.isApply m f n with
  | false => rfl
  | true =>
    exfalso
    unfold Runtime.isApply at h
    rw [names] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨nm, nf⟩, arity⟩ := h
    have hnone := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.exportId_none_of_shadowed (m := m)
      (n := f) (a := n) (noShadow_of_compileSpec compiled cert) (fun q h1 h2 h3 => by
        refine ⟨_, _, _, _, ?_, ?_, deref_erlang, deref_apply, ?_⟩
        · rw [h1]; exact nm
        · rw [h2]; exact nf
        · rcases arity with two | three
          · have e : q.2.2.1 = 2#u32 := UScalar.eq_of_val_eq (by rw [h3, two]; rfl)
            rw [e]; exact BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
              (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel))
          · have e : q.2.2.1 = 3#u32 := UScalar.eq_of_val_eq (by rw [h3, three]; rfl)
            rw [e]; exact BeamcProofs.Sim.BeamToSsa.LiftExportShadowed.export_shadowed_mode_of_resolves
              (BeamcProofs.Sim.BeamToSsa.LiftBifSearch.resolves_of_search (by decide +kernel)))
    rw [BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.programExt_exports_of_none built hnone] at exported
    unfold linkExternal at exported
    split at exported <;> cases exported

/-- **`hexp` for a certified run**: the F0 builtins are `.builtin` in the lowered program's
full-form translation linked against the runtime (`linkExternal`). `atomsEq` is P2's
`atomsEq_of_compileSpec` (the selected program's atom table is the optimized program's);
`table` is the TCB row `R-RT-BIFTABLE` (`OtpBifTableN`, Nat indices). -/
theorem hexp_of_compileSpec {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (atomsEq : st.mach.atom_table.val = st.optimized.atom_table.val)
    {link : Frontend.Linkage} {code : FullSsa.Program}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt (lowOf st) (linkExternal link) funIndex =
      some code)
    (table : OtpBifTableN link (alloc.vec.Vec.deref (lowOf st).atom_table).val)
    {i : MachEvInst} (inst : InstVals target st i) :
    ∀ m f n, F0Builtin (i.prog.atomName m) (i.prog.atomName f) n → code.exports m f n = .builtin := by
  intro m f n hb
  have names : (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.mach.atom_table.val := by
    have e : (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.optimized.atom_table.val := by
      simp [alloc.vec.Vec.deref, lowOf, loweredProgram]
    rw [e, atomsEq]
  have hb' := hb
  unfold F0Builtin at hb'
  rw [inst.atomName, inst.atomName] at hb'
  obtain ⟨hnem, hne, hnapply, dm, ds, ua, hdm, hs, hua, hres⟩ := admitted_resolves _ hb'
  simp only at hnem hne hnapply hdm hs hua
  have nm : (alloc.vec.Vec.deref (lowOf st).atom_table).val[m]? =
      some (st.mach.atom_table.val.getD m "") := by
    rw [names]; exact getElem?_of_getD rfl hnem
  have nf : (alloc.vec.Vec.deref (lowOf st).atom_table).val[f]? =
      some (st.mach.atom_table.val.getD f "") := by
    rw [names]; exact getElem?_of_getD rfl hne
  exact builtin_of_resolves compiled cert built table nm nf hdm hs hua hres hnapply

end BeamcProofs.Top.General
