/-
# The F0 builtins resolve to the runtime's builtin in a certified run (`hexp`; owner P1)

`ProgChecked.hexp` (the `tail_mfa` rows' builtins): every F0 builtin `m:f/n`
(`erlang:get_module_info/1,2`) is `.builtin` in the full-form translation of the lowered program
linked against the runtime's builtins (`linkExternal`). From the certified run:

* `noShadow_of_compileSpec`: the lowered program exports no shadowed row. The lifter installs
  `visible_exports` (`lift_program_tables`, `visible_exports_filter`); a certified build does not
  optimize (`OptimizeStep`: the optimized program is the lifted one) and `lower_rt` keeps the
  program's tables (`loweredProgram` replaces the functions only).
* `shadowed_getModuleInfo`: `erlang:get_module_info/1,2` resolve BIF first.
* `hexp_of_compileSpec`: with the atom tables aligned (P2's `atomsEq_of_compileSpec`, the
  orchestration's fail-closed `CompileSpec.atoms` and `lower_rt` keeping the table) and the
  runtime's BIF table (`OtpBifTable`, TCB row `R-RT-BIFTABLE`), `programExt_exports_builtin_of_shadowed`.
-/
import BeamcProofs.Top.MachSimNarrow
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Sim.BeamToSsa.LiftGetModuleInfoBif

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
      ¬ Shadowed (alloc.vec.Vec.deref (lowOf st).atom_table) q := by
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

private theorem deref_gmi :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "get_module_info" = .ok (toStr "get_module_info") := by
  have l1 : (toStr "get_module_info").val = beamc_core.utf8Bytes "get_module_info" := by
    first | rfl | decide +kernel
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  rw [dif_pos (by rw [← l1]; exact (toStr "get_module_info").property)]
  congr 1
  apply Slice.ext
  rw [Slice.from_val]
  exact l1.symm

/-- **`erlang:get_module_info/1,2` are shadowed**: they resolve BIF first. -/
theorem shadowed_getModuleInfo {names : Slice String} {r : Row}
    (hm : names.val[r.1.val]? = some "erlang") (hf : names.val[r.2.1.val]? = some "get_module_info")
    (hn : r.2.2.1.val = 1 ∨ r.2.2.1.val = 2) : Shadowed names r := by
  refine ⟨_, _, _, _, hm, hf, deref_erlang, deref_gmi, ?_⟩
  rcases hn with h | h
  · have e : r.2.2.1 = 1#u32 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rw [e]
    exact BeamcProofs.Sim.BeamToSsa.LiftGetModuleInfoBif.get_module_info1_resolves
  · have e : r.2.2.1 = 2#u32 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    rw [e]
    exact BeamcProofs.Sim.BeamToSsa.LiftGetModuleInfoBif.get_module_info2_resolves

/-- `getD` of a non-empty name gives the entry. -/
private theorem getElem?_of_getD {xs : List String} {n : Nat} {s : String}
    (h : xs.getD n "" = s) (ne : s ≠ "") : xs[n]? = some s := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : xs[n]? with
  | none => rw [e] at h; exact absurd h.symm ne
  | some t => rw [e] at h; rw [← h]; rfl

/-- **`hexp` for a certified run**: the F0 builtins are `.builtin` in the lowered program's
full-form translation linked against the runtime (`linkExternal`). `atomsEq` is P2's
`atomsEq_of_compileSpec` (the selected program's atom table is the optimized program's);
`table` is the TCB row `R-RT-BIFTABLE` (`OtpBifTableN`, Nat indices). -/
theorem hexp_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    (atomsEq : st.mach.atom_table.val = st.optimized.atom_table.val)
    {link : Frontend.Linkage} {code : FullSsa.Program}
    (built : BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt (lowOf st) (linkExternal link) =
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
  simp only [f0Builtins, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb'
  have parts : st.mach.atom_table.val.getD m "" = "erlang" ∧
      st.mach.atom_table.val.getD f "" = "get_module_info" ∧ (n = 1 ∨ n = 2) := by
    rcases hb' with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact ⟨a, b, .inl c⟩
    · exact ⟨a, b, .inr c⟩
  obtain ⟨hm, hf, hn⟩ := parts
  have hm' := getElem?_of_getD hm (by decide)
  have hf' := getElem?_of_getD hf (by decide)
  have nm : (alloc.vec.Vec.deref (lowOf st).atom_table).val[m]? = some "erlang" := by
    rw [names]; exact hm'
  have nf : (alloc.vec.Vec.deref (lowOf st).atom_table).val[f]? = some "get_module_info" := by
    rw [names]; exact hf'
  have hnone := BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.exportId_none_of_shadowed (m := m)
    (n := f) (a := n) (noShadow_of_compileSpec compiled cert) (fun q h1 h2 h3 =>
      shadowed_getModuleInfo (by rw [h1]; exact nm) (by rw [h2]; exact nf) (by rw [h3]; exact hn))
  rw [BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.programExt_exports_of_none built hnone]
  apply linkExternal_builtin
  refine table m f n ?_ ?_
  · rcases hn with rfl | rfl
    · exact ⟨_, _, 1#u32, ⟨_, _, rfl, nm, nf, deref_erlang, deref_gmi⟩,
        BeamcProofs.Sim.BeamToSsa.LiftGetModuleInfoBif.get_module_info1_resolves⟩
    · exact ⟨_, _, 2#u32, ⟨_, _, rfl, nm, nf, deref_erlang, deref_gmi⟩,
        BeamcProofs.Sim.BeamToSsa.LiftGetModuleInfoBif.get_module_info2_resolves⟩
  · rintro ⟨-, ha, -⟩
    rw [nf] at ha
    exact absurd (Option.some.inj ha) (by decide)

end BeamcProofs.Top.General
