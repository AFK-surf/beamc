import BeamcProofs.Top.LiftFunIndex
import BeamcProofs.Opt.Extracted.CoreToFullSsaMakeFun
import BeamcProofs.Frontend.DecodeToFullBeam

/-! # `MAKE-FUN-LINK`: the lifted `MakeFun` row builds the source's closure

The source's `make_fun3` (171) builds `FunRef.local modAtom fe.index (fe.arity - fe.num_free)` for
the FunT entry `fe` (`Frontend.DecodeInstructions`). The lifter appends `MakeFun d callee vs`, where
`callee` is the function `label_func` names for `fe.label` (`FnLift.local_callee`). With the FunT
index table `funIndexOf plan` supplied at the top level (`FUNINDEX-TOP`), the reference translation
of that row builds the same closure (`makeFun_linked`): the key is `fe.index`
(`LiftFunIndex.funIndex_local_callee`), the index names `callee` alone in its module (FunT indices
are distinct, `TablesInBounds.funIdsUnique`), and the arity is the FunT's. -/

namespace BeamcProofs.Top.LiftMakeFunLink

open Aeneas Aeneas.Std Result
open BeamcCore.Lift
open BeamcProofs.Opt.Extracted
open BeamcProofs.Top.LiftFunIndex (funIndexOf funIndex_local_callee)

/-- The first module of the plan with a given atom. -/
private theorem module_hit {plan : ssa.program.LiftPlan} {k : Nat} {m : beamc_core.beam.BeamModule}
    {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (m, mc))
    (first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val) :
    (plan.prog.modules.val.zip plan.ctx.mods.val).find?
      (fun p => p.2.mod_atom.val = mc.mod_atom.val) = some (m, mc) := by
  generalize plan.prog.modules.val.zip plan.ctx.mods.val = l at atK first
  induction l generalizing k with
  | nil => simp at atK
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atK
      subst atK
      simp [List.find?]
    | succ k =>
      have px : decide (x.2.mod_atom.val = mc.mod_atom.val) = false := by
        simpa using first 0 (by omega) x.1 x.2 (by simp)
      simp only [List.find?, px]
      exact ih (by simpa using atK) (fun j hj m' mc' hb => first (j + 1) (by omega) m' mc' (by simpa using hb))

/-- **The FunT index names one function of its module**: a function the table keys by `fe`'s index
is the function `label_func` names for `fe.label`. -/
theorem funIndexOf_unique {plan : ssa.program.LiftPlan} {k : Nat} {m : beamc_core.beam.BeamModule}
    {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (m, mc))
    (first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val)
    (indicesDistinct : (m.funs.val.map fun f => f.index.val).Nodup)
    {fe : beamc_core.beam.FunEntry} (entry : fe ∈ m.funs.val)
    {callee : Std.U32} (named : mc.label_func.val[fe.label.val]? = some callee) {id : Nat}
    (keyed : (funIndexOf plan mc.mod_atom.val id).map Prod.fst = some fe.index.val) :
    id = callee.val := by
  simp only [funIndexOf, module_hit atK first, Option.bind_eq_bind, Option.bind_some] at keyed
  generalize hit : List.find? _ m.funs.val = r at keyed
  cases r with
  | none => simp at keyed
  | some fe' =>
    simp only [Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq] at keyed
    have member := List.mem_of_find?_eq_some hit
    have test := List.find?_some hit
    simp only [decide_eq_true_eq] at test
    have feEq : fe' = fe := List.inj_on_of_nodup_map indicesDistinct member entry keyed
    subst feEq
    rw [named] at test
    simpa using test.symm

/-- **`MAKE-FUN-LINK`**: with the FunT index table `funIndexOf plan`, the lifted `MakeFun` row of the
FunT entry `fe` (its function `callee`, a boxed entry with the FunT's arity, capturing `num_free`
values) translates to the closure the source's `make_fun3` builds. -/
theorem makeFun_linked {plan : ssa.program.LiftPlan} {core : BeamcCore.Opt.ssa.SsaProgram} {k : Nat}
    {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (m, mc))
    (first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val)
    (labelsDistinct : (m.funs.val.map fun f => f.label.val).Nodup)
    (indicesDistinct : (m.funs.val.map fun f => f.index.val).Nodup)
    (labelInjective : ∀ (l l' : Nat) (id : Std.U32), id ≠ ssa.program.NONE →
      mc.label_func.val[l]? = some id → mc.label_func.val[l']? = some id → l = l')
    {fe : beamc_core.beam.FunEntry} (entry : fe ∈ m.funs.val)
    {callee : BeamcCore.Opt.ssa.FuncId} (named : mc.label_func.val[fe.label.val]? = some callee)
    (real : callee ≠ ssa.program.NONE)
    {g : BeamcCore.Opt.ssa.SsaFunction} (row : core.functions.val[callee.val]? = some g)
    (same : g.id = callee) (module : g.mod_atom.val = mc.mod_atom.val)
    (boxed : g.conv = .Boxed) (params : g.param_types.val.length = fe.arity.val)
    (freeFits : fe.num_free.val ≤ fe.arity.val)
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entryParams : List BeamcCore.Opt.ssa.ValId}
    {d : BeamcCore.Opt.ssa.ValId} {free : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (captures : free.val.length = fe.num_free.val) :
    CoreToFullSsa.instr f base entryParams (.MakeFun d callee free)
        (CoreToFullSsa.programLink core (some (funIndexOf plan))) =
      some (.prim ⟨.makeFun (.local mc.mod_atom.val fe.index.val (fe.arity.val - fe.num_free.val)),
        free.val.map (CoreToFullSsa.operand entryParams), [CoreToFullSsa.slot entryParams d], none⟩) := by
  have key : funIndexOf plan g.mod_atom.val callee.val = some (fe.index.val, fe.num_free.val) := by
    rw [module]; exact funIndex_local_callee atK first labelsDistinct labelInjective entry named real
  have lowered := CoreToFullSsa.instr_makeFun_funIndex (f := f) (base := base) (entry := entryParams)
    (d := d) (free := free) row same key
    (fun g' _ sameMod hit => by
      rw [module] at sameMod hit
      exact funIndexOf_unique atK first indicesDistinct entry named hit)
    boxed (by omega) captures
  rw [lowered, params, module]

/-- **`CALL-RESOLVES`, closure half: the FunT entry has its closure entry on the target.** With
`funIndexOf plan`, the closure table of the reference translation has, at the FunT entry `fe`'s module
and index, the entry of `fe`'s function, with the source's signature `(arity - num_free, num_free)`
(`Frontend.DecodeToFullBeam` `localFunEntries`). The same premises as `makeFun_linked`. -/
theorem closureEntry_linked {plan : ssa.program.LiftPlan} {core : BeamcCore.Opt.ssa.SsaProgram} {k : Nat}
    {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (m, mc))
    (first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val)
    (labelsDistinct : (m.funs.val.map fun f => f.label.val).Nodup)
    (indicesDistinct : (m.funs.val.map fun f => f.index.val).Nodup)
    (labelInjective : ∀ (l l' : Nat) (id : Std.U32), id ≠ ssa.program.NONE →
      mc.label_func.val[l]? = some id → mc.label_func.val[l']? = some id → l = l')
    {fe : beamc_core.beam.FunEntry} (entry : fe ∈ m.funs.val)
    {callee : BeamcCore.Opt.ssa.FuncId} (named : mc.label_func.val[fe.label.val]? = some callee)
    (real : callee ≠ ssa.program.NONE)
    {g : BeamcCore.Opt.ssa.SsaFunction} (row : core.functions.val[callee.val]? = some g)
    (same : g.id = callee) (module : g.mod_atom.val = mc.mod_atom.val)
    (boxed : g.conv = .Boxed) (params : g.param_types.val.length = fe.arity.val)
    (freeFits : fe.num_free.val ≤ fe.arity.val) :
    ∃ e, (CoreToFullSsa.programLink core (some (funIndexOf plan))).funs mc.mod_atom.val fe.index.val = some e ∧
      e.signature = ⟨fe.arity.val - fe.num_free.val, fe.num_free.val⟩ := by
  have key : funIndexOf plan g.mod_atom.val callee.val = some (fe.index.val, fe.num_free.val) := by
    rw [module]; exact funIndex_local_callee atK first labelsDistinct labelInjective entry named real
  obtain ⟨pc, _, funsAt⟩ := CoreToFullSsa.funs_funIndex row same key
    (fun g' _ sameMod hit => by
      rw [module] at sameMod hit
      exact funIndexOf_unique atK first indicesDistinct entry named hit)
    boxed (by omega)
  rw [module, params] at funsAt
  exact ⟨_, funsAt, rfl⟩

/-- **`CALL-RESOLVES`, closure half: the closure tables agree** (the `signatures` input of
`LiftB0Resolve.resolution_transfer`). Every entry of the projected module's closure table has an entry
with the same signature in the reference translation's, given the per-entry facts of
`closureEntry_linked` for every FunT entry (`functions`) and that the module's atom is `mc`'s
(`modAtom`). The FunT's distinct indices and `num_free ≤ arity` of every entry are not inputs: the
projection only accepts a module whose tables pass `tablesAccepted` (`Frontend.projection_tables`).
Every lambda the FunT lists has an entry, made or not (`closureEntries`). -/
theorem signatures_linked {plan : ssa.program.LiftPlan} {core : BeamcCore.Opt.ssa.SsaProgram} {k : Nat}
    {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (m, mc))
    (first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val)
    (labelsDistinct : (m.funs.val.map fun f => f.label.val).Nodup)
    (labelInjective : ∀ (l l' : Nat) (id : Std.U32), id ≠ ssa.program.NONE →
      mc.label_func.val[l]? = some id → mc.label_func.val[l']? = some id → l = l')
    (functions : ∀ fe ∈ m.funs.val, ∃ (callee : BeamcCore.Opt.ssa.FuncId) (g : BeamcCore.Opt.ssa.SsaFunction),
      mc.label_func.val[fe.label.val]? = some callee ∧ callee ≠ ssa.program.NONE ∧
      core.functions.val[callee.val]? = some g ∧ g.id = callee ∧ g.mod_atom.val = mc.mod_atom.val ∧
      g.conv = .Boxed ∧ g.param_types.val.length = fe.arity.val)
    {link : BeamcProofs.Frontend.Linkage} {ls : List (Option BeamcProofs.Spec.FullVal)}
    {program : BeamcProofs.Spec.FullBeam.Program}
    (projected : BeamcProofs.Frontend.projectModule link m ls = some program)
    (modAtom : BeamcProofs.Frontend.atomId link m 0 = some mc.mod_atom.val) :
    ∀ a index e, program.funs a index = some e →
      ∃ e', (CoreToFullSsa.programLink core (some (funIndexOf plan))).funs a index = some e' ∧
        e'.signature = e.signature := by
  intro a index e found
  have tables := BeamcProofs.Frontend.projection_tables projected
  obtain ⟨atom, fe, entry, rfl, sig⟩ := BeamcProofs.Frontend.projectModule_funs projected found
  obtain rfl : a = mc.mod_atom.val := Option.some.inj (atom.symm.trans modAtom)
  obtain ⟨callee, g, named, real, row, same, module, boxed, params⟩ := functions fe entry
  obtain ⟨e', at', sig'⟩ := closureEntry_linked atK first labelsDistinct tables.funIdsUnique labelInjective
    entry named real row same module boxed params (tables.funs fe entry).2.2
  exact ⟨e', at', sig'.trans sig.symm⟩

end BeamcProofs.Top.LiftMakeFunLink
