import BeamcProofs.Top.LiftB0Funs

/-! # A closure's identity is its FunT index (funs/apply item F, C3 route b)

The source's `make_fun3` names a local closure by the FunT `index` of its entry
(`Frontend.DecodeInstructions`, 171), and so does the runtime (`bif_apps.rs` `fun_item`, `index` /
`new_index`). The reference translation keys closures by `CoreToFullSsa.Link.funIndex`
(`(mod_atom, FuncId) ↦ (FunT index, num_free)`). `funIndexOf plan` is that table for a lifted program: the
module whose context has the atom, then the FunT entry whose label the module's `label_func` maps
to the function. `funIndex_local_callee` is item F: the function the lifter resolves a FunT entry
to (`FnLift.local_callee fe.label`) has that entry's index. -/

namespace BeamcProofs.Top.LiftFunIndex

open Aeneas Aeneas.Std Result
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- **The FunT row of a lifted function**, by module atom and `FuncId`: its FunT index and the
FunT's own `num_free` (the same decoded `FunEntry`, so a closure's capture count is the FunT's). -/
def funIndexOf (plan : ssa.program.LiftPlan) (modAtom id : Nat) : Option (Nat × Nat) := do
  let (m, mc) ← (plan.prog.modules.val.zip plan.ctx.mods.val).find? fun p => p.2.mod_atom.val = modAtom
  let fe ← m.funs.val.find? fun fe => (mc.label_func.val[fe.label.val]?).map (·.val) = some id
  return (fe.index.val, fe.num_free.val)

/-- `find?` returns the first element satisfying the test. -/
private theorem find?_of_first {α : Type} {p : α → Bool} :
    ∀ {l : List α} {k : Nat} {a : α}, l[k]? = some a → p a = true →
      (∀ j < k, ∀ b, l[j]? = some b → p b = false) → l.find? p = some a
  | [], _, _, h, _, _ => by simp at h
  | x :: xs, 0, a, h, pa, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.find?, pa]
  | x :: xs, k + 1, a, h, pa, before => by
    have px : p x = false := before 0 (by omega) x rfl
    simp only [List.find?, px]
    exact find?_of_first (by simpa using h) pa (fun j hj b hb => before (j + 1) (by omega) b (by simpa using hb))

/-- A `find?` hit is a member satisfying the test. -/
private theorem find?_hit {α : Type} {p : α → Bool} {l : List α} {a : α} (h : l.find? p = some a) :
    a ∈ l ∧ p a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- **Item F: the lifter's callee of a FunT entry has that entry's index.** For the `k`-th module
(the first with its atom), whose lambda labels are distinct (`TablesInBounds.funLabelsUnique`) and
whose `label_func` names each function from one label only, the function `local_callee` resolves a
FunT entry's label to is keyed by the entry's index. Every label that starts no function maps to
`NONE`, so the injectivity is off `NONE` only, and the callee is not `NONE` (`local_callee` rejects
it: `real`). -/
theorem funIndex_local_callee {plan : ssa.program.LiftPlan} {k : Nat} {m : beamc_core.beam.BeamModule}
    {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (m, mc))
    (first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val)
    (labelsDistinct : (m.funs.val.map fun f => f.label.val).Nodup)
    (labelInjective : ∀ (l l' : Nat) (id : Std.U32), id ≠ ssa.program.NONE →
      mc.label_func.val[l]? = some id → mc.label_func.val[l']? = some id → l = l')
    {fe : beamc_core.beam.FunEntry} (entry : fe ∈ m.funs.val)
    {callee : Std.U32} (named : mc.label_func.val[fe.label.val]? = some callee)
    (real : callee ≠ ssa.program.NONE) :
    funIndexOf plan mc.mod_atom.val callee.val = some (fe.index.val, fe.num_free.val) := by
  have modHit : (plan.prog.modules.val.zip plan.ctx.mods.val).find?
      (fun p => p.2.mod_atom.val = mc.mod_atom.val) = some (m, mc) :=
    find?_of_first atK (by simp) (fun j hj ⟨m', mc'⟩ hb => by
      simpa using first j hj m' mc' hb)
  simp only [funIndexOf, modHit, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff]
  obtain ⟨fe', hit⟩ : ∃ fe', m.funs.val.find?
      (fun fe => (mc.label_func.val[fe.label.val]?).map (·.val) = some callee.val) = some fe' :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨fe, entry, by simp [named]⟩)
  obtain ⟨member, test⟩ := find?_hit hit
  simp only [decide_eq_true_eq] at test
  obtain ⟨id', at', same⟩ := Option.map_eq_some_iff.mp test
  have idEq : id' = callee := UScalar.eq_of_val_eq same
  subst idEq
  have labelEq := labelInjective _ _ _ real at' named
  have feEq : fe' = fe := List.inj_on_of_nodup_map labelsDistinct member entry labelEq
  subst feEq
  first
    | exact ⟨fe', hit, rfl⟩
    | exact ⟨fe', by simpa using hit, rfl⟩
    | (simp only [Option.pure_def, Option.some.injEq]; exact ⟨fe', hit, rfl⟩)

end BeamcProofs.Top.LiftFunIndex
