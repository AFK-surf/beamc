import BeamcProofs.Opt.Extracted.RemoveUnreachableRegion
import BeamcProofs.Opt.Extracted.RemoveUnreachableBridge

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.RemoveUnreachable

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa FullPassSound
open RemoveUnreachableConcrete
open TcoConcrete.TcoEnv (blockPc_zero)

variable {p q : ssa.SsaProgram} {fi : Usize}
  {f g : ssa.SsaFunction} {external : Exports} {source target : Program}
  {layout : Layout f g} {wf : RuProgramWf p fi external}
  {atFn : p.functions.val[fi.val]? = some f}
  {replace : q = {p with functions := p.functions.set fi g}}
  {before : CoreToFullSsa.program (funIndex := none) p external = some source}
  {after : CoreToFullSsa.program (funIndex := none) q external = some target}

theorem regionPc_external (env : RuEnv layout wf atFn replace before after)
    {modAtom pc : Nat} (outside : env.extPcOk modAtom pc) :
    layout.regionPc env.base env.shiftPc modAtom pc = env.shiftPc modAtom pc := by
  apply layout.regionPc_outside
  rw [CoreToFullSsa.blockPc_eq_add_zero_local,
    ← CoreToFullSsa.function_size_eq_blockPc0 env.info.funcS]
  exact outside

theorem regionPc_first (env : RuEnv layout wf atFn replace before after) :
    layout.regionPc env.base env.shiftPc env.modAtom env.base = env.base := by
  have bound := (List.getElem?_eq_some_iff.mp env.origEntryAt).1
  have graphLength := (Gvn.production_block_successors layout.graphRun).1
  have entry : Reaches layout.graph 0 := .entry (by omega)
  have atZero : (liveIndices layout.live f.blocks.val.length)[0]? = some 0 := by
    cases length : f.blocks.val.length with
    | zero => omega
    | succ n =>
      have rangeZero : List.range (n + 1) = 0 :: List.range' 1 n := by
        rw [List.range_eq_range']
        rfl
      simp [liveIndices, rangeZero, (layout.reach 0).mpr entry]
  obtain ⟨dense, mapped, zero⟩ := layout.indexed 0 0 atZero
  simpa only [blockPc_zero, zero] using
    layout.regionPc_entry env.base env.shiftPc env.origEntryAt entry mapped

theorem regionPc_linked_entry (env : RuEnv layout wf atFn replace before after)
    {modAtom old new : Nat}
    (linked : (modAtom = env.modAtom ∧ old = env.base ∧ new = env.base) ∨
      (env.extPcOk modAtom old ∧ new = env.shiftPc modAtom old)) :
    layout.regionPc env.base env.shiftPc modAtom old = new := by
  rcases linked with ⟨rfl, rfl, rfl⟩ | ⟨outside, rfl⟩
  · exact regionPc_first env
  · exact regionPc_external env outside

/-- The actual linked export table follows the retained entry or the
module offset of an untouched function. External definitions are fixed. -/
theorem relocated_exports (env : RuEnv layout wf atFn replace before after) :
    target.exports = (layout.regionPc env.base env.shiftPc).exports source.exports := by
  funext m n a
  cases index : (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a with
  | none =>
    obtain ⟨sourceEq, targetEq⟩ := env.info.exportsEqExternal m n a index
    rw [PcLayout.exports, sourceEq, targetEq]
    cases value : external m n a with
    | undefined | builtin => rfl
    | function pc =>
      have other : m ≠ env.modAtom := by
        rintro rfl
        exact wf.externalNoMod f atFn n a pc value
      change Export.function pc = Export.function (layout.regionPc env.base env.shiftPc m pc)
      rw [layout.regionPc_other_module env.base env.shiftPc other]
      simp [RuEnv.shiftPc, other]
  | some id =>
    obtain ⟨⟨notBuiltin, _⟩, undefined, toTarget, _⟩ := env.info.exportsInternal m n a id index
    cases value : source.exports m n a with
    | undefined => simpa only [PcLayout.exports, value] using undefined.mp value
    | builtin => exact (notBuiltin value).elim
    | function pc =>
      obtain ⟨destination, found, placed⟩ := toTarget pc value
      have moved := regionPc_linked_entry env (modAtom := m) (old := pc) (new := destination)
        (placed.imp (fun ⟨hm, src, tgt, _⟩ => ⟨hm, src, tgt⟩) (fun h => h))
      simp only [PcLayout.exports, value, found, moved]

/-- The linked closure table has the same signatures and relocated entries. -/
theorem relocated_funs (env : RuEnv layout wf atFn replace before after) :
    target.funs = (layout.regionPc env.base env.shiftPc).closures source.funs := by
  funext m index
  cases read : source.funs m index with
  | none =>
    cases found : target.funs m index with
    | none => simp [PcLayout.closures, read]
    | some entry =>
      obtain ⟨original, existsInSource, _, _⟩ := env.info.funsRelT m index entry found
      rw [read] at existsInSource
      cases existsInSource
  | some entry =>
    obtain ⟨output, found, signature, placed⟩ := env.info.funsRelS m index entry read
    have moved := regionPc_linked_entry env (modAtom := m) (old := entry.pc) (new := output.pc)
      (placed.imp (fun ⟨hm, src, tgt, _, _⟩ => ⟨hm, src, tgt⟩) id)
    simp only [PcLayout.closures, read, found, Option.map_some, Option.some.injEq, moved]
    cases entry
    cases output
    simp_all

end BeamcProofs.Opt.Extracted.RemoveUnreachable
