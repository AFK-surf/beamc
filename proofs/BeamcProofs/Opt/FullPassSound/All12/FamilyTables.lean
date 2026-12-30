import BeamcProofs.Opt.Extracted.MergeBlocksStage
import BeamcProofs.Opt.Extracted.RemoveUnreachableDriver
/-
  The static tables of a family of function replacements.

  Each stage of the extracted family replaces one function by one with the
  same header. The export table, and the id, module and parameter types of
  every row of the function table, then stay the same. So the conditions on
  these tables are stated once, on the first program of the family, and
  carry over to every later one.
-/

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine

/-- Every export row names a function whose parameter count is the row's
arity. -/
def ExportRowsArity (p : ssa.SsaProgram) : Prop :=
  ∀ m n a id, (Extracted.CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
    ∀ g, p.functions.val[id.val]? = some g → a = g.param_types.val.length

/-- The external resolver places no function in a module of the program. -/
def ExternalOutside (p : ssa.SsaProgram) (external : Exports) : Prop :=
  ∀ g ∈ p.functions.val, ∀ n a pc, external g.mod_atom.val n a = .function pc → False

/-- The later program has the same export table, and each of its function
rows has the id, module and parameter types of the earlier row. -/
structure SameHeaders (p q : ssa.SsaProgram) : Prop where
  exports : q.exports = p.exports
  rows : ∀ (i : Nat) (g : ssa.SsaFunction), q.functions.val[i]? = some g → ∃ g', p.functions.val[i]? = some g' ∧
    g.id = g'.id ∧ g.mod_atom = g'.mod_atom ∧ g.param_types = g'.param_types

theorem SameHeaders.trans {p q r : ssa.SsaProgram} (first : SameHeaders p q) (second : SameHeaders q r) :
    SameHeaders p r := by
  refine ⟨second.exports.trans first.exports, fun i g row => ?_⟩
  obtain ⟨g', row', sameId, sameMod, sameParams⟩ := second.rows i g row
  obtain ⟨g'', row'', sameId', sameMod', sameParams'⟩ := first.rows i g' row'
  exact ⟨g'', row'', sameId.trans sameId', sameMod.trans sameMod', sameParams.trans sameParams'⟩

theorem SameHeaders.of_set {p : ssa.SsaProgram} {fi : Usize} {f f' : ssa.SsaFunction}
    (sourceAt : p.functions.val[fi.val]? = some f)
    (id : f'.id = f.id) (modAtom : f'.mod_atom = f.mod_atom)
    (params : f'.param_types = f.param_types) :
    SameHeaders p { p with functions := p.functions.set fi f' } := by
  refine ⟨rfl, fun i g row => ?_⟩
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at row
  split at row
  · rename_i here
    split at row
    · cases Option.some.inj row
      subst here
      exact ⟨f, sourceAt, id, modAtom, params⟩
    · cases row
  · exact ⟨g, row, rfl, rfl, rfl⟩

/-- Replacing a function by one with the same header keeps the headers. -/
theorem SameHeaders.set {p : ssa.SsaProgram} {fi : Usize} {f f' : ssa.SsaFunction}
    (sourceAt : p.functions.val[fi.val]? = some f) (header : f' = { f with blocks := f'.blocks }) :
    SameHeaders p { p with functions := p.functions.set fi f' } := by
  refine .of_set sourceAt ?_ ?_ ?_ <;> rw [header]

theorem SameHeaders.ids {p q : ssa.SsaProgram} (same : SameHeaders p q) (ids : Gvn.FunctionIds p) :
    Gvn.FunctionIds q := by
  intro i g row
  obtain ⟨g', row', sameId, _, _⟩ := same.rows i g row
  rw [sameId]
  exact ids i g' row'

theorem SameHeaders.exportRows {p q : ssa.SsaProgram} (same : SameHeaders p q) (rows : ExportRowsArity p) :
    ExportRowsArity q := by
  intro m n a id named g row
  obtain ⟨g', row', _, _, sameParams⟩ := same.rows id.val g row
  rw [sameParams]
  rw [Extracted.CoreToFullSsa.programLink_exportId, same.exports,
    ← Extracted.CoreToFullSsa.programLink_exportId] at named
  exact rows m n a id named g' row'

theorem SameHeaders.external {p q : ssa.SsaProgram} (same : SameHeaders p q) {external : Exports}
    (outside : ExternalOutside p external) : ExternalOutside q external := by
  intro g member n a pc found
  obtain ⟨i, inside, at_⟩ := List.mem_iff_getElem.mp member
  obtain ⟨g', row', _, sameMod, _⟩ := same.rows i g (by rw [List.getElem?_eq_getElem inside, at_])
  rw [sameMod] at found
  exact outside g' (List.mem_of_getElem? row') n a pc found

/-- The export rows that name one index carry the parameter count of the
function there. -/
theorem ExportRowsArity.at {p : ssa.SsaProgram} (rows : ExportRowsArity p) (fi : Usize) :
    ∀ m n a id, (Extracted.CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
      id.val = fi.val → ∀ g, p.functions.val[fi.val]? = some g → a = g.param_types.val.length := by
  intro m n a id named same g row
  rw [← same] at row
  exact rows m n a id named g row

theorem ExternalOutside.at {p : ssa.SsaProgram} {external : Exports} (outside : ExternalOutside p external)
    {fi : Usize} {f : ssa.SsaFunction} (row : p.functions.val[fi.val]? = some f) :
    ∀ n a pc, external f.mod_atom.val n a = .function pc → False :=
  outside f (List.mem_of_getElem? row)

/-- A resolver without function entries is outside every program. -/
theorem ExternalOutside.of_no_function_entries {p : ssa.SsaProgram} {external : Exports}
    (none_ : ∀ m n a pc, external m n a ≠ .function pc) : ExternalOutside p external :=
  fun _ _ _ _ _ found => none_ _ _ _ _ found

/-- `remove_unreachable` keeps the function header. -/
theorem remove_unreachable_header {f f' : ssa.SsaFunction} (run : opt.rewrite.remove_unreachable f = ok f') :
    f' = { f with blocks := f'.blocks } := by
  rcases Extracted.RemoveUnreachable.production_layout run with same | nonempty
  · subst same
    rfl
  · obtain ⟨layout⟩ := nonempty
    exact layout.shape

/-- The headers of the programs after `remove_unreachable` and after
`merge_blocks` are those of the program before both. -/
theorem family_headers {p₃ p₄ p₅ : ssa.SsaProgram} {ruIdx mbIdx : Usize}
    {ruIn ruOut mbIn mbOut : ssa.SsaFunction} {mbCount : U32}
    (ruRun : opt.rewrite.remove_unreachable ruIn = ok ruOut)
    (ruOriginal : p₃.functions.val[ruIdx.val]? = some ruIn)
    (ruReplace : p₄ = { p₃ with functions := p₃.functions.set ruIdx ruOut })
    (mbRun : opt.rewrite.merge_blocks mbIn = ok (mbCount, mbOut))
    (mbOriginal : p₄.functions.val[mbIdx.val]? = some mbIn)
    (mbReplace : p₅ = { p₄ with functions := p₄.functions.set mbIdx mbOut })
    (mbVerified : ssa.verify.verify_code mbIn = ok 0#u8)
    (mbFits : Gvn.instructionCount mbIn.blocks.val < 2 ^ 32) :
    SameHeaders p₃ p₄ ∧ SameHeaders p₃ p₅ := by
  have first : SameHeaders p₃ p₄ := by
    rw [ruReplace]
    exact SameHeaders.set ruOriginal (remove_unreachable_header ruRun)
  refine ⟨first, first.trans ?_⟩
  rw [mbReplace]
  exact SameHeaders.set mbOriginal (Extracted.MergeBlocksEntry.merge_blocks_header mbRun (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify mbVerified) mbFits)

end BeamcProofs.Opt.FullPassSound
