import BeamcProofs.Opt.Extracted.SroaCallRows
import BeamcProofs.Opt.Extracted.SroaCallPairs
import BeamcProofs.Opt.Extracted.ProgramReplace
import BeamcProofs.Opt.FullPassSound.Gvn.LoweringSubstitution
/-
  The caller of one call edit lowers.

  The edited caller has the caller's rows, value types with fresh `Term`
  results appended, and instructions and terminators with uses substituted
  by a table that keeps value types. Each retained instruction lowered in
  the caller, so it lowers in the edited caller under a covering link, and
  substituting its uses keeps it lowering (`lower_instruction_substitution`);
  the redirected call lowers by assumption (`CallEdit.updated_lowering`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (read_row open_row written_row Values Blocks Functions Instructions)
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

/-- The value types of the edited caller. -/
abbrev CallEdit.types (edit : CallEdit before after gi fi wid arity tuple) : ssa.ValId → Option ssa.ValType :=
  fun id => edit.current.val_types.val[id.val]?

theorem CallEdit.updated_types (edit : CallEdit before after gi fi wid arity tuple) :
    edit.updated.val_types = edit.current.val_types := by
  rw [edit.updated_shape]

/-- **The resolved table keeps value types.** -/
theorem CallEdit.aliases_typed (edit : CallEdit before after gi fi wid arity tuple)
    (typed : TableRespects edit.types edit.substAfter) {old new : ssa.ValId}
    (resolved : opt.ir.r old edit.aliases = ok new) :
    edit.updated.val_types.val[old.val]? = edit.updated.val_types.val[new.val]? := by
  obtain ⟨resolution, _⟩ := RewriteSubst.apply_subst_rows edit.substitute
  have consistent : RewriteSubst.Consistent edit.types edit.aliases :=
    RewriteSubst.resolve_consistent edit.types (fun id rep at_ => typed id rep at_) resolution
  rw [RewriteSubst.lookup] at resolved
  have newIs := Result.ok_injective resolved
  rw [edit.updated_types]
  cases found : edit.aliases.val[old.val]? with
  | none => rw [found] at newIs; simp at newIs; rw [newIs]
  | some rep =>
    rw [found] at newIs
    simp only [Option.getD_some] at newIs
    subst newIs
    exact consistent old rep found

/-- The edited caller has the caller's shape, with fresh `Term` results. -/
theorem CallEdit.updated_shape_of (edit : CallEdit before after gi fi wid arity tuple)
    (length : edit.updated.blocks.val.length = edit.caller.blocks.val.length)
    (params : ∀ (j : Nat) row, edit.updated.blocks.val[j]? = some row →
      ∃ original, edit.caller.blocks.val[j]? = some original ∧ row.params = original.params) :
    SameShape edit.caller edit.updated := by
  obtain ⟨_, types, _⟩ := edit.current_shape
  refine ⟨fun id => ?_, by rw [edit.updated_shape], fun j => ?_⟩
  · rw [edit.updated_types, types, List.getElem?_append]
    split
    · exact .inl rfl
    · rename_i beyond
      have none_ : edit.caller.val_types.val[id]? = none := List.getElem?_eq_none (by omega)
      rw [none_, List.getElem?_replicate]
      split
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl rfl
  · cases hu : edit.updated.blocks.val[j]? with
    | none =>
      have outside := List.getElem?_eq_none_iff.mp hu
      rw [length] at outside
      rw [List.getElem?_eq_none outside]
    | some row =>
      obtain ⟨original, originalAt, same⟩ := params j row hu
      rw [originalAt]
      simp [same]

/-- **The edited caller lowers** wherever the caller lowered, under a link
covering the caller's, given that the redirected call lowers. -/
theorem CallEdit.updated_lowering (edit : CallEdit before after gi fi wid arity tuple)
    {link next : Link} {base0 : Nat} {code : Array Block}
    (callerLowered : function edit.caller base0 (fun _ => none) link = some code)
    (cover : LinkCovers link next)
    (start : TableRespects edit.types edit.substBefore)
    (erased : ∀ dst index value,
      (∃ row ∈ edit.replaced.val, ssa.SsaInstr.TupleGet dst tuple index ∈ row.instrs.val) →
      edit.results.val[index.val]? = some value → edit.types dst = edit.types value)
    (newCall : ∀ base entry, ∃ b, instr edit.updated base entry edit.newCall next = some b)
    (base : Nat) : ∃ code', function edit.updated base (fun _ => none) next = some code' := by
  obtain ⟨length, typed, rows⟩ := edit.rows start erased
  have same := edit.updated_shape_of length (fun j row at_ => by
    obtain ⟨original, originalAt, params, _⟩ := rows j row at_
    exact ⟨original, originalAt, params⟩)
  unfold function at callerLowered ⊢
  cases hf : edit.caller.blocks.val.head? with
  | none => simp [hf] at callerLowered
  | some ef =>
    have hf' := hf
    rw [List.head?_eq_getElem?] at hf'
    obtain ⟨eg, egAt⟩ : ∃ eg, edit.updated.blocks.val[0]? = some eg := by
      have inside := (List.getElem?_eq_some_iff.mp hf').1
      rw [← length] at inside
      exact ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨original0, original0At, params0, _⟩ := rows 0 eg egAt
    rw [hf'] at original0At
    cases Option.some.inj original0At
    have hg : edit.updated.blocks.val.head? = some eg := by rw [List.head?_eq_getElem?]; exact egAt
    simp only [hf, Option.bind_eq_bind, Option.bind_some] at callerLowered
    simp only [hg, Option.bind_eq_bind, Option.bind_some, params0]
    cases hblocks : edit.caller.blocks.val.mapM
        (fun b => CoreToFullSsa.block edit.caller base0 ef.params.val (fun _ => none) b link) with
    | none => simp [hblocks] at callerLowered
    | some blocks =>
      obtain ⟨blocks', run⟩ := mapM_some_of_forall
        (f := fun b => CoreToFullSsa.block edit.updated base ef.params.val (fun _ => none) b next)
        (xs := edit.updated.blocks.val) (by
          intro rg member
          obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
          obtain ⟨rf, atF, _, termSubst, instrSubst⟩ := rows j rg atJ
          obtain ⟨built, builtAt⟩ := mapM_mem_some hblocks (List.mem_of_getElem? atF)
          unfold CoreToFullSsa.block at builtAt ⊢
          cases hbody : rf.instrs.val.mapM (fun i => instr edit.caller base0 ef.params.val i link) with
          | none => simp [hbody] at builtAt
          | some body =>
            cases hlast : term edit.caller base0 ef.params.val (fun _ => none) rf.term link with
            | none => simp [hbody, hlast] at builtAt
            | some last =>
              obtain ⟨body', run'⟩ := mapM_some_of_forall
                (f := fun i => instr edit.updated base ef.params.val i next) (xs := rg.instrs.val) (by
                  intro x' member'
                  obtain ⟨x, subst, origin⟩ := instrSubst x' member'
                  obtain ⟨b, lowered⟩ : ∃ b, instr edit.updated base ef.params.val x next = some b := by
                    rcases origin with old | new
                    · obtain ⟨b0, b0At⟩ := mapM_mem_some hbody old
                      obtain ⟨b1, b1At⟩ := same.instr_some (base' := base) b0At
                      exact instr_covers cover b1At
                    · subst new
                      exact newCall base ef.params.val
                  have rewritten := BeamcProofs.Opt.FullPassSound.Gvn.lower_instruction_substitution
                    (f := edit.updated) (base := base)
                    (entry := ef.params.val) (link := next) subst (fun changed => edit.aliases_typed typed changed)
                  rw [lowered] at rewritten
                  exact ⟨_, rewritten⟩)
              obtain ⟨last1, last1At⟩ := same.term_some (base' := base) hlast
              obtain ⟨last2, last2At⟩ := term_covers cover last1At
              have rewrittenTerm := BeamcProofs.Opt.FullPassSound.Gvn.lower_terminator_substitution
                (f := edit.updated) (base := base)
                (entry := ef.params.val) (localEntry := fun _ => none) (link := next) termSubst
              rw [last2At] at rewrittenTerm
              cases hnew : term edit.updated base ef.params.val (fun _ => none) rg.term next with
              | none => rw [hnew] at rewrittenTerm; cases rewrittenTerm
              | some last' => exact ⟨body' ++ [Block.control last'], by simp [run']⟩)
      exact ⟨blocks'.flatten.toArray, by simp [run]⟩

theorem CallEdit.updated_header (edit : CallEdit before after gi fi wid arity tuple) :
    SameCallee (edit.caller, 0) (edit.updated, 0) ∧ edit.updated.id = edit.caller.id := by
  have shape := edit.updated_shape
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only) <;> rw [shape]

theorem CallEdit.after_program (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram) :
    CoreToFullSsa.replaced { p0 with functions := before } gi edit.updated = { p0 with functions := after } := by
  simp only [CoreToFullSsa.replaced]
  congr 1
  apply alloc.vec.Vec.ext
  rw [alloc.vec.Vec.set_val_eq, edit.after_set]

/-- **The program after a call edit lowers**, given that the redirected
call lowers in it and the dropped projections have the type of their
results. -/
theorem CallEdit.program_lowering (edit : CallEdit before after gi fi wid arity tuple) {p0 : ssa.SsaProgram}
    {external : Exports} {source : Program}
    (lowered : program (funIndex := none) { p0 with functions := before } external = some source)
    (start : TableRespects edit.types edit.substBefore)
    (erased : ∀ dst index value,
      (∃ row ∈ edit.replaced.val, ssa.SsaInstr.TupleGet dst tuple index ∈ row.instrs.val) →
      edit.results.val[index.val]? = some value → edit.types dst = edit.types value)
    (newCall : ∀ base entry, ∃ b, instr edit.updated base entry edit.newCall
      (programLink (funIndex := none) { p0 with functions := after }) = some b) :
    ∃ target, program (funIndex := none) { p0 with functions := after } external = some target := by
  obtain ⟨header, ident⟩ := edit.updated_header
  have pAt : ({ p0 with functions := before } : ssa.SsaProgram).functions.val[gi.val]? = some edit.caller :=
    edit.callerAt
  have captures : ∀ idx,
      (captureCounts (CoreToFullSsa.replaced { p0 with functions := before } gi edit.updated)).lookup idx =
      (captureCounts { p0 with functions := before }).lookup idx :=
    captureCounts_set_lookup_eq (after := edit.updated) pAt rfl (fun idx =>
      congrArg (fun l => List.lookup idx l) edit.make_fun_pairs)
  have funs := replace_closure_signatures pAt header ident captures
  have cover := replace_link_covers pAt header ident funs
  obtain ⟨base0, code, callerLowered⟩ := program_function_some lowered (List.mem_of_getElem? pAt)
  have replacedLowers := program_replace pAt header ident funs (fun base => by
      rw [edit.after_program] at cover ⊢
      exact edit.updated_lowering callerLowered cover start erased newCall base) lowered
  rw [edit.after_program] at replacedLowers
  exact replacedLowers

end BeamcProofs.Opt.Extracted.Sroa
