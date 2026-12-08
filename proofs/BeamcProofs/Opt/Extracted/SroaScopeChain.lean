import BeamcProofs.Opt.Extracted.SroaPosEditScope
/-
  The call edits of one application keep definitions unique and reads in
  scope.

  A caller scan edits only tuples it recorded in the caller at its start,
  each used only by in-range projections there. Every edit keeps that for
  the tuples still to come (`CallEdit.recorded`), so each edit of the scan
  finds its tuple so used, and keeps the caller's definitions unique, below
  its value count, its instruction and terminator reads in scope, and its
  rows within `u32` (`CallScan.scope_ready`). So does
  the whole chain of caller scans of a production application
  (`AppliedOne.calls_scope_ready`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions)
open SinkLayout (UniqueDefs)

/-- A function's rows and instructions are indexed within `u32`. -/
def Small (g : ssa.SsaFunction) : Prop :=
  g.blocks.val.length < 2 ^ 32 ∧ ∀ blk ∈ g.blocks.val, blk.instrs.val.length < 2 ^ 32

/-- A function's definitions are unique and below its value count, its
instruction and terminator reads are in scope at positions, and it is
indexed within `u32`. -/
def ScopeReady (g : ssa.SsaFunction) : Prop :=
  UniqueDefs g ∧ DefsBelow g ∧ PScoped g ∧ PTermScoped g ∧ Small g

/-- Every function of the table is scope-ready. -/
def AllScopeReady (fs : Functions) : Prop := ∀ g ∈ fs.val, ScopeReady g

variable {fi wid gi : Usize} {arity : U32}

/-- A recorded tuple is a value of its function. -/
theorem RecordedSite.below {g : ssa.SsaFunction} {t : ssa.ValId} (site : RecordedSite g fi arity t)
    (below : DefsBelow g) : t.val < g.val_types.val.length := by
  obtain ⟨_, ⟨b, i⟩, row, instr, atB, atI, call⟩ := site
  obtain ⟨dsts, callee, args, fail, rfl, _, one⟩ := direct_result_sound call
  exact below row (List.mem_of_getElem? atB) t
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? atI, by simp [verifierDestinations, one]⟩))

theorem CallEdit.types_grow {before after : Functions} {tuple : ssa.ValId}
    (edit : CallEdit before after gi fi wid arity tuple) :
    edit.caller.val_types.val.length ≤ edit.updated.val_types.val.length := by
  rw [edit.updated_types, edit.current_shape.2.1]
  simp

theorem CallEdit.small {before after : Functions} {tuple : ssa.ValId}
    (edit : CallEdit before after gi fi wid arity tuple) (small : Small edit.caller) : Small edit.updated := by
  obtain ⟨blocks, rows⟩ := small
  obtain ⟨length, _, _⟩ := edit.rows (values := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  refine ⟨by rw [length]; exact blocks, fun row member => ?_⟩
  obtain ⟨j, atJ⟩ := List.getElem?_of_mem member
  obtain ⟨original, originalAt, _, _, lengthEq, _⟩ := edit.row_shape atJ
  have bound := rows original (List.mem_of_getElem? originalAt)
  have filtered := List.length_filter_le (KeptBy tuple) (edit.source j original)
  rw [edit.source_length] at filtered
  omega

/-- **One call edit keeps the table scope-ready.** -/
theorem CallEdit.scope_ready {before after : Functions} {tuple : ssa.ValId}
    (edit : CallEdit before after gi fi wid arity tuple) (ready : AllScopeReady before)
    (recorded : Recorded edit.caller tuple arity) (room : Room after) : AllScopeReady after := by
  obtain ⟨unique, below, inScope, termScoped, small⟩ := ready _ (List.mem_of_getElem? edit.callerAt)
  intro g member
  rcases edit.after_member member with rfl | old
  · exact ⟨edit.unique_defs unique below room, edit.defs_below below room,
      edit.pos_scoped unique below room recorded inScope,
      edit.pos_term_scoped unique below room recorded inScope termScoped, edit.small small⟩
  · exact ready g old

/-- **A caller scan keeps the table scope-ready.** -/
theorem CallScan.scope_ready {g0 : ssa.SsaFunction} {a c : Functions} (scan : CallScan fi wid arity gi g0 a c)
    (start : a.val[gi.val]? = some g0) (ready : AllScopeReady a) (room : Room c) :
    AllScopeReady c ∧ ∃ h, c.val[gi.val]? = some h ∧ g0.val_types.val.length ≤ h.val_types.val.length ∧
      ∀ t, RecordedSite g0 fi arity t → Recorded h t arity := by
  have below0 := (ready g0 (List.mem_of_getElem? start)).2.1
  revert room
  induction scan with
  | refl => exact fun _ => ⟨ready, g0, start, le_refl _, fun _ site => site.1⟩
  | @edit b c t _ edit site ih =>
    intro room
    obtain ⟨readyB, h, atH, longer, recordedH⟩ := ih (room.of_grows edit.grows)
    rw [edit.callerAt] at atH
    cases Option.some.inj atH
    obtain ⟨unique, below, _⟩ := readyB _ (List.mem_of_getElem? edit.callerAt)
    refine ⟨edit.scope_ready readyB (recordedH t site) room, edit.updated, edit.updated_at,
      longer.trans edit.types_grow, fun t' site' => ?_⟩
    have small := site'.below below0
    exact edit.recorded unique below room (by omega) (recordedH t' site')

/-- **A chain of caller scans keeps the table scope-ready.** -/
theorem ScanChain.scope_ready {a c : Functions} (scans : ScanChain fi wid arity a c) (ready : AllScopeReady a)
    (room : Room c) : AllScopeReady c := by
  revert room
  induction scans with
  | refl => exact fun _ => ready
  | scan prior start scan other ih =>
    intro room
    have grows := (scan.chain other).grows
    exact (scan.scope_ready start (ih (room.of_grows grows)) room).1

variable {p q : ssa.SsaProgram}

/-- **The call edits of an application keep the table scope-ready.** -/
theorem AppliedOne.calls_scope_ready (out : AppliedOne p q fi arity) (ready : AllScopeReady out.installed)
    (room : Room q.functions) : AllScopeReady q.functions :=
  out.scans.scope_ready ready room

end BeamcProofs.Opt.Extracted.Sroa
