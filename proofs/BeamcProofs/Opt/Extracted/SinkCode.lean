import BeamcProofs.Opt.Extracted.SinkRows
import BeamcProofs.Opt.FullPassSound.Gvn.EntryCalls
/-
  The code of a sink sweep, relative to its input.

  A sweep keeps the header and the control rows of the function: block
  count, ids, parameters and terminators. Only block starts move. So each
  lowered terminator is the input's, with its edges moved to the new block
  starts, and each lowered instruction is the input's, with its failure
  continuation moved.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)

/-- Two functions with the same header and the same control rows. -/
structure SameRows (g g' : ssa.SsaFunction) : Prop where
  header : g' = { g with blocks := g'.blocks }
  length : g'.blocks.val.length = g.blocks.val.length
  params : ∀ j : Nat, (g'.blocks.val[j]?).map ssa.SsaBlock.params = (g.blocks.val[j]?).map ssa.SsaBlock.params
  terms : ∀ j : Nat, (g'.blocks.val[j]?).map ssa.SsaBlock.term = (g.blocks.val[j]?).map ssa.SsaBlock.term

theorem Sweep.sameRows {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves) :
    SameRows before after := by
  have control := sweep.control_eq
  unfold SinkLayout.control at control
  refine ⟨sweep.metadata, by simpa using congrArg List.length control, fun j => ?_, fun j => ?_⟩
  · have := congrArg (fun rows => rows[j]?.map (fun row => row.2.1)) control
    simpa [List.getElem?_map, Function.comp_def] using this
  · have := congrArg (fun rows => rows[j]?.map (fun row => row.2.2)) control
    simpa [List.getElem?_map, Function.comp_def] using this

/-- The output start of the block that starts at a PC of the input. -/
noncomputable def startPc (g g' : ssa.SsaFunction) (base pc : Nat) : Nat := by
  classical
  exact if found : ∃ d, d < g.blocks.val.length ∧ blockPc g base d = pc then
    blockPc g' base found.choose else pc

theorem startPc_at (g g' : ssa.SsaFunction) (base : Nat) {d : Nat} (inside : d < g.blocks.val.length) :
    startPc g g' base (blockPc g base d) = blockPc g' base d := by
  classical
  have found : ∃ e, e < g.blocks.val.length ∧ blockPc g base e = blockPc g base d := ⟨d, inside, rfl⟩
  unfold startPc
  rw [dif_pos found]
  obtain ⟨chosenInside, chosenAt⟩ := found.choose_spec
  have same := (position_eq g base chosenInside inside (Nat.zero_le _) (Nat.zero_le _)
    (by simpa using chosenAt)).1
  rw [same]

/-- An edge moved to another PC. -/
def shiftEdge (pc : Nat → Nat) (edge : Edge) : Edge := ⟨pc edge.target, edge.arguments⟩

/-- A terminator with its edges moved. -/
def shiftTerm (pc : Nat → Nat) : Term → Term
  | .condBr condition yes no => .condBr condition (shiftEdge pc yes) (shiftEdge pc no)
  | term => term

/-- Lowered terminators move their edges and keep everything else. -/
def shiftTermFor (pc : Nat → Nat) (term : ssa.SsaTerm) : Term → Term :=
  if BeamcProofs.Ssa.termTargets term = [] then id else shiftTerm pc

section Rows

variable {g g' : ssa.SsaFunction} (same : SameRows g g')
include same

theorem SameRows.edge (base : Nat) (entry : List ssa.ValId) (d : ssa.BlockId) (args : List ssa.ValId) :
    CoreToFullSsa.edge g' base entry d args =
      (CoreToFullSsa.edge g base entry d args).map (shiftEdge (startPc g g' base)) := by
  unfold CoreToFullSsa.edge
  have params := same.params d.val
  cases atD : g.blocks.val[d.val]? with
  | none =>
    rw [atD] at params
    cases atD' : g'.blocks.val[d.val]? with
    | none => rfl
    | some _ => rw [atD'] at params; cases params
  | some blk =>
    rw [atD] at params
    cases atD' : g'.blocks.val[d.val]? with
    | none => rw [atD'] at params; cases params
    | some blk' =>
      rw [atD'] at params
      have sameParams : blk'.params = blk.params := Option.some.inj params
      have inside := (List.getElem?_eq_some_iff.mp atD).1
      simp only [Option.bind_eq_bind, Option.bind_some, sameParams]
      split
      · simp [shiftEdge, startPc_at g g' base inside]
      · rfl

theorem SameRows.continuation (base : Nat) (exit : Option ssa.BlockId) :
    referenceContinuation g' base exit =
      (referenceContinuation g base exit).map (Option.map (startPc g g' base)) := by
  cases exit with
  | none => rfl
  | some e =>
    change (do
        let row ← g'.blocks.val[e.val]?
        if row.params.val.isEmpty then some (some (blockPc g' base e.val)) else none) =
      (do
        let row ← g.blocks.val[e.val]?
        if row.params.val.isEmpty then some (some (blockPc g base e.val)) else none).map _
    have params := same.params e.val
    cases atE : g.blocks.val[e.val]? with
    | none =>
      rw [atE] at params
      cases atE' : g'.blocks.val[e.val]? with
      | none => rfl
      | some _ => rw [atE'] at params; cases params
    | some blk =>
      rw [atE] at params
      cases atE' : g'.blocks.val[e.val]? with
      | none => rw [atE'] at params; cases params
      | some blk' =>
        rw [atE'] at params
        have sameParams : blk'.params = blk.params := Option.some.inj params
        have inside := (List.getElem?_eq_some_iff.mp atE).1
        simp only [Option.bind_eq_bind, Option.bind_some, sameParams]
        split
        · simp [startPc_at g g' base inside]
        · rfl

end Rows

open Lean Elab Tactic in
local elab "unfold_rewrite_control" : tactic => do
  let mod := `BeamcProofs.Opt.FullPassSound.Layout
  let ns := `BeamcProofs.Opt.FullPassSound
  let control := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteControl))
  let edge := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteEdge))
  evalTactic (← `(tactic| simp only [rewriteBlock, $control:ident, $edge:ident, id_eq, List.map_id]))

private theorem rewriteBlock_id (block : Block) : rewriteBlock id id block = block := by
  have edgeIdentity (edge : Edge) :
      (⟨edge.target, edge.arguments.map fun (slot, value) => (slot, value)⟩ : Edge) = edge := by
    cases edge
    simp [show (fun pair : Nat × Operand => (pair.1, pair.2)) = id from funext fun p => by cases p; rfl]
  cases block
  · rename_i body
    cases body
    simp [rewriteBlock]
  · rename_i term
    cases term <;> unfold_rewrite_control
    rw [edgeIdentity, edgeIdentity]
  · rename_i body
    exact rewriteBlock_id_id (.ext body)

section Lowering

variable {g g' : ssa.SsaFunction} (same : SameRows g g') {link link' : CoreToFullSsa.Link}
  (moved : ReferenceLinkRelocation (fun _ => id) g g' link link')
include same moved

/-- A lowered terminator is the input's, with its edges moved. -/
theorem SameRows.terminator (base : Nat) (entry : List ssa.ValId) (term : ssa.SsaTerm) :
    CoreToFullSsa.term g' base entry (fun _ => none) term link' =
      (CoreToFullSsa.term g base entry (fun _ => none) term link).map
        (shiftTermFor (startPc g g' base) term) := by
  by_cases noEdges : BeamcProofs.Ssa.termTargets term = []
  · have relocated := moved.exit (base := base) (relocated := base) entry term noEdges
    rw [shiftTermFor, if_pos noEdges, Option.map_id]
    cases left : CoreToFullSsa.term g' base entry (fun _ => none) term link' <;>
      cases right : CoreToFullSsa.term g base entry (fun _ => none) term link <;>
      simp only [left, right, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        rewriteBlock_id, Block.control.injEq, id_eq] at relocated ⊢
    exact relocated
  · rw [shiftTermFor, if_neg noEdges]
    cases term <;> simp [BeamcProofs.Ssa.termTargets] at noEdges
    case Switch => simp [CoreToFullSsa.term]
    case Jump d args =>
      simp only [CoreToFullSsa.term]
      rw [same.edge base entry d args.val]
      cases CoreToFullSsa.edge g base entry d args.val <;> rfl
    case Branch cond yes ys no ns =>
      simp only [CoreToFullSsa.term]
      rw [same.edge base entry yes ys.val, same.edge base entry no ns.val]
      cases CoreToFullSsa.edge g base entry yes ys.val <;> cases CoreToFullSsa.edge g base entry no ns.val <;> rfl

/-- A lowered instruction is the input's, with its failure continuation
moved. Calls keep their entries. -/
theorem SameRows.instruction (base : Nat) (entry : List ssa.ValId) (instruction : ssa.SsaInstr) :
    CoreToFullSsa.instr g' base entry instruction link' =
      (CoreToFullSsa.instr g base entry instruction link).map
        (rewriteInstructionExits id (startPc g g' base)) := by
  have types : g'.val_types = g.val_types := by rw [same.header]
  have lowered := moved.instructionWithExits (base := base) (relocated := base) entry instruction id
    (startPc g g' base) (fun _ _ => by rw [types])
    (by rw [Option.map_id]; exact same.continuation base _)
  have identity : mapInstructionExits id instruction = instruction := by
    cases instruction <;> simp [mapInstructionExits]
  rwa [identity] at lowered

end Lowering

end BeamcProofs.Opt.Extracted.SinkLayout
