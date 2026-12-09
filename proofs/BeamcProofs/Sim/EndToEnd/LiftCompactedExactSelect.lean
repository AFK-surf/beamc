import BeamcProofs.Sim.EndToEnd.LiftCanonicalCompaction
import BeamcProofs.Sim.BeamToSsa.LiftBranchSites

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open BeamToSsa
open BeamcProofs.Opt.Extracted

/-- An old block id and its identity or dense id, as determined by the
actual successful compaction layout. -/
def CompactedLabel {source target : ssa.SsaFunction}
    (layout : Option (RemoveUnreachable.Layout source target)) (old new : U32) : Prop :=
  match layout with
  | none => new = old
  | some plan => plan.ids.val[old.val]? = some new

/-- The retained switch site and the ordered relocation of all its edges. -/
structure CompactedExactSwitch (source target : ssa.SsaFunction) (row : Nat)
    (selector : ssa.ValId) (cases : alloc.vec.Vec ssa.SwitchCase)
    (fallback : U32) (args : alloc.vec.Vec ssa.ValId) where
  layout : Option (RemoveUnreachable.Layout source target)
  rowAfter : Nat
  block : ssa.SsaBlock
  casesAfter : alloc.vec.Vec ssa.SwitchCase
  fallbackAfter : U32
  relocated : match layout with
    | none => target = source ∧ rowAfter = row
    | some plan => ∃ id, plan.ids.val[row]? = some id ∧ rowAfter = id.val
  sourceReachable : ∀ plan, layout = some plan → Reaches plan.graph row
  blockAt : target.blocks.val[rowAfter]? = some block
  control : block.term = .Switch selector .Exact casesAfter fallbackAfter args
  defaultEdge : CompactedLabel layout fallback fallbackAfter
  ordered : List.Forall₂ (fun before after =>
    after.key = before.key ∧ after.args = before.args ∧ CompactedLabel layout before.target after.target)
    cases.val casesAfter.val

/-- Recover the selected function's actual optimized switch. The chosen
layout also relates every arm and default label to the original. -/
theorem compacted_exact_switch {source target : ssa.SsaFunction} {row : Nat}
    {original : ssa.SsaBlock} {selector : ssa.ValId}
    {cases : alloc.vec.Vec ssa.SwitchCase} {fallback : U32} {args : alloc.vec.Vec ssa.ValId}
    (ran : opt.rewrite.remove_unreachable source = ok target)
    (atRow : source.blocks.val[row]? = some original)
    (reachable : ∀ graph, opt.cfg.all_succs source = ok graph → Reaches graph row)
    (control : original.term = .Switch selector .Exact cases fallback args) :
    Nonempty (CompactedExactSwitch source target row selector cases fallback args) := by
  rcases RemoveUnreachable.production_layout ran with same | available
  · subst target
    refine ⟨⟨none, row, original, cases, fallback, ⟨rfl, rfl⟩,
      (fun _ same => nomatch same), atRow, control, rfl, ?_⟩⟩
    exact List.forall₂_of_length_eq_of_get rfl fun _ _ _ => ⟨rfl, rfl, rfl⟩
  · obtain ⟨layout⟩ := available
    obtain ⟨dense, out, _, id, outAt, _, _, _, lowered⟩ :=
      layout.retained atRow (reachable _ layout.graphRun)
    rw [control] at lowered
    obtain ⟨rewritten, otherwise, term, atDefault, size, indexed⟩ := LiftEdges.remap_switch lowered
    refine ⟨⟨some layout, dense.val, out, rewritten, otherwise, ⟨dense, id, rfl⟩,
      (fun _ same => Option.some.inj same ▸ reachable _ layout.graphRun), outAt, term,
      ?_, List.forall₂_of_length_eq_of_get size.symm ?_⟩⟩
    · simpa only [CompactedLabel, BeamcProofs.Ssa.deref_val] using atDefault
    · intro i before after
      obtain ⟨actual, found, shape, maps⟩ :=
        indexed i cases.val[i] (List.getElem?_eq_getElem before)
      have same := Option.some.inj (found.symm.trans (List.getElem?_eq_getElem after))
      subst actual
      change rewritten.val[i].key = cases.val[i].key ∧
        rewritten.val[i].args = cases.val[i].args ∧ _
      have sameKey := congrArg ssa.SwitchCase.key shape
      have sameArgs := congrArg ssa.SwitchCase.args shape
      refine ⟨sameKey, sameArgs, ?_⟩
      simpa only [CompactedLabel, BeamcProofs.Ssa.deref_val, List.get_eq_getElem] using maps

theorem CompactedExactSwitch.same_module {source target : ssa.SsaFunction} {row selector cases fallback args}
    (site : CompactedExactSwitch source target row selector cases fallback args) :
    target.mod_atom = source.mod_atom := by
  cases h : site.layout with
  | none =>
    have identity := site.relocated
    rw [h] at identity
    exact congrArg ssa.SsaFunction.mod_atom identity.1
  | some plan =>
    have same := congrArg ssa.SsaFunction.mod_atom plan.shape
    exact same

theorem CompactedExactSwitch.entry {source target : ssa.SsaFunction} {row selector cases fallback args}
    (site : CompactedExactSwitch source target row selector cases fallback args)
    {before : ssa.SsaBlock} (head : source.blocks.val.head? = some before) :
    ∃ after, target.blocks.val.head? = some after ∧ after.params = before.params := by
  cases h : site.layout with
  | none =>
    have identity := site.relocated
    rw [h] at identity
    rcases identity with ⟨rfl, _⟩
    exact ⟨before, head, rfl⟩
  | some plan =>
    rw [List.head?_eq_getElem?] at head
    obtain ⟨after, read, _, same⟩ := plan.entry head
    exact ⟨after, by simpa only [List.head?_eq_getElem?] using read, same⟩

/-- Slot writeback selects the optimized function from the very program
passed to the extended linker. -/
theorem ProductionCompaction.optimized_member (build : ProductionCompaction) :
    build.target ∈ build.optimized.functions.val := by
  apply List.mem_of_getElem? (i := build.index.val)
  rw [build.writeback]
  exact alloc.vec.Vec.set_val_eq .. ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.mp build.selected).1

/-- The source branch table has the same keys as the linked table, while
each machine keeps its own destination coordinate. -/
theorem source_exact_select_step {World : Type} (runtime : Runtime World)
    {source : LiftGuard.SourceProgram} {state : State World}
    {instruction : LiftGuard.SourceSelect} {input : I64} {cases : List (FullVal × Nat)}
    (fetched : source.fetch state.frame.point = some (.select instruction))
    (exactKind : instruction.kind = .Exact)
    (read : instruction.operand.read state.frame.regs = some (.int input.val))
    (keys : instruction.readCases state.frame.regs = some cases)
    (forward : ∀ pc, pc = instruction.fallback ∨ pc ∈ cases.map Prod.snd →
      state.frame.point.pc < pc) :
    LiftGuard.sourceStep runtime source state = .next []
      (state.atPc (LiftSsaExt.selectDestination .Exact (.int input.val) cases instruction.fallback)) := by
  have chosen : let dest := LiftSsaExt.selectDestination .Exact (.int input.val) cases instruction.fallback
      dest = instruction.fallback ∨ dest ∈ cases.map Prod.snd := by
    dsimp only
    unfold LiftSsaExt.selectDestination
    cases picked : cases.find? (fun pair => LiftSsaExt.selectMatches .Exact (.int input.val) pair.1) with
    | none => exact .inl rfl
    | some hit => exact .inr (List.mem_map_of_mem (f := Prod.snd) (List.mem_of_find?_eq_some picked))
  rw [LiftGuard.source_fetch_select runtime source state fetched]
  have ahead := Nat.not_le.mpr (forward _ chosen)
  simp [LiftGuard.SourceSelect.step, read, keys, exactKind, jump, ahead]

end BeamcProofs.Sim.EndToEnd
