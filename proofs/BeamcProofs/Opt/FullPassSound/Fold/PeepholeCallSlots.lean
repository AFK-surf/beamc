import BeamcProofs.Opt.FullPassSound.Fold.PeepholeActivation
import BeamcProofs.Opt.FullPassSound.Licm.CodeShape

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec FullMachine FullSsa Extracted Gvn
open Extracted.CoreToFullSsa (blockPc)

theorem call_substitution_retains_opcode {instruction rewritten : ssa.SsaInstr}
    {aliases : Slice ssa.ValId} (saves : Licm.SavingCallOpcode instruction)
    (rewrite : opt.ir.instr_subst_uses instruction aliases = ok rewritten) :
    Licm.SavingCallOpcode rewritten := by
  cases instruction
  case' CallDirect _ _ _ exit => cases exit
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  case' Prim _ op _ exit => cases op <;> cases exit
  all_goals cases saves
  all_goals
    simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok, bind_eq_ok] at rewrite
    repeat' first
      | obtain ⟨_, _, rewrite⟩ := rewrite
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
    cases Result.ok_injective rewrite
    exact True.intro

theorem saving_call_reads_no_types {instruction : ssa.SsaInstr}
    (saves : Licm.SavingCallOpcode instruction) : referenceTypeReads instruction = [] := by
  cases instruction
  case' CallDirect _ _ _ exit => cases exit
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  case' Prim _ op _ exit => cases op <;> cases exit
  all_goals cases saves
  all_goals rfl

/-- A saving call always emits exactly its scan-time rewrite. -/
theorem peephole_saving_call {f g : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {lits : Slice ssa.LitNode} {fi : Usize} {old : ssa.SsaInstr}
    {state state' : opt.fold.PeepholeState} {prefixCode output : alloc.vec.Vec ssa.SsaInstr}
    (saves : Licm.SavingCallOpcode old)
    (ran : opt.fold.peephole_instr f facts fi lits old state prefixCode = ok (g, facts', state', output)) :
    ∃ rewritten,
      opt.ir.instr_subst_uses old state.subst.deref = ok rewritten ∧
      g = f ∧ facts' = facts ∧ state' = state ∧ output.val = prefixCode.val ++ [rewritten] := by
  unfold opt.fold.peephole_instr at ran
  rw [bind_eq_ok] at ran
  obtain ⟨rewritten, rewrite, ran⟩ := ran
  have kept := call_substitution_retains_opcode saves rewrite
  have pushed :
      ∃ produced, alloc.vec.Vec.push prefixCode rewritten = ok produced ∧
        ok (f, facts, state, produced) = ok (g, facts', state', output) := by
    cases rewritten
    case' CallDirect _ _ _ exit => cases exit
    case' CallBif _ _ _ _ exit => cases exit
    case' CallFun _ _ _ exit => cases exit
    case' CallApply _ _ _ _ exit => cases exit
    case' Prim _ op _ exit => cases op <;> cases exit
    all_goals cases kept
    all_goals
      simp only [bind_ok] at ran
      change Std.bind (alloc.vec.Vec.push prefixCode _) _ = _ at ran
      rw [bind_eq_ok] at ran
      exact ran
  obtain ⟨produced, lookup, equality⟩ := pushed
  cases Result.ok_injective equality
  exact ⟨rewritten, rewrite, rfl, rfl, rfl, push_ok _ _ _ lookup⟩

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}

theorem PeepholeCoordinates.saving_call_address (coordinates : PeepholeCoordinates run)
    {row column : Nat} {old : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (rowAt : run.original.blocks.val[row]? = some old)
    (atSource : old.instrs.val[column]? = some instruction)
    (saves : Licm.SavingCallOpcode instruction) :
    coordinates.layout run.original.mod_atom.val
        (blockPc run.original run.replacement.referenceBase row + column + 1) =
      coordinates.layout run.original.mod_atom.val
        (blockPc run.original run.replacement.referenceBase row + column) + 1 := by
  have geometry := coordinates.row rowAt
  have index : column < (coordinates.chunks row).length := by
    rw [geometry.sourceWidth]
    exact (List.getElem?_eq_some_iff.mp atSource).1
  let chunk := (coordinates.chunks row)[column]
  have found : (coordinates.chunks row)[column]? = some chunk := List.getElem?_eq_getElem index
  have width : chunk.length = 1 := by
    by_cases visited : ∃ id : U32, id.val = row ∧ id ∈ run.cfg.rpo.val
    · obtain ⟨id, value, inRpo⟩ := visited
      obtain ⟨start, _, sites⟩ := geometry.visited id value inRpo
      obtain ⟨instruction', before, after, savedAt, _, ran, prefixEq, extendedEq⟩ := (sites found).origin
      cases Option.some.inj (savedAt.symm.trans atSource)
      obtain ⟨rewritten, _, _, _, _, produced⟩ := peephole_saving_call saves ran
      rw [prefixEq, extendedEq] at produced
      have sameChunk : chunk = [rewritten] := List.append_cancel_left produced
      rw [sameChunk]
      rfl
    · have same := geometry.unvisited (fun id equal inRpo => visited ⟨id, equal, inRpo⟩)
      rw [same, List.getElem?_map, atSource, Option.map_some] at found
      rw [← Option.some.inj found]
      rfl
  rw [coordinates.next_address rowAt found, width]

end BeamcProofs.Opt.FullPassSound.Fold
