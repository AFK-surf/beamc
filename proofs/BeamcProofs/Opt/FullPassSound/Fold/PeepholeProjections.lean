import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSweep
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerErasure

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize vidx_ok)
open Spec

inductive Projection where
  | tuple (index : U32)
  | head
  | tail

def Projection.instruction : Projection → ssa.ValId → ssa.ValId → ssa.SsaInstr
  | .tuple index, dst, src => .TupleGet dst src index
  | .head, dst, src => .ConsHead dst src
  | .tail, dst, src => .ConsTail dst src

def Projection.selected : Projection → opt.fold.Origin → Option ssa.ValId
  | .tuple index, .Tuple members => members.val[index.val]?
  | .head, .Cons first _ => some first
  | .tail, .Cons _ last => some last
  | _, _ => none

/-- A projection with a recorded constructor emits no instruction. The
new substitution is the exact one resolved by the production replacement walk. -/
theorem peephole_projection_alias {kind : Projection} {dst src src' member : ssa.ValId}
    {lits : Slice ssa.LitNode} {fi : Usize}
    {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {initial final : opt.fold.PeepholeState} {out out' : alloc.vec.Vec ssa.SsaInstr}
    {known : opt.fold.Origin}
    (remap : opt.ir.r src initial.subst.deref = ok src')
    (origin : opt.fold.origin initial.origins.deref src' = ok known)
    (selected : kind.selected known = some member)
    (run : opt.fold.peephole_instr f facts fi lits (kind.instruction dst src) initial out =
      ok (f', facts', final, out')) :
    ∃ replacement, opt.fold.subst1 initial.subst.deref member = ok replacement ∧
      opt.fold.subst_set initial.subst dst replacement = ok final.subst ∧
      final.origins = initial.origins ∧ out' = out ∧ f' = f ∧ facts' = facts := by
  have finish {substitution : alloc.vec.Vec ssa.ValId}
      (path : (do
        let replacement ← opt.fold.subst1 initial.subst.deref member
        let substituted ← opt.fold.subst_set initial.subst dst replacement
        ok substituted) = ok substitution)
      (output : ok (f, facts, (⟨substitution, initial.origins⟩ : opt.fold.PeepholeState), out) =
        ok (f', facts', final, out')) :
      ∃ replacement, opt.fold.subst1 initial.subst.deref member = ok replacement ∧
        opt.fold.subst_set initial.subst dst replacement = ok final.subst ∧
        final.origins = initial.origins ∧ out' = out ∧ f' = f ∧ facts' = facts := by
    rw [bind_eq_ok] at path
    obtain ⟨replacement, resolved, path⟩ := path
    rw [bind_eq_ok] at path
    obtain ⟨updated, written, path⟩ := path
    cases Result.ok_injective path
    cases Result.ok_injective output
    exact ⟨replacement, resolved, written, rfl, rfl, rfl, rfl⟩
  cases kind <;> cases known <;> simp only [Projection.selected, reduceCtorEq, Option.some.injEq] at selected
  all_goals simp only [Projection.instruction, opt.fold.peephole_instr, opt.ir.instr_subst_uses,
    remap, bind_ok, origin] at run
  case tuple.Tuple index members =>
    obtain ⟨within, atMember⟩ := List.getElem?_eq_some_iff.mp selected
    have inside : UScalar.cast .Usize index < alloc.vec.Vec.len members := by
      change (UScalar.cast .Usize index).val < members.val.length
      rwa [cast_usize]
    simp only [lift, bind_ok, ite_eq_left inside] at run
    have readMember (v : ssa.ValId) (found :
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) members
          (UScalar.cast .Usize index) = ok v) : v = member := by
      obtain ⟨h, e⟩ := vidx_ok _ _ _ found
      have known : members.val[(UScalar.cast .Usize index).val]? = some v :=
        List.getElem?_eq_some_iff.mpr ⟨h, e.symm⟩
      rw [cast_usize] at known
      exact Option.some.inj (known.symm.trans selected)
    simp only [bind_eq_ok] at run
    obtain ⟨⟨function, updatedFacts, ins, code, aliases, origins, keep⟩, rewrite, output⟩ := run
    obtain ⟨⟨substitution, remains⟩, ⟨v, found, replacement, resolved, stored, written, updates⟩, formed⟩ := rewrite
    cases readMember v found
    cases Result.ok_injective updates
    cases Result.ok_injective formed
    refine finish ?_ output
    rw [resolved, bind_ok, written, bind_ok]
  all_goals
    subst member
    simp only [bind_eq_ok] at run
    obtain ⟨⟨function, updatedFacts, ins, code, aliases, origins, keep⟩, rewrite, output⟩ := run
    obtain ⟨⟨substitution, remains⟩, ⟨replacement, resolved, updated, stored, updates⟩, formed⟩ := rewrite
    cases Result.ok_injective updates
    cases Result.ok_injective formed
    refine finish ?_ output
    rw [resolved, bind_ok, stored, bind_ok]

/-- An empty projection chunk records exactly the selected constructor
field and the representative written by the real substitution walk. -/
theorem peephole_erased_projection {kind : Projection} {dst src : ssa.ValId}
    {lits : Slice ssa.LitNode} {fi : Usize} {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {initial final : opt.fold.PeepholeState} {out out' : alloc.vec.Vec ssa.SsaInstr}
    (run : opt.fold.peephole_instr f facts fi lits (kind.instruction dst src) initial out =
      ok (f', facts', final, out'))
    (empty : out'.val = out.val) :
    ∃ remapped origin field representative,
      opt.ir.r src initial.subst.deref = ok remapped ∧
      opt.fold.origin initial.origins.deref remapped = ok origin ∧ kind.selected origin = some field ∧
      opt.fold.subst1 initial.subst.deref field = ok representative ∧
      opt.fold.subst_set initial.subst dst representative = ok final.subst := by
  have pushed {opcode : ssa.SsaInstr} {aliases : alloc.vec.Vec ssa.ValId} {origins : alloc.vec.Vec opt.fold.Origin}
      (finishes : (do
        let instructions ← alloc.vec.Vec.push out opcode
        ok (f, facts, (⟨aliases, origins⟩ : opt.fold.PeepholeState), instructions)) =
        ok (f', facts', final, out')) : False := by
    rw [bind_eq_ok] at finishes
    obtain ⟨code, appended, result⟩ := finishes
    cases Result.ok_injective result
    rw [BeamcProofs.Ssa.push_ok _ _ _ appended] at empty
    have lengths := congrArg List.length empty
    simp at lengths
  cases kind
  all_goals
    simp only [Projection.instruction, opt.fold.peephole_instr, opt.ir.instr_subst_uses, bind_eq_ok] at run
    obtain ⟨_, ⟨remapped, selectedRead, produced⟩, run⟩ := run
    cases Result.ok_injective produced
    obtain ⟨⟨fn, fx, opcode, code, aliases, origins, keep⟩, branch, finish⟩ := run
    rw [bind_eq_ok] at branch
    obtain ⟨origin, originRead, branch⟩ := branch
    cases origin <;> try solve
      | simp only [bind_ok] at branch
        cases Result.ok_injective branch
        exact (pushed finish).elim
  case tuple.refl.Tuple index members =>
    rw [bind_eq_ok] at branch
    obtain ⟨⟨substitution, retained⟩, selection, formed⟩ := branch
    cases Result.ok_injective formed
    simp only [lift, bind_ok] at selection
    split at selection
    swap
    · cases Result.ok_injective selection
      exact (pushed finish).elim
    rw [bind_eq_ok] at selection
    obtain ⟨field, readField, selection⟩ := selection
    rw [bind_eq_ok] at selection
    obtain ⟨representative, resolved, selection⟩ := selection
    rw [bind_eq_ok] at selection
    obtain ⟨next, assigned, selection⟩ := selection
    cases Result.ok_injective selection
    cases Result.ok_injective finish
    exact ⟨remapped, .Tuple members, field, representative, selectedRead, originRead,
      by simpa only [Projection.selected, cast_usize] using vector_index.mp readField, resolved, assigned⟩
  all_goals
    rw [bind_eq_ok] at branch
    obtain ⟨⟨substitution, retained⟩, selection, formed⟩ := branch
    cases Result.ok_injective formed
    rw [bind_eq_ok] at selection
    obtain ⟨representative, resolved, selection⟩ := selection
    rw [bind_eq_ok] at selection
    obtain ⟨next, assigned, selection⟩ := selection
    cases Result.ok_injective selection
    cases Result.ok_injective finish
    exact ⟨remapped, _, _, representative, selectedRead, originRead, rfl, resolved, assigned⟩

theorem cons_projection_values (runtime : Runtime World) (caller : Nat) (process : Process World)
    (head tail : FullVal) :
    Prim.eval runtime caller process .consHead [.cons head tail] = .values [head] process [] ∧
    Prim.eval runtime caller process .consTail [.cons head tail] = .values [tail] process [] :=
  ⟨rfl, rfl⟩

def Projection.primitive : Projection → Prim
  | .tuple index => .tupleGet index.val
  | .head => .consHead
  | .tail => .consTail

def Projection.fieldValue : Projection → FullVal → Option FullVal
  | .tuple index, .tuple fields => fields[index.val]?
  | .head, .cons first _ => some first
  | .tail, .cons _ last => some last
  | _, _ => none

theorem Projection.evaluates {kind : Projection} {constructor value : FullVal}
    (field : kind.fieldValue constructor = some value)
    (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Prim.eval runtime caller process kind.primitive [constructor] = .values [value] process [] := by
  cases kind <;> cases constructor <;> simp only [Projection.fieldValue, reduceCtorEq, Option.some.injEq] at field
  case tuple.tuple index fields => exact tuple_projection_value runtime caller process field
  all_goals subst value; rfl

open FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)

end BeamcProofs.Opt.FullPassSound.Fold
