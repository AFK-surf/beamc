import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSweep
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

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

/-- The successful projection yields the member paired with its constructor
slot in the source machine. The eliminations therefore remove a silent step. -/
theorem tuple_projection_value (runtime : Runtime World) (caller : Nat) (process : Process World)
    {index : U32} {values : List FullVal} {member : FullVal} (found : values[index.val]? = some member) :
    Prim.eval runtime caller process (.tupleGet index.val) [.tuple values] = .values [member] process [] := by
  simp [Prim.eval, found]

theorem cons_projection_values (runtime : Runtime World) (caller : Nat) (process : Process World)
    (head tail : FullVal) :
    Prim.eval runtime caller process .consHead [.cons head tail] = .values [head] process [] ∧
    Prim.eval runtime caller process .consTail [.cons head tail] = .values [tail] process [] :=
  ⟨rfl, rfl⟩

end BeamcProofs.Opt.FullPassSound.Fold
