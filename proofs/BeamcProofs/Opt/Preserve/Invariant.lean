import BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete
import BeamcProofs.Opt.Extracted.VerifyValueBounds
import BeamcProofs.Opt.Preserve.Facts
/-
  The in-stage invariant of the optimizer: the reachable part of a function verifies.

  `fold_function` and `spec_loops` may leave uses that are not dominated by their
  definitions, but only in blocks that are unreachable from the entry. The cleanup that
  follows them starts with `remove_unreachable`, whose consumer needs only the value-id
  and block-count bounds of its input (`RuFunctionBounds`, the per-function part of
  `RemoveUnreachableConcrete.RuProgramWf`), and whose output must have `VerifiedFacts`.

  The facts are stated on the pruned function rather than on `f` with dominance restricted
  to reachable segments: path dominance is already vacuous at unreachable uses, but a dead
  use may name a value whose definition is gone, which no definition table can place.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted
open BeamcProofs.Spec FullMachine

/-- The per-function part of `RemoveUnreachableConcrete.RuProgramWf`: the block count fits
in `u32` and every destination and operand names a slot of `val_types`. -/
structure RuFunctionBounds (f : ssa.SsaFunction) : Prop where
  blocksBound : f.blocks.val.length ≤ U32.max
  instrBounds : ∀ b ins, b ∈ f.blocks.val → ins ∈ b.instrs.val →
    (∀ v ∈ CoreToFullSsa.instrDests ins, v.val < f.val_types.val.length) ∧
    (∀ v ∈ CoreToFullSsa.instrOperands ins, v.val < f.val_types.val.length)

/-- The invariant production satisfies after `fold_function` / `spec_loops`: every value
id and block index is in bounds everywhere, and the reachable part has the verifier's facts. -/
def ReachableVerified (f : ssa.SsaFunction) : Prop :=
  RuFunctionBounds f ∧
    ∃ g, opt.rewrite.remove_unreachable f = ok g ∧ VerifiedFacts g

/-- An accepted function satisfies the bounds. -/
theorem RuFunctionBounds.of_verified {f : ssa.SsaFunction}
    (h : ssa.verify.verify_code f = ok 0#u8) : RuFunctionBounds f where
  blocksBound := by
    have := BeamcProofs.Ssa.verify_code_blocks_bound h
    scalar_tac
  instrBounds := VerifyBounds.verify_code_instr_bounds h

/-- A function with the facts satisfies the bounds. -/
theorem RuFunctionBounds.of_facts {f : ssa.SsaFunction} (h : VerifiedFacts f) :
    RuFunctionBounds f where
  blocksBound := by
    have := h.blocks
    scalar_tac
  instrBounds := instr_bounds_of_facts h

/-- The invariant from an accepted pruned function. -/
theorem ReachableVerified.of_verify {f g : ssa.SsaFunction} (bounds : RuFunctionBounds f)
    (run : opt.rewrite.remove_unreachable f = ok g) (h : ssa.verify.verify_code g = ok 0#u8) :
    ReachableVerified f :=
  ⟨bounds, g, run, VerifiedFacts.of_verify h⟩

/-- The bounds and the program-level conditions give `RuProgramWf`. -/
theorem RuFunctionBounds.programWf {p : ssa.SsaProgram} {fi : Usize} {external : Exports}
    {f : ssa.SsaFunction} (atFn : p.functions.val[fi.val]? = some f) (bounds : RuFunctionBounds f)
    (idMatchesIndex : ∀ (i : Nat) (g : ssa.SsaFunction), p.functions.val[i]? = some g → g.id.val = i)
    (externalNoMod : ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (noDeadOnlyMakeFun : ∀ graph, opt.cfg.all_succs f = ok graph →
      ∀ idx n, (idx, n) ∈ f.blocks.val.flatMap TcoConcrete.blockMakeFuns →
        (∃ b blk, f.blocks.val[b]? = some blk ∧ Reaches graph b ∧
          ∃ m, (idx, m) ∈ TcoConcrete.blockMakeFuns blk) ∨
        ∃ (j : Nat) (g : ssa.SsaFunction), j ≠ fi.val ∧ p.functions.val[j]? = some g ∧
          ∃ m, (idx, m) ∈ g.blocks.val.flatMap TcoConcrete.blockMakeFuns) :
    RemoveUnreachableConcrete.RuProgramWf p fi external :=
  have same : ∀ {g}, p.functions.val[fi.val]? = some g → g = f := fun hg =>
    Option.some.inj (hg.symm.trans atFn)
  { idMatchesIndex
    blocksBound := fun _ hg => by rw [same hg]; exact bounds.blocksBound
    instrBounds := fun _ b ins hg hb hins => by
      rw [same hg] at hb ⊢
      exact bounds.instrBounds b ins hb hins
    externalNoMod := fun _ hg => by rw [same hg]; exact externalNoMod
    noDeadOnlyMakeFun := fun _ graph hg => by rw [same hg]; exact noDeadOnlyMakeFun graph }

/-- `remove_unreachable` turns the invariant into a function with the facts. -/
theorem prune_verified {f g : ssa.SsaFunction} (run : opt.rewrite.remove_unreachable f = ok g)
    (h : ReachableVerified f) : VerifiedFacts g := by
  obtain ⟨_, g', run', verified⟩ := h
  rw [run] at run'
  cases Result.ok_injective run'
  exact verified

end BeamcProofs.Opt.Preserve
