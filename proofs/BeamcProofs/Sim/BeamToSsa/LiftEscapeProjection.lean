import BeamcProofs.Sim.BeamToSsa.LiftEscapeRows
import BeamcProofs.Sim.BeamToSsa.LiftVertical
import BeamcProofs.Opt.Extracted.EscapeProgramProjection

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas.Std BeamcCore.Opt Lean
open Spec FullMachine
open BeamcProofs.Opt.Extracted
open EscapeFlags

local macro "liftLowering " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId)))

local macro "unfold_lift " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Sim.BeamToSsa.LiftSsaExt
    (`BeamcProofs.Sim.BeamToSsa.LiftSsaExt ++ field.getId))
  `(tactic| unfold $actual:ident)

local macro "coreLowering " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId)))

private theorem block_flag_projection {f g : ssa.SsaFunction} {a b : CoreToFullSsa.Link}
    {old new : ssa.SsaBlock} (rows : FunctionRows SameOperands f g) (links : SameLink a b)
    (code : BlockRows SameOperands old new) (names : CoreToFullSsa.ExtCtx) (base : Nat)
    (entry : List ssa.ValId) :
    (liftLowering block) names f base entry a old = (liftLowering block) names g base entry b new := by
  have control := congrArg ssa.SsaBlock.term code.1
  change new.term = old.term at control
  unfold_lift block
  rw [map_option_eq code.2 (fun _ _ => instruction_flag_projection rows links names base entry),
    control, terminator_flag_projection rows links]

private theorem function_flag_projection {f g : ssa.SsaFunction} {a b : CoreToFullSsa.Link}
    (rows : FunctionRows SameOperands f g) (links : SameLink a b) (names : CoreToFullSsa.ExtCtx)
    (base : Nat) : function names f base a = function names g base b := by
  have entry := rows.entry_params
  unfold function
  cases source : f.blocks.val.head? <;> cases target : g.blocks.val.head? <;> rw [source, target] at entry
  case none.some => cases entry
  case some.none => cases entry
  case none.none => rfl
  case some.some old new =>
    have params := Option.some.inj entry
    change (do
      let blocks ← f.blocks.val.mapM ((liftLowering block) names f base old.params.val a)
      pure blocks.flatten.toArray) = (do
      let blocks ← g.blocks.val.mapM ((liftLowering block) names g base new.params.val b)
      pure blocks.flatten.toArray)
    rw [← params, map_option_eq rows.2 (fun _ _ related =>
      block_flag_projection rows links related names base old.params.val)]

private theorem module_flag_projection {p q : ssa.SsaProgram}
    (rows : ProgramRows SameOperands p q) (m : Nat) :
    (liftLowering moduleCode) p m none = (liftLowering moduleCode) q m none := by
  have ctx : CoreToFullSsa.ExtCtx.ofProgram q = .ofProgram p := by rw [rows.1]; rfl
  have funcs :
      ((coreLowering moduleLayout) p m).mapM
          (fun (f, base) => function (.ofProgram p) f base (CoreToFullSsa.programLink (funIndex := none) p)) =
        ((coreLowering moduleLayout) q m).mapM
          (fun (f, base) => function (.ofProgram q) f base (CoreToFullSsa.programLink (funIndex := none) q)) := by
    rw [ctx]
    apply map_option_eq (layouts rows m)
    rintro ⟨f, base⟩ ⟨g, base'⟩ ⟨related, rfl⟩
    exact function_flag_projection related (agree_links rows) _ base
  unfold_lift moduleCode
  dsimp only
  rw [funcs]

private theorem extended_flag_projection {p q : ssa.SsaProgram}
    (rows : ProgramRows SameOperands p q) (external : Exports) :
    (liftLowering extendedProgram) p external none = (liftLowering extendedProgram) q external none := by
  have atoms := congrArg ssa.SsaProgram.atom_table rows.1
  change q.atom_table = p.atom_table at atoms
  have links := agree_links rows
  have modules := funext (module_flag_projection rows)
  unfold_lift extendedProgram
  simp only [rows.module_ids, modules, atoms, links.closures, links.exports,
    find_entry (layouts rows _)]

/-- Flag-only edits preserve either arm of the actual linker, including
export resolution, function entries and every extended instruction row. -/
theorem program_flag_projection {p q : ssa.SsaProgram}
    (rows : ProgramRows SameOperands p q) (external : Exports) :
    program (funIndex := none) p external = program (funIndex := none) q external := by
  unfold program
  rw [EscapeFlags.program_projection rows external]
  cases CoreToFullSsa.program (funIndex := none) q external with
  | some _ => rfl
  | none => exact extended_flag_projection rows external

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Aeneas.Std BeamcCore.Opt
open Spec FullMachine
open BeamcProofs.Opt.Extracted.EscapeFlags

/-- Successful links before and after a flag-only edit preserve the domain
of the vertical projection and the exact projected program. -/
theorem flag_projection {p q : ssa.SsaProgram} {external : Exports}
    (rows : ProgramRows SameOperands p q) {before after : LiftSsaExt.Program}
    (linkedBefore : LiftSsaExt.program (funIndex := none) p external = some before)
    (linkedAfter : LiftSsaExt.program (funIndex := none) q external = some after) :
    (Representable before ↔ Representable after) ∧ project before = project after := by
  have same := Option.some.inj
    (linkedBefore.symm.trans ((LiftSsaExt.program_flag_projection rows external).trans linkedAfter))
  subst after
  exact ⟨Iff.rfl, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftVertical
