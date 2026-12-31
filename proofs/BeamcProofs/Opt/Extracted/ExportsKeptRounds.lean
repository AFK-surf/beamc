import BeamcProofs.Opt.Extracted.ExportsKept
import BeamcProofs.Opt.Extracted.ScalarPreStaticStage
import BeamcProofs.Opt.Extracted.ScalarPostExecution
import BeamcProofs.Opt.Extracted.UnboxScalarInts
import BeamcProofs.Opt.Extracted.UnboxCompare
import BeamcProofs.Opt.Extracted.UnboxProduction
import BeamcProofs.Opt.Extracted.Gvn
import BeamcProofs.Opt.FullPassSound.Licm.Production

/-! # The scalar round passes add no export names (`NO-APPLY-FACT-NOT-THREADED`, optimizer half)

The pre and post pipelines of every scalar round rewrite only the function vector. -/

set_option Elab.async false

namespace BeamcProofs.Opt.Extracted.ExportsKept

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.FullPassSound.Fold (ExportsWithin)
open Pipeline (replaceFunction)

theorem unbox_ints {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {n : U32}
    (run : opt.unbox.unbox_ints p fi facts = ok (n, q, next)) : ExportsWithin q p := by
  rcases UnboxScalar.integer_production run with ⟨_, same, _⟩ | rewrite
  · rw [same]; exact .refl p
  · obtain ⟨edit⟩ := rewrite
    exact of_shape edit.install rfl

theorem unbox_float_conv {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {n : U32}
    (run : opt.unbox.unbox_float_conv p fi facts = ok (n, q, next)) : ExportsWithin q p := by
  unfold opt.unbox.unbox_float_conv at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact .of_eq rfl

theorem unbox_sqrt {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {n : U32}
    (run : opt.unbox.unbox_sqrt p fi facts = ok (n, q, next)) : ExportsWithin q p := by
  unfold opt.unbox.unbox_sqrt at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact .of_eq rfl

theorem unbox_trunc {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {n : U32}
    (run : opt.unbox.unbox_trunc p fi facts = ok (n, q, next)) : ExportsWithin q p := by
  unfold opt.unbox.unbox_trunc at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact .of_eq rfl

theorem unbox_float_cmp {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {n : U32}
    (run : opt.unbox.unbox_float_cmp p fi facts = ok (n, q, next)) : ExportsWithin q p := by
  obtain ⟨_, _, _, _, _, _, shape⟩ := Unbox.comparison_production run
  exact .of_functions shape

theorem unbox_floats {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {n : U32}
    (run : opt.unbox.unbox_floats p fi facts = ok (n, q, next)) : ExportsWithin q p := by
  rcases Unbox.production run with ⟨_, same, _⟩ | rewrite
  · rw [same]; exact .refl p
  · obtain ⟨edit⟩ := rewrite
    exact .of_functions edit.tables

theorem unbox {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {n : U32}
    (run : opt.unbox.unbox p fi facts = ok (n, q, next)) : ExportsWithin q p := by
  unfold opt.unbox.unbox at run
  obtain ⟨⟨_, p1, _⟩, ints, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, p2, _⟩, conv, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, p3, _⟩, sqrt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, p4, _⟩, trunc, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, p5, _⟩, cmp, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, p6, _⟩, floats, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Pipeline.function_writeback read
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact (replace _ _ _).trans ((unbox_floats floats).trans ((unbox_float_cmp cmp).trans
    ((unbox_trunc trunc).trans ((unbox_sqrt sqrt).trans
      ((unbox_float_conv conv).trans (unbox_ints ints))))))

/-- The whole pre-pass of one row. -/
theorem scalar_pre {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : ScalarPre.Execution p q fi facts next) : ExportsWithin q p := by
  have phi : ExportsWithin phases.phiProgram p :=
    (sroa_phis phases.phis).trans ((replace _ _ _).trans
      ((fold_function phases.fold).trans (canon_cmps phases.compare)))
  exact ExportsWithin.trans (of_shape phases.install rfl)
    ((replace _ _ _).trans ((unbox phases.unbox).trans phi))

theorem peephole {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (run : opt.fold.peephole p fi facts = ok (q, next)) : ExportsWithin q p := by
  obtain ⟨_, shape⟩ := FoldDrivers.peephole_updates_one_function run
  exact of_shape shape rfl

theorem gvn {p q : ssa.SsaProgram} {fi : Usize} {n : U32}
    (run : opt.gvn.gvn p fi = ok (n, q)) : ExportsWithin q p := by
  obtain ⟨_, shape⟩ := Gvn.gvn_program_frame run
  exact of_shape shape rfl

theorem licm_round {fi : Usize} {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : FullPassSound.Licm.HoistRound fi p q fx fx') : ExportsWithin q p := by
  have prepared : ExportsWithin round.prepared p := by
    obtain ⟨_, _, _, _, _, _, shape⟩ := FullPassSound.Licm.production_preheader round.prepare
    rcases shape with ⟨_, _, _, _, _, _, _, _, _, unchanged, _⟩ | ⟨⟨appended⟩⟩
    · exact of_shape unchanged rfl
    · exact of_shape appended.result rfl
  exact ExportsWithin.trans (of_shape round.output rfl) prepared

theorem licm {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {n : U32}
    (run : opt.licm.licm p fi facts = ok (n, q, next)) : ExportsWithin q p := by
  have rounds := FullPassSound.Licm.production_licm_rounds run
  clear run
  induction rounds with
  | start => exact .refl p
  | trivialPhis _ _ _ prior => exact (replace _ _ _).trans prior
  | hoist _ round prior => exact (licm_round round).trans prior

/-- The whole post-pass of one row. -/
theorem scalar_post {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (phases : ScalarPost.Execution p q fi facts next) : ExportsWithin q p := by
  refine ExportsWithin.trans (of_shape phases.result rfl) ?_
  exact (replace _ _ _).trans ((replace _ _ _).trans ((licm phases.licm).trans
    ((replace _ _ _).trans ((gvn phases.gvn).trans (peephole phases.peephole)))))

end BeamcProofs.Opt.Extracted.ExportsKept
