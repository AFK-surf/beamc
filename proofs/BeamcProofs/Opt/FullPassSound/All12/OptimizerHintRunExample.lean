import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Driver
import BeamcProofs.Opt.Extracted.SroaDualAbiStaticStage
import BeamcProofs.Opt.Extracted.KernelEvalHelpers

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.OptimizerHintExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Extracted
open InlineAndTco InlineAndTco.TailCall
open RealOptimizeProgram (emptyProgramWitness)
open BeamcProofs.Ssa (bind_eq_ok)
open KernelEval

private def rejectedHint : witness.FuncTypeWitness :=
  ⟨1#u32, true, alloc.vec.Vec.from [.I64] (by scalar_tac),
    alloc.vec.Vec.from [.Term] (by scalar_tac)⟩

def planWithHint : witness.ProgramWitness :=
  { emptyProgramWitness with
    type_hints := alloc.vec.Vec.from [rejectedHint] (by scalar_tac) }

private theorem no_specialization {p : ssa.SsaProgram} (room : p.functions.val.length = 1)
    (facts : opt.facts.Facts) (done : opt.util.BitSet) :
    opt.dualabi.dual_abi p facts planWithHint.type_hints.deref done =
      ok (alloc.vec.Vec.new _, p, facts, done) := by
  have len : planWithHint.type_hints.deref.len = 1#usize := rfl
  have atFirst : planWithHint.type_hints.deref.index_usize 0#usize = ok rejectedHint := by
    unfold planWithHint
    exact k_vec_deref_idx0 _ _ _
  have inside : (0#usize : Usize) < 1#usize := by decide
  have finished : ¬(1#usize : Usize) < 1#usize := by decide
  have outOfRange : ¬(1#usize : Usize) < p.functions.len := by
    change ¬ 1 < p.functions.val.length
    omega
  have cast : UScalar.cast .Usize rejectedHint.func = 1#usize := k_cast_u32_usize _ _ rfl
  have inc : (0#usize : Usize) + 1#usize = ok 1#usize := k_add_usize _ _ _ rfl
  let ws := planWithHint.type_hints.deref
  let specs := alloc.vec.Vec.new opt.dualabi.Spec
  have step : opt.dualabi.dual_abi_loop.body ws p facts done specs 0#usize =
      ok (.cont (p, facts, done, specs, 1#usize)) := by
    simp only [opt.dualabi.dual_abi_loop.body, ws, len, ite_eq_left inside, atFirst, lift, bind_ok, cast,
      ite_eq_right outOfRange, inc]
    rfl
  have stop : opt.dualabi.dual_abi_loop.body ws p facts done specs 1#usize =
      ok (.done (specs, p, facts, done)) := by
    simp only [opt.dualabi.dual_abi_loop.body, ws, len, ite_eq_right finished]
  unfold opt.dualabi.dual_abi opt.dualabi.dual_abi_loop
  rw [loop.eq_1]
  change Std.bind (opt.dualabi.dual_abi_loop.body ws p facts done specs 0#usize) _ = _
  rw [step, bind_ok]
  change opt.dualabi.dual_abi_loop p facts ws done specs 1#usize = _
  unfold opt.dualabi.dual_abi_loop
  rw [loop.eq_1]
  change Std.bind (opt.dualabi.dual_abi_loop.body ws p facts done specs 1#usize) _ = _
  rw [stop, bind_ok]

theorem begin_with_hint : opt.opt_begin_checked tcoBeforeProg planWithHint = ok begun := by
  exact beginEval

private theorem finish_with_hint :
    opt.opt_finish stable tcoBeforeProg planWithHint = ok (tcoAfterProg, tcoExpectedStats) := by
  exact finishEval

theorem replace_with_hint : opt.opt_sroa_dualabi converted planWithHint = ok converted := by
  have original := replaceEval
  have active : opt.skip converted = ok false := rfl
  unfold opt.opt_sroa_dualabi at original ⊢
  simp only [active, bind_ok, Bool.false_eq_true, ite_false] at original ⊢
  obtain ⟨visited, init, original⟩ := (bind_eq_ok _ _ _).mp original
  rw [init, bind_ok]
  obtain ⟨⟨count, mid, facts, marked, wrappers⟩, scanned, original⟩ := (bind_eq_ok _ _ _).mp original
  have newScan : opt.sroa.sroa converted.p converted.fx planWithHint.sroa_returns.deref visited
      (alloc.vec.Vec.new _) = ok (count, mid, facts, marked, wrappers) := scanned
  rw [newScan, bind_ok]
  change Std.bind
    (opt.opt_sroa_dualabi_loop0 mid converted.origin wrappers converted.p.functions.len 0#usize) _ = _
      at original ⊢
  obtain ⟨⟨atoms, functions, exports, literals, onLoad, records, origin⟩, tracked, original⟩ :=
    (bind_eq_ok _ _ _).mp original
  rw [tracked, bind_ok]
  let adjusted : ssa.SsaProgram := ⟨atoms, functions, exports, literals, onLoad, records⟩
  change Std.bind (opt.dualabi.dual_abi adjusted facts emptyProgramWitness.type_hints.deref marked) _ = _
    at original
  change Std.bind (opt.dualabi.dual_abi adjusted facts planWithHint.type_hints.deref marked) _ = _
  have noHints : emptyProgramWitness.type_hints.deref.val = [] := rfl
  have zero : opt.dualabi.dual_abi adjusted facts emptyProgramWitness.type_hints.deref marked =
      ok (alloc.vec.Vec.new _, adjusted, facts, marked) := DualAbi.no_type_hints noHints
  rw [zero, bind_ok] at original
  have sameProgram : adjusted = converted.p := by
    obtain ⟨_, _, _, seq⟩ := Sroa.production_sequence scanned
    have midSame := seq.empty (show emptyProgramWitness.sroa_returns.deref.val = [] from rfl)
    have outside : ¬ converted.p.functions.len < converted.p.functions.len := lt_irrefl _
    rw [midSame] at tracked
    unfold opt.opt_sroa_dualabi_loop0 at tracked
    rw [loop.eq_1] at tracked
    simp only [opt.opt_sroa_dualabi_loop0.body, ite_eq_right outside, bind_ok] at tracked
    have tables := congrArg
      (fun (rows : alloc.vec.Vec String × alloc.vec.Vec ssa.SsaFunction ×
        alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId) × alloc.vec.Vec ssa.LitNode ×
        alloc.vec.Vec ssa.FuncId × alloc.vec.Vec ssa.SsaRecordDef × alloc.vec.Vec U32) =>
          (⟨rows.1, rows.2.1, rows.2.2.1, rows.2.2.2.1, rows.2.2.2.2.1, rows.2.2.2.2.2.1⟩ :
            ssa.SsaProgram)) (ok_injective tracked)
    exact tables.symm
  have same := no_specialization (p := adjusted)
    (by rw [sameProgram]; rfl) facts marked
  rw [same, bind_ok]
  exact original

/-- The real driver visits a nonempty hint list and adopts the rewritten
tail call. The hint names a function outside the table. -/
theorem run_with_hint :
    opt.optimize_program_with_stats tcoBeforeProg planWithHint =
      ok (.Ok (tcoAfterProg, tcoExpectedStats)) := by
  have firstCheck : opt.opt_checkpoint folded = ok folded :=
    OptimizerFixture.checkpointOfCheck checkInput
  have secondCheck : opt.opt_checkpoint converted = ok converted :=
    OptimizerFixture.checkpointOfCheck checkConverted
  have active : opt.rounds_enabled prepared = ok true := by
    have skip : opt.skip prepared = ok false := rfl
    simp only [opt.rounds_enabled, skip, bind_ok]
    rfl
  exact OptimizerFixture.optimizeProgramOfStages checkInput begin_with_hint foldEval firstCheck
    tcoEval secondCheck replace_with_hint secondCheck prepareEval active roundsEval finish_with_hint

end BeamcProofs.Opt.FullPassSound.OptimizerHintExample
