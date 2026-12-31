import BeamcProofs.Opt.Extracted.FactCheckSoundness
import BeamcProofs.Opt.Extracted.FactLive
import BeamcProofs.Opt.Extracted.FactRoots
import BeamcProofs.Opt.FullPassSound.Fold.InstalledFacts

namespace BeamcProofs.Opt.Extracted.FactSoundness

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.FactsCheckProofs (BlockOK CallsOK Exec)
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcCore.Opt.NothrowProofs (cast_val)
open BeamcProofs.Ssa (cast_usize)
open BeamcProofs.Opt.FullPassSound.Fold (FactRoot)
open BeamcProofs.Opt.FullPassSound.Gvn (production_block_count_fits vector_index_fits)
open FactReadScope (IndexBounds)

/-- Every in-program semantic root was marked before witness installation. -/
theorem call_info_roots_cover {p : ssa.SsaProgram}
    {provided : alloc.vec.Vec opt.facts.FunctionCalls} {info : opt.facts.CallInfo}
    (rows : ∀ i : Usize, i.val < p.functions.val.length → FactCallGraph.ExactCallRow p info.calls i)
    (made : opt.facts.CallInfo.new p provided = ok info)
    {fi : Nat} (inside : fi < p.functions.val.length) (root : FactRoot p fi) :
    bmem info.roots fi = true := by
  obtain ⟨exports, onLoad, closures⟩ := FactRoots.call_info_root_bits made
  cases root with
  | exported found => exact exports _ _ _ _ found inside
  | onLoad found => exact onLoad _ found inside
  | closure source body instruction =>
    obtain ⟨i, sourceAt⟩ := List.mem_iff_getElem?.mp source
    obtain ⟨j, bodyAt⟩ := List.mem_iff_getElem?.mp body
    have iFits := vector_index_fits (List.getElem?_eq_some_iff.mp sourceAt).1
    have jFits := vector_index_fits (List.getElem?_eq_some_iff.mp bodyAt).1
    let caller : Usize := UScalar.ofNatCore i iFits
    let site : Usize := UScalar.ofNatCore j jFits
    have callerValue : caller.val = i := UScalar.ofNatCore_val_eq iFits
    have siteValue : site.val = j := UScalar.ofNatCore_val_eq jFits
    have callerInRange : caller.val < p.functions.val.length := by
      rw [callerValue]
      exact (List.getElem?_eq_some_iff.mp sourceAt).1
    obtain ⟨row, rowAt, read⟩ := rows caller callerInRange
    apply closures caller.val callerInRange row rowAt _ _ inside
    exact FactCallGraph.function_closures_cover (by simpa only [callerValue] using sourceAt)
      read site (by simpa only [siteValue] using bodyAt) ⟨_, _, instruction⟩

private theorem checked_site_live {p : ssa.SsaProgram} {info : opt.facts.CallInfo}
    {facts : opt.facts.Facts} {live : opt.util.BitSet}
    {caller row : Nat} {f : ssa.SsaFunction} {block : ssa.SsaBlock} {callee : U32}
    (bounds : IndexBounds p) (wellFormed : opt.wf.check_program p = ok (.Ok ()))
    (collected : ∀ i : Usize, i.val < p.functions.val.length → FactCallGraph.ExactCallRow p info.calls i)
    (closed : FactLive.Closed info.calls facts live) (seen : bmem live caller = true)
    (found : p.functions.val[caller]? = some f) (atBlock : f.blocks.val[row]? = some block)
    (executable : Exec facts caller row) (invokes : FactDependencies.DirectCallee block callee)
    (inProgram : callee.val < p.functions.val.length) : bmem live callee.val = true := by
  have callerInside := (List.getElem?_eq_some_iff.mp found).1
  have callerFits := vector_index_fits callerInside
  let fi : Usize := UScalar.ofNatCore caller callerFits
  have fiValue : fi.val = caller := UScalar.ofNatCore_val_eq callerFits
  have fiInside : fi.val < p.functions.val.length := by simpa only [fiValue] using callerInside
  obtain ⟨callRow, callsAt, scan⟩ := collected fi fiInside
  obtain ⟨_, cfg, _, _, _, built, _⟩ :=
    WellFormed.program_dominance_scan (index := fi) wellFormed (by simpa only [fiValue] using found)
  have blockInside := (List.getElem?_eq_some_iff.mp atBlock).1
  have blockFits := vector_index_fits blockInside
  let slot : Usize := UScalar.ofNatCore row blockFits
  have slotValue : slot.val = row := UScalar.ofNatCore_val_eq blockFits
  have calleeFound := collected (UScalar.cast .Usize callee) (by simpa only [cast_usize] using inProgram)
  have calleeRange : callee.val < info.calls.val.length := by
    obtain ⟨other, read, _⟩ := calleeFound
    simpa only [cast_usize] using (List.getElem?_eq_some_iff.mp read).1
  have fiNarrow : (UScalar.cast .U32 fi).val = caller := by
    rw [cast_val .U32 fi (fiInside.le.trans bounds.functions), fiValue]
  have slotNarrow : (UScalar.cast .U32 slot).val = row := by
    have fit : slot.val < 2 ^ 32 := by
      rw [slotValue]
      exact blockInside.trans (production_block_count_fits built)
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt fit, slotValue]
  have coverage := (FactCallGraph.function_calls_cover (by simpa only [fiValue] using found) scan).2
    slot block (by simpa only [slotValue] using atBlock) callee invokes
  apply closed (UScalar.cast .U32 fi) callRow
    (by simpa only [fiNarrow, fiValue] using callsAt)
    (by simpa only [fiNarrow] using seen) (UScalar.cast .U32 slot) callee coverage calleeRange
  simpa only [fiNarrow, slotNarrow] using executable

/-- The liveness relation used by the FullSsa consumer is covered by the
actual checker bitmap. Cleanup keeps the executable rows used by the relation. -/
theorem live_sound {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} {run : opt.facts.CheckRun}
    (bounds : IndexBounds p) (wellFormed : opt.wf.check_program p = ok (.Ok ()))
    (checker : CheckerRun p w run facts) :
    ∀ fi, FullPassSound.Fold.FactLive p facts fi → bmem run.live fi = true := by
  obtain ⟨calls, info, _, _, _, start, cleaned, collected, created, _, _, _, initialized, drained,
    cleanup, rfl⟩ := checker
  have rows := (FactCallGraph.call_info_rows (FactCallGraph.check_calls_exact collected) created).1
  obtain ⟨initialInfo, initialFacts, initialClosed, roots⟩ :=
    FactLive.initial_closed (fun i inside => cast_val .U32 i (inside.le.trans bounds.functions)) initialized
  have initial : FactLive.Closed start.info.calls start.facts start.live := by
    simpa only [initialInfo, initialFacts] using initialClosed
  obtain ⟨_, closed, grown⟩ := FactLive.finish_closed initial drained
  have finalClosed : FactLive.Closed info.calls run.facts run.live := by
    simpa only [initialInfo] using closed
  have sameExec := (FactValidation.finish_cleanup_claims cleanup).2.1
  intro fi live
  induction live with
  | root inside root => exact grown _ (roots _ inside (call_info_roots_cover rows created inside root))
  | direct _ caller block executable call inRange ih =>
    obtain ⟨k, instructionAt⟩ := List.mem_iff_getElem?.mp call
    obtain ⟨instructionInside, instructionEq⟩ := List.getElem?_eq_some_iff.mp instructionAt
    exact checked_site_live bounds wellFormed rows finalClosed ih caller block
      (by simpa only [Exec, sameExec] using executable) (.inl ⟨k, instructionInside, _, _, _, instructionEq⟩) inRange
  | tail _ caller block executable call inRange ih =>
    exact checked_site_live bounds wellFormed rows finalClosed ih caller block
      (by simpa only [Exec, sameExec] using executable) (.inr ⟨_, call⟩) inRange

/-- The existing FullSsa liveness predicate suffices to obtain the production
block and call certificates directly. -/
theorem live_block_sound {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} (bounds : IndexBounds p)
    (wellFormed : opt.wf.check_program p = ok (.Ok ()))
    (checked : opt.facts.check p w = ok facts)
    {id : U32} {row : Usize} {f : ssa.SsaFunction} {blk : ssa.SsaBlock}
    (live : FullPassSound.Fold.FactLive p facts id.val)
    (function : p.functions.val[id.val]? = some f)
    (block : f.blocks.val[row.val]? = some blk) (executable : Exec facts id.val row.val) :
    CallsOK p id.val blk facts ∧
      (bmem facts.accepted id.val = true → ∃ defs, opt.cfg.def_sites f = ok defs ∧
        BlockOK p id.val blk defs.deref facts) := by
  obtain ⟨_, trace, sound⟩ := check_sound bounds wellFormed checked
  exact sound id row f blk (live_sound bounds wellFormed trace id.val live) function block executable

end BeamcProofs.Opt.Extracted.FactSoundness
