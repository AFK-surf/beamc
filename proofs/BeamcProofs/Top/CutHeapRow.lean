import BeamcProofs.Top.CutEntryTerms
import BeamcProofs.Top.CutExportArity
import BeamcProofs.Top.CutFollowedProg
import BeamcProofs.Top.CutFront
import BeamcProofs.Top.CutWalkX86
import BeamcProofs.Top.EntryLink

/-!
# `composeCut_of`'s heap and guard premises at a CUT run (CUT-HEAP-BUMP, CUT-P-GUARD; P3)

`heapAheadX86_cut` and `guardRunsX86_cut` have the shape of `composeCut_of`'s `hheap` and `hguard`
(`Top/ComposeCut.lean`): from a CUT run, the loader clause and `FetchApartAtBoot`, at the processes the model
boots, and nothing else.

* `bootFacts_of_run`: the stage premises of `CutMachBoot.machBoot_wiring_cut`, from the run;
* `followed_of_run`: `CutFollowedProg.followedProg_of` at the run, its runtime and loader premises from `LoadsImageX86`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutHeapRow

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.FollowRun (Boot)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg BeamcProofs.Top.CutInst
open BeamcProofs.Top.CutFollowedProg (followedProg_of_cut)
open BeamcProofs.Top.CutGuardX86 (WalkAt WalkX86 check_of_compileSpec guardRunsX86_of_walk)
open BeamcProofs.Top.CutHeapAhead (FollowedProg heapAheadX86_of_followed)

variable {World : Type}

/-- **The stage premises of `CutMachBoot.machBoot_wiring_cut`**. -/
structure BootFacts (st : Stages) : Prop where
  ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st)
  sameLen : st.mach.functions.val.length = st.low.functions.val.length
  selId : ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
    st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf → mf.id = lf.ssa.id
  lowExports : st.low.exports = st.optimized.exports
  machExports : st.mach.exports = st.low.exports
  exportArity : ∀ e ∈ st.low.exports.val, ∀ (g : Nat) (lf : lower_rt.LowFunction) (b0 : ssa.SsaBlock),
    st.low.functions.val[g]? = some lf →
    lf.ssa.id = e.2.2.2 → lf.ssa.blocks.val[0]? = some b0 → e.2.2.1.val = b0.params.val.length
  ne : ∀ (g : Nat) (lf : lower_rt.LowFunction), st.low.functions.val[g]? = some lf → lf.ssa.blocks.val ≠ []
  terms : ∀ (g : Nat) (fc : FuncCert), (certCut st.low (lowOf st)).funcs g = some fc → Narrow.EntryParamsTerm fc

/-- A CUT run has them: the ids and the export tables from the stages, the rest from the accepted check. -/
theorem bootFacts_of_run {prod : Production} {raw : List (Slice Std.U8)} {wit : witness.ProgramWitness}
    {st : Stages} {img : Image} (run : CertifiedRunCut prod raw .LinuxX86_64 wit st img) : BootFacts st := by
  obtain ⟨_, _, _, cs, -, -⟩ := run
  obtain ⟨fi, h⟩ := check_of_compileSpec cs certified_cutMode cutSwitch_cutMode
  obtain ⟨-, len, hdr⟩ := CutHeader.cut_header_of_cut h rfl
  have ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st) := cs.functionIds
  have lowIds : ∀ (g : Nat) (lf : lower_rt.LowFunction), st.low.functions.val[g]? = some lf →
      lf.ssa.id.val = g := by
    intro g lf hlf
    refine ids g lf.ssa ?_
    rw [lowOf_functions]
    simp [fnsOf, hlf]
  refine ⟨ids, len.symm, fun g mf lf hmf hlf => ?_, lower_exports cs.lowered, select_exports cs.selected,
    CutExportArity.export_arity_of_cut h rfl lowIds,
    CutEntryTerms.ne_of_compileSpec cs certified_cutMode cutMode_lowerRt,
    CutEntryTerms.terms_of_compileSpec cs certified_cutMode cutMode_lowerRt⟩
  obtain ⟨hg, rfl⟩ := List.getElem?_eq_some_iff.mp hmf
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hlf
  exact (hdr g hg hl).1

/-- **The followed program of a CUT run** at every finished encoding, at the processes where R-RT-FETCH-APART and
explicit `Runtime.Sync` (with explicit `drainPrefix`) hold. -/
theorem followed_of_run {prod : Production} {raw : List (Slice Std.U8)} {wit : witness.ProgramWitness}
    {st : Stages} {img obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (run : CertifiedRunCut prod raw .LinuxX86_64 wit st img)
    (env : LoadsImageX86 model funs bootRet literals) (agrees : DriverAgrees obj img) :
    ∀ (final out : BeamcCore.Verify.encode.CompiledProgram) (w : BeamcCore.Verify.encode.EncodeWitness)
      sites steps rets, EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
      ∀ lowered : FullSsa.Program,
        programExt (lowOf st) (linkExternal model.link) (some st.funIndex) = some lowered →
        0 < st.mach.functions.val.length →
        ∃ P row sigs, FollowedProg (instX86 st (Image.ofProgram final) out w steps bootRet literals
          (directBifKey obj) model.link.dataAddr) model.runtime lowered (certCut st.low (lowOf st))
          drainPrefix
          (fun process => model.runtime.F0FetchApart process.pid model.link.names ∧
            model.runtime.Sync process.pid (fun m f a => F0Commutes (model.link.names.getD m "") (model.link.names.getD f "") a) drainPrefix)
          P row sigs ∧
          ∀ s0 σ0, Boot P abiReal (certCut st.low (lowOf st)) s0 σ0 →
            model.runtime.F0FetchApart σ0.process.pid model.link.names →
            model.runtime.Sync σ0.process.pid (fun m f a => F0Commutes (model.link.names.getD m "") (model.link.names.getD f "") a) drainPrefix →
            (∀ τ : BeamcProofs.Top.Traj (BeamcProofs.RouteB.Checker.CutWholeRuns.edgeW P abiReal) s0,
              BeamcProofs.RouteB.Checker.CutWholeSync.SafeFromWCut
                (BeamcProofs.RouteB.Checker.FollowRun.selfProg τ) abiReal
                (BeamcProofs.RouteB.Checker.FollowRun.selfRun τ) drainPrefix σ0) →
            WalkAt (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
              model.link.dataAddr) model.runtime s0 := by
  have litSees := litSeesOfRun_of_cut run agrees env.linkData env.litLoaded
  have litPtr := litPtrOfRun_of_cut run agrees env.linkData env.litLoaded
  obtain ⟨_, _, _, cs, -, _, hfin, rfl, linked⟩ := run
  rw [certified_cutMode] at hfin
  intro final out w sites steps rets enc lowered built pos
  exact followedProg_of_cut cs cutSwitch_cutMode enc built pos env.loads env.bifTable env.interned env.arrivals
    litSees litPtr hfin linked agrees env.lambdas

/-- **CUT-HEAP-BUMP at a CUT run** (`composeCut_of`'s `hheap`). -/
theorem heapAheadX86_cut {prod : Production} {raw : List (Slice Std.U8)} {wit : witness.ProgramWitness}
    {st : Stages} {img obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (run : CertifiedRunCut prod raw .LinuxX86_64 wit st img)
    (env : LoadsImageX86 model funs bootRet literals) (agrees : DriverAgrees obj img)
    (law : FetchApartAtBoot model) (sync : SyncAtBoot model drainPrefix)
    (safeCutAt : ∀ (final out : BeamcCore.Verify.encode.CompiledProgram)
      (w : BeamcCore.Verify.encode.EncodeWitness) sites steps rets,
      EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
      ∀ (call : Opt.FullPassSound.ExportedCall) process (lowered : FullSsa.Program) point,
        (∃ call native, model.boot obj call process native) →
        programExt (lowOf st) (linkExternal model.link) (some st.funIndex) = some lowered →
        call.entry lowered = some point →
        SafeFromCut (BeamcProofs.RouteB.Checker.FollowCut.lowCut model.runtime
          (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
            model.link.dataAddr).prog.f0Adm drainPrefix lowered)
          (FullSsa.step model.runtime lowered) (State.initial point process call.args)) :
    HeapAheadX86 obj model st bootRet literals fun process => ∃ call native, model.boot obj call process native := by
  have B := bootFacts_of_run run
  refine HeapAheadX86.mono (heapAheadX86_of_followed (drainPrefix := drainPrefix)
    (fun final out w sites steps rets enc lowered built pos => ?_)
    B.ids B.sameLen B.selId B.lowExports B.machExports B.exportArity B.ne B.terms
    (fun final out w sites steps rets enc call process lowered point pr built entered =>
      safeCutAt final out w sites steps rets enc call process lowered point pr.1 built entered))
    fun process ⟨call, native, b⟩ => ⟨law call process native b, sync call process native b⟩
  obtain ⟨P, row, sigs, F, -⟩ := followed_of_run run env agrees final out w sites steps rets enc lowered built pos
  exact ⟨P, row, sigs, F⟩

/-- **CUT-P-GUARD at a CUT run** (`composeCut_of`'s `hguard`). -/
theorem guardRunsX86_cut {prod : Production} {raw : List (Slice Std.U8)} {wit : witness.ProgramWitness}
    {st : Stages} {img obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (run : CertifiedRunCut prod raw .LinuxX86_64 wit st img)
    (env : LoadsImageX86 model funs bootRet literals) (agrees : DriverAgrees obj img)
    (law : FetchApartAtBoot model) (sync : SyncAtBoot model drainPrefix)
    (safeCutAt : ∀ (final out : BeamcCore.Verify.encode.CompiledProgram)
      (w : BeamcCore.Verify.encode.EncodeWitness) sites steps rets,
      EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
      ∀ (call : Opt.FullPassSound.ExportedCall) process (lowered : FullSsa.Program) point,
        (∃ call native, model.boot obj call process native) →
        programExt (lowOf st) (linkExternal model.link) (some st.funIndex) = some lowered →
        call.entry lowered = some point →
        SafeFromCut (BeamcProofs.RouteB.Checker.FollowCut.lowCut model.runtime
          (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
            model.link.dataAddr).prog.f0Adm drainPrefix lowered)
          (FullSsa.step model.runtime lowered) (State.initial point process call.args)) :
    GuardRunsX86 obj model st bootRet literals fun process => ∃ call native, model.boot obj call process native := by
  have B := bootFacts_of_run run
  exact GuardRunsX86.mono (guardRunsX86_of_walk run (CutWalkX86.walkX86_of_followed
    (fun final out w sites steps rets enc lowered built pos => by
      obtain ⟨P, row, sigs, F, W⟩ := followed_of_run run env agrees final out w sites steps rets enc lowered built pos
      exact ⟨P, row, sigs, F, fun s0 σ0 b ⟨apart, sync'⟩ sc => W s0 σ0 b apart sync' sc⟩)
    B.ids B.sameLen B.selId B.lowExports B.machExports B.exportArity B.ne B.terms
    (fun final out w sites steps rets enc call process lowered point pr built entered =>
      safeCutAt final out w sites steps rets enc call process lowered point pr.1 built entered)))
    fun process ⟨call, native, b⟩ => ⟨law call process native b, sync call process native b⟩

end BeamcProofs.Top.CutHeapRow
