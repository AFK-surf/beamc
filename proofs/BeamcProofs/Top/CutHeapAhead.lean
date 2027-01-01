import BeamcProofs.RouteB.Checker.FollowStubCut
import BeamcProofs.RouteB.Checker.HeapAheadRun
import BeamcProofs.Top.CutFollowBoot
import BeamcProofs.Top.NativeAheadInstX86

/-!
# The heap register's bound at a CUT build's boot (CUT-HEAP-BUMP; P3)

`heapAheadX86_of_followed`: the premise `HeapAheadX86` of the native hop, from

* `FollowedProg`: the whole program is the instance's, with the static facts and what its followed runs owe
  (`FollowStub.RunsOwe`): the premises of `HeapAheadRun.x86HeapAhead_run`, for the composition to give (CUT-SELHOP);
* the premises of `CutMachBoot.machBoot_wiring_cut` (facts of the run's stages, `CUT_SWITCH`).

Nothing is asked for the heap register alone.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.CutHeapAhead

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.FollowRun (Boot)
open BeamcProofs.RouteB.Checker.FollowStub (RunsOwe)
open BeamcProofs.RouteB.Checker.FollowStubCut (RunsOweCut memOwe_all_cut)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf (certCut)

variable {World : Type}

/-- **The whole program `P` is the instance `i`'s**, and what every CUT run it follows from a boot state owes, at the
processes `Pr` (the premises on the runtime at the booted process's pid). -/
structure FollowedProg (i : MachEvInst) (runtime : Runtime World) (lowered : FullSsa.Program) (cert : MachRel.Cert)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Pr : Process World → Prop) (P : WProg World) (row : MachEv.AbiRow) (sigs : Sigs) : Prop where
  arch : P.arch = i.arch
  prog : P.prog = i.prog
  tbl : P.tbl = i.tbl World
  runtime : P.runtime = runtime
  code : P.code = lowered
  stat : ∀ cm ma pw, ProgStat (withProph P cm ma pw) i.abi row sigs
  ulens : ∀ L ∈ P.ulens, 0 < L
  ulensNe : ∃ L, L ∈ P.ulens
  bootX : BootX P i.abi cert
  funcs : ∀ g fc, cert.funcs g = some fc → g < P.nfun
  owes : ∀ s0 σ0, Boot P i.abi cert s0 σ0 → Pr σ0.process → RunsOweCut P i.abi drainPrefix row σ0 s0

/-- **`X86HeapAhead` at a process start** of an instance the followed program is about. `wired` is as in
`CutFollowBoot.boot_of_machBoot`. -/
theorem x86HeapAhead_of_followed {i : MachEvInst} {runtime : Runtime World} {lowered : FullSsa.Program}
    {cert : MachRel.Cert}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {Pr : Process World → Prop} {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs}
    (F : FollowedProg i runtime lowered cert drainPrefix Pr P row sigs) (x86 : i.arch = MachEv.Arch.x86)
    {g : Nat} {args : List FullVal} {process : Process World} {s0 : MachEv.State World}
    {point : Point} (pr : Pr process) (mb : MachBootAt i g args process s0)
    (wired : ∃ f fc, Init i.arch i.abi i.prog f s0 ∧ cert.funcs s0.func = some fc ∧
      BootOk i.arch i.abi i.prog runtime s0 fc process args ∧ point = ⟨fc.modAtom, fc.base⟩)
    (safe : SafeFrom (FullSsa.step runtime lowered) (State.initial point process args))
    (safeCut : ∀ τ : Traj (BeamcProofs.RouteB.Checker.CutWholeRuns.edgeW P i.abi) s0,
      BeamcProofs.RouteB.Checker.CutWholeSync.SafeFromWCut (BeamcProofs.RouteB.Checker.FollowRun.selfProg τ)
        i.abi (BeamcProofs.RouteB.Checker.FollowRun.selfRun τ) drainPrefix (State.initial point process args)) :
    X86HeapAhead i.abi i.prog (i.tbl World) runtime s0 := by
  have b : Boot P i.abi cert s0 (State.initial point process args) :=
    CutFollowBoot.boot_of_machBoot F.arch F.prog mb (by rw [F.runtime]; exact wired)
      (by rw [F.runtime, F.code]; exact safe)
  have mo := memOwe_all_cut (BeamcProofs.SsaSym.W.Reads.ofState s0.m)
    F.stat F.ulens F.ulensNe F.bootX F.funcs b (F.owes _ _ b pr) safeCut
  have h := BeamcProofs.RouteB.Checker.HeapAheadRun.heapAhead_of_memOwe b mo
  rw [F.arch.trans x86] at h
  have hx := BeamcProofs.Top.NativeHeapAheadCutX86.x86HeapAhead_of_guard h
  rw [F.prog, F.tbl, F.runtime] at hx
  exact hx

/-- **CUT-HEAP-BUMP** (`HeapAheadX86`) of a CUT build, from the followed program at every finished encoding. The
program has a function (`CutProg.exists_data`'s `pos`): the boot entered one. -/
theorem heapAheadX86_of_followed {obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {st : Stages} {bootRet : BitVec 64} {literals : ConstArea}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {Pr : Process World → Prop}
    (followed : ∀ (final out : BeamcCore.Verify.encode.CompiledProgram)
      (w : BeamcCore.Verify.encode.EncodeWitness) sites steps rets,
      EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
      ∀ lowered : FullSsa.Program,
        programExt (lowOf st) (linkExternal model.link) (some st.funIndex) = some lowered →
        0 < st.mach.functions.val.length →
        ∃ P row sigs, FollowedProg (instX86 st (Image.ofProgram final) out w steps bootRet literals
          (directBifKey obj) model.link.dataAddr) model.runtime lowered (certCut st.low (lowOf st))
          drainPrefix Pr P row sigs)
    (ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st))
    (sameLen : st.mach.functions.val.length = st.low.functions.val.length)
    (selId : ∀ (g : Nat) (mf : mach.PhysMachFunction) (lf : lower_rt.LowFunction),
      st.mach.functions.val[g]? = some mf → st.low.functions.val[g]? = some lf → mf.id = lf.ssa.id)
    (lowExports : st.low.exports = st.optimized.exports)
    (machExports : st.mach.exports = st.low.exports)
    (exportArity : ∀ e ∈ st.low.exports.val, ∀ (g : Nat) (lf : lower_rt.LowFunction) (b0 : ssa.SsaBlock),
      st.low.functions.val[g]? = some lf →
      lf.ssa.id = e.2.2.2 → lf.ssa.blocks.val[0]? = some b0 → e.2.2.1.val = b0.params.val.length)
    (ne : ∀ (g : Nat) (lf : lower_rt.LowFunction), st.low.functions.val[g]? = some lf →
      lf.ssa.blocks.val ≠ [])
    (terms : ∀ (g : Nat) (fc : FuncCert), (certCut st.low (lowOf st)).funcs g = some fc →
      Narrow.EntryParamsTerm fc)
    (safeCutAt : ∀ (final out : BeamcCore.Verify.encode.CompiledProgram)
      (w : BeamcCore.Verify.encode.EncodeWitness) sites steps rets,
      EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
      ∀ (call : Opt.FullPassSound.ExportedCall) process (lowered : FullSsa.Program) point, Pr process →
        programExt (lowOf st) (linkExternal model.link) (some st.funIndex) = some lowered →
        call.entry lowered = some point →
        SafeFromCut (BeamcProofs.RouteB.Checker.FollowCut.lowCut model.runtime
          (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
            model.link.dataAddr).prog.f0Adm drainPrefix lowered)
          (FullSsa.step model.runtime lowered) (State.initial point process call.args)) :
    HeapAheadX86 obj model st bootRet literals Pr := by
  intro final out w sites steps rets enc call process s0 lowered point pr built entered safe mb
  obtain ⟨g, hg, start⟩ := mb.startsAt
  obtain ⟨P, row, sigs, F⟩ := followed final out w sites steps rets enc lowered built
    (Nat.zero_lt_of_lt (machFuncOfExport_lt hg))
  have sc := safeCutAt final out w sites steps rets enc call process lowered point pr built entered
  exact x86HeapAhead_of_followed F rfl pr start
    (CutMachBoot.machBoot_wiring_cut built ids sameLen selId lowExports machExports exportArity ne terms
      call process s0 mb point entered) safe
    (fun τ => by
      intro n tr s seg
      have hrel : (BeamcProofs.RouteB.Checker.CutWhole.semWCut
          (BeamcProofs.RouteB.Checker.FollowRun.selfProg τ)
          (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
            model.link.dataAddr).abi
          (BeamcProofs.RouteB.Checker.FollowRun.selfRun τ) drainPrefix).srcStep =
        BeamcProofs.RouteB.Checker.FollowCut.lowCut model.runtime
          (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
            model.link.dataAddr).prog.f0Adm drainPrefix lowered := by
        funext σ ev σ'
        simp [BeamcProofs.RouteB.Checker.FollowRun.selfProg, BeamcProofs.RouteB.Checker.CutWholeBootRun.withProph,
          BeamcProofs.RouteB.Checker.CutWhole.semWCut, BeamcProofs.RouteB.Checker.CutWhole.semW,
          BeamcProofs.RouteB.Checker.CutWhole.semM, BeamcProofs.RouteB.Checker.machSem,
          BeamcProofs.RouteB.Checker.FollowCut.lowCut, F.runtime, F.prog, F.code]
      rw [hrel] at seg
      have hok := sc n tr s seg
      change FullSsa.step P.runtime P.code s ≠ .stuck
      rw [F.runtime, F.code]
      exact hok)

end BeamcProofs.Top.CutHeapAhead
