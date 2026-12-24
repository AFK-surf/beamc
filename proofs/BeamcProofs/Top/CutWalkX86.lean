import BeamcProofs.Top.CutHeapAhead
import BeamcProofs.Top.GuardRunsCutX86

/-!
# What the guard takes of a CUT build's runs (CUT-P-GUARD; LV)

`walkX86_of_followed`: the premise `WalkX86` of `CutGuardX86.guardRunsX86_of_walk` (K2), from the followed whole program
at every finished encoding (`CutFollowedProg.followedProg_of`), the way `CutHeapAhead.heapAheadX86_of_followed` gives
`HeapAheadX86`: a boot split point is a boot state of the followed run (`CutFollowBoot.boot_of_machBoot`), and
`followed` gives `WalkAt` there. The other premises are those of `CutMachBoot.machBoot_wiring_cut` (facts of the run's
stages).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.CutWalkX86

open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open BeamcProofs.RouteB.Checker.FollowRun (Boot)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf (certCut)
open BeamcProofs.Top.CutGuardX86 (WalkAt WalkX86)
open BeamcProofs.Top.CutHeapAhead (FollowedProg)

variable {World : Type}

/-- **`WalkX86` of a CUT build**, from the followed program at every finished encoding. -/
theorem walkX86_of_followed {obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {st : Stages} {bootRet : BitVec 64} {literals : ConstArea} {Pr : Process World → Prop}
    (followed : ∀ (final out : BeamcCore.Verify.encode.CompiledProgram)
      (w : BeamcCore.Verify.encode.EncodeWitness) sites steps rets,
      EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
      ∀ lowered : FullSsa.Program,
        programExt (lowOf st) (linkExternal model.link) (some st.funIndex) = some lowered →
        0 < st.mach.functions.val.length →
        ∃ P row sigs, FollowedProg (instX86 st (Image.ofProgram final) out w steps bootRet literals
          (directBifKey obj) model.link.dataAddr) model.runtime lowered (certCut st.low (lowOf st)) Pr P
          row sigs ∧
          ∀ s0 σ0, Boot P abiReal (certCut st.low (lowOf st)) s0 σ0 → Pr σ0.process →
            WalkAt (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
              model.link.dataAddr) model.runtime s0)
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
      Narrow.EntryParamsTerm fc) :
    WalkX86 obj model st bootRet literals Pr := by
  intro final out w sites steps rets enc call process s0 lowered point pr built entered safe mb
  obtain ⟨g, hg, -⟩ := mb.init
  obtain ⟨P, row, sigs, F, W⟩ := followed final out w sites steps rets enc lowered built
    (Nat.zero_lt_of_lt (machFuncOfExport_lt hg))
  have wired := CutMachBoot.machBoot_wiring_cut (runtime := model.runtime) built ids sameLen selId lowExports
    machExports exportArity ne terms call process s0 mb point entered
  have ret : (P.X s0.func).f.ret_types.val = [.Term] := by
    obtain ⟨_, fc, -, hfc, -⟩ := wired
    exact F.ret _ (F.funcs _ fc hfc)
  exact W s0 _ (CutFollowBoot.boot_of_machBoot F.arch F.prog mb (by rw [F.runtime]; exact wired)
    (by rw [F.runtime, F.code]; exact safe) ret) pr

end BeamcProofs.Top.CutWalkX86
