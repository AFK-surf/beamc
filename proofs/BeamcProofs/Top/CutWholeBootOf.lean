import BeamcProofs.Top.CutBootOf
import BeamcProofs.RouteB.Checker.CutWholeBoot

/-!
# CUT-P-BOOT at the whole program on x86-64 (G7)

`CutWholeBoot.BootX` for a whole program whose functions are `X_g = cutCtxOf E p t g (d g)` of an
accepted `check_program_cut` (`CutFnData.Accepts` for every `g`), with `cert = certCut low p`:
each function's boot is `CutBootOf.bootContract_cutCtxOf`. With `CutWholeBoot.bootOb_whole` this
is the run-level boot of `wholeChecked` (`BootObW`).

Named premises, per function: the optimizer's facts of `X_g`'s source function (`ver`, `fits`, as
`bootAt_cutCtxOf`); per boot state (`hnat`), `youngLo ≤ heapReg` (BOOT-HEAP-TOP), which the native
boot gives (`CutBootNative.x86BootState_youngHp`).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.CutWholeBootOf

open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutBootOf

variable {World : Type}

/-- **`BootX` at `X_g = cutCtxOf … g`** (x86-64): every function's boot from its acceptance. -/
theorem bootX_cutCtxOf {low : BeamcCore.Mach.lower_rt.LowProgram}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {d : Nat → CutFnData}
    (P : WProg World) (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (hX : ∀ g, g < P.nfun → P.X g = cutCtxOf E p t g (d g))
    (hd : ∀ g, g < P.nfun → (d g).Accepts low .LinuxX86_64 mach certs sigs g)
    (harch : E.arch = BeamcProofs.Sim.MachEv.Arch.x86)
    (hPa : P.arch = E.arch) (hPp : P.prog = E.prog) (hPr : P.runtime = E.runtime)
    (hPc : P.code = E.code)
    (ver : ∀ g, g < P.nfun → BeamcProofs.Opt.Preserve.VerifiedFacts (d g).lf.ssa)
    (fits : ∀ g, g < P.nfun →
      BeamcProofs.Opt.FullPassSound.Gvn.instructionCount (d g).lf.ssa.blocks.val < 2 ^ 32)
    (hnat : ∀ (g : Nat) (s0 : BeamcProofs.Sim.MachEv.State World) (fc : BeamcProofs.Sim.MachRel.FuncCert)
      (process : Process World) (args : List FullVal), g < P.nfun →
      BeamcProofs.Sim.MachEv.Init P.arch BeamcProofs.Sim.F0.AbiWitness.abiReal P.prog g s0 →
      BeamcProofs.Sim.F0.BootOk P.arch BeamcProofs.Sim.F0.AbiWitness.abiReal P.prog P.runtime s0 fc
        process args →
      s0.proc.youngLo.toNat ≤ (s0.m.regs P.arch.heapReg).toNat) :
    BootX P BeamcProofs.Sim.F0.AbiWitness.abiReal (certCut low p) := by
  intro g s0 fc process args hg init hfc boot safe
  have hyh := hnat g s0 fc process args hg init boot
  rw [hX g hg]
  rw [hPa, hPp] at init
  rw [hPa, hPp, hPr] at boot
  rw [hPa] at hyh
  rw [hPr, hPc] at safe
  exact bootContract_cutCtxOf (hd g hg) E p t harch (ver g hg) (fits g hg) init hfc boot hyh safe

/-- `CutWholeBootRun.bootRun`'s `hcert`: `certCut` has a record only for the lowered program's
functions, so `hcert` holds at `nfun = |low.functions|`. -/
theorem certCut_lt {low : BeamcCore.Mach.lower_rt.LowProgram} {p : BeamcCore.Opt.ssa.SsaProgram}
    {g : Nat} {fc : BeamcProofs.Sim.MachRel.FuncCert} (h : (certCut low p).funcs g = some fc) :
    g < low.functions.val.length := by
  simp only [certCut, Option.map_eq_some_iff] at h
  obtain ⟨lf, hlf, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hlf).1

end BeamcProofs.Top.CutWholeBootOf
