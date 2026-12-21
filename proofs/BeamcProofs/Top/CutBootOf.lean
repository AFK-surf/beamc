import BeamcProofs.Top.CutCtxOf
import BeamcProofs.RouteB.Checker.CutBootNative

/-!
# Rule 12 at `X_g` (CUT-P-BOOT's per-function boot, G7; Draft)

`CutBoot.bootAt_cut_ctx` at the function `X_g = cutCtxOf … g` of an accepted `check_program_cut` on
x86-64, with every premise it names discharged from the acceptance or the boot state:

* `acc` — `CutFnData.Accepts.listed`;
* `link` — BOOT-FCLINK, `fcLink_cutCtxOf` (`fc = certCut.funcs g`);
* `ea` — `entryAbiCtx_cutCtxOf` (left: `VerifiedFacts`, `fits`, whole-program facts of the
  optimizer's checks, `rechecked`);
* `bootCtx` — `CutBootNative.bootCtxArgs_of_fits` from the call's arity (`hargs : args.length ≤
  |cArgs|`). Its only source is SCOPE_REJECT NARROW (2) (`check_narrow` refuses functions with more
  than 6 parameters); the native boot's `exports` bound no longer gives it (≤ 256 since #2045), and the
  cut route's `cut_args_fit` admits `6 + 16`. Widening NARROW (2) moves it to BOOT-ARGS-IN-REGS /
  CUT-NPARAMS (the `ctx`-word arguments).
* `hrg` — `entryRegions_real`: `hyh` (BOOT-HEAP-TOP, `CutBootNative.x86BootState_youngHp` at the
  native boot), and **ENTRY-STACK-WINDOW on x86-64** (`hlo0` / `hhi`): `cut_abi` on x86-64 sets
  `stack_lo = frame_size + 32 ≥ 0` and `stack_hi = 8 = raPush` (`cut_abi_stack_x86`).

The remaining premises are the boot state's (`Init`, `BootOk`, `SafeFrom`, `hyh`, the arity),
which the composition takes from the native boot (`x86BootState`). When #1986 lands, `bootAt_cut_ctx`
takes the walk trace (`T`, `hT`); this lemma passes them through.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutBootOf

open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutBoot
open BeamcProofs.Top.CutCtxOf

variable {World : Type}

/-- **ENTRY-STACK-WINDOW on x86-64**: `cut_abi`'s stack window is `[-(frame_size + 32), 8)`. -/
theorem cut_abi_stack_x86 {names : Slice String} {fs : Std.U32} {np : Std.Usize} {mask : Std.U8}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.cut_abi .LinuxX86_64 names fs np mask = ok abi) :
    0 ≤ abi.stack_lo.val ∧ abi.stack_hi.val = 8 := by
  unfold certcheck_mach.path_check.cut_abi at h
  obtain ⟨ri, hri, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨locs, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  subst e
  refine ⟨?_, by simp⟩
  have hs : ri.stack_slack.val = 32 := by
    simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at hri
    subst hri
    first
    | rfl
    | (unfold beamc_core.mach.X86_REGS; rfl)
    | simp [beamc_core.mach.X86_REGS]
    | decide
  have h1 : 0 ≤ i1.val := by
    simp only [lift, Result.ok.injEq] at hi1
    subst hi1
    rw [UScalar.hcast_val_eq]
    have := fs.hBounds
    rw [Int.bmod_eq_of_le] <;> simp at * <;> omega
  have h2 : 0 ≤ i2.val := by
    simp only [lift, Result.ok.injEq] at hi2
    subst hi2
    first
    | (rw [IScalar.cast_val_eq, hs]; decide)
    | (simp [IScalar.cast_val_eq, hs])
    | (simp [IScalar.cast, hs])
  have e3 := IScalar.add_equiv i1 i2
  rw [hi3] at e3
  try simp only at e3
  have e4 : i3.val = i1.val + i2.val := e3.2.1
  show 0 ≤ i3.val
  omega

/-- **Rule 12 at `X_g`** (x86-64): the boot state of function `g` enters `X_g`'s entry cut. -/
theorem bootAt_cutCtxOf {low : BeamcCore.Mach.lower_rt.LowProgram}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low .LinuxX86_64 mach certs sigs g)
    (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (harch : E.arch = BeamcProofs.Sim.MachEv.Arch.x86)
    (ver : BeamcProofs.Opt.Preserve.VerifiedFacts d.lf.ssa)
    (fits : BeamcProofs.Opt.FullPassSound.Gvn.instructionCount d.lf.ssa.blocks.val < 2 ^ 32)
    {paths : List CPath} {M : Nat} {cutRank : Nat → Nat}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    {s0 : BeamcProofs.Sim.MachEv.State World}
    (init : BeamcProofs.Sim.MachEv.Init E.arch BeamcProofs.Sim.F0.AbiWitness.abiReal E.prog g s0)
    {fc : BeamcProofs.Sim.MachRel.FuncCert} (hfc : (certCut low p).funcs g = some fc)
    {process : Process World} {args : List FullVal}
    (boot : BeamcProofs.Sim.F0.BootOk E.arch BeamcProofs.Sim.F0.AbiWitness.abiReal E.prog E.runtime s0 fc
      process args)
    (hargs : args.length ≤ BeamcProofs.Sim.MachEv.Arch.x86.cArgs.length)
    (hyh : s0.proc.youngLo.toNat ≤ (s0.m.regs E.arch.heapReg).toNat)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step E.runtime E.code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args))
    {T : MTrace (cutCtxOf E p t g d) BeamcProofs.Sim.F0.AbiWitness.abiReal} {B Cut : Nat → Prop}
    {Ep : Nat → Nat} {W : SegCalls}
    {cm : Nat → Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Nat → Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Nat → Std.Usize → Nat → Option (BitVec 64)} {k : Nat × Nat} (hT : T.st k.1 = s0) :
    ∃ x, RelI (cutChecked (cutCtxOf E p t g d) BeamcProofs.Sim.F0.AbiWitness.abiReal paths M
      cutRank T B Cut Ep W cm ma pw Exit) x (State.initial ⟨fc.modAtom, fc.base⟩ process args) k := by
  obtain ⟨ar, vals, ar', hl⟩ := hd.listed
  have hc : E.arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs .LinuxX86_64 := by
    rw [harch]; rfl
  obtain ⟨hlo0, hhi⟩ := cut_abi_stack_x86 hd.abi
  refine bootAt_cut_ctx (X := cutCtxOf E p t g d) hl rfl init hT
    (fcLink_cutCtxOf hd E p t hfc) (entryAbiCtx_cutCtxOf hd E p t ver fits hc) boot ?_ safe ?_
  · show BootCtxArgs E.arch _ E.prog s0 fc args
    rw [harch]
    exact BeamcProofs.RouteB.Checker.CutBootNative.bootCtxArgs_of_fits hargs
  · refine entryRegions_real (X := cutCtxOf E p t g d) init hyh hlo0 ?_ ?_
    · show d.abi.stack_hi.val ≤ E.arch.raPush
      rw [hhi, harch]; decide
    · show E.arch.raPush ≤ 8
      rw [harch]; decide

end BeamcProofs.Top.CutBootOf
