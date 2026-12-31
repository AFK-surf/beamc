import BeamcProofs.CertCheck.CutFrame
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
* `bootCtx` — `CutBootNative.bootCtxArgs_of_bootOk`: `BootOk` gives every argument at its
  `argWord`, and the acceptance bounds the parameters by `|cArgs| + 16` (`cut_args_fit`,
  `args_fit_of_accepts`), so every argument past the registers is in a `ctx` x-register word;
* `hrg` — `entryRegions_real` (`youngLo ≤ heapReg`, BOOT-HEAP-TOP, is in `Init`), and **ENTRY-STACK-WINDOW on x86-64** (`hlo0` / `hhi`): `cut_abi` on x86-64 sets
  `stack_lo = frame_size + 32 ≥ 0` and `stack_hi = 8 = raPush` (`cut_abi_stack_x86`).

The remaining premises are the boot state's (`Init`, `BootOk`, `SafeFrom`),
which the composition takes from the native boot (`x86BootState`). `bootContract_cutCtxOf` is the
contract alone, which the whole-program boot (`Top/CutWholeBootOf.lean`) reads; `bootAt_cutCtxOf`
puts it on a walk trace (`T`, `hT`).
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
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 names fs np mask lts = ok abi) :
    0 ≤ abi.stack_lo.val ∧ abi.stack_hi.val = 8 := by
  unfold certcheck_mach.path_check.cut_abi_lits at h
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

/-- **The call's arguments fit the registers and the `ctx` words** (`hfit` of
`bootCtxArgs_of_bootOk`): as many arguments as entry parameters (`BootOk.count`), which the
acceptance bounds by `|cArgs| + 16` (`cut_args_fit`). -/
theorem args_fit_of_accepts {low : BeamcCore.Mach.lower_rt.LowProgram}
    {target : BeamcCore.Opt.Target} {mach : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low target mach certs sigs g) {p : BeamcCore.Opt.ssa.SsaProgram}
    {fc : BeamcProofs.Sim.MachRel.FuncCert} (hfc : (certCut low p).funcs g = some fc)
    {args : List FullVal} (count : args.length = fc.entry.length) :
    args.length ≤ (BeamcProofs.CertCheck.CutArgLoc.regArgs target).length + 16 := by
  simp only [certCut, hd.lf, Option.map_some, Option.some.injEq] at hfc
  subst hfc
  have hc : args.length = (BeamcProofs.Top.General.entryOf d.lf.ssa).length := count
  rw [hc, entryOf_length hd.nparams]
  exact cut_args_fit_le hd.fit

/-- **The entry contract at `X_g`'s boot state** (x86-64): `CutBoot.bootContract_ctx` at `X_g`, with
every premise it names discharged from the acceptance or the boot state (file header). -/
theorem bootContract_cutCtxOf
    {low : BeamcCore.Mach.lower_rt.LowProgram}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low .LinuxX86_64 mach certs sigs g)
    (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (harch : E.arch = BeamcProofs.Sim.MachEv.Arch.x86)
    (ver : BeamcProofs.Opt.Preserve.VerifiedFacts d.lf.ssa)
    (fits : BeamcProofs.Opt.FullPassSound.Gvn.instructionCount d.lf.ssa.blocks.val < 2 ^ 32)
    (raw : BeamcProofs.SsaSym.Ext.RawFlow d.lf.ssa)
    {s0 : BeamcProofs.Sim.MachEv.State World}
    (init : BeamcProofs.Sim.MachEv.Init E.arch BeamcProofs.Sim.F0.AbiWitness.abiReal E.prog g s0)
    {fc : BeamcProofs.Sim.MachRel.FuncCert} (hfc : (certCut low p).funcs g = some fc)
    {process : Process World} {args : List FullVal}
    (boot : BeamcProofs.Sim.F0.BootOk E.arch BeamcProofs.Sim.F0.AbiWitness.abiReal E.prog E.runtime s0 fc
      process args)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step E.runtime E.code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ e eC pin, CutContract (cutCtxOf E p t g d) eC pin e
        (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0 ∧
      (∀ W, BeamcProofs.CertCheck.CutFrame.CutFrame (cutCtxOf E p t g d) W pin e s0) ∧
      BeamcProofs.CertCheck.CutFrame.CutHeap (cutCtxOf E p t g d).arch (cutCtxOf E p t g d).prog
        pin.view s0 := by
  have hl := hd.listed
  have hc : E.arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs .LinuxX86_64 := by
    rw [harch]; rfl
  obtain ⟨hlo0, hhi⟩ := cut_abi_stack_x86 hd.abi
  have hbc : BootCtxArgs (cutCtxOf E p t g d).arch BeamcProofs.Sim.F0.AbiWitness.abiReal
      (cutCtxOf E p t g d).prog s0 fc args := by
    refine BeamcProofs.RouteB.Checker.CutBootNative.bootCtxArgs_of_bootOk boot ?_
    show args.length ≤ E.arch.cArgs.length + 16
    rw [hc]
    exact args_fit_of_accepts hd hfc boot.count
  have hrg : EntryRegions (cutCtxOf E p t g d) s0
      (s0.m.regs (cutCtxOf E p t g d).arch.spReg) s0.proc.ctxAddr := by
    refine entryRegions_real (X := cutCtxOf E p t g d) init hlo0 ?_ ?_ rfl
    · show d.abi.stack_hi.val ≤ E.arch.raPush
      rw [hhi, harch]; decide
    · show E.arch.raPush ≤ 8
      rw [harch]; decide
  obtain ⟨e, -, -, ⟨l, hl', h0⟩, eC, pin, ⟨hsp, hctx, hview⟩, h⟩ :=
    bootContract_ctx (X := cutCtxOf E p t g d) hl rfl init (fcLink_cutCtxOf hd E p t hfc)
      (entryAbiCtx_cutCtxOf hd E p t ver fits hc raw) boot hbc safe hrg
  obtain ⟨-, -, -, -, hent, -, -, hcr, -, -, -, -, -, -, -, sep, omem, osep, -⟩ := id init
  refine ⟨e, eC, pin, h, fun W => BeamcProofs.CertCheck.CutFrame.cutFrame_entry hl' h0 (hcr.trans hctx.symm) hsp.symm
    hent, ?_⟩
  rw [hview]
  exact BeamcProofs.CertCheck.CutFrame.cutHeap_of sep osep omem

/-- **Rule 12 at `X_g`** (x86-64): the boot state of function `g` enters `X_g`'s entry cut
(`bootContract_cutCtxOf`, on a walk trace `T` that is at `s0` at `k`). -/
theorem bootAt_cutCtxOf
    {low : BeamcCore.Mach.lower_rt.LowProgram}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert}
    {sigs : Slice (Std.U32 × Std.U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low .LinuxX86_64 mach certs sigs g)
    (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (harch : E.arch = BeamcProofs.Sim.MachEv.Arch.x86)
    (ver : BeamcProofs.Opt.Preserve.VerifiedFacts d.lf.ssa)
    (fits : BeamcProofs.Opt.FullPassSound.Gvn.instructionCount d.lf.ssa.blocks.val < 2 ^ 32)
    (raw : BeamcProofs.SsaSym.Ext.RawFlow d.lf.ssa)
    {paths : List CPath} {M : Nat} {cutRank : Nat → Nat}
    {Exit : State World → BeamcProofs.Sim.MachEv.State World → Prop}
    {s0 : BeamcProofs.Sim.MachEv.State World}
    (init : BeamcProofs.Sim.MachEv.Init E.arch BeamcProofs.Sim.F0.AbiWitness.abiReal E.prog g s0)
    {fc : BeamcProofs.Sim.MachRel.FuncCert} (hfc : (certCut low p).funcs g = some fc)
    {process : Process World} {args : List FullVal}
    (boot : BeamcProofs.Sim.F0.BootOk E.arch BeamcProofs.Sim.F0.AbiWitness.abiReal E.prog E.runtime s0 fc
      process args)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step E.runtime E.code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args))
    {T : MTrace (cutCtxOf E p t g d) BeamcProofs.Sim.F0.AbiWitness.abiReal} {B : Nat → Prop} {Cut : Nat × Nat → Prop}
    {Ep : Nat → Nat} {W : SegCalls}
    {cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {k : Nat × Nat} (hT : T.st k.1 = s0)
    -- the run is at a cut point there
    (he0 : Cut k)
    -- the two sides' worlds at the start (CUT-WORLD-AHEAD)
    (ahead : AheadX (cutCtxOf E p t g d) (State.initial ⟨fc.modAtom, fc.base⟩ process args) s0) :
    ∃ x, RelI (cutChecked (cutCtxOf E p t g d) BeamcProofs.Sim.F0.AbiWitness.abiReal paths M
      cutRank T B Cut Ep W cm ma pw Exit) x (State.initial ⟨fc.modAtom, fc.base⟩ process args) k := by
  obtain ⟨e, eC, pin, h, -⟩ := bootContract_cutCtxOf hd E p t harch ver fits raw init hfc boot safe
  refine ⟨.atCut e, ?_⟩
  show _ ∧ ∃ entryCsr pin, CutContract (cutCtxOf E p t g d) entryCsr pin e _ (T.st k.1) ∧
    AheadX (cutCtxOf E p t g d) _ (T.st k.1)
  rw [hT]
  exact ⟨he0, eC, pin, h, ahead⟩

end BeamcProofs.Top.CutBootOf
