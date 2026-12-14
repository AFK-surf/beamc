import BeamcProofs.Top.NativeFrameDepth
import BeamcProofs.Sim.F0.CertBridgeAssemble

/-!
# `FRAME-DEPTH` and `PINNED-SAFE` from the certified build's strict check (LV, for K2's `nativeMachEv_x86`)

The certified build accepts a selected program only if `mach_verify::linear::check_program_strict`
does, which runs `cert::check_func_cert` on every function; that checker computes the frame-depth
table by a fixed formula and checks its local conditions at every op (`frame_depth_ok`, check 61),
and checks that no local op writes a pinned or configuration register (`pinned_safe_ok`). L1 / P2's
Bridge (`Sim/F0/CertBridgeAssemble.lean`) reads both off the extracted checker
(`frameDepth_of_strict`, `pinnedSafe_x86_of_strict`). This file states them for any Lean program
whose functions are the selected program's ops (`instX86`'s `prog.funcs`, by definition), in the
shapes `Top/NativeFrameDepth.lean` names (`FrameDepth`, `PinnedSafe pinnedX86`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge
open BeamcCore.MachVerify

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
  {mach : BeamcCore.Mach.mach.PhysMachProgram} {ctx : Slice Std.U64}

/-- The function lookup of a program whose functions are `mach`'s ops. -/
theorem funcs_map_get {P : Prog} (hfuncs : P.funcs = mach.functions.val.map (·.ops.val)) :
    (∀ g (hg : g < mach.functions.val.length), P.funcs[g]? = some mach.functions.val[g].ops.val) ∧
    ∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length := by
  refine ⟨fun g hg => ?_, fun g ops h => ?_⟩
  · rw [hfuncs, List.getElem?_map, List.getElem?_eq_getElem hg]; rfl
  · rw [hfuncs, List.getElem?_map] at h
    cases hg : mach.functions.val[g]? with
    | none => rw [hg] at h; cases h
    | some _ => exact (List.getElem?_eq_some_iff.mp hg).1

/-- **`FRAME-DEPTH`** of a program whose functions are the strictly checked selected program's. -/
theorem frameDepth_of_strict_funcs
    (h : mach_verify.linear.check_program_strict low target mach ctx = .ok (.Ok ()))
    {P : Prog} (hfuncs : P.funcs = mach.functions.val.map (·.ops.val)) :
    ∃ dep, FrameDepth P dep := by
  obtain ⟨hget, hP⟩ := funcs_map_get hfuncs
  apply Exists.imp (fun dep (D : FrameDepthOf P dep) => (⟨D.entry, D.enter, D.exit, D.next, D.jmp,
    D.jcc, D.ret, D.tailFunc, D.tailInd, D.callFunc, D.callInd⟩ : FrameDepth P dep))
  apply exists_frameDepthOf
  intro g ops hops
  have hg := hP g ops hops
  obtain ⟨x, hmf, -, -, -, hlab, hsmall, hnl, ⟨q, kc, hfd, -⟩, -⟩ := checked_fx h hg
  refine ⟨(absFx x (archOfTarget target), q, kc), ?_, hlab, hsmall, hnl, hfd⟩
  rw [absFx_ops, hmf]
  exact hget g hg

/-- **`PINNED-SAFE`** on x86-64 of a program whose functions are the strictly checked selected
program's. -/
theorem pinnedSafe_of_strict_funcs
    (h : mach_verify.linear.check_program_strict low BeamcCore.Opt.Target.LinuxX86_64 mach ctx = .ok (.Ok ()))
    {P : Prog} (hfuncs : P.funcs = mach.functions.val.map (·.ops.val)) :
    PinnedSafe pinnedX86 P := by
  obtain ⟨hget, hP⟩ := funcs_map_get hfuncs
  have := pinnedSafe_x86 (prog := P) (fun g ops hops => by
    have hg := hP g ops hops
    obtain ⟨x, hmf, -, -, -, -, -, -, -, hps, -⟩ := checked_fx h hg
    refine ⟨absFx x (archOfTarget BeamcCore.Opt.Target.LinuxX86_64), ?_, by rw [absFx_arch]; rfl, hps⟩
    rw [absFx_ops, hmf]
    have := hget g hg
    rw [hops] at this
    exact (Option.some.inj this).symm)
  intro f ops m m' hf st r hr
  exact this f ops m m' hf st r hr

end BeamcProofs.Top
