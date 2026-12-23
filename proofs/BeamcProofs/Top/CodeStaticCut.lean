import BeamcProofs.RouteB.Checker.CodeStaticOf
import BeamcProofs.Top.CutHeader
import BeamcProofs.Top.CutNparams
import BeamcProofs.Top.ProgCheckedStrict

/-!
# `CodeStatic` of a CUT build (CUT-STRUCT-UNCHECKED, for CUT-P-GUARD; V1b)

`RunGuard.CodeStatic`, the static facts of the code that `guardRuns_of_walk` takes, from an accepted
`check_program_cut` on x86-64 (`CodeStaticOf.codeStatic_of_progStruct`), for any program `P` whose
functions, frames, masks, StackMap rows and parameter counts are the selected program's
(`Top/NativeInstX86.instX86`'s are, by `rfl`).

The bound on the number of functions is the check's own (`CUT_MAX_FUNCS`,
`CutHeader.cut_header_of_cut`). Left as premises: `beamc_xret` is no function entry
(`InstanceOf.xretNotEntry`), and the flags of logic ops and shifts (`InstanceOf.consts`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CodeStaticCut

open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.CertCheck.StructProg (ProgIn)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutNparams
open BeamcProofs.Top.General (mfIn_of_fields)

/-- A program with the selected functions, frames, masks and StackMap rows is `ProgIn`. -/
theorem progIn_of_fields {mach : BeamcCore.Mach.mach.PhysMachProgram} {P : Prog}
    (hfuncs : P.funcs = mach.functions.val.map (·.ops.val))
    (hframe : ∀ g, P.frameSize g = ((mach.functions.val[g]?).map (·.frame_size.val)).getD 0)
    (hmask : ∀ g, P.savedCsrMask g = ((mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0)
    (hroots : ∀ g k, P.stackRoots g k = machStackRoots Arch.x86.csrs mach g k) : ProgIn mach P where
  mfIn _ hg := mfIn_of_fields hfuncs hframe hmask hroots hg
  funcs g ops h := by
    rw [hfuncs] at h
    have := (List.getElem?_eq_some_iff.mp h).1
    rwa [List.length_map] at this
  frame0 g hg := by rw [hframe, List.getElem?_eq_none hg]; rfl
  mask0 g hg := by rw [hmask, List.getElem?_eq_none hg]; rfl
  roots0 g k hg := by
    rw [hroots]
    unfold machStackRoots
    rw [List.getElem?_eq_none hg]
    rfl

/-- **`CodeStatic` of a program the CUT checker accepts** on x86-64. The depth table `dep` is
existential, and `RunGuard.WalkFacts` is stated with it: whoever proves `WalkFacts` proves it for every
`dep` with `CodeStatic`, not for one of their choice (`WalkStore.store_of_zone` is generic in it). -/
theorem codeStatic_of_cut {World : Type} {low : BeamcCore.Mach.lower_rt.LowProgram}
    {mach : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Std.Usize}
    {P : Prog} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach certs =
      ok (k, opt_verify.VALID))
    (hfuncs : P.funcs = mach.functions.val.map (·.ops.val))
    (hframe : ∀ g, P.frameSize g = ((mach.functions.val[g]?).map (·.frame_size.val)).getD 0)
    (hmask : ∀ g, P.savedCsrMask g = ((mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0)
    (hroots : ∀ g k, P.stackRoots g k = machStackRoots Arch.x86.csrs mach g k)
    (hnp : ∀ g, P.nparams g = ((mach.functions.val[g]?).map (·.nparams.val)).getD 0)
    (xret : P.funcAt P.xret = none)
    (env : ∀ g, (P.consts g).logicFlags = true ∧ (P.consts g).shiftFlags = true) :
    ∃ dep fl, CodeStatic P (abiTable (W := World) Arch.x86 reservedThunk unpack exportOf) dep fl := by
  obtain ⟨hmax, hlen, -⟩ := CutHeader.cut_header_of_cut h rfl
  refine BeamcProofs.RouteB.Checker.CodeStaticOf.codeStatic_of_progStruct (progStruct_of_cut h)
    (progIn_of_fields hfuncs hframe hmask hroots) hlen (by omega) hroots (fun g => ?_)
    xret env
  rw [hnp]
  cases e : mach.functions.val[g]? with
  | none => exact Nat.zero_le _
  | some fn => exact nparams_le_max_of_cut h g fn e

end BeamcProofs.Top.CodeStaticCut
