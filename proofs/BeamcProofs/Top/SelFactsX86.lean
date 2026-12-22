import BeamcProofs.Sim.F0.CertBridgeFits
import BeamcProofs.Top.NativeDepthPinnedX86
import BeamcProofs.Top.RegLtStrict
import BeamcProofs.Top.NativeFrameFits
import BeamcProofs.Top.ProgOfImageInstX86

/-!
# The selected program's structural facts the native hop reads (`SelFactsX86`; LV, `CUT-NATIVE`)

The native hop (`nativeMachEv_x86`) reads a set of structural facts about the selected machine
program `st.mach`: frame depth, pinned-register safety, CSR masks and their roots, frame sizes,
the register class of every op (check 66), the `Jmp`/`Jcc` distance, the parameter count, the
indirect-call registers and the frame fits. On the certified build they come from the strict linear
checker's acceptance (`selFactsX86_of_compileSpec`, through the `*_of_strict` lemmas); on the CUT
build the strict checker does not run: the parameter count comes from `check_program_cut`
(`CutNparams.nparams_le_max_of_compileSpec`), the rest (`SelStructX86`) from the common structural
check both modes call (`CUT-STRUCT-UNCHECKED`, V1b; until it lands a named premise of the CUT hop).

None of these facts is about selection equivalence (which `checkFunc` / the linear verdict decide,
read only by F0's `progChecked`): `SelFactsX86` is a property of `st.mach` alone.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach
open beamc_core BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open BeamcProofs.Sim.F0.CertBridge
open BeamcProofs.Top

/-- **The structural facts of the selected program** the x86-64 native hop reads, but the parameter
count (`SelFactsX86.nparams`, which a CUT build has from `check_program_cut` itself). -/
structure SelStructX86 (mach : BeamcCore.Mach.mach.PhysMachProgram) : Prop where
  /-- The CSR mask roots of every safepoint, and a nonzero mask has a frame. -/
  csrRows : BeamcProofs.Top.ProgOfImageX86.CsrMaskRows mach
  /-- The saved-CSR mask names x86-64's CSRs only. -/
  hmask : ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[i]? = some f →
    f.saved_csr_mask.val < 8
  /-- Frame sizes fit in 31 bits. -/
  hfr : ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
    mach.functions.val[i]? = some f →
    (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) → fr.val < 2 ^ 31
  /-- Every effect op is encodable on x86-64 (check 66). -/
  hreg : ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (op : beamc_core.mach.MachOp),
    mach.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op
  /-- A `PrimDesc` destination is a GPR (check 66). -/
  hpreg : ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d : Std.U8) (l : Std.U32),
    mach.functions.val[i]? = some f → f.ops.val[k]? = some (.PrimDesc d l) → d.val < 16
  /-- `FloatNeg` operands are XMM registers. -/
  hfreg : ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d s : Std.U8),
    mach.functions.val[i]? = some f → f.ops.val[k]? = some (.FloatNeg d s) →
    X86Fpr d.val ∧ X86Fpr s.val
  /-- A `LeaSym` destination is a GPR (check 66). -/
  hleaSym : ∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) (d : Std.U8)
    (sym : beamc_core.mach.SymRef),
    mach.functions.val[i]? = some f → f.ops.val[k]? = some (.LeaSym d sym) → d.val < 16
  /-- Frame depth along the program's ops. -/
  depth : ∀ {P : Prog}, P.funcs = mach.functions.val.map (·.ops.val) → ∃ dep, FrameDepth P dep
  /-- No local op writes SP or `ctx` (`pinnedX86Cut`; the cut form of `PINNED-SAFE` V1b plans,
  `CUT-STRUCT-UNCHECKED`). The heap
  register is not here (`CUT-HEAP-BUMP`): a CUT program bumps it after an inline allocation; the
  first hop asks only that every local step keep it between `youngLo` and the heap limit (`X86HeapAhead`, from
  the heap check's room, `heap_bump_ok`). -/
  pinned : ∀ {P : Prog}, P.funcs = mach.functions.val.map (·.ops.val) → PinnedSafe pinnedX86Cut P
  /-- Indirect call / tail registers are GPRs. -/
  regLt : ∀ {P : Prog}, P.funcs = mach.functions.val.map (·.ops.val) →
    ∀ f k r, (∃ n, P.opAt f k = some (.CallInd r n)) ∨ P.opAt f k = some (.TailJmpInd r) →
      r.val < 16
  /-- The frame-size premise (`Prog.FrameFits`). -/
  frameFits : ∀ {P : Prog},
    (∀ g, P.frameSize g = ((mach.functions.val[g]?).map (·.frame_size.val)).getD 0) →
    (∀ g, P.savedCsrMask g = ((mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0) →
    P.FrameFits Arch.x86
  /-- `FrameEnter` / `FrameExit` sizes are the function's, nonzero, aligned and hold the save area. -/
  frameOk : ∀ {P : Prog},
    (∀ g (hg : g < mach.functions.val.length), MfIn Arch.x86.csrs P g mach.functions.val[g]) →
    (∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length) →
    ∀ {f k : Nat} {fr : Std.U32},
      (P.opAt f k = some (.FrameEnter fr) ∨ P.opAt f k = some (.FrameExit fr)) →
      fr.val ≠ 0 ∧ fr.val < 2 ^ 31 ∧
        8 * (savedCsrs Arch.x86.csrs (P.savedCsrMask f)).length ≤ fr.val ∧
        P.frameSize f = fr.val ∧ fr.val % 8 = 0
  /-- A backward `Jmp` / `Jcc` has a non-label op between the label and the jump. -/
  movesJump : ∀ {P : Prog},
    (∀ g (hg : g < mach.functions.val.length), MfIn Arch.x86.csrs P g mach.functions.val[g]) →
    (∀ g ops, P.funcs[g]? = some ops → g < mach.functions.val.length) →
    ∀ {f : Nat} {ops : List beamc_core.mach.MachOp} {k j : Nat} {l : Std.U32},
      P.funcs[f]? = some ops → (ops[k]? = some (.Jmp l) ∨ ∃ c, ops[k]? = some (.Jcc c l)) →
      ops[j]? = some (.Label l) → j < k →
      ∃ i op', j < i ∧ i < k ∧ ops[i]? = some op' ∧ isLabel op' = false

/-- **The structural facts of the selected program** the x86-64 native hop reads. -/
structure SelFactsX86 (mach : BeamcCore.Mach.mach.PhysMachProgram) : Prop extends
    SelStructX86 mach where
  /-- Every function has at most 256 parameters: the argument registers and `ctx.x` hold them. -/
  nparams : ∀ (g : Nat) (fn : BeamcCore.Mach.mach.PhysMachFunction), mach.functions.val[g]? = some fn →
    fn.nparams.val ≤ 256

/-- **The certified build's structural facts**, from the strict linear checker's acceptance. -/
theorem selFactsX86_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (cs : CompileSpec mode raw .LinuxX86_64 witness extra st) (cert : certified mode = true)
    (linear : cutSwitch mode = false) : SelFactsX86 st.mach := by
  obtain ⟨mc, -, h⟩ := cs.strictChecked cert linear
  refine
    { nparams := fun g fn hg => ?nparams
      csrRows := fun g f hf => ?csrRows
      hmask := hmask_of_strict h rfl
      hfr := hfr_of_strict h
      hreg := hreg_of_strict h rfl
      hpreg := hpreg_of_strict h rfl
      hfreg := hfreg_of_strict h
      hleaSym := hleaSym_of_strict h rfl
      depth := fun hf => frameDepth_of_strict_funcs h hf
      pinned := fun hf => (pinnedSafe_of_strict_funcs h hf).cutX86
      regLt := fun hf => regLt_of_compileSpec cs cert linear rfl hf
      frameFits := fun hframe hmask' =>
        FrameFits.frameFits_of_compileSpec cs cert linear hframe hmask'
      frameOk := fun hin hP => frameOk_of_strict (target := .LinuxX86_64) h hin hP
      movesJump := fun hin hP => movesJump_of_strict (target := .LinuxX86_64) h hin hP }
  case nparams =>
    obtain ⟨hlt, hfn⟩ := List.getElem?_eq_some_iff.mp hg
    have := nparams_le_max_of_strict (target := .LinuxX86_64) h hlt
    rw [hfn] at this
    exact this
  case csrRows =>
    have hm : BeamcProofs.Top.ProgOfImageX86.isCsrMask = isCsrMask := by
      funext r; unfold BeamcProofs.Top.ProgOfImageX86.isCsrMask isCsrMask; rfl
    unfold BeamcProofs.Top.ProgOfImageX86.CsrMaskRowsAt
    rw [hm]
    exact csr_mask_rows_of_strict h g f hf

end BeamcProofs.Top.General
