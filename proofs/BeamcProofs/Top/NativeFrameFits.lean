import BeamcProofs.Sim.F0.CertBridgeSpec

/-!
# `FrameFits` of the run's instance from the certified build (owner Front B, for K2)

`frameFits_of_compileSpec`: in a certified build (`CompileSpec`, `certified mode = true`) every
selected function passed the strict linear check (`CompileSpec.strictChecked`), so the Bridge
(`compileSpec_fits`) gives it a checked `Fx` and the mirror's well-formedness (`checkFunc_wf`) its
frame fits: a nonzero frame holds every saved CSR slot (and the AArch64 LR slot) and is below
`2 ^ 31`. Any `MachEv.Prog` whose frame sizes and CSR masks are the selected functions' (as
`InstanceOf.frameSize` / `savedCsrMask` state of the run's instance, e.g. `instX86`) satisfies
`Prog.FrameFits` on the target's architecture; this is `InstX86Layout.frameFits`.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.FrameFits

open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open BeamcProofs.Sim.F0.CertBridge
open BeamcProofs.Top (CompileSpec certified Stages)

/-- **`Prog.FrameFits` from the certified build.** -/
theorem frameFits_of_compileSpec {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (spec : CompileSpec mode raw target witness extra st) (hc : certified mode = true)
    (linear : cutSwitch mode = false)
    {P : Prog}
    (hframe : ∀ g, P.frameSize g = ((st.mach.functions.val[g]?).map (·.frame_size.val)).getD 0)
    (hmask : ∀ g, P.savedCsrMask g = ((st.mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0) :
    P.FrameFits (archOfTarget target) := by
  -- a program with the selected functions' ops and the roots the Bridge reads
  let csrs := (archOfTarget target).csrs
  let P' : Prog := { P with
    funcs := st.mach.functions.val.map (·.ops.val)
    stackRoots := fun g k => match st.mach.functions.val[g]? with
      | some mf => rootsAfterMf csrs mf k
      | none => none }
  have hin : ∀ g (hg : g < st.mach.functions.val.length),
      MfIn csrs P' g st.mach.functions.val[g] := by
    intro g hg
    have hf : st.mach.functions.val[g]? = some st.mach.functions.val[g] :=
      List.getElem?_eq_getElem hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (st.mach.functions.val.map (·.ops.val))[g]? = _
      simp [hf]
    · show P.frameSize g = _
      rw [hframe g, hf]; rfl
    · show P.savedCsrMask g = _
      rw [hmask g, hf]; rfl
    · intro k rs h
      show (match st.mach.functions.val[g]? with
        | some mf => rootsAfterMf csrs mf k | none => none) = some rs
      rw [hf]; exact h
    · intro k rs h
      change (match st.mach.functions.val[g]? with
        | some mf => rootsAfterMf csrs mf k | none => none) = some rs at h
      have h' : rootsAfterMf csrs st.mach.functions.val[g] k = some rs := by
        simp only [hf] at h; exact h
      unfold rootsAfterMf at h'
      by_cases hk : k = 0
      · simp [hk] at h'
      · simp only [hk, if_false] at h'
        split at h' <;> first
          | exact List.mem_of_getElem? h'
          | (split at h' <;> first | cases h' | exact List.mem_of_getElem? h')
          | (simp at h')
  have hfits := compileSpec_fits spec hc linear hin
  intro g
  by_cases hg : g < st.mach.functions.val.length
  · obtain ⟨lf, x, -, -, -, hfx, hchk⟩ := hfits g hg
    have hwf := (checkFunc_wf (modAtom := 0) (base := 0) (entry := []) hfx hchk).2.2.2.2.2.2.2.2.2.2
    simp only [absFx_arch] at hwf
    exact hwf
  · left
    rw [hframe g, List.getElem?_eq_none (by omega)]
    rfl

end BeamcProofs.Top.FrameFits
