/- The activation created by a self tail call is refined by its entry-block jump. -/
import BeamcProofs.Opt.PassSound.Execute

namespace BeamcProofs.Opt.PassSound

open Spec
open Sim.SsaToMach (sourceEnter)

def AllValues : Keep := fun _ _ => True

theorem tail_jump {p q : Ssa.Program} (hp : SameParams p q) {exact s t}
    (h : StateRefines AllValues exact s t) (args : List Ssa.ValId) :
    ResultRefines AllValues exact (Ssa.stepTerm p s (.tailCallDirect s.func args))
      (Ssa.stepTerm q t (.jump 0 args)) := by
  simp only [Ssa.stepTerm, Ssa.gotoEdge]
  cases hv : Ssa.getVs s.env args with
  | none =>
    simp only [hv]
    exact .stuck _
  | some vs =>
    have ht := h.env.getVs (as := args) (fun _ _ => trivial) hv
    rw [ht]
    simp only
    rw [← enter_congr hp]
    simp only [Ssa.enterBlock, h.func_eq]
    cases hb : Ssa.blockOf p s.func 0 with
    | none => exact .stuck _
    | some blk =>
      simp only
      cases hs : Ssa.setVs (fun _ => none) blk.params vs with
      | none => exact .stuck _
      | some env =>
        have he : EnvRefines (AllValues s.func) (fun _ => none) t.env := by
          intro x v _ hh
          cases hh
        obtain ⟨env', hw, hr⟩ := he.setVs hs
        rw [hw]
        exact .next rfl ⟨rfl, hr, h.stack, h.reds⟩

theorem inserted_check (p : Ssa.Program) (s : Ssa.State) :
    Ssa.stepInstr p s (.redsCheck 1) =
      .next (if s.reds = 0 then some .yield else none)
        { s with ip := s.ip + 1, reds := if s.reds = 0 then 3999 else s.reds - 1 } := by
  rw [Ssa.stepInstr]
  by_cases h : s.reds = 0
  · simp [h, Ssa.stepInstr.contextRedsSsa]
  · have hn : ¬ s.reds < 1 := by omega
    simp [hn, h]

end BeamcProofs.Opt.PassSound
