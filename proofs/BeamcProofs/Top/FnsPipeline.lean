/-
# `P-FNS`: the stack-map witness `fns` read off the pipeline

`BackendParts.fns` is a witness: for each SSA function, what the pipeline produced for it. `fnsOf`
reads it off the run: the lowered function at some index `i` of `st.low.functions` whose SSA is `f`,
with the frame size and safepoint rows of the selected function at the same index of
`st.mach.functions` (`select_and_validate_mode` selects function `i` from lowered function `i`).
The other fields (`webs`, `input`, `owners`) feed only the GC obligations, which the narrow
closure does not use; the caller supplies them (`extra`). `fnsPipeline_of` is then `P-FNS`
(`BackendParts.fnsPipeline`) by construction.
-/
import BeamcProofs.Top.Obligations

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Sim

/-- The stack-map witness of a run: for `f`, the lowered function of some index whose SSA is `f`
and the selected function at the same index, when both exist. -/
noncomputable def fnsOf (st : Stages)
    (extra : lower_rt.LowFunction → mach.PhysMachFunction →
      lower_rt.BsWebs × SsaToMach.MachLowerStackMap.StackMapInputs × List Nat)
    (f : ssa.SsaFunction) : Option SsaToMach.FunctionMaps :=
  open Classical in
  if h : ∃ p : Nat × lower_rt.LowFunction × mach.PhysMachFunction,
      st.low.functions.val[p.1]? = some p.2.1 ∧ p.2.1.ssa = f ∧
      st.mach.functions.val[p.1]? = some p.2.2 then
    let p := Classical.choose h
    let r := extra p.2.1 p.2.2
    some { low := p.2.1, webs := r.1, input := r.2.1, frame := p.2.2.frame_size,
           maps := p.2.2.safepoints, owners := r.2.2 }
  else none

/-- **`P-FNS`** for `fnsOf` (`BackendParts.fnsPipeline`): each entry is a lowered function of the
run and the frame size and safepoint rows of the selected function at its index. -/
theorem fnsPipeline_of (st : Stages)
    (extra : lower_rt.LowFunction → mach.PhysMachFunction →
      lower_rt.BsWebs × SsaToMach.MachLowerStackMap.StackMapInputs × List Nat) :
    ∀ f fm, fnsOf st extra f = some fm → ∃ i : Nat, ∃ g : mach.PhysMachFunction,
      st.low.functions.val[i]? = some fm.low ∧ fm.low.ssa = f ∧ st.mach.functions.val[i]? = some g ∧
      fm.maps = g.safepoints ∧ fm.frame = g.frame_size := by
  intro f fm h
  unfold fnsOf at h
  split at h
  · rename_i hex
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
    cases h
    exact ⟨_, _, h1, h2, h3, rfl, rfl⟩
  · cases h

end BeamcProofs.Top
