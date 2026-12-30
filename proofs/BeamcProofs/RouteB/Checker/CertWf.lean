import BeamcProofs.Opt.Extracted.WellFormed
import BeamcProofs.RouteB.Checker.CertPlacement

/-!
# `CERT-OPT`: what `wf::check_program` gives the placement (LV, 12-12)

A program `wf::check_program` accepts has `f.id = index` for every function (`check_function`,
"function id does not match its index") and no function without blocks ("function has no
blocks"). With fewer than `2^32` functions this is `CertIds` and the nonempty premise of the
certified placement.
-/

namespace BeamcProofs.RouteB.Checker.Placement

open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- **One function of an accepted program**: its id is its index and it has a block. -/
theorem wf_function {p : ssa.SsaProgram} (accepted : opt.wf.check_program p = ok (.Ok ()))
    (small : p.functions.val.length ≤ 2 ^ 32) {k : Nat} {f : ssa.SsaFunction}
    (found : p.functions.val[k]? = some f) : f.id.val = k ∧ 0 < f.blocks.val.length := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  let index : Usize := UScalar.ofNatCore k (by
    have bound := p.functions.property
    scalar_tac)
  have checks := BeamcProofs.Opt.Extracted.WellFormed.program_function_checks
    (index := index) accepted found
  refine ⟨?_, ?_⟩
  · have id := congrArg UScalar.val checks.id
    rw [UScalar.cast_val_eq] at id
    have : index.val = k := rfl
    rw [id, this]
    exact Nat.mod_eq_of_lt (by simp; omega)
  · obtain ⟨entry, first, -⟩ := checks.entry
    exact (List.getElem?_eq_some_iff.mp first).1

/-- **`CertIds` of an accepted program.** -/
theorem wf_ids {p : ssa.SsaProgram} (accepted : opt.wf.check_program p = ok (.Ok ()))
    (small : p.functions.val.length ≤ 2 ^ 32) : CertIds p := by
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt same
    have ii := (wf_function accepted small (List.getElem?_eq_getElem hi)).1
    have jj := (wf_function accepted small (List.getElem?_eq_getElem hj)).1
    omega
  · intro f mem
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem mem
    rw [(wf_function accepted small (List.getElem?_eq_getElem hk)).1]
    exact hk

/-- Every function of an accepted program has a block. -/
theorem wf_nonempty {p : ssa.SsaProgram} (accepted : opt.wf.check_program p = ok (.Ok ()))
    (small : p.functions.val.length ≤ 2 ^ 32) :
    ∀ f ∈ p.functions.val, 0 < f.blocks.val.length := by
  intro f mem
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem mem
  exact (wf_function accepted small (List.getElem?_eq_getElem hk)).2

end BeamcProofs.RouteB.Checker.Placement
