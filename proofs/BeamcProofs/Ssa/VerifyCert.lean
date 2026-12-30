/-
  **Soft real-time soundness of `ssa::verify`.** If `verify_function` accepts a CoreSSA
  function (`verify_code f = ok VERIFY_OK`), then on its program-point CFG (`ppEdge`: the
  fall-through between instructions, every exceptional / failure edge, every terminator edge)
  every cycle passes through a `RedsCheck` with `cost ≥ 1` (`ppReds`): we build a
  `Spec.Mach.ReductionCertificate`, so `Spec.Mach.mach_bounded_preemption` bounds every
  yield-free execution of any machine that follows this CFG and honours the reduction
  contract (`verify_bounded_preemption`).

  Scope: the CFG of one function. Calls are not edges here; recursion is preempted by the
  `RedsCheck` the lifter puts at every function entry, which `verify_function` does not check.
-/
import BeamcProofs.Ssa.VerifyReds
import BeamcProofs.Spec.MachSpec

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Ssa
open BeamcCore.Opt
open BeamcProofs.Spec.Mach (RedsMachine ReductionCertificate RedsContract QuietRun
  mach_bounded_preemption)

/-- Program point `i` (`0 ≤ i ≤ instrs.len`, the last one is the terminator) of block `b`. -/
def pp (b i : Nat) : Nat := Nat.pair b i

/-- Program-point CFG edges of `f`. -/
def ppEdge (f : ssa.SsaFunction) (u v : Nat) : Prop :=
  ∃ b i, ∃ hb : b < f.blocks.val.length, u = pp b i ∧
    ((i < f.blocks.val[b].instrs.val.length ∧ v = pp b (i + 1)) ∨
     (∃ hi : i < f.blocks.val[b].instrs.val.length, ∃ t,
        edgeOf f.blocks.val[b].instrs.val[i] = some t ∧ t.val < f.blocks.val.length ∧
        v = pp t.val 0) ∨
     (i = f.blocks.val[b].instrs.val.length ∧ ∃ t ∈ termTargets f.blocks.val[b].term,
        t.val < f.blocks.val.length ∧ v = pp t.val 0))

/-- Reduction points: a `RedsCheck` with `cost ≥ 1`. -/
def ppReds (f : ssa.SsaFunction) (u : Nat) : Prop :=
  ∃ b i, ∃ hb : b < f.blocks.val.length, ∃ hi : i < f.blocks.val[b].instrs.val.length,
    u = pp b i ∧ IsCharge f.blocks.val[b].instrs.val[i]

/-- Total instruction count (bounds every instruction index). -/
def totalLen (f : ssa.SsaFunction) : Nat := (f.blocks.val.map (fun bl => bl.instrs.val.length)).sum

theorem len_le_total (f : ssa.SsaFunction) (b : Nat) (hb : b < f.blocks.val.length) :
    f.blocks.val[b].instrs.val.length ≤ totalLen f := by
  unfold totalLen
  apply List.le_sum_of_mem
  exact List.mem_map.mpr ⟨_, List.getElem_mem hb, rfl⟩

theorem u32_lt (x : Std.U32) : x.val < 2 ^ 32 := by
  have := x.hBounds; simp [U32.numBits] at this ⊢; omega

/-- The step of the rank across an edge that goes forward in `pos`. -/
theorem rank_forward (P L pb pt i : Nat) (hpt : pt < P) (hlt : pb < pt) (hi : i ≤ L) :
    (P - pt) * (L + 1) + L < (P - pb) * (L + 1) + (L - i) := by
  have h1 : P - pt + 1 ≤ P - pb := by omega
  have h2 : (P - pt + 1) * (L + 1) ≤ (P - pb) * (L + 1) := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem pre_le (P L pb i : Nat) : (P - pb) * (L + 1) + (L - i) ≤ P * (L + 1) + L := by
  have : (P - pb) * (L + 1) ≤ P * (L + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  omega

/-- **The certificate.** If `verify_function` accepts `f`, every cycle of its program-point CFG
contains a `RedsCheck` with `cost ≥ 1`: a ranking bounded by `R` decreases along every edge
leaving a non-reduction point. -/
theorem verify_reduction_certificate (f : ssa.SsaFunction)
    (h : ssa.verify.verify_code f = ok 0#u8) (M : RedsMachine)
    (hedge : ∀ u v, M.edge u v → ppEdge f u v) (hreds : ∀ u, ppReds f u → M.isRedsNode u) :
    ∃ R, Nonempty (ReductionCertificate M R) := by
  obtain ⟨pos, hcert⟩ := verify_code_reds f h
  let posv : Nat → Nat := fun b => (pos.getD b 0#u32).val
  have posv_lt : ∀ b, posv b < 2 ^ 32 := fun b => u32_lt _
  have hc2 : ∀ b (hb : b < f.blocks.val.length), ∃ first : Nat, ∃ s : List Std.U32,
      first ≤ f.blocks.val[b].instrs.val.length ∧
      (∀ hr : first < f.blocks.val[b].instrs.val.length, IsCharge f.blocks.val[b].instrs.val[first]) ∧
      (∀ j (hj : j < f.blocks.val[b].instrs.val.length), j ≤ first →
        ∀ t, edgeOf f.blocks.val[b].instrs.val[j] = some t → t ∈ s) ∧
      (first = f.blocks.val[b].instrs.val.length → ∀ t ∈ termTargets f.blocks.val[b].term, t ∈ s) ∧
      (∀ t ∈ s, t.val < f.blocks.val.length → posv b < posv t.val) := by
    intro b hb
    obtain ⟨hp, -, s, ⟨first, a, b', c, d⟩, e⟩ := hcert b hb
    refine ⟨first, s, a, b', c, d, fun t ht hn => ?_⟩
    obtain ⟨htp, hlt⟩ := e t ht hn
    simp only [posv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
      List.getElem?_eq_getElem htp, Option.getD_some]
    exact hlt
  choose first s hfle hfch hmid hterm hfwd using hc2
  let P := 2 ^ 32
  let L := totalLen f
  let rank : Nat → Nat := fun u =>
    if hb : u.unpair.1 < f.blocks.val.length then
      (if u.unpair.2 ≤ first u.unpair.1 hb then
        (P - posv u.unpair.1) * (L + 1) + (L - u.unpair.2)
      else (P + 1) * (L + 1) + (L - u.unpair.2))
    else 0
  have rank_pp : ∀ b i (hb : b < f.blocks.val.length), rank (pp b i) =
      if i ≤ first b hb then (P - posv b) * (L + 1) + (L - i)
      else (P + 1) * (L + 1) + (L - i) := by
    intro b i hb
    simp only [rank, pp, Nat.unpair_pair, hb, ↓reduceDIte]
  refine ⟨(P + 1) * (L + 1) + L, ⟨⟨rank, ?_, ?_⟩⟩⟩
  · intro u
    simp only [rank]
    split
    · split
      · have := pre_le P L (posv u.unpair.1) u.unpair.2
        have : P * (L + 1) ≤ (P + 1) * (L + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      · omega
    · omega
  · intro u v he hnr
    obtain ⟨b, i, hb, rfl, hcase⟩ := hedge u v he
    have hnr' : ¬ ppReds f (pp b i) := fun h => hnr (hreds _ h)
    have hlenL := len_le_total f b hb
    -- the target of an uncharged edge from a pre-check point is ranked lower
    have fwd : ∀ t : ssa.BlockId, t.val < f.blocks.val.length → t ∈ s b hb → i ≤ L →
        i ≤ first b hb → rank (pp t.val 0) < rank (pp b i) := by
      intro t ht hts hiL hif
      have hlt := hfwd b hb t hts ht
      rw [rank_pp _ _ ht, rank_pp _ _ hb, if_pos (Nat.zero_le _), if_pos hif]
      exact rank_forward P L _ _ i (posv_lt _) hlt hiL
    -- any target block start is ranked below a post-check point
    have post : ∀ t : ssa.BlockId, t.val < f.blocks.val.length → ¬ i ≤ first b hb →
        rank (pp t.val 0) < rank (pp b i) := by
      intro t ht hif
      rw [rank_pp _ _ ht, rank_pp _ _ hb, if_pos (Nat.zero_le _), if_neg hif]
      have := pre_le P L (posv t.val) 0
      have : P * (L + 1) + L < (P + 1) * (L + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    rcases hcase with ⟨hi, rfl⟩ | ⟨hi, t, het, ht, rfl⟩ | ⟨rfl, t, htt, ht, rfl⟩
    · rw [rank_pp _ _ hb, rank_pp _ _ hb]
      by_cases hif : i ≤ first b hb
      · have hne : i ≠ first b hb := by
          intro heq
          exact hnr' ⟨b, i, hb, hi, rfl, by subst heq; exact hfch b hb hi⟩
        rw [if_pos hif, if_pos (by omega)]
        omega
      · rw [if_neg hif, if_neg (by omega)]
        omega
    · by_cases hif : i ≤ first b hb
      · exact fwd t ht (hmid b hb i hi hif t het) (by omega) hif
      · exact post t ht hif
    · by_cases hif : f.blocks.val[b].instrs.val.length ≤ first b hb
      · have heq : first b hb = f.blocks.val[b].instrs.val.length := by
          have := hfle b hb; omega
        exact fwd t ht (hterm b hb heq t htt) hlenL hif
      · exact post t ht hif

/-- **Bounded preemption of verified CoreSSA.** For any machine that follows the program-point
CFG of a function accepted by `verify_function` and honours the reduction contract
(`RedsContract`: each step out of a `RedsCheck cost ≥ 1` point consumes a reduction), every
yield-free execution is at most `reds₀ · (R+1) + R` steps long. -/
theorem verify_bounded_preemption (f : ssa.SsaFunction)
    (h : ssa.verify.verify_code f = ok 0#u8) (M : RedsMachine)
    (hedge : ∀ u v, M.edge u v → ppEdge f u v) (hreds : ∀ u, ppReds f u → M.isRedsNode u)
    (hm : RedsContract M) :
    ∃ R, ∀ n s s', QuietRun M n s s' → n ≤ M.reds s * (R + 1) + R := by
  obtain ⟨R, ⟨c⟩⟩ := verify_reduction_certificate f h M hedge hreds
  exact ⟨R, mach_bounded_preemption M R c hm⟩

end BeamcProofs.Ssa
