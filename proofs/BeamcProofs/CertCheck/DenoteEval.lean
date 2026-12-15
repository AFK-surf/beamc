import BeamcProofs.CertCheck.EvalStable

/-!
# On a machine tree the relational denotation is the functional word (rule 5)

The L1 `SymStep` lemmas conclude relational facts (`HoldsW` / `DenoteW`, `SsaSym/DenoteW.lean`).
On a machine tree (no value node, no `Load`, no non-leaf `Opaque`) the relation is a function of
the reads: under a coherent ρ (`PathVal`) every denoted word is `evalC` (`denote_eval`). This is
how the step obligation turns L1's per-location facts into the walk's `HoldsM`.
-/

namespace BeamcProofs.CertCheck.DenoteEval

open Aeneas.Std
open BeamcProofs.Sim (shiftVal cmpCond boolWord)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable

theorem mt_inv {ar : WArena} {x : Nat} (mt : MachTree ar x) :
    ∃ w, ar[x]? = some w ∧ allowedW w = true ∧ flagsPlaced ar w ∧
      (∀ k ∈ kidsW w, k.val < x) ∧ (∀ k ∈ kidsW w, MachTree ar k.val) := by
  cases mt with
  | mk hw ha hf hlt hmt => exact ⟨_, hw, ha, hf, hlt, hmt⟩

/-- No word denotes the flags leaf alone. -/
theorem not_denote_flags {ar : WArena} {E : WEnv} {R : Reads} {x : Nat} {w : BitVec 64}
    (hx : ar[x]? = some .InFlags) (d : DenoteW ar E R x w) : False := by
  cases d <;> simp_all [isValueNode]

theorem isFlagsLeaf_some {o : Option WNode} (h : isFlagsLeaf o = true) : o = some .InFlags := by
  cases o with
  | none => simp [isFlagsLeaf] at h
  | some w => cases w <;> simp_all [isFlagsLeaf]

/-- **The relational denotation of a machine-tree node is its word at the step.** -/
theorem denote_eval {ar : WArena} {E : WEnv} {ρ : Nat → BitVec 64} {R : Reads}
    (pv : PathVal ar E ρ) {x : Nat} {w : BitVec 64} (d : DenoteW ar E R x w)
    (mt : MachTree ar x) : w = evalC ar E ρ R x := by
  induction d with
  | value hl hn hv hr =>
    obtain ⟨w', hw', hal, -⟩ := mt_inv mt
    rw [hw'] at hn
    cases w' <;> simp_all [isValueNode, allowedW]
  | imm hn =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]
    exact (pv.imm _ _ hn).symm
  | fresh hn hw =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]
    have := pv.fresh _ _ hn; rw [hw] at this; exact Option.some.inj this
  | spEntry hn =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]; exact (pv.spEntry _ hn).symm
  | ctx hn =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]; exact (pv.ctx _ hn).symm
  | csr hn hw =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]
    have := pv.csr _ _ hn; rw [hw] at this; exact Option.some.inj this
  | callRet hn hw =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]
    have := pv.callRet _ _ _ hn; rw [hw] at this; exact Option.some.inj this
  | callExc hn hw =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]
    have := pv.callExc _ _ hn; rw [hw] at this; exact Option.some.inj this
  | literal hn hw =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]
    have := pv.literal _ _ hn; rw [hw] at this; exact Option.some.inj this
  | xentry hn hw =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]
    have := pv.xentry _ _ hn; rw [hw] at this; exact Option.some.inj this
  | xret hn =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]; exact (pv.xret _ hn).symm
  | primDesc hn hw =>
    unfold evalC; simp only [evalW]; rw [hn]; simp only [evalNode]
    have := pv.primDesc _ _ hn; rw [hw] at this; exact Option.some.inj this
  | inReg hn =>
    unfold evalC; simp only [evalW]; rw [hn]; rfl
  | @inMem i a width wa hn lt ha iha =>
    obtain ⟨w', hw', -, -, hklt, hkmt⟩ := mt_inv mt
    rw [hw'] at hn; cases hn
    have ma := hkmt a (by simp [kidsW])
    unfold evalC; simp only [evalW]; rw [hw']; simp only [evalNode, u]
    rw [iha ma, evalC, evalW_stable (List.prefix_refl _) ma i lt]
    try rfl
  | @load i a e wa m hn lt ha hm iha =>
    obtain ⟨w', hw', hal, -⟩ := mt_inv mt
    rw [hw'] at hn; cases hn; simp [allowedW] at hal
  | @opaqueOp i k a b wa wb w hn lt ha hb hw iha ihb =>
    obtain ⟨w', hw', hal, -⟩ := mt_inv mt
    rw [hw'] at hn; cases hn; simp [allowedW] at hal
  | @add i a b wa wb hn lt ha hb iha ihb =>
    obtain ⟨w', hw', -, -, hklt, hkmt⟩ := mt_inv mt
    rw [hw'] at hn; cases hn
    have ma := hkmt a (by simp [kidsW]); have mb := hkmt b (by simp [kidsW])
    unfold evalC; simp only [evalW]; rw [hw']; simp only [evalNode, u]
    rw [iha ma, ihb mb, evalC, evalC, evalW_stable (List.prefix_refl _) ma i lt.1,
      evalW_stable (List.prefix_refl _) mb i lt.2]
    try rfl
  | @sub i a b wa wb hn lt ha hb iha ihb =>
    obtain ⟨w', hw', -, -, hklt, hkmt⟩ := mt_inv mt
    rw [hw'] at hn; cases hn
    have ma := hkmt a (by simp [kidsW]); have mb := hkmt b (by simp [kidsW])
    unfold evalC; simp only [evalW]; rw [hw']; simp only [evalNode, u]
    rw [iha ma, ihb mb, evalC, evalC, evalW_stable (List.prefix_refl _) ma i lt.1,
      evalW_stable (List.prefix_refl _) mb i lt.2]
    try rfl
  | @and i a b wa wb hn lt ha hb iha ihb =>
    obtain ⟨w', hw', -, -, hklt, hkmt⟩ := mt_inv mt
    rw [hw'] at hn; cases hn
    have ma := hkmt a (by simp [kidsW]); have mb := hkmt b (by simp [kidsW])
    unfold evalC; simp only [evalW]; rw [hw']; simp only [evalNode, u]
    rw [iha ma, ihb mb, evalC, evalC, evalW_stable (List.prefix_refl _) ma i lt.1,
      evalW_stable (List.prefix_refl _) mb i lt.2]
    try rfl
  | @or i a b wa wb hn lt ha hb iha ihb =>
    obtain ⟨w', hw', -, -, hklt, hkmt⟩ := mt_inv mt
    rw [hw'] at hn; cases hn
    have ma := hkmt a (by simp [kidsW]); have mb := hkmt b (by simp [kidsW])
    unfold evalC; simp only [evalW]; rw [hw']; simp only [evalNode, u]
    rw [iha ma, ihb mb, evalC, evalC, evalW_stable (List.prefix_refl _) ma i lt.1,
      evalW_stable (List.prefix_refl _) mb i lt.2]
    try rfl
  | @xor i a b wa wb hn lt ha hb iha ihb =>
    obtain ⟨w', hw', -, -, hklt, hkmt⟩ := mt_inv mt
    rw [hw'] at hn; cases hn
    have ma := hkmt a (by simp [kidsW]); have mb := hkmt b (by simp [kidsW])
    unfold evalC; simp only [evalW]; rw [hw']; simp only [evalNode, u]
    rw [iha ma, ihb mb, evalC, evalC, evalW_stable (List.prefix_refl _) ma i lt.1,
      evalW_stable (List.prefix_refl _) mb i lt.2]
    try rfl
  | @mul i a b wa wb hn lt ha hb iha ihb =>
    obtain ⟨w', hw', -, -, hklt, hkmt⟩ := mt_inv mt
    rw [hw'] at hn; cases hn
    have ma := hkmt a (by simp [kidsW]); have mb := hkmt b (by simp [kidsW])
    unfold evalC; simp only [evalW]; rw [hw']; simp only [evalNode, u]
    rw [iha ma, ihb mb, evalC, evalC, evalW_stable (List.prefix_refl _) ma i lt.1,
      evalW_stable (List.prefix_refl _) mb i lt.2]
    try rfl
  | @shift i s a k op wa hn lt hs ha iha =>
    obtain ⟨w', hw', -, -, hklt, hkmt⟩ := mt_inv mt
    rw [hw'] at hn; cases hn
    have ma := hkmt a (by simp [kidsW])
    unfold evalC; simp only [evalW]; rw [hw']; simp only [evalNode, hs, u]
    rw [iha ma, evalC, evalW_stable (List.prefix_refl _) ma i lt]
    try rfl
  | @condFlags i c f cond r hn lt hf hc hr =>
    unfold evalC; simp only [evalW]; rw [hn]
    simp only [evalNode, hc, hf, isFlagsLeaf, and_self, if_true, hr, optWord]
  | @setCC i c a b cond wa wb r hn lt hc ha hb hr iha ihb =>
    obtain ⟨w', hw', -, hfp, hklt, hkmt⟩ := mt_inv mt
    rw [hw'] at hn; cases hn
    have ma := hkmt a (by simp [kidsW]); have mb := hkmt b (by simp [kidsW])
    have nfa : isFlagsLeaf ar[a.val]? = false := by
      cases e : isFlagsLeaf ar[a.val]?
      · rfl
      · exact (not_denote_flags (isFlagsLeaf_some e) ha).elim
    unfold evalC; simp only [evalW]; rw [hw']
    simp only [evalNode, hc, u, nfa, Bool.false_eq_true, false_and, if_false]
    have ea : evalW ar E ρ R i a.val = wa := by
      rw [evalW_stable (List.prefix_refl _) ma i lt.1, iha ma]; rfl
    have eb : evalW ar E ρ R i b.val = wb := by
      rw [evalW_stable (List.prefix_refl _) mb i lt.2, ihb mb]; rfl
    rw [ea, eb, hr]

end BeamcProofs.CertCheck.DenoteEval
