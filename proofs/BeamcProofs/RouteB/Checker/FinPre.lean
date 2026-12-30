import BeamcProofs.RouteB.Checker.RunOk
import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.PathValBridge

/-!
# `FIN-PRE-OF-FACTS` (LV, under `CUT-P-STEP-SRC`)

B3's decision step (`OkStep`'s `Fin`, `src_rows_sound`'s `finPre`) needs `KidsIn ∧ ArenaWF` of
every prefix of the arena after a row. Neither is kept step by step: both come from the final
arena's `arena_facts_ok` (`certcheck_mach.rs`), which the walk's `Facts` states. `Facts` carries
check (1) on the machine nodes (`Arena.WF (wArena ar)`) and on the value nodes (`ValKids`: every
operand `NONE` or earlier, the operand that is always there not `NONE`); a prefix inherits both.
Its third part, `LitsIn`, comes from the end arena's literal check (`litsIn_of_accepts`).
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable (kidsW)

/-- A decoded node is `Op` only if the extracted node is (the read leaves decode to `InReg` /
`InFlags` / `InMem`). -/
theorem ofExtractedLeaf_op {n : BeamcCore.Opt.ssa_sym.sym.Node} {o : U16} {a b : U32}
    (h : ofExtractedLeaf n = .Op o a b) : n = .Op o a b := by
  cases n <;> first
    | (simp only [ofExtractedLeaf, decodeLeaf] at h
       split_ifs at h <;> simp [ofExtracted] at h)
    | simp_all [ofExtractedLeaf, decodeLeaf, ofExtracted]

/-- A decoded node is `Fails` only if the extracted node is. -/
theorem ofExtractedLeaf_fails {n : BeamcCore.Opt.ssa_sym.sym.Node} {o : U16} {a b : U32}
    (h : ofExtractedLeaf n = .Fails o a b) : n = .Fails o a b := by
  cases n <;> first
    | (simp only [ofExtractedLeaf, decodeLeaf] at h
       split_ifs at h <;> simp [ofExtracted] at h)
    | simp_all [ofExtractedLeaf, decodeLeaf, ofExtracted]

/-- The value side reads an `op` node from an extracted `Op` (`OP_MAKE_TUPLE`'s operands swapped). -/
theorem absNode_op {n : BeamcCore.Opt.ssa_sym.sym.Node} {o p q : Nat}
    (h : BeamcProofs.SsaSym.Ext.absNode n = .op o p q) :
    ∃ (o' : U16) (a b : U32), n = .Op o' a b ∧
      ((o'.val = 14 ∧ p = b.val ∧ q = a.val) ∨ (o'.val ≠ 14 ∧ p = a.val ∧ q = b.val)) := by
  cases n with
  | Op o' a b =>
    refine ⟨o', a, b, rfl, ?_⟩
    simp only [BeamcProofs.SsaSym.Ext.absNode] at h
    split_ifs at h with h14
    · simp only [BeamcProofs.SsaSym.Node.op.injEq] at h
      exact Or.inl ⟨h14, h.2.1.symm, h.2.2.symm⟩
    · simp only [BeamcProofs.SsaSym.Node.op.injEq] at h
      exact Or.inr ⟨h14, h.2.1.symm, h.2.2.symm⟩
  | _ => simp [BeamcProofs.SsaSym.Ext.absNode] at h

/-- The value side reads a `fails` node from an extracted `Fails`. -/
theorem absNode_fails {n : BeamcCore.Opt.ssa_sym.sym.Node} {o p q : Nat}
    (h : BeamcProofs.SsaSym.Ext.absNode n = .fails o p q) :
    ∃ (o' : U16) (a b : U32), n = .Fails o' a b ∧ p = a.val ∧ q = b.val := by
  cases n with
  | Fails o' a b =>
    simp only [BeamcProofs.SsaSym.Ext.absNode, BeamcProofs.SsaSym.Node.fails.injEq] at h
    exact ⟨o', a, b, rfl, h.2.1.symm, h.2.2.symm⟩
  | Op o' a b =>
    simp only [BeamcProofs.SsaSym.Ext.absNode] at h
    split_ifs at h <;> simp at h
  | _ => simp [BeamcProofs.SsaSym.Ext.absNode] at h

/-- An optional operand of a node at `j` in the value side's form: `NONE` or earlier. -/
theorem opt_kid {a : U32} {j : Nat} (lt : a ≠ ssa_sym.sym.NONE → a.val < j) :
    a.val = BeamcProofs.SsaSym.NONE ∨ a.val < j := by
  by_cases ha : a = ssa_sym.sym.NONE
  · left; rw [ha]; exact BeamcProofs.SsaSym.Ext.none_val
  · exact Or.inr (lt ha)

/-- **FIN-PRE-OF-FACTS**: every prefix `a` of an arena `e` with the walk's `Facts` has its
children earlier (`KidsIn`) and is well formed on the value side (`ArenaWF`). This is B3's
`FinUnder e` (`OkStepSrc.lean`), from the final arena's `arena_facts_ok`. -/
theorem finPre_of_facts {e : BeamcCore.Opt.ssa_sym.sym.Arena}
    (fa : BeamcProofs.CertCheck.Walk.Facts e) :
    ∀ a : BeamcCore.Opt.ssa_sym.sym.Arena, a.nodes.val <+: e.nodes.val → KidsIn a ∧ ArenaWF a := by
  intro a pre
  obtain ⟨wf, -, -, sm, vk⟩ := fa
  have vka := vk.of_prefix pre
  have wfa : BeamcProofs.SsaSym.W.Arena.WF (wArena a) := fun i n hi =>
    wf i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix pre) hi)
  -- the extracted node under a decoded one
  have node_of : ∀ {x : Nat} {w : WNode}, (wArena a)[x]? = some w →
      ∃ n, a.nodes.val[x]? = some n ∧ ofExtractedLeaf n = w := by
    intro x w hx
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hx
    cases hn : a.nodes.val[x]? with
    | none => simp [hn] at hx
    | some n => exact ⟨n, rfl, by simpa [hn] using hx⟩
  refine ⟨?_, ?_, le_trans pre.length_le sm⟩
  · intro x w hx k hk hne
    have wwf := wfa x w hx
    have hop : ∀ o p q, w = .Op o p q → k = p ∨ k = q → k.val < x := by
      intro o p q hw hkpq
      subst hw
      obtain ⟨n, hn, hnw⟩ := node_of hx
      rw [ofExtractedLeaf_op hnw] at hn
      obtain ⟨hp, hq, -, -⟩ := (vka x o p q).1 hn
      rcases hkpq with rfl | rfl
      · exact hp hne
      · exact hq hne
    have hfl : ∀ o p q, w = .Fails o p q → k = p ∨ k = q → k.val < x := by
      intro o p q hw hkpq
      subst hw
      obtain ⟨n, hn, hnw⟩ := node_of hx
      rw [ofExtractedLeaf_fails hnw] at hn
      obtain ⟨hp, hq, -⟩ := (vka x o p q).2 hn
      rcases hkpq with rfl | rfl
      · exact hp hne
      · exact hq hne
    cases w
    all_goals simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hk
    all_goals first
      | exact hop _ _ _ rfl hk
      | exact hfl _ _ _ rfl hk
      | (dsimp only at wwf
         rcases hk with rfl | rfl <;> simp only [u] at wwf <;> omega)
      | (dsimp only at wwf
         subst hk; simp only [u] at wwf; omega)
  · intro j o p q hj
    have get : ∀ {m : BeamcProofs.SsaSym.Node}, (BeamcProofs.SsaSym.Ext.absArena a)[j]? = some m →
        ∃ n, a.nodes.val[j]? = some n ∧ BeamcProofs.SsaSym.Ext.absNode n = m := by
      intro m hm
      simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map] at hm
      cases hn : a.nodes.val[j]? with
      | none => simp [hn] at hm
      | some n => exact ⟨n, rfl, by simpa [hn] using hm⟩
    rcases hj with hj | hj
    · obtain ⟨n, hn, hm⟩ := get hj
      obtain ⟨o', a', b', rfl, hcase⟩ := absNode_op hm
      obtain ⟨ha, hb, h14, hn14⟩ := (vka j o' a' b').1 hn
      rcases hcase with ⟨e14, rfl, rfl⟩ | ⟨e14, rfl, rfl⟩
      · exact ⟨hb (h14 e14), opt_kid ha⟩
      · exact ⟨ha (hn14 e14), opt_kid hb⟩
    · obtain ⟨n, hn, hm⟩ := get hj
      obtain ⟨o', a', b', rfl, rfl, rfl⟩ := absNode_fails hm
      obtain ⟨ha, hb, hne⟩ := (vka j o' a' b').2 hn
      exact ⟨ha hne, opt_kid hb⟩

end BeamcProofs.RouteB.Cut.Word
