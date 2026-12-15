import BeamcProofs.CertCheck.Live

/-!
# Re-evaluating a word arena from new value words (`SumVal.reval`; F-A for B3's rule 9)

`Arena::add` flattens and cancels (`x - x`), so the node it returns may no longer reach a cancelled
operand. After a collection such an operand can be dead: the path valuation `ρ` then says nothing
about its word. `SumVal.reval` re-evaluates the arena from any choice `g` of value-node words: `σ`
takes `g` on every value node, satisfies the node equations `add` reads (`SumVal`), and agrees with
`ρ` on every node whose reachable value nodes (`Live.Reaches`, which stops at value nodes) all have
`g = ρ`. With `add_sound` at `σ` the caller gets `ρ r = σ r = σ a ± σ b` with `σ a`, `σ b` the
operands' value words, and no word for a cancelled term.

`σ` is defined by recursion on the node index: a value node is `g`, `Imm c` is `c`, the six word
operations `add` reads combine their operands' `σ`, and every other node keeps `ρ`. The arena's
well-formedness (`Arena.WF`: operands are earlier nodes) gives the recursion's measure; an operand
that is not earlier (excluded by `WF`) also keeps `ρ`, so the definition needs no premise.
-/

namespace BeamcProofs.CertCheck.AddReval

open Aeneas.Std
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.ArenaFacts (Arena)
open BeamcProofs.CertCheck.AddSound (SumVal)
open BeamcProofs.CertCheck.Live (Kid Reaches)
open BeamcProofs.CertCheck.EvalStable (kidsW)

/-- Node `i` of `T` is a value node (as `Live` and `DenoteW` read it). -/
def isVal (T : Arena) (i : Nat) : Bool := (wArena T)[i]?.any isValueNode

theorem wArena_getElem? (T : Arena) (i : Nat) :
    (wArena T)[i]? = (T.nodes.val[i]?).map ofExtractedLeaf := by
  simp [wArena]

/-- The six word operations `Arena::add`'s `SumVal` reads, with their word function. -/
def op2 : BeamcCore.Opt.ssa_sym.sym.Node → Option (U32 × U32 × (BitVec 64 → BitVec 64 → BitVec 64))
  | .Add a b => some (a, b, (· + ·))
  | .Sub a b => some (a, b, (· - ·))
  | .And a b => some (a, b, (· &&& ·))
  | .Or a b => some (a, b, (· ||| ·))
  | .Xor a b => some (a, b, (· ^^^ ·))
  | .Mul a b => some (a, b, (· * ·))
  | _ => none

variable (T : Arena) (g ρ : Nat → BitVec 64)

/-- The re-evaluated words. -/
def sigma (i : Nat) : BitVec 64 :=
  if isVal T i then g i
  else
    match h : T.nodes.val[i]? with
    | some (.Imm c) => c.bv
    | some n =>
      match hn : op2 n with
      | some (a, b, f) =>
        if ha : a.val < i then
          if hb : b.val < i then f (sigma a.val) (sigma b.val) else ρ i
        else ρ i
      | none => ρ i
    | none => ρ i
termination_by i
decreasing_by all_goals omega

variable {T g ρ}

/-- The extracted `Imm` / word operations are not value nodes (no read-leaf decoding applies). -/
theorem isVal_of_op2 {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node} {x : U32 × U32 × (BitVec 64 → BitVec 64 → BitVec 64)}
    (hi : T.nodes.val[i]? = some n) (hn : op2 n = some x) : isVal T i = false := by
  unfold isVal
  rw [wArena_getElem?, hi]
  cases n <;> simp [op2] at hn <;> simp [ofExtractedLeaf, decodeLeaf, ofExtracted, isValueNode]

theorem isVal_of_imm {i : Nat} {c : U64} (hi : T.nodes.val[i]? = some (.Imm c)) : isVal T i = false := by
  unfold isVal
  rw [wArena_getElem?, hi]
  simp [ofExtractedLeaf, decodeLeaf, ofExtracted, isValueNode]

theorem sigma_val {i : Nat} (hv : isVal T i = true) : sigma T g ρ i = g i := by
  rw [sigma, if_pos hv]

theorem sigma_imm {i : Nat} {c : U64} (hi : T.nodes.val[i]? = some (.Imm c)) :
    sigma T g ρ i = c.bv := by
  rw [sigma, if_neg (by simp [isVal_of_imm hi])]
  split
  · rename_i c' hc
    rw [hi] at hc; cases hc; rfl
  · rename_i n' hne hc
    rw [hi] at hc; cases hc; exact (hne c rfl).elim
  · rename_i hc
    rw [hi] at hc; cases hc

theorem sigma_op2 {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node} {a b : U32}
    {f : BitVec 64 → BitVec 64 → BitVec 64}
    (hi : T.nodes.val[i]? = some n) (hn : op2 n = some (a, b, f)) (ha : a.val < i) (hb : b.val < i) :
    sigma T g ρ i = f (sigma T g ρ a.val) (sigma T g ρ b.val) := by
  rw [sigma, if_neg (by simp [isVal_of_op2 hi hn])]
  split
  · rename_i c hc
    rw [hi] at hc; cases hc; simp [op2] at hn
  · rename_i n' hne hc
    rw [hi] at hc; cases hc
    split
    · rename_i a' b' f' hn'
      rw [hn] at hn'; cases hn'
      rw [dif_pos ha, dif_pos hb]
    · rename_i hn'; rw [hn] at hn'; cases hn'
  · rename_i hc; rw [hi] at hc; cases hc

theorem sigma_other {i : Nat} (hv : isVal T i = false)
    (himm : ∀ c, T.nodes.val[i]? ≠ some (.Imm c))
    (hop : ∀ n, T.nodes.val[i]? = some n → op2 n = none) : sigma T g ρ i = ρ i := by
  rw [sigma, if_neg (by simp [hv])]
  split
  · rename_i c hc; exact absurd hc (himm c)
  · rename_i n' _ hc
    split
    · rename_i hn'; rw [hop _ hc] at hn'; cases hn'
    · rfl
  · rfl

/-- `WF` for the six word operations: their operands are earlier nodes. -/
theorem wf_op2 (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena T)) {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node} {a b : U32}
    {f : BitVec 64 → BitVec 64 → BitVec 64}
    (hi : T.nodes.val[i]? = some n) (hn : op2 n = some (a, b, f)) : a.val < i ∧ b.val < i := by
  have w := wf i (ofExtractedLeaf n) (by rw [wArena_getElem?, hi]; rfl)
  cases n <;> simp [op2] at hn <;> obtain ⟨rfl, rfl, -⟩ := hn <;>
    simpa [ofExtractedLeaf, decodeLeaf, ofExtracted, u] using w

/-- The word operation's `SumVal` field, for any valuation. -/
theorem op2_eq {v : Nat → BitVec 64} (hs : SumVal v T) {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    {a b : U32} {f : BitVec 64 → BitVec 64 → BitVec 64}
    (hi : T.nodes.val[i]? = some n) (hn : op2 n = some (a, b, f)) : v i = f (v a.val) (v b.val) := by
  cases n <;> simp [op2] at hn <;> obtain ⟨rfl, rfl, rfl⟩ := hn
  · exact hs.add _ _ _ hi
  · exact hs.sub _ _ _ hi
  · exact hs.band _ _ _ hi
  · exact hs.bor _ _ _ hi
  · exact hs.bxor _ _ _ hi
  · exact hs.mul _ _ _ hi

/-- `σ` satisfies the node equations `add` reads. -/
theorem sigma_sumVal (hs : SumVal ρ T) (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena T)) : SumVal (sigma T g ρ) T := by
  have op : ∀ (i : Nat) (n : BeamcCore.Opt.ssa_sym.sym.Node) (a b : U32)
      (f : BitVec 64 → BitVec 64 → BitVec 64), T.nodes.val[i]? = some n → op2 n = some (a, b, f) →
      sigma T g ρ i = f (sigma T g ρ a.val) (sigma T g ρ b.val) := fun i n a b f hi hn =>
    let ⟨ha, hb⟩ := wf_op2 wf hi hn
    sigma_op2 hi hn ha hb
  exact ⟨fun i c hi => sigma_imm hi,
    fun i a b hi => op i _ a b _ hi rfl, fun i a b hi => op i _ a b _ hi rfl, hs.small,
    fun i a b hi => op i _ a b _ hi rfl, fun i a b hi => op i _ a b _ hi rfl,
    fun i a b hi => op i _ a b _ hi rfl, fun i a b hi => op i _ a b _ hi rfl⟩

/-- An operand of a word operation is a `Live.Kid`. -/
theorem kid_of_op2 {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node} {a b : U32}
    {f : BitVec 64 → BitVec 64 → BitVec 64}
    (hi : T.nodes.val[i]? = some n) (hn : op2 n = some (a, b, f)) :
    Kid (wArena T) i a.val ∧ Kid (wArena T) i b.val := by
  have get : (wArena T)[i]? = some (ofExtractedLeaf n) := by rw [wArena_getElem?, hi]; rfl
  cases n <;> simp [op2] at hn <;> obtain ⟨rfl, rfl, -⟩ := hn <;>
    exact ⟨⟨_, get, by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, isValueNode], _,
        by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW], rfl⟩,
      ⟨_, get, by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, isValueNode], _,
        by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW], rfl⟩⟩

/-- `σ` agrees with `ρ` on every node whose reachable value nodes all have `g = ρ`. -/
theorem sigma_agree (hs : SumVal ρ T) (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena T)) :
    ∀ y, (∀ z, Reaches (wArena T) y z → isVal T z = true → g z = ρ z) → sigma T g ρ y = ρ y := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro agree
    by_cases hv : isVal T y = true
    · rw [sigma_val hv]; exact agree y Relation.ReflTransGen.refl hv
    · have hv' : isVal T y = false := by simpa using hv
      cases hy : T.nodes.val[y]? with
      | none => exact sigma_other hv' (by simp [hy]) (by simp [hy])
      | some n =>
        by_cases himm : ∃ c, n = .Imm c
        · obtain ⟨c, rfl⟩ := himm
          rw [sigma_imm hy, hs.imm _ _ hy]
        · cases hn : op2 n with
          | none =>
            exact sigma_other hv' (fun c e => himm ⟨c, by rw [hy] at e; exact (Option.some.inj e)⟩)
              (fun n' e => by rw [hy] at e; cases e; exact hn)
          | some x =>
            obtain ⟨a, b, f⟩ := x
            obtain ⟨ha, hb⟩ := wf_op2 wf hy hn
            obtain ⟨ka, kb⟩ := kid_of_op2 hy hn
            rw [sigma_op2 hy hn ha hb, op2_eq hs hy hn,
              ih _ ha (fun z r hz => agree z (Relation.ReflTransGen.head ka r) hz),
              ih _ hb (fun z r hz => agree z (Relation.ReflTransGen.head kb r) hz)]

/-- **Re-evaluation** (B3's statement): from new value-node words `g`, a valuation `σ` that
satisfies `SumVal`, takes `g` on every value node, and agrees with `ρ` on every node whose
reachable value nodes all have `g = ρ`. -/
theorem _root_.BeamcProofs.CertCheck.AddSound.SumVal.reval {T : Arena} {ρ : Nat → BitVec 64}
    (hs : SumVal ρ T) (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena T)) (g : Nat → BitVec 64) :
    ∃ σ, SumVal σ T ∧ (∀ i, ((wArena T)[i]?.any isValueNode) = true → σ i = g i) ∧
      ∀ y, (∀ z, Reaches (wArena T) y z → ((wArena T)[z]?.any isValueNode) = true → g z = ρ z) →
        σ y = ρ y :=
  ⟨sigma T g ρ, sigma_sumVal hs wf, fun _ hv => sigma_val hv, sigma_agree hs wf⟩

end BeamcProofs.CertCheck.AddReval
