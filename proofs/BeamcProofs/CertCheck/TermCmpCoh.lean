/-
**CMPMEM-COH** (P1, 12-16; L1's W_TERM_CMP item 3, #1787): the walk keeps L1's `TermCmpVal`.

A resolved term comparison `TermCmp(x, a, b, e, n)` (`Opaque(termCmpCode e n x, a, b)`, made only
by `subst` from a segment's `Opaque(OPQ_TERM_CMP_SEG + x, a, b)`, `certcheck_mach.rs:644-653`) has
the word `termCmpWord x M (ρ a) (ρ b)` of the memory `M = E.cmpMem e n` that `subst` records for
`(e, n)`: the step's memory `R.mem`, which `HoldsM.mem` gives as the epoch's entry memory with the
epoch's first `n = st.mem.len` writes.

* `Extend.opqVal` evaluates a path-code node from `E.cmpMem` (`TERMCMP-OPQ-FREE`: `E.opaqueOp` is
  `none` on the termCmp codes, so `nodeVal` reaches `opqVal`); the extension `Ex` copies
  `cmpMem` / `termCmpWord`, so new nodes get the right word (`ρx_termCmp`) and `TermCmpVal`
  extends (`termCmpVal_extend`).
* **`TERMCMP-PROVENANCE`** (named premise, OPEN, P1): every arena node with a path code at
  `(e, n)` was made by `subst` at `(e, n)`, so its `cmpMem` entry is set. Rust: segments carry no
  path code (`opt_verify/seg.rs` `mach_tree_ok` refuses every non-leaf `Opaque`,
  `term_cmp_write_ok` admits only the segment code); only `subst` makes one.
-/
import BeamcProofs.CertCheck.Extend
import BeamcProofs.RouteB.E2.TermCmp

namespace BeamcProofs.CertCheck.TermCmpCoh

open Aeneas.Std
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Extend
open BeamcProofs.RouteB.E2.TermCmp
open BeamcProofs.Sim (Memory)

/-- The path code decodes to its `(e, n, x)`. -/
theorem termCmpCode_decode {e n x : Nat} (hx : x < 2) (he : e < termCmpEpochs)
    (hw : n < termCmpWrites) :
    2097152000 ≤ termCmpCode e n x ∧ termCmpCode e n x - 2097152000 < 67108864 ∧
      (termCmpCode e n x - 2097152000) / 2 / 65536 = e ∧
      (termCmpCode e n x - 2097152000) / 2 % 65536 = n ∧
      (termCmpCode e n x - 2097152000) % 2 = x := by
  unfold termCmpCode opqTermCmp termCmpWrites at *
  unfold termCmpEpochs at he
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> omega

/-- **`TERMCMP-OPQ-FREE`** (P1 statement; LV establishes it where the walk picks its environment,
and `Ex` copies `opaqueOp`): no uninterpreted operation at the term-comparison codes. -/
def TermCmpOpqFree (E : WEnv) : Prop :=
  ∀ k wa wb, (k = opqTermCmpSeg ∨ k = opqTermCmpSeg + 1 ∨
    (opqTermCmp ≤ k ∧ k - opqTermCmp < 2 * termCmpEpochs * termCmpWrites)) →
    E.opaqueOp k wa wb = none

/-- **`TERMCMP-PROVENANCE`**'s content at one arena: every path-code node's `cmpMem` entry is
set. -/
def CmpCover (A : WArena) (E : WEnv) : Prop :=
  ∀ (i : Nat) (k a b : U32) (e n x : Nat), A[i]? = some (WNode.Opaque k a b) →
    u k = termCmpCode e n x → x < 2 → e < termCmpEpochs → n < termCmpWrites →
    (E.cmpMem e n).isSome

variable {A : WArena} {n0 : Nat} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
  {fv : Nat → BitVec 64} {flv : Nat → FlagState}

/-- A new path-code node's word: the comparison of the recorded memory. -/
theorem ρx_termCmp (wf : Arena.WF A) (opf : TermCmpOpqFree E) {i : Nat} (hi : n0 ≤ i)
    {k a b : U32} {e n x : Nat} {M : Memory} (hn : A[i]? = some (.Opaque k a b))
    (hk : u k = termCmpCode e n x) (hx : x < 2) (he : e < termCmpEpochs)
    (hw : n < termCmpWrites) (hM : E.cmpMem e n = some M) :
    ρx A n0 E ρ φ fv flv i = E.termCmpWord (BitVec.ofNat 64 x) M
      (ρx A n0 E ρ φ fv flv (u a)) (ρx A n0 E ρ φ fv flv (u b)) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := termCmpCode_decode hx he hw
  have hku : k.val = termCmpCode e n x := hk
  rw [ρx_new wf hi, hn]
  simp only [nodeVal]
  rw [opf (u k) _ _ (.inr (.inr ⟨by rw [hk]; unfold termCmpCode; omega,
    by rw [hk]; unfold termCmpCode termCmpEpochs termCmpWrites at *; omega⟩))]
  have nl : ¬ (279773184 ≤ termCmpCode e n x ∧ termCmpCode e n x - 279773184 < 256) := by omega
  have nf : termCmpCode e n x ≠ 61862 := by omega
  simp only [opqVal, hku]
  rw [if_neg nl, if_neg nf, if_pos ⟨d1, d2⟩, d3, d4, d5, hM]

/-- **`TermCmpVal` extends** over `Ex`: old nodes keep their words and `cmpMem` entries
(`cmpMem` agrees on every entry an old node uses, `CmpCover`); new path-code nodes get their word
from `opqVal` (`ρx_termCmp`). -/
theorem termCmpVal_extend (wf : Arena.WF A) {old : WArena} (pre : old <+: A)
    (hn0 : old.length = n0) (opf : TermCmpOpqFree E) (tv : TermCmpVal old E ρ) :
    TermCmpVal A (Ex A n0 E ρ φ fv flv) (ρx A n0 E ρ φ fv flv) := by
  intro i k a b e n x M hn hk hx he hw hM
  have hM' : E.cmpMem e n = some M := hM
  show ρx A n0 E ρ φ fv flv i = E.termCmpWord _ M _ _
  by_cases hi : i < n0
  · have hc := wf i _ hn
    have ho : old[i]? = some (.Opaque k a b) := by rw [← old_at pre (i := i) (by omega)]; exact hn
    rw [ρx_old hi, ρx_old (lt_trans hc.1 hi), ρx_old (lt_trans hc.2 hi)]
    exact tv i k a b e n x M ho hk hx he hw hM'
  · exact ρx_termCmp wf opf (by omega) hn hk hx he hw hM'

/-- **`TermCmpVal` from an epoch on** (P1 12-16): only the path-code nodes of epoch `floor` or later
are pinned. A collection relocates the operands' words (`gcMach_of_site`, `relocW` on value
nodes) but not a `TermCmp` node's word, so the walk keeps the property from the last collection's
epoch on; the checker refuses older ones (BIFCMP-EPOCH-CARRY: `floor ≤ e ≤ ep`). -/
def TermCmpValFrom (floor : Nat) (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) : Prop :=
  ∀ i (k a b : U32) e n x M, A[i]? = some (WNode.Opaque k a b) →
    u k = termCmpCode e n x → x < 2 → floor ≤ e → e < termCmpEpochs → n < termCmpWrites →
    E.cmpMem e n = some M →
    ρ i = E.termCmpWord (BitVec.ofNat 64 x) M (ρ (u a)) (ρ (u b))

/-- L1's premise at one node, from `TermCmpValFrom` when the node is not older than the floor
(the checker's `floor ≤ e`). -/
theorem termCmpVal_at {floor : Nat} {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64}
    (tv : TermCmpValFrom floor A E ρ) {i : Nat} {k a b : U32} {e n x : Nat} {M : Memory}
    (hn : A[i]? = some (.Opaque k a b)) (hk : u k = termCmpCode e n x) (hx : x < 2)
    (hf : floor ≤ e) (he : e < termCmpEpochs) (hw : n < termCmpWrites)
    (hM : E.cmpMem e n = some M) :
    ρ i = E.termCmpWord (BitVec.ofNat 64 x) M (ρ (u a)) (ρ (u b)) :=
  tv i k a b e n x M hn hk hx hf he hw hM

/-- `TermCmpValFrom` extends over `Ex` (as `termCmpVal_extend`). -/
theorem termCmpValFrom_extend {floor : Nat} (wf : Arena.WF A) {old : WArena} (pre : old <+: A)
    (hn0 : old.length = n0) (opf : TermCmpOpqFree E) (tv : TermCmpValFrom floor old E ρ) :
    TermCmpValFrom floor A (Ex A n0 E ρ φ fv flv) (ρx A n0 E ρ φ fv flv) := by
  intro i k a b e n x M hn hk hx hf he hw hM
  have hM' : E.cmpMem e n = some M := hM
  show ρx A n0 E ρ φ fv flv i = E.termCmpWord _ M _ _
  by_cases hi : i < n0
  · have hc := wf i _ hn
    have ho : old[i]? = some (.Opaque k a b) := by rw [← old_at pre (i := i) (by omega)]; exact hn
    rw [ρx_old hi, ρx_old (lt_trans hc.1 hi), ρx_old (lt_trans hc.2 hi)]
    exact tv i k a b e n x M ho hk hx hf he hw hM'
  · exact ρx_termCmp wf opf (by omega) hn hk hx he hw hM'

/-- A later floor pins fewer nodes. -/
theorem TermCmpValFrom.mono {f f' : Nat} {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : f ≤ f') (tv : TermCmpValFrom f A E ρ) : TermCmpValFrom f' A E ρ :=
  fun i k a b e n x M hn hk hx hf he hw hM => tv i k a b e n x M hn hk hx (le_trans h hf) he hw hM

end BeamcProofs.CertCheck.TermCmpCoh
