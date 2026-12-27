/-
**CMPMEM-COH** (P1, 12-16; prophecy form 12-17, lead's ruling 12-16 21:00; L1's W_TERM_CMP item 3,
#1787): the walk keeps L1's `TermCmpVal`.

A resolved term comparison `TermCmp(x, a, b, e, n)` (`Opaque(termCmpCode e n x, a, b)`, made only
by `subst` from a segment's `Opaque(OPQ_TERM_CMP_SEG + x, a, b)`, `certcheck_mach.rs:644-653`) has
the word `termCmpWord x M (ρ a) (ρ b)` of its slot's memory `M` (`E.cmpMem e n`; any for a slot
without one, `WEnv.slotMem`), in the view its epoch opened with (`E.memAt.view e`).

* `Extend.opqVal` evaluates a path-code node from `E.cmpMem` (`TERMCMP-OPQ-FREE`: `E.opaqueOp` is
  `none` on the termCmp codes, so `nodeVal` reaches `opqVal`); the extension `Ex` copies
  `cmpMem` / `termCmpWord`, so new nodes get the right word (`ρx_termCmp`) and `TermCmpVal`
  extends (`termCmpVal_extend`, `cmpInv_extend`). A collection evaluates the whole arena afresh
  (`Collect.collectVal` is `ρx` from `0`), so `TermCmpVal` holds of every node after it
  (`cmpInv_whole`).
* `E.cmpMem` is the path's prophecy `cm` (`Walk.CohAt`), fixed at the path's start
  (**`CMPMEM-PROPHECY`**); a substitution checks it, it records nothing
  (`TermCmpSubst.subst_cmp`).
-/
import BeamcProofs.CertCheck.Extend
import BeamcProofs.RouteB.E2.TermCmpCode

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

variable {A : WArena} {n0 : Nat} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
  {fv : Nat → BitVec 64} {flv : Nat → FlagState}

/-- A new path-code node's word: the comparison of the recorded memory. -/
theorem ρx_termCmp (wf : Arena.WF A) (opf : TermCmpOpqFree E) {i : Nat} (hi : n0 ≤ i)
    {k a b : U32} {e n x : Nat} (hn : A[i]? = some (.Opaque k a b))
    (hk : u k = termCmpCode e n x) (hx : x < 2) (he : e < termCmpEpochs)
    (hw : n < termCmpWrites) :
    ρx A n0 E ρ φ fv flv i = E.termCmpWord (E.memAt.view e) (BitVec.ofNat 64 x) (E.slotMem e n)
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
  rw [if_neg nl, if_neg nf, if_pos ⟨d1, d2⟩, d3, d4, d5]

/-- **`TermCmpVal` extends** over `Ex`: old nodes keep their words and `cmpMem` entries
(`cmpMem` agrees on every entry an old node uses, `CmpCover`); new path-code nodes get their word
from `opqVal` (`ρx_termCmp`). -/
theorem termCmpVal_extend (wf : Arena.WF A) {old : WArena} (pre : old <+: A)
    (hn0 : old.length = n0) (opf : TermCmpOpqFree E) (tv : TermCmpVal old E ρ) :
    TermCmpVal A (Ex A n0 E ρ φ fv flv) (ρx A n0 E ρ φ fv flv) := by
  intro i k a b e n x hn hk hx he hw
  show ρx A n0 E ρ φ fv flv i = E.termCmpWord (E.memAt.view e) _ (E.slotMem e n) _ _
  by_cases hi : i < n0
  · have hc := wf i _ hn
    have ho : old[i]? = some (.Opaque k a b) := by rw [← old_at pre (i := i) (by omega)]; exact hn
    rw [ρx_old hi, ρx_old (lt_trans hc.1 hi), ρx_old (lt_trans hc.2 hi)]
    exact tv i k a b e n x ho hk hx he hw
  · exact ρx_termCmp wf opf (by omega) hn hk hx he hw

/-! ## The walk's invariant (CMPMEM-COH, prophecy form; P1 12-17) -/

/-- **The walk's term-comparison invariant**: every path-code node has the
comparison word of its slot's memory and its operands' words (L1's `TermCmpVal`), and the environment
has no uninterpreted operation at the term-comparison codes. The slots' memories are the path's
prophecy (`CohAt`'s `cm`), so the invariant does not depend on which path made a node. -/
def CmpInv (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) : Prop :=
  TermCmpVal A E ρ ∧ TermCmpOpqFree E

/-- `CmpInv` extends over `Ex`. -/
theorem cmpInv_extend (wf : Arena.WF A) {old : WArena} (pre : old <+: A)
    (hn0 : old.length = n0) (ci : CmpInv old E ρ) :
    CmpInv A (Ex A n0 E ρ φ fv flv) (ρx A n0 E ρ φ fv flv) :=
  ⟨termCmpVal_extend wf pre hn0 ci.2 ci.1, fun k wa wb hk => ci.2 k wa wb hk⟩

/-- `CmpInv` for a whole arena evaluated afresh (`Ex` from `0`: the path's start, a collection). -/
theorem cmpInv_whole (wf : Arena.WF A) (opf : TermCmpOpqFree E) :
    CmpInv A (Ex A 0 E ρ φ fv flv) (ρx A 0 E ρ φ fv flv) :=
  cmpInv_extend (old := []) wf (List.nil_prefix) rfl
    ⟨fun _ _ _ _ _ _ _ hn => by simp at hn, opf⟩

/-- `CmpInv` reads only the epochs' opening views and the comparison fields of the environment. -/
theorem CmpInv.congr {E E' : WEnv} (ci : CmpInv A E ρ) (h1 : E'.cmpMem = E.cmpMem)
    (h2 : E'.termCmpWord = E.termCmpWord) (h3 : E'.opaqueOp = E.opaqueOp)
    (h4 : E'.memAt = E.memAt) : CmpInv A E' ρ := by
  obtain ⟨tv, opf⟩ := ci
  refine ⟨fun i k a b e n x hn hk hx he hw => ?_, fun k wa wb hk => by rw [h3]; exact opf k wa wb hk⟩
  have hs : E'.slotMem e n = E.slotMem e n := by unfold WEnv.slotMem; rw [h1]
  rw [h2, h4, hs]; exact tv i k a b e n x hn hk hx he hw

/-- `CmpInv` on a longer arena gives it on a prefix. -/
theorem CmpInv.prefix {old : WArena} (pre : old <+: A) (ci : CmpInv A E ρ) : CmpInv old E ρ := by
  refine ⟨fun i k a b e n x hn hk hx he hw => ci.1 i k a b e n x ?_ hk hx he hw, ci.2⟩
  obtain ⟨t, rfl⟩ := pre
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1]; exact hn

/-- The same valuation on a grown arena with no new path-code node keeps `CmpInv`. -/
theorem CmpInv.grow {old : WArena} (pre : old <+: A) (ci : CmpInv old E ρ)
    (nn : ∀ (i : Nat) (k a b : U32) (e n x : Nat), old.length ≤ i → A[i]? = some (WNode.Opaque k a b) →
      u k = termCmpCode e n x → x < 2 → e < termCmpEpochs → n < termCmpWrites → False) :
    CmpInv A E ρ := by
  refine ⟨fun i k a b e n x hn hk hx he hw => ?_, ci.2⟩
  by_cases hi : i < old.length
  · exact ci.1 i k a b e n x (by rw [← old_at pre (i := i) hi]; exact hn) hk hx he hw
  · exact (nn i k a b e n x (by omega) hn hk hx he hw).elim

end BeamcProofs.CertCheck.TermCmpCoh
