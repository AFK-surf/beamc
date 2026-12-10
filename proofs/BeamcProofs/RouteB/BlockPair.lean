import BeamcProofs.RouteB.BlockSeg

/-!
# Route B: both sides of a floating segment

Segment `j` of a block is the run of rows between two barriers; all its rows float
(`seg_floating`). Running it from its first row (`seg_run_exit`) either reaches the barrier with
no side exit taken, or jumps to the exit of the first side exit taken (`firstExit`). Since the
validator compares the side exits of the two sides as same-exit runs, both sides of a VALID block
take the same branch, and in the failing branch jump to the same exit block (`seg_pair_exit`).
When both reach the barrier, every old value `f` defined in the segment holds the same value on
both sides (`seg_defs_agree`).
-/

namespace BeamcProofs.RouteB

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc)
open Opt.FullPassSound (Segment)

variable {ar : Arena} {f : ssa.SsaFunction} {rows : List ssa.SsaInstr} {term : ssa.SsaTerm}

theorem range'_snoc (a n : Nat) : List.range' a (n + 1) = List.range' a n ++ [a + n] := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, ih (a + 1), List.range'_succ, List.cons_append,
      show a + 1 + n = a + (n + 1) by omega]

theorem segEnd_le (run : SideRun ar f rows term) (j : Nat) : run.segEnd j ≤ rows.length := by
  unfold SideRun.segEnd RouteB.segEnd
  cases h : run.bars[j]? with
  | none => simp
  | some b => exact Nat.le_of_lt (run.barsLt b (List.mem_of_getElem? h))

theorem segStart_le (run : SideRun ar f rows term) {j : Nat} (hj : j ≤ run.bars.length) :
    segStart run.bars j ≤ run.segEnd j := by
  have sorted := List.pairwise_iff_getElem.mp run.barsSorted
  unfold SideRun.segEnd RouteB.segEnd segStart
  by_cases j0 : j = 0
  · simp [j0]
  · rw [if_neg j0]
    have hj1 : j - 1 < run.bars.length := by omega
    rw [List.getElem?_eq_getElem hj1, Option.getD_some]
    by_cases hlt : j < run.bars.length
    · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      exact sorted (j - 1) j hj1 hlt (by omega)
    · have : run.bars[j]? = none := List.getElem?_eq_none (by omega)
      rw [this, Option.getD_none]
      exact run.barsLt _ (List.getElem_mem hj1)

/-- The rows of a segment float. -/
theorem seg_floating (run : SideRun ar f rows term) {j k : Nat} (hj : j ≤ run.bars.length)
    (lo : segStart run.bars j ≤ k) (hi : k < run.segEnd j) (h : k < rows.length) :
    isFloating f rows[k] = true := by
  by_contra hfl
  have mem : k ∈ run.bars := (run.barsIff k h).mpr (by simpa using hfl)
  obtain ⟨i, hi', hk⟩ := List.getElem_of_mem mem
  have sorted := List.pairwise_iff_getElem.mp run.barsSorted
  unfold SideRun.segEnd RouteB.segEnd at hi
  unfold segStart at lo
  by_cases hij : i < j
  · have j0 : j ≠ 0 := by omega
    rw [if_neg j0] at lo
    have hj1 : j - 1 < run.bars.length := by omega
    rw [List.getElem?_eq_getElem hj1, Option.getD_some] at lo
    rcases Nat.lt_or_ge i (j - 1) with h1 | h1
    · have := sorted i (j - 1) hi' hj1 h1
      omega
    · have e : run.bars[i] = run.bars[j - 1] := by simp only [show i = j - 1 by omega]
      omega
  · have hj' : j < run.bars.length := by omega
    rw [List.getElem?_eq_getElem hj', Option.getD_some] at hi
    rcases Nat.lt_or_ge j i with h1 | h1
    · have := sorted j i hj' hi' h1
      omega
    · have e : run.bars[i] = run.bars[j] := by simp only [show i = j by omega]
      omega

/-- After floating rows `a, …, a + n - 1`, every value they define holds the symbol of its last
definition among them. -/
theorem env_after (run : SideRun ar f rows term) :
    ∀ n a, a + n ≤ rows.length →
      (∀ k, a ≤ k → k < a + n → ∀ h : k < rows.length, isFloating f rows[k] = true) →
      ∀ (v : ssa.ValId) s, (v, s) ∈ (List.range' a n).flatMap (fun k => (run.res k).defs) →
        v.val < f.val_types.val.length →
        ∃ s', run.env (a + n) v.val = some s' ∧
          (v, s') ∈ (List.range' a n).flatMap (fun k => (run.res k).defs)
  | 0, a, _, _, v, s, mem, _ => by simp at mem
  | n + 1, a, hlen, floating, v, s, mem, inRange => by
    have hk : a + n < rows.length := by omega
    obtain ⟨_, _, d, sy, hdefs, _, henv⟩ :=
      run.float (a + n) hk (floating (a + n) (by omega) (by omega) hk)
    rw [range'_snoc, List.flatMap_append, List.flatMap_singleton, hdefs] at mem ⊢
    rw [show a + (n + 1) = a + n + 1 by omega, henv]
    by_cases same : v = d
    · subst same
      refine ⟨sy, ?_, List.mem_append_right _ (List.mem_singleton_self _)⟩
      simp [setEnv, inRange]
    · have mem' : (v, s) ∈ (List.range' a n).flatMap (fun k => (run.res k).defs) := by
        rcases List.mem_append.mp mem with m | m
        · exact m
        · simp at m; exact absurd m.1 same
      obtain ⟨s', hs', m'⟩ := env_after run n a (by omega)
        (fun k lo hi h => floating k lo (by omega) h) v s mem' inRange
      refine ⟨s', ?_, List.mem_append_left _ m'⟩
      have hne : v.val ≠ d.val := fun e => same (UScalar.eq_of_val_eq e)
      unfold setEnv
      split
      · rw [Function.update_of_ne hne]; exact hs'
      · exact hs'

theorem range'_split (a m n : Nat) :
    List.range' a (m + n) = List.range' a m ++ List.range' (a + m) n := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, List.range'_succ, List.range'_succ, ih (a + 1),
      List.cons_append, show a + 1 + m = a + (m + 1) by omega]

/-- **Running a whole floating segment on one side**, from its first row: either no side exit
is taken and the barrier (or the block's end) is reached with the invariant, or the first failing
row is reached with the invariant and jumps to the first side exit taken (`firstExit`). A row
needs `SettledSym` only when no earlier row of the segment fails. -/
theorem seg_run_exit (runtime : Runtime World) (code : Program)
    {run : SideRun ar f rows term} {entry : List ssa.ValId} {E : Env} {regs₀ : RegFile}
    {base : Nat} {link : Opt.Extracted.CoreToFullSsa.Link} {m pc0 : Nat}
    (wf : ar.WF) (bound : ar.length < NONE) (literals : E.literal = link.literal)
    (placed : Placed code m pc0 f base entry link rows) (carried : CarriedOk run entry E regs₀)
    {j : Nat} (hj : j ≤ run.bars.length) (s : State World)
    (settled : ∀ k, segStart run.bars j ≤ k → k < run.segEnd j →
      (∀ k', segStart run.bars j ≤ k' → k' < k → NoFail run E k') → SettledSym run E k)
    (hm : s.currentModule = m) (hpc : s.frame.point.pc = pc0 + segStart run.bars j)
    (inv : SymInv run entry E regs₀ s.frame.regs (segStart run.bars j)) :
    (∃ regs', Segment (step runtime code) s (run.segEnd j - segStart run.bars j) []
        ((s.atPc (pc0 + run.segEnd j)).withRegs regs') ∧
        SymInv run entry E regs₀ regs' (run.segEnd j) ∧
        firstExit (failsTrue ar E) (run.segExits j) = none) ∨
      (∃ (kf : Nat) (target : ssa.BlockId) (regs' : RegFile), segStart run.bars j ≤ kf ∧ kf < run.segEnd j ∧
        SymInv run entry E regs₀ regs' kf ∧
        Segment (step runtime code) s (kf - segStart run.bars j) [] ((s.atPc (pc0 + kf)).withRegs regs') ∧
        step runtime code ((s.atPc (pc0 + kf)).withRegs regs') =
          jump runtime ((s.atPc (pc0 + kf)).withRegs regs') (blockPc f base target.val) ∧
        firstExit (failsTrue ar E) (run.segExits j) = some target.val) := by
  have hle := segStart_le run hj
  have hend := segEnd_le run j
  have segEq : run.seg j = List.range' (segStart run.bars j) (run.segEnd j - segStart run.bars j) := rfl
  rcases seg_run runtime code wf bound literals placed carried (run.segEnd j - segStart run.bars j)
      (segStart run.bars j) s (by omega) (fun k lo hi h => seg_floating run hj lo (by omega) h)
      (fun k lo hi prior => settled k lo (by omega) prior) hm hpc inv with
    ⟨regs', seg, inv', nf⟩ | ⟨kf, target, regs', lo, hi, nf, fails, hexit, invf, seg, hjump⟩
  · left
    have e : segStart run.bars j + (run.segEnd j - segStart run.bars j) = run.segEnd j := by omega
    rw [e] at seg inv'
    refine ⟨regs', seg, inv', ?_⟩
    rw [segExits_eq, segEq]
    apply firstExit_none
    intro k hk
    rw [List.mem_range'_1] at hk
    exact nf k hk.1 (by omega)
  · right
    refine ⟨kf, target, regs', lo, by omega, invf, seg, hjump, ?_⟩
    obtain ⟨r, hr⟩ : ∃ r, run.segEnd j - kf = r + 1 := ⟨run.segEnd j - kf - 1, by omega⟩
    have split : run.seg j =
        List.range' (segStart run.bars j) (kf - segStart run.bars j) ++ kf :: List.range' (kf + 1) r := by
      rw [segEq, show run.segEnd j - segStart run.bars j = (kf - segStart run.bars j) + (r + 1) by omega,
        range'_split, show segStart run.bars j + (kf - segStart run.bars j) = kf by omega,
        List.range'_succ]
    rw [segExits_eq, split]
    apply firstExit_some run E fails hexit
    intro k hk
    rw [List.mem_range'_1] at hk
    exact nf k hk.1 (by omega)

/-- Both sides of a VALID block take the same side exit, or none (`ExitRunsRel`). -/
theorem seg_exit_eq {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {fb gb : ssa.SsaBlock}
    (c : BlockCert f g zero fb gb) (E : Env) {j : Nat} (hj : j ≤ c.F.bars.length) :
    firstExit (failsTrue c.ar E) (c.F.segExits j) = firstExit (failsTrue c.ar E) (c.G.segExits j) :=
  firstExit_eq _ (c.segExits j hj)

/-- When both sides reach the barrier, every old value `f` defined in the segment holds the same
value on both sides. -/
theorem seg_defs_agree {g : ssa.SsaFunction} {zero : Slice ssa.ValId} {fb gb : ssa.SsaBlock}
    (c : BlockCert f g zero fb gb) {entry : List ssa.ValId} {E : Env} {regs₀F regs₀G regsF regsG : RegFile}
    (lenLe : f.val_types.val.length ≤ g.val_types.val.length)
    {j : Nat} (hj : j ≤ c.F.bars.length)
    (invF : SymInv c.F entry E regs₀F regsF (c.F.segEnd j))
    (invG : SymInv c.G entry E regs₀G regsG (c.G.segEnd j))
    {d : ssa.ValId} {s : Nat} (mem : (d, s) ∈ c.F.segDefs j) (inRange : d.val < f.val_types.val.length) :
    regsF (slot entry d) = regsG (slot entry d) := by
  have hle := segStart_le c.F hj
  have hend := segEnd_le c.F j
  have mem' : (d, s) ∈ (List.range' (segStart c.F.bars j) (c.F.segEnd j - segStart c.F.bars j)).flatMap
      (fun k => (c.F.res k).defs) := mem
  obtain ⟨s', hs', mem''⟩ := env_after c.F _ _ (by omega)
    (fun k lo hi h => seg_floating c.F hj lo (by omega) h) d s mem' inRange
  rw [show segStart c.F.bars j + (c.F.segEnd j - segStart c.F.bars j) = c.F.segEnd j by omega] at hs'
  have hG := (c.segDefs j hj d s' mem'').2
  rw [invF.defined d s' inRange hs', invG.defined d s' (by omega) hG]

end BeamcProofs.RouteB
