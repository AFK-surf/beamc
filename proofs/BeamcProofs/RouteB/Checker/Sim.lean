import BeamcProofs.RouteB.CutRank

/-!
# L3 skeleton: from an accepted certificate to a stuttering simulation (P1, 12-12)

The small checker (`certcheck` SSA → SSA, `certcheck_mach` SSA → Mach) judges one path at a time.
This file states, once for both sides, what the per-path judgements must give (`Obligations`) and
the simulation they compose into (`CertSim`). Each side instantiates `Sem` and `Checked` and
discharges `Obligations` from the extracted checker's acceptance plus its `StepsSound` components
(SSA rows LV ①, decisions LV ②, rank LV ③, Mach rows L1 over `DenoteW`, word rules L2 / B3,
barriers and Gc L4, contract denotation and facts K2 ⑤ ⑥, norm G3).

**Index.** A path is entered at a cut `c`; while it runs, the tgt has made the branch choices
`π j` (`j < i`). The invariant is indexed by `(c, π, i)`, not by one certificate path: which path
the tgt follows is known only when it branches. The measure is LV's `rkMax`, the largest rank
over the certificate paths that extend the index (`CutRank`, LV 12-12 04:00).

**Prefix-determined (LV 20:38).** For every index and next choice `b`, all certificate paths
extending `(c, π, i)` with choice `b` at `i` agree on (a) whether step `i` is src progress,
(b) whether the path ends at `i + 1`, and (c) the end cut. The checkers give this: paths end at
the first cut the tgt reaches (SSA: `cut::path_ok` rejects interior cuts; Mach: a segment's
`End` is fixed by the choices and its `Edge` must be a cut, `CC_END`; whether the tgt passes a cut
label inside a segment does not matter to the measure, so nothing is asked of the producer), and
src progress at a step is read from the certificate by step index.

Signatures only: `CertSim` is proved from `Obligations` here once `rkMax` lands.
-/

namespace BeamcProofs.RouteB.Checker

open BeamcProofs.RouteB.CutRank

/-- One side of a check: the src and tgt small-step semantics with trace events, and the
erasure under which their traces must agree (`eraseRuntimeEvents`). -/
structure Sem where
  Src : Type
  Tgt : Type
  Ev : Type
  srcStep : Src → List Ev → Src → Prop
  tgtStep : Tgt → List Ev → Tgt → Prop
  erase : List Ev → List Ev
  erase_nil : erase [] = []
  erase_append : ∀ a b, erase (a ++ b) = erase a ++ erase b

/-- Src steps, events concatenated. -/
inductive Sem.SrcSteps (S : Sem) : S.Src → List S.Ev → S.Src → Prop
  | refl (s : S.Src) : S.SrcSteps s [] s
  | step {s s' s'' : S.Src} {e es : List S.Ev} :
      S.srcStep s e s' → S.SrcSteps s' es s'' → S.SrcSteps s (e ++ es) s''

/-- A certificate path as the composition sees it: its rank shape and its tgt choices
(`PathCert.g_arms` / segment choices; `choice j` for step `j`). -/
structure CPath where
  shape : PathShape
  choice : Nat → Nat

/-- `p` extends the index `(c, π, i)`: it starts at `c`, is longer than `i`, and made the
choices `π` before `i`. -/
def Extends (p : CPath) (c : Nat) (π : Nat → Nat) (i : Nat) : Prop :=
  p.shape.startCut = c ∧ i < p.shape.len ∧ ∀ j, j < i → p.choice j = π j

/-- `π` with choice `b` at `i`. -/
def push (π : Nat → Nat) (i b : Nat) : Nat → Nat := fun j => if j = i then b else π j

/-- What one accepted certificate establishes, as relations. -/
structure Checked (S : Sem) where
  paths : List CPath
  cutRank : Nat → Nat
  M : Nat
  /-- The contract of cut `c` holds (start / end of paths). -/
  Contract : Nat → S.Src → S.Tgt → Prop
  /-- The path invariant at index `(c, π, i)` (`PathInv`, small-step form, public for LV ④). -/
  Inv : Nat → (Nat → Nat) → Nat → S.Src → S.Tgt → Prop
  /-- Both sides at a related exit. -/
  Exit : S.Src → S.Tgt → Prop

/-- The per-path judgements, as the checker's acceptance and the `StepsSound` components must
give them. -/
structure Obligations {S : Sem} (C : Checked S) : Prop where
  /-- `RankOk` for every path (`cut_rank` comparison, `len < M`). -/
  rank : ∀ p ∈ C.paths, RankOk C.M C.cutRank p.shape
  /-- `PathInv.start`: a contract starts every index at its cut, and some path leaves the cut. -/
  start : ∀ c σs σt, C.Contract c σs σt →
    (∀ π, C.Inv c π 0 σs σt) ∧ ∃ p ∈ C.paths, Extends p c (fun _ => 0) 0
  /-- Prefix-determined (a)(b)(c): paths extending `(c, π, i)` with the same choice at `i`
  agree on src progress at `i`, on ending at `i + 1`, and on the end cut. -/
  determined : ∀ c π i b p q, p ∈ C.paths → q ∈ C.paths →
    Extends p c π i → Extends q c π i → p.choice i = b → q.choice i = b →
    p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
    (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut)
  /-- `PathInv.step` / `.call` / `.end` in one: a tgt step from an index is covered by a path
  extending it (decision-tree completeness), the src follows (a stutter leaves it in place with
  an erased event), and the next index holds, or at the path's end the end cut's contract or the
  exit relation. -/
  step : ∀ c π i σs σt ev σt', C.Inv c π i σs σt → (∃ p ∈ C.paths, Extends p c π i) →
    S.tgtStep σt ev σt' →
    ∃ p ∈ C.paths, Extends p c π i ∧
      ∃ σs' evs, S.SrcSteps σs evs σs' ∧ S.erase evs = S.erase ev ∧
        (p.shape.src i = false → σs' = σs ∧ evs = [] ∧ S.erase ev = []) ∧
        (if i + 1 < p.shape.len then C.Inv c (push π i (p.choice i)) (i + 1) σs' σt'
         else C.Contract p.shape.endCut σs' σt' ∨ C.Exit σs' σt')
  /-- An exit is final on the tgt side. -/
  exit_final : ∀ σs σt ev σt', C.Exit σs σt → ¬ S.tgtStep σt ev σt'

/-- The relation the composition maintains. -/
def Rel {S : Sem} (C : Checked S) (σs : S.Src) (σt : S.Tgt) : Prop :=
  (∃ c π i, C.Inv c π i σs σt ∧ ∃ p ∈ C.paths, Extends p c π i) ∨
    (∃ c, C.Contract c σs σt) ∨ C.Exit σs σt

/-- **The composed statement (L3).** Every tgt step from related states is matched by src steps
with the same erased trace into related states; a step the src does not match (stutter) lowers a
well-founded measure on the tgt side (`rkMax`, LV). Stated here without the measure; the measure
form is added with `rkMax`. -/
def CertSim {S : Sem} (C : Checked S) : Prop :=
  ∀ σs σt ev σt', Rel C σs σt → S.tgtStep σt ev σt' →
    ∃ σs' evs, S.SrcSteps σs evs σs' ∧ S.erase evs = S.erase ev ∧ Rel C σs' σt'

/-- The step part of `CertSim` follows from the obligations (the measure part waits for
`rkMax`). -/
theorem certSim_of_obligations {S : Sem} (C : Checked S) (ob : Obligations C) : CertSim C := by
  intro σs σt ev σt' hrel hstep
  -- Reduce the three cases of `Rel` to an index.
  have toIndex : ∃ c π i, C.Inv c π i σs σt ∧ ∃ p ∈ C.paths, Extends p c π i := by
    rcases hrel with h | ⟨c, hc⟩ | hx
    · exact h
    · obtain ⟨hinv, p, hp, hext⟩ := ob.start c σs σt hc
      exact ⟨c, fun _ => 0, 0, hinv _, p, hp, hext⟩
    · exact absurd hstep (ob.exit_final σs σt ev σt' hx)
  obtain ⟨c, π, i, hinv, hex⟩ := toIndex
  obtain ⟨p, hp, hext, σs', evs, hsrc, herase, _, hnext⟩ := ob.step c π i σs σt ev σt' hinv hex hstep
  refine ⟨σs', evs, hsrc, herase, ?_⟩
  by_cases hlt : i + 1 < p.shape.len
  · simp only [hlt, ↓reduceIte] at hnext
    refine Or.inl ⟨c, push π i (p.choice i), i + 1, hnext, p, hp, ?_⟩
    refine ⟨hext.1, hlt, ?_⟩
    intro j hj
    unfold push
    by_cases hji : j = i
    · subst hji; simp
    · simp only [hji, ↓reduceIte]; exact hext.2.2 j (by omega)
  · simp only [hlt, ↓reduceIte] at hnext
    rcases hnext with h | h
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr h)

end BeamcProofs.RouteB.Checker
