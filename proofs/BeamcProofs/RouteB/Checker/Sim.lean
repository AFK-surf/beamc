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

`certSimM_of_obligations` proves the composed statement, measure included, from `Obligations`.
-/

namespace BeamcProofs.RouteB.Checker

open BeamcProofs.RouteB.CutRank

/-- One side of a check: the src and tgt small-step semantics with trace events, and the
erasure under which their traces must agree (`eraseInternalEvents`). -/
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

/-- At least one src step. -/
def Sem.SrcPlus (S : Sem) (s : S.Src) (evs : List S.Ev) (s'' : S.Src) : Prop :=
  ∃ s' e es, S.srcStep s e s' ∧ S.SrcSteps s' es s'' ∧ evs = e ++ es

theorem Sem.SrcPlus.steps {S : Sem} {s evs s''} (h : S.SrcPlus s evs s'') : S.SrcSteps s evs s'' := by
  obtain ⟨_, _, _, h1, h2, rfl⟩ := h
  exact .step h1 h2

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
  extending it (decision-tree completeness), the src follows (a progress step `src i` takes at
  least one src step, a stutter leaves it in place with an erased event), and the next index holds, or at the path's end the end cut's contract or the
  exit relation. -/
  step : ∀ c π i σs σt ev σt', C.Inv c π i σs σt → (∃ p ∈ C.paths, Extends p c π i) →
    S.tgtStep σt ev σt' →
    ∃ p ∈ C.paths, Extends p c π i ∧
      ∃ σs' evs, S.erase evs = S.erase ev ∧
        (if p.shape.src i then S.SrcPlus σs evs σs' else σs' = σs ∧ evs = []) ∧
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
well-founded measure on the tgt side (`rkMax`, LV). This is the form without the measure;
`CertSimM` adds it. -/
def CertSim {S : Sem} (C : Checked S) : Prop :=
  ∀ σs σt ev σt', Rel C σs σt → S.tgtStep σt ev σt' →
    ∃ σs' evs, S.SrcSteps σs evs σs' ∧ S.erase evs = S.erase ev ∧ Rel C σs' σt'

/-- The step part of `CertSim` follows from the obligations. -/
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
  obtain ⟨p, hp, hext, σs', evs, herase, hmv, hnext⟩ := ob.step c π i σs σt ev σt' hinv hex hstep
  have hsrc : S.SrcSteps σs evs σs' := by
    by_cases hs : p.shape.src i = true
    · simp only [hs, ↓reduceIte] at hmv; exact hmv.steps
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hmv
      obtain ⟨rfl, rfl⟩ := hmv; exact .refl _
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


/-! ## The measure (`rkMax`, LV `CutRank`) -/

/-- Where the composition stands: inside a path at index `(c, π, i)`, at cut `c`, or at an
exit. -/
inductive Idx where
  | inPath (c : Nat) (π : Nat → Nat) (i : Nat)
  | atCut (c : Nat)
  | exit

/-- The rank shapes of the certificate's paths. -/
def Checked.shapes {S : Sem} (C : Checked S) : List PathShape := C.paths.map (·.shape)

/-- The shapes of the certificate paths extending `(c, π, i)` (classical; a measure, not code). -/
noncomputable def extOf {S : Sem} (C : Checked S) (c : Nat) (π : Nat → Nat) (i : Nat) :
    PathShape → Bool :=
  fun s => @decide (∃ q ∈ C.paths, q.shape = s ∧ Extends q c π i) (Classical.propDecidable _)

/-- The shapes starting at `c`. -/
def startsAt (c : Nat) : PathShape → Bool := fun q => decide (q.startCut = c)

/-- The measure of an index. -/
noncomputable def Checked.μ {S : Sem} (C : Checked S) : Idx → Nat
  | .inPath c π i => rkMax C.M C.cutRank C.shapes (extOf C c π i) i
  | .atCut c => rkMax C.M C.cutRank C.shapes (startsAt c) 0
  | .exit => 0

/-- The relation at an index. -/
def RelI {S : Sem} (C : Checked S) : Idx → S.Src → S.Tgt → Prop
  | .inPath c π i, σs, σt => C.Inv c π i σs σt ∧ ∃ p ∈ C.paths, Extends p c π i
  | .atCut c, σs, σt => C.Contract c σs σt
  | .exit, σs, σt => C.Exit σs σt

/-- **The composed statement with its measure (L3).** Every tgt step from states related at an
index is matched by src steps with the same erased trace into states related at a new index; when
the src does not move, the measure of the index strictly decreases. -/
def CertSimM {S : Sem} (C : Checked S) : Prop :=
  ∀ x σs σt ev σt', RelI C x σs σt → S.tgtStep σt ev σt' →
    ∃ x' σs' evs, S.erase evs = S.erase ev ∧ RelI C x' σs' σt' ∧
      (S.SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ C.μ x' < C.μ x))

theorem mem_shapes {S : Sem} {C : Checked S} {p : CPath} (hp : p ∈ C.paths) :
    p.shape ∈ C.shapes :=
  List.mem_map.mpr ⟨p, hp, rfl⟩

theorem extOf_true {S : Sem} {C : Checked S} {c π i} {p : CPath} (hp : p ∈ C.paths)
    (he : Extends p c π i) : extOf C c π i p.shape = true := by
  unfold extOf
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨p, hp, rfl, he⟩

theorem extOf_spec {S : Sem} {C : Checked S} {c π i} {s : PathShape}
    (h : extOf C c π i s = true) : ∃ q ∈ C.paths, q.shape = s ∧ Extends q c π i := by
  unfold extOf at h
  exact @of_decide_eq_true _ (Classical.propDecidable _) h

/-- Extending the next index extends the current one. -/
theorem Extends.prev {p : CPath} {c π i b} (h : Extends p c (push π i b) (i + 1)) :
    Extends p c π i ∧ p.choice i = b := by
  refine ⟨⟨h.1, by have := h.2.1; omega, ?_⟩, ?_⟩
  · intro j hj
    have := h.2.2 j (by omega)
    unfold push at this
    simp only [show j ≠ i by omega, ↓reduceIte] at this
    exact this
  · have := h.2.2 i (by omega)
    unfold push at this
    simpa using this

theorem Extends.next {p : CPath} {c π i} (h : Extends p c π i) (hl : i + 1 < p.shape.len) :
    Extends p c (push π i (p.choice i)) (i + 1) := by
  refine ⟨h.1, hl, ?_⟩
  intro j hj
  unfold push
  by_cases hji : j = i
  · subst hji; simp
  · simp only [hji, ↓reduceIte]; exact h.2.2 j (by omega)

/-- The indices at a cut are below the cut's measure. -/
theorem μ_start_le {S : Sem} (C : Checked S) (c : Nat) (π : Nat → Nat) :
    C.μ (.inPath c π 0) ≤ C.μ (.atCut c) := by
  show rkMax C.M C.cutRank C.shapes (extOf C c π 0) 0 ≤ rkMax C.M C.cutRank C.shapes (startsAt c) 0
  have : rkMax C.M C.cutRank C.shapes (extOf C c π 0) 0 <
      rkMax C.M C.cutRank C.shapes (startsAt c) 0 + 1 := by
    apply rkMax_lt C.M C.cutRank (by omega)
    intro s hs he
    obtain ⟨q, _, rfl, hq⟩ := extOf_spec he
    have := le_rkMax C.M C.cutRank hs (ext := startsAt c) (by simp [startsAt, hq.1]) 0
    omega
  omega

/-- One step from an index inside a path. -/
theorem step_inPath {S : Sem} (C : Checked S) (ob : Obligations C) (c : Nat) (π : Nat → Nat)
    (i : Nat) (σs : S.Src) (σt : S.Tgt) (ev : List S.Ev) (σt' : S.Tgt)
    (hinv : C.Inv c π i σs σt) (hex : ∃ p ∈ C.paths, Extends p c π i)
    (hstep : S.tgtStep σt ev σt') :
    ∃ x' σs' evs, S.erase evs = S.erase ev ∧ RelI C x' σs' σt' ∧
      (S.SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ C.μ x' < C.μ (.inPath c π i))) := by
  obtain ⟨p, hp, hext, σs', evs, herase, hmv, hnext⟩ :=
    ob.step c π i σs σt ev σt' hinv hex hstep
  -- The next index and its relation; the measure is asked for only on a stutter (`src i = false`).
  have key : ∃ x', RelI C x' σs' σt' ∧ (p.shape.src i = false → C.μ x' < C.μ (.inPath c π i)) := by
    by_cases hlt : i + 1 < p.shape.len
    · simp only [hlt, ↓reduceIte] at hnext
      refine ⟨.inPath c (push π i (p.choice i)) (i + 1), ⟨hnext, p, hp, hext.next hlt⟩, ?_⟩
      intro hs
      show rkMax C.M C.cutRank C.shapes (extOf C c (push π i (p.choice i)) (i + 1)) (i + 1) <
        rkMax C.M C.cutRank C.shapes (extOf C c π i) i
      apply rkMax_step
      · intro s _ he'
        obtain ⟨q, hq, rfl, hqe⟩ := extOf_spec he'
        obtain ⟨hqprev, hqb⟩ := hqe.prev
        obtain ⟨hsrc', _, _⟩ := ob.determined c π i (p.choice i) p q hp hq hext hqprev rfl hqb
        exact ⟨extOf_true hq hqprev, by rw [← hsrc']; exact hs, hqe.2.1⟩
      · exact ⟨p.shape, mem_shapes hp, extOf_true hp (hext.next hlt)⟩
    · simp only [hlt, ↓reduceIte] at hnext
      have hend : i + 1 = p.shape.len := by have := hext.2.1; omega
      rcases hnext with hc | hx
      · refine ⟨.atCut p.shape.endCut, hc, fun hs => ?_⟩
        show rkMax C.M C.cutRank C.shapes (startsAt p.shape.endCut) 0 <
          rkMax C.M C.cutRank C.shapes (extOf C c π i) i
        exact rkMax_cross C.M C.cutRank C.shapes (extOf C c π i) i p.shape.endCut
          (mem_shapes hp) (extOf_true hp hext) hend hs rfl
          (fun q hq _ => by
            obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
            exact ob.rank q' hq')
      · refine ⟨.exit, hx, fun hs => ?_⟩
        show 0 < rkMax C.M C.cutRank C.shapes (extOf C c π i) i
        have le := le_rkMax C.M C.cutRank (mem_shapes hp) (extOf_true hp hext) i
        have : 0 < rk C.M C.cutRank p.shape i := by
          unfold rk
          rw [rkFrom_lt_len _ _ _ i hext.2.1, hs]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        omega
  obtain ⟨x', hrel, hμ⟩ := key
  refine ⟨x', σs', evs, herase, hrel, ?_⟩
  by_cases hs : p.shape.src i = true
  · simp only [hs, ↓reduceIte] at hmv
    exact Or.inl hmv
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hmv
    obtain ⟨rfl, rfl⟩ := hmv
    exact Or.inr ⟨rfl, rfl, hμ (by simpa using hs)⟩

/-- **L3, composed.** The obligations give the stuttering simulation with its measure. -/
theorem certSimM_of_obligations {S : Sem} (C : Checked S) (ob : Obligations C) : CertSimM C := by
  intro x σs σt ev σt' hrel hstep
  match x, hrel with
  | .inPath c π i, ⟨hinv, hex⟩ => exact step_inPath C ob c π i σs σt ev σt' hinv hex hstep
  | .atCut c, hc =>
    obtain ⟨hinv, hex⟩ := ob.start c σs σt hc
    obtain ⟨x', σs', evs, herase, hrel', hmv⟩ :=
      step_inPath C ob c (fun _ => 0) 0 σs σt ev σt' (hinv _) hex hstep
    refine ⟨x', σs', evs, herase, hrel', ?_⟩
    rcases hmv with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, Nat.lt_of_lt_of_le h3 (μ_start_le C c _)⟩
  | .exit, hx => exact absurd hstep (ob.exit_final σs σt ev σt' hx)

end BeamcProofs.RouteB.Checker
