import BeamcProofs.RouteB.Checker.CutCompose

/-!
# The cut hop with a target depth (LV, EXC-UNWIND-MULTI; lead 12-20 21:00, P1 21:54)

`Obligations` / `certSimM_of_obligations` (L3) ask a stutter to lower the index measure `C.μ`. A
target that returns frame by frame while the source has already unwound past those frames in one
step (`FullMachine.unwind`, a caller with no handler) stutters once per frame, and through a
recursive function the indices repeat: no index-only measure decreases. This file is the same
composition with the measure `(depth σt, C.μ x)` ordered lexicographically (`LexLt`): a step the
source does not match either lowers the target's depth (`depth`, at the whole-program instance the
number of `MachEv` frames) or keeps it and lowers `C.μ`.

New names only (`StepObD`, `ObligationsD`, `CertSimMD`, `certSimMD_of_obligationsD`); `Sim.lean` and `FunSim.lean`
are unchanged (P1 on #2044).

**Owed events** (lead 12-20 23:20). A runtime call that raises with no handler anywhere emits its
`evBif` on the target while the source's matching step is the run's last (`.done`, the BIF's event
then the exit): the target is ahead of the source by events the source emits only when it ends.
`RankedSimulationRel` carries exactly this lag (`owed`, `Realized`'s ends arm). Here it is a
function `owe` of an index's cut (`cutOf`, `none` at the exit) and the two states: the step obligation compares the erased
events with what is owed before and after (`StepObD`). On a run, the ends and that the source emits what is owed are
`CutWhole.EndsObW` and `CutWhole.RealizeObW`.
-/

namespace BeamcProofs.RouteB.Checker.CutDepth

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.RouteB.CutRank
open BeamcProofs.Opt.FullPassSound (StepFn eraseInternalEvents)

variable {World : Type}

/-- The lexicographic order on (depth, measure). -/
def LexLt : Nat × Nat → Nat × Nat → Prop := Prod.Lex (· < ·) (· < ·)

theorem lexLt_trans {a b c : Nat × Nat} (h1 : LexLt a b) (h2 : LexLt b c) : LexLt a c := by
  unfold LexLt at *
  rw [Prod.lex_def] at *
  omega

theorem lexLt_total (a b : Nat × Nat) : LexLt a b ∨ a = b ∨ LexLt b a := by
  unfold LexLt
  rw [Prod.lex_def, Prod.lex_def]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [Prod.mk.injEq]
  omega

/-- The cut of an index; `none` at the exit. -/
def cutOf : Idx → Option Nat
  | .inPath c _ _ => some c
  | .atCut c => some c
  | .exit => none

/-- **The events of a step, with what is owed**: the owed events before (at cut `c`) and the
step's events are the source's events and what is owed after (at index `x'`), up to erasure. -/
def OweStep {S : Sem} (owe : Option Nat → S.Src → S.Tgt → List S.Ev) (c : Option Nat)
    (σs : S.Src) (σt : S.Tgt) (ev : List S.Ev) (evs : List S.Ev) (x' : Idx) (σs' : S.Src)
    (σt' : S.Tgt) : Prop :=
  S.erase (owe c σs σt ++ ev) = S.erase (evs ++ owe (cutOf x') σs' σt')

/-- **The step obligation with a target depth**: a `src` step moves the source, or keeps it and
lowers the depth; a stutter keeps the source and does not raise the depth; the events match up to
what is owed (`OweStep`). -/
def StepObD {S : Sem} (C : Checked S) (depth : S.Tgt → Nat)
    (owe : Option Nat → S.Src → S.Tgt → List S.Ev) : Prop :=
  ∀ c π i σs σt ev σt', C.Inv c π i σs σt → (∃ p ∈ C.paths, Extends p c π i) →
    S.tgtStep σt ev σt' →
    ∃ p ∈ C.paths, Extends p c π i ∧
      ∃ σs' evs,
        (if p.shape.src i then S.SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ depth σt' < depth σt)
         else σs' = σs ∧ evs = [] ∧ depth σt' ≤ depth σt) ∧
        (if i + 1 < p.shape.len then C.Inv c (push π i (p.choice i)) (i + 1) σs' σt' ∧
            OweStep owe (some c) σs σt ev evs (.inPath c (push π i (p.choice i)) (i + 1)) σs' σt'
         else (C.Contract p.shape.endCut σs' σt' ∧
              OweStep owe (some c) σs σt ev evs (.atCut p.shape.endCut) σs' σt') ∨
            (C.Exit σs' σt' ∧ OweStep owe (some c) σs σt ev evs .exit σs' σt'))

/-- `Obligations` with the step obligation `StepObD`. -/
structure ObligationsD {S : Sem} (C : Checked S) (depth : S.Tgt → Nat)
    (owe : Option Nat → S.Src → S.Tgt → List S.Ev) : Prop where
  rank : RankOb C
  start : StartOb C
  determined : DeterminedOb C
  step : StepObD C depth owe
  exit_final : ExitFinalOb C

/-- **The composed statement with the depth-lexicographic measure.** -/
def CertSimMD {S : Sem} (C : Checked S) (depth : S.Tgt → Nat)
    (owe : Option Nat → S.Src → S.Tgt → List S.Ev) : Prop :=
  ∀ x σs σt ev σt', RelI C x σs σt → S.tgtStep σt ev σt' →
    ∃ x' σs' evs, OweStep owe (cutOf x) σs σt ev evs x' σs' σt' ∧ RelI C x' σs' σt' ∧
      (S.SrcPlus σs evs σs' ∨ (σs' = σs ∧ evs = [] ∧ LexLt (depth σt', C.μ x') (depth σt, C.μ x)))

/-- One step from an index inside a path. -/
theorem step_inPathD {S : Sem} (C : Checked S) (depth : S.Tgt → Nat)
    (owe : Option Nat → S.Src → S.Tgt → List S.Ev) (ob : ObligationsD C depth owe) (c : Nat)
    (π : Nat → Nat)
    (i : Nat) (σs : S.Src) (σt : S.Tgt) (ev : List S.Ev) (σt' : S.Tgt)
    (hinv : C.Inv c π i σs σt) (hex : ∃ p ∈ C.paths, Extends p c π i)
    (hstep : S.tgtStep σt ev σt') :
    ∃ x' σs' evs, OweStep owe (some c) σs σt ev evs x' σs' σt' ∧ RelI C x' σs' σt' ∧
      (S.SrcPlus σs evs σs' ∨
        (σs' = σs ∧ evs = [] ∧ LexLt (depth σt', C.μ x') (depth σt, C.μ (.inPath c π i)))) := by
  obtain ⟨p, hp, hext, σs', evs, hmv, hnext⟩ :=
    ob.step c π i σs σt ev σt' hinv hex hstep
  -- The next index and its relation; the measure is asked for only on a stutter (`src i = false`).
  have key : ∃ x', RelI C x' σs' σt' ∧ OweStep owe (some c) σs σt ev evs x' σs' σt' ∧
      (p.shape.src i = false → C.μ x' < C.μ (.inPath c π i)) := by
    by_cases hlt : i + 1 < p.shape.len
    · simp only [hlt, ↓reduceIte] at hnext
      refine ⟨.inPath c (push π i (p.choice i)) (i + 1), ⟨hnext.1, p, hp, hext.next hlt⟩, hnext.2,
        ?_⟩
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
      rcases hnext with ⟨hc, ho⟩ | ⟨hx, ho⟩
      · refine ⟨.atCut p.shape.endCut, hc, ho, fun hs => ?_⟩
        show rkMax C.M C.cutRank C.shapes (startsAt p.shape.endCut) 0 <
          rkMax C.M C.cutRank C.shapes (extOf C c π i) i
        exact rkMax_cross C.M C.cutRank C.shapes (extOf C c π i) i p.shape.endCut
          (mem_shapes hp) (extOf_true hp hext) hend hs rfl
          (fun q hq _ => by
            obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
            exact ob.rank q' hq')
      · refine ⟨.exit, hx, ho, fun hs => ?_⟩
        show 0 < rkMax C.M C.cutRank C.shapes (extOf C c π i) i
        have le := le_rkMax C.M C.cutRank (mem_shapes hp) (extOf_true hp hext) i
        have : 0 < rk C.M C.cutRank p.shape i := by
          unfold rk
          rw [rkFrom_lt_len _ _ _ i hext.2.1, hs]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        omega
  obtain ⟨x', hrel, herase, hμ⟩ := key
  refine ⟨x', σs', evs, herase, hrel, ?_⟩
  by_cases hs : p.shape.src i = true
  · simp only [hs, ↓reduceIte] at hmv
    rcases hmv with h | ⟨rfl, rfl, hd⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl, Prod.Lex.left _ _ hd⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hmv
    obtain ⟨rfl, rfl, hd⟩ := hmv
    have hlt := hμ (by simpa using hs)
    rcases Nat.lt_or_eq_of_le hd with h | h
    · exact Or.inr ⟨rfl, rfl, Prod.Lex.left _ _ h⟩
    · refine Or.inr ⟨rfl, rfl, ?_⟩
      show Prod.Lex _ _ (depth σt', C.μ x') (depth σt, C.μ (.inPath c π i))
      rw [h]
      exact Prod.Lex.right _ hlt

/-- **L3 with a target depth.** -/
theorem certSimMD_of_obligationsD {S : Sem} (C : Checked S) (depth : S.Tgt → Nat)
    (owe : Option Nat → S.Src → S.Tgt → List S.Ev)
    (ob : ObligationsD C depth owe) : CertSimMD C depth owe := by
  intro x σs σt ev σt' hrel hstep
  match x, hrel with
  | .inPath c π i, ⟨hinv, hex⟩ =>
    exact step_inPathD C depth owe ob c π i σs σt ev σt' hinv hex hstep
  | .atCut c, hc =>
    obtain ⟨hinv, hex⟩ := ob.start c σs σt hc
    obtain ⟨x', σs', evs, herase, hrel', hmv⟩ :=
      step_inPathD C depth owe ob c (fun _ => 0) 0 σs σt ev σt' (hinv _) hex hstep
    refine ⟨x', σs', evs, herase, hrel', ?_⟩
    rcases hmv with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2, ?_⟩
      have hle := μ_start_le C c (fun _ => 0)
      unfold LexLt at h3 ⊢
      rw [Prod.lex_def] at h3 ⊢
      simp only at h3 ⊢
      omega
  | .exit, hx => exact absurd hstep (ob.exit_final σs σt ev σt' hx)

end BeamcProofs.RouteB.Checker.CutDepth
