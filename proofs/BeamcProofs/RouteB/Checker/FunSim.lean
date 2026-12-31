import BeamcProofs.RouteB.Checker.Sim
import BeamcProofs.Refine.FunWise

/-!
# ④ From an accepted certificate to a function simulation (LV, 12-12)

`certSimM_of_obligations` (L3) composes the per-path judgements into a stuttering simulation of
one `Sem`. Here the SSA → SSA side instantiates `Sem` with FullSsa frame steps that stay in the
frame (`frameSem`), and `FunCert.toFunSim` turns an accepted certificate of function `i`, plus
what the composition does not see (steps that leave the frame, returns into and unwinds to saved
callers), into the `FunSim` that `FrameSim.ofFunctions` consumes.

* **Relation.** Frames are related when some index relates them (`∃ x, RelI C x …`).
* **Rank.** The least measure over the indices relating the pair (`rankOf`). A stutter from an
  index attaining it lands at an index of smaller measure, so the least measure drops.
* **Out steps** (call, return, raise, end, block, stuck: anything but `.next … []`) are not
  `Sem` steps; `FunCert.out` covers them: src frame steps (the rows folded in at the barrier),
  then a src step with a related outcome and the same erased trace.
* **Resuming** (P1 21:48): `returns` / `unwinds` give *some* index (`∃ x', RelI C x' …`), not a
  cut's contract. SSA resumes at a block (`x' = .atCut`); Mach resumes after the call inside the
  path (`x' = .inPath c (push π i b) (i + 1)`).
-/

namespace BeamcProofs.RouteB.Checker

open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa.Frame
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Refine.FrameLift (FunSim FSeg OutRel outTrace catchIn)

variable {World : Type}

/-- FullSsa frame steps that stay in the frame, as a `Sem`: a state is a frame and its process. -/
def frameSem (runtime : Runtime World) (target source : FullSsa.Program) : Sem where
  Src := Frame × Process World
  Tgt := Frame × Process World
  Ev := Event
  srcStep s e s' := frameStep runtime source s.1 s.2 = .next e s'.1 [] s'.2
  tgtStep t e t' := frameStep runtime target t.1 t.2 = .next e t'.1 [] t'.2
  erase := eraseInternalEvents
  erase_nil := by simp [eraseInternalEvents]
  erase_append := eraseInternalEvents_append

variable {runtime : Runtime World} {target source : FullSsa.Program}

/-- Induction on `SrcSteps` for any `Sem`, stated with `S` abstract (an `induction` on the
instance `frameSem …` trips `mkElimApp`: its indices unfold to `Frame × Process`). -/
theorem srcSteps_rec {S : Sem} {P : S.Src → List S.Ev → S.Src → Prop}
    (hrefl : ∀ s, P s [] s)
    (hstep : ∀ {s s' s'' : S.Src} {e es : List S.Ev}, S.srcStep s e s' → P s' es s'' →
      P s (e ++ es) s'')
    {s s' : S.Src} {evs : List S.Ev} (h : S.SrcSteps s evs s') : P s evs s' := by
  induction h with
  | refl s => exact hrefl s
  | step hs _ ih => exact hstep hs ih

theorem srcSteps_fseg {s s' : (frameSem runtime target source).Src}
    {evs : List (frameSem runtime target source).Ev}
    (h : (frameSem runtime target source).SrcSteps s evs s') :
    ∃ n, FSeg runtime source s.1 s.2 n evs s'.1 s'.2 :=
  srcSteps_rec (S := frameSem runtime target source)
    (P := fun s evs s' => ∃ n, FSeg runtime source s.1 s.2 n evs s'.1 s'.2)
    (fun _ => ⟨0, .nil _ _⟩) (fun hs ⟨n, seg⟩ => ⟨n + 1, .cons hs seg⟩) h

theorem srcPlus_fseg {s s' : (frameSem runtime target source).Src}
    {evs : List (frameSem runtime target source).Ev}
    (h : (frameSem runtime target source).SrcPlus s evs s') :
    ∃ n, FSeg runtime source s.1 s.2 (n + 1) evs s'.1 s'.2 := by
  obtain ⟨_, _, _, h1, h2, rfl⟩ := h
  obtain ⟨n, seg⟩ := srcSteps_fseg h2
  exact ⟨n, .cons h1 seg⟩

/-! ## The rank: the least measure of a relating index -/

private theorem least_aux {P : Nat → Prop} :
    ∀ b n, n ≤ b → P n → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  intro b
  induction b with
  | zero => intro n hn hp; exact ⟨n, hp, fun k _ => by omega⟩
  | succ b ih =>
    intro n hn hp
    by_cases h : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, hpk⟩ := h
      exact ih k (by omega) hpk
    · exact ⟨n, hp, fun k hk => Nat.le_of_not_lt fun hlt => h ⟨k, hlt, hk⟩⟩

theorem exists_leastμ {S : Sem} (C : Checked S) (σs : S.Src) (σt : S.Tgt)
    (h : ∃ x, RelI C x σs σt) :
    ∃ m, (∃ x, RelI C x σs σt ∧ C.μ x = m) ∧ ∀ y, RelI C y σs σt → m ≤ C.μ y := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨m, hm, hle⟩ := least_aux (P := fun n => ∃ x, RelI C x σs σt ∧ C.μ x = n)
    (C.μ x) (C.μ x) (Nat.le_refl _) ⟨x, hx, rfl⟩
  exact ⟨m, hm, fun y hy => hle _ ⟨y, hy, rfl⟩⟩

open Classical in
/-- The least measure over the indices relating `σs` and `σt` (0 when none does). -/
noncomputable def rankOf {S : Sem} (C : Checked S) (σs : S.Src) (σt : S.Tgt) : Nat :=
  if h : ∃ x, RelI C x σs σt then Classical.choose (exists_leastμ C σs σt h) else 0

theorem rankOf_spec {S : Sem} {C : Checked S} {x : Idx} {σs : S.Src} {σt : S.Tgt}
    (hx : RelI C x σs σt) :
    (∃ x0, RelI C x0 σs σt ∧ C.μ x0 = rankOf C σs σt) ∧
      ∀ y, RelI C y σs σt → rankOf C σs σt ≤ C.μ y := by
  have h : ∃ x, RelI C x σs σt := ⟨x, hx⟩
  unfold rankOf
  rw [dif_pos h]
  exact Classical.choose_spec (exists_leastμ C σs σt h)

/-! ## The certificate of one function -/

/-- An accepted SSA → SSA certificate of function `i` with what the composition does not see. -/
structure FunCert (runtime : Runtime World) (target source : FullSsa.Program)
    (owner : Point → Nat) (proc : Process World → Process World → Prop)
    (Entry : Frame → Frame → Prop) (i : Nat) where
  C : Checked (frameSem runtime target source)
  ob : Obligations C
  /-- Related saved callers. -/
  cont : Continuation → Continuation → Prop
  owned : ∀ {x : Idx} {σs σt : Frame × Process World}, RelI C x σs σt → owner σt.1.point = i
  contOwned : ∀ {cg cf : Continuation}, cont cg cf → owner cg.frame.point = i
  /-- A tgt step that leaves the frame is matched by src frame steps, then a src step with the
  related outcome (new frames related by some index or as callee entries) and the same erased
  trace. -/
  out : ∀ {x : Idx} {fg ff : Frame} {πg πf : Process World}, RelI C x (ff, πf) (fg, πg) →
    (∀ tr fg' πg', frameStep runtime target fg πg ≠ .next tr fg' [] πg') →
    ∃ n trF ff' πf', FSeg runtime source ff πf n trF ff' πf' ∧
      OutRel (fun a πa b πb => (∃ x', RelI C x' (b, πb) (a, πa)) ∨ (Entry a b ∧ proc πa πb))
          proc cont (frameStep runtime target fg πg) (frameStep runtime source ff' πf') ∧
        eraseInternalEvents (outTrace (frameStep runtime target fg πg)) =
          eraseInternalEvents (trF ++ outTrace (frameStep runtime source ff' πf'))
  /-- A return of the same values resumes related callers at some index, or neither. -/
  returns : ∀ {cg cf : Continuation} {πg πf : Process World} (values : List FullVal),
    cont cg cf → proc πg πf →
    Option.Rel (fun rg rf => ∃ x', RelI C x' ({ cf.frame with regs := rf }, πf)
        ({ cg.frame with regs := rg }, πg))
      (cg.frame.regs.writeMany (cg.workerDsts.getD [cg.dst]) values)
      (cf.frame.regs.writeMany (cf.workerDsts.getD [cf.dst]) values)
  /-- An exception reaches related handlers at some index, or neither. -/
  unwinds : ∀ {cg cf : Continuation} {πg πf : Process World} (exc : Exception), cont cg cf →
    proc πg πf →
    Option.Rel (fun a b => ∃ x', RelI C x' (b, πf) (a, πg)) (catchIn exc cg) (catchIn exc cf)

variable {owner : Point → Nat} {proc : Process World → Process World → Prop}
  {Entry : Frame → Frame → Prop} {i : Nat}

/-- **④.** An accepted certificate of function `i` is a simulation of its frames. -/
noncomputable def FunCert.toFunSim (fc : FunCert runtime target source owner proc Entry i) :
    FunSim runtime target source owner proc Entry i where
  rel fg πg ff πf := ∃ x, RelI fc.C x (ff, πf) (fg, πg)
  cont := fc.cont
  rank fg πg ff πf := rankOf fc.C (ff, πf) (fg, πg)
  owned := by
    rintro fg ff πg πf ⟨x, hx⟩
    exact fc.owned hx
  contOwned := fc.contOwned
  step := by
    rintro fg ff πg πf ⟨x, hx⟩
    by_cases hn : ∃ tr fg' πg', frameStep runtime target fg πg = .next tr fg' [] πg'
    · obtain ⟨tr, fg', πg', hst⟩ := hn
      obtain ⟨⟨x0, hx0, hμ0⟩, -⟩ := rankOf_spec hx
      obtain ⟨x', σs', evs, herase, hrel', hmv⟩ :=
        certSimM_of_obligations fc.C fc.ob x0 (ff, πf) (fg, πg) tr (fg', πg') hx0 hst
      rcases hmv with hplus | ⟨rfl, rfl, hlt⟩
      · obtain ⟨n, seg⟩ := srcPlus_fseg hplus
        exact ⟨n + 1, evs, σs'.1, σs'.2, seg,
          Or.inl ⟨tr, fg', πg', hst, ⟨x', hrel'⟩, herase, fun h => absurd h (Nat.succ_ne_zero n)⟩⟩
      · refine ⟨0, [], ff, πf, .nil _ _, Or.inl ⟨tr, fg', πg', hst, ⟨x', hrel'⟩, herase, fun _ => ?_⟩⟩
        show rankOf fc.C (ff, πf) (fg', πg') < rankOf fc.C (ff, πf) (fg, πg)
        have hle := (rankOf_spec hrel').2 x' hrel'
        omega
    · obtain ⟨n, trF, ff', πf', seg, outs, traces⟩ :=
        fc.out hx (fun tr fg' πg' h => hn ⟨tr, fg', πg', h⟩)
      exact ⟨n, trF, ff', πf', seg, Or.inr ⟨outs, traces⟩⟩
  returns values hc hp := fc.returns values hc hp
  unwinds exc hc hp := fc.unwinds exc hc hp

end BeamcProofs.RouteB.Checker
