import BeamcProofs.CertCheck.StartInv
import BeamcProofs.RouteB.Checker.CutRankOf
import BeamcProofs.RouteB.Checker.WholeStep

/-!
# The whole-program obligations of one run (WHOLE-STEP, WHOLE-START; LV)

`CutWhole.cutPremises_of_trace` at `StackR`, from the program (`WholeStep.ProgStat`), the run (`WholeStep.RunStat`) and
what `stepW_of` / `stepL_of` ask of each step. Proved here, from the acceptance of the listed paths:

* `leave_of`: every cut starts a listed path (rule 4);
* `desc_of`: a path without a source block goes to a cut of lower rank (rule 2);
* `det_of`: two listed paths that agree on their first choices agree on what they do there (rule 3);
* `start_of`: at a cut point the walk's invariant holds at index 0 of every path (`StartInv.inv0_start`), the walk's
  position from the cut's contract and frame (`CutFrame.tgtPc_start`).

Named premises: `StartFacts`, what `inv0_start` asks of the start beside the cut's contract; the step's (`run`, `at_`);
`ulens` (EXC-UNWIND-MULTI).
-/

namespace BeamcProofs.RouteB.Checker.WholeRun

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.CutPathsOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.StackRun
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-! ## The listed paths -/

/-- **Every cut starts a listed path.** -/
theorem leave_of {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) {g : Nat}
    {eC : Nat → BitVec 64} {pin : EntryPin} {c : Nat} {σs : State World} {σt : MachEv.State World}
    (hg : g < P.nfun) (h : CutStart P g eC pin c σs σt) : ∃ p ∈ P.paths g, p.shape.startCut = c := by
  have F := S.facts g hg
  have G := S.fn g hg
  have hs : c < (P.X g).segs.val.length := Nat.lt_of_lt_of_le h.1.1 G.cuts
  obtain ⟨⟨x, po⟩, all, -⟩ := G.good c hs
  obtain ⟨hx, hs', ⟨tr, r⟩, -⟩ := all x po
  exact ⟨_, (F.paths _).mpr ⟨x, c, hx, hs', tr, po, r, rfl⟩, rfl⟩

/-- A length above every listed path's. -/
theorem exists_above {α : Type _} (f : α → Nat) : ∀ l : List α, ∃ M, ∀ a ∈ l, f a < M
  | [] => ⟨0, fun _ h => nomatch h⟩
  | a :: l => by
    obtain ⟨M, hM⟩ := exists_above f l
    refine ⟨max M (f a + 1), fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := hM b hb
      omega

/-- A trajectory of no step, at a given state: the rank and the choices of the listed paths read no run. -/
def still (X : CutCtx World) (mabi : MachEv.Abi) (s : MachEv.State World) : MTrace X mabi where
  st _ := s
  ev _ := []
  len := some 0
  step k h := absurd (h 0 rfl) (Nat.not_lt_zero k)

/-- **A path without a source block goes down in rank.** -/
theorem desc_of (mabi : MachEv.Abi) {g : Nat} (F : WalkPos.FnFacts P g) (s : MachEv.State World) {p : CPath}
    (hp : p ∈ P.paths g) (hno : ∀ j, j < p.shape.len → p.shape.src j = false) :
    cutRankOf (P.X g) p.shape.endCut < cutRankOf (P.X g) p.shape.startCut := by
  obtain ⟨M, hM⟩ := exists_above (fun p : CPath => p.shape.len) (P.paths g)
  exact (rank_of_pathsOf (T := still (P.X g) mabi s) (B := fun _ => False) (Cut := fun _ => False) (E := fun _ => 0)
    (W := P.W g) (cm := fun _ _ _ _ _ _ => none) (ma := fun _ _ _ _ => .none)
    (pw := P.pw g) (Exit := fun _ _ => False) F.paths F.acc hM p hp).2 hno

/-- **Two listed paths that agree on their choices up to a step agree on it.** -/
theorem det_of {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) {g : Nat} (hg : g < P.nfun)
    (s : MachEv.State World) {p q : CPath} {i : Nat} (hp : p ∈ P.paths g) (hq : q ∈ P.paths g)
    (hc : p.shape.startCut = q.shape.startCut) (hpl : i < p.shape.len) (hql : i < q.shape.len)
    (same : ∀ j ≤ i, p.choice j = q.choice j) :
    p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
      (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut) :=
  determined_of_pathsOf (M := 0) (cutRank := fun _ => 0) (T := still (P.X g) mabi s) (B := fun _ => False)
    (Cut := fun _ => False) (E := fun _ => 0) (W := P.W g) (cm := fun _ _ _ _ _ _ => none)
    (ma := fun _ _ _ _ => .none) (pw := P.pw g) (Exit := fun _ _ => False) (S.facts g hg).paths
    (S.fn g hg).good p.shape.startCut p.choice i (p.choice i) p q hp hq ⟨rfl, hpl, fun _ _ => rfl⟩
    ⟨hc.symm, hql, fun j hj => (same j (Nat.le_of_lt hj)).symm⟩ rfl
    (same i (Nat.le_refl i)).symm

/-! ## The start of a path -/

/-- **What the start of a path asks beside the cut's contract**, at the cut point `k` of function `g`: the run's memory
at the start (`StartSide`), a word for every paired result (PW-WORDS), of its type (RETS-TYPED), and the preamble's
reads (START-NODES). -/
structure StartFacts (R : WRun P mabi) (g c : Nat) (pin : EntryPin) (k : Nat) : Prop where
  side : StartSide (P.X g) c pin (P.cm g k) (P.ma g k) (R.T.st k)
  words : PairedWords (P.X g) c (P.pw g k)
  typed : ∀ pi ar0 w0, BeamcProofs.CertCheck.PendFreeStart.RetsTyped (P.X g).f (P.pw g k pi ar0 w0)
  reads : BeamcProofs.CertCheck.PendFreeStart.StartReads (P.X g) c
  smSound : BeamcProofs.CertCheck.CutWalk.SmSound (P.X g) c

/-- **`Inv` at index 0** of every path from a cut point. -/
theorem start_of (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) {g : Nat}
    (hg : g < P.nfun) {eC : Nat → BitVec 64} {pin : EntryPin} {c : Nat} {σs : State World} {k : Nat}
    (h : CutStart P g eC pin c σs (R.T.st k)) (st : StartFacts R g c pin k) (π : Nat → Nat) :
    BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k) (P.ma g k) (P.pw g k) (P.W g) c π 0 σs (R.T.st k) := by
  have F := S.facts g hg
  have G := S.fn g hg
  have Sh := S.shared g hg
  refine inv0_start h.1 R0 CutStepGlue.gcGrows st.side st.words st.typed (fun pi ci ar0 w0 y psT lits hci _ hy => ?_)
    st.reads st.smSound
  have hs : ci.val < (P.X g).segs.val.length := by
    obtain ⟨-, -, hs, -⟩ := id hy
    exact hs
  obtain ⟨b, c0, hb, h0, ha, -⟩ := F.start ci hs
  have hy0 : y.2.2.1.step.val = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hw⟩ := hy
    obtain ⟨rfl, -⟩ := WalkRun.zero hw rfl
    rfl
  exact BeamcProofs.CertCheck.CutFrame.tgtPc_start h.2.1 h.1.2.2.2.1 h.1.2.2.2.2.1 (by rw [Sh.1]; exact G.ri)
    (by rw [F.prog, F.func]; exact F.code) hci hs (G.table.inv ci hs) hb h0 ha hy0

/-! ## The run -/

/-- **The whole-program obligations of a run**, at `StackR`. -/
theorem whole_of (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) (r : RunStat R)
    (cutE : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (start : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k → CutStart P g eC pin c σs (R.T.st k.1) →
      StartFacts R g c pin k.1)
    (hW : StepW P mabi R (StackR P mabi R row)) (hL : StepL P mabi R (StackR P mabi R row))
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens) :
    WholeObligations P mabi R (wholeChecked P mabi R (StackR P mabi R row)) := by
  refine cutPremises_of_trace P mabi R (StackR P mabi R row) S.trace
    (fun g p hg hp => desc_of mabi (S.facts g hg) (R.T.st 0) hp)
    (fun g p q i hg hp hq => det_of S hg (R.T.st 0) hp hq) cutE
    (fun g eC pin c σs k hg hk h π => start_of R0 S hg h (start g eC pin c σs k hg hk h) π)
    (fun g eC pin c σs σt hg h => leave_of S hg h) hW hL
    (unwStep_at_exc S r
      (fun _ _ K _ _ _ _ _ _ _ hstk hch _ => by
        rw [hstk.1.2.1.2.2 K List.mem_cons_self] at hch; cases hch)
      (fun _ _ K _ _ _ _ hstk hch => by
        rw [hstk.1.2.1.2.2 K List.mem_cons_self] at hch; cases hch)
      (fun _ _ K _ _ _ _ hstk hch => by
        rw [hstk.1.2.1.2.2 K List.mem_cons_self] at hch; cases hch))
    ulens hne
    (endsAtRunning_stackR fun L j σs σt h => ?_)
  rw [S.unw] at h
  exact unwW_running h

end BeamcProofs.RouteB.Checker.WholeRun
