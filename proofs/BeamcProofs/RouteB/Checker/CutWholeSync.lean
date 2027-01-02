import BeamcProofs.RouteB.Checker.CutWhole

/-!
# CUT whole-program checked instance (`Wall 1 A2`, Fable/Lead Option A)

Extends `CutWhole.wholeChecked` from `semW` to `semWCut P mabi R drainPrefix` (which adds the
explicit silent/stuttering `SyncStep`, `Trace = []`, with `drainPrefix` always an explicit
parameter). `CutWhole.wholeChecked`, `WContract`, `WInv`, `StepW`, `StepL`, `UnwStep`, and
`WholeObligations` are left completely untouched for the strict route.
-/

namespace BeamcProofs.RouteB.Checker.CutWholeSync

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutCompose
open BeamcProofs.RouteB.Checker.CutExitGlue
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.CutRank
open BeamcProofs.Sim
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym.Ext (ResVia)
open BeamcProofs.Top

variable {World : Type}

/-! ## Relational safety for `semWCut` -/

/-- No state reachable from `σs` via `semWCut` steps (including silent `SyncStep`s) gets stuck in
`FullSsa.step P.runtime P.code`. Implies strict `SafeFrom` (`toSafeFrom`) and is preserved across
`semWCut.SrcSteps`, `semWCut.SrcPlus`, `ResVia`, and `SyncStep`. -/
def SafeFromWCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop) (σs : State World) : Prop :=
  ∀ n trace s, RelSeg (semWCut P mabi R drainPrefix).srcStep σs n trace s →
    FullSsa.step P.runtime P.code s ≠ .stuck

/-- Every `resumeStep (FullSsa.step ...)` segment embeds into `semWCut.srcStep` (`.inl`). -/
private theorem relSeg_semWCut_of_resume {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop} :
    ∀ {n : Nat} {trace : Trace} {s s' : State World},
      BeamcProofs.Opt.FullPassSound.Segment (resumeStep (FullSsa.step P.runtime P.code)) s n trace s' →
      RelSeg (semWCut P mabi R drainPrefix).srcStep s n trace s'
  | _, _, _, _, .nil s => .nil s
  | _, _, _, _, .cons h1 h2 => .cons (.inl h1) (relSeg_semWCut_of_resume R h2)

theorem SafeFromWCut.toSafeFrom {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop} {σs : State World}
    (h : SafeFromWCut P mabi R drainPrefix σs) : SafeFrom (FullSsa.step P.runtime P.code) σs :=
  fun n trace s seg => h n trace s (relSeg_semWCut_of_resume R seg)

theorem SafeFromWCut.of_srcSteps {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop} :
    ∀ {σs σs' : State World} {evs : Trace},
      SafeFromWCut P mabi R drainPrefix σs →
      (semWCut P mabi R drainPrefix).SrcSteps σs evs σs' →
      SafeFromWCut P mabi R drainPrefix σs'
  | _, _, _, safe, .refl _ => safe
  | _, _, _, safe, .step h1 h2 =>
      SafeFromWCut.of_srcSteps (fun n tail s seg => safe (n + 1) _ s (.cons h1 seg)) h2

theorem SafeFromWCut.of_srcPlus {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σs σs' : State World} {evs : Trace}
    (safe : SafeFromWCut P mabi R drainPrefix σs)
    (h : (semWCut P mabi R drainPrefix).SrcPlus σs evs σs') :
    SafeFromWCut P mabi R drainPrefix σs' := by
  obtain ⟨_, _, _, h1, h2, -⟩ := h
  exact SafeFromWCut.of_srcSteps (fun n tail s seg => safe (n + 1) _ s (.cons h1 seg)) h2

theorem SafeFromWCut.of_resVia {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {Q : State World → Prop} :
    ∀ {σs σ1 : State World} {tr : Trace},
      SafeFromWCut P mabi R drainPrefix σs →
      ResVia Q P.runtime P.code σs tr σ1 →
      SafeFromWCut P mabi R drainPrefix σ1
  | _, _, _, safe, .refl _ => safe
  | _, _, _, safe, .step _ h1 rest =>
      SafeFromWCut.of_resVia (fun n tail s seg => safe (n + 1) _ s (.cons (.inl h1) seg)) rest

theorem SafeFromWCut.of_sync {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σ1 : State World} {pending : List (Bool × FullVal)} {w' : World}
    (safe : SafeFromWCut P mabi R drainPrefix σ1)
    (hat : isSyncCallSite P.code σ1)
    (hs : SyncStep P.runtime σ1.process.pid P.prog.f0Adm drainPrefix σ1.process.world pending w') :
    SafeFromWCut P mabi R drainPrefix
      { σ1 with process := { σ1.process with
          world := w'
          mailbox := BeamcProofs.CertCheck.WorldAhead.enqueueAll σ1.process.mailbox pending } } :=
  fun n tail s seg => safe (n + 1) _ s (.cons (.inr ⟨hat, rfl, pending, w', hs, rfl⟩) seg)

/-! ## `wholeCheckedCut` -/

/-- The CUT whole-program `Contract`: identical to `WContract` except carrying `SafeFromWCut` on all
four contract kinds so every transition preserves relational safety. -/
def WContractCut {mabi : MachEv.Abi} (P : WProg World) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (n : Nat)
    (σs : State World) (k : Nat × Nat) : Prop :=
  match dec n with
  | some (.cut g c) =>
      g < P.nfun ∧ (R.Cut k ∧ ¬ R.U k.1) ∧
        ∃ eC pin ks, CutStart P g eC pin c σs (R.T.st k.1) ∧ Stacked P mabi R Stack eC ks σs k ∧
          SafeFromWCut P mabi R drainPrefix σs
  | some (.resume g c ch) =>
      WCut.resume g c ch ∈ resumes P ∧
      ∃ k0 eC pin ks, R.Trav g c k0 ch.length k ∧
        EmptyPos (P.X g) (P.W g) R.Cut c (shiftCh ch (fun _ => 0)) ch.length k ∧
        Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
          (shiftCh ch (fun _ => 0)) ch.length σs (R.T.st k.1) ∧ Stacked P mabi R Stack eC ks σs k ∧
        LeftNone (P.X g) c (shiftCh ch (fun _ => 0)) ch.length ∧
        SafeFromWCut P mabi R drainPrefix σs
  | some (.unwind L) =>
      L ∈ P.ulens ∧ P.unw L 0 σs (R.T.st k.1) ∧ R.UnwPos L 0 k.1 ∧ UnwStacked P mabi R Stack σs k.1 ∧
        SafeFromWCut P mabi R drainPrefix σs
  | some (.left g c ch b) =>
      WCut.left g c ch b ∈ lefts P ∧
      ∃ k0 eC pin ks, R.Trav g c k0 ch.length k ∧
        EmptyPos (P.X g) (P.W g) R.Cut c (shiftCh ch (fun _ => 0)) ch.length k ∧
        Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
          (shiftCh ch (fun _ => 0)) ch.length σs (R.T.st k.1) ∧
        Stacked P mabi R (StackL P mabi Stack) eC ks σs k ∧
        LeftAll (P.X g) c (shiftCh ch (fun _ => 0)) ch.length ∧
        SafeFromWCut P mabi R drainPrefix σs
  | none => False

/-- The CUT whole-program `Inv`: identical to `WInv` except carrying `SafeFromWCut` on all four
contract kinds. -/
def WInvCut {mabi : MachEv.Abi} (P : WProg World) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) (n : Nat)
    (π : Nat → Nat) (i : Nat) (σs : State World) (k : Nat × Nat) : Prop :=
  match dec n with
  | some (.cut g c) => ∃ k0 eC pin ks, R.Trav g c k0 i k ∧ EmptyPos (P.X g) (P.W g) R.Cut c π i k ∧
      Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs (R.T.st k.1) ∧
      Stacked P mabi R Stack eC ks σs k ∧ LeftNone (P.X g) c π i ∧
      SafeFromWCut P mabi R drainPrefix σs
  | some (.resume g c ch) => ∃ k0 eC pin ks, R.Trav g c k0 (ch.length + i) k ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (shiftCh ch π) (ch.length + i) k ∧
      Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c (shiftCh ch π)
        (ch.length + i) σs (R.T.st k.1) ∧ Stacked P mabi R Stack eC ks σs k ∧
      LeftNone (P.X g) c (shiftCh ch π) (ch.length + i) ∧
      SafeFromWCut P mabi R drainPrefix σs
  | some (.unwind L) => P.unw L i σs (R.T.st k.1) ∧ R.UnwPos L i k.1 ∧ UnwStacked P mabi R Stack σs k.1 ∧
      SafeFromWCut P mabi R drainPrefix σs
  | some (.left g c ch _) => ∃ k0 eC pin ks, R.Trav g c k0 (ch.length + i) k ∧
      EmptyPos (P.X g) (P.W g) R.Cut c (shiftCh ch π) (ch.length + i) k ∧
      Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c (shiftCh ch π)
        (ch.length + i) σs (R.T.st k.1) ∧ Stacked P mabi R (StackL P mabi Stack) eC ks σs k ∧
      LeftAll (P.X g) c (shiftCh ch π) (ch.length + i) ∧
      SafeFromWCut P mabi R drainPrefix σs
  | none => False

/-- The CUT whole-program `Checked` instance on `semWCut P mabi R drainPrefix`. -/
def wholeCheckedCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) :
    Checked (semWCut P mabi R drainPrefix) where
  paths := apaths P
  cutRank := wrank P
  M := wM P
  Contract := WContractCut P R drainPrefix Stack
  Inv := WInvCut P R drainPrefix Stack
  Exit := WExit P mabi R

/-- Upgrade a strict `WContract` to `WContractCut` given `SafeFromWCut`. -/
theorem WContractCut.of_base {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop}
    {n : Nat} {σs : State World} {k : Nat × Nat}
    (h : WContract P R Stack n σs k)
    (hs : SafeFromWCut P mabi R drainPrefix σs) :
    WContractCut P R drainPrefix Stack n σs k := by
  unfold WContract at h
  unfold WContractCut
  revert h
  cases dec n with
  | none => exact id
  | some w =>
    cases w with
    | cut g c =>
      rintro ⟨h1, h2, eC, pin, ks, h3, h4, -⟩
      exact ⟨h1, h2, eC, pin, ks, h3, h4, hs⟩
    | resume g c ch =>
      rintro ⟨h1, k0, eC, pin, ks, h2, h3, h4, h5, h6, -⟩
      exact ⟨h1, k0, eC, pin, ks, h2, h3, h4, h5, h6, hs⟩
    | unwind L =>
      rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, h4, hs⟩
    | left g c ch b =>
      rintro ⟨h1, k0, eC, pin, ks, h2, h3, h4, h5, h6⟩
      exact ⟨h1, k0, eC, pin, ks, h2, h3, h4, h5, h6, hs⟩

/-- Forget `SafeFromWCut` to recover strict `WContract`. -/
theorem WContractCut.to_base {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop}
    {n : Nat} {σs : State World} {k : Nat × Nat}
    (h : WContractCut P R drainPrefix Stack n σs k) :
    WContract P R Stack n σs k := by
  unfold WContractCut at h
  unfold WContract
  revert h
  cases dec n with
  | none => exact id
  | some w =>
    cases w with
    | cut g c =>
      rintro ⟨h1, h2, eC, pin, ks, h3, h4, hs⟩
      exact ⟨h1, h2, eC, pin, ks, h3, h4, hs.toSafeFrom⟩
    | resume g c ch =>
      rintro ⟨h1, k0, eC, pin, ks, h2, h3, h4, h5, h6, hs⟩
      exact ⟨h1, k0, eC, pin, ks, h2, h3, h4, h5, h6, hs.toSafeFrom⟩
    | unwind L =>
      rintro ⟨h1, h2, h3, h4, -⟩
      exact ⟨h1, h2, h3, h4⟩
    | left g c ch b =>
      rintro ⟨h1, k0, eC, pin, ks, h2, h3, h4, h5, h6, -⟩
      exact ⟨h1, k0, eC, pin, ks, h2, h3, h4, h5, h6⟩

theorem unwind_memCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    {L : Nat} {σs : State World} {σt : Nat × Nat}
    (h : (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.unwind L)) σs σt) : L ∈ P.ulens :=
  unwind_mem P mabi R Stack (WContractCut.to_base h)

/-! ## Obligations reused from `CutWhole` -/

theorem exitFinal_wholeCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) :
    ExitFinalOb (wholeCheckedCut P mabi R drainPrefix Stack) :=
  exitFinal_whole P mabi R Stack

theorem rankOb_wholeCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (desc : ∀ g p, g < P.nfun → p ∈ P.paths g → (∀ j, j < p.shape.len → p.shape.src j = false) →
      CutPathsOf.cutRankOf (P.X g) p.shape.endCut < CutPathsOf.cutRankOf (P.X g) p.shape.startCut)
    (ulens : ∀ L ∈ P.ulens, 0 < L) :
    RankOb (wholeCheckedCut P mabi R drainPrefix Stack) :=
  rankOb_whole P mabi R Stack len lastNoCall desc ulens

theorem determinedOb_wholeCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (kindDet : ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j < i, p.choice j = q.choice j) → P.kind g p i = P.kind g q i)
    (det : ∀ g p q i, g < P.nfun → p ∈ P.paths g → q ∈ P.paths g →
      p.shape.startCut = q.shape.startCut → i < p.shape.len → i < q.shape.len →
      (∀ j ≤ i, p.choice j = q.choice j) →
      p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
        (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut)) :
    DeterminedOb (wholeCheckedCut P mabi R drainPrefix Stack) :=
  determinedOb_whole P mabi R Stack len lastNoCall kindDet det

theorem startInv_wholeCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (hstart : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k →
      CutStart P g eC pin c σs (R.T.st k.1) →
      ∀ π, Inv (P.X g) eC pin (P.cm g k.1) (P.ma g k.1) (P.pw g k.1) (P.W g) c π 0 σs (R.T.st k.1))
    (n : Nat) (σs : State World) (k : Nat × Nat)
    (hc : (wholeCheckedCut P mabi R drainPrefix Stack).Contract n σs k) (π : Nat → Nat) :
    (wholeCheckedCut P mabi R drainPrefix Stack).Inv n π 0 σs k := by
  have hc' : WContractCut P R drainPrefix Stack n σs k := hc
  show WInvCut P R drainPrefix Stack n π 0 σs k
  unfold WContractCut at hc'
  unfold WInvCut
  revert hc'
  cases dec n with
  | none => exact id
  | some w =>
    cases w with
    | cut g c =>
      rintro ⟨hg, ⟨hcut, hnu⟩, eC, pin, ks, h, hk, hsafe⟩
      exact ⟨k.1, eC, pin, ks, ⟨.start rfl hcut (hCB _ hcut).1, h.1.2.2.2.2.1, hnu⟩, emptyPos_start hcut,
        hstart g eC pin c σs k hg hcut h π, hk, leftNone_start _ _ _, hsafe⟩
    | resume g c ch =>
      rintro ⟨-, k0, eC, pin, ks, ha, hat, h, hk, hl, hsafe⟩
      have same : ∀ j < ch.length, shiftCh ch π j = shiftCh ch (fun _ => 0) j := fun j hj => by
        simp only [shiftCh, if_pos hj]
      exact ⟨k0, eC, pin, ks, by simpa using ha, emptyPos_congr hat same, inv_congr h same, hk,
        leftNone_congr hl same, hsafe⟩
    | unwind L => exact fun h => h.2
    | left g c ch b =>
      rintro ⟨-, k0, eC, pin, ks, ha, hat, h, hk, hl, hsafe⟩
      have same : ∀ j < ch.length, shiftCh ch π j = shiftCh ch (fun _ => 0) j := fun j hj => by
        simp only [shiftCh, if_pos hj]
      exact ⟨k0, eC, pin, ks, by simpa using ha, emptyPos_congr hat same, inv_congr h same, hk,
        leftAll_congr hl same, hsafe⟩

theorem startOb_wholeCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (hstart : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k →
      CutStart P g eC pin c σs (R.T.st k.1) →
      ∀ π, Inv (P.X g) eC pin (P.cm g k.1) (P.ma g k.1) (P.pw g k.1) (P.W g) c π 0 σs (R.T.st k.1))
    (hleave : ∀ g eC pin c σs σt, g < P.nfun → CutStart P g eC pin c σs σt →
      ∃ p ∈ P.paths g, p.shape.startCut = c)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens) :
    StartOb (wholeCheckedCut P mabi R drainPrefix Stack) := by
  intro n σs k hc
  refine ⟨startInv_wholeCut P mabi R drainPrefix Stack hCB hstart n σs k hc, ?_⟩
  exact (startOb_whole P mabi R Stack len lastNoCall hCB hstart hleave ulens hne n σs k
    (WContractCut.to_base hc)).2

/-! ## `StepWCut`, `stepOb_leftCut`, `stepOb_wholeCut` -/

/-- CUT whole-program step premise: identical to `StepW` except taking `SafeFromWCut` and allowing
`semWCut.SrcPlus` (explicit silent `SyncStep` + `FullSsa.step`) in the `.rtcall` clause. -/
def StepWCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) : Prop :=
  ∀ g eC pin c π i σs k ev k' ks k0, g < P.nfun → R.Trav g c k0 i k → EmptyPos (P.X g) (P.W g) R.Cut c π i k →
    Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs (R.T.st k.1) →
    LeftNone (P.X g) c π i →
    Stacked P mabi R Stack eC ks σs k → SafeFromWCut P mabi R drainPrefix σs →
    (∃ p ∈ P.paths g, Extends p c π i) →
    (semWCut P mabi R drainPrefix).tgtStep k ev k' →
    ∃ p ∈ P.paths g, Extends p c π i ∧
      (P.kind g p i = .plain → ∃ σs' evs, (semWCut P mabi R drainPrefix).erase evs =
          (semWCut P mabi R drainPrefix).erase ev ∧
        (if p.shape.src i then (semWCut P mabi R drainPrefix).SrcPlus σs evs σs'
         else σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k) ∧
        (if i + 1 < p.shape.len then
          (¬ R.Cut k' ∧ (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length ∧ ¬ R.U k'.1) ∧
          EmptyPos (P.X g) (P.W g) R.Cut c (push π i (p.choice i)) (i + 1) k' ∧
          LeftNone (P.X g) c (push π i (p.choice i)) (i + 1) ∧
          ∃ eC' pin', Inv (P.X g) eC' pin' (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c
              (push π i (p.choice i)) (i + 1) σs' (R.T.st k'.1) ∧
            Stacked P mabi R Stack eC' ks σs' k'
         else (R.Cut k' ∧ ¬ R.U k'.1) ∧ ∃ eC' pin', CutStart P g eC' pin' p.shape.endCut σs' (R.T.st k'.1) ∧
            Stacked P mabi R Stack eC' ks σs' k')) ∧
      (P.kind g p i = .call ∨ P.kind g p i = .tail → ∃ h σs' evs, h < P.nfun ∧
        (semWCut P mabi R drainPrefix).erase evs = (semWCut P mabi R drainPrefix).erase ev ∧
        (semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∧
        (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.cut h (P.entry h))) σs' k') ∧
      (P.kind g p i = .ret → ∃ σs' evs,
        ((semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∨
          (σs' = σs ∧ evs = [] ∧ wdepthT R k' < wdepthT R k)) ∧
        (((wholeCheckedCut P mabi R drainPrefix Stack).Exit σs' k' ∧
            eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs'))) ∨
          (∃ L, (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.unwind L)) σs' k' ∧
            eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs'))) ∨
          ∃ w ∈ resumes P, (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc w) σs' k' ∧
            (semWCut P mabi R drainPrefix).erase evs = (semWCut P mabi R drainPrefix).erase ev)) ∧
      (P.kind g p i = .raise → ∃ b σs' evs,
        ((b = true ∧ (semWCut P mabi R drainPrefix).SrcPlus σs evs σs') ∨
          (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
        eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs')) ∧
        ∃ L, (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.unwind L)) σs' k') ∧
      (P.kind g p i = .rtcall →
        (∃ σs' evs, (semWCut P mabi R drainPrefix).erase evs = (semWCut P mabi R drainPrefix).erase ev ∧
          (semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∧
          (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.resume g c (chOf p (i + 1)))) σs' k') ∨
        (∃ b σs' evs,
          ((b = true ∧ (semWCut P mabi R drainPrefix).SrcPlus σs evs σs') ∨
            (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
          eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (preOf P σs')) ∧
          ∃ L, (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.unwind L)) σs' k') ∨
        (∃ b σs' evs, ((b = true ∧ (semWCut P mabi R drainPrefix).SrcPlus σs evs σs') ∨
            (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R k' ≤ wdepthT R k)) ∧
          eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs (oweL P σs')) ∧
          (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.left g c (chOf p (i + 1)) b)) σs' k') ∨
        ∃ h σs' evs, h < P.nfun ∧ (semWCut P mabi R drainPrefix).erase evs = (semWCut P mabi R drainPrefix).erase ev ∧
          (semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∧
          (wholeCheckedCut P mabi R drainPrefix Stack).Contract (wc (.cut h (P.entry h))) σs' k')

theorem whole_invCut_iff (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (g : Nat) (p0 : CPath) (s : Nat) (π : Nat → Nat) (m : Nat) (σs : State World) (k : Nat × Nat) :
    (wholeCheckedCut P mabi R drainPrefix Stack).Inv (startOf g p0 s) π m σs k ↔
      ∃ k0 eC pin ks, R.Trav g p0.shape.startCut k0 (s + m) k ∧
        EmptyPos (P.X g) (P.W g) R.Cut p0.shape.startCut (splice p0 s π) (s + m) k ∧
        Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) p0.shape.startCut
          (splice p0 s π) (s + m) σs (R.T.st k.1) ∧
        Stacked P mabi R Stack eC ks σs k ∧ LeftNone (P.X g) p0.shape.startCut (splice p0 s π) (s + m) ∧
        SafeFromWCut P mabi R drainPrefix σs := by
  by_cases h0 : s = 0
  · subst h0
    simp only [startOf, ↓reduceIte, wholeCheckedCut, WInvCut, dec_wc, Nat.zero_add]
    have : splice p0 0 π = π := by funext j; simp [splice]
    rw [this]
  · simp only [startOf, h0, ↓reduceIte, wholeCheckedCut, WInvCut, dec_wc, chOf_length, shiftCh_splice]

theorem left_invCut_iff (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (g : Nat) (p0 : CPath) (s : Nat) (b : Bool) (π : Nat → Nat) (m : Nat) (σs : State World) (k : Nat × Nat) :
    (wholeCheckedCut P mabi R drainPrefix Stack).Inv (wc (.left g p0.shape.startCut (chOf p0 s) b)) π m σs k ↔
      ∃ k0 eC pin ks, R.Trav g p0.shape.startCut k0 (s + m) k ∧
        EmptyPos (P.X g) (P.W g) R.Cut p0.shape.startCut (splice p0 s π) (s + m) k ∧
        Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) p0.shape.startCut
          (splice p0 s π) (s + m) σs (R.T.st k.1) ∧
        Stacked P mabi R (StackL P mabi Stack) eC ks σs k ∧
        LeftAll (P.X g) p0.shape.startCut (splice p0 s π) (s + m) ∧
        SafeFromWCut P mabi R drainPrefix σs := by
  simp only [wholeCheckedCut, WInvCut, dec_wc, chOf_length, shiftCh_splice]

theorem stepOb_leftCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (hL : StepL P mabi R Stack)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (kindDet : ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j < i, p.choice j = q.choice j) → P.kind g p i = P.kind g q i)
    {n : Nat} {π : Nat → Nat} {i : Nat} {σs : State World} {σt ev σt' : _}
    (hI : (wholeCheckedCut P mabi R drainPrefix Stack).Inv n π i σs σt)
    {q0 : CPath} (hq0 : q0 ∈ leftPaths P)
    (hx : Extends q0 n π i)
    (hstep : (semWCut P mabi R drainPrefix).tgtStep σt ev σt') :
    ∃ p ∈ (wholeCheckedCut P mabi R drainPrefix Stack).paths, Extends p n π i ∧ ∃ σs' evs,
      (if p.shape.src i then (semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∨
          (σs' = σs ∧ evs = [] ∧ wdepthT R σt' < wdepthT R σt)
       else σs' = σs ∧ evs = [] ∧ wdepthT R σt' ≤ wdepthT R σt) ∧
      (if i + 1 < p.shape.len then (wholeCheckedCut P mabi R drainPrefix Stack).Inv n (push π i (p.choice i)) (i + 1) σs' σt' ∧
          CutDepth.OweStep (S := semWCut P mabi R drainPrefix) (oweW P) (some n) σs σt ev evs
            (.inPath n (push π i (p.choice i)) (i + 1)) σs' σt'
       else ((wholeCheckedCut P mabi R drainPrefix Stack).Contract p.shape.endCut σs' σt' ∧
            CutDepth.OweStep (S := semWCut P mabi R drainPrefix) (oweW P) (some n) σs σt ev evs (.atCut p.shape.endCut) σs' σt') ∨
          ((wholeCheckedCut P mabi R drainPrefix Stack).Exit σs' σt' ∧
            CutDepth.OweStep (S := semWCut P mabi R drainPrefix) (oweW P) (some n) σs σt ev evs .exit σs' σt')) := by
  obtain ⟨g, hg, p0, hp0, s, hs, hs0, hkr, b, k1, -, rfl⟩ := mem_leftPaths.mp hq0
  obtain ⟨hn, hi, hπ⟩ := hx
  obtain rfl : n = wc (.left g p0.shape.startCut (chOf p0 s) b) := hn.symm
  have slt := start_lt P hs (len g p0 hp0) (lastNoCall g p0 hp0)
  have hse : s ≤ nextEnd P g p0 s ∧ nextEnd P g p0 s < p0.shape.len := by
    rcases nextEnd_cases P g p0 (s := s) (by omega) with ⟨a, b, -⟩ | h <;> omega
  have hi' : i < nextEnd P g p0 s + 1 - s := hi
  obtain ⟨k0, eC, pin, ks, htr, hat, hIf, hks, hla, hsafe⟩ :=
    (left_invCut_iff P mabi R drainPrefix Stack g p0 s b π i σs σt).mp hI
  have cl : ∀ (p : CPath) k j, j + 1 ≠ nextEnd P g p s + 1 - s → (lpath P g p s b k).choice j = p.choice (s + j) :=
    fun p k j hj => if_neg hj
  have p0π : ∀ j < s + i, p0.choice j = splice p0 s π j := by
    intro j hj
    unfold splice
    by_cases h1 : j < s
    · rw [if_pos h1]
    · rw [if_neg h1, ← hπ (j - s) (by omega), cl p0 _ (j - s) (by omega)]
      congr 1; omega
  obtain ⟨p, hp, ⟨hpc, hpk, hpπ⟩, hpr, hplain, hret⟩ :=
    hL g eC pin p0.shape.startCut (splice p0 s π) (s + i) σs σt ev σt' ks k0 hg htr hat hIf hla hks
      ⟨p0, hp0, rfl, by omega, p0π⟩ hstep
  have agree : ∀ j < s + i, p.choice j = p0.choice j := fun j hj => (hpπ j hj).trans (p0π j hj).symm
  have kinds : ∀ x ≤ s + i, P.kind g p x = P.kind g p0 x := fun x hx =>
    kindDet g p p0 x hp hp0 hpc (by omega) (by omega) (fun j hj => agree j (by omega))
  have hsp : s ∈ starts P g p := starts_of P hs (fun _ => kinds _ (by omega)) (fun _ => by omega)
  have hch : chOf p s = chOf p0 s := chOf_congr fun j hj => agree j (by omega)
  have p0plain := plain_before P (g := g) (p := p0) (s := s) (k := s + i) (by omega) (by omega)
  have pplain : ∀ x, s ≤ x → x < s + i → P.kind g p x = .plain :=
    fun x h1 h2 => (kinds x (by omega)).trans (p0plain x h1 h2)
  have hke : s + i ≤ nextEnd P g p s := le_nextEnd P (by omega) hpk pplain
  have hkr' : P.kind g p (nextEnd P g p s) = .ret := by
    rw [nextEnd_shift P (Nat.le_add_right s i) hpk pplain]; exact hpr
  have memL : ∀ k ∈ lconts P, lpath P g p s b k ∈ (wholeCheckedCut P mabi R drainPrefix Stack).paths := fun k hk =>
    List.mem_append_right _ (List.mem_append_right _
      (mem_leftPaths.mpr ⟨g, hg, p, hp, s, hsp, hs0, hkr', b, k, hk, rfl⟩))
  have ext : ∀ k, Extends (lpath P g p s b k) (wc (.left g p0.shape.startCut (chOf p0 s) b)) π i := fun k =>
    ⟨by show wc (.left g p.shape.startCut (chOf p s) b) = _; rw [hpc, hch],
      by show i < nextEnd P g p s + 1 - s; omega, fun j hj => by
        rw [cl p k j (by omega), hpπ (s + j) (by omega)]
        unfold splice
        rw [if_neg (by omega), Nat.add_sub_cancel_left]⟩
  by_cases hkp : P.kind g p (s + i) = .plain
  · obtain ⟨her, hd, hnc, hat', hla', eC', pin', hI', hks'⟩ := hplain hkp
    have hne : nextEnd P g p s ≠ s + i := fun h => by rw [h, hkp] at hkr'; cases hkr'
    have hlt : i + 1 < (lpath P g p s b none).shape.len := by show i + 1 < nextEnd P g p s + 1 - s; omega
    refine ⟨lpath P g p s b none, memL none (none_mem_lconts P), ext none, σs, [], ?_, ?_⟩
    · have hsrc : (lpath P g p s b none).shape.src i = false :=
        decide_eq_false (by show ¬ i + 1 = nextEnd P g p s + 1 - s; omega)
      rw [if_neg (by simp [hsrc])]
      exact ⟨rfl, rfl, hd⟩
    · rw [if_pos hlt, cl p none i (by omega)]
      have hf : splice p0 s (push π i (p.choice (s + i))) = push (splice p0 s π) (s + i) (p.choice (s + i)) := by
        funext j; rw [splice_push]
      refine ⟨(left_invCut_iff P mabi R drainPrefix Stack g p0 s b _ (i + 1) σs σt').mpr
        ⟨k0, eC', pin', ks, ?_, ?_, ?_, hks', ?_, hsafe⟩, ?_⟩
      · rw [show s + (i + 1) = s + i + 1 by omega]
        exact ⟨.hop htr.1 hstep hnc.1 hnc.2.1, htr.2.1, hnc.2.2⟩
      · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hat'
      · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hI'
      · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hla'
      · change (semWCut P mabi R drainPrefix).erase (List.append (oweW P (some (wc (.left _ _ _ _))) σs σt) ev) =
          (semWCut P mabi R drainPrefix).erase (List.append [] (oweW P (some (wc (.left _ _ _ _))) σs σt'))
        simp only [oweW, dec_wc]
        exact erase_append_silent _ _ her
  · have he : nextEnd P g p s = s + i := (nextEnd_eq_iff P g p (Nat.le_add_right s i) hke hpk).1 hkp
    obtain ⟨σs', evs, hmv, hend⟩ := hret (he ▸ hkr')
    have hsafe' : SafeFromWCut P mabi R drainPrefix σs' := by
      rcases hmv with hp' | ⟨rfl, -, -⟩
      · exact hsafe.of_srcPlus (srcPlus_WCut R hp')
      · exact hsafe
    have hsrc : ∀ k, (lpath P g p s b k).shape.src i = true := fun k =>
      decide_eq_true (by show i + 1 = nextEnd P g p s + 1 - s; omega)
    have nl : ∀ k, ¬ i + 1 < (lpath P g p s b k).shape.len := fun k => by
      show ¬ i + 1 < nextEnd P g p s + 1 - s; omega
    rcases hend with ⟨hx, heq⟩ | ⟨w, hw, hC, heq⟩
    · refine ⟨lpath P g p s b none, memL none (none_mem_lconts P), ext none, σs', evs, ?_, ?_⟩
      · rw [if_pos (hsrc none)]; exact hmv.imp (srcPlus_WCut R) id
      · rw [if_neg (nl none)]
        refine .inr ⟨hx, ?_⟩
        change (semWCut P mabi R drainPrefix).erase (List.append (oweW P (some (wc (.left _ _ _ _))) σs σt) ev) =
          (semWCut P mabi R drainPrefix).erase (List.append evs (preOf P σs'))
        simp only [oweW, dec_wc]; exact heq
    · refine ⟨lpath P g p s b (some w), memL _ (lands_mem_lconts hw), ext _, σs', evs, ?_, ?_⟩
      · rw [if_pos (hsrc _)]; exact hmv.imp (srcPlus_WCut R) id
      · rw [if_neg (nl _)]
        refine .inl ⟨WContractCut.of_base hC hsafe', ?_⟩
        change (semWCut P mabi R drainPrefix).erase (List.append (oweW P (some (wc (.left _ _ _ _))) σs σt) ev) =
          (semWCut P mabi R drainPrefix).erase (List.append evs (oweW P (some (wc w)) σs' σt'))
        rw [oweW_mem_lands P hw σs' σt']
        simp only [oweW, dec_wc]
        exact heq.trans (erase_append_nil _).symm

theorem stepOb_wholeCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (hW : StepWCut P mabi R drainPrefix Stack) (hL : StepL P mabi R Stack) (hU : UnwStep P mabi R Stack)
    (hne : ∃ L, L ∈ P.ulens)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (kindDet : ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j < i, p.choice j = q.choice j) → P.kind g p i = P.kind g q i) :
    CutDepth.StepObD (wholeCheckedCut P mabi R drainPrefix Stack) (wdepthT R) (oweW P) := by
  intro n π i σs σt ev σt' hI hex hstep
  obtain ⟨q0, hq0, hq0c, hq0i, hq0π⟩ := hex
  rcases List.mem_append.mp hq0 with hq0 | hq0
  rotate_left
  rcases List.mem_append.mp hq0 with hq0 | hq0
  swap
  · exact stepOb_leftCut P mabi R drainPrefix Stack hL len lastNoCall kindDet hI hq0 ⟨hq0c, hq0i, hq0π⟩ hstep
  · obtain ⟨L, hL', hq0⟩ := List.mem_flatMap.mp hq0
    obtain ⟨k0, -, rfl⟩ := List.mem_map.mp hq0
    have hn : n = wc (.unwind L) := hq0c.symm
    subst hn
    have hu : P.unw L i σs (R.T.st σt.1) ∧ R.UnwPos L i σt.1 ∧ UnwStacked P mabi R Stack σs σt.1 ∧
        SafeFromWCut P mabi R drainPrefix σs := by
      simpa [wholeCheckedCut, WInvCut, dec_wc] using hI
    have hil : i < L := hq0i
    have hπ0 : ∀ j < i, π j = 0 := fun j hj => by
      have := hq0π j hj
      have hc : (upath L k0).choice j = (if j + 1 = L then contCode k0 else 0) := rfl
      rw [hc, if_neg (by omega)] at this
      exact this.symm
    obtain ⟨hmid, hlast⟩ := hU L i σs σt ev σt' hL' hil hu.1 hu.2.1 hu.2.2.1 hstep
    have ext : ∀ k, Extends (upath L k) (wc (.unwind L)) π i := fun k =>
      ⟨rfl, hil, fun j hj => by
        show (if j + 1 = L then contCode k else 0) = π j
        rw [if_neg (by omega), hπ0 j hj]⟩
    have memU : ∀ k, k ∈ conts P → upath L k ∈ (wholeCheckedCut P mabi R drainPrefix Stack).paths := fun k hk =>
      List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨L, hL', List.mem_map_of_mem hk⟩))
    by_cases hlt : i + 1 < L
    · obtain ⟨he, hu', hd⟩ := hmid hlt
      refine ⟨upath L none, memU none (List.mem_cons_self ..), ext none, σs, [], ?_, ?_⟩
      · have hs : (upath L none).shape.src i = false := by
          show decide (i + 1 = L) = false
          simp; omega
        rw [if_neg (by simp [hs])]
        exact ⟨rfl, rfl, hd⟩
      · rw [if_pos (show i + 1 < (upath L none).shape.len from hlt)]
        refine ⟨by simpa [wholeCheckedCut, WInvCut, dec_wc] using And.intro hu'.1 (And.intro hu'.2.1 (And.intro hu'.2.2 hu.2.2.2)), ?_⟩
        change (semWCut P mabi R drainPrefix).erase (List.append (oweW P (some (wc (.unwind L))) σs σt) ev) =
          (semWCut P mabi R drainPrefix).erase (List.append [] (oweW P (some (wc (.unwind L))) σs σt'))
        rw [oweW_unwind P L σs σt, oweW_unwind P L σs σt']
        exact erase_append_silent _ _ he
    · have hlast' : i + 1 = L := by omega
      obtain ⟨σs', evs, hmv, hend⟩ := hlast hlast'
      have hsafe' : SafeFromWCut P mabi R drainPrefix σs' := by
        rcases hmv with hp' | ⟨rfl, -, -⟩
        · exact hu.2.2.2.of_srcPlus (srcPlus_WCut R hp')
        · exact hu.2.2.2
      have hsrc : ∀ k, (upath L k).shape.src i = true := fun k => by
        show decide (i + 1 = L) = true
        simp [hlast']
      have nl : ∀ k, ¬ i + 1 < (upath L k).shape.len := fun k => by
        show ¬ i + 1 < L; omega
      rcases hend with ⟨hx, heq⟩ | ⟨L', hC, heq⟩ | ⟨w, hw, hC, heq⟩
      · refine ⟨upath L none, memU none (List.mem_cons_self ..), ext none, σs', evs, ?_, ?_⟩
        · rw [if_pos (hsrc none)]; exact hmv.imp (srcPlus_WCut R) id
        · rw [if_neg (nl none)]
          refine .inr ⟨hx, ?_⟩
          change (semWCut P mabi R drainPrefix).erase (List.append (oweW P (some (wc (.unwind L))) σs σt) ev) =
            (semWCut P mabi R drainPrefix).erase (List.append evs (preOf P σs'))
          rw [oweW_unwind P L σs σt]; exact heq
      · have hLn := unwind_mem P mabi R Stack hC
        refine ⟨upath L (some (.unwind L')), memU _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_map_of_mem hLn))), ext _, σs', evs, ?_, ?_⟩
        · rw [if_pos (hsrc _)]; exact hmv.imp (srcPlus_WCut R) id
        · rw [if_neg (nl _)]
          refine .inl ⟨show WContractCut P R drainPrefix Stack (wc (.unwind L')) σs' σt' from
            WContractCut.of_base hC hsafe', ?_⟩
          change (semWCut P mabi R drainPrefix).erase (List.append (oweW P (some (wc (.unwind L))) σs σt) ev) =
            (semWCut P mabi R drainPrefix).erase (List.append evs (oweW P (some (wc (.unwind L'))) σs' σt'))
          rw [oweW_unwind P L σs σt, oweW_unwind P L' σs' σt']; exact heq
      · refine ⟨upath L (some w), memU _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_map_of_mem hw))), ext _, σs', evs, ?_, ?_⟩
        · rw [if_pos (hsrc _)]; exact hmv.imp (srcPlus_WCut R) id
        · rw [if_neg (nl _)]
          refine .inl ⟨WContractCut.of_base hC hsafe', ?_⟩
          change (semWCut P mabi R drainPrefix).erase (List.append (oweW P (some (wc (.unwind L))) σs σt) ev) =
            (semWCut P mabi R drainPrefix).erase (List.append evs (oweW P (some (wc w)) σs' σt'))
          rw [oweW_unwind P L σs σt, oweW_mem_resumes P hw σs' σt']
          exact heq.trans (erase_append_nil _).symm
  obtain ⟨g, hg, hq0⟩ := List.mem_flatMap.mp hq0
  obtain ⟨p0, hp0, hq0⟩ := List.mem_flatMap.mp hq0
  obtain ⟨s, hs, hq0⟩ := List.mem_flatMap.mp hq0
  have hg := List.mem_range.mp hg
  have slt := start_lt P hs (len g p0 hp0) (lastNoCall g p0 hp0)
  obtain ⟨ql0, qse0, qel0, qst0, -, qch0⟩ := piece_spec P hq0 slt
  have hn : n = startOf g p0 s := hq0c.symm.trans qst0
  subst hn
  have ow0 : ∀ (x' : Idx) (σs' : State World) (evs : Trace),
      oweW P (CutDepth.cutOf x') σs' σt' = [] →
      (semWCut P mabi R drainPrefix).erase evs = (semWCut P mabi R drainPrefix).erase ev →
      CutDepth.OweStep (S := semWCut P mabi R drainPrefix) (oweW P) (some (startOf g p0 s)) σs σt ev evs x' σs' σt' := by
    intro x' σs' evs h1 h2
    change (semWCut P mabi R drainPrefix).erase (List.append (oweW P (some (startOf g p0 s)) σs σt) ev) =
      (semWCut P mabi R drainPrefix).erase (List.append evs (oweW P (CutDepth.cutOf x') σs' σt'))
    rw [oweW_startOf P g p0 s σs σt, h1]
    exact h2.symm.trans (erase_append_nil _).symm
  have owX : ∀ {owed : Trace} (x' : Idx) (σs' : State World) (evs : Trace),
      oweW P (CutDepth.cutOf x') σs' σt' = owed →
      eraseInternalEvents (ev : Trace) = eraseInternalEvents (List.append evs owed) →
      CutDepth.OweStep (S := semWCut P mabi R drainPrefix) (oweW P) (some (startOf g p0 s)) σs σt ev evs x' σs' σt' := by
    intro owed x' σs' evs h1 h2
    change (semWCut P mabi R drainPrefix).erase (List.append (oweW P (some (startOf g p0 s)) σs σt) ev) =
      (semWCut P mabi R drainPrefix).erase (List.append evs (oweW P (CutDepth.cutOf x') σs' σt'))
    rw [oweW_startOf P g p0 s σs σt, h1]
    exact h2
  obtain ⟨k0, eC, pin, ks, htr, hat, hIf, hks, hno, hsafe⟩ :=
    (whole_invCut_iff P mabi R drainPrefix Stack g p0 s π i σs σt).mp hI
  have p0π : ∀ j < s + i, p0.choice j = splice p0 s π j := by
    intro j hj
    unfold splice
    by_cases h1 : j < s
    · rw [if_pos h1]
    · rw [if_neg h1, ← hq0π (j - s) (by omega), qch0 (j - s) (by omega)]
      congr 1; omega
  have hexf : ∃ p ∈ P.paths g, Extends p p0.shape.startCut (splice p0 s π) (s + i) :=
    ⟨p0, hp0, rfl, by omega, p0π⟩
  obtain ⟨p, hp, ⟨hpc, hpk, hpπ⟩, hplain, hcall, hret, hraise, hrt⟩ :=
    hW g eC pin p0.shape.startCut (splice p0 s π) (s + i) σs σt ev σt' ks k0 hg htr hat hIf hno hks hsafe hexf
      hstep
  have agree : ∀ j < s + i, p.choice j = p0.choice j := fun j hj => (hpπ j hj).trans (p0π j hj).symm
  have kinds : ∀ x ≤ s + i, P.kind g p x = P.kind g p0 x := fun x hx =>
    kindDet g p p0 x hp hp0 hpc (by omega) (by omega) (fun j hj => agree j (by omega))
  have hsp : s ∈ starts P g p := starts_of P hs (fun _ => kinds _ (by omega)) (fun _ => by omega)
  have hst : startOf g p s = startOf g p0 s := startOf_congr hpc (fun j hj => agree j (by omega))
  have p0plain := plain_before P (g := g) (p := p0) (s := s) (k := s + i) (by omega) (by omega)
  have hke : s + i ≤ nextEnd P g p s :=
    le_nextEnd P (by omega) hpk (fun x h1 h2 => (kinds x (by omega)).trans (p0plain x h1 h2))
  have hk := hpk
  have endp := nextEnd_eq_iff P g p (Nat.le_add_right s i) hke hk
  have nextInv : ∀ σs' b eC' pin', b = p.choice (s + i) →
      Inv (P.X g) eC' pin' (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) p0.shape.startCut
        (push (splice p0 s π) (s + i) (p.choice (s + i))) (s + i + 1) σs' (R.T.st σt'.1) →
      Stacked P mabi R Stack eC' ks σs' σt' →
      (¬ R.Cut σt' ∧ (R.T.st σt'.1).frames.length = (R.T.st σt.1).frames.length ∧ ¬ R.U σt'.1) →
      EmptyPos (P.X g) (P.W g) R.Cut p0.shape.startCut
        (push (splice p0 s π) (s + i) (p.choice (s + i))) (s + i + 1) σt' →
      LeftNone (P.X g) p0.shape.startCut (push (splice p0 s π) (s + i) (p.choice (s + i))) (s + i + 1) →
      SafeFromWCut P mabi R drainPrefix σs' →
      (wholeCheckedCut P mabi R drainPrefix Stack).Inv (startOf g p0 s) (push π i b) (i + 1) σs' σt' := by
    intro σs' b eC' pin' hb hI' hks' hnc hat' hno' hsafe'
    have hf : splice p0 s (push π i b) = push (splice p0 s π) (s + i) (p.choice (s + i)) := by
      funext j; rw [splice_push, hb]
    refine (whole_invCut_iff P mabi R drainPrefix Stack g p0 s _ (i + 1) σs' σt').mpr
      ⟨k0, eC', pin', ks, by
        rw [show s + (i + 1) = s + i + 1 by omega]
        exact ⟨.hop htr.1 hstep hnc.1 hnc.2.1, htr.2.1, hnc.2.2⟩,
        ?_, ?_, hks', ?_, hsafe'⟩
    · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hat'
    · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hI'
    · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hno'
  have slp : s < p.shape.len := by omega
  by_cases hkp : P.kind g p (s + i) = .plain
  · obtain ⟨σs', evs, her, hmv, hnx⟩ := hplain hkp
    obtain ⟨q, hq⟩ := piecesAt_nonempty P hne hg p s
    obtain ⟨ql, qse, qel, qst, ⟨qov, qsrc, qplain, -, -, -, -⟩, qch⟩ := piece_spec P hq slp
    have hil : i < q.shape.len := by omega
    have hqi : q.choice i = p.choice (s + i) := by
      by_cases hl : i + 1 = q.shape.len
      · have he : nextEnd P g p s = s + i := by omega
        have := (qplain (by rw [he]; exact hkp)).2.1
        rw [show q.shape.len - 1 = i by omega, he] at this
        exact this
      · exact qch i hl
    refine ⟨q, mem_wpaths_of P hg hp hsp hq, ⟨qst.trans hst, hil, fun j hj => ?_⟩, σs', evs, ?_, ?_⟩
    · rw [qch j (by omega), hpπ (s + j) (by omega)]
      unfold splice
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
    · have sq : q.shape.src i = p.shape.src (s + i) := by
        rw [qsrc i]
        by_cases hl : i + 1 = q.shape.len
        · rw [if_pos hl, (qplain (by rw [show nextEnd P g p s = s + i by omega]; exact hkp)).1]; rfl
        · rw [if_neg hl]
      rw [sq]
      by_cases hb : p.shape.src (s + i) = true
      · rw [if_pos hb] at hmv ⊢; exact Or.inl hmv
      · rw [if_neg hb] at hmv ⊢; exact hmv
    · have hsafe' : SafeFromWCut P mabi R drainPrefix σs' := by
        by_cases hb : p.shape.src (s + i) = true
        · rw [if_pos hb] at hmv; exact hsafe.of_srcPlus hmv
        · rw [if_neg hb] at hmv; rw [hmv.1]; exact hsafe
      by_cases hlt : i + 1 < q.shape.len
      · rw [if_pos hlt]
        have hk1 : s + i + 1 < p.shape.len := by omega
        rw [if_pos hk1] at hnx
        obtain ⟨hnc, hat', hno', eC', pin', hI', hks'⟩ := hnx
        exact ⟨nextInv σs' _ eC' pin' hqi hI' hks' hnc hat' hno' hsafe', ow0 _ σs' evs (oweW_startOf P _ _ _ _ _) her⟩
      · rw [if_neg hlt]
        have he : nextEnd P g p s = s + i := by omega
        have hlast : s + i = p.shape.len - 1 := (endp.2 hkp).mp he
        rw [if_neg (by omega)] at hnx
        obtain ⟨hcut, eC', pin', hC, hks'⟩ := hnx
        left
        rw [(qplain (by rw [he]; exact hkp)).2.2]
        refine ⟨?_, ow0 _ σs' evs (oweW_cut P _ _ _ _) her⟩
        show WContractCut P R drainPrefix Stack (wc (.cut g p.shape.endCut)) σs' σt'
        simp only [WContractCut, dec_wc]
        exact ⟨hg, hcut, eC', pin', ks, hC, hks', hsafe'⟩
  · have he : nextEnd P g p s = s + i := endp.1 hkp
    have ext : ∀ (stop last : Nat) (ov : Option Bool),
        Extends (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last ov) (startOf g p0 s) π i :=
      fun stop last ov => ⟨hst, by rw [sub_len]; omega, fun j hj => by
        rw [sub_choice _ _ _ _ _ _ (by omega), hpπ (s + j) (by omega)]
        unfold splice
        rw [if_neg (by omega), Nat.add_sub_cancel_left]⟩
    have move : ∀ (stop last : Nat) (σs' : State World) evs,
        ((semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∨
          (σs' = σs ∧ evs = [] ∧ wdepthT R σt' < wdepthT R σt)) →
        (if (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last (some true)).shape.src i then
          (semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∨
            (σs' = σs ∧ evs = [] ∧ wdepthT R σt' < wdepthT R σt)
         else σs' = σs ∧ evs = [] ∧ wdepthT R σt' ≤ wdepthT R σt) := by
      intro stop last σs' evs h
      have hsrc : (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last (some true)).shape.src i = true := by
        rw [sub_src]; simp [show i + 1 = nextEnd P g p s + 1 - s by omega]
      rw [if_pos hsrc]; exact h
    have notnext : ∀ (stop last : Nat) (ov : Option Bool),
        ¬ i + 1 < (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last ov).shape.len := by
      intro stop last ov; rw [sub_len]; omega
    have moveB : ∀ (stop last : Nat) (b : Bool) (σs' : State World) evs,
        ((b = true ∧ (semWCut P mabi R drainPrefix).SrcPlus σs evs σs') ∨
          (b = false ∧ σs' = σs ∧ evs = [] ∧ wdepthT R σt' ≤ wdepthT R σt)) →
        (if (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last (some b)).shape.src i then
          (semWCut P mabi R drainPrefix).SrcPlus σs evs σs' ∨
            (σs' = σs ∧ evs = [] ∧ wdepthT R σt' < wdepthT R σt)
         else σs' = σs ∧ evs = [] ∧ wdepthT R σt' ≤ wdepthT R σt) := by
      intro stop last b σs' evs h
      have hs : (sub p s (nextEnd P g p s + 1 - s) (startOf g p s) stop last (some b)).shape.src i = b := by
        rw [sub_src]; simp [show i + 1 = nextEnd P g p s + 1 - s by omega]
      rw [hs]
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [if_pos rfl]; exact .inl h
      · rw [if_neg (by decide)]; exact h
    cases hkk : P.kind g p (s + i) with
    | plain => exact absurd hkk hkp
    | call =>
      obtain ⟨h, σs', evs, hh, her, hplus, hC⟩ := hcall (.inl hkk)
      have hk' : P.kind g p (nextEnd P g p s) = .call ∨ P.kind g p (nextEnd P g p s) = .tail :=
        .inl (by rw [he]; exact hkk)
      refine ⟨_, mem_wpaths_of P hg hp hsp (mem_piecesAt_call P hk' hh), ext _ _ _, σs', evs,
        move _ _ _ _ (.inl hplus), ?_⟩
      rw [if_neg (notnext _ _ _)]
      exact .inl ⟨hC, ow0 _ σs' evs (by simp [CutDepth.cutOf, sub, oweW, dec_wc]) her⟩
    | tail =>
      obtain ⟨h, σs', evs, hh, her, hplus, hC⟩ := hcall (.inr hkk)
      have hk' : P.kind g p (nextEnd P g p s) = .call ∨ P.kind g p (nextEnd P g p s) = .tail :=
        .inr (by rw [he]; exact hkk)
      refine ⟨_, mem_wpaths_of P hg hp hsp (mem_piecesAt_call P hk' hh), ext _ _ _, σs', evs,
        move _ _ _ _ (.inl hplus), ?_⟩
      rw [if_neg (notnext _ _ _)]
      exact .inl ⟨hC, ow0 _ σs' evs (by simp [CutDepth.cutOf, sub, oweW, dec_wc]) her⟩
    | ret =>
      obtain ⟨σs', evs, hmv, hx⟩ := hret hkk
      have hk' : P.kind g p (nextEnd P g p s) = .ret := by rw [he]; exact hkk
      rcases hx with ⟨hx, heq⟩ | ⟨L, hC, heq⟩ | ⟨w, hw, hC, heq⟩
      · refine ⟨_, mem_wpaths_of P hg hp hsp (mem_piecesAt_ret P hk' (k := none) (List.mem_cons_self ..)),
          ext _ _ _, σs', evs, move _ _ _ _ hmv, ?_⟩
        rw [if_neg (notnext _ _ _)]
        exact .inr ⟨hx, owX .exit σs' evs rfl heq⟩
      · refine ⟨_, mem_wpaths_of P hg hp hsp
          (mem_piecesAt_ret P hk' (k := some (.unwind L)) (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_map_of_mem (unwind_memCut P mabi R drainPrefix Stack hC))))),
          ext _ _ _, σs', evs, move _ _ _ _ hmv, ?_⟩
        rw [if_neg (notnext _ _ _)]
        exact .inl ⟨by simpa [sub] using hC, owX _ σs' evs (by simp [CutDepth.cutOf, sub, oweW, dec_wc]) heq⟩
      · refine ⟨_, mem_wpaths_of P hg hp hsp
          (mem_piecesAt_ret P hk' (k := some w)
            (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hw)))),
          ext _ _ _, σs', evs, move _ _ _ _ hmv, ?_⟩
        rw [if_neg (notnext _ _ _)]
        have h1 : oweW P (some (wc w)) σs' σt' = [] := oweW_mem_resumes P hw σs' σt'
        exact .inl ⟨hC, ow0 _ σs' evs (by simpa [CutDepth.cutOf, sub] using h1) heq⟩
    | raise =>
      obtain ⟨b, σs', evs, hmv, heq, L, hC⟩ := hraise hkk
      have hL := unwind_memCut P mabi R drainPrefix Stack hC
      have hk' : P.kind g p (nextEnd P g p s) = .raise := by rw [he]; exact hkk
      refine ⟨_, mem_wpaths_of P hg hp hsp (mem_piecesAt_raise P b hk' hL), ext _ _ _, σs', evs,
        moveB _ _ _ _ _ hmv, ?_⟩
      rw [if_neg (notnext _ _ _)]
      exact .inl ⟨by simpa [sub] using hC, owX _ σs' evs (oweW_unwind P L σs' σt') heq⟩
    | rtcall =>
      have hk' : P.kind g p (nextEnd P g p s) = .rtcall := by rw [he]; exact hkk
      have hpieces : piecesAt P g p s =
          sub p s (nextEnd P g p s + 1 - s) (startOf g p s)
            (wc (.resume g p.shape.startCut (chOf p (nextEnd P g p s + 1))))
            (landCode (.resume g p.shape.startCut (chOf p (nextEnd P g p s + 1))) true)
            (some true) ::
          ((P.ulens.flatMap fun L => [true, false].map fun b =>
            sub p s (nextEnd P g p s + 1 - s) (startOf g p s) (wc (.unwind L)) (landCode (.unwind L) b) (some b)) ++
          ([true, false].map (fun b => sub p s (nextEnd P g p s + 1 - s) (startOf g p s)
            (wc (.left g p.shape.startCut (chOf p (nextEnd P g p s + 1)) b))
            (landCode (.left g p.shape.startCut (chOf p (nextEnd P g p s + 1)) b) b) (some b)) ++
          (List.range P.nfun).map fun h => sub p s (nextEnd P g p s + 1 - s) (startOf g p s)
            (wc (.cut h (P.entry h))) (landCode (.cut h (P.entry h)) true) (some true))) := by
        unfold piecesAt; dsimp only; rw [hk']
      have hc : p.shape.startCut = p0.shape.startCut := hpc
      rcases hrt hkk with ⟨σs', evs, her, hplus, hC⟩ | ⟨b, σs', evs, hmv, heq, L, hC⟩ |
        ⟨b, σs', evs, hmv, heq, hC⟩ | ⟨h, σs', evs, hh, her, hplus, hC⟩
      · refine ⟨_, mem_wpaths_of P hg hp hsp (by rw [hpieces]; exact List.mem_cons_self ..),
          ext _ _ _, σs', evs, move _ _ _ _ (.inl hplus), ?_⟩
        rw [if_neg (notnext _ _ _)]
        refine .inl ⟨?_, ow0 _ σs' evs (by simp [CutDepth.cutOf, sub, oweW, dec_wc]) her⟩
        simpa [sub, he, hc] using hC
      · have hL := unwind_memCut P mabi R drainPrefix Stack hC
        refine ⟨_, mem_wpaths_of P hg hp hsp
            (by rw [hpieces]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨L, hL, List.mem_map.mpr ⟨b, by cases b <;> simp, rfl⟩⟩))),
          ext _ _ _, σs', evs, moveB _ _ _ _ _ hmv, ?_⟩
        rw [if_neg (notnext _ _ _)]
        exact .inl ⟨by simpa [sub] using hC, owX _ σs' evs (oweW_unwind P L σs' σt') heq⟩
      · refine ⟨_, mem_wpaths_of P hg hp hsp
            (by rw [hpieces]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
              (List.mem_map.mpr ⟨b, by cases b <;> simp, rfl⟩)))),
          ext _ _ _, σs', evs, moveB _ _ _ _ _ hmv, ?_⟩
        rw [if_neg (notnext _ _ _)]
        exact .inl ⟨by simpa [sub, he, hc] using hC, owX _ σs' evs (oweW_left P _ _ _ _ _ _) heq⟩
      · refine ⟨_, mem_wpaths_of P hg hp hsp
            (by rw [hpieces]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
              (List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩)))),
          ext _ _ _, σs', evs, move _ _ _ _ (.inl hplus), ?_⟩
        rw [if_neg (notnext _ _ _)]
        exact .inl ⟨by simpa [sub] using hC, ow0 _ σs' evs (by simp [CutDepth.cutOf, sub, oweW, dec_wc]) her⟩

/-! ## `EndsObWCut`, `RealizeObWCut`, and `WholeObligationsCut` -/

def EndsAtRunningWCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) : Prop :=
  ∀ x σs k output final, RelI (wholeCheckedCut P mabi R drainPrefix Stack) x σs k → x ≠ .exit →
    MachEv.Ends P.arch mabi P.prog P.tbl (R.T.st k.1) output final →
    ∃ k' before σs' last, RelSeg (semWCut P mabi R drainPrefix).srcStep σs k' before σs' ∧
      EndsUpTo (stepEnds (low P.runtime P.code)) σs' last final ∧
      eraseInternalEvents (before ++ last) =
        eraseInternalEvents (oweW P (CutDepth.cutOf x) σs k ++ output)

def EndsObWCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (C : Checked (semWCut P mabi R drainPrefix)) : Prop :=
  ∀ x σs k output final, RelI C x σs k →
    MachEv.Ends P.arch mabi P.prog P.tbl (R.T.st k.1) output final →
    ∃ k' before σs' last, RelSeg (semWCut P mabi R drainPrefix).srcStep σs k' before σs' ∧
      EndsUpTo (stepEnds (low P.runtime P.code)) σs' last final ∧
      eraseInternalEvents (before ++ last) = eraseInternalEvents (oweW P (CutDepth.cutOf x) σs k ++ output)

def RealizeObWCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (C : Checked (semWCut P mabi R drainPrefix)) : Prop :=
  ∀ x σs k, RelI C x σs k → oweW P (CutDepth.cutOf x) σs k ≠ [] →
    Realized (semWCut P mabi R drainPrefix).srcStep (EndsUpTo (stepEnds (low P.runtime P.code))) σs
      (oweW P (CutDepth.cutOf x) σs k)

private theorem relSeg_WCut_of_base {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop} :
    ∀ {k : Nat} {s s' : State World} {tr : Trace},
      RelSeg (stepEdge (low P.runtime P.code)) s k tr s' →
      RelSeg (semWCut P mabi R drainPrefix).srcStep s k tr s'
  | _, _, _, _, .nil s => .nil s
  | _, _, _, _, .cons h1 h2 => .cons (.inl h1) (relSeg_WCut_of_base R h2)

theorem endsOb_wholeCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (h : EndsAtRunningWCut P mabi R drainPrefix Stack) :
    EndsObWCut P mabi R drainPrefix (wholeCheckedCut P mabi R drainPrefix Stack) := by
  intro x σs k output final hx he
  by_cases hxe : x = .exit
  · subst hxe
    obtain ⟨k', before, σs', last, seg, eu, eq⟩ := hx.2.2 output final he
    exact ⟨k', before, σs', last, relSeg_WCut_of_base R seg, eu, eq⟩
  · exact h x σs k output final hx hxe he

theorem realizeOb_wholeCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop) :
    RealizeObWCut P mabi R drainPrefix (wholeCheckedCut P mabi R drainPrefix Stack) := by
  intro x σs k _ hne
  have liftR : ∀ {w : Trace},
      Realized (stepEdge (low P.runtime P.code)) (EndsUpTo (stepEnds (low P.runtime P.code))) σs w →
      Realized (semWCut P mabi R drainPrefix).srcStep (EndsUpTo (stepEnds (low P.runtime P.code))) σs w := by
    intro w hr
    rcases hr with ⟨k', tr, s', seg, hpref | ⟨last, final, eu, hpref⟩⟩
    · exact ⟨k', tr, s', relSeg_WCut_of_base R seg, .inl hpref⟩
    · exact ⟨k', tr, s', relSeg_WCut_of_base R seg, .inr ⟨last, final, eu, hpref⟩⟩
  rcases oweW_cases P (CutDepth.cutOf x) σs k with h | h | h
  · exact absurd h hne
  · rw [h] at hne ⊢
    exact liftR (realized_preOf P σs hne)
  · rw [h] at hne ⊢
    exact liftR (realized_oweL P σs hne)

structure WholeObligationsCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (C : Checked (semWCut P mabi R drainPrefix)) : Prop where
  obl : CutDepth.ObligationsD C (wdepthT R) (oweW P)
  ends : EndsObWCut P mabi R drainPrefix C
  realize : RealizeObWCut P mabi R drainPrefix C
  lowFirst : ∀ {x : Idx} {σs : State World} {σt σt' : Nat × Nat} {ev : Trace},
    RelI C x σs σt →
    oweW P (CutDepth.cutOf x) σs σt ≠ [] →
    (semWCut P mabi R drainPrefix).tgtStep σt ev σt' →
    ∃ x' σs' evs,
      eraseInternalEvents (oweW P (CutDepth.cutOf x) σs σt ++ ev) =
        eraseInternalEvents (evs ++ oweW P (CutDepth.cutOf x') σs' σt') ∧
      RelI C x' σs' σt' ∧
      ((∃ (s1 : State World) (e es : Trace), CutCompose.low P.runtime P.code σs = .next e s1 ∧
          (semWCut P mabi R drainPrefix).SrcSteps s1 es σs' ∧ evs = List.append e es) ∨
        (σs' = σs ∧ evs = [] ∧
          CutDepth.LexLt (wdepthT R σt', C.μ x') (wdepthT R σt, C.μ x)))

/-- A `semWCut.SrcPlus` step whose very first step is a `CutCompose.low` step (`.inl`),
never a silent `SyncStep` (`.inr`). -/
def LowFirstPlus (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (σs : State World) (evs : Trace) (σs' : State World) : Prop :=
  ∃ (s1 : State World) (e es : Trace), CutCompose.low P.runtime P.code σs = .next e s1 ∧
    (semWCut P mabi R drainPrefix).SrcSteps s1 es σs' ∧ evs = List.append e es

/-- Every `srcPlus_WCut` step (lifted from `semW`) is a `LowFirstPlus` step. -/
theorem lowFirstPlus_of_base {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi)
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {σs σs' : State World} {evs : Trace}
    (h : (semW P mabi R).SrcPlus σs evs σs') :
    LowFirstPlus P mabi R drainPrefix σs evs σs' := by
  obtain ⟨s1, e, es, h1, h2, rfl⟩ := h
  exact ⟨s1, e, es, h1, srcSteps_WCut R h2, rfl⟩

/-- **Single-step `lowFirst` invariant for `wholeCheckedCut`**:
at any state with nonempty `oweW` (so `x` is `.unwind` or `.left`, never `.cut`/`.resume`),
a target step either emits a `LowFirstPlus` (first step is `CutCompose.low`, **never** a silent
`SyncStep`), or stutters with `σs' = σs`, `evs = []`, and strictly decreasing `LexLt` rank. -/
theorem lowFirstOb_wholeCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (hL : StepL P mabi R Stack) (hU : UnwStep P mabi R Stack)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (kindDet : ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j < i, p.choice j = q.choice j) → P.kind g p i = P.kind g q i)
    (det : ∀ g p q i, g < P.nfun → p ∈ P.paths g → q ∈ P.paths g →
      p.shape.startCut = q.shape.startCut → i < p.shape.len → i < q.shape.len →
      (∀ j ≤ i, p.choice j = q.choice j) →
      p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
        (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut))
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (hstart : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k →
      CutStart P g eC pin c σs (R.T.st k.1) →
      ∀ π, Inv (P.X g) eC pin (P.cm g k.1) (P.ma g k.1) (P.pw g k.1) (P.W g) c π 0 σs (R.T.st k.1))
    (hleave : ∀ g eC pin c σs σt, g < P.nfun → CutStart P g eC pin c σs σt →
      ∃ p ∈ P.paths g, p.shape.startCut = c)
    {x : Idx} {σs : State World} {σt σt' : Nat × Nat} {ev : Trace}
    (hx : RelI (wholeCheckedCut P mabi R drainPrefix Stack) x σs σt)
    (howe : oweW P (CutDepth.cutOf x) σs σt ≠ [])
    (hstep : (semWCut P mabi R drainPrefix).tgtStep σt ev σt') :
    ∃ x' σs' evs,
      eraseInternalEvents (oweW P (CutDepth.cutOf x) σs σt ++ ev) =
        eraseInternalEvents (evs ++ oweW P (CutDepth.cutOf x') σs' σt') ∧
      RelI (wholeCheckedCut P mabi R drainPrefix Stack) x' σs' σt' ∧
      (LowFirstPlus P mabi R drainPrefix σs evs σs' ∨
        (σs' = σs ∧ evs = [] ∧
          CutDepth.LexLt (wdepthT R σt', (wholeCheckedCut P mabi R drainPrefix Stack).μ x')
            (wdepthT R σt, (wholeCheckedCut P mabi R drainPrefix Stack).μ x))) := by
  have stepInPath : ∀ n π i,
      (wholeCheckedCut P mabi R drainPrefix Stack).Inv n π i σs σt →
      (∃ q ∈ (wholeCheckedCut P mabi R drainPrefix Stack).paths, Extends q n π i) →
      oweW P (some n) σs σt ≠ [] →
      ∃ x' σs' evs,
        eraseInternalEvents (oweW P (some n) σs σt ++ ev) =
          eraseInternalEvents (evs ++ oweW P (CutDepth.cutOf x') σs' σt') ∧
        RelI (wholeCheckedCut P mabi R drainPrefix Stack) x' σs' σt' ∧
        (LowFirstPlus P mabi R drainPrefix σs evs σs' ∨
          (σs' = σs ∧ evs = [] ∧
            CutDepth.LexLt (wdepthT R σt', (wholeCheckedCut P mabi R drainPrefix Stack).μ x')
              (wdepthT R σt, (wholeCheckedCut P mabi R drainPrefix Stack).μ (.inPath n π i)))) := by
    intro n π i hI hex hno
    obtain ⟨q0, hq0, hq0c, hq0i, hq0π⟩ := hex
    rcases List.mem_append.mp hq0 with hq0 | hq0
    · obtain ⟨g, hg, hq0⟩ := List.mem_flatMap.mp hq0
      obtain ⟨p0, hp0, hq0⟩ := List.mem_flatMap.mp hq0
      obtain ⟨s, hs, hq0⟩ := List.mem_flatMap.mp hq0
      obtain ⟨ql0, qse0, qel0, qst0, -, qch0⟩ := piece_spec P hq0
        (start_lt P hs (len g p0 hp0) (lastNoCall g p0 hp0))
      have hn : n = startOf g p0 s := hq0c.symm.trans qst0
      subst hn
      exact absurd (oweW_startOf P g p0 s σs σt) hno
    · rcases List.mem_append.mp hq0 with hq0 | hq0
      · obtain ⟨L, hL', hq0⟩ := List.mem_flatMap.mp hq0
        obtain ⟨k0, -, rfl⟩ := List.mem_map.mp hq0
        have hn : n = wc (.unwind L) := hq0c.symm
        subst hn
        have hu : P.unw L i σs (R.T.st σt.1) ∧ R.UnwPos L i σt.1 ∧ UnwStacked P mabi R Stack σs σt.1 ∧
            SafeFromWCut P mabi R drainPrefix σs := by
          simpa [wholeCheckedCut, WInvCut, dec_wc] using hI
        have hil : i < L := hq0i
        have hπ0 : ∀ j < i, π j = 0 := fun j hj => by
          have := hq0π j hj
          have hc : (upath L k0).choice j = (if j + 1 = L then contCode k0 else 0) := rfl
          rw [hc, if_neg (by omega)] at this
          exact this.symm
        obtain ⟨hmid, hlast⟩ := hU L i σs σt ev σt' hL' hil hu.1 hu.2.1 hu.2.2.1 hstep
        have ext : ∀ k, Extends (upath L k) (wc (.unwind L)) π i := fun k =>
          ⟨rfl, hil, fun j hj => by
            show (if j + 1 = L then contCode k else 0) = π j
            rw [if_neg (by omega), hπ0 j hj]⟩
        have memU : ∀ k, k ∈ conts P → upath L k ∈ (wholeCheckedCut P mabi R drainPrefix Stack).paths := fun k hk =>
          List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨L, hL', List.mem_map_of_mem hk⟩))
        by_cases hlt : i + 1 < L
        · obtain ⟨he, hu', hd⟩ := hmid hlt
          refine ⟨.inPath (wc (.unwind L)) (push π i (upath L none |>.choice i)) (i + 1), σs, [], ?_, ?_, ?_⟩
          · change (semWCut P mabi R drainPrefix).erase (List.append (oweW P (some (wc (.unwind L))) σs σt) ev) =
              (semWCut P mabi R drainPrefix).erase (List.append [] (oweW P (some (wc (.unwind L))) σs σt'))
            rw [oweW_unwind P L σs σt, oweW_unwind P L σs σt']
            exact erase_append_silent _ _ he
          · refine ⟨by simpa [wholeCheckedCut, WInvCut, dec_wc] using And.intro hu'.1 (And.intro hu'.2.1 (And.intro hu'.2.2 hu.2.2.2)),
              upath L none, memU none (List.mem_cons_self ..), rfl, hlt, ?_⟩
            intro j hj
            by_cases hj' : j = i
            · subst hj'; simp [push]
            · simp [push, hj']; exact (ext none).2.2 j (by omega)
          · refine .inr ⟨rfl, rfl, ?_⟩
            unfold CutDepth.LexLt
            rw [Prod.lex_def]
            have hdet := determinedOb_wholeCut P mabi R drainPrefix Stack len lastNoCall kindDet det
            have hdec : (wholeCheckedCut P mabi R drainPrefix Stack).μ
                (.inPath (wc (.unwind L)) (push π i ((upath L none).choice i)) (i + 1)) <
                (wholeCheckedCut P mabi R drainPrefix Stack).μ (.inPath (wc (.unwind L)) π i) := by
              have hs : (upath L none).shape.src i = false := by
                show decide (i + 1 = L) = false; simp; omega
              let C := wholeCheckedCut P mabi R drainPrefix Stack
              show rkMax C.M C.cutRank C.shapes (extOf C (wc (.unwind L)) (push π i ((upath L none).choice i)) (i + 1)) (i + 1) <
                rkMax C.M C.cutRank C.shapes (extOf C (wc (.unwind L)) π i) i
              apply rkMax_step
              · intro s _ he'
                obtain ⟨q, hq, rfl, hqe⟩ := extOf_spec he'
                obtain ⟨hqprev, hqb⟩ := hqe.prev
                obtain ⟨hsrc', _, _⟩ := hdet (wc (.unwind L)) π i ((upath L none).choice i) (upath L none) q
                  (memU none (List.mem_cons_self ..)) hq (ext none) hqprev rfl hqb
                exact ⟨extOf_true hq hqprev, by rw [← hsrc']; exact hs, hqe.2.1⟩
              · exact ⟨(upath L none).shape, mem_shapes (memU none (List.mem_cons_self ..)),
                  extOf_true (memU none (List.mem_cons_self ..)) ((ext none).next hlt)⟩
            exact (Nat.lt_or_eq_of_le hd).elim Or.inl fun heq => Or.inr ⟨heq, hdec⟩
        · have hlast' : i + 1 = L := by omega
          obtain ⟨σs', evs, hmv, hend⟩ := hlast hlast'
          have hsafe' : SafeFromWCut P mabi R drainPrefix σs' := by
            rcases hmv with hp' | ⟨rfl, -, -⟩
            · exact hu.2.2.2.of_srcPlus (srcPlus_WCut R hp')
            · exact hu.2.2.2
          have hmv' : LowFirstPlus P mabi R drainPrefix σs evs σs' ∨
              (σs' = σs ∧ evs = [] ∧ wdepthT R σt' < wdepthT R σt) :=
            hmv.imp (lowFirstPlus_of_base R) id
          have lex_of_lt : ∀ x', wdepthT R σt' < wdepthT R σt →
              CutDepth.LexLt (wdepthT R σt', (wholeCheckedCut P mabi R drainPrefix Stack).μ x')
                (wdepthT R σt, (wholeCheckedCut P mabi R drainPrefix Stack).μ (.inPath (wc (.unwind L)) π i)) :=
            fun x' h => by unfold CutDepth.LexLt; rw [Prod.lex_def]; exact Or.inl h
          rcases hend with ⟨hx', heq⟩ | ⟨L', hC, heq⟩ | ⟨w, hw, hC, heq⟩
          · refine ⟨.exit, σs', evs, ?_, hx', hmv'.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, lex_of_lt _ h3⟩⟩
            rw [oweW_unwind P L σs σt]; exact heq
          · refine ⟨.atCut (wc (.unwind L')), σs', evs, ?_, WContractCut.of_base hC hsafe',
              hmv'.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, lex_of_lt _ h3⟩⟩
            dsimp only [CutDepth.cutOf]
            rw [oweW_unwind P L σs σt, oweW_unwind P L' σs' σt']; exact heq
          · refine ⟨.atCut (wc w), σs', evs, ?_, WContractCut.of_base hC hsafe',
              hmv'.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, lex_of_lt _ h3⟩⟩
            dsimp only [CutDepth.cutOf]
            rw [oweW_unwind P L σs σt, oweW_mem_resumes P hw σs' σt']
            exact heq.trans (erase_append_nil _).symm
      · obtain ⟨g, hg, p0, hp0, s, hs, hs0, hkr, b, k1, -, rfl⟩ := mem_leftPaths.mp hq0
        have hn : n = wc (.left g p0.shape.startCut (chOf p0 s) b) := hq0c.symm
        subst hn
        have slt := start_lt P hs (len g p0 hp0) (lastNoCall g p0 hp0)
        have hse : s ≤ nextEnd P g p0 s ∧ nextEnd P g p0 s < p0.shape.len := by
          rcases nextEnd_cases P g p0 (s := s) (by omega) with ⟨a, b, -⟩ | h <;> omega
        have hi' : i < nextEnd P g p0 s + 1 - s := hq0i
        obtain ⟨k0, eC, pin, ks, htr, hat, hIf, hks, hla, hsafe⟩ :=
          (left_invCut_iff P mabi R drainPrefix Stack g p0 s b π i σs σt).mp hI
        have cl : ∀ (p : CPath) k j, j + 1 ≠ nextEnd P g p s + 1 - s → (lpath P g p s b k).choice j = p.choice (s + j) :=
          fun p k j hj => if_neg hj
        have p0π : ∀ j < s + i, p0.choice j = splice p0 s π j := by
          intro j hj; unfold splice
          by_cases h1 : j < s
          · rw [if_pos h1]
          · rw [if_neg h1, ← hq0π (j - s) (by omega), cl p0 _ (j - s) (by omega)]; congr 1; omega
        obtain ⟨p, hp, ⟨hpc, hpk, hpπ⟩, hpr, hplain, hret⟩ :=
          hL g eC pin p0.shape.startCut (splice p0 s π) (s + i) σs σt ev σt' ks k0 hg htr hat hIf hla hks
            ⟨p0, hp0, rfl, by omega, p0π⟩ hstep
        have agree : ∀ j < s + i, p.choice j = p0.choice j := fun j hj => (hpπ j hj).trans (p0π j hj).symm
        have kinds : ∀ x ≤ s + i, P.kind g p x = P.kind g p0 x := fun x hx =>
          kindDet g p p0 x hp hp0 hpc (by omega) (by omega) (fun j hj => agree j (by omega))
        have hsp : s ∈ starts P g p := starts_of P hs (fun _ => kinds _ (by omega)) (fun _ => by omega)
        have hch : chOf p s = chOf p0 s := chOf_congr fun j hj => agree j (by omega)
        have p0plain := plain_before P (g := g) (p := p0) (s := s) (k := s + i) (by omega) (by omega)
        have pplain : ∀ x, s ≤ x → x < s + i → P.kind g p x = .plain :=
          fun x h1 h2 => (kinds x (by omega)).trans (p0plain x h1 h2)
        have hke : s + i ≤ nextEnd P g p s := le_nextEnd P (by omega) hpk pplain
        have hkr' : P.kind g p (nextEnd P g p s) = .ret := by
          rw [nextEnd_shift P (Nat.le_add_right s i) hpk pplain]; exact hpr
        have memL : ∀ k ∈ lconts P, lpath P g p s b k ∈ (wholeCheckedCut P mabi R drainPrefix Stack).paths := fun k hk =>
          List.mem_append_right _ (List.mem_append_right _
            (mem_leftPaths.mpr ⟨g, hg, p, hp, s, hsp, hs0, hkr', b, k, hk, rfl⟩))
        have ext : ∀ k, Extends (lpath P g p s b k) (wc (.left g p0.shape.startCut (chOf p0 s) b)) π i := fun k =>
          ⟨by show wc (.left g p.shape.startCut (chOf p s) b) = _; rw [hpc, hch],
            by show i < nextEnd P g p s + 1 - s; omega, fun j hj => by
              rw [cl p k j (by omega), hpπ (s + j) (by omega)]
              unfold splice; rw [if_neg (by omega), Nat.add_sub_cancel_left]⟩
        by_cases hkp : P.kind g p (s + i) = .plain
        · obtain ⟨her, hd, hnc, hat', hla', eC', pin', hI', hks'⟩ := hplain hkp
          have hne' : nextEnd P g p s ≠ s + i := fun h => by rw [h, hkp] at hkr'; cases hkr'
          have hlt : i + 1 < (lpath P g p s b none).shape.len := by show i + 1 < nextEnd P g p s + 1 - s; omega
          refine ⟨.inPath (wc (.left g p0.shape.startCut (chOf p0 s) b)) (push π i (p.choice (s + i))) (i + 1),
            σs, [], ?_, ?_, ?_⟩
          · simp only [CutDepth.cutOf, oweW, dec_wc]
            exact erase_append_silent _ _ her
          · have hf : splice p0 s (push π i (p.choice (s + i))) = push (splice p0 s π) (s + i) (p.choice (s + i)) := by
              funext j; rw [splice_push]
            refine ⟨(left_invCut_iff P mabi R drainPrefix Stack g p0 s b _ (i + 1) σs σt').mpr
              ⟨k0, eC', pin', ks, ?_, ?_, ?_, hks', ?_, hsafe⟩,
              lpath P g p s b none, memL none (none_mem_lconts P),
              (ext none).1, hlt, ?_⟩
            · rw [show s + (i + 1) = s + i + 1 by omega]
              exact ⟨.hop htr.1 hstep hnc.1 hnc.2.1, htr.2.1, hnc.2.2⟩
            · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hat'
            · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hI'
            · rw [hf, show s + (i + 1) = s + i + 1 by omega]; exact hla'
            · intro j hj
              by_cases hj' : j = i
              · subst hj'; simp [push, cl p none j (by omega)]
              · simp [push, hj']; exact (ext none).2.2 j (by omega)
          · refine .inr ⟨rfl, rfl, ?_⟩
            unfold CutDepth.LexLt
            rw [Prod.lex_def]
            have hs' : (lpath P g p s b none).shape.src i = false :=
              decide_eq_false (by show ¬ i + 1 = nextEnd P g p s + 1 - s; omega)
            have hdet := determinedOb_wholeCut P mabi R drainPrefix Stack len lastNoCall kindDet det
            have hdec : (wholeCheckedCut P mabi R drainPrefix Stack).μ
                (.inPath (wc (.left g p0.shape.startCut (chOf p0 s) b)) (push π i (p.choice (s + i))) (i + 1)) <
                (wholeCheckedCut P mabi R drainPrefix Stack).μ
                  (.inPath (wc (.left g p0.shape.startCut (chOf p0 s) b)) π i) := by
              have hcl : (lpath P g p s b none).choice i = p.choice (s + i) := cl p none i (by omega)
              rw [← hcl]
              let C := wholeCheckedCut P mabi R drainPrefix Stack
              show rkMax C.M C.cutRank C.shapes
                  (extOf C (wc (.left g p0.shape.startCut (chOf p0 s) b))
                    (push π i ((lpath P g p s b none).choice i)) (i + 1)) (i + 1) <
                rkMax C.M C.cutRank C.shapes
                  (extOf C (wc (.left g p0.shape.startCut (chOf p0 s) b)) π i) i
              apply rkMax_step
              · intro s0 _ he'
                obtain ⟨q, hq, rfl, hqe⟩ := extOf_spec he'
                obtain ⟨hqprev, hqb⟩ := hqe.prev
                obtain ⟨hsrc', _, _⟩ := hdet (wc (.left g p0.shape.startCut (chOf p0 s) b)) π i
                  ((lpath P g p s b none).choice i) (lpath P g p s b none) q
                  (memL none (none_mem_lconts P)) hq (ext none) hqprev rfl hqb
                exact ⟨extOf_true hq hqprev, by rw [← hsrc']; exact hs', hqe.2.1⟩
              · exact ⟨(lpath P g p s b none).shape, mem_shapes (memL none (none_mem_lconts P)),
                  extOf_true (memL none (none_mem_lconts P)) ((ext none).next hlt)⟩
            exact (Nat.lt_or_eq_of_le hd).elim Or.inl fun heq => Or.inr ⟨heq, hdec⟩
        · have he : nextEnd P g p s = s + i := (nextEnd_eq_iff P g p (Nat.le_add_right s i) hke hpk).1 hkp
          obtain ⟨σs', evs, hmv, hend⟩ := hret (he ▸ hkr')
          have hsafe' : SafeFromWCut P mabi R drainPrefix σs' := by
            rcases hmv with hp' | ⟨rfl, -, -⟩
            · exact hsafe.of_srcPlus (srcPlus_WCut R hp')
            · exact hsafe
          have hmv' : LowFirstPlus P mabi R drainPrefix σs evs σs' ∨
              (σs' = σs ∧ evs = [] ∧ wdepthT R σt' < wdepthT R σt) :=
            hmv.imp (lowFirstPlus_of_base R) id
          have lex_of_lt : ∀ x', wdepthT R σt' < wdepthT R σt →
              CutDepth.LexLt (wdepthT R σt', (wholeCheckedCut P mabi R drainPrefix Stack).μ x')
                (wdepthT R σt, (wholeCheckedCut P mabi R drainPrefix Stack).μ
                  (.inPath (wc (.left g p0.shape.startCut (chOf p0 s) b)) π i)) :=
            fun x' h => by unfold CutDepth.LexLt; rw [Prod.lex_def]; exact Or.inl h
          rcases hend with ⟨hx', heq⟩ | ⟨w, hw, hC, heq⟩
          · refine ⟨.exit, σs', evs, ?_, hx', hmv'.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, lex_of_lt _ h3⟩⟩
            simp only [CutDepth.cutOf, oweW, dec_wc]; exact heq
          · refine ⟨.atCut (wc w), σs', evs, ?_, WContractCut.of_base hC hsafe',
              hmv'.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, lex_of_lt _ h3⟩⟩
            dsimp only [CutDepth.cutOf]
            rw [oweW_mem_lands P hw σs' σt']
            simp only [oweW, dec_wc]
            exact heq.trans (erase_append_nil _).symm
  cases x with
  | exit => exact absurd hstep (exitFinal_wholeCut P mabi R drainPrefix Stack σs σt ev σt' hx)
  | inPath n π i => exact stepInPath n π i hx.1 hx.2 howe
  | atCut n =>
    obtain ⟨hinv, hex⟩ :=
      startOb_wholeCut P mabi R drainPrefix Stack len lastNoCall hCB hstart hleave ulens hne n σs σt hx
    obtain ⟨x', σs', evs, heq, hx', hmv⟩ := stepInPath n (fun _ => 0) 0 (hinv _) hex howe
    refine ⟨x', σs', evs, heq, hx', hmv.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
    have hle := μ_start_le (wholeCheckedCut P mabi R drainPrefix Stack) n (fun _ => 0)
    unfold CutDepth.LexLt at h3 ⊢
    rw [Prod.lex_def] at h3 ⊢
    simp only at h3 ⊢
    omega

theorem cutPremises_wholeCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g → (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (kindDet : ∀ g p q i, p ∈ P.paths g → q ∈ P.paths g → p.shape.startCut = q.shape.startCut →
      i < p.shape.len → i < q.shape.len → (∀ j < i, p.choice j = q.choice j) → P.kind g p i = P.kind g q i)
    (desc : ∀ g p, g < P.nfun → p ∈ P.paths g → (∀ j, j < p.shape.len → p.shape.src j = false) →
      CutPathsOf.cutRankOf (P.X g) p.shape.endCut < CutPathsOf.cutRankOf (P.X g) p.shape.startCut)
    (det : ∀ g p q i, g < P.nfun → p ∈ P.paths g → q ∈ P.paths g →
      p.shape.startCut = q.shape.startCut → i < p.shape.len → i < q.shape.len →
      (∀ j ≤ i, p.choice j = q.choice j) →
      p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
        (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut))
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (hstart : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k →
      CutStart P g eC pin c σs (R.T.st k.1) →
      ∀ π, Inv (P.X g) eC pin (P.cm g k.1) (P.ma g k.1) (P.pw g k.1) (P.W g) c π 0 σs (R.T.st k.1))
    (hleave : ∀ g eC pin c σs σt, g < P.nfun → CutStart P g eC pin c σs σt →
      ∃ p ∈ P.paths g, p.shape.startCut = c)
    (hW : StepWCut P mabi R drainPrefix Stack) (hL : StepL P mabi R Stack) (hU : UnwStep P mabi R Stack)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    (hends : EndsAtRunningWCut P mabi R drainPrefix Stack) :
    WholeObligationsCut P mabi R drainPrefix (wholeCheckedCut P mabi R drainPrefix Stack) :=
  ⟨⟨rankOb_wholeCut P mabi R drainPrefix Stack len lastNoCall desc ulens,
    startOb_wholeCut P mabi R drainPrefix Stack len lastNoCall hCB hstart hleave ulens hne,
    determinedOb_wholeCut P mabi R drainPrefix Stack len lastNoCall kindDet det,
    stepOb_wholeCut P mabi R drainPrefix Stack hW hL hU hne len lastNoCall kindDet,
    exitFinal_wholeCut P mabi R drainPrefix Stack⟩,
   endsOb_wholeCut P mabi R drainPrefix Stack hends,
   realizeOb_wholeCut P mabi R drainPrefix Stack,
   fun hx howe hstep =>
     lowFirstOb_wholeCut P mabi R drainPrefix Stack hL hU len lastNoCall kindDet det
       ulens hne hCB hstart hleave hx howe hstep⟩

theorem cutPremises_of_traceCut (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi)
    (drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop)
    (Stack : List (Kont World) → State World → MachEv.State World → Prop)
    (trace : P.TraceOk)
    (desc : ∀ g p, g < P.nfun → p ∈ P.paths g → (∀ j, j < p.shape.len → p.shape.src j = false) →
      CutPathsOf.cutRankOf (P.X g) p.shape.endCut < CutPathsOf.cutRankOf (P.X g) p.shape.startCut)
    (det : ∀ g p q i, g < P.nfun → p ∈ P.paths g → q ∈ P.paths g →
      p.shape.startCut = q.shape.startCut → i < p.shape.len → i < q.shape.len →
      (∀ j ≤ i, p.choice j = q.choice j) →
      p.shape.src i = q.shape.src i ∧ (i + 1 = p.shape.len ↔ i + 1 = q.shape.len) ∧
        (i + 1 = p.shape.len → p.shape.endCut = q.shape.endCut))
    (hCB : ∀ x, R.Cut x → R.B x.1 ∧ x.2 ≤ R.E x.1)
    (hstart : ∀ g eC pin c σs (k : Nat × Nat), g < P.nfun → R.Cut k →
      CutStart P g eC pin c σs (R.T.st k.1) →
      ∀ π, Inv (P.X g) eC pin (P.cm g k.1) (P.ma g k.1) (P.pw g k.1) (P.W g) c π 0 σs (R.T.st k.1))
    (hleave : ∀ g eC pin c σs σt, g < P.nfun → CutStart P g eC pin c σs σt →
      ∃ p ∈ P.paths g, p.shape.startCut = c)
    (hW : StepWCut P mabi R drainPrefix Stack) (hL : StepL P mabi R Stack) (hU : UnwStep P mabi R Stack)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens)
    (hends : EndsAtRunningWCut P mabi R drainPrefix Stack) :
    WholeObligationsCut P mabi R drainPrefix (wholeCheckedCut P mabi R drainPrefix Stack) :=
  cutPremises_wholeCut P mabi R drainPrefix Stack (len_of trace) (lastNoCall_of trace) (kindDet_of trace) desc det
    hCB hstart hleave hW hL hU ulens hne hends

end BeamcProofs.RouteB.Checker.CutWholeSync
