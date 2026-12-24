import BeamcProofs.RouteB.Checker.RunSites
import BeamcProofs.RouteB.Checker.RunStep
import BeamcProofs.RouteB.Checker.WholeStep

/-!
# The frames `StepW` asks of a call and a tail call, from the run (`StepFacts.site`, `StepFacts.down`; P1; x86-64)

`RunSites` reads a call site's frames off `RunFrames.FrInv` at the state that makes the call. `StepFacts` asks them at
the walk boundary, from which the machine first runs over the ops the producer absorbs.

* `dep_goto`, `dep_absorb`: an absorbed op keeps the frame-depth table's value;
* `frInv_movePc`: `FrInv` is kept when only the pc moves, to an op of the same depth;
* `site_of_run`: `StepFacts.site`;
* `down_of_tail`: `StepFacts.down`. The step's op is a `TailJmpFunc` (`EndKind.op_tail`), which runs with the frame
  down.

Asked of the run: `FrInv` at the boundary and the static facts `RunStatic` and `StepStatic` (a `Jmp`'s label is bound).
-/

namespace BeamcProofs.RouteB.Checker.StepSites

open Aeneas Aeneas.Std Result
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.CallClause (AtDirect)
open BeamcProofs.RouteB.Checker.CalleeRun (RunSite upOf frameOf)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RetClause (end_here absorb_here)
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunSites
open BeamcProofs.RouteB.Checker.RunStep (StepStatic)
open BeamcProofs.RouteB.Checker.StackRun (StackR)
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi abi : MachEv.Abi} {R : WRun P mabi} {dep : Nat → Nat → Bool}

/-- **An absorbed op keeps the frame depth**: it falls through, or is a `Jmp` to its label. -/
theorem dep_goto (st : RunStatic P.prog P.tbl dep) (ss : StepStatic P.prog P.tbl) {g : Nat} (T : TableOf P g)
    (ca : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) {q : Usize} (hr : ca.r = .Ok (.Goto q))
    (np : ca.pA.steps.val.length = ca.pB.steps.val.length) (ok : CallOk (P.W g).p0 ca) :
    dep g q.val = dep g ca.pos.val := by
  have hop : P.prog.opAt g ca.pos.val = some ca.op := by
    simp only [MachEv.Prog.opAt, T.code, Option.bind_eq_bind, Option.bind_some]
    exact ca.atOp
  have next : ∀ op, ca.op = op → BeamcProofs.Top.DepthKeeping op → q.val = ca.pos.val + 1 →
      dep g q.val = dep g ca.pos.val := fun op h k hq => by
    rw [hq]
    exact st.depth.next g _ op (h ▸ hop) k
  rcases goto_op ca hr with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨c, l, hl⟩ | ⟨reg, n, hl⟩ | ⟨reg, imm, hl⟩
  · have e := ca.eq
    rw [hr, hl] at e
    obtain ⟨-, -, hc⟩ := BeamcProofs.RouteB.E2.one_op_label e
    rcases hc with ⟨hd, -⟩ | ⟨i, hi, hiv, -⟩
    · cases hd
    · cases hi
      exact next _ hl (by simp [BeamcProofs.Top.DepthKeeping]) hiv
  · have e := ca.eq
    rw [hr, hl] at e
    obtain ⟨-, -, hc⟩ := BeamcProofs.RouteB.E2.one_op_jmp e
    rcases hc with ⟨hd, -⟩ | ⟨at_, hat, hla, hne, -, -⟩
    · cases hd
    · cases hat
      have hv := label_at_val hla hne
      have hlab : LabelAt (P.W g).mf.ops.val l q.val := by
        rw [hv]
        exact labelPosOK_of_lp ok.pb.1 T.below l (fun h => hne (UScalar.eq_of_val_eq (hv.trans h)))
          (ss.label g _ _ l T.code (.inl (hl ▸ ca.atOp)))
      exact st.depth.jmp g _ l _ _ T.code (hl ▸ ca.atOp) hlab
  · obtain ⟨hq, -, -⟩ := MidState.absorbed_jcc ca hr np hl
    exact next _ hl (by simp [BeamcProofs.Top.DepthKeeping]) hq
  · exact next _ hl (by simp [BeamcProofs.Top.DepthKeeping]) (callInd_goto ca hr hl)
  · exact next _ hl (by simp [BeamcProofs.Top.DepthKeeping]) (cmpRI_goto ca hr hl)

/-- **An absorption keeps the frame depth.** -/
theorem dep_absorb (st : RunStatic P.prog P.tbl dep) (ss : StepStatic P.prog P.tbl) {g : Nat} (T : TableOf P g)
    {x y : Pt}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 x y) : dep g y.1 = dep g x.1 := by
  induction a with
  | refl _ => rfl
  | goto c hx hr np ok _ _ ih =>
    subst hx
    exact ih.trans (dep_goto st ss T c hr np ok)

/-- **The frames where only the pc moved**, to an op of the same depth. -/
theorem frInv_movePc {prog : MachEv.Prog} {tbl : MachEv.AbiTable World} {s : MachEv.State World} {q : Nat}
    (I : FrInv abi prog tbl dep s) (e : dep s.func q = dep s.func s.m.pc) : FrInv abi prog tbl dep (movePc s q) :=
  I.same rfl rfl rfl rfl
    (by show (_ + if dep s.func q then _ else _) = _ + if dep s.func s.m.pc then _ else _; rw [e]; rfl)
    I.chain rfl fun h => I.entered (e ▸ h)

/-- **`StepFacts.site`**: the frames at a direct call reached from a boundary over absorbed ops. -/
theorem site_of_run (hA : P.arch = MachEv.Arch.x86) (st : RunStatic P.prog P.tbl dep) (ss : StepStatic P.prog P.tbl)
    {g : Nat} (T : TableOf P g)
    {s : MachEv.State World} (hf : s.func = g) (I : FrInv abi P.prog P.tbl dep s) :
    ∀ q f n, AtDirect P g s q f n → RunSite P.arch P.prog (movePc s q) := by
  rintro q f n ⟨ci, j, cl, d, -, rfl, hop, -, ab⟩
  have hop' : P.prog.opAt g cl.pos.val = some (.CallFunc f n) := by
    simp only [MachEv.Prog.opAt, T.code, Option.bind_eq_bind, Option.bind_some]
    exact hop ▸ cl.atOp
  have up : dep g cl.pos.val = true := st.depth.callFunc _ _ _ _ hop'
  have e : dep g cl.pos.val = dep g s.m.pc := dep_absorb st ss T ab
  subst hf
  have J := frInv_movePc I e
  rw [hA]
  exact ⟨chainUp_of_run st J up, frameUp_of_run J up, fun s' hfr top => atCall_of_run J up hfr top⟩

/-- **`StepFacts.down`**: at a `.tail` step the frame is down, so SP is the entry SP the pending call left. -/
theorem down_of_tail (hA : P.arch = MachEv.Arch.x86) (st : RunStatic P.prog P.tbl dep) (ss : StepStatic P.prog P.tbl)
    {g c k0 i : Nat}
    (F : FnFacts P g) (T : TableOf P g) (tr : P.TraceOk) (segs : SegsOk P g)
    {π : Nat → Nat} {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hk : P.kind g p i = .tail)
    (I : FrInv abi P.prog P.tbl dep σt) {row : MachEv.AbiRow} {ks : List (Kont World)}
    (hs : StackR P mabi R row ks σs σt) : ∀ K ∈ ks.head?, upOf P.arch K.call σt = false := by
  intro K hK
  obtain ⟨pi, ci, ar0, w0, t, y, psT, lits, ar, s, stp, e, a, cl, H⟩ :=
    end_here F T tr segs hI hp hx (.inr (.inl hk))
  rw [hk] at H
  obtain ⟨f, hf⟩ := EndKind.op_tail (T.inv ci H.hs) (F.ends ci H.hs) H.step H.isEnd H.call H.kind
  obtain ⟨d, ab⟩ := absorb_here H.pos H.call (fun _ _ h => by rw [hf] at h; cases h) fun _ _ h => by
    rw [hf] at h; cases h
  have hfun : σt.func = g := H.pos.1.trans F.func
  have hop : P.prog.opAt g cl.pos.val = some (.TailJmpFunc f) := by
    simp only [MachEv.Prog.opAt, T.code, Option.bind_eq_bind, Option.bind_some]
    exact hf ▸ cl.atOp
  have down : dep σt.func σt.m.pc = false := by
    rw [hfun]
    exact (dep_absorb st ss T ab).symm.trans (st.depth.tailFunc _ _ _ hop)
  obtain ⟨-, ⟨-, chain⟩, -⟩ := hs
  cases ks with
  | nil => cases hK
  | cons K' ks =>
    cases hK
    cases chain with
    | cons top _ _ _ =>
      have hfr := top.frames
      rw [hA] at hfr ⊢
      simp only [upOf, decide_eq_false_iff_not, not_not]
      exact down_of_run I down hfr

end BeamcProofs.RouteB.Checker.StepSites
