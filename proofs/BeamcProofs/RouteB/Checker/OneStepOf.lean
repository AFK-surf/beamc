import BeamcProofs.CertCheck.OpenTgt
import BeamcProofs.RouteB.Checker.RowStep
import BeamcProofs.RouteB.Checker.SilentRun

/-!
# A hop at a plain op is its one machine step (HOP-OF-MACH, EFF-ENV-FIXED (c); V2)

`SegprodLand.OneStep` from the run: at an op that falls through or moves the frame, other than a `Label`, a hop is that op's
one machine step from the boundary's state with the pc at the op (as `RowStep.op_step_out`), over whatever the producer
absorbs, a folded `Jcc` too. Where the boundary is at a return's `FrameExit` itself, it is `SilentRun.silent_run_at`.
`macro_op` is the run behind it: the positions up to the op are ones the producer goes over (`Passed`).
-/

namespace BeamcProofs.RouteB.Checker.OneStepOf

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.OpenTgt (absorb_offset)
open BeamcProofs.CertCheck.SegprodLand (AdvOp OneStep)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.RowStep
open BeamcProofs.RouteB.Checker.WalkPos (FnFacts)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- No runtime call is made at such an op. -/
theorem callee_none {g pc : Nat} {op : beamc_core.mach.MachOp} (hop : P.prog.opAt g pc = some op)
    (ha : AdvOp op = true) : P.tbl.calleeAt P.prog g pc = none := by
  cases h : P.tbl.calleeAt P.prog g pc with
  | none => rfl
  | some cal => rcases callee_op hop h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> subst e <;> cases ha

section Hop
variable {R : WRun P mabi} (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = [])
  (hz : (R.T.st 0).m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  {g : Nat} (T : TableOf P g) (hg : g < P.nfun) {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
  (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1)
  (hP : ProducerOf P) (F : FnFacts P g) (E0 : EntryLabel P g) (hf : (R.T.st k.1).func = g)
  {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
  (hc : (P.W g).C ci j = some c) (adv : AdvOp c.op = true) (nl : ∀ l, c.op ≠ .Label l)
include hRB h0 hz thunk T hg hop he run hP F E0 hf hs hc adv nl

/-- **A hop at a plain op comes to the op and takes it**: from the boundary over positions the producer goes over
(`Passed`), which move the pc alone, to the op at `i`, and the next boundary is just after it. -/
theorem macro_op {d : I64}
    (ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry)
    (nhj : ∀ m, k.1 ≤ m → m < k'.1 → R.T.st m = movePc (R.T.st k.1) c.pos.val → ¬ HandlerJump P (R.T.st (m + 1))) :
    ∃ i, k.1 ≤ i ∧ k'.1 = i + 1 ∧ InLen R.T.len (i + 1) ∧ R.T.st i = movePc (R.T.st k.1) c.pos.val ∧
      ∀ m, k.1 ≤ m → m < i → Passed P R.T.st m := by
  have nj : ∀ cond l, c.op ≠ .Jcc cond l := fun cond l h => by rw [h] at adv; cases adv
  have hopc : P.prog.opAt g c.pos.val = some c.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact c.atOp
  have off := callee_none hopc adv
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨h, -⟩ | ⟨-, h2, hlt, hB, nB, hlen, -⟩
  · exact absurd he (Nat.ne_of_lt h)
  have hlt : k < k' := hlt
  have hin : InLen R.T.len k' := fun n h => by
    have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
    omega
  rw [hRB] at hB nB
  have last : ∀ i, k ≤ i → i < k' → B P R.T.st (i + 1) → k' = i + 1 := fun i h1 h2 hb => by
    rcases Nat.lt_or_ge (i + 1) k' with h | h
    · exact absurd hb (nB _ (by show k < i + 1; omega) h)
    · omega
  have far : ¬ InRes P R.T.st k → ∃ i, k ≤ i ∧ k' = i + 1 ∧ InLen R.T.len (i + 1) ∧
      R.T.st i = movePc (R.T.st k) c.pos.val ∧ ∀ m, k ≤ m → m < i → Passed P R.T.st m := fun out => by
    obtain ⟨i, hki, hik, hsi, out', pass⟩ :=
      to_call_out (τ := trajOf R) h0 hz thunk T (cutLabels_of F E0) hlt hin hB run hf ha nl out
    have hsi : R.T.st i = movePc (R.T.st k) c.pos.val := hsi
    have hfi : (R.T.st i).func = g := by rw [hsi]; exact hf
    have hpi : (R.T.st i).m.pc = c.pos.val := by rw [hsi]; rfl
    have b1 : B P R.T.st (i + 1) := by
      refine b_after hg hs ((T.inv ci hs).lt hc) hc run hki hfi hpi nl out' pass ?_ ?_ (nhj i hki hik hsi)
      · rintro sb ⟨cd, l, h, -⟩
        unfold opOf at h
        rw [hfi, hpi, hopc] at h
        exact nj _ _ (Option.some.inj h)
      · rintro ⟨⟨_, h, -⟩, -⟩
        rw [hfi, hpi, off] at h
        cases h
    have hk := last i hki hik b1
    exact ⟨i, hki, hk, hk ▸ hin, hsi, pass⟩
  by_cases hx : ∃ f, c.op = .FrameExit f
  swap
  · exact far (run.out hf T.code ha fun f h => hx ⟨f, h⟩)
  have a' := ha
  generalize hy : c.entry = y at a'
  generalize hz' : ((R.T.st k).m.pc, d) = z at a'
  cases a' with
  | refl =>
    -- the boundary is at the `FrameExit` itself
    have hpc : (R.T.st k).m.pc = c.pos.val := by
      rw [← hy] at hz'
      exact congrArg Prod.fst hz'
    have hl : AbsorbLJ (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k).m.pc, c.sp) c.entry := by
      rw [hpc]
      exact .refl _
    obtain ⟨n, -, no, b1, hsi, pass⟩ := SilentRun.silent_run_at (τ := trajOf R) h0 hz thunk T hP F E0 hg hlt hin hB
      run hf hs hc hl nl nj off nhj
    have hkn : k + n < k' := by
      rcases Nat.lt_or_ge (k + n) k' with h | h
      · exact h
      · exact absurd hB (no k' hlt h)
    have hk := last (k + n) (Nat.le_add_right _ _) hkn b1
    exact ⟨k + n, Nat.le_add_right _ _, hk, hk ▸ hin, hsi, pass⟩
  | goto c' hx' hr _ _ _ _ =>
    subst hx'
    refine far (run.res c'.op ?_ (goto_notExit c' hr))
    have e : (R.T.st k).m.pc = c'.pos.val := congrArg Prod.fst hz'
    unfold opOf MachEv.Prog.opAt
    rw [hf, T.code, e]
    exact c'.atOp

/-- **`OneStep` from the hop.** -/
theorem oneStep_of_hop (Sh : P.Shared)
    (nhj : ∀ m, k.1 ≤ m → m < k'.1 → R.T.st m = movePc (R.T.st k.1) c.pos.val → ¬ HandlerJump P (R.T.st (m + 1))) :
    OneStep (P.X g) mabi (P.W g) (R.T.st k.1) (R.T.st k'.1) c := by
  intro d ha
  refine ⟨(absorb_offset ha).symm, ?_⟩
  obtain ⟨e1, e2, e3, e4, -, -⟩ := Sh g hg
  rw [e1, e2, e3, e4]
  obtain ⟨i, -, hk', hin, hsi, -⟩ := macro_op hRB h0 hz thunk T hg hop he run hP F E0 hf hs hc adv nl ha nhj
  have st := R.T.step i fun n h => hin n h
  rw [hsi] at st
  rw [hk']
  exact ⟨_, st⟩

end Hop

end BeamcProofs.RouteB.Checker.OneStepOf
