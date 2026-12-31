import BeamcProofs.RouteB.Checker.EmptyCall
import BeamcProofs.RouteB.Checker.ResolverTgt

/-!
# Where on the run the pending calls are (WHOLE-STACK; LV)

`CutWhole.Pend` along a hop:

* `pend_hop`: a hop that ends no shallower than it starts keeps it (a plain step, a runtime call, a tail call), since
  only the end of an activation loses a frame (`EmptyCall.atEnd_of_pop`) and the next index is a boundary;
* `pend_call`: a call pushes its own continuation;
* `pend_ret`: a return is the one of the innermost call (`WRun.Returns`), and the calls below it are pending still.

`np_ret`: where a frame that is in no propagation code returned, the caller is in none.
Consumers: `StepW`'s clauses; for the last two `RetMach.ret_caller`, `XretMach.xret_caller`, `LeftClause.left_clause`.
-/

namespace BeamcProofs.RouteB.Checker.Pending

open Aeneas Aeneas.Std Result
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi}

/-- No row of the ABI table restarts the process. -/
theorem noRestart {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (h : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) : ∀ c, (P.tbl.row c).resumes ≠ .restart := by
  rw [h]
  exact ResolverTgt.abiTable_noRestart _ _ _ _

section Hop
variable (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (hRB : R.B = B P R.T.st) {k k' : Nat × Nat}
  {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k')
include nr hRB hop

/-- **Inside a hop no frame is lost.** -/
theorem frames_mono {a b : Nat} (ha : k.1 ≤ a) (hab : a ≤ b) (hb : b < k'.1) :
    (R.T.st a).frames.length ≤ (R.T.st b).frames.length := by
  rcases hop with ⟨-, hk, -⟩ | ⟨-, -, -, -, nB, hlen, -⟩
  · have h : k'.1 = k.1 := by rw [hk]
    omega
  induction b, hab using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b hab ih =>
    refine (ih (by omega)).trans (Nat.le_of_not_lt fun hf => ?_)
    have hs : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st b) (R.T.ev b) (R.T.st (b + 1)) :=
      R.T.step b (hlen b (by omega))
    refine nB (b + 1) (by omega) hb ?_
    rw [hRB]
    exact b_of_end (atEnd_of_pop nr hs hf)

/-- **A hop that ends no shallower than it starts keeps the pending calls.** -/
theorem pend_hop (hd : (R.T.st k.1).frames.length ≤ (R.T.st k'.1).frames.length) {ks : List (Kont World)}
    (h : Pend P R ks k.1) : Pend P R ks k'.1 := by
  cases ks with
  | nil => trivial
  | cons K ks =>
    obtain ⟨⟨hg, trav, hc, he, kc, h1, h2, h3, h4⟩, hs⟩ := h
    have hle : k.1 ≤ k'.1 := by
      rcases hop with ⟨-, hk, -⟩ | ⟨-, -, hlt, -⟩
      · exact Nat.le_of_eq (congrArg Prod.fst hk).symm
      · exact Nat.le_of_lt hlt
    have top := h4 k.1 h2 (Nat.le_refl _)
    refine ⟨⟨hg, trav, hc, he, kc, h1, by omega, h3, fun j hj hj' => ?_⟩, hs⟩
    rcases Nat.lt_or_ge k.1 j with h | h
    · rcases Nat.lt_or_ge j k'.1 with h' | h'
      · exact Nat.lt_of_lt_of_le top (frames_mono nr hRB hop (Nat.le_refl _) (Nat.le_of_lt h) h')
      · obtain rfl : j = k'.1 := by omega
        exact Nat.lt_of_lt_of_le top hd
    · exact h4 j hj h

/-- **A call pushes its continuation.** `i`: the call's op, at the frame's own depth. -/
theorem pend_call (he : k.2 = R.E k.1) {i : Nat} (hk' : k'.1 = i + 1)
    (hi : (R.T.st i).frames.length = (R.T.st k.1).frames.length)
    (hd : (R.T.st k.1).frames.length < (R.T.st k'.1).frames.length) {K : Kont World} (hKc : K.kc = k)
    (hg : K.g < P.nfun) (trav : R.Trav K.g K.c K.k0 (K.ch.length - 1) k)
    (hc : K.call.frames.length = (R.T.st k.1).frames.length) {ks : List (Kont World)} (h : Pend P R ks k.1) :
    Pend P R (K :: ks) k'.1 := by
  subst hKc
  have hop' := hop
  rcases hop' with ⟨h, -⟩ | ⟨-, -, hlt, -, nB, -⟩
  · exact absurd he (Nat.ne_of_lt h)
  have hlt : K.kc.1 < k'.1 := hlt
  refine ⟨⟨hg, trav, hc, he, i, by omega, by omega, fun j h1 h2 => ⟨nB j h1 (by omega), ?_⟩, fun j h1 h2 => ?_⟩, h⟩
  · refine Nat.le_antisymm ?_ (frames_mono nr hRB hop (Nat.le_refl _) (Nat.le_of_lt h1) (by omega))
    exact (frames_mono nr hRB hop (Nat.le_of_lt h1) h2 (by omega)).trans (Nat.le_of_eq hi)
  · obtain rfl : j = k'.1 := by omega
    exact hd

end Hop

/-- **A return into the caller is the return of the innermost pending call**, and the calls below it are pending there
still. -/
theorem pend_ret (nr : ∀ c, (P.tbl.row c).resumes ≠ .restart) (hRB : R.B = B P R.T.st) {k : Nat × Nat} {kr e : Nat}
    {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev (kr, e)) (he : k.2 = R.E k.1) {K : Kont World}
    (hf : (R.T.st kr).frames.length = K.call.frames.length) {ks : List (Kont World)} (h : Pend P R (K :: ks) k.1) :
    K.g < P.nfun ∧ R.Trav K.g K.c K.k0 (K.ch.length - 1) K.kc ∧ R.Returns K.kc kr ∧ Pend P R ks kr := by
  obtain ⟨⟨hg, trav, hc, he', kc, h1, h2, h3, h4⟩, hs⟩ := h
  have hop' := hop
  rcases hop' with ⟨h, -⟩ | ⟨-, -, hlt, hB, nB, hlen, -⟩
  · exact absurd he (Nat.ne_of_lt h)
  have hlt : k.1 < kr := hlt
  have top := h4 k.1 h2 (Nat.le_refl _)
  have deep : ∀ j, kc < j → j < kr → (R.T.st K.kc.1).frames.length < (R.T.st j).frames.length := by
    intro j hj hj'
    rcases Nat.lt_or_ge k.1 j with h | h
    · exact Nat.lt_of_lt_of_le top (frames_mono nr hRB hop (Nat.le_refl _) (Nat.le_of_lt h) hj')
    · exact h4 j hj h
  refine ⟨hg, trav, ⟨he', by omega, hB, hf.trans hc, ⟨kc, h1, by omega, h3, deep⟩, hlen⟩, ?_⟩
  cases ks with
  | nil => trivial
  | cons K2 ks =>
    obtain ⟨⟨hg2, trav2, hc2, he2, kc2, a1, a2, a3, a4⟩, hs2⟩ := hs
    have low := a4 K.kc.1 a2 (Nat.le_refl _)
    refine ⟨⟨hg2, trav2, hc2, he2, kc2, a1, by omega, a3, fun j hj hj' => ?_⟩, hs2⟩
    rcases Nat.lt_or_ge K.kc.1 j with h | h
    · rcases Nat.lt_or_ge kc j with h' | h'
      · rcases Nat.lt_or_ge j kr with h'' | h''
        · exact low.trans (deep j h' h'')
        · obtain rfl : j = kr := by omega
          rw [hf, hc]
          exact low
      · rw [(h3 j h h').2]
        exact low
    · exact a4 j hj h

/-- **Where a frame outside propagation code returned, the caller is in none** (UNW-BOUNDARY): the last op, at `i`, is
neither a call nor a jump. -/
theorem np_ret (hRB : R.B = B P R.T.st) {k : Nat × Nat} {i e : Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev (i + 1, e)) (he : k.2 = R.E k.1) (np : ¬ InProp P R.T.st k.1)
    (off : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = none)
    (nc : ∀ l, P.prog.opAt (R.T.st i).func (R.T.st i).m.pc ≠ some (.Jcc .Eq l))
    (nj : ∀ l, P.prog.opAt (R.T.st i).func (R.T.st i).m.pc ≠ some (.Jmp l)) : ¬ InProp P R.T.st (i + 1) := by
  rcases hop with ⟨h, -⟩ | ⟨-, -, hlt, -, nB, -⟩
  · exact absurd he (Nat.ne_of_lt h)
  rw [hRB] at nB
  refine np_step hlt nB np off ?_
  rintro (⟨l, h, -⟩ | ⟨l, _, _, h, -⟩)
  · exact nc l h
  · exact nj l h

/-- `np_ret` for `Raising`: that op is no `CmpRI` either, and the check it returns to does not fail. -/
theorem raising_ret (hRB : R.B = B P R.T.st) {k : Nat × Nat} {i e : Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev (i + 1, e)) (he : k.2 = R.E k.1) (np : ¬ InProp P R.T.st k.1)
    (off : P.tbl.calleeAt P.prog (R.T.st i).func (R.T.st i).m.pc = none)
    (nc : ∀ l, P.prog.opAt (R.T.st i).func (R.T.st i).m.pc ≠ some (.Jcc .Eq l))
    (nj : ∀ l, P.prog.opAt (R.T.st i).func (R.T.st i).m.pc ≠ some (.Jmp l))
    (ni : ∀ r imm, P.prog.opAt (R.T.st i).func (R.T.st i).m.pc ≠ some (.CmpRI r imm))
    (nf : ¬ AtFail P (R.T.st (i + 1))) : ¬ Raising P R.T.st (i + 1) :=
  raising_land (np_ret hRB hop he np off nc nj) ni (noRaise_of off) nf

end BeamcProofs.RouteB.Checker.Pending
