import BeamcProofs.RouteB.Checker.MacroWindow
import BeamcProofs.RouteB.Checker.CutUnwindEntry

/-!
# Where a run ends (MACRO-FACTS 3, CUT-P-ENDS; LV)

A running state ends only by a pending exit (`Ends.exited`), and a certified run has none: the boot
state has none (`BootEnteredCore.noExit`), and a row step back into compiled code keeps it so
(`CutUnwindEntry.RowKeepsNoExit`, N3), `RecvPeek` aside, which no admitted row is (`noPeek`). So
* no run ends at a running state (`not_ends_running`): `CutWhole.EndsAtRunningW` holds with nothing
  to match (`endsAtRunning_of`, `running`: the related states run);
* a run that ends has just ended its activation (`step_returned`), and that is a boundary: no run
  ends between two (`endsIn_of`, MACRO-FACTS 3).
-/

namespace BeamcProofs.RouteB.Checker.MacroEnds

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroFacts
open BeamcProofs.RouteB.Checker.CutUnwindEntry (RowKeepsNoExit)
open BeamcProofs.CertCheck.CutWalk (EndOp)
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **A step keeps `pendingExit = none`.** -/
theorem noPending_step (keep : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (noPeek : ∀ c, (P.tbl.row c).sem ≠ .recvPeek) {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') (hp : s.proc.pendingExit = none) :
    s'.proc.pendingExit = none := by
  cases h with
  | rtCall _ _ _ hrow => exact keep _ _ _ _ hrow (noPeek _) hp
  | _ => exact hp

/-- **A run from a state with no pending exit has none.** -/
theorem noPending_run (keep : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (noPeek : ∀ c, (P.tbl.row c).sem ≠ .recvPeek) (h0 : s0.proc.pendingExit = none)
    (τ : Traj (edgeW P mabi) s0) : ∀ j, InLen τ.len j → (τ.st j).proc.pendingExit = none
  | 0, _ => by rw [τ.start]; exact h0
  | j + 1, hin => noPending_step keep noPeek (τ.step j hin)
      (noPending_run keep noPeek h0 τ j (hin.le (Nat.le_succ j)))

/-- **A running state with no pending exit does not end.** -/
theorem not_ends_running {s : MachEv.State World} (hr : s.outcome = .running)
    (hp : s.proc.pendingExit = none) {output : Trace} {final : Final} :
    ¬ MachEv.Ends P.arch mabi P.prog P.tbl s output final := by
  intro h
  cases h with
  | exited _ _ _ _ hx =>
    obtain ⟨r, hr', -⟩ := hx
    rw [hp] at hr'; cases hr'
  | _ => simp_all

/-- **A step into a returned state is the op that ends the activation.** -/
theorem step_returned {s s' : MachEv.State World} {tr : Trace} {w : BitVec 64}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') (hw : s'.outcome = .returned w) :
    AtEnd P s := by
  cases h with
  | retTop _ hop _ _ => exact ⟨_, hop, trivial⟩
  | xretTop _ hop _ _ _ => exact ⟨_, hop, trivial⟩
  | rtCall _ _ _ hrow =>
    exfalso
    unfold MachEv.RowSat at hrow
    obtain ⟨-, hrun, -⟩ := hrow
    rw [hrun] at hw; cases hw
  | _ => exfalso; simp_all

/-- **MACRO-FACTS 3**: no run ends strictly between two boundaries. -/
theorem endsIn_of (keep : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl)
    (noPeek : ∀ c, (P.tbl.row c).sem ≠ .recvPeek) (h0 : s0.proc.pendingExit = none)
    {τ : Traj (edgeW P mabi) s0} {j : Nat} (hj : 0 < j) (hin : InLen τ.len j)
    (hB : ¬ B P τ.st j) {output : Trace} {final : Final} :
    ¬ MachEv.Ends P.arch mabi P.prog P.tbl (τ.st j) output final := by
  intro he
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  cases ho : (τ.st (i + 1)).outcome with
  | running => exact not_ends_running ho (noPending_run keep noPeek h0 τ _ hin) he
  | returned w => exact hB (b_of_end (step_returned (τ.step i hin) ho))
  | fault => cases he <;> simp_all

/-- **CUT-P-ENDS' running half** (`EndsAtRunningW`): a related state that is no exit runs
(`running`), and a running state of the run does not end. -/
theorem endsAtRunning_of {R : WRun P mabi}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop}
    (running : ∀ x σs k, RelI (wholeChecked P mabi R Stack) x σs k → x ≠ .exit →
      (R.T.st k.1).outcome = .running ∧ (R.T.st k.1).proc.pendingExit = none) :
    EndsAtRunningW P mabi R Stack := by
  intro x σs k output final hx hne he
  obtain ⟨hr, hp⟩ := running x σs k hx hne
  exact absurd he (not_ends_running hr hp)

/-- **Every related state that is no exit runs, with no pending exit**, when the stack relation and
the unwinding relation say so (`unwW` does; the stack relation is `CalleeRun.StackK` with it). -/
theorem related_running {R : WRun P mabi}
    {Stack : List (Kont World) → State World → MachEv.State World → Prop}
    (stack : ∀ ks σs σt, Stack ks σs σt → σt.outcome = .running ∧ σt.proc.pendingExit = none)
    (unw : ∀ L j σs σt, P.unw L j σs σt → σt.outcome = .running ∧ σt.proc.pendingExit = none) :
    ∀ x σs k, RelI (wholeChecked P mabi R Stack) x σs k → x ≠ .exit →
      (R.T.st k.1).outcome = .running ∧ (R.T.st k.1).proc.pendingExit = none := by
  intro x σs k hx hne
  cases x with
  | exit => exact absurd rfl hne
  | inPath c π i =>
    have h : WInv P R Stack c π i σs k := hx.1
    unfold WInv at h
    split at h
    · obtain ⟨_, _, _, _, _, _, hs⟩ := h; exact stack _ _ _ hs
    · obtain ⟨_, _, _, _, _, _, hs⟩ := h; exact stack _ _ _ hs
    · exact unw _ _ _ _ h
    · exact h.elim
  | atCut c =>
    have h : WContract P R Stack c σs k := hx
    unfold WContract at h
    split at h
    · obtain ⟨_, _, _, _, _, _, hs⟩ := h; exact stack _ _ _ hs
    · obtain ⟨_, _, _, _, _, _, _, hs⟩ := h; exact stack _ _ _ hs
    · exact unw _ _ _ _ h.2
    · exact h.elim

/-- **N3 at the concrete table**: today's table lets no signal arrive inside a call, so a row keeps
the pending exit. -/
theorem rowKeepsNoExit_abiTable {arch : MachEv.Arch} {prog : MachEv.Prog} {runtime : Runtime World}
    {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} :
    RowKeepsNoExit arch mabi prog runtime (MachEv.abiTable arch thunkOf unpack exportOf) := by
  intro row s s' tr h _ hp
  unfold MachEv.RowSat at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, -, hsig, -⟩ := h
  split at hsig
  · obtain ⟨msgs, e, hs, -, -, hpe, -⟩ := hsig
    have he : e = none := hs.2.1
    rw [hpe, hp, he]; rfl
  · rw [hsig.2.2, hp]

/-- No row of the concrete table is `RecvPeek`. -/
theorem noPeek_abiTable {arch : MachEv.Arch} {thunkOf : Nat → Option MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (c : MachEv.Callee) :
    ((MachEv.abiTable (W := World) arch thunkOf unpack exportOf).row c).sem ≠ .recvPeek := by
  show (MachEv.rowOf arch unpack exportOf (MachEv.entryOf c)).sem ≠ .recvPeek
  unfold MachEv.rowOf
  repeat' split
  all_goals simp [MachEv.osBodyRow, MachEv.unmodeledRow]

open MacroWindow in
/-- **MACRO-FACTS of a followed run**, from what is left of them: the walk's position (`called`,
`toCall`), the cold stubs (`stubQuiet`, `back`; G7) and the producer's link to the program
(`ProducerOf`). -/
theorem macroFacts_of {σ0 : State World} {thunkOf : Nat → Option MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) (hP : ProducerOf P)
    (h0 : s0.proc.pendingExit = none) {τ : Traj (edgeW P mabi) s0} {F : Followed P mabi σ0 τ}
    (hF : FollowedAt F)
    (stubQuiet : ∀ i c, InLen τ.len i → InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → MacroEmit.QuietCallee c)
    (called : ∀ i c, InLen τ.len (i + 1) → ¬ InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → ¬ MacroEmit.QuietCallee c →
      Produced P (τ.st i))
    (toCall : τ.len = none → ∀ k, B P τ.st k → ComesTo P τ.st k)
    (back : τ.len = none → ∀ i sb, AtStub P (τ.st i) sb → ∃ j, i < j ∧ AtBack P (τ.st j) sb) :
    MacroFacts F where
  followed := hF
  later := fun hinf k => by
    rw [hF.bounds]
    exact later_of (cut_sub (by have := F.cut0; rwa [hF.cuts] at this)) (toCall hinf) (back hinf) k
  emit := fun i hin ne => by
    rw [hF.bounds]
    exact emit_of htbl hP stubQuiet called hin ne
  endsIn := fun {k j σ o w output final} hl hk hin _ _ he => by
    have hB : ¬ B P τ.st j := by
      have := hl.2.2 j hk (Nat.le_refl j)
      change ¬ F.B j at this
      rwa [hF.bounds] at this
    have keep : RowKeepsNoExit P.arch mabi P.prog P.runtime P.tbl := by
      rw [htbl]; exact rowKeepsNoExit_abiTable
    have noPeek : ∀ c, (P.tbl.row c).sem ≠ .recvPeek := by
      rw [htbl]; exact noPeek_abiTable
    exact absurd he (endsIn_of keep noPeek h0 (by omega) hin hB)
  windowEnds := fun hin hw => windowEnds_of hP hin hw

end BeamcProofs.RouteB.Checker.MacroEnds
