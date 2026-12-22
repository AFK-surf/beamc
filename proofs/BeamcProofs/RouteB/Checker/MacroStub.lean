import BeamcProofs.RouteB.Checker.MacroEnds
import BeamcProofs.CertCheck.SegprodGcStubRun
import BeamcProofs.CertCheck.SegprodGcSiteDispatch

/-!
# The cold stubs of a run (MACRO-FACTS 1 and 2: `stubQuiet`, `back`; G7)

`MacroEnds.macroFacts_of`'s two premises about the cold stubs, from the run lemmas of
`CertCheck/SegprodGcStubRun.lean`. What is left (`StubsOf`): the producer's label table is the
program's, and at every stub branch the run comes to, the op after it goes to the stub's `back`
(`falls_to`, which an accepted `jcc` gives, `jcc_stub_gc`: the walk's position, as `called`).
-/

namespace BeamcProofs.RouteB.Checker.MacroStub

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroFacts
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.CertCheck.SegprodGcStubRun

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- What the producer's labels owe the program's. -/
structure StubsOf (P : WProg World) : Prop where
  lp : ∀ g, BeamcProofs.CertCheck.SegprodTrace.LP (P.W g).mf (P.W g).p0.label_pos
  below : ∀ g, BeamcProofs.CertCheck.SegprodTrace.LabelsBelow (P.W g).mf
  unique : ∀ g, BeamcProofs.Sim.F0.LabelsUnique (P.W g).mf.ops.val

/-- At every stub branch the run comes to, the branch not taken goes on at `back`. -/
def Falls (P : WProg World) (len : Option Nat) (st : Nat → MachEv.State World) : Prop :=
  ∀ i sb, InLen len i → AtStub P (st i) sb →
    GoesOnAt (P.W (st i).func).mf.ops.val (st i).m.pc sb.back

/-- The function a state's op is in, and its ops. -/
theorem ops_at (hP : ProducerOf P) {s : MachEv.State World} {op : beamc_core.mach.MachOp}
    (h : opOf P s = some op) :
    P.prog.funcs[s.func]? = some (P.W s.func).mf.ops.val ∧
      (P.W s.func).mf.ops.val[s.m.pc]? = some op := by
  cases hf : P.prog.funcs[s.func]? with
  | none => simp [opOf, MachEv.Prog.opAt, hf] at h
  | some ops =>
    have e := hP.ops _ _ hf
    subst e
    refine ⟨rfl, ?_⟩
    simpa [opOf, MachEv.Prog.opAt, hf] using h


/-- **A cold stub's runtime call is quiet** (`macroFacts_of`'s `stubQuiet`). -/
theorem stubQuiet_of {thunkOf : Nat → Option MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) (hP : ProducerOf P)
    (hS : StubsOf P) {τ : Traj (edgeW P mabi) s0} (falls : Falls P τ.len τ.st) :
    ∀ i c, InLen τ.len i → InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → MacroEmit.QuietCallee c := by
  rintro j c hin ⟨i, sb, hij, hat, no⟩ hc
  obtain ⟨cc, l, hop, hst⟩ := id hat
  obtain ⟨hops, hget⟩ := ops_at hP hop
  have hla := BeamcProofs.CertCheck.SegprodGcSiteDispatch.labelsAgree_of (hS.lp (τ.st i).func)
    (hS.below _) (hS.unique _)
  have hno := BeamcProofs.CertCheck.SegprodGcSiteDispatch.noLabelNone_of (hS.below (τ.st i).func)
  have hs : Steps P.arch mabi P.prog (MachEv.abiTable P.arch thunkOf unpack exportOf) P.runtime
      (fun k => τ.st (i + k)) (j - i) := by
    intro k hk
    have h := τ.step (i + k) (hin.le (by omega))
    rw [← htbl]
    exact ⟨_, h⟩
  obtain ⟨-, q⟩ := stub_inside hla hno hst hops (st := fun k => τ.st (i + k)) (J := j - i) rfl hget
    (falls i sb (hin.le (by omega)) hat) hs (by omega)
    (fun m h1 h2 => no (i + m) (by omega) (by omega))
  have hq := @q P.tbl c (by
    show P.tbl.calleeAt P.prog (τ.st (i + (j - i))).func (τ.st (i + (j - i))).m.pc = some c
    rw [show i + (j - i) = j by omega]; exact hc)
  rcases hq with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inl rfl)))

/-- **An infinite run comes back from every cold stub** (`macroFacts_of`'s `back`). -/
theorem back_of {thunkOf : Nat → Option MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) (hP : ProducerOf P)
    (hS : StubsOf P) {τ : Traj (edgeW P mabi) s0} (falls : Falls P τ.len τ.st) :
    τ.len = none → ∀ i sb, AtStub P (τ.st i) sb → ∃ j, i < j ∧ AtBack P (τ.st j) sb := by
  intro hinf i sb hat
  have hin : ∀ n, InLen τ.len n := by
    intro n k hk
    rw [hinf] at hk; cases hk
  obtain ⟨cc, l, hop, hst⟩ := id hat
  obtain ⟨hops, hget⟩ := ops_at hP hop
  have hla := BeamcProofs.CertCheck.SegprodGcSiteDispatch.labelsAgree_of (hS.lp (τ.st i).func)
    (hS.below _) (hS.unique _)
  have hno := BeamcProofs.CertCheck.SegprodGcSiteDispatch.noLabelNone_of (hS.below (τ.st i).func)
  obtain ⟨n, hn, hb⟩ := stub_back hla hno hst hops (arch := P.arch) (abi := mabi)
    (runtime := P.runtime) (thunkOf := thunkOf) (unpack := unpack) (exportOf := exportOf)
    (st := fun k => τ.st (i + k)) rfl hget (falls i sb (hin i) hat) (fun J k hk => by
      have h := τ.step (i + k) (hin _)
      rw [← htbl]
      exact ⟨_, h⟩)
  exact ⟨i + n, by omega, hb⟩

end BeamcProofs.RouteB.Checker.MacroStub
