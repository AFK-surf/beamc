import BeamcProofs.RouteB.Checker.CutWholeRuns
import BeamcProofs.RouteB.Checker.MacroBounds
import BeamcProofs.RouteB.Checker.MacroEmit
import BeamcProofs.CertCheck.SegprodGcStubRun
import BeamcProofs.CertCheck.SegprodGcSiteDispatch

/-!
# The cold stubs of a run (MACRO-FACTS 1 and 2: `stubQuiet`, `back`; G7)

`MacroEnds.macroFacts_of`'s two premises about the cold stubs, from the run lemmas of
`CertCheck/SegprodGcStubRun.lean`. What is left (`StubsOf`): the producer's label table is the
program's, and (`FallsAt`) at a stub branch the run comes to outside the stubs, the op after it goes to
the stub's `back` (`falls_to`, which an accepted `jcc` gives, `jcc_stub_gc`: the walk's position, as
`called`; LV). Position by position, so that the walk's induction can use both: `stubQuiet_at` at `j`
reads `FallsAt` before `j`, `back_at` at `i` only at `i`. A stub holds no branch, so a stub's branch is
in no stub (`branch_outside`).
-/

namespace BeamcProofs.RouteB.Checker.MacroStub

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.CertCheck.SegprodGcStubRun

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- Each function's ops are the ones the producer read (`MacroWindow.ProducerOf.ops`). -/
def OpsOf (P : WProg World) : Prop :=
  ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val

/-- What the producer's labels owe the program's, at each function of the image. -/
structure StubsOf (P : WProg World) : Prop where
  lp : ∀ g ops, P.prog.funcs[g]? = some ops →
    BeamcProofs.CertCheck.SegprodTrace.LP (P.W g).mf (P.W g).p0.label_pos
  below : ∀ g ops, P.prog.funcs[g]? = some ops → BeamcProofs.CertCheck.SegprodTrace.LabelsBelow (P.W g).mf
  unique : ∀ g ops, P.prog.funcs[g]? = some ops → BeamcProofs.Sim.F0.LabelsUnique (P.W g).mf.ops.val

/-- At position `i`, outside the cold stubs: a stub branch not taken goes on at `back`. -/
def FallsAt (P : WProg World) (st : Nat → MachEv.State World) (i : Nat) : Prop :=
  ∀ sb, AtStub P (st i) sb → ¬ InStub P st i →
    GoesOnAt (P.W (st i).func).mf.ops.val (st i).m.pc sb.back

/-- The function a state's op is in, and its ops. -/
theorem ops_at (hP : OpsOf P) {s : MachEv.State World} {op : beamc_core.mach.MachOp}
    (h : opOf P s = some op) :
    P.prog.funcs[s.func]? = some (P.W s.func).mf.ops.val ∧
      (P.W s.func).mf.ops.val[s.m.pc]? = some op := by
  cases hf : P.prog.funcs[s.func]? with
  | none => simp [opOf, MachEv.Prog.opAt, hf] at h
  | some ops =>
    have e := hP _ _ hf
    subst e
    refine ⟨rfl, ?_⟩
    simpa [opOf, MachEv.Prog.opAt, hf] using h


section
variable {thunkOf : Nat → Option MachEv.ThunkKind}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- A position inside the stub of the branch at `i` is at one of the stub's ops. -/
theorem inside_op (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (hP : OpsOf P) (hS : StubsOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat}
    {sb : BeamcCore.CertCheck.mach_verify.segprod.Stub}
    (hin : InLen τ.len j) (h : InStubAt P τ.st i j sb) (out : ¬ InStub P τ.st i)
    (falls : FallsAt P τ.st i) :
    ∃ op, opOf P (τ.st j) = some op ∧
      BeamcProofs.CertCheck.SegprodGcStubTrack.StubOp (P.W (τ.st i).func).p0 op := by
  obtain ⟨hij, hat, no⟩ := h
  obtain ⟨cc, l, hop, hst⟩ := id hat
  obtain ⟨hops, hget⟩ := ops_at hP hop
  have hla := BeamcProofs.CertCheck.SegprodGcSiteDispatch.labelsAgree_of (hS.lp _ _ hops)
    (hS.below _ _ hops) (hS.unique _ _ hops)
  have hno := BeamcProofs.CertCheck.SegprodGcSiteDispatch.noLabelNone_of (hS.below _ _ hops)
  have hs : Steps P.arch mabi P.prog (MachEv.abiTable P.arch thunkOf unpack exportOf) P.runtime
      (fun k => τ.st (i + k)) (j - i) := by
    intro k hk
    have h := τ.step (i + k) (hin.le (by omega))
    rw [← htbl]
    exact ⟨_, h⟩
  obtain ⟨-, op, ho, hso⟩ := stub_inside hla hno hst hops (st := fun k => τ.st (i + k))
    (J := j - i) rfl hget (falls sb hat out) hs (by omega)
    (fun m h1 h2 => no (i + m) (by omega) (by omega))
  refine ⟨op, ?_, hso⟩
  have ho' : opOf P (τ.st (i + (j - i))) = some op := ho
  rwa [show i + (j - i) = j by omega] at ho'

/-- **No cold stub branches to a cold stub**: a position at a stub's branch is in no stub. It uses
`FallsAt` at the positions before it. -/
theorem branch_outside (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (hP : OpsOf P) (hS : StubsOf P) {τ : Traj (edgeW P mabi) s0} :
    ∀ i, InLen τ.len i → (∀ k, k < i → FallsAt P τ.st k) → ∀ sb, AtStub P (τ.st i) sb →
      ¬ InStub P τ.st i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rintro hin falls sb ⟨cc, l, hop, -⟩ ⟨k, sb', h⟩
    have hk : k < i := h.1
    have out := ih k hk (hin.le (by omega)) (fun m hm => falls m (by omega)) sb' h.2.1
    obtain ⟨op, ho, hso⟩ := inside_op htbl hP hS hin h out (falls k hk)
    rw [hop] at ho
    exact hso.not_jcc cc l (Option.some.inj ho).symm

/-- **A cold stub's runtime call is quiet**, at position `j` (`macroFacts_of`'s `stubQuiet`), from
`FallsAt` at the positions before `j`. -/
theorem stubQuiet_at (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (hP : OpsOf P) (hS : StubsOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat}
    (falls : ∀ k, k < j → FallsAt P τ.st k) {c : MachEv.Callee} (hin : InLen τ.len j)
    (h : InStub P τ.st j)
    (hc : P.tbl.calleeAt P.prog (τ.st j).func (τ.st j).m.pc = some c) : MacroEmit.QuietCallee c := by
  obtain ⟨i, sb, h⟩ := h
  have hij : i < j := h.1
  have out := branch_outside htbl hP hS i (hin.le (by omega)) (fun k hk => falls k (by omega)) sb
    h.2.1
  obtain ⟨op, ho, hso⟩ := inside_op htbl hP hS hin h out (falls i hij)
  rcases callee_of_stubOp ho hso hc with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inl rfl)))

/-- **An infinite run comes back from the cold stub at `i`** (`macroFacts_of`'s `back`), from
`FallsAt` at `i` alone. -/
theorem back_at (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (hP : OpsOf P) (hS : StubsOf P) {τ : Traj (edgeW P mabi) s0} (hinf : τ.len = none)
    {i : Nat} (falls : FallsAt P τ.st i) (out : ¬ InStub P τ.st i)
    {sb : BeamcCore.CertCheck.mach_verify.segprod.Stub} (hat : AtStub P (τ.st i) sb) :
    ∃ j, i < j ∧ AtBack P (τ.st j) sb := by
  have hin : ∀ n, InLen τ.len n := by
    intro n k hk
    rw [hinf] at hk; cases hk
  obtain ⟨cc, l, hop, hst⟩ := id hat
  obtain ⟨hops, hget⟩ := ops_at hP hop
  have hla := BeamcProofs.CertCheck.SegprodGcSiteDispatch.labelsAgree_of (hS.lp _ _ hops)
    (hS.below _ _ hops) (hS.unique _ _ hops)
  have hno := BeamcProofs.CertCheck.SegprodGcSiteDispatch.noLabelNone_of (hS.below _ _ hops)
  obtain ⟨n, hn, hb⟩ := stub_back hla hno hst hops (arch := P.arch) (abi := mabi)
    (runtime := P.runtime) (thunkOf := thunkOf) (unpack := unpack) (exportOf := exportOf)
    (st := fun k => τ.st (i + k)) rfl hget (falls sb hat out) (fun J k hk => by
      have h := τ.step (i + k) (hin _)
      rw [← htbl]
      exact ⟨_, h⟩)
  exact ⟨i + n, by omega, hb⟩

/-- `macroFacts_of`'s `stubQuiet`, from `FallsAt` along the run. -/
theorem stubQuiet_of (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (hP : OpsOf P) (hS : StubsOf P) {τ : Traj (edgeW P mabi) s0}
    (falls : ∀ i, InLen τ.len i → FallsAt P τ.st i) :
    ∀ i c, InLen τ.len i → InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → MacroEmit.QuietCallee c :=
  fun _ _ hin h hc => stubQuiet_at htbl hP hS (fun k hk => falls k (hin.le (by omega))) hin h hc

/-- `macroFacts_of`'s `back`, from `FallsAt` along the run. -/
theorem back_of (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (hP : OpsOf P) (hS : StubsOf P) {τ : Traj (edgeW P mabi) s0}
    (falls : ∀ i, InLen τ.len i → FallsAt P τ.st i) :
    τ.len = none → ∀ i sb, AtStub P (τ.st i) sb → ∃ j, i < j ∧ AtBack P (τ.st j) sb := by
  intro hinf i sb hat
  have hin : ∀ n, InLen τ.len n := by
    intro n k hk
    rw [hinf] at hk; cases hk
  exact back_at htbl hP hS hinf (falls i (hin i))
    (branch_outside htbl hP hS i (hin i) (fun k _ => falls k (hin k)) sb hat) hat

end

end BeamcProofs.RouteB.Checker.MacroStub
