import BeamcProofs.CertCheck.SegprodGcStubStays
import BeamcProofs.RouteB.Checker.AheadStay
import BeamcProofs.RouteB.Checker.MacroStub

/-!
# Inside a cold stub the source stays (`AheadStay.StubStays`, SRC-MOVE; G7)

`SegprodGcStubStays.stub_stays` on a run: between the `Jcc` at `i` and the stub's `back` label each step is
`AheadStay.StaysAt` (`stub_staysAt`). Asked at the branch only: the machine is `Separated` with `sp` in the
process stack (`StubRoom`), and, of a stub that saves, the function's frame lies in the process stack
(`FrameRoom`). A stack growth's stub before `FrameEnter` saves nothing (`stub_scan_op`), and there the entry gives
only `sp + raPush ≤ stackTop`; a stub that saves stores off `sp`, so its frame is up (`ShapeAcc.spStore`, reason 112).
`stubStays_of` is `AheadStay.StubStays` at a macro step's start, where `StubRoom` is asked (the branch is reached
with the pc alone moved). `high`, `falls` and `out` are asked at the branches `StubStays` itself reads, so that
they come from the walk's position at the macro step's start: `FollowStub.falls_all` is proved from `StubStays`.
-/

namespace BeamcProofs.RouteB.Checker.StubStays

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.CertCheck.SegprodGcStubMach (FrameIs)
open BeamcProofs.RouteB.Checker.AheadStay (StaysAt StubStays)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroStub
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.CertCheck.SegprodGcStubStays

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **The producer's registers are the machine's**: SP, the heap register, and neither is an argument
register. -/
structure RegsAre (arch : MachEv.Arch) (p : mach_verify.segprod.Prod) : Prop where
  sp : p.ri.sp.val = arch.spReg
  heap : p.ri.heap.val = arch.heapReg
  args : ∀ d : Std.U8, mach_verify.segprod.is_arg_reg p d = ok true →
    d.val ≠ p.ri.sp.val ∧ d.val ≠ p.ri.heap.val

/-- `regs_of` copies the heap register of a `RegInfo`. -/
theorem regs_of_heap {ri : beamc_core.mach.RegInfo} {r : mach_verify.segprod.Regs}
    (h : mach_verify.segprod.regs_of ri = ok r) : r.heap = ri.heap := by
  unfold mach_verify.segprod.regs_of at h
  obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  rfl

/-- `RegsAre` from x86-64's register roles. -/
theorem regsAre_x86 {p : mach_verify.segprod.Prod}
    (hri : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok p.ri) : RegsAre .x86 p := by
  have hh : p.ri.heap.val = 13 := by
    rw [regs_of_heap hri]; unfold beamc_core.mach.X86_REGS; rfl
  refine ⟨(BeamcProofs.CertCheck.SegprodGcSite.ri_x86 hri).2.1, hh, fun d hd => ⟨?_, ?_⟩⟩
  · exact (BeamcProofs.CertCheck.SegprodGcSiteDispatch.argsApart_x86 hri d hd).1
  · have hm := BeamcProofs.CertCheck.SegprodGcSiteDispatch.is_arg_reg_mem hd
    rw [(BeamcProofs.CertCheck.SegprodGcSite.regs_of_fields hri).1] at hm
    rw [hh]
    unfold beamc_core.mach.X86_REGS beamc_core.mach.X86_ARGS at hm
    simp [Array.to_slice, Array.make] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The producer's frame, `0` without one. -/
def frameOf (p : mach_verify.segprod.Prod) : Nat :=
  match p.frame with
  | none => 0
  | some f => f.val

/-- The frame a stub's scan reads is the producer's. -/
theorem frameIs_val {p : mach_verify.segprod.Prod} {frame : Std.I64} (h : FrameIs p frame) :
    frame.val = (frameOf p : Int) := by
  unfold frameOf
  cases hp : p.frame with
  | none => rw [h.1 hp]; rfl
  | some f =>
    rw [h.2 f hp]
    show (UScalar.hcast .I64 f).val = (f.val : Int)
    rw [UScalar.hcast_val_eq]
    have e : IScalarTy.I64.numBits = 64 := rfl
    rw [e]; simp only [Int.bmod]
    have : f.val < 2 ^ 32 := by scalar_tac
    split <;> omega

/-- **What a stub's branch asks of the machine**: `Separated`, and `sp` in the process stack. -/
structure StubRoom (P : WProg World) (mabi : MachEv.Abi) (s : MachEv.State World) : Prop where
  sep : MachEv.Separated P.arch mabi s
  low : s.stackLo.toNat ≤ (s.m.regs P.arch.spReg).toNat

/-- The function's frame, at `sp`, ends in the process stack: what the branch to a stub that saves asks. -/
def FrameRoom (P : WProg World) (s : MachEv.State World) : Prop :=
  (s.m.regs P.arch.spReg).toNat + frameOf (P.W s.func).p0 ≤ s.stackTop.toNat

section
variable {thunkOf : Nat → Option MachEv.ThunkKind}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- **Each step inside the stub of the branch at `i` stays.** -/
theorem stub_staysAt (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (hP : OpsOf P) (hS : StubsOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat}
    {sb : mach_verify.segprod.Stub} (hr : RegsAre P.arch (P.W (τ.st i).func).p0)
    (room : StubRoom P mabi (τ.st i)) (high : sb.slots.val ≠ [] → FrameRoom P (τ.st i))
    (falls : FallsAt P τ.st i) (out : ¬ InStub P τ.st i)
    (hin : InLen τ.len (j + 1)) (h : InStubAt P τ.st i j sb) : StaysAt P (τ.st j) (τ.st (j + 1)) := by
  obtain ⟨hij, hat, no⟩ := h
  obtain ⟨cc, l, hop, hst⟩ := id hat
  obtain ⟨hops, hget⟩ := ops_at hP hop
  have hla := BeamcProofs.CertCheck.SegprodGcSiteDispatch.labelsAgree_of (hS.lp _ _ hops)
    (hS.below _ _ hops) (hS.unique _ _ hops)
  have hno := BeamcProofs.CertCheck.SegprodGcSiteDispatch.noLabelNone_of (hS.below _ _ hops)
  have hs : BeamcProofs.CertCheck.SegprodGcStubRun.Steps P.arch mabi P.prog
      (MachEv.abiTable P.arch thunkOf unpack exportOf) P.runtime (fun k => τ.st (i + k)) (j - i + 1) := by
    intro k hk
    have h := τ.step (i + k) (hin.le (by omega))
    rw [← htbl]
    exact ⟨_, h⟩
  obtain ⟨⟨s1, s2, -, -⟩, low⟩ := room
  unfold FrameRoom at high
  have top := (τ.st i).stackTop.isLt
  have key := stub_stays hla hno hr.heap hr.args hst hops (st := fun k => τ.st (i + k)) (J := j - i)
    rfl hget (falls sb hat out)
    (fun hw frame hf => by
      have e := frameIs_val hf
      have := high hw
      simp only [Nat.add_zero, hr.sp]
      omega)
    (fun hw frame hf => by
      have e := frameIs_val hf
      have := high hw
      simp only [Nat.add_zero, hr.sp]
      rcases s2 with h | h
      · exact .inl (by omega)
      · exact .inr (by omega))
    hs (by omega) (fun m h1 h2 => no (i + m) (by omega) (by omega))
  have e1 : i + (j - i) = j := by omega
  have e2 : i + (j - i + 1) = j + 1 := by omega
  simp only [e1, e2] at key
  unfold StaysAt
  rw [htbl]
  rcases key with k | ⟨c, hc, q⟩
  · exact .inl k
  · refine .inr ⟨c, hc, ?_⟩
    rcases q with rfl | rfl | rfl
    · exact ⟨.inl rfl, nofun⟩
    · exact ⟨.inr (.inl rfl), nofun⟩
    · exact ⟨.inr (.inr (.inr (.inl rfl))), nofun⟩

/-- **`AheadStay.StubStays` at a macro step's start**, from `StubRoom` there: no step to the stub's `Jcc` moves a
register or the memory. -/
theorem stubStays_of {R : WRun P mabi} (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
    (hP : OpsOf P) (hS : StubsOf P)
    (hr : ∀ g ops, P.prog.funcs[g]? = some ops → RegsAre P.arch (P.W g).p0) {k : Nat}
    (room : StubRoom P mabi (R.T.st k))
    (high : ∀ i sb, k ≤ i → (∃ q, R.T.st i = movePc (R.T.st k) q) → InLen R.T.len (i + 1) →
      AtStub P (R.T.st i) sb → sb.slots.val ≠ [] → FrameRoom P (R.T.st i))
    (falls : ∀ i sb, k ≤ i → (∃ q, R.T.st i = movePc (R.T.st k) q) → InLen R.T.len (i + 1) →
      AtStub P (R.T.st i) sb → GoesOnAt (P.W (R.T.st i).func).mf.ops.val (R.T.st i).m.pc sb.back)
    (out : ∀ i sb, k ≤ i → (∃ q, R.T.st i = movePc (R.T.st k) q) → InLen R.T.len (i + 1) →
      AtStub P (R.T.st i) sb → ¬ InStub P R.T.st i) :
    StubStays R k := by
  rintro i sb hki ⟨q, hq⟩ m h hm
  have hlt : i < m := h.1
  have hat : AtStub P (R.T.st i) sb := h.2.1
  have hi : InLen R.T.len (i + 1) := hm.le (by omega)
  obtain ⟨_, _, hop, -⟩ := id hat
  have rm : StubRoom P mabi (R.T.st i) := by
    rw [hq]
    exact ⟨room.sep, room.low⟩
  exact stub_staysAt (τ := trajOf R) htbl hP hS (hr _ _ (ops_at hP hop).1) rm
    (high i sb hki ⟨q, hq⟩ hi hat)
    (fun sb' hat' _ => falls i sb' hki ⟨q, hq⟩ hi hat') (out i sb hki ⟨q, hq⟩ hi hat) hm h

end

end BeamcProofs.RouteB.Checker.StubStays
