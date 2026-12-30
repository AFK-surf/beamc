import BeamcProofs.RouteB.Checker.GcStubRun
import BeamcProofs.RouteB.Checker.StubInside
import BeamcProofs.RouteB.Checker.StubStays
import BeamcProofs.RouteB.Checker.StubStill

/-!
# `StubStays` on the followed run (T6, WHOLE-STEP; LV, x86-64)

`stubStays_run` gives `StubStays.stubStays_of` its premises from the run:

* `room` and, at a branch to a stub that saves, `high`: the frames and the stack limit at the branch (`RunHere`). A stub
  that saves has a `Store` off SP before its call, where the frame is up (`CodeStatic.spStore`), and no op from the
  branch to it moves the frame (`up_of_saves`), so the frame is up at the branch;
* `falls` and `out`: the walk's position at the branch, of a run that is followed up to it (`SoFar.before`).
-/

namespace BeamcProofs.RouteB.Checker.StubStaysRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodGcStub (ScanStep scan0)
open BeamcProofs.CertCheck.SegprodGcStubMach (scan_saves_prefix)
open BeamcProofs.CertCheck.SegprodGcStubTrack (scan_sp_called)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AheadStay (StubStays)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBootRun
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GcStubRun (StubStat)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroStub
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.RunFrames (entrySlot entrySlot_up)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere)
open BeamcProofs.RouteB.Checker.StubBounds (falls_of_pos)
open BeamcProofs.RouteB.Checker.StubInside (stubsOf_prog)
open BeamcProofs.RouteB.Checker.StubStays
open BeamcProofs.RouteB.Checker.StubStill (scanned_of)
open BeamcProofs.RouteB.Checker.WalkPos (running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.Top (Traj InLen DepthKeeping)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## A stub that saves is branched to with the frame up -/

section Static
variable {prog : MachEv.Prog} {tbl : MachEv.AbiTable World} {dep : Nat → Nat → Bool}
  {fl : Nat → Nat → beamc_core.mach.Cond → Bool} {p : mach_verify.segprod.Prod}
  {mf : BeamcCore.Mach.mach.PhysMachFunction} {frame : I64} {g : Nat}

/-- **The frame along a stub's scan**: until the stub's call the depth stays what it was at the scan's start, and once a
register is saved the frame is up there. -/
theorem depth_scan (cs : CodeStatic prog tbl dep fl) (code : prog.funcs[g]? = some mf.ops.val)
    (sp : p.ri.sp.val = 4) {i0 : Usize} {y : mach_verify.segprod.StubScan}
    (h : Relation.ReflTransGen (ScanStep p mf frame) (scan0 i0) y) :
    (y.called = false → dep g y.i.val = dep g i0.val) ∧ (y.saves.val ≠ [] → dep g i0.val = true) := by
  induction h with
  | refl => exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | @tail a b _ hs ih =>
    have back : b.called = false → a.called = false := fun hb => by
      cases ha : a.called with
      | false => rfl
      | true => rw [(scan_sp_called (.single hs) ha).1] at hb; cases hb
    have same : b.saves = a.saves → (b.saves.val ≠ [] → dep g i0.val = true) := fun e h => ih.2 (e ▸ h)
    obtain ⟨-, op, hop, hso⟩ := hs
    have hat : prog.opAt g a.i.val = some op := by
      simp only [MachEv.Prog.opAt, code, Option.bind_eq_bind, Option.bind_some]
      exact hop
    have next : DepthKeeping op → b.i.val = a.i.val + 1 → b.called = false → dep g b.i.val = dep g i0.val :=
      fun k e hb => by rw [e, cs.run.depth.next g _ op hat k, ih.1 (back hb)]
    cases op with
    | Label x =>
      obtain ⟨-, keep, e, -⟩ := hso
      exact ⟨next (by simp [DepthKeeping]) e, same keep.saves⟩
    | MovRR d s =>
      obtain ⟨-, -, keep, e, -⟩ := hso
      exact ⟨next (by simp [DepthKeeping]) e, same keep.saves⟩
    | MovRI d imm =>
      obtain ⟨-, -, -, -, -, -, -, -, -, hsv, -, e, -⟩ := hso
      exact ⟨next (by simp [DepthKeeping]) e, same hsv⟩
    | Store src base off =>
      obtain ⟨hcl, hbase, -, -, -, -, -, -, -, -, -, -, -, -, e, -⟩ := hso
      refine ⟨next (by simp [DepthKeeping]) e, fun _ => ?_⟩
      rw [← ih.1 hcl]
      exact (cs.spStore g _ _ _ _ hat (by rw [hbase]; exact sp)).1
    | Load dst base off =>
      obtain ⟨hcl, -, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hso
      exact ⟨fun hb => absurd ((back hb).symm.trans hcl) (by simp), same hsv⟩
    | CallRt sym safepoint =>
      obtain ⟨-, -, hcl, -, -, -, -, -, -, -, hsv, -⟩ := hso
      exact ⟨fun hb => absurd (hb.symm.trans hcl) (by simp), same hsv⟩
    | GrowStack fr =>
      obtain ⟨-, hcl, -, -, -, -, -, -, -, hsv, -⟩ := hso
      exact ⟨fun hb => absurd (hb.symm.trans hcl) (by simp), same hsv⟩
    | Jmp label =>
      obtain ⟨hcl, -, -, -, -, -, -, -, hsv, -⟩ := hso
      exact ⟨fun hb => absurd ((back hb).symm.trans hcl) (by simp), same hsv⟩
    | _ => exact hso.elim

/-- **At a branch to a cold stub that saves a register the frame is up.** -/
theorem up_of_saves (cs : CodeStatic prog tbl dep fl) (code : prog.funcs[g]? = some mf.ops.val)
    (sp : p.ri.sp.val = 4) (lp : LP mf p.label_pos) (below : LabelsBelow mf) {k : Nat} {cc : beamc_core.mach.Cond}
    {l : U32} (hk : mf.ops.val[k]? = some (.Jcc cc l)) {sb : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some sb)) (saves : sb.slots.val ≠ []) : dep g k = true := by
  obtain ⟨frame, i0, scE, Sc⟩ := scanned_of hst
  obtain ⟨pos0, hpos, hnp, hi0⟩ := Sc.at_
  have e0 : labelAt p l = pos0.val := by
    unfold labelAt
    rw [hpos]
  have lab : LabelAt mf.ops.val l pos0.val := by
    rw [← e0]
    refine labelPosOK_of_lp lp below l ?_ (cs.step.label g _ k l code (.inr ⟨cc, hk⟩))
    rw [e0]
    exact fun e => hnp (UScalar.eq_of_val_eq e)
  have ei : i0.val = pos0.val + 1 := by
    have h := UScalar.add_equiv pos0 1#usize
    rw [hi0] at h
    simp at h
    omega
  have hat : prog.opAt g pos0.val = some (.Label l) := by
    simp only [MachEv.Prog.opAt, code, Option.bind_eq_bind, Option.bind_some]
    exact lab
  have d := (depth_scan cs code sp Sc.run).2 fun h => saves (by rw [Sc.slots, h]; rfl)
  rw [ei, cs.run.depth.next g _ _ hat (by simp [DepthKeeping]), cs.run.depth.jcc g k cc l _ _ code hk lab] at d
  exact d

end Static

/-! ## On the run -/

section Run
variable {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}
  {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}

/-- **The stack at a running position** (`StubRoom`). -/
theorem room_here (x86 : P.arch = MachEv.Arch.x86) (cs : CodeStatic P.prog P.tbl dep fl)
    {s : MachEv.State World} (R : RunHere P dep s) : StubRoom P abiReal s := by
  have w := R.probe.window cs.probe
  refine ⟨by rw [x86]; exact R.heap.sep, ?_⟩
  rw [x86]
  unfold entrySlot at w
  split at w <;> omega

/-- **At a branch to a stub that saves the frame lies in the process stack** (`FrameRoom`). -/
theorem high_here (S : ProgStat P abiReal row sigs) (x86 : P.arch = MachEv.Arch.x86)
    (cs : CodeStatic P.prog P.tbl dep fl) (H : ∀ g, g < P.nfun → StubStat P g)
    (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val) {s : MachEv.State World}
    (R : RunHere P dep s) {sb : mach_verify.segprod.Stub} (hat : AtStub P s sb) (saves : sb.slots.val ≠ []) :
    FrameRoom P s := by
  obtain ⟨cc, l, hop, hst⟩ := hat
  obtain ⟨hops, hget⟩ := ops_at S.prod.ops hop
  have hg := S.all _ _ hops
  have sp := (S.fn _ hg).ri.1
  rw [x86] at sp
  have up := up_of_saves cs hops sp (S.lp _ hg) (S.below _ hg) hget hst saves
  have top := R.frames.chain.top
  rw [entrySlot_up up, frame _ hg] at top
  have le : StubStays.frameOf (P.W s.func).p0 ≤ (P.W s.func).mf.frame_size.val := by
    unfold StubStays.frameOf
    cases h : (P.W s.func).p0.frame with
    | none => exact Nat.zero_le _
    | some f => exact (H _ hg).frame f h
  unfold FrameRoom
  rw [x86]
  omega

/-- **`StubStays` from a running position `k` of the followed run**, for any prophecies. `here`: what holds at every
running position (`StoreRun.hereAll`). -/
theorem stubStays_run (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) abiReal row sigs)
    (x86 : P.arch = MachEv.Arch.x86) (cs : CodeStatic P.prog P.tbl dep fl) (H : ∀ g, g < P.nfun → StubStat P g)
    (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val) {τ : Traj (edgeW P abiReal) s0}
    (so : SoFar σ0 τ) (here : ∀ n, InLen τ.len n → (τ.st n).outcome = .running → RunHere P dep (τ.st n)) {k : Nat}
    (hin : InLen τ.len k) (run : (τ.st k).outcome = .running) : StubStays (selfRun τ) k := by
  have S0 : ProgStat P abiReal row sigs := S P.cm P.ma P.pw
  have S1 : ProgStat (selfProg τ) abiReal row sigs := S _ _ _
  obtain ⟨_, _, _, htbl⟩ := S1.tbl
  have R := room_here x86 cs (here k hin run)
  have out : ∀ i sb, InLen τ.len (i + 1) → AtStub P (τ.st i) sb → ¬ InStub P τ.st i := fun i sb hi hat =>
    branch_out (hi.le (Nat.le_succ i)) so.stub hat
  refine stubStays_of (R := selfRun τ) htbl S1.prod.ops (stubsOf_prog S1)
    (fun g ops h => ?_) ⟨R.sep, R.low⟩ (fun i sb _ _ hi hat saves => ?_) (fun i sb _ _ hi hat => ?_)
    fun i sb _ _ hi hat => out i sb hi hat
  · have r := regsAre_x86 (H g (S0.all g ops h)).regs
    show RegsAre P.arch (P.W g).p0
    rw [x86]
    exact r
  · exact high_here S0 x86 cs H frame (here i (hi.le (Nat.le_succ i)) (running_of_step (τ := τ) hi)) hat saves
  · obtain ⟨_, -, -, pos⟩ := so.before i hi
    exact falls_of_pos S0.prod (fun g hg => (S0.fn g hg).table) (fun g ops h => S0.lp g (S0.all g ops h))
      (fun g ops h => S0.below g (S0.all g ops h)) (τ := upto τ i (hi.le (Nat.le_succ i))) (inLen_upto i)
      (pos i (Nat.le_refl i)) (out i sb hi hat) hat

end Run

end BeamcProofs.RouteB.Checker.StubStaysRun
