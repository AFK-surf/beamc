import BeamcProofs.RouteB.Checker.CallHomes
import BeamcProofs.RouteB.Checker.KeptStep
import BeamcProofs.RouteB.Checker.PlainLand
import BeamcProofs.RouteB.Checker.StubRun

/-!
# What the steps of the run owe, from the run itself (`FollowRun.StepsOwe`; WHOLE-STEP, LV)

The fields of `StepFacts` that hold at every position of a run whose steps are known so far (`SoFar`), read off
`StoreRun.hereAll`: the frames, the stack limit and the memory's regions at every running position.

* `regions_run`: a function entered at its first op has its entry regions (`EntryRegions`): the return address above SP
  is the innermost link of the frame chain (`FrInv.chain`), the limit is at or below the entry slot (`ProbeInv.entry`)
  and the guard below it (`ProbeInv.floor`); at op `0` the frame is down, so the entry slot is SP;
* `keep_run`: a step that stays keeps the pending callers (`KeptStep.keeps_stay`, between the two positions' frames);
* `slots_run`: one that is no collection's leaves their slot roots as they are (`KeptStep.slots_stay`);
* `raise_run`: `StepFacts.raise` but for the producer's propagation code (RAISE-PROP-CODE);
* `homes_run`: at a `.call` step the callee-saved registers' homes hold the entry words (`CallHomes.homes_call`).

`ExitFacts.next` is `PlainLand.next_run`.
-/

namespace BeamcProofs.RouteB.Checker.StepsRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.AheadStay (KeepsCallers KeepsSlots NoMove StaysAt)
open BeamcProofs.RouteB.Checker.CutBoot (EntryRegions entryRegions_at)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.RunFrames (entrySlot_down)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StoreRun (RunHere StubStore hereAll store_run)
open BeamcProofs.RouteB.Checker.WalkPos (running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow}
  {sigs : Sigs} {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool} {cert : MachRel.Cert}

/-- **The entry regions of a function at its first op**, from what holds there of the run. -/
theorem regions_here (S : ProgStat P abiReal row sigs) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) {s : MachEv.State World} (R : RunHere P dep s) (hg : s.func < P.nfun)
    (pc : s.m.pc = 0) : EntryRegions (P.X s.func) s (s.m.regs P.arch.spReg) s.proc.ctxAddr := by
  have ea : (P.X s.func).arch = MachEv.Arch.x86 := (S.shared _ hg).1.trans x86
  have ep : (P.X s.func).prog = P.prog := (S.shared _ hg).2.1
  have G := S.fn _ hg
  have es := entrySlot_down (prog := P.prog) (s := s) (dep := dep) (by rw [pc]; exact cs.run.depth.entry _)
  have top := R.frames.chain.top
  have lo := R.probe.floor
  have li := R.probe.entry
  rw [es] at top li
  have w := G.window
  rw [x86] at w
  have h := entryRegions_at (X := P.X s.func) (s0 := s) (by rw [ea]; exact top) lo (by rw [ea]; exact li)
    (by rw [ea]; exact R.heap.sep) (by rw [ep]; exact R.off) w.1 (by rw [ea]; exact w.2) (by rw [ea]; decide) G.mabi
  rw [ea] at h
  rw [x86]
  exact h

/-- **`StepFacts.regions`**, at every running position of a run from the boot. -/
theorem regions_run {mabi : MachEv.Abi} (real : mabi = abiReal) (b : Boot P mabi cert s0 σ0)
    (S : ProgStat P mabi row sigs) (G : ∀ g, g < P.nfun → MoveStat P g) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (stub : StubStore P dep σ0 s0) {τ : Traj (edgeW P mabi) s0} (so : SoFar σ0 τ) {n : Nat} (hin : InLen τ.len n)
    {f : Nat} (hf : f < P.nfun) (func : (τ.st n).func = f) (pc : (τ.st n).m.pc = 0)
    (run : (τ.st n).outcome = .running) :
    EntryRegions (P.X f) (τ.st n) ((τ.st n).m.regs P.arch.spReg) (τ.st n).proc.ctxAddr := by
  subst real func
  exact regions_here S cs x86 (hereAll b S G cs x86 frame stub so hin run) hf pc

/-- **`StepsOwe.keep`**, along a run from the boot. -/
theorem keep_run {mabi : MachEv.Abi} (real : mabi = abiReal) (b : Boot P mabi cert s0 σ0)
    (S : ProgStat P mabi row sigs) (G : ∀ g, g < P.nfun → MoveStat P g) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (stub : StubStore P dep σ0 s0) {τ : Traj (edgeW P mabi) s0} (so : SoFar σ0 τ) :
    ∀ m, InLen τ.len (m + 1) → StaysAt P (τ.st m) (τ.st (m + 1)) → KeepsCallers P mabi (τ.st m) (τ.st (m + 1)) := by
  subst real
  intro m hin q
  have hm : InLen τ.len m := hin.le (Nat.le_succ m)
  have h : MachEvStep P.arch abiReal P.prog P.tbl P.runtime (τ.st m) (τ.ev m) (τ.st (m + 1)) := τ.step m hin
  have runs : ∀ k, k ≤ m → ((upto τ m hm).st k).outcome = .running := fun k hk =>
    running_of_step (τ := τ) (hin.le (Nat.succ_le_succ hk))
  have R := hereAll b S G cs x86 frame stub so hm (runs m (Nat.le_refl m))
  exact KeptStep.keeps_stay S cs x86 R (hereAll b S G cs x86 frame stub so hin (KeptStep.running_stay h q))
    (store_run (τ := upto τ m hm) b S G cs x86 frame stub (inLen_upto m) (Nat.le_refl m) runs (so.cut hm)
      (so.before m hin) R) h q

/-- **`StepsOwe.slots`**, along a run from the boot. -/
theorem slots_run {mabi : MachEv.Abi} (real : mabi = abiReal) (b : Boot P mabi cert s0 σ0)
    (S : ProgStat P mabi row sigs) (G : ∀ g, g < P.nfun → MoveStat P g) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (stub : StubStore P dep σ0 s0) {τ : Traj (edgeW P mabi) s0} (so : SoFar σ0 τ) :
    ∀ m, InLen τ.len (m + 1) → StaysAt P (τ.st m) (τ.st (m + 1)) → NoMove P (τ.st m) →
      KeepsSlots P mabi (τ.st m) (τ.st (m + 1)) := by
  subst real
  intro m hin q nm
  have hm : InLen τ.len m := hin.le (Nat.le_succ m)
  have h : MachEvStep P.arch abiReal P.prog P.tbl P.runtime (τ.st m) (τ.ev m) (τ.st (m + 1)) := τ.step m hin
  have runs : ∀ k, k ≤ m → ((upto τ m hm).st k).outcome = .running := fun k hk =>
    running_of_step (τ := τ) (hin.le (Nat.succ_le_succ hk))
  have R := hereAll b S G cs x86 frame stub so hm (runs m (Nat.le_refl m))
  exact KeptStep.slots_stay S cs x86 R
    (store_run (τ := upto τ m hm) b S G cs x86 frame stub (inLen_upto m) (Nat.le_refl m) runs (so.cut hm)
      (so.before m hin) R) h q nm

/-- **The raising row, the pending exit and the recorded trace of `RaiseSite`** at a `CallRt Raise` of a running
function; `prop` and `callers` are the producer's (RAISE-PROP-CODE). -/
theorem raise_run {mabi : MachEv.Abi} (real : mabi = abiReal) (S : ProgStat P mabi row sigs) {g : Nat}
    {s s' : MachEv.State World} {n : U32} (hf : s.func = g) (hop : P.prog.opAt g s.m.pc = some (.CallRt .Raise n))
    (quiet : s.proc.pendingExit = none)
    (prop : ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat) (l : U32), pcs.length ∈ P.ulens ∧
      P.prog.funcs[s.func]? = some ops ∧ CutUnwind.PropCode P.arch P.prog s.func ops pcs ∧
      pcs[0]? = some (s.m.pc + 1) ∧ ops[s.m.pc + 1]? = some (.Jmp l))
    (callers : ∀ fr ∈ s.frames, CutUnwind.LocalCheckOrLabel P fr.func (fr.retOp - 1) ∨
      ∃ L' ∈ P.ulens, CutUnwind.PropSite P.arch P.prog L' fr ∧ CutUnwind.RetSite P fr.func fr.retOp) :
    RaiseClause.RaiseSite P mabi g s s' := by
  subst real
  obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
  refine ⟨⟨.rt .Raise, ?_, (by rintro (h | h | h) <;> cases h), ?_, ?_, ?_, fun h => absurd h ?_⟩, prop,
    quiet, callers, ⟨.nil, rfl⟩⟩
  · unfold MachEv.AbiTable.calleeAt
    rw [hop]
  · rw [htbl]; rfl
  · rw [htbl]; rfl
  · rw [htbl]; rfl
  · rw [htbl]
    have nb := fun j => MachEv.abiTable_noBuffer_except (W := World) P.arch thunkOf unpack exportOf (.rt .Raise) s.m j
      nofun nofun nofun
    exact MachEv.AbiRow.not_touchesBuf (fun j => (nb j).1) (by rw [(nb 0).2]; exact Nat.zero_le _)

/-- **`StepFacts.homes`** at a position of the traversal where the invariant holds. -/
theorem homes_run {mabi : MachEv.Abi} (R0 : BeamcProofs.SsaSym.W.Reads) (S : ProgStat P mabi row sigs)
    (G : ∀ g, g < P.nfun → MoveStat P g) (x86 : P.arch = MachEv.Arch.x86)
    (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val) {g c k0 i : Nat} (hg : g < P.nfun)
    {π : Nat → Nat} {eC : Nat → BitVec 64} {pin : BeamcProofs.CertCheck.CutWalk.EntryPin} {σs : State World}
    {σt : MachEv.State World}
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs σt)
    {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hk : P.kind g p i = .call) :
    ∀ r ∈ P.arch.csrs, Callee.homeCsr P.arch P.prog σt r = eC r := by
  have hl : i + 1 < p.shape.len := by
    have h1 := hx.2.1
    by_contra h
    exact (lastNoCall_of S.trace g p hp).1 (by rw [show p.shape.len - 1 = i by omega]; exact hk)
  have F := S.fn g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H⟩ :=
    CallClause.call_here R0 CutStepGlue.gcGrows (S.facts g hg) F.table S.trace F.segs hI hp hx hl hk
  exact CallHomes.homes_call x86 S.shared hg F (G g hg) S.call.fc (frame g hg) H R0 CutStepGlue.gcGrows

end BeamcProofs.RouteB.Checker.StepsRun
