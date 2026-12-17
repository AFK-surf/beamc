import BeamcProofs.RouteB.Checker.Callee
import BeamcProofs.RouteB.Checker.CalleeCallPost

/-! # CALLEE-REAL-WITNESS (a): the per-function obligations from the cut walk (LV)

`CalleeObligations` (P1, `Callee.lean`) asks five things of each function's checked walk. The walk
itself (`CertCheck/CutInv.lean` `CutWalk.Inv` and its step lemmas) lives on the #1663 line, which is
not yet on main (join: P3 rebases `feat/p3-preamble-chain` after #1871, LV rebases #1663 on top).
Until then the walk enters here through `WalkSpec`: a predicate `InWalk` (a state of its function's
checked walk) and one lemma per obligation, each naming the #1663-line theorem that proves it (or,
where none exists yet, its open row). The join instantiates `WalkSpec` with
`InWalk t := ∃ X …, X.func = t.func ∧ CutWalk.Inv X … t` (`CertCheck/CalleePre.lean` `InWalk`,
`a7fcaeceb`).

* `Pre t := t.entered = true ∧ InWalk t` and `WalkAt s t := InWalk t ∧ (CallSite t → t.entered)`
  are `CalleePre.CallerPre` / `WalkAtOf`; `pre` is `CalleePre.pre_of_walkAt` (proved).
* `calleeObligations_of_walkSpec`: a `WalkSpec` gives `CalleeObligations` with that `Pre` / `WalkAt`.
-/

namespace BeamcProofs.RouteB.Checker.CalleeWalkSpec

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable W} {runtime : Runtime W}

/-- What a call site has of the machine (`CALLPOST`'s premises): the frame entered, the machine
separated (`Separated`, `XExtraPlaced`), SP inside the stack. -/
def SiteMach (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (t : State W) : Prop :=
  t.entered = true ∧ Separated arch abi t ∧ XExtraPlaced abi t ∧
    (t.m.regs arch.spReg).toNat ≤ t.stackTop.toNat ∧
    RootsInStack arch prog t ∧ CurRootsInStack arch prog t.m.pc t

/-- The caller's `Pre` (`CalleePre.CallerPre`, with `CALLPOST`'s machine facts). -/
def PreOf (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (InWalk : State W → Prop) (t : State W) : Prop :=
  SiteMach arch abi prog t ∧ InWalk t

/-- The callee's `WalkAt` (`CalleePre.WalkAtOf` at `site := CallSite prog tbl`): its walk, and the
site's machine facts at its own call sites. -/
def WalkAtOf (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable W)
    (InWalk : State W → Prop) (_s t : State W) : Prop :=
  InWalk t ∧ (CallSite prog tbl t → SiteMach arch abi prog t)

/-- **The walk's side of the callee obligations.** Each field is one row of the CALLEE source table
(owner and proving theorem in #1663's body). -/
structure WalkSpec (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) (runtime : Runtime W) (row : AbiRow)
    (Up : State W → State W → Bool) where
  /-- A state of its function's checked cut walk (`CalleePre.InWalk`). -/
  InWalk : State W → Prop
  /-- `entry`: the call edge starts the callee's walk at its entry cut and has kept the caller
  (LV: `StartOb` at the entry cut + `CallPost`). -/
  entry : ∀ {s s₁}, CallSite prog tbl s → PreOf arch abi prog InWalk s → MachEvStep arch abi prog tbl runtime s [] s₁ →
    CalleeInv arch abi prog Up (WalkAtOf arch abi prog tbl InWalk) s s₁
  /-- `own`: a callee edge that is no call and keeps the frames keeps the walk (LV `inv_step`; V2
  `cohAt_gcStep`, `CallGeo.ten` chaining; P3 `GcMach`; C2). -/
  own : ∀ {s t tr t'}, CalleeInv arch abi prog Up (WalkAtOf arch abi prog tbl InWalk) s t → PreOf arch abi prog InWalk s →
    ¬ CallSite prog tbl t → MachEvStep arch abi prog tbl runtime t tr t' → t'.frames = t.frames →
    CalleeInv arch abi prog Up (WalkAtOf arch abi prog tbl InWalk) s t'
  /-- `call`: an inner call keeps the walk (P1 rule 6 `barrier_cohAt`; `CallGeo`). -/
  call : ∀ {s t t₁ tr t'}, CalleeInv arch abi prog Up (WalkAtOf arch abi prog tbl InWalk) s t → PreOf arch abi prog InWalk s →
    CallSite prog tbl t → MachEvStep arch abi prog tbl runtime t [] t₁ →
    Run arch abi prog tbl runtime t₁ tr t' → BackAt t t' → CallBack arch abi prog row t t' →
    StackLim abi t t' → Outcome arch prog abi t' →
    WalkAtOf arch abi prog tbl InWalk s t' ∧ CallGeo arch abi prog row s t ∧ Up s t = true ∧ Up s t' = true
  /-- `exit`: the return edge (C1 `ExitGeo`, rule 11 `exit_ok`; LV exit glue → `MachEv.Ends`). -/
  exit : ∀ {s t tr t'}, CalleeInv arch abi prog Up (WalkAtOf arch abi prog tbl InWalk) s t → PreOf arch abi prog InWalk s →
    MachEvStep arch abi prog tbl runtime t tr t' → t'.frames = s.frames → t'.m.pc = s.m.pc + 1 →
    Up s t = false ∧ ExitGeo arch prog s t ∧ Outcome arch prog abi t'

/-- **(a)**: the walk's side gives the per-function callee obligations, with `Pre` / `WalkAt` the
cut walk's (`pre` is the packaging, `CalleePre.pre_of_walkAt`). -/
theorem calleeObligations_of_walkSpec {row : AbiRow} {Up : State W → State W → Bool}
    (ws : WalkSpec arch abi prog tbl runtime row Up) :
    CalleeObligations arch abi prog tbl runtime row (PreOf arch abi prog ws.InWalk) Up
      (WalkAtOf arch abi prog tbl ws.InWalk) where
  entry := ws.entry
  pre := fun inv _ hs => ⟨inv.2.2.2 hs, inv.2.2.1⟩
  own := ws.own
  call := ws.call
  exit := ws.exit

/-- `Pre` gives `entered` (`frameInv_of_obligations`'s `preEn`). -/
theorem preEn_of {InWalk : State W → Prop} (s : State W) (h : PreOf arch abi prog InWalk s) :
    s.entered = true := h.1.1


/-- **`CALLPOST` from `Pre`**: at a call edge out of a caller meeting `Pre`, the pushed frame and
`SoFar` at the callee's entry, given the call roles, the `ctx` layout and that the program's register
roots are CSRs. -/
theorem callPost_of_pre {InWalk : State W → Prop} {s s₁ : State W}
    (roles : BeamcProofs.RouteB.Checker.CalleeCallPost.CallRoles arch) (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s [] s₁) (pre : PreOf arch abi prog InWalk s)
    (hlimX : ∀ j, j < abi.xRegs → BeamcProofs.Sim.F0.Apart8
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .stackLimit))
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff (.xReg j))))
    (hcr : ∀ g k r, FLoc.reg r ∈ (prog.stackRoots g k).getD [] → r ∈ arch.csrs) :
    s₁.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames ∧ SoFar arch abi prog s s₁ := by
  obtain ⟨⟨sen, sep, xp, htop, rs, crs⟩, -⟩ := pre
  exact BeamcProofs.RouteB.Checker.CalleeCallPost.callPost roles site e sen sep xp htop hlimX
    (BeamcProofs.RouteB.Checker.CalleeCallPost.roots_call roles rs crs hcr)

end BeamcProofs.RouteB.Checker.CalleeWalkSpec
