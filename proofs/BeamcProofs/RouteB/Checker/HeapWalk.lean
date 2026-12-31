import BeamcProofs.CertCheck.HeapMove
import BeamcProofs.CertCheck.ZonesIn
import BeamcProofs.RouteB.Checker.HeapRun

/-!
# The machine's heap register at an accepted walk step (HEAP-RUN; LV)

`HeapRun.HeapMoves` of a machine step whose reads are those of an accepted iteration of a write kind
(`HeapMove.iter_heapWord`): the zones of the walk are the machine's (`ZonesIn`: the allocation zone lies between the
young generation's start and the heap limit), and the register was word-aligned before the step.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.HeapWalk

open BeamcCore.CertCheck
open BeamcProofs.Sim
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.HeapRun (HeapHere HeapMoves)
open BeamcProofs.CertCheck.ZonesIn (ZonesIn)
open BeamcProofs.CertCheck.Walk

variable {World : Type} {arch : MachEv.Arch} {abi : MachEv.Abi}

/-- The allocation zone of a walk at the machine state `s` lies in the young generation, below the heap limit. -/
theorem zone_bounds {s : MachEv.State World} {Zn : BeamcProofs.CertCheck.Region.Zones} (zi : ZonesIn abi s Zn) :
    ∀ a w, Zn.alloc a w →
      s.proc.youngLo.toNat ≤ a ∧ a + w ≤ (MachEv.ctxWord abi s .heapLimit).toNat := by
  intro a w hz
  obtain ⟨t, h1, -, ha⟩ := zi.alloc
  obtain ⟨-, l, u⟩ := ha a w hz
  exact ⟨le_trans h1 l, u⟩

set_option maxHeartbeats 1000000 in
/-- **`HeapMoves` of the machine step at an accepted iteration** of a write kind. `hR` / `hR'`: the walk reads the
machine's heap register before and after the step (`CutInv.seen` changes the return register only). -/
theorem heapMoves_iter {P : WEnv → Prop} (hP : FrameStable P) {R R' : Reads} {s s' : MachEv.State World}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {hv : HeapView} {cm : Nat → Nat → Option Memory}
    {ma : BeamcProofs.SsaSym.W.Openings} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    (zi : ZonesIn abi s Zn) (al8 : (s.m.regs arch.heapReg).toNat % 8 = 0)
    {st st' : certcheck_mach.MState} (hname : st.heap_reg.val = arch.heapReg)
    (hreg : st.heap_reg ≠ ssa_sym.sym.NONE)
    (hR : R.reg arch.heapReg = s.m.regs arch.heapReg) (hR' : R'.reg arch.heapReg = s'.m.regs arch.heapReg)
    (sg : opt_verify.seg.Segment) (choices : Slice U32) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body sg choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : sg.steps.val[cur.step.val]? = some stp)
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar') (sia : InArena (ar', st'))
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    (kind : stp.kind = .Stutter ∨ stp.kind = .Join ∨ stp.kind = .Float)
    (eff : ∀ {Zn} A S, ((A, S) = (ar, st) ∨ ∃ cond c, certcheck_mach.subst ar st cond = ok (c, A, S)) →
      ∀ E ρ φ, BeamcProofs.CertCheck.Coh.Coh Zn R A S E ρ φ → P E →
      StepEffect (wArena A) E R R' (alloc.vec.Vec.deref stp.writes).val)
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes))
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena ar) (alloc.vec.Vec.deref stp.writes).val →
      BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm R st)
    (failR : ∀ p, ev' = certcheck_mach.Ev.Fails cur.step p true → R' = R)
    (hH : BeamcProofs.CertCheck.YoungBelowHeap0.HeapRegFrom ar st) : HeapMoves arch abi s s' := by
  have w := BeamcProofs.CertCheck.HeapMove.iter_heapWord hP R R' sg choices stp h hstp c fa sia nnv nobad kind
    eff swf cmp failR hH hreg (MachEv.ctxWord abi s .heapLimit).isLt (zone_bounds zi)
  rw [hname, hR, hR'] at w
  rcases w with e | ⟨_, hle, u, m⟩
  · exact .inl e
  · exact .inr ⟨hle, u, m.trans al8⟩

end BeamcProofs.RouteB.Checker.HeapWalk
