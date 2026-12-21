import BeamcProofs.CertCheck.SegprodDispatch
import BeamcProofs.CertCheck.SegprodGcSite

/-!
# E2 `SegSound`, the `Gc` branch (G7)

`SegprodDispatch.segSound` covers the `Float` steps. This file is its `Gc` branch: a `Gc` step the
producer pushed, given the machine's step at that point, is a `GcSite` (`GcMachProd`), which
`gcMach_of_site` turns into `WalkGcStep.GcPrem`'s `GcMach`.

* `segSound_gc_callRt`: an inline `CallRt Yield | GcAlloc` (origin `stepped`): `e2_gcCallRt` and
  `gcSite_collect`. The step's own `Gc` fields are what the walk sees (`kind = Gc sp roots kept
  room`); `Reg NONE ∉ roots` (the checker's `roots_ok`, `roots_ok_noNone`) rules out the refused
  cases of `e2_gcCallRt` (not `Framed`, safepoint index out of range), so the safepoint row exists
  and every root is a `RootOf` it.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodGcDispatch

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodGcInline
open BeamcProofs.CertCheck.SegprodGcSite
open BeamcProofs.CertCheck.GcMachProd
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.CertBridge (MfIn)
open BeamcProofs.CertCheck.SegprodTrace (Call)

variable {W : Type}

set_option maxHeartbeats 1000000 in
/-- **`segSound_gc_callRt`** (E2, T6 inline): a `Gc{safepoint, roots, kept, room}` step pushed by a
`one_op` call on `CallRt Yield | GcAlloc` at the machine's `pc` is a `GcSite` of the machine's
collecting step, in any well-formed checker arena extending the call's. `kept` is empty, the
stack offset unchanged, no writes. Named premises: the row (`RowSat`, collecting, resuming at the
next op, writing no slot), `MfIn`, `safepoint ≠ NONE` and `Reg NONE ∉ roots` (checker), and
`gcSite_collect`'s `pin` / `heapZone` / `homeKeep` / zones. -/
theorem segSound_gc_callRt {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    {sym : beamc_core.mach.RtSym} {safepoint : U32} (hop : c.op = .CallRt sym safepoint)
    (hs : GcSym sym)
    {sp0 room : U32} {roots kept : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : kind = .Gc sp0 roots kept room) :
    sp0 = safepoint ∧ kept.val = [] ∧ room = 0#u32 ∧ ws.val = [] ∧ c.sp' = c.sp ∧
      BeamcProofs.CertCheck.AddSound.Grows c.arB c.arA ∧
      ∀ {abi : Abi} {P : Prog} {runtime : BeamcProofs.Spec.Runtime W}
        {signals : W → List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
        {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace},
        RowSat Arch.x86 abi P runtime signals row s tr s' →
        row.collects = true → row.resumes = .next → row.writtenSlots s.m = [] →
        (row.TouchesBuf abi s.m → XExtraSep abi P s) →
        MfIn Arch.x86.csrs P s.func mf → s.m.pc = c.pos.val →
        safepoint ≠ opt_verify.seg.NONE → opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val →
        ∀ {Zn Zn' : Zones} {ar1 : Arena} {st1 st' : Coh.MState},
        WFC ar1 → c.arA.nodes.val <+: ar1.nodes.val → c.arA.overflow = false →
        (∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ →
          s.m.regs Arch.x86.spReg = E.spEntry + c.sp.bv) →
        (∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ →
          BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1 →
          ∀ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) →
          (∀ l ∈ machRoots Arch.x86 abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites,
            (s.read l &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView Arch.x86 P s) (s.read l) v) →
              s'.read l = g (s.read l)) →
          HeapZone Zn' ar1 st' E ρ g) →
        (∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → ∀ e ∈ st'.mem.val, ∀ k,
          (wArena ar1)[e.2.2.val]? = some (.Csr k) →
            (Reads.ofState s'.m).mem.read64 (ρ e.1.val) = (Reads.ofState s.m).mem.read64 (ρ e.1.val)) →
        Zn'.stack = Zn.stack → Zn'.ctx = Zn.ctx →
        GcSite Zn Zn' (Reads.ofState s.m) (Reads.ofState s'.m) (heapView Arch.x86 P s)
          (heapView Arch.x86 P s') (alloc.vec.Vec.deref roots) (alloc.vec.Vec.deref kept) ar1 st1 st' := by
  have h := c.eq
  rw [hr] at h
  have atOp := c.atOp
  generalize c.op = op at h hop atOp
  subst hop
  obtain ⟨roots0, hk0, hw, hsp, hg, hrow, href⟩ := e2_gcCallRt hs h
  rw [hk] at hk0
  cases hk0
  refine ⟨rfl, rfl, rfl, hw, hsp, hg, ?_⟩
  intro abi P runtime signals row s s' tr sat hc hres hws xg hin hpc hn noNone
    Zn Zn' ar1 st1 st' wf pre no pin heapZone homeKeep zStack zCtx
  have refused : ¬ (roots.val = [.Reg opt_verify.seg.NONE]) := by
    intro e; rw [e] at noNone; exact noNone (List.mem_singleton_self _)
  have hf : Framed mf safepoint c.sp := by
    by_contra hf; exact refused (href (.inl hf)).1
  have hl : safepoint.val < mf.safepoints.val.length := by
    by_contra hl; exact refused (href (.inr ⟨hn, by omega⟩)).1
  have hop' : mf.ops.val[s.m.pc]? = some (.CallRt sym safepoint) := hpc ▸ atOp
  exact gcSite_collect sat hc hres hws xg hin hop' hn hl (by simpa [alloc.vec.Vec.deref] using hrow hl hn hf) (by simpa [alloc.vec.Vec.deref] using noNone) (by simp [alloc.vec.Vec.deref]) wf pre no pin
    heapZone homeKeep zStack zCtx

end BeamcProofs.CertCheck.SegprodGcDispatch
