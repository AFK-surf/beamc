import BeamcProofs.CertCheck.SegprodDispatch
import BeamcProofs.CertCheck.SegprodGcInline
import BeamcProofs.RouteB.E2.RtStub

/-!
# E2 `SegSound`, the inline collection points (T6, P3)

`SegprodDispatch.segSound` covers the data ops (`Covered`); the inline collection points
(`GrowStack`, `CallRt Yield | GcAlloc`, `GcOp`) are left to their owner. This file lifts the per-op
lemmas of `SegprodGcInline` (`e2_gcGrow`, `e2_gcCallRt`) and `RtStub`'s Float clobber
(`push_rt_clobbers_ok`) to a `one_op` call (`Call`), and to every call of a segment's step
assignment (`Inv`), in the arena the producer finished with or any extension of it:

* `segSound_gc_step`: the call's `Step` is `Gc{sp, roots, [], 0}` with no writes (`GcOut`: the roots
  are the argument registers for a growth at offset 0, a safepoint row's `RootOf` entries for a
  framed in-range safepoint, else the refused `[Reg NONE]`); the offset is kept, the register roles
  are the call's, the arena only grows, and the call's returned `prev` is the Float clobber step it
  pushed at the old length of the steps (the step `walk` links the `Gc` step after,
  `RtStub.walk_float_gc`);
* `segSound_gc`: the same for every call `C j` of an `Inv`, with `p0`'s register roles and the roots
  read in the final arena.

The machine side of the collection (`GcSite`, `SegprodGcSite.gcSite_collect*` / `_keep`,
`RouteB/E2/GcHome.lean`) is the consumer's: it takes this file's roots.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodGcDispatch

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodTrace (Call)
open BeamcProofs.CertCheck.SegprodGcInline

/-- The ops `segprod` reads as an inline collection point: `GrowStack` and `CallRt Yield | GcAlloc`. -/
def GcOp : beamc_core.mach.MachOp → Prop
  | .GrowStack _ => True
  | .CallRt sym _ => GcSym sym
  | _ => False

/-- **What the `Gc` step of an inline collection point is**, its roots read in arena `ar`:
`Gc{safepoint, roots, [], 0}` (`NONE` for a growth), `sp` the call's stack offset, and the roots
* for a growth: the argument registers at offset 0, else `[Reg NONE]`;
* for `CallRt`: the argument registers with no safepoint row (`NONE`) at offset 0 (the framed
  `NONE` case, `Framed mf NONE sp ↔ sp = 0`), a `RootOf` the safepoint row for a framed in-range
  safepoint, `[Reg NONE]` at a point not framed or with the index out of range (both refused by
  `check_segment`). The three cover every accepted case. -/
def GcOut (mf : BeamcCore.Mach.mach.PhysMachFunction) (op : beamc_core.mach.MachOp) (sp : I64)
    (p : mach_verify.segprod.Prod) (ar : XA) (kind : opt_verify.seg.StepKind) : Prop :=
  match op with
  | .GrowStack _ => ∃ roots : alloc.vec.Vec opt_verify.seg.Loc,
      kind = .Gc opt_verify.seg.NONE roots (alloc.vec.Vec.new _) 0#u32 ∧
      (sp = 0#i64 → roots.val = argLocs p) ∧ (sp ≠ 0#i64 → roots.val = [.Reg opt_verify.seg.NONE])
  | .CallRt _ safepoint => ∃ roots : alloc.vec.Vec opt_verify.seg.Loc,
      kind = .Gc safepoint roots (alloc.vec.Vec.new _) 0#u32 ∧
      (safepoint = opt_verify.seg.NONE → sp = 0#i64 → roots.val = argLocs p) ∧
      (∀ hl : safepoint.val < mf.safepoints.val.length, safepoint ≠ opt_verify.seg.NONE →
        Framed mf safepoint sp →
        ∀ l ∈ roots.val, RootOf sp (mf.safepoints.val[safepoint.val]).roots.val ar l) ∧
      (¬ Framed mf safepoint sp ∨
          (safepoint ≠ opt_verify.seg.NONE ∧ mf.safepoints.val.length ≤ safepoint.val) →
        roots.val = [.Reg opt_verify.seg.NONE])
  | _ => False

/-- `GcOut` reads its roots in any extension of the arena. -/
theorem GcOut.grow {mf : BeamcCore.Mach.mach.PhysMachFunction} {op : beamc_core.mach.MachOp}
    {sp : I64} {p : mach_verify.segprod.Prod} {ar ar' : XA} {kind : opt_verify.seg.StepKind}
    (h : GcOut mf op sp p ar kind) (g : BeamcProofs.CertCheck.AddSound.Grows ar ar') :
    GcOut mf op sp p ar' kind := by
  cases op with
  | GrowStack _ => exact h
  | CallRt _ safepoint =>
    obtain ⟨roots, hk, ha, hr, hn⟩ := h
    exact ⟨roots, hk, ha, fun hl hne hf l hm => rootOf_grows g (hr hl hne hf l hm), hn⟩
  | _ => exact (h : False).elim

/-- What one inline collection point's call delivers: its `Gc` step (`GcOut`, roots in `ar`), no
writes, the offset kept, the register roles kept, and the returned `prev` the Float clobber step the
call pushed at the old length of the steps. -/
def GcStepOut (mf : BeamcCore.Mach.mach.PhysMachFunction) (sigs : Slice (U32 × U32))
    (atoms : Slice String) (c : Call mf sigs atoms) (ar : XA) (kind : opt_verify.seg.StepKind)
    (ws : alloc.vec.Vec opt_verify.seg.Write) : Prop :=
  GcOut mf c.op c.sp c.pA ar kind ∧ ws.val = [] ∧ c.sp' = c.sp ∧ c.pA.ri = c.pB.ri ∧
    c.prev'.val = c.pB.steps.val.length ∧
    ∃ st, c.pA.steps.val[c.prev'.val]? = some st ∧ st.kind = .Float

/-- **`segSound_gc_step`** (E2 T6): an inline collection point's call that returned `Step kind ws`
gives `GcStepOut` in its own arena, which only grew from the one before. -/
theorem segSound_gc_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws)) (g : GcOp c.op) :
    GcStepOut mf sigs atoms c c.arA kind ws ∧ BeamcProofs.CertCheck.AddSound.Grows c.arB c.arA := by
  have eq := c.eq
  rw [hr] at eq
  have g' : GcOp c.op := g
  cases hop : c.op with
  | GrowStack frame =>
    rw [hop] at eq
    obtain ⟨roots, hk, hw, ha, hs, h0, h1⟩ := e2_gcGrow eq
    obtain ⟨_args, _roots, _ha, hc, -⟩ := one_op_growStack eq
    obtain ⟨hv, -, st, hst, hfl⟩ := BeamcProofs.RouteB.E2.push_rt_clobbers_ok hc
    refine ⟨⟨?_, hw, hs, (SegprodTrace.push_rt_clobbers_ext hc).rest.ri, hv, st, hst, hfl⟩,
      by rw [ha]; exact grows_refl' _⟩
    dsimp only [GcOut]; rw [hop]; exact ⟨roots, hk, h0, h1⟩
  | CallRt sym safepoint =>
    rw [hop] at eq g'
    obtain ⟨roots, hk, hw, hs, hg, ha, hrow, hn⟩ := e2_gcCallRt g' eq
    obtain ⟨_keep, _roots, _hk, hc, -⟩ := one_op_callRtGc g' eq
    obtain ⟨hv, -, st, hst, hfl⟩ := BeamcProofs.RouteB.E2.push_rt_clobbers_ok hc
    refine ⟨⟨?_, hw, hs, (SegprodTrace.push_rt_clobbers_ext hc).rest.ri, hv, st, hst, hfl⟩, hg⟩
    dsimp only [GcOut]; rw [hop]; exact ⟨roots, hk, ha, hrow, fun h => (hn h).1⟩
  | _ => rw [hop] at g'; exact (g' : False).elim

open BeamcProofs.CertCheck.SegprodTrace in
/-- **`segSound_gc`** (E2 T6, the segment): in a step assignment `Inv` against `p0` (what
`SegprodDispatch.segSound` quantifies over), every call on an inline collection point that returned
`Step kind ws` gives `GcStepOut` with its roots read in the final arena `arF` (and any extension),
and its register roles are `p0`'s. -/
theorem segSound_gc {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {steps : List opt_verify.seg.SymStep}
    {arF : SegprodSound.XA} {C : Nat → Option (Call mf sigs atoms)} (I : Inv mf sigs atoms p0 steps arF C)
    {j : Nat} {c : Call mf sigs atoms} (hc : C j = some c) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws)) (g : GcOp c.op)
    {T : SegprodSound.XA} (gT : BeamcProofs.CertCheck.AddSound.Grows arF T) :
    GcStepOut mf sigs atoms c T kind ws ∧ c.pA.ri = p0.ri := by
  obtain ⟨⟨o, hw, hs, hri, hv, hfl⟩, -⟩ := segSound_gc_step c hr g
  have gA := (SegprodDispatch.inv_call_grows I hc).trans gT
  refine ⟨⟨o.grow gA, hw, hs, hri, hv, hfl⟩, ?_⟩
  rw [hri]; exact (I.lp j c hc).2.ri

end BeamcProofs.CertCheck.SegprodGcDispatch
