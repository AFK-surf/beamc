import BeamcProofs.Top.NarrowTryEdgesWalk
import BeamcProofs.Sim.BeamToSsa.LiftFrame

/-!
# `GoodE` preservation across field-preserving workers and call emission (`NarrowTryCallEdges`)

Adds `goodE_of_fields`, `tryTrampoline_of_fields`, `clobber_x_goodE`, `kill_y_goodE`,
`call_instr_goodE`, and `emit_call_goodE`.
-/

namespace BeamcProofs.Top.NarrowTryCallEdges

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (TryTrampoline PendingTryEdgeOk CurUnreachable GoodE
  emit_goodE)
open BeamcProofs.Top.NarrowTryEdgesWalk (EdgeOk)
open BeamcProofs.Top.NarrowRowsBase (HoldsN)

/-- `TryTrampoline` only reads `blocks`, `ssa_of`, and `label_block`. -/
theorem tryTrampoline_of_fields {m : beam.BeamModule} {s s' : FnLift} {raw : ssa.BlockId}
    (h : TryTrampoline m s raw) (hb : s'.blocks = s.blocks) (hs : s'.ssa_of = s.ssa_of)
    (hlb : s'.label_block = s.label_block := by rfl) :
    TryTrampoline m s' raw := by
  obtain ⟨tramp, dst, args, b, lab, hp, hlb0, hdst, hne, htramp, hpar, hins, hterm⟩ := h
  exact ⟨tramp, dst, args, b, lab, hp, by simpa only [LiftHandlerAnalysis.LabelBlock, hlb] using hlb0,
    hs ▸ hdst, hne, hb ▸ htramp, hpar, hins, hterm⟩

/-- `EdgeOk` only reads `blocks`, `ssa_of`, and `label_block`. -/
theorem edgeOk_of_fields {m : beam.BeamModule} {s s' : FnLift} {fail : Option ssa.BlockId}
    (h : EdgeOk m s fail) (hb : s'.blocks = s.blocks) (hs : s'.ssa_of = s.ssa_of)
    (hlb : s'.label_block = s.label_block := by rfl) :
    EdgeOk m s' fail :=
  fun e he => tryTrampoline_of_fields (h e he) hb hs hlb

/-- `GoodE` only reads `blocks`, `cur`, `ssa_of`, `hstack`, and `label_block`. -/
theorem goodE_of_fields {m : beam.BeamModule} {s s' : FnLift}
    (hg : GoodE m s)
    (hb : s'.blocks = s.blocks) (hc : s'.cur = s.cur) (hs : s'.ssa_of = s.ssa_of)
    (hh : s'.hstack = s.hstack)
    (hlb : s'.label_block = s.label_block := by rfl) :
    GoodE m s' := by
  obtain ⟨hpend, hcur, hstk⟩ := hg
  refine ⟨?_, ?_, hh ▸ hstk⟩
  · intro k blk atK ins hins raw htry hraw
    rw [hb] at atK
    exact tryTrampoline_of_fields (hpend k blk atK ins hins raw htry hraw) hb hs hlb
  · intro c hc'
    rw [hc] at hc'
    rw [hb]
    exact hcur c hc'

/-- `FnLift.clobber_x` preserves `GoodE` (only modifies `regs`). -/
theorem clobber_x_goodE {m : beam.BeamModule} (self : FnLift) :
    HoldsN (FnLift.clobber_x self) (GoodE m) (GoodE m self) := by
  intro hg after run
  obtain ⟨hshape, _⟩ := LiftFrame.clobber_x_fields run
  have h1 : after = { self with regs := after.regs } := hshape
  exact goodE_of_fields hg (by rw [h1]) (by rw [h1]) (by rw [h1]) (by rw [h1]) (by rw [h1])

/-- `FnLift.kill_y` preserves `GoodE` (only modifies `regs`). -/
theorem kill_y_goodE {m : beam.BeamModule} (self : FnLift) :
    HoldsN (FnLift.kill_y self) (GoodE m) (GoodE m self) := by
  intro hg after run
  obtain ⟨hshape, _⟩ := LiftFrame.kill_y_fields run
  have h1 : after = { self with regs := after.regs } := hshape
  exact goodE_of_fields hg (by rw [h1]) (by rw [h1]) (by rw [h1]) (by rw [h1]) (by rw [h1])

/-- Every instruction returned by `ssa.lift.call_instr` carries at most `exc` as its exception edge. -/
theorem call_instr_edge {dst : ssa.ValId} {target : ssa.lift.CallTarget}
    {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (run : ssa.lift.call_instr dst target args exc = ok ins) :
    ssa.verify.instr_edge ins = ok exc := by
  unfold ssa.lift.call_instr at run
  cases target with
  | Direct _ =>
    obtain ⟨dsts, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    rfl
  | Import _ _ => dsimp only at run; obtain rfl := Result.ok_injective run; rfl
  | Apply _ _ => dsimp only at run; obtain rfl := Result.ok_injective run; rfl
  | Closure _ => dsimp only at run; obtain rfl := Result.ok_injective run; rfl

/-- Emitting `ssa.lift.call_instr` preserves `GoodE` when its exception edge is `EdgeOk`. -/
theorem emit_call_goodE {m : beam.BeamModule} (self : FnLift)
    (dst : ssa.ValId) (target : ssa.lift.CallTarget)
    (args : alloc.vec.Vec ssa.ValId) (exc : Option ssa.BlockId)
    (ins : ssa.SsaInstr) (hEdge : EdgeOk m self exc)
    (insRun : ssa.lift.call_instr dst target args exc = ok ins) :
    HoldsN (FnLift.emit self ins) (GoodE m) (GoodE m self) := by
  intro hg after run
  exact emit_goodE hg (fun raw hraw => by
    rw [call_instr_edge insRun] at hraw
    exact hEdge raw (Result.ok_injective hraw)) run

/-- `FnLift.new_val` preserves both `GoodE` and `EdgeOk`. -/
theorem new_val_goodE_edgeOk {m : beam.BeamModule} (self : FnLift) (t : ssa.ValType)
    (fail : Option ssa.BlockId) (d : ssa.ValId) (after : FnLift)
    (hg : GoodE m self) (hEdge : EdgeOk m self fail)
    (run : FnLift.new_val self t = ok (d, after)) :
    GoodE m after ∧ EdgeOk m after fail := by
  unfold FnLift.new_val at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨goodE_of_fields hg rfl rfl rfl rfl, edgeOk_of_fields hEdge rfl rfl⟩

end BeamcProofs.Top.NarrowTryCallEdges
