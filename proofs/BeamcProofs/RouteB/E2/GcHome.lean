import BeamcProofs.RouteB.E2.Framed
import BeamcProofs.RouteB.E2.EnterInv

/-!
# Rule 7 `gc_sound`, the CSR home at a collection and `MachEv.frameLoc` (`SEGPROD-GROW-UNENTERED` (b), V2)

`certcheck_mach::csr_home_slot` puts a callee-saved register's entry word, at a collection, in the
current function's save slot when the collection is inside the frame (every collecting boundary but
the stack growth, `safepoint ≠ NONE`) and in the register otherwise (the growth). `MachEv` locates a
caller's CSR root by `frameLoc`: in the save slot of the first younger frame that saved it, the
current activation counting only once `entered`. This file ties the two at a collecting boundary
of the segment simulation, from

* (a), the producer (V1b, #1754, `Framed.lean`): `collects_where_framed` accepted the boundary, so a
  non-growth collection of a framed function is at an offset `d ≠ 0`;
* (b), the per-step invariant (`EnterInv.lean`, #1776): `EnterInv fs s d` at the boundary, which the
  segment induction keeps (P4, `segSound_step`, #1735);
* `produce_saved_framed`: a function that saves CSRs has a frame.

**Inside the frame** (`gc_home_inside`): the current activation is entered, its body SP is the SP
register, and `frameLoc … 0 …` of a CSR is the current function's save slot when it saves the
register, else the next younger frame's choice (here: none, so the register) — the checker's home.

**The growth** (`gc_home_growth`): the checker's home is the register; `MachEv` agrees when the
activation is not entered or saves nothing. That the growth is before `FrameEnter` on every path is
the producer's (a) (`FrameEnter` only at offset 0 and the growth only at 0, `FrameExit` followed by
the end); with `EnterInv` keeping only the `entered` direction (P1 08:58 / 10:00) it enters here as
the hypothesis `unentered`, discharged by the segment induction.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **A non-growth collection of a framed function is in an entered activation**, at the frame
offset: (a) gives `d ≠ 0`, (b) turns it into `d = -fs ∧ entered`. -/
theorem gc_boundary_entered {mf : BeamcCore.Mach.mach.PhysMachFunction} {safepoint : Std.U32}
    {d : Std.I64} {s : State W}
    (hc : mach_verify.segprod.collects_where_framed mf safepoint d = ok true)
    (inv : EnterInv mf.frame_size.val s d.val)
    (hsp : safepoint ≠ opt_verify.seg.NONE) (hfs : mf.frame_size ≠ 0#u32) :
    d.val = -(mf.frame_size.val : Int) ∧ s.entered = true := by
  have hd := (collects_where_framed_true hc).2 hsp hfs
  refine inv.boundary_framed (fun h0 => hd ?_)
  exact IScalar.eq_of_val_eq (by simpa using h0)

/-- The same, for a function `produce` accepted that saves CSRs (`produce_saved_framed`). -/
theorem gc_boundary_entered_saved {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {target : BeamcCore.Opt.Target} {nblocks : Std.Usize}
    {cuts : Slice (Std.U32 × Std.U32)}
    {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String} {out : mach_verify.segprod.SegOut}
    (hp : mach_verify.segprod.produce ar mf target nblocks cuts sigs atoms = ok (.Ok out, ar'))
    {safepoint : Std.U32} {d : Std.I64} {s : State W}
    (hc : mach_verify.segprod.collects_where_framed mf safepoint d = ok true)
    (inv : EnterInv mf.frame_size.val s d.val)
    (hsp : safepoint ≠ opt_verify.seg.NONE) (hm : mf.saved_csr_mask ≠ 0#u8) :
    d.val = -(mf.frame_size.val : Int) ∧ s.entered = true :=
  gc_boundary_entered hc inv hsp (produce_saved_framed hp hm)

section
variable {arch : Arch} {prog : Prog}

/-- The frames younger than the current function's own level (`j = 0`): the current activation
alone, once entered. -/
theorem youngerFrames_zero (s : State W) :
    youngerFrames arch s 0 = if s.entered then [(s.func, s.m.regs arch.spReg)] else [] := by
  simp [youngerFrames]

/-- **Entered**: a CSR of the level just outside the current activation lives in the current
function's save slot when it saves the register, else in the register. -/
theorem frameLoc_zero_entered {s : State W} (he : s.entered = true) (base : BitVec 64) (r : Nat) :
    frameLoc arch prog s 0 base (.reg r) =
      match saveSlot arch prog s.func (s.m.regs arch.spReg) r with
      | some a => .slot a
      | none => .reg r := by
  simp only [frameLoc, youngerFrames_zero, he, if_true, List.findSome?_cons, List.findSome?_nil]
  cases saveSlot arch prog s.func (s.m.regs arch.spReg) r <;> rfl

/-- **Not entered**: the register. -/
theorem frameLoc_zero_unentered {s : State W} (he : s.entered = false) (base : BitVec 64) (r : Nat) :
    frameLoc arch prog s 0 base (.reg r) = .reg r := by
  simp [frameLoc, youngerFrames_zero, he]

/-- A function that saves nothing has no save slot. -/
theorem saveSlot_none_of_saved_nil {g : Nat} {sp : BitVec 64} (h : prog.saved arch g = []) (r : Nat) :
    saveSlot arch prog g sp r = none := by
  simp [saveSlot, h]

/-- **Inside the frame** (every collection but the growth): at a boundary `collects_where_framed`
accepted, under `EnterInv`, in a function `produce` accepted that saves CSRs, `MachEv` locates the
CSR roots of the level just outside the current activation in the current function's save slots,
on its body SP (the SP register), as `csr_home_slot` does with `en = true`. -/
theorem gc_home_inside {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {target : BeamcCore.Opt.Target} {nblocks : Std.Usize}
    {cuts : Slice (Std.U32 × Std.U32)}
    {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String} {out : mach_verify.segprod.SegOut}
    (hp : mach_verify.segprod.produce ar mf target nblocks cuts sigs atoms = ok (.Ok out, ar'))
    {safepoint : Std.U32} {d : Std.I64} {s : State W}
    (hc : mach_verify.segprod.collects_where_framed mf safepoint d = ok true)
    (inv : EnterInv mf.frame_size.val s d.val)
    (hsp : safepoint ≠ opt_verify.seg.NONE) (hm : mf.saved_csr_mask ≠ 0#u8)
    (base : BitVec 64) (r : Nat) :
    d.val = -(mf.frame_size.val : Int) ∧
    frameLoc arch prog s 0 base (.reg r) =
      match saveSlot arch prog s.func (s.m.regs arch.spReg) r with
      | some a => .slot a
      | none => .reg r := by
  obtain ⟨hd, he⟩ := gc_boundary_entered_saved hp hc inv hsp hm
  exact ⟨hd, frameLoc_zero_entered he base r⟩

/-- **A function that saves nothing** (`saved_csr_mask = 0`, so no save slot either side): at any
collection, inside the frame or at the growth, `MachEv` locates the CSR roots of the level just
outside in the registers, as `csr_home_slot` does with no CSR slot (the `mask ≠ 0` case is
`gc_home_inside`). -/
theorem gc_home_nosave {s : State W} (hs : prog.saved arch s.func = []) (base : BitVec 64) (r : Nat) :
    frameLoc arch prog s 0 base (.reg r) = .reg r := by
  cases he : s.entered with
  | false => exact frameLoc_zero_unentered he base r
  | true => rw [frameLoc_zero_entered he base r, saveSlot_none_of_saved_nil hs r]

/-- **The growth** (`safepoint = NONE`, outside the frame, offset 0): `MachEv` locates the CSR roots
of the level just outside in the registers, as `csr_home_slot` does with `en = false`, given that the
activation is not entered or saves nothing (`unentered`: the producer's growth-before-`FrameEnter`,
discharged by the segment induction). -/
theorem gc_home_growth {mf : BeamcCore.Mach.mach.PhysMachFunction} {safepoint : Std.U32}
    {d : Std.I64} {s : State W}
    (hc : mach_verify.segprod.collects_where_framed mf safepoint d = ok true)
    (hsp : safepoint = opt_verify.seg.NONE)
    (unentered : s.entered = false ∨ prog.saved arch s.func = [])
    (base : BitVec 64) (r : Nat) :
    d = 0#i64 ∧ frameLoc arch prog s 0 base (.reg r) = .reg r := by
  refine ⟨(collects_where_framed_true hc).1 hsp, ?_⟩
  rcases unentered with he | hs
  · exact frameLoc_zero_unentered he base r
  · exact gc_home_nosave hs base r

end

end BeamcProofs.RouteB.E2
