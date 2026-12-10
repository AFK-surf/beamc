/-
GC roots of the production pipeline, stated over the `FullSsa` step semantics (the image of
`CoreToFullSsa`), and copying-GC preservation.

A frame stopped at a safepoint is inside instruction `k` of block `b` of a placed function `f`:
the active frame at that instruction's code point, a suspended caller one past its call. Its
live roots are the registers of the SSA values that must survive the instruction
(`LiveAcross`, the liveness the `lower_rt` checker is proved sound for) and are tagged terms.
`RawHeapPtr` roots are not covered here: the wire decoding below only knows `TaggedTerm` roots
(known model gap `G-GC-ROOTKIND`, `proofs/README.md`).

`gc_preserves_full`: if the stack map rows looked up for every frame cover these roots, a copying
collection allowed by `CopyingGC` preserves the representation of every live root.
-/
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics
import BeamcProofs.Spec.MachSpec
import BeamcCore.Abi.Types

namespace BeamcProofs.Sim.SsaToMach

open BeamcCore.Opt
open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Loc PhysMach CopyingGC)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (ModuleFunctionAt blockPc slot)
open StackMapCheck (LiveAcross)
open beamc_core.abi (GcRootKind GcLocKind StackMapEntry StackMapRoot)

/-- `pt` is the code point of instruction `k` of block `b` of function `f`, placed at `base`. -/
def InstrPoint (p : ssa.SsaProgram) (pt : FullMachine.Point) (f : ssa.SsaFunction) (base b k : Nat) :
    Prop :=
  ModuleFunctionAt p f base ∧ pt.modAtom = f.mod_atom.val ∧
    ∃ blk, f.blocks.val[b]? = some blk ∧ k < blk.instrs.val.length ∧ pt.pc = blockPc f base b + k

/-- The entry block's parameters, which fix the register slots of `f` (`CoreToFullSsa.slot`). -/
def entryOf (f : ssa.SsaFunction) : List ssa.ValId :=
  (f.blocks.val.head?.map (·.params.val)).getD []

/-- A tagged-term SSA value that must survive instruction `k` of block `b`. -/
def TaggedAcross (f : ssa.SsaFunction) (b k : Nat) (x : ssa.ValId) : Prop :=
  LiveAcross f b k x.val ∧ f.val_types.val[x.val]? = some .Term

/-- The instruction a frame is stopped in: the active frame's own point, a suspended caller's
call one before its return point. -/
def callPoint {W : Type} (s : FullMachine.State W) : Nat → Option FullMachine.Point
  | 0 => some s.frame.point
  | d + 1 => s.stack[d]?.map fun c => { c.frame.point with pc := c.frame.point.pc - 1 }

def frameRegs {W : Type} (s : FullMachine.State W) : Nat → Option FullMachine.RegFile
  | 0 => some s.frame.regs
  | d + 1 => s.stack[d]?.map (·.frame.regs)

/-- Register `r` of the frame at depth `d` holds `v`, a live tagged root of that frame. -/
def LiveRootFull {W : Type} (p : ssa.SsaProgram) (s : FullMachine.State W) (d r : Nat)
    (v : FullVal) : Prop :=
  ∃ pt regs f base b k x, callPoint s d = some pt ∧ frameRegs s d = some regs ∧
    InstrPoint p pt f base b k ∧ TaggedAcross f b k x ∧ r = slot (entryOf f) x ∧ regs r = some v

/-! ### Wire decoding of a frame's stack map row -/

/-- Project a tagged root's wire location to the logical frame bank. Raw
heap pointers and interior binary-match pointers have different GC rules. -/
def taggedRootLocation (frameBytes : Nat) (r : StackMapRoot) : Option Loc :=
  match r.root_kind, r.loc_kind with
  | .TaggedTerm, .PhysReg =>
    if 0 ≤ r.reg_or_slot.val ∧ r.reg_or_slot.val < 32 then some (.gpr r.reg_or_slot.val.toNat)
    else none
  | .TaggedTerm, .StackSlot =>
    let offset := r.reg_or_slot.val.toNat
    if 0 ≤ r.reg_or_slot.val ∧ offset % 8 = 0 ∧ offset + 8 ≤ frameBytes then some (.slot offset)
    else none
  | _, _ => none

theorem tagged_spill_location {entry : StackMapEntry} {offset : Aeneas.Std.I16}
    (h0 : 0 ≤ offset.val) (ha : offset.val.toNat % 8 = 0)
    (hf : offset.val.toNat + 8 ≤ entry.frame_size.val)
    (hm : ⟨GcLocKind.StackSlot, GcRootKind.TaggedTerm, offset⟩ ∈ entry.roots.val) :
    Loc.slot offset.val.toNat ∈ entry.roots.val.filterMap (taggedRootLocation entry.frame_size.val) := by
  apply List.mem_filterMap.mpr
  exact ⟨_, hm, by simp [taggedRootLocation, h0, ha, hf]⟩

/-- At collection, each frame contributes its own decoded StackMap roots,
rebased to the active or suspended frame. -/
def frameRoots (address : Nat → Loc → Loc) (frames : List StackMapEntry) : List Loc :=
  (frames.zipIdx).flatMap fun (entry, depth) =>
    (entry.roots.val.filterMap (taggedRootLocation entry.frame_size.val)).map (address depth)

theorem frame_root_mem {address : Nat → Loc → Loc} {frames : List StackMapEntry}
    {depth : Nat} {entry : StackMapEntry} {l : Loc}
    (hf : frames[depth]? = some entry)
    (hr : l ∈ entry.roots.val.filterMap (taggedRootLocation entry.frame_size.val)) :
    address depth l ∈ frameRoots address frames := by
  apply List.mem_flatMap.mpr
  refine ⟨(entry, depth), ?_, List.mem_map.mpr ⟨l, hr, rfl⟩⟩
  exact List.mem_zipIdx_iff_getElem?.mpr hf

/-! ### Coverage and copying-GC preservation -/

/-- Each frame's row lists the frame-local location `place d r` of every live tagged root. -/
def CoversFull {W : Type} (p : ssa.SsaProgram) (s : FullMachine.State W)
    (place : Nat → Nat → Option Loc) (frames : List StackMapEntry) : Prop :=
  ∀ d r v, LiveRootFull p s d r v →
    ∃ entry l, frames[d]? = some entry ∧ place d r = some l ∧
      l ∈ entry.roots.val.filterMap (taggedRootLocation entry.frame_size.val)

/-- The physical words at the roots' locations represent the SSA values (`rep`: the value
representation shared by the machine and the runtime, premise `P-REPR`). -/
structure SafepointRelFull {W : Type} (p : ssa.SsaProgram) (rep : FullVal → Val)
    (place : Nat → Nat → Option Loc) (address : Nat → Loc → Loc)
    (s : FullMachine.State W) (phys : PhysMach) : Prop where
  repr : ∀ d r v l, LiveRootFull p s d r v → place d r = some l →
    RefinesVal phys.heap (phys.read (address d l)) (rep v)

/-- Every copying collection over the rows looked up for the stopped frames preserves the
representation of every live tagged root of every frame. -/
theorem gc_preserves_full {W : Type} {p : ssa.SsaProgram} {rep : FullVal → Val}
    {place : Nat → Nat → Option Loc} {address : Nat → Loc → Loc} {sm : Spec.Mach.StackMap}
    {s : FullMachine.State W} {phys phys' : PhysMach} {frames : List StackMapEntry}
    (h : SafepointRelFull p rep place address s phys)
    (hmap : sm phys.pc = some (frameRoots address frames))
    (covers : CoversFull p s place frames)
    (hg : CopyingGC sm phys phys') : SafepointRelFull p rep place address s phys' := by
  refine ⟨fun d r v l live pl => ?_⟩
  obtain ⟨entry, l', hf, pl', hr⟩ := covers d r v live
  rw [pl] at pl'
  cases Option.some.inj pl'
  exact hg.roots _ hmap _ (frame_root_mem hf hr) _ (h.repr d r v l live pl)

end BeamcProofs.Sim.SsaToMach
