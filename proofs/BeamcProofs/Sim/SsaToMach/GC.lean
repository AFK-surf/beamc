/-
  A physical root view of the allocated machine. Its value-level execution bank
  abstracts tagged Eterm encodings. Heap relocation changes the root view while
  preserving these abstract values and the control state.
-/
import BeamcProofs.Sim.SsaToMach.Layout
import BeamcProofs.Sim.SsaToMach.Reductions
import BeamcCore.Abi.Types

namespace BeamcProofs.Sim.SsaToMach

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Loc PhysMach LiveTerms StackMap SafepointInv CopyingGC)

structure GCLayout where
  stackMap : StackMap
  /-- The SSA ids with tagged term representation. The reference SSA syntax leaves
  storage types to the allocation and runtime interface. -/
  tagged : Ssa.FuncId → Ssa.ValId → Prop
  /-- Turn a frame-relative location into a whole-stack address. Depth zero is the
  active register/slot bank. Greater depths are suspended caller banks. -/
  address : Nat → Loc → Loc

/-- The live tagged values from the active frame and all suspended continuations. -/
inductive LiveRoot (p : Ssa.Program) (a : Layout) (g : GCLayout) (s : Ssa.State) :
    Nat → Loc → Val → Prop where
  | active {x : Ssa.ValId} {v : Val} :
      a.live (SsaPoint s) x → g.tagged s.func x → s.env x = some v →
      LiveRoot p a g s 0 (a.place s.func x) v
  | saved {depth : Nat} {f : Ssa.Frame} {x : Ssa.ValId} {v : Val} :
      s.stack[depth]? = some f →
      Saved p a (FramePoint f) f.dsts f.exc x → g.tagged f.func x → f.env x = some v →
      LiveRoot p a g s (depth + 1) (a.place f.func x) v

def State.bankAt (m : State) : Nat → Option (Bank Loc)
  | 0 => some m.bank
  | n + 1 => (m.stack[n]?).map Frame.bank

private theorem StackRel.lookup {p : Ssa.Program} {a : Layout} {fs : List Ssa.Frame}
    {ms : List Frame} (hs : StackRel p a fs ms) {n : Nat} {f : Ssa.Frame}
    (hf : fs[n]? = some f) : ∃ m, ms[n]? = some m ∧ FrameRel p a f m := by
  induction hs generalizing n f with
  | nil => simp at hf
  | @cons fr m fs ms hfr hrest ih =>
    cases n with
    | zero =>
      simp at hf
      subst f
      exact ⟨m, rfl, hfr⟩
    | succ n =>
      obtain ⟨m', hm', hr'⟩ := ih (n := n) (by simpa using hf)
      exact ⟨m', by simpa using hm', hr'⟩

theorem liveRoot_reads {p : Ssa.Program} {a : Layout} {g : GCLayout} {s : Ssa.State} {m : State}
    (h : Rel p a s m) {d : Nat} {l : Loc} {v : Val} (hl : LiveRoot p a g s d l v) :
    ∃ b, m.bankAt d = some b ∧ b l = some v := by
  cases hl with
  | active hl _ hv => exact ⟨m.bank, rfl, (h.live _ hl).trans hv⟩
  | saved hf hs _ hv =>
    obtain ⟨f, hget, hfr⟩ := h.stack.lookup hf
    exact ⟨f.bank, by simp [State.bankAt, hget], (hfr.saved _ hs).trans hv⟩

/-- The projected stack map lists every tagged root that is live by the allocation certificate. -/
def StackMapCovers (p : Ssa.Program) (a : Layout) (g : GCLayout) (s : Ssa.State) (pt : Point) : Prop :=
  ∃ roots, g.stackMap pt.encode = some roots ∧
    ∀ d l v, LiveRoot p a g s d l v → g.address d l ∈ roots

/-- The safety condition supplied for each GC-capable lowered code group. -/
def CheckedStackMaps (p : Ssa.Program) (a : Layout) (g : GCLayout) : Prop :=
  ∀ s m, Rel p a s m → (lower p a.place).safepoint m.point = true → StackMapCovers p a g s m.point

/-- Logical simulation plus a heap/word realization of all live tagged roots.
The scheduling budget is in `machine.redsLeft`. This view uses the physical word and heap
fields of `PhysMach`; collection installs a new word/heap view at the same code point. -/
structure SafepointRel (p : Ssa.Program) (a : Layout) (g : GCLayout)
    (s : Ssa.State) (machine : State) (phys : PhysMach) : Prop where
  sim : Rel p a s machine
  pc : phys.pc = machine.point.encode
  repr : ∀ d l v, LiveRoot p a g s d l v → RefinesVal phys.heap (phys.read (g.address d l)) v

theorem safepoint_inv {p : Ssa.Program} {a : Layout} {g : GCLayout} {s : Ssa.State}
    {m : State} {phys : PhysMach} (h : SafepointRel p a g s m phys)
    (hc : CheckedStackMaps p a g) (hs : (lower p a.place).safepoint m.point = true)
    (live : LiveTerms)
    (hl : ∀ (lv : Loc × Val), lv ∈ live → ∃ d l, lv.1 = g.address d l ∧ LiveRoot p a g s d l lv.2) :
    SafepointInv g.stackMap phys live := by
  obtain ⟨roots, hsm, hcover⟩ := hc s m h.sim hs
  refine ⟨roots, by simpa only [h.pc] using hsm, ?_⟩
  intro lv hm
  obtain ⟨d, l, he, hr⟩ := hl lv hm
  rw [he]
  exact ⟨hcover d l lv.2 hr, h.repr d l lv.2 hr⟩

/-- Every copying collection allowed by the physical GC specification preserves the
simulation strengthened with a representation of all active and suspended tagged roots. -/
theorem gc_preserves_sim {p : Ssa.Program} {a : Layout} {g : GCLayout} {s : Ssa.State}
    {m : State} {phys phys' : PhysMach} (h : SafepointRel p a g s m phys)
    (hc : CheckedStackMaps p a g) (hs : (lower p a.place).safepoint m.point = true)
    (hg : CopyingGC g.stackMap phys phys') : SafepointRel p a g s m phys' := by
  obtain ⟨roots, hsm, hcover⟩ := hc s m h.sim hs
  refine ⟨h.sim, hg.samePc.trans h.pc, fun d l v hr => ?_⟩
  exact hg.roots roots (by simpa only [h.pc] using hsm) (g.address d l) (hcover d l v hr) v (h.repr d l v hr)


open beamc_core.abi (GcRootKind GcLocKind StackMapEntry StackMapRoot)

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

/-- Connect the decoded wire roots to the copying-GC preservation theorem.
The checked coverage is frame-local, so suspended callers use their own
entry rather than relying on the active frame's map. -/
theorem gc_preserves_sim_wire {p : Ssa.Program} {a : Layout} {g : GCLayout} {s : Ssa.State}
    {m : State} {phys phys' : PhysMach} {frames : List StackMapEntry}
    (h : SafepointRel p a g s m phys)
    (hmap : g.stackMap m.point.encode = some (frameRoots g.address frames))
    (hwire : ∀ d l v, LiveRoot p a g s d l v →
      ∃ entry, frames[d]? = some entry ∧
        l ∈ entry.roots.val.filterMap (taggedRootLocation entry.frame_size.val))
    (hg : CopyingGC g.stackMap phys phys') : SafepointRel p a g s m phys' := by
  refine ⟨h.sim, hg.samePc.trans h.pc, ?_⟩
  intro d l v hl
  obtain ⟨entry, hf, hr⟩ := hwire d l v hl
  exact hg.roots _ (by simpa only [h.pc] using hmap) _ (frame_root_mem hf hr) _ (h.repr d l v hl)

end BeamcProofs.Sim.SsaToMach
