/-
  A physical root view of the allocated machine. Its value-level execution bank
  abstracts tagged Eterm encodings. Heap relocation changes the root view while
  preserving these abstract values and the control state.
-/
import BeamcProofs.Sim.SsaToMach.Layout
import BeamcProofs.Sim.SsaToMach.Reductions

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

end BeamcProofs.Sim.SsaToMach
