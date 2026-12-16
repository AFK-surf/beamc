import BeamcProofs.CertCheck.Region
import BeamcProofs.Sim.MachEv

/-!
# The machine's zones (`zonesOf`)

`Coh Zn …` fixes one `Zones` per epoch (the stack, `ctx` and heap address zones the region facts
are stated in). At the top level the zones are the machine's: the process stack
`[stackLo, stackTop)`, the real `ctx` words, and the heap: the young generation
`[youngLo, ctx.heap_limit)` together with every word of `proc.off` (the old generation, heap
fragments) and of the constant area (`prog.literals`), the two places `heapView` reads a term from
outside the young block (Fable #1729 P1: a tag fact on a literal or an old-generation term is a
`RegionFacts.term` word in `Zn.heap`). Their pairwise separation is the machine's `Separated` and
`OffSeparated` (README `R-RT-SEPARATED`), so `zonesOf` takes both as arguments. Each zone holds only non-empty ranges (`0 < w`): an empty range at a shared
boundary is in no zone, so `Sep` (which needs distinct starts) holds for every pair.

After a collection the runtime may move the young generation (`youngLo`, `heap_limit` free under
`RtCollectSem.sep`); the Gc step's `Zn'` is `zonesOf` of the state after the collection, and its
stack and `ctx` zones are the old ones (`zonesOf_stack` / `zonesOf_ctx`: they read only
`stackLo`, `stackTop`, `ctxAddr`, which a collection keeps).
-/

namespace BeamcProofs.CertCheck.ZonesOf

open BeamcProofs.CertCheck.Region
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- The address of `ctx` field `f`. -/
abbrev ctxA (abi : Abi) (s : State W) (f : CtxField) : Nat :=
  (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat

/-- The process stack zone: non-empty ranges inside `[stackLo, stackTop)`. -/
def stackZ (s : State W) (a w : Nat) : Prop :=
  0 < w ∧ s.stackLo.toNat ≤ a ∧ a + w ≤ s.stackTop.toNat

/-- The `ctx` zone: non-empty ranges inside one real `ctx` word. -/
def ctxZ (abi : Abi) (s : State W) (a w : Nat) : Prop :=
  0 < w ∧ ∃ f, CtxReal abi f ∧ ctxA abi s f ≤ a ∧ a + w ≤ ctxA abi s f + 8

/-- The heap zone: non-empty ranges inside the young generation `[youngLo, heap_limit)`, or inside
one word of `proc.off` / the constant area (what `heapView.stable` reads outside the young block). -/
def heapZ (abi : Abi) (prog : Prog) (s : State W) (a w : Nat) : Prop :=
  0 < w ∧ ((s.proc.youngLo.toNat ≤ a ∧ a + w ≤ (ctxWord abi s .heapLimit).toNat) ∨
    ∃ a0, ((s.proc.off a0).orElse fun _ => prog.literals a0).isSome ∧ a0 ≤ a ∧ a + w ≤ a0 + 8)

/-- **The machine's zones**, separated by `Separated` and `OffSeparated`. -/
def zonesOf (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) (sep : Separated arch abi s)
    (osep : OffSeparated abi prog s) : Zones where
  stack := stackZ s
  ctx := ctxZ abi s
  heap := heapZ abi prog s
  stack_ctx := by
    rintro a1 w1 a2 w2 ⟨h1, l1, u1⟩ ⟨h2, f, rf, l2, u2⟩
    have := (sep.2.2.1 f rf).2.2
    unfold Region.Sep; unfold ctxA at l2 u2; omega
  stack_heap := by
    rintro a1 w1 a2 w2 ⟨h1, l1, u1⟩ ⟨h2, ⟨l2, u2⟩ | ⟨a0, ha0, l2, u2⟩⟩
    · have := sep.2.1
      unfold Region.Sep; omega
    · have := (osep a0 ha0).2.2.1
      unfold Region.Sep; omega
  ctx_heap := by
    rintro a1 w1 a2 w2 ⟨h1, f, rf, l1, u1⟩ ⟨h2, ⟨l2, u2⟩ | ⟨a0, ha0, l2, u2⟩⟩
    · have := (sep.2.2.1 f rf).2.1
      unfold Region.Sep; unfold ctxA at l1 u1; omega
    · have := (osep a0 ha0).2.2.2 f rf
      unfold Region.Sep; unfold ctxA at l1 u1; omega

theorem zonesOf_stack (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) (sep : Separated arch abi s)
    (osep : OffSeparated abi prog s) :
    (zonesOf arch abi prog s sep osep).stack = stackZ s := rfl

theorem zonesOf_ctx (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) (sep : Separated arch abi s)
    (osep : OffSeparated abi prog s) :
    (zonesOf arch abi prog s sep osep).ctx = ctxZ abi s := rfl

theorem zonesOf_heap (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) (sep : Separated arch abi s)
    (osep : OffSeparated abi prog s) :
    (zonesOf arch abi prog s sep osep).heap = heapZ abi prog s := rfl

/-- **A collection keeps the stack and `ctx` zones** when it keeps `stackLo`, `stackTop` and
`ctxAddr` (and `ctx` field offsets are the ABI's): the Gc step's `Zn'.stack = Zn.stack`,
`Zn'.ctx = Zn.ctx`. -/
theorem zonesOf_keep (arch : Arch) (abi : Abi) (prog : Prog) {s s' : State W}
    (sep : Separated arch abi s) (osep : OffSeparated abi prog s)
    (sep' : Separated arch abi s') (osep' : OffSeparated abi prog s')
    (lo : s'.stackLo = s.stackLo) (top : s'.stackTop = s.stackTop)
    (ca : s'.proc.ctxAddr = s.proc.ctxAddr) :
    (zonesOf arch abi prog s' sep' osep').stack = (zonesOf arch abi prog s sep osep).stack ∧
      (zonesOf arch abi prog s' sep' osep').ctx = (zonesOf arch abi prog s sep osep).ctx := by
  refine ⟨?_, ?_⟩
  · funext a w; simp only [zonesOf, stackZ, lo, top]
  · funext a w; simp only [zonesOf, ctxZ, ctxA, ca]

/-- **E2-ROOM's `young`**: the new allocation region `[heap, heap + room)` lies in the heap zone
when it starts at or above `youngLo` and ends at or below `heap_limit` (T6: `heap_top + room ≤
heap_limit` after the collection). -/
theorem young_of_room (arch : Arch) (abi : Abi) (prog : Prog) (s : State W)
    (sep : Separated arch abi s) (osep : OffSeparated abi prog s)
    {heap room : Nat} (lo : s.proc.youngLo.toNat ≤ heap)
    (hi : heap + room ≤ (ctxWord abi s .heapLimit).toNat) :
    ∀ a w, heap ≤ a → a + w ≤ heap + room → 0 < w → (zonesOf arch abi prog s sep osep).heap a w := by
  intro a w h1 h2 h3
  exact ⟨h3, .inl ⟨by omega, by omega⟩⟩

/-- **E2-ROOM's `fits`**: `heap + room ≤ 2^64` from the same bound (`heap_limit` is a word). -/
theorem fits_of_room (abi : Abi) (s : State W) {heap room : Nat}
    (hi : heap + room ≤ (ctxWord abi s .heapLimit).toNat) : heap + room ≤ 2 ^ 64 :=
  le_trans hi (le_of_lt (ctxWord abi s .heapLimit).isLt)

end BeamcProofs.CertCheck.ZonesOf
