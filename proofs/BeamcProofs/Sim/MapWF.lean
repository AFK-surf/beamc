import BeamcProofs.Sim.FullRepr
import BeamcProofs.Sim.MachEv

/-!
# `MapWF`: the maps of a heap view are laid out as beamrt builds and reads them (LV)

The map conjunct of V5's heap well-formedness invariant `HeapWF` (`FULLREPR-MAP-WF`). `FullRepr`'s map
constructors relate a word to the map its bindings denote whatever the layout; beamrt's lookups and
comparisons also depend on the layout:

* a **flat** map outside the literal area has its keys sorted (`has_ordered_flat_parts`,
  `map.rs:130-143`; `map::get` binary-searches it, `:231-260`);
* a **HAMT** node's children sit at the slots of their keys' hash digits, five bits per level
  (`hamt_get`, `map.rs:263-296`; `BITS = 5`, `MAX_DEPTH = 12`), the child index of slot `b` being
  the number of set bitmap bits below `b`, and `c = popcount bitmap`.

`MapWF` quantifies over the map objects a term reaches (`FullRepr h w (.map m)`), not over every word
with a map header's bit pattern: raw words (float payloads, bignum digits, binary data) may carry that
pattern (R3, SEG-NO-MAP-HDR). It reads the state only through the heap view `h` (V5: label steps keep
it), and takes two **uninterpreted parameters**, trusted in V5's `HeapWF` text and checked by the
machev-probe's map item (owner V5):

* `mapHash h k`: beamrt's `hash_term` of the key word `k` read in `h` (`key_hash`, a `u64`);
* `mapKeyLt h a b`: beamrt's `term::cmp_exact a b = Less` on key words (`map.rs` `put`). That it
  agrees with the spec's `FullVal.keyCmp` is not claimed here (Fable #1622 P2-2).

The literal area is `prog.literals`'s domain (beamrt's `heap::is_literal`; that beamrt's `off` never
overlaps it is in V5's trusted text).
-/

namespace BeamcProofs.Sim

open BeamcProofs.Spec
open BeamcProofs.Sim

/-- The 5-bit hash digit of level `d`. -/
def hashDigit (x : UInt64) (d : Nat) : Nat := (x.toNat >>> (5 * d)) % 32

/-- The set bits of a 32-bit bitmap, ascending: child `j` of a node sits at slot `(setBits bm)[j]`. -/
def setBits (bm : Nat) : List Nat := (List.range 32).filter fun b => bm.testBit b

/-- The key word `k` hashes to the digits `path` on the levels above (and at) its node. -/
def DigitsMatch (mapHash : HeapView → BitVec 64 → UInt64) (h : HeapView) (k : UInt64)
    (path : List Nat) : Prop :=
  ∀ i (hi : i < path.length), hashDigit (mapHash h k.toBitVec) i = path[i]

/-- The `c` children of a node with bitmap `bm`, from address `base`, at depth `d` below the digits
`path`: `c = popcount bm`; a leaf child (a cons cell `q + 1`, key at `q`) has its key at the slot's
digit; a node child (`q + 2`) satisfies `sub q (d + 1) (path ++ [slot])`. -/
def KidsOK (mapHash : HeapView → BitVec 64 → UInt64) (h : HeapView)
    (sub : Nat → Nat → List Nat → Prop) (bm c base d : Nat) (path : List Nat) : Prop :=
  c = (setBits bm).length ∧
  ∀ j (hj : j < (setBits bm).length) (cw : UInt64), h.stable (base + 8 * j) = some cw →
    (cw.toNat % 8 = 1 → ∀ k, h.stable (cw.toNat - 1) = some k →
      DigitsMatch mapHash h k (path ++ [(setBits bm)[j]])) ∧
    (cw.toNat % 8 = 2 → sub (cw.toNat - 2) (d + 1) (path ++ [(setBits bm)[j]]))

/-- **A HAMT sub-node** at `q`, depth `d`, below the digits `path` (`fuel` bounds the depth; beamrt
nests at most `MAX_DEPTH = 12` levels below the root): an inner node (meta kind 1) has well-placed
children, a collision node (meta kind 3) has every key matching `path`. -/
def HamtSubOK (mapHash : HeapView → BitVec 64 → UInt64) (h : HeapView) :
    Nat → Nat → Nat → List Nat → Prop
  | 0, _, _, _ => False
  | fuel + 1, q, d, path =>
    (∀ (bm c : Nat), h.stable q = some (makeHeader hdrMap (1 + c)) →
      h.stable (q + 8) = some (encodeSmall (4 * (bm : Int) + 1)) →
      KidsOK mapHash h (HamtSubOK mapHash h fuel) bm c (q + 16) d path) ∧
    (∀ (n : Nat), h.stable (q + 8) = some (encodeSmall (4 * (n : Int) + 3)) →
      ∀ (i : Nat), i < n → ∀ k, h.stable (q + 16 + 16 * i) = some k → DigitsMatch mapHash h k path)

/-- **The map object at `w`** (`w - 2` its address) is laid out as beamrt builds and reads it. -/
def MapAtWF (mapHash : HeapView → BitVec 64 → UInt64)
    (mapKeyLt : HeapView → BitVec 64 → BitVec 64 → Prop) (prog : MachEv.Prog) (h : HeapView)
    (w : BitVec 64) : Prop :=
  let p := w.toNat - 2
  -- flat (meta kind 0), outside the literal area: keys strictly increasing in beamrt's order
  (∀ (n : Nat), h.stable (p + 8) = some (encodeSmall (4 * (n : Int))) → (prog.literals p).isNone →
    ∀ (i : Nat), i + 1 < n → ∀ a b, h.stable (p + 16 + 8 * i) = some a →
      h.stable (p + 16 + 8 * (i + 1)) = some b → mapKeyLt h a.toBitVec b.toBitVec) ∧
  -- HAMT root (meta kind 2): children from `p + 24`, depth 0, no digits above
  (∀ (bm c : Nat), h.stable p = some (makeHeader hdrMap (2 + c)) →
    h.stable (p + 8) = some (encodeSmall (4 * (bm : Int) + 2)) →
    KidsOK mapHash h (HamtSubOK mapHash h 13) bm c (p + 24) 0 [])

/-- **`MapWF`** (V5's `HeapWF` map conjunct): every map object a term reaches in the view is laid
out as beamrt builds and reads it. -/
def MapWF (mapHash : HeapView → BitVec 64 → UInt64)
    (mapKeyLt : HeapView → BitVec 64 → BitVec 64 → Prop) (prog : MachEv.Prog) (h : HeapView) :
    Prop :=
  ∀ w m, FullRepr h w (.map m) → MapAtWF mapHash mapKeyLt prog h w

/-- A view that holds no word satisfies `MapWF` (every condition reads a stored word). -/
theorem mapAtWF_empty (mapHash : HeapView → BitVec 64 → UInt64)
    (mapKeyLt : HeapView → BitVec 64 → BitVec 64 → Prop) (prog : MachEv.Prog)
    (bins : Nat → Option (List UInt8)) (w : BitVec 64) :
    MapAtWF mapHash mapKeyLt prog ⟨fun _ => none, bins⟩ w := by
  refine ⟨fun _ h => ?_, fun _ _ h => ?_⟩ <;> simp at h

theorem mapWF_empty (mapHash : HeapView → BitVec 64 → UInt64)
    (mapKeyLt : HeapView → BitVec 64 → BitVec 64 → Prop) (prog : MachEv.Prog)
    (bins : Nat → Option (List UInt8)) :
    MapWF mapHash mapKeyLt prog ⟨fun _ => none, bins⟩ :=
  fun w _ _ => mapAtWF_empty mapHash mapKeyLt prog bins w

end BeamcProofs.Sim
