/-
`FullRepr` (G2): how a machine word represents a lowered-SSA value of a given lane type, over a
**heap view** (MachEv r4 design, `machev-design-r4.md` §1, §4).

* `HeapView`: what a representation may read. `stable` holds heap words (MachEv's `heapView`:
  the young generation below the heap top, the heap outside it, the constant area; not the
  stack); `bins` holds the off-heap binary payloads, which only grow. The `legacy` encodings never
  read a heap match context, whose `remaining` / `position` words are the only heap words the
  process mutates in place. MachEv builds the view from its state; this file does not depend on
  MachEv.
* `FullRepr h w v`: an inductive with one constructor per encoding family. Today only `legacy`:
  the tagged-term encoding of `beamc_core::abi`, reused from the legacy refinement `RefinesVal`
  and lifted to `FullVal` (`RefinesLegacyWord`). Match contexts, references and remote
  identities are added as constructors later.
* `LaneRepr`: raw lanes. `I64` is the word's two's-complement value, `F64` its bits, `Bool` is
  `0` / `1` (the only lane that uses `.bool`; a `Term` boolean is an atom, `fullRepr_not_bool`).
  `RawHeapPtr` is never related.

Results: monotonicity in the view (`FullRepr.mono`: a larger stable view and more binaries keep
every representation, the fact the non-collecting runtime rows rely on), the immediates the F0
fragment uses, and that the immediates hold in every view.
-/
import BeamcProofs.Spec.FullValueOrder
import BeamcProofs.Sim.MachToIsa.Memory
import BeamcCore.Opt.Types

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open BeamcProofs.Spec

/-- The machine memory as a word memory: every 8-byte aligned address reads the little-endian
word stored there. MachEv restricts it to the stable regions to build a `HeapView`. -/
def Memory.words (m : Memory) : Mem := fun a =>
  if a % 8 = 0 ∧ a < 2 ^ 64 then some (UInt64.ofNat (m.read64 (BitVec.ofNat 64 a)).toNat) else none

/-- A machine word as the `UInt64` of the term encoding. -/
def wordU (w : BitVec 64) : UInt64 := UInt64.ofNat w.toNat

/-- What a representation may read: the stable words and the off-heap binary payloads (by
binary address, the bytes up to the published length). -/
structure HeapView where
  stable : Mem
  bins : Nat → Option (List UInt8)
  /-- The runtime's map key hash, `beamrt::map::key_hash k = hash_term(k, 0x4D41_5053)`
  (`map.rs:37`, `term.rs:1882`): a parameter of the run (MachEv takes it from `Prog`), the same
  in every view. `hash_term` is structural ("equal (`=:=`) terms hash equally regardless of heap
  location", `term.rs:1878`), so a collection that moves keys leaves it unchanged. Its agreement
  with the Rust function is the open row HAMT-HASH-SSOT. -/
  keyHash : FullVal → UInt64

/-- `h ≤ h'`: every stable word of `h` is still there in `h'`, and every binary payload of `h`
is a prefix of the payload at the same address in `h'` (an in-place append publishes more bytes
of a payload; the published ones never change, `binary.rs` `RcBinary::used`). -/
def HeapView.Le (h h' : HeapView) : Prop :=
  (∀ a x, h.stable a = some x → h'.stable a = some x) ∧
  (∀ a bs, h.bins a = some bs → ∃ bs', h'.bins a = some bs' ∧ bs <+: bs') ∧
  h'.keyHash = h.keyHash

/-- The words `ws` are stored in consecutive 8-byte words of `m` from address `a`. -/
def WordsAt (m : Mem) : Nat → List UInt64 → Prop
  | _, [] => True
  | a, w :: ws => m a = some w ∧ WordsAt m (a + 8) ws

theorem WordsAt.mono {m m' : Mem} (sub : ∀ a x, m a = some x → m' a = some x) :
    ∀ {a : Nat} {ws : List UInt64}, WordsAt m a ws → WordsAt m' a ws
  | _, [], _ => trivial
  | _, _ :: _, ⟨h, t⟩ => ⟨sub _ _ h, WordsAt.mono sub t⟩

/-- The little-endian bytes of a word. -/
def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (w.toNat / 2 ^ (8 * i))

/-- The bytes of consecutive words, in address order. -/
def wordsBytes (ws : List UInt64) : List UInt8 := ws.flatMap wordBytes

/-- `BinRoot h p s`: an 8-aligned root binary object at `p` holds the bitstring `s`
(`beamrt::binary::parts`, the layouts of `beamc_core::abi_names::term_layout`):
* `heap`: `[hdr(HDR_HEAP_BIN, 1 + n)][bit size][n data words]`, the bits the first `bit size`
  bits of the data bytes (`alloc_heap_binary`, `HEAP_BIN_DATA = 2`);
* `refc` (ProcBin): `[hdr(HDR_REFC_BIN, 2)][byte size][RcBinary address]`, the bytes the first
  `byte size` bytes of the off-heap payload published at that address (`make_refc_binary`,
  `REFC_BIN_BLOB = 2`). The term's own size is at most the published length: an append that
  publishes more bytes leaves the bytes this term covers unchanged. -/
inductive BinRoot (h : HeapView) (p : Nat) : BitSlice → Prop where
  | heap {bits : Nat} {ws : List UInt64} :
      ws.length < 2 ^ 57 → bits ≤ 64 * ws.length →
      h.stable p = some (makeHeader hdrHeapBin (ws.length + 1)) →
      h.stable (p + 8) = some (UInt64.ofNat bits) →
      WordsAt h.stable (p + 16) ws →
      BinRoot h p ⟨(BitSlice.ofBytes (wordsBytes ws)).bits.take bits⟩
  | refc {len rc : Nat} {bs : List UInt8} :
      len < 2 ^ 61 → rc < 2 ^ 64 →
      h.stable p = some (makeHeader hdrRefcBin 2) →
      h.stable (p + 8) = some (UInt64.ofNat len) →
      h.stable (p + 16) = some (UInt64.ofNat rc) →
      h.bins rc = some bs → len ≤ bs.length →
      BinRoot h p (BitSlice.ofBytes (bs.take len))


/-! ## HAMT maps (`beamrt::map`)

A large map is a hash array mapped trie (`map.rs:6-11`): a root node
`[hdr(MAP, 2 + c)][meta bitmap<<2|2][size][c children]`, inner nodes
`[hdr(MAP, 1 + c)][meta bitmap<<2|1][c children]` and collision nodes
`[hdr(MAP, 1 + 2n)][meta n<<2|3][k0 v0 .. k(n-1) v(n-1)]` (`alloc_node`, `emit_collision`). A child is
a leaf cons `[K|V]` or a boxed inner or collision node. The node at level `d` places a key in the
slot `(hash >>> 5·d) &&& 31` of its bitmap; its children are stored in ascending slot order
(`hamt_get`, `map.rs:263-296`). Collision nodes appear only at level `hamtMaxDepth = 12`
(`build_hamt`, `map.rs:1183`), so their keys share the low 60 hash bits. The representation does
not require the trie to be canonical: a removal lifts a lone leaf or turns a two-key collision into
a leaf (`hamt_take`, `map.rs:1779`, `:1806`); every lookup only needs the slot invariant. -/

/-- `MAX_DEPTH` (`map.rs:26`). -/
def hamtMaxDepth : Nat := 12

/-- The slot of a key hash at level `d` (`BITS = 5`, `map.rs:25`), for `d < hamtMaxDepth`. -/
def hamtSlot (hash : UInt64) (d : Nat) : Nat := hash.toNat / 2 ^ (5 * d) % 32

/-- The small integer `meta` word of a map node: `(x << MAP_KIND_SHIFT) | kind`
(`term_layout.rs:20`, `map.rs:31`). -/
def mapMeta (x kind : Nat) : UInt64 := encodeSmall (x * 4 + kind)

/-- `i` is the lowest set bit of the bitmap `bm`. -/
def LowBit (bm i : Nat) : Prop := bm.testBit i = true ∧ ∀ j < i, bm.testBit j = false

/-- The number of set bits of `bm` below bit `i`: the position of slot `i`'s child,
`(bitmap & ((1 << idx) - 1)).count_ones()` (`map.rs:283`). -/
def popBelow (bm i : Nat) : Nat := ((List.range i).filter fun j => bm.testBit j).length

mutual

/-- `FullRepr h w v`: word `w` represents the term `v` in heap view `h`. -/
inductive FullRepr (h : HeapView) : BitVec 64 → FullVal → Prop where
  /-- The tagged-term encoding of the legacy refinement (immediates, cons, tuples, boxed floats,
  bignums), read from the stable words. -/
  | legacy {w : BitVec 64} {v : FullVal} : RefinesLegacyWord h.stable (wordU w) v → FullRepr h w v
  /-- A root binary (heap binary or ProcBin) at the boxed pointer `p + 2`. -/
  | binary {p : Nat} {s : BitSlice} : p % 8 = 0 → p < 2 ^ 64 → BinRoot h p s →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.bitstring s)
  /-- A sub-binary `[hdr(HDR_SUB_BIN, 3)][bit size][bit offset][orig]` over a root binary
  (`make_sub_binary`, `SUB_BIN_SIZE = 1`, `SUB_BIN_OFFSET = 2`, `SUB_BIN_ORIG = 3`): the `size`
  bits of the root from bit `off`. The offset word has `MATCH_CTX_FLAG` (bit 62) clear: a word
  with it set is a match context, whose position the process moves in place, not an immutable
  bitstring. `orig` is required to be a root (`BinRoot`): the producers resolve their source to the root
  first with `binary::unwrap_root` (`b_binary_part` in `bif.rs`, `sub_binary` in `nif/heap.rs`), and
  the compiled direct-data path (`heap_bs_direct_data`, `mach/hot_path.rs`) only reads one level,
  sending any other shape to the generic match path. A chain `sub → sub → root`, which
  `parts` / `unwrap_root` would also walk, is therefore not represented: a completeness gap, not
  a soundness one. -/
  | subBinary {p q size off : Nat} {root s : BitSlice} :
      p % 8 = 0 → p < 2 ^ 64 → q % 8 = 0 → q < 2 ^ 64 → size < 2 ^ 64 → off < 2 ^ 62 →
      h.stable p = some (makeHeader hdrSubBin 3) →
      h.stable (p + 8) = some (UInt64.ofNat size) →
      h.stable (p + 16) = some (UInt64.ofNat off) →
      h.stable (p + 24) = some (UInt64.ofNat (q + 2)) →
      BinRoot h q root → root.extract off size = some s →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.bitstring s)
  /-- A cons cell `[head | tail]` at `p` (`TAG_PRIMARY_LIST`) of any two values. -/
  | cons {p : Nat} {hw tw : UInt64} {x y : FullVal} :
      p % 8 = 0 → p < 2 ^ 64 → h.stable p = some hw → h.stable (p + 8) = some tw →
      FullRepr h (BitVec.ofNat 64 hw.toNat) x → FullRepr h (BitVec.ofNat 64 tw.toNat) y →
      FullRepr h (BitVec.ofNat 64 (p + 1)) (.cons x y)
  /-- A tuple `[hdr(TUPLE, n)][e0 .. e(n-1)]` of any values. -/
  | tuple {p : Nat} {es : List FullVal} :
      p % 8 = 0 → p < 2 ^ 64 → es.length < 2 ^ 58 →
      h.stable p = some (makeHeader hdrTuple es.length) → ElemsRepr h (p + 8) es →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.tuple es)
  /-- A flatmap `[hdr(MAP, 1 + 2n)][meta n<<2|0][k0 .. k(n-1)][v0 .. v(n-1)]` with `n ≤ 32`
  (`FLAT_MAX`, `alloc_flat`, `map.rs:5`): the map whose bindings, in the canonical `keyCmp`
  order, are exactly the stored pairs `(kᵢ, vᵢ)`. The stored order is not assumed: runtime
  flatmaps are sorted by the runtime's key order, beamc literal flatmaps keep the order of the
  serialized entries (`has_ordered_flat_parts`, `map.rs:128`). -/
  | flat {p n : Nat} {ks vs : List FullVal} {es : List (FullVal × FullVal)} :
      p % 8 = 0 → p < 2 ^ 64 → n ≤ 32 → ks.length = n → vs.length = n →
      h.stable p = some (makeHeader hdrMap (1 + 2 * n)) →
      h.stable (p + 8) = some (mapMeta n 0) →
      ElemsRepr h (p + 16) ks → ElemsRepr h (p + 16 + 8 * n) vs →
      FullVal.KeysAsc es → (∀ kv, kv ∈ es ↔ kv ∈ ks.zip vs) → n = es.length →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.map es)
  /-- A HAMT root at `p` with bitmap `bm` and `n` bindings: the map whose bindings, in the
  canonical `keyCmp` order (`FullVal.KeysAsc`), are exactly the trie's leaves. -/
  | hamt {p bm c n : Nat} {leaves es : List (FullVal × FullVal)} :
      p % 8 = 0 → p < 2 ^ 64 → bm < 2 ^ 32 → bm ≠ 0 → 2 + c < 2 ^ 58 →
      h.stable p = some (makeHeader hdrMap (2 + c)) →
      h.stable (p + 8) = some (mapMeta bm 2) →
      h.stable (p + 16) = some (encodeSmall n) →
      HamtChildren h 0 bm (p + 24) c leaves →
      FullVal.KeysAsc es → (∀ kv, kv ∈ es ↔ kv ∈ leaves) → n = es.length →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.map es)

/-- `es` stored in consecutive words from address `a`, each representing its value. -/
inductive ElemsRepr (h : HeapView) : Nat → List FullVal → Prop where
  | nil {a : Nat} : ElemsRepr h a []
  | cons {a : Nat} {w : UInt64} {e : FullVal} {es : List FullVal} :
      h.stable a = some w → FullRepr h (BitVec.ofNat 64 w.toNat) e → ElemsRepr h (a + 8) es →
      ElemsRepr h a (e :: es)

/-- The child word `w` of a level-`d` node holds the leaves `bs`. -/
inductive HamtChild (h : HeapView) : Nat → UInt64 → List (FullVal × FullVal) → Prop where
  /-- A leaf cons `[K|V]` at `q`. -/
  | leaf {d q : Nat} {kw vw : UInt64} {k v : FullVal} :
      q % 8 = 0 → q < 2 ^ 64 → h.stable q = some kw → h.stable (q + 8) = some vw →
      FullRepr h (BitVec.ofNat 64 kw.toNat) k → FullRepr h (BitVec.ofNat 64 vw.toNat) v →
      HamtChild h d (UInt64.ofNat (q + 1)) [(k, v)]
  /-- An inner node (kind 1) at `q`, at level `d + 1`. -/
  | inner {d q bm c : Nat} {bs : List (FullVal × FullVal)} :
      d + 1 < hamtMaxDepth → q % 8 = 0 → q < 2 ^ 64 → bm < 2 ^ 32 → bm ≠ 0 → 1 + c < 2 ^ 58 →
      h.stable q = some (makeHeader hdrMap (1 + c)) →
      h.stable (q + 8) = some (mapMeta bm 1) →
      HamtChildren h (d + 1) bm (q + 16) c bs →
      HamtChild h d (UInt64.ofNat (q + 2)) bs
  /-- A collision node (kind 3) at `q`, at level `hamtMaxDepth`. -/
  | coll {d q : Nat} {bs : List (FullVal × FullVal)} :
      d + 1 = hamtMaxDepth → q % 8 = 0 → q < 2 ^ 64 → 2 ≤ bs.length → bs.length < 2 ^ 57 →
      h.stable q = some (makeHeader hdrMap (1 + 2 * bs.length)) →
      h.stable (q + 8) = some (mapMeta bs.length 3) →
      HamtPairs h (q + 16) bs →
      HamtChild h d (UInt64.ofNat (q + 2)) bs

/-- The `c` children from address `a` of a level-`d` node with bitmap `bm`, holding the leaves
`bs`: one child per set bit, in ascending bit order, each holding only keys of its slot. -/
inductive HamtChildren (h : HeapView) :
    Nat → Nat → Nat → Nat → List (FullVal × FullVal) → Prop where
  | nil {d a : Nat} : HamtChildren h d 0 a 0 []
  | cons {d bm a c i : Nat} {w : UInt64} {bs₁ bs₂ : List (FullVal × FullVal)} :
      LowBit bm i → h.stable a = some w → HamtChild h d w bs₁ →
      (∀ kv ∈ bs₁, hamtSlot (h.keyHash kv.1) d = i) →
      HamtChildren h d (bm ^^^ 2 ^ i) (a + 8) c bs₂ →
      HamtChildren h d bm a (c + 1) (bs₁ ++ bs₂)

/-- The key / value word pairs of a collision node from address `a`. -/
inductive HamtPairs (h : HeapView) : Nat → List (FullVal × FullVal) → Prop where
  | nil {a : Nat} : HamtPairs h a []
  | cons {a : Nat} {kw vw : UInt64} {k v : FullVal} {bs : List (FullVal × FullVal)} :
      h.stable a = some kw → h.stable (a + 8) = some vw →
      FullRepr h (BitVec.ofNat 64 kw.toNat) k → FullRepr h (BitVec.ofNat 64 vw.toNat) v →
      HamtPairs h (a + 16) bs → HamtPairs h a ((k, v) :: bs)

end

/-- The representation of a value of lane type `t` (`ssa::ValType`). -/
def LaneRepr (h : HeapView) : BeamcCore.Opt.ssa.ValType → BitVec 64 → FullVal → Prop
  | .Term, w, v => FullRepr h w v
  | .I64, w, v => v = .i64 (Int64.ofInt w.toInt)
  | .F64, w, v => v = .f64 (wordU w)
  | .Bool, w, v => (w = 0 ∧ v = .bool false) ∨ (w = 1 ∧ v = .bool true)
  | .RawHeapPtr, _, _ => False

/-! ## Monotonicity -/

mutual
theorem RefinesVal.mono {m m' : Mem} (sub : ∀ a x, m a = some x → m' a = some x) :
    ∀ {w : UInt64} {v : Val}, RefinesVal m w v → RefinesVal m' w v
  | _, _, .small h => .small h
  | _, _, .atom h => .atom h
  | _, _, .nil => .nil
  | _, _, .pid h => .pid h
  | _, _, .cons al lt hh ht rh rt =>
    .cons al lt (sub _ _ hh) (sub _ _ ht) (RefinesVal.mono sub rh) (RefinesVal.mono sub rt)
  | _, _, .tuple al lt ln hd es => .tuple al lt ln (sub _ _ hd) (RefinesElems.mono sub es)
  | _, _, .float al lt hd hb => .float al lt (sub _ _ hd) (sub _ _ hb)
  | _, _, .bignum al lt nf ln hd ls lv =>
    .bignum al lt nf ln (sub _ _ hd) (RefinesLimbs.mono sub ls) lv

theorem RefinesElems.mono {m m' : Mem} (sub : ∀ a x, m a = some x → m' a = some x) :
    ∀ {a : Nat} {es : List Val}, RefinesElems m a es → RefinesElems m' a es
  | _, _, .nil => .nil
  | _, _, .cons hw re rs => .cons (sub _ _ hw) (RefinesVal.mono sub re) (RefinesElems.mono sub rs)

theorem RefinesLimbs.mono {m m' : Mem} (sub : ∀ a x, m a = some x → m' a = some x) :
    ∀ {a : Nat} {ls : List UInt64}, RefinesLimbs m a ls → RefinesLimbs m' a ls
  | _, _, .nil => .nil
  | _, _, .cons hw rs => .cons (sub _ _ hw) (RefinesLimbs.mono sub rs)
end

theorem take_of_prefix {bs bs' : List UInt8} (pre : bs <+: bs') {n : Nat} (hn : n ≤ bs.length) :
    bs'.take n = bs.take n := by
  obtain ⟨t, rfl⟩ := pre
  exact List.take_append_of_le_length hn

/-- A root binary survives view growth: its words stay, and a refc payload only grows past the
bytes the term covers. -/
theorem BinRoot.mono {h h' : HeapView} (le : h.Le h') {p : Nat} {s : BitSlice}
    (b : BinRoot h p s) : BinRoot h' p s := by
  cases b with
  | heap ln bl hd hb ws => exact .heap ln bl (le.1 _ _ hd) (le.1 _ _ hb) (WordsAt.mono le.1 ws)
  | refc ln rl hd hl hr hp hle =>
    obtain ⟨bs', hp', pre⟩ := le.2.1 _ _ hp
    rw [← take_of_prefix pre hle]
    exact .refc ln rl (le.1 _ _ hd) (le.1 _ _ hl) (le.1 _ _ hr) hp'
      (Nat.le_trans hle pre.length_le)

mutual

/-- **Monotonicity.** A representation survives any growth of the view: the non-collecting
runtime rows only add stable words and binaries, so every live value keeps its representation. -/
theorem FullRepr.mono {h h' : HeapView} (le : h.Le h') :
    ∀ {w : BitVec 64} {v : FullVal}, FullRepr h w v → FullRepr h' w v
  | _, _, .legacy r => by
    obtain ⟨old, rv, eq⟩ := r
    exact .legacy ⟨old, RefinesVal.mono le.1 rv, eq⟩
  | _, _, .binary al lt b => .binary al lt (b.mono le)
  | _, _, .subBinary al lt ql qt sz of hd hs ho hq b ex =>
    .subBinary al lt ql qt sz of (le.1 _ _ hd) (le.1 _ _ hs) (le.1 _ _ ho) (le.1 _ _ hq)
      (b.mono le) ex
  | _, _, .cons al lt hh ht rh rt =>
    .cons al lt (le.1 _ _ hh) (le.1 _ _ ht) (FullRepr.mono le rh) (FullRepr.mono le rt)
  | _, _, .tuple al lt ln hd es => .tuple al lt ln (le.1 _ _ hd) (ElemsRepr.mono le es)
  | _, _, .flat al lt nl kl vl hd hm ks vs asc mem len =>
    .flat al lt nl kl vl (le.1 _ _ hd) (le.1 _ _ hm) (ElemsRepr.mono le ks) (ElemsRepr.mono le vs)
      asc mem len
  | _, _, .hamt al lt bl bn cl hd hm hn cs asc mem len =>
    .hamt al lt bl bn cl (le.1 _ _ hd) (le.1 _ _ hm) (le.1 _ _ hn) (HamtChildren.mono le cs) asc
      mem len

theorem ElemsRepr.mono {h h' : HeapView} (le : h.Le h') :
    ∀ {a : Nat} {es : List FullVal}, ElemsRepr h a es → ElemsRepr h' a es
  | _, _, .nil => .nil
  | _, _, .cons hw r rs => .cons (le.1 _ _ hw) (FullRepr.mono le r) (ElemsRepr.mono le rs)

theorem HamtChild.mono {h h' : HeapView} (le : h.Le h') :
    ∀ {d : Nat} {w : UInt64} {bs : List (FullVal × FullVal)}, HamtChild h d w bs → HamtChild h' d w bs
  | _, _, _, .leaf al lt hk hv rk rv =>
    .leaf al lt (le.1 _ _ hk) (le.1 _ _ hv) (FullRepr.mono le rk) (FullRepr.mono le rv)
  | _, _, _, .inner dl al lt bl bn cl hd hm cs =>
    .inner dl al lt bl bn cl (le.1 _ _ hd) (le.1 _ _ hm) (HamtChildren.mono le cs)
  | _, _, _, .coll dl al lt l2 lb hd hm ps =>
    .coll dl al lt l2 lb (le.1 _ _ hd) (le.1 _ _ hm) (HamtPairs.mono le ps)

theorem HamtChildren.mono {h h' : HeapView} (le : h.Le h') :
    ∀ {d bm a c : Nat} {bs : List (FullVal × FullVal)},
      HamtChildren h d bm a c bs → HamtChildren h' d bm a c bs
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons lb hw ch slot rest =>
    .cons lb (le.1 _ _ hw) (HamtChild.mono le ch) (by rw [le.2.2]; exact slot)
      (HamtChildren.mono le rest)

theorem HamtPairs.mono {h h' : HeapView} (le : h.Le h') :
    ∀ {a : Nat} {bs : List (FullVal × FullVal)}, HamtPairs h a bs → HamtPairs h' a bs
  | _, _, .nil => .nil
  | _, _, .cons hk hv rk rv rest =>
    .cons (le.1 _ _ hk) (le.1 _ _ hv) (FullRepr.mono le rk) (FullRepr.mono le rv)
      (HamtPairs.mono le rest)

end

/-! ## No raw boolean in the `Term` lane -/

theorem ofVal_ne_bool (old : Val) (b : Bool) : FullVal.ofVal old ≠ .bool b := by
  cases old <;> simp [FullVal.ofVal]

/-- A `Term` word never represents a raw boolean: `.bool` is only the `Bool` lane's. -/
theorem fullRepr_not_bool {h : HeapView} {w : BitVec 64} {b : Bool} :
    ¬ FullRepr h w (.bool b) := by
  intro r
  cases r with
  | legacy r =>
    obtain ⟨old, _, eq⟩ := r
    exact ofVal_ne_bool old b eq

/-! ## Immediates -/

theorem fullRepr_small {h : HeapView} {n : Int} (hn : IsFixnum n) :
    FullRepr h (BitVec.ofNat 64 (encodeSmall n).toNat) (.int n) := by
  refine .legacy ⟨.int n, ?_, rfl⟩
  have hw : wordU (BitVec.ofNat 64 (encodeSmall n).toNat) = encodeSmall n := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.small hn

theorem fullRepr_atom {h : HeapView} {id : Nat} (hid : id < 2 ^ 32) :
    FullRepr h (BitVec.ofNat 64 (encodeAtom id).toNat) (.atom id) := by
  refine .legacy ⟨.atom id, ?_, rfl⟩
  have hw : wordU (BitVec.ofNat 64 (encodeAtom id).toNat) = encodeAtom id := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.atom hid

theorem fullRepr_nil {h : HeapView} :
    FullRepr h (BitVec.ofNat 64 termNil.toNat) .nil := by
  refine .legacy ⟨.nil, ?_, rfl⟩
  have hw : wordU (BitVec.ofNat 64 termNil.toNat) = termNil := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.nil

end BeamcProofs.Sim
