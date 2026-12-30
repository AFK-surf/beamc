/-
`FullRepr` (G2): how a machine word represents a lowered-SSA value of a given lane type, over a
**heap view** (MachEv r4 design, `machev-design-r4.md` §1, §4).

* `HeapView`: what a representation may read. `stable` holds heap words (MachEv's `heapView`:
  the young generation below the heap top, the heap outside it, the constant area; not the
  stack); `bins` holds the off-heap binary payloads, which only grow. The `legacy` encodings never
  read a heap match context, whose `remaining` / `position` words are the only heap words the
  process mutates in place. MachEv builds the view from its state; this file does not depend on
  MachEv.
* `FullRepr h w v` (mutual with `FullReprElems`): one constructor per encoding family, one
  derivation per value. `legacy`: the leaves of the tagged-term encoding of `beamc_core::abi`
  (small integers, atoms, `[]`, pids, floats, bignums), reused from the legacy refinement
  `RefinesVal` lifted to `FullVal` (`RefinesLegacyWord`), side condition `isCell v = false`;
  `binary` / `subBinary`: bitstrings; `cons` / `tuple`: the cells of `RefinesVal.cons` /
  `RefinesVal.tuple` whose words represent any value, a binary included (FULLREPR-NESTED-BIN).
  `FullRepr.of_legacy` has the old `legacy` constructor's type: every `RefinesVal` encoding is
  a `FullRepr`; on bitstring- and map-free values the two coincide (`FullRepr.iff_legacy`,
  `FullReprFacts`). `closure` / `exportFun`: local and export funs; `entity` (`EntityAt`): references (local, NIF
  resources, external) and external pids and ports, `port`: local ports. `flatMap` / `hamtMap` (FULLREPR-ALL-TERMS PR-C): maps, flat or HAMT (mutual
  with `HamtKids` / `HamtNode` / `HamtPairs`), denoting the canonical binding list `canonPairs`, with
  distinct keys. Key order and hash position do not matter for what a map **denotes**, but beamrt's
  lookups and comparisons read them, so both are premises (`KeysAsc` outside the constant area,
  `AtDigits`): a word whose map beamrt would misread represents nothing. Match contexts and native records
  are added as constructors later.
* `LaneRepr`: raw lanes. `I64` is the word's two's-complement value, `F64` its bits, `Bool` is
  `0` / `1` (the only lane that uses `.bool`; a `Term` boolean is an atom, `fullRepr_not_bool`).
  `RawHeapPtr` is never related.

Results: monotonicity in the view (`FullRepr.mono`: a larger stable view and more binaries keep
every representation, the fact the non-collecting runtime rows rely on), the immediates the F0
fragment uses, and that the immediates hold in every view.
-/
import BeamcProofs.Spec.FullValue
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

/-- **A loaded program's constant data as the runtime reads it**: the words of the read-only constant area,
and the two functions of a map key beamrt lays maps out by. `keyLt a b` is `term::cmp_exact a b =
Less` (`term.rs`), the order of a runtime-built flat map's keys; `keyHash k` is `map::key_hash k`
(`map.rs`), whose 5-bit digits place `k` in a HAMT. Both are functions of the key's value alone (no
address enters them) within one loaded run: atoms compare by their text, and the index of an atom
made at run time depends on the order of creation; a fun hashes its module's `uniq`. So they are
data of the run, not of the program, left uninterpreted here. That needs four trusted facts (TCB
`META-RT`): this node's identity does not change (`cmp_ident` reads the current one; `setnode/2` is
not admitted), and, as for `Runtime.termCmpWord`, an atom's name never changes, every atom word in a
key names an atom already in the table, and every bignum is normalised. `machev-probe` C32 checks
maps against beamrt's own two functions.

`lambda m index arity n` is the code word of the descriptor (`FunEntry`) beamrt makes for the lambda of
module atom `m` and FunT index `index` with `arity` arguments and `n` captures: its x-entry in this
image, `none` when the image has no such lambda. This one is not left open: `LoadsImage.lambdas` fixes it
to the object's own local fun table (`Image.lambdaCode`). That only names the table; that a descriptor in
memory agrees with it is part of `FullRepr.closure`, trusted where a runtime row gives one (`META-RT`).

`rawMark` is the atom that starts beamrt's raw stack trace tuple (`$beamrt_raw_stacktrace`, `prim.rs`
`raw_stacktrace`), the one `GetException` writes and `ReRaise` recognises (`MachEv.RawTrace`). beamrt interns it
at run time, so the program's atom table need not have it: left open here, like `keyLt`. -/
structure ConstArea where
  words : Mem
  keyLt : FullVal → FullVal → Prop
  keyHash : FullVal → UInt64
  lambda : Nat → Nat → Nat → Nat → Option UInt64
  rawMark : Nat

instance : CoeFun ConstArea fun _ => Nat → Option UInt64 := ⟨ConstArea.words⟩

/-- No constant data: no word, no two keys in order and no lambda (for witnesses that hold no map
and no local closure). -/
def ConstArea.empty : ConstArea := ⟨fun _ => none, fun _ _ => False, fun _ => 0, fun _ _ _ _ => none, 0⟩

/-- What a representation may read: the stable words, the off-heap binary payloads (by
binary address, the bytes up to the published length), and the program's constant data. -/
structure HeapView where
  stable : Mem
  bins : Nat → Option (List UInt8)
  consts : ConstArea

/-- `h ≤ h'`: every stable word of `h` is still there in `h'`, and every binary payload of `h`
is a prefix of the payload at the same address in `h'` (an in-place append publishes more bytes
of a payload; the published ones never change, `binary.rs` `RcBinary::used`). The program's
constant data is the same. -/
def HeapView.Le (h h' : HeapView) : Prop :=
  (∀ a x, h.stable a = some x → h'.stable a = some x) ∧
  (∀ a bs, h.bins a = some bs → ∃ bs', h'.bins a = some bs' ∧ bs <+: bs') ∧
  h'.consts = h.consts

/-- `HeapView.Le` is reflexive. -/
theorem HeapView.Le.refl (h : HeapView) : h.Le h :=
  ⟨fun _ _ hx => hx, fun _ bs hb => ⟨bs, hb, List.prefix_refl _⟩, rfl⟩

/-- `HeapView.Le` is transitive. -/
theorem HeapView.Le.trans {a b c : HeapView} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨fun x w h => h2.1 x w (h1.1 x w h), fun x bs h => by
    obtain ⟨bs1, h1', p1⟩ := h1.2.1 x bs h
    obtain ⟨bs2, h2', p2⟩ := h2.2.1 x bs1 h1'
    exact ⟨bs2, h2', p1.trans p2⟩, h2.2.2.trans h1.2.2⟩

/-- The view holds the constant area `area`: its words, and its addresses as the program's. -/
def HeapView.Sees (h : HeapView) (area : Mem) : Prop :=
  ∀ a x, area a = some x → h.stable a = some x ∧ (h.consts a).isSome

/-! ## The layout of a map

A map's words denote a map whatever their order; beamrt also *finds* keys by position, so a map it
is handed must be laid out as it builds them. These conditions are part of `FullRepr`, on the words
a value's representation reads, and not a condition on every word of the heap: the limbs of a bignum
may spell an unsorted flat map that no value is. -/

/-- Each key is below the next (`map.rs` `put`, `sorted_entries`). -/
def KeysAsc (c : ConstArea) (ks : List FullVal) : Prop :=
  ∀ (i : Nat) (a b : FullVal), ks[i]? = some a → ks[i + 1]? = some b → c.keyLt a b

/-- The set bits of a node's 32-bit bitmap, ascending: child `j` sits at slot `(setBits bm)[j]`. -/
def setBits (bm : Nat) : List Nat := (List.range 32).filter fun b => bm.testBit b

/-- The key `k` hashes to the 5-bit digits `path`, the root's first (`hamt_get`: `BITS = 5`). -/
def AtDigits (c : ConstArea) (k : FullVal) (path : List Nat) : Prop :=
  ∀ (i d : Nat), path[i]? = some d → (c.keyHash k).toNat / 32 ^ i % 32 = d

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


/-- A cons cell or a tuple: the values `FullRepr` builds from its `cons` / `tuple` cells. -/
def isCell : FullVal → Bool
  | .cons _ _ => true
  | .tuple _ => true
  | _ => false

/-- Byte offsets of `beamrt::program::FunEntry` (`#[repr(C)]`, `size_of == 40`; asserted at
`crates/beamrt/src/program.rs:209-217`, the arity one also as
`abi_names::term_layout::FUN_ENTRY_ARITY_OFFSET`): the module atom term, the `arity` / `num_free`
word, the `index` / `uniq` word. -/
def funEntryModuleOffset : Nat := 8
def funEntryArityOffset : Nat := 24
def funEntryIndexOffset : Nat := 32

/-- Byte offset of `ResourceHdr::ref_id` in a NIF resource's header (`#[repr(C)]`, asserted at
`crates/beamrt/src/nif/resource.rs`): the reference identity the resource got when it was allocated
(`resource.rs` `alloc`, `scheduler::new_ref_id`) and keeps while it lives. -/
def resourceRefIdOffset : Nat := 40

/-- The node of an entity (pid, port, reference) of another node: its node atom `m` as `m + 1`.
`0` is this node: the local forms (immediate pids and ports, `HDR_REF`, resources) carry no node
word, and an external form never names this node (the ETF decoder turns this node's identities
into the local forms, `dist/etf.rs` `localize_pid` / `localize_port` / `localize_ref`), so the two
never denote one entity. -/
def extNode (m : Nat) : Nat := m + 1

/-- The number of a reference's `u32` words, low word first: `Σ wsᵢ · 2^(32 i)`. Trailing zero
words add nothing, as in beamrt (`[1]` and `[1, 0]` are one reference: `term.rs`
`ref_effective_len`, OTP `utils.c`), and the order of these numbers is `cmp_ref_words`' (more
effective words first, then from the highest word down). -/
def refWordsVal : List Nat → Nat
  | [] => 0
  | w :: ws => w + 2 ^ 32 * refWordsVal ws

/-- The five `u32` words of the four-word local reference layout `[w01][owner][w23][w4 | n << 32]`
(`term.rs` `local_ref_words`, the `a >= 4` arm). -/
def refWords4 (w01 w23 w4 : Nat) : List Nat :=
  [w01 % 2 ^ 32, w01 / 2 ^ 32, w23 % 2 ^ 32, w23 / 2 ^ 32, w4]

/-- `EntityAt h p v`: the boxed object at `p` is a pid, port or reference `v` (`term.rs`, the
`HDR_REF` / `HDR_RESOURCE_BIN` / `HDR_EXT_*` rows of the layout table), one constructor per layout
beamrt builds:
* `ref2`: the runtime's local reference `[hdr(HDR_REF, 2)][unique id][owner pid]` (`heap.rs`
  `make_ref`). The identity is the id word: the owner word is alias routing state, not identity
  (`local_ref_words`). A row whose behaviour reads it (a send to an alias reference is routed by
  the owner, `scheduler.rs`) must take the owner from another trusted fact, not from this value.
* `ref4`: the four-word local layout `[hdr(HDR_REF, 4)][w0 | w1 << 32][0][w2 | w3 << 32][w4 | n << 32]`
  for a reference of `n ≠ 2` words (`make_local_ref_words`, built by the ETF decoder and NIFs).
  The same reference may exist in both layouts: the identity is `refWordsVal` of the first `n`
  words, which is the two-word layout's id when the upper words are zero.
* `resource`: a NIF resource `[hdr(HDR_RESOURCE_BIN, 2)][*ResourceHdr][aux]` (`make_resource_box`).
  It is a reference whose words are `[lo, hi, 0xFFFF_FFFF]` of the resource's `ref_id`
  (`resource_ref_words`, the identity `cmp_ident` and the ETF encoder use), read from the resource
  header (`resourceRefIdOffset`): resource headers are off-heap memory that does not move while
  the resource lives, so the word is a stable word of the view, as a closure's `FunEntry` words are.
* `extRef`: `[hdr(HDR_EXT_REF, 2 + n)][node atom][creation small][w0 small]…[w(n-1) small]`,
  `1 ≤ n ≤ 5` (`make_ext_ref`).
* `extPid` / `extPort`: `[hdr(HDR_EXT_PID / HDR_EXT_PORT, 3)][node atom][id][creation small]`
  (`make_ext_pid` / `make_ext_port`), the id an unsigned integer (`make_uint`: a small or a one-limb
  bignum, read through the legacy encoding). A pid's id word packs `serial << 32 | id`; the value
  keeps the packed number, the identity shape of a local pid (`FullVal.ofVal`'s `.pid`).

Local identities have node `0` and creation `0`, external ones `extNode` of their node atom and
their creation. -/
inductive EntityAt (h : HeapView) (p : Nat) : FullVal → Prop where
  | ref2 {id : Nat} {owner : UInt64} :
      h.stable p = some (makeHeader hdrRef 2) →
      id < 2 ^ 64 → h.stable (p + 8) = some (UInt64.ofNat id) → h.stable (p + 16) = some owner →
      EntityAt h p (.ref ⟨0, 0, id, 0⟩)
  | ref4 {w01 w23 w4 n : Nat} {owner : UInt64} :
      h.stable p = some (makeHeader hdrRef 4) →
      w01 < 2 ^ 64 → h.stable (p + 8) = some (UInt64.ofNat w01) → h.stable (p + 16) = some owner →
      w23 < 2 ^ 64 → h.stable (p + 24) = some (UInt64.ofNat w23) →
      w4 < 2 ^ 32 → 1 ≤ n → n ≤ 5 → h.stable (p + 32) = some (UInt64.ofNat (w4 + n * 2 ^ 32)) →
      EntityAt h p (.ref ⟨0, 0, refWordsVal ((refWords4 w01 w23 w4).take n), 0⟩)
  | resource {oh rid : Nat} {aux : UInt64} :
      h.stable p = some (makeHeader hdrResourceBin 2) →
      oh < 2 ^ 64 → h.stable (p + 8) = some (UInt64.ofNat oh) → h.stable (p + 16) = some aux →
      rid < 2 ^ 64 → h.stable (oh + resourceRefIdOffset) = some (UInt64.ofNat rid) →
      EntityAt h p (.ref ⟨0, 0, refWordsVal [rid % 2 ^ 32, rid / 2 ^ 32, 2 ^ 32 - 1], 0⟩)
  | extRef {m c : Nat} {ws : List Nat} :
      1 ≤ ws.length → ws.length ≤ 5 →
      h.stable p = some (makeHeader hdrExtRef (2 + ws.length)) →
      m < 2 ^ 57 → h.stable (p + 8) = some (encodeAtom m) →
      c < 2 ^ 32 → h.stable (p + 16) = some (encodeSmall c) →
      (∀ w ∈ ws, w < 2 ^ 32) → WordsAt h.stable (p + 24) (ws.map fun w => encodeSmall w) →
      EntityAt h p (.ref ⟨extNode m, c, refWordsVal ws, 0⟩)
  | extPid {m c id : Nat} {iw : UInt64} :
      h.stable p = some (makeHeader hdrExtPid 3) →
      m < 2 ^ 57 → h.stable (p + 8) = some (encodeAtom m) →
      id < 2 ^ 64 → h.stable (p + 16) = some iw → RefinesLegacyWord h.stable iw (.int id) →
      c < 2 ^ 32 → h.stable (p + 24) = some (encodeSmall c) →
      EntityAt h p (.pid ⟨extNode m, c, id, 0⟩)
  | extPort {m c id : Nat} {iw : UInt64} :
      h.stable p = some (makeHeader hdrExtPort 3) →
      m < 2 ^ 57 → h.stable (p + 8) = some (encodeAtom m) →
      id < 2 ^ 64 → h.stable (p + 16) = some iw → RefinesLegacyWord h.stable iw (.int id) →
      c < 2 ^ 32 → h.stable (p + 24) = some (encodeSmall c) →
      EntityAt h p (.port ⟨extNode m, c, id, 0⟩)

mutual
/-- `FullRepr h w v`: word `w` represents the term `v` in heap view `h`. -/
inductive FullRepr (h : HeapView) : BitVec 64 → FullVal → Prop where
  /-- A leaf of the tagged-term encoding of the legacy refinement (small integers, atoms, `[]`,
  pids, boxed floats, bignums), read from the stable words; never a cons cell or a tuple
  (`isCell v = false`: those are `cons` / `tuple`, whose cells hold any representation;
  `FullRepr.of_legacy` reads any `RefinesVal` encoding through both). -/
  | legacy {w : BitVec 64} {v : FullVal} : RefinesLegacyWord h.stable (wordU w) v →
      isCell v = false → FullRepr h w v
  /-- A root binary (heap binary or ProcBin) at the boxed pointer `p + 2`. -/
  | binary {p : Nat} {s : BitSlice} : p % 8 = 0 → p < 2 ^ 64 → BinRoot h p s →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.bitstring s)
  /-- A sub-binary `[hdr(HDR_SUB_BIN, 3)][bit size][bit offset][orig]` over a root binary
  (`make_sub_binary`, `SUB_BIN_SIZE = 1`, `SUB_BIN_OFFSET = 2`, `SUB_BIN_ORIG = 3`): the `size`
  bits of the root from bit `off`. The offset word has `MATCH_CTX_FLAG` (bit 62) clear: a word
  with it set is a match context, whose position the process moves in place, not an immutable
  bitstring. -/
  | subBinary {p q size off : Nat} {root s : BitSlice} :
      p % 8 = 0 → p < 2 ^ 64 → q % 8 = 0 → q < 2 ^ 64 → size < 2 ^ 64 → off < 2 ^ 62 →
      h.stable p = some (makeHeader hdrSubBin 3) →
      h.stable (p + 8) = some (UInt64.ofNat size) →
      h.stable (p + 16) = some (UInt64.ofNat off) →
      h.stable (p + 24) = some (UInt64.ofNat (q + 2)) →
      BinRoot h q root → root.extract off size = some s →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.bitstring s)
  /-- A cons cell at `p + 1` (`TAG_PRIMARY_LIST`): head and tail words at `p` and `p + 8`, each
  representing any value (a binary included). The layout of `RefinesVal.cons`. -/
  | cons {p : Nat} {hw tw : UInt64} {hv tv : FullVal} :
      p % 8 = 0 → p < 2 ^ 64 → h.stable p = some hw → h.stable (p + 8) = some tw →
      FullRepr h (BitVec.ofNat 64 hw.toNat) hv → FullRepr h (BitVec.ofNat 64 tw.toNat) tv →
      FullRepr h (BitVec.ofNat 64 (p + 1)) (.cons hv tv)
  /-- A tuple at `p + 2` (`TAG_PRIMARY_BOXED`): the `hdrTuple` header, then one word per element,
  each representing any value. The layout of `RefinesVal.tuple`. -/
  | tuple {p : Nat} {es : List FullVal} :
      p % 8 = 0 → p < 2 ^ 64 → es.length < 2 ^ 58 →
      h.stable p = some (makeHeader hdrTuple es.length) → FullReprElems h (p + 8) es →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.tuple es)
  /-- A local closure at `p + 2` (`TAG_PRIMARY_BOXED`, `term.rs` `HDR_FUN`): the header with arity
  `1 + captures`, the `FunEntry` pointer `fe` (`heap.rs` `make_fun_from_x`, the inline path of
  `asm_ctx.rs`), then one word per captured value, each representing any value. The identity is
  read from the descriptor's words (`#[repr(C)] FunEntry`, offsets asserted at `program.rs:209-217`,
  `funEntry*Offset`): the module atom term at `+8`, `arity` / `num_free` (little-endian `u32`s) at
  `+24`, `index` in the low half at `+32`. Descriptors are leaked static memory, never moved, so
  their words are stable words of the view. `num_free` agrees with the header's word count. The
  code word at `+0` is the x-entry this image has for that lambda, that arity and that many captures
  (`ConstArea.lambda`): a descriptor of this build's own lambda (`intern_fun_entry` from
  `program::local_fun`), never a remote descriptor the ETF decoder interns
  (`program::resolve_fun_entry`, `code = 0`), whose `(module, index)` may name a real lambda with
  another `uniq`: no lambda's x-entry is `0` (`ClosureLambda.lambdaCode_ne_zero`), so such a closure has no
  representation here (Fable review of #1631). That the word is a function's entry in the image is
  `ClosureLambda.closure_is_lambda`. -/
  | closure {p fe m index arity : Nat} {hi : Nat} {code : UInt64} {caps : List FullVal} :
      p % 8 = 0 → p < 2 ^ 64 → caps.length + 1 < 2 ^ 32 →
      h.stable p = some (makeHeader hdrFun (caps.length + 1)) →
      fe < 2 ^ 64 → h.stable (p + 8) = some (UInt64.ofNat fe) → m < 2 ^ 57 →
      h.stable (fe + funEntryModuleOffset) = some (encodeAtom m) →
      arity < 2 ^ 32 → h.stable (fe + funEntryArityOffset) =
        some (UInt64.ofNat (arity + caps.length * 2 ^ 32)) →
      index < 2 ^ 32 → hi < 2 ^ 32 →
      h.stable (fe + funEntryIndexOffset) = some (UInt64.ofNat (index + hi * 2 ^ 32)) →
      h.stable fe = some code → h.consts.lambda m index arity caps.length = some code →
      FullReprElems h (p + 16) caps →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.fn (.local m index arity) caps)
  /-- An export fun `fun M:F/A` at `p + 2` (`TAG_PRIMARY_BOXED`, `term.rs` `HDR_EXPORT`, the
  layout table at `term.rs:17`): the header with arity `3`, then the module atom, the function
  atom and the arity as a small integer (`heap.rs` `make_export`; the literal `LitNode::ExternalFun` of
  `encode/mod.rs`). It captures nothing. The arity is below `256`, the
  bound of `erlang:make_fun/3` (`bif_apps.rs`), of a literal (`beam/etf.rs`) and of a NIF-built
  one (`nif/heap.rs`, a `u8`); `beamrt_apply_fun_thunk` (`asm_ctx.rs:3516-3576`) and
  `resolve_call`'s `CallTarget::Fun` branch (`exports.rs:1607-1619`) read exactly these words. -/
  | exportFun {p m f arity : Nat} :
      p % 8 = 0 → p < 2 ^ 64 →
      h.stable p = some (makeHeader hdrExport 3) →
      m < 2 ^ 57 → h.stable (p + 8) = some (encodeAtom m) →
      f < 2 ^ 57 → h.stable (p + 16) = some (encodeAtom f) →
      arity < 256 → h.stable (p + 24) = some (encodeSmall arity) →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.fn (.exported m f arity) [])
  /-- A pid, port or reference stored as a boxed object at `p + 2` (`TAG_PRIMARY_BOXED`): local
  references in both layouts, NIF resources, and the external forms (`EntityAt`). The immediate
  forms (a local pid, `legacy`; a local port, `port`) are not boxed. -/
  | entity {p : Nat} {v : FullVal} : p % 8 = 0 → p < 2 ^ 64 → EntityAt h p v →
      FullRepr h (BitVec.ofNat 64 (p + 2)) v
  /-- A local port: the immediate `(n << 6) | TAG_PORT` (`term.rs` `Eterm::from_port`, `abi.rs`
  `TAG_PORT = 0x07`), read from no heap word; the identity shape of a local pid. External ports
  (`HDR_EXT_PORT`) are `entity`. -/
  | port {n : Nat} : n < 2 ^ 58 → FullRepr h (BitVec.ofNat 64 (n * 64 + 7)) (.port ⟨0, 0, n, 0⟩)

  /-- A flat map at `p + 2` (`map.rs` kind 0): `[hdr(HDR_MAP, 1 + 2n)][meta n<<2|0][k0..k(n-1)]
  [v0..v(n-1)]`, keys and values any representation. The runtime's flat maps and the compiler's
  flat literals share this layout (`map.rs` header; `encode/mod.rs` `build_literals`). Key order and
  size do not change what the map denotes. The order does change what beamrt reads: outside the
  constant area `has_ordered_flat_parts` (`map.rs:130-143`) takes every flat map as sorted and
  `map::get` (`:253-260`) may binary-search it, so there the keys ascend (`KeysAsc`). A literal keeps
  the order of its serialized entries, which beamrt checks before it relies on it: no premise.
  The keys are distinct (`ks.Nodup`): a map holds one binding per key. Who owes it: a
  map the runtime builds, the trusted runtime row that returns it; a literal, the compiler's
  literal area. The value is the canonical binding list (`canonPairs`, the order of
  `FullVal.ofVal`), so the layout's key order does not matter. -/
  | flatMap {p n : Nat} {ks vs : List FullVal} :
      p % 8 = 0 → p < 2 ^ 64 → n < 2 ^ 56 → ks.length = n → vs.length = n →
      h.stable p = some (makeHeader hdrMap (1 + 2 * n)) →
      h.stable (p + 8) = some (encodeSmall (4 * n)) →
      FullReprElems h (p + 16) ks → FullReprElems h (p + 16 + 8 * n) vs → ks.Nodup →
      (h.consts p = none → KeysAsc h.consts ks) →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.map (FullVal.canonPairs (ks.zip vs)))
  /-- A HAMT map at `p + 2` (`map.rs` kind 2, the root): `[hdr(HDR_MAP, 2 + c)][meta bitmap<<2|2]
  [size][c children]`, its bindings those of its children in order (`HamtKids`), `size` their
  number, the keys distinct. One child per set bit of the bitmap (`c = popcount bitmap`), and each
  key at the digits of its hash (`HamtKids`, `AtDigits`): what `hamt_get` (`map.rs:263-296`)
  follows. -/
  | hamtMap {p bitmap c : Nat} {es : List (FullVal × FullVal)} :
      p % 8 = 0 → p < 2 ^ 64 → bitmap < 2 ^ 32 → c < 2 ^ 56 → es.length < 2 ^ 56 →
      h.stable p = some (makeHeader hdrMap (2 + c)) →
      h.stable (p + 8) = some (encodeSmall (4 * bitmap + 2)) →
      h.stable (p + 16) = some (encodeSmall es.length) →
      HamtKids h [] (setBits bitmap) (p + 24) c es → (es.map Prod.fst).Nodup →
      FullRepr h (BitVec.ofNat 64 (p + 2)) (.map (FullVal.canonPairs es))

/-- `es` stored in consecutive words of `h.stable` from address `a` (the shape of `RefinesElems`). -/
inductive FullReprElems (h : HeapView) : Nat → List FullVal → Prop where
  | nil {a : Nat} : FullReprElems h a []
  | cons {a : Nat} {w : UInt64} {e : FullVal} {es : List FullVal} :
      h.stable a = some w → FullRepr h (BitVec.ofNat 64 w.toNat) e → FullReprElems h (a + 8) es →
      FullReprElems h a (e :: es)

/-- `HamtKids h path slots a c es`: the `c` HAMT children at `slots` of a node below the hash digits
`path`, in consecutive words from `a`, holding the bindings `es` in order (`map.rs` `for_each`): a
cons child `[K|V]` is one binding, its key at the digits `path` and its slot; a boxed child is an
inner or collision node (`HamtNode`) below them. -/
inductive HamtKids (h : HeapView) :
    List Nat → List Nat → Nat → Nat → List (FullVal × FullVal) → Prop where
  | nil {path : List Nat} {a : Nat} : HamtKids h path [] a 0 []
  | leaf {path slots : List Nat} {b a q c : Nat} {kw vw : UInt64} {k v : FullVal}
      {es : List (FullVal × FullVal)} :
      q % 8 = 0 → q < 2 ^ 64 → h.stable a = some (UInt64.ofNat (q + 1)) →
      h.stable q = some kw → h.stable (q + 8) = some vw →
      FullRepr h (BitVec.ofNat 64 kw.toNat) k → FullRepr h (BitVec.ofNat 64 vw.toNat) v →
      AtDigits h.consts k (path ++ [b]) →
      HamtKids h path slots (a + 8) c es → HamtKids h path (b :: slots) a (c + 1) ((k, v) :: es)
  | node {path slots : List Nat} {b a q c : Nat} {es1 es2 : List (FullVal × FullVal)} :
      q % 8 = 0 → q < 2 ^ 64 → h.stable a = some (UInt64.ofNat (q + 2)) →
      HamtNode h (path ++ [b]) q es1 → HamtKids h path slots (a + 8) c es2 →
      HamtKids h path (b :: slots) a (c + 1) (es1 ++ es2)

/-- A HAMT node below the root at `q`, below the hash digits `path`: an inner node
`[hdr(HDR_MAP, 1 + c)][meta bitmap<<2|1][c children]` (kind 1), above the last level
(`MAX_DEPTH = 12`), or a collision node `[hdr(HDR_MAP, 1 + 2n)][meta n<<2|3][k0 v0 …]` (kind 3)
under all 12, whose keys share the 12 digits; with the bindings it holds in order. -/
inductive HamtNode (h : HeapView) : List Nat → Nat → List (FullVal × FullVal) → Prop where
  | inner {path : List Nat} {q bitmap c : Nat} {es : List (FullVal × FullVal)} :
      bitmap < 2 ^ 32 → c < 2 ^ 56 →
      h.stable q = some (makeHeader hdrMap (1 + c)) →
      h.stable (q + 8) = some (encodeSmall (4 * bitmap + 1)) →
      path.length < 12 →
      HamtKids h path (setBits bitmap) (q + 16) c es → HamtNode h path q es
  | collision {path : List Nat} {q n : Nat} {es : List (FullVal × FullVal)} :
      n < 2 ^ 56 → es.length = n →
      h.stable q = some (makeHeader hdrMap (1 + 2 * n)) →
      h.stable (q + 8) = some (encodeSmall (4 * n + 3)) →
      path.length = 12 → (∀ e ∈ es, AtDigits h.consts e.1 path) →
      HamtPairs h (q + 16) es → HamtNode h path q es

/-- Key / value word pairs in consecutive words from `a` (a collision node's payload). -/
inductive HamtPairs (h : HeapView) : Nat → List (FullVal × FullVal) → Prop where
  | nil {a : Nat} : HamtPairs h a []
  | cons {a : Nat} {kw vw : UInt64} {k v : FullVal} {es : List (FullVal × FullVal)} :
      h.stable a = some kw → h.stable (a + 8) = some vw →
      FullRepr h (BitVec.ofNat 64 kw.toNat) k → FullRepr h (BitVec.ofNat 64 vw.toNat) v →
      HamtPairs h (a + 16) es → HamtPairs h a ((k, v) :: es)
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

/-- An entity survives view growth: its words stay. -/
theorem EntityAt.mono {h h' : HeapView} (le : h.Le h') {p : Nat} {v : FullVal}
    (e : EntityAt h p v) : EntityAt h' p v := by
  cases e with
  | ref2 hd il hi ho => exact .ref2 (le.1 _ _ hd) il (le.1 _ _ hi) (le.1 _ _ ho)
  | ref4 hd l1 h1 ho l2 h2 l3 n1 n5 h3 =>
    exact .ref4 (le.1 _ _ hd) l1 (le.1 _ _ h1) (le.1 _ _ ho) l2 (le.1 _ _ h2) l3 n1 n5 (le.1 _ _ h3)
  | resource hd ol ho ha rl hr =>
    exact .resource (le.1 _ _ hd) ol (le.1 _ _ ho) (le.1 _ _ ha) rl (le.1 _ _ hr)
  | extRef n1 n5 hd ml hm cl hc wl ws =>
    exact .extRef n1 n5 (le.1 _ _ hd) ml (le.1 _ _ hm) cl (le.1 _ _ hc) wl (WordsAt.mono le.1 ws)
  | extPid hd ml hm il hi ri cl hc =>
    obtain ⟨old, rv, eq⟩ := ri
    exact .extPid (le.1 _ _ hd) ml (le.1 _ _ hm) il (le.1 _ _ hi) ⟨old, RefinesVal.mono le.1 rv, eq⟩
      cl (le.1 _ _ hc)
  | extPort hd ml hm il hi ri cl hc =>
    obtain ⟨old, rv, eq⟩ := ri
    exact .extPort (le.1 _ _ hd) ml (le.1 _ _ hm) il (le.1 _ _ hi) ⟨old, RefinesVal.mono le.1 rv, eq⟩
      cl (le.1 _ _ hc)

mutual
/-- **Monotonicity.** A representation survives any growth of the view: the non-collecting
runtime rows only add stable words and binaries, so every live value keeps its representation. -/
theorem FullRepr.mono {h h' : HeapView} (le : h.Le h') :
    ∀ {w : BitVec 64} {v : FullVal}, FullRepr h w v → FullRepr h' w v
  | _, _, .legacy r hc =>
    let ⟨old, rv, eq⟩ := r
    .legacy ⟨old, RefinesVal.mono le.1 rv, eq⟩ hc
  | _, _, .binary al lt b => .binary al lt (b.mono le)
  | _, _, .subBinary al lt ql qt sz of hd hs ho hq b ex =>
    .subBinary al lt ql qt sz of (le.1 _ _ hd) (le.1 _ _ hs) (le.1 _ _ ho) (le.1 _ _ hq)
      (b.mono le) ex
  | _, _, .cons al lt hh ht rh rt =>
    .cons al lt (le.1 _ _ hh) (le.1 _ _ ht) (FullRepr.mono le rh) (FullRepr.mono le rt)
  | _, _, .tuple al lt ln hd es => .tuple al lt ln (le.1 _ _ hd) (FullReprElems.mono le es)
  | _, _, .closure al lt ln hd fl hf ml hm ar ha ix hh hx hc hc0 cs =>
    .closure al lt ln (le.1 _ _ hd) fl (le.1 _ _ hf) ml (le.1 _ _ hm) ar (le.1 _ _ ha) ix hh
      (le.1 _ _ hx) (le.1 _ _ hc) (by rw [le.2.2]; exact hc0) (FullReprElems.mono le cs)
  | _, _, .exportFun al lt hd ml hm fl hf ar ha =>
    .exportFun al lt (le.1 _ _ hd) ml (le.1 _ _ hm) fl (le.1 _ _ hf) ar (le.1 _ _ ha)
  | _, _, .entity al lt e => .entity al lt (e.mono le)
  | _, _, .port hn => .port hn

  | _, _, .flatMap al lt ln kl vl hd hm ks vs nd asc =>
    .flatMap al lt ln kl vl (le.1 _ _ hd) (le.1 _ _ hm) (FullReprElems.mono le ks)
      (FullReprElems.mono le vs) nd (by rw [le.2.2]; exact asc)
  | _, _, .hamtMap al lt bm cl el hd hm hs ks nd =>
    .hamtMap al lt bm cl el (le.1 _ _ hd) (le.1 _ _ hm) (le.1 _ _ hs) (HamtKids.mono le ks) nd

theorem FullReprElems.mono {h h' : HeapView} (le : h.Le h') :
    ∀ {a : Nat} {es : List FullVal}, FullReprElems h a es → FullReprElems h' a es
  | _, _, .nil => .nil
  | _, _, .cons hw re rs => .cons (le.1 _ _ hw) (FullRepr.mono le re) (FullReprElems.mono le rs)

theorem HamtKids.mono {h h' : HeapView} (le : h.Le h') :
    ∀ {path slots : List Nat} {a c : Nat} {es : List (FullVal × FullVal)},
      HamtKids h path slots a c es → HamtKids h' path slots a c es
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .leaf al lt hc hk hv rk rv dg rs =>
    .leaf al lt (le.1 _ _ hc) (le.1 _ _ hk) (le.1 _ _ hv) (FullRepr.mono le rk) (FullRepr.mono le rv)
      (by rw [le.2.2]; exact dg) (HamtKids.mono le rs)
  | _, _, _, _, _, .node al lt hc n rs =>
    .node al lt (le.1 _ _ hc) (HamtNode.mono le n) (HamtKids.mono le rs)

theorem HamtNode.mono {h h' : HeapView} (le : h.Le h') :
    ∀ {path : List Nat} {q : Nat} {es : List (FullVal × FullVal)},
      HamtNode h path q es → HamtNode h' path q es
  | _, _, _, .inner bm cl hd hm dp ks =>
    .inner bm cl (le.1 _ _ hd) (le.1 _ _ hm) dp (HamtKids.mono le ks)
  | _, _, _, .collision nl el hd hm dp dg ps =>
    .collision nl el (le.1 _ _ hd) (le.1 _ _ hm) dp (by rw [le.2.2]; exact dg) (HamtPairs.mono le ps)

theorem HamtPairs.mono {h h' : HeapView} (le : h.Le h') :
    ∀ {a : Nat} {es : List (FullVal × FullVal)}, HamtPairs h a es → HamtPairs h' a es
  | _, _, .nil => .nil
  | _, _, .cons hk hv rk rv rs =>
    .cons (le.1 _ _ hk) (le.1 _ _ hv) (FullRepr.mono le rk) (FullRepr.mono le rv) (HamtPairs.mono le rs)
end

/-! ## The legacy encodings as `FullRepr` -/

theorem wordU_ofNat_toNat (u : UInt64) : wordU (BitVec.ofNat 64 u.toNat) = u := by
  simp [wordU]

theorem ofVals_length' : ∀ es : List Val, (FullVal.ofVals es).length = es.length
  | [] => by simp [FullVal.ofVals]
  | _ :: es => by simp [FullVal.ofVals, ofVals_length' es]

mutual
/-- A legacy encoding is a `FullRepr`: its leaves through `legacy`, its cons cells and tuples
through `cons` / `tuple`. -/
theorem FullRepr.ofRefines {h : HeapView} :
    ∀ {u : UInt64} {o : Val}, RefinesVal h.stable u o →
      FullRepr h (BitVec.ofNat 64 u.toNat) (FullVal.ofVal o)
  | _, _, r@(.small _) => .legacy ⟨_, by rw [wordU_ofNat_toNat]; exact r, rfl⟩ rfl
  | _, _, r@(.atom _) => .legacy ⟨_, by rw [wordU_ofNat_toNat]; exact r, rfl⟩ rfl
  | _, _, r@.nil => .legacy ⟨_, by rw [wordU_ofNat_toNat]; exact r, rfl⟩ rfl
  | _, _, r@(.pid _) => .legacy ⟨_, by rw [wordU_ofNat_toNat]; exact r, rfl⟩ rfl
  | _, _, r@(.float ..) => .legacy ⟨_, by rw [wordU_ofNat_toNat]; exact r, rfl⟩ rfl
  | _, _, r@(.bignum ..) => .legacy ⟨_, by rw [wordU_ofNat_toNat]; exact r, rfl⟩ rfl
  | _, _, .cons (p := p) al lt hh ht rh rt => by
    have e : BitVec.ofNat 64 (UInt64.ofNat (p + 1)).toNat = BitVec.ofNat 64 (p + 1) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [e]
    exact .cons al lt hh ht (FullRepr.ofRefines rh) (FullRepr.ofRefines rt)
  | _, _, .tuple (p := p) (es := es) al lt ln hd els => by
    have e : BitVec.ofNat 64 (UInt64.ofNat (p + 2)).toNat = BitVec.ofNat 64 (p + 2) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [e]
    exact .tuple al lt (by rw [ofVals_length']; exact ln) (by rw [ofVals_length']; exact hd)
      (FullReprElems.ofRefines els)

theorem FullReprElems.ofRefines {h : HeapView} :
    ∀ {a : Nat} {es : List Val}, RefinesElems h.stable a es →
      FullReprElems h a (FullVal.ofVals es)
  | _, _, .nil => .nil
  | _, _, .cons hw re rs => .cons hw (FullRepr.ofRefines re) (FullReprElems.ofRefines rs)
end

/-- **The old constructor, as a theorem.** A legacy encoding (any value `RefinesVal` covers,
cons cells and tuples included) is a `FullRepr`. -/
theorem FullRepr.of_legacy {h : HeapView} {w : BitVec 64} {v : FullVal}
    (r : RefinesLegacyWord h.stable (wordU w) v) : FullRepr h w v := by
  obtain ⟨o, ro, rfl⟩ := r
  have := FullRepr.ofRefines ro
  rwa [show BitVec.ofNat 64 (wordU w).toNat = w by simp [wordU]] at this

/-! ## No raw boolean in the `Term` lane -/

theorem ofVal_ne_bool (old : Val) (b : Bool) : FullVal.ofVal old ≠ .bool b := by
  cases old <;> simp [FullVal.ofVal]

/-- A `Term` word never represents a raw boolean: `.bool` is only the `Bool` lane's. -/
theorem fullRepr_not_bool {h : HeapView} {w : BitVec 64} {b : Bool} :
    ¬ FullRepr h w (.bool b) := by
  intro r
  cases r with
  | legacy r _ =>
    obtain ⟨old, _, eq⟩ := r
    exact ofVal_ne_bool old b eq
  | entity _ _ e => cases e

/-! ## Immediates -/

theorem fullRepr_small {h : HeapView} {n : Int} (hn : IsFixnum n) :
    FullRepr h (BitVec.ofNat 64 (encodeSmall n).toNat) (.int n) := by
  refine .legacy ⟨.int n, ?_, rfl⟩ rfl
  have hw : wordU (BitVec.ofNat 64 (encodeSmall n).toNat) = encodeSmall n := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.small hn

theorem fullRepr_atom {h : HeapView} {id : Nat} (hid : id < 2 ^ 32) :
    FullRepr h (BitVec.ofNat 64 (encodeAtom id).toNat) (.atom id) := by
  refine .legacy ⟨.atom id, ?_, rfl⟩ rfl
  have hw : wordU (BitVec.ofNat 64 (encodeAtom id).toNat) = encodeAtom id := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.atom hid

theorem fullRepr_nil {h : HeapView} :
    FullRepr h (BitVec.ofNat 64 termNil.toNat) .nil := by
  refine .legacy ⟨.nil, ?_, rfl⟩ rfl
  have hw : wordU (BitVec.ofNat 64 termNil.toNat) = termNil := by
    simp [wordU]
  rw [hw]
  exact RefinesVal.nil

end BeamcProofs.Sim
