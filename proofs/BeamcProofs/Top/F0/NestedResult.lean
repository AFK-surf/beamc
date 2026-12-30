/-
# A BIF result with a binary nested in a tuple and a list (FULLREPR-NESTED-WITNESS)

`gmiResult`: `[{ok, <<"x">>}]`, the shape of `erlang:get_module_info/1`'s result (a list of tuples,
one holding a binary). `gmiCells H`: its 8 words laid out from the 8-aligned heap address `H`:
the heap binary `[hdr(HDR_HEAP_BIN, 2)][8][0x78]` at `H`, the tuple `[hdr(tuple, 2)][ok][H + 2]` at
`H + 24`, the cons cell `[H + 26][nil]` at `H + 48`. `gmiCells_repr`: stored in a view, the list
pointer `H + 49` represents `gmiResult` through `FullRepr.cons` / `FullRepr.tuple` / `binary`.
-/
import BeamcProofs.Sim.FullReprAlloc

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.F0.NestedResult

open BeamcProofs.Spec BeamcProofs.Sim

/-- The bits of `<<"x">>`. -/
def binX : BitSlice := ⟨(BitSlice.ofBytes (wordsBytes [0x78])).bits.take 8⟩

/-- `[{ok, <<"x">>}]` (`ok` is atom 2). -/
def gmiResult : FullVal := .cons (.tuple [.atom 2, .bitstring binX]) .nil

/-- The words of `gmiResult` from address `H`. -/
def gmiCells (H : Nat) : List UInt64 :=
  [makeHeader hdrHeapBin 2, UInt64.ofNat 8, 0x78,
   makeHeader hdrTuple 2, encodeAtom 2, UInt64.ofNat (H + 2),
   UInt64.ofNat (H + 26), termNil]

theorem gmiCells_length (H : Nat) : (gmiCells H).length = 8 := rfl

/-- **The cells represent the result.** -/
theorem gmiCells_repr {h : HeapView} {H : Nat} (al : H % 8 = 0) (lt : H + 64 ≤ 2 ^ 64)
    (cells : WordsAt h.stable H (gmiCells H)) :
    FullRepr h (BitVec.ofNat 64 (H + 49)) gmiResult := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, -⟩ := cells
  -- the binary at `H`
  have bin : FullRepr h (BitVec.ofNat 64 (H + 2)) (.bitstring binX) :=
    .binary al (by omega) (.heap (ws := [0x78]) (by decide) (by decide) c0 c1 ⟨c2, trivial⟩)
  -- the tuple at `H + 24`
  have atomOk : FullRepr h (BitVec.ofNat 64 (encodeAtom 2).toNat) (.atom 2) := fullRepr_atom (by decide)
  have binW : BitVec.ofNat 64 (UInt64.ofNat (H + 2)).toNat = BitVec.ofNat 64 (H + 2) := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have tup : FullRepr h (BitVec.ofNat 64 (H + 24 + 2)) (.tuple [.atom 2, .bitstring binX]) := by
    refine .tuple (by omega) (by omega) (by decide)
      (by rw [show H + 24 = H + 8 + 8 + 8 by omega]; exact c3) ?_
    refine .cons (by rw [show H + 24 + 8 = H + 8 + 8 + 8 + 8 by omega]; exact c4) atomOk
      (.cons (by rw [show H + 24 + 8 + 8 = H + 8 + 8 + 8 + 8 + 8 by omega]; exact c5) ?_ .nil)
    rw [binW]; exact bin
  -- the cons cell at `H + 48`
  have tupW : BitVec.ofNat 64 (UInt64.ofNat (H + 26)).toNat = BitVec.ofNat 64 (H + 24 + 2) := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have nilR : FullRepr h (BitVec.ofNat 64 termNil.toNat) .nil := fullRepr_nil
  have r := FullRepr.cons (h := h) (p := H + 48) (by omega) (by omega)
    (by rw [show H + 48 = H + 8 + 8 + 8 + 8 + 8 + 8 by omega]; exact c6)
    (by rw [show H + 48 + 8 = H + 8 + 8 + 8 + 8 + 8 + 8 + 8 by omega]; exact c7)
    (by rw [tupW]; exact tup) nilR
  rw [show H + 48 + 1 = H + 49 by omega] at r
  exact r

end BeamcProofs.Top.F0.NestedResult
