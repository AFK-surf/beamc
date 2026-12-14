/-
The encode validator's export table (V1b, `IMAGE-EXPORTS-AGREE`): when `meta::export_rows`
accepts the `beamc_export_table` bytes `t` for `prog`, the table has `|prog.exports|` rows, every
row is some export of `prog` (module, function, arity) with a non-zero x-entry, and every export
of `prog` is some row (the `seen` pass). Read with `Top.rdLe32` (the little-endian `u32` the runtime
reads), the facts `Image.ofProgram`'s `Top.exportRows` needs.
-/
import BeamcProofs.Top.Orch
import BeamcProofs.Lift.AtomTable
import BeamcProofs.EncodeVerify
import BeamcProofs.Top.Pipeline

open Aeneas Aeneas.Std Result ControlFlow
set_option maxHeartbeats 1000000

namespace BeamcProofs.EncodeVerify.Exports

open BeamcCore.Verify
open BeamcProofs.Top.Orch (bind_eq_ok loop_ind add1_ok)
open BeamcProofs.Top (rdLe32 exportRows)

private theorem add_val {a b c : Std.Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this; simp at this; exact this.2.1

private theorem mul_val {a b c : Std.Usize} (h : a * b = ok c) : c.val = a.val * b.val := by
  have e := UScalar.mul_equiv a b
  have h' : UScalar.mul a b = ok c := h
  rw [h'] at e; simp at e; exact e.2.1

private theorem or_shift8 (x : Nat) (b : BitVec 8) : x <<< 8 ||| b.toNat = x * 256 + b.toNat := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

/-- Aeneas' `BitVec.fromLEBytes` as a number: the bytes little-endian. -/
theorem fromLEBytes_toNat : ∀ l : List (BitVec 8),
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b acc => b.toNat + 256 * acc) 0
  | [] => by simp [BitVec.fromLEBytes]
  | b :: l => by
    have ih := fromLEBytes_toNat l
    have hr := (BitVec.fromLEBytes l).isLt
    have hb := b.isLt
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth]
    simp only [List.length_cons, List.foldr_cons, ← ih]
    generalize (BitVec.fromLEBytes l).toNat = r at hr ⊢
    have hW : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 2 ^ 8 := by
      rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow
    have h1 : b.toNat % 2 ^ (8 * (l.length + 1)) = b.toNat := Nat.mod_eq_of_lt (by
      rw [hW]; calc b.toNat < 2 ^ 8 := hb
        _ ≤ 2 ^ (8 * l.length) * 2 ^ 8 := Nat.le_mul_of_pos_left _ hpos)
    have h2 : r % 2 ^ (8 * (l.length + 1)) = r := Nat.mod_eq_of_lt (by
      rw [hW]; calc r < 2 ^ (8 * l.length) := hr
        _ ≤ 2 ^ (8 * l.length) * 2 ^ 8 := Nat.le_mul_of_pos_right _ (by norm_num))
    have h3 : (r <<< 8) % 2 ^ (8 * (l.length + 1)) = r <<< 8 := Nat.mod_eq_of_lt (by
      rw [hW, Nat.shiftLeft_eq]; exact Nat.mul_lt_mul_of_pos_right hr (by norm_num))
    rw [h1, h2, h3, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
    ring

/-- `u32::from_le_bytes` of four bytes, as a number. -/
theorem u32_from_le_bytes_val (b0 b1 b2 b3 : Std.U8) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
      b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * b3.val := by
  have e : (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
      (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv]).toNat := rfl
  have h0 : b0.bv.toNat = b0.val := rfl
  have h1 : b1.bv.toNat = b1.val := rfl
  have h2 : b2.bv.toNat = b2.val := rfl
  have h3 : b3.bv.toNat = b3.val := rfl
  rw [e, fromLEBytes_toNat]
  simp only [List.foldr_cons, List.foldr_nil, h0, h1, h2, h3]
  omega

/-- `rd32` returning a value: the four bytes at `pos`, read little-endian. -/
theorem rd32_some {t : Slice Std.U8} {pos : Std.Usize} {v : Std.U32}
    (h : encode.verify.rd32 t pos = ok (some v)) : rdLe32 t.val pos.val = some v.val := by
  unfold encode.verify.rd32 at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv := add_val hi
  by_cases hc : i ≤ Slice.len t
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
    have hv := Result.ok_injective h
    simp only [Option.some.injEq] at hv
    subst hv
    have hi9' : core.num.U32.from_le_bytes (Array.make 4#usize [i2, i4, i6, i8]) = i9 := by
      simpa [lift] using hi9
    obtain ⟨_, e2⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hi2
    obtain ⟨_, e4⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hi4
    obtain ⟨_, e6⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hi6
    obtain ⟨_, e8⟩ := BeamcProofs.Top.Orch.orch_slice_index_ok hi8
    have v3 := add_val hi3
    have v5 := add_val hi5
    have v7 := add_val hi7
    norm_num at v3 v5 v7 hiv
    have hc' : i.val ≤ t.val.length := by
      have := hc; scalar_tac
    have hiv' : i.val = pos.val + 4 := by have := add_val hi; simpa using this
    rw [← hi9', u32_from_le_bytes_val]
    have h0 : pos.val < t.val.length := by omega
    have h1 : pos.val + 1 < t.val.length := by omega
    have h2 : pos.val + 2 < t.val.length := by omega
    have h3 : pos.val + 3 < t.val.length := by omega
    have g0 : t.val[pos.val]? = some i2 := by rw [e2]; exact List.getElem?_eq_getElem h0
    have g1 : t.val[pos.val + 1]? = some i4 := by rw [e4]; simp [v3, List.getElem?_eq_getElem h1]
    have g2 : t.val[pos.val + 2]? = some i6 := by rw [e6]; simp [v5, List.getElem?_eq_getElem h2]
    have g3 : t.val[pos.val + 3]? = some i8 := by rw [e8]; simp [v7, List.getElem?_eq_getElem h3]
    simp [rdLe32, g0, g1, g2, g3]
  · simp [hc] at h

/-- Row `j` of an export table `t` names export `e` (module, function, arity) and has a non-zero
x-entry. -/
def RowOk {α : Type} (t : List Std.U8) (j : Nat) (e : Std.U32 × Std.U32 × Std.U32 × α) : Prop :=
  rdLe32 t (8 + 24 * j) = some e.1.val ∧ rdLe32 t (8 + 24 * j + 4) = some e.2.1.val ∧
    rdLe32 t (8 + 24 * j + 8) = some e.2.2.1.val ∧
    ∃ xe, rdLe32 t (8 + 24 * j + 20) = some xe ∧ xe ≠ 0

/-- The x-entry the export table holds for row `j` of export `e`: the word at `+20` is the
x-entry of `e`'s function in the compiled program (`out.funcs[fid].xentry`, `export_row_ok`). -/
def RowXe (out : encode.CompiledProgram) (t : List Std.U8) (j : Nat)
    (e : Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId) : Prop :=
  ∃ hg : UScalar.val (e.2.2.2 : Std.U32) < out.funcs.val.length,
    rdLe32 t (8 + 24 * j + 20) = some (out.funcs.val[UScalar.val (e.2.2.2 : Std.U32)]'hg).xentry.val

private theorem eq_some_true {a b : Option Std.U32} {r : Bool}
    (h : BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.cmp.PartialEqU32 a b = ok r)
    (hr : r = true) : a = b := by
  subst hr
  cases a <;> cases b <;>
    simp_all [BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.PartialEqU32, read_discriminant] <;>
    first | decide | (revert h; decide) | skip

private theorem getElem_idx_congr {β : Type} (l : List β) {i j : Nat} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- `export_row_ok` accepting row `k` for export `idx`: the export exists and row `k` names it,
with a non-zero x-entry whose word is the x-entry of the export's function (`RowXe`). -/
theorem export_row_ok_true_x (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (t : Slice Std.U8) (cabi : Slice Std.U32) (k idx : Std.Usize)
    (h : encode.verify.meta.export_row_ok prog out t cabi k idx = ok true) :
    ∃ hi : idx.val < prog.exports.val.length, RowOk t.val k.val prog.exports.val[idx.val] ∧
      RowXe out t.val k.val prog.exports.val[idx.val] := by
  unfold encode.verify.meta.export_row_ok at h
  obtain ⟨⟨m, f, ar, fid⟩, he, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hil, hev⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok he
  refine ⟨hil, ?_⟩
  rw [← hev]
  try dsimp only at h
  obtain ⟨g, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hgv : g.val = UScalar.val (fid : Std.U32) := by
    rw [← (Result.ok_injective (show lift (UScalar.cast .Usize fid) = ok g from hg))]
    exact BeamcProofs.Lift.AtomTable.cast_u32_usize fid
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨row, hrow, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv := mul_val hi
  have hrowv := add_val hrow
  norm_num at hiv hrowv
  split at h
  swap; · cases Result.ok_injective h
  split at h
  swap; · cases Result.ok_injective h
  split at h
  swap; · cases Result.ok_injective h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap; · cases Result.ok_injective h
  rename_i hbt
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap; · cases Result.ok_injective h
  rename_i hb1t
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap; · cases Result.ok_injective h
  rename_i hb2t
  obtain ⟨i6, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hcfl, hcfv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hcf
  obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap; · cases Result.ok_injective h
  obtain ⟨i7, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap; · cases Result.ok_injective h
  obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o5, ho5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b5, hb5, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap; · cases Result.ok_injective h
  rename_i hb5t
  have hx : (cf.xentry != 0#u32) = true := Result.ok_injective h
  have e0 := eq_some_true hb hbt
  have e1 := eq_some_true hb1 hb1t
  have e2 := eq_some_true hb2 hb2t
  have e5 := eq_some_true hb5 hb5t
  subst e0 e1 e2 e5
  have v4 := add_val hi4
  have v5 := add_val hi5
  have v9 := add_val hi9
  norm_num at v4 v5 v9
  have r0 := rd32_some ho
  have r1 := rd32_some ho1
  have r2 := rd32_some ho2
  have r5 := rd32_some ho5
  have hfl : UScalar.val (fid : Std.U32) < out.funcs.val.length := by rw [← hgv]; exact hcfl
  refine ⟨⟨?_, ?_, ?_, cf.xentry.val, ?_, ?_⟩, ⟨hfl, ?_⟩⟩
  · rw [← r0, hrowv, hiv]
  · rw [← r1, v4, hrowv, hiv]
  · rw [← r2, v5, hrowv, hiv]
  · rw [← r5, v9, hrowv, hiv]
  · intro h0
    have : cf.xentry = 0#u32 := by scalar_tac
    simp [this] at hx
  · show rdLe32 t.val (8 + 24 * k.val + 20) = some (out.funcs.val[UScalar.val (fid : Std.U32)]'hfl).xentry.val
    rw [getElem_idx_congr out.funcs.val hgv.symm hfl hcfl, ← hcfv, ← r5, v9, hrowv, hiv]

/-- `export_row_ok` accepting row `k` for export `idx`: the export exists and row `k` names it,
with a non-zero x-entry. -/
theorem export_row_ok_true (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (t : Slice Std.U8) (cabi : Slice Std.U32) (k idx : Std.Usize)
    (h : encode.verify.meta.export_row_ok prog out t cabi k idx = ok true) :
    ∃ hi : idx.val < prog.exports.val.length, RowOk t.val k.val prog.exports.val[idx.val] :=
  let ⟨hi, hr, _⟩ := export_row_ok_true_x prog out t cabi k idx h
  ⟨hi, hr⟩

/-- The `ne` on `Option<u32>` returning `false`: the two are equal. -/
private theorem ne_opt_false {a b : Option Std.U32} {r : Bool}
    (h : core.cmp.PartialEq.ne.trait_default
      (BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32) a b = ok r)
    (hr : r = false) : a = b := by
  subst hr
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default] at h
  obtain ⟨e, he, h⟩ := (bind_eq_ok _ _ _).mp h
  have : e = true := by
    have h' := Result.ok_injective h
    cases e <;> simp_all
  exact eq_some_true he this

/-- Export `x` of `v`, as an `Option`. -/
def RowOf {α : Type} (t : List Std.U8) (v : List (Std.U32 × Std.U32 × Std.U32 × α)) (j x : Nat) :
    Prop :=
  ∃ e, v[x]? = some e ∧ RowOk t j e

/-- `RowOf` with the row's x-entry word (`RowXe`). -/
def RowOfX (out : encode.CompiledProgram) (t : List Std.U8)
    (v : List (Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId)) (j x : Nat) : Prop :=
  ∃ e, v[x]? = some e ∧ RowOk t j e ∧ RowXe out t j e

theorem RowOfX.rowOf {out t v j x} (h : RowOfX out t v j x) : RowOf t v j x :=
  let ⟨e, he, hr, _⟩ := h
  ⟨e, he, hr⟩

/-- The row loop of `export_rows`: from `(true, all false, 0)`, ending `true` means every row is
some export (`RowOfX`) and every export it marked has a row. -/
theorem export_rows_loop2_ok_x (P : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (t : Slice Std.U8) (cabi : Slice Std.U32) (n : Std.Usize)
    (by_arity by_mf : alloc.vec.Vec Std.U32) (seen : alloc.vec.Vec Bool)
    (hseen : ∀ x, x < n.val → seen.val[x]? = some false) (hsl : seen.val.length = n.val)
    (okf : Bool) (seenf : alloc.vec.Vec Bool)
    (h : encode.verify.meta.export_rows_loop2 P.atom_table P.functions P.exports P.literals P.on_load
      P.records out t cabi n by_arity by_mf true seen 0#usize = ok (okf, seenf)) :
    seenf.val.length = n.val ∧
    (okf = true → (∀ j < n.val, ∃ x, RowOfX out t.val P.exports.val j x) ∧
      (∀ x < n.val, seenf.val[x]? = some true → ∃ j < n.val, RowOfX out t.val P.exports.val j x)) := by
  unfold encode.verify.meta.export_rows_loop2 at h
  refine loop_ind _ (fun (z : Bool × alloc.vec.Vec Bool × Std.Usize) => n.val + 1 - z.2.2.val)
    (fun z => z.2.1.val.length = n.val ∧ z.2.2.val ≤ n.val ∧
      (z.1 = true → (∀ j < z.2.2.val, ∃ x, RowOfX out t.val P.exports.val j x) ∧
        (∀ x < n.val, z.2.1.val[x]? = some true → ∃ j < z.2.2.val, RowOfX out t.val P.exports.val j x)))
    (fun (y : Bool × alloc.vec.Vec Bool) => y.2.val.length = n.val ∧
      (y.1 = true → (∀ j < n.val, ∃ x, RowOfX out t.val P.exports.val j x) ∧
        (∀ x < n.val, y.2.val[x]? = some true → ∃ j < n.val, RowOfX out t.val P.exports.val j x)))
    ?_ (true, seen, 0#usize) (okf, seenf) ?_ h
  · rintro ⟨ok1, sn, k⟩ ⟨hlen, hle, hinv⟩
    dsimp only at hlen hle hinv
    simp only [encode.verify.meta.export_rows_loop2.body]
    constructor
    · intro y hy
      by_cases hlt : k < n
      · simp only [hlt, ↓reduceIte] at hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · simp only [hlt, ↓reduceIte] at hy
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        have hkn : k.val = n.val := by
          have : ¬ k.val < n.val := hlt
          omega
        refine ⟨hlen, fun hok => ?_⟩
        obtain ⟨h1, h2⟩ := hinv hok
        exact ⟨fun j hj => h1 j (by omega), fun x hx hs => by
          obtain ⟨j, hj, hr⟩ := h2 x hx hs; exact ⟨j, by omega, hr⟩⟩
    · intro x' hx
      by_cases hlt : k < n
      · simp only [hlt, ↓reduceIte] at hx
        have hltv : k.val < n.val := hlt
        obtain ⟨i, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i2, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨idx, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨m, f, ar, fid⟩, hmfa, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨hidx, -⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hmfa
        try dsimp only at hx
        obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hok2' : ok2 = true → ok1 = true := by
          intro h2
          subst h2
          split at hok2
          · obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            obtain ⟨⟨pm, pf, par, _⟩, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            change (if pm = m then (if pf = f then (if par = ar then ok false else ok ok1)
              else ok ok1) else ok ok1) = ok true at hok2
            split at hok2 <;> (try split at hok2) <;> (try split at hok2) <;>
              first | exact (Result.ok_injective hok2) | cases Result.ok_injective hok2
          · exact (Result.ok_injective hok2)
        obtain ⟨⟨_, back⟩, hback, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨hbk, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hback
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hk1v := add1_ok _ _ hk1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        dsimp only
        refine ⟨⟨by rw [hset]; simp [hlen], by omega, fun hok => ?_⟩, by omega⟩
        simp only [Bool.and_eq_true] at hok
        obtain ⟨ho2, hbt⟩ := hok
        subst hbt
        obtain ⟨h1, h2⟩ := hinv (hok2' ho2)
        obtain ⟨hix, hrow, hxe⟩ := export_row_ok_true_x _ out t cabi k idx hb
        have hrowof : RowOfX out t.val P.exports.val k.val idx.val :=
          ⟨_, List.getElem?_eq_getElem hix, hrow, hxe⟩
        refine ⟨fun j hj => ?_, fun x hxn hs => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < k.val + 1 by omega) with hj' | hj'
          · exact h1 j hj'
          · subst hj'; exact ⟨idx.val, hrowof⟩
        · rw [hset] at hs
          by_cases hxi : x = idx.val
          · subst hxi; exact ⟨k.val, by omega, hrowof⟩
          · rw [List.getElem?_set_ne (Ne.symm hxi)] at hs
            obtain ⟨j, hj, hr⟩ := h2 x hxn hs
            exact ⟨j, by omega, hr⟩
      · simp only [hlt, ↓reduceIte] at hx
        cases Result.ok_injective hx
  · refine ⟨hsl, by simp, fun _ => ⟨fun j hj => by simp at hj, fun x hx hs => ?_⟩⟩
    rw [hseen x hx] at hs
    cases hs

/-- The row loop of `export_rows`: from `(true, all false, 0)`, ending `true` means every row is
some export (`RowOf`) and every export it marked has a row. -/
theorem export_rows_loop2_ok (P : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (t : Slice Std.U8) (cabi : Slice Std.U32) (n : Std.Usize)
    (by_arity by_mf : alloc.vec.Vec Std.U32) (seen : alloc.vec.Vec Bool)
    (hseen : ∀ x, x < n.val → seen.val[x]? = some false) (hsl : seen.val.length = n.val)
    (okf : Bool) (seenf : alloc.vec.Vec Bool)
    (h : encode.verify.meta.export_rows_loop2 P.atom_table P.functions P.exports P.literals P.on_load
      P.records out t cabi n by_arity by_mf true seen 0#usize = ok (okf, seenf)) :
    seenf.val.length = n.val ∧
    (okf = true → (∀ j < n.val, ∃ x, RowOf t.val P.exports.val j x) ∧
      (∀ x < n.val, seenf.val[x]? = some true → ∃ j < n.val, RowOf t.val P.exports.val j x)) := by
  obtain ⟨hl, hr⟩ := export_rows_loop2_ok_x P out t cabi n by_arity by_mf seen hseen hsl okf seenf h
  refine ⟨hl, fun hok => ?_⟩
  obtain ⟨h1, h2⟩ := hr hok
  exact ⟨fun j hj => let ⟨x, hx⟩ := h1 j hj; ⟨x, hx.rowOf⟩,
    fun x hx hs => let ⟨j, hj, hr⟩ := h2 x hx hs; ⟨j, hj, hr.rowOf⟩⟩

/-- The `seen` pass of `export_rows`: ending `true` means it started `true` and every flag is
set. -/
theorem export_rows_loop3_ok (n : Std.Usize) (seen : alloc.vec.Vec Bool) (ok1 okf : Bool)
    (h : encode.verify.meta.export_rows_loop3 n ok1 seen 0#usize = ok okf) (hok : okf = true) :
    ok1 = true ∧ ∀ x < n.val, x < seen.val.length → seen.val[x]? = some true := by
  unfold encode.verify.meta.export_rows_loop3 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => n.val + 1 - z.2.val)
    (fun z => z.2.val ≤ n.val ∧ (z.1 = true → ok1 = true ∧ ∀ x < z.2.val, seen.val[x]? = some true))
    (fun y => y = true → ok1 = true ∧ ∀ x < n.val, x < seen.val.length → seen.val[x]? = some true)
    ?_ (ok1, 0#usize) okf ?_ h hok
  · rintro ⟨o, e⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv
    simp only [encode.verify.meta.export_rows_loop3.body]
    constructor
    · intro y hy
      by_cases hlt : e < n
      · simp only [hlt, ↓reduceIte] at hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · simp only [hlt, ↓reduceIte] at hy
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        intro ho
        have hen : e.val = n.val := by have : ¬ e.val < n.val := hlt; omega
        obtain ⟨h1, h2⟩ := hinv ho
        exact ⟨h1, fun x hx _ => h2 x (by omega)⟩
    · intro x' hx
      by_cases hlt : e < n
      · simp only [hlt, ↓reduceIte] at hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨hbl, hbv⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok hb
        obtain ⟨e1, he1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have he1v := add1_ok _ _ he1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        have hltv : e.val < n.val := hlt
        dsimp only
        refine ⟨⟨by omega, fun ho => ?_⟩, by omega⟩
        simp only [Bool.and_eq_true] at ho
        obtain ⟨ho1, hbt⟩ := ho
        obtain ⟨h1, h2⟩ := hinv ho1
        refine ⟨h1, fun x hx => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show x < e.val + 1 by omega) with hx' | hx'
        · exact h2 x hx'
        · subst hx'; rw [List.getElem?_eq_getElem hbl, ← hbv, hbt]
      · simp only [hlt, ↓reduceIte] at hx
        cases Result.ok_injective hx
  · exact ⟨by simp, fun h => ⟨h, fun x hx => by simp at hx⟩⟩

/-- **`export_rows` accepting**: the table's count is `|prog.exports|`, every row is some export
of `prog` with a non-zero x-entry, whose word at `+20` is its function's `out.funcs[fid].xentry` (`RowOfX`), and every export of `prog` is some row. -/
theorem export_rows_ok_xentry (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (t : Slice Std.U8) (cabi : Slice Std.U32)
    (h : encode.verify.meta.export_rows prog out t cabi = ok (.Ok ())) :
    rdLe32 t.val 0 = some prog.exports.val.length ∧
    (∀ j < prog.exports.val.length, ∃ x, RowOfX out t.val prog.exports.val j x) ∧
    (∀ x < prog.exports.val.length, ∃ j < prog.exports.val.length, RowOfX out t.val prog.exports.val j x) := by
  unfold encode.verify.meta.export_rows at h
  have hn : (alloc.vec.Vec.len prog.exports).val = prog.exports.val.length := by
    simp [alloc.vec.Vec.len]
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = 4294967295 := by
    have := Result.ok_injective (show lift (UScalar.cast .Usize core.num.U32.MAX) = ok i from hi)
    rw [← this]; simp [core.num.U32.MAX]; decide
  by_cases hbig : alloc.vec.Vec.len prog.exports > i
  · simp only [hbig, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  simp only [hbig, ↓reduceIte] at h
  have hnb : prog.exports.val.length ≤ 4294967295 := by
    have : ¬ (alloc.vec.Vec.len prog.exports).val > i.val := hbig
    omega
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  rename_i hbf
  have hoi := ne_opt_false hb (by simpa using hbf)
  rw [hoi] at ho
  have hi4v : i4.val = prog.exports.val.length := by
    have := Result.ok_injective (show lift (UScalar.cast .U32 (alloc.vec.Vec.len prog.exports)) = ok i4 from hi4)
    rw [← this]; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; rw [hn]; omega
  have hcount := rd32_some ho
  rw [hi4v] at hcount
  obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨by_arity, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨by_mf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨seen, hseen, h⟩ := (bind_eq_ok _ _ _).mp h
  have hsv : seen.val = (alloc.vec.Vec.new Bool).val.resize (alloc.vec.Vec.len prog.exports).val false := by
    have s := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool)
      (alloc.vec.Vec.len prog.exports) false rfl
    rw [hseen] at s
    exact (WP.spec_ok seen).mp s
  obtain ⟨⟨ok1, seen1⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, hl3, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  rename_i hok2
  obtain ⟨hok1, hall⟩ := export_rows_loop3_ok _ _ _ _ hl3 hok2
  obtain ⟨hsl1, hrows⟩ := export_rows_loop2_ok_x prog out t cabi (alloc.vec.Vec.len prog.exports)
    by_arity by_mf seen
    (fun x hx => by rw [hsv]; simp [List.resize, List.getElem?_replicate]; omega)
    (by rw [hsv]; simp [List.resize]) ok1 seen1 hl2
  obtain ⟨hr1, hr2⟩ := hrows hok1
  rw [hn] at hr1 hr2 hsl1 hall
  refine ⟨hcount, hr1, fun x hx => hr2 x hx (hall x hx (by omega))⟩

/-- **`export_rows` accepting**: the table's count is `|prog.exports|`, every row is some export
of `prog` with a non-zero x-entry, and every export of `prog` is some row. -/
theorem export_rows_ok (prog : BeamcCore.Mach.mach.PhysMachProgram) (out : encode.CompiledProgram)
    (t : Slice Std.U8) (cabi : Slice Std.U32)
    (h : encode.verify.meta.export_rows prog out t cabi = ok (.Ok ())) :
    rdLe32 t.val 0 = some prog.exports.val.length ∧
    (∀ j < prog.exports.val.length, ∃ x, RowOf t.val prog.exports.val j x) ∧
    (∀ x < prog.exports.val.length, ∃ j < prog.exports.val.length, RowOf t.val prog.exports.val j x) := by
  obtain ⟨hc, h1, h2⟩ := export_rows_ok_xentry prog out t cabi h
  exact ⟨hc, fun j hj => let ⟨x, hx⟩ := h1 j hj; ⟨x, hx.rowOf⟩,
    fun x hx => let ⟨j, hj, hr⟩ := h2 x hx; ⟨j, hj, hr.rowOf⟩⟩

/-! ## The image's export rows (`exportRows`, as `Image.ofProgram` reads them) -/

private theorem mapM_some {α β} (g : α → Option β) (G : α → β) :
    ∀ l : List α, (∀ a ∈ l, g a = some (G a)) → l.mapM g = some (l.map G)
  | [], _ => by simp
  | a :: l, h => by
    have ha := h a (by simp)
    have hl := mapM_some g G l (fun b hb => h b (by simp [hb]))
    simp [List.mapM_cons, ha, hl]

/-- **The export rows of an accepted table**: `exportRows` reads it, every export of `v` is (by
module, function, arity) some row, and every row is some export of `v` with a non-zero x-entry. -/
theorem exportRows_of_rows {α : Type} (t : List Std.U8) (v : List (Std.U32 × Std.U32 × Std.U32 × α))
    (hc : rdLe32 t 0 = some v.length)
    (h1 : ∀ j < v.length, ∃ x, RowOf t v j x)
    (h2 : ∀ x < v.length, ∃ j < v.length, RowOf t v j x) :
    ∃ L, exportRows t = some L ∧
      (∀ e ∈ v, ∃ r ∈ L, r.1 = e.1.val ∧ r.2.1 = e.2.1.val ∧ r.2.2.1 = e.2.2.1.val) ∧
      (∀ r ∈ L, r.2.2.2 ≠ 0 ∧ ∃ e ∈ v, r.1 = e.1.val ∧ r.2.1 = e.2.1.val ∧ r.2.2.1 = e.2.2.1.val) := by
  let G : Nat → Nat × Nat × Nat × Nat := fun k =>
    ((rdLe32 t (8 + 24 * k)).getD 0, (rdLe32 t (8 + 24 * k + 4)).getD 0,
      (rdLe32 t (8 + 24 * k + 8)).getD 0, (rdLe32 t (8 + 24 * k + 20)).getD 0)
  have hrow : ∀ j < v.length, ∃ e ∈ v, (G j).1 = e.1.val ∧ (G j).2.1 = e.2.1.val ∧
      (G j).2.2.1 = e.2.2.1.val ∧ (G j).2.2.2 ≠ 0 ∧
      rdLe32 t (8 + 24 * j) = some (G j).1 ∧ rdLe32 t (8 + 24 * j + 4) = some (G j).2.1 ∧
      rdLe32 t (8 + 24 * j + 8) = some (G j).2.2.1 ∧ rdLe32 t (8 + 24 * j + 20) = some (G j).2.2.2 := by
    intro j hj
    obtain ⟨x, e, hex, r0, r1, r2, xe, r3, hxe⟩ := h1 j hj
    refine ⟨e, List.mem_of_getElem? hex, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [G, r0, r1, r2, r3, hxe]
  have hmap : (List.range v.length).mapM (fun k => do
      let r := 8 + 24 * k
      let m ← rdLe32 t r
      let f ← rdLe32 t (r + 4)
      let a ← rdLe32 t (r + 8)
      let x ← rdLe32 t (r + 20)
      pure (m, f, a, x)) = some ((List.range v.length).map G) := by
    apply mapM_some
    intro k hk
    rw [List.mem_range] at hk
    obtain ⟨_, _, _, _, _, _, q0, q1, q2, q3⟩ := hrow k hk
    simp only [q0, q1, q2, q3]
    rfl
  refine ⟨(List.range v.length).map G, by simp only [exportRows, hc]; exact hmap, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, e', hex, r0, r1, r2, _⟩ := h2 x hx
    rw [List.getElem?_eq_getElem hx] at hex
    cases Option.some.inj hex
    refine ⟨G j, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_, ?_, ?_⟩ <;>
      simp [G, r0, r1, r2]
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    rw [List.mem_range] at hj
    obtain ⟨e, he, q0, q1, q2, q3, _⟩ := hrow j hj
    exact ⟨q3, e, he, q0, q1, q2⟩

/-- The entry `Image.ofCompiled` reads from export rows `L` (its `entries` field). -/
def entriesOf (L : List (Nat × Nat × Nat × Nat)) (m f a : Nat) : Option Nat :=
  (L.find? (fun e => e.1 == m && e.2.1 == f && e.2.2.1 == a)).bind
    (fun e => if e.2.2.2 = 0 then none else some e.2.2.2)

/-- A row naming `(m, f, a)`, all x-entries non-zero: the entry exists. -/
theorem entriesOf_isSome {L : List (Nat × Nat × Nat × Nat)} (hx : ∀ r ∈ L, r.2.2.2 ≠ 0)
    {m f a : Nat} {r : Nat × Nat × Nat × Nat} (hr : r ∈ L) (h1 : r.1 = m) (h2 : r.2.1 = f)
    (h3 : r.2.2.1 = a) : (entriesOf L m f a).isSome := by
  unfold entriesOf
  cases hfind : L.find? (fun e => e.1 == m && e.2.1 == f && e.2.2.1 == a) with
  | none =>
    rw [List.find?_eq_none] at hfind
    have := hfind r hr
    simp [h1, h2, h3] at this
  | some r' =>
    have hr' := List.mem_of_find?_eq_some hfind
    simp [hx r' hr']

/-- An entry comes from a row naming `(m, f, a)`. -/
theorem entriesOf_mem {L : List (Nat × Nat × Nat × Nat)} {m f a x : Nat}
    (h : entriesOf L m f a = some x) : ∃ r ∈ L, r.1 = m ∧ r.2.1 = f ∧ r.2.2.1 = a := by
  unfold entriesOf at h
  cases hfind : L.find? (fun e => e.1 == m && e.2.1 == f && e.2.2.1 == a) with
  | none => rw [hfind] at h; simp at h
  | some r' =>
    have hr' := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨r', hr', hp.1.1, hp.1.2, hp.2⟩

/-- `exportRows` reads no byte of `[4, 8)` (the export header's format word). -/
theorem exportRows_congr {t1 t2 : List Std.U8} (hl : ∀ i, (i < 4 ∨ 8 ≤ i) → t1[i]? = t2[i]?) :
    exportRows t1 = exportRows t2 := by
  have r : ∀ p, (p = 0 ∨ 8 ≤ p) → rdLe32 t1 p = rdLe32 t2 p := fun p hp => by
    unfold rdLe32
    rw [hl p (by omega), hl (p + 1) (by omega), hl (p + 2) (by omega), hl (p + 3) (by omega)]
  unfold exportRows
  rw [r 0 (.inl rfl)]
  congr 1; funext n; congr 1; funext k
  dsimp only
  rw [r (8 + 24 * k) (.inr (by omega)), r (8 + 24 * k + 4) (.inr (by omega)),
    r (8 + 24 * k + 8) (.inr (by omega)), r (8 + 24 * k + 20) (.inr (by omega))]

end BeamcProofs.EncodeVerify.Exports
