import BeamcProofs.Sim.BeamToSsa.LiftRegisters
import BeamcProofs.Sim.MachToIsa.VerifyPrimRowX86
import BeamcProofs.Top.CertifiedSame
import BeamcProofs.Top.CutPrim
import BeamcProofs.Top.LitSnapFinal
import BeamcProofs.Top.NativeAheadInstX86
import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Top.OrchExports
import BeamcProofs.Top.ProgOfImageInstX86

/-!
# The linked program's primitives are the selected program's (PRIM-OF-IMAGE; P2, x86-64)

`primsLinked_inst`: at a finished encoding (`EncodedRunX86`), the word a function loads for a primitive descriptor it
uses names, in the finished image's primitive table, the code `encode.prim_key` gives that descriptor. This is the
premise `CutPrim.primOk_wprog` takes.

* The certified validator checked every `PrimDesc` site against the witness's id and the row it names
  (`VerifyPrimRowX86.layout_prim_row`), in the table `walk_bases` found.
* The literal check read the same table and found its rows inside it, behind the export header (`check_prims_ok`).
* `link_reflection` rewrites the export header and appends, so the finished image's table has the same rows
  (`programPrims_final`).
* The two extractions of `encode::serialize_prim` give a descriptor the same code (`code_same`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.PrimOfImage

open beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim (ConstArea)
open BeamcProofs.Sim.MachEv
open BeamcProofs.Ssa (bind_eq_ok spec_iff_ok vidx_ok)

private theorem usize_succ {i : Std.Usize} {n : Nat} (h : i.val < n) (hn : n ≤ Usize.max) :
    ∃ z, i + 1#usize = ok z ∧ z.val = i.val + 1 := by
  obtain ⟨z, hz, hv⟩ := (spec_iff_ok _ _).1 (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  exact ⟨z, hz, by simpa using hv⟩

private theorem vec_index {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x :=
  BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? v i x h

private theorem vec_lt {α} (k : Std.Usize) (v : alloc.vec.Vec α) :
    k < alloc.vec.Vec.len v ↔ k.val < v.val.length := by
  change k.val < (alloc.vec.Vec.len v).val ↔ _
  simp [alloc.vec.Vec.len]

/-! ## The literal check read the primitive table -/

/-- **An accepted `check_prims`** found the primitive table: its rows are inside it, the export header is before it. -/
theorem check_prims_ok {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    (h : encode.verify.lits.check_prims prog out = ok (.Ok ())) :
    ∃ (a b : Std.Usize) (t : Slice Std.U8) (v : Std.U32),
      encode.verify.lits.table_range out abi.SYM_PRIM_TABLE = ok (some (a, b)) ∧
      t.val = (out.rodata.val.drop a.val).take (b.val - a.val) ∧
      encode.verify.rd32 t 0#usize = ok (some v) ∧ 8 + 16 * v.val ≤ t.val.length ∧
      encode.verify.lits.export_header_before out (UScalar.cast .U32 a) = ok true := by
  unfold encode.verify.lits.check_prims at h
  obtain ⟨⟨ops, payloads⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | some r =>
  obtain ⟨a, b⟩ := r
  dsimp only at h
  obtain ⟨t, ht, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o1 with
  | none =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | some v =>
  dsimp only at h
  simp only [lift, bind_ok] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨blob, hblob, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi := BeamcProofs.EncodeVerify.Lits.umul_val hi
  have vb := BeamcProofs.Sim.VerifyX86.uadd_val hblob
  rw [BeamcProofs.Ssa.cast_usize] at vi
  have v16 : (16#usize : Std.Usize).val = 16 := by first | rfl | simp
  have v8 : (8#usize : Std.Usize).val = 8 := by first | rfl | simp
  rw [v16] at vi
  rw [v8] at vb
  split at h
  swap
  · exfalso
    repeat' first
      | (cases Result.ok_injective h; done)
      | (obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [Aeneas.Std.uncurry_apply_pair] at h)
      | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
      | split at h
  split at h
  swap
  · exfalso
    repeat' first
      | (cases Result.ok_injective h; done)
      | (obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [Aeneas.Std.uncurry_apply_pair] at h)
      | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
      | split at h
  rename_i hle
  have hle' : blob.val ≤ t.val.length := by
    have : blob.val ≤ (Slice.len t).val := hle
    simpa [Slice.len] using this
  obtain ⟨ok1, hok1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1 with
  | true => exact ⟨a, b, t, v, ho, (Orch.Exports.vec_index_range_ok ht).1, ho1, by omega, hok1⟩
  | false =>
    exfalso
    repeat' first
      | (cases Result.ok_injective h; done)
      | contradiction
      | (obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp only [Aeneas.Std.uncurry_apply_pair] at h)
      | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)
      | (simp only [Bool.false_eq_true, ↓reduceIte] at h)
      | split at h

/-- An accepted literal check ran `check_prims`. -/
theorem check_prims_of_check {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    (h : encode.verify.lits.check prog out = ok (.Ok ())) : encode.verify.lits.check_prims prog out = ok (.Ok ()) := by
  unfold encode.verify.lits.check at h
  obtain ⟨r0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok areas =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  simp only at h
  obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨seen, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | some pi =>
  simp only at h
  obtain ⟨ds, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨okH, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨c, seen1, ok1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨okN, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨c1, ok3⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨refs, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    cases Result.ok_injective hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
  cases Result.ok_injective hcf1
  simp only at h
  obtain ⟨r2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
    cases Result.ok_injective hcf2
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u2 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
  cases Result.ok_injective hcf2
  simp only at h
  obtain ⟨r3, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf3, hcf3, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r3 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
    cases Result.ok_injective hcf3
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u3 =>
  cases u3
  exact hr3

/-! ## The table's symbol -/

/-- The first symbol of `out` named `nm` is number `k`, `s`. -/
def FirstSym (out : encode.CompiledProgram) (nm : Str) (k : Nat) (s : encode.DefinedSymbol) : Prop :=
  out.symbols.val[k]? = some s ∧ beamc_core.utf8Bytes s.name = nm.val ∧
    ∀ j < k, ∀ s', out.symbols.val[j]? = some s' → beamc_core.utf8Bytes s'.name ≠ nm.val

/-- There is one first symbol of a name. -/
theorem FirstSym.uniq {out : encode.CompiledProgram} {nm : Str} {k k' : Nat} {s s' : encode.DefinedSymbol}
    (h : FirstSym out nm k s) (h' : FirstSym out nm k' s') : s = s' := by
  rcases Nat.lt_trichotomy k k' with lt | rfl | lt
  · exact absurd h.2.1 (h'.2.2 k lt s h.1)
  · exact Option.some.inj (h.1.symm.trans h'.1)
  · exact absurd h'.2.1 (h.2.2 k' lt s' h'.1)

/-- `next_symbol` from `i`, with no symbol of the name before `k` and one at `k`, stops at `k`. -/
theorem next_symbol_first {out : encode.CompiledProgram} {nm : Str} {k : Std.Usize} {s : encode.DefinedSymbol}
    (h : FirstSym out nm k.val s) :
    ∀ n (i : Std.Usize), k.val - i.val = n → i.val ≤ k.val → encode.verify.next_symbol_loop out nm i = ok k := by
  obtain ⟨hs, nameEq, before⟩ := h
  have hk := (List.getElem?_eq_some_iff.mp hs).1
  have hlen := out.symbols.property
  intro n
  induction n with
  | zero =>
    intro i hn hi
    obtain rfl : i = k := UScalar.eq_of_val_eq (by omega)
    have hne : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne s.name nm = ok false := by
      simp [alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne, nameEq]
    unfold encode.verify.next_symbol_loop
    rw [loop.eq_1]
    simp only [encode.verify.next_symbol_loop.body]
    rw [if_pos ((vec_lt _ _).mpr hk), vec_index hs, bind_ok, hne, bind_ok]
    simp
  | succ n ih =>
    intro i hn hi
    have hil : i.val < out.symbols.val.length := by omega
    have hsi := List.getElem?_eq_getElem hil
    have hne : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne out.symbols.val[i.val].name nm = ok true := by
      simp [alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne, before i.val (by omega) _ hsi]
    obtain ⟨i2, hi2, hv2⟩ := usize_succ hil hlen
    have rest := ih i2 (by omega) (by omega)
    unfold encode.verify.next_symbol_loop at rest ⊢
    rw [loop.eq_1]
    simp only [encode.verify.next_symbol_loop.body]
    rw [if_pos ((vec_lt _ _).mpr hil), vec_index hsi, bind_ok, hne, bind_ok]
    simp only [↓reduceIte, bind_ok, hi2]
    exact rest

/-- **The literal check's `table_range` is `meta::table`'s**, at the first symbol of the name. -/
theorem table_of_range {out : encode.CompiledProgram} {nm : Str} {a b : Std.Usize}
    (h : encode.verify.lits.table_range out nm = ok (some (a, b))) :
    encode.verify.meta.table out nm = ok (.Ok (a, b)) ∧ ∃ k s, FirstSym out nm k s ∧ a.val = s.offset.val := by
  unfold encode.verify.lits.table_range at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => cases Result.ok_injective h
  | some i =>
  obtain ⟨s, first⟩ := BeamcProofs.EncodeVerify.LitAreas.find_spec ho
  have F : FirstSym out nm i.val s := first
  have hi := (List.getElem?_eq_some_iff.mp F.1).1
  dsimp only at h
  obtain ⟨s', hs', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl : s' = s := by
    obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hs'
    exact Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans F.1)
  simp only [lift, bind_ok] at h
  obtain ⟨b', hb', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · cases Result.ok_injective h
  rename_i h1
  split at h
  swap
  · cases Result.ok_injective h
  rename_i hle
  have e := Result.ok_injective h
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have sec : s'.section = .Rodata := (BeamcProofs.EncodeVerify.Lits.sec_eq hb1).mp h1
  refine ⟨?_, i.val, s', F, BeamcProofs.Ssa.cast_usize _⟩
  have ne : ¬ i = alloc.vec.Vec.len out.symbols := fun e => by
    have h2 := (vec_lt i out.symbols).mpr hi
    rw [e] at h2
    exact absurd h2 (Nat.lt_irrefl _)
  have hsec : core.cmp.PartialEq.ne.trait_default encode.SymSection.Insts.CoreCmpPartialEqSymSection s'.section
      encode.SymSection.Rodata = ok false := by
    rw [sec]
    first
      | rfl
      | (simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq, encode.SymSection.read_discriminant]; done)
      | decide
  have hle' : ¬ b' > alloc.vec.Vec.len out.rodata := Nat.not_lt.mpr hle
  unfold encode.verify.meta.table
  simp only [encode.verify.next_symbol]
  rw [next_symbol_first F _ 0#usize rfl (Nat.zero_le _), bind_ok]
  rw [if_neg ne, hs', bind_ok]
  simp only [lift, bind_ok]
  rw [hb', bind_ok, hsec, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [if_neg hle']

/-- `verify_encoded_layout` accepting ran `walk_bases`. -/
theorem layout_bases {prog : mach.PhysMachProgram} {out : encode.CompiledProgram} {wit : encode.EncodeWitness}
    {reds addrs rets} (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets))) :
    ∃ v, encode.verify.walk_bases out = ok (.Ok v) := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, -, -, -⟩, _⟩ :=
    BeamcProofs.Sim.VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl
      (by simp [alloc.vec.Vec.with_capacity]) h
  exact ProgOfImageX86.walk_chunk_walk_bases hwc

/-- **The table `walk_bases` found**, if it has a row: at the first symbol of its name, with the row count there. -/
theorem walk_bases_prim {out : encode.CompiledProgram} {v : Std.U32 × Std.Usize × Std.U32}
    (h : encode.verify.walk_bases out = ok (.Ok v)) (pos : 0 < v.2.2.val) :
    ∃ k s, FirstSym out abi.SYM_PRIM_TABLE k s ∧ v.2.1.val = s.offset.val ∧
      encode.verify.rd32 (alloc.vec.Vec.deref out.rodata) v.2.1 = ok (some v.2.2) := by
  unfold encode.verify.walk_bases at h
  try dsimp only at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | some i2 =>
  obtain ⟨ds, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o1 with
  | none =>
    cases Result.ok_injective h
    exact (Nat.lt_irrefl 0 pos).elim
  | some i3 =>
  dsimp only at h
  obtain ⟨ds1, hds1, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift, bind_ok] at h
  obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o2 with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | some c =>
  cases Result.ok_injective h
  obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hds1
  obtain ⟨-, -, eq, before⟩ :=
    ProgOfImageX86.find_symbol_loop_spec out abi.SYM_PRIM_TABLE _ 0#usize rfl ho1 i3 rfl
  have hs := List.getElem?_eq_getElem hl
  refine ⟨i3.val, _, ⟨hs, (BeamcProofs.EncodeVerify.LitAreas.str_eq (eq _ hs)).mp rfl, fun j hj s' hs' e => ?_⟩,
    BeamcProofs.Ssa.cast_usize _, ho2⟩
  exact absurd ((BeamcProofs.EncodeVerify.LitAreas.str_eq (before j (Nat.zero_le _) hj s' hs')).mpr e) (by decide)

/-! ## The rows of the finished image's table -/

/-- A `u32` inside the slice `[a, a + n)` of `r` is `r`'s, at `a` further on. -/
theorem rdLe32_slice {r : List Std.U8} {a n p : Nat} (h : p + 4 ≤ n) :
    rdLe32 ((r.drop a).take n) p = rdLe32 r (a + p) := by
  have e : ∀ i k, i < n → k = a + i → ((r.drop a).take n)[i]? = r[k]? := by
    intro i k hi hk
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop, hk]
  unfold rdLe32
  rw [e p (a + p) (by omega) rfl, e (p + 1) (a + p + 1) (by omega) (by omega),
    e (p + 2) (a + p + 2) (by omega) (by omega), e (p + 3) (a + p + 3) (by omega) (by omega)]

/-- Lists that agree on four bytes read the same `u32` there. -/
theorem rdLe32_congr {r r' : List Std.U8} {q : Nat} (h : ∀ i, q ≤ i → i < q + 4 → r'[i]? = r[i]?) :
    rdLe32 r' q = rdLe32 r q := by
  unfold rdLe32
  rw [h q (by omega) (by omega), h (q + 1) (by omega) (by omega), h (q + 2) (by omega) (by omega),
    h (q + 3) (by omega) (by omega)]

/-- **A row of the finished image's primitive table is the encoding's**: with the table at `[a, b)` of `out`'s
`.rodata`, `v` rows in it and the export header before it, row `id` of the finished image has the code `out` has
there. -/
theorem programPrims_final {out final : encode.CompiledProgram} {off a b : Std.Usize}
    {tail : Slice Std.U8} {lf : Bool}
    (hsym : final.symbols = out.symbols)
    (hlink : BeamcCore.Attach.module_reflection.link_reflection out.rodata off tail lf = ok (.Ok (), final.rodata))
    (htab : encode.verify.meta.table out abi.SYM_PRIM_TABLE = ok (.Ok (a, b))) (hoff : off.val + 8 ≤ a.val)
    {v id want : Nat} (hv : rdLe32 out.rodata.val a.val = some v) (hlen : 8 + 16 * v ≤ b.val - a.val) (hid : id < v)
    (hw : rdLe32 out.rodata.val (a.val + (8 + 16 * id)) = some want) : (programPrims final)[id]? = some want := by
  obtain ⟨hab, hb⟩ := FinishExports.table_bounds htab
  obtain ⟨-, grow, keep⟩ := FinishExports.link_keep hlink
  have htabF : encode.verify.meta.table final abi.SYM_PRIM_TABLE = ok (.Ok (a, b)) :=
    FinishExports.table_grow hsym.symm grow htab
  have rd : ∀ p, p + 4 ≤ b.val - a.val →
      rdLe32 ((final.rodata.val.drop a.val).take (b.val - a.val)) p = rdLe32 out.rodata.val (a.val + p) := by
    intro p hp
    rw [rdLe32_slice hp]
    exact rdLe32_congr fun i h1 h2 => keep i (by omega) (.inr (by omega))
  have ex : ∃ ab : Std.Usize × Std.Usize, encode.verify.meta.table final abi.SYM_PRIM_TABLE = ok (.Ok ab) :=
    ⟨_, htabF⟩
  have ch : ex.choose = (a, b) :=
    core.result.Result.Ok.inj (Result.ok_injective (ex.choose_spec.symm.trans htabF))
  unfold programPrims
  rw [dif_pos ex, ch]
  dsimp only
  have h0 : rdv ((final.rodata.val.drop a.val).take (b.val - a.val)) 0 = v := by
    unfold rdv
    rw [rd 0 (by omega), Nat.add_zero, hv]
    first | done | rfl
  have h1 : rdv ((final.rodata.val.drop a.val).take (b.val - a.val)) (8 + 16 * id) = want := by
    unfold rdv
    rw [rd (8 + 16 * id) (by omega), hw]
    first | done | rfl
  unfold primRowsOf
  rw [h0, List.getElem?_map, List.getElem?_range hid, Option.map_some]
  exact congrArg some h1

/-! ## The descriptor's code -/

/-- The code `encode::serialize_prim` gives a descriptor. -/
def codeOf : BeamcCore.Opt.ssa.PrimOp → Nat
  | .TypeTest _ => 1
  | .IsFunctionArity => 2
  | .TestArity _ => 3
  | .IsTaggedTuple _ _ => 4
  | .IsNativeRecord _ => 5
  | .IsRecordAccessible _ => 6
  | .Cmp _ => 7
  | .HasMapFields => 8
  | .TupleSetElement _ => 9
  | .UpdateRecord _ _ _ => 10
  | .MapGetElements => 11
  | .MapPutAssoc => 12
  | .MapPutExact => 13
  | .PutRecord _ _ _ => 14
  | .GetRecordElements _ => 15
  | .GetRecordField _ _ => 16
  | .GetException => 18
  | .CatchValue => 19
  | .BuildStacktrace => 20
  | .RawRaise => 21
  | .ReRaise => 22
  | .Raise _ => 23
  | .FloatFromTerm => 24
  | .FloatUnbox => 25
  | .FloatBox => 26
  | .FloatArith .Sqrt => 4294967295
  | .FloatArith _ => 27
  | .FloatArithUnchecked _ => 4294967295
  | .FloatCmp _ => 4294967295
  | .FloatTrunc _ _ => 4294967295
  | .IntBitOp _ => 4294967295
  | .Bif _ _ _ => 4294967295
  | .CheckTimeout => 28
  | .RecvNext => 29
  | .RecvTimeout => 30
  | .RecvMarkerReserve => 31
  | .RecvMarkerBind => 32
  | .RecvMarkerUse => 33
  | .RecvMarkerClear => 34
  | .BsStartMatch => 35
  | .BsGetPosition => 36
  | .BsSetPosition => 37
  | .BsGetTail => 38
  | .BsTestTail _ => 39
  | .BsTestUnit _ => 40
  | .BsEnsureAtLeast _ _ => 41
  | .BsEnsureExactly _ => 42
  | .BsMatchString _ _ => 43
  | .BsEqual _ _ => 44
  | .BsGet _ _ _ => 45
  | .BsSkip _ _ _ => 46
  | .BsInitWritable => 47
  | .BsCreateBin _ _ => 48
  | .NifStart => 49

set_option maxHeartbeats 1600000 in
/-- `codeOf` is the encoder's code, in the validator's extraction. -/
theorem code_verify {po : BeamcCore.Opt.ssa.PrimOp} {v bs : alloc.vec.Vec Std.U8} {c : Std.U32}
    (h : encode.serialize_prim po v = ok (c, bs)) : c.val = codeOf po := by
  unfold encode.serialize_prim at h
  cases po
  all_goals dsimp only at h
  all_goals
    repeat' first
      | (simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; first
          | rfl
          | (simp [codeOf, encode.PRIM_GET_EXCEPTION, encode.PRIM_CATCH_VALUE,
              encode.PRIM_OP_CORE_ONLY] <;> done))
      | split at h
      | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)

private theorem prim_opcode_codeOf {po : BeamcCore.Opt.ssa.PrimOp} {c : Std.U32}
    (h : BeamcCore.CertCheck.ssa.prim_opcode po = ok c) : c.val = codeOf po := by
  unfold BeamcCore.CertCheck.ssa.prim_opcode at h
  cases po with
  | FloatArith fo =>
    cases fo <;> simp only [Result.ok.injEq] at h <;> subst h <;>
      simp [codeOf, BeamcCore.CertCheck.ssa.PRIM_FLOAT_ARITH,
        BeamcCore.CertCheck.ssa.PRIM_OP_CORE_ONLY]
  | _ =>
    simp only [Result.ok.injEq] at h
    subst h
    simp [codeOf,
      BeamcCore.CertCheck.ssa.PRIM_TYPE_TEST,
      BeamcCore.CertCheck.ssa.PRIM_IS_FUNCTION_ARITY,
      BeamcCore.CertCheck.ssa.PRIM_TEST_ARITY,
      BeamcCore.CertCheck.ssa.PRIM_IS_TAGGED_TUPLE,
      BeamcCore.CertCheck.ssa.PRIM_IS_NATIVE_RECORD,
      BeamcCore.CertCheck.ssa.PRIM_IS_RECORD_ACCESSIBLE,
      BeamcCore.CertCheck.ssa.PRIM_CMP,
      BeamcCore.CertCheck.ssa.PRIM_HAS_MAP_FIELDS,
      BeamcCore.CertCheck.ssa.PRIM_TUPLE_SET_ELEMENT,
      BeamcCore.CertCheck.ssa.PRIM_UPDATE_RECORD,
      BeamcCore.CertCheck.ssa.PRIM_MAP_GET_ELEMENTS,
      BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_ASSOC,
      BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_EXACT,
      BeamcCore.CertCheck.ssa.PRIM_PUT_RECORD,
      BeamcCore.CertCheck.ssa.PRIM_GET_RECORD_ELEMENTS,
      BeamcCore.CertCheck.ssa.PRIM_GET_RECORD_FIELD,
      BeamcCore.CertCheck.ssa.PRIM_GET_EXCEPTION,
      BeamcCore.CertCheck.ssa.PRIM_CATCH_VALUE,
      BeamcCore.CertCheck.ssa.PRIM_BUILD_STACKTRACE,
      BeamcCore.CertCheck.ssa.PRIM_RAW_RAISE,
      BeamcCore.CertCheck.ssa.PRIM_RE_RAISE,
      BeamcCore.CertCheck.ssa.PRIM_RAISE,
      BeamcCore.CertCheck.ssa.PRIM_FLOAT_FROM_TERM,
      BeamcCore.CertCheck.ssa.PRIM_FLOAT_UNBOX,
      BeamcCore.CertCheck.ssa.PRIM_FLOAT_BOX,
      BeamcCore.CertCheck.ssa.PRIM_FLOAT_ARITH,
      BeamcCore.CertCheck.ssa.PRIM_CHECK_TIMEOUT,
      BeamcCore.CertCheck.ssa.PRIM_RECV_NEXT,
      BeamcCore.CertCheck.ssa.PRIM_RECV_TIMEOUT,
      BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_RESERVE,
      BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_BIND,
      BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_USE,
      BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_CLEAR,
      BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH,
      BeamcCore.CertCheck.ssa.PRIM_BS_GET_POSITION,
      BeamcCore.CertCheck.ssa.PRIM_BS_SET_POSITION,
      BeamcCore.CertCheck.ssa.PRIM_BS_GET_TAIL,
      BeamcCore.CertCheck.ssa.PRIM_BS_TEST_TAIL,
      BeamcCore.CertCheck.ssa.PRIM_BS_TEST_UNIT,
      BeamcCore.CertCheck.ssa.PRIM_BS_ENSURE_AT_LEAST,
      BeamcCore.CertCheck.ssa.PRIM_BS_ENSURE_EXACTLY,
      BeamcCore.CertCheck.ssa.PRIM_BS_MATCH_STRING,
      BeamcCore.CertCheck.ssa.PRIM_BS_EQUAL,
      BeamcCore.CertCheck.ssa.PRIM_BS_GET,
      BeamcCore.CertCheck.ssa.PRIM_BS_SKIP,
      BeamcCore.CertCheck.ssa.PRIM_BS_INIT_WRITABLE,
      BeamcCore.CertCheck.ssa.PRIM_BS_CREATE_BIN,
      BeamcCore.CertCheck.ssa.PRIM_NIF_START,
      BeamcCore.CertCheck.ssa.PRIM_OP_CORE_ONLY]

set_option maxHeartbeats 1600000 in
/-- `codeOf` is the encoder's code, in the checker's extraction. -/
theorem code_cert {po : BeamcCore.Opt.ssa.PrimOp} {v bs : alloc.vec.Vec Std.U8} {c : Std.U32}
    (h : BeamcCore.CertCheck.encode.serialize_prim po v = ok (c, bs)) : c.val = codeOf po := by
  unfold BeamcCore.CertCheck.encode.serialize_prim at h
  cases po
  all_goals dsimp only at h
  all_goals
    repeat' first
      | (simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; first
          | rfl
          | exact prim_opcode_codeOf ‹_›
          | (simp [codeOf, BeamcCore.CertCheck.ssa.PRIM_GET_EXCEPTION,
              BeamcCore.CertCheck.ssa.PRIM_CATCH_VALUE, BeamcCore.CertCheck.ssa.PRIM_OP_CORE_ONLY] <;> done))
      | split at h
      | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)

/-- **The checker's `prim_key` and the validator's `serialize_prim` give a descriptor one code.** -/
theorem code_same {po : BeamcCore.Opt.ssa.PrimOp} {v bs : alloc.vec.Vec Std.U8} {c code : Std.U32}
    {key : alloc.vec.Vec Std.U64} (h : encode.serialize_prim po v = ok (c, bs))
    (hk : BeamcCore.CertCheck.encode.prim_key po = ok (code, key)) : c.val = code.val := by
  unfold BeamcCore.CertCheck.encode.prim_key at hk
  obtain ⟨⟨code', payload⟩, hs, hk⟩ := (bind_eq_ok _ _ _).mp hk
  simp only [lift, bind_ok] at hk
  obtain ⟨_, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
  obtain ⟨_, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
  have e := Result.ok_injective hk
  simp only [Prod.mk.injEq] at e
  rw [← e.1]
  exact (code_verify h).trans (code_cert hs).symm

/-! ## PRIM-OF-IMAGE -/

/-- **PRIM-OF-IMAGE** at a finished encoding (`EncodedRunX86`). -/
theorem primsLinked_inst {World : Type} {obj : Image} {st : Stages} {bootRet : BitVec 64} {literals : ConstArea}
    {addrOf : String → Option (BitVec 64)} {final out : encode.CompiledProgram} {w : encode.EncodeWitness}
    {sites steps rets} {bifOfKey : Nat → Option (Nat × Nat × Nat)}
    (enc : General.EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets) :
    CutPrim.PrimsLinked (instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey addrOf).prog
      st.mach := by
  intro g mf hmf j d l hop pd code key hpd hkey
  have hl := certified_layout_same _ _ _ _ enc.layout
  obtain ⟨v, hv⟩ := layout_bases hl
  obtain ⟨s0, id, row, want, po, bs, hs0, hid, hlt, hrow, hrd, hpo, hser⟩ :=
    BeamcProofs.Sim.VerifyPrimRowX86.layout_prim_row enc.target hl (EncInX86.narrowWit_of_certified enc.layout)
      (BeamcProofs.EncodeVerify.Certified.verify_certified_opKinds _ _ _ _ enc.layout).2.1 hv hmf hop
  obtain rfl : po = pd := Option.some.inj (hpo.symm.trans hpd)
  -- the literal check's table is the walk's
  obtain ⟨a, b, t, n, hrange, ht, hn, hrows, hdr⟩ :=
    check_prims_ok (check_prims_of_check (BeamcProofs.EncodeVerify.Rows.verify_certified_lits _ _ _ _ enc.layout))
  obtain ⟨htab, k, s, first, ha⟩ := table_of_range hrange
  obtain ⟨k', s', first', hb, hcount⟩ := walk_bases_prim hv (by omega)
  obtain rfl := first.uniq first'
  have hab : v.2.1.val = a.val := hb.trans ha.symm
  obtain ⟨-, hbl⟩ := FinishExports.table_bounds htab
  have hc := BeamcProofs.EncodeVerify.Exports.rd32_some hcount
  have hr := BeamcProofs.EncodeVerify.Exports.rd32_some hrd
  have hn' := BeamcProofs.EncodeVerify.Exports.rd32_some hn
  have ed : (alloc.vec.Vec.deref out.rodata).val = out.rodata.val := by simp [alloc.vec.Vec.deref]
  have tl : t.val.length = b.val - a.val := by
    rw [ht, List.length_take, List.length_drop]
    omega
  rw [ed, hab] at hc
  rw [ed, hrow, hab] at hr
  have h4 : 0 + 4 ≤ b.val - a.val := by omega
  have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
  rw [ht, z0, rdLe32_slice h4, Nat.add_zero] at hn'
  have hnv : n.val = v.2.2.val := Option.some.inj (hn'.symm.trans hc)
  -- the export header is before it
  obtain ⟨hsym, off, tail, lf, ho, hlink⟩ := enc.link
  rw [LitSnap.export_offset_final] at ho
  have hoff := LitSnap.export_header_spec hdr ho
  have cast : (UScalar.cast .U32 a : Std.U32).val ≤ a.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_le _ _
  have hr' : rdLe32 out.rodata.val (a.val + (8 + 16 * id.val)) = some want.val := by
    rw [← Nat.add_assoc]
    exact hr
  have hoff' : off.val + 8 ≤ a.val := by omega
  have hlen : 8 + 16 * v.2.2.val ≤ b.val - a.val := by omega
  have key' := programPrims_final hsym hlink htab hoff' hc hlen hlt hr'
  -- the word the function loads is that row's number
  have word : ((instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey addrOf).prog.consts
      g).prims l = id.bv.setWidth 64 := by
    show (((w.prims.ids.val[((w.prims.starts.val[g]?).map (·.val)).getD 0 + l.val]?).map
      (·.bv.setWidth 64)).getD 0) = _
    simp only [hs0, Option.map_some, Option.getD_some, hid]
  have num : (id.bv.setWidth 64).toNat = id.val := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := id.hBounds; scalar_tac)
  rw [word, num, ← code_same hser hkey]
  exact key'

end BeamcProofs.Top.PrimOfImage
