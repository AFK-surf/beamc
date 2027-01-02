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

private theorem prim_row_ok_bounds {t : Slice Std.U8} {blob e : Std.Usize} {op : Std.U32}
    {payload : Slice Std.U8} {off : Std.Usize}
    (h : encode.verify.lits.prim_row_ok t blob e op payload off = ok true) :
    ∃ (e4 e8 : Std.Usize) (o4 l : Std.U32),
      e4.val = e.val + 4 ∧ e8.val = e.val + 8 ∧
      encode.verify.rd32 t e4 = ok (some o4) ∧ encode.verify.rd32 t e8 = ok (some l) ∧
      blob.val + o4.val + l.val ≤ t.val.length := by
  unfold encode.verify.lits.prim_row_ok at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e4, he4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e8, he8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o3, ho3, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o2 with
  | none => cases Result.ok_injective h
  | some o4 =>
  cases o3 with
  | none => cases Result.ok_injective h
  | some l =>
    simp only [lift, bind_ok] at h
    obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hlen : (UScalar.cast .Usize l).val = (Slice.len payload).val := congrArg UScalar.val hcond.2.1.2
      have hle : i8.val ≤ (Slice.len t).val := hcond.2.2
      have vp := BeamcProofs.Sim.VerifyX86.uadd_val hp
      have v8 := BeamcProofs.Sim.VerifyX86.uadd_val hi8
      have ve4 := BeamcProofs.Sim.VerifyX86.uadd_val he4
      have ve8 := BeamcProofs.Sim.VerifyX86.uadd_val he8
      rw [BeamcProofs.Ssa.cast_usize] at vp hlen
      simp only [Slice.len_val, Slice.length] at hlen hle v8
      exact ⟨e4, e8, o4, l, by simpa using ve4, by simpa using ve8, ho2, ho3, by
        rw [v8, vp, ← hlen] at hle; exact hle⟩
    · cases Result.ok_injective h

private theorem prim_rows_ok_bounds {t : Slice Std.U8} {blob : Std.Usize} {want : Slice Std.Usize}
    {ops : Slice Std.U32} {payloads : Slice (alloc.vec.Vec Std.U8)} {offs : Slice Std.Usize}
    (h : encode.verify.lits.prim_rows_ok_loop t blob want ops payloads offs true 0#usize = ok true) :
    ∀ j, j < want.val.length →
      ∃ (e4 e8 : Std.Usize) (o4 l : Std.U32),
        e4.val = 8 + 16 * j + 4 ∧ e8.val = 8 + 16 * j + 8 ∧
        encode.verify.rd32 t e4 = ok (some o4) ∧ encode.verify.rd32 t e8 = ok (some l) ∧
        blob.val + o4.val + l.val ≤ t.val.length := by
  unfold encode.verify.lits.prim_rows_ok_loop at h
  have inv := BeamcProofs.Opt.Escape.loop_success _
    (fun s => s.1 = true → ∀ j, j < s.2.val →
      ∃ (e4 e8 : Std.Usize) (o4 l : Std.U32),
        e4.val = 8 + 16 * j + 4 ∧ e8.val = 8 + 16 * j + 8 ∧
        encode.verify.rd32 t e4 = ok (some o4) ∧ encode.verify.rd32 t e8 = ok (some l) ∧
        blob.val + o4.val + l.val ≤ t.val.length)
    (fun r => r = true → ∀ j, j < want.val.length →
      ∃ (e4 e8 : Std.Usize) (o4 l : Std.U32),
        e4.val = 8 + 16 * j + 4 ∧ e8.val = 8 + 16 * j + 8 ∧
        encode.verify.rd32 t e4 = ok (some o4) ∧ encode.verify.rd32 t e8 = ok (some l) ∧
        blob.val + o4.val + l.val ≤ t.val.length)
    ?_ ?_ (true, 0#usize) true (fun _ j hj => by simp at hj) h
  · exact inv rfl
  · rintro ⟨ok1, r⟩ ⟨ok2, r1⟩ hinv step
    dsimp only at step
    unfold encode.verify.lits.prim_rows_ok_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · rename_i hok1
        obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i4, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨v, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i5, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ok2', hok2, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨r1', hr1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        have vr1 : r1'.val = r.val + 1 := by simpa using BeamcProofs.Sim.VerifyX86.uadd_val hr1
        intro hst j hj
        dsimp only at hst hj
        subst hst
        rcases Nat.lt_or_ge j r.val with hjr | hjr
        · exact hinv hok1 j hjr
        · obtain rfl : j = r.val := by omega
          obtain ⟨e4, e8, o4, l, ve4, ve8, ho4, hl, hfit⟩ := prim_row_ok_bounds hok2
          have v1 := BeamcProofs.EncodeVerify.Lits.umul_val hi1
          have v2 := BeamcProofs.Sim.VerifyX86.uadd_val hi2
          exact ⟨e4, e8, o4, l, by simpa [v1, v2] using ve4, by simpa [v1, v2] using ve8, ho4, hl, hfit⟩
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨ok1, r⟩ res hinv step
    dsimp only at step
    unfold encode.verify.lits.prim_rows_ok_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i hnot
        obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
        intro hst; exact absurd hst hnot
    · rename_i hge
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      intro hst j hj
      have hge' : want.val.length ≤ r.val := by
        change ¬ r.val < (Slice.len want).val at hge
        simp only [Slice.len_val, Slice.length] at hge
        exact Nat.le_of_not_lt hge
      exact hinv hst j (Nat.lt_of_lt_of_le hj hge')

/-- **An accepted `check_prims`** found the primitive table: its rows are inside it, the export header is before it,
and every row's `(offset, length)` fits inside the table. -/
theorem check_prims_ok {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    (h : encode.verify.lits.check_prims prog out = ok (.Ok ())) :
    ∃ (a b : Std.Usize) (t : Slice Std.U8) (v : Std.U32),
      encode.verify.lits.table_range out abi.SYM_PRIM_TABLE = ok (some (a, b)) ∧
      t.val = (out.rodata.val.drop a.val).take (b.val - a.val) ∧
      encode.verify.rd32 t 0#usize = ok (some v) ∧ 8 + 16 * v.val ≤ t.val.length ∧
      encode.verify.lits.export_header_before out (UScalar.cast .U32 a) = ok true ∧
      ∀ r, r < v.val → ∃ (e4 e8 : Std.Usize) (o4 l : Std.U32),
        e4.val = 8 + 16 * r + 4 ∧ e8.val = 8 + 16 * r + 8 ∧
        encode.verify.rd32 t e4 = ok (some o4) ∧ encode.verify.rd32 t e8 = ok (some l) ∧
        8 + 16 * v.val + o4.val + l.val ≤ t.val.length := by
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
  obtain ⟨order, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨first, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨want, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨porder, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨offs, total⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | true =>
    simp only [↓reduceIte] at h
    split at h
    swap
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    rename_i hwant_len
    obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    swap
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ok2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | true =>
      have hwant_val : want.val.length = v.val := by
        have : (alloc.vec.Vec.len want).val = (UScalar.cast .Usize v).val := congrArg UScalar.val hwant_len
        simpa [alloc.vec.Vec.len, BeamcProofs.Ssa.cast_usize] using this
      refine ⟨a, b, t, v, ho, (Orch.Exports.vec_index_range_ok ht).1, ho1, by omega, hok1, ?_⟩
      intro r hr
      obtain ⟨e4, e8, o4, l, ve4, ve8, ho4, hl, hfit⟩ :=
        prim_rows_ok_bounds hok2 r (by simpa [hwant_val] using hr)
      exact ⟨e4, e8, o4, l, ve4, ve8, ho4, hl, by omega⟩

private theorem prim_row_ok_fits' {t : Slice Std.U8} {blob e : Std.Usize} {op : Std.U32}
    {payload : Slice Std.U8} {off : Std.Usize}
    (h : encode.verify.lits.prim_row_ok t blob e op payload off = ok true) :
    ∃ (i1 i2 : Std.Usize) (o4 l : Std.U32),
      i1.val = e.val + 4 ∧ i2.val = e.val + 8 ∧
      encode.verify.rd32 t i1 = ok (some o4) ∧ encode.verify.rd32 t i2 = ok (some l) ∧
      blob.val + o4.val + l.val ≤ t.val.length := by
  unfold encode.verify.lits.prim_row_ok at h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o3, ho3, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o2 with
  | none => cases Result.ok_injective h
  | some o4 =>
  cases o3 with
  | none => cases Result.ok_injective h
  | some l =>
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · cases Result.ok_injective h
  rename_i hcond
  have h1 := Bool.and_eq_true _ _ |>.mp hcond |>.2
  have h2 := Bool.and_eq_true _ _ |>.mp h1
  have hle : i8.val ≤ t.val.length := by
    have : i8.val ≤ (Slice.len t).val := by simpa [decide_eq_true_eq] using h2.2
    simpa [Slice.len] using this
  have hlen_eq : l.val = payload.val.length := by
    have h := by simpa [decide_eq_true_eq, Slice.len] using (Bool.and_eq_true _ _ |>.mp h2.1).2
    simpa [BeamcProofs.Ssa.cast_usize] using congrArg UScalar.val h
  have vi1 := BeamcProofs.Sim.VerifyX86.uadd_val hi1
  have vi2 := BeamcProofs.Sim.VerifyX86.uadd_val hi2
  have vp := BeamcProofs.Sim.VerifyX86.uadd_val hp
  have v8 := BeamcProofs.Sim.VerifyX86.uadd_val hi8
  rw [BeamcProofs.Ssa.cast_usize] at vp
  have v4 : (4#usize : Std.Usize).val = 4 := by first | rfl | simp
  have v8c : (8#usize : Std.Usize).val = 8 := by first | rfl | simp
  have hl_eq : (Slice.len payload).val = payload.val.length := by simp [Slice.len]
  exact ⟨i1, i2, o4, l, by omega, by omega, ho2, ho3, by omega⟩

private theorem prim_rows_ok_loop_false {t : Slice Std.U8} {blob : Std.Usize}
    {want : Slice Std.Usize} {ops : Slice Std.U32} {payloads : Slice (alloc.vec.Vec Std.U8)}
    {offs : Slice Std.Usize} :
    ∀ m (r : Std.Usize), want.val.length - r.val = m →
    encode.verify.lits.prim_rows_ok_loop t blob want ops payloads offs false r = ok false := by
  intro m
  induction m with
  | zero =>
    intro r _
    unfold encode.verify.lits.prim_rows_ok_loop
    rw [loop.eq_1]; unfold encode.verify.lits.prim_rows_ok_loop.body
    simp [Slice.len]
  | succ m _ =>
    intro r _
    unfold encode.verify.lits.prim_rows_ok_loop
    rw [loop.eq_1]; unfold encode.verify.lits.prim_rows_ok_loop.body
    simp

private theorem prim_rows_ok_loop_fits {t : Slice Std.U8} {blob : Std.Usize}
    {want : Slice Std.Usize} {ops : Slice Std.U32} {payloads : Slice (alloc.vec.Vec Std.U8)}
    {offs : Slice Std.Usize} :
    ∀ m (ok1 : Bool) (r : Std.Usize), want.val.length - r.val = m →
    encode.verify.lits.prim_rows_ok_loop t blob want ops payloads offs ok1 r = ok true →
    ok1 = true ∧ ∀ id : Nat, r.val ≤ id → id < want.val.length →
      ∃ (i1 i2 : Std.Usize) (o4 l : Std.U32),
        i1.val = 8 + 16 * id + 4 ∧ i2.val = 8 + 16 * id + 8 ∧
        encode.verify.rd32 t i1 = ok (some o4) ∧ encode.verify.rd32 t i2 = ok (some l) ∧
        blob.val + o4.val + l.val ≤ t.val.length := by
  intro m
  induction m with
  | zero =>
    intro ok1 r hm h
    unfold encode.verify.lits.prim_rows_ok_loop at h
    rw [loop.eq_1] at h; unfold encode.verify.lits.prim_rows_ok_loop.body at h
    dsimp only at h
    have hge : ¬ (r < Slice.len want) := by change ¬ r.val < want.val.length; omega
    simp only [hge, ↓reduceIte, bind_ok, Result.ok.injEq] at h
    exact ⟨h, fun _ h1 h2 => by omega⟩
  | succ m ih =>
    intro ok1 r hm h
    cases ok1 with
    | false =>
      rw [prim_rows_ok_loop_false (m + 1) r hm] at h
      cases Result.ok_injective h
    | true =>
    unfold encode.verify.lits.prim_rows_ok_loop at h
    rw [loop.eq_1] at h; unfold encode.verify.lits.prim_rows_ok_loop.body at h
    dsimp only at h
    have hlt : r < Slice.len want := by change r.val < want.val.length; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨w0, hw0, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨i1, hi1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨i2, hi2, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨i4, -, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨p0, -, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨i5, -, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨ok2, hrow, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨r1, hr1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    have hstp_eq : stp = cont (ok2, r1) := Result.ok_injective hstp.symm
    subst hstp_eq
    dsimp only at h
    have vr1 := BeamcProofs.Sim.VerifyX86.uadd_val hr1
    have vw0 := BeamcProofs.EncodeVerify.Lits.umul_val hw0
    have v1 := BeamcProofs.Sim.VerifyX86.uadd_val hi1
    have v16 : (16#usize : Std.Usize).val = 16 := by first | rfl | simp
    have v8c : (8#usize : Std.Usize).val = 8 := by first | rfl | simp
    have v1c : (1#usize : Std.Usize).val = 1 := by first | rfl | simp
    rw [v16] at vw0
    rw [v8c] at v1
    rw [v1c] at vr1
    obtain ⟨hok2, hrest⟩ := ih ok2 r1 (by omega) h
    subst hok2
    obtain ⟨j1, j2, o4, l, hj1, hj2, ho4, hl, hfit⟩ := prim_row_ok_fits' hrow
    refine ⟨rfl, fun id hid1 hid2 => ?_⟩
    by_cases heq : id = r.val
    · subst heq
      exact ⟨j1, j2, o4, l, by omega, by omega, ho4, hl, hfit⟩
    · exact hrest id (by omega) hid2

/-- An accepted `check_prims` also guarantees every row's payload `(off, len)` fits inside the table slice `[a, b)`. -/
theorem check_prims_row_fits {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    (h : encode.verify.lits.check_prims prog out = ok (.Ok ())) :
    ∃ (a b : Std.Usize) (t : Slice Std.U8) (v : Std.U32),
      encode.verify.lits.table_range out abi.SYM_PRIM_TABLE = ok (some (a, b)) ∧
      t.val = (out.rodata.val.drop a.val).take (b.val - a.val) ∧
      encode.verify.rd32 t 0#usize = ok (some v) ∧ 8 + 16 * v.val ≤ t.val.length ∧
      ∀ id : Nat, id < v.val →
        ∃ (i1 i2 : Std.Usize) (o4 l : Std.U32),
          i1.val = 8 + 16 * id + 4 ∧ i2.val = 8 + 16 * id + 8 ∧
          encode.verify.rd32 t i1 = ok (some o4) ∧ encode.verify.rd32 t i2 = ok (some l) ∧
          8 + 16 * v.val + o4.val + l.val ≤ t.val.length := by
  unfold encode.verify.lits.check_prims at h
  obtain ⟨⟨ops, payloads⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  | some r =>
  obtain ⟨a, b⟩ := r
  dsimp only at h
  obtain ⟨t, ht, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o1 with
  | none => obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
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
  obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨order, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨first, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨want, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨porder, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨offs, total⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  split at h
  swap
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  rename_i hwant
  obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  have hwant_eq : want.val.length = v.val := by
    have := congrArg UScalar.val hwant
    simpa [alloc.vec.Vec.len, BeamcProofs.Ssa.cast_usize] using this
  obtain ⟨ok2, hrows, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok2 with
  | false =>
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | true =>
    unfold encode.verify.lits.prim_rows_ok at hrows
    obtain ⟨-, hfits⟩ := prim_rows_ok_loop_fits (alloc.vec.Vec.deref want).val.length true 0#usize (by simp) hrows
    refine ⟨a, b, t, v, ho, (Orch.Exports.vec_index_range_ok ht).1, ho1, by omega, fun id hid => ?_⟩
    have hw_len : (alloc.vec.Vec.deref want).val.length = v.val := by simpa [alloc.vec.Vec.deref] using hwant_eq
    obtain ⟨j1, j2, o4, l, hj1, hj2, ho4, hl, hf⟩ := hfits id (Nat.zero_le id) (by omega)
    exact ⟨j1, j2, o4, l, hj1, hj2, ho4, hl, by omega⟩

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

/-- **An `UpdateRecord` payload of the finished image's primitive table is the encoding's**. -/
theorem programPrimPayloads_final {out final : encode.CompiledProgram} {off a b : Std.Usize}
    {tail : Slice Std.U8} {lf : Bool}
    (hsym : final.symbols = out.symbols)
    (hlink : BeamcCore.Attach.module_reflection.link_reflection out.rodata off tail lf = ok (.Ok (), final.rodata))
    (htab : encode.verify.meta.table out abi.SYM_PRIM_TABLE = ok (.Ok (a, b))) (hoff : off.val + 8 ≤ a.val)
    {v id poff plen sz n : Nat} {idxs : List Nat}
    (hv : rdLe32 out.rodata.val a.val = some v)
    (hcode : rdLe32 out.rodata.val (a.val + (8 + 16 * id)) = some 10)
    (hoff_r : rdLe32 out.rodata.val (a.val + (8 + 16 * id + 4)) = some poff)
    (hlen_r : rdLe32 out.rodata.val (a.val + (8 + 16 * id + 8)) = some plen)
    (hlen : 8 + 16 * v ≤ b.val - a.val) (hid : id < v)
    (hfit : 8 + 16 * v + poff + plen ≤ b.val - a.val)
    (hn : idxs.length = n) (hpl : plen = 12 + 4 * n)
    (hsz : rdLe32 out.rodata.val (a.val + (8 + 16 * v + poff)) = some sz)
    (hcnt : rdLe32 out.rodata.val (a.val + (8 + 16 * v + poff + 8)) = some n)
    (hidxs : ∀ k, k < n → rdLe32 out.rodata.val (a.val + (8 + 16 * v + poff + 12 + 4 * k)) = idxs[k]?) :
    (programPrimPayloads final)[id]? = some (some (sz, idxs)) := by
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
  unfold programPrimPayloads
  rw [dif_pos ex, ch]
  dsimp only
  set tf := (final.rodata.val.drop a.val).take (b.val - a.val)
  have h0 : rdv tf 0 = v := by unfold rdv; rw [rd 0 (by omega), Nat.add_zero, hv]; rfl
  have hc : rdv tf (8 + 16 * id) = 10 := by unfold rdv; rw [rd (8 + 16 * id) (by omega), hcode]; rfl
  have ho : rdv tf (8 + 16 * id + 4) = poff := by unfold rdv; rw [rd (8 + 16 * id + 4) (by omega), hoff_r]; rfl
  have hl : rdv tf (8 + 16 * id + 8) = plen := by unfold rdv; rw [rd (8 + 16 * id + 8) (by omega), hlen_r]; rfl
  have hs : rdv tf (8 + 16 * v + poff) = sz := by unfold rdv; rw [rd (8 + 16 * v + poff) (by omega), hsz]; rfl
  have hcn : rdv tf (8 + 16 * v + poff + 8) = n := by unfold rdv; rw [rd (8 + 16 * v + poff + 8) (by omega), hcnt]; rfl
  unfold primPayloadsOf
  rw [h0, List.getElem?_map, List.getElem?_range hid, Option.map_some]
  congr 1
  unfold primPayloadAt
  dsimp only
  rw [hc, show (10 == 10) = true from rfl, if_pos rfl, ho, hl, h0, hcn,
    if_pos (by omega : 12 + 4 * n ≤ plen), hs]
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, hn]) fun k hk1 hk2 => ?_
  have hk : k < n := by simpa using hk1
  simp only [List.getElem_map, List.getElem_range]
  have hki : rdLe32 out.rodata.val (a.val + (8 + 16 * v + poff + 12 + 4 * k)) = some idxs[k] := by
    simpa [List.getElem?_eq_getElem hk2] using hidxs k hk
  unfold rdv
  rw [rd (8 + 16 * v + poff + 12 + 4 * k) (by omega), hki]
  rfl

/-! ## Little-endian decoding of `serialize_prim (.UpdateRecord ...)` -/

private def u32le (v : Nat) : List Nat :=
  [v % 256, (v / 256) % 256, (v / 65536) % 256, (v / 16777216) % 256]

private theorem u32le_len (v : Nat) : (u32le v).length = 4 := rfl

private theorem u32le_flatMap_len (xs : List Std.U32) : (xs.flatMap (fun x => u32le x.val)).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [u32le]; omega

private theorem u32le_flatMap_slice (xs : List Std.U32) (k : Nat) (hk : k < xs.length) :
    ∃ (pref suf : List Nat),
      xs.flatMap (fun x => u32le x.val) = pref ++ u32le xs[k].val ++ suf ∧ pref.length = 4 * k := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨[], xs.flatMap (fun y => u32le y.val), by simp, rfl⟩
    | succ k =>
      obtain ⟨pref, suf, heq, hlen⟩ := ih k (by simpa using hk)
      refine ⟨u32le x.val ++ pref, suf, ?_, ?_⟩
      · simp [heq, List.append_assoc]
      · simp [u32le_len, hlen]; omega

private theorem rdLe32_of_u32le {r : List Std.U8} {bs : alloc.vec.Vec Std.U8} {base x : Nat}
    {pref suf : List Nat} (hx : x < 2 ^ 32)
    (hmap : bs.val.map UScalar.val = pref ++ u32le x ++ suf)
    (hbytes : ∀ j, j < bs.val.length → r[base + j]? = bs.val[j]?) :
    rdLe32 r (base + pref.length) = some x := by
  have hlen : bs.val.length = pref.length + 4 + suf.length := by
    have := congrArg List.length hmap
    simp only [List.length_map, List.length_append, u32le_len] at this
    omega
  have byte : ∀ d, d < 4 → ∃ b : Std.U8, r[base + pref.length + d]? = some b ∧ b.val = (u32le x)[d]?.getD 0 := by
    intro d hd
    have hidx : pref.length + d < bs.val.length := by omega
    have hrb := hbytes (pref.length + d) hidx
    rw [show base + (pref.length + d) = base + pref.length + d by omega, List.getElem?_eq_getElem hidx] at hrb
    refine ⟨bs.val[pref.length + d], hrb, ?_⟩
    have hm := congrArg (fun l => l[pref.length + d]?) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
      List.getElem?_append_left (by simp [u32le_len]; omega),
      List.getElem?_append_right (Nat.le_add_right _ _)] at hm
    have h1 : pref.length + d - pref.length = d := by omega
    rw [h1, List.getElem?_eq_getElem (by simp [u32le_len]; omega)] at hm
    have hval := Option.some.inj hm
    rw [List.getElem?_eq_getElem (by rw [u32le_len]; exact hd)]
    exact hval
  obtain ⟨b0, h0, v0⟩ := byte 0 (by omega)
  obtain ⟨b1, h1, v1⟩ := byte 1 (by omega)
  obtain ⟨b2, h2, v2⟩ := byte 2 (by omega)
  obtain ⟨b3, h3, v3⟩ := byte 3 (by omega)
  rw [Nat.add_zero] at h0
  unfold rdLe32
  rw [h0, h1, h2, h3]
  simp only [u32le, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at v0 v1 v2 v3
  have hrec : b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * b3.val = x := by
    rw [v0, v1, v2, v3]
    omega
  exact congrArg some hrec

private theorem push_val {b b' : alloc.vec.Vec Std.U8} {x : Std.U8} (h : alloc.vec.Vec.push b x = ok b') :
    b'.val = b.val ++ [x] := BeamcProofs.Ssa.push_ok _ _ _ h

private theorem put_u32_val {buf buf' : alloc.vec.Vec Std.U8} {v : Std.U32}
    (h : encode.put_u32 buf v = ok buf') : buf'.val.map UScalar.val = buf.val.map UScalar.val ++ u32le v.val := by
  have m0 : (8#i32 * 0#i32 : Result Std.I32) = ok 0#i32 := rfl
  have m1 : (8#i32 * 1#i32 : Result Std.I32) = ok 8#i32 := rfl
  have m2 : (8#i32 * 2#i32 : Result Std.I32) = ok 16#i32 := rfl
  have m3 : (8#i32 * 3#i32 : Result Std.I32) = ok 24#i32 := rfl
  have a0 : (0#i32 + 1#i32 : Result Std.I32) = ok 1#i32 := rfl
  have a1 : (1#i32 + 1#i32 : Result Std.I32) = ok 2#i32 := rfl
  have a2 : (2#i32 + 1#i32 : Result Std.I32) = ok 3#i32 := rfl
  have a3 : (3#i32 + 1#i32 : Result Std.I32) = ok 4#i32 := rfl
  have s0 : (v >>> 0#i32) = ok ⟨v.bv >>> 0⟩ := BeamcProofs.ushr_lit v 0 (by decide) (by decide) (by decide)
  have s1 : (v >>> 8#i32) = ok ⟨v.bv >>> 8⟩ := BeamcProofs.ushr_lit v 8 (by decide) (by decide) (by decide)
  have s2 : (v >>> 16#i32) = ok ⟨v.bv >>> 16⟩ := BeamcProofs.ushr_lit v 16 (by decide) (by decide) (by decide)
  have s3 : (v >>> 24#i32) = ok ⟨v.bv >>> 24⟩ := BeamcProofs.ushr_lit v 24 (by decide) (by decide) (by decide)
  have byte_eq : ∀ (k : Nat),
      (UScalar.cast .U8 ((⟨v.bv >>> k⟩ : Std.U32) &&& 255#u32) : Std.U8).val = (v.val / 2 ^ k) % 256 := by
    intro k
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change ((v.bv >>> k).toNat &&& 255) % 256 = (v.val / 2 ^ k) % 256
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod _ _
  have unroll : ∀ (b : alloc.vec.Vec Std.U8) (i i' s : Std.I32) (k : Nat),
      (i < 4#i32) = True →
      (8#i32 * i : Result Std.I32) = ok s →
      (v >>> s : Result Std.U32) = ok ⟨v.bv >>> k⟩ →
      (i + 1#i32 : Result Std.I32) = ok i' →
      loop (fun (b1, i1) => encode.put_u32_loop.body v b1 i1) (b, i) = ok buf' →
      ∃ b', alloc.vec.Vec.push b (UScalar.cast .U8 ((⟨v.bv >>> k⟩ : Std.U32) &&& 255#u32)) = ok b' ∧
        loop (fun (b1, i1) => encode.put_u32_loop.body v b1 i1) (b', i') = ok buf' := by
    intro b i i' s k hlt hm hs ha h
    rw [loop] at h
    simp only [encode.put_u32_loop.body, hlt, ite_true, hm, hs, lift, bind_ok] at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b', hb', hcf⟩ := (bind_eq_ok _ _ _).mp hcf
    rw [ha] at hcf
    simp only [bind_ok] at hcf
    obtain rfl := Result.ok_injective hcf
    exact ⟨b', hb', by simpa only [encode.put_u32_loop.body, lift, bind_ok] using h⟩
  unfold encode.put_u32 encode.put_u32_loop at h
  obtain ⟨b1, hb1, h⟩ := unroll buf 0#i32 1#i32 0#i32 0 (by decide) m0 s0 a0 h
  obtain ⟨b2, hb2, h⟩ := unroll b1 1#i32 2#i32 8#i32 8 (by decide) m1 s1 a1 h
  obtain ⟨b3, hb3, h⟩ := unroll b2 2#i32 3#i32 16#i32 16 (by decide) m2 s2 a2 h
  obtain ⟨b4, hb4, h⟩ := unroll b3 3#i32 4#i32 24#i32 24 (by decide) m3 s3 a3 h
  rw [loop] at h
  simp only [encode.put_u32_loop.body, show (4#i32 < 4#i32) = False by decide, ite_false, bind_ok] at h
  obtain rfl := Result.ok_injective h
  rw [push_val hb4, push_val hb3, push_val hb2, push_val hb1]
  simp only [List.map_append, List.map_singleton, List.append_assoc, u32le]
  rw [byte_eq 0, byte_eq 8, byte_eq 16, byte_eq 24]
  norm_num

private theorem put_vec_u32_loop_val {vs : Slice Std.U32} {buf buf' : alloc.vec.Vec Std.U8} {i : Std.Usize}
    (h : encode.put_vec_u32_loop buf vs i = ok buf') :
    buf'.val.map UScalar.val = buf.val.map UScalar.val ++ (vs.val.drop i.val).flatMap (fun x => u32le x.val) := by
  unfold encode.put_vec_u32_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s => buf.val.map UScalar.val ++ (vs.val.drop i.val).flatMap (fun x => u32le x.val) =
      s.1.val.map UScalar.val ++ (vs.val.drop s.2.val).flatMap (fun x => u32le x.val))
    (fun r => r.val.map UScalar.val = buf.val.map UScalar.val ++ (vs.val.drop i.val).flatMap (fun x => u32le x.val))
    ?_ ?_ (buf, i) buf' rfl h
  · rintro ⟨b, j⟩ ⟨b1, j1⟩ inv step
    dsimp only at step
    unfold encode.put_vec_u32_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b2, hb2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j2, hj2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hj_lt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      rw [inv, put_u32_val hb2, BeamcProofs.Ssa.add1_ok _ _ hj2, List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons hj_lt, List.flatMap_cons]
    · cases Result.ok_injective step
  · rintro ⟨b, j⟩ r inv step
    dsimp only at step
    unfold encode.put_vec_u32_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have hge' : vs.val.length ≤ j.val := by
        change ¬ j.val < (Slice.len vs).val at hge
        simp only [Slice.len_val, Slice.length] at hge
        omega
      rw [inv, List.drop_eq_nil_of_le hge', List.flatMap_nil, List.append_nil]

/-! ## Little-endian decoding of `serialize_prim (.BsCreateBin ...)` -/

/-- Encoded kind code of an `ssa.BsKind` (matching `encode::bs_kind_code`). -/
def bsKindCode : BeamcCore.Opt.ssa.BsKind → Nat
  | .Integer => 0
  | .Float => 1
  | .Binary => 2
  | .Utf8 => 3
  | .Utf16 => 4
  | .Utf32 => 5
  | .String => 6
  | .Append => 7
  | .PrivateAppend => 8

private theorem bs_kind_code_val {k : BeamcCore.Opt.ssa.BsKind} {c : Std.U32}
    (h : encode.bs_kind_code k = ok c) : c.val = bsKindCode k := by
  cases k <;> (
    unfold encode.bs_kind_code at h
    have e := Result.ok_injective h
    subst e
    simp [bsKindCode, BeamcCore.Opt.ssa.BSK_INTEGER, BeamcCore.Opt.ssa.BSK_FLOAT,
      BeamcCore.Opt.ssa.BSK_BINARY, BeamcCore.Opt.ssa.BSK_UTF8, BeamcCore.Opt.ssa.BSK_UTF16,
      BeamcCore.Opt.ssa.BSK_UTF32, BeamcCore.Opt.ssa.BSK_STRING, BeamcCore.Opt.ssa.BSK_APPEND,
      BeamcCore.Opt.ssa.BSK_PRIVATE_APPEND])

/-- Byte encoding of a single `ssa.BsSegment` as emitted by `encode::serialize_prim_loop`. -/
def bsSegBytes (seg : BeamcCore.Opt.ssa.BsSegment) : List Nat :=
  let bs := seg.bytes.val.map UScalar.val
  let pad := (4 - bs.length % 4) % 4
  u32le (bsKindCode seg.kind) ++ u32le seg.unit.val ++ u32le seg.flags.val ++
    u32le bs.length ++ bs ++ List.replicate pad 0

private theorem bsSegBytes_len (seg : BeamcCore.Opt.ssa.BsSegment) :
    (bsSegBytes seg).length = 16 + seg.bytes.val.length + (4 - seg.bytes.val.length % 4) % 4 := by
  simp only [bsSegBytes, List.length_append, u32le_len, List.length_map, List.length_replicate]

private theorem bsSegBytes_len_mod4 (seg : BeamcCore.Opt.ssa.BsSegment) :
    (bsSegBytes seg).length % 4 = 0 := by
  rw [bsSegBytes_len]; omega

private theorem put_bytes_padded_loop0_val {bs : Slice Std.U8} {buf buf' : alloc.vec.Vec Std.U8} {i : Std.Usize}
    (h : encode.put_bytes_padded_loop0 buf bs i = ok buf') :
    buf'.val.map UScalar.val = buf.val.map UScalar.val ++ (bs.val.drop i.val).map UScalar.val := by
  unfold encode.put_bytes_padded_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s => buf.val.map UScalar.val ++ (bs.val.drop i.val).map UScalar.val =
      s.1.val.map UScalar.val ++ (bs.val.drop s.2.val).map UScalar.val)
    (fun r => r.val.map UScalar.val = buf.val.map UScalar.val ++ (bs.val.drop i.val).map UScalar.val)
    ?_ ?_ (buf, i) buf' rfl h
  · rintro ⟨b, j⟩ ⟨b1, j1⟩ inv step
    dsimp only at step
    unfold encode.put_bytes_padded_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨x, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b2, hb2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j2, hj2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hj_lt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      rw [inv, push_val hb2, BeamcProofs.Ssa.add1_ok _ _ hj2, List.map_append, List.map_singleton,
        List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons hj_lt, List.map_cons]
      rfl
    · cases Result.ok_injective step
  · rintro ⟨b, j⟩ r inv step
    dsimp only at step
    unfold encode.put_bytes_padded_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have hge' : bs.val.length ≤ j.val := by
        change ¬ j.val < (Slice.len bs).val at hge
        simp only [Slice.len_val, Slice.length] at hge
        omega
      rw [inv, List.drop_eq_nil_of_le hge', List.map_nil, List.append_nil]

private theorem put_bytes_padded_loop1_val {buf buf' : alloc.vec.Vec Std.U8}
    (h : encode.put_bytes_padded_loop1 buf = ok buf') :
    buf'.val.map UScalar.val =
      buf.val.map UScalar.val ++ List.replicate ((4 - buf.val.length % 4) % 4) 0 := by
  unfold encode.put_bytes_padded_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s => buf.val.map UScalar.val ++ List.replicate ((4 - buf.val.length % 4) % 4) 0 =
      s.val.map UScalar.val ++ List.replicate ((4 - s.val.length % 4) % 4) 0)
    (fun r => r.val.map UScalar.val =
      buf.val.map UScalar.val ++ List.replicate ((4 - buf.val.length % 4) % 4) 0)
    ?_ ?_ buf buf' rfl h
  · intro b b1 inv step
    unfold encode.put_bytes_padded_loop1.body at step
    dsimp only at step
    obtain ⟨m, hm, step⟩ := (bind_eq_ok _ _ _).mp step
    have hmv : m.val = b.val.length % 4 := by
      have sp := UScalar.rem_spec (x := alloc.vec.Vec.len b) (y := 4#usize) (by decide)
      obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
      have eq : z = m := Result.ok_injective (hz.symm.trans hm)
      subst eq; simpa [alloc.vec.Vec.len] using hzv
    split at step
    · rename_i hne
      have hne0 : b.val.length % 4 ≠ 0 := by
        intro h0
        have hm0 : m = 0#usize := UScalar.eq_of_val_eq (hmv.trans h0)
        subst hm0
        simp at hne
      obtain ⟨b2, hb2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := ControlFlow.cont.inj (Result.ok_injective step)
      rw [inv, push_val hb2, List.map_append, List.map_singleton, List.length_append, List.length_singleton,
        List.append_assoc]
      congr 1
      have hrep : (4 - b.val.length % 4) % 4 = 1 + (4 - (b.val.length + 1) % 4) % 4 := by omega
      rw [hrep, List.replicate_add]; rfl
    · cases Result.ok_injective step
  · intro b r inv step
    unfold encode.put_bytes_padded_loop1.body at step
    dsimp only at step
    obtain ⟨m, hm, step⟩ := (bind_eq_ok _ _ _).mp step
    have hmv : m.val = b.val.length % 4 := by
      have sp := UScalar.rem_spec (x := alloc.vec.Vec.len b) (y := 4#usize) (by decide)
      obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
      have eq : z = m := Result.ok_injective (hz.symm.trans hm)
      subst eq; simpa [alloc.vec.Vec.len] using hzv
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i heq
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have h0 : b.val.length % 4 = 0 := hmv.symm.trans (by simpa using heq)
      rw [inv, h0]; simp

private theorem put_bytes_padded_val {buf buf' : alloc.vec.Vec Std.U8} {bs : Slice Std.U8}
    (hmod : buf.val.length % 4 = 0) (hlt : bs.val.length < 2 ^ 32)
    (h : encode.put_bytes_padded buf bs = ok buf') :
    buf'.val.map UScalar.val = buf.val.map UScalar.val ++ u32le bs.val.length ++
      bs.val.map UScalar.val ++ List.replicate ((4 - bs.val.length % 4) % 4) 0 := by
  unfold encode.put_bytes_padded at h
  simp only [lift, bind_ok] at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcast : (UScalar.cast .U32 (Slice.len bs)).val = bs.val.length := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simpa [Slice.len_val, Slice.length] using hlt)
  rw [put_bytes_padded_loop1_val h, put_bytes_padded_loop0_val hb2, put_u32_val hb1]
  have hlen2 : b2.val.length = buf.val.length + 4 + bs.val.length := by
    have h1 : b2.val.map UScalar.val = buf.val.map UScalar.val ++ u32le (UScalar.cast .U32 (Slice.len bs)).val ++ bs.val.map UScalar.val := by
      rw [put_bytes_padded_loop0_val hb2, put_u32_val hb1]; rfl
    have h2 := congrArg List.length h1
    simp only [List.length_map, List.length_append, u32le_len] at h2
    omega
  have hpad : (4 - b2.val.length % 4) % 4 = (4 - bs.val.length % 4) % 4 := by
    have hrem : b2.val.length % 4 = bs.val.length % 4 := by omega
    rw [hrem]
  rw [hpad, hcast]
  simp only [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero, List.append_assoc]

private theorem serialize_prim_loop_val {segs : alloc.vec.Vec BeamcCore.Opt.ssa.BsSegment}
    {buf buf' : alloc.vec.Vec Std.U8} {i : Std.Usize}
    (hmod : buf.val.length % 4 = 0)
    (h : encode.serialize_prim_loop segs buf i = ok buf') :
    (∀ s ∈ segs.val.drop i.val, s.bytes.val.length < 2 ^ 32) →
    buf'.val.map UScalar.val =
      buf.val.map UScalar.val ++ (segs.val.drop i.val).flatMap bsSegBytes := by
  intro hlt_all
  unfold encode.serialize_prim_loop at h
  have inv := BeamcProofs.Opt.Escape.loop_success _
    (fun s => s.1.val.length % 4 = 0 ∧
      (∀ x ∈ segs.val.drop s.2.val, x.bytes.val.length < 2 ^ 32) ∧
      buf.val.map UScalar.val ++ (segs.val.drop i.val).flatMap bsSegBytes =
        s.1.val.map UScalar.val ++ (segs.val.drop s.2.val).flatMap bsSegBytes)
    (fun r => r.val.map UScalar.val =
      buf.val.map UScalar.val ++ (segs.val.drop i.val).flatMap bsSegBytes)
    ?_ ?_ (buf, i) buf' ⟨hmod, hlt_all, rfl⟩ h
  · exact inv
  · rintro ⟨b, j⟩ ⟨b1, j1⟩ ⟨hbmod, hjlt, hacc⟩ step
    dsimp only at hbmod hjlt hacc step
    unfold encode.serialize_prim_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨seg, hseg, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨kc, hkc, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o2, ho2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o4, ho4, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j2, hj2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hj_lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hseg
      have hdrop := List.drop_eq_getElem_cons hj_lt
      have hseg_lt : segs.val[j.val].bytes.val.length < 2 ^ 32 :=
        hjlt segs.val[j.val] (by rw [hdrop]; exact List.mem_cons_self)
      have ho3_map : o3.val.map UScalar.val =
          b.val.map UScalar.val ++ u32le (bsKindCode segs.val[j.val].kind) ++
            u32le segs.val[j.val].unit.val ++ u32le segs.val[j.val].flags.val := by
        rw [put_u32_val ho3, put_u32_val ho2, put_u32_val ho1, bs_kind_code_val hkc]
      have ho3_mod : o3.val.length % 4 = 0 := by
        have hlen3 : o3.val.length = b.val.length + 12 := by
          have := congrArg List.length ho3_map
          simp only [List.length_map, List.length_append, u32le_len] at this
          exact this
        rw [hlen3]; omega
      have ho4_map : o4.val.map UScalar.val = b.val.map UScalar.val ++ bsSegBytes segs.val[j.val] := by
        rw [put_bytes_padded_val ho3_mod (by simpa [alloc.vec.Vec.deref] using hseg_lt) ho4, ho3_map]
        simp only [bsSegBytes, alloc.vec.Vec.deref, Slice.from_val, List.length_map, List.append_assoc]
      have ho4_mod : o4.val.length % 4 = 0 := by
        have hlen4 : o4.val.length = b.val.length + (bsSegBytes segs.val[j.val]).length := by
          have := congrArg List.length ho4_map
          simp only [List.length_map, List.length_append] at this
          exact this
        have hsegm := bsSegBytes_len_mod4 segs.val[j.val]
        rw [hlen4]; omega
      have ej := BeamcProofs.Ssa.add1_ok _ _ hj2
      refine ⟨ho4_mod, ?_, ?_⟩
      · intro x hx; rw [ej] at hx
        exact hjlt x (by rw [hdrop]; exact List.mem_cons_of_mem _ hx)
      · rw [hacc, ho4_map, ej, hdrop, List.flatMap_cons, List.append_assoc]
    · cases Result.ok_injective step
  · rintro ⟨b, j⟩ r ⟨-, -, hacc⟩ step
    dsimp only at step
    unfold encode.serialize_prim_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have hge' : segs.val.length ≤ j.val := by
        have hge'' : ¬ j.val < segs.val.length := by simpa [alloc.vec.Vec.len] using hge
        omega
      rw [hacc, List.drop_eq_nil_of_le hge', List.flatMap_nil, List.append_nil]

private theorem serialize_bsCreateBin_val {unit : Std.U32} {segs : alloc.vec.Vec BeamcCore.Opt.ssa.BsSegment}
    {code : Std.U32} {p : alloc.vec.Vec Std.U8}
    (hlt_all : ∀ s ∈ segs.val, s.bytes.val.length < 2 ^ 32)
    (h : encode.serialize_prim (.BsCreateBin unit segs) (alloc.vec.Vec.new Std.U8) = ok (code, p)) :
    code = 48#u32 ∧
      p.val.map UScalar.val = u32le unit.val ++
        u32le (UScalar.cast .U32 (alloc.vec.Vec.len segs)).val ++
        segs.val.flatMap bsSegBytes := by
  unfold encode.serialize_prim at h
  obtain ⟨o1, ho1, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift, bind_ok] at h
  obtain ⟨o2, ho2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o3, ho3, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [ssa.prim_opcode, bind_ok] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have ho2_map : o2.val.map UScalar.val =
      u32le unit.val ++ u32le (UScalar.cast .U32 (alloc.vec.Vec.len segs)).val := by
    rw [put_u32_val ho2, put_u32_val ho1]
    simp [alloc.vec.Vec.new, List.append_assoc]
  have ho2_mod : o2.val.length % 4 = 0 := by
    have hlen2 := congrArg List.length ho2_map
    simp only [List.length_map, List.length_append, u32le_len] at hlen2
    omega
  refine ⟨by simp [ssa.PRIM_BS_CREATE_BIN], ?_⟩
  rw [serialize_prim_loop_val ho2_mod ho3 (by simpa using hlt_all), ho2_map]
  simp only [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero, List.append_assoc]

/-- Inverse of `bsSegBytes`: decoding `bsSegBytes` yields `bsSegModel` on the segment. -/
theorem bsSegmentOfCode_eq_bsSegModel (seg : BeamcCore.Opt.ssa.BsSegment) :
    BeamcProofs.Top.bsSegmentOfCode (bsKindCode seg.kind) seg.unit.val seg.flags.val
      (seg.bytes.val.map fun b => UInt8.ofNat b.val) = BeamcProofs.Top.CutPrim.bsSegModel seg := by
  have hflag : (if seg.flags.val.testBit 1 || seg.flags.val.testBit 4 then BeamcProofs.Spec.Endian.little
      else BeamcProofs.Spec.Endian.big) = BeamcProofs.Opt.Extracted.CoreToFullSsa.flagEndian seg.flags := by
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.flagEndian
    have hmatch : ∀ n : Nat,
        (match n with
          | 0 | 4 => BeamcProofs.Spec.Endian.big
          | 2 | 6 => BeamcProofs.Spec.Endian.little
          | k => if k.testBit 1 || k.testBit 4 then .little else .big) =
        (if n.testBit 1 || n.testBit 4 then .little else .big) := by
      rintro (_ | _ | _ | _ | _ | _ | _ | k) <;> rfl
    exact (hmatch seg.flags.val).symm
  have hwhole : seg.flags.val.testBit 8 = BeamcProofs.Opt.Extracted.CoreToFullSsa.wholeBinary seg.flags :=
    (BeamcProofs.Opt.Extracted.CoreToFullSsa.wholeBinary_eq seg.flags).symm
  cases hk : seg.kind <;>
    simp [BeamcProofs.Top.CutPrim.bsSegModel, BeamcProofs.Top.bsSegmentOfCode, bsKindCode,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment, hk, ← hwhole, ← hflag]
  cases seg.flags.val.testBit 8 <;> rfl

private theorem serialize_updateRecord_val {sz : Std.U32} {idxs : alloc.vec.Vec Std.U32} {ip : Bool}
    {code : Std.U32} {p : alloc.vec.Vec Std.U8}
    (h : encode.serialize_prim (.UpdateRecord sz idxs ip) (alloc.vec.Vec.new Std.U8) = ok (code, p)) :
    code = 10#u32 ∧
      p.val.map UScalar.val = u32le sz.val ++ u32le (if ip then 1 else 0) ++
        u32le (UScalar.cast .U32 (alloc.vec.Vec.len idxs)).val ++
        idxs.val.flatMap (fun x => u32le x.val) := by
  unfold encode.serialize_prim at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ip
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [ssa.prim_opcode, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp [ssa.PRIM_UPDATE_RECORD], ?_⟩
    unfold encode.put_vec_u32 at hb3
    simp only [lift, bind_ok] at hb3
    obtain ⟨b2', hb2', hb3⟩ := (bind_eq_ok _ _ _).mp hb3
    rw [put_vec_u32_loop_val hb3, put_u32_val hb2', put_u32_val hb2, put_u32_val hb1]
    simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, List.append_assoc]
  · simp only [↓reduceIte] at h
    obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [ssa.prim_opcode, bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp [ssa.PRIM_UPDATE_RECORD], ?_⟩
    unfold encode.put_vec_u32 at hb3
    simp only [lift, bind_ok] at hb3
    obtain ⟨b2', hb2', hb3⟩ := (bind_eq_ok _ _ _).mp hb3
    rw [put_vec_u32_loop_val hb3, put_u32_val hb2', put_u32_val hb2, put_u32_val hb1]
    simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, List.append_assoc]


/-- **A `Raise` row of the finished image's primitive table has the encoding's payload word**:
if row `id` of `out`'s table has opcode `23`, payload length `8`, and payload offset `po1`,
then `programPrimRaiseClasses final` has `some (rdv64 out.rodata.val (a.val + 8 + 16 * v + po1))`
at index `id`. -/
theorem programPrimRaiseClasses_final {out final : encode.CompiledProgram} {off a b : Std.Usize}
    {tail : Slice Std.U8} {lf : Bool}
    (hsym : final.symbols = out.symbols)
    (hlink : BeamcCore.Attach.module_reflection.link_reflection out.rodata off tail lf = ok (.Ok (), final.rodata))
    (htab : encode.verify.meta.table out abi.SYM_PRIM_TABLE = ok (.Ok (a, b))) (hoff : off.val + 8 ≤ a.val)
    {v id po1 : Nat} (hv : rdLe32 out.rodata.val a.val = some v) (hlen : 8 + 16 * v ≤ b.val - a.val) (hid : id < v)
    (hop : rdLe32 out.rodata.val (a.val + (8 + 16 * id)) = some 23)
    (hpo : rdLe32 out.rodata.val (a.val + (8 + 16 * id + 4)) = some po1)
    (hpl : rdLe32 out.rodata.val (a.val + (8 + 16 * id + 8)) = some 8)
    (hfit : 8 + 16 * v + po1 + 8 ≤ b.val - a.val) :
    (programPrimRaiseClasses final)[id]? = some (some (rdv64 out.rodata.val (a.val + (8 + 16 * v + po1)))) := by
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
  unfold programPrimRaiseClasses
  rw [dif_pos ex, ch]
  dsimp only
  have h0 : rdv ((final.rodata.val.drop a.val).take (b.val - a.val)) 0 = v := by
    unfold rdv; rw [rd 0 (by omega), Nat.add_zero, hv]; first | done | rfl
  have h1 : rdv ((final.rodata.val.drop a.val).take (b.val - a.val)) (8 + 16 * id) = 23 := by
    unfold rdv; rw [rd (8 + 16 * id) (by omega), hop]; first | done | rfl
  have h2 : rdv ((final.rodata.val.drop a.val).take (b.val - a.val)) (8 + 16 * id + 4) = po1 := by
    unfold rdv; rw [rd (8 + 16 * id + 4) (by omega), hpo]; first | done | rfl
  have h3 : rdv ((final.rodata.val.drop a.val).take (b.val - a.val)) (8 + 16 * id + 8) = 8 := by
    unfold rdv; rw [rd (8 + 16 * id + 8) (by omega), hpl]; first | done | rfl
  have h4 : rdv ((final.rodata.val.drop a.val).take (b.val - a.val)) (8 + 16 * v + po1) =
      rdv out.rodata.val (a.val + (8 + 16 * v + po1)) := by
    unfold rdv; rw [rd (8 + 16 * v + po1) (by omega)]
  have h5 : rdv ((final.rodata.val.drop a.val).take (b.val - a.val)) (8 + 16 * v + po1 + 4) =
      rdv out.rodata.val (a.val + (8 + 16 * v + po1) + 4) := by
    unfold rdv; rw [rd (8 + 16 * v + po1 + 4) (by omega), ← Nat.add_assoc]
  unfold primRaiseClassesOf
  rw [h0, List.getElem?_map, List.getElem?_range hid, Option.map_some, h1, h3, h2]
  simp only [BEq.beq, decide_true, Bool.and_self, ↓reduceIte]
  unfold rdv64
  rw [h4, h5]

/-- The 8 little-endian bytes `BeamcCore.Verify.encode.put_u64_loop` pushes for a `U64`. -/
private theorem put_u64_loop_bytes_verify (v : Std.U64) :
    ∀ (m : Nat) (buf : alloc.vec.Vec Std.U8) (i : Std.I32) (buf' : alloc.vec.Vec Std.U8),
      0 ≤ i.val → i.val ≤ 8 → (8 - i.val).toNat = m →
      encode.put_u64_loop buf v i = ok buf' →
      buf'.val.length = buf.val.length + m ∧
      (∀ k, k < buf.val.length → buf'.val[k]? = buf.val[k]?) ∧
      (∀ j : Nat, j < m → (buf'.val[buf.val.length + j]?).map UScalar.bv =
        some (((v.bv >>> (8 * (i.val.toNat + j))) &&& 255#64).setWidth 8)) := by
  intro m
  induction m with
  | zero =>
    intro buf i buf' hi1 hi2 hm h
    unfold encode.put_u64_loop at h
    rw [loop.eq_1] at h
    unfold encode.put_u64_loop.body at h
    dsimp only at h
    have hge : ¬ (i < 8#i32) := by change ¬ i.val < 8; omega
    simp only [hge, ↓reduceIte, bind_ok, Result.ok.injEq] at h
    subst h
    exact ⟨by simp, fun _ _ => rfl, fun _ hj => by omega⟩
  | succ m ih =>
    intro buf i buf' hi1 hi2 hm h
    unfold encode.put_u64_loop at h
    rw [loop.eq_1] at h
    unfold encode.put_u64_loop.body at h
    dsimp only at h
    have hlt : i < 8#i32 := by change i.val < 8; omega
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1', hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨i2, hi2', hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨buf1, hb1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨i5, hi5, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    have hstp_eq : stp = cont (buf1, i5) := Result.ok_injective hstp.symm
    subst hstp_eq
    dsimp only at h
    have vi1 : i1.val = 8 * i.val := by
      obtain ⟨z, hz, hv⟩ := (spec_iff_ok _ _).1
        (I32.mul_spec (x := 8#i32) (y := i) (by scalar_tac) (by scalar_tac))
      rw [hz] at hi1'; cases Result.ok_injective hi1'; simpa using hv
    have vi5 : i5.val = i.val + 1 := by
      obtain ⟨z, hz, hv⟩ := (spec_iff_ok _ _).1 (I32.add_spec (x := i) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      rw [hz] at hi5; cases Result.ok_injective hi5; simpa using hv
    have eb1 : buf1.val = buf.val ++ [UScalar.cast .U8 (i2 &&& 255#u64)] :=
      BeamcProofs.CertCheck.SubstMemo.vec_push_ok hb1
    have hi2_bv : i2.bv = v.bv >>> (8 * i.val.toNat) := by
      rw [BeamcProofs.ushr_ok v i1 (by omega) (by show i1.val.toNat < 64; omega)] at hi2'
      have hbv : i2.bv = v.bv >>> i1.toNat := by
        simpa using congrArg UScalar.bv (Result.ok_injective hi2').symm
      rw [hbv]
      have ht : i1.toNat = 8 * i.val.toNat := by simp [IScalar.toNat]; omega
      rw [ht]
    have hrec : encode.put_u64_loop buf1 v i5 = ok buf' := by
      unfold encode.put_u64_loop
      refine (congrArg (fun f => loop f (buf1, i5)) (funext fun ⟨a, b⟩ => ?_)).trans h
      unfold encode.put_u64_loop.body; simp only [lift, bind_ok]
    obtain ⟨rlen, rpre, rnew⟩ := ih buf1 i5 buf' (by omega) (by omega) (by omega) hrec
    have lb1 : buf1.val.length = buf.val.length + 1 := by rw [eb1]; simp
    refine ⟨by omega, fun k hk => ?_, fun j hj => ?_⟩
    · rw [rpre k (by omega), eb1, List.getElem?_append_left hk]
    · cases j with
      | zero =>
        rw [Nat.add_zero, rpre buf.val.length (by omega), eb1, List.getElem?_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
        show (UScalar.cast .U8 (i2 &&& 255#u64)).bv = ((v.bv >>> (8 * i.val.toNat)) &&& 255#64).setWidth 8
        rw [← hi2_bv]
        rfl
      | succ j =>
        have h' := rnew j (by omega)
        rw [lb1] at h'
        rw [show buf.val.length + (j + 1) = buf.val.length + 1 + j by omega, h']
        congr 2
        have : i5.val.toNat + j = i.val.toNat + (j + 1) := by omega
        rw [this]

private theorem rdv64_byte_val {r : List Std.U8} {off : Nat} {v : Std.U64} {j : Nat}
    (h : (r[off + j]?).map UScalar.bv = some (((v.bv >>> (8 * j)) &&& 255#64).setWidth 8)) :
    ∃ b : Std.U8, r[off + j]? = some b ∧ b.val = (v.val / 2 ^ (8 * j)) % 256 := by
  cases hr : r[off + j]? with
  | none => simp [hr] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [hr, Option.map_some, Option.some.injEq] at h
    have hv := congrArg BitVec.toNat h
    simpa [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod (n := 8),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))] using hv

private theorem rdv_four_bytes {r : List Std.U8} {p : Nat} {b0 b1 b2 b3 : Std.U8}
    (h0 : r[p]? = some b0) (h1 : r[p + 1]? = some b1)
    (h2 : r[p + 2]? = some b2) (h3 : r[p + 3]? = some b3) :
    rdv r p = b0.val + b1.val * 256 + b2.val * 65536 + b3.val * 16777216 := by
  unfold rdv rdLe32
  rw [h0, h1, h2, h3]
  change b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * b3.val = _
  simp only [Nat.mul_comm]

private theorem u64_bytes_sum (n : Nat) (hlt : n < 2 ^ 64) :
    let b0 := n % 256
    let b1 := (n / 2 ^ (8 * 1)) % 256
    let b2 := (n / 2 ^ (8 * 2)) % 256
    let b3 := (n / 2 ^ (8 * 3)) % 256
    let b4 := (n / 2 ^ (8 * 4)) % 256
    let b5 := (n / 2 ^ (8 * 5)) % 256
    let b6 := (n / 2 ^ (8 * 6)) % 256
    let b7 := (n / 2 ^ (8 * 7)) % 256
    (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216) +
      (b4 + b5 * 256 + b6 * 65536 + b7 * 16777216) * 2 ^ 32 = n := by
  intro b0 b1 b2 b3 b4 b5 b6 b7
  have step : ∀ q : Nat, q % 256 + (q / 256) * 256 = q := fun q => by
    rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  have h2 : b2 = (n / 256 / 256) % 256 := by show _ = _; rw [Nat.div_div_eq_div_mul]; rfl
  have h3 : b3 = (n / 256 / 256 / 256) % 256 := by
    show _ = _; repeat rw [Nat.div_div_eq_div_mul]
    rfl
  have h4 : b4 = (n / 256 / 256 / 256 / 256) % 256 := by
    show _ = _; repeat rw [Nat.div_div_eq_div_mul]
    rfl
  have h5 : b5 = (n / 256 / 256 / 256 / 256 / 256) % 256 := by
    show _ = _; repeat rw [Nat.div_div_eq_div_mul]
    rfl
  have h6 : b6 = (n / 256 / 256 / 256 / 256 / 256 / 256) % 256 := by
    show _ = _; repeat rw [Nat.div_div_eq_div_mul]
    rfl
  have h7 : b7 = n / 256 / 256 / 256 / 256 / 256 / 256 / 256 := by
    show (n / 2 ^ (8 * 7)) % 256 = _
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show n < 2 ^ (8 * 7) * 256 from hlt))]
    repeat rw [Nat.div_div_eq_div_mul]
    rfl
  change n % 256 + (n / 256) % 256 * 256 + b2 * 65536 + b3 * 16777216 +
    (b4 + b5 * 256 + b6 * 65536 + b7 * 16777216) * 2 ^ 32 = n
  rw [h2, h3, h4, h5, h6, h7]
  calc
    _ = n % 256 + (n / 256 % 256 + (n / 256 / 256 % 256 +
          (n / 256 / 256 / 256 % 256 + (n / 256 / 256 / 256 / 256 % 256 +
            (n / 256 / 256 / 256 / 256 / 256 % 256 +
              (n / 256 / 256 / 256 / 256 / 256 / 256 % 256 +
                n / 256 / 256 / 256 / 256 / 256 / 256 / 256 * 256) * 256) * 256) * 256) * 256) * 256) * 256 := by ring
    _ = n := by simp only [step]

/-- Reading 8 little-endian bytes that encode `v` recovers `v`. -/
private theorem rdv64_of_bytes {r : List Std.U8} {off : Nat} {v : Std.U64}
    (hb : ∀ j, j < 8 → (r[off + j]?).map UScalar.bv = some (((v.bv >>> (8 * j)) &&& 255#64).setWidth 8)) :
    rdv64 r off = v.bv := by
  obtain ⟨b0, h0, vb0⟩ := rdv64_byte_val (hb 0 (by decide))
  obtain ⟨b1, h1, vb1⟩ := rdv64_byte_val (hb 1 (by decide))
  obtain ⟨b2, h2, vb2⟩ := rdv64_byte_val (hb 2 (by decide))
  obtain ⟨b3, h3, vb3⟩ := rdv64_byte_val (hb 3 (by decide))
  obtain ⟨b4, h4, vb4⟩ := rdv64_byte_val (hb 4 (by decide))
  obtain ⟨b5, h5, vb5⟩ := rdv64_byte_val (hb 5 (by decide))
  obtain ⟨b6, h6, vb6⟩ := rdv64_byte_val (hb 6 (by decide))
  obtain ⟨b7, h7, vb7⟩ := rdv64_byte_val (hb 7 (by decide))
  have lo : rdv r off = b0.val + b1.val * 256 + b2.val * 65536 + b3.val * 16777216 :=
    rdv_four_bytes (by rw [Nat.add_zero] at h0; exact h0) h1 h2 h3
  have hi : rdv r (off + 4) = b4.val + b5.val * 256 + b6.val * 65536 + b7.val * 16777216 :=
    rdv_four_bytes h4
      (by rw [Nat.add_assoc]; exact h5)
      (by rw [Nat.add_assoc]; exact h6)
      (by rw [Nat.add_assoc]; exact h7)
  have vb0' : b0.val = v.val % 256 := by simpa using vb0
  unfold rdv64
  rw [lo, hi, vb0', vb1, vb2, vb3, vb4, vb5, vb6, vb7]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, u64_bytes_sum v.val v.hBounds, Nat.mod_eq_of_lt (show v.val < 2 ^ 64 from v.hBounds)]
  rfl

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
  case FloatArith fo =>
    cases fo <;> (
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [ssa.prim_opcode, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp [codeOf, global_simps])
  all_goals dsimp only at h
  all_goals
    repeat' first
      | (simp only [ssa.prim_opcode, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; simp [codeOf, global_simps])
      | split at h
      | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h)

/-- `codeOf` matches `ssa.prim_opcode` in the checker's extraction. -/
private theorem prim_opcode_code (po : BeamcCore.Opt.ssa.PrimOp) {c : Std.U32}
    (h : BeamcCore.CertCheck.ssa.prim_opcode po = ok c) : c.val = codeOf po := by
  cases po with
  | FloatArith fo =>
    cases fo <;> (
      simp only [BeamcCore.CertCheck.ssa.prim_opcode, Result.ok.injEq] at h
      subst h
      simp only [codeOf, BeamcCore.CertCheck.ssa.PRIM_FLOAT_ARITH,
        BeamcCore.CertCheck.ssa.PRIM_OP_CORE_ONLY]
      rfl)
  | _ =>
    simp only [BeamcCore.CertCheck.ssa.prim_opcode, Result.ok.injEq] at h
    subst h
    simp only [codeOf,
      BeamcCore.CertCheck.ssa.PRIM_OP_CORE_ONLY, BeamcCore.CertCheck.ssa.PRIM_NIF_START,
      BeamcCore.CertCheck.ssa.PRIM_BS_CREATE_BIN, BeamcCore.CertCheck.ssa.PRIM_BS_INIT_WRITABLE,
      BeamcCore.CertCheck.ssa.PRIM_BS_SKIP, BeamcCore.CertCheck.ssa.PRIM_BS_GET,
      BeamcCore.CertCheck.ssa.PRIM_BS_EQUAL, BeamcCore.CertCheck.ssa.PRIM_BS_MATCH_STRING,
      BeamcCore.CertCheck.ssa.PRIM_BS_ENSURE_EXACTLY, BeamcCore.CertCheck.ssa.PRIM_BS_ENSURE_AT_LEAST,
      BeamcCore.CertCheck.ssa.PRIM_BS_TEST_UNIT, BeamcCore.CertCheck.ssa.PRIM_BS_TEST_TAIL,
      BeamcCore.CertCheck.ssa.PRIM_BS_GET_TAIL, BeamcCore.CertCheck.ssa.PRIM_BS_SET_POSITION,
      BeamcCore.CertCheck.ssa.PRIM_BS_GET_POSITION, BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH,
      BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_CLEAR, BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_USE,
      BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_BIND, BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_RESERVE,
      BeamcCore.CertCheck.ssa.PRIM_RECV_TIMEOUT, BeamcCore.CertCheck.ssa.PRIM_RECV_NEXT,
      BeamcCore.CertCheck.ssa.PRIM_CHECK_TIMEOUT,
      BeamcCore.CertCheck.ssa.PRIM_FLOAT_BOX, BeamcCore.CertCheck.ssa.PRIM_FLOAT_UNBOX,
      BeamcCore.CertCheck.ssa.PRIM_FLOAT_FROM_TERM, BeamcCore.CertCheck.ssa.PRIM_RAISE,
      BeamcCore.CertCheck.ssa.PRIM_RE_RAISE, BeamcCore.CertCheck.ssa.PRIM_RAW_RAISE,
      BeamcCore.CertCheck.ssa.PRIM_BUILD_STACKTRACE, BeamcCore.CertCheck.ssa.PRIM_CATCH_VALUE,
      BeamcCore.CertCheck.ssa.PRIM_GET_EXCEPTION, BeamcCore.CertCheck.ssa.PRIM_GET_RECORD_FIELD,
      BeamcCore.CertCheck.ssa.PRIM_GET_RECORD_ELEMENTS, BeamcCore.CertCheck.ssa.PRIM_PUT_RECORD,
      BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_EXACT, BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_ASSOC,
      BeamcCore.CertCheck.ssa.PRIM_MAP_GET_ELEMENTS, BeamcCore.CertCheck.ssa.PRIM_UPDATE_RECORD,
      BeamcCore.CertCheck.ssa.PRIM_TUPLE_SET_ELEMENT, BeamcCore.CertCheck.ssa.PRIM_HAS_MAP_FIELDS,
      BeamcCore.CertCheck.ssa.PRIM_CMP, BeamcCore.CertCheck.ssa.PRIM_IS_RECORD_ACCESSIBLE,
      BeamcCore.CertCheck.ssa.PRIM_IS_NATIVE_RECORD, BeamcCore.CertCheck.ssa.PRIM_IS_TAGGED_TUPLE,
      BeamcCore.CertCheck.ssa.PRIM_TEST_ARITY, BeamcCore.CertCheck.ssa.PRIM_IS_FUNCTION_ARITY,
      BeamcCore.CertCheck.ssa.PRIM_TYPE_TEST]
    rfl

/-- `codeOf` is the encoder's code, in the checker's extraction. -/
theorem code_cert {po : BeamcCore.Opt.ssa.PrimOp} {v bs : alloc.vec.Vec Std.U8} {c : Std.U32}
    (h : BeamcCore.CertCheck.encode.serialize_prim po v = ok (c, bs)) : c.val = codeOf po := by
  unfold BeamcCore.CertCheck.encode.serialize_prim at h
  cases po
  case FloatArith fo =>
    cases fo <;> (
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [BeamcCore.CertCheck.ssa.prim_opcode, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp [codeOf, global_simps])
  all_goals dsimp only at h
  all_goals
    repeat' first
      | (simp only [BeamcCore.CertCheck.ssa.prim_opcode, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; simp [codeOf, global_simps])
      | (simp only [BeamcCore.CertCheck.ssa.prim_opcode, bind_ok] at h)
      | (simp only [Result.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; first
          | rfl
          | (simp [codeOf,
              BeamcCore.CertCheck.ssa.PRIM_BS_CREATE_BIN, BeamcCore.CertCheck.ssa.PRIM_BS_ENSURE_AT_LEAST,
              BeamcCore.CertCheck.ssa.PRIM_BS_ENSURE_EXACTLY, BeamcCore.CertCheck.ssa.PRIM_BS_EQUAL,
              BeamcCore.CertCheck.ssa.PRIM_BS_GET, BeamcCore.CertCheck.ssa.PRIM_BS_GET_POSITION,
              BeamcCore.CertCheck.ssa.PRIM_BS_GET_TAIL, BeamcCore.CertCheck.ssa.PRIM_BS_INIT_WRITABLE,
              BeamcCore.CertCheck.ssa.PRIM_BS_MATCH_STRING, BeamcCore.CertCheck.ssa.PRIM_BS_SET_POSITION,
              BeamcCore.CertCheck.ssa.PRIM_BS_SKIP, BeamcCore.CertCheck.ssa.PRIM_BS_START_MATCH,
              BeamcCore.CertCheck.ssa.PRIM_BS_TEST_TAIL, BeamcCore.CertCheck.ssa.PRIM_BS_TEST_UNIT,
              BeamcCore.CertCheck.ssa.PRIM_BUILD_STACKTRACE, BeamcCore.CertCheck.ssa.PRIM_CATCH_VALUE,
              BeamcCore.CertCheck.ssa.PRIM_CHECK_TIMEOUT, BeamcCore.CertCheck.ssa.PRIM_CMP,
              BeamcCore.CertCheck.ssa.PRIM_FLOAT_ARITH, BeamcCore.CertCheck.ssa.PRIM_FLOAT_BOX,
              BeamcCore.CertCheck.ssa.PRIM_FLOAT_FROM_TERM, BeamcCore.CertCheck.ssa.PRIM_FLOAT_UNBOX,
              BeamcCore.CertCheck.ssa.PRIM_GET_EXCEPTION, BeamcCore.CertCheck.ssa.PRIM_GET_RECORD_ELEMENTS,
              BeamcCore.CertCheck.ssa.PRIM_GET_RECORD_FIELD, BeamcCore.CertCheck.ssa.PRIM_HAS_MAP_FIELDS,
              BeamcCore.CertCheck.ssa.PRIM_IS_FUNCTION_ARITY, BeamcCore.CertCheck.ssa.PRIM_IS_NATIVE_RECORD,
              BeamcCore.CertCheck.ssa.PRIM_IS_RECORD_ACCESSIBLE, BeamcCore.CertCheck.ssa.PRIM_IS_TAGGED_TUPLE,
              BeamcCore.CertCheck.ssa.PRIM_MAP_GET_ELEMENTS, BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_ASSOC,
              BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_EXACT, BeamcCore.CertCheck.ssa.PRIM_NIF_START,
              BeamcCore.CertCheck.ssa.PRIM_OP_CORE_ONLY, BeamcCore.CertCheck.ssa.PRIM_PUT_RECORD,
              BeamcCore.CertCheck.ssa.PRIM_RAISE, BeamcCore.CertCheck.ssa.PRIM_RAW_RAISE,
              BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_BIND, BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_CLEAR,
              BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_RESERVE, BeamcCore.CertCheck.ssa.PRIM_RECV_MARKER_USE,
              BeamcCore.CertCheck.ssa.PRIM_RECV_NEXT, BeamcCore.CertCheck.ssa.PRIM_RECV_TIMEOUT,
              BeamcCore.CertCheck.ssa.PRIM_RE_RAISE, BeamcCore.CertCheck.ssa.PRIM_TEST_ARITY,
              BeamcCore.CertCheck.ssa.PRIM_TUPLE_SET_ELEMENT, BeamcCore.CertCheck.ssa.PRIM_TYPE_TEST,
              BeamcCore.CertCheck.ssa.PRIM_UPDATE_RECORD] <;> done))
      | split at h
      | (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h)
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    apply prim_opcode_code
    first | assumption | contradiction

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
  refine ⟨?_, ?_⟩
  ·
    intro g mf hmf j d l hop pd code key hpd hkey
    have hl := certified_layout_same _ _ _ _ enc.layout
    obtain ⟨v, hv⟩ := layout_bases hl
    obtain ⟨s0, id, row, want, po, bs, row4, row8, poff, plen, blob, hs0, hid, hlt, hrow, hr4, hr8, hrd,
      hrd4, hrd8, hpl, hblob, hbytes, hpo, hser⟩ :=
      BeamcProofs.Sim.VerifyPrimRowX86.layout_prim_row enc.target hl (EncInX86.narrowWit_of_certified enc.layout)
        (BeamcProofs.EncodeVerify.Certified.verify_certified_opKinds _ _ _ _ enc.layout).2.1 hv hmf hop
    obtain rfl : po = pd := Option.some.inj (hpo.symm.trans hpd)
    -- the literal check's table is the walk's
    obtain ⟨a, b, t, n, hrange, ht, hn, hrows, hdr, hrow_bds⟩ :=
      check_prims_ok (check_prims_of_check (BeamcProofs.EncodeVerify.Rows.verify_certified_lits _ _ _ _ enc.layout))
    obtain ⟨htab, k, s, first, ha⟩ := table_of_range hrange
    obtain ⟨k', s', first', hb, hcount⟩ := walk_bases_prim hv (by omega)
    obtain rfl := first.uniq first'
    have hab : v.2.1.val = a.val := hb.trans ha.symm
    obtain ⟨-, hbl⟩ := FinishExports.table_bounds htab
    have hc := BeamcProofs.EncodeVerify.Exports.rd32_some hcount
    have hr := BeamcProofs.EncodeVerify.Exports.rd32_some hrd
    have hr4' := BeamcProofs.EncodeVerify.Exports.rd32_some hrd4
    have hr8' := BeamcProofs.EncodeVerify.Exports.rd32_some hrd8
    have hn' := BeamcProofs.EncodeVerify.Exports.rd32_some hn
    have ed : (alloc.vec.Vec.deref out.rodata).val = out.rodata.val := by simp [alloc.vec.Vec.deref]
    have tl : t.val.length = b.val - a.val := by
      rw [ht, List.length_take, List.length_drop]
      omega
    rw [ed, hab] at hc
    rw [ed, hrow, hab] at hr
    rw [ed, hr4, hrow, hab] at hr4'
    rw [ed, hr8, hrow, hab] at hr8'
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
    rw [word, num]
    refine ⟨?_, ?_, ?_⟩
    · rw [← code_same hser hkey]; exact key'
    · intro sz idxs ip hpd_eq
      subst hpd_eq
      obtain ⟨hcode10, hmap⟩ := serialize_updateRecord_val hser
      have hr10 : rdLe32 out.rodata.val (a.val + (8 + 16 * id.val)) = some 10 := by
        rw [hcode10] at hr'; exact hr'
      have hoff_r : rdLe32 out.rodata.val (a.val + (8 + 16 * id.val + 4)) = some poff.val := by
        rw [show a.val + (8 + 16 * id.val + 4) = a.val + 8 + 16 * id.val + 4 by omega]; exact hr4'
      have hlen_r : rdLe32 out.rodata.val (a.val + (8 + 16 * id.val + 8)) = some plen.val := by
        rw [show a.val + (8 + 16 * id.val + 8) = a.val + 8 + 16 * id.val + 8 by omega]; exact hr8'
      obtain ⟨e4, e8, o4, l4, ve4, ve8, ho4, hl4, hfit4⟩ := hrow_bds id.val (by omega)
      have ho4' := BeamcProofs.EncodeVerify.Exports.rd32_some ho4
      have hl4' := BeamcProofs.EncodeVerify.Exports.rd32_some hl4
      rw [ht, ve4, rdLe32_slice (by omega)] at ho4'
      rw [ht, ve8, rdLe32_slice (by omega)] at hl4'
      have epoff : o4.val = poff.val := Option.some.inj (ho4'.symm.trans hoff_r)
      have eplen : l4.val = plen.val := Option.some.inj (hl4'.symm.trans hlen_r)
      have hfit : 8 + 16 * v.2.2.val + poff.val + plen.val ≤ b.val - a.val := by omega
      have hbase : blob.val = a.val + (8 + 16 * v.2.2.val + poff.val) := by omega
      have hlen_bs : bs.val.length = 12 + 4 * idxs.val.length := by
        have := congrArg List.length hmap
        simp only [List.length_map, List.length_append, u32le_len, u32le_flatMap_len] at this
        omega
      have hpl_eq : plen.val = 12 + 4 * idxs.val.length := hpl.trans hlen_bs
      have hsz : rdLe32 out.rodata.val (a.val + (8 + 16 * v.2.2.val + poff.val)) = some sz.val := by
        have := rdLe32_of_u32le (r := out.rodata.val) (bs := bs) (base := blob.val) (x := sz.val)
          (pref := []) (suf := u32le (if ip then 1 else 0) ++
            u32le (UScalar.cast .U32 (alloc.vec.Vec.len idxs)).val ++ idxs.val.flatMap (fun x => u32le x.val))
          (by have := sz.hBounds; scalar_tac)
          (by simpa [List.append_assoc] using hmap) hbytes
        simpa [hbase] using this
      have hcnt : rdLe32 out.rodata.val (a.val + (8 + 16 * v.2.2.val + poff.val + 8)) = some idxs.val.length := by
        have hcast_eq : (UScalar.cast .U32 (alloc.vec.Vec.len idxs)).val = idxs.val.length := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by have := idxs.property; scalar_tac)
        have := rdLe32_of_u32le (r := out.rodata.val) (bs := bs) (base := blob.val)
          (x := idxs.val.length)
          (pref := u32le sz.val ++ u32le (if ip then 1 else 0))
          (suf := idxs.val.flatMap (fun x => u32le x.val))
          (by have := idxs.property; scalar_tac)
          (by rw [hcast_eq] at hmap; simpa [List.append_assoc] using hmap) hbytes
        simpa [hbase, u32le_len, Nat.add_assoc] using this
      have hidxs : ∀ k, k < idxs.val.length →
          rdLe32 out.rodata.val (a.val + (8 + 16 * v.2.2.val + poff.val + 12 + 4 * k)) =
            (idxs.val.map UScalar.val)[k]? := by
        intro k hk
        obtain ⟨p1, s1, heq, hp1⟩ := u32le_flatMap_slice idxs.val k hk
        have := rdLe32_of_u32le (r := out.rodata.val) (bs := bs) (base := blob.val)
          (x := idxs.val[k].val)
          (pref := u32le sz.val ++ u32le (if ip then 1 else 0) ++
            u32le (UScalar.cast .U32 (alloc.vec.Vec.len idxs)).val ++ p1)
          (suf := s1)
          (by have := idxs.val[k].hBounds; scalar_tac)
          (by rw [heq] at hmap; simpa [List.append_assoc] using hmap) hbytes
        rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
        have hidx_eq : a.val + (8 + 16 * v.2.2.val + poff.val + 12 + 4 * k) =
            blob.val + (u32le sz.val ++ u32le (if ip then 1 else 0) ++
              u32le (UScalar.cast .U32 (alloc.vec.Vec.len idxs)).val ++ p1).length := by
          simp only [List.length_append, u32le_len, hp1, hbase]
          omega
        rwa [hidx_eq]
      show ((programPrimPayloads final)[id.val]?).join = some (sz.val, idxs.val.map UScalar.val)
      rw [programPrimPayloads_final hsym hlink htab hoff' hc hr10 hoff_r hlen_r hlen hlt hfit
        (by simp) hpl_eq hsz hcnt hidxs]
      rfl

    · intro u segs hpd_eq
      subst hpd_eq
      have hlt_all : ∀ s ∈ segs.val, s.bytes.val.length < 2 ^ 32 := by
        have hpad_len : ∀ (b b' : alloc.vec.Vec Std.U8) (sbs : Slice Std.U8),
            encode.put_bytes_padded b sbs = ok b' → b.val.length + sbs.val.length ≤ b'.val.length := by
          intro b b' sbs hp
          unfold encode.put_bytes_padded at hp
          simp only [lift, bind_ok] at hp
          obtain ⟨b1, hb1, hp⟩ := (bind_eq_ok _ _ _).mp hp
          obtain ⟨b2, hb2, hp⟩ := (bind_eq_ok _ _ _).mp hp
          have l1 := congrArg List.length (put_u32_val hb1)
          have l2 := congrArg List.length (put_bytes_padded_loop0_val hb2)
          have l3 := congrArg List.length (put_bytes_padded_loop1_val hp)
          simp only [List.length_map, List.length_append, u32le_len,
            show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero,
            List.length_replicate] at l1 l2 l3
          omega
        have hloop_len : ∀ (b b' : alloc.vec.Vec Std.U8) (i : Std.Usize),
            encode.serialize_prim_loop segs b i = ok b' →
            b.val.length ≤ b'.val.length ∧
              ∀ s ∈ segs.val.drop i.val, s.bytes.val.length ≤ b'.val.length := by
          intro b b' i hl
          unfold encode.serialize_prim_loop at hl
          exact BeamcProofs.Opt.Escape.loop_success _
            (fun st => b.val.length ≤ st.1.val.length ∧
              ∀ s ∈ segs.val.drop i.val, s ∈ segs.val.drop st.2.val ∨ s.bytes.val.length ≤ st.1.val.length)
            (fun r => b.val.length ≤ r.val.length ∧
              ∀ s ∈ segs.val.drop i.val, s.bytes.val.length ≤ r.val.length)
            (by
              rintro ⟨b0, j⟩ ⟨b1, j1⟩ ⟨hble, hall⟩ step
              dsimp only at step
              unfold encode.serialize_prim_loop.body at step
              dsimp only at step
              split at step
              · obtain ⟨seg, hseg, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨kc, -, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨o2, ho2, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨o3, ho3, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨o4, ho4, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨j2, hj2, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
                obtain ⟨hj_lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hseg
                have l1 := congrArg List.length (put_u32_val ho1)
                have l2 := congrArg List.length (put_u32_val ho2)
                have l3 := congrArg List.length (put_u32_val ho3)
                simp only [List.length_map, List.length_append, u32le_len] at l1 l2 l3
                have l4 := hpad_len o3 o4 (alloc.vec.Vec.deref segs.val[j.val].bytes) ho4
                simp only [alloc.vec.Vec.deref, Slice.from_val] at l4
                have hgrow : b0.val.length ≤ o4.val.length := by
                  have l1' : o1.val.length = b0.val.length + 4 := l1
                  have l2' : o2.val.length = o1.val.length + 4 := l2
                  have l3' : o3.val.length = o2.val.length + 4 := l3
                  omega
                refine ⟨Nat.le_trans hble hgrow, fun s hs => ?_⟩
                rcases hall s hs with hdrop | hle
                · rw [List.drop_eq_getElem_cons hj_lt] at hdrop
                  rcases List.mem_cons.mp hdrop with rfl | hrest
                  · right
                    have := l4
                    linarith [this]
                  · left; rw [BeamcProofs.Ssa.add1_ok _ _ hj2]; exact hrest
                · right; exact Nat.le_trans hle hgrow
              · cases Result.ok_injective step)
            (by
              rintro ⟨b0, j⟩ r ⟨hble, hall⟩ step
              dsimp only at step
              unfold encode.serialize_prim_loop.body at step
              dsimp only at step
              split at step
              · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
                obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
                cases Result.ok_injective step
              · rename_i hge
                obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
                have hge' : segs.val.length ≤ j.val := by
                  have hge'' : ¬ j.val < segs.val.length := by simpa [alloc.vec.Vec.len] using hge
                  omega
                refine ⟨hble, fun s hs => ?_⟩
                rcases hall s hs with hdrop | hle
                · rw [List.drop_eq_nil_of_le hge'] at hdrop; cases hdrop
                · exact hle)
            (b, i) b' ⟨Nat.le_refl _, fun s hs => Or.inl hs⟩ hl
        have hs := hser
        unfold encode.serialize_prim at hs
        obtain ⟨o1, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        simp only [lift, bind_ok] at hs
        obtain ⟨o2, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
        obtain ⟨o3, ho3, hs⟩ := (bind_eq_ok _ _ _).mp hs
        simp only [ssa.prim_opcode, bind_ok] at hs
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
        have hplen_lt : plen.val < 2 ^ 32 := by have := plen.hBounds; scalar_tac
        intro s hs
        have hle := (hloop_len o2 o3 0#usize ho3).2 s (by simpa using hs)
        exact lt_of_le_of_lt (by omega) hplen_lt
      have hsum_eq : ∀ ss : List BeamcCore.Opt.ssa.BsSegment,
          (ss.flatMap bsSegBytes).length =
            (ss.map (fun s => 16 + s.bytes.val.length + (4 - s.bytes.val.length % 4) % 4)).sum := by
        intro ss; induction ss with
        | nil => rfl
        | cons s tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, bsSegBytes_len, ih]
      have hsum_lt : (segs.val.map (fun s => 16 + s.bytes.val.length + (4 - s.bytes.val.length % 4) % 4)).sum + 8 <
          2 ^ 32 := by
        obtain ⟨_, hmap0⟩ := serialize_bsCreateBin_val hlt_all hser
        have hlen0 := congrArg List.length hmap0
        simp only [List.length_map, List.length_append, u32le_len] at hlen0
        rw [← hsum_eq]
        have := plen.hBounds
        scalar_tac
      refine ⟨hsum_lt, hlt_all, fun bsSegs hmapM => ?_⟩
      obtain ⟨hcode48, hmap⟩ := serialize_bsCreateBin_val hlt_all hser
      have hr48 : rdLe32 out.rodata.val (a.val + (8 + 16 * id.val)) = some 48 := by
        rw [hcode48] at hr'; exact hr'
      have hoff_r : rdLe32 out.rodata.val (a.val + (8 + 16 * id.val + 4)) = some poff.val := by
        rw [show a.val + (8 + 16 * id.val + 4) = a.val + 8 + 16 * id.val + 4 by omega]; exact hr4'
      have hlen_r : rdLe32 out.rodata.val (a.val + (8 + 16 * id.val + 8)) = some plen.val := by
        rw [show a.val + (8 + 16 * id.val + 8) = a.val + 8 + 16 * id.val + 8 by omega]; exact hr8'
      obtain ⟨e4, e8, o4, l4, ve4, ve8, ho4, hl4, hfit4⟩ := hrow_bds id.val (by omega)
      have ho4' := BeamcProofs.EncodeVerify.Exports.rd32_some ho4
      have hl4' := BeamcProofs.EncodeVerify.Exports.rd32_some hl4
      rw [ht, ve4, rdLe32_slice (by omega)] at ho4'
      rw [ht, ve8, rdLe32_slice (by omega)] at hl4'
      have epoff : o4.val = poff.val := Option.some.inj (ho4'.symm.trans hoff_r)
      have eplen : l4.val = plen.val := Option.some.inj (hl4'.symm.trans hlen_r)
      have hfit : 8 + 16 * v.2.2.val + poff.val + plen.val ≤ b.val - a.val := by omega
      have hbase : blob.val = a.val + (8 + 16 * v.2.2.val + poff.val) := by omega
      have hlen_bs : bs.val.length = 8 + (segs.val.flatMap bsSegBytes).length := by
        have := congrArg List.length hmap
        simp only [List.length_map, List.length_append, u32le_len] at this
        omega
      have hpl_eq : plen.val = 8 + (segs.val.flatMap bsSegBytes).length := hpl.trans hlen_bs
      have hsegs_ge16 : ∀ ss : List BeamcCore.Opt.ssa.BsSegment, ss.length * 16 ≤ (ss.flatMap bsSegBytes).length := by
        intro ss
        induction ss with
        | nil => simp
        | cons s tl ih =>
          have hs16 : 16 ≤ (bsSegBytes s).length := by
            simp only [bsSegBytes, List.length_append, u32le_len, List.length_map, List.length_replicate]; omega
          simp only [List.length_cons, List.flatMap_cons, List.length_append]
          omega
      have hsegs_lt : segs.val.length < 2 ^ 32 := by
        have := hsegs_ge16 segs.val
        have := plen.hBounds
        scalar_tac
      have hcast_eq : (UScalar.cast .U32 (alloc.vec.Vec.len segs)).val = segs.val.length := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt hsegs_lt
      rw [hcast_eq] at hmap
      have hcnt : rdLe32 out.rodata.val (a.val + (8 + 16 * v.2.2.val + poff.val + 4)) = some segs.val.length := by
        have := rdLe32_of_u32le (r := out.rodata.val) (bs := bs) (base := blob.val)
          (x := segs.val.length)
          (pref := u32le u.val)
          (suf := segs.val.flatMap bsSegBytes)
          hsegs_lt
          (by simpa [List.append_assoc] using hmap) hbytes
        simpa [hbase, u32le_len, Nat.add_assoc] using this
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
      show ((programPrimBsPayloads final)[id.val]?).join = some bsSegs
      unfold programPrimBsPayloads
      rw [dif_pos ex, ch]
      dsimp only
      set tf := (final.rodata.val.drop a.val).take (b.val - a.val)
      have h0 : rdv tf 0 = v.2.2.val := by unfold rdv; rw [rd 0 (by omega), Nat.add_zero, hc]; rfl
      have hc48 : rdv tf (8 + 16 * id.val) = 48 := by unfold rdv; rw [rd (8 + 16 * id.val) (by omega), hr48]; rfl
      have ho48 : rdv tf (8 + 16 * id.val + 4) = poff.val := by
        unfold rdv; rw [rd (8 + 16 * id.val + 4) (by omega), hoff_r]; rfl
      have hl48 : rdv tf (8 + 16 * id.val + 8) = plen.val := by
        unfold rdv; rw [rd (8 + 16 * id.val + 8) (by omega), hlen_r]; rfl
      have hcn48 : rdv tf (8 + 16 * v.2.2.val + poff.val + 4) = segs.val.length := by
        unfold rdv; rw [rd (8 + 16 * v.2.2.val + poff.val + 4) (by omega), hcnt]; rfl
      have hdec : ∀ (ss : List BeamcCore.Opt.ssa.BsSegment) (outSegs : List BeamcProofs.Spec.BinSegment)
          (pref suf : List Nat),
          bs.val.map UScalar.val = pref ++ ss.flatMap bsSegBytes ++ suf →
          (∀ s ∈ ss, s.bytes.val.length < 2 ^ 32) →
          ss.mapM BeamcProofs.Top.CutPrim.bsSegModel = some outSegs →
          BeamcProofs.Top.decodeBsSegments tf (8 + 16 * v.2.2.val + poff.val + pref.length)
            (8 + 16 * v.2.2.val + poff.val + pref.length + (ss.flatMap bsSegBytes).length) ss.length =
            some outSegs := by
        intro ss
        induction ss with
        | nil =>
          intro outSegs pref suf _ _ hm
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
          subst hm; rfl
        | cons seg rest ih =>
          intro outSegs pref suf hbm hlt_s hm
          simp only [List.mapM_cons, Option.bind_eq_bind] at hm
          cases hsm : BeamcProofs.Top.CutPrim.bsSegModel seg with
          | none => rw [hsm] at hm; simp at hm
          | some s0 =>
            rw [hsm] at hm
            cases hrm : rest.mapM BeamcProofs.Top.CutPrim.bsSegModel with
            | none => rw [hrm] at hm; simp at hm
            | some rs =>
              rw [hrm] at hm
              simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hm
              subst hm
              have hblen_lt : seg.bytes.val.length < 2 ^ 32 := hlt_s seg List.mem_cons_self
              have hseg_eq : bsSegBytes seg = u32le (bsKindCode seg.kind) ++ u32le seg.unit.val ++
                  u32le seg.flags.val ++ u32le seg.bytes.val.length ++
                  seg.bytes.val.map UScalar.val ++
                  List.replicate ((4 - seg.bytes.val.length % 4) % 4) 0 := by
                simp [bsSegBytes]
              have hbm_flat : bs.val.map UScalar.val =
                  pref ++ u32le (bsKindCode seg.kind) ++ u32le seg.unit.val ++ u32le seg.flags.val ++
                  u32le seg.bytes.val.length ++ seg.bytes.val.map UScalar.val ++
                  List.replicate ((4 - seg.bytes.val.length % 4) % 4) 0 ++
                  rest.flatMap bsSegBytes ++ suf := by
                rw [hbm, List.flatMap_cons, hseg_eq]
                simp only [List.append_assoc]
              have hlen_bs_tot : bs.val.length = (pref ++ (seg :: rest).flatMap bsSegBytes ++ suf).length := by
                have := congrArg List.length hbm
                simpa [List.length_map] using this
              have hseg_fit : 8 + 16 * v.2.2.val + poff.val + pref.length + (bsSegBytes seg).length ≤ b.val - a.val := by
                have hle_tot : pref.length + (bsSegBytes seg).length ≤ plen.val := by
                  rw [hpl, hlen_bs_tot]
                  simp only [List.length_append, List.flatMap_cons]
                  omega
                omega
              have hkc_lt : bsKindCode seg.kind < 2 ^ 32 := by cases seg.kind <;> simp [bsKindCode]
              have hk_rd : rdv tf (8 + 16 * v.2.2.val + poff.val + pref.length) = bsKindCode seg.kind := by
                have := rdLe32_of_u32le (r := out.rodata.val) (bs := bs) (base := blob.val)
                  (x := bsKindCode seg.kind) (pref := pref)
                  (suf := u32le seg.unit.val ++ u32le seg.flags.val ++ u32le seg.bytes.val.length ++
                    seg.bytes.val.map UScalar.val ++
                    List.replicate ((4 - seg.bytes.val.length % 4) % 4) 0 ++
                    rest.flatMap bsSegBytes ++ suf)
                  hkc_lt (by simpa [List.append_assoc] using hbm_flat) hbytes
                unfold rdv
                rw [rd _ (by rw [bsSegBytes_len] at hseg_fit; omega)]
                simpa [hbase, Nat.add_assoc] using congrArg (fun o => o.getD 0) this
              have hu_rd : rdv tf (8 + 16 * v.2.2.val + poff.val + pref.length + 4) = seg.unit.val := by
                have := rdLe32_of_u32le (r := out.rodata.val) (bs := bs) (base := blob.val)
                  (x := seg.unit.val) (pref := pref ++ u32le (bsKindCode seg.kind))
                  (suf := u32le seg.flags.val ++ u32le seg.bytes.val.length ++
                    seg.bytes.val.map UScalar.val ++
                    List.replicate ((4 - seg.bytes.val.length % 4) % 4) 0 ++
                    rest.flatMap bsSegBytes ++ suf)
                  (by have := seg.unit.hBounds; scalar_tac)
                  (by simpa [List.append_assoc] using hbm_flat) hbytes
                unfold rdv
                rw [rd _ (by rw [bsSegBytes_len] at hseg_fit; omega)]
                simpa [hbase, u32le_len, Nat.add_assoc] using congrArg (fun o => o.getD 0) this
              have hf_rd : rdv tf (8 + 16 * v.2.2.val + poff.val + pref.length + 8) = seg.flags.val := by
                have := rdLe32_of_u32le (r := out.rodata.val) (bs := bs) (base := blob.val)
                  (x := seg.flags.val)
                  (pref := pref ++ u32le (bsKindCode seg.kind) ++ u32le seg.unit.val)
                  (suf := u32le seg.bytes.val.length ++
                    seg.bytes.val.map UScalar.val ++
                    List.replicate ((4 - seg.bytes.val.length % 4) % 4) 0 ++
                    rest.flatMap bsSegBytes ++ suf)
                  (by have := seg.flags.hBounds; scalar_tac)
                  (by simpa [List.append_assoc] using hbm_flat) hbytes
                unfold rdv
                rw [rd _ (by rw [bsSegBytes_len] at hseg_fit; omega)]
                simpa [hbase, u32le_len, Nat.add_assoc] using congrArg (fun o => o.getD 0) this
              have hbl_rd : rdv tf (8 + 16 * v.2.2.val + poff.val + pref.length + 12) = seg.bytes.val.length := by
                have := rdLe32_of_u32le (r := out.rodata.val) (bs := bs) (base := blob.val)
                  (x := seg.bytes.val.length)
                  (pref := pref ++ u32le (bsKindCode seg.kind) ++ u32le seg.unit.val ++ u32le seg.flags.val)
                  (suf := seg.bytes.val.map UScalar.val ++
                    List.replicate ((4 - seg.bytes.val.length % 4) % 4) 0 ++
                    rest.flatMap bsSegBytes ++ suf)
                  hblen_lt
                  (by simpa [List.append_assoc] using hbm_flat) hbytes
                unfold rdv
                rw [rd _ (by rw [bsSegBytes_len] at hseg_fit; omega)]
                simpa [hbase, u32le_len, Nat.add_assoc] using congrArg (fun o => o.getD 0) this
              have htf_len : tf.length = b.val - a.val := by
                simp only [tf, List.length_take, List.length_drop]
                have hfl : out.rodata.val.length ≤ final.rodata.val.length := grow
                omega
              have hbytes_eq : ((tf.drop (8 + 16 * v.2.2.val + poff.val + pref.length + 16)).take
                  seg.bytes.val.length).map (fun b => UInt8.ofNat b.val) =
                  seg.bytes.val.map (fun b => UInt8.ofNat b.val) := by
                refine List.ext_getElem ?_ fun idx hi1 hi2 => ?_
                · rw [List.length_map, List.length_take, List.length_drop, List.length_map, htf_len]
                  rw [bsSegBytes_len] at hseg_fit; omega
                · have hidx_lt : idx < seg.bytes.val.length := by simpa [List.length_map] using hi2
                  rw [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_map]
                  have htf_idx : 8 + 16 * v.2.2.val + poff.val + pref.length + 16 + idx < tf.length := by
                    rw [htf_len]; rw [bsSegBytes_len] at hseg_fit; omega
                  have htf_at : tf[8 + 16 * v.2.2.val + poff.val + pref.length + 16 + idx]? =
                      out.rodata.val[a.val + (8 + 16 * v.2.2.val + poff.val + pref.length + 16 + idx)]? := by
                    rw [List.getElem?_take_of_lt (by rw [bsSegBytes_len] at hseg_fit; omega),
                      List.getElem?_drop]
                    exact keep _ (by omega) (.inr (by omega))
                  have hbs_idx : pref.length + 16 + idx < bs.val.length := by
                    rw [hlen_bs_tot]
                    simp only [List.length_append, List.flatMap_cons, bsSegBytes_len]
                    omega
                  have hr_at := hbytes (pref.length + 16 + idx) hbs_idx
                  rw [show blob.val + (pref.length + 16 + idx) =
                      a.val + (8 + 16 * v.2.2.val + poff.val + pref.length + 16 + idx) by omega] at hr_at
                  have hplen_pre : (pref ++ u32le (bsKindCode seg.kind) ++ u32le seg.unit.val ++
                      u32le seg.flags.val ++ u32le seg.bytes.val.length).length = pref.length + 16 := by
                    simp only [List.length_append, u32le_len]
                  have hbm_split : bs.val.map UScalar.val =
                      (pref ++ u32le (bsKindCode seg.kind) ++ u32le seg.unit.val ++
                        u32le seg.flags.val ++ u32le seg.bytes.val.length) ++
                      seg.bytes.val.map UScalar.val ++
                      (List.replicate ((4 - seg.bytes.val.length % 4) % 4) 0 ++
                        rest.flatMap bsSegBytes ++ suf) := by
                    simpa only [List.append_assoc] using hbm_flat
                  have hb_val : bs.val[pref.length + 16 + idx].val = seg.bytes.val[idx].val := by
                    have h1 := congrArg (fun l => l[pref.length + 16 + idx]?) hbm_split
                    rw [List.getElem?_map, List.getElem?_eq_getElem hbs_idx, Option.map_some] at h1
                    rw [List.append_assoc, List.getElem?_append_right (by rw [hplen_pre]; omega),
                      hplen_pre, show pref.length + 16 + idx - (pref.length + 16) = idx by omega,
                      List.getElem?_append_left (by simp [hidx_lt]),
                      List.getElem?_map, List.getElem?_eq_getElem hidx_lt, Option.map_some] at h1
                    exact Option.some.inj h1
                  have hget : tf[8 + 16 * v.2.2.val + poff.val + pref.length + 16 + idx]'htf_idx =
                      bs.val[pref.length + 16 + idx]'hbs_idx := by
                    have h1 := List.getElem?_eq_getElem htf_idx
                    have h2 := List.getElem?_eq_getElem hbs_idx
                    exact Option.some.inj (h1.symm.trans (htf_at.trans (hr_at.trans h2)))
                  rw [hget, hb_val]
              have hnext_eq : 8 + 16 * v.2.2.val + poff.val + pref.length + 16 + seg.bytes.val.length +
                  (4 - seg.bytes.val.length % 4) % 4 =
                  8 + 16 * v.2.2.val + poff.val + (pref ++ bsSegBytes seg).length := by
                simp only [List.length_append, bsSegBytes_len]; omega
              have hih := ih rs (pref ++ bsSegBytes seg) suf
                (by rw [hbm, List.flatMap_cons]; simp only [List.append_assoc])
                (fun s hs => hlt_s s (List.mem_cons_of_mem _ hs)) hrm
              have hstop_eq : 8 + 16 * v.2.2.val + poff.val + pref.length +
                  ((seg :: rest).flatMap bsSegBytes).length =
                  8 + 16 * v.2.2.val + poff.val + (pref ++ bsSegBytes seg).length +
                  (rest.flatMap bsSegBytes).length := by
                simp only [List.length_append, List.flatMap_cons]; omega
              unfold BeamcProofs.Top.decodeBsSegments
              rw [List.length_cons]
              dsimp only
              rw [if_pos (by simp only [List.flatMap_cons, List.length_append, bsSegBytes_len]; omega),
                hk_rd, hu_rd, hf_rd, hbl_rd, hnext_eq,
                if_pos (by rw [hstop_eq]; omega), hbytes_eq,
                bsSegmentOfCode_eq_bsSegModel seg, hsm, hstop_eq, hih]
      unfold primBsPayloadsOf
      rw [h0, List.getElem?_map, List.getElem?_range hlt, Option.map_some]
      simp only [Option.join]
      unfold primBsPayloadAt
      dsimp only
      rw [hc48, show (48 == 48) = true from rfl, if_pos rfl, ho48, hl48, h0,
        if_pos (by omega : 8 ≤ plen.val), hcn48]
      have hdec0 := hdec segs.val bsSegs (u32le u.val ++ u32le segs.val.length) []
        (by simpa [List.append_nil, List.append_assoc] using hmap) hlt_all hmapM
      simpa [u32le_len, hpl_eq, List.length_append, Nat.add_assoc] using hdec0

  · intro g mf hmf j d l hop cls hpd
    have hl := certified_layout_same _ _ _ _ enc.layout
    obtain ⟨v, hv⟩ := layout_bases hl
    obtain ⟨s0, id, row, want, po, bs, row4, row8, po1, pl, blob, hs0, hid, hlt,
      hrow, hroff, hrlen, hrd, hpoff, hplen, hpl_eq, hblob, hbytes, hpo, hser⟩ :=
      BeamcProofs.Sim.VerifyPrimRowX86.layout_prim_row enc.target hl (EncInX86.narrowWit_of_certified enc.layout)
        (BeamcProofs.EncodeVerify.Certified.verify_certified_opKinds _ _ _ _ enc.layout).2.1 hv hmf hop
    obtain rfl : po = .Raise cls := Option.some.inj (hpo.symm.trans hpd)
    have hwant : want.val = 23 := code_verify hser
    unfold encode.serialize_prim encode.put_u64 at hser
    obtain ⟨bs', hput, hser_eq⟩ := (bind_eq_ok _ _ _).mp hser
    obtain ⟨_, -, hser_eq⟩ := (bind_eq_ok _ _ _).mp hser_eq
    obtain ⟨-, hbs_eq⟩ := Prod.mk.inj (Result.ok_injective hser_eq)
    subst hbs_eq
    obtain ⟨bslen, -, hpb⟩ := put_u64_loop_bytes_verify cls 8 (alloc.vec.Vec.new Std.U8) 0#i32 bs'
      (by decide) (by decide) rfl hput
    rw [show (alloc.vec.Vec.new Std.U8).val.length = 0 from rfl] at bslen hpb
    simp only [Nat.zero_add] at bslen hpb
    -- the literal check's table is the walk's
    obtain ⟨a, b, t, n, hrange, ht, hn, hrows, hdr, _hrow_bds⟩ :=
      check_prims_ok (check_prims_of_check (BeamcProofs.EncodeVerify.Rows.verify_certified_lits _ _ _ _ enc.layout))
    obtain ⟨htab, k, s, first, ha⟩ := table_of_range hrange
    obtain ⟨k', s', first', hb, hcount⟩ := walk_bases_prim hv (by omega)
    obtain rfl := first.uniq first'
    have hab : v.2.1.val = a.val := hb.trans ha.symm
    obtain ⟨-, hbl⟩ := FinishExports.table_bounds htab
    have hc := BeamcProofs.EncodeVerify.Exports.rd32_some hcount
    have hr := BeamcProofs.EncodeVerify.Exports.rd32_some hrd
    have hpo_r := BeamcProofs.EncodeVerify.Exports.rd32_some hpoff
    have hpl_r := BeamcProofs.EncodeVerify.Exports.rd32_some hplen
    have hn' := BeamcProofs.EncodeVerify.Exports.rd32_some hn
    have ed : (alloc.vec.Vec.deref out.rodata).val = out.rodata.val := by simp [alloc.vec.Vec.deref]
    have tl : t.val.length = b.val - a.val := by
      rw [ht, List.length_take, List.length_drop]
      omega
    rw [ed, hab] at hc
    rw [ed, hrow, hab] at hr
    rw [ed, hroff, hrow, hab] at hpo_r
    rw [ed, hrlen, hrow, hab] at hpl_r
    have h4 : 0 + 4 ≤ b.val - a.val := by omega
    have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
    rw [ht, z0, rdLe32_slice h4, Nat.add_zero] at hn'
    have hnv : n.val = v.2.2.val := Option.some.inj (hn'.symm.trans hc)
    obtain ⟨hsym, off, tail, lf, ho, hlink⟩ := enc.link
    rw [LitSnap.export_offset_final] at ho
    have hoff := LitSnap.export_header_spec hdr ho
    have cast : (UScalar.cast .U32 a : Std.U32).val ≤ a.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_le _ _
    have hoff' : off.val + 8 ≤ a.val := by omega
    have hlen : 8 + 16 * v.2.2.val ≤ b.val - a.val := by omega
    have hr' : rdLe32 out.rodata.val (a.val + (8 + 16 * id.val)) = some 23 := by
      rw [← Nat.add_assoc, ← hwant]; exact hr
    have hpo' : rdLe32 out.rodata.val (a.val + (8 + 16 * id.val + 4)) = some po1.val := by
      rw [show a.val + (8 + 16 * id.val + 4) = a.val + 8 + 16 * id.val + 4 by omega]; exact hpo_r
    have hpl' : rdLe32 out.rodata.val (a.val + (8 + 16 * id.val + 8)) = some 8 := by
      have hpl8 : pl.val = 8 := hpl_eq.trans bslen
      rw [show a.val + (8 + 16 * id.val + 8) = a.val + 8 + 16 * id.val + 8 by omega, hpl_r, hpl8]
    have hfit' : 8 + 16 * v.2.2.val + po1.val + 8 ≤ b.val - a.val := by
      obtain ⟨a2, b2, t2, n2, hrange2, ht2, hn2, hrows2, hrowfits⟩ :=
        check_prims_row_fits (check_prims_of_check (BeamcProofs.EncodeVerify.Rows.verify_certified_lits _ _ _ _ enc.layout))
      have heq_ab : (a, b) = (a2, b2) := Option.some.inj (Result.ok_injective (hrange.symm.trans hrange2))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_ab
      have hnt2 := BeamcProofs.EncodeVerify.Exports.rd32_some hn2
      rw [ht2, z0, rdLe32_slice h4, Nat.add_zero] at hnt2
      have hnv2 : n2.val = v.2.2.val := Option.some.inj (hnt2.symm.trans hc)
      obtain ⟨j1, j2, o4, l2, hj1, hj2, ho4, hl2, hf2⟩ := hrowfits id.val (by omega)
      have hro4 := BeamcProofs.EncodeVerify.Exports.rd32_some ho4
      have hrl2 := BeamcProofs.EncodeVerify.Exports.rd32_some hl2
      have tl2 : t2.val.length = b.val - a.val := by rw [ht2, List.length_take, List.length_drop]; omega
      rw [ht2, rdLe32_slice (by omega)] at hro4
      rw [ht2, rdLe32_slice (by omega)] at hrl2
      have eo4 : o4.val = po1.val := Option.some.inj (by rw [← hro4, hj1, ← hpo'])
      have el2 : l2.val = 8 := Option.some.inj (by rw [← hrl2, hj2, ← hpl'])
      omega
    have key' := programPrimRaiseClasses_final hsym hlink htab hoff' hc hlen hlt hr' hpo' hpl' hfit'
    have hbv : ∀ j, j < 8 → (out.rodata.val[a.val + (8 + 16 * v.2.2.val + po1.val) + j]?).map UScalar.bv =
        some (((cls.bv >>> (8 * j)) &&& 255#64).setWidth 8) := by
      intro j hj
      have hb1 := hbytes j (by omega)
      have hidx : blob.val + j = a.val + (8 + 16 * v.2.2.val + po1.val) + j := by
        rw [hblob, hab]; omega
      rw [← hidx, hb1]
      have hpj := hpb j hj
      rw [show (0#i32 : Std.I32).val.toNat = 0 from rfl, Nat.zero_add] at hpj
      exact hpj
    have hword_eq : rdv64 out.rodata.val (a.val + (8 + 16 * v.2.2.val + po1.val)) = cls.bv :=
      rdv64_of_bytes hbv
    rw [hword_eq] at key'
    have word : ((instX86 st (Image.ofProgram final) out w steps bootRet literals bifOfKey addrOf).prog.consts
        g).prims l = id.bv.setWidth 64 := by
      show (((w.prims.ids.val[((w.prims.starts.val[g]?).map (·.val)).getD 0 + l.val]?).map
        (·.bv.setWidth 64)).getD 0) = _
      simp only [hs0, Option.map_some, Option.getD_some, hid]
    have num : (id.bv.setWidth 64).toNat = id.val := by
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := id.hBounds; scalar_tac)
    show ((programPrimRaiseClasses final)[((instX86 st (Image.ofProgram final) out w steps bootRet literals
      bifOfKey addrOf).prog.consts g).prims l |>.toNat]?).join = some cls.bv
    rw [word, num, key']
    rfl


end BeamcProofs.Top.PrimOfImage
