/-
The primitive table row a `PrimDesc` site reads (x86-64, PRIM-OF-IMAGE): when `verify_encoded_layout`
accepts, the site's id is inside the table `walk_bases` found, and the row's code there is
`serialize_prim`'s of the function's descriptor.

The walk that checks the site holds the table's place `walk_bases` read, since no walk function
writes it (`wfix`, `VerifyCodeKeep`).
-/
import BeamcProofs.Sim.MachToIsa.VerifyNoRelocX86
import BeamcProofs.Sim.MachToIsa.VerifyLocalPrimX86
import BeamcProofs.EncodeVerifyLits

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyPrimRowX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val)
open BeamcProofs.Sim.VerifyCursorX86 BeamcProofs.Sim.VerifyCodeKeep BeamcProofs.Sim.VerifyLocalX86
open BeamcProofs.Sim.VerifyEnvField (cb_loop3_false)

/-! ## `check_bytes` checks each field on a walk with the table's place -/

set_option maxHeartbeats 800000 in
/-- `check_bytes`' field loop accepting checked every field from `k` on, each on a walk with the
incoming walk's `wfix`. -/
theorem loop3_fields_fix (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize) («at» : Std.U32)
    (fields : alloc.vec.Vec encode.verify.Field) :
    ∀ m (w : encode.verify.Walk) (s : Str) (s1 : String) (k : Std.Usize)
      {w' : encode.verify.Walk} {s' : Str} {s1' : String}, fields.val.length - k.val = m →
      encode.verify.check_bytes_loop3 prog out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w fi «at» fields true s s1 k =
        ok (w', true, s', s1') →
      ∀ j f, k.val ≤ j → fields.val[j]? = some f →
        ∃ w0 w1, encode.verify.check_field prog out prims w0 fi «at» f = ok (.Ok (), w1) ∧ wfix w0 = wfix w := by
  intro m
  induction m with
  | zero =>
    intro w s s1 k w' s' s1' hm h j f hj hf
    have := (List.getElem?_eq_some_iff.mp hf).1
    omega
  | succ m ih =>
    intro w s s1 k w' s' s1' hm h j f hj hf
    have hlt : k < alloc.vec.Vec.len fields := by
      show k.val < fields.val.length; omega
    have hmax := usize_max_ge
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.check_bytes_loop3 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.check_bytes_loop3.body, hlt, ite_true] at hb
    obtain ⟨f0, hf0, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨r, w1⟩, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      have hstp : ok stp = ok (cont (w1, false, e.stage, e.message, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      exact absurd (cb_loop3_false prog out prims _ fi «at» fields _ _ _ (by
        unfold encode.verify.check_bytes_loop3; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (w1, true, s, s1, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      have hfix : wfix w1 = wfix w := kx_check_field hr
      rcases Nat.lt_or_ge k.val j with hkj | hkj
      · obtain ⟨w0, w2, hc, hw⟩ := ih w1 s s1 k1 (by simp at vk1; omega) (by
          unfold encode.verify.check_bytes_loop3; exact h) j f (by simp at vk1; omega) hf
        exact ⟨w0, w2, hc, hw.trans hfix⟩
      · have : j = k.val := by omega
        subst this
        obtain ⟨hl, rfl⟩ := vidx_ok _ _ _ hf0
        rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hf
        subst hf
        cases u
        exact ⟨w, w1, hr, rfl⟩

set_option maxHeartbeats 800000 in
/-- **`check_bytes` checked every field on a walk with its own `wfix`.** -/
theorem check_bytes_fields_fix {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32} (hf : ex.fields.val ≠ [])
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    ∀ f ∈ ex.fields.val, ∃ w0 w1,
      encode.verify.check_field prog out prims w0 fi pc f = ok (.Ok (), w1) ∧ wfix w0 = wfix w := by
  intro f hfm
  unfold encode.verify.check_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  have hfe : alloc.vec.Vec.is_empty ex.fields = ok false := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hf]
  simp only [hfe, bind_ok, Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨w1, ok1⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
  have hfix : wfix w1 = wfix w := kx_check_bytes_loop2 hl2
  change (if ok1 = true then _ else _) = _ at h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w2, run, s, s1⟩, hl3, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if run = true then _ else _) = _ at h
  split at h
  swap
  · simp at h
  rename_i hrun
  subst hrun
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  obtain ⟨w0, w3, hc, hw⟩ := loop3_fields_fix prog out prims fi pc ex.fields _ _ _ _ 0#usize rfl hl3 j _
    (Nat.zero_le _) (List.getElem?_eq_getElem hj)
  exact ⟨w0, w3, hc, hw.trans hfix⟩

/-! ## `check_prim` reads the row -/

/-- `check_prim_loop` returning `true` when started with `true` matched every byte from `k` on. -/
private theorem check_prim_loop_eq (rodata want : alloc.vec.Vec Std.U8) (blob : Std.Usize)
    (k : Std.Usize)
    (h : encode.verify.check_prim_loop rodata want blob true k = ok true) :
    ∀ j, k.val ≤ j → j < want.val.length → rodata.val[blob.val + j]? = want.val[j]? := by
  unfold encode.verify.check_prim_loop at h
  have inv := BeamcProofs.Opt.Escape.loop_success _
    (fun s => k.val ≤ s.2.val ∧ (s.1 = true → ∀ j, k.val ≤ j → j < s.2.val → rodata.val[blob.val + j]? = want.val[j]?))
    (fun r => r = true → ∀ j, k.val ≤ j → j < want.val.length → rodata.val[blob.val + j]? = want.val[j]?)
    ?_ ?_ (true, k) true ⟨le_rfl, fun _ j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩ h
  · exact inv rfl
  · rintro ⟨same, i⟩ ⟨same', i'⟩ ⟨hki, hinv⟩ step
    dsimp only at step
    unfold encode.verify.check_prim_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b2, hb2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b3, hb3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨same1, hs1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have vk1 := uadd_val hk1
      have vk1' : k1.val = i.val + 1 := by simpa using vk1
      dsimp only at hki hinv ⊢
      refine ⟨by omega, fun hst j hj1 hj2 => ?_⟩
      have hsame_t : same = true ∧ b2 = b3 := by
        split at hs1
        · cases Result.ok_injective hs1; simp at hst
        · rename_i hne
          have : b2 = b3 := UScalar.eq_of_val_eq (by simpa using hne)
          exact ⟨(Result.ok_injective hs1).trans hst, this⟩
      rcases Nat.lt_or_ge j i.val with hji | hji
      · exact hinv hsame_t.1 j hj1 hji
      · have : j = i.val := by omega
        subst this
        obtain ⟨hl2, rfl⟩ := vidx_ok _ _ _ hb2
        obtain ⟨hl3, rfl⟩ := vidx_ok _ _ _ hb3
        have vi1 := uadd_val hi1
        rw [List.getElem?_eq_getElem (by rw [← vi1]; exact hl2), List.getElem?_eq_getElem hl3, Option.some.injEq]
        simpa [vi1] using hsame_t.2
    · cases Result.ok_injective step
  · rintro ⟨same, i⟩ r ⟨_, hinv⟩ step
    dsimp only at step
    unfold encode.verify.check_prim_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      intro hst j hj1 hj2
      have hge' : want.val.length ≤ i.val := by
        change ¬ i.val < (alloc.vec.Vec.len want).val at hge
        simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hge
        exact Nat.le_of_not_lt hge
      exact hinv hst j hj1 (Nat.lt_of_lt_of_le hj2 hge')

/-- **An accepted `check_prim`**: the id is below the row count, and the row's first word is the code
`serialize_prim` gives the function's descriptor, with its payload offset, length, and matching bytes. -/
theorem check_prim_row {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {f : mach.PhysMachFunction} {l id : Std.U32} (hf : prog.functions.val[fi.val]? = some f)
    (h : encode.verify.check_prim prog out prims w fi l id = ok (.Ok (), w')) :
    id.val < w.prim_rows.val ∧ ∃ (row : Std.Usize) (want : Std.U32) (po : BeamcCore.Opt.ssa.PrimOp)
      (bs : alloc.vec.Vec Std.U8) (row4 row8 : Std.Usize) (poff plen : Std.U32) (blob : Std.Usize),
      row.val = w.prim_base.val + 8 + 16 * id.val ∧
      row4.val = row.val + 4 ∧ row8.val = row.val + 8 ∧
      encode.verify.rd32 (alloc.vec.Vec.deref out.rodata) row = ok (some want) ∧
      encode.verify.rd32 (alloc.vec.Vec.deref out.rodata) row4 = ok (some poff) ∧
      encode.verify.rd32 (alloc.vec.Vec.deref out.rodata) row8 = ok (some plen) ∧
      plen.val = bs.val.length ∧
      blob.val = w.prim_base.val + 8 + 16 * w.prim_rows.val + poff.val ∧
      (∀ j, j < bs.val.length → out.rodata.val[blob.val + j]? = bs.val[j]?) ∧
      f.prims.val[l.val]? = some po ∧ encode.serialize_prim po (alloc.vec.Vec.new Std.U8) = ok (want, bs) := by
  have hcl : ∀ x : Std.U32, (UScalar.cast .Usize x).val = x.val := fun x => BeamcProofs.Ssa.cast_usize _
  unfold encode.verify.check_prim at h
  simp only [lift, bind_ok] at h
  obtain ⟨f', hf', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hf'
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hf
  subst hf
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | some want0 =>
  simp only at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hlt
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨row, hrow, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨opcode, hop, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨poff, hpoff, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨plen, hplen, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨po, hpo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨want, bs⟩, hser, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hl, epo⟩ := vidx_ok _ _ _ hpo
  cases opcode with
  | none => obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | some o1 =>
  cases poff with
  | none => obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | some po1 =>
  cases plen with
  | none => obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | some pl =>
  simp only at h
  obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i10, hi10, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  rename_i hne
  have hw : o1 = want := UScalar.eq_of_val_eq (by simpa using hne)
  subst hw
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    exact absurd (Prod.mk.inj (Result.ok_injective h)).1 (by rintro ⟨⟩)
  obtain ⟨blob, hblob, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i15, hi15, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    exact absurd (Prod.mk.inj (Result.ok_injective h)).1 (by rintro ⟨⟩)
  rename_i hpl_eq
  obtain ⟨i15_1, hi15_1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    exact absurd (Prod.mk.inj (Result.ok_injective h)).1 (by rintro ⟨⟩)
  obtain ⟨same, hsame, h⟩ := (bind_eq_ok _ _ _).mp h
  have hsame_t : same = true := by
    cases same with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rw [hsame_t] at hsame
  have v2 := uadd_val hi2
  have v4 := BeamcProofs.EncodeVerify.Lits.umul_val hi4
  have vr := uadd_val hrow
  have v5 := uadd_val hi5
  have v6 := uadd_val hi6
  have v9 := BeamcProofs.EncodeVerify.Lits.umul_val hi9
  have vb := uadd_val hblob
  have v15 := uadd_val hi15
  rw [hcl] at v4 v9 v15
  have hlt' : ¬ (id.val ≥ w.prim_rows.val) := hlt
  have hpl_val : pl.val = bs.val.length := by
    have : (UScalar.cast .Usize pl).val = (alloc.vec.Vec.len bs).val := by simpa using hpl_eq
    simpa [hcl, alloc.vec.Vec.len] using this
  have hbytes : ∀ j, j < bs.val.length → out.rodata.val[i15.val + j]? = bs.val[j]? :=
    fun j hj => check_prim_loop_eq out.rodata bs i15 0#usize hsame j (Nat.zero_le _) hj
  refine ⟨by omega, row, o1, _, bs, i5, i6, po1, pl, i15, ?_, v5, v6, hop, hpoff, hplen, hpl_val, ?_, hbytes, ?_, hser⟩
  · rw [vr, v2, v4]; rfl
  · rw [v15, vb, v2, v9]; rfl
  · rw [← hcl l, epo]; exact List.getElem?_eq_getElem hl

/-! ## The site of a `PrimDesc` op -/

set_option maxHeartbeats 1600000 in
/-- **The row of a `PrimDesc` op's descriptor** (x86-64, narrow build): when `verify_encoded_layout`
accepts, for op `k` of function `i`, a `PrimDesc` of the function's descriptor `l`, the witness
table's id of `l` is a row of the table `walk_bases` found, whose code there is `serialize_prim`'s of
the descriptor. -/
theorem layout_prim_row {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (d : Std.U8) (l : Std.U32),
      prog.functions.val[i]? = some f → wit.steps.val[i]? = some v → v.val[j]? = some st →
      f.ops.val[st.first.val]? = some (.PrimDesc d l) → st.kind = encode.verify.STEP_PRIM)
    {b : Std.U32 × Std.Usize × Std.U32} (hb : encode.verify.walk_bases out = ok (.Ok b))
    {i : Nat} {f : mach.PhysMachFunction} (hf : prog.functions.val[i]? = some f)
    {k : Nat} {d : Std.U8} {l : Std.U32} (hop : f.ops.val[k]? = some (.PrimDesc d l)) :
    ∃ (s0 : Std.Usize) (id : Std.U32) (row : Std.Usize) (want : Std.U32) (po : BeamcCore.Opt.ssa.PrimOp)
      (bs : alloc.vec.Vec Std.U8) (row4 row8 : Std.Usize) (poff plen : Std.U32) (blob : Std.Usize),
      wit.prims.starts.val[i]? = some s0 ∧ wit.prims.ids.val[s0.val + l.val]? = some id ∧
      id.val < b.2.2.val ∧ row.val = b.2.1.val + 8 + 16 * id.val ∧
      row4.val = row.val + 4 ∧ row8.val = row.val + 8 ∧
      encode.verify.rd32 (alloc.vec.Vec.deref out.rodata) row = ok (some want) ∧
      encode.verify.rd32 (alloc.vec.Vec.deref out.rodata) row4 = ok (some poff) ∧
      encode.verify.rd32 (alloc.vec.Vec.deref out.rodata) row8 = ok (some plen) ∧
      plen.val = bs.val.length ∧
      blob.val = b.2.1.val + 8 + 16 * b.2.2.val + poff.val ∧
      (∀ j, j < bs.val.length → out.rodata.val[blob.val + j]? = bs.val[j]?) ∧
      f.prims.val[l.val]? = some po ∧ encode.serialize_prim po (alloc.vec.Vec.new Std.U8) = ok (want, bs) := by
  have hi : i < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have h0 := h
  unfold encode.verify.verify_encoded_layout at h0
  obtain ⟨all, _, ⟨val, chunks, t0, hwc, -, -, -⟩, hall⟩ :=
    VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl
      (by simp [alloc.vec.Vec.with_capacity]) h0
  have hlen : all.val.length = prog.functions.val.length := by
    simpa [alloc.vec.Vec.deref] using walk_chunk_pre_len hwc
  have hprep : ∀ (j : Std.Usize), j.val < prog.functions.val.length → ∃ pf,
      all.val[j.val]? = some pf ∧
      encode.verify.prepare_function prog wit out.target j = ok (.Ok pf) :=
    fun j hj => hall j (by simp) hj
  obtain ⟨Ws, Cs, hruns, -, hW0, hchain, -, -⟩ :=
    verify_encoded_layout_chunk ht h hw.out_none hlen hprep hwc
  have hr := hruns fi hi
  obtain ⟨f', v, pf, cf, O, lb, hf', hv', hpf', -, hs, hC0, -, -⟩ := hruns fi hi
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hv : wit.steps.val[fi.val]? = some v := by simpa [alloc.vec.Vec.deref] using hv'
  have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.count.val = 1 := by
    intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
  obtain ⟨-, hfirst, hvl⟩ := hr.first_eq hv' hcnt
  have hk : k < v.val.length := by
    rw [hvl f hf]; exact (List.getElem?_eq_some_iff.mp hop).1
  have hst : v.val[k]? = some v.val[k] := List.getElem?_eq_getElem hk
  have hop' : f.ops.val[(v.val[k]).first.val]? = some (.PrimDesc d l) := by
    rw [hfirst k _ hst]; exact hop
  have hpr : encode.verify.prepare_function prog wit BeamcCore.Opt.Target.LinuxX86_64 fi = ok (.Ok pf) := by
    obtain ⟨pf1, h1, h2⟩ := hprep fi hi
    have h1' : (alloc.vec.Vec.deref all).val[fi.val]? = some pf1 := by
      simpa [alloc.vec.Vec.deref] using h1
    rw [h1', Option.some.injEq] at hpf'
    rw [← hpf', ← ht]
    exact h2
  -- the step's expectation has the one `Prim` field
  obtain ⟨o, s1, r1, s1', r1', ho, hstep⟩ := prep_step hf hpr hv hst
  have hout := hw.out_none _ v k _ hv hst
  obtain ⟨ex, sites1, rfl, hex⟩ := VerifyEnvKind0.prepare_step_env hop' trivial
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hstep
  obtain ⟨p, -, hfs, -, -⟩ := VerifyEnvPrim.expect_x86_prim (hkind _ f v k _ d l hf hv hst hop')
    (hw.count_one _ v k _ hv hst) hop' hex
  -- the step ran on the walk `Ws i k`, whose table's place is `walk_bases`'
  have hsk : (alloc.vec.Vec.deref v).val[k]? = some v.val[k] := by
    simp [alloc.vec.Vec.deref]
  have hek : (alloc.vec.Vec.deref pf.x86).val[k]? = some (some ex) := by
    simpa [alloc.vec.Vec.deref] using ho
  have hstub : (Cs fi.val k).in_call_stub = false := by
    have hst0' : (Cs fi.val 0).in_call_stub = false := by rw [hC0]
    exact (hs.stub_at hst0' (Nat.zero_le _) (by simp [alloc.vec.Vec.deref]; omega)).1
  obtain ⟨len, w2, hsl, -, -⟩ :=
    x86_step_straight_walk hf hout hstub (hs.hseq k _ _ (Nat.zero_le _) hsk hek)
  obtain ⟨w0, ⟨-, hw0⟩, hcb⟩ := straight_len_bytes hsl
  have hbase : wfix (Ws fi.val k) = (b.1, b.2.2, b.2.1) := by
    have e1 := RunX86.xr hr hv' (Nat.zero_le k) hk.le
    have e2 := chain_xr hruns hchain (prog.functions.val.length - 1 - fi.val) fi.val (by omega)
    have e3 := chain_xr hruns hchain (prog.functions.val.length - 1) 0 (by omega)
    rw [show fi.val + (prog.functions.val.length - 1 - fi.val) = prog.functions.val.length - 1 by omega] at e2
    rw [show 0 + (prog.functions.val.length - 1) = prog.functions.val.length - 1 by omega] at e3
    exact e1.trans (e2.symm.trans (e3.trans ((hW0 (by omega)).2 b hb)))
  obtain ⟨w3, w4, hcf, hw3⟩ := check_bytes_fields_fix (by rw [hfs]; simp) hcb (.Prim p l) (by rw [hfs]; simp)
  obtain ⟨id, w5, -, -, hcp⟩ := VerifyEnvPrim.check_field_prim hcf
  have hfix := (hw3.trans hw0).trans hbase
  simp only [wfix, Prod.mk.injEq] at hfix
  obtain ⟨-, erows, ebase⟩ := hfix
  obtain ⟨s0, hs0, hid⟩ := BeamcProofs.EncodeVerify.PrimId.check_prim_id hcp
  obtain ⟨hlt, row, want, po, bs, row4, row8, poff, plen, blob, hrow, hr4, hr8, hrd, hrd4, hrd8, hpl, hblob, hbytes, hpo, hser⟩ :=
    check_prim_row hf hcp
  exact ⟨s0, id, row, want, po, bs, row4, row8, poff, plen, blob, hs0, hid,
    by rw [← erows]; exact hlt, by rw [← ebase]; exact hrow, hr4, hr8, hrd, hrd4, hrd8, hpl,
    by rw [← ebase, ← erows]; exact hblob, hbytes, hpo, hser⟩

end BeamcProofs.Sim.VerifyPrimRowX86
