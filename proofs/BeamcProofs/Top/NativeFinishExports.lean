import BeamcProofs.Top.NativeExportsX86Cert
import BeamcProofs.Top.NativeFinish
import BeamcProofs.Top.ReflectionAttach

/-!
# The export table reads the same after `finish_checked` (owner Front B, for K2)

`finish_checked` returns the validated encoding `out` with the validator's walk fields written in
and the module reflection table linked behind the export table (`link_reflection`: it rewrites
only the export header's format word `[off + 4, off + 8)` and appends after the old `.rodata`).
`Image.ofProgram` reads the export table from the `beamc_export_table` symbol's range (the
symbols are unchanged, `.rodata` only grows) through `exportRows`, which reads the count word
(`+0`) and the rows (`+8` on), never the format word. So the finished image has the validated
image's export entries (`finish_exports_same`), and every export of the certified build's
finished image is some function's x-entry (`exportsAtEntries_of_finish`).
-/

namespace BeamcProofs.Top.FinishExports

open Aeneas Aeneas.Std Result ControlFlow
open beamc_core BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top (exportRows rdLe32 x86XEntryOf)
open BeamcProofs.Top.Orch (branch_ok branch_err residual_err)

/-! ## `link_reflection` keeps the old bytes outside the format word -/

theorem resize_keep {v nv : alloc.vec.Vec Std.U8} {n : Std.Usize} {x : Std.U8}
    (h : alloc.vec.Vec.resize core.clone.CloneU8 v n x = ok nv) :
    nv.val.length = n.val ∧ ∀ i, i < v.val.length → i < n.val → nv.val[i]? = v.val[i]? := by
  have hval : ∃ y, nv.val = v.val.resize n.val y := by
    unfold alloc.vec.Vec.resize at h
    split at h
    · have h' := Result.ok_injective h
      subst h'
      exact ⟨x, by simp [alloc.vec.Vec.from, alloc.vec.Vec.val]⟩
    · obtain ⟨y, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have h' := Result.ok_injective h
      subst h'
      exact ⟨y, by simp [alloc.vec.Vec.from, alloc.vec.Vec.val]⟩
  obtain ⟨y, hy⟩ := hval
  rw [hy]
  refine ⟨List.resize_length _ _ _, fun i hi hn => ?_⟩
  simp only [List.resize, ge_iff_le, Nat.zero_le, if_true]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hn]

theorem set_keep {v : alloc.vec.Vec Std.U8} {j : Std.Usize} {y : Std.U8} {i : Nat} (hij : i ≠ j.val) :
    (alloc.vec.Vec.set v j y).val[i]? = v.val[i]? := by
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
  simp [Ne.symm hij]

theorem set_len {v : alloc.vec.Vec Std.U8} {j : Std.Usize} {y : Std.U8} :
    (alloc.vec.Vec.set v j y).val.length = v.val.length := by
  rw [alloc.vec.Vec.set_val_eq, List.length_set]

theorem extend_val {v w : alloc.vec.Vec Std.U8} {s : Slice Std.U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w) :
    w.val = v.val ++ s.val := by
  have hb : v.length + s.length ≤ Usize.max := by
    unfold alloc.vec.Vec.extend_from_slice at h
    split at h
    · assumption
    · simp at h
  have hs := BeamcProofs.Top.ReflectionAttach.extend_from_slice_u8_spec v s hb
  rw [h] at hs
  simpa using hs

/-- A successful `link_reflection` at `off`: the header is inside the old `.rodata`, `.rodata`
only grows, and the old bytes outside the format word `[off + 4, off + 8)` are kept. No
premise on the lengths (unlike `ReflectionAttach.link_reflection_agree`). -/
theorem link_keep {rodata r : alloc.vec.Vec Std.U8} {off : Std.Usize} {tail : Slice Std.U8}
    {lf : Bool}
    (h : BeamcCore.Attach.module_reflection.link_reflection rodata off tail lf = ok (.Ok (), r)) :
    off.val + 8 ≤ rodata.val.length ∧ rodata.val.length ≤ r.val.length ∧
      ∀ i, i < rodata.val.length → (i < off.val + 4 ∨ off.val + 8 ≤ i) →
        r.val[i]? = rodata.val[i]? := by
  unfold BeamcCore.Attach.module_reflection.link_reflection at h
  simp only [lift, bind_ok, BeamcProofs.Top.ReflectionAttach.export_extra_eq] at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i hge
  have vi1 : i1.val = rodata.val.length - off.val := by
    have := UScalar.sub_equiv rodata.len off
    rw [hi1] at this; simp at this; omega
  have vi2 : i2.val = 8 := by
    have := UScalar.add_equiv 4#usize 4#usize
    rw [hi2] at this; simp at this; omega
  have hle : off.val + 8 ≤ rodata.val.length := by
    have : ¬ i1.val < i2.val := hge
    have hlo : off.val ≤ rodata.val.length := by
      by_contra hc
      have := UScalar.sub_equiv rodata.len off
      rw [hi1] at this; simp at this; omega
    omega
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨aligned, haligned, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rodata1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨marker, hmarker, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, back⟩, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨m1, hm1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, back1⟩, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨m2, hm2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, back2⟩, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨m3, hm3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, back3⟩, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r6, hr6, h⟩ := (bind_eq_ok _ _ _).mp h
  have hq := Result.ok_injective h
  simp only [Prod.mk.injEq] at hq
  obtain ⟨-, rfl⟩ := hq
  obtain ⟨-, -, rfl⟩ := BeamcProofs.Sim.VerifyStepAddr.vidx_mut_ok hb0
  obtain ⟨-, -, rfl⟩ := BeamcProofs.Sim.VerifyStepAddr.vidx_mut_ok hb1
  obtain ⟨-, -, rfl⟩ := BeamcProofs.Sim.VerifyStepAddr.vidx_mut_ok hb2
  obtain ⟨-, -, rfl⟩ := BeamcProofs.Sim.VerifyStepAddr.vidx_mut_ok hb3
  have vm := BeamcProofs.Sim.VerifyX86.uadd_val hmarker
  have vm1 := BeamcProofs.Sim.VerifyX86.uadd_val hm1
  have vm2 := BeamcProofs.Sim.VerifyX86.uadd_val hm2
  have vm3 := BeamcProofs.Sim.VerifyX86.uadd_val hm3
  have va := BeamcProofs.Sim.VerifyX86.uadd_val haligned
  obtain ⟨hl1, hk1⟩ := resize_keep hr1
  have hr6v := extend_val hr6
  have hlv : (alloc.vec.Vec.len rodata).val = rodata.val.length := by simp [alloc.vec.Vec.len]
  have hm : marker.val = off.val + 4 := by rw [vm]; first | rfl | simp | (simp; omega)
  have hm1' : m1.val = off.val + 5 := by rw [vm1, hm]; first | rfl | simp | (simp; omega) | omega
  have hm2' : m2.val = off.val + 6 := by rw [vm2, hm]; first | rfl | simp | (simp; omega) | omega
  have hm3' : m3.val = off.val + 7 := by rw [vm3, hm]; first | rfl | simp | (simp; omega) | omega
  have haln : rodata.val.length ≤ aligned.val := by rw [va, hlv]; omega
  refine ⟨hle, ?_, fun i hi hout => ?_⟩
  · rw [hr6v, List.length_append, set_len, set_len, set_len, set_len, hl1]
    omega
  · rw [hr6v, List.getElem?_append_left (by rw [set_len, set_len, set_len, set_len, hl1]; omega)]
    rw [set_keep (by omega), set_keep (by omega), set_keep (by omega), set_keep (by omega)]
    exact hk1 i hi (by omega)

/-! ## `exportRows` reads only the count word and the rows -/

/-- Two byte lists of the same length that agree everywhere but on `[4, 8)` (the export header's
format word) read the same export rows. -/
theorem exportRows_congr {t t' : List Std.U8} (hlen : t'.length = t.length)
    (hagree : ∀ i, (i < 4 ∨ 8 ≤ i) → t'[i]? = t[i]?) : exportRows t' = exportRows t := by
  have hrd : ∀ p, (p + 4 ≤ 4 ∨ 8 ≤ p) → rdLe32 t' p = rdLe32 t p := by
    intro p hp
    unfold rdLe32
    rw [hagree p (by omega), hagree (p + 1) (by omega), hagree (p + 2) (by omega),
      hagree (p + 3) (by omega)]
  unfold exportRows
  rw [hrd 0 (by omega)]
  congr 1
  funext n
  congr 1
  funext k
  dsimp only
  rw [hrd (8 + 24 * k) (by omega), hrd (8 + 24 * k + 4) (by omega),
    hrd (8 + 24 * k + 8) (by omega), hrd (8 + 24 * k + 20) (by omega)]

/-! ## `meta.table` reads only the symbols and the `.rodata` length -/

theorem next_symbol_symbols {o1 o2 : encode.CompiledProgram} (hs : o1.symbols = o2.symbols)
    (nm : Str) (si : Std.Usize) :
    encode.verify.next_symbol_loop o1 nm si = encode.verify.next_symbol_loop o2 nm si := by
  unfold encode.verify.next_symbol_loop encode.verify.next_symbol_loop.body
  rw [hs]

theorem table_grow {o1 o2 : encode.CompiledProgram} (hs : o1.symbols = o2.symbols)
    (hl : o1.rodata.val.length ≤ o2.rodata.val.length) {nm : Str} {ab : Std.Usize × Std.Usize}
    (h : encode.verify.meta.table o1 nm = ok (.Ok ab)) :
    encode.verify.meta.table o2 nm = ok (.Ok ab) := by
  unfold encode.verify.meta.table at h ⊢
  simp only [encode.verify.next_symbol] at h ⊢
  rw [← next_symbol_symbols hs, ← hs]
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hi, bind_ok]
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  rename_i hne
  rw [if_neg hne]
  obtain ⟨sy, hsy, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hsy, bind_ok]
  simp only [lift, bind_ok] at h ⊢
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hb, bind_ok]
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hb1, bind_ok]
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  rename_i hb1f
  rw [if_neg hb1f]
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  rename_i hle
  have hle2 : ¬ b > alloc.vec.Vec.len o2.rodata := by
    intro hc
    apply hle
    show (alloc.vec.Vec.len o1.rodata).val < b.val
    have : (alloc.vec.Vec.len o2.rodata).val < b.val := hc
    simp only [alloc.vec.Vec.len] at this ⊢
    simp at this ⊢; omega
  rw [if_neg hle2]
  exact h

/-- An accepted `meta.table`: `a ≤ b ≤ |.rodata|`. -/
theorem table_bounds {o : encode.CompiledProgram} {nm : Str} {a b : Std.Usize}
    (h : encode.verify.meta.table o nm = ok (.Ok (a, b))) :
    a.val ≤ b.val ∧ b.val ≤ o.rodata.val.length := by
  unfold encode.verify.meta.table at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  obtain ⟨sy, -, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift, bind_ok] at h
  obtain ⟨b', hb', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  rename_i hle
  have hq := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  have vb := BeamcProofs.Sim.VerifyX86.uadd_val hb'
  have : ¬ (alloc.vec.Vec.len o.rodata).val < b'.val := hle
  simp only [alloc.vec.Vec.len] at this
  simp at this
  omega

/-- `export_table_offset` and `meta.table` read the same (first) `beamc_export_table` symbol. -/
theorem export_offset_eq {o : encode.CompiledProgram} {off a b : Std.Usize}
    (ho : encode.verify.export_table_offset o = ok (some off))
    (ht : encode.verify.meta.table o beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok (a, b))) :
    off = a := by
  unfold encode.verify.export_table_offset at ho
  unfold encode.verify.meta.table at ht
  simp only [encode.verify.next_symbol] at ho ht
  obtain ⟨i, hi, ho⟩ := (bind_eq_ok _ _ _).mp ho
  obtain ⟨i', hi', ht⟩ := (bind_eq_ok _ _ _).mp ht
  rw [hi] at hi'
  cases Result.ok_injective hi'
  split at ho
  swap
  · cases Result.ok_injective ho
  obtain ⟨ds, hds, ho⟩ := (bind_eq_ok _ _ _).mp ho
  simp only [lift, bind_ok] at ho
  split at ht
  · obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht; cases Result.ok_injective ht
  obtain ⟨ds', hds', ht⟩ := (bind_eq_ok _ _ _).mp ht
  rw [hds] at hds'
  cases Result.ok_injective hds'
  simp only [lift, bind_ok] at ht
  obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
  obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
  split at ht
  · obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht; cases Result.ok_injective ht
  split at ht
  · obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht; cases Result.ok_injective ht
  have h1 := Result.ok_injective ho
  have h2 := Result.ok_injective ht
  simp only [Option.some.injEq] at h1
  simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h2
  rw [← h1, h2.1]

/-! ## What `finish_checked` does to `.rodata` -/

theorem finish_checked_link {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (eR : E)
    (mach : mach.PhysMachProgram) (target : Target) (c : Bool) (final : encode.CompiledProgram)
    (e1 : E) (h : BeamcCore.Orch.finish_checked ends eR mach target c = ok (.Ok final, e1)) :
    ∃ (out : encode.CompiledProgram) (w : encode.EncodeWitness)
      (sites : alloc.vec.Vec (Std.U32 × Std.U32)) (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32))
      (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))) (off : Std.Usize)
      (tail : Slice Std.U8) (lf : Bool),
      (if c then encode.verify.verify_encoded_layout_certified mach out w
        else encode.verify.verify_encoded_layout mach out w) = ok (.Ok (sites, steps, rets)) ∧
      encode.verify.export_table_offset
        { out with reds_sites := sites, step_addrs := steps, safepoint_rets := rets } = ok (some off) ∧
      BeamcCore.Attach.module_reflection.link_reflection out.rodata off tail lf
        = ok (.Ok (), final.rodata) ∧
      final.symbols = out.symbols ∧ final.funcs = out.funcs := by
  unfold BeamcCore.Orch.finish_checked at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨r, ends1⟩, -, h⟩ := h
  cases r with
  | Err e =>
    try dsimp only at h
    simp [branch_err, residual_err] at h
  | Ok val =>
    obtain ⟨out, w⟩ := val
    simp [branch_ok] at h
    rw [bind_eq_ok] at h
    obtain ⟨b, hb, h⟩ := h
    split at h
    · simp only [bind_eq_ok] at h
      obtain ⟨_, -, _, -, h⟩ := h
      simp at h
    · rename_i hne
      cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false, if_true, if_false] at h ⊢
      all_goals
        rw [bind_eq_ok] at h
        obtain ⟨r1, hv, h⟩ := h
        cases r1 with
        | Err e =>
          try dsimp only at h
          simp [branch_err, residual_err] at h
        | Ok val1 =>
          obtain ⟨sites, steps, rets⟩ := val1
          simp [branch_ok] at h
          try dsimp only at h
          rw [bind_eq_ok] at h
          obtain ⟨⟨r2, ends2⟩, -, h⟩ := h
          cases r2 with
          | Err e =>
            try dsimp only at h
            simp [branch_err, residual_err] at h
          | Ok val2 =>
            obtain ⟨atoms, tail, local_funs⟩ := val2
            simp [branch_ok] at h
            try dsimp only at h
            rw [bind_eq_ok] at h
            obtain ⟨b1, -, h⟩ := h
            split at h
            · -- the reflection-size checks (main 946ff8e3): both fail closed
              rw [bind_eq_ok] at h
              obtain ⟨i1, -, h⟩ := h
              split at h
              · simp only [bind_eq_ok] at h
                obtain ⟨_, -, _, -, h⟩ := h
                simp at h
              rw [bind_eq_ok] at h
              obtain ⟨i4, -, h⟩ := h
              split at h
              · simp only [bind_eq_ok] at h
                obtain ⟨_, -, _, -, h⟩ := h
                simp at h
              rw [bind_eq_ok] at h
              obtain ⟨o, ho, h⟩ := h
              cases o with
              | none =>
                simp only [bind_eq_ok] at h
                obtain ⟨_, -, _, -, h⟩ := h
                simp at h
              | some off =>
                simp only at h
                rw [bind_eq_ok] at h
                obtain ⟨⟨r3, v⟩, hlink, h⟩ := h
                cases r3 with
                | Ok u =>
                  try simp only at h
                  have := Result.ok_injective h
                  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
                  obtain ⟨rfl, -⟩ := this
                  cases u
                  exact ⟨out, w, sites, steps, rets, off, _, local_funs, hv, ho, hlink, rfl, rfl⟩
                | Err _ =>
                  simp [bind_eq_ok] at h
            · simp only [bind_eq_ok] at h
              obtain ⟨_, -, _, -, h⟩ := h
              simp at h

/-! ## The finished image's export entries -/

/-- **`finish_exports_same`** (K2's `NativeFinish`): the finished program reads the export entries
of the encoding the validator accepted. -/
theorem finish_exports_same {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (eR : E)
    (mach : mach.PhysMachProgram) (target : Target) (c : Bool) (final : encode.CompiledProgram)
    (e1 : E) (h : BeamcCore.Orch.finish_checked ends eR mach target c = ok (.Ok final, e1)) :
    ∃ (out : encode.CompiledProgram) (w : encode.EncodeWitness)
      (sites : alloc.vec.Vec (Std.U32 × Std.U32)) (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32))
      (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))),
      (if c then encode.verify.verify_encoded_layout_certified mach out w
        else encode.verify.verify_encoded_layout mach out w) = ok (.Ok (sites, steps, rets)) ∧
      final.funcs = out.funcs ∧
      (BeamcProofs.Top.Image.ofProgram final).entries = (BeamcProofs.Top.Image.ofProgram out).entries := by
  obtain ⟨out, w, sites, steps, rets, off, tail, lf, hv, ho, hlink, hsym, hfun⟩ :=
    finish_checked_link ends eR mach target c final e1 h
  refine ⟨out, w, sites, steps, rets, hv, hfun, ?_⟩
  -- the validator's layout check ran `meta::check_exports` on `out`
  have hplain : ∃ w', encode.verify.verify_encoded_layout mach out w' = ok (.Ok (sites, steps, rets)) := by
    cases c
    · exact ⟨w, by simpa using hv⟩
    · exact BeamcProofs.Top.Orch.certified_layout mach out w _ (by simpa using hv)
  obtain ⟨w', hl⟩ := hplain
  obtain ⟨ca, cb, ce, hmeta⟩ := BeamcProofs.Top.Orch.verify_encoded_layout_meta mach out w' _ hl
  obtain ⟨a, b, t, cabi, htab, -, -⟩ :=
    ExportsX86Cert.check_exports_ok (ExportsX86Cert.meta_check_exports _ _ _ _ _ hmeta)
  obtain ⟨hab, hb⟩ := table_bounds htab
  -- the offset `finish_checked` linked at is the table's start
  have htab' : encode.verify.meta.table
      { out with reds_sites := sites, step_addrs := steps, safepoint_rets := rets }
      beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok (a, b)) := table_grow rfl le_rfl htab
  have hoff : off = a := export_offset_eq (by simpa using ho) htab'
  subst hoff
  obtain ⟨-, hgrow, hkeep⟩ := link_keep hlink
  have htabF : encode.verify.meta.table final beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok (off, b)) :=
    table_grow hsym.symm hgrow htab
  have hexp : (BeamcProofs.Top.CompiledTables.ofProgram final).exports =
      (BeamcProofs.Top.CompiledTables.ofProgram out).exports := by
    simp only [BeamcProofs.Top.CompiledTables.ofProgram]
    have hexF : ∃ ab : Std.Usize × Std.Usize,
        encode.verify.meta.table final beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab) := ⟨_, htabF⟩
    have hexO : ∃ ab : Std.Usize × Std.Usize,
        encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab) := ⟨_, htab⟩
    rw [dif_pos hexF, dif_pos hexO]
    have hcF : hexF.choose = (off, b) :=
      core.result.Result.Ok.inj (Result.ok_injective (hexF.choose_spec.symm.trans htabF))
    have hcO : hexO.choose = (off, b) :=
      core.result.Result.Ok.inj (Result.ok_injective (hexO.choose_spec.symm.trans htab))
    rw [hcF, hcO]
    apply exportRows_congr
    · simp only [List.length_take, List.length_drop]; omega
    · intro i hi
      simp only [List.getElem?_take, List.getElem?_drop]
      split
      · exact hkeep (off.val + i) (by omega) (by omega)
      · rfl
  simp only [BeamcProofs.Top.Image.ofProgram, BeamcProofs.Top.Image.ofCompiled, hexp]

/-- **Every export of the certified build's finished image is some function's x-entry**
(`InstX86Layout.exportsAtEntries` at `img = Image.ofProgram final`). -/
theorem exportsAtEntries_of_finish {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (eR : E)
    (mach : mach.PhysMachProgram) (target : Target) (final : encode.CompiledProgram)
    (e1 : E) (h : BeamcCore.Orch.finish_checked ends eR mach target true = ok (.Ok final, e1)) :
    ∀ m f a e, (BeamcProofs.Top.Image.ofProgram final).entries m f a = some e →
      ∃ g, g < mach.functions.val.length ∧
        BitVec.ofNat 64 e = BitVec.ofNat 64 (x86XEntryOf final g) := by
  obtain ⟨out, w, sites, steps, rets, hv, hfun, hent⟩ :=
    finish_exports_same ends eR mach target true final e1 h
  intro m f a e he
  rw [hent] at he
  obtain ⟨g, hg, hx⟩ := ExportsX86Cert.exportsAtEntries_of_certified (by simpa using hv) m f a e he
  refine ⟨g, hg, ?_⟩
  rw [hx]
  simp [x86XEntryOf, hfun]

theorem x86FuncAt_funcs {o o' : encode.CompiledProgram} (h : o.funcs = o'.funcs) :
    x86FuncAt o = x86FuncAt o' := by
  have hx : x86XEntryOf o = x86XEntryOf o' := by funext g; simp [x86XEntryOf, h]
  unfold x86FuncAt
  rw [hx]

/-- **`nativeMachEv_x86`'s `exports` input at the certified build's finished image**: for any encoding `out` with the
finished program's functions (`final.funcs = out.funcs`, as `finish_checked_ok` gives), an export's
entry `e` is where `x86FuncAt out` finds the function the export names, `e` fits 64 bits, and that
function takes the export's arity in parameters. -/
theorem exports_of_finish {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (eR : E)
    (mach : mach.PhysMachProgram) (target : Target) (final : encode.CompiledProgram)
    (e1 : E) (h : BeamcCore.Orch.finish_checked ends eR mach target true = ok (.Ok final, e1))
    {out : encode.CompiledProgram} (hfun : final.funcs = out.funcs) :
    ∀ m f a e, (BeamcProofs.Top.Image.ofProgram final).entries m f a = some e → ∃ g,
      machFuncOfExport mach m f a = some g ∧
      x86FuncAt out mach.functions.val.length (BitVec.ofNat 64 e) = some g ∧
      (BitVec.ofNat 64 e).toNat = e ∧
      ((mach.functions.val[g]?).map (·.nparams.val)).getD 0 = a := by
  obtain ⟨out', w, sites, steps, rets, hv, hfun', hent⟩ :=
    finish_exports_same ends eR mach target true final e1 h
  intro m f a e he
  rw [hent] at he
  obtain ⟨g, h1, h2, h3, h4⟩ := ExportsX86Cert.exports_of_certified (by simpa using hv) m f a e he
  refine ⟨g, h1, ?_, h3, h4⟩
  rw [x86FuncAt_funcs (hfun.symm.trans hfun')]
  exact h2

end BeamcProofs.Top.FinishExports
