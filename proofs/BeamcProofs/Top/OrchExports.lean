/-
`IMAGE-EXPORTS-AGREE` (V1b, C3's narrow premise), the orchestration half: `meta::check` accepting
ran `check_exports`, which accepted the `.rodata` bytes at the `beamc_export_table` symbol
(`EncodeVerifyExports.export_rows_ok`).
-/
import BeamcProofs.Top.OrchAtoms
import BeamcProofs.EncodeVerifyExports
import BeamcProofs.Top.ReflectionAttach

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.Top.Orch
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt BeamcProofs.Top
open BeamcProofs.EncodeVerify.Exports

/-- `meta::check` accepting: its `check_exports` accepted. -/
theorem meta_check_exports (prog : mach.PhysMachProgram) (out : BeamcCore.Verify.encode.CompiledProgram)
    (a : Slice Std.U32) (b : Slice Std.Usize) (e : BeamcCore.Verify.encode.verify.Entries)
    (h : BeamcCore.Verify.encode.verify.meta.check prog out a b e = ok (.Ok ())) :
    BeamcCore.Verify.encode.verify.meta.check_exports prog out e = ok (.Ok ()) := by
  unfold BeamcCore.Verify.encode.verify.meta.check at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sm, ln, runOk, s, s1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases runOk
  · exfalso
    cases Result.ok_injective h
  · qok h1 v1
    qok h2 v2
    try dsimp only at h
    obtain ⟨rr, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rr with
    | Err e =>
      exfalso
      have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
      subst hcf'
      simp [bind_ok, residual_err] at h
    | Ok u =>
      cases u
      exact hr

/-- A range of a `Vec U8`: the bytes `[a, b)`. -/
theorem vec_index_range_ok {v : alloc.vec.Vec Std.U8} {a b : Std.Usize} {s : Slice Std.U8}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := a, «end» := b } = ok s) :
    s.val = (v.val.drop a.val).take (b.val - a.val) ∧ a.val ≤ b.val ∧ b.val ≤ v.val.length := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  have hsl : (alloc.vec.Vec.slice v).val = v.val := rfl
  split at h
  · rename_i hc
    have e := Result.ok_injective h
    subst e
    refine ⟨by simp [List.slice, hsl], ?_, ?_⟩
    · exact hc.1
    · have := hc.2; simpa [Slice.length, hsl] using this
  · simp at h

/-- `check_exports` accepting: the export table symbol's range `[a, b)` of `.rodata`, which
`export_rows` accepted. -/
theorem check_exports_ok (prog : mach.PhysMachProgram) (out : BeamcCore.Verify.encode.CompiledProgram)
    (e : BeamcCore.Verify.encode.verify.Entries)
    (h : BeamcCore.Verify.encode.verify.meta.check_exports prog out e = ok (.Ok ())) :
    ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab) ∧
      ab.1.val ≤ ab.2.val ∧ ab.2.val ≤ out.rodata.val.length ∧
      ∃ cabi : Slice Std.U32, ∃ s : Slice Std.U8,
        s.val = (out.rodata.val.drop ab.1.val).take (ab.2.val - ab.1.val) ∧
        BeamcCore.Verify.encode.verify.meta.export_rows prog out s cabi = ok (.Ok ()) := by
  unfold BeamcCore.Verify.encode.verify.meta.check_exports at h
  obtain ⟨rr, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    exfalso
    have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
    subst hcf'
    simp [bind_ok, residual_err] at h
  | Ok ab =>
    have hcf' := Result.ok_injective ((branch_ok ab).symm.trans hcf)
    subst hcf'
    obtain ⟨a, b⟩ := ab
    try dsimp only at h
    obtain ⟨cabi, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨s, hs, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hsv, hab, hb⟩ := vec_index_range_ok hs
    exact ⟨(a, b), hr, hab, hb, _, s, hsv, h⟩

section Tables
open BeamcCore.Verify

/-- `next_symbol` reads only the symbol table. -/
theorem next_symbol_congr {out out' : encode.CompiledProgram} (hs : out'.symbols = out.symbols)
    (f : Std.Usize) (n : Str) : encode.verify.next_symbol out' f n = encode.verify.next_symbol out f n := by
  unfold encode.verify.next_symbol encode.verify.next_symbol_loop
  simp only [encode.verify.next_symbol_loop.body, hs]

/-- `export_table_offset` reads only the symbol table. -/
theorem export_table_offset_congr {out out' : encode.CompiledProgram} (hs : out'.symbols = out.symbols) :
    encode.verify.export_table_offset out' = encode.verify.export_table_offset out := by
  unfold encode.verify.export_table_offset
  rw [next_symbol_congr hs]
  simp only [hs]

/-- `meta::table` on a program with the same symbols and a `.rodata` at least as long: the same
range. -/
theorem table_mono {out out' : encode.CompiledProgram} (hs : out'.symbols = out.symbols)
    (hl : out.rodata.val.length ≤ out'.rodata.val.length) (n : Str) (ab : Std.Usize × Std.Usize)
    (h : encode.verify.meta.table out n = ok (.Ok ab)) :
    encode.verify.meta.table out' n = ok (.Ok ab) := by
  unfold encode.verify.meta.table at h ⊢
  rw [next_symbol_congr hs]
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hi, bind_ok, hs]
  try dsimp only at h ⊢
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  rename_i hne
  simp only [hne, ↓reduceIte]
  obtain ⟨sy, hsy, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hsy, bind_ok]
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ha, bind_ok]
  obtain ⟨sz, hsz, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hsz, bind_ok]
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hb, bind_ok]
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hb1, bind_ok]
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  rename_i hb1f
  simp only [hb1f, ↓reduceIte]
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  rename_i hbl
  have hbl' : ¬ b > alloc.vec.Vec.len out'.rodata := by
    have : ¬ b.val > (alloc.vec.Vec.len out.rodata).val := hbl
    have e1 : (alloc.vec.Vec.len out.rodata).val = out.rodata.val.length := by simp [alloc.vec.Vec.len]
    have e2 : (alloc.vec.Vec.len out'.rodata).val = out'.rodata.val.length := by simp [alloc.vec.Vec.len]
    show ¬ b.val > (alloc.vec.Vec.len out'.rodata).val
    omega
  simp only [hbl', ↓reduceIte]
  exact h

/-- The export table's offset is the start of its `meta::table` range. -/
theorem export_table_offset_table {out : encode.CompiledProgram} {off : Std.Usize}
    {ab : Std.Usize × Std.Usize}
    (ho : encode.verify.export_table_offset out = ok (some off))
    (ht : encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab)) :
    off = ab.1 := by
  unfold encode.verify.export_table_offset at ho
  unfold encode.verify.meta.table at ht
  obtain ⟨i, hi, ho⟩ := (bind_eq_ok _ _ _).mp ho
  obtain ⟨i', hi', ht⟩ := (bind_eq_ok _ _ _).mp ht
  rw [hi] at hi'
  cases Result.ok_injective hi'
  try dsimp only at ho ht
  split at ho
  swap
  · cases Result.ok_injective ho
  split at ht
  · obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
    cases Result.ok_injective ht
  obtain ⟨sy, hsy, ho⟩ := (bind_eq_ok _ _ _).mp ho
  obtain ⟨sy', hsy', ht⟩ := (bind_eq_ok _ _ _).mp ht
  rw [hsy] at hsy'
  cases Result.ok_injective hsy'
  obtain ⟨o, hoo, ho⟩ := (bind_eq_ok _ _ _).mp ho
  obtain ⟨a, ha, ht⟩ := (bind_eq_ok _ _ _).mp ht
  rw [hoo] at ha
  cases Result.ok_injective ha
  have e1 := Result.ok_injective ho
  simp only [Option.some.injEq] at e1
  subst e1
  obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
  obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
  obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
  split at ht
  · obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
    cases Result.ok_injective ht
  split at ht
  · obtain ⟨_, -, ht⟩ := (bind_eq_ok _ _ _).mp ht
    cases Result.ok_injective ht
  have e2 := Result.ok_injective ht
  simp only [core.result.Result.Ok.injEq] at e2
  rw [← e2]

end Tables

/-- `finish_checked` accepting (either build mode): the ends' encoding `out`, which
`verify_encoded_layout` accepted for `m`, has its export table at `off`; `.rodata` with the tail
stays addressable (the orchestration's bound); the returned program's `.rodata` is what
`link_reflection` made of `out`'s, and its symbols are `out`'s. -/
theorem finish_checked_link {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    ∃ out w x, BeamcCore.Verify.encode.verify.verify_encoded_layout m out w = ok (.Ok x) ∧
      ∃ off tail localFuns,
        BeamcCore.Verify.encode.verify.export_table_offset out = ok (some off) ∧
        out.rodata.length + 8 + (alloc.vec.Vec.deref tail).length ≤ Usize.max ∧
        BeamcCore.Attach.module_reflection.link_reflection out.rodata off (alloc.vec.Vec.deref tail)
          localFuns = ok (.Ok (), img.rodata) ∧
        img.symbols = out.symbols := by
  unfold BeamcCore.Orch.finish_checked at h
  try dsimp only at h
  obtain ⟨⟨rr, ends1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    exfalso
    have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
    subst hcf'
    simp [residual_err, bind_ok] at h
  | Ok val =>
    have hcf' := Result.ok_injective ((branch_ok val).symm.trans hcf)
    subst hcf'
    obtain ⟨out, w⟩ := val
    try dsimp only at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    split at h
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h
    · cases c
      · obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r1 with
        | Err e =>
          exfalso
          have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf1)
          subst hcf'
          simp [residual_err, bind_ok] at h
        | Ok val1 =>
          refine ⟨out, w, val1, hr1, ?_⟩
          have hcf' := Result.ok_injective ((branch_ok val1).symm.trans hcf1)
          subst hcf'
          obtain ⟨sites, steps, rets⟩ := val1
          try dsimp only at h
          obtain ⟨⟨r2, ends2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
          cases r2 with
          | Err e =>
            exfalso
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf2)
            subst hcf'
            simp [residual_err, bind_ok] at h
          | Ok val2 =>
            have hcf' := Result.ok_injective ((branch_ok val2).symm.trans hcf2)
            subst hcf'
            obtain ⟨atoms, tail, localFuns⟩ := val2
            try dsimp only at h
            obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            try dsimp only at h
            split at h
            · obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              rename_i hl1
              obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              rename_i hl2
              obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              · rename_i off
                try dsimp only at h
                obtain ⟨⟨r3, v⟩, hlink, h⟩ := (bind_eq_ok _ _ _).mp h
                cases r3
                · have h' := Result.ok_injective h
                  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
                  rw [← h'.1]
                  have hM : core.num.Usize.MAX.val = Usize.max := by
                    first | rfl | simp [core.num.Usize.MAX] | (simp [core.num.Usize.MAX, Usize.max]; rfl)
                  have hi1v : i1.val + 8 = core.num.Usize.MAX.val := by
                    have e := UScalar.sub_equiv core.num.Usize.MAX 8#usize
                    rw [hi1] at e
                    simp at e
                    omega
                  have hi4v : i4.val + out.rodata.val.length = i1.val := by
                    have e := UScalar.sub_equiv i1 (alloc.vec.Vec.len out.rodata)
                    rw [hi4] at e
                    simp [alloc.vec.Vec.len] at e
                    omega
                  have hl1' : out.rodata.val.length ≤ i1.val := by
                    have : ¬ (alloc.vec.Vec.len out.rodata).val > i1.val := hl1
                    simp [alloc.vec.Vec.len] at this; omega
                  have hl2' : tail.val.length ≤ i4.val := by
                    have : ¬ (alloc.vec.Vec.len tail).val > i4.val := hl2
                    simp [alloc.vec.Vec.len] at this; omega
                  refine ⟨off, tail, localFuns, ?_, ?_, ?_, rfl⟩
                  · rw [← export_table_offset_congr (out := out) rfl]; exact ho
                  · have : (alloc.vec.Vec.deref tail).val.length = tail.val.length := by
                      rw [deref_val_orch]
                    show out.rodata.length + 8 + (alloc.vec.Vec.deref tail).length ≤ Usize.max
                    simp only [alloc.vec.Vec.length, Slice.length]
                    omega
                  · exact hlink
                · exfalso
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  simp at h
            · exfalso
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              simp at h

      · obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r1 with
        | Err e =>
          exfalso
          have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf1)
          subst hcf'
          simp [residual_err, bind_ok] at h
        | Ok val1 =>
          obtain ⟨w', hw'⟩ := certified_layout m out w val1 hr1
          refine ⟨out, w', val1, hw', ?_⟩
          have hcf' := Result.ok_injective ((branch_ok val1).symm.trans hcf1)
          subst hcf'
          obtain ⟨sites, steps, rets⟩ := val1
          try dsimp only at h
          obtain ⟨⟨r2, ends2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
          cases r2 with
          | Err e =>
            exfalso
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf2)
            subst hcf'
            simp [residual_err, bind_ok] at h
          | Ok val2 =>
            have hcf' := Result.ok_injective ((branch_ok val2).symm.trans hcf2)
            subst hcf'
            obtain ⟨atoms, tail, localFuns⟩ := val2
            try dsimp only at h
            obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            try dsimp only at h
            split at h
            · obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              rename_i hl1
              obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              rename_i hl2
              obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              · rename_i off
                try dsimp only at h
                obtain ⟨⟨r3, v⟩, hlink, h⟩ := (bind_eq_ok _ _ _).mp h
                cases r3
                · have h' := Result.ok_injective h
                  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
                  rw [← h'.1]
                  have hM : core.num.Usize.MAX.val = Usize.max := by
                    first | rfl | simp [core.num.Usize.MAX] | (simp [core.num.Usize.MAX, Usize.max]; rfl)
                  have hi1v : i1.val + 8 = core.num.Usize.MAX.val := by
                    have e := UScalar.sub_equiv core.num.Usize.MAX 8#usize
                    rw [hi1] at e
                    simp at e
                    omega
                  have hi4v : i4.val + out.rodata.val.length = i1.val := by
                    have e := UScalar.sub_equiv i1 (alloc.vec.Vec.len out.rodata)
                    rw [hi4] at e
                    simp [alloc.vec.Vec.len] at e
                    omega
                  have hl1' : out.rodata.val.length ≤ i1.val := by
                    have : ¬ (alloc.vec.Vec.len out.rodata).val > i1.val := hl1
                    simp [alloc.vec.Vec.len] at this; omega
                  have hl2' : tail.val.length ≤ i4.val := by
                    have : ¬ (alloc.vec.Vec.len tail).val > i4.val := hl2
                    simp [alloc.vec.Vec.len] at this; omega
                  refine ⟨off, tail, localFuns, ?_, ?_, ?_, rfl⟩
                  · rw [← export_table_offset_congr (out := out) rfl]; exact ho
                  · have : (alloc.vec.Vec.deref tail).val.length = tail.val.length := by
                      rw [deref_val_orch]
                    show out.rodata.length + 8 + (alloc.vec.Vec.deref tail).length ≤ Usize.max
                    simp only [alloc.vec.Vec.length, Slice.length]
                    omega
                  · exact hlink
                · exfalso
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  simp at h
            · exfalso
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              simp at h

/-- The export rows `Image.ofProgram` reads from a `CompiledProgram` (V5's
`CompiledTables.ofProgram … |>.exports`, #1309): the `.rodata` bytes at the `beamc_export_table`
symbol's `meta::table` range, through `exportRows`. -/
noncomputable def tablesExports (out : BeamcCore.Verify.encode.CompiledProgram) :
    Option (List (Nat × Nat × Nat × Nat)) :=
  open Classical in
  if h : ∃ ab : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab)
  then exportRows ((out.rodata.val.drop h.choose.1.val).take (h.choose.2.val - h.choose.1.val))
  else none

/-- **IMAGE-EXPORTS-AGREE**: the export rows of what `finish_checked` returns have an entry for
every export of the validated program, and every entry is an export of it. -/
theorem finish_checked_exports {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    (∀ e ∈ m.exports.val,
      (entriesOf ((tablesExports img).getD []) e.1.val e.2.1.val e.2.2.1.val).isSome) ∧
    (∀ mm nn aa x, entriesOf ((tablesExports img).getD []) mm nn aa = some x →
      ∃ e ∈ m.exports.val, (e.1.val, e.2.1.val, e.2.2.1.val) = (mm, nn, aa)) := by
  obtain ⟨out, w, x, hv, off, tail, lf, ho, hlen, hlink, hsym⟩ :=
    finish_checked_link ends e0 e1 m target c img h
  obtain ⟨a, b, ee, hm⟩ := verify_encoded_layout_meta m out w x hv
  have hce := meta_check_exports m out a b ee hm
  obtain ⟨ab, ht, hab, hb, cabi, s, hsv, her⟩ := check_exports_ok m out ee hce
  obtain ⟨hc, h1, h2⟩ := export_rows_ok m out s cabi her
  obtain ⟨L, hL, hcov, hrow⟩ := exportRows_of_rows s.val m.exports.val hc h1 h2
  obtain ⟨_, _, hrlen, hkeep, _⟩ := BeamcProofs.Top.ReflectionAttach.link_reflection_ok hlen hlink
  have hoff : off = ab.1 := export_table_offset_table ho ht
  have hlen' : out.rodata.val.length ≤ img.rodata.val.length := by
    have hr := hrlen
    have e1 : img.rodata.length = img.rodata.val.length := rfl
    have e2 : out.rodata.length = out.rodata.val.length := rfl
    omega
  have ht' := table_mono hsym hlen' _ _ ht
  have hex : ∃ ab' : Std.Usize × Std.Usize,
      BeamcCore.Verify.encode.verify.meta.table img beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab') :=
    ⟨ab, ht'⟩
  have hch : hex.choose = ab := by
    have e := Result.ok_injective (hex.choose_spec.symm.trans ht')
    simp only [core.result.Result.Ok.injEq] at e
    exact e
  have hT : tablesExports img = exportRows ((img.rodata.val.drop ab.1.val).take (ab.2.val - ab.1.val)) := by
    unfold tablesExports
    rw [dif_pos hex, hch]
  have hagree : exportRows ((img.rodata.val.drop ab.1.val).take (ab.2.val - ab.1.val)) = exportRows s.val := by
    rw [hsv]
    apply exportRows_congr
    intro i hi
    simp only [List.getElem?_take, List.getElem?_drop]
    split
    · rename_i hil
      have hj : ab.1.val + i < out.rodata.val.length := by omega
      exact hkeep (ab.1.val + i) hj (by rw [hoff]; omega)
    · rfl
  rw [hT, hagree, hL]
  simp only [Option.getD_some]
  have hx : ∀ r ∈ L, r.2.2.2 ≠ 0 := fun r hr => (hrow r hr).1
  refine ⟨fun e he => ?_, fun mm nn aa xx hxx => ?_⟩
  · obtain ⟨r, hr, e1, e2, e3⟩ := hcov e he
    exact entriesOf_isSome hx hr e1 e2 e3
  · obtain ⟨r, hr, e1, e2, e3⟩ := entriesOf_mem hxx
    obtain ⟨_, e, he, f1, f2, f3⟩ := hrow r hr
    exact ⟨e, he, by rw [← f1, ← f2, ← f3, e1, e2, e3]⟩

end BeamcProofs.Top.Orch
