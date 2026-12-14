import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Lift.AtomTable
import BeamcProofs.Top.LiftHopGeneric
import BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! # Direct imports read the same under the first-match export reading (E1)

The lifter resolves an import whose global names have an export row to `Callee::Direct fid`
(`resolve_import`). The reference reads a direct call by name: `CoreToFullSsa.programLink.exportId`
takes the first export row with those names. The two agree because the lift refuses, fail closed,
a program where they could differ (`direct_imports_exported` in `program_tables`, every build mode):
the export rows' packed names with their row indices, sorted, have strictly increasing keys, every
row is found at its own index, and each direct import's names are found at a row equal to
`(mg, fg, arity, fid)`. No property of the sort or of the packing is relied on.

* `directImports_of_lift`: an accepted lift satisfies `DirectImportsExported real`.
-/

namespace BeamcProofs.Top.DirectImports

open Aeneas Aeneas.Std Result ControlFlow
open beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok loop_ind)
open BeamcProofs.Lift.AtomTable (slice_index_ok vec_index_ok cast_u32_usize)
open BeamcCore.Lift.ssa.program
  (find_index find_index_loop strictly_increasing strictly_increasing_loop export_table rows_in_table
    rows_in_table_loop names_found import_exported direct_imports_exported direct_imports_exported_loop0
    direct_imports_exported_loop0_loop0 packed_mfa)

private theorem sub1_ok (k k1 : Usize) (h : k - 1#usize = ok k1) : k1.val = k.val - 1 := by
  have := UScalar.sub_equiv k 1#usize
  rw [h] at this; simp at this; omega

private theorem slice_len {α} (s : Slice α) : (Slice.len s).val = s.val.length := by simp [Slice.len]

private theorem vec_len {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len]

/-- `find_index` answers an index below the length only where the key sits. -/
theorem find_index_hit {v : Slice (U64 × U32)} {key : U64} {i : Usize}
    (h : find_index v key = ok i) (lt : i.val < v.val.length) : (v.val[i.val]'lt).1 = key := by
  unfold find_index at h
  obtain ⟨lo, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨⟨k, x⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    split at h
    · rename_i heq
      cases Result.ok_injective h
      obtain ⟨_, hx⟩ := slice_index_ok hk
      have := congrArg Prod.fst hx
      simp only at this
      rw [← this]; exact heq
    · cases Result.ok_injective h; rw [slice_len] at lt; omega
  · cases Result.ok_injective h; rw [slice_len] at lt; omega

/-- Adjacent keys strictly increase when `strictly_increasing` answers `true`. -/
private theorem strictly_increasing_adjacent {v : Slice (U64 × U32)}
    (h : strictly_increasing v = ok true) :
    ∀ j (h1 : 1 ≤ j) (hl : j < v.val.length),
      (v.val[j - 1]'(by omega)).1.val < (v.val[j]'hl).1.val := by
  unfold strictly_increasing strictly_increasing_loop at h
  refine loop_ind _ (fun (z : Bool × Usize) => v.val.length - z.2.val)
    (fun z => 1 ≤ z.2.val ∧ (z.1 = true → ∀ j (h1 : 1 ≤ j) (hj : j < z.2.val) (hl : j < v.val.length),
      (v.val[j - 1]'(by omega)).1.val < (v.val[j]'hl).1.val))
    (fun y => y = true → ∀ j (h1 : 1 ≤ j) (hl : j < v.val.length),
      (v.val[j - 1]'(by omega)).1.val < (v.val[j]'hl).1.val) ?_
    (true, 1#usize) true ⟨by simp, fun _ j h1 hj => absurd hj (by simp; omega)⟩ h rfl
  rintro ⟨ok1, k⟩ ⟨hk1, hinv⟩
  dsimp only at hk1 hinv
  dsimp only
  simp only [strictly_increasing_loop.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨⟨_, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      try dsimp only at hy
      obtain ⟨⟨_, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      try dsimp only at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      rw [slice_len] at hge
      intro j h1 hl
      exact hinv hyt j h1 (by omega) hl
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [slice_len] at hlt
      obtain ⟨k0, hk0, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk0v := sub1_ok _ _ hk0
      obtain ⟨⟨a, a2⟩, ha, hx⟩ := (bind_eq_ok _ _ _).mp hx
      try dsimp only at hx
      obtain ⟨⟨b, b2⟩, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      try dsimp only at hx
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨⟨by dsimp only; omega, fun hok j h1 hj hl => ?_⟩, by dsimp only; omega⟩
      dsimp only at hj hok
      obtain ⟨_, hav⟩ := slice_index_ok ha
      obtain ⟨_, hbv⟩ := slice_index_ok hb
      have hlt2 : a.val < b.val ∧ ok1 = true := by
        split at hok2
        · cases Result.ok_injective hok2; cases hok
        · rename_i hnge
          cases Result.ok_injective hok2
          refine ⟨?_, hok⟩
          have : ¬ b ≤ a := hnge
          scalar_tac
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hj) with hj | hj
      · exact hinv hlt2.2 j h1 hj hl
      · subst hj
        have ea := congrArg Prod.fst hav
        have eb := congrArg Prod.fst hbv
        simp only at ea eb
        have e1 : (v.val[k.val - 1]'(by omega)) = v.val[k0.val]'(by omega) := by
          simp only [hk0v]
        rw [e1, ← ea, ← eb]
        exact hlt2.1
    · cases Result.ok_injective hx

/-- Strictly increasing keys: one index per key. -/
theorem strictly_increasing_unique {v : Slice (U64 × U32)} (h : strictly_increasing v = ok true)
    {a b : Nat} (ha : a < v.val.length) (hb : b < v.val.length)
    (same : (v.val[a]'ha).1 = (v.val[b]'hb).1) : a = b := by
  have adj := strictly_increasing_adjacent h
  have mono : ∀ a b (ha : a < v.val.length) (hb : b < v.val.length), a < b →
      (v.val[a]'ha).1.val < (v.val[b]'hb).1.val := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ n ih =>
      have step := adj (n + 1) (by omega) hb
      simp only [Nat.add_sub_cancel] at step
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h' | rfl
      · exact (ih (by omega) h').trans step
      · exact step
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · have := mono a b ha hb lt; rw [same] at this; omega
  · exact eq
  · have := mono b a hb ha gt; rw [same] at this; omega

/-- Every export row is found in the table at the entry carrying its own index. -/
theorem rows_in_table_true {exports : Slice (U32 × U32 × U32 × ssa.FuncId)} {table : Slice (U64 × U32)}
    (h : rows_in_table exports table = ok true) :
    ∀ e (he : e < exports.val.length), ∃ key i, ∃ hi : i < table.val.length,
      packed_mfa (exports.val[e]'he).1 (exports.val[e]'he).2.1 (exports.val[e]'he).2.2.1 = ok (some key) ∧
      (table.val[i]'hi).1 = key ∧ (table.val[i]'hi).2.val = e := by
  unfold rows_in_table rows_in_table_loop at h
  refine loop_ind _ (fun (z : Bool × Usize) => exports.val.length - z.2.val)
    (fun z => z.1 = true → ∀ e (hz : e < z.2.val) (he : e < exports.val.length), ∃ key i,
      ∃ hi : i < table.val.length,
      packed_mfa (exports.val[e]'he).1 (exports.val[e]'he).2.1 (exports.val[e]'he).2.2.1 = ok (some key) ∧
      (table.val[i]'hi).1 = key ∧ (table.val[i]'hi).2.val = e)
    (fun y => y = true → ∀ e (he : e < exports.val.length), ∃ key i, ∃ hi : i < table.val.length,
      packed_mfa (exports.val[e]'he).1 (exports.val[e]'he).2.1 (exports.val[e]'he).2.2.1 = ok (some key) ∧
      (table.val[i]'hi).1 = key ∧ (table.val[i]'hi).2.val = e) ?_
    (true, 0#usize) true (fun _ e hz => absurd hz (by simp)) h rfl
  rintro ⟨ok1, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [rows_in_table_loop.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      try dsimp only at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      rw [slice_len] at hge
      intro e he
      exact hinv hyt e (by omega) he
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [slice_len] at hlt
      obtain ⟨row, hrow, hx⟩ := (bind_eq_ok _ _ _).mp hx
      try dsimp only at hx
      obtain ⟨o, ho, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok e hz he => ?_, by dsimp only; omega⟩
      dsimp only at hz hok
      obtain ⟨_, hrv⟩ := slice_index_ok hrow
      have here : ok1 = true ∧ ∃ key i, ∃ hi : i < table.val.length,
          o = some key ∧ (table.val[i]'hi).1 = key ∧ (table.val[i]'hi).2.val = k.val := by
        cases o with
        | none => cases Result.ok_injective hok2; cases hok
        | some key =>
          obtain ⟨i, hi, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          split at hok2
          · rename_i hilt
            rw [slice_len] at hilt
            obtain ⟨⟨c, d⟩, hcd, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            try dsimp only at hok2
            obtain ⟨i4, hi4, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            split at hok2
            · rename_i heq
              cases Result.ok_injective hok2
              refine ⟨hok, key, i.val, hilt, rfl, find_index_hit hi hilt, ?_⟩
              obtain ⟨_, hcv⟩ := slice_index_ok hcd
              have e2 := congrArg Prod.snd hcv
              simp only at e2
              have := cast_u32_usize d
              simp only [lift] at hi4
              cases Result.ok_injective hi4
              rw [← e2, ← this, heq]
            · cases Result.ok_injective hok2; cases hok
          · cases Result.ok_injective hok2; cases hok
      obtain ⟨hok1, key, i, hi, rfl, hkey, hidx⟩ := here
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | rfl
      · exact hinv hok1 e hz he
      · refine ⟨key, i, hi, ?_, hkey, hidx⟩
        rw [← ho, hrv]
    · cases Result.ok_injective hx

/-- `names_found` answers `true`: the row the table holds for `want`'s packed names is `want`. -/
theorem names_found_true {exports : Slice (U32 × U32 × U32 × ssa.FuncId)} {table : Slice (U64 × U32)}
    {mg fg ar : U32} {fid : ssa.FuncId} (h : names_found exports table (mg, fg, ar, fid) = ok true) :
    ∃ key i, ∃ hi : i < table.val.length, ∃ he : (table.val[i]'hi).2.val < exports.val.length,
      packed_mfa mg fg ar = ok (some key) ∧ (table.val[i]'hi).1 = key ∧
      exports.val[(table.val[i]'hi).2.val]'he = (mg, fg, ar, fid) := by
  unfold names_found at h
  dsimp only at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => cases Result.ok_injective h
  | some key =>
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i hilt
      rw [slice_len] at hilt
      obtain ⟨⟨c, d⟩, hcd, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hi3
      cases Result.ok_injective hi3
      split at h
      · rename_i hdlt
        rw [slice_len, cast_u32_usize] at hdlt
        obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [lift] at hi5
        cases Result.ok_injective hi5
        obtain ⟨t, ht, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, hcv⟩ := slice_index_ok hcd
        have e2 := congrArg Prod.snd hcv
        simp only at e2
        have hd : (table.val[i.val]'hilt).2.val = d.val := by rw [← e2]
        refine ⟨key, i.val, hilt, by rw [hd]; exact hdlt, rfl, find_index_hit hi hilt, ?_⟩
        obtain ⟨_, htv⟩ := slice_index_ok ht
        obtain ⟨m, f, a, id⟩ := t
        dsimp only at h
        split at h
        · split at h
          · split at h
            · rename_i hm hf ha
              have hid : id = fid := by simpa using Result.ok_injective h
              subst hm hf ha hid
              rw [htv]
              congr 1
              rw [hd, cast_u32_usize]
            · cases Result.ok_injective h
          · cases Result.ok_injective h
        · cases Result.ok_injective h
      · cases Result.ok_injective h
    · cases Result.ok_injective h

/-- `import_exported` answers `true` on a direct import: its global names are found at a row
equal to them with its function. -/
theorem import_exported_true {prog : beam.BeamProgram} {mods : Slice ssa.program.ModCtx}
    {mi t : Usize} {exports : Slice (U32 × U32 × U32 × ssa.FuncId)} {table : Slice (U64 × U32)}
    (h : import_exported prog mods mi t exports table = ok true)
    {mc : ssa.program.ModCtx} (hmc : mods.val[mi.val]? = some mc)
    {fid : ssa.FuncId} (hd : mc.imports.val[t.val]? = some (.Direct fid)) :
    ∃ (e : beam.ImportEntry) (m : beam.BeamModule) (mg fg : U32),
      prog.modules.val[mi.val]? = some m ∧ m.imports.val[t.val]? = some e ∧
      mc.atom_map.val[e.mod_atom.val]? = some mg ∧ mc.atom_map.val[e.fun_atom.val]? = some fg ∧
      names_found exports table (mg, fg, e.arity, fid) = ok true := by
  unfold import_exported at h
  obtain ⟨mc', hmc', h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, hmcv⟩ := slice_index_ok hmc'
  have emc : mc' = mc := by
    rw [hmcv]; exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hmc)
  subst emc
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, hcv⟩ := vec_index_ok hc
  have ec : c = .Direct fid := by
    rw [hcv]; exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hd)
  subst ec
  dsimp only at h
  split at h
  · rename_i hmi
    rw [vec_len] at hmi
    obtain ⟨bm, hbm, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, hbmv⟩ := vec_index_ok hbm
    split at h
    · rename_i htl
      rw [vec_len] at htl
      obtain ⟨im, him, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, himv⟩ := vec_index_ok him
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      simp only [lift] at hi2
      cases Result.ok_injective hi2
      split at h
      · rename_i hma
        rw [vec_len, cast_u32_usize] at hma
        obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [lift] at hi4
        cases Result.ok_injective hi4
        split at h
        · rename_i hfa
          rw [vec_len, cast_u32_usize] at hfa
          obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
          simp only [lift] at hi6
          cases Result.ok_injective hi6
          obtain ⟨mg, hmg, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, hmgv⟩ := vec_index_ok hmg
          obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
          simp only [lift] at hi8
          cases Result.ok_injective hi8
          obtain ⟨fg, hfg, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, hfgv⟩ := vec_index_ok hfg
          refine ⟨im, bm, mg, fg, ?_, ?_, ?_, ?_, h⟩
          · rw [hbmv]; exact List.getElem?_eq_getElem _
          · rw [himv]; exact List.getElem?_eq_getElem _
          · rw [hmgv]; simp only [cast_u32_usize]; exact List.getElem?_eq_getElem _
          · rw [hfgv]; simp only [cast_u32_usize]; exact List.getElem?_eq_getElem _
        · cases Result.ok_injective h
      · cases Result.ok_injective h
    · cases Result.ok_injective h
  · cases Result.ok_injective h

/-- The nested import loops answering `true`: every import of every module passed
`import_exported`. -/
theorem direct_loops_true {prog : beam.BeamProgram} {mods : Slice ssa.program.ModCtx}
    {exports : Slice (U32 × U32 × U32 × ssa.FuncId)} {table : alloc.vec.Vec (U64 × U32)}
    (h : direct_imports_exported_loop0 prog mods exports table true 0#usize = ok true) :
    ∀ (mi t : Usize) (mc : ssa.program.ModCtx), mods.val[mi.val]? = some mc →
      t.val < mc.imports.val.length →
      import_exported prog mods mi t exports (alloc.vec.Vec.deref table) = ok true := by
  -- the inner loop over `t` for a fixed module
  have inner : ∀ (mi : Usize) ok0 (mc : ssa.program.ModCtx), mods.val[mi.val]? = some mc →
      direct_imports_exported_loop0_loop0 prog mods exports table ok0 mi 0#usize = ok true →
      ok0 = true ∧ ∀ (t : Usize), t.val < mc.imports.val.length →
        import_exported prog mods mi t exports (alloc.vec.Vec.deref table) = ok true := by
    intro mi ok0 mc hmc hl
    unfold direct_imports_exported_loop0_loop0 at hl
    refine loop_ind _ (fun (z : Bool × Usize) => mc.imports.val.length - z.2.val)
      (fun z => z.1 = true → ok0 = true ∧ ∀ (t : Usize), t.val < z.2.val →
        import_exported prog mods mi t exports (alloc.vec.Vec.deref table) = ok true)
      (fun y => y = true → ok0 = true ∧ ∀ (t : Usize), t.val < mc.imports.val.length →
        import_exported prog mods mi t exports (alloc.vec.Vec.deref table) = ok true) ?_
      (ok0, 0#usize) true (fun h0 => ⟨h0, fun t ht => absurd ht (by simp)⟩) hl rfl
    rintro ⟨ok1, k⟩ hinv
    dsimp only at hinv
    dsimp only
    simp only [direct_imports_exported_loop0_loop0.body]
    obtain ⟨mc', hmc', hmcv⟩ : ∃ mc', Slice.index_usize mods mi = ok mc' ∧ mc' = mc := by
      refine ⟨mc, ?_, rfl⟩
      unfold Slice.index_usize
      have : mods[mi]? = mods.val[mi.val]? := rfl
      rw [this, hmc]; rfl
    subst hmcv
    rw [hmc', bind_ok]
    constructor
    · intro y hy hyt
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        rw [vec_len] at hge
        obtain ⟨h0, all⟩ := hinv hyt
        exact ⟨h0, fun t ht => all t (by omega)⟩
    · intro x' hx
      split at hx
      · rename_i hlt
        rw [vec_len] at hlt
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hk1v := add1_ok _ _ hk1
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        refine ⟨fun hok => ?_, by dsimp only; omega⟩
        simp only [Bool.and_eq_true] at hok
        obtain ⟨h0, all⟩ := hinv hok.1
        refine ⟨h0, fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ ht) with ht | ht
        · exact all t ht
        · have : t = k := UScalar.eq_of_val_eq ht
          subst this
          rw [hb, hok.2]
      · cases Result.ok_injective hx
  unfold direct_imports_exported_loop0 at h
  refine loop_ind _ (fun (z : Bool × Usize) => mods.val.length - z.2.val)
    (fun z => z.1 = true → ∀ (mi t : Usize) (mc : ssa.program.ModCtx), mi.val < z.2.val →
      mods.val[mi.val]? = some mc → t.val < mc.imports.val.length →
      import_exported prog mods mi t exports (alloc.vec.Vec.deref table) = ok true)
    (fun y => y = true → ∀ (mi t : Usize) (mc : ssa.program.ModCtx), mods.val[mi.val]? = some mc →
      t.val < mc.imports.val.length →
      import_exported prog mods mi t exports (alloc.vec.Vec.deref table) = ok true) ?_
    (true, 0#usize) true (fun _ mi t mc hz => absurd hz (by simp)) h rfl
  rintro ⟨ok1, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [direct_imports_exported_loop0.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      rw [slice_len] at hge
      intro mi t mc hmc ht
      have hmi : mi.val < mods.val.length := (List.getElem?_eq_some_iff.mp hmc).1
      exact hinv hyt mi t mc (by omega) hmc ht
  · intro x' hx
    split at hx
    · rename_i hlt
      rw [slice_len] at hlt
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok mi t mc hz hmc ht => ?_, by dsimp only; omega⟩
      dsimp only at hok hz
      subst hok
      obtain ⟨h0, all⟩ := inner k ok1 mods.val[k.val] (List.getElem?_eq_getElem hlt) hok2
      rcases Nat.lt_succ_iff_lt_or_eq.mp (hk1v ▸ hz) with hz | hz
      · exact hinv h0 mi t mc hz hmc ht
      · have : mi = k := UScalar.eq_of_val_eq hz
        subst this
        have emc : mods.val[mi.val] = mc :=
          Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hmc)
        subst emc
        exact all t ht
    · cases Result.ok_injective hx

/-- The first-match reading of a list: when some element answers `b` and every answer is `b`,
`findSome?` answers `b`. -/
private theorem findSome?_of_unique {α β} (l : List α) (f : α → Option β) (b : β)
    (ex : ∃ x ∈ l, f x = some b) (uniq : ∀ x ∈ l, ∀ y, f x = some y → y = b) :
    l.findSome? f = some b := by
  induction l with
  | nil => obtain ⟨_, hx, _⟩ := ex; cases hx
  | cons x xs ih =>
    rw [List.findSome?_cons]
    cases hfx : f x with
    | some y => simp only; rw [uniq x (by simp) y hfx]
    | none =>
      simp only
      apply ih
      · obtain ⟨z, hz, hfz⟩ := ex
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [hfx] at hfz; cases hfz
        · exact ⟨z, hz, hfz⟩
      · intro z hz y hy; exact uniq z (by simp [hz]) y hy

/-- **The check's meaning**: `direct_imports_exported` answering `true` makes every direct import
the first-match export of its global names. -/
theorem direct_imports_exported_true {prog : beam.BeamProgram} {mods : Slice ssa.program.ModCtx}
    {exports : Slice (U32 × U32 × U32 × ssa.FuncId)}
    (h : direct_imports_exported prog mods exports = ok true) :
    ∀ (k : Nat) (m : beam.BeamModule) (mc : ssa.program.ModCtx),
      prog.modules.val[k]? = some m → mods.val[k]? = some mc →
      ∀ (t : Nat) (fid : ssa.FuncId), mc.imports.val[t]? = some (.Direct fid) →
        ∃ (e : beam.ImportEntry) (mg fg : U32), m.imports.val[t]? = some e ∧
          mc.atom_map.val[e.mod_atom.val]? = some mg ∧ mc.atom_map.val[e.fun_atom.val]? = some fg ∧
          exports.val.findSome? (fun (modAtom, funAtom, arity, id) =>
            if modAtom.val = mg.val ∧ funAtom.val = fg.val ∧ arity.val = e.arity.val then some id
            else none) = some fid := by
  unfold direct_imports_exported at h
  obtain ⟨o, _, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => cases Result.ok_injective h
  | some tbl =>
    dsimp only at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b
    case false => simp at h
    simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1
    case false => simp at h
    simp only [↓reduceIte] at h
    have loops := direct_loops_true h
    have rows := rows_in_table_true hb1
    intro k m mc hm hmc t fid hd
    have hk : k < mods.val.length := (List.getElem?_eq_some_iff.mp hmc).1
    have ht : t < mc.imports.val.length := (List.getElem?_eq_some_iff.mp hd).1
    have hkU : k ≤ Usize.max := by
      have := (List.getElem?_eq_some_iff.mp hmc).1
      have := mods.property
      scalar_tac
    have htU : t ≤ Usize.max := by
      have := mc.imports.property
      scalar_tac
    let ki : Usize := ⟨BitVec.ofNat _ k⟩
    let ti : Usize := ⟨BitVec.ofNat _ t⟩
    have hki : ki.val = k := by
      simp only [ki, UScalar.val]; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; scalar_tac
    have hti : ti.val = t := by
      simp only [ti, UScalar.val]; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; scalar_tac
    have one := loops ki ti mc (by rw [hki]; exact hmc) (by rw [hti]; exact ht)
    obtain ⟨e, m', mg, fg, hm', he, hmg, hfg, found⟩ :=
      import_exported_true one (by rw [hki]; exact hmc) (by rw [hti]; exact hd)
    rw [hki] at hm'
    rw [hti] at he
    have em : m' = m := Option.some.inj (hm'.symm.trans hm)
    subst em
    refine ⟨e, mg, fg, he, hmg, hfg, ?_⟩
    obtain ⟨key, i, hi, hidx, hkey, hik, hrow⟩ := names_found_true found
    apply findSome?_of_unique
    · exact ⟨_, List.getElem_mem hidx, by rw [hrow]; simp⟩
    · intro x hx y hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨key', i', hi', hpack, hkey', hidx'⟩ := rows j hj
      generalize hxj : exports.val[j] = x at hy hpack
      obtain ⟨xm, xf, xa, xid⟩ := x
      dsimp only at hy hpack
      split at hy
      · rename_i hnames
        obtain ⟨h1, h2, h3⟩ := hnames
        have e1 : xm = mg := UScalar.eq_of_val_eq h1
        have e2 : xf = fg := UScalar.eq_of_val_eq h2
        have e3 : xa = e.arity := UScalar.eq_of_val_eq h3
        subst e1 e2 e3
        cases Option.some.inj hy
        rw [hkey] at hpack
        cases Option.some.inj (Result.ok_injective hpack)
        have same : i' = i := strictly_increasing_unique hb hi' hi (by rw [hkey', hik])
        subst same
        have : j = (tbl.val[i']'hi).2.val := by rw [hidx']
        subst this
        rw [hrow] at hxj
        simp only [Prod.mk.injEq] at hxj
        exact hxj.2.2.2.symm
      · cases hy

/-- Every direct import of the lifted program is the first-match export (`exportId`) of its global
names: the reading of a direct call by name agrees with the lifter's resolution. -/
def DirectImportsExported {core : ssa.SsaProgram} (real : LiftHopGeneric.RealLift core) : Prop :=
  ∀ (k : Nat) (m : beam.BeamModule) (mc : ssa.program.ModCtx),
    real.beam.modules.val[k]? = some m → real.plan.ctx.mods.val[k]? = some mc →
    ∀ (t : Nat) (fid : ssa.FuncId), mc.imports.val[t]? = some (.Direct fid) →
      ∃ (e : beam.ImportEntry) (mg fg : U32), m.imports.val[t]? = some e ∧
        mc.atom_map.val[e.mod_atom.val]? = some mg ∧ mc.atom_map.val[e.fun_atom.val]? = some fg ∧
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink core).exportId mg.val fg.val e.arity.val =
          some fid

/-- **`DirectImportsExported`** holds for every accepted lift (`direct_imports_exported` in
`program_tables`, every build mode). -/
theorem directImports_of_lift {core : ssa.SsaProgram} (real : LiftHopGeneric.RealLift core) :
    DirectImportsExported real := by
  obtain ⟨plan, prepared, direct⟩ := Sim.BeamToSsa.LiftProgram.lift_program_direct real.lifts
  have eplan : plan = real.plan := by
    have := prepared.symm.trans real.prepares
    simp only [ok.injEq, core.result.Result.Ok.injEq] at this
    exact this
  subst eplan
  intro k m mc hm hmc t fid hd
  obtain ⟨e, mg, fg, he, hmg, hfg, found⟩ := direct_imports_exported_true direct k m mc hm hmc t fid hd
  refine ⟨e, mg, fg, he, hmg, hfg, ?_⟩
  rw [BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink_exportId]
  exact found

end BeamcProofs.Top.DirectImports
