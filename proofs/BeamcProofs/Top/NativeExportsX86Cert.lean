import BeamcProofs.Top.NativeOpFactsX86Cert
import BeamcProofs.Top.NativeInstX86Of
import BeamcProofs.Top.OrchAtoms

/-!
# K2's block 2 from the certified validator (owner Front B)

`instX86`'s layout fields about entries, from `verify_encoded_layout_certified` accepting:

* `xentries_of_certified`: `XEntriesDistinct out n` (every function's x-entry is a `u32`, and no
  two functions share one: the certified build's `xentries_certified` check, lead ruling 12-13 (B));
* `exportsAtEntries_of_certified`: every entry of the export table the runtime reads
  (`Image.ofProgram out`, `exportRows` at `beamc_export_table`) is some function's x-entry
  (`meta::export_rows` checks each row's x-entry word against `out.funcs[g].xentry`).
-/

namespace BeamcProofs.Top.ExportsX86Cert

open Aeneas Aeneas.Std Result ControlFlow
open beamc_core BeamcProofs BeamcProofs.Sim BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcProofs.Sim.VerifyX86 (uadd_val)
open BeamcProofs.Top (XEntriesDistinct x86XEntryOf exportRows rdLe32)

/-! ## `xentries` -/

/-- **`InstX86Layout.xentries` from the certified validator.** -/
theorem xentries_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets))) :
    XEntriesDistinct out mp.functions.val.length := by
  obtain ⟨-, hinj⟩ := BeamcProofs.EncodeVerify.Certified.verify_certified_xentries mp out w _ h
  obtain ⟨w', hl⟩ := BeamcProofs.Top.Orch.certified_layout mp out w _ h
  have hlen := OpFactsX86Cert.layout_funcs_len hl
  have hx : ∀ g, g < mp.functions.val.length → ∃ f, out.funcs.val[g]? = some f ∧
      x86XEntryOf out g = f.xentry.val := by
    intro g hg
    have hg' : g < out.funcs.val.length := by omega
    exact ⟨_, List.getElem?_eq_getElem hg', by simp [x86XEntryOf, List.getElem?_eq_getElem hg']⟩
  refine ⟨fun g hg => ?_, fun g g' hg hg' he => ?_⟩
  · obtain ⟨f, -, hf⟩ := hx g hg
    have := f.xentry.hmax
    rw [hf]; simp [U32.max] at this ⊢; omega
  · obtain ⟨f, hf, hfe⟩ := hx g hg
    obtain ⟨f', hf', hfe'⟩ := hx g' hg'
    exact hinj g g' f f' hf hf' (UScalar.eq_of_val_eq (by omega))

/-! ## The export table -/

/-- `meta::check` accepting: its `check_exports` accepted. -/
theorem meta_check_exports (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (a : Slice Std.U32) (b : Slice Std.Usize) (e : encode.verify.Entries)
    (h : encode.verify.meta.check prog out a b e = ok (.Ok ())) :
    encode.verify.meta.check_exports prog out e = ok (.Ok ()) := by
  unfold encode.verify.meta.check at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sm, ln, runOk, s, s1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases runOk
  · exfalso
    cases Result.ok_injective h
  · try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases r1 with v1 | e1
    rotate_left
    · exfalso
      have := Result.ok_injective ((BeamcProofs.Top.Orch.branch_err e1).symm.trans hcf1)
      subst this
      simp [bind_ok, BeamcProofs.Top.Orch.residual_err] at h
    have := Result.ok_injective ((BeamcProofs.Top.Orch.branch_ok v1).symm.trans hcf1)
    subst this
    try dsimp only at h
    obtain ⟨r2, hr2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases r2 with v2 | e2
    rotate_left
    · exfalso
      have := Result.ok_injective ((BeamcProofs.Top.Orch.branch_err e2).symm.trans hcf2)
      subst this
      simp [bind_ok, BeamcProofs.Top.Orch.residual_err] at h
    have := Result.ok_injective ((BeamcProofs.Top.Orch.branch_ok v2).symm.trans hcf2)
    subst this
    try dsimp only at h
    obtain ⟨r3, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf3, hcf3, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases r3 with v3 | e3
    rotate_left
    · exfalso
      have := Result.ok_injective ((BeamcProofs.Top.Orch.branch_err e3).symm.trans hcf3)
      subst this
      simp [bind_ok, BeamcProofs.Top.Orch.residual_err] at h
    cases v3
    exact hr3

/-- Little-endian bytes of `v` read back as a number. -/
theorem rdLe32_of_rd32 {s : Slice Std.U8} {p : Std.Usize} {v : Std.U32}
    (h : encode.verify.rd32 s p = ok (some v)) : rdLe32 s.val p.val = some v.val := by
  obtain ⟨-, hb⟩ := BeamcProofs.Sim.VerifyEnvPrim.rd32_spec h
  have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
  simp only [Nat.add_zero] at h0
  unfold rdLe32
  rw [h0, h1, h2, h3]
  simp only [le32, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_eq_bind,
    Option.some_bind, Option.pure_def, Option.some.injEq]
  have hv := v.hmax
  simp only [UScalar.val, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight] at hv ⊢
  simp only [U32.max] at hv
  omega

theorem mem_of_mapM_some {α β} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hy
  | a :: l, r, h, y, hy => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind] at h
    rcases hb : f a with _ | b
    · rw [hb] at h; simp at h
    rw [hb] at h
    simp only [Option.some_bind] at h
    rcases hbs : l.mapM f with _ | bs
    · rw [hbs] at h; simp at h
    rw [hbs] at h
    simp only [Option.some_bind, Option.pure_def, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self .., hb⟩
    · obtain ⟨x, hx, hfx⟩ := mem_of_mapM_some hbs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- The rows `exportRows` reads: `n` of them, the `k`-th x-entry word at `8 + 24k + 20`. -/
theorem exportRows_mem {t : List Std.U8} {rows : List (Nat × Nat × Nat × Nat)}
    (h : exportRows t = some rows) {r} (hr : r ∈ rows) :
    ∃ n k, rdLe32 t 0 = some n ∧ k < n ∧ rdLe32 t (8 + 24 * k + 20) = some r.2.2.2 := by
  unfold exportRows at h
  simp only [Option.bind_eq_bind] at h
  rcases hn : rdLe32 t 0 with _ | n
  · rw [hn] at h; simp at h
  rw [hn] at h
  simp only [Option.some_bind] at h
  obtain ⟨k, hk, hrk⟩ := mem_of_mapM_some h r hr
  refine ⟨n, k, rfl, List.mem_range.mp hk, ?_⟩
  simp only [Option.bind_eq_bind] at hrk
  rcases h1 : rdLe32 t (8 + 24 * k) with _ | m <;> rw [h1] at hrk <;> simp only [Option.none_bind,
    Option.some_bind, reduceCtorEq] at hrk
  rcases h2 : rdLe32 t (8 + 24 * k + 4) with _ | f <;> rw [h2] at hrk <;> simp only [Option.none_bind,
    Option.some_bind, reduceCtorEq] at hrk
  rcases h3 : rdLe32 t (8 + 24 * k + 8) with _ | a <;> rw [h3] at hrk <;> simp only [Option.none_bind,
    Option.some_bind, reduceCtorEq] at hrk
  rcases h4 : rdLe32 t (8 + 24 * k + 20) with _ | x <;> rw [h4] at hrk <;> simp only [Option.none_bind,
    Option.some_bind, reduceCtorEq, Option.pure_def, Option.some.injEq] at hrk
  subst hrk
  rfl

/-- What `export_rows` checks of row `k` of the table `t`: its x-entry word is function `g`'s
x-entry, for a function `g` of `out`. -/
def RowOk (out : encode.CompiledProgram) (t : Slice Std.U8) (k : Nat) : Prop :=
  ∃ g f, out.funcs.val[g]? = some f ∧ rdLe32 t.val (8 + 24 * k + 20) = some f.xentry.val

set_option hygiene false in
/-- In `hdo`, a branch that yields `(out, false)`. -/
macro "rowfalse" : tactic => `(tactic| (
    have hq := Result.ok_injective hdo
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨rfl, fun hh => by cases hh⟩))

theorem export_rows_loop2_ok (v : alloc.vec.Vec mach.PhysMachFunction)
    (v1 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32 × ssa.FuncId))
    (t : Slice Std.U8) (cabi : Slice Std.U32) (n nf : Std.Usize)
    (by_arity by_mf : alloc.vec.Vec Std.U32) (out0 : encode.CompiledProgram) :
    ∀ x y, (fun (z : encode.CompiledProgram × Bool × Std.Usize) => z.1 = out0 ∧
        (z.2.1 = true → ∀ k, k < z.2.2.val → RowOk out0 t k)) x →
      loop (fun (z : encode.CompiledProgram × Bool × Std.Usize) =>
        encode.verify.meta.export_rows_loop2.body v v1 t cabi n nf by_arity by_mf z.1 z.2.1 z.2.2) x
        = ok y →
      y = true → ∀ k, k < n.val → RowOk out0 t k := by
  refine BeamcProofs.Ssa.loop_ind _ (fun z => n.val - z.2.2.val) _ _ ?_
  rintro ⟨out1, ok1, k⟩ ⟨hout, hinv⟩
  dsimp only at hout hinv
  subst hout
  simp only [encode.verify.meta.export_rows_loop2.body]
  constructor
  · intro y hy hyt
    split at hy
    · simp only [lift, bind_ok] at hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨⟨_, _, _, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨⟨_, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro j hj
      exact hinv hyt j (by have : ¬ k.val < n.val := hge; omega)
  · intro x' hx
    split at hx
    · rename_i hlt
      simp only [lift, bind_ok] at hx
      obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨⟨m, f, ar, fid⟩, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hok21 : ok2 = true → ok1 = true := by
        intro ht
        split at hok2
        · obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨⟨pm, pf, par, _⟩, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          dsimp only at hok2
          split at hok2
          · split at hok2
            · split at hok2
              · have := Result.ok_injective hok2; subst this; cases ht
              · have := Result.ok_injective hok2; subst this; exact ht
            · have := Result.ok_injective hok2; subst this; exact ht
          · have := Result.ok_injective hok2; subst this; exact ht
        · have := Result.ok_injective hok2; subst this; exact ht
      obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨row, hrow, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨⟨out2, ok3⟩, hdo, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := BeamcProofs.Ssa.add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      have hi3v : i3.val = 24 * k.val := by
        have := UScalar.mul_equiv 24#usize k
        rw [hi3] at this; simp at this; omega
      have hrowv := uadd_val hrow
      -- the row check
      have hrowok : out2 = out1 ∧ (ok3 = true → ok2 = true ∧ RowOk out1 t k.val) := by
        split at hdo
        · rowfalse
        obtain ⟨o, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨b, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        split at hdo
        · rowfalse
        obtain ⟨_, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨_, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨_, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        split at hdo
        · rowfalse
        obtain ⟨_, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨_, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨_, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        split at hdo
        · rowfalse
        obtain ⟨_, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨_, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨cf, hcf, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨_, -, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨b4, hb4, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        have hq := Result.ok_injective hdo
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        refine ⟨rfl, fun hb4t => ?_⟩
        obtain ⟨hgl, hcfv⟩ := vidx_ok _ _ _ hcf
        split at hb4
        · cases Result.ok_injective hb4; cases hb4t
        obtain ⟨_, -, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
        obtain ⟨_, -, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
        obtain ⟨_, -, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
        obtain ⟨_, -, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
        split at hb4
        · cases Result.ok_injective hb4; cases hb4t
        obtain ⟨i9, hi9, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
        obtain ⟨o5, ho5, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
        obtain ⟨b6, hb6, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
        split at hb4
        · cases Result.ok_injective hb4; cases hb4t
        rename_i hb6f
        have hb6f' : b6 = false := by simpa using hb6f
        subst hb6f'
        have ho5v := BeamcProofs.Sim.VerifyLocalX86.opt_u32_ne_false hb6
        subst ho5v
        have hi9v := uadd_val hi9
        have hrd := rdLe32_of_rd32 ho5
        have hok2t : ok2 = true := by
          obtain ⟨_, -, hb4⟩ := (bind_eq_ok _ _ _).mp hb4
          split at hb4
          · split at hb4
            · cases Result.ok_injective hb4; cases hb4t
            · cases Result.ok_injective hb4; exact hb4t
          · cases Result.ok_injective hb4; exact hb4t
        refine ⟨hok2t, _, cf, ?_, ?_⟩
        · rw [hcfv]; exact List.getElem?_eq_getElem hgl
        · rw [← hrd, hi9v, hrowv, hi3v]; simp
      obtain ⟨rfl, hrow3⟩ := hrowok
      refine ⟨⟨rfl, fun hok3 j hj => ?_⟩, by simp only; omega⟩
      obtain ⟨hok2t, hrk⟩ := hrow3 hok3
      rw [hk1v] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hinv (hok21 hok2t) j hj
      · exact hrk
    · cases Result.ok_injective hx

/-- `export_rows` accepting: the table's count word `N` (at most the export count) and every row
`k < N` is `RowOk`. -/
theorem export_rows_ok {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {t : Slice Std.U8} {cabi : Slice Std.U32}
    (h : encode.verify.meta.export_rows prog out t cabi = ok (.Ok ())) :
    ∃ N, rdLe32 t.val 0 = some N ∧ ∀ k, k < N → RowOk out t k := by
  unfold encode.verify.meta.export_rows at h
  simp only [lift, bind_ok] at h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  rename_i hbf
  have hbf' : b = false := by simpa using hbf
  subst hbf'
  have hov := BeamcProofs.Sim.VerifyLocalX86.opt_u32_ne_false hb
  subst hov
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok1, hok1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  rename_i hok1t
  have hrows := export_rows_loop2_ok _ _ t cabi _ _ _ _ out (out, true, 0#usize) ok1
    ⟨rfl, fun _ k hk => by simp at hk⟩ hok1 (by simpa using hok1t)
  refine ⟨_, rdLe32_of_rd32 ho, fun k hk => hrows k ?_⟩
  have : (UScalar.cast .U32 (alloc.vec.Vec.len prog.exports)).val ≤
      (alloc.vec.Vec.len prog.exports).val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
  omega

/-- `check_exports` accepting: the export table symbol's range `[a, b)` of `.rodata`, read as
`t`, passed `export_rows`. -/
theorem check_exports_ok {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {e : encode.verify.Entries}
    (h : encode.verify.meta.check_exports prog out e = ok (.Ok ())) :
    ∃ (a b : Std.Usize) (t : Slice Std.U8) (cabi : Slice Std.U32),
      encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok (a, b)) ∧
      t.val = (out.rodata.val.drop a.val).take (b.val - a.val) ∧
      encode.verify.meta.export_rows prog out t cabi = ok (.Ok ()) := by
  unfold encode.verify.meta.check_exports at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with ab | e1
  rotate_left
  · exfalso
    have := Result.ok_injective ((BeamcProofs.Top.Orch.branch_err e1).symm.trans hcf)
    subst this
    simp [bind_ok, BeamcProofs.Top.Orch.residual_err] at h
  have := Result.ok_injective ((BeamcProofs.Top.Orch.branch_ok ab).symm.trans hcf)
  subst this
  obtain ⟨a, b⟩ := ab
  dsimp only at h
  obtain ⟨cabi, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨t, ht, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨a, b, t, _, hr, ?_, h⟩
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at ht
  split at ht
  · have ht' := Result.ok_injective ht
    rw [← ht']
    rfl
  · cases ht

/-- **`InstX86Layout.exportsAtEntries` from the certified validator**, for the image read from the
validated output (`Image.ofProgram out`): every export's entry is some function's x-entry. -/
theorem exportsAtEntries_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets))) :
    ∀ m f a e, (BeamcProofs.Top.Image.ofProgram out).entries m f a = some e →
      ∃ g, g < mp.functions.val.length ∧
        BitVec.ofNat 64 e = BitVec.ofNat 64 (x86XEntryOf out g) := by
  obtain ⟨w', hl⟩ := BeamcProofs.Top.Orch.certified_layout mp out w _ h
  have hlen := OpFactsX86Cert.layout_funcs_len hl
  obtain ⟨ca, cb, ce, hmeta⟩ := BeamcProofs.Top.Orch.verify_encoded_layout_meta mp out w' _ hl
  obtain ⟨a, b, t, cabi, htab, htv, hrows⟩ := check_exports_ok (meta_check_exports _ _ _ _ _ hmeta)
  obtain ⟨N, hN, hrow⟩ := export_rows_ok hrows
  intro m f ar e he
  simp only [BeamcProofs.Top.Image.ofProgram, BeamcProofs.Top.Image.ofCompiled, BeamcProofs.Top.CompiledTables.ofProgram] at he
  have hex : ∃ ab : Std.Usize × Std.Usize,
      encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab) := ⟨(a, b), htab⟩
  rw [dif_pos hex] at he
  have hch : hex.choose = (a, b) := by
    have := hex.choose_spec
    rw [htab] at this
    exact (core.result.Result.Ok.inj (Result.ok_injective this)).symm
  rw [hch] at he
  dsimp only at he
  rw [← htv] at he
  rcases hrs : exportRows t.val with _ | rows
  · rw [hrs] at he; simp at he
  rw [hrs] at he
  simp only [Option.getD_some, Option.bind_eq_some_iff] at he
  obtain ⟨row, hfind, hrowe⟩ := he
  have hmem := List.mem_of_find?_eq_some hfind
  obtain ⟨N', k, hN', hk, hx⟩ := exportRows_mem hrs hmem
  rw [hN] at hN'
  cases Option.some.inj hN'
  obtain ⟨g, fn, hg, hgx⟩ := hrow k hk
  rw [hx] at hgx
  have hxe := Option.some.inj hgx
  have hgl := (List.getElem?_eq_some_iff.mp hg).1
  refine ⟨g, by omega, ?_⟩
  split at hrowe
  · cases hrowe
  · cases Option.some.inj hrowe
    congr 1
    rw [hxe]
    simp [x86XEntryOf, hg]

end BeamcProofs.Top.ExportsX86Cert
