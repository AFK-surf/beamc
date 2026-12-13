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

/-- **Every selected function has an x-entry** (`x86XEntryOf out g ≠ 0`): the stub at it is the one
`x86_entry` checked (its `xe != 0` branch). -/
theorem xentry_ne_zero_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets))) :
    ∀ g, g < mp.functions.val.length → x86XEntryOf out g ≠ 0 := by
  obtain ⟨hnz, -⟩ := BeamcProofs.EncodeVerify.Certified.verify_certified_xentries mp out w _ h
  obtain ⟨w', hl⟩ := BeamcProofs.Top.Orch.certified_layout mp out w _ h
  have hlen := OpFactsX86Cert.layout_funcs_len hl
  intro g hg
  have hg' : g < out.funcs.val.length := by omega
  have := hnz g _ (List.getElem?_eq_getElem hg')
  simpa [x86XEntryOf, List.getElem?_eq_getElem hg'] using this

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
    obtain ⟨bs, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases bs
    · exfalso
      try simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    try simp only [↓reduceIte] at h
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
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1
    · exfalso
      try simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    try simp only [↓reduceIte] at h
    obtain ⟨i1, x2, hx⟩ : ∃ x0 x1, e.xret = (x0, x1) := ⟨_, _, rfl⟩
    simp only [hx, ↓reduceIte] at h
    by_cases hi : i1 = 0#u32
    · exfalso
      simp only [hi, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    have h2 : (if i1 = 0#u32 then _ else _) = ok (core.result.Result.Ok ()) := h
    rw [if_neg hi] at h2
    clear h
    have h := h2
    clear h2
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

theorem nat_le32 (n : Nat) (h : n < 2 ^ 32) :
    n % 256 + 256 * (n / 256 % 256) + 65536 * (n / 65536 % 256) + 16777216 * (n / 16777216 % 256) = n := by
  omega

theorem byte0 {w} (x : BitVec w) : (x.setWidth 8).toNat = x.toNat % 256 := by
  simp [BitVec.toNat_setWidth]

theorem byteK {w} (x : BitVec w) (k : Nat) :
    ((x >>> k).setWidth 8).toNat = x.toNat / 2 ^ k % 256 := by
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Little-endian bytes of `v` read back as a number. -/
theorem rdLe32_of_rd32 {s : Slice Std.U8} {p : Std.Usize} {v : Std.U32}
    (h : encode.verify.rd32 s p = ok (some v)) : rdLe32 s.val p.val = some v.val := by
  obtain ⟨-, hb⟩ := BeamcProofs.Sim.VerifyEnvPrim.rd32_spec h
  have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
  simp only [Nat.add_zero] at h0
  unfold rdLe32
  rw [h0, h1, h2, h3]
  simp only [Option.bind_eq_bind, le32, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.bind_some, Option.pure_def, Option.some.injEq]
  have hv : v.bv.toNat < 2 ^ 32 := by
    have := v.bv.isLt; simpa [UScalarTy.numBits] using this
  simp only [UScalar.val]
  rw [byte0, byteK, byteK, byteK]
  simp only [Nat.reducePow]
  exact nat_le32 _ hv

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
    simp only [Option.bind_some] at h
    rcases hbs : l.mapM f with _ | bs
    · rw [hbs] at h; simp at h
    rw [hbs] at h
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self .., hb⟩
    · obtain ⟨x, hx, hfx⟩ := mem_of_mapM_some hbs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- The rows `exportRows` reads: `n` of them, the `k`-th x-entry word at `8 + 24k + 20`. -/
theorem exportRows_mem {t : List Std.U8} {rows : List (Nat × Nat × Nat × Nat)}
    (h : exportRows t = some rows) {r} (hr : r ∈ rows) :
    ∃ n k, rdLe32 t 0 = some n ∧ k < n ∧ rdLe32 t (8 + 24 * k) = some r.1 ∧
      rdLe32 t (8 + 24 * k + 4) = some r.2.1 ∧ rdLe32 t (8 + 24 * k + 8) = some r.2.2.1 ∧
      rdLe32 t (8 + 24 * k + 20) = some r.2.2.2 := by
  unfold exportRows at h
  simp only [Option.bind_eq_bind] at h
  rcases hn : rdLe32 t 0 with _ | n
  · rw [hn] at h; simp at h
  rw [hn] at h
  simp only [Option.bind_some] at h
  obtain ⟨k, hk, hrk⟩ := mem_of_mapM_some h r hr
  refine ⟨n, k, rfl, List.mem_range.mp hk, ?_⟩
  try simp only [Option.bind_eq_bind] at hrk
  rcases h1 : rdLe32 t (8 + 24 * k) with _ | m <;> rw [h1] at hrk <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq] at hrk
  rcases h2 : rdLe32 t (8 + 24 * k + 4) with _ | f <;> rw [h2] at hrk <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq] at hrk
  rcases h3 : rdLe32 t (8 + 24 * k + 8) with _ | a <;> rw [h3] at hrk <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq] at hrk
  rcases h4 : rdLe32 t (8 + 24 * k + 20) with _ | x <;> rw [h4] at hrk <;> simp only [Option.bind_none,
    Option.bind_some, reduceCtorEq, Option.pure_def, Option.some.injEq] at hrk
  subst hrk
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | assumption

theorem ite_bool_ok {α} {b : Bool} {x y : Result α} {z : α}
    (h : (if b = true then x else y) = ok z) : (b = true ∧ x = ok z) ∨ (b = false ∧ y = ok z) := by
  cases b
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

theorem tail_ok2 {α} {x : Result α} {c : α → Prop} [DecidablePred c] {d : Prop} [Decidable d]
    {ok2 : Bool}
    (h : (do let p ← x; if c p then (if d then ok false else ok ok2) else ok ok2) = ok true) :
    ok2 = true := by
  obtain ⟨p, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hc : c p <;> by_cases hd : d <;> simp only [hc, hd, if_true, if_false] at h <;>
    first | (cases Result.ok_injective h; rfl) | exact (Result.ok_injective h) | cases Result.ok_injective h

theorem cast_u32_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  scalar_tac

/-- What `export_rows` checks of row `k` of the table `t`: its key words are those of an export
`(m, f, ar, fid)` of `exps` (the selected program's exports), and its x-entry word is the x-entry of
function `fid` of `out`. -/
def RowOk (exps : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId))
    (out : encode.CompiledProgram) (t : Slice Std.U8) (k : Nat) : Prop :=
  ∃ (idx : Nat) (m f ar : Std.U32) (fid : BeamcCore.Opt.ssa.FuncId) (cf : encode.CompiledFunc),
    exps.val[idx]? = some (m, f, ar, fid) ∧ out.funcs.val[fid.val]? = some cf ∧
    rdLe32 t.val (8 + 24 * k) = some m.val ∧ rdLe32 t.val (8 + 24 * k + 4) = some f.val ∧
    rdLe32 t.val (8 + 24 * k + 8) = some ar.val ∧
    rdLe32 t.val (8 + 24 * k + 20) = some cf.xentry.val

set_option hygiene false in
/-- In `hdo`, a branch that yields `(out, false)`. -/
macro "rowfalse" : tactic => `(tactic| (
    have hq := Result.ok_injective hdo
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨rfl, fun hh => by cases hh⟩))

theorem export_rows_loop2_ok (v : alloc.vec.Vec mach.PhysMachFunction)
    (v1 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId))
    (t : Slice Std.U8) (cabi : Slice Std.U32) (n nf : Std.Usize)
    (by_arity by_mf : alloc.vec.Vec Std.U32) (out0 : encode.CompiledProgram) :
    ∀ x y, (fun (z : encode.CompiledProgram × Bool × Std.Usize) => z.1 = out0 ∧
        (z.2.1 = true → ∀ k, k < z.2.2.val → RowOk v1 out0 t k)) x →
      loop (fun (z : encode.CompiledProgram × Bool × Std.Usize) =>
        encode.verify.meta.export_rows_loop2.body v v1 t cabi n nf by_arity by_mf z.1 z.2.1 z.2.2) x
        = ok y →
      y = true → ∀ k, k < n.val → RowOk v1 out0 t k := by
  refine BeamcProofs.Ssa.loop_ind _ (fun z => n.val - z.2.2.val) _ _ ?_
  rintro ⟨out1, ok1, k⟩ ⟨hout, hinv⟩
  try dsimp only at hout hinv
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
      obtain ⟨i2x, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨⟨m, f, ar, fid⟩, hidx, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hidxl, hidxv⟩ := vidx_ok _ _ _ hidx
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hok21 : ok2 = true → ok1 = true := by
        intro ht
        split at hok2
        · obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨tup, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨pm, pf, par, q⟩ := tup
          change (if pm = m then if pf = f then if par = ar then ok false else ok ok1 else ok ok1
            else ok ok1) = ok ok2 at hok2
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
        have a := UScalar.mul_equiv 24#usize k
        first
          | (rw [hi3] at a; simpa using a.2.1)
          | (change UScalar.mul 24#usize k = ok i3 at hi3; rw [hi3] at a; simpa using a.2.1)
      have hrowv := uadd_val hrow
      -- the row check
      have hrowok : out2 = out1 ∧ (ok3 = true → ok2 = true ∧ RowOk v1 out1 t k.val) := by
        split at hdo
        · rowfalse
        obtain ⟨o, ho, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨b, hb, hdb⟩ := (bind_eq_ok _ _ _).mp hdo
        clear hdo
        cases b
        rotate_left
        · simp only [eq_self_iff_true, ite_true, if_true] at hdb
          have hdo := hdb
          rowfalse
        simp only [Bool.false_eq_true, ite_false, if_false] at hdb
        have hdo := hdb
        clear hdb
        have hov := BeamcProofs.Sim.VerifyLocalX86.opt_u32_ne_false hb
        subst hov
        obtain ⟨i4, hi4, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨o1, ho1, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨b1, hb1, hdb⟩ := (bind_eq_ok _ _ _).mp hdo
        clear hdo
        cases b1
        rotate_left
        · simp only [eq_self_iff_true, ite_true, if_true] at hdb
          have hdo := hdb
          rowfalse
        simp only [Bool.false_eq_true, ite_false, if_false] at hdb
        have hdo := hdb
        clear hdb
        have ho1v := BeamcProofs.Sim.VerifyLocalX86.opt_u32_ne_false hb1
        subst ho1v
        obtain ⟨i5, hi5, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨o2, ho2, hdo⟩ := (bind_eq_ok _ _ _).mp hdo
        obtain ⟨b2, hb2, hdb⟩ := (bind_eq_ok _ _ _).mp hdo
        clear hdo
        cases b2
        rotate_left
        · simp only [eq_self_iff_true, ite_true, if_true] at hdb
          have hdo := hdb
          rowfalse
        simp only [Bool.false_eq_true, ite_false, if_false] at hdb
        have hdo := hdb
        clear hdb
        have ho2v := BeamcProofs.Sim.VerifyLocalX86.opt_u32_ne_false hb2
        subst ho2v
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
        obtain ⟨b6, hb6, hb4a⟩ := (bind_eq_ok _ _ _).mp hb4
        rcases ite_bool_ok hb4a with ⟨-, hb4b⟩ | ⟨hb6f, hb4b⟩
        · cases Result.ok_injective hb4b; cases hb4t
        subst hb6f
        have ho5v := BeamcProofs.Sim.VerifyLocalX86.opt_u32_ne_false hb6
        subst ho5v
        have hi9v := uadd_val hi9
        have hrd := rdLe32_of_rd32 ho5
        have hok2t : ok2 = true := tail_ok2 (hb4t ▸ hb4b)
        have hi4v := uadd_val hi4
        have hi5v := uadd_val hi5
        have hcast := cast_u32_val fid
        refine ⟨hok2t, (UScalar.cast .Usize i2x).val, m, f, ar, fid, cf, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hidxv]; exact List.getElem?_eq_getElem hidxl
        · rw [hcfv, ← hcast]; exact List.getElem?_eq_getElem hgl
        · rw [← rdLe32_of_rd32 ho, hrowv, hi3v]; simp
        · rw [← rdLe32_of_rd32 ho1, hi4v, hrowv, hi3v]; simp
        · rw [← rdLe32_of_rd32 ho2, hi5v, hrowv, hi3v]; simp
        · rw [← hrd, hi9v, hrowv, hi3v]; simp
      obtain ⟨rfl, hrow3⟩ := hrowok
      have hkn : k.val < n.val := hlt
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
    ∃ N, rdLe32 t.val 0 = some N ∧ ∀ k, k < N → RowOk prog.exports out t k := by
  unfold encode.verify.meta.export_rows at h
  simp only [lift, bind_ok] at h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h; cases Result.ok_injective h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h3⟩ := (bind_eq_ok _ _ _).mp h
  rcases ite_bool_ok h3 with ⟨-, h4⟩ | ⟨hbf, h4⟩
  · obtain ⟨_, -, h5⟩ := (bind_eq_ok _ _ _).mp h4; cases Result.ok_injective h5
  subst hbf
  have hov := BeamcProofs.Sim.VerifyLocalX86.opt_u32_ne_false hb
  subst hov
  obtain ⟨_, -, h6⟩ := (bind_eq_ok _ _ _).mp h4
  obtain ⟨b1, -, h7⟩ := (bind_eq_ok _ _ _).mp h6
  rcases ite_bool_ok h7 with ⟨-, h8⟩ | ⟨-, h8⟩
  · obtain ⟨_, -, h9⟩ := (bind_eq_ok _ _ _).mp h8; cases Result.ok_injective h9
  obtain ⟨_, -, h10⟩ := (bind_eq_ok _ _ _).mp h8
  obtain ⟨_, -, h11⟩ := (bind_eq_ok _ _ _).mp h10
  obtain ⟨_, -, h12⟩ := (bind_eq_ok _ _ _).mp h11
  obtain ⟨_, -, h13⟩ := (bind_eq_ok _ _ _).mp h12
  obtain ⟨ok1, hok1, h14⟩ := (bind_eq_ok _ _ _).mp h13
  rcases ite_bool_ok h14 with ⟨hok1t, -⟩ | ⟨-, h15⟩
  swap
  · obtain ⟨_, -, h16⟩ := (bind_eq_ok _ _ _).mp h15; cases Result.ok_injective h16
  subst hok1t
  have hrows := export_rows_loop2_ok _ _ t cabi _ _ _ _ out (out, true, 0#usize) true
    ⟨rfl, fun _ k hk => by simp at hk⟩ hok1 rfl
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
    rw [← ht', Slice.from_val]
    rfl
  · simp at ht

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
  have hch : hex.choose = (a, b) :=
    core.result.Result.Ok.inj (Result.ok_injective (hex.choose_spec.symm.trans htab))
  rw [hch] at he
  dsimp only at he
  rw [← htv] at he
  rcases hrs : exportRows t.val with _ | rows
  · rw [hrs] at he; simp at he
  rw [hrs] at he
  simp only [Option.getD_some, Option.bind_eq_some_iff] at he
  obtain ⟨row, hfind, hrowe⟩ := he
  have hmem := List.mem_of_find?_eq_some hfind
  obtain ⟨N', k, hN', hk, -, -, -, hx⟩ := exportRows_mem hrs hmem
  rw [hN] at hN'
  cases Option.some.inj hN'
  obtain ⟨_, _, _, _, fid, fn, -, hg, -, -, -, hgx⟩ := hrow k hk
  generalize fid.val = g at hg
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

/-! ## `nativeMachEv_x86`'s `exports` input -/

theorem findIdx_id {l : List mach.PhysMachFunction}
    (hid : ∀ (j : Nat) (fn : mach.PhysMachFunction), l[j]? = some fn → fn.id.val = j)
    {k : Nat} (hk : k < l.length) : l.findIdx? (fun g => g.id.val == k) = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hk, by simp [hid k _ (List.getElem?_eq_getElem hk)], fun j hj => ?_⟩
  have hjl : j < l.length := by omega
  simp [hid j _ (List.getElem?_eq_getElem hjl)]
  omega

/-- **`nativeMachEv_x86`'s `exports` input from the certified validator**, for the image read from the validated
output: an export's entry `e` is the x-entry of the selected function `g` the export names
(`machFuncOfExport`), `x86FuncAt` finds `g` there, `e` fits 64 bits, and `g` takes the export's
arity in parameters. -/
theorem exports_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets))) :
    ∀ m f a e, (BeamcProofs.Top.Image.ofProgram out).entries m f a = some e → ∃ g,
      BeamcProofs.Top.machFuncOfExport mp m f a = some g ∧
      BeamcProofs.Top.x86FuncAt out mp.functions.val.length (BitVec.ofNat 64 e) = some g ∧
      (BitVec.ofNat 64 e).toNat = e ∧
      ((mp.functions.val[g]?).map (·.nparams.val)).getD 0 = a := by
  obtain ⟨hids, hfn, huniq⟩ := BeamcProofs.EncodeVerify.Certified.verify_certified_exports mp out w _ h
  have hdist := xentries_of_certified h
  obtain ⟨w', hl⟩ := BeamcProofs.Top.Orch.certified_layout mp out w _ h
  obtain ⟨ca, cb, ce, hmeta⟩ := BeamcProofs.Top.Orch.verify_encoded_layout_meta mp out w' _ hl
  obtain ⟨a, b, t, cabi, htab, htv, hrows⟩ := check_exports_ok (meta_check_exports _ _ _ _ _ hmeta)
  obtain ⟨N, hN, hrow⟩ := export_rows_ok hrows
  intro m f ar e he
  simp only [BeamcProofs.Top.Image.ofProgram, BeamcProofs.Top.Image.ofCompiled,
    BeamcProofs.Top.CompiledTables.ofProgram] at he
  have hex : ∃ ab : Std.Usize × Std.Usize,
      encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok ab) := ⟨(a, b), htab⟩
  rw [dif_pos hex] at he
  have hch : hex.choose = (a, b) :=
    core.result.Result.Ok.inj (Result.ok_injective (hex.choose_spec.symm.trans htab))
  rw [hch] at he
  dsimp only at he
  rw [← htv] at he
  rcases hrs : exportRows t.val with _ | rows
  · rw [hrs] at he; simp at he
  rw [hrs] at he
  simp only [Option.getD_some, Option.bind_eq_some_iff] at he
  obtain ⟨row, hfind, hrowe⟩ := he
  have hmem := List.mem_of_find?_eq_some hfind
  have hkey := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hkey
  obtain ⟨⟨hkm, hkf⟩, hka⟩ := hkey
  obtain ⟨N', k, hN', hk, hxm, hxf, hxa, hx⟩ := exportRows_mem hrs hmem
  rw [hN] at hN'
  cases Option.some.inj hN'
  obtain ⟨idx, m', f', ar', fid, cf, hidx, hcf, hm', hf', ha', hgx⟩ := hrow k hk
  rw [hxm] at hm'; rw [hxf] at hf'; rw [hxa] at ha'; rw [hx] at hgx
  have hm'v := Option.some.inj hm'
  have hf'v := Option.some.inj hf'
  have ha'v := Option.some.inj ha'
  have hxe := Option.some.inj hgx
  -- the entry is the row's x-entry word
  have he : e = cf.xentry.val := by
    split at hrowe
    · cases hrowe
    · rw [← Option.some.inj hrowe, hxe]
  subst he
  obtain ⟨fn, hfnv, hnp⟩ := hfn idx m' f' ar' fid hidx
  have hfl := (List.getElem?_eq_some_iff.mp hfnv).1
  refine ⟨fid.val, ?_, ?_, ?_, ?_⟩
  · -- `machFuncOfExport`: the first export with this key is row `idx`'s
    have hp : ∀ q : Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId,
        (q.1.val == m && q.2.1.val == f && q.2.2.1.val == ar) = true ↔
          (q.1 = m' ∧ q.2.1 = f' ∧ q.2.2.1 = ar') := by
      intro q
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega),
          UScalar.eq_of_val_eq (by omega)⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hfe : mp.exports.val.find? (fun q => q.1.val == m && q.2.1.val == f && q.2.2.1.val == ar) =
        some (m', f', ar', fid) := by
      rcases hfq : mp.exports.val.find? (fun q => q.1.val == m && q.2.1.val == f && q.2.2.1.val == ar)
        with _ | q
      · exfalso
        have := List.find?_eq_none.mp hfq _ (List.mem_of_getElem? hidx)
        exact this ((hp _).mpr ⟨rfl, rfl, rfl⟩)
      · have hq0 := List.find?_some hfq
        have hq := (hp q).mp hq0
        obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hfq)
        obtain ⟨qm, qf, qa, qfid⟩ := q
        obtain ⟨hq1, hq2, hq3⟩ := hq
        subst hq1; subst hq2; subst hq3
        have hjget : mp.exports.val[j]? = some (qm, qf, qa, qfid) := by
          rw [List.getElem?_eq_getElem hj, hjq]
        have := huniq j idx qm qf qa qfid fid hjget hidx
        subst this
        rw [hidx] at hjget
        rw [hfq]
        exact hjget.symm
    simp only [BeamcProofs.Top.machFuncOfExport, hfe, Option.bind_eq_bind, Option.bind_some]
    exact findIdx_id hids hfl
  · -- `x86FuncAt`: the x-entries are distinct
    have hxo : x86XEntryOf out fid.val = cf.xentry.val := by simp [x86XEntryOf, hcf]
    rw [← hxo]
    exact BeamcProofs.Top.x86FuncAt_entry hdist hfl
  · have := cf.xentry.hmax
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [U32.max] at this; omega)]
  · rw [hfnv]; simp [hnp]; omega

end BeamcProofs.Top.ExportsX86Cert
