import BeamcProofs.Top.NativeOpFactsX86Cert
import BeamcProofs.Top.NativeInstX86Of
import BeamcProofs.Top.OrchAtoms
import BeamcProofs.Top.OrchExports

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

/-- `meta::check` accepting: its `check_exports` accepted (main's `Orch.Exports.meta_check_exports`). -/
theorem meta_check_exports (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (a : Slice Std.U32) (b : Slice Std.Usize) (e : encode.verify.Entries)
    (h : encode.verify.meta.check prog out a b e = ok (.Ok ())) :
    encode.verify.meta.check_exports prog out e = ok (.Ok ()) :=
  BeamcProofs.Top.Orch.Exports.meta_check_exports prog out a b e h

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

/-- `export_rows` accepting: the table's count word `N` and every row `k < N` is `RowOk` (V1b's
`export_rows_ok_xentry`, which keeps the x-entry column's link to `out.funcs`). -/
theorem export_rows_ok {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {t : Slice Std.U8} {cabi : Slice Std.U32}
    (h : encode.verify.meta.export_rows prog out t cabi = ok (.Ok ())) :
    ∃ N, rdLe32 t.val 0 = some N ∧ ∀ k, k < N → RowOk prog.exports out t k := by
  obtain ⟨hN, hrows, -⟩ := BeamcProofs.EncodeVerify.Exports.export_rows_ok_xentry (h := h)
  refine ⟨_, hN, fun k hk => ?_⟩
  obtain ⟨-, ⟨m, f, ar, fid⟩, hx, ⟨hm, hf, ha, -⟩, hg, hxe⟩ := hrows k hk
  exact ⟨_, m, f, ar, fid, _, hx, List.getElem?_eq_getElem hg, hm, hf, ha, hxe⟩

/-- `check_exports` accepting: the export table symbol's range `[a, b)` of `.rodata`, read as
`t`, passed `export_rows` (main's `Orch.Exports.check_exports_ok`). -/
theorem check_exports_ok {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {e : encode.verify.Entries}
    (h : encode.verify.meta.check_exports prog out e = ok (.Ok ())) :
    ∃ (a b : Std.Usize) (t : Slice Std.U8) (cabi : Slice Std.U32),
      encode.verify.meta.table out beamc_core.abi.SYM_EXPORT_TABLE = ok (.Ok (a, b)) ∧
      t.val = (out.rodata.val.drop a.val).take (b.val - a.val) ∧
      encode.verify.meta.export_rows prog out t cabi = ok (.Ok ()) := by
  obtain ⟨⟨a, b⟩, htab, -, -, cabi, t, htv, hrows⟩ :=
    BeamcProofs.Top.Orch.Exports.check_exports_ok prog out e h
  exact ⟨a, b, t, cabi, htab, htv, hrows⟩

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
