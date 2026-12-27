import BeamcProofs.Top.ProgOfImage
import BeamcProofs.Top.NativeInstX86Of
import BeamcProofs.EncodeVerifyAtoms
import BeamcProofs.EncodeVerifyFacts
import BeamcProofs.Sim.MachToIsa.VerifyStepAddr
import BeamcProofs.Sim.MachToIsa.VerifySpPcsX86
import BeamcProofs.Top.WalkRets
import BeamcProofs.Lift.AtomCollect

/-!
# `ProgOfImage` at `instX86` (owner LV, for K2's x86 assembly)

When `verify_encoded_layout` accepts, the `MachEv` program of the x86-64 instance (`instX86`) is one of
the programs the written object describes (`ProgOfImage`), for every object the driver wrote for
the finished program (`DriverAgrees obj (Image.ofProgram final)`):

* `atomName`: `meta::check_atoms` makes `out.atom_table` the selected program's;
* `funcCount`, `modAtom`: `walk_chunk` makes `out.funcs` one row per selected function, and
  `meta::expect_rows` makes each row's module atom the function's;
* `funcAt`: an object function's x-entry is `x86XEntryOf out g`, and the x-entries are distinct
  (`InstX86Layout.xentries`);
* `stackRoots`: `rets_at_call` puts each call's safepoint return at `encAddr g (k + 1)`, and
  P-B2 (`EncodedRowsSound`, V1b) gives the row there the safepoint's roots, up to order;
* `frameSize`: P-B2's frame conjunct at the same row;
* `walked`: V1b's `walked` (`WalkedRows`) at the same address;
* `xret`: `x86XRetAddr` is the object's `beamc_xret`, which `walk_bases` requires (`layout_xret`);
* `bifOfKey`: the parameter, `directBifKey obj` (INST-BIFKEY);
* `table`, `literals`, `entryRet`: by definition.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.ProgOfImageX86

open beamc_core BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.EncodeVerify BeamcProofs.Top
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)

/-! ## What `verify_encoded_layout` checks of the tables -/

set_option maxHeartbeats 1000000 in
/-- **`finish_walk_sites`** accepts only after `meta::check` accepted the safepoint returns it
hands to `safepoint_rows`, and returns `safepoint_rows`' rows. -/
theorem finish_meta {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {chunks : alloc.vec.Vec encode.verify.WalkChunk} {t}
    (h : encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok t)) :
    ∃ (sp1 : alloc.vec.Vec Std.U32) (sbs : alloc.vec.Vec Std.Usize) (entries : encode.verify.Entries),
      encode.verify.meta.check prog out (alloc.vec.Vec.deref sp1) (alloc.vec.Vec.deref sbs)
        entries = ok (.Ok ()) ∧
      encode.verify.meta.safepoint_rows prog out (alloc.vec.Vec.deref sp1)
        (alloc.vec.Vec.deref sbs) = ok (.Ok t.2.2.2.2) := by
  unfold encode.verify.finish_walk_sites at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨lbs, sbs⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mout, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r0, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sp1, seen1, master, mout1, entries, ok1⟩ := r0
  try dsimp only at h
  obtain ⟨ok2, _, h⟩ := (bind_eq_ok _ _ _).mp h
  cases master with
  | none => verr_absurd
  | some m =>
  try dsimp only at h
  vsplit
  chk u0
  chk u1
  chk2 val m1
  chk u2
  chk u4
  obtain ⟨r5, h5, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r5 with u5 | e5
  rotate_left
  · branch_err' e5
  branch_ok u5
  chk u6
  chk val1
  chk val2
  obtain ⟨r9, h9, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r9 with val3 | e9
  rotate_left
  · branch_err' e9
  branch_ok val3
  have h := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at h
  subst h
  cases u5
  exact ⟨sp1, sbs, _, h5, h9⟩

/-- `meta::check`'s per-function loop, stopped by an error: it reports the error. -/
theorem check_loop_false (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (sp : Slice Std.U32) (sbs : Slice Std.Usize) (n : Std.Usize) (sm ln) (s : Str) (s1 : String)
    (fi : Std.Usize) {r} :
    encode.verify.meta.check_loop prog.atom_table prog.functions prog.exports prog.literals
      prog.on_load prog.records out sp sbs n sm ln false s s1 fi = ok r → r.2.2.1 = false := by
  intro h
  unfold encode.verify.meta.check_loop at h
  rw [loop] at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.meta.check_loop.body, Bool.false_eq_true, ite_false] at hc
  split at hc <;> (cases Result.ok_injective hc; dsimp only at h; cases Result.ok_injective h; rfl)

/-- An accepted `expect_rows` of function `fi`: the compiled function's module atom is the
selected function's. -/
theorem expect_rows_modAtom {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {fi : Std.Usize} {sp : Slice Std.U32} {sb : Std.Usize} {sm ln sm' ln'}
    (h : encode.verify.meta.expect_rows prog out fi sp sb sm ln = ok (.Ok (), sm', ln')) :
    ∃ f c, prog.functions.val[fi.val]? = some f ∧ out.funcs.val[fi.val]? = some c ∧
      c.mod_atom = f.mod_atom := by
  unfold encode.verify.meta.expect_rows at h
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hf1, rfl⟩ := vidx_ok _ _ _ hf
  obtain ⟨hc1, rfl⟩ := vidx_ok _ _ _ hc
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hne
  refine ⟨_, _, List.getElem?_eq_getElem hf1, List.getElem?_eq_getElem hc1, ?_⟩
  exact UScalar.eq_of_val_eq (by simpa using hne)

/-- **`meta::check`'s per-function loop**, accepting: every function from `fi` on passed
`expect_rows`, so its compiled row's module atom is its own. -/
theorem check_loop_modAtom (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (sp : Slice Std.U32) (sbs : Slice Std.Usize) :
    ∀ m (sm ln) (s : Str) (s1 : String) (fi : Std.Usize) {r},
      prog.functions.val.length - fi.val = m →
      encode.verify.meta.check_loop prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out sp sbs (alloc.vec.Vec.len prog.functions) sm ln true s s1
        fi = ok r → r.2.2.1 = true →
      ∀ j, fi.val ≤ j → j < prog.functions.val.length → ∃ f c,
        prog.functions.val[j]? = some f ∧ out.funcs.val[j]? = some c ∧ c.mod_atom = f.mod_atom := by
  have hmax := usize_max_ge
  intro m
  induction m with
  | zero =>
    intro sm ln s s1 fi r hm h hr j h1 h2
    omega
  | succ m ih =>
    intro sm ln s s1 fi r hm h hr j h1 h2
    have hlt : fi < alloc.vec.Vec.len prog.functions := by
      show fi.val < prog.functions.val.length; omega
    unfold encode.verify.meta.check_loop at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.meta.check_loop.body, hlt, ite_true] at hc
    obtain ⟨i, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨⟨r1, sm1, ln1⟩, hex, hc⟩ := (bind_eq_ok _ _ _).mp hc
    try dsimp only at hc
    obtain ⟨⟨ro, s2, s3⟩, hro, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨fi1, hfi1, hc⟩ := (bind_eq_ok _ _ _).mp hc
    have vfi1 := uadd_val hfi1
    cases Result.ok_injective hc
    dsimp only at h
    have hloop : encode.verify.meta.check_loop prog.atom_table prog.functions prog.exports
        prog.literals prog.on_load prog.records out sp sbs (alloc.vec.Vec.len prog.functions) sm1
        ln1 ro s2 s3 fi1 = ok r := by
      unfold encode.verify.meta.check_loop; exact h
    cases r1 with
    | Err e =>
      simp only at hro
      cases Result.ok_injective hro
      have := check_loop_false prog out sp sbs _ sm1 ln1 _ _ fi1 hloop
      rw [hr] at this; cases this
    | Ok u =>
      simp only at hro
      have e := Result.ok_injective hro
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      cases u
      rcases Nat.lt_or_ge fi.val j with hj | hj
      · exact ih sm1 ln1 s s1 fi1 (by simp at vfi1; omega) hloop hr j (by simp at vfi1; omega) h2
      · have : j = fi.val := by omega
        subst this
        exact expect_rows_modAtom hex

/-- **`meta::check` accepts**: the compiled atom table is the selected program's, and every
compiled function row's module atom is its selected function's. -/
theorem meta_check_sound {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {sp : Slice Std.U32} {sbs : Slice Std.Usize} {entries : encode.verify.Entries}
    (h : encode.verify.meta.check prog out sp sbs entries = ok (.Ok ())) :
    out.atom_table.val = prog.atom_table.val ∧
    ∀ j, j < prog.functions.val.length → ∃ f c,
      prog.functions.val[j]? = some f ∧ out.funcs.val[j]? = some c ∧ c.mod_atom = f.mod_atom := by
  have hparts := BeamcProofs.Top.Orch.meta_check_parts prog out sp sbs entries h
  unfold encode.verify.meta.check at h
  obtain ⟨re, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sm, ln, ro, s, s1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  cases ro with
  | false => simp at h
  | true =>
  have hmod := check_loop_modAtom prog out sp sbs _ _ _ _ _ 0#usize rfl hl rfl
  exact ⟨BeamcProofs.EncodeVerify.Atoms.check_atoms_sound prog out hparts.2, fun j hj => hmod j (Nat.zero_le _) hj⟩

/-- An accepted `walk_chunk`: one compiled function row per selected function. -/
theorem walk_chunk_funcs_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {lo hi : Std.Usize} {c}
    (h : encode.verify.walk_chunk prog out wit pre lo hi = ok (.Ok c)) :
    out.funcs.val.length = prog.functions.val.length := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  vsplit
  rename_i h1
  simp at h1
  exact h1

/-- **What `verify_encoded_layout` accepting gives of the tables**: one compiled row per selected
function with its module atom, the selected program's atom table. -/
theorem layout_tables {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {sites addrs rets}
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (sites, addrs, rets))) :
    out.funcs.val.length = prog.functions.val.length ∧
    out.atom_table.val = prog.atom_table.val ∧
    (∀ j, j < prog.functions.val.length → ∃ f c,
      prog.functions.val[j]? = some f ∧ out.funcs.val[j]? = some c ∧ c.mod_atom = f.mod_atom) := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, -, hfin, hp⟩, -⟩ :=
    VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl
      (by simp [alloc.vec.Vec.with_capacity]) h
  obtain ⟨sp1, sbs, entries, hm, -⟩ := finish_meta hfin
  obtain ⟨ha, hmod⟩ := meta_check_sound hm
  exact ⟨walk_chunk_funcs_len hwc, ha, hmod⟩


/-! ## The safepoint bases -/

/-- `walk_bases_of`'s safepoint bases are the prefix sums `spBase`. -/
theorem sbs_at {prog : mach.PhysMachProgram} {lbs sbs : alloc.vec.Vec Std.Usize}
    (h : encode.verify.walk_bases_of prog = ok (lbs, sbs)) :
    ∀ i, i ≤ prog.functions.val.length → ∃ b : Std.Usize, sbs.val[i]? = some b ∧
      b.val = WalkRets.spBase prog i := by
  have hv := WalkRets.walk_bases_of_val h
  have hlen : sbs.val.length = prog.functions.val.length + 1 := by
    simpa using congrArg List.length hv
  intro i hi
  refine ⟨sbs.val[i], List.getElem?_eq_getElem (by omega), ?_⟩
  have := congrArg (fun l => l[i]?) hv
  simp only [List.getElem?_map] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_range (by omega)] at this
  simpa using this

theorem sbs_bases {prog : mach.PhysMachProgram} {lbs sbs : alloc.vec.Vec Std.Usize}
    (h : encode.verify.walk_bases_of prog = ok (lbs, sbs)) :
    (∃ z : Std.Usize, sbs.val[0]? = some z ∧ z.val = 0) ∧
    ∀ g (f : mach.PhysMachFunction), prog.functions.val[g]? = some f →
      ∃ b b' : Std.Usize, sbs.val[g]? = some b ∧ sbs.val[g + 1]? = some b' ∧
        b.val + f.safepoints.val.length = b'.val := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, hzv⟩ := sbs_at h 0 (Nat.zero_le _)
    exact ⟨z, hz, by rw [hzv]; simp [WalkRets.spBase]⟩
  · intro g f hf
    obtain ⟨hg1, hg2⟩ := List.getElem?_eq_some_iff.mp hf
    obtain ⟨b, hb, hbv⟩ := sbs_at h g (by omega)
    obtain ⟨b', hb', hbv'⟩ := sbs_at h (g + 1) (by omega)
    refine ⟨b, b', hb, hb', ?_⟩
    rw [hbv, hbv', WalkRets.spBase_succ prog hg1, hg2]

/-! ## Every call's safepoint return is the address after it -/

/-- **`rets_at_call`** (x86-64, narrow build): when `verify_encoded_layout` accepts, every call
op `k` of function `g` with a safepoint `sp` (not `NO_SAFEPOINT`) has `sp` among `g`'s safepoints,
and `safepoint_rets` gives it the return address `encAddr g (k + 1)`. -/
theorem rets_at_call {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : VerifyLocalX86.NarrowWit prog wit) :
    ∀ g (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp) (sp0 : Std.U32),
      prog.functions.val[g]? = some f → f.ops.val[k]? = some op →
      encode.verify.op_safepoint op = ok sp0 → sp0 ≠ core.num.U32.MAX →
      sp0.val < f.safepoints.val.length ∧
      retOf (retsRow rets g) sp0.val = some (VerifyLocalX86.encAddr out addrs g (k + 1)) := by
  have h0 := h
  unfold encode.verify.verify_encoded_layout at h0
  obtain ⟨all, -, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, hall⟩ :=
    VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl
      (by simp [alloc.vec.Vec.with_capacity]) h0
  simp only [Prod.mk.injEq] at hp
  obtain ⟨-, haddr, hrets⟩ := hp
  obtain ⟨hlo, hhi, lbs, sbs, hwb, hcall⟩ := VerifySpPcsX86.call_sp_of_walk ht h hw
    (fun _ _ hwb => sbs_bases hwb)
    (fun j hj => hall j (Nat.zero_le _) hj) hwc hch hfin haddr.symm
  intro g f k op sp0 hf hop hsp hne
  obtain ⟨hlt, b, x, hb, hx, hxv⟩ := hcall g f k op sp0 hf hop hsp hne
  refine ⟨hlt, ?_⟩
  have hgl : g < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  have hr := WalkRets.retsRow_of_finish hfin hch (by rw [hlo]; rfl)
    (by rw [hhi]; simp [alloc.vec.Vec.len]) g f hf sp0.val hlt
  obtain ⟨b1, hb1, hbv⟩ := sbs_at hwb g (by omega)
  rw [hb, Option.some.injEq] at hb1
  subst hb1
  rw [hrets, hr, ← hbv, hx]
  simp [hxv]

/-! ## `beamc_xret` -/

/-- `find_symbol`'s loop from `i` with nothing found yet: it finds the first symbol at or after
`i` whose name compares equal. -/
theorem find_symbol_loop_spec (out : encode.CompiledProgram) (nm : Str) :
    ∀ n (i : Std.Usize) {r : Option Std.Usize}, out.symbols.val.length - i.val = n →
      encode.verify.find_symbol_loop out nm none i = ok r →
      ∀ j : Std.Usize, r = some j → i.val ≤ j.val ∧ j.val < out.symbols.val.length ∧
        (∀ s, out.symbols.val[j.val]? = some s →
          _root_.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s.name nm = ok true) ∧
        ∀ j', i.val ≤ j' → j' < j.val → ∀ s, out.symbols.val[j']? = some s →
          _root_.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s.name nm = ok false := by
  have hmax := usize_max_ge
  intro n
  induction n with
  | zero =>
    intro i r hn h j hj
    have hge : ¬ (i < alloc.vec.Vec.len out.symbols) := by
      intro hc; have : i.val < out.symbols.val.length := hc; omega
    unfold encode.verify.find_symbol_loop at h
    rw [loop] at h
    simp only [encode.verify.find_symbol_loop.body, hge, ite_false, bind_ok] at h
    cases Result.ok_injective h
    cases hj
  | succ n ih =>
    intro i r hn h j hj
    have hlt : i < alloc.vec.Vec.len out.symbols := by
      show i.val < out.symbols.val.length; omega
    have hsl := out.symbols.property
    obtain ⟨i1, hi1, vi1⟩ := uadd_ok i 1#usize (by simp; scalar_tac)
    have hsi : out.symbols.val[i.val]? = some out.symbols.val[i.val] :=
      List.getElem?_eq_getElem (by omega)
    have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice encode.DefinedSymbol)
        out.symbols i = ok out.symbols.val[i.val] := vec_index_at _ _ _ hsi
    unfold encode.verify.find_symbol_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.find_symbol_loop.body, hlt, ite_true, core.option.Option.is_none,
      Option.isNone_none, bind_ok, hix] at hb
    obtain ⟨b1, hb1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases b1 with
    | true =>
      simp only [ite_true, bind_ok, hi1] at hb
      cases Result.ok_injective hb
      dsimp only at h
      have hdone : encode.verify.find_symbol_loop out nm (some i) i1 = ok (some i) := by
        unfold encode.verify.find_symbol_loop
        rw [loop]
        by_cases hc : i1 < alloc.vec.Vec.len out.symbols
        · simp [encode.verify.find_symbol_loop.body, hc, core.option.Option.is_none]
        · simp [encode.verify.find_symbol_loop.body, hc]
      have h' : encode.verify.find_symbol_loop out nm (some i) i1 = ok r := by
        unfold encode.verify.find_symbol_loop; exact h
      rw [hdone] at h'
      cases Result.ok_injective h'
      cases hj
      exact ⟨le_rfl, by omega, fun s hs => by rw [hsi] at hs; cases hs; exact hb1,
        fun j' h1 h2 => by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, bind_ok, hi1] at hb
      cases Result.ok_injective hb
      dsimp only at h
      have h' : encode.verify.find_symbol_loop out nm none i1 = ok r := by
        unfold encode.verify.find_symbol_loop; exact h
      have vi1' : i1.val = i.val + 1 := by simp at vi1; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih i1 (by omega) h' j hj
      refine ⟨by omega, h2, h3, fun j' hj1 hj2 => ?_⟩
      rcases Nat.lt_or_ge j' i1.val with hc | hc
      · have : j' = i.val := by omega
        subst this; intro s hs; rw [hsi] at hs; cases hs; exact hb1
      · exact h4 j' hc hj2

theorem sym_xret_val : abi.SYM_XRET.val = beamc_core.utf8Bytes "beamc_xret" := by
  unfold abi.SYM_XRET
  first | rfl | decide +kernel

theorem utf8_inj {a b : String} (h : beamc_core.utf8Bytes a = beamc_core.utf8Bytes b) : a = b := by
  have := congrArg beamc_core.bytesOf h
  rw [BeamcProofs.Lift.AtomTable.bytesOf_utf8Bytes,
    BeamcProofs.Lift.AtomTable.bytesOf_utf8Bytes] at this
  first
    | exact String.toByteArray_inj.mp this
    | (cases a; cases b; simp_all [String.toByteArray])

/-- **`walk_bases` accepting**: the first `.text` symbol named `beamc_xret`, the object's
`xret`, is the one it reads. -/
theorem walk_bases_xret {out : encode.CompiledProgram} {v : Std.U32 × Std.Usize × Std.U32}
    (h : encode.verify.walk_bases out = ok (.Ok v)) :
    (CompiledTables.ofProgram out).xret = some v.1.val := by
  unfold encode.verify.walk_bases at h
  try dsimp only at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  | some i2 =>
  obtain ⟨ds, hds, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hi2, rfl⟩ := vidx_ok _ _ _ hds
  obtain ⟨-, hlt, heq, hpre⟩ := find_symbol_loop_spec out abi.SYM_XRET _ 0#usize rfl ho i2 rfl
  have hsec : out.symbols.val[i2.val].section = encode.SymSection.Text ∧
      v.1 = out.symbols.val[i2.val].offset := by
    split at h
    · rename_i hs
      refine ⟨hs, ?_⟩
      obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases o1 with
      | none =>
        have := Result.ok_injective h; simp only [core.result.Result.Ok.injEq] at this; rw [← this]
      | some i3 =>
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨o2, _, h⟩ := (bind_eq_ok _ _ _).mp h
        cases o2 with
        | none => obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
        | some c =>
          have := Result.ok_injective h; simp only [core.result.Result.Ok.injEq] at this; rw [← this]
    all_goals (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h)
  obtain ⟨hs, hv⟩ := hsec
  have hname : ∀ (sy : encode.DefinedSymbol),
      _root_.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq sy.name abi.SYM_XRET =
        ok (sy.name == "beamc_xret") := by
    intro sy
    simp only [_root_.alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq, sym_xret_val]
    congr 1
    by_cases he : sy.name = "beamc_xret"
    · simp [he]
    · have : beamc_core.utf8Bytes sy.name ≠ beamc_core.utf8Bytes "beamc_xret" :=
        fun h => he (utf8_inj h)
      simp [he, this]
  show Option.map _ (List.find? _ out.symbols.val) = _
  rw [List.find?_eq_some_iff_getElem.mpr ⟨?_, i2.val, hi2, rfl, ?_⟩]
  · simp [hv]
  · have := heq _ (List.getElem?_eq_getElem hi2)
    rw [hname] at this
    have := Result.ok_injective this
    simp [this.symm, hs]
  · intro j hj
    have := hpre j (Nat.zero_le _) hj _ (List.getElem?_eq_getElem (by omega))
    rw [hname] at this
    have := Result.ok_injective this
    simp [this]

/-- `walk_chunk` accepting ran `walk_bases`. -/
theorem walk_chunk_walk_bases {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {lo hi : Std.Usize}
    {val : encode.verify.WalkChunk}
    (h : encode.verify.walk_chunk prog out wit pre lo hi = ok (.Ok val)) :
    ∃ v, encode.verify.walk_bases out = ok (.Ok v) := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  vsplit
  vsplit
  vsplit
  vsplit
  obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with v | e
  · exact ⟨v, hr⟩
  · branch_err e

/-- **`beamc_xret` is in the object** when `verify_encoded_layout` accepts, at `x86XRetAddr`. -/
theorem layout_xret {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets))) :
    (CompiledTables.ofProgram out).xret = some (x86XRetAddr out) := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, -, -, -⟩, _⟩ :=
    VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl
      (by simp [alloc.vec.Vec.with_capacity]) h
  obtain ⟨v, hv⟩ := walk_chunk_walk_bases hwc
  have hx := walk_bases_xret hv
  rw [x86XRetAddr_eq, hx]; rfl

/-! ## Addresses fit in 64 bits -/

theorem opt_u32_lt (o : Option Std.U32) : (o.map (·.val)).getD 0 < 2 ^ 32 := by
  cases o with
  | none => simp
  | some x => simp; scalar_tac

theorem encAddr_lt (out : encode.CompiledProgram) (addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (g k : Nat) : VerifyLocalX86.encAddr out addrs g k < 2 ^ 64 := by
  unfold VerifyLocalX86.encAddr
  split
  · have := opt_u32_lt ((((addrs.val.map (·.val))[g]?).getD [])[k]?)
    unfold EncodeVerify.stepAddr; omega
  · cases out.funcs.val[g]? with
    | none => simp
    | some cf => simp; scalar_tac

/-! ## The calls with a safepoint -/

theorem noSafepoint_max {n : Std.U32} : n.val ≠ noSafepoint ↔ n ≠ core.num.U32.MAX := by
  have hm : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
    (simp [core.num.U32.MAX]) <;> first | rfl | decide | simp [U32.rMax, U32.numBits]
  constructor
  · intro h he; apply h; rw [he, hm]; rfl
  · intro h he; apply h; apply UScalar.eq_of_val_eq; rw [hm, he]; rfl

theorem need_bne {n : Std.U32} (hn : n ≠ core.num.U32.MAX) : (n != core.num.U32.MAX) = true := by
  simpa [bne_iff_ne] using hn

theorem need_callRt {s : mach.RtSym} {n : Std.U32} (h : s ≠ .BifCmp) (hn : n ≠ core.num.U32.MAX) :
    encode.verify.meta.op_safepoint_need (.CallRt s n) = ok (n, true) := by
  have hb : core.cmp.PartialEq.ne.trait_default mach.RtSym.Insts.CoreCmpPartialEqRtSym s
      mach.RtSym.BifCmp = ok true := by
    cases s <;> first
      | exact absurd rfl h
      | (simp (config := {decide := true}) [core.cmp.PartialEq.ne.trait_default,
          core.cmp.PartialEq.ne.default, mach.RtSym.Insts.CoreCmpPartialEqRtSym.eq,
          read_discriminant, mach.RtSym.read_discriminant] <;> decide)
  simp only [encode.verify.meta.op_safepoint_need, hb, bind_ok, need_bne hn, Bool.true_and]

/-- A call with a safepoint at the instance (`SafepointCallAt`): its op, which `op_safepoint`
gives a safepoint other than `NO_SAFEPOINT`, the one `callSafepoint` reads at its return point;
unless it calls `BifCmp`, `op_safepoint_need` asks a row for it. -/
theorem safepointCall_op {W : Type} {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {addrs} {bootRet : BitVec 64} {literals : ConstArea} {bifOfKey}
    {g k : Nat}
    (h : SafepointCallAt (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog g k) :
    ∃ (f : mach.PhysMachFunction) (op : mach.MachOp) (sp : Std.U32),
      st.mach.functions.val[g]? = some f ∧ f.ops.val[k]? = some op ∧
      encode.verify.op_safepoint op = ok sp ∧ sp ≠ core.num.U32.MAX ∧
      callSafepoint f (k + 1) = some sp ∧
      (((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).tbl W).calleeAt
          (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog g k ≠ some (.rt .BifCmp) →
        encode.verify.meta.op_safepoint_need op = ok (sp, true)) := by
  have hopat : ∀ op, (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.opAt g k = some op →
      ∃ f, st.mach.functions.val[g]? = some f ∧ f.ops.val[k]? = some op := by
    intro op hh
    simp only [Prog.opAt, instX86, List.getElem?_map] at hh
    cases hfg : st.mach.functions.val[g]? with
    | none => simp [hfg] at hh
    | some f => simp [hfg] at hh; exact ⟨f, rfl, hh⟩
  rcases h with ⟨fn, n, hh, hn⟩ | ⟨r, n, hh, hn⟩ | ⟨s, n, hh, hn⟩
  · obtain ⟨f, hf, hop⟩ := hopat _ hh
    exact ⟨f, _, n, hf, hop, rfl, noSafepoint_max.mp hn, by simp [callSafepoint, hop], fun _ => by
      simp only [encode.verify.meta.op_safepoint_need, need_bne (noSafepoint_max.mp hn)]⟩
  · obtain ⟨f, hf, hop⟩ := hopat _ hh
    exact ⟨f, _, n, hf, hop, rfl, noSafepoint_max.mp hn, by simp [callSafepoint, hop], fun _ => by
      simp only [encode.verify.meta.op_safepoint_need, need_bne (noSafepoint_max.mp hn)]⟩
  · obtain ⟨f, hf, hop⟩ := hopat _ hh
    refine ⟨f, _, n, hf, hop, rfl, noSafepoint_max.mp hn, by simp [callSafepoint, hop], fun hnb => ?_⟩
    have hs : s ≠ .BifCmp := by
      rintro rfl; apply hnb; simp [AbiTable.calleeAt, hh]
    exact need_callRt hs (noSafepoint_max.mp hn)

/-! ## `ProgOfImage` at `instX86` -/

/-- V1b's `walked` (`EncodeVerifyRows.walked`, `wip/v1b-layout-walked`): every call whose
safepoint needs a row has one at its safepoint's return address. -/
def WalkedRows (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))) : Prop :=
  ∀ (g : Nat) (f : mach.PhysMachFunction), prog.functions.val[g]? = some f →
    ∀ (k : Nat) (hk : k < f.ops.val.length) (sp : Std.U32),
      encode.verify.meta.op_safepoint_need f.ops.val[k] = ok (sp, true) →
      sp.val < f.safepoints.val.length ∧
      ∃ pc, retOf (retsRow rets g) sp.val = some pc ∧ stackMapOf out pc ≠ none

/-! ## The saved-CSR mask of a row (R-GC-CSR (c)) -/

/-- A `SavedCsrMask` root. -/
def isCsrMask (r : abi.StackMapRoot) : Bool :=
  match r.loc_kind with
  | .SavedCsrMask => true
  | _ => false

/-- `CsrMaskRows` at one function. -/
def CsrMaskRowsAt (f : mach.PhysMachFunction) : Prop :=
  (∀ s (hs : s < f.safepoints.val.length),
    (f.safepoints.val[s].roots.val.filter isCsrMask).map (·.reg_or_slot.val) =
      if f.saved_csr_mask.val ≠ 0 then [(f.saved_csr_mask.val : Int)] else []) ∧
  (f.saved_csr_mask.val ≠ 0 → f.frame_size.val ≠ 0)

/-- **R-GC-CSR (c)** (`mach_verify` cert reason 71, owner L1): every safepoint row of a function
names the function's saved-CSR mask (one `SavedCsrMask` root with it, none when it is 0), and a
function that saves a CSR has a frame. -/
def CsrMaskRows (mp : mach.PhysMachProgram) : Prop :=
  ∀ (g : Nat) (f : mach.PhysMachFunction), mp.functions.val[g]? = some f → CsrMaskRowsAt f

/-- The OR over the mask values of the `SavedCsrMask` roots. -/
def orMask (acc : Nat) (v : Int) : Nat := if 0 ≤ v ∧ v ≤ 255 then acc ||| v.toNat else acc

/-- `rowCsrMask`'s step. -/
def csrStep (acc : Nat) (r : abi.StackMapRoot) : Nat :=
  if isCsrMask r then orMask acc r.reg_or_slot.val else acc

theorem rowCsrMask_eq (e : abi.StackMapEntry) : rowCsrMask e = e.roots.val.foldl csrStep 0 := by
  unfold rowCsrMask
  congr 1
  funext acc r
  unfold csrStep isCsrMask orMask
  cases r.loc_kind <;> rfl

theorem foldl_csrStep (l : List abi.StackMapRoot) (a : Nat) :
    l.foldl csrStep a = ((l.filter isCsrMask).map (·.reg_or_slot.val)).foldl orMask a := by
  induction l generalizing a with
  | nil => rfl
  | cons r l ih =>
    rw [List.foldl_cons, List.filter_cons]
    by_cases hr : isCsrMask r = true
    · rw [if_pos hr, List.map_cons, List.foldl_cons, ih]
      simp only [csrStep, hr, if_true]
    · rw [if_neg hr, ih]
      simp only [csrStep, hr]; rfl

theorem orMask_comm (z : Nat) (x y : Int) : orMask (orMask z x) y = orMask (orMask z y) x := by
  unfold orMask
  split_ifs <;> simp only [Nat.or_assoc, Nat.or_comm x.toNat]

theorem foldl_csrStep_perm {l l' : List abi.StackMapRoot} (h : l.Perm l') (a : Nat) :
    l.foldl csrStep a = l'.foldl csrStep a := by
  refine h.foldl_eq' (fun x _ y _ z => ?_) a
  unfold csrStep
  by_cases hx : isCsrMask x = true <;> by_cases hy : isCsrMask y = true <;>
    simp only [hx, hy, if_true, if_false, Bool.false_eq_true] <;> exact orMask_comm z _ _

theorem savedCsrs_zero (csrs : List Nat) : savedCsrs csrs 0 = [] := by
  induction csrs with
  | nil => rfl
  | cons r rs ih => simp [savedCsrs, ih]

/-- **The `csrMask` field of `ProgOfImage`** at a kept row: the object's row is the safepoint's up
to order (P-B2), whose mask is the function's (`CsrMaskRows`). -/
theorem csrMask_of_row {f : mach.PhysMachFunction} {e : abi.StackMapEntry} {s : Nat}
    (hs : s < f.safepoints.val.length) (hperm : e.roots.val.Perm f.safepoints.val[s].roots.val)
    (hc : CsrMaskRowsAt f) :
    rowCsrMask e = f.saved_csr_mask.val := by
  rw [rowCsrMask_eq, foldl_csrStep_perm hperm, foldl_csrStep, hc.1 s hs]
  have hlt : f.saved_csr_mask.val < 256 := by
    have := f.saved_csr_mask.hBounds
    simp only [UScalarTy.U8_numBits_eq] at this; omega
  by_cases h0 : f.saved_csr_mask.val = 0
  · simp [h0]
  · rw [if_pos h0]
    simp only [List.foldl_cons, List.foldl_nil, orMask]
    rw [if_pos ⟨by omega, by omega⟩]
    simp

/-- **`ProgOfImage` at `instX86`** (x86-64, narrow build): when `verify_encoded_layout` accepts
`out` for the selected program and the written object agrees with the finished program
(`DriverAgrees`), the program of the x86-64 instance is one the object describes. Named
premises: `XEntriesDistinct` (Front B, `InstX86Layout`),
`EncodedRowsSound` (V1b, P-B2), `WalkedRows` (V1b, `walked`); `bifOfKey` is `INST-BIFKEY`. -/
theorem instX86_progOfImage {W : Type} {st : Stages} {out final : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {obj : Image} {bootRet : BitVec 64}
    {literals : ConstArea} {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout st.mach out w = ok (.Ok (reds, addrs, rets)))
    (hsmaps : final.stack_maps = out.stack_maps) (hatoms : final.atom_table = out.atom_table)
    (hfuncs : final.funcs = out.funcs) (hsyms : final.symbols = out.symbols)
    (hdrv : DriverAgrees obj (Image.ofProgram final))
    (hw : VerifyLocalX86.NarrowWit st.mach w)
    (hxd : XEntriesDistinct out st.mach.functions.val.length)
    (hP : EncodedRowsSound) (hW : WalkedRows st.mach out rets)
    (hcsr : CsrMaskRows st.mach)
    (hfits : (instX86 st (Image.ofProgram final) out w addrs bootRet literals bifOfKey dataAddr).prog.FrameFits
      Arch.x86)
    (hbif : bifOfKey = directBifKey obj) :
    ProgOfImage Arch.x86 obj literals bootRet
      (instX86 st (Image.ofProgram final) out w addrs bootRet literals bifOfKey dataAddr).prog
      ((instX86 st (Image.ofProgram final) out w addrs bootRet literals bifOfKey dataAddr).tbl W) := by
  obtain ⟨-, hsm, hent, hat, -, -, -, hfu, hxr, -, -, hlf, hpr, -⟩ := hdrv
  obtain ⟨hflen, hatab, hmod⟩ := layout_tables h
  have hrets := rets_at_call ht h hw
  have hsm' : ∀ pc, obj.stackMap pc = stackMapOf out pc := by
    intro pc; rw [hsm]
    simp only [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hsmaps]; rfl
  have hfu' : obj.funcs = out.funcs.val.map fun f => (f.xentry.val, f.mod_atom.val, f.arity.val) := by
    rw [hfu]; simp only [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hfuncs]
  have hto : ∀ g k, (BitVec.ofNat 64 (VerifyLocalX86.encAddr out addrs g k)).toNat =
      VerifyLocalX86.encAddr out addrs g k := fun g k => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (encAddr_lt out addrs g k)
  refine
    { table := ?_, stackRoots := ?_, frameSize := ?_, csrMask := ?_, walked := ?_,
      safepoint := fun _ _ h => machStackRoots_safepoint (mach := st.mach) rfl h, atomName := ?_,
      atomCount := ?_, bifFirst := ?_,
      literals := rfl,
      entryRet := rfl, funcCount := ?_, funcAt := ?_, modAtom := ?_, bifOfKey := hbif,
      xret := ?_, funIndexAt := fun g => ?_,
      primOf := fun w => by
        show (Image.ofProgram final).primOf w = obj.primOf w
        unfold Image.primOf
        rw [hpr] }
  · rw [hent]; rfl
  · intro g k e hsc he
    obtain ⟨f, op, sp, hf, hop, hsp, hne, hcs, -⟩ := safepointCall_op (W := W) hsc
    obtain ⟨hlt, hret⟩ := hrets g f k op sp hf hop hsp hne
    have he' : stackMapOf out (VerifyLocalX86.encAddr out addrs g (k + 1)) = some e := by
      rw [← hsm', ← hto]; exact he
    have hB := hP st.mach out w reds addrs rets h g f hf sp.val _ hlt hret
    cases hk : keptOf (retsRow rets g) sp.val with
    | false => rw [hB.2 hk] at he'; cases he'
    | true =>
      obtain ⟨e', he'', -, hperm⟩ := hB.1 hk
      rw [he'] at he''
      cases he''
      have hrow : f.safepoints.val[sp.val]? = some f.safepoints.val[sp.val] :=
        List.getElem?_eq_getElem hlt
      refine ⟨_, ?_, (hperm.filterMap (flocOf Arch.x86.csrs)).symm⟩
      show machStackRoots Arch.x86.csrs st.mach g (k + 1) = _
      have hne' : ¬ sp.val = 2 ^ 32 - 1 := fun e => hne (by
        first | exact UScalar.eq_of_val_eq (by rw [e]; rfl) | (simp only [noSafepoint]; omega) | omega)
      have h4 : ¬ sp.val = 4294967295 := by simpa using hne'
      simp [machStackRoots, hf, hcs, hrow, h4]
  · intro g k e hsc he
    obtain ⟨f, op, sp, hf, hop, hsp, hne, -, -⟩ := safepointCall_op (W := W) hsc
    obtain ⟨hlt, hret⟩ := hrets g f k op sp hf hop hsp hne
    have he' : stackMapOf out (VerifyLocalX86.encAddr out addrs g (k + 1)) = some e := by
      rw [← hsm', ← hto]; exact he
    have hB := hP st.mach out w reds addrs rets h g f hf sp.val _ hlt hret
    cases hk : keptOf (retsRow rets g) sp.val with
    | false => rw [hB.2 hk] at he'; cases he'
    | true =>
      obtain ⟨e', he'', hfr, -⟩ := hB.1 hk
      rw [he'] at he''
      cases he''
      show e.frame_size.val = ((st.mach.functions.val[g]?).map (·.frame_size.val)).getD 0
      simp [hf, hfr]
  · intro g k e hsc he
    obtain ⟨f, op, sp, hf, hop, hsp, hne, -, -⟩ := safepointCall_op (W := W) hsc
    obtain ⟨hlt, hret⟩ := hrets g f k op sp hf hop hsp hne
    have he' : stackMapOf out (VerifyLocalX86.encAddr out addrs g (k + 1)) = some e := by
      rw [← hsm', ← hto]; exact he
    have hB := hP st.mach out w reds addrs rets h g f hf sp.val _ hlt hret
    cases hk : keptOf (retsRow rets g) sp.val with
    | false => rw [hB.2 hk] at he'; cases he'
    | true =>
      obtain ⟨e', he'', -, hperm⟩ := hB.1 hk
      rw [he'] at he''
      cases he''
      have hm := csrMask_of_row hlt hperm (hcsr g f hf)
      have hsaved : (instX86 st (Image.ofProgram final) out w addrs bootRet literals bifOfKey dataAddr).prog.saved
          Arch.x86 g = savedCsrs Arch.x86.csrs f.saved_csr_mask.val := by
        simp [Prog.saved, instX86, hf]
      refine ⟨by rw [hm, hsaved], fun hne' => ?_⟩
      have hm0 : f.saved_csr_mask.val ≠ 0 := fun h0 => hne' (by rw [hsaved, h0, savedCsrs_zero])
      have hfr := (hcsr g f hf).2 hm0
      rcases hfits g with h0 | h
      · exact absurd (by simpa [instX86, hf] using h0) hfr
      · exact h.1
  · intro g k hsc hnb
    obtain ⟨f, op, sp, hf, hop, hsp, hne, -, hneed⟩ := safepointCall_op (W := W) hsc
    obtain ⟨hlt, hret⟩ := hrets g f k op sp hf hop hsp hne
    have hk : k < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
    have hopk : f.ops.val[k] = op := (List.getElem?_eq_some_iff.mp hop).2
    obtain ⟨-, pc, hpc, this⟩ := hW g f hf k hk sp (by rw [hopk]; exact hneed hnb)
    rw [hret, Option.some.injEq] at hpc
    subst hpc
    show obj.stackMap (BitVec.ofNat 64 (VerifyLocalX86.encAddr out addrs g (k + 1))).toNat ≠ none
    rw [hsm', hto]; exact this
  · intro n
    show st.mach.atom_table.val.getD n "" = obj.atoms.getD n ""
    rw [hat]
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hatoms, hatab]
  · show st.mach.atom_table.val.length ≤ obj.atoms.length
    rw [hat]
    simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hatoms, hatab]
  · have names : st.mach.atom_table.val = obj.atoms := by
      rw [hat]
      simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hatoms, hatab]
    show BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN st.mach.atom_table.val = _
    rw [names]
  · show (st.mach.functions.val.map (·.ops.val)).length = obj.funcs.length
    rw [hfu']; simp [hflen]
  · intro g e he
    rw [hfu'] at he
    simp only [List.getElem?_map, Option.map_map] at he
    cases hc : out.funcs.val[g]? with
    | none => rw [hc] at he; cases he
    | some cf =>
      rw [hc] at he
      simp only [Option.map_some, Option.some.injEq, Function.comp] at he
      have hg : g < st.mach.functions.val.length := by
        rw [← hflen]; exact (List.getElem?_eq_some_iff.mp hc).1
      have hx : x86XEntryOf out g = e := by simp [x86XEntryOf, hc, ← he]
      show x86FuncAt out st.mach.functions.val.length (BitVec.ofNat 64 e) = some g
      rw [← hx]; exact x86FuncAt_entry hxd hg
  · intro g
    show ((st.mach.functions.val[g]?).map (·.mod_atom.val)).getD 0 = ((obj.funcs[g]?).map (·.2.1)).getD 0
    rw [hfu']
    simp only [List.getElem?_map, Option.map_map]
    rcases Nat.lt_or_ge g st.mach.functions.val.length with hg | hg
    · obtain ⟨f, c, hf, hc, hm⟩ := hmod g hg
      simp [hf, hc, hm]
    · have h1 : st.mach.functions.val[g]? = none := List.getElem?_eq_none hg
      have h2 : out.funcs.val[g]? = none := List.getElem?_eq_none (by omega)
      simp [h1, h2]
  · show (Image.ofProgram final).funIndexOf g = obj.funIndexOf g
    unfold Image.funIndexOf
    rw [hfu, hlf]
  · show obj.xret.map (BitVec.ofNat 64) = some (BitVec.ofNat 64 (x86XRetAddr out))
    have hx : obj.xret = (CompiledTables.ofProgram out).xret := by
      rw [hxr]; simp only [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hsyms]
    rw [hx, layout_xret h]; rfl

end BeamcProofs.Top.ProgOfImageX86
