import BeamcProofs.Sim.MachToIsa.VerifyStepAddr
import BeamcProofs.EncodeVerify

/-!
# `safepoint_rets` is the walk's safepoint returns (owner K2, for LV's `instX86_progOfImage`)

`finish_walk_sites` with one chunk `c` covering every function (`c.lo = 0`, `c.hi = n`) returns as
`safepoint_rets` (`t.2.2.2.2`) the walk's per-safepoint return addresses `c.sp`, cut per function
at the safepoint bases (`walk_bases_of`, `spBase`): safepoint `si` of function `g`'s return
address is `c.sp[spBase g + si]` (`retsRow_of_finish`).

The steps: `walk_bases_of` computes the prefix sums `spBase` (`walk_bases_of_val`);
`absorb_chunk` copies `c.sp` into `sp_pcs` from `sp_bases[c.lo]` (`absorb_loop_val`); and
`meta::safepoint_rows` reads safepoint `si` of `g` at `sp_pcs[sp_bases[g] + si]`
(`safepoint_rows_val`). LV's half gives `c.sp[spBase g + sp] = encAddr g (k + 1)`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.WalkRets

open beamc_core BeamcCore.Mach BeamcCore.Verify
open BeamcProofs BeamcProofs.EncodeVerify
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err vpush_ok)

/-- The first safepoint index of function `g` in the program-wide safepoint numbering: the
number of safepoints of the functions before it. -/
def spBase (prog : mach.PhysMachProgram) (g : Nat) : Nat :=
  ((prog.functions.val.take g).map (·.safepoints.val.length)).sum

theorem spBase_succ (prog : mach.PhysMachProgram) {g : Nat} (hg : g < prog.functions.val.length) :
    spBase prog (g + 1) = spBase prog g + prog.functions.val[g].safepoints.val.length := by
  unfold spBase
  rw [List.take_succ, List.map_append, List.sum_append, List.getElem?_eq_getElem hg]
  simp

/-! ## `walk_bases_of` -/

theorem walk_bases_loop_val (prog : mach.PhysMachProgram) :
    ∀ m (lb sb : alloc.vec.Vec Std.Usize) (nl ns fi : Std.Usize) {r},
      prog.functions.val.length - fi.val = m → fi.val ≤ prog.functions.val.length →
      sb.val.map (·.val) = (List.range fi.val).map (spBase prog) → ns.val = spBase prog fi.val →
      encode.verify.walk_bases_of_loop prog.functions (alloc.vec.Vec.len prog.functions) lb sb nl
        ns fi = ok r →
      r.2.1.val.map (·.val) = (List.range prog.functions.val.length).map (spBase prog) ∧
        r.2.2.2.val = spBase prog prog.functions.val.length := by
  intro m
  induction m with
  | zero =>
    intro lb sb nl ns fi r hm hle hsb hns h
    have hfi : fi.val = prog.functions.val.length := by omega
    have hge : ¬ (fi < alloc.vec.Vec.len prog.functions) := by
      intro hc; have : fi.val < prog.functions.val.length := hc; omega
    unfold encode.verify.walk_bases_of_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_bases_of_loop.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    exact ⟨by rw [hsb, hfi], by rw [hns, hfi]⟩
  | succ m ih =>
    intro lb sb nl ns fi r hm hle hsb hns h
    have hlt : fi < alloc.vec.Vec.len prog.functions := by
      show fi.val < prog.functions.val.length; omega
    have hlt' : fi.val < prog.functions.val.length := hlt
    unfold encode.verify.walk_bases_of_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_bases_of_loop.body, hlt, ite_true, lift, bind_ok] at hb
    obtain ⟨lb1, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨sb1, hsb1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨pmf, hpmf, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨nl1, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ns1, hns1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨fi1, hfi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    dsimp only at h
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hpmf
    have vfi1 := uadd_val hfi1
    have vns1 := uadd_val hns1
    have hfi1' : fi1.val = fi.val + 1 := by simpa using vfi1
    refine ih lb1 sb1 nl1 ns1 fi1 ?_ (by omega) ?_ ?_ (by
      unfold encode.verify.walk_bases_of_loop; exact h)
    · omega
    · rw [vpush_ok hsb1, List.map_append, hsb, hfi1', List.range_succ, List.map_append]
      simp [hns]
    · rw [vns1, hfi1', spBase_succ prog hlt', hns]
      simp [alloc.vec.Vec.len]

/-- **`walk_bases_of`'s safepoint bases are `spBase`**, for `g = 0 … n`. -/
theorem walk_bases_of_val {prog : mach.PhysMachProgram} {lbs sbs : alloc.vec.Vec Std.Usize}
    (h : encode.verify.walk_bases_of prog = ok (lbs, sbs)) :
    sbs.val.map (·.val) = (List.range (prog.functions.val.length + 1)).map (spBase prog) := by
  unfold encode.verify.walk_bases_of at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨lb1, sb1, nl, ns⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lb2, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sb2, hsb2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  obtain ⟨hv, hn⟩ := walk_bases_loop_val prog _ _ _ _ _ 0#usize rfl (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [spBase]) hl
  rw [vpush_ok hsb2, List.map_append, hv, List.range_succ, List.map_append]
  simp [hn]

/-! ## `absorb_chunk` copies the chunk's safepoint returns -/

theorem slice_update_ok' {α} {s : Slice α} {i : Std.Usize} {x : α} {t : Slice α}
    (h : Slice.update s i x = ok t) : i.val < s.val.length ∧ t.val = s.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rename_i y hy; simp at h; subst h
    have hi : i.val < s.val.length := by
      by_contra hc; simp [List.getElem?_eq_none (by omega : s.val.length ≤ i.val)] at hy
    exact ⟨hi, by simp⟩

/-- `absorb_chunk`'s copy loop from `k`: `sp_pcs[b + j] = v[j]` for `k ≤ j < |v|`, where
`b = sp_bases[i]`, and the words below `b + k` are kept. -/
theorem absorb_loop_val (i : Std.Usize) (v : alloc.vec.Vec Std.U32) (sbs : Slice Std.Usize)
    (b : Std.Usize) (hb : sbs.val[i.val]? = some b) :
    ∀ m (sp : Slice Std.U32) (k : Std.Usize) {r},
      v.val.length - k.val = m →
      encode.verify.absorb_chunk_loop i v sp sbs k = ok r →
      (∀ p, p < b.val + k.val → r.val[p]? = sp.val[p]?) ∧
      ∀ j, k.val ≤ j → j < v.val.length → r.val[b.val + j]? = v.val[j]? := by
  intro m
  induction m with
  | zero =>
    intro sp k r hm h
    have hge : ¬ (k < alloc.vec.Vec.len v) := by
      intro hc; have : k.val < v.val.length := hc; omega
    unfold encode.verify.absorb_chunk_loop at h
    rw [loop] at h
    obtain ⟨stp, hb', h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.absorb_chunk_loop.body, hge, ite_false] at hb'
    cases Result.ok_injective hb'
    dsimp only at h
    cases Result.ok_injective h
    exact ⟨fun _ _ => rfl, fun j hj hj' => by omega⟩
  | succ m ih =>
    intro sp k r hm h
    have hlt : k < alloc.vec.Vec.len v := by
      show k.val < v.val.length; omega
    unfold encode.verify.absorb_chunk_loop at h
    rw [loop] at h
    obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.absorb_chunk_loop.body, hlt, ite_true] at hstp
    obtain ⟨x, hx, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨b', hb', hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨p, hp, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨sp1, hsp1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨k1, hk1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    cases Result.ok_injective hstp
    dsimp only at h
    obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hx
    obtain ⟨hbi, rfl⟩ := sidx_ok _ _ _ hb'
    have hbb : sbs.val[i.val] = b := by
      rw [List.getElem?_eq_getElem hbi] at hb; simpa using hb
    have vp := uadd_val hp
    have vk1 := uadd_val hk1
    have hk1' : k1.val = k.val + 1 := by simpa using vk1
    obtain ⟨hlt1, hsp1v⟩ := slice_update_ok' hsp1
    have hpv : p.val = b.val + k.val := by rw [vp, hbb]
    obtain ⟨frame, copy⟩ := ih sp1 k1 (by omega) (by
      unfold encode.verify.absorb_chunk_loop; exact h)
    refine ⟨fun q hq => ?_, fun j hj hj' => ?_⟩
    · rw [frame q (by omega), hsp1v, List.getElem?_set_ne (by omega)]
    · rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · rw [frame _ (by omega), hsp1v, ← hpv, List.getElem?_set_self hlt1,
          List.getElem?_eq_getElem (by omega)]
      · exact copy j (by omega) hj'

/-! ## `meta::safepoint_rows` reads `sp_pcs` at the bases -/

/-- The per-safepoint loop of function `fi`: row entry `|row| + (si - si0)` is
`sp_pcs[sp_bases[fi] + si]`. -/
theorem rows_inner_val (out : encode.CompiledProgram) (sp_pcs : Slice Std.U32)
    (sbs : Slice Std.Usize) (fi : Std.Usize) (v : alloc.vec.Vec mach.MachSafepoint)
    (any needed : alloc.vec.Vec Bool) :
    ∀ m (clash : Bool) (row : alloc.vec.Vec (Std.U32 × Bool)) (si : Std.Usize) {r},
      v.val.length - si.val = m →
      encode.verify.meta.safepoint_rows_loop0_loop0 out sp_pcs sbs clash fi v any needed row si =
        ok r →
      r.2.val.take row.val.length = row.val ∧
      ∀ j, si.val ≤ j → j < v.val.length →
        ∃ b, sbs.val[fi.val]? = some b ∧
          (r.2.val[row.val.length + (j - si.val)]?).map (·.1) = sp_pcs.val[b.val + j]? := by
  intro m
  induction m with
  | zero =>
    intro clash row si r hm h
    have hge : ¬ (si < alloc.vec.Vec.len v) := by
      intro hc; have : si.val < v.val.length := hc; omega
    unfold encode.verify.meta.safepoint_rows_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.meta.safepoint_rows_loop0_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    exact ⟨by simp, fun j hj hj' => by omega⟩
  | succ m ih =>
    intro clash row si r hm h
    have hlt : si < alloc.vec.Vec.len v := by
      show si.val < v.val.length; omega
    unfold encode.verify.meta.safepoint_rows_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.meta.safepoint_rows_loop0_loop0.body, hlt, ite_true] at hstp
    obtain ⟨b, hb, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨q, hq, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨pc, hpc, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨_, _, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨_, _, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨_, _, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨row1, hrow1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨si1, hsi1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    cases Result.ok_injective hstp
    dsimp only at h
    obtain ⟨hbi, rfl⟩ := sidx_ok _ _ _ hb
    obtain ⟨hpci, rfl⟩ := sidx_ok _ _ _ hpc
    have vq := uadd_val hq
    have vsi1 := uadd_val hsi1
    have hsi1' : si1.val = si.val + 1 := by simpa using vsi1
    have hrow1v := vpush_ok hrow1
    obtain ⟨pre, rest⟩ := ih _ row1 si1 (by omega) (by
      unfold encode.verify.meta.safepoint_rows_loop0_loop0; exact h)
    have hlen1 : row1.val.length = row.val.length + 1 := by rw [hrow1v]; simp
    have hpre : r.2.val.take row.val.length = row.val := by
      have := congrArg (List.take row.val.length) pre
      rw [List.take_take, hrow1v, List.take_append_of_le_length (by simp)] at this
      simpa [Nat.min_eq_left (by omega : row.val.length ≤ row1.val.length)] using this
    refine ⟨hpre, fun j hj hj' => ⟨sbs.val[fi.val], List.getElem?_eq_getElem hbi, ?_⟩⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · have hat : r.2.val[row.val.length]? = row1.val[row.val.length]? := by
        rw [← List.getElem?_take_of_lt (j := row1.val.length) (by omega), pre]
      have e : sp_pcs.val[sbs.val[fi.val].val + si.val]? = some sp_pcs.val[q.val] := by
        rw [← vq]; exact List.getElem?_eq_getElem hpci
      rw [Nat.sub_self, Nat.add_zero, hat, hrow1v, List.getElem?_append_right (by simp), e]
      simp
    · obtain ⟨b', hb', e⟩ := rest j (by omega) hj'
      rw [List.getElem?_eq_getElem hbi] at hb'
      cases hb'
      rw [show row.val.length + (j - si.val) = row1.val.length + (j - si1.val) by omega]
      exact e

/-- `safepoint_rows`' per-function loop from `fi`: the row of function `g` reads safepoint `si`
at `sp_pcs[sp_bases[g] + si]`. -/
theorem rows_outer_val (v : alloc.vec.Vec mach.PhysMachFunction) (out : encode.CompiledProgram)
    (sp_pcs : Slice Std.U32) (sbs : Slice Std.Usize) :
    ∀ m (rows : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))) (clash : Bool) (fi : Std.Usize) {r},
      v.val.length - fi.val = m →
      encode.verify.meta.safepoint_rows_loop0 v out sp_pcs sbs rows clash fi = ok r →
      r.1.val.take rows.val.length = rows.val ∧
      ∀ g (f : mach.PhysMachFunction), fi.val ≤ g → v.val[g]? = some f →
        ∃ row, r.1.val[rows.val.length + (g - fi.val)]? = some row ∧
          ∀ si, si < f.safepoints.val.length → ∃ b, sbs.val[g]? = some b ∧
            (row.val[si]?).map (·.1) = sp_pcs.val[b.val + si]? := by
  intro m
  induction m with
  | zero =>
    intro rows clash fi r hm h
    have hge : ¬ (fi < alloc.vec.Vec.len v) := by
      intro hc; have : fi.val < v.val.length := hc; omega
    unfold encode.verify.meta.safepoint_rows_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.meta.safepoint_rows_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    refine ⟨by simp, fun g f hg hf => ?_⟩
    have := (List.getElem?_eq_some_iff.mp hf).1
    omega
  | succ m ih =>
    intro rows clash fi r hm h
    have hlt : fi < alloc.vec.Vec.len v := by
      show fi.val < v.val.length; omega
    unfold encode.verify.meta.safepoint_rows_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.meta.safepoint_rows_loop0.body, hlt, ite_true] at hstp
    obtain ⟨f0, hf0, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨_, _, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨⟨clash1, row1⟩, hrow, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨rows1, hrows1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨fi1, hfi1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    cases Result.ok_injective hstp
    dsimp only at h
    obtain ⟨hfi, rfl⟩ := vidx_ok _ _ _ hf0
    have vfi1 := uadd_val hfi1
    have hfi1' : fi1.val = fi.val + 1 := by simpa using vfi1
    have hrows1v := vpush_ok hrows1
    obtain ⟨pre, rest⟩ := ih rows1 clash1 fi1 (by omega) (by
      unfold encode.verify.meta.safepoint_rows_loop0; exact h)
    obtain ⟨_, inner⟩ := rows_inner_val out sp_pcs sbs fi _ _ _ _ _ _ 0#usize rfl hrow
    have hpre : r.1.val.take rows.val.length = rows.val := by
      have := congrArg (List.take rows.val.length) pre
      rw [List.take_take, hrows1v, List.take_append_of_le_length (by simp)] at this
      simpa [Nat.min_eq_left (by rw [hrows1v]; simp : rows.val.length ≤ rows1.val.length)] using this
    refine ⟨hpre, fun g f hg hf => ?_⟩
    rcases Nat.eq_or_lt_of_le hg with rfl | hg
    · refine ⟨row1, ?_, fun si hsi => ?_⟩
      · rw [Nat.sub_self, Nat.add_zero,
          ← List.getElem?_take_of_lt (j := rows1.val.length) (by rw [hrows1v]; simp), pre,
          hrows1v]
        simp
      · have hfeq : v.val[fi.val] = f := by
          rw [List.getElem?_eq_getElem hfi] at hf; simpa using hf
        obtain ⟨b, hb, e⟩ := inner si (by simp) (by rw [hfeq]; exact hsi)
        refine ⟨b, hb, ?_⟩
        simpa [alloc.vec.Vec.with_capacity] using e
    · obtain ⟨row, hrow', e⟩ := rest g f (by omega) hf
      refine ⟨row, ?_, e⟩
      rw [show rows.val.length + (g - fi.val) = rows1.val.length + (g - fi1.val) by
        rw [hrows1v]; simp; omega]
      exact hrow'

/-- **`safepoint_rows`** accepting: function `g`'s row reads safepoint `si` at
`sp_pcs[sp_bases[g] + si]`. -/
theorem safepoint_rows_val {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {sp_pcs : Slice Std.U32} {sbs : Slice Std.Usize} {rows}
    (h : encode.verify.meta.safepoint_rows prog out sp_pcs sbs = ok (.Ok rows)) :
    ∀ g (f : mach.PhysMachFunction), prog.functions.val[g]? = some f →
      ∀ si, si < f.safepoints.val.length → ∃ b, sbs.val[g]? = some b ∧
        retOf (retsRow rows g) si = (sp_pcs.val[b.val + si]?).map (·.val) := by
  unfold encode.verify.meta.safepoint_rows at h
  obtain ⟨⟨rows1, clash⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases clash
  · have hr : rows1 = rows := by simpa using h
    subst hr
    obtain ⟨_, rest⟩ := rows_outer_val prog.functions out sp_pcs sbs _ _ _ 0#usize rfl hl
    intro g f hf si hsi
    obtain ⟨row, hrow, e⟩ := rest g f (Nat.zero_le _) hf
    obtain ⟨b, hb, e⟩ := e si hsi
    refine ⟨b, hb, ?_⟩
    have hrow' : rows1.val[g]? = some row := by
      simpa [alloc.vec.Vec.with_capacity] using hrow
    unfold retOf retsRow
    rw [hrow']
    simp only
    rw [show (row.val[si]?).map (·.1.val) = ((row.val[si]?).map (·.1)).map (·.val) by
      cases row.val[si]? <;> rfl, e]
  · exfalso
    simp at h
    all_goals (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h)

/-! ## `absorb_chunk` and the chunk loop -/

/-- **`absorb_chunk`** keeping `ok`: the chunk's safepoint returns are exactly the bases' range
`[sp_bases[lo], sp_bases[hi])`, copied into `sp_pcs` from `sp_bases[lo]`. -/
theorem absorb_ok {c : encode.verify.WalkChunk} {cw : encode.verify.Walk}
    {master : Option encode.verify.Walk} {seen : Slice Bool} {sp : Slice Std.U32}
    {sbs : Slice Std.Usize} {entries : encode.verify.Entries} {m seen' sp' e'}
    (h : encode.verify.absorb_chunk c cw master true seen sp sbs entries = ok ((m, true), seen', sp', e')) :
    ∃ b hb : Std.Usize, sbs.val[c.lo.val]? = some b ∧ sbs.val[c.hi.val]? = some hb ∧
      c.sp.val.length + b.val = hb.val ∧
      ∀ j, j < c.sp.val.length → sp'.val[b.val + j]? = c.sp.val[j]? := by
  unfold encode.verify.absorb_chunk at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [ite_true] at h
  obtain ⟨⟨bm, seen1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hb, hhb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hbb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨d, hd, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hcond
    obtain ⟨sp1, hsp1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hsp' : sp' = sp1 := by
      cases master with
      | none =>
        have := Result.ok_injective h
        simp only [Prod.mk.injEq] at this
        exact this.2.2.1.symm
      | some mm =>
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        have := Result.ok_injective h
        simp only [Prod.mk.injEq] at this
        exact this.2.2.1.symm
    subst hsp'
    obtain ⟨hhi, rfl⟩ := sidx_ok _ _ _ hhb
    obtain ⟨hlo, rfl⟩ := sidx_ok _ _ _ hbb
    have diff := UScalar.sub_equiv sbs.val[c.hi.val] sbs.val[c.lo.val]
    rw [hd] at diff
    have hdv : sbs.val[c.hi.val].val = d.val + sbs.val[c.lo.val].val := diff.2.1
    have hlen : (alloc.vec.Vec.len c.sp) = d := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond.2
    have hlen' : c.sp.val.length = d.val := by
      rw [← hlen]; rfl
    refine ⟨_, _, List.getElem?_eq_getElem hlo, List.getElem?_eq_getElem hhi, by omega,
      fun j hj => ?_⟩
    exact (absorb_loop_val c.lo c.sp sbs _ (List.getElem?_eq_getElem hlo) _ sp 0#usize rfl hsp1).2 j
      (by simp) hj
  · have := Result.ok_injective h
    simp at this

theorem finish_loop1_true (n : Std.Usize) (seen : alloc.vec.Vec Bool) :
    ∀ m (ok1 : Bool) (fi : Std.Usize),
      n.val - fi.val = m → encode.verify.finish_walk_sites_loop1 n seen ok1 fi = ok true →
      ok1 = true := by
  intro m
  induction m with
  | zero =>
    intro ok1 fi hm h
    have hge : ¬ (fi < n) := by intro hc; have : fi.val < n.val := hc; omega
    unfold encode.verify.finish_walk_sites_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.finish_walk_sites_loop1.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    exact Result.ok_injective h
  | succ m ih =>
    intro ok1 fi hm h
    have hlt : fi < n := by show fi.val < n.val; omega
    unfold encode.verify.finish_walk_sites_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.finish_walk_sites_loop1.body, hlt, ite_true] at hstp
    obtain ⟨bb, _, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨fi1, hfi1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    cases Result.ok_injective hstp
    dsimp only at h
    have vfi1 := uadd_val hfi1
    have := ih _ fi1 (by simp at vfi1; omega) (by unfold encode.verify.finish_walk_sites_loop1; exact h)
    simp only [Bool.and_eq_true] at this
    exact this.1

/-- The chunk loop of `finish_walk_sites` over one chunk, ending with `ok`: the chunk was absorbed
(`absorb_ok`). -/
theorem finish_loop0_one {mout : encode.verify.WalkOut} {sbs : alloc.vec.Vec Std.Usize}
    {sp : alloc.vec.Vec Std.U32} {seen : alloc.vec.Vec Bool} {mout1 : encode.verify.WalkOut}
    {entries : encode.verify.Entries} {chunks : alloc.vec.Vec encode.verify.WalkChunk}
    {c : encode.verify.WalkChunk} (hc : chunks.val = [c]) {r}
    (h : encode.verify.finish_walk_sites_loop0 mout sbs sp seen none mout1 entries true chunks
      0#usize = ok r)
    (hok : r.2.2.2.2.2 = true) :
    ∃ b hb : Std.Usize, sbs.val[c.lo.val]? = some b ∧ sbs.val[c.hi.val]? = some hb ∧
      c.sp.val.length + b.val = hb.val ∧
      ∀ j, j < c.sp.val.length → r.1.val[b.val + j]? = c.sp.val[j]? := by
  have hlt : (0#usize : Std.Usize) < alloc.vec.Vec.len chunks := by
    show (0 : Nat) < chunks.val.length; rw [hc]; simp
  unfold encode.verify.finish_walk_sites_loop0 at h
  rw [loop] at h
  obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.finish_walk_sites_loop0.body, hlt, ite_true, lift, bind_ok] at hb
  obtain ⟨⟨wc, back⟩, hwc, hb⟩ := (bind_eq_ok _ _ _).mp hb
  obtain ⟨_, hwcv, rfl⟩ := Sim.VerifyStepAddr.vidx_mut_ok hwc
  obtain ⟨w0, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
  try dsimp only [core.mem.replace] at hb
  obtain ⟨⟨wc1, back1⟩, hwc1, hb⟩ := (bind_eq_ok _ _ _).mp hb
  obtain ⟨_, hwc1e, rfl⟩ := Sim.VerifyStepAddr.vidx_mut_ok hwc1
  try dsimp only [core.mem.replace] at hb
  obtain ⟨wc2, hwc2, hb⟩ := (bind_eq_ok _ _ _).mp hb
  obtain ⟨_, hwc2e⟩ := vidx_ok _ _ _ hwc2
  obtain ⟨⟨⟨m, o⟩, s3, s4, entries1⟩, habs, hb⟩ := (bind_eq_ok _ _ _).mp hb
  obtain ⟨mout2, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
  obtain ⟨ci1, hci1, hb⟩ := (bind_eq_ok _ _ _).mp hb
  cases Result.ok_injective hb
  dsimp only at h
  have vci := uadd_val hci1
  have hge : ¬ (ci1 < alloc.vec.Vec.len (alloc.vec.Vec.set (alloc.vec.Vec.set chunks 0#usize
      { wc with w := w0 }) 0#usize { wc1 with o := mout })) := by
    intro hcc
    have : ci1.val < (alloc.vec.Vec.set (alloc.vec.Vec.set chunks 0#usize { wc with w := w0 })
        0#usize { wc1 with o := mout }).val.length := hcc
    rw [Sim.VerifyStepAddr.vset_len, Sim.VerifyStepAddr.vset_len, hc] at this
    simp at vci this; omega
  rw [loop] at h
  obtain ⟨stp2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [encode.verify.finish_walk_sites_loop0.body, hge, ite_false] at hb2
  cases Result.ok_injective hb2
  dsimp only at h
  cases Result.ok_injective h
  simp only at hok
  subst hok
  have hwc2c : wc2.lo = c.lo ∧ wc2.hi = c.hi ∧ wc2.sp = c.sp := by
    subst hwcv
    simp [hwc2e, hwc1e, alloc.vec.Vec.set_val_eq, hc]
  obtain ⟨b, hb', hlo, hhi, hlen, copy⟩ := absorb_ok habs
  rw [hwc2c.1] at hlo; rw [hwc2c.2.1] at hhi; rw [hwc2c.2.2] at hlen copy
  refine ⟨b, hb', by simpa [alloc.vec.Vec.deref] using hlo, by simpa [alloc.vec.Vec.deref] using hhi,
    hlen, fun j hj => ?_⟩
  exact copy j hj

theorem spBase_le (prog : mach.PhysMachProgram) :
    ∀ d g, g + d ≤ prog.functions.val.length → spBase prog g ≤ spBase prog (g + d) := by
  intro d
  induction d with
  | zero => intro g _; simp
  | succ d ih =>
    intro g hg
    have := ih g (by omega)
    rw [show g + (d + 1) = (g + d) + 1 by omega, spBase_succ prog (by omega)]
    omega

set_option maxHeartbeats 1000000 in
/-- **`safepoint_rets` is the walk's safepoint returns** (one chunk over every function):
safepoint `si` of function `g` returns to `c.sp[spBase g + si]`. -/
theorem retsRow_of_finish {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {chunks : alloc.vec.Vec encode.verify.WalkChunk}
    {c : encode.verify.WalkChunk} {t}
    (h : encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok t))
    (hc : chunks.val = [c]) (hlo : c.lo.val = 0) (hhi : c.hi.val = prog.functions.val.length) :
    ∀ g (f : mach.PhysMachFunction), prog.functions.val[g]? = some f →
      ∀ si, si < f.safepoints.val.length →
        retOf (retsRow t.2.2.2.2 g) si = (c.sp.val[spBase prog g + si]?).map (·.val) := by
  unfold encode.verify.finish_walk_sites at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨lbs, sbs⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mout, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sp1, seen1, master, mout1, entries, ok1⟩ := r0
  try dsimp only at h
  obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases master with
  | none => verr_absurd
  | some m =>
  try dsimp only at h
  split at h
  rotate_left
  · verr_absurd
  rename_i hok2t
  have hok1 : ok1 = true :=
    finish_loop1_true _ _ _ ok1 0#usize rfl (by rw [hok2t] at hok2; exact hok2)
  obtain ⟨b, hb, hblo, hbhi, hlen, copy⟩ := finish_loop0_one hc hl0 hok1
  have hsbs := walk_bases_of_val hwb
  have sbs_at : ∀ g, g ≤ prog.functions.val.length → ∀ x : Std.Usize, sbs.val[g]? = some x →
      x.val = spBase prog g := by
    intro g hg x hx
    have e := congrArg (fun l => l[g]?) hsbs
    simp only [List.getElem?_map, hx, List.getElem?_range (by omega : g < prog.functions.val.length + 1)] at e
    simpa using e
  have hb0 : b.val = 0 := by
    have := sbs_at 0 (Nat.zero_le _) b (by rw [← hlo]; exact hblo)
    simpa [spBase] using this
  have hbn : hb.val = spBase prog prog.functions.val.length :=
    sbs_at prog.functions.val.length (Nat.le_refl _) hb (by rw [← hhi]; exact hbhi)
  chk u0
  chk u1
  chk u2
  chk2 val m1
  chk u4
  chk u5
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
  intro g f hf si hsi
  have hg : g < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨b', hb', e⟩ := safepoint_rows_val h9 g f hf si hsi
  have hb'v : b'.val = spBase prog g := sbs_at g (by omega) b' (by simpa [alloc.vec.Vec.deref] using hb')
  have hfg : prog.functions.val[g] = f := by
    rw [List.getElem?_eq_getElem hg] at hf; simpa using hf
  have hin : spBase prog g + si < c.sp.val.length := by
    have h1 := spBase_succ prog hg
    have h2 := spBase_le prog (prog.functions.val.length - (g + 1)) (g + 1) (by omega)
    rw [show g + 1 + (prog.functions.val.length - (g + 1)) = prog.functions.val.length by omega] at h2
    rw [hfg] at h1
    omega
  rw [e, hb'v]
  have := copy (spBase prog g + si) hin
  rw [hb0, Nat.zero_add] at this
  simpa [alloc.vec.Vec.deref] using congrArg (Option.map (·.val)) this

end BeamcProofs.Top.WalkRets
