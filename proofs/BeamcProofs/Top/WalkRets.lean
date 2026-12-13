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

end BeamcProofs.Top.WalkRets
