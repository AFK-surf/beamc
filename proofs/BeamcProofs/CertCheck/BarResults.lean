import BeamcProofs.CertCheck.PairedRow
import BeamcProofs.CertCheck.SrcPairs
import BeamcProofs.CertCheck.SyncRecord
import BeamcProofs.CertCheck.BarStepOnce

/-!
# A paired barrier's results are its row's leaves (EVENT-STEP; LV)

`bar_row_leaves`: when the src walk pairs a barrier at a row the checker numbers as the walk does
(`src_row_at`), the results the barrier recorded are the leaves of the row's destinations. The barrier's
table entry is of one of the certificate's pairs (`paired_results_rows`); on an accepted path every pair
is of its barrier's step (`walk_match`), and no two barriers have one step (`bars_nodup`), so it is this
pair's.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.PairedVal (Leaves RowRes Keyed)

private theorem usize_succ'' {a b : Usize} (h : a + 1#usize = ok b) : b.val = a.val + 1 := by
  have := UScalar.add_equiv a 1#usize
  rw [h] at this; simp at this; omega

/-- `tgt_event_loop0` finds an entry of the step when there is one. -/
theorem loop0_found {ps : certcheck_mach.path_check.P} {step : Std.U32} {v0 : alloc.vec.Vec Std.U32}
    {out : _} (h : certcheck_mach.path_check.tgt_event_loop0 ps step v0 0#usize = ok out)
    (hx : ∃ e ∈ ps.bar_res.val, e.1 = step) :
    ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
  unfold certcheck_mach.path_check.tgt_event_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.tgt_event_loop0.body ps step y.1 y.2)
    (fun y => (∃ j < y.2.val, ∃ e, ps.bar_res.val[j]? = some e ∧ e.1 = step) →
      ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = y.1)
    (fun out => ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    ?_ ?_ _ _ (by rintro ⟨j, hj, -⟩; simp at hj) h
  · rintro ⟨vs, jj⟩ y inv step0
    unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
    dsimp only at step0 inv
    rw [ite_eq_iff] at step0
    rcases step0 with ⟨-, step0⟩ | ⟨-, step0⟩
    · peel_bind step0 as ⟨i1, v⟩ with hv
      change (Std.bind _ _) = _ at step0
      peel_bind step0 as vs1 with hvs1
      peel_bind step0 as j1 with hj1
      ok_inj step0; subst step0
      have hj' := usize_succ'' hj1
      obtain ⟨hl, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hv
      dsimp only
      rw [hj']
      rintro ⟨j, hj, e, h1, h2⟩
      rw [ite_eq_iff] at hvs1
      rcases hvs1 with ⟨heq, hvs1⟩ | ⟨hne, hvs1⟩
      · rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)] at hvs1
        have e := Result.ok_injective hvs1; subst e
        exact ⟨_, List.getElem_mem hl, by rw [← he]; exact heq, by rw [← he]⟩
      · have e' := Result.ok_injective hvs1; subst e'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact inv ⟨j, hj, e, h1, h2⟩
        · rw [List.getElem?_eq_getElem hl, ← he] at h1
          cases h1
          exact absurd h2 hne
    · simp at step0
  · rintro ⟨vs, jj⟩ y inv step0
    unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
    dsimp only at step0 inv
    rw [ite_eq_iff] at step0
    rcases step0 with ⟨-, step0⟩ | ⟨hge, step0⟩
    · peel_bind step0 as ⟨i1, v⟩
      change (Std.bind _ _) = _ at step0
      peel_bind step0
      peel_bind step0
      simp at step0
    · rw [← ControlFlow.done.inj (Result.ok_injective step0)]
      obtain ⟨e, he, h1⟩ := hx
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
      have hge' : ¬ jj.val < ps.bar_res.val.length := hge
      exact inv ⟨j, by omega, e, by rw [List.getElem?_eq_getElem hj, hje], h1⟩

/-- `tgt_event_loop1` gives as many results as asked for: the paired values themselves when there are as
many. -/
theorem loop1_len {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {nres : Std.Usize}
    {vals res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.tgt_event_loop1 ar nres (alloc.vec.Vec.new Std.U32) vals 0#usize =
      ok (ar', res)) :
    res.val.length = nres.val ∧ (vals.val.length = nres.val → res.val = vals.val) := by
  unfold certcheck_mach.path_check.tgt_event_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.tgt_event_loop1.body nres vals y.1 y.2.1 y.2.2)
    (fun y => y.2.1.val.length = y.2.2.val ∧ y.2.2.val ≤ nres.val ∧
      (vals.val.length = nres.val → y.2.1.val = vals.val.take y.2.2.val))
    (fun y => y.2.val.length = nres.val ∧ (vals.val.length = nres.val → y.2.val = vals.val))
    ?_ ?_ _ _ ⟨by simp [alloc.vec.Vec.new], by simp, fun _ => by simp [alloc.vec.Vec.new]⟩ h
  · rintro ⟨a, rs, r⟩ y ⟨I1, I2, I3⟩ step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    dsimp only at step I1 I2 I3
    rw [ite_eq_iff] at step
    rcases step with ⟨hlt, step⟩ | ⟨-, step⟩
    · peel_bind step as ⟨a1, rs1⟩ with hm
      peel_bind step as r1 with hr1
      ok_inj step; subst step
      have hr' := usize_succ'' hr1
      have hlt' : r.val < nres.val := hlt
      dsimp only
      rw [ite_eq_iff] at hm
      rcases hm with ⟨-, hm⟩ | ⟨hne, hm⟩
      · peel_bind hm as i1 with hi1
        peel_bind hm as rs2 with h2
        ok_inj hm; obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨hl, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
        rw [push_val h2, hr']
        refine ⟨by simp [I1], by omega, fun hv => ?_⟩
        rw [I3 hv, List.take_succ_eq_append_getElem hl, he]
      · peel_bind hm as ⟨i1, a2⟩
        peel_bind hm as rs2 with h2
        ok_inj hm; obtain ⟨rfl, rfl⟩ := hm
        rw [push_val h2, hr']
        refine ⟨by simp [I1], by omega, fun hv => absurd ?_ hne⟩
        exact UScalar.eq_of_val_eq (by simpa using hv)
    · simp at step
  · rintro ⟨a, rs, r⟩ y ⟨I1, I2, I3⟩ step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    dsimp only at step I1 I2 I3
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨hge, step⟩
    · peel_bind step as ⟨a1, rs1⟩
      peel_bind step as r1
      simp at step
    · ok_inj step; subst step
      have hge' : ¬ r.val < nres.val := hge
      have e : r.val = nres.val := by omega
      refine ⟨by show rs.val.length = _; rw [I1, e], fun hv => ?_⟩
      show rs.val = _
      rw [I3 hv, List.take_of_length_le (by omega)]

set_option maxHeartbeats 3000000 in
/-- **What an accepted `Barrier` event records**: its results are the entry's of its step, if there is one
with as many. -/
theorem barrier_results {s : opt_verify.seg.Segment}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ res : alloc.vec.Vec Std.U32,
      ps1.bars.val = ps.bars.val ++ [{ step, op, imm, args, results := res, epoch := st.epoch }] ∧
      ((∃ e ∈ ps.bar_res.val, e.1 = step) → ∃ e ∈ ps.bar_res.val, e.1 = step ∧
        (e.2.val.length = res.val.length → res.val = e.2.val)) := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h as i
  peel_bind h as ss
  peel_bind h as nres
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, v11a, vals⟩ with h0
  have hf := loop0_found h0
  have k := loop0_log h0
  simp only at k
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := k
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar1, res⟩ with h1
  obtain ⟨n1, n2⟩ := loop1_len h1
  have key : (∃ e ∈ ps.bar_res.val, e.1 = step) → ∃ e ∈ ps.bar_res.val, e.1 = step ∧
      (e.2.val.length = res.val.length → res.val = e.2.val) := by
    intro hx
    obtain ⟨e, he, h2, h3⟩ := hf hx
    simp only at h3
    exact ⟨e, he, h2, fun hl => by rw [h3] at hl ⊢; exact n2 (hl.trans n1)⟩
  change (Std.bind _ _) = _ at h
  peel_bind h as prev
  change (Std.bind _ _) = _ at h
  peel_bind h as terms
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨b, ar3, st1, cur1⟩
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · peel_bind h as L
    peel_bind h as v13
    peel_bind h as b1
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h as l1'
      peel_bind h as v11
      peel_bind h as now
      peel_bind h as v12
      peel_bind h as v16 with h16
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨-, -, rfl, -⟩ := e
      exact ⟨res, push_val h16, key⟩
    · peel_bind h as now
      peel_bind h as now1
      peel_bind h as v11
      peel_bind h as v16 with h16
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨-, -, rfl, -⟩ := e
      exact ⟨res, push_val h16, key⟩
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])

/-- **No two barriers of a path have one step.** -/
theorem bars_nodup (R : BeamcProofs.SsaSym.W.Reads) {s : opt_verify.seg.Segment}
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd s) {ch : Slice Std.U32}
    {tr : List (Nat × Nat)} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P} (w : WalkRun s ch x0 ps0 n y ps) (h0 : x0.2.2.2.2 = true)
    (c0 : CurRun s ch x0.2.2.1 tr) (hb0 : ps0.bars.val = []) : (ps.bars.val.map (·.step)).Nodup := by
  induction w with
  | refl => rw [hb0]; simp
  | iter _ _ ih => exact ih
  | @event n ar st cur ev ps ar2 st2 ps1 cur2 hw ht ih =>
    cases tgt_event_rec R ht with
    | same _ _ _ e => rw [e]; exact ih
    | lit _ _ _ _ _ _ _ _ _ e _ => rw [e]; exact ih
    | gc _ _ _ _ _ _ _ _ e _ _ => rw [e]; exact ih
    | barrier res L prev nw _ _ _ _ e _ _ _ =>
      rw [e, List.map_append, List.nodup_append]
      refine ⟨ih, by simp, fun a ha b hb => ?_⟩
      obtain ⟨bar, hbar, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      exact BeamcProofs.CertCheck.BarStepOnce.barStep_once sf hw h0 c0 hb0 bar hbar

/-- **The barrier's results are the row's leaves.** `bars` / `bar_res`: the finished target record's, with
the pairing table of the path's start, in an arena `arE` that extends the table's; the barrier is the
`n`-th, its results the entry's of its step (`barrier_results`); the certificate's `n`-th pair names a row
the checker finds at its src step. -/
theorem bar_row_leaves {f : BeamcCore.Opt.ssa.SsaFunction} {pc : opt_verify.cut.PathCert}
    {px : certfmt.PathExt} {rd : Slice Bool} {ar3 ar4 arE : BeamcCore.Opt.ssa_sym.sym.Arena}
    {br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (g : BeamcProofs.CertCheck.AddSound.Grows ar4 arE)
    {psE : certcheck_mach.path_check.P} (m : PairsMatch px psE)
    (all : px.pairs.val.length ≤ psE.next_pair.val) (nd : (psE.bars.val.map (·.step)).Nodup)
    {n : Nat} {bar : certcheck_mach.path_check.Bar} (hbar : psE.bars.val[n]? = some bar)
    (hres : (∃ e ∈ br.val, e.1 = bar.step) → ∃ e ∈ br.val, e.1 = bar.step ∧
      (e.2.val.length = bar.results.val.length → bar.results.val = e.2.val))
    {ss : Std.U32} {b k : Std.Usize} (hp : px.pairs.val[n]? = some (bar.step, ss))
    (hrow : certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)))
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ins : BeamcCore.Opt.ssa.SsaInstr}
    (hsb : f.blocks.val[b.val]? = some sb) (hins : sb.instrs.val[k.val]? = some ins) (hk : Keyed ins)
    (len : (BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins).length = bar.results.val.length) :
    Leaves arE (BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins) bar.results.val ∧
      ∃ e ∈ br.val, e.1 = bar.step ∧ bar.results.val = e.2.val := by
  obtain ⟨T1, T2⟩ := BeamcProofs.CertCheck.PairedVal.paired_results_rows hpr
  obtain ⟨e, he, h1, h2⟩ := hres (T2 n bar.step ss b k sb ins hp hrow hsb hins hk)
  obtain ⟨i, ss', b', k', p1, p2, sb', ins', q1, q2, -, q4⟩ := T1 e he
  -- the entry's pair is the barrier's
  have hin : i = n := by
    have hi := (List.getElem?_eq_some_iff.mp p1).1
    obtain ⟨x, bar', x1, x2, x3⟩ := m.2 i (by omega)
    rw [p1] at x1
    cases x1
    have e1 : (psE.bars.val.map (·.step))[i]? = some bar.step := by
      rw [List.getElem?_map, x2]; simp only [Option.map_some, ← x3]; rw [h1]
    have e2 : (psE.bars.val.map (·.step))[n]? = some bar.step := by
      rw [List.getElem?_map, hbar]; rfl
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp e1
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp e2
    exact (List.Nodup.getElem_inj_iff nd).mp (e1.trans e2.symm)
  subst hin
  rw [p1] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  rw [p2] at hrow
  have er := Result.ok_injective hrow
  simp only [Option.some.injEq, Prod.mk.injEq] at er
  obtain ⟨rfl, rfl⟩ := er
  rw [hsb] at q1; cases q1
  rw [hins] at q2; cases q2
  have h3 := h2 (q4.1.trans len)
  refine ⟨?_, e, he, h1, h3⟩
  rw [h3]
  exact q4.mono g

end BeamcProofs.CertCheck.CutWalk
