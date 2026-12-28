import BeamcProofs.Top.NarrowTryWorkers

/-!
# `GoodELen` across non-`exc_edge` `FnLift` helpers (`NarrowTryData`)

Uses `NarrowTryWorkers.try_effects` to prove `GoodELen` preservation for `init_y_nil`, `kill_y`,
`lift_init_yregs`, `lift_stack`, `lift_nif_start`, `lift_metadata`, and `lift_data`.
-/

namespace BeamcProofs.Top.NarrowTryData

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.NarrowRawTryEdges (GoodE)
open BeamcProofs.Top.NarrowTryBase
open BeamcProofs.Top.NarrowTryWorkers

theorem init_y_nil_loop_body {m : beam.BeamModule} (n : U32) (self : FnLift) (y : U32) :
    HoldsG (FnLift.init_y_nil_loop.body n self y)
      (flowGoodG (fun c => GoodELen m self c.1) (GoodELen m self)) True := by
  unfold FnLift.init_y_nil_loop.body; try_effects
  intro out ⟨⟨_, g1⟩, g2⟩ eq
  obtain rfl := Result.ok_injective eq
  exact goodELen_trans (goodELen_trans g1 g2) (goodELen_of_fields rfl rfl rfl rfl)

theorem init_y_nil {m : beam.BeamModule} (self : FnLift) (n : U32) :
    HoldsG (FnLift.init_y_nil self n) (GoodELen m self) True := by
  unfold FnLift.init_y_nil FnLift.init_y_nil_loop
  exact holdsG_mono
    (holdsG_loop (cursor := fun c : FnLift × U32 => GoodELen m self c.1)
      (fun ⟨cs, cy⟩ out hinv step =>
        match out with
        | cont c' => goodELen_trans hinv (init_y_nil_loop_body n cs cy (cont c') trivial step)
        | done r => goodELen_trans hinv (init_y_nil_loop_body n cs cy (done r) trivial step)))
    (fun _ => goodELen_refl m self)

theorem kill_y {m : beam.BeamModule} (self : FnLift) :
    HoldsG (FnLift.kill_y self) (GoodELen m self) True := by
  intro after _ run
  unfold FnLift.kill_y FnLift.kill_y_loop at run
  obtain ⟨out, lpRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  have h := BeamcProofs.Opt.Escape.loop_success
    (fun (self1, y1) => FnLift.kill_y_loop.body self1 y1)
    (fun c : FnLift × U32 => c.1.blocks = self.blocks ∧ c.1.cur = self.cur ∧
      c.1.ssa_of = self.ssa_of ∧ c.1.hstack = self.hstack ∧
      c.1.label_block = self.label_block)
    (fun o => o.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.blocks ∧
      o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.cur ∧
      o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.ssa_of ∧
      o.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = self.hstack ∧
      o.2.2.2.2.2.2.2.2.1 = self.label_block)
    (by
      rintro ⟨s, y⟩ ⟨s1, y1⟩ hf step
      unfold FnLift.kill_y_loop.body at step
      dsimp only at step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        exact hf
      · cases Result.ok_injective step)
    (by
      rintro ⟨s, y⟩ o hf step
      unfold FnLift.kill_y_loop.body at step
      dsimp only at step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
        exact hf)
    (self, 0#u32) out ⟨rfl, rfl, rfl, rfl, rfl⟩ lpRun
  exact goodELen_of_fields h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem lift_init_yregs_loop_body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (idx : Usize) (l : Slice beam.BeamArg)
    (self : FnLift) (k : Usize) :
    HoldsG (FnLift.lift_init_yregs_loop.body s a bm mc s1 idx l self k)
      (flowGoodG (fun c => GoodELen bm self c.1) (fun out => GoodELen bm self out.2)) True := by
  unfold FnLift.lift_init_yregs_loop.body; try_effects

theorem lift_init_yregs (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    HoldsG (FnLift.lift_init_yregs self input a idx)
      (fun out => GoodELen input.m self out.2) True := by
  intro out _ run
  unfold FnLift.lift_init_yregs FnLift.lift_init_yregs_loop at run
  obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨l, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (cs, ck) => FnLift.lift_init_yregs_loop.body input.atoms input.extra input.m
      input.mc input.lits idx l cs ck)
    (fun c : FnLift × Usize => GoodELen input.m self c.1)
    (fun o => GoodELen input.m self o.2)
    (fun ⟨cs, ck⟩ ⟨cs', ck'⟩ hinv step =>
      goodELen_trans hinv (lift_init_yregs_loop_body _ _ _ _ _ _ _ cs ck (cont (cs', ck')) trivial step))
    (fun ⟨cs, ck⟩ o hinv step =>
      goodELen_trans hinv (lift_init_yregs_loop_body _ _ _ _ _ _ _ cs ck (done o) trivial step))
    (self, 0#usize) out (goodELen_refl _ _) run

theorem new_block_fresh (self : FnLift) (fits : self.blocks.val.length < 2 ^ 32)
    {t : ssa.BlockId} {after : FnLift}
    (run : FnLift.new_block self = ok (t, after)) :
    t.val = self.blocks.val.length ∧
    after.blocks.val.length = self.blocks.val.length + 1 ∧
    (∀ i, i < self.blocks.val.length → after.blocks.val[i]? = self.blocks.val[i]?) ∧
    ∃ blk, after.blocks.val[t.val]? = some blk ∧ blk.term = .Unreachable := by
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨eb, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have hval := BeamcProofs.Ssa.push_ok _ _ _ pushed
  have hcast : (UScalar.cast UScalarTy.U32 self.blocks.len).val = self.blocks.val.length := by
    have h1 : (UScalar.cast UScalarTy.U32 self.blocks.len).val = self.blocks.len.val % 2 ^ 32 := by
      simp [UScalar.cast_val_eq]
    rw [h1]
    have h2 : self.blocks.len.val = self.blocks.val.length := rfl
    rw [h2]
    exact Nat.mod_eq_of_lt fits
  refine ⟨by simpa using hcast, by rw [hval, List.length_append]; simp, ?_, ?_⟩
  · intro i hi
    rw [hval, List.getElem?_append_left hi]
  · exact ⟨ssa.SsaBlock.mk (UScalar.cast UScalarTy.U32 self.blocks.len)
        (alloc.vec.Vec.new ssa.ValId) (alloc.vec.Vec.new ssa.SsaInstr) ssa.SsaTerm.Unreachable, by
      change eb.val[(UScalar.cast UScalarTy.U32 self.blocks.len).val]? = _
      rw [hval, hcast, List.getElem?_append_right (Nat.le_refl _)]
      simp, rfl⟩

theorem set_cur_goodE {m : beam.BeamModule} {s : FnLift} {b : ssa.BlockId}
    (hb : ∃ blk, s.blocks.val[b.val]? = some blk ∧ blk.term = .Unreachable) :
    GoodELen m s { s with cur := some b } := by
  refine ⟨Nat.le_refl _, fun _ ⟨hp, _, hs⟩ => ⟨hp, ?_, hs⟩⟩
  intro c hc
  obtain rfl := Option.some.inj hc
  exact hb

private theorem slice_index_mut_set {α : Type} (s : Slice α) (i : Usize) (a : α)
    (back : α → Slice α) (h : s.index_mut_usize i = ok (a, back)) :
    ∀ x, (back x).val = s.val.set i.val x := by
  intro x
  unfold Slice.index_mut_usize at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  simp [Slice.set_val_eq]

theorem terminate_preserves_other (self : FnLift) (term : ssa.SsaTerm)
    {after : FnLift} (run : FnLift.terminate self term = ok after)
    {b : Nat} (hne : ∀ c, self.cur = some c → c.val ≠ b) :
    after.blocks.val[b]? = self.blocks.val[b]? := by
  unfold FnLift.terminate at run
  simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at run
  obtain ⟨⟨s1, o⟩, htb, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  cases hc : self.cur with
  | none =>
    simp only [hc] at htb
    unfold ssa.lift.terminate_block at htb
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective htb)
    rfl
  | some c =>
    simp only [hc] at htb
    unfold ssa.lift.terminate_block at htb
    obtain ⟨w, hw, htb⟩ := (bind_eq_ok _ _ _).mp htb
    have hw_val : w.val = c.val := by
      simp only [lift] at hw
      obtain rfl := Result.ok_injective hw
      rw [UScalar.cast_val_eq]
      have hlt : c.val < 2 ^ 32 := by
        have := c.hBounds; simp [UScalar.max] at this; omega
      have hge : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq with
        | inl h => simp [UScalarTy.numBits, h]
        | inr h => simp [UScalarTy.numBits, h]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hge)
    obtain ⟨⟨sb0, back0⟩, idxRun0, htb⟩ := (bind_eq_ok _ _ _).mp htb
    simp only [uncurry_apply_pair] at htb
    obtain ⟨⟨sb1, back1⟩, idxRun1, htb⟩ := (bind_eq_ok _ _ _).mp htb
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective htb)
    have hcb : c.val ≠ b := hne c hc
    have hne_wb : w.val ≠ b := by omega
    change (back1 _).val[b]? = self.blocks.val[b]?
    rw [slice_index_mut_set _ _ _ _ idxRun1 _]
    rw [List.getElem?_set_ne hne_wb]
    rw [slice_index_mut_set _ _ _ _ idxRun0 _]
    rw [List.getElem?_set_ne hne_wb]
    rfl

theorem lift_nif_start (self : FnLift) (input : LiftInput) (idx : Usize) :
    HoldsG (FnLift.lift_nif_start self input idx)
      (fun out => GoodELen input.m self out.2) True := by
  intro ⟨res, after⟩ _ run
  unfold FnLift.lift_nif_start at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨s1, h1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact WorkerE.prim0_none (m := input.m) self _ _ s1 trivial h1
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Bind.bind, bind_ok] at run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact goodELen_refl _ _
      | Ok args =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [lift, bind_ok, uncurry_apply_pair] at run
        obtain ⟨⟨mv, s1⟩, h1, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨fv, s2⟩, h2, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨av, s3⟩, h3, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨loaded, s4⟩, h4, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s5, h5, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨nif_bb, s6⟩, h6, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨cont1, s7⟩, h7, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s8, h8, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s9, h9, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        have g1 := WorkerE.const_atom_g (m := input.m) self _ (mv, s1) trivial h1
        have g2 := WorkerE.const_atom_g (m := input.m) s1 _ (fv, s2) trivial h2
        have g3 := WorkerE.const_small (m := input.m) s2 _ (av, s3) trivial h3
        have g4 := WorkerE.new_val (m := input.m) s3 _ (loaded, s4) trivial h4
        have g5 := WorkerE.emit (m := input.m) s4 _ (by trivial) s5 trivial h5
        have g6 := WorkerE.new_block (m := input.m) s5 (nif_bb, s6) trivial h6
        have g7 := WorkerE.new_block (m := input.m) s6 (cont1, s7) trivial h7
        have g8 := WorkerE.terminate (m := input.m) s7 _ s8 trivial h8
        have g9 := WorkerE.terminate (m := input.m) { s8 with cur := some nif_bb } _ s9 trivial h9
        have hprefix := goodELen_trans g1 (goodELen_trans g2 (goodELen_trans g3 (goodELen_trans g4
          (goodELen_trans g5 (goodELen_trans g6 (goodELen_trans g7 g8))))))
        refine ⟨Nat.le_trans hprefix.1 g9.1, fun hfits hg => ?_⟩
        have hfits9 : s9.blocks.val.length < 2 ^ 32 := hfits
        have hlen6 : s5.blocks.val.length ≤ s6.blocks.val.length := g6.1
        have hlen7 : s6.blocks.val.length ≤ s7.blocks.val.length := g7.1
        have hlen8 : s7.blocks.val.length ≤ s8.blocks.val.length := g8.1
        have hlen9 : s8.blocks.val.length ≤ s9.blocks.val.length := g9.1
        have hg5 := (goodELen_trans g1 (goodELen_trans g2 (goodELen_trans g3
          (goodELen_trans g4 g5)))).2 (by omega) hg
        have hg8 := hprefix.2 (by omega) hg
        have ⟨hnif_eq, hnif_len, _, hnif_un⟩ := new_block_fresh s5 (by omega) h6
        have ⟨hcont_eq, _, hcont_keep, hcont_un⟩ := new_block_fresh s6 (by omega) h7
        have hs6_cur : s6.cur = s5.cur := by
          unfold FnLift.new_block at h6; simp only [lift, bind_ok] at h6
          obtain ⟨_, _, h6⟩ := (bind_eq_ok _ _ _).mp h6
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h6); rfl
        have hs7_cur : s7.cur = s5.cur := by
          unfold FnLift.new_block at h7; simp only [lift, bind_ok] at h7
          obtain ⟨_, _, h7⟩ := (bind_eq_ok _ _ _).mp h7
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h7); exact hs6_cur
        have hc_lt : ∀ c, s7.cur = some c → c.val < s5.blocks.val.length := by
          intro c hc
          rw [hs7_cur] at hc
          obtain ⟨blk, hb, _⟩ := hg5.2.1 c hc
          exact (List.getElem?_eq_some_iff.mp hb).1
        have hnif_ne : ∀ c, s7.cur = some c → c.val ≠ nif_bb.val := by
          intro c hc; have := hc_lt c hc; omega
        have hnif_in_s8 : ∃ blk, s8.blocks.val[nif_bb.val]? = some blk ∧ blk.term = .Unreachable := by
          obtain ⟨blk, hb, hu⟩ := hnif_un
          refine ⟨blk, ?_, hu⟩
          rw [terminate_preserves_other s7 _ h8 hnif_ne, hcont_keep nif_bb.val (by omega)]
          exact hb
        have hcont_ne : ∀ c, s7.cur = some c → c.val ≠ cont1.val := by
          intro c hc; have := hc_lt c hc; omega
        have hcont_in_s8 : ∃ blk, s8.blocks.val[cont1.val]? = some blk ∧ blk.term = .Unreachable := by
          obtain ⟨blk, hb, hu⟩ := hcont_un
          refine ⟨blk, ?_, hu⟩
          rw [terminate_preserves_other s7 _ h8 hcont_ne]; exact hb
        have hcont_in_s9 : ∃ blk, s9.blocks.val[cont1.val]? = some blk ∧ blk.term = .Unreachable := by
          obtain ⟨blk, hb, hu⟩ := hcont_in_s8
          refine ⟨blk, ?_, hu⟩
          rw [terminate_preserves_other { s8 with cur := some nif_bb } _ h9
            (by intro c hc; obtain rfl := Option.some.inj hc; omega)]
          exact hb
        have hg8' := (set_cur_goodE (m := input.m) hnif_in_s8).2
          (show ({ s8 with cur := some nif_bb } : FnLift).blocks.val.length < 2 ^ 32 by
            change s8.blocks.val.length < 2 ^ 32; omega) hg8
        have hg9 := g9.2 hfits9 hg8'
        exact (set_cur_goodE (m := input.m) hcont_in_s9).2 hfits9 hg9
    · obtain ⟨s1, h1, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact WorkerE.prim0_none (m := input.m) self _ _ s1 trivial h1

theorem lift_metadata (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize) :
    HoldsG (FnLift.lift_metadata self input a op idx)
      (fun out => GoodELen input.m self out.2) True := by
  unfold FnLift.lift_metadata; try_effects

theorem lift_data (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize) :
    HoldsG (FnLift.lift_data self input a op idx)
      (fun out => GoodELen input.m self out.2) (GoodE input.m self) := by
  unfold FnLift.lift_data; try_effects

end BeamcProofs.Top.NarrowTryData