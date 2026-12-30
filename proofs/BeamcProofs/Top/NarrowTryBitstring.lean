import BeamcProofs.Top.NarrowTryData

/-!
# `GoodELen` across bitstring, select, guard, map, and record helpers (`NarrowTryBitstring`)

Covers the remaining pure/non-`exc_edge` `FnLift` helpers called by `FnLift.lift_instr` on
`Certified` modules using `NarrowTryWorkers.try_effects`.
-/

namespace BeamcProofs.Top.NarrowTryBitstring

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowRawTryEdges (GoodE)
open BeamcProofs.Top.NarrowTryBase
open BeamcProofs.Top.NarrowTryWorkers

set_option maxHeartbeats 1600000 in
theorem lift_bs_segment (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (k : Usize)
    (args : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    HoldsG (FnLift.lift_bs_segment self input l k args idx)
      (fun out => GoodELen input.m self out.2.1) True := by
  unfold FnLift.lift_bs_segment; try_effects

theorem lift_bs_segments_loop_body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize)
    (self : FnLift) (segments : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId)
    (k : Usize) :
    HoldsG (FnLift.lift_bs_segments_loop.body s a bm mc s1 entries idx self segments args k)
      (flowGoodG (fun cursor => GoodELen bm self cursor.1) (fun out => GoodELen bm self out.2)) True := by
  unfold FnLift.lift_bs_segments_loop.body; try_effects

theorem lift_bs_segments (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (idx : Usize) :
    HoldsG (FnLift.lift_bs_segments self input entries idx)
      (fun out => GoodELen input.m self out.2) True := by
  intro out _ run
  unfold FnLift.lift_bs_segments FnLift.lift_bs_segments_loop at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (cs, segs, args, ck) => FnLift.lift_bs_segments_loop.body input.atoms input.extra
      input.m input.mc input.lits entries idx cs segs args ck)
    (fun c : FnLift × alloc.vec.Vec ssa.BsSegment × alloc.vec.Vec ssa.ValId × Usize =>
      GoodELen input.m self c.1)
    (fun o => GoodELen input.m self o.2)
    (fun ⟨cs, segs, args, ck⟩ ⟨cs', segs', args', ck'⟩ hinv step =>
      goodELen_trans hinv
        (lift_bs_segments_loop_body _ _ _ _ _ _ _ cs segs args ck (cont (cs', segs', args', ck')) trivial step))
    (fun ⟨cs, segs, args, ck⟩ o hinv step =>
      goodELen_trans hinv
        (lift_bs_segments_loop_body _ _ _ _ _ _ _ cs segs args ck (done o) trivial step))
    (self, alloc.vec.Vec.with_capacity ssa.BsSegment _, alloc.vec.Vec.new ssa.ValId, 0#usize) out
    (goodELen_refl _ _) run

private theorem close_res_ok {P : Prop} {α E : Type}
    {r : core.result.Result Never E} {u : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) r = ok (.Ok u)) : P := by
  cases r with
  | Ok x => exact nomatch x
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h

private theorem bitstring_create_not_try_local {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {unit : U32} {fail1 : Option ssa.BlockId} {segs : alloc.vec.Vec ssa.BsSegment}
    {ins : ssa.SsaInstr}
    (h : ssa.lift.bitstring_create_instr dst args fail1 unit segs = ok ins) :
    ¬ BeamcProofs.Top.NarrowHandlerEdge.IsTryEdgeInstr ins := by
  unfold ssa.lift.bitstring_create_instr ssa.lift.result_primitive at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  simp [BeamcProofs.Top.NarrowHandlerEdge.IsTryEdgeInstr]

private theorem branch_ok {α E : Type} {r : core.result.Result α E} {v : α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have := core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective h)
    subst this; rfl
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at h

private theorem finish_switch_pair {m : beam.BeamModule} (self : FnLift) (val : ssa.ValId)
    (kind : ssa.SwitchKind) (cases : alloc.vec.Vec ssa.SwitchCase)
    (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId)
    (b : Slice ssa.SsaBlock) (c : Option U32)
    (run : ssa.lift.finish_switch self.blocks.slice self.cur val kind cases target args = ok (b, c)) :
    GoodELen m self { self with blocks := { slice := b }, cur := c } := by
  have hd : self.blocks.deref = self.blocks.slice := by
    rw [Slice.eq_iff, alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]
  exact FinishE.finish_switch self val kind cases target args (b, c) (hd ▸ run)

local macro "finish_bitstring" : tactic =>
  `(tactic| (
    try_effects
    all_goals
      (try
        have h_bc_link :=
          WorkerE.emit_non_try _ _ (bitstring_create_not_try_local (by assumption)) _ trivial (by assumption))
      (try
        have h_p1_link :=
          WorkerE.prim1_non_try _ _ _ _ _ (by intro h; cases h) _ trivial (by assumption))
      (try_effects)
      (first
        | exact goodELen_refl _ _
        | try_close_goodE
        | try_residual_ok_absurd
        | skip)))

theorem lift_bs_create (self : FnLift) (input : LiftInput) (idx : Usize)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.lift_bs_create self input idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
  unfold FnLift.lift_bs_create; try_effects
  · intro out ⟨⟨⟨⟨_, hseg⟩, hfe⟩, hnv⟩, hem⟩ run u hu
    have hw := WorkerE.write (m := input.m) _ input _ _ idx rfl out trivial run
    have h1 : GoodELen input.m self _ := goodELen_trans hseg (hfe _ (branch_ok (by assumption)))
    exact goodELen_trans (goodELen_trans (goodELen_trans h1 hnv) hem) hw
  all_goals (first | exact goodELen_refl _ _ | try_close_goodE | (rename_i hres; exact close_res_ok hres))

theorem lift_bs_get_binary_all (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.lift_bs_get_binary_all self input a idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
  unfold FnLift.lift_bs_get_binary_all; finish_bitstring

theorem lift_bitstring (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.lift_bitstring self input a op idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
  unfold FnLift.lift_bitstring; try_effects
  all_goals first
    | exact goodELen_refl _ _
    | try_close_goodE
    | (rename_i hres; exact close_res_ok hres)
    | (exact lift_bs_match_goodELen self input idx code (.Ok (), _) trivial
        (by rwa [← branch_ok (by assumption)]) () rfl)

private theorem goodELen_new_block_terminate_set_cur {m : beam.BeamModule}
    {s2 s3 s4 : FnLift} {next : ssa.BlockId} {term : ssa.SsaTerm}
    (hnb : FnLift.new_block s2 = ok (next, s3))
    (htr : FnLift.terminate s3 term = ok s4)
    (hg4 : GoodELen m s2 s4) :
    GoodELen m s2 { s4 with cur := some next } := by
  refine ⟨hg4.1, fun hfits hg2 => ?_⟩
  have hcur2 := hg2.2.1
  have hg4' := hg4.2 hfits hg2
  have hs3len : s3.blocks.val.length = s2.blocks.val.length + 1 := by
    unfold FnLift.new_block at hnb
    simp only [lift, bind_ok] at hnb
    obtain ⟨eb, pushed, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    rw [BeamcProofs.Ssa.push_ok _ _ _ pushed, List.length_append, List.length_singleton]
  have hs2fits : s2.blocks.val.length < 2 ^ 32 := by
    change s4.blocks.val.length < 2 ^ 32 at hfits
    have := hg4.1; omega
  obtain ⟨hnext, _, _, blk, hblk, hunreach⟩ := NarrowTryData.new_block_fresh s2 hs2fits hnb
  have hs3cur : s3.cur = s2.cur := by
    unfold FnLift.new_block at hnb
    simp only [lift, bind_ok] at hnb
    obtain ⟨_, _, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
    rfl
  have hne : ∀ c, s3.cur = some c → c.val ≠ next.val := by
    intro c hc
    rw [hs3cur] at hc
    obtain ⟨b', hb', _⟩ := hcur2 c hc
    have hlt := (List.getElem?_eq_some_iff.mp hb').1
    omega
  have hsame := NarrowTryData.terminate_preserves_other s3 term htr hne
  exact (NarrowTryData.set_cur_goodE (m := m) (s := s4) (b := next) ⟨blk, hsame ▸ hblk, hunreach⟩).2
    hfits hg4'

theorem lift_select_comparison (self : FnLift) (input : LiftInput) (value : ssa.ValId)
    (key : beam.BeamArg) (target : beam.BeamArg) (idx : Usize) :
    HoldsG (FnLift.lift_select_comparison self input value key target idx)
      (fun out => GoodELen input.m self out.2) True := by
  unfold FnLift.lift_select_comparison; try_effects
  intro _ ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩ run
  obtain rfl := Result.ok_injective run
  apply goodELen_trans (goodELen_trans h1 h2)
  apply goodELen_new_block_terminate_set_cur
  · assumption
  · assumption
  · exact goodELen_trans h3 h4

theorem lift_select_fallback_loop_body (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (value : ssa.ValId)
    (entries : Slice beam.BeamArg) (idx : Usize) (self : FnLift) (k : Usize) :
    HoldsG (FnLift.lift_select_fallback_loop.body s a bm mc s1 value entries idx self k)
      (flowGoodG (fun cursor => GoodELen bm self cursor.1) (fun out => GoodELen bm self out.2)) True := by
  unfold FnLift.lift_select_fallback_loop.body; try_effects

theorem lift_select_fallback (self : FnLift) (input : LiftInput) (value : ssa.ValId)
    (entries : Slice beam.BeamArg) (idx : Usize) :
    HoldsG (FnLift.lift_select_fallback self input value entries idx)
      (fun out => GoodELen input.m self out.2) True := by
  intro out _ run
  unfold FnLift.lift_select_fallback FnLift.lift_select_fallback_loop at run
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (cs, ck) => FnLift.lift_select_fallback_loop.body input.atoms input.extra
      input.m input.mc input.lits value entries idx cs ck)
    (fun c : FnLift × Usize => GoodELen input.m self c.1)
    (fun o => GoodELen input.m self o.2)
    (fun ⟨cs, ck⟩ ⟨cs', ck'⟩ hinv step =>
      goodELen_trans hinv
        (lift_select_fallback_loop_body _ _ _ _ _ _ _ _ cs ck (cont (cs', ck')) trivial step))
    (fun ⟨cs, ck⟩ o hinv step =>
      goodELen_trans hinv
        (lift_select_fallback_loop_body _ _ _ _ _ _ _ _ cs ck (done o) trivial step))
    (self, 0#usize) out (goodELen_refl _ _) run

theorem lift_select (self : FnLift) (input : LiftInput) (idx : Usize) :
    HoldsG (FnLift.lift_select self input idx)
      (fun out => GoodELen input.m self out.2) True := by
  unfold FnLift.lift_select; try_effects
  all_goals (
    intro _ ⟨⟨_, h1⟩, _⟩ run
    obtain rfl := Result.ok_injective run
    apply goodELen_trans h1
    dsimp only
    apply finish_switch_pair
    assumption)

private theorem read_list_len_eq (self : FnLift) (input : LiftInput)
    (l : Slice beam.BeamArg) (idx : Usize) :
    HoldsG (FnLift.read_list self input l idx)
      (fun out => GoodELen input.m self out.2) True := by
  intro ⟨r, after⟩ _ run
  unfold FnLift.read_list FnLift.read_list_loop at run
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (cs, vs, ck) => FnLift.read_list_loop.body input.atoms input.extra input.m input.mc
      input.lits l idx cs vs ck)
    (fun c : FnLift × alloc.vec.Vec ssa.ValId × Usize => GoodELen input.m self c.1)
    (fun o => GoodELen input.m self o.2)
    (fun ⟨cs, vs, ck⟩ ⟨cs', vs', ck'⟩ hinv st => by
      unfold FnLift.read_list_loop.body at st
      dsimp only at st
      split at st
      · obtain ⟨ba, _, st⟩ := (bind_eq_ok _ _ _).mp st
        obtain ⟨⟨rx, s1⟩, readRun, st⟩ := (bind_eq_ok _ _ _).mp st
        have h1 := WorkerE.read (m := input.m) cs input ba idx rfl (rx, s1) trivial readRun
        cases rx with
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at st
          obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
          obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective st))
          exact goodELen_trans hinv h1
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at st
      · simp at st)
    (fun ⟨cs, vs, ck⟩ o hinv st => by
      unfold FnLift.read_list_loop.body at st
      dsimp only at st
      split at st
      · obtain ⟨ba, _, st⟩ := (bind_eq_ok _ _ _).mp st
        obtain ⟨⟨rx, s1⟩, readRun, st⟩ := (bind_eq_ok _ _ _).mp st
        have h1 := WorkerE.read (m := input.m) cs input ba idx rfl (rx, s1) trivial readRun
        cases rx with
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at st
          obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
          obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
          simp at st
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at st
          subst st
          exact goodELen_trans hinv h1
      · have ho := ControlFlow.done.inj (Result.ok_injective st); subst ho
        exact hinv)
    (self, alloc.vec.Vec.with_capacity ssa.ValId _, 0#usize) (r, after) (goodELen_refl _ _) run

private theorem read_record_fields_goodELen (self : FnLift) (input : LiftInput)
    (entries : Slice beam.BeamArg) (size : Option U32) (args : alloc.vec.Vec ssa.ValId)
    (idx : Usize) :
    HoldsG (FnLift.read_record_fields self input entries size args idx)
      (fun out => GoodELen input.m self out.2.1) True := by
  intro ⟨r, after, args'⟩ _ run
  unfold FnLift.read_record_fields FnLift.read_record_fields_loop at run
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (cs, a, ks, ck) => FnLift.read_record_fields_loop.body input.atoms input.extra input.m
      input.mc input.lits entries size idx cs a ks ck)
    (fun c : FnLift × alloc.vec.Vec ssa.ValId × alloc.vec.Vec U32 × Usize => GoodELen input.m self c.1)
    (fun o => GoodELen input.m self o.2.1)
    (fun ⟨cs, a, ks, ck⟩ ⟨cs', a', ks', ck'⟩ hinv st => by
      unfold FnLift.read_record_fields_loop.body at st
      obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
      dsimp only at st
      split at st
      · obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
        obtain ⟨rk, _, st⟩ := (bind_eq_ok _ _ _).mp st
        cases rk with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at st
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at st
          obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
          obtain ⟨ba1, _, st⟩ := (bind_eq_ok _ _ _).mp st
          obtain ⟨⟨rx, s1⟩, readRun, st⟩ := (bind_eq_ok _ _ _).mp st
          have h1 := WorkerE.read (m := input.m) cs input ba1 idx rfl (rx, s1) trivial readRun
          cases rx with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at st
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at st
            obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨rfl, _, _, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective st))
            exact goodELen_trans hinv h1
      · simp at st)
    (fun ⟨cs, a, ks, ck⟩ o hinv st => by
      unfold FnLift.read_record_fields_loop.body at st
      obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
      dsimp only at st
      split at st
      · obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
        obtain ⟨rk, _, st⟩ := (bind_eq_ok _ _ _).mp st
        cases rk with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at st
          subst st
          exact hinv
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at st
          obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
          obtain ⟨ba1, _, st⟩ := (bind_eq_ok _ _ _).mp st
          obtain ⟨⟨rx, s1⟩, readRun, st⟩ := (bind_eq_ok _ _ _).mp st
          have h1 := WorkerE.read (m := input.m) cs input ba1 idx rfl (rx, s1) trivial readRun
          cases rx with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at st
            subst st
            exact goodELen_trans hinv h1
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at st
            obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            simp at st
      · have ho := ControlFlow.done.inj (Result.ok_injective st); subst ho
        exact hinv)
    (self, args, alloc.vec.Vec.new U32, 0#usize) (r, after, args') (goodELen_refl _ _) run

theorem lift_guard (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.lift_guard self input a op idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) True := by
  unfold FnLift.lift_guard; try_effects
  all_goals
    (try have hrl := read_list_len_eq _ input _ idx _ trivial (by assumption))
    first | exact goodELen_refl _ _ | try_close_goodE | (rename_i hres; exact close_res_ok hres)

theorem read_map_keys_loop_body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize)
    (self : FnLift) (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) :
    HoldsG (FnLift.read_map_keys_loop.body s a bm mc s1 entries idx self keys dsts k)
      (flowGoodG (fun cursor => GoodELen bm self cursor.1) (fun out => GoodELen bm self out.2.1)) True := by
  unfold FnLift.read_map_keys_loop.body; try_effects

theorem read_map_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec ssa.ValId) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    HoldsG (FnLift.read_map_keys self input entries keys dsts idx)
      (fun out => GoodELen input.m self out.2.1) True := by
  intro out _ run
  unfold FnLift.read_map_keys FnLift.read_map_keys_loop at run
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (cs, ks, ds, ck) => FnLift.read_map_keys_loop.body input.atoms input.extra
      input.m input.mc input.lits entries idx cs ks ds ck)
    (fun c : FnLift × alloc.vec.Vec ssa.ValId × alloc.vec.Vec ssa.ValId × Usize =>
      GoodELen input.m self c.1)
    (fun o => GoodELen input.m self o.2.1)
    (fun ⟨cs, ks, ds, ck⟩ ⟨cs', ks', ds', ck'⟩ hinv step =>
      goodELen_trans hinv
        (read_map_keys_loop_body _ _ _ _ _ _ _ cs ks ds ck (cont (cs', ks', ds', ck')) trivial step))
    (fun ⟨cs, ks, ds, ck⟩ o hinv step =>
      goodELen_trans hinv
        (read_map_keys_loop_body _ _ _ _ _ _ _ cs ks ds ck (done o) trivial step))
    (self, keys, dsts, 0#usize) out (goodELen_refl _ _) run

theorem write_element_dsts_loop_body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) (self : FnLift) (k : Usize) :
    HoldsG (FnLift.write_element_dsts_loop.body s a bm mc s1 entries dsts idx self k)
      (flowGoodG (fun cursor => GoodELen bm self cursor.1) (fun out => GoodELen bm self out.2)) True := by
  unfold FnLift.write_element_dsts_loop.body; try_effects

theorem write_element_dsts (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (dsts : Slice ssa.ValId) (idx : Usize) :
    HoldsG (FnLift.write_element_dsts self input entries dsts idx)
      (fun out => GoodELen input.m self out.2) True := by
  intro out _ run
  unfold FnLift.write_element_dsts FnLift.write_element_dsts_loop at run
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (cs, ck) => FnLift.write_element_dsts_loop.body input.atoms input.extra
      input.m input.mc input.lits entries dsts idx cs ck)
    (fun c : FnLift × Usize => GoodELen input.m self c.1)
    (fun o => GoodELen input.m self o.2)
    (fun ⟨cs, ck⟩ ⟨cs', ck'⟩ hinv step =>
      goodELen_trans hinv
        (write_element_dsts_loop_body _ _ _ _ _ _ _ _ cs ck (cont (cs', ck')) trivial step))
    (fun ⟨cs, ck⟩ o hinv step =>
      goodELen_trans hinv
        (write_element_dsts_loop_body _ _ _ _ _ _ _ _ cs ck (done o) trivial step))
    (self, 0#usize) out (goodELen_refl _ _) run

theorem lift_get_map_elements (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) :
    HoldsG (FnLift.lift_get_map_elements self input a idx)
      (fun out => GoodELen input.m self out.2) True := by
  unfold FnLift.lift_get_map_elements; try_effects

theorem read_record_keys_loop_body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize)
    (self : FnLift) (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (k : Usize) :
    HoldsG (FnLift.read_record_keys_loop.body s a bm mc s1 entries idx self keys dsts k)
      (flowGoodG (fun cursor => GoodELen bm self cursor.1) (fun out => GoodELen bm self out.2.1)) True := by
  unfold FnLift.read_record_keys_loop.body; try_effects

theorem read_record_keys (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (keys : alloc.vec.Vec U32) (dsts : alloc.vec.Vec ssa.ValId) (idx : Usize) :
    HoldsG (FnLift.read_record_keys self input entries keys dsts idx)
      (fun out => GoodELen input.m self out.2.1) True := by
  intro out _ run
  unfold FnLift.read_record_keys FnLift.read_record_keys_loop at run
  exact BeamcProofs.Opt.Escape.loop_success
    (fun (cs, ks, ds, ck) => FnLift.read_record_keys_loop.body input.atoms input.extra
      input.m input.mc input.lits entries idx cs ks ds ck)
    (fun c : FnLift × alloc.vec.Vec U32 × alloc.vec.Vec ssa.ValId × Usize =>
      GoodELen input.m self c.1)
    (fun o => GoodELen input.m self o.2.1)
    (fun ⟨cs, ks, ds, ck⟩ ⟨cs', ks', ds', ck'⟩ hinv step =>
      goodELen_trans hinv
        (read_record_keys_loop_body _ _ _ _ _ _ _ cs ks ds ck (cont (cs', ks', ds', ck')) trivial step))
    (fun ⟨cs, ks, ds, ck⟩ o hinv step =>
      goodELen_trans hinv
        (read_record_keys_loop_body _ _ _ _ _ _ _ cs ks ds ck (done o) trivial step))
    (self, keys, dsts, 0#usize) out (goodELen_refl _ _) run

theorem lift_get_record_elements (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) :
    HoldsG (FnLift.lift_get_record_elements self input a idx)
      (fun out => GoodELen input.m self out.2) True := by
  unfold FnLift.lift_get_record_elements; try_effects

theorem lift_put_record (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins) :
    HoldsG (FnLift.lift_put_record self input a idx)
      (fun out => ∀ u, out.1 = .Ok u → GoodELen input.m self out.2) (GoodE input.m self) := by
  unfold FnLift.lift_put_record; try_effects
  all_goals
    (try have hrrf := read_record_fields_goodELen _ input _ _ _ idx _ trivial (by assumption))
    first | exact goodELen_refl _ _ | try_close_goodE | (rename_i hres; exact close_res_ok hres)

end BeamcProofs.Top.NarrowTryBitstring
