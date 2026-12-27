import BeamcProofs.CertCheck.RaisedOff
import BeamcProofs.CertCheck.RetWord
import BeamcProofs.CertCheck.SrcBarPart

/-!
# The src side of a paired barrier whose call raised (EVENT-STEP, U1; P2)

The machine's call answered `THE_NON_VALUE` and the source's `CallBif` left by its exception edge in one step
(`RaisedStep`). `srcPart_barrier_raised`: a path either claims that the call raised, and then its walk is at the edge's
block as the source is (`raised_walk`: the next listed block, or past the last one, `SrcOver`), or it claims that the
call came back, and then it has lost its source (`SrcOff`, `srcOff_of_exc`).

* `bind_params_nil`, `handler_ok`: an exception edge's block takes no parameter, and its id is not `NONE`;
* `all_fresh_spec`: on a path that claims a raise every result of the call is a `Fresh` node, so no pending value is a
  result of it and the value map stays (`excVn_eq`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.PendPin (Pend PendVal Rets)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped valLane NONE)
open BeamcProofs.SsaSym.Ext (absArena ResVia Quiet AtBarrier Log ext_prefix iteB_f iteB_t iteP_f iteP_t
  src_row_not_left)
open BeamcProofs.Opt.FullPassSound.Gvn (position_eq)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand blockPc)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! ## The checker's side -/

/-- **`all_fresh` accepts `Fresh` nodes only.** -/
theorem all_fresh_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {res : Slice Std.U32}
    (h : certcheck_mach.path_check.all_fresh ar res = ok true) :
    ∀ r ∈ res.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k) := by
  unfold certcheck_mach.path_check.all_fresh certcheck_mach.path_check.all_fresh_loop at h
  have H : true = true → ∀ r ∈ res.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k) := by
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun st : Bool × Std.Usize => st.1 = true →
        ∀ r ∈ res.val.take st.2.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k))
      (fun b : Bool => b = true → ∀ r ∈ res.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k))
      (fun st st' hI hs => ?_) (fun st y hI hs => ?_) _ _ ?_ h
    · obtain ⟨ok1, d⟩ := st
      change certcheck_mach.path_check.all_fresh_loop.body ar res ok1 d = ok (cont st') at hs
      unfold certcheck_mach.path_check.all_fresh_loop.body at hs
      by_cases hlt : d < Slice.len res
      swap
      · have hs := iteP_f hlt hs
        simp at hs
      replace hs := iteP_t hlt hs
      cases ok1 with
      | false =>
        have hs := iteB_f rfl hs
        simp at hs
      | true =>
        replace hs := iteB_t rfl hs
        obtain ⟨i1, hi1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨n, hn, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨ok2, hok, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨d1, hd1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        have e := Result.ok_injective hs
        simp only [ControlFlow.cont.injEq] at e
        subst e
        obtain ⟨hr, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi1
        have node := BeamcProofs.CertCheck.ArenaOk.get_ok hn
        have hd := BeamcProofs.Ssa.add1_ok _ _ hd1
        intro he r hrm
        simp only at he hrm hI hd
        rw [hd, List.take_succ_eq_append_getElem hr] at hrm
        rcases List.mem_append.mp hrm with hm | hm
        · exact hI trivial r hm
        · obtain rfl := List.mem_singleton.mp hm
          subst he
          cases n <;> first | exact ⟨_, node⟩ | (simp at hok)
    · obtain ⟨ok1, d⟩ := st
      change certcheck_mach.path_check.all_fresh_loop.body ar res ok1 d = ok (done y) at hs
      unfold certcheck_mach.path_check.all_fresh_loop.body at hs
      by_cases hlt : d < Slice.len res
      · replace hs := iteP_t hlt hs
        cases ok1 with
        | false =>
          have hs := iteB_f rfl hs
          have e := Result.ok_injective hs
          simp only [ControlFlow.done.injEq] at e
          intro hy
          rw [← e] at hy
          cases hy
        | true =>
          replace hs := iteB_t rfl hs
          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          simp at hs
      · replace hs := iteP_f hlt hs
        have e := Result.ok_injective hs
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro hy r hr
        refine hI hy r ?_
        have hle : res.val.length ≤ d.val := by
          have h' : ¬ d.val < res.val.length := hlt
          omega
        rw [List.take_of_length_le hle]
        exact hr
    · intro _ r hr
      simp at hr
  exact H rfl

/-- **An edge to a block without parameters binds nothing.** -/
theorem bind_params_nil {f : BeamcCore.Opt.ssa.SsaFunction} {t : Std.U32} {tb : BeamcCore.Opt.ssa.SsaBlock}
    {a : alloc.vec.Vec Std.U32} (ht : f.blocks.val[t.val]? = some tb) (hp : tb.params.val = [])
    (ha : a.val = []) (p : certcheck_mach.path_check.P) :
    certcheck_mach.path_check.bind_params f p t a.deref = ok (true, p) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  have hc : (UScalar.cast .Usize t).val = t.val := BeamcProofs.SsaSym.Ext.cast_usize_val (u := t) rfl
  have hlen : (alloc.vec.Vec.len (f.blocks.val[t.val]).params != Slice.len a.deref) = false := by
    have e : alloc.vec.Vec.len (f.blocks.val[t.val]).params = Slice.len a.deref := by
      apply UScalar.eq_of_val_eq
      show (f.blocks.val[t.val]).params.val.length = a.deref.val.length
      rw [hp, BeamcProofs.Ssa.deref_val, ha]
    simp [e]
  have hloop : certcheck_mach.path_check.bind_params_loop p a.deref (f.blocks.val[t.val]).params 0#usize = ok p := by
    unfold certcheck_mach.path_check.bind_params_loop
    have h0 : ¬ (0#usize : Std.Usize) < alloc.vec.Vec.len (f.blocks.val[t.val]).params := by
      intro h
      have h' : (0#usize : Std.Usize).val < (f.blocks.val[t.val]).params.val.length := h
      rw [hp] at h'
      simp at h'
    rw [loop]
    simp only [certcheck_mach.path_check.bind_params_loop.body, if_neg h0, Std.bind_ok]
  unfold certcheck_mach.path_check.bind_params
  simp only [lift, Std.bind_ok]
  rw [vidx_get _ _ (by rw [hc]; exact lt)]
  simp only [Std.bind_ok, hc, hlen, hloop, Bool.false_eq_true, if_false]

/-- **The block of an exception edge** takes no parameter, and its id is not `NONE` (`small`: the function has fewer
than `2 ^ 32` blocks). -/
theorem handler_ok {f : BeamcCore.Opt.ssa.SsaFunction} (st : BeamcProofs.Ssa.StructOK f)
    (small : f.blocks.val.length < 2 ^ 32) {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {d : BeamcCore.Opt.ssa.ValId} {m fn : Std.U32} {xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {t : BeamcCore.Opt.ssa.BlockId} (hb : f.blocks.val[b]? = some sb)
    (hi : sb.instrs.val[k]? = some (.CallBif d m fn xs (some t))) :
    (t : Std.U32) ≠ ssa_sym.sym.NONE ∧ ∃ tb, f.blocks.val[t.val]? = some tb ∧ tb.params.val = [] := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨li, e⟩ := List.getElem?_eq_some_iff.mp hi
  have h := (st.2 b lt).2 k li
  rw [e] at h
  obtain ⟨ht, hp⟩ := h t rfl
  refine ⟨fun he => ?_, _, List.getElem?_eq_getElem ht, hp⟩
  have hv := congrArg (·.val) he
  have hn : (ssa_sym.sym.NONE : Std.U32).val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
  simp only [hn] at hv
  omega

/-- **The symbols of a `CallBif` have its exception edge.** -/
theorem callBif_sym_exit {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {d : BeamcCore.Opt.ssa.ValId} {m fn : Std.U32} {xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {t : BeamcCore.Opt.ssa.BlockId} {args : Slice Std.U32} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (h : certcheck_mach.path_check.instr_sym ar f (.CallBif d m fn xs (some t)) args = ok (s3, ar2)) :
    s3.exit = some t := by
  unfold certcheck_mach.path_check.instr_sym at h
  simp only [Std.bind_ok] at h
  obtain ⟨defs, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

section Walk

private theorem pair_results_left_nil {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    {bu k : Std.Usize} (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r)
    (hrow : certcheck_mach.path_check.src_row_at f pc ss = ok (some (bu, k, true)))
    {vs : alloc.vec.Vec Std.U32} (hv : r.1 = core.result.Result.Ok (some vs)) :
    vs.val = [] := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho
  rw [hrow] at ho
  have := Result.ok_injective ho
  subst this
  peel_bind h as sb
  peel_bind h as row
  peel_bind h as send
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h; subst h; simp at hv
  · peel_bind h as o1
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; simp at hv
    · rw [if_pos rfl] at h
      ok_inj h; subst h; simp only [core.result.Result.Ok.injEq, Option.some.injEq] at hv
      subst hv; simp [alloc.vec.Vec.new]

set_option maxHeartbeats 2000000 in
private theorem paired_results_from_left {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar')) :
    ∀ e ∈ out.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
      px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧ certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
        (x.2.2 = true → e.2.val = []) := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : ∀ e ∈ out1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
      px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
        certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
        (x.2.2 = true → e.2.val = []) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => ∀ e ∈ s.2.1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
        px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
          certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
          (x.2.2 = true → e.2.val = []))
      (fun s => ∀ e ∈ s.2.1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
        px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
          certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
          (x.2.2 = true → e.2.val = []))
      ?_ ?_ _ _ (fun e he => by simp [alloc.vec.Vec.new] at he) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩ with hq
          obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          have row := @BeamcProofs.CertCheck.CutWalk.pair_results_row _ _ _ _ _ _ hp
          simp only at row
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            rcases o with _ | vs
            · ok_inj hpush; subst hpush
              exact hou
            · obtain ⟨⟨bu, kk, lf⟩, hx⟩ := row (vs := vs) rfl
              rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
              intro e he
              rcases List.mem_append.mp he with he | he
              · exact hou e he
              · simp only [List.mem_singleton] at he
                subst he
                refine ⟨i.val, (ts, ss), (bu, kk, lf), by rw [List.getElem?_eq_getElem hlt, ← eq], rfl, hx, fun hlf => ?_⟩
                subst hlf
                exact pair_results_left_nil hp hx rfl
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact hou
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step; exact hou
      · ok_inj step; subst step; exact hou
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact inv
  · ok_inj h; simp at h

private theorem walkRun_append_mstep {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {a b : BeamcProofs.CertCheck.WalkRecord.RState}
    (h : Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s ch) a b)
    {n : Nat} (w : WalkRun s ch x0 ps0 n a.1 a.2) :
    ∃ n', WalkRun s ch x0 ps0 n' b.1 b.2 := by
  induction h with
  | refl => exact ⟨n, w⟩
  | @tail u v _ hs ih =>
    obtain ⟨nu, wu⟩ := ih
    cases hs with
    | iter hi => exact ⟨nu + 1, wu.iter hi⟩
    | event hte => exact ⟨nu, wu.event hte⟩

private theorem bars_pairwise_lt {s : opt_verify.seg.Segment}
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd s) {ch : Slice Std.U32}
    {tr : List (Nat × Nat)} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P}
    (w : WalkRun s ch x0 ps0 n y ps) (h0 : x0.2.2.2.2 = true) (c0 : CurRun s ch x0.2.2.1 tr)
    (hb0 : ps0.bars.val = []) :
    ps.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
  induction w with
  | refl => rw [hb0]; exact .nil
  | iter _ _ ih => exact ih
  | @event n' ar st cur ev ps' ar2 st2 ps1 cur2 w' hte ih =>
    have B := BeamcProofs.CertCheck.BarStepOnce.barsBelow_walk sf w' h0 c0 hb0
    cases ev with
    | Barrier step op imm args =>
      obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
      have heq_step : cur.step = step := by
        have I := BeamcProofs.CertCheck.CutEndLabel.runInv_walk w' h0 c0
        rcases I.2 rfl with ⟨_, h, -⟩ | ⟨hm, -⟩ | ⟨_, _, _, _, h, _, -⟩ | ⟨_, h, -⟩
        · cases h
        · rcases hm with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
        · simp only [certcheck_mach.Ev.Barrier.injEq] at h; exact h.1.symm
        · cases h
      rw [hbars]
      refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      have hlt := B.1 (fun _ _ he => by cases he) a ha
      simpa [heq_step] using hlt
    | Branch _ _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      peel_bind hte
      peel_bind hte
      ok_inj hte
      obtain ⟨-, -, -, rfl, -⟩ := hte
      exact ih
    | Fails _ _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      peel_bind hte
      peel_bind hte
      rw [ite_eq_iff] at hte
      rcases hte with ⟨-, hte⟩ | ⟨-, hte⟩
      · ok_inj hte
        exact absurd hte.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide)
      · ok_inj hte
        obtain ⟨-, -, -, rfl, -⟩ := hte
        exact ih
    | Gc _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      iterate 9 peel_bind hte
      ok_inj hte
      obtain ⟨-, -, -, rfl, -⟩ := hte
      exact ih
    | End _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte; simp at hte
    | Bad _ =>
      simp only [certcheck_mach.path_check.tgt_event] at hte
      ok_inj hte
      obtain ⟨-, -, -, rfl, -⟩ := hte
      exact ih

set_option maxHeartbeats 2000000 in
private theorem src_row_at_left {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {BI S k : Nat}
    (cS : Cnt f pc BI S) {i arm fr0 : Std.U32} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (h1 : pc.f_blocks.val[BI]? = some i) (h2 : f.blocks.val[i.val]? = some sb)
    (h3 : pc.f_arms.val[BI]? = some arm) (h4 : opt_verify.cut.failure_row sb arm = ok fr0)
    (hss : ss.val = S + k) (hk : k < sb.instrs.val.length)
    (hfr_ne : fr0 ≠ ssa_sym.sym.NONE) (hfr_k : k = fr0.val)
    {o : Option (Std.Usize × Std.Usize × Bool)} (h : certcheck_mach.path_check.src_row_at f pc ss = ok o) :
    ∃ b' k', o = some (b', k', true) := by
  have cS_before : ∀ {bj s' : Nat}, Cnt f pc bj s' → ∀ bi < bj,
      ∃ i sb arm fr, pc.f_blocks.val[bi]? = some i ∧ f.blocks.val[i.val]? = some sb ∧
        pc.f_arms.val[bi]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr := by
    intro bj s' hc
    induction hc with
    | zero => intro bi hb; omega
    | @next bj' t i' arm' fr' sb' c' q1' q2' q3' q4' ih =>
      intro bi hb
      rcases Nat.lt_or_ge bi bj' with lt | ge
      · exact ih bi lt
      · obtain rfl : bi = bj' := by omega
        exact ⟨i', sb', arm', fr', q1', q2', q3', q4'⟩
  have all : ∀ bi ≤ BI, ∃ i sb arm fr, pc.f_blocks.val[bi]? = some i ∧ f.blocks.val[i.val]? = some sb ∧
      pc.f_arms.val[bi]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr := by
    intro bi hb
    rcases Nat.lt_or_ge bi BI with lt | ge
    · exact cS_before cS bi lt
    · obtain rfl : bi = BI := by omega
      exact ⟨i, sb, arm, fr0, h1, h2, h3, h4⟩
  have bss : ss.val < 4294967296 := by scalar_tac
  unfold certcheck_mach.path_check.src_row_at at h
  peel_bind h as ⟨out, bad⟩ with hl
  have post : bad = false ∧ ∃ b' k', out = some (b', k', true) := by
    unfold certcheck_mach.path_check.src_row_at_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.2.2.1 = false ∧ ((x.2.1 = none ∧ x.2.2.2.val ≤ BI ∧ Cnt f pc x.2.2.2.val x.1.val) ∨
        ∃ b' k', x.2.1 = some (b', k', true)))
      (fun y => y.2 = false ∧ ∃ b' k', y.1 = some (b', k', true)) ?_ ?_ _ _
      ⟨rfl, .inl ⟨rfl, by simp, by first | exact Cnt.zero | simpa using (Cnt.zero (f := f) (pc := pc))⟩⟩ hl
    · rintro ⟨st, ou, bd, bi⟩ ⟨st', ou', bd', bi'⟩ ⟨hbd, inv⟩ step
      unfold certcheck_mach.path_check.src_row_at_loop.body at step
      dsimp only at step hbd inv ⊢
      subst hbd
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨hou, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨hbad, -⟩ | ⟨-, step⟩
      · cases hbad
      obtain ⟨rfl, hle, c⟩ : ou = none ∧ bi.val ≤ BI ∧ Cnt f pc bi.val st.val := by
        rcases inv with inv | ⟨_, _, rfl⟩
        · exact inv
        · simp [core.option.Option.is_none] at hou
      obtain ⟨i0, sb0, arm0, fr, q1, q2, q3, q4⟩ := all bi.val hle
      peel_bind step as i1 with hi1
      obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
      obtain rfl : i1 = i0 := by
        rw [List.getElem?_eq_getElem l1, ← e1] at q1
        exact Option.some.inj q1
      peel_bind step as b1 with hb1
      have hb1v := BeamcProofs.SsaSym.Ext.cast_usize_val hb1
      peel_bind step as ⟨s1, o1, d1⟩ with hm
      peel_bind step as bi1 with hbi1
      have hbi1v := BeamcProofs.CertCheck.RegRoles.add1 hbi1
      ok_inj step
      obtain ⟨es, eo, ed, eb⟩ := step
      rw [← es, ← eo, ← ed, ← eb]
      clear es eo ed eb
      rw [ite_eq_iff] at hm
      rcases hm with ⟨g, -⟩ | ⟨-, hm⟩
      · exfalso
        have g' : f.blocks.val.length ≤ b1.val := g
        have := (List.getElem?_eq_some_iff.mp q2).1
        omega
      rw [ite_eq_iff] at hm
      rcases hm with ⟨g, -⟩ | ⟨-, hm⟩
      · exfalso
        have g' : pc.f_arms.val.length ≤ bi.val := g
        have := (List.getElem?_eq_some_iff.mp q3).1
        omega
      peel_bind hm as sb1 with hsb'
      obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
      obtain rfl : sb1 = sb0 := by
        rw [← hb1v, List.getElem?_eq_getElem l2, ← e2] at q2
        exact Option.some.inj q2
      peel_bind hm as arm1 with harm'
      obtain ⟨l3, e3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm'
      obtain rfl : arm1 = arm0 := by
        rw [List.getElem?_eq_getElem l3, ← e3] at q3
        exact Option.some.inj q3
      peel_bind hm as fr' with hfr
      obtain rfl : fr = fr' := Result.ok_injective (q4.symm.trans hfr)
      peel_bind hm as n with hn
      peel_bind hm as out2 with ho
      peel_bind hm as i5 with hi5
      peel_bind hm as st2 with hst2
      peel_bind hm as st3 with hst3
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      rw [← e.1, ← e.2.1, ← e.2.2]
      clear e hm
      refine ⟨rfl, ?_⟩
      have hnv : (fr = ssa_sym.sym.NONE ∧ n.val = sb1.instrs.val.length ∧
            width sb1 fr = sb1.instrs.val.length + 1) ∨
          (fr ≠ ssa_sym.sym.NONE ∧ n.val = fr.val + 1 ∧ width sb1 fr = fr.val + 1) := by
        rw [ite_eq_iff] at hn
        rcases hn with ⟨c, hn⟩ | ⟨c, hn⟩
        · have c' : fr ≠ ssa_sym.sym.NONE := by simpa using c
          peel_bind hn as j with hj
          exact .inr ⟨c', by rw [BeamcProofs.CertCheck.RegRoles.add1 hn, BeamcProofs.SsaSym.Ext.cast_usize_val hj], if_neg c'⟩
        · have c' : fr = ssa_sym.sym.NONE := Classical.byContradiction fun g => c (by simpa using g)
          exact .inl ⟨c', congrArg UScalar.val (Result.ok_injective hn).symm, if_pos c'⟩
      have bst : st.val < 4294967296 := by scalar_tac
      by_cases hlt : bi.val < BI
      · left
        have c' : Cnt f pc (bi.val + 1) (st.val + width sb1 fr) := .next c q1 q2 q3 q4
        have m := cS.mono c' (by omega)
        have ho' : out2 = none := by
          rw [ite_eq_iff] at ho
          rcases ho with ⟨c1, ho⟩ | ⟨-, ho⟩
          · peel_bind ho as j with hj
            peel_bind ho as j1 with hj1
            rw [ite_eq_iff] at ho
            rcases ho with ⟨c2, ho⟩ | ⟨-, ho⟩
            · exfalso
              have a := BeamcProofs.SsaSym.Ext.cast_usize_val hj1
              have b := BeamcProofs.CertCheck.RegRoles.sub32 hj
              have c2' : j1.val < n.val := c2
              have c1' : st.val ≤ ss.val := c1
              rcases hnv with ⟨-, a1, b1⟩ | ⟨-, a1, b1⟩ <;> omega
            · exact (Result.ok_injective ho).symm
          · exact (Result.ok_injective ho).symm
        have s2 : st2.val = min 4294967295 (st.val + i5.val) := by
          rw [← Result.ok_injective hst2]; exact BeamcProofs.CertCheck.CutWalk.sat_val _ _
        have s3 : (fr = ssa_sym.sym.NONE ∧ st3.val = min 4294967295 (st2.val + 1)) ∨
            (fr ≠ ssa_sym.sym.NONE ∧ st3.val = st2.val) := by
          rw [ite_eq_iff] at hst3
          rcases hst3 with ⟨c, h⟩ | ⟨c, h⟩
          · exact .inr ⟨by simpa using c, congrArg UScalar.val (Result.ok_injective h).symm⟩
          · refine .inl ⟨Classical.byContradiction fun g => c (by simpa using g), ?_⟩
            have one : (1#u32 : Std.U32).val = 1 := by first | rfl | simp
            have := BeamcProofs.CertCheck.CutWalk.sat_val st2 1#u32
            rw [one] at this
            rw [← Result.ok_injective h]; exact this
        have n32 : n.val < 4294967296 := by
          rcases hnv with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> omega
        have i5v := BeamcProofs.CertCheck.CutWalk.usize_u32 hi5 n32
        have e3 : st3.val = st.val + width sb1 fr := by
          rcases hnv with ⟨g, a, b⟩ | ⟨g, a, b⟩ <;> rcases s3 with ⟨g', s3⟩ | ⟨g', s3⟩
          · omega
          · exact absurd g g'
          · exact absurd g' g
          · omega
        refine ⟨ho', by omega, ?_⟩
        rw [hbi1v, e3]
        exact c'
      · right
        obtain rfl : BI = bi.val := by omega
        have es := cS.det c
        obtain rfl := Option.some.inj (h1.symm.trans q1)
        obtain rfl := Option.some.inj (h2.symm.trans q2)
        obtain rfl := Option.some.inj (h3.symm.trans q3)
        obtain rfl := Result.ok_injective (h4.symm.trans q4)
        have kn : k < n.val := by
          rcases hnv with ⟨g, -, -⟩ | ⟨-, a, -⟩
          · exact absurd g hfr_ne
          · omega
        rw [ite_eq_iff] at ho
        rcases ho with ⟨-, ho⟩ | ⟨c1, -⟩
        swap
        · exact (c1 (show st.val ≤ ss.val by omega)).elim
        peel_bind ho as j with hj
        have b := BeamcProofs.CertCheck.RegRoles.sub32 hj
        peel_bind ho as j1 with hj1
        have a := BeamcProofs.SsaSym.Ext.cast_usize_val hj1
        rw [ite_eq_iff] at ho
        rcases ho with ⟨-, ho⟩ | ⟨c2, -⟩
        swap
        · exact (c2 (show j1.val < n.val by omega)).elim
        peel_bind ho as k1 with hk1
        have a1 := BeamcProofs.SsaSym.Ext.cast_usize_val hk1
        peel_bind ho as i7 with hi7
        have hfr0_lt : fr0.val < 4294967296 := by scalar_tac
        have hk1_eq : k1.val = fr0.val := by omega
        have a7 : i7.val = k1.val := by
          have := Result.ok_injective hi7
          rw [← this]
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
        have heq7 : i7 = fr0 := UScalar.eq_of_val_eq (by omega)
        have ho_eq := (Result.ok_injective ho).symm
        rw [heq7] at ho_eq
        exact ⟨b1, k1, by simpa using ho_eq⟩
    · rintro ⟨st, ou, bd, bi⟩ ⟨o1, d1⟩ ⟨hbd, inv⟩ step
      unfold certcheck_mach.path_check.src_row_at_loop.body at step
      dsimp only at step hbd inv ⊢
      subst hbd
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨g, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨g, step⟩
        · rw [ite_eq_iff] at step
          rcases step with ⟨hbad, -⟩ | ⟨-, step⟩
          · cases hbad
          · peel_bind step as i1
            peel_bind step as b1
            peel_bind step as ⟨s1, o1', d1'⟩
            peel_bind step as bi1
            simp at step
        · ok_inj step
          obtain ⟨rfl, rfl⟩ := step
          refine ⟨rfl, ?_⟩
          rcases inv with ⟨rfl, -⟩ | h'
          · simp [core.option.Option.is_none] at g
          · exact h'
      · rcases inv with ⟨-, hle, -⟩ | h'
        · exfalso
          have hg' : pc.f_blocks.val.length ≤ bi.val := Nat.le_of_not_lt g
          have := (List.getElem?_eq_some_iff.mp h1).1; omega
        · ok_inj step
          obtain ⟨rfl, rfl⟩ := step
          exact ⟨rfl, h'⟩
  change (if bad = true then _ else _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hbad, -⟩ | ⟨-, h⟩
  · exact absurd (hbad ▸ post.1) (by decide)
  · rw [← Result.ok_injective h]; exact post.2

variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
  {pc : BeamcCore.Opt.opt_verify.cut.PathCert}

/-- **The row that leaves its block along an edge** is the block's failure row, taken. -/
theorem raisedAt_step {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z z' : BState}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs)) z z')
    (hl : z'.2.2.2.2 = some (.Edge t a)) :
    ∃ (ps' : certcheck_mach.path_check.P) (st1 : Std.U32), z'.2.1 = { ps' with step := st1 } ∧
      certcheck_mach.path_check.src_row z.1 f px z.2.1 bu z.2.2.2.1 true z.2.2.1 =
        ok (.Left t a, z'.1, ps', z'.2.2.1) ∧ fr ≠ ssa_sym.sym.NONE ∧ fr.val = z.2.2.2.1.val := by
  obtain ⟨arz, ps, w, k, left⟩ := z
  obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, -, -, rfl⟩ := blk_cont h
  simp only at hl ⊢
  subst hl
  cases r with
  | Next => simp [certcheck_mach.path_check.row_left] at hleft
  | Bad e => simp [certcheck_mach.path_check.row_left] at hleft
  | Left t' a' =>
    simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq,
      certcheck_mach.path_check.SrcOut.Edge.injEq] at hleft
    obtain ⟨rfl, rfl⟩ := hleft
    cases takes with
    | false => exact absurd hrow src_row_not_left
    | true => exact ⟨ps1, st1, rfl, hrow, htk.mp rfl⟩

/-- **The walk after a row that left its block along an edge**: at the next listed block, the edge's, or past the last
one. -/
theorem raised_walk {x xe : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe) {ye}
    (last : walkBody f px pc xe = ok (done ye)) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) {b : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z z' : BState}
    (r : RowAt f px pc x b sb bu fr z)
    (step : ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs)) z z') {t : Std.U32}
    {a : alloc.vec.Vec Std.U32} (hl : z'.2.2.2.2 = some (.Edge t a)) :
    ∃ bi1 : Std.Usize,
      (∃ psL, ContStep (walkBody f px pc) x (z'.1, psL, z'.2.2.1, .Edge t a, bi1, true) ∧
        (pc.f_blocks.val[bi1.val]?.map (·.val)) = some t.val ∧
        certcheck_mach.path_check.bind_params f z'.2.1 t a.deref = ok (true, psL)) ∨
      (ContStep (walkBody f px pc) x (z'.1, z'.2.1, z'.2.2.1, .Edge t a, bi1, false) ∧
        x.2.2.2.2.1.val = pc.f_blocks.val.length - 1) := by
  rcases Relation.ReflTransGen.cases_head ch with rfl | ⟨x1, hs, rest⟩
  · exact (last_not_going last r.going r.blk).elim
  have nb1 := step_nb hs rest nb
  have hbk := r.blk
  rw [← r.hbu] at hbk
  have hsb : f.blocks.val[bu.val]? = some sb := by rw [r.hbu]; exact r.hsb
  have hrows := r.rows
  obtain ⟨arm1, ha1, hf1⟩ := r.harm
  obtain ⟨ar, ps, w, out, bi, going⟩ := x
  obtain ⟨-, hbilt, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hs
  simp only at hbk hrows ha1
  have hbi1v : bi1.val = bi.val + 1 := by
    have := UScalar.add_equiv bi 1#usize
    rw [hbi1] at this; simp at this; simpa using this.2.1
  obtain ⟨bu', ps2, ⟨hbi, arm, sb', fr', nfail, arR, psR, wR, left, k1, hbu, harm, hsb', hfr, -, chR, stop,
    tl⟩, after⟩ :=
    src_block_spec hblk nb1
  obtain rfl : bu' = bu := by
    apply UScalar.eq_of_val_eq
    rw [List.getElem?_eq_getElem hbi] at hbk
    simp only [Option.map_some, Option.some.injEq] at hbk
    rw [hbu]; exact hbk
  obtain rfl : sb' = sb := Option.some.inj (hsb'.symm.trans hsb)
  obtain rfl : arm1 = arm := Option.some.inj (ha1.symm.trans harm)
  obtain rfl : fr = fr' := Result.ok_injective (hf1.symm.trans hfr)
  -- the row loop stops there: a row left the block
  have e : z' = (arR, psR, wR, k1, left) := by
    rcases Relation.ReflTransGen.cases_head (rtg_to_last (hrows.tail step) chR (blk_stop stop)) with e | ⟨d, hd, -⟩
    · exact e
    · obtain ⟨a0, p0, w0, k0, l0⟩ := z'
      have h0 : l0 = none := (blk_cont hd).2.1
      simp only at hl
      rw [h0] at hl
      cases hl
  subst e
  simp only at hl ⊢
  subst hl
  rcases tl with ⟨ho, rfl, rfl, rfl⟩ | ⟨h, -⟩
  swap
  · cases h
  obtain rfl := Option.some.inj ho
  refine ⟨bi1, ?_⟩
  rcases after with ⟨t', a', he, ⟨hm, hb1, hb2, hbd⟩ | ⟨hm, hlen, hp⟩⟩ | ⟨h, -, -⟩
  · obtain ⟨rfl, rfl⟩ := certcheck_mach.path_check.SrcOut.Edge.inj he
    subst hm
    refine .inl ⟨ps1, hs, ?_, hbd⟩
    rw [hbi1v, List.getElem?_eq_getElem hb1, hb2]
    rfl
  · subst hm hp
    exact .inr ⟨hs, by omega⟩
  · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

end Walk

/-! ## The source's side -/

/-- A PC names one position of the function. -/
theorem pos_uniq {X : CutCtx World} {b b' k k' : Nat} {sb sb' : BeamcCore.Opt.ssa.SsaBlock}
    (hb : X.f.blocks.val[b]? = some sb) (hb' : X.f.blocks.val[b']? = some sb') (hk : k ≤ sb.instrs.val.length)
    (hk' : k' ≤ sb'.instrs.val.length)
    (e : blockPc X.f X.base b + k = blockPc X.f X.base b' + k') : sb' = sb ∧ k' = k := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.mp hb'
  obtain ⟨rfl, rfl⟩ := position_eq X.f X.base lt lt' hk hk' e
  exact ⟨rfl, rfl⟩

/-- **The source's `CallBif` raised**: at `σ1` the source is at a builtin's call with an exception edge, the builtin
raises on the operands there, and the source's step ends in `σ'`. (`isApply`, `exports`: with a handler landing on the
edge the row is a protected import call, which is the builtin's only if the export table says so.) -/
def RaisedStep (X : CutCtx World) (σ1 σ' : State World) : Prop :=
  ∃ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (d : BeamcCore.Opt.ssa.ValId) (m fn : Std.U32)
    (xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (t : BeamcCore.Opt.ssa.BlockId), ∃ vs exc process trace e,
    X.f.blocks.val[b]? = some sb ∧ sb.instrs.val[k]? = some (.CallBif d m fn xs (some t)) ∧
    σ1.frame.point.pc = blockPc X.f X.base b + k ∧
    (xs.val.map (operand X.entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs ∧
    X.runtime.callBif σ1.process σ1.currentModule m.val fn.val vs = (.raised exc, process, trace) ∧
    X.runtime.isApply m.val fn.val vs.length = false ∧ X.code.exports m.val fn.val vs.length = .builtin ∧
    BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ1 = .next e σ'

set_option maxHeartbeats 3000000 in
/-- **`SrcPart` across a paired barrier whose call raised.** `run`, `stop`: the source's silent run to the row, one for
every path; `row`: the raise there; `word`: the call's result is pinned to `THE_NON_VALUE` after it. -/
theorem srcPart_barrier_raised (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd X.segs.val[ci.val])
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (no2 : ar2.overflow = false)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {σs σ1 σ' : State World}
    {rv rv' : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv)
    -- the target's valuation before the step
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {Vw : BeamcProofs.Sim.HeapView → Prop}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {npin : Nat → Option (BitVec 64)}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn RT hv cm ma vn npin
      psT.lits (y.1, y.2.1)) (fa : Facts ar) (lk : X.LinkOk) (lf : X.LitFacts)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (small : X.f.blocks.val.length < 2 ^ 32)
    -- the call
    {trs : BeamcProofs.Spec.Trace} (run : ResVia (Quiet X.f X.base X.m) X.runtime X.code σs trs σ1)
    (stop : AtBarrier X.f X.base σ1) (row : RaisedStep X σ1 σ') {npin' : Nat → Option (BitVec 64)}
    (word : ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] →
      npin' r.val = some BeamcProofs.Sim.MachEv.theNonValue) :
    SrcPart X c σ' pi ci ar0 w0 ps' (excVn psT ps' npin vn) pw st2.epoch.val rv' ∨
      SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin' := by
  by_cases hoff : SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin'
  · exact .inr hoff
  refine .inl ?_
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hep : st.epoch = y.2.1.epoch := by
    have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R hi (.inr (fun k hk => by cases hk))
      (.inr ⟨.inl hy, rfl⟩)
    rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · cases hk
    · exact UScalar.eq_of_val_eq h
  have pre : y.1.nodes.val <+: ar.nodes.val :=
    rtg_grow R gcG (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  intro arS0 psS0 wS0 hs
  obtain ⟨-, -, -, hnb0, ⟨res, hbar⟩, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  obtain ⟨he2, -, -, bar0, hbS, hbT, hbe⟩ := barrier_lits R ht hy hs hpc hsg hi hte
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames,
    ⟨link, vin⟩, pend, eps, reach, safe⟩ |
    ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
  swap
  · -- the source has left: it has no barrier pair to come
    exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hbar).1
    have hbars : psS.bars = psS0.bars := congrArg (·.1) g10
    rw [hbars] at g6
    omega
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma) (Vw := Vw) hep al pre
    hlit hnames
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ2, tr2, h1, h2, h5, hn, st1, -, at1, -, g, -⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv termL hs sy hnp
      hmod hpcσ env S link eps reach safe (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
  have hsb : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
    srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨⟨nov, bd, -⟩, preZ, logZ, curZ, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
  have gz : arS.nodes.val <+: z.1.nodes.val := ext_prefix (g.2 nov (by omega))
  obtain ⟨link', vin'⟩ := ValLinkV.grow gz vin link
  have pendZ : PendVal pw z.1 psT vn Es := pend.of_push gz rfl fun _ hb => hb
  obtain ⟨b1, k1, sb1, d, m, fn, xs, t, vs, exc, pr, trc, e, hb1, hi1, hpc1, hrd, hcb, hna, hbi, hres⟩ := row
  have lt1 := (List.getElem?_eq_some_iff.mp hi1).1
  obtain ⟨tne, tb, htb, hpar⟩ := handler_ok S.struct small hb1 hi1
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, ar', ps1, w', hterm, -, -⟩ | hrais
  · -- the path claims that the call came back
    refine (hoff ?_).elim
    have h2' : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
      { h2 with rows := h2.rows.tail hstep, left := hl }
    obtain ⟨okZ', -⟩ := src_sync_facts_of hA hs
      (srcSync_row (b0 := cutBlock X c) (hpc := hpc) (hpx := hpx) h1 h2') hnb0 (fun _ he => absurd he hne)
    obtain ⟨arz, ps, w, k0, left⟩ := z
    have hleft0 := h2.left
    simp only at hleft0
    subst hleft0
    obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1', k1', -, hrow, hleft, -, -, rfl⟩ := blk_cont hstep
    simp only at hl
    subst hl
    have hr := row_left_none hleft
    subst hr
    cases takes with
    | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    | false =>
    simp only at hq hn at1 logZ curZ preZ okZ'
    obtain ⟨blk, ins, uses, argsv, ara, hb, hins, -, hsy, -, -, -, s3, arb, hsym, -, hbn⟩ := BeamcProofs.SsaSym.Ext.src_row_barrier hrow
        (fun e => by rw [e] at hq; omega)
    rcases hbn with ⟨-, key, psp, arp, rr, w1p, psq, arc, hkey, hpb, novp, -, hexc, hbind⟩ |
      ⟨⟨_, _, _, eins⟩, -, key, psp, arp, rr, w1p, psq, arc, _, hkey, hpb, -⟩
    swap
    · exfalso
      rw [h2.hbu, h2.hsb] at hb; cases hb
      have hpos := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1)
      have hbz : ps.bars.val[ps.next_bar.val]? =
          some { step, op, imm, args, results := res, epoch := st.epoch } := by
        rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
      have hnas := pair_notArith hpb hkey hbz (lk.op hsg hi)
      obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey hnas)
      obtain ⟨hse, hke⟩ := hpos (hpc1.symm.trans at1.pc)
      rw [hse, hke, hi1] at hins
      have := Option.some.inj hins
      rw [eins] at this; cases this
    rw [h2.hbu, h2.hsb] at hb
    cases hb
    have hbz : ps.bars.val[ps.next_bar.val]? =
        some { step, op, imm, args, results := res, epoch := st.epoch } := by
      rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
    have hnas := pair_notArith hpb hkey hbz (lk.op hsg hi)
    obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey hnas)
    obtain ⟨hse, hke⟩ := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1.symm.trans at1.pc)
    have hins' := hins
    rw [hse, hke, hi1] at hins'
    obtain rfl := Option.some.inj hins'
    rcases hexc with ⟨⟨_, _, _, _, hsend⟩, -⟩ | ⟨handler, hexit, hex⟩
    · cases hsend
    rw [callBif_sym_exit hsym] at hexit
    have hh : handler = t := by
      unfold certcheck_mach.path_check.exit_block at hexit
      exact (Result.ok_injective hexit).symm
    rw [hh] at hex
    have novc := (BeamcProofs.SsaSym.Ext.exc_decide_facts hex).2.2 rfl novp
    -- the arenas
    have F : Fr arz arc := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
      ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym).trans
        ((BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans
          (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex)))
    have bdc : (absArena arc).length < NONE := by
      obtain ⟨nov1', bd1, -⟩ := okZ'
      have bd1' : (absArena ar1).length + 4 < NONE := bd1
      cases hbind with
      | results _ _ e => subst e; omega
      | send he _ _ _ _ _ => cases he
    have pz : arz.nodes.val <+: arc.nodes.val := ext_prefix (F.2 novc bdc)
    obtain ⟨nb1, held⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
    obtain ⟨bar1, hbar1, hrr, -, -⟩ := pair_barrier_shape hpb
    have logP : Log psp = Log ps := congrArg (·.1.1) held
    refine srcOff_of_exc R ht hy hs hpc hsg hi hte hex (.inr ⟨rfl, tne⟩) (logP.trans logZ) (by omega) ?_
      (preZ.trans pz) fun bar r hb hr => ⟨_, word bar r hb hr, by simp⟩
    intro bar' hb'
    rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hb'] at hbar1
    rw [hrr, Option.some.inj hbar1]
  · -- a `LeftTerm` is no `CallBif` row
    exfalso
    obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atBif h2.hsb hidx hterm)
    obtain ⟨hse, hke⟩ := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1) (Nat.le_of_eq hidx) (hpc1.symm.trans at1.pc)
    rw [hidx, hse] at hke
    omega
  -- the path claims the raise
  obtain ⟨z', t', a, hstep, hl, hq⟩ := id hrais
  obtain ⟨psr, st1', hzp, hrow, frn, frv⟩ := raisedAt_step hstep hl
  obtain ⟨t2, a2, ar2', ps2', w2', ins, uses, argsv, ara, arb, s3, -, hrow2, hins, huses, hsy, nov1, hnn, hec, hsym,
    nov2, tk, ha⟩ := raisedAt_exc h2 hrais
  rw [hrow] at hrow2
  have er := Result.ok_injective hrow2
  simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at er
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := er
  obtain ⟨-, -, hx, key, rr, ar3, ps1, w1, ps2, hkey, hp, nov3, -, hnm, hex, hcl⟩ := id tk
  obtain ⟨_, _, _, _, _, hcbR⟩ := raised_callBif (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais
  have hnas : BeamcProofs.SsaSym.Ext.addSub ins = false := by
    obtain rfl := Option.some.inj (hins.symm.trans hcbR)
    rfl
  obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey hnas)
  obtain ⟨hse, hke⟩ := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1)
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1.symm.trans at1.pc)
  have hins' := hins
  rw [hse, hke, hi1] at hins'
  obtain rfl := Option.some.inj hins'
  have htt : t = t' := Option.some.inj ((callBif_sym_exit hsym).symm.trans hx)
  rw [htt] at htb
  -- where the walk is: at the edge's block, or past the last one
  have sync : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 t'.val 0 z'.1 z'.2.1 := by
    obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
    obtain ⟨bi1, ⟨psL, hs1, hbk, hbd⟩ | ⟨hs1, hbl⟩⟩ := raised_walk (rtg_to_last h1 chE last) last nb h2 hstep hl
    · rw [bind_params_nil htb hpar ha] at hbd
      have hL : z'.2.1 = psL := by
        have := Result.ok_injective hbd
        simpa using this
      rw [← hL] at hs1
      exact .inl ⟨hpc, hpx, .inr ⟨_, _, _, _, bi1, h1.tail hs1, hbk, .inl ⟨rfl, rfl, rfl⟩⟩⟩
    · obtain ⟨arm, harm, hfr⟩ := h2.harm
      obtain ⟨bb, hbb, hbv⟩ := Option.map_eq_some_iff.mp h2.blk
      rw [hbl] at harm hbb
      refine .inr ⟨hpc, hpx, _, t', a, bi1, false, h1.tail hs1, ?_, ha,
        ⟨bb, arm, fr, sb, d, m, fn, xs, t, hbb, harm, by rw [hbv]; exact h2.hsb, hfr, frn, by rw [frv]; exact hins⟩,
        rfl, rfl⟩
      unfold walkBody certcheck_mach.path_check.src_walk_loop1.body
      simp
  obtain ⟨⟨novL, bdL, fuL⟩, -, logL, -, -⟩ := src_sync_facts_of hA hs sync hnb0 (fun _ he => absurd he hne)
  obtain ⟨kids1, wf1, -⟩ := fuL _ (List.prefix_refl _)
  -- the arenas
  have p3 : absArena ar3 <+: absArena z'.1 :=
    (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex).2 novL (by simp only; omega)
  have pz3 : absArena z.1 <+: absArena ar3 :=
    ((BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
      ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hp))).2 nov3 (by have := p3.length_le; simp only; omega)
  have n01 : z.1.nodes.val <+: z'.1.nodes.val := ext_prefix (pz3.trans p3)
  -- the pair's barrier is the target's
  obtain ⟨bar1, hbar1, hrr, -, -, hdec⟩ := pair_barrier_shape hp
  have hbb : bar1 = bar0 := by
    have h := hbar1
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbS] at h
    exact (Option.some.inj h).symm
  -- the source's step
  obtain ⟨s', tr', hres', -, md', pc', env', -, reach'⟩ :=
    BeamcProofs.SsaSym.Ext.src_taken_exc_sound X.runtime X.code X.names (base := X.base) (m := X.m)
      (entry := X.entry) (link := X.link) (E := Es)
      (S.rows _ (List.getElem?_eq_some_iff.mp hsb).1) hsb hins huses hsy nov1 hnn hsym nov2 tk ha
      (bind_params_nil htb hpar ha psr) ⟨at1.md, by rw [h2.hbu]; exact at1.pc⟩ (by rw [h2.hbu]; exact at1.env)
      at1.ok.2.1.1 bdL S.uniq S.pscope (by rw [h2.hbu]; exact at1.reach)
      (fun _ _ _ _ _ _ q1 q2 _ => ((BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ q1).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ q2)).2 novL (by simp only; omega))
      wf1.1 at1.safe (by
        intro dst ma fa ys _ _ _ _ _ _ he _ _
        cases he
        exact ⟨vs, exc, pr, trc, hrd, hcb, hna, hbi⟩) S.raw
  obtain rfl : σ' = s' := by
    rw [hres] at hres'
    injection hres'
  -- no pending value is a result of the call: the path's results are `Fresh`
  have evn : excVn psT ps' npin vn = vn := by
    refine excVn_eq fun x hpx' hrx _ => ?_
    exfalso
    obtain ⟨bar, hbx, r, hrm, rfl⟩ := id hrx
    rw [hbT] at hbx
    obtain rfl := Option.some.inj hbx
    have hf := hnm
    unfold certcheck_mach.path_check.results_named at hf
    rw [if_pos rfl] at hf
    obtain ⟨k', hk'⟩ := all_fresh_spec hf r (by rw [BeamcProofs.Ssa.deref_val, hrr, hbb]; exact hrm)
    rcases pendZ r.val hpx' with ⟨j, hj⟩ | ⟨_, ⟨v2, hv2, -⟩, -⟩
    · -- `r` is in `Pend psT` (`r ∈ e'.2.val` with `e' ∈ psT.bar_res.val`) and in `bar0.results.val`
      -- (from a raised `CallBif` row at `step`, whose `pair_results` entry is empty and whose
      -- freshly allocated results satisfy `ar.nodes.val.length ≤ r.val > ar4.nodes.val.length`).
      obtain ⟨vals, ar1, res, nw, prev, hv, l1, g1, -, -, -, hb1⟩ :=
        BeamcProofs.CertCheck.AliveStep.barrier_alive gcG.2 hte
      have hresB : bar0.results = res := by
        rw [hb1, List.getElem?_append_right (Nat.le_refl _)] at hbT
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbT
        rw [← hbT]
      rw [hresB] at hrm
      have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no2
      have ht_copy := ht
      unfold TgtAt at ht
      obtain ⟨_, _, _, w1, ar3t, st0', env, rd, ar4, br, bf, trs0, al0, -, -, hpr, -, -, hw⟩ := ht
      have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
      rcases l1.2.2.2 r hrm with hin | hnew
      · rcases hv with h0 | ⟨e, he, hes, rfl⟩
        · rw [h0] at hin; cases hin
        have hstep : e.1 = bar0.step := by
          rw [hb1, List.getElem?_append_right (Nat.le_refl _)] at hbT
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbT
          rw [← hbT]; exact hes
        have hbr' : e ∈ br.val := by
          have hbr1 : psT.bar_res = br := by simpa [startP] using hbr
          rw [← hbr1]; exact he
        obtain ⟨j', p', ⟨bu', kk', lf'⟩, hp', hep', hx', hnil'⟩ := paired_results_from_left hpr e hbr'
        -- `bars` along the full target walk are strictly increasing in `.step`
        obtain ⟨_, _, arET, stET, curET, stpET, eET, psET, runT, hlogT, -, -, -⟩ :=
          tgt_rest R ht_copy hy hs
        obtain ⟨nET, wET⟩ := walkRun_append_mstep runT hw
        obtain ⟨_, _, crun⟩ := ct
        have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
            { step := 0#u32, choice := 0#u32 } tr := by
          unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
        have hpwET : psET.bars.val.Pairwise (fun a b => a.step.val < b.step.val) :=
          bars_pairwise_lt sf wET rfl cr0 rfl
        have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
          rw [show psS0.bars = psET.bars from congrArg (·.1) hlogT]; exact hpwET
        have hnodup : (psS0.bars.val.map (·.step)).Nodup := by
          refine List.Nodup.map_on ?_ hpwS.nodup
          intro a ha b hb hab
          have := List.pairwise_iff_getElem.mp hpwS
          by_contra hne_ab
          rcases List.getElem_of_mem ha with ⟨ia, hia, rfl⟩
          rcases List.getElem_of_mem hb with ⟨ib, hib, rfl⟩
          rcases Nat.lt_trichotomy ia ib with lt | eq | gt
          · exact absurd (congrArg UScalar.val hab) (Nat.ne_of_lt (this ia ib hia hib lt))
          · subst eq; exact hne_ab rfl
          · exact absurd (congrArg UScalar.val hab.symm) (Nat.ne_of_lt (this ib ia hib hia gt))
        -- compare `j'` with `z.2.1.next_pair.val` via `Paired` on the full src walk
        obtain ⟨_, _, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, hall⟩ :=
          src_walk_of_accepted hA
        obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs' hs
        have nbE : ∀ e', fo ≠ .Bad e' := by
          intro e' he'; have := hbad e' he'; subst this; exact src_walk_nv hwalk he'
        have ⟨hbarE, hpairE⟩ := hall nbE
        obtain ⟨biE, gE, chE, lastE⟩ := src_walk_trace hwalk nbE hne
        obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
        have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
          rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
        have paired0 : Paired X.cert.paths.val[pi.val] psS0 :=
          ⟨by omega, fun idx hidx => by omega⟩
        obtain ⟨cZ, pz⟩ := walk_count h1 nbE c0 paired0 (rtg_to_last h1 chE lastE) h2.going
        have hpairZ_eq : z.2.1.next_pair.val = psT.bars.val.length := by
          have e1 := pz.1
          have e2 := curZ
          omega
        have hlt_j : j' < psE.next_pair.val := by
          rw [hpairE]; exact (List.getElem?_eq_some_iff.mp hp').1
        have hpairE_inv : ∀ idx < psE.next_pair.val, ∃ q b,
            (X.cert.paths.val[pi.val]).pairs.val[idx]? = some q ∧ psE.bars.val[idx]? = some b ∧ q.1 = b.step := by
          cases hg : gE with
          | true =>
            intro idx hidx
            obtain ⟨q, b, hq, hb, hqb, -⟩ := (walk_count chE nbE c0 paired0 .refl hg).2.2 idx hidx
            exact ⟨q, b, hq, hb, hqb⟩
          | false =>
            subst hg
            have hne_end : (arS0, psS0, wS0, .Bad certcheck.CC_END, (0#usize : Std.Usize), true) ≠
                (arE, psE, wE, fo, biE, false) := by intro heq; cases heq
            rcases Relation.ReflTransGen.cases_tail chE with hrefl | ⟨xPrev, chPrev, stepLast⟩
            · exact absurd hrefl.symm hne_end
            · have gu : xPrev.2.2.2.2.2 = true := (walk_cont stepLast).1
              have hpPrev := (walk_count chPrev nbE c0 paired0 (.single stepLast) gu).2
              cases fo with
              | Edge tE aE =>
                intro idx hidx
                obtain ⟨q, b, hq, hb, hqb, -⟩ := (edge_paired stepLast nbE rfl hpPrev).2 idx hidx
                exact ⟨q, b, hq, hb, hqb⟩
              | Exit tsE =>
                obtain ⟨arP, psP, wP, outP, biP, gP⟩ := xPrev
                obtain ⟨-, -, o, more, ar1', ps1', w1', bi1', hblk', -, heq'⟩ := walk_cont stepLast
                simp only [Prod.mk.injEq] at heq'
                obtain ⟨_, heqE, _, heqO, _, _⟩ := heq'
                subst heqE
                subst heqO
                obtain ⟨bu', ps2', ⟨_, arm', sb', fr', _, arR', psR', wR', left', k1', _, _, hsb', _, _, chR', _, tl'⟩, after'⟩ :=
                  src_block_spec hblk' nbE
                have nbR' : ∀ e', left' ≠ some (.Bad e') := by
                  intro e' he'
                  rcases tl' with ⟨hl', -⟩ | ⟨hl', -⟩
                  · rw [he'] at hl'; exact nbE e' (Option.some.inj hl').symm
                  · rw [he'] at hl'; cases hl'
                obtain ⟨-, -, -, r4'⟩ := rows_count chR' rfl nbR'
                have hpR' := r4' hpPrev
                rcases after' with ⟨_, _, h', -⟩ | ⟨_, h', -⟩
                · cases h'
                · rcases tl' with ⟨_, -, h', -⟩ | ⟨_, -, ps3', st3', ⟨_, -, ht'⟩, _, rfl⟩
                  · cases h'
                  · rcases h' with ⟨-, _, rfl⟩ | ⟨-, _, _, rfl⟩
                    · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb' nbE with kp' | ⟨-, -, -, -, hbif'⟩
                      · intro idx hidx
                        obtain ⟨q, b, hq, hb, hqb, -⟩ := (hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')).2 idx hidx
                        exact ⟨q, b, hq, hb, hqb⟩
                      · obtain ⟨_, _, _, _, _, _, hpb', -⟩ := BeamcProofs.SsaSym.Ext.src_term_left ht' hsb' nbE hbif'
                        obtain ⟨bar', hb', hq', _⟩ := pair_barrier_pairs hpb'
                        have c1' := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb'
                        obtain ⟨-, hh'⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb'
                        have eb' : ps3'.bars = psR'.bars := congrArg (·.1.1.1) hh'
                        have e0' := hpR'.1
                        intro idx hidx
                        by_cases hlast : idx = psR'.next_pair.val
                        · subst hlast
                          exact ⟨_, bar', hq', by rw [eb', ← e0']; exact hb', rfl⟩
                        · obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx (by omega)
                          exact ⟨q, b, hq, by rw [eb']; exact hb, hqb⟩
                    · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb' nbE with kp' | ⟨-, -, -, -, hbif'⟩
                      · intro idx hidx
                        obtain ⟨q, b, hq, hb, hqb, -⟩ := (hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')).2 idx hidx
                        exact ⟨q, b, hq, hb, hqb⟩
                      · obtain ⟨_, _, _, _, _, _, hpb', -⟩ := BeamcProofs.SsaSym.Ext.src_term_left ht' hsb' nbE hbif'
                        obtain ⟨bar', hb', hq', _⟩ := pair_barrier_pairs hpb'
                        have c1' := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb'
                        obtain ⟨-, hh'⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb'
                        have eb' : ps3'.bars = psR'.bars := congrArg (·.1.1.1) hh'
                        have e0' := hpR'.1
                        intro idx hidx
                        by_cases hlast : idx = psR'.next_pair.val
                        · subst hlast
                          exact ⟨_, bar', hq', by rw [eb', ← e0']; exact hb', rfl⟩
                        · obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx (by omega)
                          exact ⟨q, b, hq, by rw [eb']; exact hb, hqb⟩
              | Raise cR rR =>
                obtain ⟨arP, psP, wP, outP, biP, gP⟩ := xPrev
                obtain ⟨-, -, o, more, ar1', ps1', w1', bi1', hblk', -, heq'⟩ := walk_cont stepLast
                simp only [Prod.mk.injEq] at heq'
                obtain ⟨_, heqE, _, heqO, _, _⟩ := heq'
                subst heqE
                subst heqO
                obtain ⟨bu', ps2', ⟨_, arm', sb', fr', _, arR', psR', wR', left', k1', _, _, hsb', _, _, chR', _, tl'⟩, after'⟩ :=
                  src_block_spec hblk' nbE
                have nbR' : ∀ e', left' ≠ some (.Bad e') := by
                  intro e' he'
                  rcases tl' with ⟨hl', -⟩ | ⟨hl', -⟩
                  · rw [he'] at hl'; exact nbE e' (Option.some.inj hl').symm
                  · rw [he'] at hl'; cases hl'
                obtain ⟨-, -, -, r4'⟩ := rows_count chR' rfl nbR'
                have hpR' := r4' hpPrev
                rcases after' with ⟨_, _, h', -⟩ | ⟨_, h', -⟩
                · cases h'
                · rcases tl' with ⟨_, -, h', -⟩ | ⟨_, -, ps3', st3', ⟨_, -, ht'⟩, _, rfl⟩
                  · cases h'
                  · rcases h' with ⟨-, _, rfl⟩ | ⟨-, _, _, rfl⟩
                    · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb' nbE with kp' | ⟨-, -, -, ⟨_, h'⟩, -⟩
                      · intro idx hidx
                        obtain ⟨q, b, hq, hb, hqb, -⟩ := (hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')).2 idx hidx
                        exact ⟨q, b, hq, hb, hqb⟩
                      · cases h'
                    · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb' nbE with kp' | ⟨-, -, -, ⟨_, h'⟩, -⟩
                      · intro idx hidx
                        obtain ⟨q, b, hq, hb, hqb, -⟩ := (hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')).2 idx hidx
                        exact ⟨q, b, hq, hb, hqb⟩
                      · cases h'
              | Bad eE => exact absurd rfl (nbE eE)
        have hbarZ_eq : psE.bars = psS0.bars :=
          congrArg (·.1) (walk_cursors chE nbE).log
        have hstep_eq : (psS0.bars.val[j']?).map (·.step) = some bar0.step := by
          obtain ⟨q', b', hq', hb', hqb'⟩ := hpairE_inv j' hlt_j
          rw [hp'] at hq'; obtain rfl := Option.some.inj hq'
          rw [hbarZ_eq] at hb'
          simp [hb', hqb'.symm.trans (hep'.symm.trans hstep)]
        have hj_eq : j' = psT.bars.val.length := by
          by_contra hne_j
          have hget1 : ∃ b1, psS0.bars.val[j']? = some b1 ∧ b1.step = bar0.step := by
            rcases Option.map_eq_some_iff.mp hstep_eq with ⟨b1, hb1', hbs1⟩
            exact ⟨b1, hb1', hbs1⟩
          obtain ⟨b1, hb1', hbs1⟩ := hget1
          have hlen1 := (List.getElem?_eq_some_iff.mp hb1').1
          have hlen2 := (List.getElem?_eq_some_iff.mp hbS).1
          have := List.nodup_iff_injective_getElem.mp hnodup
          have heq_idx : (⟨j', by simp [hlen1]⟩ : Fin (psS0.bars.val.map (·.step)).length) =
              ⟨psT.bars.val.length, by simp [hlen2]⟩ := by
            apply this
            simp only [List.getElem_map]
            rw [(List.getElem?_eq_some_iff.mp hb1').2, (List.getElem?_eq_some_iff.mp hbS).2]
            exact hbs1
          exact hne_j (congrArg Fin.val heq_idx)
        -- at `j' = z.2.1.next_pair.val`, `p'` is the current raised `CallBif` row
        have hj_z : j' = z.2.1.next_pair.val := hj_eq.trans hpairZ_eq.symm
        obtain ⟨barz, -, hpz, -⟩ := pair_barrier_pairs hp
        rw [hj_z, hpz] at hp'
        obtain rfl := Option.some.inj hp'
        obtain ⟨armZ, harmZ, hfrZ⟩ := h2.harm
        obtain ⟨biZ, hbiZ, hbuZ⟩ := Option.map_eq_some_iff.mp h2.blk
        obtain ⟨r1Z, -, -, -⟩ := rows_count h2.rows rfl (by intro e'; rw [h2.left]; simp)
        simp only at r1Z
        have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
        have hss_eq : z.2.1.step.val = x'.2.1.step.val + z.2.2.2.1.val := by omega
        obtain ⟨b'', k'', hleft_eq⟩ := src_row_at_left cZ hbiZ
          (by rw [hbuZ]; exact h2.hsb) harmZ hfrZ hss_eq
          (by rw [← frv]; exact (List.getElem?_eq_some_iff.mp (by rw [frv]; exact hins)).1)
          frn frv.symm hx'
        rw [hleft_eq] at hx'
        cases hx'
        exact absurd hrm (by rw [hnil' rfl]; simp)
      · obtain ⟨lo, -⟩ := hnew no1
        obtain ⟨e', he', -, v', hv', hvr'⟩ := hpx'
        have g4 : ar4.nodes.val <+: y.1.nodes.val := (walkRun_grow R gcG (barGrows gcG) hw (.inl hy)).1
        have g42 := walkRun_grow R gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl)
        have no4 : ar4.overflow = false := by
          cases h0 : ar4.overflow
          · rfl
          · exfalso; have := g42.2 h0; simp [no2] at this
        have gy := BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi
          (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)
        obtain ⟨_, hfr⟩ := BeamcProofs.CertCheck.PairedVal.paired_results_fresh hpr
        have hlen : v'.val < ar4.nodes.val.length := by
          rcases hfr e' (by rw [hbr] at he'; exact he') v' hv' with h | ⟨_, h, -⟩ | ⟨_, h, -⟩
          · rw [no4] at h; cases h
          · exact (List.getElem?_eq_some_iff.mp h).1
          · exact (List.getElem?_eq_some_iff.mp h).1
        have hlenG : ar4.nodes.val.length ≤ ar.nodes.val.length := (g4.trans gy.1).length_le
        omega
    · rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? (ext_prefix pz3) hv2] at hk'
      simp at hk'
  rw [evn]
  have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
  have typed1 := typed_of_accepted hA _ _ _ hs _ _ _ _ sync
  refine .inl ⟨t'.val, 0, z'.1, z'.2.1, Es, sync, by rw [hbars, hq, hn]; simp, md', by rw [pc', Nat.add_zero], by
      rw [hzp]; exact BeamcProofs.SsaSym.Ext.envDenote_keep env' rfl rfl,
    S.envT, S.literals, hnames, ValLinkV.grow n01 vin' link', pendZ.of_push n01 hps.1 hps.2, ?_, reach',
    BeamcProofs.SsaSym.Ext.safeFrom_next at1.safe hres⟩
  -- the raise records no source decision
  have hdec1 : z'.2.1.decided = z.2.1.decided := by
    refine Eq.trans ?_ hdec
    obtain ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
    obtain ⟨⟨_, _, hc⟩, -⟩ := hcl
    rw [hzp, hc, hsh]
  refine ⟨(at1.ok.2.2.2.1.prefix (pz3.trans p3)).dec (BeamcProofs.SsaSym.Ext.NewDec.of_eq hdec1), ?_⟩
  -- the epochs up to the barrier's
  intro s0 lit pol ep hle hlt
  have lg : Log z'.2.1 = Log z.2.1 := logL.trans logZ.symm
  simp only [Prod.mk.injEq] at lg
  have hle' : certcheck_mach.path_check.lit_ep_of z.2.1 s0 = ok (some (lit, pol, ep)) := by
    rw [← hle]
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, lg.2.2.1]
  have ok1 := epochOk_at at1.ok hbar1 hle' (by rw [hbb, hbe]; omega)
  exact EpochOk.lits lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2.1 lg.2.2.2.2.2
    (ok1.extend n01 at1.ok.1 kids1 wf1 typed1 S.envT)

end BeamcProofs.CertCheck.CutWalk
