import BeamcProofs.RouteB.Checker.WalkPos
import BeamcProofs.CertCheck.RetWord
import BeamcProofs.CertCheck.SegCheckSound

/-!
# The target walk interns no value node (NO-NEW-VALUE; LV)

`path_loop1` runs `step_code` after every event: `no_value_since` refuses a round that appended a value node
(`Val`, a constant, `Op`, `Fails`). So over an accepted path's whole target walk no appended node is a value node
(`path_loop1_noNew`), and so between any two running states of it (`tgtAt_noNew`) and across each event
(`event_noNew`): `NoNewVal`, the premise `nnv` of a branch event (`BranchPrem`) and `nnv`, `nnv2` of a paired call
(`CallPrem`).

Also `cnd_of_check`, `BranchPrem.cnd`: a branch's condition in a segment `check_segment` accepts is a machine tree and
not the flags leaf, in every later arena.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.NoNewValue

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutEndLabel
open BeamcProofs.CertCheck.Extend (NoNewVal)
open BeamcProofs.CertCheck.EvalStable (MachTree)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.WalkStateAt
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev Node := BeamcCore.Opt.ssa_sym.sym.Node

/-! ## `no_value_since` -/

theorem leaf_opaque (k a b : Std.U32) : isValueNode (ofExtractedLeaf (.Opaque k a b)) = false := by
  unfold ofExtractedLeaf decodeLeaf
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- **`no_value_since`** answers `true` only when no node from `n0` on is a value node. -/
theorem noValueSince_sound {ar : Arena} {n0 : Std.Usize}
    (h : certcheck_mach.no_value_since ar n0 = ok true) :
    ∀ (i : Nat) (n : Node), n0.val ≤ i → ar.nodes.val[i]? = some n → isValueNode (ofExtractedLeaf n) = false := by
  unfold certcheck_mach.no_value_since certcheck_mach.no_value_since_loop at h
  refine loop_success
    (fun (y : Bool × Std.Usize) => certcheck_mach.no_value_since_loop.body ar y.1 y.2)
    (fun y => y.1 = true → ∀ (i : Nat) (n : Node), n0.val ≤ i → i < y.2.val → ar.nodes.val[i]? = some n →
      isValueNode (ofExtractedLeaf n) = false)
    (fun b => b = true → ∀ (i : Nat) (n : Node), n0.val ≤ i → ar.nodes.val[i]? = some n →
      isValueNode (ofExtractedLeaf n) = false)
    ?_ ?_ (true, n0) true (fun _ i n h1 h2 => absurd h1 (by simpa using h2)) h rfl
  · rintro ⟨okb, i⟩ y' hy hb
    dsimp only at hy hb
    unfold certcheck_mach.no_value_since_loop.body at hb
    by_cases hi : i < alloc.vec.Vec.len ar.nodes
    · rw [if_pos hi] at hb
      by_cases hok : okb = true
      · rw [if_pos hok] at hb
        subst hok
        obtain ⟨n, hn, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e
        subst e
        have hi2v := BeamcProofs.Ssa.add1_ok _ _ hi2
        have key : ok2 = true → isValueNode (ofExtractedLeaf n) = false := by
          intro ht
          subst ht
          clear hn
          cases n <;> first
            | exact leaf_opaque _ _ _
            | rfl
            | exact absurd (Result.ok_injective hok2) (by decide)
        obtain ⟨hlt, rfl⟩ := vidx_ok _ _ _ hn
        intro ht j m h0 hj hm
        dsimp only at ht hj
        by_cases hji : j < i.val
        · exact hy rfl j m h0 hji hm
        · obtain rfl : j = i.val := by omega
          rw [List.getElem?_eq_getElem hlt] at hm
          cases hm
          exact key ht
      · rw [if_neg hok] at hb; cases Result.ok_injective hb
    · rw [if_neg hi] at hb; cases Result.ok_injective hb
  · rintro ⟨okb, i⟩ b hy hb hbt j m h0 hm
    dsimp only at hy hb
    subst hbt
    unfold certcheck_mach.no_value_since_loop.body at hb
    by_cases hi : i < alloc.vec.Vec.len ar.nodes
    · rw [if_pos hi] at hb
      by_cases hok : okb = true
      · rw [if_pos hok] at hb
        obtain ⟨n, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨ok2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · rw [if_neg hok] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        exact absurd e hok
    · rw [if_neg hi] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      have hlt : j < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hm).1
      have hge : ar.nodes.val.length ≤ i.val := by simpa using hi
      exact hy e j m h0 (by omega) hm

theorem noNewVal_of_since {old ar : Arena} {n0 : Std.Usize} (hn : n0.val = old.nodes.val.length)
    (h : certcheck_mach.no_value_since ar n0 = ok true) : NoNewVal (wArena old) (wArena ar) := by
  intro i w hi hw
  unfold wArena at hi hw
  rw [List.length_map] at hi
  rw [List.getElem?_map] at hw
  obtain ⟨n, hn', rfl⟩ := Option.map_eq_some_iff.mp hw
  exact noValueSince_sound h i n (by omega) hn'

/-- `step_code` accepts only when the step appended no value node. -/
theorem noNewVal_of_code {old ar : Arena} {c : Std.U8}
    (h : certcheck_mach.step_code ar (alloc.vec.Vec.len old.nodes) c = ok opt_verify.VALID) :
    NoNewVal (wArena old) (wArena ar) := by
  have hc := step_code_valid h
  subst hc
  unfold certcheck_mach.step_code at h
  rw [if_neg (by simp)] at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hbt : b = true
  · subst hbt
    exact noNewVal_of_since (by simp) hb
  · rw [if_neg hbt] at h
    exact absurd (Result.ok_injective h) (by unfold opt_verify.REJECT_SIZE opt_verify.VALID; decide)

theorem noNewVal_refl (a : WArena) : NoNewVal a a := fun i _ hi hw =>
  absurd (List.getElem?_eq_some_iff.mp hw).1 (by omega)

theorem NoNewVal.trans {a b c : WArena} (h1 : NoNewVal a b) (h2 : NoNewVal b c) (p : b <+: c) : NoNewVal a c := by
  intro i w hi hw
  by_cases hb : i < b.length
  · obtain ⟨t, rfl⟩ := p
    rw [List.getElem?_append_left hb] at hw
    exact h1 i w hi hw
  · exact h2 i w (by omega) hw

/-! ## The walk -/

/-- One round of `path_loop1` only grows the arena. -/
theorem round_grow (R : Reads) {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {ar ar1 ar2 : Arena} {st st1 st2 : certcheck_mach.MState} {cur cur1 cur2 : certcheck_mach.Cursor}
    {ps ps1 : certcheck_mach.path_check.P} {ev : certcheck_mach.Ev} {e2 : Option opt_verify.seg.SegEnd}
    (hne : certcheck_mach.next_event ar s st ch cur = ok (ev, ar1, st1, cur1))
    (hte : certcheck_mach.path_check.tgt_event ar1 s st1 ps cur1 ev =
      ok ((opt_verify.VALID, e2), ar2, st2, ps1, cur2)) : ar.nodes.val <+: ar2.nodes.val := by
  obtain ⟨m, xs, h0, hs, hlast⟩ := next_event_trace hne
  obtain ⟨hrun, hres⟩ := walk_body_done hlast
  have hxs : xs m = (ar1, st1, cur1, ev, false) := by
    rcases hm : xs m with ⟨a, b, c, d, f⟩
    rw [hm] at hres hrun
    simp only [Prod.mk.injEq] at hres hrun ⊢
    exact ⟨hres.2.1.symm, hres.2.2.1.symm, hres.2.2.2.symm, hres.1.symm, hrun⟩
  have hpre_step : ∀ k ≤ m, (xs 0).1.nodes.val <+: (xs k).1.nodes.val := by
    intro k hk
    induction k with
    | zero => exact List.prefix_refl _
    | succ k ih =>
      have hk1 : k < m := by omega
      have hstep := hs k hk1
      have hg : BeamcProofs.CertCheck.Walk.Grow ((xs k).1, (xs k).2.1) ((xs (k + 1)).1, (xs (k + 1)).2.1) := by
        apply iter_grow hstep
        by_cases he : k + 1 = m
        · rw [he, hxs]
          rcases e2 with _ | e
          · exact good_of_event hte
          · obtain ⟨stp, rfl, -, -, -, -, -⟩ := tgt_event_some hte
            intro _ k hk; cases hk
        · intro hf
          have hrun' := iter_running (hs (k + 1) (by omega))
          rw [hf] at hrun'; cases hrun'
      exact (ih (by omega)).trans hg.1
  have h1 : ar.nodes.val <+: ar1.nodes.val := by
    have := hpre_step m le_rfl
    rw [h0, hxs] at this
    exact this
  rcases e2 with _ | e
  · exact h1.trans (tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte).1
  · obtain ⟨stp, rfl, -, rfl, rfl, rfl, rfl⟩ := tgt_event_some hte
    exact h1

/-- **An accepted path's target walk interns no value node.** -/
theorem path_loop1_noNew (R : Reads) {fi : BeamcCore.Opt.ssa.FuncId} {i i1 : Std.U32}
    {i2 : Std.U16} {cc : BeamcCore.Opt.ssa.CallConv} {v v1 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock} {v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {seg : opt_verify.seg.Segment}
    {bar_cont : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)} {smf_allow : alloc.vec.Vec Bool}
    {ar : Arena} {w : Std.U64} {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P}
    {cur : certcheck_mach.Cursor} {ar' : Arena} {w' : Std.U64} {pc' : BeamcCore.Opt.opt_verify.cut.PathCert}
    {st' : certcheck_mach.MState} {ps' : certcheck_mach.path_check.P} {cur' : certcheck_mach.Cursor}
    {tend : Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.path_check.path_loop1 ar fi i i1 i2 cc v v1 v2 v3 w pc seg st
        opt_verify.VALID ps bar_cont smf_allow cur none true =
      ok (ar', w', pc', st', opt_verify.VALID, ps', cur', tend)) :
    ar.nodes.val <+: ar'.nodes.val ∧ NoNewVal (wArena ar) (wArena ar') := by
  unfold certcheck_mach.path_check.path_loop1 at h
  refine loop_success _
    (fun x => x.2.2.2.1 = opt_verify.VALID → ar.nodes.val <+: x.1.nodes.val ∧ NoNewVal (wArena ar) (wArena x.1))
    (fun y => y.2.2.2.2.1 = opt_verify.VALID → ar.nodes.val <+: y.1.nodes.val ∧
      NoNewVal (wArena ar) (wArena y.1))
    ?_ ?_ _ _ (fun _ => ⟨List.prefix_refl _, noNewVal_refl _⟩) h rfl
  · rintro ⟨ar1, w1, st1, c1, ps1, cur1, e1, r1⟩ x' hI hstep
    obtain ⟨hr, hc, ev, bar_step, ar2, st2, cur2, c2, e2, ar3, st3, st4, ps2, cur3, w2,
      hne, hbs, hte, -, code1, hsc, hpm, rfl⟩ := loop2_cont hstep
    intro hc2
    simp only at hc2
    rw [hc2] at hsc
    have hc2' := step_code_valid hsc
    subst hr hc hc2'
    obtain ⟨p, nn⟩ := hI rfl
    have g := round_grow R hne hte
    exact ⟨p.trans g, NoNewVal.trans nn (noNewVal_of_code hsc) (BeamcProofs.CertCheck.Coh.wArena_prefix g)⟩
  · rintro ⟨ar1, w1, st1, c1, ps1, cur1, e1, r1⟩ y hI hdone hcy
    unfold certcheck_mach.path_check.path_loop1.body at hdone
    cases r1
    · simp only [Bool.false_eq_true, if_false] at hdone
      ok_inj hdone; subst hdone
      exact hI hcy
    · simp only [if_true] at hdone
      split at hdone
      · peel_bind hdone as ⟨ev, ar2, st2, cur2⟩
        peel_bind hdone
        peel_bind hdone
        peel_bind hdone as ⟨⟨c2, e2⟩, ar3, st3, ps2, cur3⟩
        peel_bind hdone
        peel_bind hdone
        rcases e2 with _ | _ <;> simp at hdone
      · ok_inj hdone; subst hdone; exact absurd hcy (by assumption)

variable {World : Type}

/-- **The walk's states lie in one stretch of the arena without new value nodes.** -/
theorem tgtAt_span (R : Reads) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ht : PathTrace X pi ci tr) :
    ∃ a b : Arena, NoNewVal (wArena a) (wArena b) ∧ ∀ i, i < tr.length → ∃ y psT lits,
      TgtAt X pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧ a.nodes.val <+: y.1.nodes.val ∧
        y.1.nodes.val <+: b.nodes.val := by
  obtain ⟨a, w, h, -⟩ := hA
  obtain ⟨hpc, hpx, hseg, hk, ar4, w1, st, stM, env, rd, lits, bf, ar3, br, ar5, w2, st3, ps, cur,
    tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, trs, al, bar_cont, smf_allow, hsr, hal, hsm, hbc, hsmf,
    hloop, -, -, -, hbf, hpr, htr, -⟩ :=
    path_valid_start h
  obtain ⟨hpc', hs', r⟩ := ht
  obtain ⟨n, stp, e, -, hw⟩ := path_loop1_walk hloop
  have c0 : CurRun X.segs.val[ci.val]
      (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa using r
  have hlen := walk_length hw rfl c0
  refine ⟨ar4, ar5, (path_loop1_noNew R hloop).2, fun i hi => ?_⟩
  obtain ⟨y, psi, w1', hr, g⟩ := walk_at hw (fun _ k hk => by cases hk) i (by omega)
  exact ⟨y, psi, lits, ⟨hpc, hpx, hseg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, al, bar_cont, smf_allow, hsr, hal, hpr, htr, hsm, hbf, hbc, hsmf,
    w1'⟩, hr, (walkRun_grow R BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows
      (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) w1' (.inl hr)).1, g.1⟩

/-- **Between two running states of one walk no value node is interned.** -/
theorem tgtAt_noNew (R : Reads) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i j : Nat}
    (hi : i < tr.length) (hj : j < tr.length) {y z : WState} {ps ps' : certcheck_mach.path_check.P}
    {lits lits' : certcheck_word.Lits} (hy : TgtAt X pi ci ar0 w0 i y ps lits)
    (hz : TgtAt X pi ci ar0 w0 j z ps' lits') (ry : y.2.2.2.2 = true) (rz : z.2.2.2.2 = true)
    (pre : y.1.nodes.val <+: z.1.nodes.val) : NoNewVal (wArena y.1) (wArena z.1) := by
  obtain ⟨hpc, hsg, -⟩ := id ct
  obtain ⟨a, b, nn, all⟩ := tgtAt_span R hA ct
  obtain ⟨y1, q1, l1, t1, r1, p1, -⟩ := all i hi
  obtain ⟨z1, q2, l2, t2, r2, -, p2⟩ := all j hj
  obtain ⟨x0, ps0, bar_cont, smf_allow, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg hy t1
  obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w w' ry r1
  obtain ⟨x0', ps0', bar_cont', smf_allow', h0', v, v'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg hz t2
  obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0' j _ _ _ _ v v' rz r2
  exact (nn.right (BeamcProofs.CertCheck.Coh.wArena_prefix p1).length_le).left
    (BeamcProofs.CertCheck.Coh.wArena_prefix p2) |>.left (List.prefix_refl _)

/-- **Across an event before the path's last step**: neither the stop nor the event interns a value node. -/
theorem event_noNew (R : Reads) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {ps' : certcheck_mach.path_check.P}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    NoNewVal (wArena y.1) (wArena ar) ∧ NoNewVal (wArena ar) (wArena ar2) := by
  have g1 := iter_grow hi (good_of_event hte)
  have g2 := tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte
  obtain ⟨a, b, nn, all⟩ := tgtAt_span R hA ct
  obtain ⟨z1, q2, l2, t2, r2, -, p2⟩ := all (i + 1) hlt
  obtain ⟨x0, ps0, bar_cont, smf_allow, h0, w, v⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht t2
  have hz : z1.1 = ar2 := by
    rcases WalkRun.succ_inv h0 v with ⟨y1, wy1, hi1⟩ |
        ⟨y1, ar1, st1, cur1, ev1, q1, wy1, hi1, ar2', st2', st3', cur2', ht1, hp1, rfl⟩
    · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w wy1
        (BeamcProofs.RouteB.Checker.Walk.iter_running hi) (BeamcProofs.RouteB.Checker.Walk.iter_running hi1)
      rw [BeamcProofs.CertCheck.RetWord.iter_det hi hi1] at r2; cases r2
    · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w wy1
        (BeamcProofs.RouteB.Checker.Walk.iter_running hi) (BeamcProofs.RouteB.Checker.Walk.iter_running hi1)
      have e := BeamcProofs.CertCheck.RetWord.iter_det hi hi1
      simp only [Prod.mk.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rw [hte] at ht1
      simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at ht1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ht1
      rfl
  rw [hz] at p2
  have nn_tot : NoNewVal (wArena y.1) (wArena ar2) := by
    obtain ⟨y1, q1, l1, t1, r1, p1, -⟩ := all i (by omega)
    obtain ⟨x0', ps0', bar_cont', smf_allow', h0', w1, w2⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht t1
    obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0' i _ _ _ _ w1 w2
      (BeamcProofs.RouteB.Checker.Walk.iter_running hi) r1
    exact (nn.right (BeamcProofs.CertCheck.Coh.wArena_prefix p1).length_le).left
      (BeamcProofs.CertCheck.Coh.wArena_prefix p2) |>.left (List.prefix_refl _)
  exact nn_tot.split (BeamcProofs.CertCheck.Coh.wArena_prefix g1.1) (BeamcProofs.CertCheck.Coh.wArena_prefix g2.1)

/-! ## A branch's condition -/

/-- `step_tree_ok` checks a branch's condition. -/
theorem step_tree_cond {ar : Arena} {st : opt_verify.seg.SymStep} (h : opt_verify.seg.step_tree_ok ar st = ok true)
    {cond th el : Std.U32} (hk : st.kind = .Branch cond th el) : opt_verify.seg.mach_tree_ok ar cond = ok true := by
  unfold opt_verify.seg.step_tree_ok at h
  obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hn : ok2 = true
  · rw [if_pos hn, hk] at h
    exact h
  · rw [if_neg hn] at h
    exact absurd (Result.ok_injective h) hn

/-- **`BranchPrem.cnd`**: in a segment `check_segment` accepts over `arC`, every branch's condition is a machine tree
and not the flags leaf, in every arena that grew from `arC`. -/
theorem cnd_of_check {arC ar : Arena} {s : opt_verify.seg.Segment} (wf : Arena.WF (wArena arC))
    (chk : opt_verify.seg.check_segment arC s = ok true) (pre : arC.nodes.val <+: ar.nodes.val) {j : Nat}
    {stp : opt_verify.seg.SymStep} (hs : s.steps.val[j]? = some stp) {cond th el : Std.U32}
    (hk : stp.kind = .Branch cond th el) (hne : cond ≠ opt_verify.seg.NONE) :
    MachTree (wArena ar) cond.val ∧ isFlagsLeaf ((wArena ar)[cond.val]?) = false := by
  obtain ⟨mt, nf⟩ := BeamcProofs.CertCheck.SegCheckSound.machTree_of_ok wf hne
    (step_tree_cond (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps chk j stp hs).2 hk)
  have p := BeamcProofs.CertCheck.Coh.wArena_prefix pre
  refine ⟨mt.mono p, ?_⟩
  have hl : cond.val < (wArena arC).length := by
    cases mt with
    | mk hw => exact (List.getElem?_eq_some_iff.mp hw).1
  obtain ⟨t, e⟩ := p
  rw [← e, List.getElem?_append_left hl]
  exact nf

end BeamcProofs.CertCheck.NoNewValue
