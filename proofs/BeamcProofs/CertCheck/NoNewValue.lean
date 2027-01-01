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
  have hgood_ev : ∀ c, ev = certcheck_mach.Ev.Bad c → c = opt_verify.VALID := by
    cases e2 with
    | none => exact fun c hc => good_of_event hte rfl c hc
    | some _ =>
      obtain ⟨_, hev, -⟩ := tgt_event_some hte
      intro _ hc; rw [hev] at hc; cases hc
  have hg : ar.nodes.val <+: ar1.nodes.val := by
    have hgood : ∀ k < m, (xs (k + 1)).2.2.2.2 = false → ∀ c, (xs (k + 1)).2.2.2.1 = certcheck_mach.Ev.Bad c →
        c = opt_verify.VALID := by
      intro k hkm hrf c hc
      by_cases hlt : k + 1 < m
      · have hrt := BeamcProofs.RouteB.Checker.Walk.iter_running (hs (k + 1) hlt)
        rw [hrt] at hrf; cases hrf
      · have heq : k + 1 = m := by omega
        rw [heq, hxs] at hc
        exact hgood_ev c hc
    have hchain : ∀ j ≤ m, (xs 0).1.nodes.val <+: (xs j).1.nodes.val := by
      intro j hj
      induction j with
      | zero => exact List.prefix_refl _
      | succ k ih =>
        have hkm : k < m := by omega
        have gp : (xs k).1.nodes.val <+: (xs (k + 1)).1.nodes.val := by
          have hk := hs k hkm
          have hg' := hgood k hkm
          rcases hxk : xs k with ⟨arY, stY, curY, evY, runY⟩
          rcases hxk1 : xs (k + 1) with ⟨arZ, stZ, curZ, evZ, runZ⟩
          rw [hxk, hxk1] at hk
          rw [hxk1] at hg'
          have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hk
          simp only at hr; subst hr
          unfold BeamcProofs.RouteB.Checker.Walk.Iter at hk
          rcases hstp : s.steps.val[curY.step.val]? with _ | stp
          · obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hk hstp
            exact List.prefix_refl _
          · exact (BeamcProofs.CertCheck.Walk.iter_grows_v R s ch stp hk hstp hg'
              (fun roots kept room en arF stF hg =>
                BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows.1 _ _ _ _ roots kept room en hg)).1
        exact (ih (by omega)).trans gp
    have h := hchain m (le_refl m)
    rw [h0, hxs] at h
    exact h
  cases e2 with
  | none => exact hg.trans (tgt_event_grow (barGrows BeamcProofs.RouteB.Checker.CutStepGlue.gcGrows) hte).1
  | some _ =>
    obtain ⟨_, _, _, rfl, -⟩ := tgt_event_some hte
    exact hg

/-- **An accepted path's target walk interns no value node.** -/
theorem path_loop1_noNew (R : Reads)
    {fi : BeamcCore.Opt.ssa.FuncId} {ma fa : Std.U32} {arity : Std.U16}
    {cc : BeamcCore.Opt.ssa.CallConv}
    {pt rt vts : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {blks : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {seg : opt_verify.seg.Segment}
    {ar : Arena} {w : Std.U64} {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P}
    {smf : certcheck_mach.path_check.SmfCur}
    {cur : certcheck_mach.Cursor} {ar' : Arena} {w' : Std.U64} {pc' : BeamcCore.Opt.opt_verify.cut.PathCert}
    {st' : certcheck_mach.MState} {ps' : certcheck_mach.path_check.P} {cur' : certcheck_mach.Cursor}
    {tend : Option opt_verify.seg.SegEnd}
    (h : certcheck_mach.path_check.path_loop1 ar fi ma fa arity cc pt rt blks vts w pc px seg st opt_verify.VALID ps smf cur none true =
      ok (ar', w', pc', st', opt_verify.VALID, ps', cur', tend)) :
    ar.nodes.val <+: ar'.nodes.val ∧ NoNewVal (wArena ar) (wArena ar') := by
  unfold certcheck_mach.path_check.path_loop1 at h
  refine loop_success _
    (fun x => x.2.2.2.1 = opt_verify.VALID → ar.nodes.val <+: x.1.nodes.val ∧ NoNewVal (wArena ar) (wArena x.1))
    (fun y => y.2.2.2.2.1 = opt_verify.VALID → ar.nodes.val <+: y.1.nodes.val ∧
      NoNewVal (wArena ar) (wArena y.1))
    ?_ ?_ _ _ (fun _ => ⟨List.prefix_refl _, noNewVal_refl _⟩) h rfl
  · rintro ⟨ar1, w1, st1, c1, ps1, smf1, cur1, e1, r1⟩ x' hI hstep
    obtain ⟨hr, hc, ev, ar2, st2, cur2, c2, e2, ar3, st3, ps2, cur3, w2, isb, code1, st4, smf2, w3,
      hne, -, hte, -, hsc, -, rfl⟩ := loop2_cont hstep
    intro hc2
    simp only at hc2
    rw [hc2] at hsc
    have hc2' := step_code_valid hsc
    subst hr hc hc2'
    obtain ⟨p, nn⟩ := hI rfl
    have g := round_grow R hne hte
    exact ⟨p.trans g, NoNewVal.trans nn (noNewVal_of_code hsc) (BeamcProofs.CertCheck.Coh.wArena_prefix g)⟩
  · rintro ⟨ar1, w1, st1, c1, ps1, smf1, cur1, e1, r1⟩ y hI hdone hcy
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
        peel_bind hdone as ⟨st4, smf2, w3⟩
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
    sp, ar4s, st2s, ps0, tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, trs, al,
    hsr, hal, hsm, hsp, hasp, ⟨smf, hsmf, hloop⟩, -, -, -, hbf, hpr, htr, -⟩ :=
    path_valid_start h
  obtain ⟨hpc', hs', r⟩ := ht
  obtain ⟨n, stp, e, qE, -, hw⟩ := path_loop1_walk hloop
  have c0 : CurRun X.segs.val[ci.val]
      (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa using r
  have hlen := walk_length hw rfl c0
  refine ⟨ar4s, ar5, (path_loop1_noNew R hloop).2, fun i hi => ?_⟩
  obtain ⟨y, psi, qi, w1', hr, g⟩ := walk_at hw (fun _ k hk => by cases hk) i (by omega)
  exact ⟨y, psi, lits, ⟨hpc, hpx, hseg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf, qi, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf,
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
  have hpx : pi.val < X.cert.paths.val.length := by obtain ⟨_, hpx, _⟩ := hy; exact hpx
  obtain ⟨a, b, nn, all⟩ := tgtAt_span R hA ct
  obtain ⟨y1, q1, l1, t1, r1, p1, -⟩ := all i hi
  obtain ⟨z1, q2, l2, t2, r2, -, p2⟩ := all j hj
  obtain ⟨x0, ps0, q0, qy, qy1, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hsg hy t1
  obtain ⟨rfl, -, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w w' ry r1
  obtain ⟨x0', ps0', q0', qz, qz1, h0', v, v'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hsg hz t2
  obtain ⟨rfl, -, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0' j _ _ _ _ _ _ v v' rz r2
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
  have hpx : pi.val < X.cert.paths.val.length := by obtain ⟨_, hpx, _⟩ := ht; exact hpx
  obtain ⟨a, b, nn, all⟩ := tgtAt_span R hA ct
  obtain ⟨y1, q1, l1, t1, r1, p1, -⟩ := all i (by omega)
  obtain ⟨y2, q2, l2, t2, r2, -, p2⟩ := all (i + 1) hlt
  obtain ⟨x0, ps0, q0, qy, qy1, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hsg ht t1
  obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ _ _ w w' (BeamcProofs.RouteB.Checker.Walk.iter_running hi) r1
  obtain ⟨x0', ps0', q0', qz, qz1, h0', v, v'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hsg t1 t2
  have nn' := (nn.right (BeamcProofs.CertCheck.Coh.wArena_prefix p1).length_le).left
    (BeamcProofs.CertCheck.Coh.wArena_prefix p2)
  cases v' with
  | iter hz hi' =>
    obtain ⟨rfl, -, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0' i _ _ _ _ _ _ v hz r1 (BeamcProofs.RouteB.Checker.Walk.iter_running hi')
    have := BeamcProofs.CertCheck.RetWord.iter_det hi hi'
    rw [this] at r2; cases r2
  | event hz hte_ _ =>
    cases hz with
    | iter hz' hi' =>
      obtain ⟨hz_eq, hps_eq, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0' i _ _ _ _ _ _ v hz' r1 (BeamcProofs.RouteB.Checker.Walk.iter_running hi')
      subst hz_eq
      subst hps_eq
      have ed := BeamcProofs.CertCheck.RetWord.iter_det hi hi'
      simp only [Prod.mk.injEq] at ed
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := ed
      rw [hte] at hte_
      simp only [Result.ok.injEq, Prod.mk.injEq] at hte_
      obtain ⟨-, rfl, rfl, -, -⟩ := hte_
      exact nn'.split (BeamcProofs.CertCheck.Coh.wArena_prefix g1.1) (BeamcProofs.CertCheck.Coh.wArena_prefix g2.1)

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
