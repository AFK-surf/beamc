import BeamcProofs.CertCheck.GcClose
import BeamcProofs.CertCheck.SegprodSound

/-!
# A path that claims the other outcome is never followed to its end (U1, SRC-OFF; P2)

After a call whose source row has an exception edge, two accepted paths fit the machine so far: one through the row's
exception edge and one past the row. The machine took one of them. The other has lost its source (`CutInv.SrcOff`), and
its record has a literal of the epoch the call opened still to come that is false of the returned word.

* `stop_lits`: where the walk stops at a barrier, a collection or the path's end, the record takes no more literals of
  the epoch; so there the path has its source (`srcPart_of_stop`).
* `branch_lits`: at a branch the record takes the arm's literal, of the epoch. If the arm is the machine's, the literal
  is true, so it is not the one the path still needs (`srcPart_of_branch`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.PendPin (Rets)
open BeamcProofs.CertCheck.Rebuild (w_plain)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (Log)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **No literal of the epoch comes after a barrier, a `Gc` event or the end**: what the finished record adds to `psT`
is of later epochs. -/
theorem stop_lits (R : Reads) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (hev : (∃ stp e, ev = .End stp e) ∨ (∃ k, ev = .Gc k) ∨ ∃ a b d e, ev = .Barrier a b d e)
    {l : List LitAt} (hl : psS0.lit_at.val = psT.lit_at.val ++ l) : ∀ x ∈ l, x.2.2.2.val ≠ y.2.1.epoch.val := by
  have hy : y.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨_, _, arE, stE, curE, stp, e, psE, ⟨bar_cont, run⟩, hlog, -, rk, -⟩ := tgt_rest R ht hy hs
  have rest := rtg_rest (Relation.ReflTransGen.single (.iter hi)) run end_stuck
  have good : Good (ar, st, cur, ev, false) := .inr fun k hk => by
    simp only at hk
    rcases hev with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases hk
  have evz := iter_evEp R hi good (e := y.2.1.epoch.val) (.inr ⟨.inl hy, rfl⟩)
  simp only [Prod.mk.injEq] at hlog
  have el : psE.lit_at.val = psT.lit_at.val ++ l := by rw [← hlog.2.2.1]; exact hl
  rcases Relation.ReflTransGen.cases_head rest with e1 | ⟨d, h', r'⟩
  · simp only [Prod.mk.injEq] at e1
    rw [← e1.2] at el
    have hn : l = [] := by simpa using el
    intro x hx
    rw [hn] at hx
    cases hx
  cases h' with
  | iter h => have := BeamcProofs.RouteB.Checker.Walk.iter_running h; cases this
  | @event _ _ _ _ _ ar2 st2 st3 ps1 cur2 hte hp =>
    have hst3_ep : st3.epoch = st2.epoch := by
      have hof := (BeamcProofs.CertCheck.SrcMustFacts.postEv_pbf hp).frame
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hof
      rw [hof]
    have hrec := tgt_event_rec R hte
    obtain ⟨e1, -, ev1, rk1, -⟩ := event_rec (ar2 := ar2) (cur2 := cur2) hrec evz rk
    have he1 := ev1.of_run rfl
    simp only at he1
    have key : psT.lit_at = ps1.lit_at ∧ y.2.1.epoch.val < e1 := by
      rcases hev with ⟨_, _, rfl⟩ | ⟨k, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · exact (end_stuck (choices := alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) _ (.event hte hp)).elim
      · have hst : st.epoch.val = y.2.1.epoch.val + 1 := by
          rcases evz with ⟨-, h⟩ | ⟨h | h, -⟩
          · exact h
          · cases h
          · exact absurd rfl (h k)
        cases hrec with
        | same ng _ _ _ => exact absurd rfl (ng _)
        | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
        | gc _ _ _ _ h2 _ _ h5 _ _ _ => exact ⟨h5.symm, by rw [← he1, h2, hst]; omega⟩
      · have hst : st.epoch.val = y.2.1.epoch.val := by
          rcases evz with ⟨⟨-, _, h⟩, -⟩ | ⟨-, h⟩
          · cases h
          · exact h
        cases hrec with
        | same _ nb _ _ => exact absurd rfl (nb _ _ _ _)
        | lit _ _ _ _ nb _ _ _ _ _ _ => exact absurd rfl (nb _ _ _ _)
        | barrier _ _ _ _ h1 _ _ h4 _ _ _ _ => exact ⟨h4.symm, by rw [← he1, h1, hst]; omega⟩
    obtain ⟨_, -, -, -, ⟨A, hA, lA⟩, -⟩ := run_rec R r' (.inr (fun k hk => by cases hk))
      (.inr ⟨.inl rfl, by dsimp; rw [hst3_ep]; exact ev1.of_run rfl⟩) rk1
    simp only at hA
    have hlA : l = A := by
      rw [hA, ← key.1] at el
      exact (List.append_cancel_left el).symm
    intro x hx hh
    rw [hlA] at hx
    have := lA x hx
    omega

/-- **The first literal still to come is the branch's**, at a branch. -/
theorem branch_lits (R : Reads) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {step cc : Std.U32} {taken : Bool}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Branch step cc taken, false))
    {l : List LitAt} (hl : psS0.lit_at.val = psT.lit_at.val ++ l) :
    ∃ e l', l = (step, cc, taken, e) :: l' ∧ e.val = y.2.1.epoch.val := by
  have hy : y.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨_, _, arE, stE, curE, stp, e, psE, ⟨bar_cont, run⟩, hlog, -, rk, -⟩ := tgt_rest R ht hy hs
  have rest := rtg_rest (Relation.ReflTransGen.single (.iter hi)) run end_stuck
  have evz := iter_evEp R hi (.inr fun k hk => by cases hk) (e := y.2.1.epoch.val) (.inr ⟨.inl hy, rfl⟩)
  have hst : st.epoch.val = y.2.1.epoch.val := by
    rcases evz with ⟨⟨-, _, h⟩, -⟩ | ⟨-, h⟩
    · cases h
    · exact h
  simp only [Prod.mk.injEq] at hlog
  have el : psE.lit_at.val = psT.lit_at.val ++ l := by rw [← hlog.2.2.1]; exact hl
  rcases Relation.ReflTransGen.cases_head rest with e1 | ⟨d, h', r'⟩
  · simp at e1
  cases h' with
  | iter h => have := BeamcProofs.RouteB.Checker.Walk.iter_running h; cases this
  | @event _ _ _ _ _ ar2 st2 st3 ps1 cur2 hte hp =>
    have hst3_ep : st3.epoch = st2.epoch := by
      have hof := (BeamcProofs.CertCheck.SrcMustFacts.postEv_pbf hp).frame
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hof
      rw [hof]
    obtain ⟨e1, -, ev1, rk1, -⟩ := event_rec (ar2 := ar2) (cur2 := cur2) (tgt_event_rec R hte) evz rk
    obtain ⟨_, -, -, -, ⟨A, hA, -⟩, -⟩ := run_rec R r' (.inr (fun k hk => by cases hk))
      (.inr ⟨.inl rfl, by dsimp; rw [hst3_ep]; exact ev1.of_run rfl⟩) rk1
    simp only at hA
    have hp : ps1.lit_at.val = psT.lit_at.val ++ [(step, cc, taken, st.epoch)] := by
      unfold certcheck_mach.path_check.tgt_event at hte
      obtain ⟨_, -, hte⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hte
      obtain ⟨v, hv, hte⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hte
      have e := Result.ok_injective hte
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨-, -, rfl, -⟩ := e
      exact push_val hv
    rw [hA, hp, List.append_assoc] at el
    exact ⟨st.epoch, A, (List.append_cancel_left el).symm, hst⟩

/-- **A path has its source where the walk stops** at a barrier, a collection or its end. -/
theorem srcPart_of_stop (R : Reads) {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {rv : Std.U32 → FullVal → Prop}
    {npin : Nat → Option (BitVec 64)} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (hev : (∃ stp e, ev = .End stp e) ∨ (∃ k, ev = .Gc k) ∨ ∃ a b d e, ev = .Barrier a b d e)
    (h : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv ∨ SrcOff X pi ci ar0 w0 psT y.2.1.epoch.val npin) :
    SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv := by
  rcases h with h | h
  · exact h
  intro arS0 psS0 wS0 hs
  obtain ⟨A, B, stp, cc, r, nv, e, i, tk, w, _, hl, -, he, -⟩ := h arS0 psS0 wS0 hs
  exact (stop_lits R ht hs hpc hsg hi hev hl _ (List.mem_append_right _ List.mem_cons_self) he).elim

/-- **A path has no `SrcOff` at a barrier, a `Gc` event or the end** (same proof as `srcPart_of_stop`). -/
theorem not_srcOff_of_stop (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {npin : Nat → Option (BitVec 64)}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (hev : (∃ stp e, ev = .End stp e) ∨ (∃ k, ev = .Gc k) ∨ ∃ a b d e, ev = .Barrier a b d e)
    (hss : ∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    ¬ SrcOff X pi ci ar0 w0 psT y.2.1.epoch.val npin := by
  intro h
  obtain ⟨arS0, psS0, wS0, hs⟩ := hss
  obtain ⟨A, B, stp, cc, r, nv, e, i, tk, w, _, hl, -, he, -⟩ := h arS0 psS0 wS0 hs
  exact (stop_lits R ht hs hpc hsg hi hev hl _ (List.mem_append_right _ List.mem_cons_self) he).elim

/-- **A path has no `SrcOff` at a branch the machine takes its way** (same proof as `srcPart_of_branch`). -/
theorem not_srcOff_of_branch (R : Reads) (gcG : GcGrows) {X : CutCtx World}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {npin : Nat → Option (BitVec 64)}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {step cc : Std.U32} {taken : Bool} (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Branch step cc taken, false))
    (fa : Facts ar) (hlt : cc.val < ar.nodes.val.length)
    (tr : ∃ E ρ, PathVal (wArena ar) E ρ ∧ LitTrue ρ cc.val taken ∧
      BeamcProofs.CertCheck.Walk.Pinned npin ar.nodes.val.length ρ)
    (hss : ∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    ¬ SrcOff X pi ci ar0 w0 psT y.2.1.epoch.val npin := by
  intro h
  obtain ⟨arS0, psS0, wS0, hs⟩ := hss
  obtain ⟨A, B, stp, c1, r, nv, e, i1, tk, w, arF, hl, hA, he, preF, hc, hi1, hnv, hpin, hne⟩ := h arS0 psS0 wS0 hs
  obtain ⟨e', l', heq, he'⟩ := branch_lits R ht hs hpc hsg hi hl
  have hd : (stp, c1, tk, e) = (step, cc, taken, e') := by
    cases A with
    | nil => exact (List.cons.inj heq).1
    | cons a A =>
      have := (List.cons.inj heq).1
      exact absurd (by rw [this]; exact he') (hA a List.mem_cons_self)
  simp only [Prod.mk.injEq] at hd
  obtain ⟨-, rfl, rfl, -⟩ := hd
  have pre : ar.nodes.val <+: arF.nodes.val := by
    refine List.IsPrefix.trans ?_ preF
    obtain ⟨_, _, arE, stE, curE, stp', e2, psE, ⟨bar_cont, run⟩, -, preE, -, -⟩ :=
      tgt_rest R ht (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hs
    exact (rtg_grow R gcG (rtg_rest (Relation.ReflTransGen.single (.iter hi)) run end_stuck)
      (.inr fun k hk => by cases hk)).trans preE
  have back : ∀ {x : Nat} {n}, x < ar.nodes.val.length → arF.nodes.val[x]? = some n →
      ar.nodes.val[x]? = some n := by
    intro x n hx hn
    rw [← hn, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hx),
      ← List.getElem?_eq_getElem hx]
  have hcw := w_plain (back hlt hc) (by simp [decodeLeaf])
  simp only [ofExtracted] at hcw
  have hk := fa.1 _ _ hcw
  simp only at hk
  have hnw := w_plain (back (hk.2.trans hlt) hnv) (by simp [decodeLeaf])
  simp only [ofExtracted] at hnw
  obtain ⟨E, ρ, pv, lt, pn⟩ := tr
  have h1 := pv.setCC _ _ _ _ _ _ hcw (BeamcProofs.CertCheck.SegprodSound.cond_code_ok hi1).1 rfl
  have h2 : ρ nv.val = BeamcProofs.Sim.MachEv.theNonValue := by
    refine (pv.imm _ _ hnw).trans ?_
    first | rfl | (unfold abi.TERM_THE_NON_VALUE; rfl) | (simp only [abi.TERM_THE_NON_VALUE]; decide)
  have h3 : ρ r.val = w := (pn _ _ hpin).2
  unfold LitTrue at lt
  have bw : ∀ a b : Bool, BeamcProofs.Sim.boolWord a = BeamcProofs.Sim.boolWord b → a = b := by decide
  refine hne (bw _ _ (lt.symm.trans (h1.trans ?_)))
  show BeamcProofs.Sim.boolWord (decide (ρ r.val = ρ nv.val)) = _
  rw [h2, h3]

/-- **A path has its source at a branch the machine takes its way**: `tr`, a valuation of the walk's arena at which the
branch's literal is true and the pins hold. -/
theorem srcPart_of_branch (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {rv : Std.U32 → FullVal → Prop}
    {npin : Nat → Option (BitVec 64)} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {step cc : Std.U32} {taken : Bool} (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Branch step cc taken, false))
    (fa : Facts ar) (hlt : cc.val < ar.nodes.val.length)
    (tr : ∃ E ρ, PathVal (wArena ar) E ρ ∧ LitTrue ρ cc.val taken ∧
      BeamcProofs.CertCheck.Walk.Pinned npin ar.nodes.val.length ρ)
    (h : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv ∨ SrcOff X pi ci ar0 w0 psT y.2.1.epoch.val npin) :
    SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv := by
  rcases h with h | h
  · exact h
  intro arS0 psS0 wS0 hs
  exfalso
  obtain ⟨A, B, stp, c1, r, nv, e, i1, tk, w, arF, hl, hA, he, preF, hc, hi1, hnv, hpin, hne⟩ := h arS0 psS0 wS0 hs
  -- the literal the path still needs is the branch's
  obtain ⟨e', l', heq, he'⟩ := branch_lits R ht hs hpc hsg hi hl
  have hd : (stp, c1, tk, e) = (step, cc, taken, e') := by
    cases A with
    | nil => exact (List.cons.inj heq).1
    | cons a A =>
      have := (List.cons.inj heq).1
      exact absurd (by rw [this]; exact he') (hA a List.mem_cons_self)
  simp only [Prod.mk.injEq] at hd
  obtain ⟨-, rfl, rfl, -⟩ := hd
  -- the walk's arena has its nodes
  have pre : ar.nodes.val <+: arF.nodes.val := by
    refine List.IsPrefix.trans ?_ preF
    obtain ⟨_, _, arE, stE, curE, stp', e2, psE, ⟨bar_cont, run⟩, -, preE, -, -⟩ :=
      tgt_rest R ht (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hs
    exact (rtg_grow R gcG (rtg_rest (Relation.ReflTransGen.single (.iter hi)) run end_stuck)
      (.inr fun k hk => by cases hk)).trans preE
  have back : ∀ {x : Nat} {n}, x < ar.nodes.val.length → arF.nodes.val[x]? = some n →
      ar.nodes.val[x]? = some n := by
    intro x n hx hn
    rw [← hn, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hx),
      ← List.getElem?_eq_getElem hx]
  have hcw := w_plain (back hlt hc) (by simp [decodeLeaf])
  simp only [ofExtracted] at hcw
  have hk := fa.1 _ _ hcw
  simp only at hk
  have hnw := w_plain (back (hk.2.trans hlt) hnv) (by simp [decodeLeaf])
  simp only [ofExtracted] at hnw
  -- the literal says whether the pinned word is the non-value
  obtain ⟨E, ρ, pv, lt, pn⟩ := tr
  have h1 := pv.setCC _ _ _ _ _ _ hcw (BeamcProofs.CertCheck.SegprodSound.cond_code_ok hi1).1 rfl
  have h2 : ρ nv.val = BeamcProofs.Sim.MachEv.theNonValue := by
    refine (pv.imm _ _ hnw).trans ?_
    first | rfl | (unfold abi.TERM_THE_NON_VALUE; rfl) | (simp only [abi.TERM_THE_NON_VALUE]; decide)
  have h3 : ρ r.val = w := (pn _ _ hpin).2
  unfold LitTrue at lt
  have bw : ∀ a b : Bool, BeamcProofs.Sim.boolWord a = BeamcProofs.Sim.boolWord b → a = b := by decide
  refine hne (bw _ _ (lt.symm.trans (h1.trans ?_)))
  show BeamcProofs.Sim.boolWord (decide (ρ r.val = ρ nv.val)) = _
  rw [h2, h3]

end BeamcProofs.CertCheck.CutWalk
