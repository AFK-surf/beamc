import BeamcProofs.CertCheck.RaisedOff
import BeamcProofs.CertCheck.RaisedRow
import BeamcProofs.CertCheck.BarTerms
import BeamcProofs.CertCheck.RetWord
import BeamcProofs.CertCheck.SrcRaised
import BeamcProofs.CertCheck.SrcSteps

/-!
# The pairing entry of a call that raised (U1; P2)

`barrier_terms` gives a barrier's new result no term fact where the path's own row raised: `paired_results` has an entry
for it, with no value. That the entry is there is a count: `src_row_at` finds, at the walk's counter, the walk's own row
(`src_row_at_row`), and a pair whose src step names a builtin's call has an entry (`paired_results_entry`).

* `bif_entry`: at a barrier an accepted path pairs with a `CallBif`, the record has an entry; `raised_entry` is the case
  of a row that raised.
* `barrier_bar`: an accepted `Barrier` event's parts, with the record it pushes.
* `terms_named`: where the record has an entry, or the results are the paired values, no `Fresh` node is a term fact. So
  nothing is claimed of the word such a call returns, `THE_NON_VALUE`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.EventBarrier (BarParts)
open BeamcProofs.CertCheck.RegRoles (add1 sub32)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.SsaSym.Ext (cast_usize_val TakenExc)

variable {World : Type}

/-! ## The row a src step names -/

section row
variable {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}

/-- Every block before the counted one is there, with its arm and its taken failure row. -/
theorem Cnt.before {bj s' : Nat} (h : Cnt f pc bj s') :
    ∀ bi < bj, ∃ i sb arm fr, pc.f_blocks.val[bi]? = some i ∧ f.blocks.val[i.val]? = some sb ∧
      pc.f_arms.val[bi]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr := by
  induction h with
  | zero => intro bi hb; omega
  | @next bj t i arm fr sb c h1 h2 h3 h4 ih =>
    intro bi hb
    rcases Nat.lt_or_ge bi bj with lt | ge
    · exact ih bi lt
    · obtain rfl : bi = bj := by omega
      exact ⟨i, sb, arm, fr, h1, h2, h3, h4⟩

/-- The row a step names. -/
def NamesRow (b k : Nat) (o : Option (Std.Usize × Std.Usize × Bool)) : Prop :=
  ∃ b' k' l, o = some (b', k', l) ∧ b'.val = b ∧ k'.val = k

/-- The row a step names, with its `left` flag (`k = fr0`). -/
def NamesRowL (b k : Nat) (fr0 : Std.U32) (o : Option (Std.Usize × Std.Usize × Bool)) : Prop :=
  ∃ b' k' l, o = some (b', k', l) ∧ b'.val = b ∧ k'.val = k ∧ (l = true ↔ k = fr0.val)

set_option maxHeartbeats 2000000 in
/-- **`src_row_at` at a row the path runs names that row, and its `left` flag says whether `k = fr0`.** -/
theorem src_row_at_row_left {ss : Std.U32} {BI S k : Nat} (cS : Cnt f pc BI S) {i arm fr0 : Std.U32}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (h1 : pc.f_blocks.val[BI]? = some i) (h2 : f.blocks.val[i.val]? = some sb)
    (h3 : pc.f_arms.val[BI]? = some arm) (h4 : opt_verify.cut.failure_row sb arm = ok fr0)
    (hss : ss.val = S + k) (hk : k < sb.instrs.val.length) (runs : fr0 ≠ ssa_sym.sym.NONE → k ≤ fr0.val)
    {o : Option (Std.Usize × Std.Usize × Bool)} (h : certcheck_mach.path_check.src_row_at f pc ss = ok o) :
    NamesRowL i.val k fr0 o := by
  have all : ∀ bi ≤ BI, ∃ i sb arm fr, pc.f_blocks.val[bi]? = some i ∧ f.blocks.val[i.val]? = some sb ∧
      pc.f_arms.val[bi]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr := by
    intro bi hb
    rcases Nat.lt_or_ge bi BI with lt | ge
    · exact cS.before bi lt
    · obtain rfl : bi = BI := by omega
      exact ⟨i, sb, arm, fr0, h1, h2, h3, h4⟩
  have bss : ss.val < 4294967296 := by scalar_tac
  unfold certcheck_mach.path_check.src_row_at at h
  peel_bind h as ⟨out, bad⟩ with hl
  have post : bad = false ∧ NamesRowL i.val k fr0 out := by
    unfold certcheck_mach.path_check.src_row_at_loop at hl
    refine loop_success _
      (fun x => x.2.2.1 = false ∧ ((x.2.1 = none ∧ x.2.2.2.val ≤ BI ∧ Cnt f pc x.2.2.2.val x.1.val) ∨
        NamesRowL i.val k fr0 x.2.1))
      (fun y => y.2 = false ∧ NamesRowL i.val k fr0 y.1) ?_ ?_ _ _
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
        rcases inv with inv | ⟨_, _, _, rfl, -⟩
        · exact inv
        · simp [core.option.Option.is_none] at hou
      obtain ⟨i0, sb0, arm0, fr, q1, q2, q3, q4⟩ := all bi.val hle
      peel_bind step as i1 with hi1
      obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
      obtain rfl : i1 = i0 := by
        rw [List.getElem?_eq_getElem l1, ← e1] at q1
        exact Option.some.inj q1
      peel_bind step as b1 with hb1
      have hb1v := cast_usize_val hb1
      peel_bind step as ⟨s1, o1, d1⟩ with hm
      peel_bind step as bi1 with hbi1
      have hbi1v := add1 hbi1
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
      -- the rows the block runs
      have hnv : (fr = ssa_sym.sym.NONE ∧ n.val = sb1.instrs.val.length ∧
            width sb1 fr = sb1.instrs.val.length + 1) ∨
          (fr ≠ ssa_sym.sym.NONE ∧ n.val = fr.val + 1 ∧ width sb1 fr = fr.val + 1) := by
        rw [ite_eq_iff] at hn
        rcases hn with ⟨c, hn⟩ | ⟨c, hn⟩
        · have c' : fr ≠ ssa_sym.sym.NONE := by simpa using c
          peel_bind hn as j with hj
          exact .inr ⟨c', by rw [add1 hn, cast_usize_val hj], if_neg c'⟩
        · have c' : fr = ssa_sym.sym.NONE := Classical.byContradiction fun g => c (by simpa using g)
          exact .inl ⟨c', congrArg UScalar.val (Result.ok_injective hn).symm, if_pos c'⟩
      have bst : st.val < 4294967296 := by scalar_tac
      by_cases hlt : bi.val < BI
      · -- a block before it: the step names none of its rows
        left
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
              have a := cast_usize_val hj1
              have b := sub32 hj
              have c2' : j1.val < n.val := c2
              have c1' : st.val ≤ ss.val := c1
              rcases hnv with ⟨-, a1, b1⟩ | ⟨-, a1, b1⟩ <;> omega
            · exact (Result.ok_injective ho).symm
          · exact (Result.ok_injective ho).symm
        have s2 : st2.val = min 4294967295 (st.val + i5.val) := by
          rw [← Result.ok_injective hst2]; exact sat_val _ _
        have s3 : (fr = ssa_sym.sym.NONE ∧ st3.val = min 4294967295 (st2.val + 1)) ∨
            (fr ≠ ssa_sym.sym.NONE ∧ st3.val = st2.val) := by
          rw [ite_eq_iff] at hst3
          rcases hst3 with ⟨c, h⟩ | ⟨c, h⟩
          · exact .inr ⟨by simpa using c, congrArg UScalar.val (Result.ok_injective h).symm⟩
          · refine .inl ⟨Classical.byContradiction fun g => c (by simpa using g), ?_⟩
            have one : (1#u32 : Std.U32).val = 1 := by first | rfl | simp
            have := sat_val st2 1#u32
            rw [one] at this
            rw [← Result.ok_injective h]; exact this
        have n32 : n.val < 4294967296 := by
          rcases hnv with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> omega
        have i5v := usize_u32 hi5 n32
        have e3 : st3.val = st.val + width sb1 fr := by
          rcases hnv with ⟨g, a, b⟩ | ⟨g, a, b⟩ <;> rcases s3 with ⟨g', s3⟩ | ⟨g', s3⟩
          · omega
          · exact absurd g g'
          · exact absurd g' g
          · omega
        refine ⟨ho', by omega, ?_⟩
        rw [hbi1v, e3]
        exact c'
      · -- its own block
        right
        obtain rfl : BI = bi.val := by omega
        have es := cS.det c
        obtain rfl := Option.some.inj (h1.symm.trans q1)
        obtain rfl := Option.some.inj (h2.symm.trans q2)
        obtain rfl := Option.some.inj (h3.symm.trans q3)
        obtain rfl := Result.ok_injective (h4.symm.trans q4)
        have kn : k < n.val := by
          rcases hnv with ⟨-, a, -⟩ | ⟨g, a, -⟩
          · omega
          · have := runs g
            omega
        rw [ite_eq_iff] at ho
        rcases ho with ⟨-, ho⟩ | ⟨c1, -⟩
        swap
        · exact (c1 (show st.val ≤ ss.val by omega)).elim
        peel_bind ho as j with hj
        have b := sub32 hj
        peel_bind ho as j1 with hj1
        have a := cast_usize_val hj1
        rw [ite_eq_iff] at ho
        rcases ho with ⟨-, ho⟩ | ⟨c2, -⟩
        swap
        · exact (c2 (show j1.val < n.val by omega)).elim
        peel_bind ho as k1 with hk1
        have a1 := cast_usize_val hk1
        peel_bind ho as i7 with hi7
        have a7 := usize_u32 hi7 (by omega)
        refine ⟨b1, k1, (decide (i7 = fr0)), (Result.ok_injective ho).symm, hb1v, by omega, ?_⟩
        simp only [decide_eq_true_eq]
        exact ⟨fun heq => by rw [heq] at a7; omega, fun heq => UScalar.eq_of_val_eq (by omega)⟩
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
            peel_bind step as b2
            peel_bind step as ⟨s1, o2, d2⟩
            peel_bind step as bi1
            simp at step
        · have e := ControlFlow.done.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at e
          rw [← e.1, ← e.2]
          refine ⟨rfl, inv.resolve_left fun h => g ?_⟩
          rw [h.1]
          simp [core.option.Option.is_none]
      · have e := ControlFlow.done.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at e
        rw [← e.1, ← e.2]
        refine ⟨rfl, inv.resolve_left fun h => g ?_⟩
        obtain ⟨_, _, _, _, q1, -⟩ := all bi.val h.2.1
        exact (List.getElem?_eq_some_iff.mp q1).1
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hb, -⟩ | ⟨-, h⟩
  · rw [post.1] at hb; cases hb
  · rw [← Result.ok_injective h]; exact post.2

/-- **`src_row_at` at a row the path runs names that row.** -/
theorem src_row_at_row {ss : Std.U32} {BI S k : Nat} (cS : Cnt f pc BI S) {i arm fr0 : Std.U32}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (h1 : pc.f_blocks.val[BI]? = some i) (h2 : f.blocks.val[i.val]? = some sb)
    (h3 : pc.f_arms.val[BI]? = some arm) (h4 : opt_verify.cut.failure_row sb arm = ok fr0)
    (hss : ss.val = S + k) (hk : k < sb.instrs.val.length) (runs : fr0 ≠ ssa_sym.sym.NONE → k ≤ fr0.val)
    {o : Option (Std.Usize × Std.Usize × Bool)} (h : certcheck_mach.path_check.src_row_at f pc ss = ok o) :
    NamesRow i.val k o := by
  obtain ⟨b', k', l, ho, eb, ek, -⟩ := src_row_at_row_left cS h1 h2 h3 h4 hss hk runs h
  exact ⟨b', k', l, ho, eb, ek⟩

end row

/-! ## The pairs' entries -/

/-- **`pair_results` answers for a builtin's call**: no value where the path leaves by its edge, the row's otherwise. -/
theorem pair_results_bif {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r) {b k : Nat}
    (row : ∀ o, certcheck_mach.path_check.src_row_at f pc ss = ok o → NamesRow b k o)
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hsb : f.blocks.val[b]? = some sb) {ins}
    (hins : sb.instrs.val[k]? = some ins) {key}
    (hkey : certcheck_mach.path_check.barrier_key ins = ok (some key)) :
    r.1 ≠ core.result.Result.Ok none := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho
  obtain ⟨b', k', l, rfl, rfl, rfl⟩ := row o ho
  dsimp only at h
  peel_bind h as sb1 with hsb1
  obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb1
  obtain rfl : sb1 = sb := by
    rw [List.getElem?_eq_getElem l2, ← e2] at hsb
    exact Option.some.inj hsb
  peel_bind h as ins1 with hins1
  obtain ⟨l3, e3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins1
  obtain rfl : ins1 = ins := by
    rw [List.getElem?_eq_getElem l3, ← e3] at hins
    exact Option.some.inj hins
  peel_bind h as o1 with ho1
  rw [hkey] at ho1
  obtain rfl : some key = o1 := Result.ok_injective ho1
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨g, -⟩ | ⟨-, h⟩
  · simp [core.option.Option.is_none] at g
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · rw [← Result.ok_injective h]
    simp
  · peel_bind h as defs
    peel_bind h as b2
    peel_bind h as ⟨ar0, vs0⟩
    peel_bind h as ⟨ar1, seen1, vs, dup⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (rw [← Result.ok_injective h]; simp)

set_option maxHeartbeats 2000000 in
/-- **A pair whose src step `pair_results` answers for has an entry.** -/
theorem paired_results_entry {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar')) {n : Nat} {p : Std.U32 × Std.U32}
    (hp : px.pairs.val[n]? = some p)
    (named : ∀ a sn r, certcheck_mach.path_check.pair_results a f pc p.2 sn = ok r →
      r.1 ≠ core.result.Result.Ok none) :
    ∃ e ∈ out.val, e.1 = p.1 := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : ok1 = true → ∃ e ∈ out1.val, e.1 = p.1 := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine loop_success _
      (fun s => s.2.2.2.1 = true → n < s.2.2.2.2.val → ∃ e ∈ s.2.1.val, e.1 = p.1)
      (fun s => s.2.2 = true → ∃ e ∈ s.2.1.val, e.1 = p.1)
      ?_ ?_ _ _ (fun _ hn => by simp at hn) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step hou
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨hk1, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      peel_bind step as ⟨ts, ss⟩ with hq
      obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
      peel_bind step as ⟨r, a1, sn1⟩ with hpr
      change (Std.bind _ _) = _ at step
      peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
      peel_bind step as i2 with hi2
      have hi2v := add1 hi2
      ok_inj step; subst step
      dsimp only
      rcases r with o | _
      · change (Std.bind _ _) = _ at hm
        peel_bind hm as v with hpush
        ok_inj hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        intro _ hn
        by_cases hin : n = i.val
        · have ep : (ts, ss) = p := by
            rw [hin, List.getElem?_eq_getElem hlt, ← eq] at hp
            exact Option.some.inj hp
          rcases o with _ | vs
          · exact absurd rfl (named a sn (core.result.Result.Ok none, a1, sn1) (by rw [← ep]; exact hpr))
          · refine ⟨(ts, vs), ?_, by rw [← ep]⟩
            rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
            exact List.mem_append_right _ (List.mem_singleton_self _)
        · obtain ⟨e, he, h1⟩ := hou hk1 (by omega)
          refine ⟨e, ?_, h1⟩
          rcases o with _ | vs
          · rw [← Result.ok_injective hpush]
            exact he
          · rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
            exact List.mem_append_left _ he
      · ok_inj hm
        obtain ⟨-, -, e2, -⟩ := hm
        intro hk
        rw [← e2] at hk
        cases hk
    · rintro ⟨a, ou, sn, k1, i⟩ y hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step hou
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨hge, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨hk1, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step
          exact fun hk => absurd hk hk1
      · ok_inj step; subst step
        refine fun hk => hou hk ?_
        have hl := (List.getElem?_eq_some_iff.mp hp).1
        have hge' : ¬ i.val < px.pairs.val.length := hge
        omega
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hk, h⟩ | ⟨-, h⟩
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    rw [← e.1]
    exact inv hk
  · ok_inj h; simp at h

private theorem pair_results_loop_len {defs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {seen seen' vs vs' : alloc.vec.Vec Std.U32}
    {dup dup' : Bool} {d : Std.Usize}
    (h : certcheck_mach.path_check.pair_results_loop ar seen defs vs dup d = ok (ar', seen', vs', dup'))
    (hd : dup = false) (hd_le : d.val ≤ defs.val.length) :
    dup' = false → vs'.val.length = vs.val.length + (defs.val.length - d.val) := by
  unfold certcheck_mach.path_check.pair_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Bool × Std.Usize) =>
      y.2.2.2.1 = false → d.val ≤ y.2.2.2.2.val ∧ y.2.2.2.2.val ≤ defs.val.length ∧
        y.2.2.1.val.length = vs.val.length + (y.2.2.2.2.val - d.val))
    (fun y => y.2.2.2 = false → y.2.2.1.val.length = vs.val.length + (defs.val.length - d.val))
    ?_ ?_ _ _ (fun _ => ⟨Nat.le_refl _, hd_le, by dsimp only; omega⟩) h
  · rintro ⟨a, sn, v, dp, j⟩ y inv step0
    unfold certcheck_mach.path_check.pair_results_loop.body at step0
    try dsimp only at step0 inv
    split at step0
    · rename_i hlt
      split at step0
      · cases Result.ok_injective step0
      · rename_i hnd
        have hdp : dp = false := by cases dp <;> simp at hnd ⊢
        obtain ⟨hdj, hle, hln⟩ := inv hdp
        obtain ⟨vi, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        obtain ⟨b, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        obtain ⟨⟨a1, sn1, v1, dp1⟩, hb, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        obtain ⟨j1, hj1, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        cases Result.ok_injective step0
        have ej := BeamcProofs.Ssa.add1_ok _ _ hj1
        intro hdp1
        split at hb
        · have eb := Result.ok_injective hb
          simp only [Prod.mk.injEq] at eb
          obtain ⟨_, _, _, rfl⟩ := eb; cases hdp1
        · obtain ⟨sn2, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
          obtain ⟨⟨i1, a2⟩, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
          obtain ⟨v2, hv2, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
          have eb := Result.ok_injective hb
          simp only [Prod.mk.injEq] at eb
          obtain ⟨_, _, rfl, _⟩ := eb
          have hlt' : j.val < defs.val.length := by simpa [alloc.vec.Vec.len] using hlt
          rw [BeamcProofs.Ssa.push_ok _ _ _ hv2, List.length_append, List.length_singleton, hln, ej]
          exact ⟨by omega, by omega, by omega⟩
    · cases Result.ok_injective step0
  · rintro ⟨a, sn, v, dp, j⟩ y inv step0
    unfold certcheck_mach.path_check.pair_results_loop.body at step0
    try dsimp only at step0 inv
    split at step0
    · rename_i hlt
      split at step0
      · have e := ControlFlow.done.inj (Result.ok_injective step0)
        subst e
        rename_i hdp; intro hf; simp [hdp] at hf
      · obtain ⟨vi, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        obtain ⟨b, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        obtain ⟨⟨a1, sn1, v1, dp1⟩, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        obtain ⟨j1, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        cases Result.ok_injective step0
    · rename_i hge
      have e := ControlFlow.done.inj (Result.ok_injective step0)
      subst e
      intro hdp
      obtain ⟨_, hle, hln⟩ := inv hdp
      have hge' : ¬ j.val < defs.val.length := by simpa [alloc.vec.Vec.len] using hge
      have : j.val = defs.val.length := by omega
      rw [hln, this]

private theorem pair_results_mapGet_len {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r)
    {b k : Std.Usize} {l : Bool} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : Std.U32}
    (ho : certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, l)))
    (hsb : f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)))
    {vs : alloc.vec.Vec Std.U32} (hv : r.1 = core.result.Result.Ok (some vs)) :
    vs.val.length = (if l then 0 else ds.val.length + 1) := by
  unfold certcheck_mach.path_check.pair_results at h
  obtain ⟨o, ho', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e0 := Result.ok_injective (ho.symm.trans ho')
  subst e0
  obtain ⟨sb', hsb', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨blt, hsb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
  have esb : sb' = sb := by
    rw [List.getElem?_eq_getElem blt] at hsb; exact hsb_eq.trans (Option.some.inj hsb)
  subst esb
  obtain ⟨row, hrow, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨klt, hrow_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow
  have erow : row = .Prim ds .MapGetElements pa (some t) := by
    rw [List.getElem?_eq_getElem klt] at hins; exact hrow_eq.trans (Option.some.inj hins)
  subst erow
  obtain ⟨o1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · have e := Result.ok_injective h; subst e; simp at hv
  · cases l with
    | true =>
      have e := Result.ok_injective h; subst e
      have hvs_eq : alloc.vec.Vec.new Std.U32 = vs := by simpa using hv
      subst hvs_eq; rfl
    | false =>
      rw [if_neg (by decide : ¬ (false = true))] at h
      obtain ⟨defs, hdefs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have hdefs_eq : defs.val = ds.val := by
        have := (BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations_eq hdefs).symm
        simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using this
      obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have hb2T : b2 = true := by simpa using (Result.ok_injective hb2).symm
      subst hb2T
      obtain ⟨⟨ar0, vs0⟩, hf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      simp only [↓reduceIte] at hf
      obtain ⟨⟨flag, ar2⟩, -, hf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf
      obtain ⟨vs1, hpush1, hf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf
      have ef := Result.ok_injective hf
      simp only [Prod.mk.injEq] at ef
      obtain ⟨rfl, rfl⟩ := ef
      obtain ⟨⟨ar1, seen1, vs2, dup⟩, hlp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if dup = true then _ else _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨hndup, h⟩
      · have e := Result.ok_injective h; subst e; simp at hv
      · have e := Result.ok_injective h; subst e
        have hdupF : dup = false := by cases dup <;> simp at hndup ⊢
        have hvs_eq : vs2 = vs := by simpa using hv
        subst hvs_eq
        have hlen := pair_results_loop_len hlp rfl (by simp) hdupF
        rw [BeamcProofs.Ssa.push_ok _ _ _ hpush1] at hlen
        simp only [List.length_append, List.length_singleton, alloc.vec.Vec.new, hdefs_eq] at hlen
        have h0 : (0#usize).val = 0 := rfl
        have hl0 : (alloc.vec.Vec.from ([] : List Std.U32) (by decide)).val.length = 0 := rfl
        rw [h0, hl0] at hlen; simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem paired_results_mapGet_entry {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt} {rd : Slice Bool}
    {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar'))
    {step ss : Std.U32} (hpair : (step, ss) ∈ px.pairs.val)
    (huniq : ∀ (i j : Nat) (x y : Std.U32),
      px.pairs.val[i]? = some (step, x) → px.pairs.val[j]? = some (step, y) → x = y)
    {b k : Std.Usize} {l : Bool} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : Std.U32}
    (ho : certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k, l)))
    (hsb : f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa (some t)))
    (hkey_ex : ∃ key, certcheck_mach.path_check.barrier_key (.Prim ds .MapGetElements pa (some t)) = ok (some key)) :
    (∃ e ∈ out.val, e.1 = step) ∧
      ∀ e ∈ out.val, e.1 = step → e.2.val.length = (if l then 0 else ds.val.length + 1) := by
  obtain ⟨np, hnp, hp_get⟩ := List.getElem_of_mem hpair
  have hp_q : px.pairs.val[np]? = some (step, ss) := by
    rw [List.getElem?_eq_getElem hnp, hp_get]
  have hent : ∃ e ∈ out.val, e.1 = step :=
    paired_results_entry h hp_q fun a sn r hpr => by
      intro hok
      unfold certcheck_mach.path_check.pair_results at hpr
      obtain ⟨o, ho', hpr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpr
      rw [ho] at ho'; obtain rfl := Result.ok_injective ho'
      obtain ⟨sb', hsb', hpr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpr
      obtain ⟨blt, hsb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
      have esb : sb' = sb := by rw [List.getElem?_eq_getElem blt] at hsb; exact hsb_eq.trans (Option.some.inj hsb)
      subst esb
      obtain ⟨row, hrow, hpr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpr
      obtain ⟨klt, hrow_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow
      have erow : row = .Prim ds .MapGetElements pa (some t) := by
        rw [List.getElem?_eq_getElem klt] at hins; exact hrow_eq.trans (Option.some.inj hins)
      subst erow
      obtain ⟨o1, ho1, hpr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpr
      obtain ⟨key0, hk0⟩ := hkey_ex
      rw [hk0] at ho1
      obtain rfl := Result.ok_injective ho1
      change (if core.option.Option.is_none (some key0) = true then _ else _) = _ at hpr
      rw [if_neg (by simp [core.option.Option.is_none])] at hpr
      cases l with
      | true =>
        have e := Result.ok_injective hpr; subst e; simp at hok
      | false =>
        obtain ⟨defs, -, hpr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpr
        obtain ⟨b2, hb2, hpr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpr
        have hb2T : b2 = true := by simpa using (Result.ok_injective hb2).symm
        subst hb2T
        obtain ⟨⟨ar0, vs0⟩, -, hpr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpr
        obtain ⟨⟨ar1, sn1, vs2, dup⟩, -, hpr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpr
        change (if dup = true then _ else _) = _ at hpr
        rw [ite_eq_iff] at hpr
        rcases hpr with ⟨-, hpr⟩ | ⟨-, hpr⟩
        · have e := Result.ok_injective hpr; subst e; simp at hok
        · have e := Result.ok_injective hpr; subst e; simp at hok
  refine ⟨hent, ?_⟩
  unfold certcheck_mach.path_check.paired_results at h
  obtain ⟨seen0, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar1, out1, ok1⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hok : ok1 = true ∧ out1 = out := by
    change (if ok1 = true then _ else _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨ho1, h⟩ | ⟨_, h⟩
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      exact ⟨ho1, e.1⟩
    · cases Result.ok_injective h
  have inv : ∀ e ∈ out1.val, e.1 = step → e.2.val.length = (if l then 0 else ds.val.length + 1) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => ∀ e ∈ s.2.1.val, e.1 = step → e.2.val.length = (if l then 0 else ds.val.length + 1))
      (fun s => ∀ e ∈ s.2.1.val, e.1 = step → e.2.val.length = (if l then 0 else ds.val.length + 1))
      ?_ ?_ _ _ (fun _ he => by simp [alloc.vec.Vec.new] at he) hl
    · rintro ⟨a, ou, sn, k1, j⟩ x' inv0 step0
      unfold certcheck_mach.path_check.paired_results_loop.body at step0
      try dsimp only at step0 inv0
      rw [ite_eq_iff] at step0
      rcases step0 with ⟨-, step0⟩ | ⟨-, step0⟩
      · rw [ite_eq_iff] at step0
        rcases step0 with ⟨-, step0⟩ | ⟨-, step0⟩
        · obtain ⟨⟨ts, ss'⟩, hq, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
          obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
          obtain ⟨⟨r, a1, sn1⟩, hpr, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
          obtain ⟨⟨a2, ou1, ok2, sn2⟩, hm, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
          obtain ⟨j2, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
          cases Result.ok_injective step0
          dsimp only
          intro e he hes
          cases r with
          | Ok ov =>
            cases ov with
            | none =>
              have eou : ou1 = ou := by
                obtain ⟨v, hv, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
                obtain rfl := Result.ok_injective hv
                have := Result.ok_injective hm; simp only [Prod.mk.injEq] at this; exact this.2.1.symm
              rw [eou] at he; exact inv0 e he hes
            | some vs =>
              have eou : ou1.val = ou.val ++ [(ts, vs)] := by
                dsimp only at hm
                obtain ⟨o2, ho2, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
                have := Result.ok_injective hm; simp only [Prod.mk.injEq] at this
                rw [← this.2.1, BeamcProofs.Ssa.push_ok _ _ _ ho2]
              rw [eou] at he
              rcases List.mem_append.mp he with he | he
              · exact inv0 e he hes
              · simp only [List.mem_singleton] at he; subst he
                dsimp only at hes; subst hes
                have ess : ss' = ss := huniq j.val np ss' ss
                  (by rw [List.getElem?_eq_getElem hlt, eq]) hp_q
                subst ess
                exact pair_results_mapGet_len hpr ho hsb hins rfl
          | Err _ =>
            have eou : ou1 = ou := by
              have := Result.ok_injective hm; simp only [Prod.mk.injEq] at this; exact this.2.1.symm
            rw [eou] at he; exact inv0 e he hes
        · cases Result.ok_injective step0
      · cases Result.ok_injective step0
    · rintro ⟨a, ou, sn, k1, j⟩ x' inv0 step0
      unfold certcheck_mach.path_check.paired_results_loop.body at step0
      try dsimp only at step0 inv0
      rw [ite_eq_iff] at step0
      rcases step0 with ⟨-, step0⟩ | ⟨-, step0⟩
      · rw [ite_eq_iff] at step0
        rcases step0 with ⟨-, step0⟩ | ⟨-, step0⟩
        · obtain ⟨⟨ts, ss'⟩, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
          obtain ⟨⟨r, a1, sn1⟩, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
          obtain ⟨⟨a2, ou1, ok2, sn2⟩, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
          obtain ⟨j2, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
          cases Result.ok_injective step0
        · have e := ControlFlow.done.inj (Result.ok_injective step0); subst e; exact inv0
      · have e := ControlFlow.done.inj (Result.ok_injective step0); subst e; exact inv0
  rw [← hok.2]; exact inv

set_option maxHeartbeats 2000000 in
/-- **The record's entry of a builtin's row**: at a barrier an accepted path pairs with a `CallBif`, whatever the path
says it did. `runs`: the row is not past the path's taken failure row. -/
theorem bif_entry (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) {hpx : pi.val < X.cert.paths.val.length}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    {ins : BeamcCore.Opt.ssa.SsaInstr}
    (hins : sb.instrs.val[z.2.2.2.1.val]? = some ins) {key}
    (hkey : certcheck_mach.path_check.barrier_key ins = ok (some key))
    {arP arQ : BeamcCore.Opt.ssa_sym.sym.Arena} {ps1 : certcheck_mach.path_check.P} {wP wQ : Std.U64}
    {rr : alloc.vec.Vec Std.U32}
    (hpb : certcheck_mach.path_check.pair_barrier arP X.f X.cert.paths.val[pi.val] z.2.1 key wP =
      ok (some rr, arQ, ps1, wQ)) (runs : fr ≠ ssa_sym.sym.NONE → z.2.2.2.1.val ≤ fr.val)
    (hn : z.2.1.next_pair.val = psT.bars.val.length) :
    ∃ e ∈ psT.bar_res.val, e.1 = step := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨-, -, -, hnb0, -, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have syZ : SrcSync X pi 0 arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
    srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
  obtain ⟨-, -, logZ, curZ, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
  obtain ⟨barz, hbz, hpz, -⟩ := pair_barrier_pairs hpb
  -- the pair's barrier is this one
  obtain ⟨-, -, -, bar0, hbS, hbT, -⟩ := barrier_lits R ht hy hs hpc hsg hi hte
  obtain ⟨vals, ar1, res, terms, -, -, -, hb1⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
  have est : barz.step = step := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbS] at hbz
    rw [← Option.some.inj hbz]
    rw [hb1, List.getElem?_append_right (Nat.le_refl _)] at hbT
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbT
    rw [← hbT]
  -- the walk's counter there
  obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
  have rest := rtg_to_last h1 chE last
  obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
  have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
    rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
  obtain ⟨c, -⟩ := walk_count h1 nb c0
    ⟨by omega, fun j hj => by have hj' : j < psS0.next_pair.val := hj; omega⟩ rest h2.going
  obtain ⟨arm, harm, hfr⟩ := h2.harm
  obtain ⟨r1, -, -, -⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
  simp only at r1
  have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
  obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
  have row : ∀ o, certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] z.2.1.step = ok o →
      NamesRow iw.val z.2.2.2.1.val o := fun o ho =>
    src_row_at_row c hiw (by rw [hbw]; exact h2.hsb) harm hfr (by omega)
      (List.getElem?_eq_some_iff.mp hins).1 runs ho
  -- so its entry
  unfold TgtAt at ht
  obtain ⟨_, _, _, w1, ar3, st0', stM', env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, -, -, hpr, -, hsm, -, -, hasp, hw⟩ := ht
  obtain ⟨-, -, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
  have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
  obtain ⟨e, he, hes⟩ := paired_results_entry hpr hpz fun a sn r hr =>
    pair_results_bif hr row (by rw [hbw]; exact h2.hsb) hins hkey
  exact ⟨e, by rw [hbr, hps0]; exact he, hes.trans est⟩

/-- **A row that goes on is before the path's taken failure row.** -/
theorem next_runs {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {x : WSt} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize}
    {fr : Std.U32} {z z' : BState} (h2 : RowAt f px pc x b sb bu fr z)
    (hstep : ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs)) z z') (hl : z'.2.2.2.2 = none) :
    fr ≠ ssa_sym.sym.NONE → z.2.2.2.1.val ≤ fr.val := by
  intro ne
  by_contra lt
  obtain ⟨-, r2, -, -⟩ := rows_count (h2.rows.tail hstep) rfl (by intro e; rw [hl]; simp)
  have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
  obtain ⟨arz, ps, w, k, left⟩ := z
  obtain ⟨-, -, _, _, _, _, _, _, _, k1, -, -, -, -, hk1, rfl⟩ := blk_cont hstep
  have kv := add1 hk1
  simp only at lt hl r2
  exact r2 hl fr.val (by omega) (by omega) ⟨ne, rfl⟩

/-- `bif_entry` at a row that raised. -/
theorem raised_entry (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) {hpx : pi.val < X.cert.paths.val.length}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (h : RaisedAt X.f X.cert.paths.val[pi.val] sb bu fr z)
    (hn : z.2.1.next_pair.val = psT.bars.val.length)
    (notPrim : ∀ ds pa t, sb.instrs.val[z.2.2.2.1.val]? ≠ some (.Prim ds .MapGetElements pa (some t))) :
    ∃ e ∈ psT.bar_res.val, e.1 = step := by
  have hcb_cd : (∃ d m fn xs t, sb.instrs.val[z.2.2.2.1.val]? = some (.CallBif d m fn xs (some t))) ∨
      (∃ ds fn xs t, sb.instrs.val[z.2.2.2.1.val]? = some (.CallDirect ds fn xs (some t))) := by
    rcases raised_call_exc hA hs (hpc := hpc) (hpx := hpx) h1 h2 h with
      ⟨d, m, fn, xs, t, hi'⟩ | ⟨ds, fn, xs, t, hi', -⟩ | ⟨ds, pa, t, hpr⟩
    · exact .inl ⟨d, m, fn, xs, t, hi'⟩
    · exact .inr ⟨ds, fn, xs, t, hi'⟩
    · exact absurd hpr (notPrim ds pa t)
  obtain ⟨t_ex, _, _, _, _, ins, _, _, _, _, _, hins, -, -, -, -, htk, -⟩ := raisedAt_exc h2 h
  rcases htk with ⟨-, _, _, -, -, tk⟩ | ⟨dst, m, fn, bargs, exc, b2, hins_eq, hb2, hb2op, hexc, htne, hcb⟩
  · rcases hcb_cd with ⟨d, m, fn, xs, t, hc⟩ | ⟨ds, fn, xs, t, hc⟩ <;>
    · obtain rfl := Option.some.inj (hc.symm.trans hins)
      rcases tk with ⟨-, -, key, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, key, _, _, _, _, hkey', -, -, his', -⟩
      swap
      · exfalso
        unfold certcheck_mach.path_check.is_prim_branch_only at his'
        split at his'
        · rename_i hk1
          unfold certcheck_mach.path_check.barrier_key at hkey'
          obtain ⟨_, -, hb1'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey'
          obtain ⟨_, -, hb2'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1'
          obtain ⟨_, -, hb3'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb2'
          have := Option.some.inj (Result.ok_injective hb3')
          rw [← this] at hk1
          simp only [certcheck_mach.path_check.B_PRIM, certcheck_mach.path_check.B_CALL_BIF,
            certcheck_mach.path_check.B_CALL_DIRECT] at hk1
          exact absurd hk1 (by decide)
        · exact absurd (Result.ok_injective his') (by decide)
      obtain ⟨z', t', a', hstep, hl, -⟩ := id h
      obtain ⟨-, -, -, -, -, frv⟩ := raisedAt_step hstep hl
      exact bif_entry R gcG hA ht hpc hsg hi hte hs h1 h2 hc hkey hpb (fun _ => Nat.le_of_eq frv.symm) hn
  · -- CallBif with B_CALL_APPLY arm
    subst hins_eq
    obtain ⟨z', t', a', hstep, hl, -⟩ := id h
    obtain ⟨-, -, -, -, -, frv⟩ := raisedAt_step hstep hl
    have hcb_ok := hcb
    unfold certcheck_mach.path_check.call_bif_apply_row at hcb_ok
    by_cases hnp : z.2.1.next_pair ≥ X.cert.paths.val[pi.val].pairs.len
    · rw [if_pos hnp] at hcb_ok
      exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg hnp] at hcb_ok
    by_cases hnb : z.2.1.next_bar ≥ z.2.1.bars.len
    · rw [if_pos hnb] at hcb_ok
      exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg hnb] at hcb_ok
    obtain ⟨⟨ts, ss⟩, hpair_c, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
    obtain ⟨barz, hbar_c, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
    obtain ⟨imm_ok, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
    by_cases h3 : (ts != barz.step) = true
    · rw [if_pos h3] at hcb_ok
      exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg h3] at hcb_ok
    by_cases h4 : (ss != z.2.1.step) = true
    · rw [if_pos h4] at hcb_ok
      exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg h4] at hcb_ok
    have hts : ts = barz.step := by by_contra hne; exact h3 (bne_iff_ne.mpr hne)
    have hss : ss = z.2.1.step := by by_contra hne; exact h4 (bne_iff_ne.mpr hne)
    subst hts; subst hss
    obtain ⟨hlt_b, hg_b⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbar_c
    have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? = some barz :=
      (List.getElem?_eq_getElem hlt_b).trans (congrArg some hg_b.symm)
    obtain ⟨hlt_p, hg_p⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hpair_c
    have hpz : X.cert.paths.val[pi.val].pairs.val[z.2.1.next_pair.val]? = some (barz.step, z.2.1.step) :=
      (List.getElem?_eq_getElem hlt_p).trans (congrArg some hg_p.symm)
    obtain ⟨key, hkey⟩ : ∃ key,
        certcheck_mach.path_check.barrier_key (.CallBif dst m fn bargs exc) = ok (some key) := by
      unfold certcheck_mach.path_check.barrier_key
      simp only [hexc, Std.bind_ok]
      obtain ⟨imm0, himm0⟩ : ∃ v, mach_verify.segprod.bif_imm m fn (t_ex != ssa_sym.sym.NONE) = ok v := by
        unfold mach_verify.segprod.bif_imm mach_verify.segprod.two
        have hmax : 2 < Usize.max := by
          rcases System.Platform.numBits_eq with h | h <;>
            simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
        have hlen0 : (alloc.vec.Vec.new Std.U64).val.length < Usize.max := by
          simp only [alloc.vec.Vec.new, List.length_nil]
          exact Nat.lt_trans (by decide : 0 < 2) hmax
        obtain ⟨v1, hv1, hvv1⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
          (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U64) (UScalar.cast .U64 m) hlen0)
        have hlen1 : v1.val.length < Usize.max := by
          rw [hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.length_singleton]
          exact Nat.lt_trans (by decide : 1 < 2) hmax
        obtain ⟨v2, hv2, hvv2⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
          (alloc.vec.Vec.push_spec v1 (UScalar.cast .U64 fn) hlen1)
        cases (t_ex != ssa_sym.sym.NONE)
        · exact ⟨v2, by
            simp only [lift, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
            rw [hv1, Std.bind_ok, hv2, Std.bind_ok]⟩
        · have hlen2 : v2.val.length < Usize.max := by
            rw [hvv2, hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.singleton_append,
              List.length_cons, List.length_nil]
            exact hmax
          obtain ⟨v3, hv3, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec v2 1#u64 hlen2)
          exact ⟨v3, by
            simp only [lift, ↓reduceIte, Std.bind_ok]
            rw [hv1, Std.bind_ok, hv2, Std.bind_ok, hv3]⟩
      rw [himm0, Std.bind_ok, BeamcProofs.SsaSym.Ext.clone_valid bargs, Std.bind_ok]
      exact ⟨_, rfl⟩
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
      intro he; have := h2.blk; rw [he] at this; simp at this
    obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
    obtain ⟨-, -, logZ, curZ, -⟩ := src_sync_facts_of hA hs (srcSync_row (b0 := 0) (hpc := hpc) (hpx := hpx) h1 h2)
      (by rw [p0, q0]) (fun _ he => absurd he hne)
    obtain ⟨-, -, -, bar0, hbS, hbT, -⟩ := barrier_lits R ht hy hs hpc hsg hi hte
    obtain ⟨vals, ar1, res, terms, -, -, -, hb1⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
    have est : barz.step = step := by
      rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbS] at hbz
      rw [← Option.some.inj hbz]
      rw [hb1, List.getElem?_append_right (Nat.le_refl _)] at hbT
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbT
      rw [← hbT]
    obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
    have rest := rtg_to_last h1 chE last
    have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
      rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
    obtain ⟨c, -⟩ := walk_count h1 nb c0
      ⟨by rw [p0, q0], fun j hj => by rw [p0] at hj; cases hj⟩ rest h2.going
    obtain ⟨arm, harm, hfr⟩ := h2.harm
    obtain ⟨r1, -, -, -⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
    simp only at r1
    have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
    obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
    have row : ∀ o, certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] z.2.1.step = ok o →
        NamesRow iw.val z.2.2.2.1.val o := fun o ho =>
      src_row_at_row c hiw (by rw [hbw]; exact h2.hsb) harm hfr (by omega)
        (List.getElem?_eq_some_iff.mp hins).1 (fun _ => Nat.le_of_eq frv.symm) ho
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0', stM', env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, -, -, hpr, -, hsm, -, -, hasp, hw⟩ := ht
    obtain ⟨-, -, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
    have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
    obtain ⟨e, he, hes⟩ := paired_results_entry hpr hpz fun a sn r hr =>
      pair_results_bif hr row (by rw [hbw]; exact h2.hsb) hins hkey
    exact ⟨e, by rw [hbr, hps0]; exact he, hes.trans est⟩

/-! ## The term facts of a barrier with an entry -/

/-- The last entry for the target step `step`. -/
def lastAt (step : Std.U32) (l : List (Std.U32 × alloc.vec.Vec Std.U32)) : Option (alloc.vec.Vec Std.U32) :=
  l.foldl (fun o e => if e.1 = step then some e.2 else o) none

theorem lastAt_snoc (step : Std.U32) (l : List (Std.U32 × alloc.vec.Vec Std.U32)) (x) :
    lastAt step (l ++ [x]) = if x.1 = step then some x.2 else lastAt step l := by
  unfold lastAt
  rw [List.foldl_append]
  rfl

theorem lastAt_mem {step : Std.U32} {l : List (Std.U32 × alloc.vec.Vec Std.U32)}
    {v : alloc.vec.Vec Std.U32} (h : lastAt step l = some v) :
    ∃ e ∈ l, e.1 = step ∧ e.2 = v := by
  induction l using List.reverseRecOn with
  | nil => simp [lastAt] at h
  | append_singleton l x ih =>
    rw [lastAt_snoc] at h
    by_cases hx : x.1 = step
    · rw [if_pos hx] at h
      exact ⟨x, List.mem_append_right _ (List.mem_singleton_self _), hx, Option.some.inj h⟩
    · rw [if_neg hx] at h
      obtain ⟨e, he, hs, hv⟩ := ih h
      exact ⟨e, List.mem_append_left _ he, hs, hv⟩

theorem paired_results_src_row_ok {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar'))
    {step ss : Std.U32} (hpair : (step, ss) ∈ px.pairs.val) :
    ∃ o, certcheck_mach.path_check.src_row_at f pc ss = ok o := by
  obtain ⟨n, hn, hp_get⟩ := List.getElem_of_mem hpair
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have hok1 : ok1 = true := by
    by_cases hk : ok1 = true
    · exact hk
    · simp [hk] at h
  have inv : ok1 = true → ∃ o, certcheck_mach.path_check.src_row_at f pc ss = ok o := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => s.2.2.2.1 = true → n < s.2.2.2.2.val → ∃ o, certcheck_mach.path_check.src_row_at f pc ss = ok o)
      (fun s => s.2.2 = true → ∃ o, certcheck_mach.path_check.src_row_at f pc ss = ok o)
      ?_ ?_ _ _ (fun _ hlt => by simp at hlt) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou hstep
      unfold certcheck_mach.path_check.paired_results_loop.body at hstep
      dsimp only at hstep hou
      rw [ite_eq_iff] at hstep
      rcases hstep with ⟨-, hstep⟩ | ⟨-, hstep⟩
      swap
      · simp at hstep
      rw [ite_eq_iff] at hstep
      rcases hstep with ⟨hk1, hstep⟩ | ⟨-, hstep⟩
      swap
      · simp at hstep
      peel_bind hstep as ⟨ts, ss'⟩ with hq
      obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
      peel_bind hstep as ⟨r, a1, sn1⟩ with hpr
      change (Std.bind _ _) = _ at hstep
      peel_bind hstep as ⟨a2, ou1, ok2, sn2⟩ with hm
      peel_bind hstep as i2 with hi2
      have hi2v := BeamcProofs.Ssa.add1_ok _ _ hi2
      have hstep_eq := ControlFlow.cont.inj (Result.ok_injective hstep)
      subst hstep_eq
      dsimp only
      intro hk2 hlt'
      by_cases hin : n = i.val
      · have ess : ss' = ss := by
          have hp_i : px.pairs.val[i.val]? = some (step, ss) := by
            rw [← hin, List.getElem?_eq_getElem hn, hp_get]
          have hp_eq : px.pairs.val[i.val]? = some (ts, ss') := by
            rw [List.getElem?_eq_getElem hlt, eq]
          exact congrArg Prod.snd (Option.some.inj (hp_eq.symm.trans hp_i))
        subst ess
        unfold certcheck_mach.path_check.pair_results at hpr
        obtain ⟨o, ho, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hpr
        exact ⟨o, ho⟩
      · exact hou hk1 (by omega)
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou hstep
      unfold certcheck_mach.path_check.paired_results_loop.body at hstep
      dsimp only at hstep hou
      rw [ite_eq_iff] at hstep
      rcases hstep with ⟨hlt, hstep⟩ | ⟨hge, hstep⟩
      · rw [ite_eq_iff] at hstep
        rcases hstep with ⟨-, hstep⟩ | ⟨hnk, hstep⟩
        · obtain ⟨_, -, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, -, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, -, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, -, hstep⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep
        · have e := ControlFlow.done.inj (Result.ok_injective hstep)
          subst e; exact fun hf => absurd hf hnk
      · have e := ControlFlow.done.inj (Result.ok_injective hstep)
        subst e
        have hlen : px.pairs.val.length ≤ i.val := by
          have : ¬ i.val < px.pairs.val.length := by simpa [alloc.vec.Vec.len] using hge
          omega
        intro hdone
        exact hou hdone (by omega)
  exact inv hok1

theorem lastAt_some {step : Std.U32} {l : List (Std.U32 × alloc.vec.Vec Std.U32)} (h : ∃ e ∈ l, e.1 = step) :
    ∃ v, lastAt step l = some v := by
  induction l using List.reverseRecOn with
  | nil => obtain ⟨e, he, -⟩ := h; cases he
  | append_singleton l x ih =>
    rw [lastAt_snoc]
    by_cases hx : x.1 = step
    · exact ⟨x.2, if_pos hx⟩
    · rw [if_neg hx]
      obtain ⟨e, he, hs⟩ := h
      rcases List.mem_append.mp he with he | he
      · exact ih ⟨e, he, hs⟩
      · rw [List.mem_singleton.mp he] at hs
        exact absurd hs hx

theorem take_succ_snoc {α : Type} {l : List α} {i : Nat} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem h]
  rfl

/-- `tgt_event_loop0`: the paired values are the last entry's, and the entries are the record's. -/
theorem loop0_last {ps : certcheck_mach.path_check.P} {step : Std.U32} {v0 : alloc.vec.Vec Std.U32} {out : _}
    (h : certcheck_mach.path_check.tgt_event_loop0 ps step v0 0#usize = ok out) :
    out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.bar_res ∧
      ∀ v, lastAt step ps.bar_res.val = some v → out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = v := by
  unfold certcheck_mach.path_check.tgt_event_loop0 at h
  refine loop_success
    (fun (y : alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.tgt_event_loop0.body ps step y.1 y.2)
    (fun y => ∀ v, lastAt step (ps.bar_res.val.take y.2.val) = some v → y.1 = v)
    (fun out => out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.bar_res ∧
      ∀ v, lastAt step ps.bar_res.val = some v → out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = v)
    ?_ ?_ _ _ (fun v hv => by simp [lastAt] at hv) h
  · rintro ⟨vs, jj⟩ y inv step0
    unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
    dsimp only at step0 inv
    split at step0
    · peel_bind step0 as ⟨i1, v⟩ with hv
      obtain ⟨hl, he⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hv
      change (Std.bind _ _) = _ at step0
      peel_bind step0 as vs1 with hvs1
      peel_bind step0 as j1 with hj1
      have ej := add1 hj1
      ok_inj step0; subst step0
      dsimp only
      intro w hw
      rw [ej, take_succ_snoc hl, lastAt_snoc, ← he] at hw
      split at hvs1
      · rename_i heq
        rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl)] at hvs1
        rw [if_pos heq] at hw
        exact (Result.ok_injective hvs1).symm.trans (Option.some.inj hw)
      · rename_i hne
        rw [if_neg hne] at hw
        rw [← Result.ok_injective hvs1]
        exact inv w hw
    · simp at step0
  · rintro ⟨vs, jj⟩ y inv step0
    unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
    dsimp only at step0 inv
    split at step0
    · peel_bind step0 as ⟨i1, v⟩
      change (Std.bind _ _) = _ at step0
      peel_bind step0
      peel_bind step0
      simp at step0
    · rename_i hge
      have hge' : ¬ jj.val < ps.bar_res.val.length := hge
      rw [List.take_of_length_le (by omega)] at inv
      rw [← ControlFlow.done.inj (Result.ok_injective step0)]
      exact ⟨rfl, inv⟩

/-- `paired_without_value` answering `false`: the last entry names as many values as there are results. -/
theorem withValue_len {l : Slice (Std.U32 × alloc.vec.Vec Std.U32)} {step : Std.U32} {n : Std.Usize}
    (h : certcheck_mach.path_check.paired_without_value l step n = ok false) :
    ∀ v, lastAt step l.val = some v → v.val.length = n.val := by
  unfold certcheck_mach.path_check.paired_without_value certcheck_mach.path_check.paired_without_value_loop at h
  have H : false = false → ∀ v, lastAt step l.val = some v → v.val.length = n.val := by
    refine loop_success
      (fun (y : Bool × Std.Usize) => certcheck_mach.path_check.paired_without_value_loop.body l step n y.1 y.2)
      (fun y => y.1 = false → ∀ v, lastAt step (l.val.take y.2.val) = some v → v.val.length = n.val)
      (fun b => b = false → ∀ v, lastAt step l.val = some v → v.val.length = n.val)
      ?_ ?_ _ _ (fun _ v hv => by simp [lastAt] at hv) h
    · rintro ⟨o, jj⟩ y inv step0
      unfold certcheck_mach.path_check.paired_without_value_loop.body at step0
      dsimp only at step0 inv
      split at step0
      · peel_bind step0 as ⟨i1, v⟩ with hv
        obtain ⟨hl, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hv
        change (Std.bind _ _) = _ at step0
        peel_bind step0 as o1 with ho1
        peel_bind step0 as j1 with hj1
        have ej := add1 hj1
        ok_inj step0; subst step0
        dsimp only
        intro ho w hw
        rw [ej, take_succ_snoc hl, lastAt_snoc, ← he] at hw
        split at ho1
        · rename_i heq
          rw [if_pos heq] at hw
          have e := Result.ok_injective ho1
          rw [ho] at e
          have hn : alloc.vec.Vec.len v = n := by simpa using e
          rw [← Option.some.inj hw, ← hn]
          rfl
        · rename_i hne
          rw [if_neg hne] at hw
          exact inv ((Result.ok_injective ho1).trans ho) w hw
      · simp at step0
    · rintro ⟨o, jj⟩ y inv step0
      unfold certcheck_mach.path_check.paired_without_value_loop.body at step0
      dsimp only at step0 inv
      split at step0
      · peel_bind step0 as ⟨i1, v⟩
        change (Std.bind _ _) = _ at step0
        peel_bind step0
        peel_bind step0
        simp at step0
      · rename_i hge
        have hge' : ¬ jj.val < l.val.length := hge
        rw [List.take_of_length_le (by omega)] at inv
        rw [← ControlFlow.done.inj (Result.ok_injective step0)]
        exact inv
  exact H rfl

/-- `tgt_event_loop1` gives as many results as the step has: the paired values, if there are as many. -/
theorem loop1_len {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {nres : Std.Usize} {vals res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.tgt_event_loop1 ar nres (alloc.vec.Vec.new Std.U32) vals 0#usize =
      ok (ar', res)) :
    res.val.length = nres.val ∧ (vals.val.length = nres.val → res.val = vals.val) := by
  unfold certcheck_mach.path_check.tgt_event_loop1 at h
  refine loop_success
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) =>
      certcheck_mach.path_check.tgt_event_loop1.body nres vals y.1 y.2.1 y.2.2)
    (fun y => y.2.1.val.length = y.2.2.val ∧ y.2.2.val ≤ nres.val ∧
      (vals.val.length = nres.val → y.2.1.val = vals.val.take y.2.2.val))
    (fun y => y.2.val.length = nres.val ∧ (vals.val.length = nres.val → y.2.val = vals.val))
    ?_ ?_ _ _ ⟨by simp, by simp, fun _ => by simp⟩ h
  · rintro ⟨ar1, res1, r1⟩ y ⟨hlen, hle, hv⟩ step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    dsimp only at step hlen hle hv
    split at step
    · rename_i hlt
      have hlt' : r1.val < nres.val := hlt
      peel_bind step as ⟨ar2, res2⟩ with h2
      change (Std.bind _ _) = _ at step
      peel_bind step as r2 with hr2
      have er := add1 hr2
      ok_inj step; subst step
      dsimp only
      split at h2
      · peel_bind h2 as x with hx
        peel_bind h2 as v2 with hv2
        have e := Result.ok_injective h2
        simp only [Prod.mk.injEq] at e
        obtain ⟨hl, ex⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        have ev := BeamcProofs.Ssa.push_ok _ _ _ hv2
        rw [← e.2]
        refine ⟨by rw [ev, List.length_append, hlen, er]; rfl, by omega, fun heq => ?_⟩
        rw [ev, hv heq, er, take_succ_snoc hl, ex]
      · rename_i hne
        peel_bind h2 as ⟨id, ar3⟩ with hfr
        change (Std.bind _ _) = _ at h2
        peel_bind h2 as v2 with hv2
        have e := Result.ok_injective h2
        simp only [Prod.mk.injEq] at e
        have ev := BeamcProofs.Ssa.push_ok _ _ _ hv2
        rw [← e.2]
        refine ⟨by rw [ev, List.length_append, hlen, er]; rfl, by omega, fun heq => ?_⟩
        exact absurd (UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using heq)) hne
    · simp at step
  · rintro ⟨ar1, res1, r1⟩ y ⟨hlen, hle, hv⟩ step
    unfold certcheck_mach.path_check.tgt_event_loop1.body at step
    dsimp only at step hlen hle hv
    split at step
    · peel_bind step as ⟨ar2, res2⟩
      change (Std.bind _ _) = _ at step
      peel_bind step
      simp at step
    · rename_i hge
      have hge' : ¬ r1.val < nres.val := hge
      have hr : r1.val = nres.val := by omega
      rw [← ControlFlow.done.inj (Result.ok_injective step)]
      refine ⟨hlen.trans hr, fun heq => ?_⟩
      show res1.val = vals.val
      rw [hv heq, hr, ← heq, List.take_length]

/-- **The parts of an accepted `Barrier` event, with the record it pushes** (`barParts_of`,
`RetWord.barrier_finish`). -/
theorem barrier_bar {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ vals ar1 res terms,
      BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2 ∧
      ps1.bars.val = ps.bars.val ++ [{ step, op, imm, args, results := res, epoch := st.epoch }] := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h as i with hi
  peel_bind h as ss with hss
  peel_bind h as nres with hn
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, isLo, isHi, v10a, vmv, vps, vsd,
    vlt, vsp, vspw, vals⟩ with h0
  have k := BeamcProofs.CertCheck.WalkRecord.loop0_log h0
  simp only at k
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := k
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar1, res⟩ with h1
  change (Std.bind _ _) = _ at h
  peel_bind h as prev
  change (Std.bind _ _) = _ at h
  peel_bind h as terms with ht
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
  have tsub := BeamcProofs.CertCheck.TgtBarrier.barrierTerms_sub ht
  have bp : ∀ {a s c}, certcheck_mach.finish_barrier ar1 seg st step (alloc.vec.Vec.deref res)
      (alloc.vec.Vec.deref terms) cur = ok (true, a, s, c) →
      ∀ {s2}, (∃ cs, s2 = { s with ctx_slots := cs }) →
      BarParts ar seg st ps cur step vals ar1 res terms a s2 c := fun hf _ hc =>
    ⟨by simpa using BeamcProofs.CertCheck.TgtBarrier.loop0_vals h0 (.inl rfl),
      BeamcProofs.CertCheck.TgtBarrier.loop1_spec h1 rfl, fun t ht' => tsub t (by
        first | exact ht' | simpa [alloc.vec.Vec.deref] using ht'), ⟨_, hf, hc⟩,
      i, ss, nres, _, hi, hss, hn, h0, rfl, h1, ht⟩
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hb, h⟩ | ⟨-, h⟩
  · subst hb
    peel_bind h as L with hrec
    peel_bind h as v13
    peel_bind h
    peel_bind h
    peel_bind h as b1
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h as l1'
      peel_bind h as now
      peel_bind h as v12
      peel_bind h as v16 with h16
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨vals, ar1, res, terms, bp hf (BeamcProofs.CertCheck.TgtBarrier.record_ctx_slots_eq hrec),
        BeamcProofs.Ssa.push_ok _ _ _ h16⟩
    · peel_bind h as now
      peel_bind h as now1
      peel_bind h as v11
      peel_bind h as v16 with h16
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨vals, ar1, res, terms, bp hf (BeamcProofs.CertCheck.TgtBarrier.record_ctx_slots_eq hrec),
        BeamcProofs.Ssa.push_ok _ _ _ h16⟩
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])

/-- **The path names the call's results**: the barrier's results are the paired values, or the record has an entry for
the barrier. -/
def ResNamed (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (psT ps' : certcheck_mach.path_check.P) (step : Std.U32) : Prop :=
  (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val,
    ∃ u, ar.nodes.val[r.val]? = some (.Val u)) ∨ ∃ e ∈ psT.bar_res.val, e.1 = step

/-- **No new result is a term fact** where the record has an entry for the barrier. -/
theorem terms_named {ar ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st st2 : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {step : Std.U32} {vals res terms : alloc.vec.Vec Std.U32}
    (bp : BarParts ar seg st ps cur step vals ar1 res terms ar2 st2 cur2)
    (valsVal : ∀ t ∈ vals.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k))
    (h : (∀ t ∈ res.val, ∃ u, ar.nodes.val[t.val]? = some (.Val u)) ∨ ∃ e ∈ ps.bar_res.val, e.1 = step) :
    ∀ t ∈ (alloc.vec.Vec.deref terms).val, ¬ ∃ k, ar1.nodes.val[t.val]? = some (.Fresh k) := by
  obtain ⟨-, l1, tsub, -, i, ss, nres, t0, -, -, -, h0, hv0, hl1, hts⟩ := bp
  -- a result that is a value's leaf is not new
  have key : (∀ t ∈ res.val, ∃ u, ar.nodes.val[t.val]? = some (.Val u)) →
      ∀ t ∈ (alloc.vec.Vec.deref terms).val, ¬ ∃ k, ar1.nodes.val[t.val]? = some (.Fresh k) := by
    rintro hr t ht ⟨k, hf⟩
    have hm := tsub t ht
    rw [BeamcProofs.Ssa.deref_val] at hm
    obtain ⟨u, hu⟩ := hr t hm
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? l1.1 hu] at hf
    simp at hf
  rcases h with h | h
  · exact key h
  obtain ⟨v, hv⟩ := lastAt_some h
  obtain ⟨hb, hlast⟩ := loop0_last h0
  have ev : vals = v := hv0.symm.trans (hlast v hv)
  unfold certcheck_mach.path_check.barrier_terms at hts
  obtain ⟨b, hpv, hts⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hts
  cases b with
  | true =>
    intro t ht
    rw [if_pos rfl] at hts
    rw [BeamcProofs.Ssa.deref_val, ← Result.ok_injective hts] at ht
    simp at ht
  | false =>
    rw [hb] at hpv
    have hlen := withValue_len hpv v (by rw [BeamcProofs.Ssa.deref_val]; exact hv)
    have hlen' : v.val.length = res.val.length := by
      rw [hlen, ← BeamcProofs.Ssa.deref_val res]; rfl
    obtain ⟨n1, n2⟩ := loop1_len hl1
    exact key fun t ht => valsVal t ((n2 (by rw [ev]; omega)) ▸ ht)

theorem tgt_event_bar_vals {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ (vals : alloc.vec.Vec Std.U32) (nres : Std.Usize) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (res : alloc.vec.Vec Std.U32),
      (∀ v, lastAt step ps.bar_res.val = some v → vals = v) ∧
      (vals.val.length = nres.val → res.val = vals.val) ∧
      res.val.length = nres.val ∧
      ps1.bars.val = ps.bars.val ++ [{ step, op, imm, args, results := res, epoch := st.epoch }] := by
  unfold certcheck_mach.path_check.tgt_event at h
  obtain ⟨i, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ss, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨nres, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨out0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have k := BeamcProofs.CertCheck.WalkRecord.loop0_log h0
  have hl0 := loop0_last h0
  obtain ⟨⟨ar1, res⟩, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨prev, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨terms, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨b, ar3, st1, cur1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (if b = true then _ else _) = _ at h
  split at h
  · rename_i hb
    subst hb
    obtain ⟨st1', -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨L, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨v13, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b1', -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨l1', -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨now, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨v12, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨v16, hv16, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      refine ⟨_, nres, ar1, res, hl0.2, (loop1_len h1).2, (loop1_len h1).1, ?_⟩
      dsimp only
      rw [BeamcProofs.Ssa.push_ok _ _ _ hv16]
      simp only [k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2]
    · obtain ⟨l1', -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨v11, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨now, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨v16, hv16, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      refine ⟨_, nres, ar1, res, hl0.2, (loop1_len h1).2, (loop1_len h1).1, ?_⟩
      dsimp only
      rw [BeamcProofs.Ssa.push_ok _ _ _ hv16]
      simp only [k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2]
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)

end BeamcProofs.CertCheck.CutWalk
