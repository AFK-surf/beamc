import BeamcProofs.CertCheck.PairedDisj
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierDefinitions

/-! # What a paired result is a leaf of (EVENT-STEP; LV)

An entry `(ts, vs)` of the path's pairing table comes from one of the certificate's pairs `(ts, ss)`: the
row the checker finds at src step `ss` (`src_row_at`) is a barrier row other than a `Send`, and `vs` are
the leaves of its destinations, in order (`RowRes`). Every pair with such a row has an entry
(`paired_results_rows`). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.PairedVal

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierDestinations_eq)

/-- `t` is the leaf of value `v` (or the arena overflowed). -/
def LeafOf (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (t v : Std.U32) : Prop :=
  ar.overflow = true ∨ ar.nodes.val[t.val]? = some (.Val v)

theorem LeafOf.mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {t v : Std.U32} (g : Grows ar ar')
    (h : LeafOf ar t v) : LeafOf ar' t v :=
  h.imp g.2 (BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1)

/-- `vs` are the leaves of the values `ds`, in order. -/
def Leaves (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ds vs : List Std.U32) : Prop :=
  vs.length = ds.length ∧ ∀ (j : Nat) t, vs[j]? = some t → ∃ v, ds[j]? = some v ∧ LeafOf ar t v

theorem Leaves.mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ds vs : List Std.U32} (g : Grows ar ar')
    (h : Leaves ar ds vs) : Leaves ar' ds vs :=
  ⟨h.1, fun j t ht => by obtain ⟨v, h1, h2⟩ := h.2 j t ht; exact ⟨v, h1, h2.mono g⟩⟩

/-- A barrier row whose results the checker names by its destinations: any but a `Send`. -/
def Keyed (ins : BeamcCore.Opt.ssa.SsaInstr) : Prop :=
  (∀ a b c d, ins ≠ .Send a b c d) ∧ ∃ key, certcheck_mach.path_check.barrier_key ins = ok (some key)

/-- `vs` are the results of row `k` of block `b`, a barrier row. -/
def RowRes (f : BeamcCore.Opt.ssa.SsaFunction) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (b k : Nat)
    (vs : List Std.U32) : Prop :=
  ∃ sb ins, f.blocks.val[b]? = some sb ∧ sb.instrs.val[k]? = some ins ∧ Keyed ins ∧
    Leaves ar (verifierDestinations ins) vs

private theorem usize_succ' {a b : Usize} (h : a + 1#usize = ok b) : b.val = a.val + 1 := by
  have := UScalar.add_equiv a 1#usize
  rw [h] at this; simp at this; omega

set_option maxHeartbeats 2000000 in
/-- `pair_results`' loop: the results so far are the leaves of the destinations so far. -/
theorem pair_results_loop_leaves {defs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seen vs : alloc.vec.Vec Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results_loop ar seen defs vs false 0#usize = ok r)
    (hv : vs.val = []) (hd : r.2.2.2 = false) : Leaves r.1 defs.val r.2.2.1.val := by
  unfold certcheck_mach.path_check.pair_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Bool × Std.Usize =>
      (x.2.2.2.1 = false → x.2.2.1.val.length = x.2.2.2.2.val) ∧
      ∀ (j : Nat) t, x.2.2.1.val[j]? = some t → ∃ v, defs.val[j]? = some v ∧ LeafOf x.1 t v)
    (fun y => y.2.2.2 = false → Leaves y.1 defs.val y.2.2.1.val)
    ?_ ?_ _ _ ⟨fun _ => by simp [hv], fun j t ht => by simp [hv] at ht⟩ h hd
  · rintro ⟨a, sn, v, dp, k⟩ x' ⟨I1, I2⟩ step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step I1 I2
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨hdp, step⟩
      · simp at step
      · peel_bind step as vi with hvi
        peel_bind step as b
        peel_bind step as ⟨a1, sn1, v1, dp1⟩ with hm
        peel_bind step as k1 with hk
        ok_inj step; subst step
        have hk' := usize_succ' hk
        have hdp' : dp = false := by simpa using hdp
        obtain ⟨hlt, hvv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        rw [ite_eq_iff] at hm
        rcases hm with ⟨-, hm⟩ | ⟨-, hm⟩
        · ok_inj hm; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
          exact ⟨fun h => by simp at h, I2⟩
        · peel_bind hm as sn2
          peel_bind hm as ⟨i1, a2⟩ with hval
          peel_bind hm as vs2 with hvs2
          ok_inj hm
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
          have gi : Grows a a2 := intern_grows hval
          obtain ⟨-, hnode, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hval
          have hl := I1 hdp'
          dsimp only
          rw [BeamcProofs.Ssa.push_ok _ _ _ hvs2]
          refine ⟨fun _ => by simp [hl, hk'], fun j t ht => ?_⟩
          rcases Nat.lt_or_ge j v.val.length with hj | hj
          · rw [List.getElem?_append_left hj] at ht
            obtain ⟨w, h1, h2⟩ := I2 j t ht
            exact ⟨w, h1, h2.mono gi⟩
          · rw [List.getElem?_append_right hj] at ht
            have h0 : j - v.val.length = 0 := by
              rcases Nat.eq_zero_or_pos (j - v.val.length) with h | h
              · exact h
              · rw [List.getElem?_eq_none (by simp; omega)] at ht; cases ht
            rw [h0] at ht
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
            subst ht
            have hjk : j = k.val := by omega
            exact ⟨vi, by rw [hjk, List.getElem?_eq_getElem hlt, ← hvv], hnode⟩
    · simp at step
  · rintro ⟨a, sn, v, dp, k⟩ y ⟨I1, I2⟩ step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step I1 I2
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨hge, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨hdp, step⟩ | ⟨-, step⟩
      · ok_inj step; subst step
        intro h; simp only at h; rw [h] at hdp; cases hdp
      · peel_bind step as vi
        peel_bind step as b
        peel_bind step as ⟨a1, sn1, v1, dp1⟩
        peel_bind step as k1
        simp at step
    · ok_inj step; subst step
      intro h
      have hl := I1 h
      have hge' : ¬ k.val < defs.val.length := hge
      refine ⟨?_, I2⟩
      show v.val.length = defs.val.length
      by_contra hne
      have hlt : defs.val.length < v.val.length := by omega
      obtain ⟨w, h1, -⟩ := I2 defs.val.length _ (List.getElem?_eq_getElem hlt)
      rw [List.getElem?_eq_none (le_refl _)] at h1
      cases h1

/-- **`pair_results`' answer**: the row's leaves for a barrier row other than `Send`, `None` for no
other row than those that are not. -/
theorem pair_results_rows {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r) :
    (∀ vs, r.1 = core.result.Result.Ok (some vs) → ∃ b k, certcheck_mach.path_check.src_row_at f pc ss =
        ok (some (b, k)) ∧ RowRes f r.2.1 b.val k.val vs.val) ∧
      (r.1 = core.result.Result.Ok none → ∀ b k sb ins,
        certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)) → f.blocks.val[b.val]? = some sb →
        sb.instrs.val[k.val]? = some ins → ¬ Keyed ins) := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho
  rcases o with _ | ⟨b, k⟩
  · ok_inj h; subst h
    refine ⟨by intro vs hv; simp at hv, fun _ b k sb ins hr => ?_⟩
    rw [ho] at hr; have := Result.ok_injective hr; cases this
  · change (Std.bind _ _) = _ at h
    peel_bind h as sb with hsb
    peel_bind h as row with hrow
    peel_bind h as send with hsend
    obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow
    have gsb : f.blocks.val[b.val]? = some sb := by rw [List.getElem?_eq_getElem l1, ← e1]
    have grow' : sb.instrs.val[k.val]? = some row := by rw [List.getElem?_eq_getElem l2, ← e2]
    have same : ∀ b' k' sb' ins, certcheck_mach.path_check.src_row_at f pc ss = ok (some (b', k')) →
        f.blocks.val[b'.val]? = some sb' → sb'.instrs.val[k'.val]? = some ins → ins = row := by
      intro b' k' sb' ins hr h1 h2
      rw [ho] at hr
      have e := Result.ok_injective hr
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [gsb] at h1; cases h1
      rw [grow'] at h2; cases h2
      rfl
    rw [ite_eq_iff] at h
    rcases h with ⟨hs, h⟩ | ⟨hs, h⟩
    · ok_inj h; subst h
      refine ⟨by intro vs hv; simp at hv, fun _ b' k' sb' ins hr h1 h2 hk => ?_⟩
      rw [same b' k' sb' ins hr h1 h2] at hk
      rw [hs] at hsend
      cases row <;> first
        | exact hk.1 _ _ _ _ rfl
        | (have := Result.ok_injective hsend; cases this)
    · have ns : ∀ a b c d, row ≠ .Send a b c d := by
        rintro a b c d rfl
        exact hs (Result.ok_injective hsend).symm
      peel_bind h as o1 with ho1
      rw [ite_eq_iff] at h
      rcases h with ⟨hn, h⟩ | ⟨hn, h⟩
      · ok_inj h; subst h
        refine ⟨by intro vs hv; simp at hv, fun _ b' k' sb' ins hr h1 h2 hk => ?_⟩
        rw [same b' k' sb' ins hr h1 h2] at hk
        obtain ⟨-, key, hkey⟩ := hk
        rw [ho1] at hkey
        rw [Result.ok_injective hkey] at hn
        simp [core.option.Option.is_none] at hn
      · peel_bind h as defs with hdefs
        peel_bind h as ⟨ar1, seen1, vs, dup⟩ with hl
        change (ite _ _ _) = _ at h
        rw [ite_eq_iff] at h
        rcases h with ⟨-, h⟩ | ⟨hd, h⟩
        · ok_inj h; subst h
          exact ⟨by intro vs' hv; simp at hv, by intro hv; simp at hv⟩
        · ok_inj h; subst h
          refine ⟨?_, by intro hv; simp at hv⟩
          intro vs' hv
          simp at hv
          subst hv
          obtain ⟨key, rfl⟩ : ∃ key, o1 = some key := by
            cases o1 with
            | none => simp [core.option.Option.is_none] at hn
            | some key => exact ⟨key, rfl⟩
          refine ⟨b, k, ho, sb, row, gsb, grow', ⟨ns, key, ho1⟩, ?_⟩
          rw [verifierDestinations_eq hdefs]
          exact pair_results_loop_leaves hl (by simp [alloc.vec.Vec.new]) (by simpa using hd)

set_option maxHeartbeats 3000000 in
/-- **The pairing table's entries**: each is of a pair and has its row's leaves, and every pair of a
barrier row other than a `Send` has one. -/
theorem paired_results_rows {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : opt_verify.cut.PathCert} {px : certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar')) :
    (∀ e ∈ out.val, ∃ (i : Nat) (ss : Std.U32) (b k : Std.Usize), px.pairs.val[i]? = some (e.1, ss) ∧
        certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)) ∧
        RowRes f ar' b.val k.val e.2.val) ∧
      ∀ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) sb ins, px.pairs.val[i]? = some (ts, ss) →
        certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)) → f.blocks.val[b.val]? = some sb →
        sb.instrs.val[k.val]? = some ins → Keyed ins → ∃ e ∈ out.val, e.1 = ts := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : (∀ e ∈ out1.val, ∃ (i : Nat) (ss : Std.U32) (b k : Std.Usize), px.pairs.val[i]? = some (e.1, ss) ∧
        certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)) ∧
        RowRes f ar1 b.val k.val e.2.val) ∧
      (ok1 = true → ∀ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) sb ins, px.pairs.val[i]? = some (ts, ss) →
        certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)) → f.blocks.val[b.val]? = some sb →
        sb.instrs.val[k.val]? = some ins → Keyed ins → ∃ e ∈ out1.val, e.1 = ts) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32) ×
          alloc.vec.Vec Std.U32 × Bool × Std.Usize =>
        (∀ e ∈ x.2.1.val, ∃ (i : Nat) (ss : Std.U32) (b k : Std.Usize), px.pairs.val[i]? = some (e.1, ss) ∧
          certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)) ∧
          RowRes f x.1 b.val k.val e.2.val) ∧
        (x.2.2.2.1 = true → ∀ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) sb ins, i < x.2.2.2.2.val →
          px.pairs.val[i]? = some (ts, ss) →
          certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)) → f.blocks.val[b.val]? = some sb →
          sb.instrs.val[k.val]? = some ins → Keyed ins → ∃ e ∈ x.2.1.val, e.1 = ts))
      (fun y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32) × Bool =>
        (∀ e ∈ y.2.1.val, ∃ (i : Nat) (ss : Std.U32) (b k : Std.Usize), px.pairs.val[i]? = some (e.1, ss) ∧
          certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)) ∧
          RowRes f y.1 b.val k.val e.2.val) ∧
        (y.2.2 = true → ∀ (i : Nat) (ts ss : Std.U32) (b k : Std.Usize) sb ins, px.pairs.val[i]? = some (ts, ss) →
          certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)) → f.blocks.val[b.val]? = some sb →
          sb.instrs.val[k.val]? = some ins → Keyed ins → ∃ e ∈ y.2.1.val, e.1 = ts))
      ?_ ?_ _ _ ⟨fun e he => by simp [alloc.vec.Vec.new] at he, fun _ i _ _ _ _ _ _ hi => by simp at hi⟩ hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' ⟨I1, I2⟩ step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step I1 I2
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨hk1, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩ with hts
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2 with hi2
          ok_inj step; subst step
          have hi' := usize_succ' hi2
          obtain ⟨hlt, hpe⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hts
          have gp : px.pairs.val[i.val]? = some (ts, ss) := by rw [List.getElem?_eq_getElem hlt, ← hpe]
          obtain ⟨p1, p2⟩ := pair_results_rows hp
          have g1 : Grows a a1 := (pair_results_fresh (seen0 := []) hp (by simp)).1
          simp only at p1 p2
          have old : ∀ e ∈ ou.val, ∃ (i : Nat) (ss : Std.U32) (b k : Std.Usize),
              px.pairs.val[i]? = some (e.1, ss) ∧
              certcheck_mach.path_check.src_row_at f pc ss = ok (some (b, k)) ∧
              RowRes f a1 b.val k.val e.2.val := by
            intro e he
            obtain ⟨j, s, b, k, h1, h2, sb, ins, h3, h4, h5, h6⟩ := I1 e he
            exact ⟨j, s, b, k, h1, h2, sb, ins, h3, h4, h5, h6.mono g1⟩
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            rcases o with _ | vs
            · ok_inj hpush; subst hpush
              refine ⟨old, fun _ j ts' ss' b k sb ins hj q1 q2 q3 q4 q5 => ?_⟩
              simp only at hj
              rw [hi'] at hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
              · exact I2 hk1 j ts' ss' b k sb ins hj q1 q2 q3 q4 q5
              · rw [gp] at q1; cases q1
                exact absurd q5 (p2 rfl b k sb ins q2 q3 q4)
            · dsimp only
              rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
              refine ⟨fun e he => ?_, fun _ j ts' ss' b k sb ins hj q1 q2 q3 q4 q5 => ?_⟩
              · rcases List.mem_append.mp he with he | he
                · exact old e he
                · simp only [List.mem_singleton] at he
                  subst he
                  obtain ⟨b, k, h1, h2⟩ := p1 vs rfl
                  exact ⟨i.val, ss, b, k, gp, h1, h2⟩
              · rw [hi'] at hj
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
                · obtain ⟨e, he, h⟩ := I2 hk1 j ts' ss' b k sb ins hj q1 q2 q3 q4 q5
                  exact ⟨e, List.mem_append_left _ he, h⟩
                · rw [gp] at q1; cases q1
                  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact ⟨old, fun h => by simp at h⟩
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y ⟨I1, I2⟩ step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step I1 I2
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
          exact ⟨I1, fun h => absurd h hk1⟩
      · ok_inj step; subst step
        refine ⟨I1, fun h j ts ss b k sb ins q1 => I2 h j ts ss b k sb ins ?_ q1⟩
        have := (List.getElem?_eq_some_iff.mp q1).1
        have hge' : ¬ i.val < px.pairs.val.length := hge
        omega
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hk, h⟩ | ⟨-, h⟩
  · ok_inj h
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨inv.1, inv.2 hk⟩
  · ok_inj h; simp at h

end BeamcProofs.CertCheck.PairedVal
