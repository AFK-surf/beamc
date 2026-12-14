import BeamcCore.CertCheck.Funs
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.CertCheck.Tactics

/-! # Rule 3 (core): a path's arms drive its segment to an end, deterministically (LV, CUT-SWITCH)

`RULES.md` rule 3 (prefix-determined): paths from one cut that agree on their choices up to a
step agree there on the step, on ending, and on where they end. Its crux is the extracted
`certcheck_mach.path_check.arms_reach_end` (checked for every listed path by `tgt_cover`, rule 4):

* `ArmRun s st arms tr`: from step `st` of segment `s`, the arm sequence `arms` drives the walk to
  an end, visiting `tr` (each visited step with the arm it consumed, `0` when it consumes none),
  as `arms_reach_end` (and `next_event`) walk: a `Branch` takes arm `0` to `then_step`, `1` to
  `else_step`; a fallible `Float` (`fails ≠ NONE`) takes arm `0` to `next`, arm `1` to its failure
  exit (an end); an infallible `Float` and `Stutter` / `Barrier` / `Gc` / `Join` go to `next`; `End`
  ends.
* `arms_reach_end_sound`: `arms_reach_end s arms = ok true` gives `ArmRun s 0 arms tr` for some
  `tr`.
* `ArmRun.det`: two runs from the same step that made the same choices up to `i` visit the same
  step `i`, and end at `i + 1` together (prefix-determined (b); with the same step, the same end,
  (c)). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.ArmsReach

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- Steps that go to `next` without consuming an arm (besides an infallible `Float`). -/
def Plain : opt_verify.seg.StepKind → Prop
  | .Stutter => True
  | .Barrier .. => True
  | .Gc .. => True
  | .Join => True
  | _ => False

/-- From step `st`, `arms` drive segment `s` to an end, visiting `tr`. -/
inductive ArmRun (s : opt_verify.seg.Segment) : Nat → List Std.U32 → List (Nat × Nat) → Prop
  | stop {st stp} (hs : s.steps.val[st]? = some stp) (hk : stp.kind = .End) :
      ArmRun s st [] [(st, 0)]
  | fail {st stp} (hs : s.steps.val[st]? = some stp) (hk : stp.kind = .Float)
      (hf : stp.fails ≠ ssa_sym.sym.NONE) :
      ArmRun s st [1#u32] [(st, 1)]
  | pass {st stp rest tr} (hs : s.steps.val[st]? = some stp) (hk : stp.kind = .Float)
      (hf : stp.fails ≠ ssa_sym.sym.NONE) (r : ArmRun s stp.next.val rest tr) :
      ArmRun s st (0#u32 :: rest) ((st, 0) :: tr)
  | float {st stp rest tr} (hs : s.steps.val[st]? = some stp) (hk : stp.kind = .Float)
      (hf : stp.fails = ssa_sym.sym.NONE) (r : ArmRun s stp.next.val rest tr) :
      ArmRun s st rest ((st, 0) :: tr)
  | branch {st stp c th el a rest tr} (hs : s.steps.val[st]? = some stp)
      (hk : stp.kind = .Branch c th el) (ha : a.val ≤ 1)
      (r : ArmRun s (if a.val = 0 then th.val else el.val) rest tr) :
      ArmRun s st (a :: rest) ((st, a.val) :: tr)
  | plain {st stp rest tr} (hs : s.steps.val[st]? = some stp) (hk : Plain stp.kind)
      (r : ArmRun s stp.next.val rest tr) :
      ArmRun s st rest ((st, 0) :: tr)

theorem ArmRun.ne_nil {s st arms tr} (r : ArmRun s st arms tr) : tr ≠ [] := by
  cases r <;> simp

theorem ArmRun.head {s st arms tr} (r : ArmRun s st arms tr) : ∃ c t, tr = (st, c) :: t := by
  cases r <;> exact ⟨_, _, rfl⟩

/-- **Determinism**: two runs from the same step that made the same choices through `i` visit
the same step `i` and end at `i + 1` together. -/
theorem ArmRun.det {s st a1 t1} (r1 : ArmRun s st a1 t1) :
    ∀ {a2 t2}, ArmRun s st a2 t2 → ∀ i, i < t1.length → i < t2.length →
      (∀ j (h1 : j < t1.length) (h2 : j < t2.length), j ≤ i → (t1[j]).2 = (t2[j]).2) →
      ∃ (h1 : i < t1.length) (h2 : i < t2.length), t1[i] = t2[i] ∧
        (i + 1 = t1.length ↔ i + 1 = t2.length) := by
  induction r1 with
  | stop hs hk =>
    intro a2 t2 r2 i hi1 hi2 hch
    simp at hi1; subst hi1
    cases r2 with
    | stop hs' hk' => exact ⟨by simp, by simp, rfl, by simp⟩
    | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact absurd hk' id
  | fail hs hk hf =>
    intro a2 t2 r2 i hi1 hi2 hch
    simp at hi1; subst hi1
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail hs' hk' _ => exact ⟨by simp, by simp, rfl, by simp⟩
    | pass hs' hk' _ r' =>
      have := hch 0 (by simp) (by simp) (Nat.le_refl _); simp at this
    | float hs' hk' hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf' hf
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact absurd hk' id
  | pass hs hk hf r ih =>
    intro a2 t2 r2 i hi1 hi2 hch
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail hs' hk' _ =>
      have := hch 0 (by simp) (by simp) (Nat.zero_le _); simp at this
    | pass hs' hk' _ r' =>
      rw [hs] at hs'; cases hs'
      rcases i with _ | i
      · exact ⟨by simp, by simp, rfl, by simp [r.ne_nil, r'.ne_nil, List.length_eq_zero_iff]⟩
      · obtain ⟨h1, h2, he, hl⟩ := ih r' i (by simpa using hi1) (by simpa using hi2)
          (fun j h1 h2 hj => hch (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) (by omega))
        exact ⟨hi1, hi2, by simpa using he, by simpa using hl⟩
    | float hs' hk' hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf' hf
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact absurd hk' id
  | float hs hk hf r ih =>
    intro a2 t2 r2 i hi1 hi2 hch
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail hs' hk' hf' => rw [hs] at hs'; cases hs'; exact absurd hf hf'
    | pass hs' hk' hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf hf'
    | float hs' hk' _ r' =>
      rw [hs] at hs'; cases hs'
      rcases i with _ | i
      · exact ⟨by simp, by simp, rfl, by simp [r.ne_nil, r'.ne_nil, List.length_eq_zero_iff]⟩
      · obtain ⟨h1, h2, he, hl⟩ := ih r' i (by simpa using hi1) (by simpa using hi2)
          (fun j h1 h2 hj => hch (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) (by omega))
        exact ⟨hi1, hi2, by simpa using he, by simpa using hl⟩
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact absurd hk' id
  | branch hs hk ha r ih =>
    intro a2 t2 r2 i hi1 hi2 hch
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
    | branch hs' hk' ha' r' =>
      rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
      have h0 := hch 0 (by simp) (by simp) (Nat.zero_le _)
      simp only [List.getElem_cons_zero] at h0
      rcases i with _ | i
      · exact ⟨by simp, by simp, by simp [h0], by simp [r.ne_nil, r'.ne_nil, List.length_eq_zero_iff]⟩
      · rw [← h0] at r'
        obtain ⟨h1, h2, he, hl⟩ := ih r' i (by simpa using hi1) (by simpa using hi2)
          (fun j h1 h2 hj => hch (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) (by omega))
        exact ⟨hi1, hi2, by simpa using he, by simpa using hl⟩
    | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact absurd hk' id
  | plain hs hk r ih =>
    intro a2 t2 r2 i hi1 hi2 hch
    cases r2 with
    | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact absurd hk id
    | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact absurd hk id
    | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact absurd hk id
    | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact absurd hk id
    | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact absurd hk id
    | plain hs' hk' r' =>
      rw [hs] at hs'; cases hs'
      rcases i with _ | i
      · exact ⟨by simp, by simp, rfl, by simp [r.ne_nil, r'.ne_nil, List.length_eq_zero_iff]⟩
      · obtain ⟨h1, h2, he, hl⟩ := ih r' i (by simpa using hi1) (by simpa using hi2)
          (fun j h1 h2 hj => hch (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) (by omega))
        exact ⟨hi1, hi2, by simpa using he, by simpa using hl⟩

/-- The walk loop's invariant: while running, every run from the current step on the remaining
arms extends to a run from step 0 on all of them; once done, consuming every arm gives one. -/
def Inv (s : opt_verify.seg.Segment) (arms : Slice Std.U32)
    (x : Std.Usize × Std.Usize × Bool × Bool) : Prop :=
  x.2.2.1 = true →
    (x.2.2.2 = false → ∀ tr, ArmRun s x.1.val (arms.val.drop x.2.1.val) tr →
      ∃ tr', ArmRun s 0 arms.val tr') ∧
    (x.2.2.2 = true → x.2.1.val = arms.val.length → ∃ tr, ArmRun s 0 arms.val tr)

theorem getElem?_of_vidx {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ h
  exact List.getElem?_eq_getElem hi

theorem drop_cons {α} {l : List α} {k : Nat} (h : k < l.length) :
    l.drop k = l[k] :: l.drop (k + 1) := List.drop_eq_getElem_cons h

theorem loop_inv {s : opt_verify.seg.Segment} {arms : Slice Std.U32} :
    ∀ x x', Inv s arms x →
      certcheck_mach.path_check.arms_reach_end_loop.body s arms x.1 x.2.1 x.2.2.1 x.2.2.2 =
        ok (cont x') → Inv s arms x' := by
  rintro ⟨step, k, ok1, done1⟩ x' inv h
  unfold certcheck_mach.path_check.arms_reach_end_loop.body at h
  simp only at inv h
  split at h
  · rename_i hok
    subst hok
    split at h
    · simp at h
    · rename_i hdone
      have hdone' : done1 = false := by simpa using hdone
      subst hdone'
      have K := (inv rfl).1 rfl
      split at h
      · ok_inj h; subst h; intro hf; simp at hf
      · rename_i hlt
        peel_bind h as stp with hstp
        have hs := getElem?_of_vidx hstp
        split at h
        · -- Float
          rename_i hkind
          split at h
          · rename_i hfails
            split at h
            · ok_inj h; subst h; intro hf; simp at hf
            · rename_i hk
              peel_bind h as a with ha
              obtain ⟨hkl, rfl⟩ := sidx_ok _ _ _ ha
              split at h
              · ok_inj h; subst h; intro hf; simp at hf
              · rename_i ha1
                peel_bind h as ⟨step1, done2⟩ with hsd
                peel_bind h as k1 with hk1
                have hk1v := BeamcProofs.Ssa.add1_ok _ _ hk1
                ok_inj h; subst h
                have hfails' : stp.fails ≠ ssa_sym.sym.NONE := by simpa using hfails
                split at hsd
                · rename_i h1
                  ok_inj hsd; obtain ⟨rfl, rfl⟩ := hsd
                  intro _
                  refine ⟨fun hf => by simp at hf, fun _ hlen => ?_⟩
                  simp only at hlen
                  have hd := drop_cons (l := arms.val) hkl
                  have hd2 : arms.val.drop (k.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
                  rw [hd2, h1] at hd
                  exact K _ (hd ▸ ArmRun.fail hs hkind hfails')
                · rename_i h1
                  obtain ⟨st2, hst2, hsd⟩ := (bind_eq_ok _ _ _).mp hsd
                  ok_inj hsd; obtain ⟨rfl, rfl⟩ := hsd
                  have hst2v : st2.val = stp.next.val := by
                    have := Result.ok_injective hst2; rw [← this]; simp
                  have ha0 : arms.val[k.val] = 0#u32 := by
                    have : (arms.val[k.val]).val ≤ 1 := by simpa using ha1
                    have hne : (arms.val[k.val]).val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simpa using e))
                    exact UScalar.eq_of_val_eq (by simp; omega)
                  intro _
                  refine ⟨fun _ tr r => ?_, fun hf => by simp at hf⟩
                  simp only [hst2v, hk1v] at r
                  have hd := drop_cons (l := arms.val) hkl
                  rw [ha0] at hd
                  exact K _ (hd ▸ ArmRun.pass hs hkind hfails' r)
          · rename_i hfails
            peel_bind h as st1 with hst1
            ok_inj h; subst h
            have hst1v : st1.val = stp.next.val := by
              have := Result.ok_injective hst1; rw [← this]; simp
            intro _
            refine ⟨fun _ tr r => ?_, fun hf => by simp at hf⟩
            simp only [hst1v] at r
            exact K _ (ArmRun.float hs hkind (UScalar.eq_of_val_eq (by simpa using hfails)) r)
        · rename_i hkind
          peel_bind h as st1 with hst1
          ok_inj h; subst h
          have hst1v : st1.val = stp.next.val := by
            have := Result.ok_injective hst1; rw [← this]; simp
          intro _
          refine ⟨fun _ tr r => ?_, fun hf => by simp at hf⟩
          simp only [hst1v] at r
          exact K _ (ArmRun.plain hs (by rw [hkind]; trivial) r)
        · rename_i _ _ _ hkind
          peel_bind h as st1 with hst1
          ok_inj h; subst h
          have hst1v : st1.val = stp.next.val := by
            have := Result.ok_injective hst1; rw [← this]; simp
          intro _
          refine ⟨fun _ tr r => ?_, fun hf => by simp at hf⟩
          simp only [hst1v] at r
          exact K _ (ArmRun.plain hs (by rw [hkind]; trivial) r)
        · rename_i _ _ _ _ hkind
          peel_bind h as st1 with hst1
          ok_inj h; subst h
          have hst1v : st1.val = stp.next.val := by
            have := Result.ok_injective hst1; rw [← this]; simp
          intro _
          refine ⟨fun _ tr r => ?_, fun hf => by simp at hf⟩
          simp only [hst1v] at r
          exact K _ (ArmRun.plain hs (by rw [hkind]; trivial) r)
        · rename_i c th el hkind
          split at h
          · ok_inj h; subst h; intro hf; simp at hf
          · rename_i hk
            peel_bind h as a with ha
            obtain ⟨hkl, rfl⟩ := sidx_ok _ _ _ ha
            split at h
            · ok_inj h; subst h; intro hf; simp at hf
            · rename_i ha1
              peel_bind h as step1 with hs1
              peel_bind h as k1 with hk1
              have hk1v := BeamcProofs.Ssa.add1_ok _ _ hk1
              ok_inj h; subst h
              have ha1' : (arms.val[k.val]).val ≤ 1 := by simpa using ha1
              have hst : step1.val = (if (arms.val[k.val]).val = 0 then th.val else el.val) := by
                by_cases hc : arms.val[k.val] = 0#u32
                · rw [if_pos hc] at hs1; rw [← Result.ok_injective hs1]; simp [hc]
                · rw [if_neg hc] at hs1; rw [← Result.ok_injective hs1]
                  have : (arms.val[k.val]).val ≠ 0 :=
                    fun e => hc (UScalar.eq_of_val_eq (by simpa using e))
                  simp [this]
              intro _
              refine ⟨fun _ tr r => ?_, fun hf => by simp at hf⟩
              simp only [hst, hk1v] at r
              have hd := drop_cons (l := arms.val) hkl
              exact K _ (hd ▸ ArmRun.branch hs hkind ha1' r)
        · rename_i hkind
          peel_bind h as st1 with hst1
          ok_inj h; subst h
          have hst1v : st1.val = stp.next.val := by
            have := Result.ok_injective hst1; rw [← this]; simp
          intro _
          refine ⟨fun _ tr r => ?_, fun hf => by simp at hf⟩
          simp only [hst1v] at r
          exact K _ (ArmRun.plain hs (by rw [hkind]; trivial) r)
        · rename_i hkind
          ok_inj h; subst h
          intro _
          refine ⟨fun hf => by simp at hf, fun _ hlen => ?_⟩
          simp only at hlen
          have hd : arms.val.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
          exact K _ (hd ▸ ArmRun.stop hs hkind)
  · ok_inj h

/-- The walk loop stops only when it failed or reached its end. -/
theorem body_done {s : opt_verify.seg.Segment} {arms : Slice Std.U32} {step k : Std.Usize}
    {ok1 done1 : Bool} {y : Std.Usize × Bool}
    (h : certcheck_mach.path_check.arms_reach_end_loop.body s arms step k ok1 done1 = ok (done y)) :
    y = (k, ok1) ∧ (ok1 = true → done1 = true) := by
  unfold certcheck_mach.path_check.arms_reach_end_loop.body at h
  simp only at h
  split at h
  · split at h
    · ok_inj h; rename_i hd; exact ⟨h.symm ▸ rfl, fun _ => hd⟩
    · exfalso
      split at h
      · simp at h
      · peel_bind h
        split at h
        · split at h
          · split at h
            · simp at h
            · peel_bind h
              split at h
              · simp at h
              · peel_bind h as ⟨st1, d2⟩
                peel_bind h
                simp at h
          · peel_bind h; simp at h
        · peel_bind h; simp at h
        · peel_bind h; simp at h
        · peel_bind h; simp at h
        · split at h
          · simp at h
          · peel_bind h
            split at h
            · simp at h
            · peel_bind h; peel_bind h; simp at h
        · peel_bind h; simp at h
        · simp at h
  · ok_inj h; rename_i hn; exact ⟨h.symm ▸ rfl, fun e => absurd e hn⟩

/-- **`arms_reach_end` is sound**: an accepted arm sequence drives the segment from step 0 to an
end, consuming every arm. -/
theorem arms_reach_end_sound {s : opt_verify.seg.Segment} {arms : Slice Std.U32}
    (h : certcheck_mach.path_check.arms_reach_end s arms = ok true) :
    ∃ tr, ArmRun s 0 arms.val tr := by
  unfold certcheck_mach.path_check.arms_reach_end at h
  peel_bind h as ⟨k, ok1⟩ with hl
  change (ite _ _ _) = _ at h
  split at h
  · rename_i hok
    ok_inj h
    have hk : k.val = arms.val.length := by
      have : k = Slice.len arms := by simpa using h
      rw [this]; simp
    unfold certcheck_mach.path_check.arms_reach_end_loop at hl
    refine loop_success _ (Inv s arms)
      (fun r => r.2 = true → r.1.val = arms.val.length → ∃ tr, ArmRun s 0 arms.val tr)
      (fun x x' hx hb => loop_inv x x' hx hb) ?_ _ _ ?_ hl hok hk
    · rintro ⟨step, k', ok2, done2⟩ y inv hb
      obtain ⟨rfl, hd⟩ := body_done hb
      intro hok hlen
      simp only at hok hlen
      subst hok
      exact (inv rfl).2 (hd rfl) hlen
    · intro _
      exact ⟨fun _ tr r => ⟨tr, by simpa using r⟩, fun hf => by simp at hf⟩
  · simp at h

end BeamcProofs.CertCheck.ArmsReach
