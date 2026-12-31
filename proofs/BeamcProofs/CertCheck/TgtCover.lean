import BeamcProofs.CertCheck.ArmsReach

/-! # Rule 4: target coverage (LV, CUT-SWITCH)

`RULES.md` rule 4 (`cover_complete`): the extracted `certcheck_mach.path_check.tgt_cover`
accepting (`= ok VALID`) gives, for every cut `ci`:

* no step of its segment is a call with an exception handler (`has_handler = false`);
* some listed path starts at it (`path_of_cut`);
* every listed path starting at it drives its segment from step 0 to an end, consuming every arm
  (`ArmRun`, `ArmsReach.arms_reach_end_sound`);
* at every arm a path takes, the other arm is a prefix of some listed path of the same cut
  (`take d arms ++ [1 - arms[d]] <+: arms'`).

With `ArmRun.det` (rule 3) this is decision-tree completeness: every target arm sequence from a
cut is a prefix of a listed path's. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.TgtCover

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.ArmsReach (ArmRun arms_reach_end_sound)

/-! ## `is_prefix` -/

theorem is_prefix_sound {pre xs : Slice Std.U32}
    (h : certcheck_mach.path_check.is_prefix pre xs = ok true) : pre.val <+: xs.val := by
  unfold certcheck_mach.path_check.is_prefix certcheck_mach.path_check.is_prefix_loop at h
  refine loop_success _
    (fun (x : Bool × Std.Usize) => x.1 = true →
      pre.val.length ≤ xs.val.length ∧ x.2.val ≤ pre.val.length ∧
        pre.val.take x.2.val = xs.val.take x.2.val)
    (fun r => r = true → pre.val <+: xs.val) ?_ ?_ _ _ ?_ h rfl
  · rintro ⟨ok1, i⟩ ⟨ok2, i2⟩ inv step
    unfold certcheck_mach.path_check.is_prefix_loop.body at step
    simp only at step inv ⊢
    split at step
    · rename_i hok; subst hok
      split at step
      · rename_i hlt
        peel_bind step as a with ha
        peel_bind step as b with hb
        peel_bind step as i4 with hi4
        have hi4v := BeamcProofs.Ssa.add1_ok _ _ hi4
        ok_inj step
        obtain ⟨rfl, rfl⟩ := step
        intro hab
        obtain ⟨hl, -, ht⟩ := inv rfl
        obtain ⟨hia, rfl⟩ := sidx_ok _ _ _ ha
        obtain ⟨hib, rfl⟩ := sidx_ok _ _ _ hb
        have hab' : pre.val[i.val] = xs.val[i.val] := by simpa using hab
        refine ⟨hl, by omega, ?_⟩
        rw [hi4v, List.take_add_one, List.take_add_one, ht, List.getElem?_eq_getElem hia,
          List.getElem?_eq_getElem hib, hab']
      · simp at step
    · simp at step
  · rintro ⟨ok1, i⟩ y inv step
    unfold certcheck_mach.path_check.is_prefix_loop.body at step
    simp only at step inv
    split at step
    · rename_i hok; subst hok
      split at step
      · peel_bind step; peel_bind step; peel_bind step; simp at step
      · rename_i hge
        ok_inj step; subst step
        intro _
        obtain ⟨hl, hi, ht⟩ := inv rfl
        have hi' : i.val = pre.val.length := by
          have : ¬ i.val < pre.val.length := by simpa using hge
          omega
        rw [hi', List.take_length] at ht
        exact List.prefix_iff_eq_take.mpr ht
    · ok_inj step; subst step; intro hf; simp_all
  · intro hle
    have : pre.val.length ≤ xs.val.length := by simpa using hle
    exact ⟨this, Nat.zero_le _, rfl⟩

/-! ## `path_of_cut` -/

/-- A path of cut `ci`: a one-block path whose block's cut is `ci`. -/
def PathOfCut (c : BeamcCore.Opt.opt_verify.cut.CutCert) (p ci : Nat) : Prop :=
  ∃ (hp : p < c.paths.val.length),
    ∃ (p' ci' : Std.Usize), p'.val = p ∧ ci'.val = ci ∧
      certcheck_mach.path_check.path_of_cut c p' ci' = ok true

/-! ## The sibling prefix (`take d arms`) -/

theorem sib_loop {arms : alloc.vec.Vec Std.U32} {d : Std.Usize} :
    ∀ (sib : alloc.vec.Vec Std.U32) (t : Std.Usize) (r : alloc.vec.Vec Std.U32),
      t.val ≤ d.val → sib.val = arms.val.take t.val →
      certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1_loop0 arms d sib t = ok r →
      r.val = arms.val.take d.val := by
  intro sib t r ht hs h
  unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1_loop0 at h
  refine loop_success _
    (fun (x : alloc.vec.Vec Std.U32 × Std.Usize) =>
      x.2.val ≤ d.val ∧ x.1.val = arms.val.take x.2.val)
    (fun r => r.val = arms.val.take d.val) ?_ ?_ _ _ ⟨ht, hs⟩ h
  · rintro ⟨sib1, t1⟩ ⟨sib2, t2⟩ ⟨ht1, hs1⟩ step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1_loop0.body at step
    simp only at step ht1 hs1 ⊢
    split at step
    · rename_i hlt
      peel_bind step as a with ha
      peel_bind step as s2 with hs2
      peel_bind step as t3 with ht3
      ok_inj step; obtain ⟨rfl, rfl⟩ := step
      obtain ⟨hia, rfl⟩ := vidx_ok _ _ _ ha
      have hpush := BeamcProofs.Ssa.push_ok _ _ _ hs2
      have ht3v := BeamcProofs.Ssa.add1_ok _ _ ht3
      have hlt' : t1.val < d.val := by simpa using hlt
      refine ⟨by omega, ?_⟩
      rw [hpush, hs1, ht3v, List.take_add_one, List.getElem?_eq_getElem hia]
      rfl
    · simp at step
  · rintro ⟨sib1, t1⟩ y ⟨ht1, hs1⟩ step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1_loop0.body at step
    simp only at step ht1 hs1
    split at step
    · peel_bind step; peel_bind step; peel_bind step; simp at step
    · rename_i hge
      ok_inj step; subst step
      have : t1.val = d.val := by
        have : ¬ t1.val < d.val := by simpa using hge
        omega
      rw [hs1, this]

theorem valid_ne_cover : opt_verify.VALID ≠ certcheck.CC_COVER := by
  unfold opt_verify.VALID certcheck.CC_COVER; decide

/-! ## The search for a path with a prefix -/

/-- Path `mine[j]` of `v` starts with `pre`. -/
def Listed (v : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.PathCert) (mine : alloc.vec.Vec Std.Usize)
    (pre : List Std.U32) : Prop :=
  ∃ (j : Nat) (hj : j < mine.val.length) (hm : (mine.val[j]).val < v.val.length),
    pre <+: (v.val[(mine.val[j]).val]).g_arms.val

theorem search_loop {v : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.PathCert} {mine : alloc.vec.Vec Std.Usize}
    {sib : alloc.vec.Vec Std.U32} {found : Bool} {q : Std.Usize}
    (h : certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1_loop1 v mine sib found q = ok true) :
    found = true ∨ Listed v mine sib.val := by
  unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1_loop1 at h
  refine loop_success _
    (fun (x : Bool × Std.Usize) => x.1 = true → found = true ∨ Listed v mine sib.val)
    (fun r => r = true → found = true ∨ Listed v mine sib.val) ?_ ?_ _ _ (fun h => .inl h) h rfl
  · rintro ⟨f1, q1⟩ ⟨f2, q2⟩ inv step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1_loop1.body at step
    simp only at step inv ⊢
    split at step
    · split at step
      · simp at step
      · peel_bind step as i1 with hi1
        peel_bind step as pc with hpc
        peel_bind step as f3 with hf3
        peel_bind step
        ok_inj step; obtain ⟨rfl, -⟩ := step
        intro hf
        subst hf
        obtain ⟨hq, rfl⟩ := vidx_ok _ _ _ hi1
        obtain ⟨hm, rfl⟩ := vidx_ok _ _ _ hpc
        have := is_prefix_sound hf3
        exact .inr ⟨_, hq, hm, by simpa using this⟩
    · simp at step
  · rintro ⟨f1, q1⟩ y inv step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1_loop1.body at step
    simp only at step inv
    split at step
    · split at step
      · ok_inj step; subst step; exact inv
      · peel_bind step; peel_bind step; peel_bind step; peel_bind step; simp at step
    · ok_inj step; subst step; exact inv

/-! ## Every arm's sibling is listed (the loop over `d`) -/

/-- At arm `e` of `arms`, the other arm `b` (`b + arms[e] = 1`) after `take e arms` is listed. -/
def Sib (v : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.PathCert) (mine : alloc.vec.Vec Std.Usize)
    (arms : List Std.U32) (e : Nat) : Prop :=
  ∃ (he : e < arms.length) (b : Std.U32), b.val + (arms[e]).val = 1 ∧
    Listed v mine (arms.take e ++ [b])

theorem d_loop {v : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.PathCert} {mine : alloc.vec.Vec Std.Usize}
    {arms : alloc.vec.Vec Std.U32} {code : Std.U8} {d : Std.Usize}
    (h : certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1 v code mine arms d =
      ok opt_verify.VALID) :
    code = opt_verify.VALID ∧ ∀ e, d.val ≤ e → e < arms.val.length → Sib v mine arms.val e := by
  unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1 at h
  refine loop_success _
    (fun (x : Std.U8 × Std.Usize) => x.1 = opt_verify.VALID →
      code = opt_verify.VALID ∧ ∀ e, d.val ≤ e → e < x.2.val → Sib v mine arms.val e)
    (fun r => r = opt_verify.VALID →
      code = opt_verify.VALID ∧ ∀ e, d.val ≤ e → e < arms.val.length → Sib v mine arms.val e)
    ?_ ?_ _ _ (fun hc => ⟨hc, fun e h1 h2 => absurd h2 (by show ¬ e < d.val; omega)⟩) h rfl
  · rintro ⟨c1, d1⟩ ⟨c2, d2⟩ inv step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1.body at step
    simp only at step inv ⊢
    split at step
    · rename_i hlt
      split at step
      · rename_i hc1
        peel_bind step as sib with hsib
        peel_bind step as a with ha
        peel_bind step as b with hb
        peel_bind step as sib1 with hsib1
        peel_bind step as found with hfound
        peel_bind step as c3 with hc3
        peel_bind step as d3 with hd3
        ok_inj step; obtain ⟨rfl, rfl⟩ := step
        intro hc3v
        obtain ⟨hcode, hall⟩ := inv hc1
        refine ⟨hcode, fun e h1 h2 => ?_⟩
        have hd3v := BeamcProofs.Ssa.add1_ok _ _ hd3
        rcases Nat.lt_or_ge e d1.val with he | he
        · exact hall e h1 he
        · have he' : e = d1.val := by omega
          subst he'
          have hfound' : found = true := by
            cases found
            · simp at hc3; rw [← hc3] at hc3v; exact absurd hc3v.symm valid_ne_cover
            · rfl
          subst hfound'
          obtain ⟨hia, rfl⟩ := vidx_ok _ _ _ ha
          have hsv := sib_loop _ _ _ (Nat.zero_le _) rfl hsib
          have hbv := UScalar.sub_equiv (1#u32) (arms.val[d1.val])
          rw [hb] at hbv
          have hpush := BeamcProofs.Ssa.push_ok _ _ _ hsib1
          rcases search_loop hfound with hf | hl
          · simp at hf
          · refine ⟨hia, b, by simp at hbv; omega, ?_⟩
            rw [hpush, hsv] at hl
            exact hl
      · ok_inj step
    · ok_inj step
  · rintro ⟨c1, d1⟩ y inv step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop1.body at step
    simp only at step inv
    split at step
    · rename_i hlt
      split at step
      · peel_bind step; peel_bind step; peel_bind step; peel_bind step; peel_bind step
        peel_bind step; peel_bind step; simp at step
      · ok_inj step; subst step; intro hc; exact absurd hc ‹_›
    · rename_i hge
      ok_inj step; subst step
      intro hc
      obtain ⟨hcode, hall⟩ := inv hc
      exact ⟨hcode, fun e h1 h2 => hall e h1 (by simp at hge; omega)⟩

/-! ## The duplicate check keeps a rejection -/

theorem allM_zip_self {f : Std.U32 × Std.U32 → Result Bool} (hf : ∀ x, f (x, x) = ok true) :
    ∀ l : List Std.U32, List.allM f (List.zip l l) = ok true := by
  intro l
  induction l with
  | nil => rfl
  | cons x t ih => simp [List.allM, hf, ih]

/-- Unequal vectors are what `==` on `Vec u32` reports as unequal. -/
theorem vec_eq_false {a b : alloc.vec.Vec Std.U32}
    (h : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 a b = ok false) : a ≠ b := by
  rintro rfl
  unfold alloc.vec.partial_eq.PartialEqVec.eq at h
  rw [if_pos rfl, allM_zip_self] at h
  · simp at h
  · intro x; simp [core.cmp.PartialEqU32]

/-- **The duplicate check**: on `VALID`, every path `mine[j']` with `j ≤ j'` has arms other than
`arms`. -/
theorem dup_loop {v : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.PathCert} {mine : alloc.vec.Vec Std.Usize}
    {arms : alloc.vec.Vec Std.U32} {code : Std.U8} {j : Std.Usize}
    (h : certcheck_mach.path_check.tgt_cover_loop1_loop1_loop0 v code mine arms j =
      ok opt_verify.VALID) :
    code = opt_verify.VALID ∧ ∀ j' (hj' : j' < mine.val.length), j.val ≤ j' →
      ∀ (hm : (mine.val[j']).val < v.val.length), (v.val[(mine.val[j']).val]).g_arms ≠ arms := by
  unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop0 at h
  refine loop_success _
    (fun (x : Std.U8 × Std.Usize) => x.1 = opt_verify.VALID → code = opt_verify.VALID ∧
      ∀ j' (hj' : j' < mine.val.length), j.val ≤ j' → j' < x.2.val →
        ∀ (hm : (mine.val[j']).val < v.val.length), (v.val[(mine.val[j']).val]).g_arms ≠ arms)
    (fun r => r = opt_verify.VALID → code = opt_verify.VALID ∧
      ∀ j' (hj' : j' < mine.val.length), j.val ≤ j' →
        ∀ (hm : (mine.val[j']).val < v.val.length), (v.val[(mine.val[j']).val]).g_arms ≠ arms)
    ?_ ?_ _ _ (fun hc => ⟨hc, fun e _ h1 h2 => absurd h2 (by show ¬ e < j.val; omega)⟩) h rfl
  · rintro ⟨c1, j1⟩ ⟨c2, j2⟩ inv step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop0.body at step
    simp only at step inv ⊢
    split at step
    · split at step
      · rename_i hc1
        peel_bind step as m with hm
        peel_bind step as pc with hpc
        peel_bind step as b with hb
        peel_bind step as c3 with hc3
        peel_bind step as j3 with hj3
        ok_inj step; obtain ⟨rfl, rfl⟩ := step
        intro hv
        have hb' : b = false := by
          cases b
          · rfl
          · simp at hc3; subst hc3; exact absurd hv.symm valid_ne_cover
        subst hb'
        obtain ⟨hcode, hall⟩ := inv hc1
        have hj3v := BeamcProofs.Ssa.add1_ok _ _ hj3
        refine ⟨hcode, fun j' hj' h1 h2 hmm => ?_⟩
        rcases Nat.lt_or_ge j' j1.val with hlt | hge
        · exact hall j' hj' h1 hlt hmm
        · have : j' = j1.val := by omega
          subst this
          obtain ⟨_, hmv⟩ := vidx_ok _ _ _ hm
          obtain ⟨_, hpcv⟩ := vidx_ok _ _ _ hpc
          subst hmv
          subst hpcv
          exact vec_eq_false hb
      · simp at step
    · simp at step
  · rintro ⟨c1, j1⟩ y inv step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop1_loop0.body at step
    simp only at step inv
    split at step
    · split at step
      · peel_bind step; peel_bind step; peel_bind step; peel_bind step; peel_bind step
        simp at step
      · ok_inj step; subst step; intro hc; exact absurd hc ‹_›
    · rename_i hge
      ok_inj step; subst step
      intro hc
      obtain ⟨hcode, hall⟩ := inv hc
      exact ⟨hcode, fun e he h1 hm => hall e he h1 (by simp at hge; omega) hm⟩

/-! ## One path of a cut (the loop over `i`) -/

/-- Path `mine[i]`: its arms drive segment `ci` to an end, and every sibling arm is listed. -/
def Good (segs : Slice opt_verify.seg.Segment) (v : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.PathCert)
    (mine : alloc.vec.Vec Std.Usize) (ci i : Nat) : Prop :=
  ∃ (hi : i < mine.val.length) (hm : (mine.val[i]).val < v.val.length)
    (hs : ci < segs.val.length),
    (∃ tr, ArmRun segs.val[ci] 0 (v.val[(mine.val[i]).val]).g_arms.val tr) ∧
    (∀ e, e < (v.val[(mine.val[i]).val]).g_arms.val.length →
      Sib v mine (v.val[(mine.val[i]).val]).g_arms.val e) ∧
    ∀ j' (hj' : j' < mine.val.length), i < j' → ∀ (hm' : (mine.val[j']).val < v.val.length),
      (v.val[(mine.val[j']).val]).g_arms ≠ v.val[(mine.val[i]).val].g_arms

theorem if_code {b : Bool} {code c' : Std.U8}
    (h : (if b then ok code else ok certcheck.CC_COVER) = ok c') (hv : c' = opt_verify.VALID) :
    b = true ∧ code = opt_verify.VALID := by
  cases b
  · simp at h; subst h; exact absurd hv.symm valid_ne_cover
  · simp at h; exact ⟨rfl, h ▸ hv⟩

theorem i_loop {segs : Slice opt_verify.seg.Segment} {v : alloc.vec.Vec BeamcCore.Opt.opt_verify.cut.PathCert}
    {code : Std.U8} {ci : Std.Usize} {mine : alloc.vec.Vec Std.Usize} {i : Std.Usize}
    (h : certcheck_mach.path_check.tgt_cover_loop1_loop1 segs v code ci mine i =
      ok opt_verify.VALID) :
    code = opt_verify.VALID ∧
      ∀ i', i.val ≤ i' → i' < mine.val.length → Good segs v mine ci.val i' := by
  unfold certcheck_mach.path_check.tgt_cover_loop1_loop1 at h
  refine loop_success _
    (fun (x : Std.U8 × Std.Usize) => x.1 = opt_verify.VALID →
      code = opt_verify.VALID ∧ ∀ i', i.val ≤ i' → i' < x.2.val → Good segs v mine ci.val i')
    (fun r => r = opt_verify.VALID →
      code = opt_verify.VALID ∧
        ∀ i', i.val ≤ i' → i' < mine.val.length → Good segs v mine ci.val i')
    ?_ ?_ _ _ (fun hc => ⟨hc, fun e h1 h2 => absurd h2 (by show ¬ e < i.val; omega)⟩) h rfl
  · rintro ⟨c1, i1⟩ ⟨c2, i2⟩ inv step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop1.body at step
    simp only at step inv ⊢
    split at step
    · split at step
      · rename_i hc1
        peel_bind step as m with hm
        peel_bind step as pc with hpc
        peel_bind step as sg with hsg
        peel_bind step as b with hb
        peel_bind step as cA with hcA
        peel_bind step as j with hj
        peel_bind step as cB with hcB
        peel_bind step as cC with hcC
        peel_bind step as i3 with hi3
        ok_inj step; obtain ⟨rfl, rfl⟩ := step
        intro hv
        obtain ⟨hvB, hsibs⟩ := d_loop (hv ▸ hcC)
        obtain ⟨hvA, hdup⟩ := dup_loop (hvB ▸ hcB)
        obtain ⟨rfl, -⟩ := if_code hcA hvA
        obtain ⟨hcode, hall⟩ := inv hc1
        have hi3v := BeamcProofs.Ssa.add1_ok _ _ hi3
        refine ⟨hcode, fun i' h1 h2 => ?_⟩
        rcases Nat.lt_or_ge i' i1.val with hlt | hge
        · exact hall i' h1 hlt
        · have : i' = i1.val := by omega
          subst this
          obtain ⟨hmi, rfl⟩ := vidx_ok _ _ _ hm
          obtain ⟨hpi, rfl⟩ := vidx_ok _ _ _ hpc
          obtain ⟨hsi, rfl⟩ := sidx_ok _ _ _ hsg
          obtain ⟨tr, hr⟩ := arms_reach_end_sound hb
          have hj1 : j.val = i1.val + 1 := BeamcProofs.Ssa.add1_ok _ _ hj
          exact ⟨hmi, hpi, hsi, ⟨tr, by simpa using hr⟩, fun e he => hsibs e (Nat.zero_le _) he,
            fun j' hj' hlt hm' => hdup j' hj' (by omega) hm'⟩
      · simp at step
    · simp at step
  · rintro ⟨c1, i1⟩ y inv step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop1.body at step
    simp only at step inv
    split at step
    · split at step
      · peel_bind step; peel_bind step; peel_bind step; peel_bind step; peel_bind step
        peel_bind step; peel_bind step; peel_bind step; peel_bind step; simp at step
      · ok_inj step; subst step; intro hc; exact absurd hc ‹_›
    · rename_i hge
      ok_inj step; subst step
      intro hc
      obtain ⟨hcode, hall⟩ := inv hc
      exact ⟨hcode, fun e h1 h2 => hall e h1 (by simp at hge; omega)⟩

/-! ## The paths of a cut (`mine`) -/

/-- `x` is listed in `m`. -/
def InMine (m : alloc.vec.Vec Std.Usize) (x : Nat) : Prop :=
  ∃ (j : Nat) (hj : j < m.val.length), (m.val[j]).val = x

theorem inMine_push {m m' : alloc.vec.Vec Std.Usize} {a : Std.Usize}
    (h : alloc.vec.Vec.push m a = ok m') (x : Nat) : InMine m' x ↔ InMine m x ∨ a.val = x := by
  have hv := BeamcProofs.Ssa.push_ok _ _ _ h
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : j < m.val.length + 1 := by rw [hv] at hj; simpa using hj
    rcases Nat.lt_or_ge j m.val.length with hl | hl
    · exact .inl ⟨j, hl, by simp [hv, List.getElem_append_left hl]⟩
    · have : j = m.val.length := by omega
      subst this
      exact .inr (by simp [hv])
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by rw [hv]; simp; omega, by simp [hv, List.getElem_append_left hj]⟩
    · exact ⟨m.val.length, by rw [hv]; simp, by simp [hv]⟩

theorem path_of_cut_lt {c : BeamcCore.Opt.opt_verify.cut.CutCert} {p ci : Std.Usize} {b : Bool}
    (h : certcheck_mach.path_check.path_of_cut c p ci = ok b) : p.val < c.paths.val.length := by
  unfold certcheck_mach.path_check.path_of_cut at h
  obtain ⟨pc, hpc, -⟩ := (bind_eq_ok _ _ _).mp h
  exact (vidx_ok _ _ _ hpc).1

theorem pathOfCut_iff {c : BeamcCore.Opt.opt_verify.cut.CutCert} {p ci : Std.Usize} {b : Bool}
    (h : certcheck_mach.path_check.path_of_cut c p ci = ok b) :
    PathOfCut c p.val ci.val ↔ b = true := by
  constructor
  · rintro ⟨-, p', ci', hp, hc, h'⟩
    have e1 : p' = p := UScalar.eq_of_val_eq hp
    have e2 : ci' = ci := UScalar.eq_of_val_eq hc
    subst e1 e2
    rw [h] at h'
    exact Result.ok_injective h'
  · rintro rfl
    exact ⟨path_of_cut_lt h, p, ci, rfl, rfl, h⟩

theorem mine_loop {c : BeamcCore.Opt.opt_verify.cut.CutCert} {ci : Std.Usize} :
    ∀ (mine : alloc.vec.Vec Std.Usize) (p : Std.Usize) r,
      (∀ x, InMine mine x ↔ x < p.val ∧ PathOfCut c x ci.val) →
      certcheck_mach.path_check.tgt_cover_loop1_loop0 c ci mine p = ok r →
      r.1 = c.cuts ∧ r.2.1 = c.paths ∧ r.2.2.1 = c.inv ∧ r.2.2.2.1 = c.pure ∧
        ∀ x, InMine r.2.2.2.2 x ↔ PathOfCut c x ci.val := by
  intro mine p r hinv h
  unfold certcheck_mach.path_check.tgt_cover_loop1_loop0 at h
  refine loop_success _
    (fun (x : alloc.vec.Vec Std.Usize × Std.Usize) =>
      ∀ y, InMine x.1 y ↔ y < x.2.val ∧ PathOfCut c y ci.val)
    (fun r => r.1 = c.cuts ∧ r.2.1 = c.paths ∧ r.2.2.1 = c.inv ∧ r.2.2.2.1 = c.pure ∧
        ∀ x, InMine r.2.2.2.2 x ↔ PathOfCut c x ci.val) ?_ ?_ _ _ hinv h
  · rintro ⟨m1, p1⟩ ⟨m2, p2⟩ inv step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop0.body at step
    simp only at step inv ⊢
    split at step
    · peel_bind step as b with hb
      peel_bind step as m3 with hm3
      peel_bind step as p3 with hp3
      ok_inj step; obtain ⟨rfl, rfl⟩ := step
      have hp3v := BeamcProofs.Ssa.add1_ok _ _ hp3
      have hiff := pathOfCut_iff hb
      intro y
      rw [hp3v]
      cases b
      · simp at hm3; subst hm3
        rw [inv y]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rcases Nat.lt_or_ge y p1.val with hl | hl
          · exact hl
          · have : y = p1.val := by omega
            subst this; exact absurd (hiff.mp h2) (by simp)
      · simp at hm3
        rw [inMine_push hm3, inv y]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨by omega, hiff.mpr rfl⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge y p1.val with hl | hl
          · exact .inl ⟨hl, h2⟩
          · exact .inr (by omega)
    · simp at step
  · rintro ⟨m1, p1⟩ y inv step
    unfold certcheck_mach.path_check.tgt_cover_loop1_loop0.body at step
    simp only at step inv
    split at step
    · peel_bind step; peel_bind step; peel_bind step; simp at step
    · rename_i hge
      ok_inj step; subst step
      refine ⟨rfl, rfl, rfl, rfl, fun x => ?_⟩
      rw [inv x]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        obtain ⟨hp, -⟩ := h
        have : ¬ p1.val < c.paths.val.length := by simpa using hge
        omega

/-! ## Every cut (the loop over `ci`) -/

/-- Cut `ci` is covered: some path starts at it, and every path starting at it drives its segment
from step 0 to an end and has every sibling arm listed among the paths of `ci`. -/
def CutGood (segs : Slice opt_verify.seg.Segment) (c : BeamcCore.Opt.opt_verify.cut.CutCert) (ci : Nat) :
    Prop :=
  (∃ x, PathOfCut c x ci) ∧
  (∀ x, PathOfCut c x ci → ∃ (hx : x < c.paths.val.length) (hs : ci < segs.val.length),
    (∃ tr, ArmRun segs.val[ci] 0 (c.paths.val[x]).g_arms.val tr) ∧
    ∀ e (he : e < (c.paths.val[x]).g_arms.val.length), ∃ b : Std.U32,
      b.val + ((c.paths.val[x]).g_arms.val[e]).val = 1 ∧
      ∃ (y : Nat) (hy : y < c.paths.val.length), PathOfCut c y ci ∧
        (c.paths.val[x]).g_arms.val.take e ++ [b] <+: (c.paths.val[y]).g_arms.val) ∧
  ∀ x y (hx : x < c.paths.val.length) (hy : y < c.paths.val.length), PathOfCut c x ci →
    PathOfCut c y ci → (c.paths.val[x]).g_arms = (c.paths.val[y]).g_arms → x = y

theorem cutGood_of {segs : Slice opt_verify.seg.Segment} {c : BeamcCore.Opt.opt_verify.cut.CutCert}
    {ci : Std.Usize} {mine : alloc.vec.Vec Std.Usize}
    (hmine : ∀ x, InMine mine x ↔ PathOfCut c x ci.val) (hne : mine.val ≠ [])
    (hgood : ∀ i', 0 ≤ i' → i' < mine.val.length → Good segs c.paths mine ci.val i') :
    CutGood segs c ci.val := by
  refine ⟨?_, fun x hx => ?_, fun x y hx hy px py he => ?_⟩
  · obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
    have h0 : 0 < mine.val.length := by rw [hal]; simp
    exact ⟨_, (hmine _).mp ⟨0, h0, rfl⟩⟩
  · obtain ⟨j, hj, rfl⟩ := (hmine x).mpr hx
    obtain ⟨hi, hm, hs, ⟨tr, hr⟩, hsib, -⟩ := hgood j (Nat.zero_le _) hj
    refine ⟨hm, hs, ⟨tr, hr⟩, fun e he => ?_⟩
    obtain ⟨_, b, hb, hl⟩ := hsib e he
    obtain ⟨j', hj', hm', hpre⟩ := hl
    exact ⟨b, hb, _, hm', (hmine _).mp ⟨j', hj', rfl⟩, hpre⟩
  · obtain ⟨jx, hjx, ex⟩ := (hmine x).mpr px
    obtain ⟨jy, hjy, ey⟩ := (hmine y).mpr py
    subst ex ey
    rcases Nat.lt_trichotomy jx jy with hlt | heq | hgt
    · obtain ⟨_, _, _, _, _, hd⟩ := hgood jx (Nat.zero_le _) hjx
      exact absurd he.symm (hd jy hjy hlt hy)
    · subst heq; rfl
    · obtain ⟨_, _, _, _, _, hd⟩ := hgood jy (Nat.zero_le _) hjy
      exact absurd he (hd jx hjx hgt hx)

theorem ci_loop {segs : Slice opt_verify.seg.Segment} {c : BeamcCore.Opt.opt_verify.cut.CutCert}
    {code : Std.U8} {ci : Std.Usize}
    (h : certcheck_mach.path_check.tgt_cover_loop1 segs c code ci = ok opt_verify.VALID) :
    code = opt_verify.VALID ∧ ∀ ci', ci.val ≤ ci' → ci' < segs.val.length → CutGood segs c ci' := by
  unfold certcheck_mach.path_check.tgt_cover_loop1 at h
  refine loop_success _
    (fun (x : BeamcCore.Opt.opt_verify.cut.CutCert × Std.U8 × Std.Usize) => x.1 = c ∧
      (x.2.1 = opt_verify.VALID →
        code = opt_verify.VALID ∧ ∀ ci', ci.val ≤ ci' → ci' < x.2.2.val → CutGood segs c ci'))
    (fun r => r = opt_verify.VALID →
      code = opt_verify.VALID ∧ ∀ ci', ci.val ≤ ci' → ci' < segs.val.length → CutGood segs c ci')
    ?_ ?_ _ _ ⟨rfl, fun hc => ⟨hc, fun e h1 h2 => absurd h2 (by show ¬ e < ci.val; omega)⟩⟩ h rfl
  · rintro ⟨c1, k1, ci1⟩ ⟨c2, k2, ci2⟩ ⟨rfl, inv⟩ step
    unfold certcheck_mach.path_check.tgt_cover_loop1.body at step
    simp only at step inv ⊢
    split at step
    · split at step
      · rename_i hk1
        peel_bind step as ⟨w0, w1, w2, w3, mine⟩ with hmine
        obtain ⟨e0, e1, e2, e3, hmem⟩ := mine_loop _ _ _ (fun x => by
          constructor
          · rintro ⟨j, hj, -⟩; simp at hj
          · rintro ⟨h, -⟩; simp at h) hmine
        simp only at e0 e1 e2 e3 hmem
        subst e0 e1 e2 e3
        peel_bind step as b with hb
        peel_bind step as kA with hkA
        peel_bind step as kB with hkB
        peel_bind step as ci3 with hci3
        ok_inj step; obtain ⟨rfl, rfl, rfl⟩ := step
        refine ⟨rfl, fun hv => ?_⟩
        obtain ⟨hvA, hgood⟩ := i_loop (hv ▸ hkB)
        have hb' : b = false := by
          cases b
          · rfl
          · simp at hkA; subst hkA; exact absurd hvA.symm valid_ne_cover
        subst hb'
        simp at hkA; subst hkA
        obtain ⟨hcode, hall⟩ := inv hk1
        have hci3v := BeamcProofs.Ssa.add1_ok _ _ hci3
        refine ⟨hcode, fun ci' h1 h2 => ?_⟩
        rcases Nat.lt_or_ge ci' ci1.val with hlt | hge
        · exact hall ci' h1 hlt
        · have : ci' = ci1.val := by omega
          subst this
          have hne : mine.val ≠ [] := by
            unfold alloc.vec.Vec.is_empty at hb
            have h2 := Result.ok_injective hb
            intro he; simp [he] at h2
          exact cutGood_of hmem hne hgood
      · simp at step
    · simp at step
  · rintro ⟨c1, k1, ci1⟩ y ⟨rfl, inv⟩ step
    unfold certcheck_mach.path_check.tgt_cover_loop1.body at step
    simp only at step inv
    split at step
    · split at step
      · peel_bind step as ⟨w0, w1, w2, w3, mine⟩
        peel_bind step; peel_bind step; peel_bind step; peel_bind step; simp at step
      · ok_inj step; subst step; intro hc; exact absurd hc ‹_›
    · rename_i hge
      ok_inj step; subst step
      intro hc
      obtain ⟨hcode, hall⟩ := inv hc
      exact ⟨hcode, fun e h1 h2 => hall e h1 (by simp at hge; omega)⟩

/-! ## No exception handlers (the first loop) -/

theorem handler_loop {segs : Slice opt_verify.seg.Segment} {code : Std.U8} {si : Std.Usize}
    (h : certcheck_mach.path_check.tgt_cover_loop0 segs code si = ok opt_verify.VALID) :
    code = opt_verify.VALID ∧ ∀ s' (hs : s' < segs.val.length), si.val ≤ s' →
      certcheck_mach.path_check.has_handler segs.val[s'] = ok false := by
  unfold certcheck_mach.path_check.tgt_cover_loop0 at h
  refine loop_success _
    (fun (x : Std.U8 × Std.Usize) => x.1 = opt_verify.VALID →
      code = opt_verify.VALID ∧ ∀ s' (hs : s' < segs.val.length), si.val ≤ s' → s' < x.2.val →
        certcheck_mach.path_check.has_handler segs.val[s'] = ok false)
    (fun r => r = opt_verify.VALID →
      code = opt_verify.VALID ∧ ∀ s' (hs : s' < segs.val.length), si.val ≤ s' →
        certcheck_mach.path_check.has_handler segs.val[s'] = ok false)
    ?_ ?_ _ _ (fun hc => ⟨hc, fun e hs h1 h2 => absurd h2 (by show ¬ e < si.val; omega)⟩) h rfl
  · rintro ⟨k1, s1⟩ ⟨k2, s2⟩ inv step
    unfold certcheck_mach.path_check.tgt_cover_loop0.body at step
    simp only at step inv ⊢
    split at step
    · split at step
      · rename_i hk1
        peel_bind step as sg with hsg
        peel_bind step as b with hb
        peel_bind step as kA with hkA
        peel_bind step as s3 with hs3
        ok_inj step; obtain ⟨rfl, rfl⟩ := step
        intro hv
        have hb' : b = false := by
          cases b
          · rfl
          · simp at hkA; subst hkA; exact absurd hv.symm valid_ne_cover
        subst hb'
        obtain ⟨hcode, hall⟩ := inv hk1
        have hs3v := BeamcProofs.Ssa.add1_ok _ _ hs3
        refine ⟨hcode, fun s' hs h1 h2 => ?_⟩
        rcases Nat.lt_or_ge s' s1.val with hlt | hge
        · exact hall s' hs h1 hlt
        · have : s' = s1.val := by omega
          subst this
          obtain ⟨_, hsgv⟩ := sidx_ok _ _ _ hsg
          rw [hsgv] at hb
          exact hb
      · simp at step
    · simp at step
  · rintro ⟨k1, s1⟩ y inv step
    unfold certcheck_mach.path_check.tgt_cover_loop0.body at step
    simp only at step inv
    split at step
    · split at step
      · peel_bind step; peel_bind step; peel_bind step; peel_bind step; simp at step
      · ok_inj step; subst step; intro hc; exact absurd hc ‹_›
    · rename_i hge
      ok_inj step; subst step
      intro hc
      obtain ⟨hcode, hall⟩ := inv hc
      exact ⟨hcode, fun e hs h1 => hall e hs h1 (by simp at hge; omega)⟩

/-! ## Rule 4 -/

/-- **Rule 4 (`cover_complete`)**: an accepted `tgt_cover` gives no exception handler in any
segment, and every cut covered (`CutGood`). -/
theorem tgt_cover_sound {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert}
    (h : certcheck_mach.path_check.tgt_cover segs cert = ok opt_verify.VALID) :
    (∀ s' (hs : s' < segs.val.length),
      certcheck_mach.path_check.has_handler segs.val[s'] = ok false) ∧
    ∀ ci, ci < segs.val.length → CutGood segs cert.cut ci := by
  unfold certcheck_mach.path_check.tgt_cover at h
  peel_bind h as code with hcode
  obtain ⟨hv, hall⟩ := ci_loop h
  obtain ⟨-, hh⟩ := handler_loop (hv ▸ hcode)
  exact ⟨fun s' hs => hh s' hs (Nat.zero_le _), fun ci hci => hall ci (Nat.zero_le _) hci⟩

end BeamcProofs.CertCheck.TgtCover
