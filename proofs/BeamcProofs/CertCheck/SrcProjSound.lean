import BeamcProofs.CertCheck.SrcProj
import BeamcProofs.CertCheck.ApplySrcProjs

/-!
# Soundness specification for `certcheck_mach::path_check::src_projs`

Tracks the exact provenance of every `SrcProj` emitted by `src_projs(f, pc, px)` with
`p.at = BeamcCore.CertCheck.ssa_sym.sym.NONE`: assuming no barrier pair uses `NONE` as its target
step, every such entry comes from a `TupleGet`, `ConsHead`, or `ConsTail` instruction in the open
straight-line prefix of the single starting block (no block terminators, no `left` rows, and no
`row_closes_proj` instructions before it), with `p.obj` equal to the instruction's exact source
operand (because `al` is always empty).
-/

namespace BeamcProofs.CertCheck.SrcProjSound

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcCore.Opt

private abbrev NONE32 : U32 := BeamcCore.CertCheck.ssa_sym.sym.NONE

private theorem u32_add_one {i i2 : U32} (h : i + 1#u32 = ok i2) : i2.val = i.val + 1 := by
  have hs := UScalar.add_equiv i 1#u32
  rw [h] at hs; simp at hs; omega

private theorem usize_add_one {i i2 : Usize} (h : i + 1#usize = ok i2) : i2.val = i.val + 1 := by
  have hs := UScalar.add_equiv i 1#usize
  rw [h] at hs; simp at hs; omega

/-- Every row `ss' < ss` is an open non-left instruction row in the single starting block
(no terminators, no `left` rows, and no `row_closes_proj` instructions). -/
def OpenBefore (f : ssa.SsaFunction) (pc : opt_verify.cut.PathCert) (ss : Nat) : Prop :=
  ∀ ss' < ss, ∀ (hss : ss' < 2 ^ 32),
    ∃ (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
      certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
      f.blocks.val[b.val]? = some sb ∧
      sb.instrs.val[k.val]? = some ins ∧
      certcheck_mach.path_check.row_closes_proj ins = ok false

/-- `row_closes_proj ins = ok false` implies `ins` is one of the field-read projections
or a debug `Line` row. -/
theorem row_closes_proj_false_pure {ins : ssa.SsaInstr}
    (h : certcheck_mach.path_check.row_closes_proj ins = ok false) :
    match ins with
    | .TupleGet _ _ _ | .ConsHead _ _ | .ConsTail _ _ | .Line _ => True
    | _ => False := by
  unfold certcheck_mach.path_check.row_closes_proj at h
  peel_bind h as o with ho
  split at h
  · ok_inj h
  · cases ins <;> simp at h ⊢

/-- Every `alias_lookup` either returns its input or an entry present in `al`. -/
theorem alias_lookup_mem {al : Slice (U32 × U32)} {v u : U32}
    (h : certcheck_mach.path_check.alias_lookup al v = ok u) :
    u = v ∨ (v, u) ∈ al.val := by
  unfold certcheck_mach.path_check.alias_lookup at h
  unfold certcheck_mach.path_check.alias_lookup_loop at h
  exact BeamcProofs.Opt.Escape.loop_success _
    (fun _ => True)
    (fun r => r = v ∨ (v, r) ∈ al.val)
    (fun i _ _ st => by
      unfold certcheck_mach.path_check.alias_lookup_loop.body at st; dsimp only at st
      split at st
      · peel_bind st as ⟨k, val⟩ with hp
        obtain ⟨hilt, hget⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hp
        change (if k = v then _ else _) = _ at st
        split at st
        · simp at st
        · peel_bind st as i1; ok_inj st; subst st; trivial
      · simp at st)
    (fun i r _ st => by
      unfold certcheck_mach.path_check.alias_lookup_loop.body at st; dsimp only at st
      split at st
      · peel_bind st as ⟨k, val⟩ with hp
        obtain ⟨hilt, hget⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hp
        change (if k = v then _ else _) = _ at st
        split at st
        · rename_i heq
          ok_inj st; subst st; subst heq
          exact .inr (by rw [hget]; exact List.getElem_mem hilt)
        · peel_bind st as i1; simp at st
      · ok_inj st; subst st; exact .inl rfl)
    0#usize u trivial h

/-- Provenance of entries in `out`: either `p.at ≠ NONE` (belongs to some barrier step or is
deferred), or `p.at = NONE` and comes from an open instruction row `ss' < ss` in the single
starting block with no pair at or before `ss'` and exact source operand `p.obj`. -/
def OutOk (f : ssa.SsaFunction) (pc : opt_verify.cut.PathCert) (px : certfmt.PathExt)
    (ss : Nat) (out : List certcheck_mach.path_check.SrcProj) : Prop :=
  ∀ p ∈ out, p.at = NONE32 →
    ∃ ss' < ss, ∃ (hss : ss' < 2 ^ 32),
      (∀ pr ∈ px.pairs.val, ss' < pr.2.val) ∧
      OpenBefore f pc ss' ∧
      ∃ (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
        certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
        f.blocks.val[b.val]? = some sb ∧
        sb.instrs.val[k.val]? = some ins ∧
        match ins with
        | .TupleGet dst tuple idx =>
          p.obj = tuple ∧
          p.tag = abi.TAG_PRIMARY_BOXED ∧
          p.size.val = 2 + idx.val ∧
          p.dst = dst ∧
          p.off.val = 8 * idx.val + 6
        | .ConsHead dst list =>
          p.obj = list ∧
          p.tag = abi.TAG_PRIMARY_LIST ∧
          p.size = 0#i64 ∧
          p.dst = dst ∧
          p.off = (-1)#i64
        | .ConsTail dst list =>
          p.obj = list ∧
          p.tag = abi.TAG_PRIMARY_LIST ∧
          p.size = 0#i64 ∧
          p.dst = dst ∧
          p.off = 7#i64
        | _ => False

theorem outOk_mono {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert} {px : certfmt.PathExt}
    {ss ss1 : Nat} {out : List certcheck_mach.path_check.SrcProj}
    (hle : ss ≤ ss1) (h : OutOk f pc px ss out) :
    OutOk f pc px ss1 out := by
  intro p hp hnone
  obtain ⟨ss', hlt, rest⟩ := h p hp hnone
  exact ⟨ss', Nat.lt_of_lt_of_le hlt hle, rest⟩

private theorem pairs_loop_preserves {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert}
    {ss : Nat} {ss_u : U32} (hss_eq : ss_u.val = ss)
    {px : certfmt.PathExt}
    {al al1 : alloc.vec.Vec (U32 × U32)}
    {at_ at1 : U32} {open_ open1 : Bool} {oh oh1 : Bool} {pi : Usize}
    {v4 v5 v6 i v7 v8}
    (h : certcheck_mach.path_check.src_projs_loop2_loop0 px al at_ open_ ss_u oh pi =
      ok (v4, v5, v6, i, v7, v8, al1, at1, open1, oh1))
    (hpx : ∀ pr ∈ px.pairs.val, pr.1 ≠ NONE32)
    (hal0 : al.val = [])
    (hopen : open_ = true → at_ = NONE32 →
      OpenBefore f pc ss ∧ ∀ pr ∈ px.pairs.val, ss ≤ pr.2.val)
    (hpi : ∀ k < pi.val, ∀ pr, px.pairs.val[k]? = some pr → pr.2 ≠ ss_u) :
    v4 = px.pairs ∧
    al1.val = [] ∧
    (oh1 = true → oh = true ∨ at1 ≠ NONE32) ∧
    (open1 = true → at1 = NONE32 →
      OpenBefore f pc ss ∧ ∀ pr ∈ px.pairs.val, ss < pr.2.val) := by
  unfold certcheck_mach.path_check.src_projs_loop2_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => y.1.val = [] ∧
      (y.2.2.2.1 = true → oh = true ∨ y.2.1 ≠ NONE32) ∧
      (y.2.2.1 = true → y.2.1 = NONE32 →
        open_ = true ∧ at_ = NONE32 ∧
        OpenBefore f pc ss ∧
        ∀ k < y.2.2.2.2.val, ∀ pr, px.pairs.val[k]? = some pr → pr.2 ≠ ss_u))
    (fun r => r.1 = px.pairs ∧
      r.2.2.2.2.2.2.1.val = [] ∧
      (r.2.2.2.2.2.2.2.2.2 = true → oh = true ∨ r.2.2.2.2.2.2.2.1 ≠ NONE32) ∧
      (r.2.2.2.2.2.2.2.2.1 = true → r.2.2.2.2.2.2.2.1 = NONE32 →
        OpenBefore f pc ss ∧ ∀ pr ∈ px.pairs.val, ss < pr.2.val))
    ?_ ?_ (al, at_, open_, oh, pi) _
    ⟨hal0, fun hoh => .inl hoh, fun ho ha => ⟨ho, ha, (hopen ho ha).1, hpi⟩⟩ h
  · rintro ⟨a, at0, op, oh0, j⟩ x' ⟨ha0, hoh_inv, hop⟩ step
    unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as ⟨p1, p2⟩ with hp
      obtain ⟨hjlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
      have hne : p1 ≠ NONE32 := hpx (p1, p2) (by rw [hget]; exact List.getElem_mem hjlt)
      peel_bind step as ⟨a1, at1', op1', oh1'⟩ with hbr
      peel_bind step as j1 with hj1
      ok_inj step; subst step
      split at hbr
      · replace hbr := Result.ok_injective hbr; simp only [Prod.mk.injEq] at hbr
        refine ⟨by rw [← hbr.1]; rfl,
          fun _ => .inr (by rw [← hbr.2.1]; exact hne),
          fun _ ha => absurd (by rw [← hbr.2.1] at ha; exact ha) hne⟩
      · rename_i hne2
        replace hbr := Result.ok_injective hbr; simp only [Prod.mk.injEq] at hbr
        rw [← hbr.1, ← hbr.2.1, ← hbr.2.2.1, ← hbr.2.2.2]
        refine ⟨ha0, hoh_inv, fun hop' ha' => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hop hop' ha'
        refine ⟨h1, h2, h3, fun k hk pr hpr => ?_⟩
        have hj1v := usize_add_one hj1
        by_cases hkj : k < j.val
        · exact h4 k hkj pr hpr
        · have heq : k = j.val := by dsimp only at hk; omega
          subst heq
          rw [List.getElem?_eq_getElem hjlt, ← hget] at hpr
          cases hpr; exact hne2
    · simp at step
  · rintro ⟨a, at0, op, oh0, j⟩ r ⟨ha0, hoh_inv, hop⟩ step
    unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as ⟨p1, p2⟩
      peel_bind step as ⟨a1, at1', op1', oh1'⟩
      peel_bind step as j1; simp at step
    · rename_i hge
      ok_inj step; subst step
      refine ⟨rfl, ha0, hoh_inv, fun hop' ha' => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hop hop' ha'
      refine ⟨h3, fun pr hpr => ?_⟩
      obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp hpr
      have hk : k < px.pairs.val.length := (List.getElem?_eq_some_iff.mp hget).1
      have hjge : px.pairs.val.length ≤ j.val := by simpa using hge
      have hne := h4 k (Nat.lt_of_lt_of_le hk hjge) pr hget
      have hle : ss ≤ pr.2.val := (hopen h1 h2).2 pr hpr
      have hnv : pr.2.val ≠ ss := fun e => hne (UScalar.eq_of_val_eq (by omega))
      omega

/-- `src_projs_loop1 v true 0#usize = ok true` guarantees `v.val.Nodup`. -/
theorem src_projs_nodup_ok {v : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.src_projs_loop1 v true 0#usize = ok true) :
    v.val.Nodup := by
  have hinner : ∀ (di : Usize) (b : Bool) (dj : Usize) (b1 : Bool),
      certcheck_mach.path_check.src_projs_loop1_loop0 v b di dj = ok b1 →
      (b1 = true → b = true ∧ ∀ j, dj.val ≤ j → j < v.val.length → v.val[di.val]? ≠ v.val[j]?) := by
    intro di b dj b1 hl
    unfold certcheck_mach.path_check.src_projs_loop1_loop0 at hl
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun y => (y.1 = true → b = true) ∧
        (y.1 = true → ∀ j, dj.val ≤ j → j < y.2.val → v.val[di.val]? ≠ v.val[j]?))
      (fun r => r = true → b = true ∧ ∀ j, dj.val ≤ j → j < v.val.length → v.val[di.val]? ≠ v.val[j]?)
      (fun ⟨b0, j0⟩ _ hinv st => by
        unfold certcheck_mach.path_check.src_projs_loop1_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as x1 with hx1
          peel_bind st as x2 with hx2
          peel_bind st as b2 with hb2
          peel_bind st as j1 with hj1
          have hj1v : j1.val = j0.val + 1 := usize_add_one hj1
          have st' := Result.ok_injective st
          simp only [ControlFlow.cont.injEq] at st'
          rw [← st']
          obtain ⟨hdlt, hg1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx1
          obtain ⟨hjlt, hg2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx2
          refine ⟨fun hb2t => by split at hb2 <;> (ok_inj hb2; simp_all [hinv.1]), fun hb2t j h1 h2 => ?_⟩
          dsimp only at h2
          split at hb2
          · ok_inj hb2; simp_all
          · rename_i hne
            ok_inj hb2; subst b2
            by_cases hjj : j = j0.val
            · subst j
              rw [List.getElem?_eq_getElem hdlt, List.getElem?_eq_getElem hjlt, ← hg1, ← hg2]
              exact fun he => hne (Option.some.inj he)
            · exact hinv.2 hb2t j h1 (by have h2' : j < j1.val := h2; rw [hj1v] at h2'; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2') hjj)
        · simp at st)
      (fun ⟨b0, j0⟩ r hinv st => by
        unfold certcheck_mach.path_check.src_projs_loop1_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _; simp at st
        · rename_i hge
          have hgev : v.val.length ≤ j0.val := by
            have : ¬ (j0.val < v.val.length) := by simpa [alloc.vec.Vec.len] using hge
            omega
          have st' := Result.ok_injective st
          simp only [ControlFlow.done.injEq] at st'
          rw [← st']
          exact fun hr => ⟨hinv.1 hr, fun j h1 h2 => hinv.2 hr j h1 (Nat.lt_of_lt_of_le h2 hgev)⟩)
      (b, dj) b1 ⟨id, fun _ j h1 h2 => absurd h2 (Nat.not_lt_of_ge h1)⟩ hl
  unfold certcheck_mach.path_check.src_projs_loop1 at h
  have hall : ∀ i j, i < j → j < v.val.length → v.val[i]? ≠ v.val[j]? := by
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y => y.1 = true → ∀ i j, i < y.2.val → i < j → j < v.val.length → v.val[i]? ≠ v.val[j]?)
      (fun r => r = true → ∀ i j, i < j → j < v.val.length → v.val[i]? ≠ v.val[j]?)
      (fun ⟨b0, i0⟩ _ hinv st => by
        unfold certcheck_mach.path_check.src_projs_loop1.body at st; dsimp only at st
        split at st
        · peel_bind st as dj with hdj
          peel_bind st as b1 with hb1
          peel_bind st as i1 with hi1
          have hdjv : dj.val = i0.val + 1 := usize_add_one hdj
          have hi1v : i1.val = i0.val + 1 := usize_add_one hi1
          have st' := Result.ok_injective st
          simp only [ControlFlow.cont.injEq] at st'
          rw [← st']
          intro hb1t i j hi hj1 hj2
          dsimp only at hi
          obtain ⟨hb0t, hno⟩ := hinner i0 b0 dj b1 hb1 hb1t
          by_cases hii : i = i0.val
          · subst i; exact hno j (by omega) hj2
          · exact hinv hb0t i j (by have hi' : i < i1.val := hi; rw [hi1v] at hi'; exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi') hii) hj1 hj2
        · simp at st)
      (fun ⟨b0, i0⟩ r hinv st => by
        unfold certcheck_mach.path_check.src_projs_loop1.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; simp at st
        · rename_i hge
          have hgev : v.val.length ≤ i0.val := by
            have : ¬ (i0.val < v.val.length) := by simpa [alloc.vec.Vec.len] using hge
            omega
          have st' := Result.ok_injective st
          simp only [ControlFlow.done.injEq] at st'
          rw [← st']
          exact fun hr i j hij hj => hinv hr i j (Nat.lt_of_lt_of_le (Nat.lt_trans hij hj) hgev) hij hj)
      (true, 0#usize) true (fun _ i _ hi => absurd hi (Nat.not_lt_zero _)) h rfl
  refine List.nodup_iff_getElem?_ne_getElem?.mpr fun i j hij hj he => ?_
  exact hall i j hij hj he

/-- Soundness of `src_projs`: assuming no barrier pair uses `NONE`, every entry emitted with
`p.at = NONE` comes from an open `TupleGet`, `ConsHead`, or `ConsTail` in the single starting
block with exact source operand `p.obj`. -/
theorem src_projs_none_spec {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert} {px : certfmt.PathExt}
    {out : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    (h : certcheck_mach.path_check.src_projs f pc px = ok out)
    (hpx : ∀ pr ∈ px.pairs.val, pr.1 ≠ NONE32) :
    ∃ (n : U32), OutOk f pc px n.val out.val := by
  unfold certcheck_mach.path_check.src_projs at h
  obtain ⟨⟨f1, v, v1, v2, v3, pe, n⟩, hl0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨fbn, hnodup, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hpc_eq : ({ g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe } :
      opt_verify.cut.PathCert) = pc := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => (opt_verify.cut.PathCert.mk r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1) = pc)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  have hf1_eq : f1 = f := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True) (fun r => r.1 = f)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  refine ⟨n, ?_⟩
  rw [hf1_eq] at h
  have : OutOk f { g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe }
      px n.val out.val := by
    let pc' : opt_verify.cut.PathCert :=
      { g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe }
    unfold certcheck_mach.path_check.src_projs_loop2 at h
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y =>
        y.1 = f ∧
        y.2.1.pairs = px.pairs ∧
        (∀ pr ∈ y.2.1.pairs.val, pr.1 ≠ NONE32) ∧
        y.2.2.2.1.val = [] ∧
        OutOk f pc' px y.2.2.2.2.2.2.2.val y.2.2.1.val ∧
        (y.2.2.2.2.2.1 = true → y.2.2.2.2.1 = NONE32 →
          OpenBefore f pc' y.2.2.2.2.2.2.2.val ∧
          ∀ pr ∈ px.pairs.val, y.2.2.2.2.2.2.2.val ≤ pr.2.val) ∧
        y.2.2.2.2.2.2.2.val ≤ n.val)
      (fun r => OutOk f pc' px n.val r.val)
      ?_ ?_
      (f, px, alloc.vec.Vec.new _, alloc.vec.Vec.new _, NONE32, true, 0#usize, 0#u32) out
      ⟨rfl, rfl, hpx, rfl, (fun _ hp _ => by simp [alloc.vec.Vec.new] at hp),
        (fun _ _ => ⟨fun _ hlt _ => absurd hlt (Nat.not_lt_zero _), fun _ _ => Nat.zero_le _⟩),
        Nat.zero_le _⟩ h
    · rintro ⟨f0, px1, o, al, a, op, cur_bi, ss⟩ x'
        ⟨hf0, hpxeq, hpx1, hal0, ho, hop, hle⟩ step
      dsimp only at hf0 hal0
      rw [hf0] at step
      unfold certcheck_mach.path_check.src_projs_loop2.body at step
      dsimp only at step
      split at step
      · rename_i hlt
        have hsslt : ss.val < n.val := by simpa using hlt
        obtain ⟨⟨v4, v5, v6, i, v7, v8, al1, at1, op1, oh1⟩, hpl, step⟩ :=
          (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨hpx_eq, hal1, hoh1, hop1⟩ := pairs_loop_preserves (ss := ss.val) rfl hpl hpx1 hal0
          (fun h1 h2 => ⟨(hop h1 h2).1, fun pr hpr => (hop h1 h2).2 pr (by dsimp only at hpxeq; rwa [← hpxeq])⟩)
          (fun k hk => absurd hk (Nat.not_lt_zero k))
        have hoh1_ne : oh1 = true → at1 ≠ NONE32 := fun h => by
          rcases hoh1 h with h' | h' <;> [cases h'; exact h']
        have hop1' : op1 = true → at1 = NONE32 →
            OpenBefore f pc' ss.val ∧ ∀ pr ∈ px.pairs.val, ss.val < pr.2.val := fun h1 h2 =>
          ⟨(hop1 h1 h2).1, fun pr hpr => (hop1 h1 h2).2 pr (by dsimp only at hpxeq; rwa [hpxeq])⟩
        peel_bind step as row with hrow
        peel_bind step as ⟨f2, o2, al2, op2, cb1⟩ with hbr
        peel_bind step as ss1 with hss1
        ok_inj step; subst step
        have hss1v := u32_add_one hss1
        match row with
        | none =>
          dsimp only at hbr
          peel_bind hbr as cb2
          replace hbr := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at hbr
          refine ⟨by exact hbr.1.symm, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1,
            by rw [← hbr.2.2.1]; rfl,
            by rw [← hbr.2.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho,
            (fun h => by rw [← hbr.2.2.2.1] at h; cases h),
            by dsimp only; omega⟩
        | some ⟨b, k, left⟩ =>
          dsimp only at hbr
          peel_bind hbr as ⟨sf, v9, v10, b1⟩ with hsm
          replace hbr := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at hbr
          refine ⟨?_, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1, ?_, ?_, ?_, by dsimp only; omega⟩
          · rw [← hbr.1]
            split at hsm
            · obtain ⟨⟨sf1, b2⟩, hoh, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
              have hsf1 : sf1 = f := by
                split at hoh
                · replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh; exact hoh.1.symm
                · obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                  obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                  obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                  obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                  replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh; exact hoh.1.symm
              exact hsm.1.symm.trans hsf1
            · split at hsm
              · ok_inj hsm; exact hsm.1.symm
              · peel_bind hsm as _; peel_bind hsm as _; peel_bind hsm as mp
                cases mp with | mk o3 ins1 =>
                peel_bind hsm as _; peel_bind hsm as bp
                cases bp with | mk v11 b3 =>
                replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm; exact hsm.1.symm
          · dsimp only; rw [← hbr.2.2.1]
            split at hsm
            · obtain ⟨⟨sf1, b2⟩, hoh, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
              rw [← hsm.2.2.1]; exact hal1
            · split at hsm
              · ok_inj hsm; rw [← hsm.2.2.1]; rfl
              · peel_bind hsm as _; peel_bind hsm as _; peel_bind hsm as mp
                cases mp with | mk o3 ins1 =>
                peel_bind hsm as _; peel_bind hsm as bp with hbp
                cases bp with | mk v11 b3 =>
                replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm; rw [← hsm.2.2.1]
                split at hbp <;> (ok_inj hbp; rw [← hbp.1]; first | rfl | exact hal1)
          · dsimp only; rw [← hbr.2.1]
            split at hsm
            · obtain ⟨⟨sf1, b2⟩, hoh, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
              rw [← hsm.2.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho
            · split at hsm
              · ok_inj hsm; rw [← hsm.2.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho
              rename_i hnf
              have hleft : left = false := by cases left with | false => rfl | true => exact absurd rfl hnf
              subst hleft
              peel_bind hsm as sb with hsb
              peel_bind hsm as ins with hins
              peel_bind hsm as mp with hmatch
              cases mp with | mk o3 ins1 =>
              peel_bind hsm as _
              peel_bind hsm as bp
              cases bp with | mk v11 b3 =>
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm; rw [← hsm.2.1]
              obtain ⟨hblt, hsbget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
              obtain ⟨hklt, hinsget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
              have hsb' : f.blocks.val[b.val]? = some sb := by rw [hsbget]; exact List.getElem?_eq_getElem hblt
              have hins' : sb.instrs.val[k.val]? = some ins := by rw [hinsget]; exact List.getElem?_eq_getElem hklt
              split at hmatch
              · rename_i hop1_t
                split at hmatch
                · -- `at1 = NONE`
                  cases ins with
                | TupleGet dst tuple idx =>
                  dsimp only at hmatch
                  peel_bind hmatch as i1 with hi1
                  peel_bind hmatch as i2 with hi2
                  peel_bind hmatch as i3 with hi3
                  peel_bind hmatch as i4 with hi4
                  peel_bind hmatch as i5 with hi5
                  peel_bind hmatch as i6 with hi6
                  peel_bind hmatch as o4 with ho4
                  ok_inj hmatch; rw [← hmatch.1]
                  have ho4eq := BeamcProofs.Ssa.push_ok _ _ _ ho4
                  intro p hp hpnone
                  rw [ho4eq] at hp
                  rcases List.mem_append.mp hp with hp1 | hp2
                  · exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho p hp1 hpnone
                  · have hpEq : p = certcheck_mach.path_check.SrcProj.mk at1 i1 abi.TAG_PRIMARY_BOXED i3 dst i6 := by
                      simpa using hp2
                    subst hpEq
                    have hi2v : i2.val = idx.val := by
                      have hcast : UScalar.hcast .I64 idx = i2 := Result.ok_injective hi2
                      rw [← hcast, UScalar.hcast_val_eq]
                      have hb : idx.val < 2 ^ 32 := idx.hBounds
                      exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
                    have hi3v : i3.val = 2 + idx.val := by
                      have := IScalar.add_equiv 2#i64 i2; rw [hi3] at this; simp at this; omega
                    have hi4v : i4.val = idx.val := by
                      have hcast : UScalar.hcast .I64 idx = i4 := Result.ok_injective hi4
                      rw [← hcast, UScalar.hcast_val_eq]
                      have hb : idx.val < 2 ^ 32 := idx.hBounds
                      exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
                    have hi5v : i5.val = 8 * idx.val := by
                      have := IScalar.mul_equiv 8#i64 i4
                      change (8#i64.mul i4) = ok i5 at hi5; simp [hi5] at this; omega
                    have hi6v : i6.val = 8 * idx.val + 6 := by
                      have := IScalar.add_equiv i5 6#i64; rw [hi6] at this; simp at this; omega
                    have hi1eq : i1 = tuple := by
                      rcases alias_lookup_mem hi1 with rfl | hmem
                      · rfl
                      · rw [BeamcProofs.Ssa.deref_val, hal1] at hmem; cases hmem
                    obtain ⟨hopenB, hnp⟩ := hop1' hop1_t hpnone
                    refine ⟨ss.val, by show ss.val < ss1.val; omega, ss.hBounds, hnp, hopenB,
                      b, k, sb, .TupleGet dst tuple idx, ?_, hsb', hins', hi1eq, rfl, hi3v, rfl, hi6v⟩
                    have hof : U32.ofNatCore ss.val ss.hBounds = ss := UScalar.eq_of_val_eq rfl
                    rw [hof]; exact hrow
                | ConsHead dst list =>
                  dsimp only at hmatch
                  peel_bind hmatch as i1 with hi1
                  peel_bind hmatch as o4 with ho4
                  ok_inj hmatch; rw [← hmatch.1]
                  have ho4eq := BeamcProofs.Ssa.push_ok _ _ _ ho4
                  intro p hp hpnone
                  rw [ho4eq] at hp
                  rcases List.mem_append.mp hp with hp1 | hp2
                  · exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho p hp1 hpnone
                  · have hpEq : p = certcheck_mach.path_check.SrcProj.mk at1 i1 abi.TAG_PRIMARY_LIST 0#i64 dst (-1)#i64 := by
                      simpa using hp2
                    subst hpEq
                    have hi1eq : i1 = list := by
                      rcases alias_lookup_mem hi1 with rfl | hmem
                      · rfl
                      · rw [BeamcProofs.Ssa.deref_val, hal1] at hmem; cases hmem
                    obtain ⟨hopenB, hnp⟩ := hop1' hop1_t hpnone
                    refine ⟨ss.val, by show ss.val < ss1.val; omega, ss.hBounds, hnp, hopenB,
                      b, k, sb, .ConsHead dst list, ?_, hsb', hins', hi1eq, rfl, rfl, rfl, rfl⟩
                    have hof : U32.ofNatCore ss.val ss.hBounds = ss := UScalar.eq_of_val_eq rfl
                    rw [hof]; exact hrow
                | ConsTail dst list =>
                  dsimp only at hmatch
                  peel_bind hmatch as i1 with hi1
                  peel_bind hmatch as o4 with ho4
                  ok_inj hmatch; rw [← hmatch.1]
                  have ho4eq := BeamcProofs.Ssa.push_ok _ _ _ ho4
                  intro p hp hpnone
                  rw [ho4eq] at hp
                  rcases List.mem_append.mp hp with hp1 | hp2
                  · exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho p hp1 hpnone
                  · have hpEq : p = certcheck_mach.path_check.SrcProj.mk at1 i1 abi.TAG_PRIMARY_LIST 0#i64 dst 7#i64 := by
                      simpa using hp2
                    subst hpEq
                    have hi1eq : i1 = list := by
                      rcases alias_lookup_mem hi1 with rfl | hmem
                      · rfl
                      · rw [BeamcProofs.Ssa.deref_val, hal1] at hmem; cases hmem
                    obtain ⟨hopenB, hnp⟩ := hop1' hop1_t hpnone
                    refine ⟨ss.val, by show ss.val < ss1.val; omega, ss.hBounds, hnp, hopenB,
                      b, k, sb, .ConsTail dst list, ?_, hsb', hins', hi1eq, rfl, rfl, rfl, rfl⟩
                    have hof : U32.ofNatCore ss.val ss.hBounds = ss := UScalar.eq_of_val_eq rfl
                    rw [hof]; exact hrow
                | _ =>
                  dsimp only at hmatch; ok_inj hmatch
                  rw [← hmatch.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho
                · -- `at1 ≠ NONE32`: any pushed entry has `p.at = at1 ≠ NONE32`, so `OutOk` holds trivially.
                  rename_i hat_ne
                  split at hmatch
                  · cases ins <;> first
                      | (ok_inj hmatch; rw [← hmatch.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho)
                      | (peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                         peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                         peel_bind hmatch as _ with ho4; ok_inj hmatch
                         intro p hp hpnone; rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4] at hp
                         rcases List.mem_append.mp hp with hp1 | hp2
                         · exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho p hp1 hpnone
                         · simp only [List.mem_singleton] at hp2; subst hp2; exact absurd hpnone hat_ne)
                      | (peel_bind hmatch as _; peel_bind hmatch as _ with ho4; ok_inj hmatch
                         intro p hp hpnone; rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4] at hp
                         rcases List.mem_append.mp hp with hp1 | hp2
                         · exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho p hp1 hpnone
                         · simp only [List.mem_singleton] at hp2; subst hp2; exact absurd hpnone hat_ne)
                  · ok_inj hmatch; rw [← hmatch.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho
              · ok_inj hmatch; rw [← hmatch.1]
                exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho
          · intro hop2 ha1
            dsimp only at hop2 ha1
            rw [← hbr.2.2.2.1] at hop2
            split at hsm
            · rename_i hoh1_t; exact absurd ha1 (hoh1_ne hoh1_t)
            · split at hsm
              · ok_inj hsm; rw [← hsm.2.2.2] at hop2; cases hop2
              rename_i hnf
              have hleft : left = false := by cases left with | false => rfl | true => exact absurd rfl hnf
              subst hleft
              peel_bind hsm as sb with hsb
              peel_bind hsm as ins with hins
              peel_bind hsm as mp with hmatch
              cases mp with | mk o3 ins1 =>
              peel_bind hsm as b2 with hb2
              peel_bind hsm as bp with hbp
              cases bp with | mk v11 b3 =>
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
              have hop2e : b3 = true := by rw [← hsm.2.2.2] at hop2; exact hop2
              have hkept : b2 = false ∧ op1 = true := by
                split at hbp
                · ok_inj hbp; rw [← hbp.2] at hop2e; cases hop2e
                · ok_inj hbp
                  have hb2f : b2 = false := by cases b2 with | false => rfl | true => contradiction
                  exact ⟨hb2f, by rw [← hbp.2] at hop2e; exact hop2e⟩
              have hins1_eq : ins1 = ins := by
                split at hmatch
                · cases ins with
                  | TupleGet dst tuple idx =>
                    dsimp only at hmatch
                    peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                    peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch
                    exact hmatch.2.symm
                  | ConsHead dst list =>
                    dsimp only at hmatch
                    peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch; exact hmatch.2.symm
                  | ConsTail dst list =>
                    dsimp only at hmatch
                    peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch; exact hmatch.2.symm
                  | _ => dsimp only at hmatch; ok_inj hmatch; exact hmatch.2.symm
                · ok_inj hmatch; exact hmatch.2.symm
              obtain ⟨hopenB, hnp⟩ := hop1' hkept.2 ha1
              have hopen1 : OpenBefore f pc' ss1.val := fun ss' hlt' hss' => by
                by_cases heq : ss' = ss.val
                · subst heq
                  have hof : U32.ofNatCore ss.val hss' = ss := UScalar.eq_of_val_eq rfl
                  obtain ⟨hblt, hsbget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
                  obtain ⟨hklt, hinsget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
                  exact ⟨b, k, sb, ins, by rw [hof]; exact hrow,
                    by rw [hsbget]; exact List.getElem?_eq_getElem hblt,
                    by rw [hinsget]; exact List.getElem?_eq_getElem hklt,
                    by rw [← hins1_eq, hb2, hkept.1]⟩
                · exact hopenB ss' (by omega) hss'
              exact ⟨hopen1, fun pr hpr => by have := hnp pr hpr; show ss1.val ≤ pr.2.val; omega⟩
      · simp at step
    · rintro ⟨f0, px1, o, al, a, op, cur_bi, ss⟩ r ⟨_, _, _, _, ho, _, hle⟩ step
      unfold certcheck_mach.path_check.src_projs_loop2.body at step
      dsimp only at step
      split at step
      · peel_bind step as ⟨_, _, _, _, _, _, _, _, _, _⟩
        peel_bind step as row
        peel_bind step as ⟨_, _, _, _, _⟩
        peel_bind step as ss1; simp at step
      · rename_i hge
        ok_inj step; subst step
        exact outOk_mono hle ho
  rw [← hpc_eq]; exact this

/-- Exact match between a `SrcProj` emitted at `at = NONE` and the SSA instruction at its row. -/
def ProjMatches (p : certcheck_mach.path_check.SrcProj) (ins : ssa.SsaInstr) : Prop :=
  match ins with
  | .TupleGet dst tuple idx =>
    p.obj = tuple ∧
    p.tag = abi.TAG_PRIMARY_BOXED ∧
    p.size.val = 2 + idx.val ∧
    p.dst = dst ∧
    p.off.val = 8 * idx.val + 6
  | .ConsHead dst list =>
    p.obj = list ∧
    p.tag = abi.TAG_PRIMARY_LIST ∧
    p.size = 0#i64 ∧
    p.dst = dst ∧
    p.off = (-1)#i64
  | .ConsTail dst list =>
    p.obj = list ∧
    p.tag = abi.TAG_PRIMARY_LIST ∧
    p.size = 0#i64 ∧
    p.dst = dst ∧
    p.off = 7#i64
  | _ => False

/-- Ordered soundness of `src_projs`: the `at = NONE` entries in `out` correspond in order to a
strictly increasing list `rows` of open instruction rows `< m` in the single starting block, and
every other row `ss' < m` not in `rows` is a `Line` instruction. -/
theorem src_projs_none_seq {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert} {px : certfmt.PathExt}
    {out : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    (h : certcheck_mach.path_check.src_projs f pc px = ok out)
    (hpx : ∀ pr ∈ px.pairs.val, pr.1 ≠ NONE32) :
    ∃ (n : U32) (m : Nat) (rows : List Nat),
      m ≤ n.val ∧
      OpenBefore f pc m ∧
      (∀ pr ∈ px.pairs.val, m ≤ pr.2.val) ∧
      rows.Pairwise (· < ·) ∧
      (∀ r ∈ rows, r < m) ∧
      (out.val.filter (fun p => p.at == NONE32)).length = rows.length ∧
      (∀ (idx : Nat) (h1 : idx < rows.length),
        ∃ (p : certcheck_mach.path_check.SrcProj) (hss : rows[idx] < 2 ^ 32)
          (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
          (out.val.filter (fun p => p.at == NONE32))[idx]? = some p ∧
          certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore rows[idx] hss) = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some ins ∧
          ProjMatches p ins) ∧
      (∀ ss' < m, ss' ∉ rows →
        ∃ (hss : ss' < 2 ^ 32) (b k : Usize) (sb : ssa.SsaBlock) (ln : U32),
          certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some (.Line ln)) := by
  unfold certcheck_mach.path_check.src_projs at h
  obtain ⟨⟨f1, v, v1, v2, v3, pe, n⟩, hl0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨fbn, hnodup, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hpc_eq : ({ g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe } :
      opt_verify.cut.PathCert) = pc := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => (opt_verify.cut.PathCert.mk r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1) = pc)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  have hf1_eq : f1 = f := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True) (fun r => r.1 = f)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  refine ⟨n, ?_⟩
  rw [hf1_eq] at h
  let pc' : opt_verify.cut.PathCert :=
    { g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe }
  have hgoal : ∃ (m : Nat) (rows : List Nat),
      m ≤ n.val ∧
      OpenBefore f pc' m ∧
      (∀ pr ∈ px.pairs.val, m ≤ pr.2.val) ∧
      rows.Pairwise (· < ·) ∧
      (∀ r ∈ rows, r < m) ∧
      (out.val.filter (fun p => p.at == NONE32)).length = rows.length ∧
      (∀ (idx : Nat) (h1 : idx < rows.length),
        ∃ (p : certcheck_mach.path_check.SrcProj) (hss : rows[idx] < 2 ^ 32)
          (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
          (out.val.filter (fun p => p.at == NONE32))[idx]? = some p ∧
          certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore rows[idx] hss) = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some ins ∧
          ProjMatches p ins) ∧
      (∀ ss' < m, ss' ∉ rows →
        ∃ (hss : ss' < 2 ^ 32) (b k : Usize) (sb : ssa.SsaBlock) (ln : U32),
          certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some (.Line ln)) := by
    unfold certcheck_mach.path_check.src_projs_loop2 at h
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y =>
        y.1 = f ∧
        y.2.1.pairs = px.pairs ∧
        (∀ pr ∈ y.2.1.pairs.val, pr.1 ≠ NONE32) ∧
        y.2.2.2.1.val = [] ∧
        y.2.2.2.2.2.2.2.val ≤ n.val ∧
        ∃ (m : Nat) (rows : List Nat),
          m ≤ y.2.2.2.2.2.2.2.val ∧
          (y.2.2.2.2.2.1 = true → y.2.2.2.2.1 = NONE32 → m = y.2.2.2.2.2.2.2.val) ∧
          OpenBefore f pc' m ∧
          (∀ pr ∈ px.pairs.val, m ≤ pr.2.val) ∧
          rows.Pairwise (· < ·) ∧
          (∀ r ∈ rows, r < m) ∧
          (y.2.2.1.val.filter (fun p => p.at == NONE32)).length = rows.length ∧
          (∀ (idx : Nat) (h1 : idx < rows.length),
            ∃ (p : certcheck_mach.path_check.SrcProj) (hss : rows[idx] < 2 ^ 32)
              (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
              (y.2.2.1.val.filter (fun p => p.at == NONE32))[idx]? = some p ∧
              certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore rows[idx] hss) = ok (some (b, k, false)) ∧
              f.blocks.val[b.val]? = some sb ∧
              sb.instrs.val[k.val]? = some ins ∧
              ProjMatches p ins) ∧
          (∀ ss' < m, ss' ∉ rows →
            ∃ (hss : ss' < 2 ^ 32) (b k : Usize) (sb : ssa.SsaBlock) (ln : U32),
              certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
              f.blocks.val[b.val]? = some sb ∧
              sb.instrs.val[k.val]? = some (.Line ln)))
      (fun r =>
        ∃ (m : Nat) (rows : List Nat),
          m ≤ n.val ∧
          OpenBefore f pc' m ∧
          (∀ pr ∈ px.pairs.val, m ≤ pr.2.val) ∧
          rows.Pairwise (· < ·) ∧
          (∀ r ∈ rows, r < m) ∧
          (r.val.filter (fun p => p.at == NONE32)).length = rows.length ∧
          (∀ (idx : Nat) (h1 : idx < rows.length),
            ∃ (p : certcheck_mach.path_check.SrcProj) (hss : rows[idx] < 2 ^ 32)
              (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
              (r.val.filter (fun p => p.at == NONE32))[idx]? = some p ∧
              certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore rows[idx] hss) = ok (some (b, k, false)) ∧
              f.blocks.val[b.val]? = some sb ∧
              sb.instrs.val[k.val]? = some ins ∧
              ProjMatches p ins) ∧
          (∀ ss' < m, ss' ∉ rows →
            ∃ (hss : ss' < 2 ^ 32) (b k : Usize) (sb : ssa.SsaBlock) (ln : U32),
              certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
              f.blocks.val[b.val]? = some sb ∧
              sb.instrs.val[k.val]? = some (.Line ln)))
      ?_ ?_
      (f, px, alloc.vec.Vec.new _, alloc.vec.Vec.new _, NONE32, true, 0#usize, 0#u32) out
      ⟨rfl, rfl, hpx, rfl, Nat.zero_le _, 0, [], Nat.le_refl _, (fun _ _ => rfl),
        (fun _ hlt _ => absurd hlt (Nat.not_lt_zero _)), (fun _ _ => Nat.zero_le _),
        List.Pairwise.nil, (fun _ h => by cases h), (by simp [alloc.vec.Vec.new]),
        (fun _ h => absurd h (Nat.not_lt_zero _)), (fun _ h _ => absurd h (Nat.not_lt_zero _))⟩ h
    · rintro ⟨f0, px1, o, al, a, op, cur_bi, ss⟩ x'
        ⟨hf0, hpxeq, hpx1, hal0, hle, m, rows, hmle, hmop, hopenM, hnpM, hpw, hrl, hflen, hidx, hline⟩ step
      dsimp only at hf0 hal0 hmle hmop
      rw [hf0] at step
      unfold certcheck_mach.path_check.src_projs_loop2.body at step
      dsimp only at step
      split at step
      · rename_i hlt
        have hsslt : ss.val < n.val := by simpa using hlt
        obtain ⟨⟨v4, v5, v6, i, v7, v8, al1, at1, op1, oh1⟩, hpl, step⟩ :=
          (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨hpx_eq, hal1, hoh1, hop1⟩ := pairs_loop_preserves (ss := ss.val) rfl hpl hpx1 hal0
          (fun h1 h2 => ⟨by rw [← hmop h1 h2]; exact hopenM,
            fun pr hpr => by rw [← hmop h1 h2]; exact hnpM pr (by dsimp only at hpxeq; rwa [← hpxeq])⟩)
          (fun k hk => absurd hk (Nat.not_lt_zero k))
        have hoh1_ne : oh1 = true → at1 ≠ NONE32 := fun h => by
          rcases hoh1 h with h' | h' <;> [cases h'; exact h']
        have hop1' : op1 = true → at1 = NONE32 →
            OpenBefore f pc' ss.val ∧ ∀ pr ∈ px.pairs.val, ss.val < pr.2.val := fun h1 h2 =>
          ⟨(hop1 h1 h2).1, fun pr hpr => (hop1 h1 h2).2 pr (by dsimp only at hpxeq; rwa [hpxeq])⟩
        peel_bind step as row with hrow
        peel_bind step as ⟨f2, o2, al2, op2, cb1⟩ with hbr
        peel_bind step as ss1 with hss1
        ok_inj step; subst step
        have hss1v := u32_add_one hss1
        have hpair_none : ∀ (h1 : op1 = true) (h2 : at1 = NONE32), m = ss.val := by
          intro h1 h2
          have hsrc : op = true ∧ a = NONE32 := by
            unfold certcheck_mach.path_check.src_projs_loop2_loop0 at hpl
            exact BeamcProofs.Opt.Escape.loop_success _
              (fun y => (y.2.2.1 = true → y.2.1 = NONE32 → op = true ∧ a = NONE32))
              (fun r => r.2.2.2.2.2.2.2.2.1 = true → r.2.2.2.2.2.2.2.1 = NONE32 → op = true ∧ a = NONE32)
              (fun ⟨a0, at0, op0, oh0, j⟩ _ hinv st => by
                unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at st; dsimp only at st
                split at st
                · peel_bind st as ⟨p1, p2⟩ with hp
                  obtain ⟨hjlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
                  have hne := hpx1 (p1, p2) (by rw [hget]; exact List.getElem_mem hjlt)
                  peel_bind st as ⟨_, at1', op1', oh1'⟩ with hb; peel_bind st as _; ok_inj st; subst st
                  split at hb
                  · replace hb := Result.ok_injective hb; simp only [Prod.mk.injEq] at hb
                    intro _ ha; exact absurd (by rw [← hb.2.1] at ha; exact ha) hne
                  · replace hb := Result.ok_injective hb; simp only [Prod.mk.injEq] at hb
                    intro ho ha; exact hinv (by rw [← hb.2.2.1] at ho; exact ho) (by rw [← hb.2.1] at ha; exact ha)
                · simp at st)
              (fun ⟨a0, at0, op0, oh0, j⟩ _ hinv st => by
                unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at st; dsimp only at st
                split at st
                · peel_bind st as ⟨_, _⟩; peel_bind st as ⟨_, _, _, _⟩; peel_bind st as _; simp at st
                · ok_inj st; subst st; exact hinv)
              _ _ (fun h1 h2 => ⟨h1, h2⟩) hpl h1 h2
          exact hmop hsrc.1 hsrc.2
        have push_none : ∀ (p : certcheck_mach.path_check.SrcProj) (ins : ssa.SsaInstr)
            (b k : Usize) (sb : ssa.SsaBlock) (h1 : op1 = true) (h2 : p.at = NONE32)
            (hblt : b.val < f.blocks.val.length) (hsbget : f.blocks.val[b.val] = sb)
            (hklt : k.val < sb.instrs.val.length) (hinsget : sb.instrs.val[k.val] = ins)
            (hrow' : certcheck_mach.path_check.src_row_at f pc' ss = ok (some (b, k, false)))
            (hcp : certcheck_mach.path_check.row_closes_proj ins = ok false)
            (hpm : ProjMatches p ins) (hnp : ∀ pr ∈ px.pairs.val, ss.val < pr.2.val)
            (hopenB : OpenBefore f pc' ss.val) (hm_eq : m = ss.val),
            ∃ (m' : Nat) (rows' : List Nat),
              m' ≤ ss1.val ∧
              (true = true → at1 = NONE32 → m' = ss1.val) ∧
              OpenBefore f pc' m' ∧
              (∀ pr ∈ px.pairs.val, m' ≤ pr.2.val) ∧
              rows'.Pairwise (· < ·) ∧
              (∀ r ∈ rows', r < m') ∧
              ((o.val ++ [p]).filter (fun q => q.at == NONE32)).length = rows'.length ∧
              (∀ (idx : Nat) (h1 : idx < rows'.length),
                ∃ (q : certcheck_mach.path_check.SrcProj) (hss : rows'[idx] < 2 ^ 32)
                  (b' k' : Usize) (sb' : ssa.SsaBlock) (ins' : ssa.SsaInstr),
                  ((o.val ++ [p]).filter (fun q => q.at == NONE32))[idx]? = some q ∧
                  certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore rows'[idx] hss) = ok (some (b', k', false)) ∧
                  f.blocks.val[b'.val]? = some sb' ∧
                  sb'.instrs.val[k'.val]? = some ins' ∧
                  ProjMatches q ins') ∧
              (∀ ss' < m', ss' ∉ rows' →
                ∃ (hss : ss' < 2 ^ 32) (b' k' : Usize) (sb' : ssa.SsaBlock) (ln : U32),
                  certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore ss' hss) = ok (some (b', k', false)) ∧
                  f.blocks.val[b'.val]? = some sb' ∧
                  sb'.instrs.val[k'.val]? = some (.Line ln)) := by
          intro p ins b k sb h1 h2 hblt hsbget hklt hinsget hrow' hcp hpm hnp hopenB hm_eq
          refine ⟨ss1.val, rows ++ [ss.val], Nat.le_refl _, (fun _ _ => rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro ss' hlt' hss'
            by_cases heq : ss' = ss.val
            · subst heq
              exact ⟨b, k, sb, ins, by rw [show U32.ofNatCore ss.val hss' = ss from UScalar.eq_of_val_eq rfl]; exact hrow',
                by rw [List.getElem?_eq_getElem hblt, hsbget],
                by rw [List.getElem?_eq_getElem hklt, hinsget], hcp⟩
            · exact hopenB ss' (by omega) hss'
          · intro pr hpr; have := hnp pr hpr; omega
          · exact List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
              rw [List.mem_singleton] at hb; subst hb; have := hrl a ha; omega⟩
          · intro r hr
            rcases List.mem_append.mp hr with hr1 | hr2
            · have := hrl r hr1; omega
            · rw [List.mem_singleton] at hr2; subst hr2; omega
          · simp [List.filter_append, h2, hflen]
          · intro idx hi
            have hfl : (o.val ++ [p]).filter (fun q => q.at == NONE32) =
                o.val.filter (fun q => q.at == NONE32) ++ [p] := by simp [List.filter_append, h2]
            rw [hfl]
            by_cases hlt_r : idx < rows.length
            · rw [List.getElem_append_left hlt_r]
              obtain ⟨q, hss', b', k', sb', ins', hq, hr', hb', hi', hpm'⟩ := hidx idx hlt_r
              exact ⟨q, hss', b', k', sb', ins',
                by rw [List.getElem?_append_left (by rw [hflen]; exact hlt_r)]; exact hq,
                hr', hb', hi', hpm'⟩
            · have heq : idx = rows.length := by simp at hi; omega
              subst heq
              simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
              refine ⟨p, ss.hBounds, b, k, sb, ins, ?_, ?_,
                by rw [List.getElem?_eq_getElem hblt, hsbget],
                by rw [List.getElem?_eq_getElem hklt, hinsget], hpm⟩
              · rw [List.getElem?_append_right (by rw [hflen]), hflen, Nat.sub_self]; rfl
              · rw [show U32.ofNatCore ss.val ss.hBounds = ss from UScalar.eq_of_val_eq rfl]; exact hrow'
          · intro ss' hlt' hnot
            have hne_s : ss' ≠ ss.val := fun e => hnot (by rw [e]; simp)
            have hnot_old : ss' ∉ rows := fun hm => hnot (List.mem_append_left _ hm)
            exact hline ss' (by omega) hnot_old
        match row with
        | none =>
          dsimp only at hbr; peel_bind hbr as cb2
          replace hbr := Result.ok_injective hbr; simp only [Prod.mk.injEq] at hbr
          refine ⟨hbr.1.symm, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1,
            by rw [← hbr.2.2.1]; rfl, by dsimp only; omega, m, rows, by dsimp only; omega,
            (fun h => by rw [← hbr.2.2.2.1] at h; cases h), hopenM, hnpM, hpw, hrl, ?_, ?_, hline⟩
          · dsimp only; rw [← hbr.2.1]; exact hflen
          · dsimp only; rw [← hbr.2.1]; exact hidx
        | some ⟨b, k, left⟩ =>
          dsimp only at hbr
          peel_bind hbr as ⟨sf, v9, v10, b1⟩ with hsm
          replace hbr := Result.ok_injective hbr; simp only [Prod.mk.injEq] at hbr
          refine ⟨?_, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1, ?_, by dsimp only; omega, ?_⟩
          · rw [← hbr.1]
            split at hsm
            · obtain ⟨⟨sf1, b2⟩, hoh, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
              have hsf1 : sf1 = f := by
                split at hoh
                · replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh; exact hoh.1.symm
                · obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                  obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                  obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                  obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                  replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh; exact hoh.1.symm
              exact hsm.1.symm.trans hsf1
            · split at hsm
              · ok_inj hsm; exact hsm.1.symm
              · peel_bind hsm as _; peel_bind hsm as _; peel_bind hsm as mp
                cases mp with | mk o3 ins1 =>
                peel_bind hsm as _; peel_bind hsm as bp
                cases bp with | mk v11 b3 =>
                replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm; exact hsm.1.symm
          · dsimp only; rw [← hbr.2.2.1]
            split at hsm
            · obtain ⟨⟨sf1, b2⟩, hoh, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
              rw [← hsm.2.2.1]; exact hal1
            · split at hsm
              · ok_inj hsm; rw [← hsm.2.2.1]; rfl
              · peel_bind hsm as _; peel_bind hsm as _; peel_bind hsm as mp
                cases mp with | mk o3 ins1 =>
                peel_bind hsm as _; peel_bind hsm as bp with hbp
                cases bp with | mk v11 b3 =>
                replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm; rw [← hsm.2.2.1]
                split at hbp <;> (ok_inj hbp; rw [← hbp.1]; first | rfl | exact hal1)
          · dsimp only; rw [← hbr.2.1, ← hbr.2.2.2.1]
            split at hsm
            · rename_i hoh1_t
              obtain ⟨⟨sf1, b2⟩, hoh, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
              rw [← hsm.2.1, ← hsm.2.2.2]
              exact ⟨m, rows, by omega, (fun _ ha => absurd ha (hoh1_ne hoh1_t)), hopenM, hnpM, hpw, hrl, hflen, hidx, hline⟩
            · split at hsm
              · ok_inj hsm; rw [← hsm.2.1, ← hsm.2.2.2]
                exact ⟨m, rows, by omega, (fun h => by cases h), hopenM, hnpM, hpw, hrl, hflen, hidx, hline⟩
              rename_i hnf
              have hleft : left = false := by cases left with | false => rfl | true => exact absurd rfl hnf
              subst hleft
              peel_bind hsm as sb with hsb
              peel_bind hsm as ins with hins
              peel_bind hsm as mp with hmatch
              cases mp with | mk o3 ins1 =>
              peel_bind hsm as b2 with hb2
              peel_bind hsm as bp with hbp
              cases bp with | mk v11 b3 =>
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
              rw [← hsm.2.1, ← hsm.2.2.2]
              obtain ⟨hblt, hsbget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
              obtain ⟨hklt, hinsget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
              have hins1_eq : ins1 = ins := by
                split at hmatch
                · split at hmatch
                  · cases ins with
                    | TupleGet dst tuple idx =>
                      dsimp only at hmatch
                      peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                      peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch
                      exact hmatch.2.symm
                    | ConsHead dst list =>
                      dsimp only at hmatch; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch; exact hmatch.2.symm
                    | ConsTail dst list =>
                      dsimp only at hmatch; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch; exact hmatch.2.symm
                    | _ => dsimp only at hmatch; ok_inj hmatch; exact hmatch.2.symm
                  · split at hmatch
                    · cases ins with
                      | TupleGet dst tuple idx =>
                        dsimp only at hmatch
                        peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                        peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch
                        exact hmatch.2.symm
                      | ConsHead dst list =>
                        dsimp only at hmatch; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch; exact hmatch.2.symm
                      | ConsTail dst list =>
                        dsimp only at hmatch; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch; exact hmatch.2.symm
                      | _ => dsimp only at hmatch; ok_inj hmatch; exact hmatch.2.symm
                    · ok_inj hmatch; exact hmatch.2.symm
                · ok_inj hmatch; exact hmatch.2.symm
              subst hins1_eq
              have hkeep_inv : b3 = true → at1 = NONE32 → b2 = false ∧ op1 = true := by
                intro h3 _
                split at hbp
                · ok_inj hbp; rw [← hbp.2] at h3; cases h3
                · ok_inj hbp
                  exact ⟨by cases b2 with | false => rfl | true => contradiction,
                    by rw [← hbp.2] at h3; exact h3⟩
              split at hmatch
              · rename_i hop1_t
                by_cases hat_n : at1 = NONE32
                · rw [if_pos hat_n] at hmatch
                  obtain ⟨hopenB, hnp⟩ := hop1' hop1_t hat_n
                  have hm_eq := hpair_none hop1_t hat_n
                  cases ins1 with
                  | TupleGet dst tuple idx =>
                    dsimp only at hmatch
                    peel_bind hmatch as i1 with hi1
                    peel_bind hmatch as i2 with hi2
                    peel_bind hmatch as i3 with hi3
                    peel_bind hmatch as i4 with hi4
                    peel_bind hmatch as i5 with hi5
                    peel_bind hmatch as i6 with hi6
                    peel_bind hmatch as o4 with ho4
                    ok_inj hmatch; rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                    have hi2v : i2.val = idx.val := by
                      have hcast : UScalar.hcast .I64 idx = i2 := Result.ok_injective hi2
                      rw [← hcast, UScalar.hcast_val_eq]
                      have hb : idx.val < 2 ^ 32 := idx.hBounds
                      exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
                    have hi3v : i3.val = 2 + idx.val := by
                      have := IScalar.add_equiv 2#i64 i2; rw [hi3] at this; simp at this; omega
                    have hi4v : i4.val = idx.val := by
                      have hcast : UScalar.hcast .I64 idx = i4 := Result.ok_injective hi4
                      rw [← hcast, UScalar.hcast_val_eq]
                      have hb : idx.val < 2 ^ 32 := idx.hBounds
                      exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
                    have hi5v : i5.val = 8 * idx.val := by
                      have := IScalar.mul_equiv 8#i64 i4
                      change (8#i64.mul i4) = ok i5 at hi5; simp [hi5] at this; omega
                    have hi6v : i6.val = 8 * idx.val + 6 := by
                      have := IScalar.add_equiv i5 6#i64; rw [hi6] at this; simp at this; omega
                    have hi1eq : i1 = tuple := by
                      rcases alias_lookup_mem hi1 with rfl | hmem
                      · rfl
                      · rw [BeamcProofs.Ssa.deref_val, hal1] at hmem; cases hmem
                    have hcp : certcheck_mach.path_check.row_closes_proj (.TupleGet dst tuple idx) = ok false := by
                      simp [certcheck_mach.path_check.row_closes_proj, BeamcCore.CertCheck.ssa.verify.instr_edge, BeamcCore.Opt.ssa.verify.instr_edge, core.option.Option.is_some]
                    obtain ⟨m', rows', hrest⟩ := push_none
                      (certcheck_mach.path_check.SrcProj.mk at1 i1 abi.TAG_PRIMARY_BOXED i3 dst i6)
                      (.TupleGet dst tuple idx) b k sb hop1_t hat_n hblt hsbget.symm hklt hinsget.symm hrow hcp
                      ⟨hi1eq, rfl, hi3v, rfl, hi6v⟩ hnp hopenB hm_eq
                    exact ⟨m', rows', hrest.1, (fun h3 _ => hrest.2.1 rfl hat_n), hrest.2.2⟩
                  | ConsHead dst list =>
                    dsimp only at hmatch
                    peel_bind hmatch as i1 with hi1
                    peel_bind hmatch as o4 with ho4
                    ok_inj hmatch; rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                    have hi1eq : i1 = list := by
                      rcases alias_lookup_mem hi1 with rfl | hmem
                      · rfl
                      · rw [BeamcProofs.Ssa.deref_val, hal1] at hmem; cases hmem
                    have hcp : certcheck_mach.path_check.row_closes_proj (.ConsHead dst list) = ok false := by
                      simp [certcheck_mach.path_check.row_closes_proj, BeamcCore.CertCheck.ssa.verify.instr_edge, BeamcCore.Opt.ssa.verify.instr_edge, core.option.Option.is_some]
                    obtain ⟨m', rows', hrest⟩ := push_none
                      (certcheck_mach.path_check.SrcProj.mk at1 i1 abi.TAG_PRIMARY_LIST 0#i64 dst (-1)#i64)
                      (.ConsHead dst list) b k sb hop1_t hat_n hblt hsbget.symm hklt hinsget.symm hrow hcp
                      ⟨hi1eq, rfl, rfl, rfl, rfl⟩ hnp hopenB hm_eq
                    exact ⟨m', rows', hrest.1, (fun _ _ => hrest.2.1 rfl hat_n), hrest.2.2⟩
                  | ConsTail dst list =>
                    dsimp only at hmatch
                    peel_bind hmatch as i1 with hi1
                    peel_bind hmatch as o4 with ho4
                    ok_inj hmatch; rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                    have hi1eq : i1 = list := by
                      rcases alias_lookup_mem hi1 with rfl | hmem
                      · rfl
                      · rw [BeamcProofs.Ssa.deref_val, hal1] at hmem; cases hmem
                    have hcp : certcheck_mach.path_check.row_closes_proj (.ConsTail dst list) = ok false := by
                      simp [certcheck_mach.path_check.row_closes_proj, BeamcCore.CertCheck.ssa.verify.instr_edge, BeamcCore.Opt.ssa.verify.instr_edge, core.option.Option.is_some]
                    obtain ⟨m', rows', hrest⟩ := push_none
                      (certcheck_mach.path_check.SrcProj.mk at1 i1 abi.TAG_PRIMARY_LIST 0#i64 dst 7#i64)
                      (.ConsTail dst list) b k sb hop1_t hat_n hblt hsbget.symm hklt hinsget.symm hrow hcp
                      ⟨hi1eq, rfl, rfl, rfl, rfl⟩ hnp hopenB hm_eq
                    exact ⟨m', rows', hrest.1, (fun _ _ => hrest.2.1 rfl hat_n), hrest.2.2⟩
                  | Line ln =>
                    dsimp only at hmatch; ok_inj hmatch; rw [← hmatch.1]
                    refine ⟨ss1.val, rows, Nat.le_refl _, (fun _ _ => rfl), ?_, ?_, hpw, ?_, hflen, hidx, ?_⟩
                    · intro ss' hlt' hss'
                      by_cases heq : ss' = ss.val
                      · subst heq
                        exact ⟨b, k, sb, .Line ln,
                          by rw [show U32.ofNatCore ss.val hss' = ss from UScalar.eq_of_val_eq rfl]; exact hrow,
                          by rw [List.getElem?_eq_getElem hblt, ← hsbget],
                          by rw [List.getElem?_eq_getElem hklt, ← hinsget],
                          by simp [certcheck_mach.path_check.row_closes_proj, BeamcCore.CertCheck.ssa.verify.instr_edge, BeamcCore.Opt.ssa.verify.instr_edge, core.option.Option.is_some]⟩
                      · exact hopenB ss' (by omega) hss'
                    · intro pr hpr; have := hnp pr hpr; omega
                    · intro r hr; have := hrl r hr; omega
                    · intro ss' hlt' hnot
                      by_cases heq : ss' = ss.val
                      · subst heq
                        exact ⟨ss.hBounds, b, k, sb, ln,
                          by rw [show U32.ofNatCore ss.val ss.hBounds = ss from UScalar.eq_of_val_eq rfl]; exact hrow,
                          by rw [List.getElem?_eq_getElem hblt, ← hsbget],
                          by rw [List.getElem?_eq_getElem hklt, ← hinsget]⟩
                      · exact hline ss' (by omega) hnot
                  | _ =>
                    dsimp only at hmatch; ok_inj hmatch; rw [← hmatch.1]
                    exact ⟨m, rows, by omega, (fun h3 ha => by
                      have h0 := (hkeep_inv h3 ha).1
                      rw [h0] at hb2
                      have hpure := row_closes_proj_false_pure hb2
                      simp at hpure),
                      hopenM, hnpM, hpw, hrl, hflen, hidx, hline⟩
                · -- `at1 ≠ NONE32`: no `NONE`-tagged projection can be pushed
                  rw [if_neg hat_n] at hmatch
                  have hfilt_eq : o3.val.filter (fun p => p.at == NONE32) = o.val.filter (fun p => p.at == NONE32) := by
                    split at hmatch
                    · cases ins1 <;> first
                        | (ok_inj hmatch; rw [← hmatch.1])
                        | (peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                           peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                           peel_bind hmatch as _ with ho4; ok_inj hmatch
                           rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4, List.filter_append]; simp [hat_n])
                        | (peel_bind hmatch as _; peel_bind hmatch as _ with ho4; ok_inj hmatch
                           rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4, List.filter_append]; simp [hat_n])
                    · ok_inj hmatch; rw [← hmatch.1]
                  exact ⟨m, rows, by omega, (fun _ ha => absurd ha hat_n), hopenM, hnpM, hpw, hrl,
                    by rw [hfilt_eq]; exact hflen, by rw [hfilt_eq]; exact hidx, hline⟩
              · ok_inj hmatch; rw [← hmatch.1]
                exact ⟨m, rows, by omega, (fun h3 ha => absurd (hkeep_inv h3 ha).2 (by assumption)),
                  hopenM, hnpM, hpw, hrl, hflen, hidx, hline⟩
      · simp at step
    · rintro ⟨f0, px1, o, al, a, op, cur_bi, ss⟩ r ⟨_, _, _, _, hle, m, rows, hmle, _, hrest⟩ step
      unfold certcheck_mach.path_check.src_projs_loop2.body at step
      dsimp only at step
      split at step
      · peel_bind step as ⟨_, _, _, _, _, _, _, _, _, _⟩
        peel_bind step as row
        peel_bind step as ⟨_, _, _, _, _⟩
        peel_bind step as ss1; simp at step
      · ok_inj step; subst step
        exact ⟨m, rows, Nat.le_trans hmle hle, hrest⟩
  rw [← hpc_eq]; exact hgoal

/-- Ordered soundness of `src_projs` at a target barrier step `step ≠ NONE32` paired with source
row `ss0`: if `(step, ss0)` is the unique pairing for `step` in `px.pairs`, then the `at = step`
entries in `out` correspond in order to a strictly increasing list `rows` of open instruction rows
`ss0 < r < m`, and every other row `ss0 < ss' < m` not in `rows` is a `Line` instruction. -/
theorem src_projs_step_seq {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert} {px : certfmt.PathExt}
    {out : alloc.vec.Vec certcheck_mach.path_check.SrcProj} {step ss0 : U32}
    (h : certcheck_mach.path_check.src_projs f pc px = ok out)
    (hstep : step ≠ NONE32)
    (huniq : ∀ pr ∈ px.pairs.val, pr.1 = step → pr.2 = ss0) :
    (pc.f_blocks.val.Nodup ∨ out.val.filter (fun p => p.at == step) = []) ∧
    ∃ (n : U32) (m : Nat) (rows : List Nat),
      m ≤ n.val ∧
      (∀ ss', ss0.val < ss' → ss' < m → ∀ (hss' : ss' < 2 ^ 32),
        ∃ (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
          certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore ss' hss') = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some ins ∧
          certcheck_mach.path_check.row_closes_proj ins = ok false) ∧
      rows.Pairwise (· < ·) ∧
      (∀ r ∈ rows, ss0.val < r ∧ r < m) ∧
      (out.val.filter (fun p => p.at == step)).length = rows.length ∧
      (∀ (idx : Nat) (h1 : idx < rows.length),
        ∃ (p : certcheck_mach.path_check.SrcProj) (hss : rows[idx] < 2 ^ 32)
          (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
          (out.val.filter (fun p => p.at == step))[idx]? = some p ∧
          certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore rows[idx] hss) = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some ins ∧
          ProjMatches p ins) ∧
      (∀ ss', ss0.val < ss' → ss' < m → ss' ∉ rows →
        ∃ (hss : ss' < 2 ^ 32) (b k : Usize) (sb : ssa.SsaBlock) (ln : U32),
          certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some (.Line ln)) := by
  unfold certcheck_mach.path_check.src_projs at h
  obtain ⟨⟨f1, v, v1, v2, v3, pe, n⟩, hl0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨fbn, hnodup, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hpc_eq : ({ g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe } :
      opt_verify.cut.PathCert) = pc := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => (opt_verify.cut.PathCert.mk r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1) = pc)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  have hf1_eq : f1 = f := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True) (fun r => r.1 = f)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  by_cases hfbn : fbn = false
  · subst hfbn
    have hno : ∀ p ∈ out.val, p.at ≠ step := by
      unfold certcheck_mach.path_check.src_projs_loop2 at h
      refine BeamcProofs.Opt.Escape.loop_success _
        (fun y => ∀ p ∈ y.2.2.1.val, p.at ≠ step)
        (fun r => ∀ p ∈ r.val, p.at ≠ step)
        (fun ⟨f0, px1, o, al, a, op, cur_bi, ss⟩ _ hinv st => by
          unfold certcheck_mach.path_check.src_projs_loop2.body at st; dsimp only at st
          split at st
          · obtain ⟨⟨v4, v5, v6, i, v7, v8, al1, at1, op1, oh1⟩, _, st⟩ :=
              (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp st
            obtain ⟨row, _, st⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp st
            obtain ⟨⟨f2, o3, al2, op2, cur_bi1⟩, hsm, st⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp st
            obtain ⟨ss1, _, st⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp st
            have st' := Result.ok_injective st; simp only [ControlFlow.cont.injEq] at st'; rw [← st']
            dsimp only
            cases row with
            | none =>
              dsimp only at hsm
              peel_bind hsm as cur_bi2
              have e := Result.ok_injective hsm; simp only [Prod.mk.injEq] at e; rw [← e.2.1]; exact hinv
            | some r =>
              rcases r with ⟨b, k, left⟩
              dsimp only at hsm
              split at hsm
              · obtain ⟨⟨sf1, o4, al4, op4⟩, hoh_b, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
                have e := Result.ok_injective hsm; simp only [Prod.mk.injEq] at e; rw [← e.2.1]
                obtain ⟨⟨sf2, b2⟩, _, hoh_b⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh_b
                have e2 := Result.ok_injective hoh_b; simp only [Prod.mk.injEq] at e2; rw [← e2.2.1]; exact hinv
              · obtain ⟨⟨sf1, o4, al4, op4⟩, hoh_b, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
                have e := Result.ok_injective hsm; simp only [Prod.mk.injEq] at e; rw [← e.2.1]
                split at hoh_b
                · have e2 := Result.ok_injective hoh_b; simp only [Prod.mk.injEq] at e2; rw [← e2.2.1]; exact hinv
                · obtain ⟨_, _, hoh_b⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh_b
                  obtain ⟨ins, _, hoh_b⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh_b
                  obtain ⟨⟨o5, _⟩, hmatch, hoh_b⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh_b
                  obtain ⟨_, _, hoh_b⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh_b
                  obtain ⟨⟨_, _⟩, _, hoh_b⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh_b
                  have e2 := Result.ok_injective hoh_b; simp only [Prod.mk.injEq] at e2; rw [← e2.2.1]
                  split at hmatch
                  · split at hmatch
                    · rename_i hat1_n
                      have hat_ne : at1 ≠ step := by rw [hat1_n]; exact hstep.symm
                      cases ins <;> first
                        | (ok_inj hmatch; rw [← hmatch.1]; exact hinv)
                        | (peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                           peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                           peel_bind hmatch as _ with ho4; ok_inj hmatch
                           rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                           intro p hp; rcases List.mem_append.mp hp with h1 | h2
                           · exact hinv p h1
                           · simp only [List.mem_singleton] at h2; subst h2; exact hat_ne)
                        | (peel_bind hmatch as _; peel_bind hmatch as _ with ho4; ok_inj hmatch
                           rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                           intro p hp; rcases List.mem_append.mp hp with h1 | h2
                           · exact hinv p h1
                           · simp only [List.mem_singleton] at h2; subst h2; exact hat_ne)
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hmatch
                      ok_inj hmatch; rw [← hmatch.1]; exact hinv
                  · ok_inj hmatch; rw [← hmatch.1]; exact hinv
          · simp at st)
        (fun _ r hinv st => by
          unfold certcheck_mach.path_check.src_projs_loop2.body at st; dsimp only at st
          split at st
          · obtain ⟨_, _, st⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp st
            obtain ⟨_, _, st⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp st
            obtain ⟨_, _, st⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp st
            obtain ⟨_, _, st⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp st; simp at st
          · ok_inj st; subst st; exact hinv)
        _ out (fun _ hm => by cases hm) h
    have hfilt : out.val.filter (fun p => p.at == step) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp he; exact hno p hp (by simpa using he)
    exact ⟨.inr hfilt, n, 0, [], Nat.zero_le _, (fun _ _ h2 => absurd h2 (Nat.not_lt_zero _)), .nil,
      (fun _ hm => by cases hm), by rw [hfilt]; rfl, (fun _ hi => absurd hi (Nat.not_lt_zero _)),
      (fun _ _ h2 => absurd h2 (Nat.not_lt_zero _))⟩
  have hfbn_t : fbn = true := by cases fbn <;> simp_all
  subst hfbn_t
  have hpc_nd : pc.f_blocks.val.Nodup := by
    have : v2.val.Nodup := src_projs_nodup_ok hnodup
    rwa [show v2 = pc.f_blocks from congrArg (·.f_blocks) hpc_eq] at this
  refine ⟨.inl hpc_nd, n, ?_⟩
  rw [hf1_eq] at h
  let pc' : opt_verify.cut.PathCert :=
    { g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe }
  -- Helper: `src_projs_loop2_loop0` preserves `px`, `al`, and tracks `at1 = step` via `huniq`.
  have pairs_step : ∀ {px0 : certfmt.PathExt} {al0 : alloc.vec.Vec (U32 × U32)}
      {at0 : U32} {op0 : Bool} {ss : U32} {oh0 : Bool} {pi0 : Usize}
      {v4 v5 v6 v7 v8 al1 at1 op1 oh1 i0},
      certcheck_mach.path_check.src_projs_loop2_loop0 px0 al0 at0 op0 ss oh0 pi0 =
        ok (v4, v5, v6, i0, v7, v8, al1, at1, op1, oh1) →
      px0.pairs = px.pairs →
      v4 = px.pairs ∧
      (ss.val < ss0.val → at0 ≠ step → at1 ≠ step) ∧
      (ss.val = ss0.val → oh0 = false → at0 ≠ step → at1 = step → oh1 = true) ∧
      (ss0.val < ss.val → oh0 = false → (at1 = step ∧ op1 = true → at0 = step ∧ op0 = true ∧ oh1 = false)) ∧
      (oh1 = true → oh0 = true ∨ ∃ pr ∈ px.pairs.val, pr.1 = at1 ∧ pr.2 = ss) ∧
      (al1.val = [] ∨ al1 = al0) := by
    intro px0 al0 at0 op0 ss oh0 pi0 v4 v5 v6 v7 v8 al1 at1 op1 oh1 i0 hpl hpxeq
    unfold certcheck_mach.path_check.src_projs_loop2_loop0 at hpl
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun y =>
        (ss.val < ss0.val → at0 ≠ step → y.2.1 ≠ step) ∧
        (ss.val = ss0.val → oh0 = false → at0 ≠ step → y.2.1 = step → y.2.2.2.1 = true) ∧
        (ss0.val < ss.val → oh0 = false → (y.2.1 = step ∧ y.2.2.1 = true → at0 = step ∧ op0 = true ∧ y.2.2.2.1 = false)) ∧
        (y.2.2.2.1 = true → oh0 = true ∨ ∃ pr ∈ px.pairs.val, pr.1 = y.2.1 ∧ pr.2 = ss) ∧
        (y.1.val = [] ∨ y.1 = al0))
      (fun r =>
        r.1 = px.pairs ∧
        (ss.val < ss0.val → at0 ≠ step → r.2.2.2.2.2.2.2.1 ≠ step) ∧
        (ss.val = ss0.val → oh0 = false → at0 ≠ step → r.2.2.2.2.2.2.2.1 = step → r.2.2.2.2.2.2.2.2.2 = true) ∧
        (ss0.val < ss.val → oh0 = false → (r.2.2.2.2.2.2.2.1 = step ∧ r.2.2.2.2.2.2.2.2.1 = true →
          at0 = step ∧ op0 = true ∧ r.2.2.2.2.2.2.2.2.2 = false)) ∧
        (r.2.2.2.2.2.2.2.2.2 = true → oh0 = true ∨ ∃ pr ∈ px.pairs.val, pr.1 = r.2.2.2.2.2.2.2.1 ∧ pr.2 = ss) ∧
        (r.2.2.2.2.2.2.1.val = [] ∨ r.2.2.2.2.2.2.1 = al0))
      (fun ⟨a0, at', op', oh', j⟩ _ ⟨h1, h2, h3, h4, h5⟩ st => by
        unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as ⟨p1, p2⟩ with hp
          obtain ⟨hjlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
          have hmem : (p1, p2) ∈ px.pairs.val := by rw [← hpxeq, hget]; exact List.getElem_mem hjlt
          peel_bind st as ⟨al', at'', op'', oh''⟩ with hb
          peel_bind st as _; ok_inj st; subst st
          split at hb
          · rename_i heq2
            have heq2v : p2.val = ss.val := congrArg UScalar.val heq2
            replace hb := Result.ok_injective hb; simp only [Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
            refine ⟨?_, ?_, ?_, ?_, .inl rfl⟩
            · intro hlt _ hp1
              have hp2 : p2 = ss0 := huniq (p1, p2) hmem hp1
              rw [hp2] at heq2v; omega
            · intro _ _ _ _; rfl
            · intro hgt _ ⟨hp1, _⟩
              have hp2 : p2 = ss0 := huniq (p1, p2) hmem hp1
              rw [hp2] at heq2v; omega
            · intro _; exact .inr ⟨(p1, p2), hmem, rfl, heq2⟩
          · replace hb := Result.ok_injective hb; simp only [Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
            exact ⟨h1, h2, h3, h4, h5⟩
        · simp at st)
      (fun ⟨a0, at', op', oh', j⟩ _ hinv st => by
        unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as ⟨_, _⟩; peel_bind st as ⟨_, _, _, _⟩; peel_bind st as _; simp at st
        · ok_inj st; subst st; exact ⟨hpxeq, hinv⟩)
      _ _ ⟨fun _ h => h, fun _ _ hne heq => absurd heq hne, fun _ hoh ⟨h1, h2⟩ => ⟨h1, h2, hoh⟩,
        fun h => .inl h, .inr rfl⟩ hpl
  have hgoal : ∃ (m : Nat) (rows : List Nat),
      m ≤ n.val ∧
      (∀ ss', ss0.val < ss' → ss' < m → ∀ (hss' : ss' < 2 ^ 32),
        ∃ (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
          certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore ss' hss') = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some ins ∧
          certcheck_mach.path_check.row_closes_proj ins = ok false) ∧
      rows.Pairwise (· < ·) ∧
      (∀ r ∈ rows, ss0.val < r ∧ r < m) ∧
      (out.val.filter (fun p => p.at == step)).length = rows.length ∧
      (∀ (idx : Nat) (h1 : idx < rows.length),
        ∃ (p : certcheck_mach.path_check.SrcProj) (hss : rows[idx] < 2 ^ 32)
          (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
          (out.val.filter (fun p => p.at == step))[idx]? = some p ∧
          certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore rows[idx] hss) = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some ins ∧
          ProjMatches p ins) ∧
      (∀ ss', ss0.val < ss' → ss' < m → ss' ∉ rows →
        ∃ (hss : ss' < 2 ^ 32) (b k : Usize) (sb : ssa.SsaBlock) (ln : U32),
          certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
          f.blocks.val[b.val]? = some sb ∧
          sb.instrs.val[k.val]? = some (.Line ln)) := by
    unfold certcheck_mach.path_check.src_projs_loop2 at h
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y =>
        y.1 = f ∧
        y.2.1.pairs = px.pairs ∧
        y.2.2.2.2.2.2.2.val ≤ n.val ∧
        (y.2.2.2.2.2.2.2.val ≤ ss0.val → y.2.2.2.2.1 ≠ step) ∧
        (y.2.2.2.2.2.1 = true → y.2.2.2.2.1 = step → y.2.2.2.1.val = []) ∧
        ∃ (m : Nat) (rows : List Nat),
          m ≤ y.2.2.2.2.2.2.2.val ∧
          (y.2.2.2.2.2.1 = true → y.2.2.2.2.1 = step → m = y.2.2.2.2.2.2.2.val ∧ ss0.val < y.2.2.2.2.2.2.2.val) ∧
          (∀ ss', ss0.val < ss' → ss' < m → ∀ (hss' : ss' < 2 ^ 32),
            ∃ (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
              certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore ss' hss') = ok (some (b, k, false)) ∧
              f.blocks.val[b.val]? = some sb ∧
              sb.instrs.val[k.val]? = some ins ∧
              certcheck_mach.path_check.row_closes_proj ins = ok false) ∧
          rows.Pairwise (· < ·) ∧
          (∀ r ∈ rows, ss0.val < r ∧ r < m) ∧
          (y.2.2.1.val.filter (fun p => p.at == step)).length = rows.length ∧
          (∀ (idx : Nat) (h1 : idx < rows.length),
            ∃ (p : certcheck_mach.path_check.SrcProj) (hss : rows[idx] < 2 ^ 32)
              (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
              (y.2.2.1.val.filter (fun p => p.at == step))[idx]? = some p ∧
              certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore rows[idx] hss) = ok (some (b, k, false)) ∧
              f.blocks.val[b.val]? = some sb ∧
              sb.instrs.val[k.val]? = some ins ∧
              ProjMatches p ins) ∧
          (∀ ss', ss0.val < ss' → ss' < m → ss' ∉ rows →
            ∃ (hss : ss' < 2 ^ 32) (b k : Usize) (sb : ssa.SsaBlock) (ln : U32),
              certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
              f.blocks.val[b.val]? = some sb ∧
              sb.instrs.val[k.val]? = some (.Line ln)))
      (fun r =>
        ∃ (m : Nat) (rows : List Nat),
          m ≤ n.val ∧
          (∀ ss', ss0.val < ss' → ss' < m → ∀ (hss' : ss' < 2 ^ 32),
            ∃ (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
              certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore ss' hss') = ok (some (b, k, false)) ∧
              f.blocks.val[b.val]? = some sb ∧
              sb.instrs.val[k.val]? = some ins ∧
              certcheck_mach.path_check.row_closes_proj ins = ok false) ∧
          rows.Pairwise (· < ·) ∧
          (∀ r ∈ rows, ss0.val < r ∧ r < m) ∧
          (r.val.filter (fun p => p.at == step)).length = rows.length ∧
          (∀ (idx : Nat) (h1 : idx < rows.length),
            ∃ (p : certcheck_mach.path_check.SrcProj) (hss : rows[idx] < 2 ^ 32)
              (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
              (r.val.filter (fun p => p.at == step))[idx]? = some p ∧
              certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore rows[idx] hss) = ok (some (b, k, false)) ∧
              f.blocks.val[b.val]? = some sb ∧
              sb.instrs.val[k.val]? = some ins ∧
              ProjMatches p ins) ∧
          (∀ ss', ss0.val < ss' → ss' < m → ss' ∉ rows →
            ∃ (hss : ss' < 2 ^ 32) (b k : Usize) (sb : ssa.SsaBlock) (ln : U32),
              certcheck_mach.path_check.src_row_at f pc' (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
              f.blocks.val[b.val]? = some sb ∧
              sb.instrs.val[k.val]? = some (.Line ln)))
      ?_ ?_
      (f, px, alloc.vec.Vec.new _, alloc.vec.Vec.new _, NONE32, true, 0#usize, 0#u32) out
      ⟨rfl, rfl, Nat.zero_le _, (fun _ => hstep.symm), (fun _ h => absurd h hstep.symm),
        0, [], Nat.le_refl _, (fun _ h => absurd h hstep.symm),
        (fun _ h1 h2 => by omega), List.Pairwise.nil, (fun _ h => by cases h),
        (by simp [alloc.vec.Vec.new]), (fun _ h => absurd h (Nat.not_lt_zero _)),
        (fun _ h1 h2 _ => by omega)⟩ h
    · rintro ⟨f0, px1, o, al, a, op, cur_bi, ss⟩ x'
        ⟨hf0, hpxeq, hle, hbef, hal_step, m, rows, hmle, hmop, hopenM, hpw, hrl, hflen, hidx, hline⟩ step'
      dsimp only at hf0 hle hbef hal_step hmle hmop
      rw [hf0] at step'
      unfold certcheck_mach.path_check.src_projs_loop2.body at step'
      dsimp only at step'
      split at step'
      · rename_i hlt
        have hsslt : ss.val < n.val := by simpa using hlt
        obtain ⟨⟨v4, v5, v6, i, v7, v8, al1, at1, op1, oh1⟩, hpl, step'⟩ :=
          (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step'
        obtain ⟨hv4_eq, hp_bef, hp_eq, hp_aft, hp_oh, hp_al⟩ := pairs_step hpl hpxeq
        peel_bind step' as row with hrow
        peel_bind step' as ⟨f2, o2, al2, op2, cb1⟩ with hbr
        peel_bind step' as ss1 with hss1
        ok_inj step'; subst step'
        have hss1v := u32_add_one hss1
        have hle_n : ss1.val ≤ n.val := by omega
        have hmle' : m ≤ ss1.val := by omega
        -- `al` is empty whenever `at1 = step` and `op1 = true` and `oh1 = false`.
        have hal1_step : op1 = true → at1 = step → al1.val = [] := by
          intro ho1 ha1
          rcases lt_trichotomy ss.val ss0.val with hlt0 | heq0 | hgt0
          · exact absurd ha1 (hp_bef hlt0 (hbef (Nat.le_of_lt hlt0)))
          · have hoht := hp_eq heq0 rfl (hbef (by omega)) ha1
            rcases hp_oh hoht with h | ⟨pr, _, -, -⟩
            · cases h
            · -- opened at `ss0`, so `al1` was reset to `[]`
              unfold certcheck_mach.path_check.src_projs_loop2_loop0 at hpl
              exact BeamcProofs.Opt.Escape.loop_success _
                (fun y => y.2.2.2.1 = true → y.1.val = [])
                (fun r => r.2.2.2.2.2.2.2.2.2 = true → r.2.2.2.2.2.2.1.val = [])
                (fun _ _ hi st => by
                  unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at st; dsimp only at st
                  split at st
                  · peel_bind st as ⟨_, _⟩; peel_bind st as ⟨_, _, _, _⟩ with hb; peel_bind st as _
                    ok_inj st; subst st; split at hb
                    · ok_inj hb; rw [← hb.1]; intro _; rfl
                    · ok_inj hb; rw [← hb.1, ← hb.2.2.2]; exact hi
                  · simp at st)
                (fun _ _ hi st => by
                  unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at st; dsimp only at st
                  split at st
                  · peel_bind st as ⟨_, _⟩; peel_bind st as ⟨_, _, _, _⟩; peel_bind st as _; simp at st
                  · ok_inj st; subst st; exact hi)
                _ _ (fun h => by cases h) hpl hoht
          · obtain ⟨ha0, ho0, _⟩ := hp_aft hgt0 rfl ⟨ha1, ho1⟩
            rcases hp_al with h | rfl
            · exact h
            · exact hal_step ho0 ha0
        cases row with
        | none =>
          dsimp only at hbr
          peel_bind hbr as cb2
          ok_inj hbr
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hbr
          refine ⟨rfl, hv4_eq, hle_n,
            (fun hle1 => by dsimp only at hle1; exact hp_bef (by omega) (hbef (by omega))),
            (fun h _ => by cases h),
            m, rows, hmle', (fun h _ => by cases h),
            hopenM, hpw, hrl, hflen, hidx, hline⟩
        | some t =>
          rcases t with ⟨b, k, left⟩
          peel_bind hbr as ⟨sf, v9, v10, b1⟩ with hbr_in
          have hbr_e := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at hbr_e
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hbr_e
          split at hbr_in
          · rename_i hoh_t
            obtain ⟨⟨sf1, b2⟩, hoh, hbr_in⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr_in
            replace hbr_in := Result.ok_injective hbr_in; simp only [Prod.mk.injEq] at hbr_in
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hbr_in
            have hsf1 : sf1 = f := by
              split at hoh
              · replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh; exact hoh.1.symm
              · obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh; exact hoh.1.symm
            have hb2_op : b2 = true → op1 = true := by
              intro hb2
              split at hoh
              · replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh; rw [← hoh.2] at hb2; cases hb2
              · obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                obtain ⟨b4, hb4, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
                replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh
                split at hb4 <;> (replace hb4 := Result.ok_injective hb4; rw [← hoh.2, ← hb4] at hb2; first | exact hb2 | cases hb2)
            refine ⟨hsf1, hv4_eq, hle_n, ?_, ?_, ?_⟩
            · intro hle1
              dsimp only at hle1 ⊢
              rcases hp_oh hoh_t with h | ⟨pr, hmem, hp1, hp2⟩
              · cases h
              · have hss_eq : ss.val = pr.2.val := congrArg UScalar.val hp2.symm
                intro hat1
                have := congrArg UScalar.val (huniq pr hmem (by rw [hp1, hat1]))
                omega
            · exact fun ho1 ha1 => hal1_step (hb2_op ho1) ha1
            · by_cases ha1 : at1 = step ∧ b2 = true
              · rcases hp_oh hoh_t with h | ⟨pr, hmem, hp1, hp2⟩
                · cases h
                · have hss0_eq : ss.val = ss0.val := by
                    have h1 := congrArg UScalar.val (huniq pr hmem (by rw [hp1, ha1.1]))
                    have h2 := congrArg UScalar.val hp2
                    omega
                  refine ⟨ss1.val, rows, Nat.le_refl _, fun _ _ => ⟨rfl, by rw [hss1v, hss0_eq]; omega⟩,
                    fun ss' h1 h2 => by omega, hpw, fun r hr => ?_,
                    hflen, hidx, fun ss' h1 h2 => by omega⟩
                  have := hrl r hr; exact ⟨this.1, by omega⟩
              · exact ⟨m, rows, hmle', fun ho1 ha => absurd ⟨ha, ho1⟩ ha1,
                  hopenM, hpw, hrl, hflen, hidx, hline⟩
          · rename_i hoh_f
            have hoh1f : oh1 = false := by cases oh1 with | false => rfl | true => exact absurd rfl hoh_f
            split at hbr_in
            · -- `left = true`: closes projection window
              ok_inj hbr_in; obtain ⟨rfl, rfl, rfl, rfl⟩ := hbr_in
              exact ⟨rfl, hv4_eq, hle_n,
                (fun hle1 => by dsimp only at hle1 ⊢; exact hp_bef (by omega) (hbef (by omega))),
                (fun h _ => by cases h),
                m, rows, hmle', (fun h _ => by cases h),
                hopenM, hpw, hrl, hflen, hidx, hline⟩
            · -- `left = false`: instruction row
              rename_i hnf
              have hleft : left = false := by cases left with | false => rfl | true => exact absurd rfl hnf
              subst hleft
              peel_bind hbr_in as sb with hsb
              peel_bind hbr_in as ins with hins
              peel_bind hbr_in as mp with hmatch
              cases mp with | mk o3 ins1 =>
              peel_bind hbr_in as b2 with hb2
              peel_bind hbr_in as bp with hbp
              cases bp with | mk al_b op_b =>
              replace hbr_in := Result.ok_injective hbr_in; simp only [Prod.mk.injEq] at hbr_in
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hbr_in
              obtain ⟨hblt, hsbget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
              obtain ⟨hklt, hinsget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
              have hkeep_inv : op_b = true → b2 = false ∧ op1 = true ∧ al_b = al1 := by
                intro hob
                split at hbp
                · ok_inj hbp; rw [← hbp.2] at hob; cases hob
                · ok_inj hbp
                  have hb2f : b2 = false := by cases b2 with | false => rfl | true => contradiction
                  exact ⟨hb2f, by cases op1 with | true => rfl | false => rw [← hbp.2] at hob; simp at hob,
                    hbp.1.symm⟩
              have hgt0_of : op1 = true → at1 = step → ss0.val < ss.val := by
                intro ho1 ha1
                rcases lt_trichotomy ss.val ss0.val with hlt0 | heq0 | hgt0
                · exact absurd ha1 (hp_bef hlt0 (hbef (Nat.le_of_lt hlt0)))
                · exact absurd (hp_eq heq0 rfl (hbef (by omega)) ha1) (by rw [hoh1f]; decide)
                · exact hgt0
              refine ⟨rfl, hv4_eq, hle_n,
                (fun hle1 => by dsimp only at hle1; exact hp_bef (by omega) (hbef (by omega))),
                fun hob ha1 => by
                  obtain ⟨-, ho1, rfl⟩ := hkeep_inv hob
                  exact hal1_step ho1 ha1, ?_⟩
              have hins1_eq : ins1 = ins := by
                split at hmatch
                · split at hmatch
                  · cases ins with
                    | TupleGet dst tuple idx =>
                      dsimp only at hmatch
                      peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                      peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch
                      exact hmatch.2.symm
                    | ConsHead dst list =>
                      dsimp only at hmatch; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch; exact hmatch.2.symm
                    | ConsTail dst list =>
                      dsimp only at hmatch; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch; exact hmatch.2.symm
                    | _ => dsimp only at hmatch; ok_inj hmatch; exact hmatch.2.symm
                  · split at hmatch
                    · cases ins with
                      | TupleGet dst tuple idx =>
                        dsimp only at hmatch
                        peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                        peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch
                        exact hmatch.2.symm
                      | ConsHead dst list =>
                        dsimp only at hmatch; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch; exact hmatch.2.symm
                      | ConsTail dst list =>
                        dsimp only at hmatch; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch; exact hmatch.2.symm
                      | _ => dsimp only at hmatch; ok_inj hmatch; exact hmatch.2.symm
                    · ok_inj hmatch; exact hmatch.2.symm
                · ok_inj hmatch; exact hmatch.2.symm
              subst hins1_eq
              by_cases hact : op1 = true ∧ at1 = step
              · obtain ⟨ho1, ha1⟩ := hact
                have hgt0 := hgt0_of ho1 ha1
                obtain ⟨ha0, ho0, _⟩ := hp_aft hgt0 rfl ⟨ha1, ho1⟩
                obtain ⟨hm_eq, hss_gt⟩ := hmop ho0 ha0
                have hal1e := hal1_step ho1 ha1
                rw [if_pos ho1, if_neg (ha1 ▸ hstep)] at hmatch
                split at hmatch
                · cases ins1 with
                  | TupleGet dst tuple idx =>
                    dsimp only at hmatch
                    peel_bind hmatch as i1 with hi1
                    peel_bind hmatch as i2 with hi2
                    peel_bind hmatch as i3 with hi3
                    peel_bind hmatch as i4 with hi4
                    peel_bind hmatch as i5 with hi5
                    peel_bind hmatch as i6 with hi6
                    peel_bind hmatch as o4 with ho4
                    ok_inj hmatch; rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                    have hi2v : i2.val = idx.val := by
                      have hcast : UScalar.hcast .I64 idx = i2 := Result.ok_injective hi2
                      rw [← hcast, UScalar.hcast_val_eq]
                      have hb : idx.val < 2 ^ 32 := idx.hBounds
                      exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
                    have hi3v : i3.val = 2 + idx.val := by
                      have := IScalar.add_equiv 2#i64 i2; rw [hi3] at this; simp at this; omega
                    have hi4v : i4.val = idx.val := by
                      have hcast : UScalar.hcast .I64 idx = i4 := Result.ok_injective hi4
                      rw [← hcast, UScalar.hcast_val_eq]
                      have hb : idx.val < 2 ^ 32 := idx.hBounds
                      exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
                    have hi5v : i5.val = 8 * idx.val := by
                      have := IScalar.mul_equiv 8#i64 i4
                      change (8#i64.mul i4) = ok i5 at hi5; simp [hi5] at this; omega
                    have hi6v : i6.val = 8 * idx.val + 6 := by
                      have := IScalar.add_equiv i5 6#i64; rw [hi6] at this; simp at this; omega
                    have hi1eq : i1 = tuple := by
                      rcases alias_lookup_mem hi1 with rfl | hmem
                      · rfl
                      · rw [BeamcProofs.Ssa.deref_val, hal1e] at hmem; cases hmem
                    refine ⟨ss1.val, rows ++ [ss.val], Nat.le_refl _, fun _ _ => ⟨rfl, by rw [hss1v]; omega⟩,
                      ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro ss' h1 h2 hss'
                      by_cases heq : ss' = ss.val
                      · subst heq
                        exact ⟨b, k, sb, .TupleGet dst tuple idx,
                          by rw [show U32.ofNatCore ss.val hss' = ss from UScalar.eq_of_val_eq rfl]; exact hrow,
                          by rw [List.getElem?_eq_getElem hblt, hsbget],
                          by rw [List.getElem?_eq_getElem hklt, hinsget],
                          by simp [certcheck_mach.path_check.row_closes_proj, BeamcCore.CertCheck.ssa.verify.instr_edge, BeamcCore.Opt.ssa.verify.instr_edge, core.option.Option.is_some]⟩
                      · exact hopenM ss' h1 (by omega) hss'
                    · exact List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun r hr _ h => by
                        simp only [List.mem_singleton] at h; subst h; have := (hrl r hr).2; omega⟩
                    · intro r hr; rcases List.mem_append.mp hr with hr | hr
                      · have := hrl r hr; exact ⟨this.1, by omega⟩
                      · simp only [List.mem_singleton] at hr; subst hr; exact ⟨hgt0, by omega⟩
                    · simp only [List.filter_append, List.filter_cons, List.filter_nil, ha1, beq_self_eq_true, ↓reduceIte,
                        List.length_append, List.length_singleton, hflen]
                    · intro idx' hi'
                      rw [List.length_append, List.length_singleton] at hi'
                      by_cases hlt' : idx' < rows.length
                      · obtain ⟨q, hqss, b', k', sb', ins', hqf, hqr, hqb, hqk, hqpm⟩ := hidx idx' hlt'
                        refine ⟨q, by rw [List.getElem_append_left hlt']; exact hqss, b', k', sb', ins', ?_, ?_, hqb, hqk, hqpm⟩
                        · rw [List.filter_append, List.getElem?_append_left (by rw [hflen]; exact hlt')]; exact hqf
                        · simpa [List.getElem_append_left hlt'] using hqr
                      · have heq' : idx' = rows.length := by omega
                        subst heq'
                        refine ⟨certcheck_mach.path_check.SrcProj.mk at1 i1 abi.TAG_PRIMARY_BOXED i3 dst i6,
                          by simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]; exact ss.hBounds,
                          b, k, sb, .TupleGet dst tuple idx, ?_, ?_,
                          by rw [List.getElem?_eq_getElem hblt, hsbget],
                          by rw [List.getElem?_eq_getElem hklt, hinsget],
                          ⟨hi1eq, rfl, hi3v, rfl, hi6v⟩⟩
                        · simp only [List.filter_append, List.filter_cons, List.filter_nil, ha1, beq_self_eq_true, ↓reduceIte]
                          rw [List.getElem?_append_right (by rw [hflen])]; simp [hflen]
                        · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
                          rw [show U32.ofNatCore ss.val ss.hBounds = ss from UScalar.eq_of_val_eq rfl]; exact hrow
                    · intro ss' h1 h2 hnot
                      have hne' : ss' ≠ ss.val := fun heq => hnot (by simp [heq])
                      exact hline ss' h1 (by omega) (fun hm' => hnot (List.mem_append_left _ hm'))
                  | ConsHead dst list =>
                    dsimp only at hmatch
                    peel_bind hmatch as i1 with hi1
                    peel_bind hmatch as o4 with ho4
                    ok_inj hmatch; rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                    have hi1eq : i1 = list := by
                      rcases alias_lookup_mem hi1 with rfl | hmem
                      · rfl
                      · rw [BeamcProofs.Ssa.deref_val, hal1e] at hmem; cases hmem
                    refine ⟨ss1.val, rows ++ [ss.val], Nat.le_refl _, fun _ _ => ⟨rfl, by rw [hss1v]; omega⟩,
                      ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro ss' h1 h2 hss'
                      by_cases heq : ss' = ss.val
                      · subst heq
                        exact ⟨b, k, sb, .ConsHead dst list,
                          by rw [show U32.ofNatCore ss.val hss' = ss from UScalar.eq_of_val_eq rfl]; exact hrow,
                          by rw [List.getElem?_eq_getElem hblt, hsbget],
                          by rw [List.getElem?_eq_getElem hklt, hinsget],
                          by simp [certcheck_mach.path_check.row_closes_proj, BeamcCore.CertCheck.ssa.verify.instr_edge, BeamcCore.Opt.ssa.verify.instr_edge, core.option.Option.is_some]⟩
                      · exact hopenM ss' h1 (by omega) hss'
                    · exact List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun r hr _ h => by
                        simp only [List.mem_singleton] at h; subst h; have := (hrl r hr).2; omega⟩
                    · intro r hr; rcases List.mem_append.mp hr with hr | hr
                      · have := hrl r hr; exact ⟨this.1, by omega⟩
                      · simp only [List.mem_singleton] at hr; subst hr; exact ⟨hgt0, by omega⟩
                    · simp only [List.filter_append, List.filter_cons, List.filter_nil, ha1, beq_self_eq_true, ↓reduceIte,
                        List.length_append, List.length_singleton, hflen]
                    · intro idx' hi'
                      rw [List.length_append, List.length_singleton] at hi'
                      by_cases hlt' : idx' < rows.length
                      · obtain ⟨q, hqss, b', k', sb', ins', hqf, hqr, hqb, hqk, hqpm⟩ := hidx idx' hlt'
                        refine ⟨q, by rw [List.getElem_append_left hlt']; exact hqss, b', k', sb', ins', ?_, ?_, hqb, hqk, hqpm⟩
                        · rw [List.filter_append, List.getElem?_append_left (by rw [hflen]; exact hlt')]; exact hqf
                        · simpa [List.getElem_append_left hlt'] using hqr
                      · have heq' : idx' = rows.length := by omega
                        subst heq'
                        refine ⟨certcheck_mach.path_check.SrcProj.mk at1 i1 abi.TAG_PRIMARY_LIST 0#i64 dst (-1)#i64,
                          by simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]; exact ss.hBounds,
                          b, k, sb, .ConsHead dst list, ?_, ?_,
                          by rw [List.getElem?_eq_getElem hblt, hsbget],
                          by rw [List.getElem?_eq_getElem hklt, hinsget], ⟨hi1eq, rfl, rfl, rfl, rfl⟩⟩
                        · simp only [List.filter_append, List.filter_cons, List.filter_nil, ha1, beq_self_eq_true, ↓reduceIte]
                          rw [List.getElem?_append_right (by rw [hflen])]; simp [hflen]
                        · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
                          rw [show U32.ofNatCore ss.val ss.hBounds = ss from UScalar.eq_of_val_eq rfl]; exact hrow
                    · intro ss' h1 h2 hnot
                      have hne' : ss' ≠ ss.val := fun heq => hnot (by simp [heq])
                      exact hline ss' h1 (by omega) (fun hm' => hnot (List.mem_append_left _ hm'))
                  | ConsTail dst list =>
                    dsimp only at hmatch
                    peel_bind hmatch as i1 with hi1
                    peel_bind hmatch as o4 with ho4
                    ok_inj hmatch; rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                    have hi1eq : i1 = list := by
                      rcases alias_lookup_mem hi1 with rfl | hmem
                      · rfl
                      · rw [BeamcProofs.Ssa.deref_val, hal1e] at hmem; cases hmem
                    refine ⟨ss1.val, rows ++ [ss.val], Nat.le_refl _, fun _ _ => ⟨rfl, by rw [hss1v]; omega⟩,
                      ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro ss' h1 h2 hss'
                      by_cases heq : ss' = ss.val
                      · subst heq
                        exact ⟨b, k, sb, .ConsTail dst list,
                          by rw [show U32.ofNatCore ss.val hss' = ss from UScalar.eq_of_val_eq rfl]; exact hrow,
                          by rw [List.getElem?_eq_getElem hblt, hsbget],
                          by rw [List.getElem?_eq_getElem hklt, hinsget],
                          by simp [certcheck_mach.path_check.row_closes_proj, BeamcCore.CertCheck.ssa.verify.instr_edge, BeamcCore.Opt.ssa.verify.instr_edge, core.option.Option.is_some]⟩
                      · exact hopenM ss' h1 (by omega) hss'
                    · exact List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun r hr _ h => by
                        simp only [List.mem_singleton] at h; subst h; have := (hrl r hr).2; omega⟩
                    · intro r hr; rcases List.mem_append.mp hr with hr | hr
                      · have := hrl r hr; exact ⟨this.1, by omega⟩
                      · simp only [List.mem_singleton] at hr; subst hr; exact ⟨hgt0, by omega⟩
                    · simp only [List.filter_append, List.filter_cons, List.filter_nil, ha1, beq_self_eq_true, ↓reduceIte,
                        List.length_append, List.length_singleton, hflen]
                    · intro idx' hi'
                      rw [List.length_append, List.length_singleton] at hi'
                      by_cases hlt' : idx' < rows.length
                      · obtain ⟨q, hqss, b', k', sb', ins', hqf, hqr, hqb, hqk, hqpm⟩ := hidx idx' hlt'
                        refine ⟨q, by rw [List.getElem_append_left hlt']; exact hqss, b', k', sb', ins', ?_, ?_, hqb, hqk, hqpm⟩
                        · rw [List.filter_append, List.getElem?_append_left (by rw [hflen]; exact hlt')]; exact hqf
                        · simpa [List.getElem_append_left hlt'] using hqr
                      · have heq' : idx' = rows.length := by omega
                        subst heq'
                        refine ⟨certcheck_mach.path_check.SrcProj.mk at1 i1 abi.TAG_PRIMARY_LIST 0#i64 dst 7#i64,
                          by simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]; exact ss.hBounds,
                          b, k, sb, .ConsTail dst list, ?_, ?_,
                          by rw [List.getElem?_eq_getElem hblt, hsbget],
                          by rw [List.getElem?_eq_getElem hklt, hinsget], ⟨hi1eq, rfl, rfl, rfl, rfl⟩⟩
                        · simp only [List.filter_append, List.filter_cons, List.filter_nil, ha1, beq_self_eq_true, ↓reduceIte]
                          rw [List.getElem?_append_right (by rw [hflen])]; simp [hflen]
                        · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
                          rw [show U32.ofNatCore ss.val ss.hBounds = ss from UScalar.eq_of_val_eq rfl]; exact hrow
                    · intro ss' h1 h2 hnot
                      have hne' : ss' ≠ ss.val := fun heq => hnot (by simp [heq])
                      exact hline ss' h1 (by omega) (fun hm' => hnot (List.mem_append_left _ hm'))
                  | Line ln =>
                    dsimp only at hmatch; ok_inj hmatch; rw [← hmatch.1]
                    refine ⟨ss1.val, rows, Nat.le_refl _, fun _ _ => ⟨rfl, by rw [hss1v]; omega⟩,
                      ?_, hpw, (fun r hr => ⟨(hrl r hr).1, by have := (hrl r hr).2; omega⟩),
                      hflen, hidx, ?_⟩
                    · intro ss' h1 h2 hss'
                      by_cases heq : ss' = ss.val
                      · subst heq
                        exact ⟨b, k, sb, .Line ln,
                          by rw [show U32.ofNatCore ss.val hss' = ss from UScalar.eq_of_val_eq rfl]; exact hrow,
                          by rw [List.getElem?_eq_getElem hblt, hsbget],
                          by rw [List.getElem?_eq_getElem hklt, hinsget],
                          by simp [certcheck_mach.path_check.row_closes_proj, BeamcCore.CertCheck.ssa.verify.instr_edge, BeamcCore.Opt.ssa.verify.instr_edge, core.option.Option.is_some]⟩
                      · exact hopenM ss' h1 (by omega) hss'
                    · intro ss' h1 h2 hnot
                      by_cases heq : ss' = ss.val
                      · subst heq
                        exact ⟨ss.hBounds, b, k, sb, ln,
                          by rw [show U32.ofNatCore ss.val ss.hBounds = ss from UScalar.eq_of_val_eq rfl]; exact hrow,
                          by rw [List.getElem?_eq_getElem hblt, hsbget],
                          by rw [List.getElem?_eq_getElem hklt, hinsget]⟩
                      · exact hline ss' h1 (by omega) hnot
                  | _ =>
                    dsimp only at hmatch; ok_inj hmatch; rw [← hmatch.1]
                    refine ⟨m, rows, by omega, (fun hob _ => by
                      obtain ⟨hb2f, -, -⟩ := hkeep_inv hob
                      rw [hb2f] at hb2
                      have hpure := row_closes_proj_false_pure hb2
                      simp at hpure),
                      hopenM, hpw, hrl, hflen, hidx, hline⟩
                · rename_i hnf; exfalso; exact hnf rfl
              · -- `¬ (op1 = true ∧ at1 = step)`: no `step`-tagged projection can be pushed
                have hfilt_eq : o3.val.filter (fun p => p.at == step) = o.val.filter (fun p => p.at == step) := by
                  split at hmatch
                  · rename_i ho1
                    have hat_ne : at1 ≠ step := fun h => hact ⟨ho1, h⟩
                    split at hmatch
                    · cases ins1 <;> first
                        | (ok_inj hmatch; rw [← hmatch.1])
                        | (peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                           peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                           peel_bind hmatch as _ with ho4; ok_inj hmatch
                           rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4, List.filter_append]; simp [hat_ne])
                        | (peel_bind hmatch as _; peel_bind hmatch as _ with ho4; ok_inj hmatch
                           rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4, List.filter_append]; simp [hat_ne])
                    · split at hmatch
                      · cases ins1 <;> first
                          | (ok_inj hmatch; rw [← hmatch.1])
                          | (peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                             peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                             peel_bind hmatch as _ with ho4; ok_inj hmatch
                             rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4, List.filter_append]; simp [hat_ne])
                          | (peel_bind hmatch as _; peel_bind hmatch as _ with ho4; ok_inj hmatch
                             rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4, List.filter_append]; simp [hat_ne])
                      · ok_inj hmatch; rw [← hmatch.1]
                  · ok_inj hmatch; rw [← hmatch.1]
                exact ⟨m, rows, by omega, fun hob ha => by
                  obtain ⟨-, ho1, -⟩ := hkeep_inv hob
                  exact absurd ⟨ho1, ha⟩ hact,
                  hopenM, hpw, hrl, by rw [hfilt_eq]; exact hflen, by rw [hfilt_eq]; exact hidx, hline⟩
      · simp at step'
    · rintro ⟨f0, px1, o, al, a, op, cur_bi, ss⟩ r ⟨_, _, hle, _, _, m, rows, hmle, _, hrest⟩ step'
      unfold certcheck_mach.path_check.src_projs_loop2.body at step'
      dsimp only at step'
      split at step'
      · peel_bind step' as ⟨_, _, _, _, _, _, _, _, _, _⟩
        peel_bind step' as row
        peel_bind step' as ⟨_, _, _, _, _⟩
        peel_bind step' as ss1; simp at step'
      · ok_inj step'; subst step'
        exact ⟨m, rows, Nat.le_trans hmle hle, hrest⟩
  rw [← hpc_eq]; exact hgoal

/-- **If the opening row `ss0` of barrier `step` is a `left` row or has a local exception/failure
edge (`instr_edge`), then `src_projs` emits zero projections for `step`.** -/
theorem src_projs_step_empty_of_exc
    {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert} {px : certfmt.PathExt}
    {out : alloc.vec.Vec certcheck_mach.path_check.SrcProj} {step ss0 : U32}
    (h : certcheck_mach.path_check.src_projs f pc px = ok out)
    (hstep : step ≠ NONE32)
    (huniq : ∀ pr ∈ px.pairs.val, pr.1 = step → pr.2 = ss0)
    (hnone_or_exc : ss0.val = 4294967295 ∨ certcheck_mach.path_check.src_row_at f pc ss0 = ok none ∨
      ∃ b0 k0 left0, certcheck_mach.path_check.src_row_at f pc ss0 = ok (some (b0, k0, left0)) ∧
        (left0 = true ∨ ∃ sb ins e, f.blocks.val[b0.val]? = some sb ∧
          sb.instrs.val[k0.val]? = some ins ∧ BeamcCore.CertCheck.ssa.verify.instr_edge ins = ok (some e))) :
    ∀ p ∈ out.val, p.at ≠ step := by
  unfold certcheck_mach.path_check.src_projs at h
  obtain ⟨⟨f1, v, v1, v2, v3, pe, n⟩, hl0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨fbn, hnodup, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hpc_eq : ({ g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe } :
      opt_verify.cut.PathCert) = pc := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => (opt_verify.cut.PathCert.mk r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1) = pc)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  have hf1_eq : f1 = f := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True) (fun r => r.1 = f)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as _; peel_bind st as _; peel_bind st as _; peel_bind st as _; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  let pc' : opt_verify.cut.PathCert := { g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe }
  have hne0 : ss0.val = 4294967295 ∨ certcheck_mach.path_check.src_row_at f pc' ss0 = ok none ∨
      ∃ b0 k0 left0, certcheck_mach.path_check.src_row_at f pc' ss0 = ok (some (b0, k0, left0)) ∧
        (left0 = true ∨ ∃ sb ins e, f.blocks.val[b0.val]? = some sb ∧
          sb.instrs.val[k0.val]? = some ins ∧ BeamcCore.CertCheck.ssa.verify.instr_edge ins = ok (some e)) := by
    rwa [show pc' = pc from hpc_eq]
  unfold certcheck_mach.path_check.src_projs_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y =>
      y.1 = f ∧
      y.2.1.pairs = px.pairs ∧
      (y.2.2.2.2.2.1 = true → y.2.2.2.2.1 ≠ step) ∧
      (∀ p ∈ y.2.2.1.val, p.at ≠ step))
    (fun y => ∀ p ∈ y.val, p.at ≠ step)
    ?_ ?_ _ _
    ⟨hf1_eq, rfl, (fun _ => hstep.symm), (fun _ hm => by cases hm)⟩ h
  · rintro ⟨f0, px1, o, al, a, op, cur_bi, ss⟩ x' ⟨hf0, hpxeq, hcl, hno⟩ step'
    dsimp only at hf0 hpxeq hcl hno
    rw [hf0] at step'
    unfold certcheck_mach.path_check.src_projs_loop2.body at step'
    dsimp only at step'
    split at step'
    · rename_i hlt_n
      obtain ⟨⟨v4, v5, v6, i, v7, v8, al1, at1, op1, oh1⟩, hpl, step'⟩ :=
        (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step'
      have hpl_inv : ∀ {px0 : certfmt.PathExt} {al0 : alloc.vec.Vec (U32 × U32)} {at0 : U32} {op0 : Bool}
          {oh0 : Bool} {pi0 : Usize} {v4 v5 v6 v7 v8 al1 at1 op1 oh1 i0},
          px0.pairs = px.pairs →
          (op0 = true → at0 ≠ step) →
          (oh0 = true → at0 = step → ss.val = ss0.val) →
          certcheck_mach.path_check.src_projs_loop2_loop0 px0 al0 at0 op0 ss oh0 pi0 =
            ok (v4, v5, v6, i0, v7, v8, al1, at1, op1, oh1) →
          v4 = px.pairs ∧
          (oh1 = false → op1 = true → at1 ≠ step) ∧
          (oh1 = true → at1 = step → ss.val = ss0.val) := by
        intro px0 al0 at0 op0 oh0 pi0 v4 v5 v6 v7 v8 al1 at1 op1 oh1 i0 hpeq hc0 ho0 hlo
        unfold certcheck_mach.path_check.src_projs_loop2_loop0 at hlo
        exact BeamcProofs.Opt.Escape.loop_success _
          (fun y =>
            (y.2.2.2.1 = false → y.2.2.1 = true → y.2.1 ≠ step) ∧
            (y.2.2.2.1 = true → y.2.1 = step → ss.val = ss0.val))
          (fun r =>
            r.1 = px.pairs ∧
            (r.2.2.2.2.2.2.2.2.2 = false → r.2.2.2.2.2.2.2.2.1 = true → r.2.2.2.2.2.2.2.1 ≠ step) ∧
            (r.2.2.2.2.2.2.2.2.2 = true → r.2.2.2.2.2.2.2.1 = step → ss.val = ss0.val))
          (fun ⟨a0, at', op', oh', j⟩ _ ⟨hca, hoa⟩ st => by
            unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at st; dsimp only at st
            split at st
            · peel_bind st as ⟨p1, p2⟩ with hp
              obtain ⟨hpi, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
              have hmem : (p1, p2) ∈ px.pairs.val := by rw [← hpeq, hget]; exact List.getElem_mem hpi
              peel_bind st as ⟨al', at'', op'', oh''⟩ with hb
              peel_bind st as _; ok_inj st; subst st
              split at hb
              · rename_i heqss
                replace hb := Result.ok_injective hb; simp only [Prod.mk.injEq] at hb
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
                refine ⟨(fun h => by cases h), fun _ hpr1 => ?_⟩
                have h2 := huniq (p1, p2) hmem hpr1
                exact (congrArg UScalar.val heqss).symm.trans (congrArg UScalar.val h2)
              · replace hb := Result.ok_injective hb; simp only [Prod.mk.injEq] at hb
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
                exact ⟨hca, hoa⟩
            · simp at st)
          (fun ⟨a0, at', op', oh', j⟩ _ hinv st => by
            unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at st; dsimp only at st
            split at st
            · peel_bind st as ⟨_, _⟩; peel_bind st as ⟨_, _, _, _⟩; peel_bind st as _; simp at st
            · ok_inj st; subst st; exact ⟨hpeq, hinv⟩)
          _ _ ⟨fun _ => hc0, ho0⟩ hlo
      obtain ⟨hpx1, hcl1, hoh1⟩ := hpl_inv hpxeq hcl (fun h => by cases h) hpl
      obtain ⟨row, hrow, step'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step'
      obtain ⟨⟨f2, o2, al2, op2, cb1⟩, hbr, step'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step'
      obtain ⟨ss1, _, step'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step'
      ok_inj step'; subst step'
      match row with
      | none =>
        dsimp only at hbr
        obtain ⟨cb2, _, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
        replace hbr := Result.ok_injective hbr; simp only [Prod.mk.injEq] at hbr
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hbr
        exact ⟨rfl, hpx1, (fun h => by cases h), hno⟩
      | some ⟨b, k, left⟩ =>
        dsimp only at hbr
        obtain ⟨⟨sf, v9, v10, b1⟩, hsm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
        replace hbr := Result.ok_injective hbr; simp only [Prod.mk.injEq] at hbr
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hbr
        split at hsm
        · rename_i hoh_t
          obtain ⟨⟨sf1, b2⟩, hoh, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
          replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hsm
          have hsf1 : sf1 = f := by
            split at hoh
            · replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh; exact hoh.1.symm
            · obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
              obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
              obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
              obtain ⟨_, _, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
              replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh; exact hoh.1.symm
          refine ⟨hsf1, hpx1, ?_, hno⟩
          intro hb2 hat1
          have hss_eq : ss = ss0 := UScalar.eq_of_val_eq (hoh1 hoh_t hat1)
          subst hss_eq
          rcases hne0 with hmax | hnone | ⟨b0, k0, left0, hrow0', hexc⟩
          · have hnb : n.val < 4294967296 := n.hBounds
            have hlt_v : ss.val < n.val := by simpa using hlt_n
            omega
          · cases Result.ok_injective (hrow.symm.trans hnone)
          have hrow_eq := Result.ok_injective (hrow.symm.trans hrow0')
          simp only [Option.some.injEq, Prod.mk.injEq] at hrow_eq
          obtain ⟨rfl, rfl, rfl⟩ := hrow_eq
          rcases hexc with rfl | ⟨sb0, ins0, e0, hsb0, hins0, hsome0⟩
          · replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh
            rw [← hoh.2] at hb2; cases hb2
          · split at hoh
            · replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh
              rw [← hoh.2] at hb2; cases hb2
            · obtain ⟨sb1, hsb1, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
              obtain ⟨ins1, hins1, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
              obtain ⟨o1, ho1, hoh⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hoh
              obtain ⟨hsb1_lt, hsb1_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb1
              obtain ⟨hins1_lt, hins1_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins1
              have : sb1 = sb0 := by
                rw [List.getElem?_eq_getElem hsb1_lt, ← hsb1_eq] at hsb0
                exact Option.some.inj hsb0
              subst this
              have : ins1 = ins0 := by
                rw [List.getElem?_eq_getElem hins1_lt, ← hins1_eq] at hins0
                exact Option.some.inj hins0
              subst this
              have ho1_eq : o1 = some e0 := Result.ok_injective (ho1.symm.trans hsome0)
              subst ho1_eq
              rw [show core.option.Option.is_some (some e0) = true from rfl] at hoh
              simp only [↓reduceIte, Std.bind_ok] at hoh
              replace hoh := Result.ok_injective hoh; simp only [Prod.mk.injEq] at hoh
              rw [← hoh.2] at hb2; cases hb2
        · rename_i hoh_f
          have hoh1f : oh1 = false := by cases oh1 with | false => rfl | true => exact absurd rfl hoh_f
          have hcl1' : op1 = true → at1 ≠ step := hcl1 hoh1f
          split at hsm
          · replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsm
            exact ⟨rfl, hpx1, (fun h => by cases h), hno⟩
          · obtain ⟨sb, _, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
            obtain ⟨ins, _, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
            obtain ⟨⟨o3, ins1⟩, hmatch, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
            obtain ⟨_, _, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
            obtain ⟨⟨v11, b3⟩, hbp, hsm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsm
            replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hsm
            have hno' : ∀ p ∈ o3.val, p.at ≠ step := by
              split at hmatch
              · rename_i ho1
                have hat_ne : at1 ≠ step := hcl1' ho1
                split at hmatch
                · cases ins <;> first
                    | (ok_inj hmatch; rw [← hmatch.1]; exact hno)
                    | (peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                       peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                       peel_bind hmatch as _ with ho4; ok_inj hmatch
                       rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                       intro p hp; rcases List.mem_append.mp hp with h1 | h2
                       · exact hno p h1
                       · simp only [List.mem_singleton] at h2; subst h2; exact hat_ne)
                    | (peel_bind hmatch as _; peel_bind hmatch as _ with ho4; ok_inj hmatch
                       rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                       intro p hp; rcases List.mem_append.mp hp with h1 | h2
                       · exact hno p h1
                       · simp only [List.mem_singleton] at h2; subst h2; exact hat_ne)
                · split at hmatch
                  · cases ins <;> first
                      | (ok_inj hmatch; rw [← hmatch.1]; exact hno)
                      | (peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                         peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                         peel_bind hmatch as _ with ho4; ok_inj hmatch
                         rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                         intro p hp; rcases List.mem_append.mp hp with h1 | h2
                         · exact hno p h1
                         · simp only [List.mem_singleton] at h2; subst h2; exact hat_ne)
                      | (peel_bind hmatch as _; peel_bind hmatch as _ with ho4; ok_inj hmatch
                         rw [← hmatch.1, BeamcProofs.Ssa.push_ok _ _ _ ho4]
                         intro p hp; rcases List.mem_append.mp hp with h1 | h2
                         · exact hno p h1
                         · simp only [List.mem_singleton] at h2; subst h2; exact hat_ne)
                  · ok_inj hmatch; rw [← hmatch.1]; exact hno
              · ok_inj hmatch; rw [← hmatch.1]; exact hno
            have hcl' : b3 = true → at1 ≠ step := by
              intro hb3
              split at hbp
              · replace hbp := Result.ok_injective hbp; simp only [Prod.mk.injEq] at hbp
                rw [← hbp.2] at hb3; cases hb3
              · replace hbp := Result.ok_injective hbp; simp only [Prod.mk.injEq] at hbp
                exact hcl1' (by rwa [hbp.2])
            exact ⟨rfl, hpx1, hcl', hno'⟩
    · simp at step'
  · rintro ⟨f0, px1, o, al, a, op, cur_bi, ss⟩ r ⟨_, _, _, hno⟩ step'
    unfold certcheck_mach.path_check.src_projs_loop2.body at step'; dsimp only at step'
    split at step'
    · obtain ⟨_, _, step'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step'
      obtain ⟨_, _, step'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step'
      obtain ⟨_, _, step'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step'
      obtain ⟨_, _, step'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step'; simp at step'
    · ok_inj step'; subst step'; exact hno

end BeamcProofs.CertCheck.SrcProjSound
