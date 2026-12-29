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

/-- `row_closes_proj ins = ok false` implies `ins` is one of the pure straight-line instructions
(no calls, effects, checks, arithmetic, or unboxing). -/
theorem row_closes_proj_false_pure {ins : ssa.SsaInstr}
    (h : certcheck_mach.path_check.row_closes_proj ins = ok false) :
    match ins with
    | .ConstSmall _ _ | .ConstAtom _ _ | .ConstNil _ | .ConstFloatBits _ _
    | .ConstLiteral _ _ | .BoxI64 _ _ | .CmpEq _ _ _ | .CmpLt _ _ _
    | .MakeTuple _ _ _ | .TupleGet _ _ _ | .MakeCons _ _ _
    | .ConsHead _ _ | .ConsTail _ _ | .MakeFun _ _ _ | .Line _ => True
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

private theorem patch_loop_preserves_outOk {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert}
    {px : certfmt.PathExt} {ss : Nat}
    {out out1 : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    {at_ deferred : U32} {xi : Usize}
    (h : certcheck_mach.path_check.src_projs_loop1_loop0_loop0 out at_ deferred xi = ok out1)
    (hne : at_ ≠ NONE32)
    (hok : OutOk f pc px ss out.val) :
    OutOk f pc px ss out1.val := by
  unfold certcheck_mach.path_check.src_projs_loop1_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => OutOk f pc px ss y.1.val)
    (fun r => OutOk f pc px ss r.val)
    ?_ ?_ _ _ hok h
  · rintro ⟨o, j⟩ x' ho step
    unfold certcheck_mach.path_check.src_projs_loop1_loop0_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as sp with hsp
      peel_bind step as o1 with ho1
      peel_bind step as j1 with hj1
      ok_inj step; subst step
      split at ho1
      · obtain ⟨⟨sp1, back⟩, hmut, ho1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
        obtain ⟨_, _, hback⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ hmut
        have heo1 := Result.ok_injective ho1
        intro p hp hpnone
        rw [← heo1, hback] at hp
        dsimp only at hp
        rw [alloc.vec.Vec.set_val_eq] at hp
        rcases List.mem_or_eq_of_mem_set hp with hp_old | rfl
        · exact ho p hp_old hpnone
        · exact absurd hpnone hne
      · ok_inj ho1; rw [← ho1]; exact ho
    · simp at step
  · rintro ⟨o, j⟩ r ho step
    unfold certcheck_mach.path_check.src_projs_loop1_loop0_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as sp; peel_bind step as o1; peel_bind step as j1; simp at step
    · ok_inj step; subst step; exact ho

private theorem pairs_loop_preserves {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert}
    {ss : Nat} {ss_u : U32} (hss_eq : ss_u.val = ss)
    {px : certfmt.PathExt}
    {out out1 : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    {al al1 : alloc.vec.Vec (U32 × U32)}
    {at_ at1 : U32} {open_ open1 : Bool} {first first1 pi : Usize} {deferred : U32}
    {v4 v5 v6 i v7 v8}
    (h : certcheck_mach.path_check.src_projs_loop1_loop0 px out al at_ open_ first deferred ss_u pi =
      ok (v4, v5, v6, i, v7, v8, out1, al1, at1, open1, first1))
    (hpx : ∀ pr ∈ px.pairs.val, pr.1 ≠ NONE32)
    (hal0 : al.val = [])
    (hok : OutOk f pc px ss out.val)
    (hopen : open_ = true → at_ = NONE32 →
      OpenBefore f pc ss ∧ ∀ pr ∈ px.pairs.val, ss ≤ pr.2.val)
    (hpi : ∀ k < pi.val, ∀ pr, px.pairs.val[k]? = some pr → pr.2 ≠ ss_u) :
    v4 = px.pairs ∧
    al1.val = [] ∧
    OutOk f pc px ss out1.val ∧
    (open1 = true → at1 = NONE32 →
      OpenBefore f pc ss ∧ ∀ pr ∈ px.pairs.val, ss < pr.2.val) := by
  unfold certcheck_mach.path_check.src_projs_loop1_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => y.2.1.val = [] ∧ OutOk f pc px ss y.1.val ∧
      (y.2.2.2.1 = true → y.2.2.1 = NONE32 →
        open_ = true ∧ at_ = NONE32 ∧
        OpenBefore f pc ss ∧
        ∀ k < y.2.2.2.2.2.val, ∀ pr, px.pairs.val[k]? = some pr → pr.2 ≠ ss_u))
    (fun r => r.1 = px.pairs ∧
      r.2.2.2.2.2.2.2.1.val = [] ∧
      OutOk f pc px ss r.2.2.2.2.2.2.1.val ∧
      (r.2.2.2.2.2.2.2.2.2.1 = true → r.2.2.2.2.2.2.2.2.1 = NONE32 →
        OpenBefore f pc ss ∧ ∀ pr ∈ px.pairs.val, ss < pr.2.val))
    ?_ ?_ (out, al, at_, open_, first, pi) _
    ⟨hal0, hok, fun ho ha => ⟨ho, ha, (hopen ho ha).1, hpi⟩⟩ h
  · rintro ⟨o, a, at0, op, fi, j⟩ x' ⟨ha0, ho, hop⟩ step
    unfold certcheck_mach.path_check.src_projs_loop1_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as ⟨p1, p2⟩ with hp
      obtain ⟨hjlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
      have hne : p1 ≠ NONE32 := hpx (p1, p2) (by rw [hget]; exact List.getElem_mem hjlt)
      change (if p2 = ss_u then _ else _) = _ at step
      split at step
      · peel_bind step as o1 with ho1
        peel_bind step as j1
        ok_inj step; subst step
        exact ⟨rfl, patch_loop_preserves_outOk ho1 hne ho, fun _ ha => absurd ha hne⟩
      · rename_i hne2
        peel_bind step as j1 with hj1
        ok_inj step; subst step
        refine ⟨ha0, ho, fun hop' ha' => ?_⟩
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
  · rintro ⟨o, a, at0, op, fi, j⟩ r ⟨ha0, ho, hop⟩ step
    unfold certcheck_mach.path_check.src_projs_loop1_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as ⟨p1, p2⟩
      change (if p2 = ss_u then _ else _) = _ at step
      split at step
      · peel_bind step as o1; peel_bind step as j1; simp at step
      · peel_bind step as j1; simp at step
    · rename_i hge
      ok_inj step; subst step
      refine ⟨rfl, ha0, ho, fun hop' ha' => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hop hop' ha'
      refine ⟨h3, fun pr hpr => ?_⟩
      obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp hpr
      have hk : k < px.pairs.val.length := (List.getElem?_eq_some_iff.mp hget).1
      have hjge : px.pairs.val.length ≤ j.val := by simpa using hge
      have hne := h4 k (Nat.lt_of_lt_of_le hk hjge) pr hget
      have hle : ss ≤ pr.2.val := (hopen h1 h2).2 pr hpr
      have hnv : pr.2.val ≠ ss := fun e => hne (UScalar.eq_of_val_eq (by omega))
      omega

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
  peel_bind h as deferred with hdef_eq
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
  have hdef : deferred ≠ NONE32 := by
    intro heq
    have hs := UScalar.sub_equiv NONE32 1#u32
    rw [hdef_eq, heq] at hs; simp at hs
  refine ⟨n, ?_⟩
  rw [hf1_eq] at h
  have : OutOk f { g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe }
      px n.val out.val := by
    let pc' : opt_verify.cut.PathCert :=
      { g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe }
    unfold certcheck_mach.path_check.src_projs_loop1 at h
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y =>
        y.1 = f ∧
        y.2.1.pairs = px.pairs ∧
        (∀ pr ∈ y.2.1.pairs.val, pr.1 ≠ NONE32) ∧
        y.2.2.2.1.val = [] ∧
        OutOk f pc' px y.2.2.2.2.2.2.2.2.val y.2.2.1.val ∧
        (y.2.2.2.2.2.1 = true → y.2.2.2.2.1 = NONE32 →
          OpenBefore f pc' y.2.2.2.2.2.2.2.2.val ∧
          ∀ pr ∈ px.pairs.val, y.2.2.2.2.2.2.2.2.val ≤ pr.2.val) ∧
        y.2.2.2.2.2.2.2.2.val ≤ n.val)
      (fun r => OutOk f pc' px n.val r.val)
      ?_ ?_
      (f, px, alloc.vec.Vec.new _, alloc.vec.Vec.new _, NONE32, true, 0#usize, 0#usize, 0#u32) out
      ⟨rfl, rfl, hpx, rfl, (fun _ hp _ => by simp [alloc.vec.Vec.new] at hp),
        (fun _ _ => ⟨fun _ hlt _ => absurd hlt (Nat.not_lt_zero _), fun _ _ => Nat.zero_le _⟩),
        Nat.zero_le _⟩ h
    · rintro ⟨f0, px1, o, al, a, op, fi, cur_bi, ss⟩ x'
        ⟨hf0, hpxeq, hpx1, hal0, ho, hop, hle⟩ step
      dsimp only at hf0 hal0
      rw [hf0] at step
      unfold certcheck_mach.path_check.src_projs_loop1.body at step
      dsimp only at step
      split at step
      · rename_i hlt
        have hsslt : ss.val < n.val := by simpa using hlt
        obtain ⟨⟨v4, v5, v6, i, v7, v8, o1, al1, slot_at, op1, fi1⟩, hpl, step⟩ :=
          (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨hpx_eq, hal1, ho1, hop1⟩ := pairs_loop_preserves (ss := ss.val) rfl hpl hpx1 hal0
          (fun p hp hpnone => by
            obtain ⟨ss', hlt', hss', hnp, rest⟩ := ho p hp hpnone
            exact ⟨ss', hlt', hss', fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [← hpxeq]), rest⟩)
          (fun h1 h2 => ⟨(hop h1 h2).1, fun pr hpr => (hop h1 h2).2 pr (by dsimp only at hpxeq; rwa [← hpxeq])⟩)
          (fun k hk => absurd hk (Nat.not_lt_zero k))
        have ho1' : OutOk f pc' px ss.val o1.val := fun p hp hpnone => by
          obtain ⟨ss', hlt', hss', hnp, rest⟩ := ho1 p hp hpnone
          exact ⟨ss', hlt', hss', fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [hpxeq]), rest⟩
        have hop1' : op1 = true → slot_at = NONE32 →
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
            by rw [← hbr.2.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho1',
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
            · ok_inj hsm; exact hsm.1.symm
            · peel_bind hsm as _; peel_bind hsm as _; peel_bind hsm as _; peel_bind hsm as mp
              cases mp with | mk o3 ins1 =>
              peel_bind hsm as _; peel_bind hsm as bp
              cases bp with | mk v11 b3 =>
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm; exact hsm.1.symm
          · dsimp only; rw [← hbr.2.2.1]
            split at hsm
            · ok_inj hsm; rw [← hsm.2.2.1]; rfl
            · peel_bind hsm as _; peel_bind hsm as _; peel_bind hsm as _; peel_bind hsm as mp
              cases mp with | mk o3 ins1 =>
              peel_bind hsm as _; peel_bind hsm as bp with hbp
              cases bp with | mk v11 b3 =>
              replace hsm := Result.ok_injective hsm; simp only [Prod.mk.injEq] at hsm; rw [← hsm.2.2.1]
              split at hbp <;> (ok_inj hbp; first | rfl | (rw [← hbp.1]; exact hal1))
          · dsimp only; rw [← hbr.2.1]
            split at hsm
            · ok_inj hsm; rw [← hsm.2.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho1'
            · rename_i hnf
              have hleft : left = false := by cases left with | false => rfl | true => exact absurd rfl hnf
              subst hleft
              peel_bind hsm as slot_at1 with hslot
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
                · exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho1' p hp1 hpnone
                · have hpEq : p = certcheck_mach.path_check.SrcProj.mk slot_at1 i1 abi.TAG_PRIMARY_BOXED i3 dst i6 := by
                    simpa using hp2
                  subst hpEq
                  have hopen_t : op1 = true ∧ slot_at = NONE32 := by
                    split at hslot
                    · ok_inj hslot; exact ⟨by assumption, by rw [hslot]; exact hpnone⟩
                    · ok_inj hslot; rw [← hslot] at hpnone; exact absurd hpnone hdef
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
                  obtain ⟨hopenB, hnp⟩ := hop1' hopen_t.1 hopen_t.2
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
                · exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho1' p hp1 hpnone
                · have hpEq : p = certcheck_mach.path_check.SrcProj.mk slot_at1 i1 abi.TAG_PRIMARY_LIST 0#i64 dst (-1)#i64 := by
                    simpa using hp2
                  subst hpEq
                  have hopen_t : op1 = true ∧ slot_at = NONE32 := by
                    split at hslot
                    · ok_inj hslot; exact ⟨by assumption, by rw [hslot]; exact hpnone⟩
                    · ok_inj hslot; rw [← hslot] at hpnone; exact absurd hpnone hdef
                  have hi1eq : i1 = list := by
                    rcases alias_lookup_mem hi1 with rfl | hmem
                    · rfl
                    · rw [BeamcProofs.Ssa.deref_val, hal1] at hmem; cases hmem
                  obtain ⟨hopenB, hnp⟩ := hop1' hopen_t.1 hopen_t.2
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
                · exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho1' p hp1 hpnone
                · have hpEq : p = certcheck_mach.path_check.SrcProj.mk slot_at1 i1 abi.TAG_PRIMARY_LIST 0#i64 dst 7#i64 := by
                    simpa using hp2
                  subst hpEq
                  have hopen_t : op1 = true ∧ slot_at = NONE32 := by
                    split at hslot
                    · ok_inj hslot; exact ⟨by assumption, by rw [hslot]; exact hpnone⟩
                    · ok_inj hslot; rw [← hslot] at hpnone; exact absurd hpnone hdef
                  have hi1eq : i1 = list := by
                    rcases alias_lookup_mem hi1 with rfl | hmem
                    · rfl
                    · rw [BeamcProofs.Ssa.deref_val, hal1] at hmem; cases hmem
                  obtain ⟨hopenB, hnp⟩ := hop1' hopen_t.1 hopen_t.2
                  refine ⟨ss.val, by show ss.val < ss1.val; omega, ss.hBounds, hnp, hopenB,
                    b, k, sb, .ConsTail dst list, ?_, hsb', hins', hi1eq, rfl, rfl, rfl, rfl⟩
                  have hof : U32.ofNatCore ss.val ss.hBounds = ss := UScalar.eq_of_val_eq rfl
                  rw [hof]; exact hrow
              | _ =>
                dsimp only at hmatch; ok_inj hmatch
                rw [← hmatch.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho1'
          · intro hop2 ha1
            dsimp only at hop2 ha1
            rw [← hbr.2.2.2.1] at hop2
            split at hsm
            · ok_inj hsm; rw [← hsm.2.2.2] at hop2; cases hop2
            · rename_i hnf
              have hleft : left = false := by cases left with | false => rfl | true => exact absurd rfl hnf
              subst hleft
              peel_bind hsm as _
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
                cases ins with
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
    · rintro ⟨f0, px1, o, al, a, op, fi, cur_bi, ss⟩ r ⟨_, _, _, _, ho, _, hle⟩ step
      unfold certcheck_mach.path_check.src_projs_loop1.body at step
      dsimp only at step
      split at step
      · peel_bind step as ⟨_, _, _, _, _, _, _, _, _, _, _⟩
        peel_bind step as row
        peel_bind step as ⟨_, _, _, _, _⟩
        peel_bind step as ss1; simp at step
      · rename_i hge
        ok_inj step; subst step
        exact outOk_mono hle ho
  rw [← hpc_eq]; exact this

end BeamcProofs.CertCheck.SrcProjSound
