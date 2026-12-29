import BeamcProofs.CertCheck.SrcProj
import BeamcProofs.CertCheck.ApplySrcProjs

/-!
# Soundness specification for `certcheck_mach::path_check::src_projs`

Tracks the exact provenance of every `SrcProj` emitted by `src_projs(f, pc, px)` with
`p.at = BeamcCore.CertCheck.ssa_sym.sym.NONE`: assuming no barrier pair uses `NONE` as its target
step, every such entry comes from a `TupleGet`, `ConsHead`, or `ConsTail` instruction in the open
straight-line acyclic prefix from source row `0`, with `p.obj = alias_lookup al operand`, where `al`
contains only forward aliases from earlier first-visit unconditional `Jump` edges within that same
open prefix.
-/

namespace BeamcProofs.CertCheck.SrcProjSound

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcCore.Opt

private abbrev NONE32 : U32 := BeamcCore.CertCheck.ssa_sym.sym.NONE

private theorem i64_add_two {i i2 i3 : I64} (h : i = 2#i64) (hadd : i + i2 = ok i3) :
    i3.val = 2 + i2.val := by
  subst h
  have := IScalar.add_equiv 2#i64 i2
  rw [hadd] at this; simp at this; omega

private theorem u32_add_one {i i2 : U32} (h : i + 1#u32 = ok i2) : i2.val = i.val + 1 := by
  have hs := UScalar.add_equiv i 1#u32
  rw [h] at hs; simp at hs; omega

private theorem usize_add_one {i i2 : Usize} (h : i + 1#usize = ok i2) : i2.val = i.val + 1 := by
  have hs := UScalar.add_equiv i 1#usize
  rw [h] at hs; simp at hs; omega

/-- Every row `ss' < ss` is open: not a `left` row, not a non-`Jump` terminator, and not a
`row_closes_proj` instruction. -/
def OpenBefore (f : ssa.SsaFunction) (pc : opt_verify.cut.PathCert) (ss : Nat) : Prop :=
  ∀ ss' < ss, ∀ (hss : ss' < 2 ^ 32),
    (∀ b k left, certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore ss' hss) = ok (some (b, k, left)) →
      left = false ∧
      ∃ sb ins, f.blocks.val[b.val]? = some sb ∧ sb.instrs.val[k.val]? = some ins ∧
        certcheck_mach.path_check.row_closes_proj ins = ok false) ∧
    (certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore ss' hss) = ok none →
      ∃ (b : U32) (sb : ssa.SsaBlock),
        f.blocks.val[b.val]? = some sb ∧
        ∃ tgt args, sb.term = .Jump tgt args)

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

/-- Every `(param, src)` entry in `al` was produced by an earlier first-visit unconditional `Jump`
edge whose terminator is at some row `ss_e < ss` (immediately preceded by a row of block `b`) and
whose target is `pc.f_blocks[wi + 1]` for some `wi < cur_bi`. -/
def ForwardAliases (f : ssa.SsaFunction) (pc : opt_verify.cut.PathCert)
    (ss cur_bi : Nat) (al : List (U32 × U32)) : Prop :=
  ∀ {α : Type} (val : Nat → α),
    (∀ (wi ss_e q' : Nat) (hse : q' < ss_e ∧ ss_e < 2 ^ 32) (b t : U32) (bu k : Usize) (left : Bool)
      (sb sb1 : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId) (pi : Nat) (param arg : ssa.ValId),
      wi < cur_bi → ss_e < ss →
      certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore ss_e hse.2) = ok none →
      certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore q' (by exact Nat.lt_trans hse.1 hse.2)) =
        ok (some (bu, k, left)) →
      b.val = bu.val % 4294967296 →
      pc.f_blocks.val[wi + 1]? = some t →
      (∀ si ≤ wi, pc.f_blocks.val[si]? ≠ some t) →
      f.blocks.val[b.val]? = some sb → f.blocks.val[t.val]? = some sb1 →
      certcheck_mach.path_check.edge_args sb.term t = ok args →
      (∃ tgt, sb.term = .Jump tgt args) →
      sb1.params.val[pi]? = some param → args.val[pi]? = some arg →
      val param.val = val arg.val) →
    ∀ q ∈ al, val q.1.val = val q.2.val

theorem forwardAliases_nil {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert} {ss cur_bi : Nat} :
    ForwardAliases f pc ss cur_bi [] :=
  fun _ _ _ h => nomatch h

theorem forwardAliases_mono {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert}
    {ss ss1 cur_bi cur_bi1 : Nat} {al : List (U32 × U32)}
    (hs : ss ≤ ss1) (hb : cur_bi ≤ cur_bi1)
    (h : ForwardAliases f pc ss cur_bi al) :
    ForwardAliases f pc ss1 cur_bi1 al :=
  fun val hedge => h val fun wi ss_e q' hse b t bu k left sb sb1 args pi param arg hw hs' =>
    hedge wi ss_e q' hse b t bu k left sb sb1 args pi param arg
      (Nat.lt_of_lt_of_le hw hb) (Nat.lt_of_lt_of_le hs' hs)

/-- If `src_projs_loop1_loop1` returns `b ≠ NONE`, then some row `q' < ss` belongs to `b`. -/
theorem loop1_loop1_ne_none {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert}
    {ss b : U32}
    (h : certcheck_mach.path_check.src_projs_loop1_loop1 f pc.g_blocks pc.g_arms
      pc.f_blocks pc.f_arms pc.end ss NONE32 = ok b)
    (hne : b ≠ NONE32) :
    ∃ (q' : Nat) (_ : q' < ss.val) (bu k : Usize) (left : Bool),
      certcheck_mach.path_check.src_row_at f pc
        (U32.ofNatCore q' (by have := ss.hBounds; omega)) = ok (some (bu, k, left)) ∧
      b.val = bu.val % 4294967296 := by
  unfold certcheck_mach.path_check.src_projs_loop1_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => y.1.val ≤ ss.val ∧ (y.2 = NONE32 ∨
      ∃ (q' : Nat) (_ : q' < ss.val) (bu k : Usize) (left : Bool),
        certcheck_mach.path_check.src_row_at f pc
          (U32.ofNatCore q' (by have := ss.hBounds; omega)) = ok (some (bu, k, left)) ∧
        y.2.val = bu.val % 4294967296))
    (fun r => r ≠ NONE32 →
      ∃ (q' : Nat) (_ : q' < ss.val) (bu k : Usize) (left : Bool),
        certcheck_mach.path_check.src_row_at f pc
          (U32.ofNatCore q' (by have := ss.hBounds; omega)) = ok (some (bu, k, left)) ∧
        r.val = bu.val % 4294967296)
    ?_ ?_ (ss, NONE32) b ⟨Nat.le_refl _, .inl rfl⟩ h hne
  · rintro ⟨q, b0⟩ ⟨q', b'⟩ ⟨hle, inv⟩ step
    unfold certcheck_mach.path_check.src_projs_loop1_loop1.body at step; dsimp only at step
    split at step
    · rename_i hpos
      have hposv : 0 < q.val := by simpa using hpos
      split at step
      · rename_i hbn
        peel_bind step as q1 with hq1
        have hq1v : q1.val = q.val - 1 := by
          have hs := UScalar.sub_equiv q 1#u32
          rw [hq1] at hs; simp at hs; omega
        peel_bind step as o with ho
        cases o with
        | none =>
          dsimp only at step; ok_inj step; obtain ⟨rfl, rfl⟩ := step
          exact ⟨by simp, .inl hbn⟩
        | some t =>
          rcases t with ⟨bu, k, left⟩
          dsimp only at step
          peel_bind step as b1 with hb1
          ok_inj step; obtain ⟨rfl, rfl⟩ := step
          have hq1lt : q1.val < ss.val := by
            rw [hq1v]
            exact Nat.lt_of_lt_of_le (Nat.sub_lt hposv Nat.one_pos) hle
          have hq1_eq : q1 = U32.ofNatCore q1.val (Nat.lt_trans hq1lt ss.hBounds) :=
            UScalar.eq_of_val_eq rfl
          have hb1v : b1.val = bu.val % 4294967296 := by
            simpa [lift] using congrArg UScalar.val (Result.ok_injective hb1).symm
          exact ⟨Nat.le_of_lt hq1lt, .inr ⟨q1.val, hq1lt, bu, k, left, by rw [← hq1_eq]; exact ho, hb1v⟩⟩
      · simp at step
    · simp at step
  · rintro ⟨q, b0⟩ r ⟨_, inv⟩ step
    unfold certcheck_mach.path_check.src_projs_loop1_loop1.body at step; dsimp only at step
    split at step
    · split at step
      · peel_bind step as q1; peel_bind step as o
        cases o with
        | none => dsimp only at step; simp at step
        | some t => rcases t with ⟨bu, k, left⟩; dsimp only at step; peel_bind step as b1; simp at step
      · ok_inj step; subst step; intro hr
        rcases inv with hbn | hok
        · exact absurd hbn hr
        · exact hok
    · ok_inj step; subst step; intro hr
      rcases inv with hbn | hok
      · exact absurd hbn hr
      · exact hok

/-- If `src_projs_loop1_loop2` returns `false`, `t` does not appear in `v[0..=cur_bi]`. -/
theorem loop1_loop2_false {v : alloc.vec.Vec U32} {t : U32} {cur_bi : Usize}
    (h : certcheck_mach.path_check.src_projs_loop1_loop2 v cur_bi t false 0#usize = ok false) :
    ∀ si ≤ cur_bi.val, v.val[si]? ≠ some t := by
  unfold certcheck_mach.path_check.src_projs_loop1_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => y.1 = false → ∀ si < y.2.val, v.val[si]? ≠ some t)
    (fun r => r = false → ∀ si ≤ cur_bi.val, v.val[si]? ≠ some t)
    ?_ ?_ (false, 0#usize) false (fun _ si hsi => absurd hsi (Nat.not_lt_zero si)) h rfl
  · rintro ⟨seen, si⟩ x' inv step
    unfold certcheck_mach.path_check.src_projs_loop1_loop2.body at step; dsimp only at step
    split at step
    · rename_i hle
      split at step
      · simp at step
      · rename_i hns
        have hsf : seen = false := by cases seen with | false => rfl | true => exact absurd rfl hns
        subst hsf
        peel_bind step as i with hi
        obtain ⟨hilt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi
        peel_bind step as seen1 with hs1
        peel_bind step as si1 with hsi1
        ok_inj step; subst step
        intro h1 si' hlt
        dsimp only at h1 hlt
        have hne : i ≠ t := by
          split at hs1
          · ok_inj hs1; rw [← hs1] at h1; cases h1
          · assumption
        have hsi1v := usize_add_one hsi1
        by_cases hlt' : si' < si.val
        · exact inv rfl si' hlt'
        · have heq : si' = si.val := by omega
          subst heq
          rw [List.getElem?_eq_getElem hilt, ← hget]
          exact fun e => hne (Option.some.inj e)
    · simp at step
  · rintro ⟨seen, si⟩ r inv step
    unfold certcheck_mach.path_check.src_projs_loop1_loop2.body at step; dsimp only at step
    split at step
    · split at step
      · rename_i hst; ok_inj step; subst step; intro h; rw [hst] at h; cases h
      · peel_bind step as i; peel_bind step as seen1; peel_bind step as si1; simp at step
    · rename_i hgt
      ok_inj step; subst step; intro hrf si' hle
      have hgt' : cur_bi.val < si.val := by simpa using hgt
      exact inv hrf si' (Nat.lt_of_le_of_lt hle hgt')

/-- `src_projs_loop1_loop3` preserves `val`-agreement when `val param = val arg` for every
`(param, arg)` pair in `ps.zip args`. -/
theorem loop1_loop3_alias {α : Type} {val : Nat → α}
    {args ps : alloc.vec.Vec ssa.ValId} {al al1 : alloc.vec.Vec (U32 × U32)} {pi0 : Usize}
    (h : certcheck_mach.path_check.src_projs_loop1_loop3 al args ps pi0 = ok al1)
    (h0 : ∀ p ∈ al.val, val p.1.val = val p.2.val)
    (hpa : ∀ (pi : Nat) (param arg : ssa.ValId),
      ps.val[pi]? = some param → args.val[pi]? = some arg →
      val param.val = val arg.val) :
    ∀ p ∈ al1.val, val p.1.val = val p.2.val := by
  unfold certcheck_mach.path_check.src_projs_loop1_loop3 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => ∀ p ∈ y.1.val, val p.1.val = val p.2.val)
    (fun r => ∀ p ∈ r.val, val p.1.val = val p.2.val)
    ?_ ?_ (al, pi0) al1 h0 h
  · rintro ⟨a, pi⟩ x' inv step
    unfold certcheck_mach.path_check.src_projs_loop1_loop3.body at step; dsimp only at step
    split at step
    · split at step
      · peel_bind step as vi with hvi
        peel_bind step as src with hsrc
        peel_bind step as vi1 with hvi1
        peel_bind step as a1 with ha1
        peel_bind step as pi1 with hpi1
        ok_inj step; subst step
        obtain ⟨hilt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        obtain ⟨hilt1, hget1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi1
        have hsrc_eq : val vi.val = val src.val := by
          rcases alias_lookup_mem hsrc with rfl | hmem
          · rfl
          · exact inv (vi, src) (by rw [BeamcProofs.Ssa.deref_val] at hmem; exact hmem)
        have hpair : val vi1.val = val vi.val :=
          hpa pi.val vi1 vi (by rw [hget1]; exact List.getElem?_eq_getElem hilt1)
            (by rw [hget]; exact List.getElem?_eq_getElem hilt)
        have ha1eq := BeamcProofs.Ssa.push_ok _ _ _ ha1
        intro p hp
        rw [ha1eq] at hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact inv p hp1
        · have hpEq : p = (vi1, src) := by simpa using hp2
          subst hpEq
          exact hpair.trans hsrc_eq
      · simp at step
    · simp at step
  · rintro ⟨a, pi⟩ r inv step
    unfold certcheck_mach.path_check.src_projs_loop1_loop3.body at step; dsimp only at step
    split at step
    · split at step
      · peel_bind step as _; peel_bind step as _; peel_bind step as _; peel_bind step as _
        peel_bind step as _; simp at step
      · ok_inj step; subst step; exact inv
    · ok_inj step; subst step; exact inv

/-- Provenance of entries in `out`: either `p.at ≠ NONE` (belongs to some barrier step or is
deferred), or `p.at = NONE` and comes from an open row `ss' < ss` with no pair at or before `ss'`,
with `p.obj = alias_lookup al operand` for a strictly forward open-prefix alias list `al`. -/
def OutOk (f : ssa.SsaFunction) (pc : opt_verify.cut.PathCert) (px : certfmt.PathExt)
    (ss : Nat) (out : List certcheck_mach.path_check.SrcProj) : Prop :=
  ∀ p ∈ out, p.at = NONE32 →
    ∃ ss' < ss, ∃ (hss : ss' < 2 ^ 32) (cur_bi : Nat) (al : List (U32 × U32)),
      (∀ pr ∈ px.pairs.val, ss' < pr.2.val) ∧
      OpenBefore f pc ss' ∧
      ForwardAliases f pc ss' cur_bi al ∧
      ∃ (b k : Usize) (sb : ssa.SsaBlock) (ins : ssa.SsaInstr),
        certcheck_mach.path_check.src_row_at f pc (U32.ofNatCore ss' hss) = ok (some (b, k, false)) ∧
        f.blocks.val[b.val]? = some sb ∧
        sb.instrs.val[k.val]? = some ins ∧
        match ins with
        | .TupleGet dst tuple idx =>
          (p.obj = tuple ∨ (tuple, p.obj) ∈ al) ∧
          p.tag = abi.TAG_PRIMARY_BOXED ∧
          p.size.val = 2 + idx.val ∧
          p.dst = dst ∧
          p.off.val = 8 * idx.val + 6
        | .ConsHead dst list =>
          (p.obj = list ∨ (list, p.obj) ∈ al) ∧
          p.tag = abi.TAG_PRIMARY_LIST ∧
          p.size = 0#i64 ∧
          p.dst = dst ∧
          p.off = (-1)#i64
        | .ConsTail dst list =>
          (p.obj = list ∨ (list, p.obj) ∈ al) ∧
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
    {ss cur_bi : Nat} {ss_u : U32} (hss_eq : ss_u.val = ss)
    {px : certfmt.PathExt}
    {out out1 : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    {al al1 : alloc.vec.Vec (U32 × U32)}
    {at_ at1 : U32} {open_ open1 : Bool} {first first1 pi : Usize} {deferred : U32}
    {v4 v5 v6 i v7 v8}
    (h : certcheck_mach.path_check.src_projs_loop1_loop0 px out al at_ open_ first deferred ss_u pi =
      ok (v4, v5, v6, i, v7, v8, out1, al1, at1, open1, first1))
    (hpx : ∀ pr ∈ px.pairs.val, pr.1 ≠ NONE32)
    (hok : OutOk f pc px ss out.val)
    (hopen : open_ = true → at_ = NONE32 →
      OpenBefore f pc ss ∧ ForwardAliases f pc ss cur_bi al.val ∧
      ∀ pr ∈ px.pairs.val, ss ≤ pr.2.val)
    (hpi : ∀ k < pi.val, ∀ pr, px.pairs.val[k]? = some pr → pr.2 ≠ ss_u) :
    v4 = px.pairs ∧
    OutOk f pc px ss out1.val ∧
    (open1 = true → at1 = NONE32 →
      OpenBefore f pc ss ∧ ForwardAliases f pc ss cur_bi al1.val ∧
      ∀ pr ∈ px.pairs.val, ss < pr.2.val) := by
  unfold certcheck_mach.path_check.src_projs_loop1_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => OutOk f pc px ss y.1.val ∧
      (y.2.2.2.1 = true → y.2.2.1 = NONE32 →
        open_ = true ∧ at_ = NONE32 ∧ y.2.1 = al ∧
        OpenBefore f pc ss ∧ ForwardAliases f pc ss cur_bi y.2.1.val ∧
        ∀ k < y.2.2.2.2.2.val, ∀ pr, px.pairs.val[k]? = some pr → pr.2 ≠ ss_u))
    (fun r => r.1 = px.pairs ∧
      OutOk f pc px ss r.2.2.2.2.2.2.1.val ∧
      (r.2.2.2.2.2.2.2.2.2.1 = true → r.2.2.2.2.2.2.2.2.1 = NONE32 →
        OpenBefore f pc ss ∧ ForwardAliases f pc ss cur_bi r.2.2.2.2.2.2.2.1.val ∧
        ∀ pr ∈ px.pairs.val, ss < pr.2.val))
    ?_ ?_ (out, al, at_, open_, first, pi) _
    ⟨hok, fun ho ha => ⟨ho, ha, rfl, (hopen ho ha).1, (hopen ho ha).2.1, hpi⟩⟩ h
  · rintro ⟨o, a, at0, op, fi, j⟩ x' ⟨ho, hop⟩ step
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
        exact ⟨patch_loop_preserves_outOk ho1 hne ho, fun _ ha => absurd ha hne⟩
      · rename_i hne2
        peel_bind step as j1 with hj1
        ok_inj step; subst step
        refine ⟨ho, fun hop' ha' => ?_⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hop hop' ha'
        refine ⟨h1, h2, h3, h4, h5, fun k hk pr hpr => ?_⟩
        have hj1v := usize_add_one hj1
        by_cases hkj : k < j.val
        · exact h6 k hkj pr hpr
        · have heq : k = j.val := by dsimp only at hk; omega
          subst heq
          rw [List.getElem?_eq_getElem hjlt, ← hget] at hpr
          cases hpr; exact hne2
    · simp at step
  · rintro ⟨o, a, at0, op, fi, j⟩ r ⟨ho, hop⟩ step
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
      refine ⟨rfl, ho, fun hop' ha' => ?_⟩
      obtain ⟨h1, h2, _, h4, h5, h6⟩ := hop hop' ha'
      refine ⟨h4, h5, fun pr hpr => ?_⟩
      obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp hpr
      have hk : k < px.pairs.val.length := (List.getElem?_eq_some_iff.mp hget).1
      have hjge : px.pairs.val.length ≤ j.val := by simpa using hge
      have hne := h6 k (Nat.lt_of_lt_of_le hk hjge) pr hget
      have hle : ss ≤ pr.2.val := (hopen h1 h2).2.2 pr hpr
      have hnv : pr.2.val ≠ ss := fun e => hne (UScalar.eq_of_val_eq (by omega))
      omega

set_option maxHeartbeats 800000 in
/-- Soundness of `src_projs`: assuming no barrier pair uses `NONE`, every entry emitted with
`p.at = NONE` comes from an open `TupleGet`, `ConsHead`, or `ConsTail` in the forward open prefix
with strictly forward aliases. -/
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
        OutOk f pc' px y.2.2.2.2.2.2.2.2.val y.2.2.1.val ∧
        (y.2.2.2.2.2.1 = true → y.2.2.2.2.1 = NONE32 →
          OpenBefore f pc' y.2.2.2.2.2.2.2.2.val ∧
          ForwardAliases f pc' y.2.2.2.2.2.2.2.2.val y.2.2.2.2.2.2.2.1.val y.2.2.2.1.val ∧
          ∀ pr ∈ px.pairs.val, y.2.2.2.2.2.2.2.2.val ≤ pr.2.val) ∧
        y.2.2.2.2.2.2.2.2.val ≤ n.val)
      (fun r => OutOk f pc' px n.val r.val)
      ?_ ?_
      (f, px, alloc.vec.Vec.new _, alloc.vec.Vec.new _, NONE32, true, 0#usize, 0#usize, 0#u32) out
      ⟨rfl, rfl, hpx, (fun _ hp _ => by simp [alloc.vec.Vec.new] at hp),
        (fun _ _ => ⟨fun _ hlt _ => absurd hlt (Nat.not_lt_zero _),
          forwardAliases_nil, fun _ _ => Nat.zero_le _⟩),
        Nat.zero_le _⟩ h
    · rintro ⟨f0, px1, o, al, a, op, fi, cur_bi, ss⟩ x'
        ⟨hf0, hpxeq, hpx1, ho, hop, hle⟩ step
      dsimp only at hf0
      rw [hf0] at step
      unfold certcheck_mach.path_check.src_projs_loop1.body at step
      dsimp only at step
      split at step
      · rename_i hlt
        have hsslt : ss.val < n.val := by simpa using hlt
        obtain ⟨⟨v4, v5, v6, i, v7, v8, o1, al1, a1, op1, fi1⟩, hpl, step⟩ :=
          (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨hpx_eq, ho1, hop1⟩ := pairs_loop_preserves (ss := ss.val) (cur_bi := cur_bi.val) rfl hpl hpx1
          (fun p hp hpnone => by
            obtain ⟨ss', hlt', hss', cb', al', hnp, rest⟩ := ho p hp hpnone
            exact ⟨ss', hlt', hss', cb', al',
              fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [← hpxeq]), rest⟩)
          (fun h1 h2 => ⟨(hop h1 h2).1, (hop h1 h2).2.1,
            fun pr hpr => (hop h1 h2).2.2 pr (by dsimp only at hpxeq; rwa [← hpxeq])⟩)
          (fun k hk => absurd hk (Nat.not_lt_zero k))
        have ho1' : OutOk f pc' px ss.val o1.val := fun p hp hpnone => by
          obtain ⟨ss', hlt', hss', cb', al', hnp, rest⟩ := ho1 p hp hpnone
          exact ⟨ss', hlt', hss', cb', al',
            fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [hpxeq]), rest⟩
        have hop1' : op1 = true → a1 = NONE32 →
            OpenBefore f pc' ss.val ∧ ForwardAliases f pc' ss.val cur_bi.val al1.val ∧
            ∀ pr ∈ px.pairs.val, ss.val < pr.2.val := fun h1 h2 =>
          ⟨(hop1 h1 h2).1, (hop1 h1 h2).2.1,
            fun pr hpr => (hop1 h1 h2).2.2 pr (by dsimp only at hpxeq; rwa [hpxeq])⟩
        peel_bind step as row with hrow
        match row with
        | none =>
          dsimp only at step
          peel_bind step as b with hb
          split at step
          · rename_i hop1t
            split at step
            · peel_bind step as cb1; peel_bind step as ss1 with hss1
              ok_inj step; subst step
              have hss1v := u32_add_one hss1
              exact ⟨rfl, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1,
                outOk_mono (by show ss.val ≤ ss1.val; omega) ho1', (fun h => by cases h), by dsimp only; omega⟩
            · rename_i hbn
              peel_bind step as i1 with hi1
              peel_bind step as sb with hsb
              peel_bind step as b1 with hb1
              split at step
              · rename_i hb1t
                peel_bind step as i2 with hi2
                have hi2v := usize_add_one hi2
                split at step
                · rename_i hlt2
                  peel_bind step as t with ht
                  obtain ⟨hi2lt, htget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht
                  peel_bind step as seen with hseen
                  split at step
                  · peel_bind step as cb1; peel_bind step as ss1 with hss1
                    ok_inj step; subst step
                    have hss1v := u32_add_one hss1
                    exact ⟨rfl, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1,
                      outOk_mono (by show ss.val ≤ ss1.val; omega) ho1', (fun h => by cases h), by dsimp only; omega⟩
                  · rename_i hns
                    have hsf : seen = false := by cases seen with | false => rfl | true => exact absurd rfl hns
                    subst hsf
                    peel_bind step as i4 with hi4
                    split at step
                    · peel_bind step as cb1; peel_bind step as ss1 with hss1
                      ok_inj step; subst step
                      have hss1v := u32_add_one hss1
                      exact ⟨rfl, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1,
                        outOk_mono (by show ss.val ≤ ss1.val; omega) ho1', (fun h => by cases h), by dsimp only; omega⟩
                    · peel_bind step as i6 with hi6
                      peel_bind step as sb1 with hsb1
                      peel_bind step as args with hargs
                      peel_bind step as i7 with hi7
                      peel_bind step as sb2 with hsb2
                      peel_bind step as al2 with hal2
                      peel_bind step as cb1 with hcb1
                      peel_bind step as ss1 with hss1
                      ok_inj step; subst step
                      have hss1v := u32_add_one hss1
                      have hcb1v := usize_add_one hcb1
                      have hi1v : i1.val = b.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hi1).symm
                      have hi6v : i6.val = b.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hi6).symm
                      have hi7v : i7.val = t.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hi7).symm
                      obtain ⟨hblt, hsbget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
                      obtain ⟨hblt1, hsb1get⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb1
                      obtain ⟨htlt, hsb2get⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb2
                      have hsb' : f.blocks.val[b.val]? = some sb := by rw [← hi1v, hsbget]; exact List.getElem?_eq_getElem hblt
                      have hsb1' : f.blocks.val[b.val]? = some sb1 := by rw [← hi6v, hsb1get]; exact List.getElem?_eq_getElem hblt1
                      have hsb_eq : sb1 = sb := Option.some.inj (hsb1'.symm.trans hsb')
                      have hsb2' : f.blocks.val[t.val]? = some sb2 := by rw [← hi7v, hsb2get]; exact List.getElem?_eq_getElem htlt
                      have hjump : ∃ tgt ag, sb.term = .Jump tgt ag := by
                        cases htm : sb.term with
                        | Jump tgt ag => exact ⟨tgt, ag, rfl⟩
                        | _ => simp [htm] at hb1; rw [hb1] at hb1t; cases hb1t
                      rw [hsb_eq] at hargs
                      refine ⟨rfl, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1,
                        outOk_mono (by show ss.val ≤ ss1.val; omega) ho1', ?_, by dsimp only; omega⟩
                      intro _ ha1
                      obtain ⟨hopenB, hfa, hnp⟩ := hop1' hop1t ha1
                      have hopen1 : OpenBefore f pc' ss1.val := fun ss' hlt' hss' => by
                        by_cases heq : ss' = ss.val
                        · subst heq
                          have hof : U32.ofNatCore ss.val hss' = ss := UScalar.eq_of_val_eq rfl
                          rw [hof, hrow]
                          exact ⟨(fun _ _ _ hh => nomatch Result.ok_injective hh), fun _ => ⟨b, sb, hsb', hjump⟩⟩
                        · exact hopenB ss' (by omega) hss'
                      have hfa1 : ForwardAliases f pc' ss1.val cb1.val al2.val := by
                        intro α val hedge
                        have hnot_seen := loop1_loop2_false hseen
                        have hprev : ∀ q ∈ al1.val, val q.1.val = val q.2.val :=
                          hfa val fun wi ss_e q' hse b0 t0 bu k left s0 s1 ag pi param arg hw hs' =>
                            hedge wi ss_e q' hse b0 t0 bu k left s0 s1 ag pi param arg
                              (by omega) (by omega)
                        refine loop1_loop3_alias hal2 hprev fun pi param arg hp ha => ?_
                        obtain ⟨q', hq'lt, bu, k, left, hprev_row, hbu_eq⟩ := loop1_loop1_ne_none (pc := pc') hb hbn
                        have hof : U32.ofNatCore ss.val ss.hBounds = ss := UScalar.eq_of_val_eq rfl
                        have ht_get : pc'.f_blocks.val[cur_bi.val + 1]? = some t := by
                          rw [← hi2v, htget]; exact List.getElem?_eq_getElem hi2lt
                        have hj_args : ∃ tgt, sb.term = .Jump tgt args := by
                          obtain ⟨tgt, ag, hjm⟩ := hjump
                          simp only [certcheck_mach.path_check.edge_args, hjm] at hargs
                          split at hargs
                          · ok_inj hargs; subst hargs; exact ⟨tgt, rfl⟩
                          · simp at hargs
                        exact hedge cur_bi.val ss.val q' ⟨hq'lt, ss.hBounds⟩ b t bu k left sb sb2 args pi param arg
                          (by omega) (by omega) (by rw [hof]; exact hrow) hprev_row hbu_eq
                          ht_get hnot_seen hsb' hsb2' hargs hj_args hp ha
                      exact ⟨hopen1, hfa1, fun pr hpr => by have := hnp pr hpr; omega⟩
                · peel_bind step as ss1 with hss1
                  ok_inj step; subst step
                  have hss1v := u32_add_one hss1
                  refine ⟨rfl, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1,
                    outOk_mono (by show ss.val ≤ ss1.val; omega) ho1', ?_, by dsimp only; omega⟩
                  intro _ ha1
                  obtain ⟨hopenB, hfa, hnp⟩ := hop1' hop1t ha1
                  have hopen1 : OpenBefore f pc' ss1.val := fun ss' hlt' hss' => by
                    by_cases heq : ss' = ss.val
                    · subst heq
                      have hof : U32.ofNatCore ss.val hss' = ss := UScalar.eq_of_val_eq rfl
                      rw [hof, hrow]
                      have hi1v : i1.val = b.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hi1).symm
                      obtain ⟨hblt, hsbget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
                      have hsb' : f.blocks.val[b.val]? = some sb := by rw [← hi1v, hsbget]; exact List.getElem?_eq_getElem hblt
                      have hjump : ∃ tgt ag, sb.term = .Jump tgt ag := by
                        cases htm : sb.term with
                        | Jump tgt ag => exact ⟨tgt, ag, rfl⟩
                        | _ => simp [htm] at hb1; rw [hb1] at hb1t; cases hb1t
                      exact ⟨(fun _ _ _ hh => nomatch Result.ok_injective hh), fun _ => ⟨b, sb, hsb', hjump⟩⟩
                    · exact hopenB ss' (by omega) hss'
                  have hi2v' : i2.val = cur_bi.val + 1 := hi2v
                  exact ⟨hopen1, forwardAliases_mono (by show ss.val ≤ ss1.val; omega)
                    (by show cur_bi.val ≤ i2.val; omega) hfa,
                    fun pr hpr => by have := hnp pr hpr; show ss1.val ≤ pr.2.val; omega⟩
              · peel_bind step as cb1; peel_bind step as ss1 with hss1
                ok_inj step; subst step
                have hss1v := u32_add_one hss1
                exact ⟨rfl, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1,
                  outOk_mono (by show ss.val ≤ ss1.val; omega) ho1', (fun h => by cases h), by dsimp only; omega⟩
          · peel_bind step as cb1; peel_bind step as ss1 with hss1
            ok_inj step; subst step
            have hss1v := u32_add_one hss1
            exact ⟨rfl, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1,
              outOk_mono (by show ss.val ≤ ss1.val; omega) ho1', (fun h => by cases h), by dsimp only; omega⟩
        | some ⟨b, k, left⟩ =>
          dsimp only at step
          peel_bind step as ⟨f2, o2, al2, op2⟩ with hbr
          peel_bind step as ss1 with hss1
          ok_inj step; subst step
          have hss1v := u32_add_one hss1
          refine ⟨?_, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1, ?_, ?_, by dsimp only; omega⟩
          · split at hbr
            · ok_inj hbr; exact hbr.1.symm
            · peel_bind hbr as _; peel_bind hbr as _; peel_bind hbr as _; peel_bind hbr as mp
              cases mp with | mk o3 ins1 =>
              peel_bind hbr as _; peel_bind hbr as bp
              cases bp with | mk v9 b2 =>
              ok_inj hbr; exact hbr.1.symm
          · dsimp only
            split at hbr
            · ok_inj hbr; rw [← hbr.2.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) ho1'
            · rename_i hnf
              have hleft : left = false := by cases left with | false => rfl | true => exact absurd rfl hnf
              subst hleft
              peel_bind hbr as slot_at with hslot
              peel_bind hbr as sb with hsb
              peel_bind hbr as ins with hins
              peel_bind hbr as mp with hmatch
              cases mp with | mk o3 ins1 =>
              peel_bind hbr as b1
              peel_bind hbr as bp
              cases bp with | mk v9 b2 =>
              ok_inj hbr; rw [← hbr.2.1]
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
                · exact outOk_mono (by omega) ho1' p hp1 hpnone
                · have hpEq : p = certcheck_mach.path_check.SrcProj.mk slot_at i1 abi.TAG_PRIMARY_BOXED i3 dst i6 := by simpa using hp2
                  subst hpEq
                  have hopen_t : op1 = true ∧ a1 = NONE32 := by
                    split at hslot
                    · ok_inj hslot; exact ⟨by assumption, by rw [hslot]; exact hpnone⟩
                    · ok_inj hslot; rw [← hslot] at hpnone; exact absurd hpnone hdef
                  have hi2v : i2.val = idx.val := by
                    have hcast : UScalar.hcast .I64 idx = i2 := Result.ok_injective hi2
                    rw [← hcast, UScalar.hcast_val_eq]
                    have hb := idx.hBounds
                    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
                  have hi3v : i3.val = 2 + idx.val := by
                    have := IScalar.add_equiv 2#i64 i2; rw [hi3] at this; simp at this; omega
                  have hi4v : i4.val = idx.val := by
                    have hcast : UScalar.hcast .I64 idx = i4 := Result.ok_injective hi4
                    rw [← hcast, UScalar.hcast_val_eq]
                    have hb := idx.hBounds
                    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
                  have hi5v : i5.val = 8 * idx.val := by
                    have := IScalar.mul_equiv 8#i64 i4
                    change (8#i64.mul i4) = ok i5 at hi5; simp [hi5] at this; omega
                  have hi6v : i6.val = 8 * idx.val + 6 := by
                    have := IScalar.add_equiv i5 6#i64; rw [hi6] at this; simp at this; omega
                  have halm := alias_lookup_mem hi1
                  rw [BeamcProofs.Ssa.deref_val] at halm
                  obtain ⟨hopenB, hfa, hnp⟩ := hop1' hopen_t.1 hopen_t.2
                  refine ⟨ss.val, by omega, ss.hBounds, cur_bi.val, al1.val,
                    fun pr hpr => hnp pr hpr, hopenB, hfa,
                    b, k, sb, .TupleGet dst tuple idx, ?_, hsb', hins', halm, rfl, hi3v, rfl, hi6v⟩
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
                · exact outOk_mono (by omega) ho1' p hp1 hpnone
                · have hpEq : p = certcheck_mach.path_check.SrcProj.mk slot_at i1 abi.TAG_PRIMARY_LIST 0#i64 dst (-1)#i64 := by simpa using hp2
                  subst hpEq
                  have hopen_t : op1 = true ∧ a1 = NONE32 := by
                    split at hslot
                    · ok_inj hslot; exact ⟨by assumption, by rw [hslot]; exact hpnone⟩
                    · ok_inj hslot; rw [← hslot] at hpnone; exact absurd hpnone hdef
                  have halm := alias_lookup_mem hi1
                  rw [BeamcProofs.Ssa.deref_val] at halm
                  obtain ⟨hopenB, hfa, hnp⟩ := hop1' hopen_t.1 hopen_t.2
                  refine ⟨ss.val, by omega, ss.hBounds, cur_bi.val, al1.val,
                    fun pr hpr => hnp pr hpr, hopenB, hfa,
                    b, k, sb, .ConsHead dst list, ?_, hsb', hins', halm, rfl, rfl, rfl, rfl⟩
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
                · exact outOk_mono (by omega) ho1' p hp1 hpnone
                · have hpEq : p = certcheck_mach.path_check.SrcProj.mk slot_at i1 abi.TAG_PRIMARY_LIST 0#i64 dst 7#i64 := by simpa using hp2
                  subst hpEq
                  have hopen_t : op1 = true ∧ a1 = NONE32 := by
                    split at hslot
                    · ok_inj hslot; exact ⟨by assumption, by rw [hslot]; exact hpnone⟩
                    · ok_inj hslot; rw [← hslot] at hpnone; exact absurd hpnone hdef
                  have halm := alias_lookup_mem hi1
                  rw [BeamcProofs.Ssa.deref_val] at halm
                  obtain ⟨hopenB, hfa, hnp⟩ := hop1' hopen_t.1 hopen_t.2
                  refine ⟨ss.val, by omega, ss.hBounds, cur_bi.val, al1.val,
                    fun pr hpr => hnp pr hpr, hopenB, hfa,
                    b, k, sb, .ConsTail dst list, ?_, hsb', hins', halm, rfl, rfl, rfl, rfl⟩
                  have hof : U32.ofNatCore ss.val ss.hBounds = ss := UScalar.eq_of_val_eq rfl
                  rw [hof]; exact hrow
              | _ =>
                dsimp only at hmatch; ok_inj hmatch
                rw [← hmatch.1]; exact outOk_mono (by omega) ho1'
          · intro hop2 ha1
            dsimp only at hop2 ha1
            split at hbr
            · ok_inj hbr; rw [← hbr.2.2.2] at hop2; cases hop2
            · rename_i hnf
              have hleft : left = false := by cases left with | false => rfl | true => exact absurd rfl hnf
              subst hleft
              peel_bind hbr as _
              peel_bind hbr as sb with hsb
              peel_bind hbr as ins with hins
              peel_bind hbr as mp with hmatch
              cases mp with | mk o3 ins1 =>
              peel_bind hbr as b1 with hb1
              peel_bind hbr as bp with hb2
              cases bp with | mk v9 b2 =>
              ok_inj hbr
              have hop2e : op2 = b2 := hbr.2.2.2.symm
              have hkept : b1 = false ∧ v9 = al1 ∧ op1 = true := by
                split at hb2
                · ok_inj hb2; rw [hop2e, ← hb2.2] at hop2; cases hop2
                · ok_inj hb2
                  have hb1f : b1 = false := by cases b1 with | false => rfl | true => contradiction
                  exact ⟨hb1f, hb2.1.symm, by rw [hop2e, ← hb2.2] at hop2; exact hop2⟩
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
              obtain ⟨hopenB, hfa, hnp⟩ := hop1' hkept.2.2 ha1
              have hopen1 : OpenBefore f pc' ss1.val := fun ss' hlt' hss' => by
                by_cases heq : ss' = ss.val
                · subst heq
                  have hof : U32.ofNatCore ss.val hss' = ss := UScalar.eq_of_val_eq rfl
                  rw [hof, hrow]
                  obtain ⟨hblt, hsbget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
                  obtain ⟨hklt, hinsget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
                  refine ⟨fun b' k' left' hh => ?_, fun hh => nomatch Result.ok_injective hh⟩
                  have e := Option.some.inj (Result.ok_injective hh)
                  simp only [Prod.mk.injEq] at e
                  obtain ⟨rfl, rfl, rfl⟩ := e
                  exact ⟨rfl, sb, ins, by rw [hsbget]; exact List.getElem?_eq_getElem hblt,
                    by rw [hinsget]; exact List.getElem?_eq_getElem hklt, by rw [← hins1_eq, hb1, hkept.1]⟩
                · exact hopenB ss' (by omega) hss'
              refine ⟨hopen1, ?_, fun pr hpr => by have := hnp pr hpr; omega⟩
              rw [← hbr.2.2.1, hkept.2.1]
              exact forwardAliases_mono (by omega) (Nat.le_refl _) hfa
      · simp at step
    · rintro ⟨f0, px1, o, al, a, op, fi, cur_bi, ss⟩ r ⟨_, _, _, ho, _, hle⟩ step
      unfold certcheck_mach.path_check.src_projs_loop1.body at step
      dsimp only at step
      split at step
      · peel_bind step as _; peel_bind step as x2
        cases x2 with
        | none =>
          dsimp only at step; peel_bind step as _
          split at step
          · split at step
            · peel_bind step as _; peel_bind step as _; simp at step
            · peel_bind step as _; peel_bind step as _; peel_bind step as _
              split at step
              · peel_bind step as _
                split at step
                · peel_bind step as _; peel_bind step as _
                  split at step
                  · peel_bind step as _; peel_bind step as _; simp at step
                  · peel_bind step as _
                    split at step
                    · peel_bind step as _; peel_bind step as _; simp at step
                    · peel_bind step as _; peel_bind step as _; peel_bind step as _
                      peel_bind step as _; peel_bind step as _; peel_bind step as _
                      peel_bind step as _; peel_bind step as _; simp at step
                · peel_bind step as _; simp at step
              · peel_bind step as _; peel_bind step as _; simp at step
          · peel_bind step as _; peel_bind step as _; simp at step
        | some t =>
          rcases t with ⟨b, k, left⟩; dsimp only at step
          peel_bind step as _; peel_bind step as _; simp at step
      · ok_inj step; subst step; exact outOk_mono hle ho
  rwa [hpc_eq] at this

end BeamcProofs.CertCheck.SrcProjSound
