import BeamcProofs.CertCheck.SrcProj
import BeamcProofs.CertCheck.ApplySrcProjs

/-!
# Soundness specification for `certcheck_mach::path_check::src_projs`

Tracks the exact provenance of every `SrcProj` emitted by `src_projs(f, pc, px)` with
`p.at = BeamcCore.CertCheck.ssa_sym.sym.NONE`: assuming no barrier pair uses `NONE` as its target step, every such
entry comes from a `TupleGet`, `ConsHead`, or `ConsTail` instruction in the open straight-line
prefix from source row `0`, with `p.obj = alias_lookup al operand`, exact `(tag, size, off)`
constants, and no `left` row, non-`Jump` terminator, or `row_closes_proj` instruction before it.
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
  · ok_inj h; cases h
  · cases ins <;> simp at h ⊢

/-- Provenance of entries in `out`: either `p.at ≠ NONE` (belongs to some barrier step or is
deferred), or `p.at = NONE` and comes from an open row `ss' < ss` with no pair at or before `ss'`. -/
def OutOk (f : ssa.SsaFunction) (pc : opt_verify.cut.PathCert) (px : certfmt.PathExt)
    (al : Slice (U32 × U32)) (ss : Nat) (out : List certcheck_mach.path_check.SrcProj) : Prop :=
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
          certcheck_mach.path_check.alias_lookup al tuple = ok p.obj ∧
          p.tag = abi.TAG_PRIMARY_BOXED ∧
          p.size.val = 2 + idx.val ∧
          p.dst = dst ∧
          p.off.val = 8 * idx.val + 6
        | .ConsHead dst list =>
          certcheck_mach.path_check.alias_lookup al list = ok p.obj ∧
          p.tag = abi.TAG_PRIMARY_LIST ∧
          p.size = 0#i64 ∧
          p.dst = dst ∧
          p.off = (-1)#i64
        | .ConsTail dst list =>
          certcheck_mach.path_check.alias_lookup al list = ok p.obj ∧
          p.tag = abi.TAG_PRIMARY_LIST ∧
          p.size = 0#i64 ∧
          p.dst = dst ∧
          p.off = 7#i64
        | _ => False

theorem outOk_mono {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert} {px : certfmt.PathExt}
    {al : Slice (U32 × U32)} {ss ss1 : Nat} {out : List certcheck_mach.path_check.SrcProj}
    (hle : ss ≤ ss1) (h : OutOk f pc px al ss out) :
    OutOk f pc px al ss1 out := by
  intro p hp hnone
  obtain ⟨ss', hlt, rest⟩ := h p hp hnone
  exact ⟨ss', Nat.lt_of_lt_of_le hlt hle, rest⟩

theorem patch_loop_preserves_outOk {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert}
    {px : certfmt.PathExt} {al : Slice (U32 × U32)} {ss : Nat}
    {out out1 : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    {at_ deferred : U32} {xi : Usize}
    (h : certcheck_mach.path_check.src_projs_loop2_loop0_loop0 out at_ deferred xi = ok out1)
    (hne : at_ ≠ NONE32)
    (hok : OutOk f pc px al ss out.val) :
    OutOk f pc px al ss out1.val := by
  unfold certcheck_mach.path_check.src_projs_loop2_loop0_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => OutOk f pc px al ss y.1.val)
    (fun r => OutOk f pc px al ss r.val)
    ?_ ?_ _ _ hok h
  · rintro ⟨o, j⟩ x' ho step
    unfold certcheck_mach.path_check.src_projs_loop2_loop0_loop0.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      peel_bind step as sp with hsp
      peel_bind step as o1 with ho1
      peel_bind step as j1 with hj1
      ok_inj step; subst step
      split at ho1
      · obtain ⟨⟨sp1, back⟩, hmut, ho1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
        obtain ⟨hjlt, _, hback⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ hmut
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
    unfold certcheck_mach.path_check.src_projs_loop2_loop0_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as sp; peel_bind step as o1; peel_bind step as j1; simp at step
    · ok_inj step; subst step; exact ho

theorem pairs_loop_preserves_outOk {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert}
    {al : Slice (U32 × U32)} {ss : U32}
    {px : certfmt.PathExt}
    {out out1 : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    {at_ at1 : U32} {open_ open1 : Bool} {first first1 pi : Usize} {deferred : U32}
    {v4 v5 v6 i v7 v8}
    (h : certcheck_mach.path_check.src_projs_loop2_loop0 px out at_ open_ first deferred ss pi =
      ok (v4, v5, v6, i, v7, v8, out1, at1, open1, first1))
    (hpx : ∀ pr ∈ px.pairs.val, pr.1 ≠ NONE32)
    (hok : OutOk f pc px al ss.val out.val)
    (hopen : open_ = true → at_ = NONE32 → OpenBefore f pc ss.val ∧ ∀ pr ∈ px.pairs.val, ss.val ≤ pr.2.val)
    (hpi : ∀ k < pi.val, ∀ pr, px.pairs.val[k]? = some pr → pr.2 ≠ ss) :
    OutOk f pc px al ss.val out1.val ∧
      (open1 = true → at1 = NONE32 → OpenBefore f pc ss.val ∧ ∀ pr ∈ px.pairs.val, ss.val < pr.2.val) := by
  unfold certcheck_mach.path_check.src_projs_loop2_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => OutOk f pc px al ss.val y.1.val ∧
      (y.2.2.1 = true → y.2.1 = NONE32 →
        open_ = true ∧ at_ = NONE32 ∧
        OpenBefore f pc ss.val ∧ ∀ k < y.2.2.2.2.val, ∀ pr, px.pairs.val[k]? = some pr → pr.2 ≠ ss))
    (fun r => OutOk f pc px al ss.val r.2.2.2.2.2.2.1.val ∧
      (r.2.2.2.2.2.2.2.2.1 = true → r.2.2.2.2.2.2.2.1 = NONE32 →
        OpenBefore f pc ss.val ∧ ∀ pr ∈ px.pairs.val, ss.val < pr.2.val))
    ?_ ?_ _ _ ⟨hok, fun ho ha => ⟨ho, ha, (hopen ho ha).1, hpi⟩⟩ h
  · rintro ⟨o, a, op, fi, j⟩ x' ⟨ho, hop⟩ step
    unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as ⟨p1, p2⟩ with hp
      obtain ⟨hjlt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hp
      have hne : p1 ≠ NONE32 := hpx (p1, p2) (by rw [hget]; exact List.getElem_mem hjlt)
      change (if p2 = ss then _ else _) = _ at step
      split at step
      · peel_bind step as o1 with ho1
        peel_bind step as j1
        ok_inj step; subst step
        exact ⟨patch_loop_preserves_outOk ho1 hne ho, fun _ ha => absurd ha hne⟩
      · rename_i hne2
        peel_bind step as j1 with hj1
        ok_inj step; subst step
        refine ⟨ho, fun hop' ha' => ⟨(hop hop' ha').1, (hop hop' ha').2.1, (hop hop' ha').2.2.1, fun k hk pr hpr => ?_⟩⟩
        have hj1v : j1.val = j.val + 1 := by
          have hs := UScalar.add_equiv j 1#usize
          rw [hj1] at hs; simp at hs; omega
        by_cases hkj : k < j.val
        · exact (hop hop' ha').2.2.2 k hkj pr hpr
        · have heq : k = j.val := by dsimp only at hk; omega
          subst heq
          rw [List.getElem?_eq_getElem hjlt, ← hget] at hpr
          cases hpr
          exact hne2
    · simp at step
  · rintro ⟨o, a, op, fi, j⟩ r ⟨ho, hop⟩ step
    unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at step
    dsimp only at step
    split at step
    · peel_bind step as ⟨p1, p2⟩
      change (if p2 = ss then _ else _) = _ at step
      split at step
      · peel_bind step as o1; peel_bind step as j1; simp at step
      · peel_bind step as j1; simp at step
    · rename_i hge
      ok_inj step; subst step
      refine ⟨ho, fun hop' ha' => ⟨(hop hop' ha').2.2.1, fun pr hpr => ?_⟩⟩
      obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp hpr
      have hk : k < px.pairs.val.length := (List.getElem?_eq_some_iff.mp hget).1
      have hjge : px.pairs.val.length ≤ j.val := by simpa using hge
      have hne := (hop hop' ha').2.2.2 k (Nat.lt_of_lt_of_le hk hjge) pr hget
      have hle : ss.val ≤ pr.2.val := (hopen (hop hop' ha').1 (hop hop' ha').2.1).2 pr hpr
      have hnv : pr.2.val ≠ ss.val := fun e => hne (UScalar.eq_of_val_eq e)
      omega

theorem src_projs_loop2_none_spec {f : ssa.SsaFunction}
    {v v1 v2 v3 : alloc.vec.Vec U32} {pe : opt_verify.cut.PathEnd}
    {px : certfmt.PathExt}
    {out out1 : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    {n : U32} {al : alloc.vec.Vec (U32 × U32)} {deferred : U32}
    (h : certcheck_mach.path_check.src_projs_loop2 f v v1 v2 v3 pe px out n al
      NONE32 true 0#usize deferred 0#u32 = ok out1)
    (hpx : ∀ pr ∈ px.pairs.val, pr.1 ≠ NONE32)
    (hdef : deferred ≠ NONE32)
    (hout0 : out.val = []) :
    OutOk f { g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe }
      px al.deref n.val out1.val := by
  let pc : opt_verify.cut.PathCert :=
    { g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe }
  unfold certcheck_mach.path_check.src_projs_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y =>
      y.1 = f ∧
      y.2.1.pairs = px.pairs ∧
      (∀ pr ∈ y.2.1.pairs.val, pr.1 ≠ NONE32) ∧
      OutOk f pc px al.deref y.2.2.2.2.2.2.val y.2.2.1.val ∧
      (y.2.2.2.2.1 = true → y.2.2.2.1 = NONE32 →
        OpenBefore f pc y.2.2.2.2.2.2.val ∧ ∀ pr ∈ px.pairs.val, y.2.2.2.2.2.2.val ≤ pr.2.val) ∧
      y.2.2.2.2.2.2.val ≤ n.val)
    (fun r => OutOk f pc px al.deref n.val r.val)
    ?_ ?_ (f, px, out, NONE32, true, 0#usize, 0#u32) out1
    ⟨rfl, rfl, hpx, (by intro p hp _; rw [hout0] at hp; cases hp),
      (by intro _ _; exact ⟨fun ss' hlt _ => False.elim (Nat.not_lt_zero ss' hlt), fun _ _ => Nat.zero_le _⟩),
      Nat.zero_le _⟩ h
  · rintro ⟨f1, px1, o, a, op, fi, ss⟩ x' ⟨hf1, hpxeq, hpx1, ho, hop, hle⟩ step
    subst hf1
    unfold certcheck_mach.path_check.src_projs_loop2.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      have hsslt : ss.val < n.val := by simpa using hlt
      obtain ⟨⟨v4, v5, v6, i, v7, v8, o1, a1, op1, fi1⟩, hpl, step⟩ :=
        (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨ho1, hop1⟩ := pairs_loop_preserves_outOk hpl hpx1 (by
        intro p hp hpnone; obtain ⟨ss', hlt', hss', hnp, rest⟩ := ho p hp hpnone
        exact ⟨ss', hlt', hss', fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [← hpxeq]), rest⟩)
        (fun h1 h2 => ⟨(hop h1 h2).1, fun pr hpr => (hop h1 h2).2 pr (by dsimp only at hpxeq; rwa [← hpxeq])⟩)
        (fun k hk => absurd hk (Nat.not_lt_zero k))
      peel_bind step as row with hrow
      have hpx_eq : v4 = px1.pairs := by
        unfold certcheck_mach.path_check.src_projs_loop2_loop0 at hpl
        exact BeamcProofs.Opt.Escape.loop_success _
          (fun _ => True)
          (fun r => r.1 = px1.pairs)
          (fun _ _ _ st => by
            unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at st; dsimp only at st
            split at st
            · peel_bind st as ⟨p1, p2⟩
              change (if p2 = ss then _ else _) = _ at st
              split at st
              · peel_bind st as oo; peel_bind st as jj; ok_inj st; subst st; trivial
              · peel_bind st as jj; ok_inj st; subst st; trivial
            · simp at st)
          (fun _ _ _ st => by
            unfold certcheck_mach.path_check.src_projs_loop2_loop0.body at st; dsimp only at st
            split at st
            · peel_bind st as ⟨p1, p2⟩
              change (if p2 = ss then _ else _) = _ at st
              split at st
              · peel_bind st as oo; peel_bind st as jj; simp at st
              · peel_bind st as jj; simp at st
            · ok_inj st; subst st; rfl)
          _ _ trivial hpl
      match row with
      | none =>
        dsimp only at step
        peel_bind step as b with hb
        peel_bind step as ⟨f2, op2⟩ with hbr
        peel_bind step as ss1 with hss1
        ok_inj step; subst step
        have hss1v := u32_add_one hss1
        refine ⟨?_, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1,
          outOk_mono (by show ss.val ≤ ss1.val; omega) (fun p hp hpnone => by
            obtain ⟨ss', hlt', hss', hnp, rest⟩ := ho1 p hp hpnone
            exact ⟨ss', hlt', hss', fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [hpxeq]), rest⟩), ?_, by dsimp only; omega⟩
        · split at hbr
          · ok_inj hbr; exact hbr.1.symm
          · peel_bind hbr as _; peel_bind hbr as _; peel_bind hbr as _; peel_bind hbr as _
            ok_inj hbr; exact hbr.1.symm
        intro hop2 ha1
        dsimp only at hop2 ha1
        split at hbr
        · ok_inj hbr
          rw [← hbr.2] at hop2; cases hop2
        · rename_i hneB
          peel_bind hbr as i1 with hi1
          peel_bind hbr as sb with hsb
          peel_bind hbr as b1 with hb1
          peel_bind hbr as b2 with hb2
          ok_inj hbr
          have hop2e : op2 = b2 := hbr.2.symm
          have hjb : b1 = true ∧ op1 = true := by
            split at hb2
            · ok_inj hb2; exact ⟨by assumption, by rw [hop2e, ← hb2] at hop2; exact hop2⟩
            · ok_inj hb2; rw [hop2e, ← hb2] at hop2; cases hop2
          refine ⟨fun ss' hlt' hss' => ?_, fun pr hpr => by have hltp : ss.val < pr.2.val := (hop1 hjb.2 ha1).2 pr (by dsimp only at hpxeq; rwa [hpxeq]); show ss1.val ≤ pr.2.val; omega⟩
          dsimp only at hlt'
          by_cases heq : ss' = ss.val
          · subst heq
            have hof : U32.ofNatCore ss.val hss' = ss := by
              apply UScalar.eq_of_val_eq; rfl
            rw [hof, hrow]
            refine ⟨(fun _ _ _ hh => nomatch Result.ok_injective hh), (fun _ => ?_)⟩
            have hi1v : i1.val = b.val := by
              simpa [lift] using congrArg UScalar.val (Result.ok_injective hi1).symm
            obtain ⟨hblt, hsbget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
            have hsb' : f1.blocks.val[b.val]? = some sb := by
              rw [← hi1v, hsbget]; exact List.getElem?_eq_getElem hblt
            refine ⟨b, sb, hsb', ?_⟩
            cases ht : sb.term with
            | Jump tgt args => exact ⟨tgt, args, rfl⟩
            | _ => simp [ht] at hb1; rw [hb1] at hjb; cases hjb.1
          · exact (hop1 hjb.2 ha1).1 ss' (by omega) hss'
      | some ⟨b, k, left⟩ =>
        dsimp only at step
        peel_bind step as ⟨f2, o2, op2⟩ with hbr
        peel_bind step as ss1 with hss1
        ok_inj step; subst step
        have hss1v := u32_add_one hss1
        refine ⟨?_, by rw [hpx_eq, hpxeq], by rw [hpx_eq]; exact hpx1, ?_, ?_, by dsimp only; omega⟩
        · split at hbr
          · ok_inj hbr; exact hbr.1.symm
          · peel_bind hbr as _; peel_bind hbr as _; peel_bind hbr as _; peel_bind hbr as ⟨_, _⟩
            peel_bind hbr as _; peel_bind hbr as _; ok_inj hbr; exact hbr.1.symm
        · dsimp only
          split at hbr
          · ok_inj hbr
            rw [← hbr.2.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) (fun p hp hpnone => by
              obtain ⟨ss', hlt', hss', hnp, rest⟩ := ho1 p hp hpnone
              exact ⟨ss', hlt', hss', fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [hpxeq]), rest⟩)
          · rename_i hnf
            have hleft : left = false := by cases left with | false => rfl | true => exact absurd rfl hnf
            subst hleft
            peel_bind hbr as slot_at with hslot
            peel_bind hbr as sb with hsb
            peel_bind hbr as ins with hins
            peel_bind hbr as ⟨o3, ins1⟩ with hmatch
            peel_bind hbr as b1 with hb1
            peel_bind hbr as b2 with hb2
            ok_inj hbr
            rw [← hbr.2.1]
            obtain ⟨hblt, hsbget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
            obtain ⟨hklt, hinsget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hins
            have hsb' : f1.blocks.val[b.val]? = some sb := by
              rw [hsbget]; exact List.getElem?_eq_getElem hblt
            have hins' : sb.instrs.val[k.val]? = some ins := by
              rw [hinsget]; exact List.getElem?_eq_getElem hklt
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
              ok_inj hmatch
              rw [← hmatch.1]
              have ho4eq := BeamcProofs.Ssa.push_ok _ _ _ ho4
              intro p hp hpnone
              rw [ho4eq] at hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact outOk_mono (by show ss.val ≤ ss1.val; omega) (fun p hp hpnone => by
                obtain ⟨ss', hlt', hss', hnp, rest⟩ := ho1 p hp hpnone
                exact ⟨ss', hlt', hss', fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [hpxeq]), rest⟩) p hp1 hpnone
              · have hpEq : p = { «at» := slot_at, obj := i1, tag := abi.TAG_PRIMARY_BOXED, size := i3, dst := dst, off := i6 } := by simpa using hp2
                subst hpEq
                have hopen_t : op1 = true ∧ a1 = NONE32 := by
                  split at hslot
                  · ok_inj hslot; exact ⟨by assumption, by rw [hslot]; exact hpnone⟩
                  · ok_inj hslot; rw [← hslot] at hpnone
                    exact absurd hpnone hdef
                have hi2v : i2.val = idx.val := by
                  have hcast : UScalar.hcast .I64 idx = i2 := Result.ok_injective hi2
                  rw [← hcast, UScalar.hcast_val_eq]
                  have hb : idx.val < 2 ^ 32 := idx.hBounds
                  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
                have hi3v : i3.val = 2 + idx.val := by
                  have := IScalar.add_equiv 2#i64 i2
                  rw [hi3] at this; simp at this; omega
                have hi4v : i4.val = idx.val := by
                  have hcast : UScalar.hcast .I64 idx = i4 := Result.ok_injective hi4
                  rw [← hcast, UScalar.hcast_val_eq]
                  have hb : idx.val < 2 ^ 32 := idx.hBounds
                  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
                have hi5v : i5.val = 8 * idx.val := by
                  have := IScalar.mul_equiv 8#i64 i4
                  change (8#i64.mul i4) = ok i5 at hi5
                  simp [hi5] at this; omega
                have hi6v : i6.val = 8 * idx.val + 6 := by
                  have := IScalar.add_equiv i5 6#i64
                  rw [hi6] at this; simp at this; omega
                refine ⟨ss.val, by omega, ss.hBounds,
                  (by have := (hop1 hopen_t.1 hopen_t.2).2; exact fun pr hpr => this pr (by dsimp only at hpxeq; rwa [hpxeq])),
                  (hop1 hopen_t.1 hopen_t.2).1,
                  b, k, sb, .TupleGet dst tuple idx, ?_, hsb', hins', hi1, rfl, hi3v, rfl, hi6v⟩
                have hof : U32.ofNatCore ss.val ss.hBounds = ss := UScalar.eq_of_val_eq rfl
                rw [hof]; exact hrow
            | ConsHead dst list =>
              dsimp only at hmatch
              peel_bind hmatch as i1 with hi1
              peel_bind hmatch as o4 with ho4
              ok_inj hmatch
              rw [← hmatch.1]
              have ho4eq := BeamcProofs.Ssa.push_ok _ _ _ ho4
              intro p hp hpnone
              rw [ho4eq] at hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact outOk_mono (by show ss.val ≤ ss1.val; omega) (fun p hp hpnone => by
                obtain ⟨ss', hlt', hss', hnp, rest⟩ := ho1 p hp hpnone
                exact ⟨ss', hlt', hss', fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [hpxeq]), rest⟩) p hp1 hpnone
              · have hpEq : p = { «at» := slot_at, obj := i1, tag := abi.TAG_PRIMARY_LIST, size := 0#i64, dst := dst, off := (-1)#i64 } := by simpa using hp2
                subst hpEq
                have hopen_t : op1 = true ∧ a1 = NONE32 := by
                  split at hslot
                  · ok_inj hslot; exact ⟨by assumption, by rw [hslot]; exact hpnone⟩
                  · ok_inj hslot; rw [← hslot] at hpnone
                    exact absurd hpnone hdef
                refine ⟨ss.val, by omega, ss.hBounds,
                  (by have := (hop1 hopen_t.1 hopen_t.2).2; exact fun pr hpr => this pr (by dsimp only at hpxeq; rwa [hpxeq])),
                  (hop1 hopen_t.1 hopen_t.2).1,
                  b, k, sb, .ConsHead dst list, ?_, hsb', hins', hi1, rfl, rfl, rfl, rfl⟩
                have hof : U32.ofNatCore ss.val ss.hBounds = ss := UScalar.eq_of_val_eq rfl
                rw [hof]; exact hrow
            | ConsTail dst list =>
              dsimp only at hmatch
              peel_bind hmatch as i1 with hi1
              peel_bind hmatch as o4 with ho4
              ok_inj hmatch
              rw [← hmatch.1]
              have ho4eq := BeamcProofs.Ssa.push_ok _ _ _ ho4
              intro p hp hpnone
              rw [ho4eq] at hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact outOk_mono (by show ss.val ≤ ss1.val; omega) (fun p hp hpnone => by
                obtain ⟨ss', hlt', hss', hnp, rest⟩ := ho1 p hp hpnone
                exact ⟨ss', hlt', hss', fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [hpxeq]), rest⟩) p hp1 hpnone
              · have hpEq : p = { «at» := slot_at, obj := i1, tag := abi.TAG_PRIMARY_LIST, size := 0#i64, dst := dst, off := 7#i64 } := by simpa using hp2
                subst hpEq
                have hopen_t : op1 = true ∧ a1 = NONE32 := by
                  split at hslot
                  · ok_inj hslot; exact ⟨by assumption, by rw [hslot]; exact hpnone⟩
                  · ok_inj hslot; rw [← hslot] at hpnone
                    exact absurd hpnone hdef
                refine ⟨ss.val, by omega, ss.hBounds,
                  (by have := (hop1 hopen_t.1 hopen_t.2).2; exact fun pr hpr => this pr (by dsimp only at hpxeq; rwa [hpxeq])),
                  (hop1 hopen_t.1 hopen_t.2).1,
                  b, k, sb, .ConsTail dst list, ?_, hsb', hins', hi1, rfl, rfl, rfl, rfl⟩
                have hof : U32.ofNatCore ss.val ss.hBounds = ss := UScalar.eq_of_val_eq rfl
                rw [hof]; exact hrow
            | _ =>
              dsimp only at hmatch; ok_inj hmatch
              rw [← hmatch.1]; exact outOk_mono (by show ss.val ≤ ss1.val; omega) (fun p hp hpnone => by
                obtain ⟨ss', hlt', hss', hnp, rest⟩ := ho1 p hp hpnone
                exact ⟨ss', hlt', hss', fun pr hpr => hnp pr (by dsimp only at hpxeq; rwa [hpxeq]), rest⟩)
        · intro hop2 ha1
          dsimp only at hop2 ha1
          split at hbr
          · ok_inj hbr
            rw [← hbr.2.2] at hop2; cases hop2
          · rename_i hnf
            have hleft : left = false := by cases left with | false => rfl | true => exact absurd rfl hnf
            subst hleft
            peel_bind hbr as slot_at
            peel_bind hbr as sb with hsb
            peel_bind hbr as ins with hins
            peel_bind hbr as ⟨o3, ins1⟩ with hmatch
            peel_bind hbr as b1 with hb1
            peel_bind hbr as b2 with hb2
            ok_inj hbr
            have hop2e : op2 = b2 := hbr.2.2.symm
            have hb1f : b1 = false ∧ op1 = true := by
              split at hb2
              · ok_inj hb2; rw [hop2e, ← hb2] at hop2; cases hop2
              · ok_inj hb2
                have hb1' : b1 = false := by
                  cases b1 with
                  | false => rfl
                  | true => contradiction
                exact ⟨hb1', by rw [hop2e, ← hb2] at hop2; exact hop2⟩
            have hins1_eq : ins1 = ins := by
              cases ins with
              | TupleGet dst tuple idx =>
                dsimp only at hmatch
                peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _
                peel_bind hmatch as _; peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch
                exact hmatch.2.symm
              | ConsHead dst list =>
                dsimp only at hmatch
                peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch
                exact hmatch.2.symm
              | ConsTail dst list =>
                dsimp only at hmatch
                peel_bind hmatch as _; peel_bind hmatch as _; ok_inj hmatch
                exact hmatch.2.symm
              | _ =>
                dsimp only at hmatch; ok_inj hmatch; exact hmatch.2.symm
            refine ⟨fun ss' hlt' hss' => ?_, fun pr hpr => by have hltp : ss.val < pr.2.val := (hop1 hb1f.2 ha1).2 pr (by dsimp only at hpxeq; rwa [hpxeq]); show ss1.val ≤ pr.2.val; omega⟩
            dsimp only at hlt'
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
                by rw [hinsget]; exact List.getElem?_eq_getElem hklt, by rw [← hins1_eq, hb1, hb1f.1]⟩
            · exact (hop1 hb1f.2 ha1).1 ss' (by omega) hss'
    · simp at step
  · rintro ⟨f1, px1, o, a, op, fi, ss⟩ r ⟨_, _, _, ho, _, hle⟩ step
    unfold certcheck_mach.path_check.src_projs_loop2.body at step
    dsimp only at step
    split at step
    · peel_bind step as x1; peel_bind step as x2
      cases x2 with
      | none =>
        dsimp only at step
        peel_bind step as x3; peel_bind step as x4; peel_bind step as x5; simp at step
      | some t =>
        rcases t with ⟨b, k, left⟩; dsimp only at step
        peel_bind step as x3; peel_bind step as x4; simp at step
    · rename_i hge
      ok_inj step; subst step
      exact outOk_mono hle ho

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

/-- If `src_projs_loop1_loop0` returns `false`, `t` does not appear in `v[0..=wi]`. -/
theorem loop1_loop0_false {v : alloc.vec.Vec U32} {t : U32}
    {w : Usize}
    (h : certcheck_mach.path_check.src_projs_loop1_loop0 v w t false 0#usize = ok false) :
    ∀ si ≤ w.val, v.val[si]? ≠ some t := by
  unfold certcheck_mach.path_check.src_projs_loop1_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => y.1 = false → ∀ si < y.2.val, v.val[si]? ≠ some t)
    (fun r => r = false → ∀ si ≤ w.val, v.val[si]? ≠ some t)
    ?_ ?_ (false, 0#usize) false (fun _ si hsi => absurd hsi (Nat.not_lt_zero si)) h rfl
  · rintro ⟨seen, si⟩ x' inv step
    unfold certcheck_mach.path_check.src_projs_loop1_loop0.body at step; dsimp only at step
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
        have hsi1v : si1.val = si.val + 1 := by
          have hs := UScalar.add_equiv si 1#usize
          rw [hsi1] at hs; simp at hs; omega
        by_cases hlt' : si' < si.val
        · exact inv rfl si' hlt'
        · have heq : si' = si.val := by omega
          subst heq
          rw [List.getElem?_eq_getElem hilt, ← hget]
          exact fun e => hne (Option.some.inj e)
    · simp at step
  · rintro ⟨seen, si⟩ r inv step
    unfold certcheck_mach.path_check.src_projs_loop1_loop0.body at step; dsimp only at step
    split at step
    · rename_i hle
      split at step
      · rename_i hst; ok_inj step; subst step; intro h; rw [hst] at h; cases h
      · peel_bind step as i; peel_bind step as seen1; peel_bind step as si1; simp at step
    · rename_i hgt
      ok_inj step; subst step; intro hrf si' hle
      have hgt' : w.val < si.val := by simpa using hgt
      exact inv hrf si' (Nat.lt_of_le_of_lt hle hgt')

/-- `EdgeEq` holds when a function `val` agrees across every first-visit block edge in `fb`. -/
def EdgeEq {α : Type} (f : ssa.SsaFunction) (fb : List U32) (val : Nat → α) : Prop :=
  ∀ (wi : Nat) (b t : U32) (sb sb1 : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId)
    (pi : Nat) (param arg : ssa.ValId),
    fb[wi]? = some b → fb[wi + 1]? = some t →
    (∀ si ≤ wi, fb[si]? ≠ some t) →
    f.blocks.val[b.val]? = some sb → f.blocks.val[t.val]? = some sb1 →
    certcheck_mach.path_check.edge_args sb.term t = ok args →
    sb1.params.val[pi]? = some param → args.val[pi]? = some arg →
    val param.val = val arg.val

theorem loop1_loop1_alias {α : Type} {val : Nat → α}
    {args ps : alloc.vec.Vec ssa.ValId} {al al1 : alloc.vec.Vec (U32 × U32)} {pi0 : Usize}
    (h : certcheck_mach.path_check.src_projs_loop1_loop1 al args ps pi0 = ok al1)
    (h0 : ∀ p ∈ al.val, val p.1.val = val p.2.val)
    (hedge : ∀ (pi : Nat) (param arg : ssa.ValId), ps.val[pi]? = some param → args.val[pi]? = some arg →
      val param.val = val arg.val) :
    ∀ p ∈ al1.val, val p.1.val = val p.2.val := by
  unfold certcheck_mach.path_check.src_projs_loop1_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => ∀ p ∈ y.1.val, val p.1.val = val p.2.val)
    (fun r => ∀ p ∈ r.val, val p.1.val = val p.2.val)
    ?_ ?_ (al, pi0) al1 h0 h
  · rintro ⟨a, pi⟩ x' inv step
    unfold certcheck_mach.path_check.src_projs_loop1_loop1.body at step; dsimp only at step
    split at step
    · split at step
      · peel_bind step as vi with hvi
        peel_bind step as src with hsrc
        peel_bind step as vi1 with hvi1
        peel_bind step as a1 with ha1
        peel_bind step as pi1
        ok_inj step; subst step
        obtain ⟨hilt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        obtain ⟨hplt, hgetp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi1
        have heq_src : val src.val = val vi.val := by
          rcases alias_lookup_mem hsrc with rfl | hm
          · rfl
          · rw [BeamcProofs.Ssa.deref_val] at hm
            exact (inv (vi, src) hm).symm
        have heq_p : val vi1.val = val vi.val :=
          hedge pi.val vi1 vi (by rw [List.getElem?_eq_getElem hplt, ← hgetp])
            (by rw [List.getElem?_eq_getElem hilt, ← hget])
        intro p hp
        rw [BeamcProofs.Ssa.push_ok _ _ _ ha1] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact inv p hp
        · have : p = (vi1, src) := by simpa using hp
          subst this; exact heq_p.trans heq_src.symm
      · simp at step
    · simp at step
  · rintro ⟨a, pi⟩ r inv step
    unfold certcheck_mach.path_check.src_projs_loop1_loop1.body at step; dsimp only at step
    split at step
    · split at step
      · peel_bind step as _; peel_bind step as _; peel_bind step as _; peel_bind step as _; peel_bind step as _; simp at step
      · ok_inj step; subst step; exact inv
    · ok_inj step; subst step; exact inv

theorem loop1_alias {α : Type} {f : ssa.SsaFunction} {v : alloc.vec.Vec U32}
    {f1 : ssa.SsaFunction} {al0 al1 : alloc.vec.Vec (U32 × U32)} {wi0 : Usize}
    (h : certcheck_mach.path_check.src_projs_loop1 f v al0 wi0 = ok (f1, al1))
    {val : Nat → α} (heq : EdgeEq f v.val val)
    (h0 : ∀ p ∈ al0.val, val p.1.val = val p.2.val) :
    ∀ p ∈ al1.val, val p.1.val = val p.2.val := by
  unfold certcheck_mach.path_check.src_projs_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => ∀ p ∈ y.1.val, val p.1.val = val p.2.val)
    (fun r => ∀ p ∈ r.2.val, val p.1.val = val p.2.val)
    ?_ ?_ (al0, wi0) (f1, al1) h0 h
  · rintro ⟨a, wi⟩ x' inv step
    unfold certcheck_mach.path_check.src_projs_loop1.body at step; dsimp only at step
    peel_bind step as i with hi
    split at step
    · rename_i hlt
      peel_bind step as i2 with hi2
      peel_bind step as b with hb
      peel_bind step as t with ht
      peel_bind step as seen with hseen
      split at step
      · peel_bind step as wi1; ok_inj step; subst step; exact inv
      · rename_i hns
        have hsf : seen = false := by cases seen with | false => rfl | true => exact absurd rfl hns
        subst hsf
        split at step
        · peel_bind step as i4 with hi4
          split at step
          · peel_bind step as sb with hsb
            peel_bind step as args with hargs
            peel_bind step as i6 with hi6
            peel_bind step as sb1 with hsb1
            peel_bind step as a1 with ha1
            peel_bind step as wi1
            ok_inj step; subst step
            have hiv : i.val = wi.val + 1 := by
              have hs := UScalar.add_equiv wi 1#usize
              rw [hi] at hs; simp at hs; omega
            have hbv : b.val = i2.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hb).symm
            have hi6v : i6.val = t.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hi6).symm
            obtain ⟨hwilt, hgetw⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi2
            obtain ⟨hilt, hgett⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht
            obtain ⟨hblt, hgetb⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
            obtain ⟨htlt, hgetsb1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb1
            have hfresh := loop1_loop0_false hseen
            exact loop1_loop1_alias ha1 inv fun pi param arg hparam harg =>
              heq wi.val i2 t sb sb1 args pi param arg
                (by rw [List.getElem?_eq_getElem hwilt, ← hgetw])
                (by rw [← hiv, List.getElem?_eq_getElem hilt, ← hgett])
                hfresh
                (by rw [← hbv, List.getElem?_eq_getElem hblt, ← hgetb])
                (by rw [← hi6v, List.getElem?_eq_getElem htlt, ← hgetsb1])
                hargs hparam harg
          · peel_bind step as wi1; ok_inj step; subst step; exact inv
        · peel_bind step as wi1; ok_inj step; subst step; exact inv
    · simp at step
  · rintro ⟨a, wi⟩ r inv step
    unfold certcheck_mach.path_check.src_projs_loop1.body at step; dsimp only at step
    peel_bind step as i
    split at step
    · peel_bind step as i2; peel_bind step as b; peel_bind step as t; peel_bind step as seen
      split at step
      · peel_bind step as wi1; simp at step
      · split at step
        · peel_bind step as i4
          split at step
          · peel_bind step as sb; peel_bind step as args; peel_bind step as i6; peel_bind step as sb1
            peel_bind step as a1; peel_bind step as wi1; simp at step
          · peel_bind step as wi1; simp at step
        · peel_bind step as wi1; simp at step
    · ok_inj step; subst step; exact inv

theorem src_projs_none_spec {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert} {px : certfmt.PathExt}
    {out : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    (h : certcheck_mach.path_check.src_projs f pc px = ok out)
    (hpx : ∀ pr ∈ px.pairs.val, pr.1 ≠ NONE32) :
    ∃ (al : alloc.vec.Vec (U32 × U32)) (n : U32),
      OutOk f pc px al.deref n.val out.val ∧
      ∀ {α : Type} (val : Nat → α), EdgeEq f pc.f_blocks.val val →
        ∀ p ∈ al.deref.val, val p.1.val = val p.2.val := by
  unfold certcheck_mach.path_check.src_projs at h
  obtain ⟨⟨f1, v, v1, v2, v3, pe, n⟩, hl0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f2, al⟩, hl1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  peel_bind h as deferred with hdef_eq
  have hpc_eq : ({ g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe } :
      opt_verify.cut.PathCert) = pc := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => ({ g_blocks := r.2.1, g_arms := r.2.2.1, f_blocks := r.2.2.2.1, f_arms := r.2.2.2.2.1, «end» := r.2.2.2.2.2.1 } : opt_verify.cut.PathCert) = pc)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as i1; peel_bind st as b; peel_bind st as n1; peel_bind st as bi1
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as i1; peel_bind st as b; peel_bind st as n1; peel_bind st as bi1; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  have hf1_eq : f1 = f := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => r.1 = f)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as i1; peel_bind st as b; peel_bind st as n1; peel_bind st as bi1
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as i1; peel_bind st as b; peel_bind st as n1; peel_bind st as bi1; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  have hf2_eq : f2 = f1 := by
    unfold certcheck_mach.path_check.src_projs_loop1 at hl1
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => r.1 = f1)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop1.body at st; dsimp only at st
        peel_bind st as i
        split at st
        · peel_bind st as i2; peel_bind st as b; peel_bind st as t
          peel_bind st as seen
          split at st
          · peel_bind st as wi1; ok_inj st; subst st; trivial
          · split at st
            · peel_bind st as i4
              split at st
              · peel_bind st as sb; peel_bind st as args; peel_bind st as i6; peel_bind st as sb1
                peel_bind st as al1; peel_bind st as wi1; ok_inj st; subst st; trivial
              · peel_bind st as wi1; ok_inj st; subst st; trivial
            · peel_bind st as wi1; ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop1.body at st; dsimp only at st
        peel_bind st as i
        split at st
        · peel_bind st as i2; peel_bind st as b; peel_bind st as t
          peel_bind st as seen
          split at st
          · peel_bind st as wi1; simp at st
          · split at st
            · peel_bind st as i4
              split at st
              · peel_bind st as sb; peel_bind st as args; peel_bind st as i6; peel_bind st as sb1
                peel_bind st as al1; peel_bind st as wi1; simp at st
              · peel_bind st as wi1; simp at st
            · peel_bind st as wi1; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl1
  have hdef : deferred ≠ NONE32 := by
    intro heq
    have hs := UScalar.sub_equiv NONE32 1#u32
    rw [hdef_eq, heq] at hs; simp at hs
  have hout := src_projs_loop2_none_spec h hpx hdef (by simp [alloc.vec.Vec.new])
  rw [hpc_eq, hf2_eq, hf1_eq] at hout
  refine ⟨al, n, hout, fun val heq => ?_⟩
  rw [BeamcProofs.Ssa.deref_val]
  have hf_eq : f1 = f := hf1_eq
  have hv2_eq : v2 = pc.f_blocks := congrArg opt_verify.cut.PathCert.f_blocks hpc_eq
  rw [hf_eq, hv2_eq] at hl1
  exact loop1_alias hl1 heq (by intro p hp; simp [alloc.vec.Vec.new] at hp)

/-- `EdgeEqUpTo` restricts `EdgeEq` to block edges with source index `wi < K`. -/
def EdgeEqUpTo {α : Type} (f : ssa.SsaFunction) (fb : List U32) (K : Nat) (val : Nat → α) : Prop :=
  ∀ (wi : Nat) (b t : U32) (sb sb1 : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId)
    (pi : Nat) (param arg : ssa.ValId),
    wi < K →
    fb[wi]? = some b → fb[wi + 1]? = some t →
    (∀ si ≤ wi, fb[si]? ≠ some t) →
    f.blocks.val[b.val]? = some sb → f.blocks.val[t.val]? = some sb1 →
    certcheck_mach.path_check.edge_args sb.term t = ok args →
    sb1.params.val[pi]? = some param → args.val[pi]? = some arg →
    val param.val = val arg.val

/-- Every pair `(u, r)` inserted by `src_projs_loop1_loop1` either satisfies `val u = val r`
(from `hnew`) or satisfies `P u`. -/
private theorem loop1_loop1_alias_or_param {α : Type} {val : Nat → α}
    {args ps : alloc.vec.Vec ssa.ValId} {al al1 : alloc.vec.Vec (U32 × U32)} {pi0 : Usize}
    (h : certcheck_mach.path_check.src_projs_loop1_loop1 al args ps pi0 = ok al1)
    {P : U32 → Prop}
    (h0 : ∀ p ∈ al.val, val p.1.val = val p.2.val ∨ P p.1)
    (hnew : ∀ (pi : Nat) (param arg : ssa.ValId), ps.val[pi]? = some param → args.val[pi]? = some arg →
      (val param.val = val arg.val ∧ ¬ P arg) ∨ P param) :
    ∀ p ∈ al1.val, val p.1.val = val p.2.val ∨ P p.1 := by
  unfold certcheck_mach.path_check.src_projs_loop1_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => ∀ p ∈ y.1.val, val p.1.val = val p.2.val ∨ P p.1)
    (fun r => ∀ p ∈ r.val, val p.1.val = val p.2.val ∨ P p.1)
    ?_ ?_ (al, pi0) al1 h0 h
  · rintro ⟨a, pi⟩ x' inv step
    unfold certcheck_mach.path_check.src_projs_loop1_loop1.body at step; dsimp only at step
    split at step
    · split at step
      · peel_bind step as vi with hvi
        peel_bind step as src with hsrc
        peel_bind step as vi1 with hvi1
        peel_bind step as a1 with ha1
        peel_bind step as pi1
        ok_inj step; subst step
        obtain ⟨hilt, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        obtain ⟨hplt, hgetp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi1
        intro p hp
        rw [BeamcProofs.Ssa.push_ok _ _ _ ha1] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact inv p hp
        · have : p = (vi1, src) := by simpa using hp
          subst this
          rcases hnew pi.val vi1 vi (by rw [List.getElem?_eq_getElem hplt, ← hgetp])
            (by rw [List.getElem?_eq_getElem hilt, ← hget]) with ⟨heq_p, hnP⟩ | hpar
          · rcases alias_lookup_mem hsrc with rfl | hm
            · exact .inl heq_p
            · rw [BeamcProofs.Ssa.deref_val] at hm
              rcases inv (vi, src) hm with heq_s | hpar_s
              · exact .inl (heq_p.trans heq_s)
              · exact absurd hpar_s hnP
          · exact .inr hpar
      · simp at step
    · simp at step
  · rintro ⟨a, pi⟩ r inv step
    unfold certcheck_mach.path_check.src_projs_loop1_loop1.body at step; dsimp only at step
    split at step
    · split at step
      · peel_bind step as _; peel_bind step as _; peel_bind step as _; peel_bind step as _; peel_bind step as _; simp at step
      · ok_inj step; subst step; exact inv
    · ok_inj step; subst step; exact inv

/-- Prefix version of `loop1_alias`: every `(u, r)` in `al1` either satisfies `val u = val r`
or has `u` as a parameter of a first-visited block at some index `wi + 1 > K`. -/
theorem loop1_alias_prefix {α : Type} {f : ssa.SsaFunction} {v : alloc.vec.Vec U32}
    {f1 : ssa.SsaFunction} {al0 al1 : alloc.vec.Vec (U32 × U32)} {wi0 : Usize} {K : Nat}
    (h : certcheck_mach.path_check.src_projs_loop1 f v al0 wi0 = ok (f1, al1))
    {val : Nat → α}
    (h0 : ∀ p ∈ al0.val, val p.1.val = val p.2.val ∨
      ∃ wi ≥ K, ∃ (b t : U32) (sb sb1 : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId),
        v.val[wi]? = some b ∧ v.val[wi + 1]? = some t ∧
        (∀ si ≤ wi, v.val[si]? ≠ some t) ∧
        f.blocks.val[b.val]? = some sb ∧ f.blocks.val[t.val]? = some sb1 ∧
        certcheck_mach.path_check.edge_args sb.term t = ok args ∧
        p.1 ∈ sb1.params.val)
    (heq : ∀ (wi : Nat) (b t : U32) (sb sb1 : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId)
      (pi : Nat) (param arg : ssa.ValId),
      wi < K →
      v.val[wi]? = some b → v.val[wi + 1]? = some t →
      (∀ si ≤ wi, v.val[si]? ≠ some t) →
      f.blocks.val[b.val]? = some sb → f.blocks.val[t.val]? = some sb1 →
      certcheck_mach.path_check.edge_args sb.term t = ok args →
      sb1.params.val[pi]? = some param → args.val[pi]? = some arg →
      val param.val = val arg.val ∧
      ¬ (∃ wi' ≥ K, ∃ (b' t' : U32) (sb' sb1' : ssa.SsaBlock) (args' : alloc.vec.Vec ssa.ValId),
          v.val[wi']? = some b' ∧ v.val[wi' + 1]? = some t' ∧
          (∀ si ≤ wi', v.val[si]? ≠ some t') ∧
          f.blocks.val[b'.val]? = some sb' ∧ f.blocks.val[t'.val]? = some sb1' ∧
          certcheck_mach.path_check.edge_args sb'.term t' = ok args' ∧
          arg ∈ sb1'.params.val)) :
    ∀ p ∈ al1.val, val p.1.val = val p.2.val ∨
      ∃ wi ≥ K, ∃ (b t : U32) (sb sb1 : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId),
        v.val[wi]? = some b ∧ v.val[wi + 1]? = some t ∧
        (∀ si ≤ wi, v.val[si]? ≠ some t) ∧
        f.blocks.val[b.val]? = some sb ∧ f.blocks.val[t.val]? = some sb1 ∧
        certcheck_mach.path_check.edge_args sb.term t = ok args ∧
        p.1 ∈ sb1.params.val := by
  let P : U32 → Prop := fun u =>
    ∃ wi ≥ K, ∃ (b t : U32) (sb sb1 : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId),
      v.val[wi]? = some b ∧ v.val[wi + 1]? = some t ∧
      (∀ si ≤ wi, v.val[si]? ≠ some t) ∧
      f.blocks.val[b.val]? = some sb ∧ f.blocks.val[t.val]? = some sb1 ∧
      certcheck_mach.path_check.edge_args sb.term t = ok args ∧
      u ∈ sb1.params.val
  unfold certcheck_mach.path_check.src_projs_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => ∀ p ∈ y.1.val, val p.1.val = val p.2.val ∨ P p.1)
    (fun r => ∀ p ∈ r.2.val, val p.1.val = val p.2.val ∨ P p.1)
    ?_ ?_ (al0, wi0) (f1, al1) h0 h
  · rintro ⟨a, wi⟩ x' inv step
    unfold certcheck_mach.path_check.src_projs_loop1.body at step; dsimp only at step
    peel_bind step as i with hi
    split at step
    · rename_i hlt
      peel_bind step as i2 with hi2
      peel_bind step as b with hb
      peel_bind step as t with ht
      peel_bind step as seen with hseen
      split at step
      · peel_bind step as wi1; ok_inj step; subst step; exact inv
      · rename_i hns
        have hsf : seen = false := by cases seen with | false => rfl | true => exact absurd rfl hns
        subst hsf
        split at step
        · peel_bind step as i4 with hi4
          split at step
          · peel_bind step as sb with hsb
            peel_bind step as args with hargs
            peel_bind step as i6 with hi6
            peel_bind step as sb1 with hsb1
            peel_bind step as a1 with ha1
            peel_bind step as wi1
            ok_inj step; subst step
            have hiv : i.val = wi.val + 1 := by
              have hs := UScalar.add_equiv wi 1#usize
              rw [hi] at hs; simp at hs; omega
            have hbv : b.val = i2.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hb).symm
            have hi6v : i6.val = t.val := by simpa [lift] using congrArg UScalar.val (Result.ok_injective hi6).symm
            obtain ⟨hwilt, hgetw⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi2
            obtain ⟨hilt, hgett⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht
            obtain ⟨hblt, hgetb⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
            obtain ⟨htlt, hgetsb1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb1
            have hfresh := loop1_loop0_false hseen
            have hvb : v.val[wi.val]? = some i2 := by rw [List.getElem?_eq_getElem hwilt, ← hgetw]
            have hvt : v.val[wi.val + 1]? = some t := by rw [← hiv, List.getElem?_eq_getElem hilt, ← hgett]
            have hfb : f.blocks.val[i2.val]? = some sb := by rw [← hbv, List.getElem?_eq_getElem hblt, ← hgetb]
            have hft : f.blocks.val[t.val]? = some sb1 := by rw [← hi6v, List.getElem?_eq_getElem htlt, ← hgetsb1]
            exact loop1_loop1_alias_or_param ha1 inv fun pi param arg hparam harg => by
              by_cases hltK : wi.val < K
              · exact .inl (heq wi.val i2 t sb sb1 args pi param arg hltK hvb hvt hfresh hfb hft hargs hparam harg)
              · exact .inr ⟨wi.val, by omega, i2, t, sb, sb1, args, hvb, hvt, hfresh, hfb, hft, hargs,
                  List.mem_of_getElem? hparam⟩
          · peel_bind step as wi1; ok_inj step; subst step; exact inv
        · peel_bind step as wi1; ok_inj step; subst step; exact inv
    · simp at step
  · rintro ⟨a, wi⟩ r inv step
    unfold certcheck_mach.path_check.src_projs_loop1.body at step; dsimp only at step
    peel_bind step as i
    split at step
    · peel_bind step as i2; peel_bind step as b; peel_bind step as t; peel_bind step as seen
      split at step
      · peel_bind step as wi1; simp at step
      · split at step
        · peel_bind step as i4
          split at step
          · peel_bind step as sb; peel_bind step as args; peel_bind step as i6; peel_bind step as sb1
            peel_bind step as a1; peel_bind step as wi1; simp at step
          · peel_bind step as wi1; simp at step
        · peel_bind step as wi1; simp at step
    · ok_inj step; subst step; exact inv

/-- Prefix variant of `src_projs_none_spec`: exposes `loop1_alias_prefix` for any prefix length `K`. -/
theorem src_projs_none_spec_prefix {f : ssa.SsaFunction} {pc : opt_verify.cut.PathCert} {px : certfmt.PathExt}
    {out : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    (h : certcheck_mach.path_check.src_projs f pc px = ok out)
    (hpx : ∀ pr ∈ px.pairs.val, pr.1 ≠ NONE32) :
    ∃ (al : alloc.vec.Vec (U32 × U32)) (n : U32),
      OutOk f pc px al.deref n.val out.val ∧
      ∀ {α : Type} (K : Nat) (val : Nat → α),
        (∀ (wi : Nat) (b t : U32) (sb sb1 : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId)
          (pi : Nat) (param arg : ssa.ValId),
          wi < K →
          pc.f_blocks.val[wi]? = some b → pc.f_blocks.val[wi + 1]? = some t →
          (∀ si ≤ wi, pc.f_blocks.val[si]? ≠ some t) →
          f.blocks.val[b.val]? = some sb → f.blocks.val[t.val]? = some sb1 →
          certcheck_mach.path_check.edge_args sb.term t = ok args →
          sb1.params.val[pi]? = some param → args.val[pi]? = some arg →
          val param.val = val arg.val ∧
          ¬ (∃ wi' ≥ K, ∃ (b' t' : U32) (sb' sb1' : ssa.SsaBlock) (args' : alloc.vec.Vec ssa.ValId),
              pc.f_blocks.val[wi']? = some b' ∧ pc.f_blocks.val[wi' + 1]? = some t' ∧
              (∀ si ≤ wi', pc.f_blocks.val[si]? ≠ some t') ∧
              f.blocks.val[b'.val]? = some sb' ∧ f.blocks.val[t'.val]? = some sb1' ∧
              certcheck_mach.path_check.edge_args sb'.term t' = ok args' ∧
              arg ∈ sb1'.params.val)) →
        ∀ p ∈ al.deref.val, val p.1.val = val p.2.val ∨
          ∃ wi ≥ K, ∃ (b t : U32) (sb sb1 : ssa.SsaBlock) (args : alloc.vec.Vec ssa.ValId),
            pc.f_blocks.val[wi]? = some b ∧ pc.f_blocks.val[wi + 1]? = some t ∧
            (∀ si ≤ wi, pc.f_blocks.val[si]? ≠ some t) ∧
            f.blocks.val[b.val]? = some sb ∧ f.blocks.val[t.val]? = some sb1 ∧
            certcheck_mach.path_check.edge_args sb.term t = ok args ∧
            p.1 ∈ sb1.params.val := by
  unfold certcheck_mach.path_check.src_projs at h
  obtain ⟨⟨f1, v, v1, v2, v3, pe, n⟩, hl0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f2, al⟩, hl1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  peel_bind h as deferred with hdef_eq
  have hpc_eq : ({ g_blocks := v, g_arms := v1, f_blocks := v2, f_arms := v3, «end» := pe } :
      opt_verify.cut.PathCert) = pc := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => ({ g_blocks := r.2.1, g_arms := r.2.2.1, f_blocks := r.2.2.2.1, f_arms := r.2.2.2.2.1, «end» := r.2.2.2.2.2.1 } : opt_verify.cut.PathCert) = pc)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as i1; peel_bind st as b; peel_bind st as n1; peel_bind st as bi1
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as i1; peel_bind st as b; peel_bind st as n1; peel_bind st as bi1; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  have hf1_eq : f1 = f := by
    unfold certcheck_mach.path_check.src_projs_loop0 at hl0
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => r.1 = f)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as i1; peel_bind st as b; peel_bind st as n1; peel_bind st as bi1
          ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop0.body at st; dsimp only at st
        split at st
        · peel_bind st as i1; peel_bind st as b; peel_bind st as n1; peel_bind st as bi1; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl0
  have hf2_eq : f2 = f1 := by
    unfold certcheck_mach.path_check.src_projs_loop1 at hl1
    exact BeamcProofs.Opt.Escape.loop_success _
      (fun _ => True)
      (fun r => r.1 = f1)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop1.body at st; dsimp only at st
        peel_bind st as i
        split at st
        · peel_bind st as i2; peel_bind st as b; peel_bind st as t
          peel_bind st as seen
          split at st
          · peel_bind st as wi1; ok_inj st; subst st; trivial
          · split at st
            · peel_bind st as i4
              split at st
              · peel_bind st as sb; peel_bind st as args; peel_bind st as i6; peel_bind st as sb1
                peel_bind st as al1; peel_bind st as wi1; ok_inj st; subst st; trivial
              · peel_bind st as wi1; ok_inj st; subst st; trivial
            · peel_bind st as wi1; ok_inj st; subst st; trivial
        · simp at st)
      (fun _ _ _ st => by
        unfold certcheck_mach.path_check.src_projs_loop1.body at st; dsimp only at st
        peel_bind st as i
        split at st
        · peel_bind st as i2; peel_bind st as b; peel_bind st as t
          peel_bind st as seen
          split at st
          · peel_bind st as wi1; simp at st
          · split at st
            · peel_bind st as i4
              split at st
              · peel_bind st as sb; peel_bind st as args; peel_bind st as i6; peel_bind st as sb1
                peel_bind st as al1; peel_bind st as wi1; simp at st
              · peel_bind st as wi1; simp at st
            · peel_bind st as wi1; simp at st
        · ok_inj st; subst st; rfl)
      _ _ trivial hl1
  have hdef : deferred ≠ NONE32 := by
    intro heq
    have hs := UScalar.sub_equiv NONE32 1#u32
    rw [hdef_eq, heq] at hs; simp at hs
  have hout := src_projs_loop2_none_spec h hpx hdef (by simp [alloc.vec.Vec.new])
  rw [hpc_eq, hf2_eq, hf1_eq] at hout
  refine ⟨al, n, hout, fun K val heq => ?_⟩
  rw [BeamcProofs.Ssa.deref_val]
  have hf_eq : f1 = f := hf1_eq
  have hv2_eq : v2 = pc.f_blocks := congrArg opt_verify.cut.PathCert.f_blocks hpc_eq
  rw [hf_eq, hv2_eq] at hl1
  exact loop1_alias_prefix hl1 (by intro p hp; simp [alloc.vec.Vec.new] at hp) heq

end BeamcProofs.CertCheck.SrcProjSound
