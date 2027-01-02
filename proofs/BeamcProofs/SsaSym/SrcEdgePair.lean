import BeamcProofs.SsaSym.SrcRowPair

/-!
# What an edge of the src walk does to the barrier pairs (EVENT-STEP's src side; LV)

* `src_row_not_left`: a row that is not the taken failure row never leaves the block;
* `src_taken_keep`: the taken failure row consumes no pair, except a raised `CallBif`, which consumes one;
* `src_term_edge`: an edge out of a block is a `Jump`'s / `Branch`'s / `Switch`'s or a self tail
  call's, and consumes no pair;
* `src_term_pair`: any other accepted terminator consumes no pair, except a `LeftTerm`, which
  consumes one.
-/

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt

namespace BeamcProofs.SsaSym.Ext


local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

local macro "bad_if " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (cases $hc:ident : $c
             case true => exact absurd (iteB_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := iteB_f $hc:ident $h:ident))

local macro "bad_ifp " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (by_cases $hc:ident : $c
             · exact absurd (iteP_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := iteP_f $hc:ident $h:ident))

/-- The two pairing cursors, the target's part of the record and the step counter are kept. -/
abbrev Kept (p q : BeamcCore.CertCheck.certcheck_mach.path_check.P) : Prop :=
  (q.next_pair, q.next_bar, RowHeld q) = (p.next_pair, p.next_bar, RowHeld p)

theorem srcTail_not_left {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Left t a, ar', ps', w')) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s0, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  kindv h as s0, s3 with es
  split at h
  · -- Pure
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bindv h as b3 with hb3
    cases b3
    · replace h := iteB_f rfl h
      bindv h as ⟨vi, i1⟩ with hx
      bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
      bindv h as i2 with hi2
      bindv h as ⟨z, back⟩ with hm
      exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    · replace h := iteB_t rfl h
      bindv h as b4 with hb4
      cases b4
      · replace h := iteB_f rfl h
        exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      · replace h := iteB_t rfl h
        bad_if (alloc.vec.Vec.len args != 2#usize) as hlen2 in h
        bindv h as i2 with hi2
        bad_ifp i2 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne2 in h
        bindv h as i3 with hi3
        bad_ifp i3 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne3 in h
        bindv h as ⟨i4, ar3⟩ with hin
        bindv h as ⟨vi, u0⟩ with hx
        bindv h as i5 with hi5
        bindv h as ⟨z, back⟩ with hm
        exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Fallible
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨just, ar3, w1⟩ with hj
    bad_if ar3.overflow as hov3 in h
    cases just
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as dv with hdv
    replace h := iteB_f (c := false) rfl h
    bindv h as ⟨vi, i1⟩ with hx
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Raising
    bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as b4bo with hb4bo
    cases b4bo
    case true => exact absurd h prim_bo_row_not_left
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true => exact absurd h bs_start_bo_row_not_left
    replace h := iteB_f rfl h
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps1x, w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · exact absurd ((exc_decide_facts hex).1 hraised) (by simp)
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    bindv h as ps2 with hl
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Effect
    bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
    bindv h as b4bo with hb4bo
    cases b4bo
    case true => exact absurd h prim_bo_row_not_left
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true => exact absurd h bs_start_bo_row_not_left
    replace h := iteB_f rfl h
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps1x, w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · exact absurd ((exc_decide_facts hex).1 hraised) (by simp)
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    bindv h as ps2 with hl
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · -- Marker
    replace h := iteB_f (c := false) rfl h
    exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
  · exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')

/-- `call_bif_apply_row` never returns `.Left`. -/
private theorem call_bif_apply_row_ne_left {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {mod_atom fun_atom : U32}
    {bargs : Slice BeamcCore.Opt.ssa.ValId} {args : Slice U32}
    {ins : ssa.SsaInstr} {takes : Bool} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32} :
    BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst mod_atom fun_atom bargs args ins takes w ≠ ok (.Left t a, ar', ps', w') := by
  intro h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row at h
  by_cases hnp : ps.next_pair ≥ px.pairs.len
  · rw [if_pos hnp] at h; exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg hnp] at h
  by_cases hnb : ps.next_bar ≥ ps.bars.len
  · rw [if_pos hnb] at h; exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg hnb] at h
  bindv h as ⟨ts, ss⟩  with htmp1
  bindv h as b  with htmp2
  bindv h as imm_empty  with htmp3
  by_cases hts : (ts != b.step) = true
  · rw [if_pos hts] at h; exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg hts] at h
  by_cases hss : (ss != ps.step) = true
  · rw [if_pos hss] at h; exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg hss] at h
  by_cases hop : (b.op != BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY) = true
  · rw [if_pos hop] at h; exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg hop] at h
  cases himm : imm_empty
  · rw [if_neg (by simp [himm])] at h; exact absurd (Result.ok_injective h) (by simp)
  rw [if_pos (by simp [himm])] at h
  bindv h as i3  with htmp4
  by_cases hlen : (b.args.len != i3) = true
  · rw [if_pos hlen] at h; exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg hlen] at h
  bindv h as _  with htmp5
  bindv h as ⟨m_want, ar1⟩  with htmp6
  bindv h as _  with htmp7
  bindv h as ⟨f_want, ar2⟩  with htmp8
  have h : (if ar2.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE, ar2, ps, w)
    else do
      let m_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 0#usize
      let f_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 1#usize
      if (m_got != m_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else if (f_got != f_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else do
        let (ar3, work1, ok1) ← BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row_loop
          ar2 f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs w b.epoch true 0#usize
        if ok1 = true then do
          let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
          let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
          let i6 ← ps.next_bar + 1#usize
          let i7 ← ps.next_pair + 1#usize
          let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
          if ar4.overflow = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else if (s.defs.len != res.len) = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else do
            let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
            if b2 = true then do
              let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
              let i11 ← lift (UScalar.cast .Usize dst)
              let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
                { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
            else
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
                ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar3, ps, work1)) = _ := h
  by_cases hov2 : ar2.overflow = true
  · rw [if_pos hov2] at h; exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg hov2] at h
  bindv h as m_got with htmp9
  bindv h as f_got with htmp10
  by_cases hm : (m_got != m_want) = true
  · rw [if_pos hm] at h; exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg hm] at h
  by_cases hf : (f_got != f_want) = true
  · rw [if_pos hf] at h; exact absurd (Result.ok_injective h) (by simp)
  rw [if_neg hf] at h
  bindv h as ⟨ar3, work1, ok1⟩  with htmp11
  have h : (if ok1 = true then do
      let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
      let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
      let i6 ← ps.next_bar + 1#usize
      let i7 ← ps.next_pair + 1#usize
      let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
      if ar4.overflow = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else if (s.defs.len != res.len) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else do
        let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
        if b2 = true then do
          let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
          let i11 ← lift (UScalar.cast .Usize dst)
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
            { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar3, ps, work1)) = _ := h
  by_cases hok1 : ok1 = true
  · rw [if_pos hok1] at h
    bindv h as b1  with htmp12
    bindv h as res  with htmp13
    bindv h as i6  with htmp14
    bindv h as i7  with htmp15
    bindv h as ⟨s, ar4⟩  with htmp16
    have h : (if ar4.overflow = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else if (s.defs.len != res.len) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else do
        let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
        if b2 = true then do
          let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
          let i11 ← lift (UScalar.cast .Usize dst)
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
            { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar4, { ps with next_bar := i6, next_pair := i7 }, work1)) = _ := h
    by_cases hov4 : ar4.overflow = true
    · rw [if_pos hov4] at h; exact absurd (Result.ok_injective h) (by simp)
    rw [if_neg hov4] at h
    by_cases hdl : (s.defs.len != res.len) = true
    · rw [if_pos hdl] at h; exact absurd (Result.ok_injective h) (by simp)
    rw [if_neg hdl] at h
    bindv h as b2  with htmp17
    by_cases hb2 : b2 = true
    · rw [if_pos hb2] at h
      bindv h as _  with htmp18
      bindv h as _  with htmp19
      bindv h as ⟨_, _⟩  with htmp20
      exact absurd (Result.ok_injective h) (by simp)
    rw [if_neg hb2] at h; exact absurd (Result.ok_injective h) (by simp)
  · rw [if_neg hok1] at h; exact absurd (Result.ok_injective h) (by simp)

/-- **A row that left the block ran the row tail**, from the row's walk state. -/
theorem src_row_tail_left {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {takes : Bool}
    {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k takes w = ok (.Left t a, ar', ps', w')) :
    ∃ ins args ar1, BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args takes w = ok (.Left t a, ar', ps', w') := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row at h
  bindv h as blk with hb
  bindv h as ins with hi
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  bad_if ar1.overflow as hov1 in h
  bindv h as b1 with hb1
  bad_if b1 as hb1f in h
  refine ⟨ins, args, ar1, ?_⟩
  clear hi hu hs hb1
  cases ins
  case CallBif x0 x1 x2 x3 x4 =>
    cases takes
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : ps.next_bar < ps.bars.len
      · rw [if_pos hlt] at h
        bindv h as b2  with htmp21
        by_cases hop : b2.op = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY
        · rw [if_pos hop] at h
          bindv h as i1  with htmp22
          by_cases he : i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE
          · rw [if_pos he] at h
            exact absurd h call_bif_apply_row_ne_left
          · rw [if_neg he] at h
            bindv h as hk with hhk
            cases hkb : hk
            · exact absurd (iteB_f hkb h) (fun e => by have e' := Result.ok_injective e; simp at e')
            · exact iteB_t hkb h
        · rw [if_neg hop] at h
          bindv h as hk with hhk
          cases hkb : hk
          · exact absurd (iteB_f hkb h) (fun e => by have e' := Result.ok_injective e; simp at e')
          · exact iteB_t hkb h
      · rw [if_neg hlt] at h
        bindv h as hk with hhk
        cases hkb : hk
        · exact absurd (iteB_f hkb h) (fun e => by have e' := Result.ok_injective e; simp at e')
        · exact iteB_t hkb h
    · simp only [↓reduceIte] at h
      bindv h as hk with hhk
      cases hkb : hk
      · exact absurd (iteB_f hkb h) (fun e => by have e' := Result.ok_injective e; simp at e')
      · exact iteB_t hkb h
  all_goals exact h

/-- **Only the taken failure row leaves the block.** -/
theorem src_row_not_left {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64} {t : U32} {a : alloc.vec.Vec U32} :
    BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w ≠ ok (.Left t a, ar', ps', w') := by
  intro h
  obtain ⟨_, _, _, h⟩ := src_row_tail_left h
  exact srcTail_not_left h

/-- `prim_bo_row` returning `RowOut.Left` keeps `next_pair`, `next_bar`, and `RowHeld`. -/
private theorem prim_bo_row_left_held {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (ssa.ValId × U32)} {res : Slice U32} {handler t : U32} {a : alloc.vec.Vec U32}
    {work w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row ar ps px defs res handler true work =
      ok (.Left t a, ar', ps', w')) :
    ps'.next_pair = ps.next_pair ∧ ps'.next_bar = ps.next_bar ∧ RowHeld ps' = RowHeld ps := by
  have hclr : ∀ (p0 p1 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (d0 : Usize),
      BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop p0 defs d0 = ok p1 →
      p1.next_pair = p0.next_pair ∧ p1.next_bar = p0.next_bar ∧ RowHeld p1 = RowHeld p0 := by
    intro p0 p1 d0 hl
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize =>
        x.1.next_pair = p0.next_pair ∧ x.1.next_bar = p0.next_bar ∧ RowHeld x.1 = RowHeld p0)
      (fun y : BeamcCore.CertCheck.certcheck_mach.path_check.P =>
        y.next_pair = p0.next_pair ∧ y.next_bar = p0.next_bar ∧ RowHeld y = RowHeld p0)
      ?_ ?_ (p0, d0) p1 ⟨rfl, rfl, rfl⟩ hl
    · rintro ⟨p, d⟩ x' inv step
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body at step
      dsimp only at step inv
      split at step
      · obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨u, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨v, v1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨d1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases ControlFlow.cont.inj (Result.ok_injective step)
        exact inv
      · cases Result.ok_injective step
    · rintro ⟨p, d⟩ y inv step
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body at step
      dsimp only at step inv
      split at step
      · obtain ⟨⟨vi, _⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨u, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨v, v1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨d1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases ControlFlow.done.inj (Result.ok_injective step)
        exact inv
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  · obtain ⟨⟨zero, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨raised, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar2.overflow = true then _ else _) = _ at h
    split at h
    · exact absurd (Result.ok_injective h) (by simp)
    · obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨n1, hp1⟩ := next_dec_shape hnd
      have e1 : ps1.next_pair = ps.next_pair ∧ ps1.next_bar = ps.next_bar ∧ RowHeld ps1 = RowHeld ps := by
        rw [hp1]; exact ⟨rfl, rfl, rfl⟩
      cases o with
      | none => exact absurd (Result.ok_injective h) (by simp)
      | some x =>
        obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨⟨j, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          change (if ar3.overflow = true then _ else _) = _ at h
          split at h
          · exact absurd (Result.ok_injective h) (by simp)
          · split at h
            · simp only [↓reduceIte] at h
              obtain ⟨s, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              split at h
              · obtain ⟨ps2, hcl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                have e := Result.ok_injective h
                simp only [Prod.mk.injEq] at e
                obtain ⟨-, -, rfl, -⟩ := e
                obtain ⟨ha, hb, hc⟩ := hclr ps1 ps2 0#usize hcl
                exact ⟨ha.trans e1.1, hb.trans e1.2.1, hc.trans e1.2.2⟩
              · exact absurd (Result.ok_injective h) (by simp)
            · exact absurd (Result.ok_injective h) (by simp)
        · exact absurd (Result.ok_injective h) (by simp)

/-- **The taken failure row consumes no pair**, or it is a `CallBif` whose exception check decided it
raised (U1), which consumes one. -/
theorem src_taken_keep {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w')) :
    Kept ps ps' ∨ (ps'.next_pair.val = ps.next_pair.val + 1 ∧ ps'.next_bar.val = ps.next_bar.val + 1 ∧
      RowHeld ps' = RowHeld ps) := by
  obtain ⟨blk, ins, uses, args, ar1', -, -, -, -, -, -, -, s3, ar2, -, -, tk, -⟩ := src_row_taken h
  rcases tk with tk | tk | tk
  · obtain ⟨-, vi, i1, d, ps2, -, hnd, -, -, -, _, -, rfl⟩ := tk
    obtain ⟨n', rfl⟩ := next_dec_shape hnd
    exact .inl rfl
  · have h1 := takenExc_next tk
    obtain ⟨-, -, key, r, ar3, ps1, w1, ps2, -, hp, -, -, -, hex, ⟨⟨env, rd, rfl⟩, -⟩⟩ := tk
    obtain ⟨h2, h3⟩ := pair_barrier_next_bar hp
    obtain ⟨n, rfl⟩ := exc_decide_shape hex
    exact .inr ⟨h1, h2, h3⟩
  · obtain ⟨-, -, key, r, ar3, ps1, w1, -, hp, -, hbo⟩ := tk
    have h2 : ps'.next_pair = ps1.next_pair ∧ ps'.next_bar = ps1.next_bar ∧ RowHeld ps' = RowHeld ps1 := by
      rcases hbo with ⟨-, hbo⟩ | ⟨-, hbo⟩
      · exact prim_bo_row_left_held hbo
      · unfold BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row at hbo
        dsimp only at hbo
        by_cases hlen : (r.deref.len != 1#usize) = true
        · rw [if_pos hlen] at hbo; exact absurd (Result.ok_injective hbo) (by simp)
        · rw [if_neg hlen] at hbo
          obtain ⟨i1, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i2, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨⟨atom_true, ar1⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i3, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨i4, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          obtain ⟨⟨failed, ar2⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
          change (if ar2.overflow = true then _ else _) = _ at hbo
          split at hbo
          · exact absurd (Result.ok_injective hbo) (by simp)
          · obtain ⟨⟨o, ps1d⟩, hnd, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
            obtain ⟨n1, hp1⟩ := next_dec_shape hnd
            cases o with
            | none => exact absurd (Result.ok_injective hbo) (by simp)
            | some x =>
              obtain ⟨b, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
              split at hbo
              · obtain ⟨⟨j, ar3d, w1d⟩, -, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                change (if ar3d.overflow = true then _ else _) = _ at hbo
                split at hbo
                · exact absurd (Result.ok_injective hbo) (by simp)
                · split at hbo
                  · simp only [↓reduceIte] at hbo
                    obtain ⟨ps2d, hcl, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
                    have e := Result.ok_injective hbo; simp only [Prod.mk.injEq] at e
                    have hcl_eq : ps2d.next_pair = ps1d.next_pair ∧ ps2d.next_bar = ps1d.next_bar ∧ RowHeld ps2d = RowHeld ps1d := by
                      unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs
                        BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop at hcl
                      refine BeamcProofs.Opt.Escape.loop_success _
                        (fun x => x.1.next_pair = ps1d.next_pair ∧ x.1.next_bar = ps1d.next_bar ∧ RowHeld x.1 = RowHeld ps1d)
                        (fun y => y.next_pair = ps1d.next_pair ∧ y.next_bar = ps1d.next_bar ∧ RowHeld y = RowHeld ps1d)
                        (fun x x' hx hs => ?_) (fun x y hx hs => ?_) _ _ ⟨rfl, rfl, rfl⟩ hcl
                      · rcases x with ⟨p1, d1⟩
                        change BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body s3.defs.deref p1 d1 = ok _ at hs
                        unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body at hs
                        by_cases hlt : d1 < s3.defs.deref.len
                        · replace hs := iteP_t hlt hs
                          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                          obtain ⟨⟨_, _⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                          obtain ⟨⟨_, _⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                          cases Result.ok_injective hs; exact hx
                        · replace hs := iteP_f hlt hs; cases Result.ok_injective hs
                      · rcases x with ⟨p1, d1⟩
                        change BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body s3.defs.deref p1 d1 = ok _ at hs
                        unfold BeamcCore.CertCheck.certcheck_mach.path_check.clear_defs_loop.body at hs
                        by_cases hlt : d1 < s3.defs.deref.len
                        · replace hs := iteP_t hlt hs
                          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                          obtain ⟨⟨_, _⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                          obtain ⟨⟨_, _⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
                          cases Result.ok_injective hs
                        · replace hs := iteP_f hlt hs; cases Result.ok_injective hs; exact hx
                    rw [← e.2.2.1]; obtain ⟨a1, a2, a3⟩ := hcl_eq; rw [a1, a2, a3, hp1]; exact ⟨rfl, rfl, rfl⟩
                  · exact absurd (Result.ok_injective hbo) (by simp)
              · exact absurd (Result.ok_injective hbo) (by simp)
    obtain ⟨h2a, h2b, h2c⟩ := h2
    obtain ⟨h3a, h3b⟩ := pair_barrier_next_bar hp
    have h3c := pair_barrier_next hp
    exact .inr ⟨by rw [h2a]; exact h3c, by rw [h2b]; exact h3a, h2c.trans h3b⟩

/-- The taken row, as the pairing cursors see it: like any row, they stay or both move by one. -/
theorem src_taken_cursors {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize}
    {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w')) :
    Cursors ps ps' := by
  rcases src_taken_keep h with e | ⟨h1, h2, h3⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    exact ⟨e3, .inl ⟨e1, e2⟩⟩
  · exact ⟨h3, .inr ⟨h1, h2⟩⟩

/-! ## The join rows of BRANCH-JOIN -/

theorem join_row_pair {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {ins : ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Usize × U32)} {r : Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_row ar f ps ins saved = ok (r, ar', ps', saved')) :
    Kept ps ps' := by
  have leaf : ∀ {r0 : Bool} {a0 : ssa_sym.sym.Arena} {s0 : alloc.vec.Vec (Usize × U32)},
      (ok (r0, a0, ps, s0) : Result (Bool × ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32))) =
        ok (r, ar', ps', saved') → Kept ps ps' := by
    intro r0 a0 s0 e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_row at h
  bindv h as uses with hu
  bindv h as ⟨args, ar1⟩ with hs
  cases c1 : ar1.overflow
  case true => exact leaf (iteB_t c1 h)
  replace h := iteB_f c1 h
  bindv h as b1 with hb1
  cases c2 : b1
  case true => exact leaf (iteB_t c2 h)
  replace h := iteB_f c2 h
  bindv h as b2 with hb2
  cases c3 : b2
  case true => exact leaf (iteB_t c3 h)
  replace h := iteB_f c3 h
  bindv h as ⟨s3, ar2⟩ with hq
  cases c4 : ar2.overflow
  case true => exact leaf (iteB_t c4 h)
  replace h := iteB_f c4 h
  split at h
  · cases c5 : (alloc.vec.Vec.len s3.defs != 1#usize)
    case true => exact leaf (iteB_t c5 h)
    replace h := iteB_f c5 h
    bindv h as ⟨vi, i1⟩ with hx
    by_cases c6 : i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · exact leaf (iteP_t c6 h)
    replace h := iteP_f c6 h
    bindv h as u with hu2
    by_cases c7 : u >= alloc.vec.Vec.len ps.env
    · exact leaf (iteP_t c7 h)
    replace h := iteP_f c7 h
    by_cases c8 : u >= alloc.vec.Vec.len ps.readable
    · exact leaf (iteP_t c8 h)
    replace h := iteP_f c8 h
    bindv h as i4 with hi4
    bindv h as saved1 with hsv
    bindv h as ⟨z, back⟩ with hm
    bindv h as ⟨z1, back1⟩ with hm1
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
  all_goals exact leaf h

theorem join_loop0_pair {f : ssa.SsaFunction} {t : Usize} {ar ar' : ssa_sym.sym.Arena}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {saved saved' : alloc.vec.Vec (Usize × U32)} {ok1 ok2 : Bool} {k : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types
      f.blocks f.val_types ps t saved ok1 k = ok (ar', ps', saved', ok2)) :
    Kept ps ps' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool × Usize) =>
      Kept ps st.2.1)
    (fun (r : ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × alloc.vec.Vec (Usize × U32) × Bool) =>
      Kept ps r.2.1) ?_ ?_ _ _ rfl h
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ x' I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, ex, -, -, sb, si, -, -, hj⟩ | ⟨e, -⟩
    · cases ex
      exact (join_row_pair hj).trans I1
    · cases e
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ r I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, e, -⟩ | ⟨e, -⟩
    · cases e
    · cases e
      exact I1

theorem join_loop1_pair {saved : alloc.vec.Vec (Usize × U32)} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {j : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1 ps saved j = ok ps') : Kept ps ps' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1 at h
  exact loop_keeps_field _ (fun p => (p.next_pair, p.next_bar, RowHeld p)) (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1.body saved p1 d1 = ok rr at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.join_cond_loop1.body at hs
    by_cases hlt : d1 < alloc.vec.Vec.len saved
    · replace hs := iteP_t hlt hs
      bindv hs as ⟨i1, z0⟩ with ha
      bindv hs as ⟨z, back⟩ with hm
      bindv hs as d1 with hd1
      cases Result.ok_injective hs
      rfl
    · replace hs := iteP_f hlt hs
      cases Result.ok_injective hs
      rfl) _ _ h

/-- Binding a block's parameters keeps the target's part of the record and the step counter. -/
theorem bind_params_held {f : ssa.SsaFunction} {p q : BeamcCore.CertCheck.certcheck_mach.path_check.P} {t : U32}
    {a : Slice U32} (h : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f p t a = ok (true, q)) :
    RowHeld q = RowHeld p := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params at h
  bindv h as i with hi
  bindv h as sb with hsb
  bad_if (alloc.vec.Vec.len sb.params != Slice.len a) as c1 in h
  bindv h as ps1 with hl1
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params_loop at hl1
  exact loop_keeps_field _ (fun p => RowHeld p) (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    dsimp only at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.bind_params_loop.body at hs
    by_cases hlt : d1 < alloc.vec.Vec.len sb.params
    · replace hs := iteP_t hlt hs
      bindv hs as x with hx
      bindv hs as vi with hvi
      bindv hs as i2 with hi2
      bindv hs as ⟨z, back⟩ with hm
      bindv hs as d1 with hd1
      cases Result.ok_injective hs
      rfl
    · replace hs := iteP_f hlt hs
      cases Result.ok_injective hs
      rfl) _ _ hl1

/-! ## Terminators -/

/-- `self_tail_entry` makes an edge of a tail call to the function itself only. -/
theorem self_tail_entry_edge {f : ssa.SsaFunction} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    {t : U32} {a : alloc.vec.Vec U32} (h : BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry f ts = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a)) :
    ∃ vs, ts = .TailCall f.id vs := by
  cases ts
  case TailCall callee vs =>
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry at h
    dsimp only at h
    split at h
    · rename_i hc
      exact ⟨vs, by rw [hc]⟩
    · have e := Result.ok_injective h
      simp at e
  all_goals
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry at h
    have e := Result.ok_injective h
    simp at e

/-- `is_tuple`'s decision before a `TupleArity` switch (U2) consumes no pair. -/
theorem switch_is_tuple_keep {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {ta : Bool} {b : U8} {v : U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.switch_is_tuple ar ps px ta v w = ok (b, ar', ps', w')) :
    Kept ps ps' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.switch_is_tuple at h
  cases ta
  · have e := Result.ok_injective (iteB_f (c := false) rfl h)
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
  replace h := iteB_t (c := true) rfl h
  bindv h as i with hi
  bindv h as ⟨cond, ar1⟩ with hc
  bindv h as ⟨o, ps1⟩ with hnd
  obtain ⟨n, rfl⟩ := next_dec_shape hnd
  cases o with
  | none =>
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
  | some d =>
    bindv h as ⟨jj, ar2, w1⟩ with hj
    cases jj
    · bindv h as ⟨b1, ar3, w2⟩ with hj2
      cases b1
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        rw [← e.2.2.1]
      · bindv h as dv with hdv
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        rw [← e.2.2.1]
    · bindv h as dv with hdv
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      rw [← e.2.2.1]

/-- `src_switch`'s decisions consume no pair. -/
theorem src_switch_pair {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {val : ssa.ValId}
    {kind : ssa.SwitchKind} {cases : Slice ssa.SwitchCase} {dflt : ssa.BlockId}
    {dargs : Slice ssa.ValId} {arm : U32} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_switch ar f px ps val kind cases dflt dargs arm w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w')) : Kept ps ps' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch at h
  bindv h as ta with hta
  bindv h as vi0 with hvi0
  bad_ifp vi0 >= alloc.vec.Vec.len f.val_types as cv in h
  bindv h as vt0 with hvt0
  bindv h as b10 with hb10
  bad_if b10 as cb in h
  bindv h as i with hi
  bad_ifp i > Slice.len cases as c2 in h
  bindv h as ⟨v, ar1⟩ with hv
  bad_if ar1.overflow as c3 in h
  bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as c4 in h
  bindv h as ⟨t0, art, pst, wt⟩ with ht
  bad_if art.overflow as c4b in h
  by_cases hnt : t0 = 2#u8
  · replace h := iteP_t hnt h
    by_cases hne : i != Slice.len cases
    · have e := Result.ok_injective (iteP_t hne h); simp at e
    replace h := iteP_f hne h
    bindv h as ⟨ea, ar2⟩ with hea
    bad_if ar2.overflow as c7 in h
    bindv h as b3 with hb3
    bad_if b3 as c8 in h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2.2.1]
    exact switch_is_tuple_keep ht
  replace h := iteP_f hnt h
  bindv h as last with hl
  bindv h as ⟨v1, v2, i3, b1, ps1, w1, ok1⟩ with hlp
  bad_if b1 as c5 in h
  cases c6 : ok1
  · exact absurd (iteB_f c6 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t c6 h
  bindv h as ⟨tb, targs⟩ with htg
  bindv h as ⟨ea, ar2⟩ with hea
  bad_if ar2.overflow as c7 in h
  bindv h as b3 with hb3
  bad_if b3 as c8 in h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  rw [← e.2.2.1]
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch_loop at hlp
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec ssa_sym.sym.Node × alloc.vec.Vec U32 × U32 × Bool × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 ×
      Bool × Usize) => Kept ps st.2.2.2.2.1)
    (fun (r : alloc.vec.Vec ssa_sym.sym.Node × alloc.vec.Vec U32 × U32 × Bool × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 ×
      Bool) => Kept ps r.2.2.2.2.1) ?_ ?_ _ _ (switch_is_tuple_keep ht) hlp
  · rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1⟩ x' I1 step
    dsimp only at step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch_loop.body at step
    cases k1
    · have e := Result.ok_injective (iteB_f (c := false) rfl step); simp at e
    replace step := iteB_t (c := true) rfl step
    by_cases hlt : j1 < last
    swap
    · have e := Result.ok_injective (iteP_f hlt step); simp at e
    replace step := iteP_t hlt step
    bindv step as sc with hsc
    bindv step as ⟨cd, a2⟩ with hcd
    bindv step as ⟨a3, p3, w3, o3⟩ with hmid
    bindv step as o4 with ho4
    bindv step as j2 with hj2
    cases ControlFlow.cont.inj (Result.ok_injective step)
    show Kept ps p3
    by_cases hcn : cd = BeamcCore.CertCheck.ssa_sym.sym.NONE
    · have e := Result.ok_injective (iteP_t hcn hmid)
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]; exact I1
    replace hmid := iteP_f hcn hmid
    bindv hmid as ⟨od, p2⟩ with hnd
    obtain ⟨n, rfl⟩ := next_dec_shape hnd
    cases od with
    | none =>
      have e := Result.ok_injective hmid
      simp only [Prod.mk.injEq] at e
      rw [← e.2.1]; exact I1
    | some d =>
      bindv hmid as ⟨jj, a4, w4⟩ with hjs
      cases jj
      · simp only [Bool.false_eq_true, ↓reduceIte] at hmid
        bindv hmid as ⟨a5, w5, b5⟩ with h5
        have e := Result.ok_injective hmid
        simp only [Prod.mk.injEq] at e
        rw [← e.2.1]; exact I1
      · simp only [↓reduceIte] at hmid
        bindv hmid as dv with hdv
        have e := Result.ok_injective hmid
        simp only [Prod.mk.injEq] at e
        rw [← e.2.1]; exact I1
  · rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1⟩ r I1 step
    dsimp only at step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_switch_loop.body at step
    cases k1
    · cases ControlFlow.done.inj (Result.ok_injective (iteB_f (c := false) rfl step)); exact I1
    replace step := iteB_t (c := true) rfl step
    by_cases hlt : j1 < last
    swap
    · cases ControlFlow.done.inj (Result.ok_injective (iteP_f hlt step)); exact I1
    replace step := iteP_t hlt step
    bindv step as sc with hsc
    bindv step as ⟨cd, a2⟩ with hcd
    bindv step as ⟨a3, p3, w3, o3⟩ with hmid
    bindv step as o4 with ho4
    bindv step as j2 with hj2
    have e := Result.ok_injective step
    simp at e

/-- **An edge out of a block**: a `Jump`, a `Branch`, a `Switch`, or a self tail call; no pair is
consumed. -/
theorem src_term_edge {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {blk : ssa.SsaBlock}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) :
    Kept ps ps' ∧
      (((∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2) ∨
        (∃ val kind cases dflt dargs, blk.term = .Switch val kind cases dflt dargs) ∨
        ∃ args, blk.term = .TailCallDirect f.id args) := by
  by_cases hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2
  · refine ⟨?_, .inl hj⟩
    obtain ⟨uses, ops, ar1, cond, edges, hu, hs, nov1, hn, hts, e, he, het, hav, hcase⟩ :=
      src_term_goto h hb hj
    rcases hcase with ⟨-, -, rfl, -⟩ | ⟨-, -, d, ps1, hnd, -, -, _, -, rfl⟩ |
        ⟨-, -, d, ps1, ar2, w1, ar3, w2, hnd, -, -, -, -, hbj, -⟩
    · rfl
    · obtain ⟨n, rfl⟩ := next_dec_shape hnd
      rfl
    · obtain ⟨n, rfl⟩ := next_dec_shape hnd
      obtain ⟨-, c2, arJ, hjc, hc2, -⟩ := branch_join_step_join hbj
      obtain ⟨t', arL, psL, saved, uses', ops', hl0, -, -, -, hl1⟩ := join_cond_some hjc hc2
      have h0 := join_loop0_pair (f := f) hl0
      have h1 := join_loop1_pair hl1
      exact h1.trans h0
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, hu, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h4 := iteB_f hov h3
  obtain ⟨b1, hb1, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h6 := iteB_f hb1f h5
  rw [eb] at h6 hu
  generalize blk.term = tm at h6 hu hj ⊢
  cases tm
  case Jump d a => exact absurd (.inl ⟨d, a, rfl⟩) hj
  case Branch c t1 a1 t2 a2 => exact absurd (.inr ⟨c, t1, a1, t2, a2, rfl⟩) hj
  case Switch val kind cases dflt dargs =>
    exact ⟨src_switch_pair h6, .inr (.inl ⟨_, _, _, _, _, rfl⟩)⟩
  case TailCallBif m fn args =>
    exfalso
    bad_if (arm != 0#u32) as c1 in h6
    bindv h6 as b2 with hb2
    bindv h6 as ⟨op1, imm1, v1⟩ with hpair
    bindv h6 as ⟨paired, ar2, ps1, w1⟩ with hpb
    bad_if ar2.overflow as c3 in h6
    cases paired with
    | none => have e := Result.ok_injective h6; simp at e
    | some res =>
      by_cases c4 : alloc.vec.Vec.len res = 1#usize
      · replace h6 := iteP_t c4 h6
        bindv h6 as i4 with hi4
        bindv h6 as vs with hvs
        have e := Result.ok_injective h6; simp at e
      · have e := Result.ok_injective (iteP_f c4 h6); simp at e
  case TailCallApply m fn args =>
    exfalso
    bindv h6 as v with hv
    rcases src_tail_apply_out h6 with ⟨e, he⟩ | ⟨-, ts, _, _, he, -⟩ <;> cases he
  case TailCallFun fn args =>
    exfalso
    bindv h6 as v with hv
    rcases src_tail_apply_out h6 with ⟨e, he⟩ | ⟨-, ts, _, _, he, -⟩ <;> cases he
  all_goals
    obtain ⟨ts0, hts, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h6
    have heq := term_sym_eq hts
    cases ts0
    all_goals first
      | (simp [absTermSym, termSym] at heq; done)
      | (have e := Result.ok_injective h7; simp at e; done)
      | (cases ha : (arm != 0#u32)
         · replace h7 := iteB_f ha h7
           obtain ⟨so, hso, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
           have e := Result.ok_injective h8
           simp only [Prod.mk.injEq] at e
           obtain ⟨rfl, -, rfl, -⟩ := e
           obtain ⟨vs, hvs⟩ := self_tail_entry_edge hso
           first
             | (cases hvs; done)
             | (cases hvs
                have h0 := congrArg (fun x => match x with | TermSym.tailCall c _ => c | _ => 0) heq
                simp only [absTermSym, termSym] at h0
                exact ⟨rfl, .inr (.inr ⟨_, congrArg (fun x => ssa.SsaTerm.TailCallDirect x _)
                  (UScalar.eq_of_val_eq h0.symm)⟩)⟩)
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)
      | (cases ha : (arm != 0#u32)
         · replace h7 := iteB_f ha h7
           cases hl : (alloc.vec.Vec.len ops != 1#usize)
           · replace h7 := iteB_f hl h7
             obtain ⟨i1, hi1, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
             have e := Result.ok_injective h8; simp at e
           · have e := Result.ok_injective (iteB_t hl h7); simp at e
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)
      | (cases ha : (arm != 0#u32)
         · have e := Result.ok_injective (iteB_f ha h7); simp at e
         · have e := Result.ok_injective (iteB_t ha h7); simp at e)

/-- **An accepted terminator consumes no pair, or leaves by a barrier (`LeftTerm`), which consumes one.** -/
theorem src_term_pair {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize} {arm : U32} {w w' : U64}
    {o : BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut} {blk : ssa.SsaBlock}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w = ok (o, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (nb : ∀ x, o ≠ .Bad x) :
    Kept ps ps' ∨
      (ps'.next_pair.val = ps.next_pair.val + 1 ∧ ps'.next_bar.val = ps.next_bar.val + 1 ∧
        RowHeld ps' = RowHeld ps ∧ (∃ ts, o = .Exit ts) ∧
        LeftTerm blk.term) := by
  cases o with
  | Bad x => exact absurd rfl (nb x)
  | Edge t a => exact .inl (src_term_edge h hb).1
  | Raise c r =>
    obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := src_term_raise h hb
    exact .inl rfl
  | Exit ts =>
    by_cases hbif : LeftTerm blk.term
    · obtain ⟨ar1, _, _, _, res, r, hpb, -⟩ := src_term_left h hb hbif
      exact .inr ⟨pair_barrier_next hpb, (pair_barrier_next_bar hpb).1,
        (pair_barrier_next_bar hpb).2, ⟨ts, rfl⟩, hbif⟩
    · obtain ⟨-, -, -, -, -, -, -, rfl, -⟩ := src_term_exit h hb hbif
      exact .inl rfl

end BeamcProofs.SsaSym.Ext
