import BeamcProofs.RouteB.Checker.Rule6Args
import BeamcProofs.RouteB.Checker.DeriveFrame
import BeamcProofs.RouteB.Checker.ExitFrame
import BeamcProofs.CertCheck.InstrSymGrows
import BeamcProofs.SsaSym.SrcRowBarrier

/-!
# The src walk only grows the arena (EVENT-STEP; LV)

`gt_src_row` / `gt_src_term`: a src row and a src terminator, whatever they answer, extend the arena
(`ArenaFrame.Fr`). So every arena of an accepted src walk is a prefix of its last one.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.SrcFrame

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.ArenaFrame
open BeamcProofs.RouteB.Checker.JustifiesFrame
open BeamcProofs.RouteB.Checker.Rule6Args (gt_src_val gt_arg_ok)
open BeamcProofs.SsaSym.Ext (iteB_f iteB_t)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## The callees -/

theorem gt_instr_sym {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : Slice Std.U32} :
    GT ar (certcheck_mach.path_check.instr_sym ar f ins args) (fun x => x.2) := by
  rintro ⟨r, ar'⟩ h
  have g := BeamcProofs.CertCheck.StartGrows.instrSym_grows h
  exact Fr.of_grows ⟨g.1, g.2⟩

theorem gt_syms_loop {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {vs : Slice BeamcCore.Opt.ssa.ValId} {out : alloc.vec.Vec Std.U32} {i : Std.Usize} :
    GT ar (certcheck_mach.path_check.syms_loop ar f ps vs out i) (fun x => x.2) := by
  have j0 := @gt_src_val
  unfold certcheck_mach.path_check.syms_loop
  refine gt_loop (ga := fun (x : Arena × alloc.vec.Vec Std.U32 × Std.Usize) => x.1)
    (gb := fun (y : alloc.vec.Vec Std.U32 × Arena) => y.2) _ ?_ (ar, out, i)
  rintro ⟨ar1, o1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.syms_loop.body
  kcrawl

theorem gt_syms {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {vs : Slice BeamcCore.Opt.ssa.ValId} :
    GT ar (certcheck_mach.path_check.syms ar f ps vs) (fun x => x.2) := gt_syms_loop

theorem gt_just {ar : Arena} {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {d : BeamcCore.Opt.certfmt.Decision} {cond : Std.U32} {holds : Bool} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.justifies ar ps px d cond holds work) (fun x => x.2.1) :=
  (gtw_justifies (fun s f c => gtw_derive_decision ar ps px s f c cond holds work)).gt

theorem gt_bar_args_ok {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {vs : Slice BeamcCore.Opt.ssa.ValId} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.bar_args_ok ar f ps vs work) (fun x => x.2.1) := by
  have j0 := @gt_arg_ok
  unfold certcheck_mach.path_check.bar_args_ok
  refine gt_bind_pure (fun b _ => ?_)
  unfold certcheck_mach.path_check.bar_args_ok_loop
  refine gt_loop (ga := fun (x : Arena × Std.U64 × Bool × Std.Usize) => x.1)
    (gb := fun (y : Bool × Arena × Std.U64) => y.2.1) _ ?_ (ar, work, true, 0#usize)
  rintro ⟨ar1, w1, b1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.bar_args_ok_loop.body
  kcrawl

theorem gt_pair_barrier {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.pair_barrier ar f px ps key work) (fun x => x.2.1) := by
  have j0 := @gt_bar_args_ok
  unfold certcheck_mach.path_check.pair_barrier
  kcrawl

/-- The exception check's decision (U1) only grows the arena. -/
theorem gt_exc_decide {ar : Arena} {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {res : Slice Std.U32} {handler : Std.U32} {takes : Bool} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.exc_decide ar ps px res handler takes work) (fun x => x.2.1) := by
  have j1 := @gt_just
  unfold certcheck_mach.path_check.exc_decide
  kcrawl

/-- The exception check of a row that goes on, too. -/
theorem gt_exc_next {px : BeamcCore.Opt.certfmt.PathExt} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    {r : alloc.vec.Vec Std.U32} {ar3 ar4 : Arena} {ps1 ps2 : certcheck_mach.path_check.P} {w1 w2 : Std.U64}
    (h : BeamcProofs.SsaSym.Ext.ExcNext px s3 r ar3 ps1 w1 ar4 ps2 w2) : Fr ar3 ar4 := by
  obtain ⟨_, -, h⟩ := h
  exact gt_exc_decide _ h

/-- A node of the arena at the pair is there after the exception check. -/
theorem node_exc_next {px : BeamcCore.Opt.certfmt.PathExt} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    {r : alloc.vec.Vec Std.U32} {ar3 ar4 : Arena} {ps1 ps2 : certcheck_mach.path_check.P} {w1 w2 : Std.U64}
    (h : BeamcProofs.SsaSym.Ext.ExcNext px s3 r ar3 ps1 w1 ar4 ps2 w2) (nov : ar4.overflow = false)
    (bd : (BeamcProofs.SsaSym.Ext.absArena ar4).length < BeamcProofs.SsaSym.NONE) {x : Nat}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} (g : ar3.nodes.val[x]? = some n) : ar4.nodes.val[x]? = some n :=
  BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.SsaSym.Ext.ext_prefix ((gt_exc_next h).2 nov bd)) g

/-! ## Rows -/

theorem gt_join_row {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {saved : alloc.vec.Vec (Std.Usize × Std.U32)} :
    GT ar (certcheck_mach.path_check.join_row ar f ps ins saved) (fun x => x.2.1) := by
  have j0 := @gt_instr_sym
  have j1 := @gt_syms_loop
  unfold certcheck_mach.path_check.join_row
  kcrawl

theorem gt_bs_start_bo_row {ar : Arena} {ps : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Slice Std.U32} {handler : Std.U32} {takes : Bool} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.bs_start_bo_row ar ps px defs res handler takes work) (fun x => x.2.1) := by
  have j1 := @gt_just
  unfold certcheck_mach.path_check.bs_start_bo_row
  kcrawl

theorem gt_prim_bo_row {ar : Arena} {ps : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    {res : Slice Std.U32} {handler : Std.U32} {takes : Bool} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.prim_bo_row ar ps px defs res handler takes work) (fun x => x.2.1) := by
  have j1 := @gt_just
  unfold certcheck_mach.path_check.prim_bo_row
  kcrawl

set_option maxHeartbeats 2000000 in
theorem gt_srcTail {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {args : alloc.vec.Vec Std.U32} {takes : Bool} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.srcTail ar f px ps ins args takes work) (fun x => x.2.1) := by
  have j0 := @gt_instr_sym
  have j1 := @gt_just
  have j2 := @gt_pair_barrier
  have j3 := @gt_exc_decide
  have j4 := @gt_prim_bo_row
  have j5 := @gt_bs_start_bo_row
  unfold certcheck_mach.path_check.srcTail
  kcrawl

theorem gt_call_bif_apply_row_loop {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {v : alloc.vec.Vec Std.U32} {v1 : alloc.vec.Vec Bool} {l : certcheck_word.Lits}
    {v2 : alloc.vec.Vec (Std.U32 × Std.U32 × Bool × Std.U32)}
    {v3 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec (Std.U32 × Bool)))}
    {v4 : alloc.vec.Vec certcheck_mach.path_check.Bar}
    {i i1 i2 : Std.Usize} {i3 i4 : Std.U32}
    {v5 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.Usize)}
    {v6 : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)}
    {i5 i6 : Std.U32} {i7 : Std.I64}
    {v7 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U32))}
    {v8 : alloc.vec.Vec (Std.U32 × Bool)} {v9 v10 : alloc.vec.Vec Std.U32} {slo shi : Std.I64}
    {v11 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U32))}
    {v12 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)}
    {v13 : alloc.vec.Vec certcheck_mach.Past}
    {v14 : alloc.vec.Vec (Std.U32 × Std.U32)}
    {v15 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U64))}
    {v16 : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    {v17 : alloc.vec.Vec (Std.U32 × Std.U32)}
    {bargs : Slice BeamcCore.Opt.ssa.ValId} {work : Std.U64} {epoch : Std.U32}
    {ok1 : Bool} {i8 : Std.Usize} :
    GT ar (certcheck_mach.path_check.call_bif_apply_row_loop
      ar f v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7 v7 v8 v9 v10 slo shi v11 v12 v13 v14 v15 v16 v17
      bargs work epoch ok1 i8) (fun x => x.1) := by
  have j0 := @gt_arg_ok
  unfold certcheck_mach.path_check.call_bif_apply_row_loop
  refine gt_loop (ga := fun (x : Arena × Std.U64 × Bool × Std.Usize) => x.1)
    (gb := fun (y : Arena × Std.U64 × Bool) => y.1) _ ?_ (ar, work, ok1, i8)
  rintro ⟨ar1, w1, o1, k1⟩
  dsimp only
  unfold certcheck_mach.path_check.call_bif_apply_row_loop.body
  kcrawl

set_option maxHeartbeats 2000000 in
theorem gt_call_bif_apply_row {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps : certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {mod_atom fun_atom : Std.U32}
    {bargs : Slice BeamcCore.Opt.ssa.ValId} {args : Slice Std.U32}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {takes : Bool} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst mod_atom fun_atom bargs args ins takes work) (fun x => x.2.1) := by
  have j0 := @gt_imm
  have j1 := @gt_call_bif_apply_row_loop
  have j2 := @gt_instr_sym
  unfold certcheck_mach.path_check.call_bif_apply_row
  kcrawl

/-- **A src row only grows the arena.** -/
theorem gt_src_row {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {b k : Std.Usize} {takes : Bool} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.src_row ar f px ps b k takes work) (fun x => x.2.1) := by
  intro x h
  unfold certcheck_mach.path_check.src_row at h
  obtain ⟨blk, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ins, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨uses, hu, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨args, ar1⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have g1 : Fr ar ar1 := gt_syms _ hs
  cases c1 : ar1.overflow
  case true =>
    have e := Result.ok_injective (iteB_t c1 h)
    subst e; exact g1
  replace h := iteB_f c1 h
  obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases c2 : b1
  case true =>
    have e := Result.ok_injective (iteB_t c2 h)
    subst e; exact g1
  replace h := iteB_f c2 h
  clear hi hu hs hb1
  cases ins
  case CallBif x0 x1 x2 x3 x4 =>
    cases takes
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : ps.next_bar < ps.bars.len
      · rw [if_pos hlt] at h
        obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        by_cases hop : b2.op = certcheck_mach.path_check.B_CALL_APPLY
        · rw [if_pos hop] at h
          obtain ⟨i1, hi1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          by_cases he : i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE
          · rw [if_pos he] at h
            exact g1.trans (gt_call_bif_apply_row _ h)
          · rw [if_neg he] at h
            obtain ⟨hk, hhk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases hkb : hk
            · rw [if_neg (by simp [hkb])] at h
              have e := Result.ok_injective h
              subst e; exact g1
            · rw [if_pos hkb] at h
              obtain ⟨b4, hh4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              cases hb4 : b4
              · rw [if_neg (by simp [hb4])] at h; exact g1.trans (gt_srcTail (ar := ar1) (f := f) (px := px) (ps := ps) (args := args) (takes := false) (work := work) _ (by
                unfold certcheck_mach.path_check.srcTail
                rw [hh4, hb4]; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
                exact h))
              · rw [if_pos hb4] at h
                have e := Result.ok_injective h; subst e; exact g1
        · rw [if_neg hop] at h
          obtain ⟨hk, hhk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases hkb : hk
          · rw [if_neg (by simp [hkb])] at h
            have e := Result.ok_injective h
            subst e; exact g1
          · rw [if_pos hkb] at h
            obtain ⟨b4, hh4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases hb4 : b4
            · rw [if_neg (by simp [hb4])] at h; exact g1.trans (gt_srcTail (ar := ar1) (f := f) (px := px) (ps := ps) (args := args) (takes := false) (work := work) _ (by
                unfold certcheck_mach.path_check.srcTail
                rw [hh4, hb4]; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
                exact h))
            · rw [if_pos hb4] at h
              have e := Result.ok_injective h; subst e; exact g1
      · rw [if_neg hlt] at h
        obtain ⟨hk, hhk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases hkb : hk
        · rw [if_neg (by simp [hkb])] at h
          have e := Result.ok_injective h
          subst e; exact g1
        · rw [if_pos hkb] at h
          obtain ⟨b4, hh4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases hb4 : b4
          · rw [if_neg (by simp [hb4])] at h; exact g1.trans (gt_srcTail (ar := ar1) (f := f) (px := px) (ps := ps) (args := args) (takes := false) (work := work) _ (by
                unfold certcheck_mach.path_check.srcTail
                rw [hh4, hb4]; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
                exact h))
          · rw [if_pos hb4] at h
            have e := Result.ok_injective h; subst e; exact g1
    · simp only [↓reduceIte] at h
      obtain ⟨hk, hhk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases hkb : hk
      · rw [if_neg (by simp [hkb])] at h
        have e := Result.ok_injective h
        subst e; exact g1
      · rw [if_pos hkb] at h
        obtain ⟨b4, hh4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases hb4 : b4
        · rw [if_neg (by simp [hb4])] at h; exact g1.trans (gt_srcTail (ar := ar1) (f := f) (px := px) (ps := ps) (args := args) (takes := true) (work := work) _ (by
                unfold certcheck_mach.path_check.srcTail
                rw [hh4, hb4]; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
                exact h))
        · rw [if_pos hb4] at h
          have e := Result.ok_injective h; subst e; exact g1
  case ConstSmall x0 x1 => exact g1.trans (gt_srcTail _ h)
  case Prim x0 x1 x2 x3 =>
    have j0 := @gt_instr_sym
    have j1 := @gt_just
    have j2 := @gt_pair_barrier
    have j3 := @gt_exc_decide
    have j4 := @gt_prim_bo_row
    have j5 := @gt_bs_start_bo_row
    exact g1.trans ((by kcrawl : GT ar1 _ (fun x => x.2.1)) _ h)
  all_goals exact g1.trans (gt_srcTail (ins := _) _ h)

/-! ## Terminators -/

theorem gt_join_cond_loop0 {ar : Arena} {fi i i1 i2 cc v v1 v2 v3} {ps : certcheck_mach.path_check.P}
    {t : Std.Usize} {saved : alloc.vec.Vec (Std.Usize × Std.U32)} {ok1 : Bool} {k : Std.Usize} :
    GT ar (certcheck_mach.path_check.join_cond_loop0 ar fi i i1 i2 cc v v1 v2 v3 ps t saved ok1 k)
      (fun x => x.1) := by
  have j0 := @gt_join_row
  unfold certcheck_mach.path_check.join_cond_loop0
  refine gt_loop (ga := fun (x : Arena × certcheck_mach.path_check.P ×
      alloc.vec.Vec (Std.Usize × Std.U32) × Bool × Std.Usize) => x.1)
    (gb := fun (y : Arena × certcheck_mach.path_check.P × alloc.vec.Vec (Std.Usize × Std.U32) × Bool) =>
      y.1) _ ?_ (ar, ps, saved, ok1, k)
  rintro ⟨ar1, p1, s1, b1, k1⟩
  dsimp only
  unfold certcheck_mach.path_check.join_cond_loop0.body
  kcrawl

set_option maxHeartbeats 2000000 in
theorem gt_join_cond {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {b : Std.Usize} {edges : Slice (BeamcCore.Opt.ssa.BlockId × alloc.vec.Vec Std.U32)} :
    GT ar (certcheck_mach.path_check.join_cond ar f ps b edges) (fun x => x.2.1) := by
  have j0 := @gt_join_cond_loop0
  have j1 := @gt_syms_loop
  unfold certcheck_mach.path_check.join_cond
  kcrawl

theorem gt_branch_join_step {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {d : BeamcCore.Opt.certfmt.Decision} {b : Std.Usize}
    {edges : Slice (BeamcCore.Opt.ssa.BlockId × alloc.vec.Vec Std.U32)} {arm : Std.U32} {done1 : Bool}
    {work : Std.U64} :
    GT ar (certcheck_mach.path_check.branch_join_step ar f px ps d b edges arm done1 work)
      (fun x => x.2.1) := by
  have j0 := @gt_join_cond
  have j1 := @gt_just
  unfold certcheck_mach.path_check.branch_join_step
  kcrawl

/-- `is_tuple` before a `TupleArity` switch (U2). -/
theorem gt_switch_is_tuple {ar : Arena} {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {ta : Bool} {v : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.switch_is_tuple ar ps px ta v work) (fun x => x.2.1) := by
  have j1 := @gt_just
  unfold certcheck_mach.path_check.switch_is_tuple
  kcrawl

/-- The condition of one case (U2: `test_arity` or the exact compare). -/
theorem gt_switch_cond {ar : Arena} {ta : Bool} {v : Std.U32} {key : BeamcCore.Opt.ssa.SwitchKey} :
    GT ar (certcheck_mach.path_check.switch_cond ar ta v key) (fun x => x.2) := by
  unfold certcheck_mach.path_check.switch_cond
  kcrawl

/-- A contiguous `Small` run check only grows the arena (`wexpand` + `is_small`). -/
theorem gt_switch_small_range_taken {ar : Arena} {ps : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {d : BeamcCore.Opt.certfmt.Decision} {v : Std.U32}
    {cases : Slice BeamcCore.Opt.ssa.SwitchCase} {a : Std.Usize} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.switch_small_range_taken ar ps px d v cases a work)
      (fun x => x.2.1) := by
  have j0 := @BeamcProofs.RouteB.Checker.ArenaFrame.gt_wexpand
  have j1 := @gt_is_small
  unfold certcheck_mach.path_check.switch_small_range_taken
  kcrawl

theorem gt_src_switch_loop {ar : Arena} {px : BeamcCore.Opt.certfmt.PathExt} {ps : certcheck_mach.path_check.P}
    {cases : Slice BeamcCore.Opt.ssa.SwitchCase} {work : Std.U64} {ta : Bool} {a : Std.Usize} {v2 : Std.U32}
    {last j : Std.Usize} {ok1 : Bool} :
    GT ar (certcheck_mach.path_check.src_switch_loop ar.nodes ar.table ar.fresh ar.overflow px ps cases
      work ta a v2 ok1 last j) (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩) := by
  have j0 := @gt_switch_cond
  have j1 := @gt_just
  have j2 := @gt_switch_small_range_taken
  unfold certcheck_mach.path_check.src_switch_loop
  refine gt_loop (ga := fun (x : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 ×
      Std.U32 × Bool × certcheck_mach.path_check.P × Std.U64 × Bool × Std.Usize) =>
      (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩ : Arena))
    (gb := fun (x : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 ×
      Std.U32 × Bool × certcheck_mach.path_check.P × Std.U64 × Bool) =>
      (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩ : Arena)) _ ?_
    (ar.nodes, ar.table, ar.fresh, ar.overflow, ps, work, ok1, j)
  rintro ⟨n1, t1, f1, o1, p1, w1, k1, j1'⟩
  dsimp only
  unfold certcheck_mach.path_check.src_switch_loop.body
  kcrawl

set_option maxHeartbeats 2000000 in
theorem gt_src_switch {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {val : BeamcCore.Opt.ssa.ValId}
    {kind : BeamcCore.Opt.ssa.SwitchKind} {cases : Slice BeamcCore.Opt.ssa.SwitchCase}
    {dflt : BeamcCore.Opt.ssa.BlockId} {dargs : Slice BeamcCore.Opt.ssa.ValId} {arm : Std.U32}
    {work : Std.U64} :
    GT ar (certcheck_mach.path_check.src_switch ar f px ps val kind cases dflt dargs arm work)
      (fun x => x.2.1) := by
  have j0 := @gt_src_val
  have j1 := @gt_src_switch_loop
  have j2 := @gt_syms_loop
  have j3 := @gt_switch_is_tuple
  unfold certcheck_mach.path_check.src_switch
  kcrawl

/-- A dynamic tail apply or fun call only grows the arena. -/
theorem gt_src_tail_apply {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {op : Std.U32} {operands : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {arm : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.src_tail_apply ar f px ps op operands arm work) (fun x => x.2.1) := by
  have j4 := @gt_pair_barrier
  unfold certcheck_mach.path_check.src_tail_apply
  kcrawl

/-- `bool_val_justified` only grows the arena. -/
theorem gt_bool_val_justified {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {d : BeamcCore.Opt.certfmt.Decision}
    {cond : Std.U32} {holds : Bool} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.bool_val_justified ar f ps d cond holds work) (fun x => x.2.1) := by
  have j0 := @gt_wexpand
  have j1 := @gt_lit_says
  unfold certcheck_mach.path_check.bool_val_justified
  kcrawl

set_option maxHeartbeats 3000000 in
/-- **A src terminator only grows the arena.** -/
theorem gt_src_term {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {b : Std.Usize} {arm : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.src_term ar f px ps b arm work) (fun x => x.2.1) := by
  have j0 := @gt_syms_loop
  have j1 := @gt_just
  have j2 := @gt_branch_join_step
  have j3 := @gt_src_switch
  have j4 := @gt_pair_barrier
  have j5 := @gt_src_tail_apply
  have j6 := @gt_bool_val_justified
  unfold certcheck_mach.path_check.src_term
  kcrawl

end BeamcProofs.RouteB.Checker.SrcFrame
