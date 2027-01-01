import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.StartGrows
import BeamcProofs.CertCheck.WalkPrefix
import BeamcProofs.CertCheck.BootRun
import BeamcProofs.CertCheck.ApplyGcMem
import BeamcProofs.RouteB.Checker.SrcFrame
import BeamcProofs.RouteB.Checker.AllocFrame
import BeamcProofs.SsaSym.SrcReject
import BeamcProofs.SsaSym.SrcLanes
import BeamcProofs.RouteB.Checker.FinPre
import BeamcProofs.RouteB.Checker.EndLoc

/-!
# An accepted path only grows the arena (PATH-GROWS; LV)

`path_check.path` builds a path's start, walks the target, walks the source, and compares the two ends.
Every part of it only extends the arena (`ArenaFrame.Fr`):

* `gt_src_walk`: the source walk, whatever it answers;
* `gt_end_loc`, `gt_exit_ok`, `gt_csr_exit_ok`, `gt_raise_ok`, `gt_path_loop3`, `gt_path_loop5`: the end checks;
* `path_fr`: a whole accepted `path`, from the arena it is given to the one it returns.

`arena_facts_ok` checks only the last arena of a `check_mach` run. With `path_fr` what it says holds of the end
of each listed path (`CheckMachAll`), and with the end checks' growth of the source walk's end (`SrcToNext`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.PathGrows

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.ArenaFrame
open BeamcProofs.RouteB.Checker.JustifiesFrame
open BeamcProofs.RouteB.Checker.SrcFrame
open BeamcProofs.RouteB.Checker.AllocFrame (gt_alloc_word)
open BeamcProofs.RouteB.Checker.Rule6Args (gt_src_val gt_arg_word)
open BeamcProofs.CertCheck.CutWalk

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## Machine-side reads -/

theorem gt_fresh {ar : Arena} : GT ar (ssa_sym.sym.Arena.impl.fresh ar) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h
  have g := BeamcProofs.CertCheck.Rebuild.fresh_grow h
  exact Fr.of_grows ⟨g.1, g.2.1⟩

theorem gt_reg_get {ar : Arena} {st : certcheck_mach.MState} {r : Std.U32} :
    GT ar (certcheck_mach.reg_get ar st r) (fun x => x.2.1) := by
  have j0 := @gt_fresh
  unfold certcheck_mach.reg_get
  kcrawl

theorem gt_mem_read {ar : Arena} {st : certcheck_mach.MState} {a : Std.U32} {w : Std.U8} :
    GT ar (certcheck_mach.mem_read ar st a w) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h
  have g := BeamcProofs.CertCheck.ApplyGcMem.mem_read_grows h
  exact Fr.of_grows ⟨g.1, g.2⟩

theorem gt_loc_node {ar : Arena} {l : BeamcCore.Opt.certfmt.MachLoc} :
    GT ar (certcheck_mach.path_check.loc_node ar l) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h
  have g := BeamcProofs.CertCheck.StartGrows.locNode_grows h
  exact Fr.of_grows ⟨g.1, g.2⟩

theorem gt_const_node {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {u : Std.U32} :
    GT ar (certcheck_mach.path_check.const_node ar f u) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h
  have g := BeamcProofs.CertCheck.StartGrows.constNode_grows h
  exact Fr.of_grows ⟨g.1, g.2⟩

/-! ## The words the end checks compare -/

theorem gt_vword_at {ar : Arena} {ps : certcheck_mach.path_check.P} {v epoch : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.vword_at ar ps v epoch work) (fun x => x.2.1) := by
  have j0 := @gt_alloc_word
  unfold certcheck_mach.path_check.vword_at
  kcrawl

theorem gt_vword {ar : Arena} {ps : certcheck_mach.path_check.P} {v : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.vword ar ps v work) (fun x => x.2.1) := gt_vword_at

theorem gt_exit_word_ok {ar : Arena} {ps : certcheck_mach.path_check.P} {v got : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.exit_word_ok ar ps v got work) (fun x => x.2.1) :=
  BeamcProofs.RouteB.Checker.ExitFrame.gt_exit_word_ok

theorem gt_words_equal {ar : Arena} {ps : certcheck_mach.path_check.P} {vals words : Slice Std.U32}
    {work : Std.U64} :
    GT ar (certcheck_mach.path_check.words_equal ar ps vals words work) (fun x => x.2.1) := by
  have j0 := @gt_exit_word_ok
  unfold certcheck_mach.path_check.words_equal certcheck_mach.path_check.words_equal_loop
  dsimp only
  refine gt_loop (ga := fun (x : Arena × Std.U64 × Bool × Std.Usize) => x.1)
    (gb := fun (y : Bool × Arena × Std.U64) => y.2.1) _ ?_ (ar, work, _, 0#usize)
  rintro ⟨ar1, w1, b1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.words_equal_loop.body
  kcrawl

theorem gt_want_word {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {mng : BeamcCore.Opt.certfmt.LocMeaning} {epoch : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.want_word ar f ps mng epoch work) (fun x => x.2.1) :=
  BeamcProofs.RouteB.Checker.EndLoc.gt_want_word

/-! ## The end checks -/

theorem gt_end_want {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {mng : BeamcCore.Opt.certfmt.LocMeaning} {epoch got : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.end_want ar f ps mng epoch got work) (fun x => x.2.1) := by
  have j0 := @gt_want_word
  have j1 := @gt_src_val
  have j2 := @BeamcProofs.RouteB.Checker.MovedFrame.gt_moved_is
  unfold certcheck_mach.path_check.end_want
  kcrawl

set_option maxHeartbeats 1000000 in
theorem gt_end_loc {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {st : certcheck_mach.MState} {e : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning}
    {held : alloc.vec.Vec (Std.U32 × Std.U32)} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.end_loc ar f ps st e held work) (fun x => x.2.1) := by
  have j0 := @gt_end_want
  have j2 := @gt_loc_node
  have j3 := @gt_mem_read
  obtain ⟨l, mng⟩ := e
  unfold certcheck_mach.path_check.end_loc
  kcrawl

theorem gt_exit_ok {ar : Arena} {ps : certcheck_mach.path_check.P} {src : ssa_sym.ssa.TermSym}
    {tgt : opt_verify.seg.SegEnd} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.exit_ok ar ps src tgt work) (fun x => x.2.1) := by
  have j0 := @gt_words_equal
  unfold certcheck_mach.path_check.exit_ok
  kcrawl

theorem gt_csr_exit_ok {ar : Arena} {st : certcheck_mach.MState} {src : ssa_sym.ssa.TermSym} :
    GT ar (certcheck_mach.path_check.csr_exit_ok ar st src) (fun x => x.2.1) := by
  have j0 := @gt_reg_get
  have jl : ∀ {ar : Arena} {st : certcheck_mach.MState} {csrs : Array Std.U8 3#usize} {check ok1 : Bool}
      {i : Std.Usize}, GT ar (certcheck_mach.path_check.csr_exit_ok_loop ar st csrs check ok1 i)
        (fun x => x.1) := by
    intro ar st csrs check ok1 i
    unfold certcheck_mach.path_check.csr_exit_ok_loop
    refine gt_loop (ga := fun (x : Arena × certcheck_mach.MState × Bool × Std.Usize) => x.1)
      (gb := fun (y : Arena × certcheck_mach.MState × Bool) => y.1) _ ?_ (ar, st, ok1, i)
    rintro ⟨ar1, st1, b1, i1⟩
    dsimp only
    unfold certcheck_mach.path_check.csr_exit_ok_loop.body
    kcrawl
  unfold certcheck_mach.path_check.csr_exit_ok
  kcrawl

theorem gt_raise_ok {ar : Arena} {ps : certcheck_mach.path_check.P} {c : Std.U64} {reason : Std.U32}
    {tgt : opt_verify.seg.SegEnd} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.raise_ok ar ps c reason tgt work) (fun x => x.2.1) := by
  have j0 := @gt_words_equal
  unfold certcheck_mach.path_check.raise_ok
  kcrawl

theorem gt_path_loop3 {ar : Arena} {fi i i1 i2 cc v v1 v2 v3} {work : Std.U64}
    {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21}
    {v4 v5 l v6 v7 v8 i3 i4 i5 i6 i7 v9 v10 i8 i9 i10 v11 v12 v13 v14 sLo sHi v15 v16 v17 v18 v19 v20 v21}
    {ek : BeamcCore.Opt.certfmt.ContractExt} {held : alloc.vec.Vec (Std.U32 × Std.U32)} {code : Std.U8}
    {i11 : Std.Usize} :
    GT ar (certcheck_mach.path_check.path_loop3 ar fi i i1 i2 cc v v1 v2 v3 work s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21
      v4 v5 l v6 v7 v8 i3 i4 i5
      i6 i7 v9 v10 i8 i9 i10 v11 v12 v13 v14 sLo sHi v15 v16 v17 v18 v19 v20 v21 ek held code i11) (fun x => x.2.1) := by
  have j0 := @gt_end_loc
  unfold certcheck_mach.path_check.path_loop3
  refine gt_loop (ga := fun (x : Arena × Std.U64 ×
      alloc.vec.Vec (Std.U32 × Std.U32) × Std.U8 × Std.Usize) => x.1)
    (gb := fun (y : Std.U8 × Arena × Std.U64) => y.2.1) _ ?_ (ar, work, held, code, i11)
  rintro ⟨ar1, w1, hl1, c1, k1⟩
  dsimp only
  unfold certcheck_mach.path_check.path_loop3.body
  kcrawl

theorem gt_path_loop5 {ar : Arena} {fi i i1 i2 cc v v1 v2 v3} {work : Std.U64}
    {s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21}
    {v4 v5 l v6 v7 v8 i3 i4 i5 i6 i7 v9 v10 i8 i9 i10 v11 v12 v13 v14 sLo sHi v15 v16 v17 v18 v19 v20 v21}
    {ek : BeamcCore.Opt.certfmt.ContractExt} {held : alloc.vec.Vec (Std.U32 × Std.U32)} {code : Std.U8}
    {i11 : Std.Usize} :
    GT ar (certcheck_mach.path_check.path_loop5 ar fi i i1 i2 cc v v1 v2 v3 work s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21
      v4 v5 l v6 v7 v8 i3 i4 i5
      i6 i7 v9 v10 i8 i9 i10 v11 v12 v13 v14 sLo sHi v15 v16 v17 v18 v19 v20 v21 ek held code i11) (fun x => x.2.1) := by
  have j0 := @gt_end_loc
  unfold certcheck_mach.path_check.path_loop5
  refine gt_loop (ga := fun (x : Arena × Std.U64 ×
      alloc.vec.Vec (Std.U32 × Std.U32) × Std.U8 × Std.Usize) => x.1)
    (gb := fun (y : Std.U8 × Arena × Std.U64) => y.2.1) _ ?_ (ar, work, held, code, i11)
  rintro ⟨ar1, w1, hl1, c1, k1⟩
  dsimp only
  unfold certcheck_mach.path_check.path_loop5.body
  kcrawl

/-! ## The source walk -/

theorem gt_block_params {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {b : Std.U32} :
    GT ar (certcheck_mach.path_check.block_params ar f ps b) (fun x => x.2) := by
  have j0 := @gt_src_val
  unfold certcheck_mach.path_check.block_params
  refine gt_bind_pure (fun i _ => ?_)
  refine gt_bind_pure (fun sb _ => ?_)
  unfold certcheck_mach.path_check.block_params_loop
  refine gt_loop (ga := fun (x : Arena × alloc.vec.Vec Std.U32 × Std.Usize) => x.1)
    (gb := fun (y : alloc.vec.Vec Std.U32 × Arena) => y.2) _ ?_ (ar, alloc.vec.Vec.new Std.U32, 0#usize)
  rintro ⟨ar1, o1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.block_params_loop.body
  kcrawl

theorem gt_src_block_loop {ar : Arena} {fi i i1 i2 cc v v1 v2 v3} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {work : Std.U64} {b : Std.Usize} {fr : Std.U32} {n k : Std.Usize}
    {left : Option certcheck_mach.path_check.SrcOut} :
    GT ar (certcheck_mach.path_check.src_block_loop ar fi i i1 i2 cc v v1 v2 v3 px ps work b fr n k left)
      (fun x => x.1) := by
  have j0 := @gt_src_row
  unfold certcheck_mach.path_check.src_block_loop
  refine gt_loop (ga := fun (x : Arena × certcheck_mach.path_check.P × Std.U64 × Std.Usize ×
      Option certcheck_mach.path_check.SrcOut) => x.1)
    (gb := fun (y : Arena × certcheck_mach.path_check.P × Std.U64 ×
      Option certcheck_mach.path_check.SrcOut) => y.1) _ ?_ (ar, ps, work, k, left)
  rintro ⟨ar1, p1, w1, k1, l1⟩
  dsimp only
  unfold certcheck_mach.path_check.src_block_loop.body
  kcrawl

set_option maxHeartbeats 1000000 in
theorem gt_src_block {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps : certcheck_mach.path_check.P} {bi : Std.Usize}
    {work : Std.U64} :
    GT ar (certcheck_mach.path_check.src_block ar f px pc ps bi work) (fun x => x.2.1) := by
  have j0 := @gt_src_block_loop
  have j1 := @gt_src_term
  unfold certcheck_mach.path_check.src_block
  kcrawl

theorem gt_src_walk_loop0 {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {v v1 v2 v3 pe} {ps : certcheck_mach.path_check.P} {work : Std.U64}
    {out : certcheck_mach.path_check.SrcOut} {bi : Std.Usize} {going : Bool} :
    GT ar (certcheck_mach.path_check.src_walk_loop0 ar f px v v1 v2 v3 pe ps work out bi going)
      (fun x => x.2.1) := by
  have j0 := @gt_src_block
  unfold certcheck_mach.path_check.src_walk_loop0
  refine gt_loop (ga := fun (x : Arena × certcheck_mach.path_check.P × Std.U64 ×
      certcheck_mach.path_check.SrcOut × Std.Usize × Bool) => x.1)
    (gb := fun (y : certcheck_mach.path_check.SrcOut × Arena × certcheck_mach.path_check.P × Std.U64) =>
      y.2.1) _ ?_ (ar, ps, work, out, bi, going)
  rintro ⟨ar1, p1, w1, o1, b1, g1⟩
  dsimp only
  unfold certcheck_mach.path_check.src_walk_loop0.body
  kcrawl

theorem gt_src_walk_loop1 {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {v v1 v2 v3 pe} {ps : certcheck_mach.path_check.P} {work : Std.U64}
    {out : certcheck_mach.path_check.SrcOut} {bi : Std.Usize} {going : Bool} :
    GT ar (certcheck_mach.path_check.src_walk_loop1 ar f px v v1 v2 v3 pe ps work out bi going)
      (fun x => x.2.1) := by
  have j0 := @gt_src_block
  unfold certcheck_mach.path_check.src_walk_loop1
  refine gt_loop (ga := fun (x : Arena × certcheck_mach.path_check.P × Std.U64 ×
      certcheck_mach.path_check.SrcOut × Std.Usize × Bool) => x.1)
    (gb := fun (y : certcheck_mach.path_check.SrcOut × Arena × certcheck_mach.path_check.P × Std.U64) =>
      y.2.1) _ ?_ (ar, ps, work, out, bi, going)
  rintro ⟨ar1, p1, w1, o1, b1, g1⟩
  dsimp only
  unfold certcheck_mach.path_check.src_walk_loop1.body
  kcrawl

/-- **The source walk only grows the arena**, whatever it answers. -/
theorem gt_src_walk {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {ps : certcheck_mach.path_check.P} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.src_walk ar f cert ci px pc ps work) (fun x => x.2.1) := by
  have j0 := @gt_src_walk_loop0
  have j1 := @gt_src_walk_loop1
  have j2 := @gt_block_params
  unfold certcheck_mach.path_check.src_walk
  kcrawl

/-! ## The end of a run bounds what came before -/

theorem gt_apply {α : Type} {ar : Arena} {m : Result α} {f : α → Arena} {x : α} (h : m = ok x)
    (g : GT ar m f) : Fr ar (f x) := g x h

/-- A prefix of a typed arena is typed: a node's operands are below it, so their lanes are the same. -/
theorem typedOps_down {f : BeamcCore.Opt.ssa.SsaFunction} {A A' : BeamcProofs.SsaSym.Arena} (pre : A <+: A')
    (wf : A.WF) (bd : A'.length ≤ BeamcProofs.SsaSym.NONE) (h : BeamcProofs.SsaSym.TypedOps f A') :
    BeamcProofs.SsaSym.TypedOps f A := by
  rw [BeamcProofs.SsaSym.Ext.typedOps_iff] at h ⊢
  intro j o a b hj
  have jl : j < A.length := by
    rcases hj with hj | hj <;> exact (List.getElem?_eq_some_iff.mp hj).1
  have hj' : A'[j]? = some (BeamcProofs.SsaSym.Node.op o a b) ∨
      A'[j]? = some (BeamcProofs.SsaSym.Node.fails o a b) := by
    rwa [BeamcProofs.SsaSym.getElem?_of_prefix pre jl]
  obtain ⟨al, bl⟩ := wf j o a b hj
  refine (h j o a b hj').congr (BeamcProofs.SsaSym.Ext.laneOf_prefix pre (by omega)) ?_ Iff.rfl
  rcases bl with rfl | bl
  · rw [BeamcProofs.SsaSym.Ext.laneOf_none (A := A) (le_trans pre.length_le bd),
      BeamcProofs.SsaSym.Ext.laneOf_none (A := A') bd]
  · exact BeamcProofs.SsaSym.Ext.laneOf_prefix pre (by omega)

/-- **The arena a run grew into one with end facts** has that one's nodes. -/
theorem prefix_down {f : BeamcCore.Opt.ssa.SsaFunction} {S : Nat → Prop} {a e : Arena} (g : Fr a e)
    (h : EndFacts f S e) : a.nodes.val <+: e.nodes.val := by
  obtain ⟨fa, bd, -⟩ := h
  have hlen : (BeamcProofs.SsaSym.Ext.absArena e).length = e.nodes.val.length := by
    simp [BeamcProofs.SsaSym.Ext.absArena]
  refine BeamcProofs.SsaSym.Ext.ext_prefix (g.2 fa.2.2.1 ?_)
  rw [hlen]
  simp only [BeamcProofs.SsaSym.NONE]
  omega

/-- An arena that grew into a well formed, typed one is well formed and typed (`EndFacts`). -/
theorem endFacts_down {f : BeamcCore.Opt.ssa.SsaFunction} {S : Nat → Prop} {a e : Arena} (g : Fr a e)
    (h : EndFacts f S e) : EndFacts f S a := by
  have pre := prefix_down g h
  obtain ⟨fa, bd, ty, vu, li, hmax⟩ := h
  have hst : ∃ st : certcheck_mach.MState, certcheck_mach.MState.new = ok st := by
    unfold certcheck_mach.MState.new
    exact ⟨_, rfl⟩
  obtain ⟨st, -⟩ := hst
  have fa' : BeamcProofs.CertCheck.Walk.Facts a :=
    BeamcProofs.CertCheck.Walk.facts_back' (a := (a, st)) (b := (e, st)) ⟨pre, g.1⟩ fa
  refine ⟨fa', by have := pre.length_le; omega, typedOps_down (pre.map _)
    (BeamcProofs.RouteB.Cut.Word.finPre_of_facts fa' a (List.prefix_refl _)).2.1 ?_ ty,
    vu.of_prefix pre, li.of_prefix pre, by have := pre.length_le; omega⟩
  simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]
  omega

/-! ## A whole path -/

/-- Case on an `if` at the head of an `= ok` hypothesis without `split`. -/
local macro "isplit " h:ident : tactic =>
  `(tactic| (rw [ite_eq_iff] at $h:ident; rcases $h:ident with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩))

/-- `peel_bind` whose continuation is exposed by `change`. -/
local syntax "pb " ident (" as " rcasesPat)? (" with " ident)? : tactic

macro_rules
  | `(tactic| pb $h:ident as $p:rcasesPat with $e:ident) =>
    `(tactic| (obtain ⟨$p, $e:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))
  | `(tactic| pb $h:ident as $p:rcasesPat) =>
    `(tactic| (obtain ⟨$p, _, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))
  | `(tactic| pb $h:ident with $e:ident) =>
    `(tactic| (obtain ⟨_, $e:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))
  | `(tactic| pb $h:ident) =>
    `(tactic| (obtain ⟨_, _, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident
               try (first | change (ite _ _ _) = _ at $h:ident | change (Std.bind _ _) = _ at $h:ident)))

theorem fr_grows {a b : Arena} (g : BeamcProofs.CertCheck.AddSound.Grows a b) : Fr a b :=
  Fr.of_grows ⟨g.1, g.2⟩

set_option maxHeartbeats 3000000 in
/-- **An accepted path only grows the arena** (PATH-GROWS), from the one it is given to the one it returns. -/
theorem path_fr (gcG : GcGrows) {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert} {pi ci : Std.Usize}
    {bifs : Slice (Std.U32 × Std.U32 × Std.Usize)} {abi : certcheck_mach.path_check.Abi}
    {work : Std.U64} {a : Arena} {w : Std.U64}
    (h : certcheck_mach.path_check.path ar f segs cert pi ci bifs abi work =
      ok (opt_verify.VALID, a, w)) : Fr ar a := by
  have j0 := @gt_reg_get
  have j1 := @gt_exit_ok
  have j2 := @gt_csr_exit_ok
  have j3 := @gt_raise_ok
  have j4 := @gt_path_loop3
  have j5 := @gt_path_loop5
  unfold certcheck_mach.path_check.path at h
  pb h as pc
  pb h as px
  pb h as k
  pb h as seg
  pb h as st0
  pb h as vub
  pb h as vraw
  pb h as ⟨homes, ar1⟩ with hhomes
  pb h as ⟨alive0, ar1a⟩ with hal0
  pb h as ⟨ar2, work1, v5, v6, v7, v8, v9, mc, v10, st1, code⟩ with h1
  isplit h
  · ok_inj h; rename_i hne; simp [h.1] at hne
  rename_i hcode
  have hcode' := BeamcProofs.CertCheck.PathRank.bne_false hcode
  subst hcode'
  pb h as ⟨ar3, st2⟩ with hheap
  pb h as v11
  pb h as l
  pb h as v12
  pb h as lt
  pb h as al
  pb h as v13
  pb h as v14
  pb h as v15
  pb h as ci1
  pb h as ⟨ar40, l1⟩ with hsf
  pb h as ⟨o, ar4⟩ with hpr
  rcases o with _ | br
  · change ok _ = _ at h; ok_inj h; exact absurd h.1 BeamcProofs.SsaSym.Ext.nv_sync
  pb h as tr
  pb h as stM
  pb h as sp
  pb h as ⟨ar4s, st2s, ps0⟩ with hasp
  pb h as startBlk
  pb h as smf
  pb h as ⟨ar5, work2, pc1, st3, code1, ps, cur, tend⟩ with hloop
  isplit h
  · ok_inj h; rename_i hne; simp [h.1] at hne
  rename_i hcode1
  have hcode1' := BeamcProofs.CertCheck.PathRank.bne_false hcode1
  subst hcode1'
  pb h as i5
  isplit h
  · ok_inj h; exact absurd h.1 BeamcProofs.SsaSym.Ext.nv_sync
  pb h as v16
  pb h as ⟨ar7, stH, hpv⟩ with hh1
  pb h as ⟨stH2, hp0⟩
  pb h as ⟨stH3, rm⟩
  pb h as mv
  pb h as pst
  pb h as ⟨fo, ar8, ps1, work3⟩ with hsrc
  -- the start
  have g1 : Fr ar ar1 := fr_grows (BeamcProofs.CertCheck.BootRun.csr_home_nodes_grows hhomes)
  have g2 : Fr ar1 ar1a := fr_grows (BeamcProofs.CertCheck.AliveStart.startAlive_named hal0).1
  have g3 : Fr ar1a ar2 := fr_grows (BeamcProofs.CertCheck.StartGrows.pathLoop0_grows h1)
  have g4 : Fr ar2 ar3 := by
    refine gt_apply (f := fun x => x.1) hheap ?_
    kcrawl
  have g5 : Fr ar3 ar40 := fr_grows (BeamcProofs.CertCheck.StartGrows.startFacts_grows hsf)
  have g6 : Fr ar40 ar4 := fr_grows (paired_results_grow hpr)
  have g6s : Fr ar4 ar4s := by
    unfold certcheck_mach.path_check.apply_src_projs at hasp
    obtain ⟨⟨_, _, _⟩, hl', hasp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hasp
    have e' := Result.ok_injective hasp
    simp only [Prod.mk.injEq] at e'; obtain ⟨rfl, -, -⟩ := e'
    unfold certcheck_mach.path_check.apply_src_projs_loop at hl'
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y => Fr ar4 y.1) (fun y => Fr ar4 y.1) ?_ ?_ _ _ (.refl _) hl'
    · rintro ⟨a', s', ws', kl', i'⟩ x' hfr step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
      dsimp only at step
      split at step
      · pb step as p
        pb step as ⟨a1', s1', ws1, kl1⟩ with hbr
        pb step as i1'
        ok_inj step; subst step
        split at hbr
        · pb hbr as bk
          pb hbr as ⟨s2', w1'⟩
          change (if (w1' != ssa_sym.sym.NONE) = true then _ else _) = ok (a1', s1', ws1, kl1) at hbr
          split at hbr
          · pb hbr as b'; pb hbr as v3'; pb hbr as b1'
            pb hbr as v4'; pb hbr as v5'; pb hbr as i1''
            obtain ⟨⟨k', a2'⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨ad', a3'⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨l', a4'⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            pb hbr as v6'
            have e3 := Result.ok_injective hbr
            simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3
            have h1 := fr_grows (BeamcProofs.CertCheck.AddSound.imm_grows himm)
            have haddS := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
            have h2 := Fr.of_grows ⟨haddS.1, haddS.2.1⟩
            have h3 := fr_grows (BeamcProofs.CertCheck.AddSound.intern_grows hint)
            exact ((hfr.trans h1).trans h2).trans h3
          · pb hbr as kl2
            have e3 := Result.ok_injective hbr
            simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3; exact hfr
        · have e3 := Result.ok_injective hbr
          simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3; exact hfr
      · simp at step
    · rintro ⟨a', s', ws', kl', i'⟩ y hfr step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
      dsimp only at step
      split at step
      · pb step as p; pb step as ⟨a1', s1', ws1, kl1⟩; pb step as i1'; simp at step
      · ok_inj step; subst step; exact hfr
  -- the target walk
  have g7 : Fr ar4s ar5 := by
    obtain ⟨n, stp, e, q', -, hw⟩ := path_loop1_walk hloop
    have g := walkRun_grow ⟨fun _ => 0, fun _ => 0, none, none, none⟩ gcG (barGrows gcG) hw
      (.inr fun k hk => by cases hk)
    exact Fr.of_grows ⟨g.1, g.2⟩
  -- the source walk
  have g8 : Fr ar5 ar7 := by
    refine gt_apply (f := fun x => x.1) hh1 ?_
    kcrawl
  have g9 : Fr ar7 ar8 := gt_src_walk _ hsrc
  -- the end checks
  have g10 : Fr ar8 a := by
    refine gt_apply (f := fun x => x.2.1) h ?_
    clear * - j0 j1 j2 j3 j4 j5
    kcrawl
  exact (((((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g6s).trans g7).trans g8).trans g9).trans g10

end BeamcProofs.CertCheck.PathGrows
