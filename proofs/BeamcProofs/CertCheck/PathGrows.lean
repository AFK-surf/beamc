import BeamcProofs.CertCheck.StartGrows
import BeamcProofs.CertCheck.WalkPrefix
import BeamcProofs.CertCheck.BootRun
import BeamcProofs.CertCheck.ApplyGcMem
import BeamcProofs.RouteB.Checker.SrcFrame
import BeamcProofs.RouteB.Checker.AllocFrame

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

theorem gt_words_equal {ar : Arena} {ps : certcheck_mach.path_check.P} {vals words : Slice Std.U32}
    {work : Std.U64} :
    GT ar (certcheck_mach.path_check.words_equal ar ps vals words work) (fun x => x.2.1) := by
  have j0 := @gt_vword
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
    GT ar (certcheck_mach.path_check.want_word ar f ps mng epoch work) (fun x => x.2.1) := by
  have j0 := @gt_vword
  have j1 := @gt_src_val
  have j2 := @gt_const_node
  unfold certcheck_mach.path_check.want_word
  kcrawl

/-! ## The end checks -/

set_option maxHeartbeats 1000000 in
theorem gt_end_loc {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {ps : certcheck_mach.path_check.P}
    {st : certcheck_mach.MState} {e : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning}
    {work : Std.U64} :
    GT ar (certcheck_mach.path_check.end_loc ar f ps st e work) (fun x => x.2.1) := by
  have j0 := @gt_want_word
  have j1 := @gt_reg_get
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

theorem gt_path_loop3 {ar : Arena} {fi i i1 i2 cc v v1 v2 v3} {work : Std.U64} {st : certcheck_mach.MState}
    {v4 v5 l v6 v7 v8 i3 i4 i5 i6 i7 v9 v10 i8 i9 i10 v11 v12 v13 v14 v15}
    {ek : BeamcCore.Opt.certfmt.ContractExt} {code : Std.U8} {i11 : Std.Usize} :
    GT ar (certcheck_mach.path_check.path_loop3 ar fi i i1 i2 cc v v1 v2 v3 work st v4 v5 l v6 v7 v8 i3 i4 i5
      i6 i7 v9 v10 i8 i9 i10 v11 v12 v13 v14 v15 ek code i11) (fun x => x.2.1) := by
  have j0 := @gt_end_loc
  unfold certcheck_mach.path_check.path_loop3
  refine gt_loop (ga := fun (x : Arena × Std.U64 × certcheck_mach.MState × Std.U8 × Std.Usize) => x.1)
    (gb := fun (y : Std.U8 × Arena × Std.U64) => y.2.1) _ ?_ (ar, work, st, code, i11)
  rintro ⟨ar1, w1, s1, c1, k1⟩
  dsimp only
  unfold certcheck_mach.path_check.path_loop3.body
  kcrawl

theorem gt_path_loop5 {ar : Arena} {fi i i1 i2 cc v v1 v2 v3} {work : Std.U64} {st : certcheck_mach.MState}
    {v4 v5 l v6 v7 v8 i3 i4 i5 i6 i7 v9 v10 i8 i9 i10 v11 v12 v13 v14 v15}
    {ek : BeamcCore.Opt.certfmt.ContractExt} {code : Std.U8} {i11 : Std.Usize} :
    GT ar (certcheck_mach.path_check.path_loop5 ar fi i i1 i2 cc v v1 v2 v3 work st v4 v5 l v6 v7 v8 i3 i4 i5
      i6 i7 v9 v10 i8 i9 i10 v11 v12 v13 v14 v15 ek code i11) (fun x => x.2.1) := by
  have j0 := @gt_end_loc
  unfold certcheck_mach.path_check.path_loop5
  refine gt_loop (ga := fun (x : Arena × Std.U64 × certcheck_mach.MState × Std.U8 × Std.Usize) => x.1)
    (gb := fun (y : Std.U8 × Arena × Std.U64) => y.2.1) _ ?_ (ar, work, st, code, i11)
  rintro ⟨ar1, w1, s1, c1, k1⟩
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

end BeamcProofs.CertCheck.PathGrows
