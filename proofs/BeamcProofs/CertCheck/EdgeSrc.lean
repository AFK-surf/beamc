import BeamcProofs.CertCheck.BarrierReady
import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.PathExit
import BeamcProofs.CertCheck.EdgeEnd
import BeamcProofs.RouteB.Checker.SelfTail

/-!
# The source at a path's edge (CUT-P-ENDS; LV)

At the target step that raises the walk's `End` at a cut, the source runs with no observable event to row 0 of the
edge's block `t`, and `path`'s own binding of `t`'s parameters (`EdgeCheck`'s `v16`) denotes its registers there:

* `bind_of_loop4`: that binding is `bind_params`' (`path_loop4` is its loop on the environment alone);
* `src_walk_empty_edge`, `block_params_spec`, `env_edge0`: a path without source blocks stays at the start cut's
  block, whose parameters take the nodes `src_val` gives them;
* `edge_src`: the source's side of the next cut's contract (`SrcAtEdge`), in the three cases of `last_ready`: no
  source block, an edge inside the function, and the direct tail call to the function itself (`SelfTail`).

Consumer: `StartCoh.cut_run`'s premises `hP` and `hcr` at a path's last step (`StepW`'s `.plain` clause).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.EdgeSrc

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok deref_val)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn)
open BeamcProofs.CertCheck.EdgeEnd (SrcVals seenVal seenVal_bound seenVal_readable srcVals_seen)
open BeamcProofs.CertCheck.EndLocs (BoundOrReadable)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.ExitFrame (gt_src_val fr_down)
open BeamcProofs.RouteB.Checker.SelfTail (selfEntry src_term_selfTail)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped valLane NONE denote laneOf valType valTypeCode WfTyped)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (RawFlow RawId RegIs src_val_regis)
open BeamcProofs.SsaSym.Ext (baseRecipe boxT absArena envOf EnvDenote ConstRegs DefDominates ResVia Quiet ProcKeep
  cast_usize_val none_val envDenote_prefix src_val_sound src_val_lane bind_params_spec quiet_term safeFrom_next)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc)
open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! ## The binding of the block's parameters -/

/-- A constant row's value depends on the linked literals only. -/
theorem constRegs_congr {f : BeamcCore.Opt.ssa.SsaFunction} {E E' : Env} (hl : E.literal = E'.literal)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (h : ConstRegs f E entry regs pos) : ConstRegs f E' entry regs pos := by
  intro blk ins v n hb hi hr hd
  rw [h blk ins v n hb hi hr hd]
  have hv : ∀ u, n ≠ .val u := by
    rintro u rfl
    cases ins <;> simp only [baseRecipe, boxT] at hr <;> (repeat' split at hr) <;> simp_all
  have hk : ∀ u, n ≠ .fresh u := by
    rintro u rfl
    cases ins <;> simp only [baseRecipe, boxT] at hr <;> (repeat' split at hr) <;> simp_all
  rw [denote.eq_def [n] E 0, denote.eq_def [n] E' 0]
  cases n <;> simp_all

/-- **`path` binds a block's parameters as `bind_params` does.** -/
theorem bind_of_loop4 {f : BeamcCore.Opt.ssa.SsaFunction} {p : certcheck_mach.path_check.P} {t : U32}
    {a v16 : alloc.vec.Vec U32} {sb : BeamcCore.Opt.ssa.SsaBlock} (hb : f.blocks.val[t.val]? = some sb)
    (hl : sb.params.val.length = a.val.length)
    (h : certcheck_mach.path_check.path_loop4 p.env a sb.params 0#usize = ok v16) :
    certcheck_mach.path_check.bind_params f p t (alloc.vec.Vec.deref a) = ok (true, { p with env := v16 }) := by
  have hc : ∀ (u : alloc.vec.Vec U32 × Usize) (u' : certcheck_mach.path_check.P × Usize)
      (v : alloc.vec.Vec U32 × Usize), (u'.1 = { p with env := u.1 } ∧ u.2 = u'.2) →
      certcheck_mach.path_check.path_loop4.body a sb.params u.1 u.2 = ok (cont v) →
      ∃ v', certcheck_mach.path_check.bind_params_loop.body (alloc.vec.Vec.deref a) sb.params u'.1 u'.2 =
        ok (cont v') ∧ (v'.1 = { p with env := v.1 } ∧ v.2 = v'.2) := by
    rintro ⟨x, j⟩ ⟨x', j'⟩ v ⟨ex, ej⟩ hs
    dsimp only at ex ej
    subst ex ej
    dsimp only at hs ⊢
    unfold certcheck_mach.path_check.path_loop4.body at hs
    unfold certcheck_mach.path_check.bind_params_loop.body
    dsimp only at hs ⊢
    split at hs
    · rename_i hlt
      rw [if_pos hlt]
      obtain ⟨i1, h1, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨vi, h2, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨i2, h3, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨⟨z, back⟩, h4, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨q1, h5, hs⟩ := (bind_eq_ok _ _ _).mp hs
      simp only [Result.ok.injEq, ControlFlow.cont.injEq] at hs
      subst hs
      obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ h1
      have e : (alloc.vec.Vec.deref a)[j]? = some (a.val[j.val]) := by
        rw [show (alloc.vec.Vec.deref a)[j]? = (alloc.vec.Vec.deref a).val[j.val]? from rfl, deref_val]
        exact List.getElem?_eq_getElem hi
      have h1' : Slice.index_usize (alloc.vec.Vec.deref a) j = ok a.val[j.val] := by
        simp only [Slice.index_usize, e]
      refine ⟨({ p with env := back a.val[j.val] }, q1), ?_, rfl, rfl⟩
      rw [h1']; simp only [Std.bind_ok]
      rw [h2]; simp only [Std.bind_ok]
      rw [h3]; simp only [Std.bind_ok]
      rw [h4]; simp only [Std.bind_ok, uncurry_apply_pair]
      rw [h5]; simp only [Std.bind_ok]
    · simp at hs
  have hd : ∀ (u : alloc.vec.Vec U32 × Usize) (u' : certcheck_mach.path_check.P × Usize)
      (v : alloc.vec.Vec U32), (u'.1 = { p with env := u.1 } ∧ u.2 = u'.2) →
      certcheck_mach.path_check.path_loop4.body a sb.params u.1 u.2 = ok (done v) →
      ∃ v', certcheck_mach.path_check.bind_params_loop.body (alloc.vec.Vec.deref a) sb.params u'.1 u'.2 =
        ok (done v') ∧ v' = { p with env := v } := by
    rintro ⟨x, j⟩ ⟨x', j'⟩ v ⟨ex, ej⟩ hs
    dsimp only at ex ej
    subst ex ej
    dsimp only at hs ⊢
    unfold certcheck_mach.path_check.path_loop4.body at hs
    unfold certcheck_mach.path_check.bind_params_loop.body
    dsimp only at hs ⊢
    split at hs
    · obtain ⟨i1, h1, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨vi, h2, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨i2, h3, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨⟨z, back⟩, h4, hs⟩ := (bind_eq_ok _ _ _).mp hs
      obtain ⟨q1, h5, hs⟩ := (bind_eq_ok _ _ _).mp hs
      simp at hs
    · rename_i hlt
      rw [if_neg hlt]
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hs
      exact ⟨_, rfl, by rw [hs]⟩
  unfold certcheck_mach.path_check.path_loop4 at h
  obtain ⟨y', hy, s⟩ := loop_sim
    (fun (x : alloc.vec.Vec U32 × Usize) => certcheck_mach.path_check.path_loop4.body a sb.params x.1 x.2)
    (fun (x : certcheck_mach.path_check.P × Usize) =>
      certcheck_mach.path_check.bind_params_loop.body (alloc.vec.Vec.deref a) sb.params x.1 x.2)
    (fun x x' => x'.1 = { p with env := x.1 } ∧ x.2 = x'.2)
    (fun y y' => y' = { p with env := y }) hc hd (x := (p.env, 0#usize)) (x' := (p, 0#usize)) ⟨rfl, rfl⟩ h
  subst s
  have hloop : certcheck_mach.path_check.bind_params_loop p (alloc.vec.Vec.deref a) sb.params 0#usize =
      ok { p with env := v16 } := by
    unfold certcheck_mach.path_check.bind_params_loop
    exact hy
  obtain ⟨lt, hsb⟩ := List.getElem?_eq_some_iff.mp hb
  have e1 : (UScalar.cast .Usize t : Usize).val = t.val := BeamcProofs.Ssa.cast_usize t
  have hi : lift (UScalar.cast .Usize t) = ok (UScalar.cast .Usize t) := rfl
  have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaBlock) f.blocks
      (UScalar.cast .Usize t) = ok sb := by
    rw [BeamcProofs.CertCheck.CutWalk.vidx_get f.blocks _ (by rw [e1]; exact lt)]
    simp only [e1, hsb]
  have hlen : alloc.vec.Vec.len sb.params = Slice.len (alloc.vec.Vec.deref a) :=
    UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len, Slice.len] using hl)
  unfold certcheck_mach.path_check.bind_params
  rw [hi]; simp only [Std.bind_ok]
  rw [hs]; simp only [Std.bind_ok]
  rw [if_neg (by rw [hlen]; simp), hloop]
  first | done | rfl | simp

/-! ## A path without source blocks -/

/-- **The edge of a path without source blocks** goes to the start cut's block, with its parameters' nodes. -/
theorem src_walk_empty_edge {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64} {t : U32}
    {a : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (.Edge t a, ar', ps', w'))
    (he : pc.f_blocks.val = []) :
    (∃ hc : ci.val < cert.cut.cuts.val.length, (cert.cut.cuts.val[ci.val]).2 = t) ∧
      certcheck_mach.path_check.block_params ar f ps t = ok (a, ar') ∧ ps' = ps := by
  unfold certcheck_mach.path_check.src_walk at h
  dsimp only at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · have e := Result.ok_injective h; simp at e
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · have e := Result.ok_injective h; simp at e
  peel_bind h as ⟨lbl, start⟩ with hcut
  obtain ⟨hc, hcut⟩ := vidx_ok _ _ _ hcut
  peel_bind h as b with hemp
  have hb : b = true := by
    unfold alloc.vec.Vec.is_empty at hemp
    have := Result.ok_injective hemp
    rw [← this]; simp [he]
  subst hb
  rw [if_pos rfl, if_pos rfl] at h
  split at h
  · rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨hne, h⟩
    · have e := Result.ok_injective h; simp at e
    peel_bind h as ⟨params, ar1⟩ with hbp
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · have e := Result.ok_injective h; simp at e
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, certcheck_mach.path_check.SrcOut.Edge.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, -⟩ := e
    refine ⟨⟨hc, ?_⟩, hbp, rfl⟩
    rw [← hcut]
    exact (UScalar.eq_of_val_eq (by simpa using hne)).symm
  all_goals (have e := Result.ok_injective h; simp at e)

/-- **`block_params`**: each parameter's `src_val`, in parameter order. -/
theorem block_params_spec {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {b : U32} {a : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.block_params ar f ps b = ok (a, ar')) :
    ∃ sb, f.blocks.val[b.val]? = some sb ∧ a.val.length = sb.params.val.length ∧
      ∀ (q : Nat) (p x : U32), sb.params.val[q]? = some p → a.val[q]? = some x →
        ∃ a1 a2, Fr ar a1 ∧ certcheck_mach.path_check.src_val a1 f ps p = ok (x, a2) ∧ Fr a2 ar' := by
  unfold certcheck_mach.path_check.block_params at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have iv := cast_usize_val hi
  obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lt, hsb⟩ := vidx_ok _ _ _ hsb
  refine ⟨sb, by rw [← iv, hsb]; exact List.getElem?_eq_getElem lt, ?_⟩
  clear hsb
  unfold certcheck_mach.path_check.block_params_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec U32 × Usize =>
      x.2.2.val = x.2.1.val.length ∧ x.2.1.val.length ≤ sb.params.val.length ∧ Fr ar x.1 ∧
      ∀ (q : Nat) (p y : U32), sb.params.val[q]? = some p → x.2.1.val[q]? = some y →
        ∃ a1 a2, Fr ar a1 ∧ certcheck_mach.path_check.src_val a1 f ps p = ok (y, a2) ∧ Fr a2 x.1)
    (fun y : alloc.vec.Vec U32 × BeamcCore.Opt.ssa_sym.sym.Arena => y.1.val.length = sb.params.val.length ∧
      ∀ (q : Nat) (p x : U32), sb.params.val[q]? = some p → y.1.val[q]? = some x →
        ∃ a1 a2, Fr ar a1 ∧ certcheck_mach.path_check.src_val a1 f ps p = ok (x, a2) ∧ Fr a2 y.2)
    ?_ ?_ (ar, alloc.vec.Vec.new U32, 0#usize) (a, ar')
    ⟨by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], Fr.refl _,
      fun q p y _ hy => by simp [alloc.vec.Vec.new] at hy⟩ h
  · rintro ⟨ar1, out, i3⟩ x' ⟨e, le, fr, inv⟩ step
    unfold certcheck_mach.path_check.block_params_loop.body at step
    dsimp only at step e le fr inv
    split at step
    · obtain ⟨vi, hvi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hvl, hvi⟩ := vidx_ok _ _ _ hvi
      obtain ⟨⟨i5, ar3⟩, hsv, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      try simp only [uncurry_apply_pair] at step
      obtain ⟨out1, hpush, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i6, hi6, step⟩ := (bind_eq_ok _ _ _).mp step
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at st
      subst st
      have hsv' : certcheck_mach.path_check.src_val ar1 f ps vi = ok (i5, ar3) := hsv
      have g : Fr ar1 ar3 := gt_src_val _ hsv'
      have hp := BeamcProofs.Ssa.push_ok _ _ _ hpush
      have h6 := BeamcProofs.Ssa.add1_ok _ _ hi6
      refine ⟨by rw [hp, h6, e]; simp, by rw [hp]; simp; omega, fr.trans g, fun q p y hq hy => ?_⟩
      dsimp only at hy ⊢
      rw [hp] at hy
      rcases Nat.lt_or_ge q out.val.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hy
        obtain ⟨a1, a2, g1, g2, g3⟩ := inv q p y hq hy
        exact ⟨a1, a2, g1, g2, g3.trans g⟩
      · obtain rfl : q = out.val.length := by
          have := (List.getElem?_eq_some_iff.mp hy).1
          simp at this; omega
        have ey : i5 = y := by simpa using hy
        subst ey
        have ep : vi = p := by
          rw [← e, List.getElem?_eq_getElem hvl] at hq
          rw [hvi]; exact Option.some.inj hq
        subst ep
        exact ⟨ar1, ar3, fr, hsv', Fr.refl _⟩
    · cases Result.ok_injective step
  · rintro ⟨ar1, out, i3⟩ y ⟨e, le, fr, inv⟩ step
    unfold certcheck_mach.path_check.block_params_loop.body at step
    dsimp only at step e le fr inv
    split at step
    · obtain ⟨vi, hvi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨i5, ar3⟩, hsv, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      try simp only [uncurry_apply_pair] at step
      obtain ⟨out1, hpush, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i6, hi6, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      subst st
      have hge' : sb.params.val.length ≤ i3.val := by simpa [alloc.vec.Vec.len] using hge
      exact ⟨by dsimp only; omega, inv⟩

/-- `src_val` of a bound value is its node. -/
theorem src_val_env {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {u i : U32} {j : Nat}
    (h : certcheck_mach.path_check.src_val ar f ps u = ok (i, ar')) (he : (envOf ps)[u.val]? = some j)
    (ne : j ≠ NONE) : i.val = j := by
  unfold certcheck_mach.path_check.src_val at h
  obtain ⟨iu, hiu, h⟩ := (bind_eq_ok _ _ _).mp h
  have iuv := cast_usize_val hiu
  dsimp only at h
  split at h
  · rename_i hge
    have hge' : ps.env.val.length ≤ iu.val := hge
    rw [List.getElem?_eq_none (by simp only [envOf, List.length_map]; omega)] at he
    cases he
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have i2v := cast_usize_val hi2
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lt3, rfl⟩ := vidx_ok _ _ _ hi3
  have get : (envOf ps)[u.val]? = some (ps.env.val[i2.val]'lt3).val := by
    simp [envOf, ← i2v, List.getElem?_eq_getElem lt3]
  obtain rfl := Option.some.inj (he.symm.trans get)
  split at h
  · obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨lt5, rfl⟩ := vidx_ok _ _ _ hi5
    have i4v := cast_usize_val hi4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp only [i4v, i2v]
  · rename_i heq
    exfalso
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
    exact ne (by rw [heq]; exact none_val)

/-- A block's parameters are distinct (`verify_function`: one definition for each value). -/
theorem params_nodup {f : BeamcCore.Opt.ssa.SsaFunction} (uniq : UniqueDefs f) {b : Nat}
    {blk : BeamcCore.Opt.ssa.SsaBlock} (hb : f.blocks.val[b]? = some blk) : blk.params.val.Nodup := by
  have sub : List.Sublist (BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions blk)
      (f.blocks.val.flatMap BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions) := by
    unfold List.flatMap
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hb))
  have := uniq.sublist sub
  unfold BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions at this
  exact (List.nodup_append.mp this).1

/-- What a value's node is after the parameters are bound: the old one, or the argument's. -/
theorem bound_cases {f : BeamcCore.Opt.ssa.SsaFunction} (uniq : UniqueDefs f) {ps pF : certcheck_mach.path_check.P}
    {t : U32} {a : alloc.vec.Vec U32} {sb : BeamcCore.Opt.ssa.SsaBlock} (hsb : f.blocks.val[t.val]? = some sb)
    (bind : certcheck_mach.path_check.bind_params f ps t (alloc.vec.Vec.deref a) = ok (true, pF))
    {v : BeamcCore.Opt.ssa.ValId} {i : Nat} (hv : (envOf pF)[v.val]? = some i) :
    (v ∉ sb.params.val ∧ (envOf ps)[v.val]? = some i) ∨
      ∃ (q : Nat) (x : U32), sb.params.val[q]? = some v ∧ a.val[q]? = some x ∧ x.val = i := by
  obtain ⟨sb2, h2, len, -, -, -, -, old, new⟩ := bind_params_spec bind
  obtain rfl : sb2 = sb := Option.some.inj (h2.symm.trans hsb)
  by_cases hm : v ∈ sb2.params.val
  · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hm
    have hqa : q < (alloc.vec.Vec.deref a).val.length := by omega
    have hn := new (params_nodup uniq hsb) q hq hqa
    rw [hv] at hn
    refine .inr ⟨q, (alloc.vec.Vec.deref a).val[q], List.getElem?_eq_getElem hq, ?_, (Option.some.inj hn).symm⟩
    rw [← deref_val a]
    exact List.getElem?_eq_getElem hqa
  · exact .inl ⟨hm, by rw [← old v hm]; exact hv⟩

/-- A position dominates itself. -/
theorem pdom_self {f : BeamcCore.Opt.ssa.SsaFunction} (u : Nat × Nat) : BeamcProofs.Opt.Extracted.Sroa.PDom f u u := by
  by_cases h : u = (0, 0)
  · exact .inl h
  · refine .inr fun p => ?_
    rcases Relation.ReflTransGen.cases_tail p with e | ⟨_, -, -, ne⟩
    · exact h e
    · exact ne rfl

/-- A block's parameter has no constant row: `const_node` does not answer for it. -/
theorem param_not_const {f : BeamcCore.Opt.ssa.SsaFunction} (uniq : UniqueDefs f) {t : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} (hsb : f.blocks.val[t]? = some sb) {v i : U32} (hm : v ∈ sb.params.val)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} (h : certcheck_mach.path_check.const_node ar f v = ok (i, ar'))
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE) (ne : i.val ≠ NONE) : False := by
  unfold certcheck_mach.path_check.const_node at h
  obtain ⟨-, found⟩ := (BeamcProofs.SsaSym.Ext.const_outer _ _ _ _ _
    (BeamcProofs.SsaSym.Ext.cgood_init f v ar) h).2.1 nov bd
  obtain ⟨-, blk, ins, nd, mb, mi, hr, -⟩ := found ne
  obtain ⟨bi, hbi, ebi⟩ := List.getElem_of_mem mb
  obtain ⟨ki, hki, eki⟩ := List.getElem_of_mem mi
  have dc : BeamcProofs.Opt.Extracted.SinkLayout.Defines f v bi (some ki) :=
    ⟨blk, ins, by rw [List.getElem?_eq_getElem hbi, ebi], by rw [List.getElem?_eq_getElem hki, eki],
      BeamcProofs.SsaSym.Ext.recipe_dst_mem hr⟩
  have dp : BeamcProofs.Opt.Extracted.SinkLayout.Defines f v t none := ⟨sb, hsb, hm⟩
  have := (BeamcProofs.Opt.Extracted.SinkLayout.Defines.unique uniq dp dc).2
  cases this

/-- **The binding of the start block's parameters to their own nodes** keeps what the environment denotes: the
source has not moved. The conclusion is `EnvDenote`'s, but for its last clause: a parameter readable from the start
contract is bound to its own `Val` leaf, and that its register holds a value is the end check's (`want_word_leaf`). -/
theorem env_edge0 {f : BeamcCore.Opt.ssa.SsaFunction} {entry : List BeamcCore.Opt.ssa.ValId}
    {ar arE : BeamcCore.Opt.ssa_sym.sym.Arena} {ps pF : certcheck_mach.path_check.P} {regs : RegFile} {Es : Env}
    {t : U32} {a : alloc.vec.Vec U32} (env : EnvDenote (absArena ar) Es f entry ps regs (t.val, 0))
    (hbp : certcheck_mach.path_check.block_params ar f ps t = ok (a, arE))
    (bind : certcheck_mach.path_check.bind_params f ps t (alloc.vec.Vec.deref a) = ok (true, pF))
    (uniq : UniqueDefs f) (nov : arE.overflow = false) (bd : (absArena arE).length < NONE) (rf : RawFlow f) :
    (∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), (envOf pF)[v.val]? = some i → i ≠ NONE →
      i < (absArena arE).length ∧ RegIs Es (RawId f v) (denote (absArena arE) Es i) (regs (slot entry v))) ∧
    (∀ v : BeamcCore.Opt.ssa.ValId, (envOf pF)[v.val]? = some NONE → pF.readable.val[v.val]? = some true →
      RegIs Es (RawId f v) (Es.val v.val) (regs (slot entry v))) ∧
    ConstRegs f Es entry regs (t.val, 0) ∧
    (∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), (envOf pF)[v.val]? = some i → i ≠ NONE →
      (laneOf f (absArena arE) i).map valTypeCode = (valType f v).map valTypeCode) ∧
    (∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), (envOf pF)[v.val]? = some i → i ≠ NONE →
      (∃ x, regs (slot entry v) = some x) ∨ arE.nodes.val[i]? = some (.Val v)) := by
  obtain ⟨sb, hsb, -, spec⟩ := block_params_spec hbp
  have frE : Fr ar arE := PathGrows.gt_block_params _ hbp
  have envE := envDenote_prefix env (fr_down frE nov bd).2
  -- a bound parameter's node, read in the arena it was made in
  have param : ∀ (q : Nat) (v x : U32), sb.params.val[q]? = some v → a.val[q]? = some x → x.val ≠ NONE →
      (x.val < (absArena arE).length ∧
        RegIs Es (RawId f v) (denote (absArena arE) Es x.val) (regs (slot entry v))) ∧
        (laneOf f (absArena arE) x.val).map valTypeCode = (valType f v).map valTypeCode := by
    intro q v x hq hx ne
    obtain ⟨a1, a2, f1, hs, f2⟩ := spec q v x hq hx
    obtain ⟨nov2, p2⟩ := fr_down f2 nov bd
    have bd2 : (absArena a2).length < NONE := lt_of_le_of_lt p2.length_le bd
    obtain ⟨nov1, p1⟩ := fr_down (gt_src_val _ hs) nov2 bd2
    have env1 := envDenote_prefix env (fr_down f1 nov1 (lt_of_le_of_lt p1.length_le bd2)).2
    have dom : DefDominates f v (t.val, 0) := ⟨t.val, none, ⟨sb, hsb, List.mem_of_getElem? hq⟩, pdom_self _⟩
    obtain ⟨-, lt, d⟩ := src_val_regis hs nov2 bd2 env1 dom ne rf
    have l := (src_val_lane hs nov2 bd2 (fun v j hv ne => (env1.1 v j hv ne).1) env1.2.2.2.1
      (fun ins d n hr => BeamcProofs.SsaSym.Ext.dstSafe f ins [] d _
        (.inl (BeamcProofs.SsaSym.Ext.const_recipe hr []))) ne).2
    exact ⟨⟨lt_of_lt_of_le lt p2.length_le, by rw [BeamcProofs.SsaSym.denote_prefix Es p2 _ lt]; exact d⟩,
      by rw [BeamcProofs.SsaSym.Ext.laneOf_prefix p2 lt]; exact l⟩
  refine ⟨fun v i hv ne => ?_, fun v hv hr => ?_, env.2.2.1, fun v i hv ne => ?_, fun v i hv ne => ?_⟩
  · rcases bound_cases uniq hsb bind hv with ⟨-, h⟩ | ⟨q, x, hq, hx, rfl⟩
    · exact envE.1 v i h ne
    · exact (param q v x hq hx ne).1
  · obtain ⟨_, -, -, rd, -, -, elen, -⟩ := bind_params_spec bind
    rw [rd] at hr
    refine env.2.1 v ?_ hr
    rcases bound_cases uniq hsb bind hv with ⟨-, h⟩ | ⟨q, x, hq, hx, hn⟩
    · exact h
    · have lt : v.val < (envOf ps).length := by
        rw [← elen]; exact (List.getElem?_eq_some_iff.mp hv).1
      obtain ⟨_, _, -, hs, -⟩ := spec q v x hq hx
      rw [List.getElem?_eq_getElem lt]
      by_contra hne
      have hne' : (envOf ps)[v.val] ≠ NONE := fun e => hne (by rw [e])
      exact hne' ((src_val_env hs (List.getElem?_eq_getElem lt) hne').symm.trans hn)
  · rcases bound_cases uniq hsb bind hv with ⟨-, h⟩ | ⟨q, x, hq, hx, rfl⟩
    · exact envE.2.2.2.1 v i h ne
    · exact (param q v x hq hx ne).2
  · rcases bound_cases uniq hsb bind hv with ⟨-, h⟩ | ⟨q, x, hq, hx, rfl⟩
    · exact .inl (env.2.2.2.2 v i h ne)
    obtain ⟨a1, a2, f1, hs, f2⟩ := spec q v x hq hx
    obtain ⟨nov2, p2⟩ := fr_down f2 nov bd
    rcases EdgeEnd.src_val_cases hs (fun e => ne (by rw [e]; exact none_val)) with
      ⟨h1, h2, -⟩ | ⟨-, ⟨-, hi⟩ | ⟨-, hc⟩⟩
    · exact .inl (env.2.2.2.2 v _ h1 h2)
    · rcases (BeamcProofs.CertCheck.ArenaOk.intern_ok hi).2.1 with o | n
      · rw [nov2] at o; cases o
      · exact .inr (BeamcProofs.RouteB.Cut.Wexpand.prefix_get (BeamcProofs.SsaSym.Ext.ext_prefix p2) n)
    · exact (param_not_const uniq hsb (List.mem_of_getElem? hq) hc nov2 (lt_of_le_of_lt p2.length_le bd) ne).elim

/-! ## The source at the edge's block -/

/-- **The source where its walk reaches the next cut**: it has run from `σs` to `σ1`, at row 0 of the edge's block
`t`. `psF` is the walk's last state with `t`'s parameters bound, `arE` its last arena, and `N` the values the next
cut's contract names. A named value the walk bound has a value in its register, or is bound to its own `Val` leaf (a
parameter of the start cut's block on a path without source block; `EdgeEnd.want_word_leaf`): `defined`. -/
structure SrcAtEdge (X : CutCtx World) (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal))
    (arE : BeamcCore.Opt.ssa_sym.sym.Arena) (psF : certcheck_mach.path_check.P) (t : U32) (N : Nat → Prop) (Es : Env)
    (σs σ1 : State World) (tr : BeamcProofs.Spec.Trace) : Prop where
  envT : EnvTyped X.f Es
  lit : Es.literal = X.link.literal
  names : X.SrcNames Es
  link : ValLinkV arE arE vn Es
  vin : VnIn arE vn
  noDead : ∀ i u t v, arE.nodes.val[i]? = some (.Val u) → vn i = some (t, v) →
    BeamcProofs.RouteB.Cut.Word.DeadRaw arE Es i t v →
    (envOf psF)[u.val]? ≠ some i ∧ psF.readable.val[u.val]? ≠ some true
  run : ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1
  er : eraseInternalEvents tr = []
  pk : ProcKeep σs σ1
  fin : ArOK X.linked arE
  md : σ1.currentModule = X.m
  pc : σ1.frame.point.pc = blockPc X.f X.base t.val
  safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1
  reach : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (t.val, 0)
  vals : SrcVals Es arE psF (fun v => seenVal Es arE psF v.val) N
  /-- The source's register of a named value, against what the environment sees. -/
  seen : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), N v.val → (envOf psF)[v.val]? = some i →
    BoundOrReadable psF v.val → RegIs Es (RawId X.f v) (seenVal Es arE psF v.val) (σ1.frame.regs (slot X.entry v))
  lane : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), N v.val → (envOf psF)[v.val]? = some i → i ≠ NONE →
    (laneOf X.f (absArena arE) i).map valTypeCode = (valType X.f v).map valTypeCode
  const : ConstRegs X.f Es X.entry σ1.frame.regs (t.val, 0)
  defined : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), N v.val → (envOf psF)[v.val]? = some i → i ≠ NONE →
    (∃ x, seenVal Es arE psF v.val = some x) ∨ arE.nodes.val[i]? = some (.Val v)

/-- **How the source runs over a path's last step**: not at all when the path has no source block, or when a raise left
its last one (the source is past it already, `SrcOver`), else with at least one step (`movesOf`: what `StepW` asks at a
path's last step). -/
def EdgeRun (X : CutCtx World) (pi : Std.Usize) (σs σ1 : State World) (tr : BeamcProofs.Spec.Trace) : Prop :=
  ∀ hpc : pi.val < X.cert.cut.paths.val.length,
    (((X.cert.cut.paths.val[pi.val]).f_blocks.val = [] ∨ RaiseEnd X.f X.cert.cut.paths.val[pi.val]) ∧
      σ1 = σs ∧ tr = []) ∨
      ((X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] ∧ ¬ RaiseEnd X.f X.cert.cut.paths.val[pi.val] ∧
        ResPlus (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1)

/-- The seen values against the registers, from the two clauses of `EnvDenote` that say what they are. -/
theorem seen_of {f : BeamcCore.Opt.ssa.SsaFunction} {entry : List BeamcCore.Opt.ssa.ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P} {regs : RegFile} {Es : Env}
    {v : BeamcCore.Opt.ssa.ValId} {i : Nat} (hv : (envOf ps)[v.val]? = some i)
    (h1 : i ≠ NONE → RegIs Es (RawId f v) (denote (absArena ar) Es i) (regs (slot entry v)))
    (h2 : i = NONE → ps.readable.val[v.val]? = some true → RegIs Es (RawId f v) (Es.val v.val) (regs (slot entry v)))
    (br : BoundOrReadable ps v.val) : RegIs Es (RawId f v) (seenVal Es ar ps v.val) (regs (slot entry v)) := by
  by_cases ne : i = NONE
  · subst ne
    rw [seenVal_readable hv]
    rcases br with ⟨j, hj, hjn⟩ | hr
    · exact absurd (Option.some.inj (hj.symm.trans hv)) hjn
    · exact h2 rfl hr
  · rw [seenVal_bound hv ne]
    exact h1 ne

/-- A bound value whose register holds a value is seen. -/
theorem seen_defined {f : BeamcCore.Opt.ssa.SsaFunction} {entry : List BeamcCore.Opt.ssa.ValId}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P} {regs : RegFile} {Es : Env}
    {v : BeamcCore.Opt.ssa.ValId} {i : Nat} (hv : (envOf ps)[v.val]? = some i) (ne : i ≠ NONE)
    (h1 : RegIs Es (RawId f v) (denote (absArena ar) Es i) (regs (slot entry v)))
    (hx : ∃ x, regs (slot entry v) = some x) : ∃ x, seenVal Es ar ps v.val = some x := by
  obtain ⟨x, hx⟩ := hx
  rw [seenVal_bound hv ne]
  exact h1.some hx

set_option maxHeartbeats 1000000 in
/-- **The source at the end of an accepted path that ends at a cut.** `N` names, at the entry block, its parameters
only (`label0_ok`): a direct tail call to the function itself enters it with a fresh frame. -/
theorem edge_src (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize} (hci : ci.val = c)
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    {Zn : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (coh : CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (y.1, y.2.1))
    (al : AliveIn y.1 psT y.2.1.epoch) {rv : Std.U32 → FullVal → Prop}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val rv)
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) .Term w v →
      valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    {t : U32} {a : alloc.vec.Vec U32} {arS0 arE : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psE : certcheck_mach.path_check.P} {wS0 wE : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpx : pi.val < X.cert.paths.val.length)
    (hwalk : certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (.Edge t a, arE, psE, wE))
    {sb : BeamcCore.Opt.ssa.SsaBlock} {v16 : alloc.vec.Vec U32} (hsb : X.f.blocks.val[t.val]? = some sb)
    (hlen : sb.params.val.length = a.val.length)
    (h4 : certcheck_mach.path_check.path_loop4 psE.env a sb.params 0#usize = ok v16)
    {N : Nat → Prop} (hN : t.val = 0 → ∀ u, N u → ∃ p ∈ X.entry, p.val = u)
    (hentry : ∀ blk0, X.f.blocks.val[0]? = some blk0 → X.entry = blk0.params.val)
    (callee : X.link.callee X.f.id = some (X.f, X.base)) {sigs : BeamcProofs.SsaSym.Sigs}
    (wf : WfTyped sigs X.f) (sig : sigs.params X.f.id = some X.f.param_types.val) :
    ∃ Es σ1 tr, SrcAtEdge X vn arE { psE with env := v16 } t N Es σs σ1 tr ∧ EdgeRun X pi σs σ1 tr := by
  have nb : ∀ e, certcheck_mach.path_check.SrcOut.Edge t a ≠ .Bad e := fun _ h => by cases h
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames,
    ⟨link, vin⟩, hnd, -, eps, reach, safe⟩ | hleft
  swap
  · exact absurd hleft (srcPart_noLeft nl hs)
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma pi ar0 w0)
    (Vw := ViewFacts X.f Zn npin y.1 y.2.1) rfl al (List.prefix_refl _) hlit hnames
  have finE := fin_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
  have bdE : (absArena arE).length < NONE := by have := finE.2.1; omega
  have frS := src_sync_fr sy hwalk nb
  obtain ⟨linkE, vinE⟩ := ValLinkV.grow
    (BeamcProofs.SsaSym.Ext.ext_prefix (frS.2 finE.1 bdE)) vin link
  have bind := bind_of_loop4 hsb hlen h4
  rcases sy with sy | ov
  swap
  · -- a raise left the path's last block: the source is in the edge's block already, which binds no parameter
    obtain ⟨t', a', he, ha, hr, har, hps, hb, hk⟩ := src_over_end ov hwalk nb
    cases he
    rw [har, hps, hb, hk] at env
    rw [hb, hk] at hpcσ reach
    have old : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), (envOf { psE with env := v16 })[v.val]? = some i →
        (envOf psE)[v.val]? = some i := by
      intro v i hv
      rcases bound_cases S.uniq hsb bind hv with ⟨-, h⟩ | ⟨q, x, -, hx, -⟩
      · exact h
      · rw [ha] at hx
        simp at hx
    exact ⟨Es, σs, [],
      { envT := envT, lit := hlit, names := hnames, link := linkE, vin := vinE,
        noDead := fun i u t v hu hv hd => by
          have h := (hnd i t v (har ▸ hd) hv).2 u (har ▸ hu)
          exact ⟨fun he => h.1 (by rw [hps]; exact old u i he), by simpa [hps] using h.2⟩,
        run := .refl _, er := rfl,
        pk := .refl _, fin := finE, md := hmod, pc := hpcσ, safe := safe, reach := reach,
        vals := srcVals_seen fun v i _ hv hn => (env.1 v i (old v i hv) hn).1,
        seen := fun v i _ hv br => seen_of hv (fun hn => (env.1 v i (old v i hv) hn).2)
          (fun e hr => env.2.1 v (e ▸ old v i hv) hr) br,
        lane := fun v i _ hv hn => env.2.2.2.1 v i (old v i hv) hn, const := env.2.2.1,
        defined := fun v i _ hv hn => .inl (seen_defined hv hn (env.1 v i (old v i hv) hn).2
          (env.2.2.2.2 v i (old v i hv) hn)) },
      fun _ => .inl ⟨.inr hr, rfl, rfl⟩⟩
  by_cases hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val = []
  · -- no source block: the source stays at the start cut's block
    obtain ⟨⟨hc, hct⟩, hbp, rfl⟩ := src_walk_empty_edge hwalk hne
    obtain ⟨_, _, ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, _, bi, -, hbk, -⟩⟩ := sy
    swap
    · rw [hne] at hbk; simp at hbk
    have hcb : cutBlock X c = t.val := by
      subst hci
      simp only [cutBlock, List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some, hct]
    rw [hcb] at hpcσ env reach
    have envF := env_edge0 env hbp bind S.uniq finE.1 bdE S.raw
    exact ⟨Es, σs, [],
      { envT := envT, lit := hlit, names := hnames, link := linkE, vin := vinE,
        noDead := fun i u t v hu hv hd => by
          have hndE := DeadIsMapGet.grow (BeamcProofs.SsaSym.Ext.ext_prefix (frS.2 finE.1 bdE)) vin hnd
          have h := (hndE i t v hd hv).2 u hu
          obtain ⟨_, -, -, rd, -⟩ := bind_params_spec bind
          refine ⟨fun he => ?_, by rw [rd]; exact h.2⟩
          rcases bound_cases S.uniq hsb bind he with ⟨-, hold⟩ | ⟨q, x, hq, hx, rfl⟩
          · exact h.1 hold
          · have hlt : x.val < (absArena arE).length := by
              simp only [absArena, List.length_map]; exact (List.getElem?_eq_some_iff.mp hu).1
            have hne : x.val ≠ NONE := by
              have : NONE = 4294967295 := rfl; have := finE.2.1; omega
            obtain ⟨sb', hsb', -, spec⟩ := block_params_spec hbp
            obtain rfl : sb' = sb := Option.some.inj (hsb'.symm.trans hsb)
            obtain ⟨a1, a2, f1, hsv, f2⟩ := spec q u x hq hx
            obtain ⟨nov2, p2⟩ := fr_down f2 finE.1 bdE
            rcases EdgeEnd.src_val_cases hsv (fun e => hne (by rw [e]; exact none_val)) with
              ⟨h1, -, heq⟩ | ⟨⟨-, hr⟩, _⟩ | ⟨_, hc⟩
            · exact h.1 (heq ▸ h1)
            · exact h.2 hr
            · exact param_not_const S.uniq hsb (List.mem_of_getElem? hq) hc nov2 (lt_of_le_of_lt p2.length_le bdE) hne,
        run := .refl _, er := rfl,
        pk := .refl _, fin := finE, md := hmod, pc := hpcσ, safe := safe, reach := reach,
        vals := srcVals_seen fun v i _ hv hn => (envF.1 v i hv hn).1,
        seen := fun v i _ hv br => seen_of hv (fun hn => (envF.1 v i hv hn).2)
          (fun e hr => envF.2.1 v (e ▸ hv) hr) br,
        lane := fun v i _ hv hn => envF.2.2.2.1 v i hv hn, const := envF.2.2.1,
        defined := fun v i _ hv hn => (envF.2.2.2.2 v i hv hn).imp_left (seen_defined hv hn (envF.1 v i hv hn).2) },
      fun _ => .inl ⟨.inl hne, rfl, rfl⟩⟩
  rcases last_ready R gcG hA ht nb hs hpc hpx hwalk hsg hi coh fa termL side aliveLt sy hnp hmod hpcσ env S link eps
    reach safe (typed_of_accepted hA _ _ _ hs _ _ _ _ (.inl sy)) hne
    with ⟨nedge, -⟩ | ⟨t', a', wS, kk, bi, gE, hfo, hk, nr, h, -, at0⟩
  · exact absurd rfl (nedge t a)
  cases hfo
  subst hk
  rcases h with hsil | ⟨bu, sb', z', ps', n, arm, args, hbu, hterm, hsil, hst, hps⟩
  · -- an edge inside the function
    obtain ⟨b1, k1, st1, hsil, hed⟩ := hsil _ bind
    obtain ⟨σ0, tr0, run0, er0, at0', pk0⟩ := sil_quiet S hsil σs at0
    obtain ⟨σ1, tr1, run1, er1, at1, pk1⟩ := silEdge_quiet S hed σ0 at0'
    have run := run1.after run0
    exact ⟨Es, σ1, tr0 ++ tr1,
      { envT := envT, lit := hlit, names := hnames, link := linkE, vin := vinE,
        noDead := fun i u t v hu hv hd => by
          have hne : i ≠ NONE := by
            have hle := finE.2.1; have hlt : i < (absArena arE).length := by
              simp only [absArena, List.length_map]; exact (List.getElem?_eq_some_iff.mp hu).1
            omega
          refine ⟨fun he => ?_, fun hr => ?_⟩
          · have hreg := (at1.env.1 u i he hne).2
            obtain ⟨x, hx⟩ := at1.env.2.2.2.2 u i he hne
            obtain ⟨y, hy⟩ := BeamcProofs.SsaSym.Ext.RegIs.some hreg hx
            exact deadRaw_not_denote hd hy
          · have hsub := (sil_readableSub (hed.sil .refl)).trans (sil_readableSub hsil)
            have hndE := DeadIsMapGet.grow (BeamcProofs.SsaSym.Ext.ext_prefix (frS.2 finE.1 bdE)) vin hnd
            have h0 := (hndE i t v hd hv).2 u hu
            obtain ⟨_, -, -, rd, -⟩ := bind_params_spec bind
            rw [rd] at hr
            exact h0.2 (hsub u.val hr),
        run := run.via,
        er := by rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er0, er1]; rfl
        pk := pk0.trans pk1,
        fin := finE, md := at1.md, pc := at1.pc, safe := at1.safe, reach := at1.reach,
        vals := srcVals_seen fun v i _ hv hn => (at1.env.1 v i hv hn).1,
        seen := fun v i _ hv br => seen_of hv (fun hn => (at1.env.1 v i hv hn).2)
          (fun e hr => at1.env.2.1 v (e ▸ hv) hr) br,
        lane := fun v i _ hv hn => at1.env.2.2.2.1 v i hv hn,
        const := at1.env.2.2.1,
        defined := fun v i _ hv hn => .inl (seen_defined hv hn (at1.env.1 v i hv hn).2 (at1.env.2.2.2.2 v i hv hn)) },
      fun _ => .inr ⟨hne, nr, run⟩⟩
  · -- the direct tail call to the function itself
    simp only at hsil hst hps
    obtain ⟨σ1, tr, run, er, at1, pk⟩ := sil_quiet S hsil σs at0
    obtain ⟨blk0, values, -, ht0, rfl, h0, he0, hla, hvl, hden, hstep, er1, md1, pc1, params, -, -, reach1⟩ :=
      src_term_selfTail X.runtime X.code X.names (S.rows _ (List.getElem?_eq_some_iff.mp hbu).1) hbu hterm hst
        ⟨at1.md, at1.pc⟩ at1.env at1.ok.2.1.1 bdE S.uniq S.pterm at1.reach at1.safe S.dsafe hentry callee wf sig S.raw
    have ht1 : t.val = 0 := by rw [ht0]; rfl
    obtain rfl : sb = blk0 := by rw [ht1] at hsb; exact Option.some.inj (hsb.symm.trans h0)
    have nbif : ¬ BeamcProofs.SsaSym.Ext.LeftTerm sb'.term := by
      rw [hterm]; rintro (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩) <;> cases h
    -- a named value is a parameter, bound to its argument
    have named : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), N v.val →
        (envOf { psE with env := v16 })[v.val]? = some i →
        ∃ (q : Nat) (x : U32), sb.params.val[q]? = some v ∧ a.val[q]? = some x ∧ x.val = i := by
      intro v i hNv hv
      rcases bound_cases S.uniq hsb bind hv with ⟨hm, -⟩ | h
      · obtain ⟨p, hp, hpv⟩ := hN ht1 v.val hNv
        obtain rfl : p = v := UScalar.eq_of_val_eq hpv
        exact absurd (he0 ▸ hp) hm
      · exact h
    have param : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), N v.val →
        (envOf { psE with env := v16 })[v.val]? = some i → i < (absArena arE).length ∧
          denote (absArena arE) Es i = (selfEntry X.runtime σ1 X.base values).frame.regs (slot X.entry v) ∧
          (laneOf X.f (absArena arE) i).map valTypeCode = (valType X.f v).map valTypeCode := by
      intro v i hNv hv
      obtain ⟨q, x, hq, hx, rfl⟩ := named v i hNv hv
      have hqa : q < args.val.length := by
        have := (List.getElem?_eq_some_iff.mp hq).1
        omega
      obtain ⟨lt, d, ty, -, typ, l⟩ := params q x v _ hx hq (List.getElem?_eq_getElem hqa)
      exact ⟨lt, d, by rw [l, show valType X.f v = some ty from typ]; rfl⟩
    have defined : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), N v.val →
        (envOf { psE with env := v16 })[v.val]? = some i →
        ∃ x, (selfEntry X.runtime σ1 X.base values).frame.regs (slot X.entry v) = some x := by
      intro v i hNv hv
      obtain ⟨q, x, -, hx, rfl⟩ := named v i hNv hv
      obtain ⟨hqa, ex⟩ := List.getElem?_eq_some_iff.mp hx
      obtain ⟨vl, vget⟩ := BeamcProofs.SsaSym.Ext.mapM_get
        (show (a.val.map (·.val)).mapM (denote (absArena arE) Es) = some values from hden)
      have hq' : q < (a.val.map (·.val)).length := by simpa using hqa
      have hd := vget q hq' (by rw [vl]; exact hq')
      simp only [List.getElem_map, ex] at hd
      exact ⟨_, (param v _ hNv hv).2.1.symm.trans hd⟩
    -- a parameter of the function is not marked
    have nraw : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), N v.val →
        (envOf { psE with env := v16 })[v.val]? = some i → ¬ RawId X.f v := by
      intro v i hNv hv
      obtain ⟨q, x, hq, -, -⟩ := named v i hNv hv
      exact S.raw.entry sb h0 v (List.mem_of_getElem? hq)
    have run' := ResPlus.after ⟨_, _, _, quiet_term hbu ⟨at1.md, at1.pc⟩ nbif, hstep, .refl _, rfl⟩ run
    exact ⟨Es, _, _,
      { envT := envT, lit := hlit, names := hnames, link := linkE, vin := vinE,
        noDead := fun i u t v hu hv hd => by
          have hne : i ≠ NONE := by
            have hle := finE.2.1; have hlt : i < (absArena arE).length := by
              simp only [absArena, List.length_map]; exact (List.getElem?_eq_some_iff.mp hu).1
            omega
          refine ⟨fun he => ?_, fun hr => ?_⟩
          · rcases bound_cases S.uniq hsb bind he with ⟨-, hold⟩ | ⟨q, x, hq, hx, rfl⟩
            · obtain ⟨_, _, -, -, -, -, hps_eq, -⟩ :=
                BeamcProofs.RouteB.Checker.SelfTail.src_term_selfTail_inv hst hbu hterm
              have hold' : (envOf z'.2.1)[u.val]? = some i := by rwa [← hps_eq] at hold
              have hreg := (at1.env.1 u i hold' hne).2
              obtain ⟨y0, hy0⟩ := at1.env.2.2.2.2 u i hold' hne
              obtain ⟨y, hy⟩ := BeamcProofs.SsaSym.Ext.RegIs.some hreg hy0
              have p_st := (BeamcProofs.CertCheck.CutWalk.termFr _ _ _ _ _ _ _ _ _ _ _ hst).2 finE.1 bdE
              have hyE : denote (absArena arE) Es i = some y := by
                rw [← BeamcProofs.SsaSym.denote_prefix Es p_st i (at1.env.1 u i hold' hne).1]
                exact hy
              exact deadRaw_not_denote hd hyE
            · obtain ⟨hqa, ex⟩ := List.getElem?_eq_some_iff.mp hx
              obtain ⟨vl, vget⟩ := BeamcProofs.SsaSym.Ext.mapM_get
                (show (a.val.map (·.val)).mapM (denote (absArena arE) Es) = some values from hden)
              have hq' : q < (a.val.map (·.val)).length := by simpa using hqa
              have hdx := vget q hq' (by rw [vl]; exact hq')
              simp only [List.getElem_map, ex] at hdx
              exact deadRaw_not_denote hd hdx
          · have hsub := sil_readableSub hsil
            obtain ⟨_, _, -, -, -, -, hps_eq, -⟩ :=
              BeamcProofs.RouteB.Checker.SelfTail.src_term_selfTail_inv hst hbu hterm
            have hndE := DeadIsMapGet.grow (BeamcProofs.SsaSym.Ext.ext_prefix (frS.2 finE.1 bdE)) vin hnd
            have h0 := (hndE i t v hd hv).2 u hu
            obtain ⟨_, -, -, rd, -⟩ := bind_params_spec bind
            rw [rd, hps_eq] at hr
            exact h0.2 (hsub u.val hr),
        run := run'.via,
        er := by
          rw [BeamcProofs.Opt.FullPassSound.eraseInternalEvents_append, er, List.append_nil, er1]; rfl
        pk := ProcKeep.trans pk ⟨rfl, rfl, rfl, rfl, fun _ => rfl, nofun⟩
        fin := finE, md := md1, pc := pc1, safe := safeFrom_next at1.safe hstep,
        reach := by rw [ht1]; exact reach1
        vals := srcVals_seen fun v i hNv hv _ => (param v i hNv hv).1
        seen := fun v i hNv hv br => seen_of hv
          (fun _ => .of_eq (nraw v i hNv hv) (param v i hNv hv).2.1)
          (fun e _ => by have := (param v i hNv hv).1; omega) br
        lane := fun v i hNv hv _ => (param v i hNv hv).2.2
        const := by
          rw [ht1]
          exact BeamcProofs.RouteB.Checker.CutBoot.constRegs_entry S.uniq _ _ _
        defined := fun v i hNv hv hn => .inl (seen_defined hv hn
          (.of_eq (nraw v i hNv hv) (param v i hNv hv).2.1) (defined v i hNv hv)) }, fun _ => .inr ⟨hne, nr, run'⟩⟩

end BeamcProofs.CertCheck.EdgeSrc
