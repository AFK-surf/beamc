import BeamcProofs.CertCheck.RaisedOff
import BeamcProofs.CertCheck.RetWord
import BeamcProofs.CertCheck.SrcBarPart

/-!
# The src side of a paired barrier whose call raised (EVENT-STEP, U1; P2)

The machine's call answered `THE_NON_VALUE` and the source's `CallBif` left by its exception edge in one step
(`RaisedStep`). `srcPart_barrier_raised`: a path either claims that the call raised, and then its walk is at the edge's
block as the source is (`raised_walk`: the next listed block, or past the last one, `SrcOver`), or it claims that the
call came back, and then it has lost its source (`SrcOff`, `srcOff_of_exc`).

* `bind_params_nil`, `handler_ok`: an exception edge's block takes no parameter, and its id is not `NONE`;
* `all_fresh_spec`: on a path that claims a raise every result of the call is a `Fresh` node, so no pending value is a
  result of it and the value map stays (`excVn_eq`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.PendPin (Pend PendVal Rets)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped valLane NONE)
open BeamcProofs.SsaSym.Ext (absArena ResVia Quiet AtBarrier Log ext_prefix iteB_f iteB_t iteP_f iteP_t
  src_row_not_left)
open BeamcProofs.Opt.FullPassSound.Gvn (position_eq)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand blockPc)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! ## The checker's side -/

/-- **`all_fresh` accepts `Fresh` nodes only.** -/
theorem all_fresh_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {res : Slice Std.U32}
    (h : certcheck_mach.path_check.all_fresh ar res = ok true) :
    ∀ r ∈ res.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k) := by
  unfold certcheck_mach.path_check.all_fresh certcheck_mach.path_check.all_fresh_loop at h
  have H : true = true → ∀ r ∈ res.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k) := by
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun st : Bool × Std.Usize => st.1 = true →
        ∀ r ∈ res.val.take st.2.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k))
      (fun b : Bool => b = true → ∀ r ∈ res.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k))
      (fun st st' hI hs => ?_) (fun st y hI hs => ?_) _ _ ?_ h
    · obtain ⟨ok1, d⟩ := st
      change certcheck_mach.path_check.all_fresh_loop.body ar res ok1 d = ok (cont st') at hs
      unfold certcheck_mach.path_check.all_fresh_loop.body at hs
      by_cases hlt : d < Slice.len res
      swap
      · have hs := iteP_f hlt hs
        simp at hs
      replace hs := iteP_t hlt hs
      cases ok1 with
      | false =>
        have hs := iteB_f rfl hs
        simp at hs
      | true =>
        replace hs := iteB_t rfl hs
        obtain ⟨i1, hi1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨n, hn, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨ok2, hok, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨d1, hd1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        have e := Result.ok_injective hs
        simp only [ControlFlow.cont.injEq] at e
        subst e
        obtain ⟨hr, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi1
        have node := BeamcProofs.CertCheck.ArenaOk.get_ok hn
        have hd := BeamcProofs.Ssa.add1_ok _ _ hd1
        intro he r hrm
        simp only at he hrm hI hd
        rw [hd, List.take_succ_eq_append_getElem hr] at hrm
        rcases List.mem_append.mp hrm with hm | hm
        · exact hI trivial r hm
        · obtain rfl := List.mem_singleton.mp hm
          subst he
          cases n <;> first | exact ⟨_, node⟩ | (simp at hok)
    · obtain ⟨ok1, d⟩ := st
      change certcheck_mach.path_check.all_fresh_loop.body ar res ok1 d = ok (done y) at hs
      unfold certcheck_mach.path_check.all_fresh_loop.body at hs
      by_cases hlt : d < Slice.len res
      · replace hs := iteP_t hlt hs
        cases ok1 with
        | false =>
          have hs := iteB_f rfl hs
          have e := Result.ok_injective hs
          simp only [ControlFlow.done.injEq] at e
          intro hy
          rw [← e] at hy
          cases hy
        | true =>
          replace hs := iteB_t rfl hs
          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          simp at hs
      · replace hs := iteP_f hlt hs
        have e := Result.ok_injective hs
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro hy r hr
        refine hI hy r ?_
        have hle : res.val.length ≤ d.val := by
          have h' : ¬ d.val < res.val.length := hlt
          omega
        rw [List.take_of_length_le hle]
        exact hr
    · intro _ r hr
      simp at hr
  exact H rfl

/-- **An edge to a block without parameters binds nothing.** -/
theorem bind_params_nil {f : BeamcCore.Opt.ssa.SsaFunction} {t : Std.U32} {tb : BeamcCore.Opt.ssa.SsaBlock}
    {a : alloc.vec.Vec Std.U32} (ht : f.blocks.val[t.val]? = some tb) (hp : tb.params.val = [])
    (ha : a.val = []) (p : certcheck_mach.path_check.P) :
    certcheck_mach.path_check.bind_params f p t a.deref = ok (true, p) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp ht
  have hc : (UScalar.cast .Usize t).val = t.val := BeamcProofs.SsaSym.Ext.cast_usize_val (u := t) rfl
  have hlen : (alloc.vec.Vec.len (f.blocks.val[t.val]).params != Slice.len a.deref) = false := by
    have e : alloc.vec.Vec.len (f.blocks.val[t.val]).params = Slice.len a.deref := by
      apply UScalar.eq_of_val_eq
      show (f.blocks.val[t.val]).params.val.length = a.deref.val.length
      rw [hp, BeamcProofs.Ssa.deref_val, ha]
    simp [e]
  have hloop : certcheck_mach.path_check.bind_params_loop p a.deref (f.blocks.val[t.val]).params 0#usize = ok p := by
    unfold certcheck_mach.path_check.bind_params_loop
    have h0 : ¬ (0#usize : Std.Usize) < alloc.vec.Vec.len (f.blocks.val[t.val]).params := by
      intro h
      have h' : (0#usize : Std.Usize).val < (f.blocks.val[t.val]).params.val.length := h
      rw [hp] at h'
      simp at h'
    rw [loop]
    simp only [certcheck_mach.path_check.bind_params_loop.body, if_neg h0, Std.bind_ok]
  unfold certcheck_mach.path_check.bind_params
  simp only [lift, Std.bind_ok]
  rw [vidx_get _ _ (by rw [hc]; exact lt)]
  simp only [Std.bind_ok, hc, hlen, hloop, Bool.false_eq_true, if_false]

/-- **The block of an exception edge** takes no parameter, and its id is not `NONE` (`small`: the function has fewer
than `2 ^ 32` blocks). -/
theorem handler_ok {f : BeamcCore.Opt.ssa.SsaFunction} (st : BeamcProofs.Ssa.StructOK f)
    (small : f.blocks.val.length < 2 ^ 32) {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {d : BeamcCore.Opt.ssa.ValId} {m fn : Std.U32} {xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {t : BeamcCore.Opt.ssa.BlockId} (hb : f.blocks.val[b]? = some sb)
    (hi : sb.instrs.val[k]? = some (.CallBif d m fn xs (some t))) :
    (t : Std.U32) ≠ ssa_sym.sym.NONE ∧ ∃ tb, f.blocks.val[t.val]? = some tb ∧ tb.params.val = [] := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨li, e⟩ := List.getElem?_eq_some_iff.mp hi
  have h := (st.2 b lt).2 k li
  rw [e] at h
  obtain ⟨ht, hp⟩ := h t rfl
  refine ⟨fun he => ?_, _, List.getElem?_eq_getElem ht, hp⟩
  have hv := congrArg (·.val) he
  have hn : (ssa_sym.sym.NONE : Std.U32).val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
  simp only [hn] at hv
  omega

/-- **The block of a `MapGetElements` failure edge** takes no parameter, and its id is not `NONE`. -/
theorem prim_handler_ok {f : BeamcCore.Opt.ssa.SsaFunction} (st : BeamcProofs.Ssa.StructOK f)
    (small : f.blocks.val.length < 2 ^ 32) {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {t : BeamcCore.Opt.ssa.BlockId} (hb : f.blocks.val[b]? = some sb)
    (hi : sb.instrs.val[k]? = some (.Prim ds .MapGetElements xs (some t))) :
    (t : Std.U32) ≠ ssa_sym.sym.NONE ∧ ∃ tb, f.blocks.val[t.val]? = some tb ∧ tb.params.val = [] := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨li, e⟩ := List.getElem?_eq_some_iff.mp hi
  have h := (st.2 b lt).2 k li
  rw [e] at h
  obtain ⟨ht, hp⟩ := h t rfl
  refine ⟨fun he => ?_, _, List.getElem?_eq_getElem ht, hp⟩
  have hv := congrArg (·.val) he
  have hn : (ssa_sym.sym.NONE : Std.U32).val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
  simp only [hn] at hv
  omega

/-- **The block of a `CallDirect` exception edge** takes no parameter, and its id is not `NONE`. -/
theorem handler_ok_direct {f : BeamcCore.Opt.ssa.SsaFunction} (st : BeamcProofs.Ssa.StructOK f)
    (small : f.blocks.val.length < 2 ^ 32) {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fn : Std.U32} {xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {t : BeamcCore.Opt.ssa.BlockId} (hb : f.blocks.val[b]? = some sb)
    (hi : sb.instrs.val[k]? = some (.CallDirect ds fn xs (some t))) :
    (t : Std.U32) ≠ ssa_sym.sym.NONE ∧ ∃ tb, f.blocks.val[t.val]? = some tb ∧ tb.params.val = [] := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨li, e⟩ := List.getElem?_eq_some_iff.mp hi
  have h := (st.2 b lt).2 k li
  rw [e] at h
  obtain ⟨ht, hp⟩ := h t rfl
  refine ⟨fun he => ?_, _, List.getElem?_eq_getElem ht, hp⟩
  have hv := congrArg (·.val) he
  have hn : (ssa_sym.sym.NONE : Std.U32).val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
  simp only [hn] at hv
  omega

/-- **The symbols of a `CallBif` have its exception edge.** -/
theorem callBif_sym_exit {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {d : BeamcCore.Opt.ssa.ValId} {m fn : Std.U32} {xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {t : BeamcCore.Opt.ssa.BlockId} {args : Slice Std.U32} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (h : certcheck_mach.path_check.instr_sym ar f (.CallBif d m fn xs (some t)) args = ok (s3, ar2)) :
    s3.exit = some t := by
  unfold certcheck_mach.path_check.instr_sym at h
  simp only [Std.bind_ok] at h
  obtain ⟨defs, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

/-- **The symbols of a `CallDirect` have its exception edge** when it has one result. -/
theorem callDirect_sym_exit {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {fn : Std.U32} {xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {t : BeamcCore.Opt.ssa.BlockId} {args : Slice Std.U32} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (h : certcheck_mach.path_check.instr_sym ar f (.CallDirect ds fn xs (some t)) args = ok (s3, ar2))
    (hd : ds.val.length = 1) :
    s3.exit = some t := by
  unfold certcheck_mach.path_check.instr_sym at h
  obtain ⟨⟨ins1, dst⟩, hpre, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpre)
  change (if alloc.vec.Vec.len ds = 1#usize then _ else _) = ok _ at h
  have hlen : alloc.vec.Vec.len ds = 1#usize := UScalar.eq_of_val_eq hd
  rw [if_pos hlen] at h
  obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

section Walk

/-- **The row that leaves its block along an edge** is the block's failure row, taken. -/
theorem raisedAt_step {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z z' : BState}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs)) z z')
    (hl : z'.2.2.2.2 = some (.Edge t a)) :
    ∃ (ps' : certcheck_mach.path_check.P) (st1 : Std.U32), z'.2.1 = { ps' with step := st1 } ∧
      certcheck_mach.path_check.src_row z.1 f px z.2.1 bu z.2.2.2.1 true z.2.2.1 =
        ok (.Left t a, z'.1, ps', z'.2.2.1) ∧ fr ≠ ssa_sym.sym.NONE ∧ fr.val = z.2.2.2.1.val := by
  obtain ⟨arz, ps, w, k, left⟩ := z
  obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, -, -, rfl⟩ := blk_cont h
  simp only at hl ⊢
  subst hl
  cases r with
  | Next => simp [certcheck_mach.path_check.row_left] at hleft
  | Bad e => simp [certcheck_mach.path_check.row_left] at hleft
  | Left t' a' =>
    simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq,
      certcheck_mach.path_check.SrcOut.Edge.injEq] at hleft
    obtain ⟨rfl, rfl⟩ := hleft
    cases takes with
    | false => exact absurd hrow src_row_not_left
    | true => exact ⟨ps1, st1, rfl, hrow, htk.mp rfl⟩

/-- **The walk after a row that left its block along an edge**: at the next listed block, the edge's, or past the last
one. -/
theorem raised_walk {x xe : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe) {ye}
    (last : walkBody f px pc xe = ok (done ye)) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) {b : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z z' : BState}
    (r : RowAt f px pc x b sb bu fr z)
    (step : ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs)) z z') {t : Std.U32}
    {a : alloc.vec.Vec Std.U32} (hl : z'.2.2.2.2 = some (.Edge t a)) :
    ∃ bi1 : Std.Usize,
      (∃ psL, ContStep (walkBody f px pc) x (z'.1, psL, z'.2.2.1, .Edge t a, bi1, true) ∧
        (pc.f_blocks.val[bi1.val]?.map (·.val)) = some t.val ∧
        certcheck_mach.path_check.bind_params f z'.2.1 t a.deref = ok (true, psL)) ∨
      (ContStep (walkBody f px pc) x (z'.1, z'.2.1, z'.2.2.1, .Edge t a, bi1, false) ∧
        x.2.2.2.2.1.val = pc.f_blocks.val.length - 1) := by
  rcases Relation.ReflTransGen.cases_head ch with rfl | ⟨x1, hs, rest⟩
  · exact (last_not_going last r.going r.blk).elim
  have nb1 := step_nb hs rest nb
  have hbk := r.blk
  rw [← r.hbu] at hbk
  have hsb : f.blocks.val[bu.val]? = some sb := by rw [r.hbu]; exact r.hsb
  have hrows := r.rows
  obtain ⟨arm1, ha1, hf1⟩ := r.harm
  obtain ⟨ar, ps, w, out, bi, going⟩ := x
  obtain ⟨-, hbilt, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hs
  simp only at hbk hrows ha1
  have hbi1v : bi1.val = bi.val + 1 := by
    have := UScalar.add_equiv bi 1#usize
    rw [hbi1] at this; simp at this; simpa using this.2.1
  obtain ⟨bu', ps2, ⟨hbi, arm, sb', fr', nfail, arR, psR, wR, left, k1, hbu, harm, hsb', hfr, -, chR, stop,
    tl⟩, after⟩ :=
    src_block_spec hblk nb1
  obtain rfl : bu' = bu := by
    apply UScalar.eq_of_val_eq
    rw [List.getElem?_eq_getElem hbi] at hbk
    simp only [Option.map_some, Option.some.injEq] at hbk
    rw [hbu]; exact hbk
  obtain rfl : sb' = sb := Option.some.inj (hsb'.symm.trans hsb)
  obtain rfl : arm1 = arm := Option.some.inj (ha1.symm.trans harm)
  obtain rfl : fr = fr' := Result.ok_injective (hf1.symm.trans hfr)
  -- the row loop stops there: a row left the block
  have e : z' = (arR, psR, wR, k1, left) := by
    rcases Relation.ReflTransGen.cases_head (rtg_to_last (hrows.tail step) chR (blk_stop stop)) with e | ⟨d, hd, -⟩
    · exact e
    · obtain ⟨a0, p0, w0, k0, l0⟩ := z'
      have h0 : l0 = none := (blk_cont hd).2.1
      simp only at hl
      rw [h0] at hl
      cases hl
  subst e
  simp only at hl ⊢
  subst hl
  rcases tl with ⟨ho, rfl, rfl, rfl⟩ | ⟨h, -⟩
  swap
  · cases h
  obtain rfl := Option.some.inj ho
  refine ⟨bi1, ?_⟩
  rcases after with ⟨t', a', he, ⟨hm, hb1, hb2, hbd⟩ | ⟨hm, hlen, hp⟩⟩ | ⟨h, -, -⟩
  · obtain ⟨rfl, rfl⟩ := certcheck_mach.path_check.SrcOut.Edge.inj he
    subst hm
    refine .inl ⟨ps1, hs, ?_, hbd⟩
    rw [hbi1v, List.getElem?_eq_getElem hb1, hb2]
    rfl
  · subst hm hp
    exact .inr ⟨hs, by omega⟩
  · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

end Walk

/-! ## The source's side -/

/-- A PC names one position of the function. -/
theorem pos_uniq {X : CutCtx World} {b b' k k' : Nat} {sb sb' : BeamcCore.Opt.ssa.SsaBlock}
    (hb : X.f.blocks.val[b]? = some sb) (hb' : X.f.blocks.val[b']? = some sb') (hk : k ≤ sb.instrs.val.length)
    (hk' : k' ≤ sb'.instrs.val.length)
    (e : blockPc X.f X.base b + k = blockPc X.f X.base b' + k') : sb' = sb ∧ k' = k := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.mp hb'
  obtain ⟨rfl, rfl⟩ := position_eq X.f X.base lt lt' hk hk' e
  exact ⟨rfl, rfl⟩

/-- **The source's `CallBif` raised**: at `σ1` the source is at a builtin's call with an exception edge, the builtin
raises on the operands there, and the source's step ends in `σ'`. (`isApply`, `exports`: with a handler landing on the
edge the row is a protected import call, which is the builtin's only if the export table says so.) -/
def RaisedStep (X : CutCtx World) (σ1 σ' : State World) : Prop :=
  (∃ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (d : BeamcCore.Opt.ssa.ValId) (m fn : Std.U32)
    (xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (t : BeamcCore.Opt.ssa.BlockId), ∃ vs exc process trace e,
    X.f.blocks.val[b]? = some sb ∧ sb.instrs.val[k]? = some (.CallBif d m fn xs (some t)) ∧
    σ1.frame.point.pc = blockPc X.f X.base b + k ∧
    (xs.val.map (operand X.entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs ∧
    X.runtime.callBif σ1.process σ1.currentModule m.val fn.val vs = (.raised exc, process, trace) ∧
    X.runtime.isApply m.val fn.val vs.length = false ∧ X.code.exports m.val fn.val vs.length = .builtin ∧
    BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ1 = .next e σ') ∨
  (∃ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (fn : Std.U32)
    (xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (t : BeamcCore.Opt.ssa.BlockId)
    (xt : BeamcProofs.Spec.FullSsa.ExceptionTarget),
    X.f.blocks.val[b]? = some sb ∧ sb.instrs.val[k]? = some (.CallDirect ds fn xs (some t)) ∧
    σ1.frame.point.pc = blockPc X.f X.base b + k ∧
    BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionTarget X.f X.base t = some xt ∧
    σ'.currentModule = X.m ∧ σ'.frame.point.pc = blockPc X.f X.base t.val ∧
    σ'.frame.regs = σ1.frame.regs ∧
    BeamcProofs.Top.SafeFrom (BeamcProofs.Spec.FullSsa.step X.runtime X.code) σ')

set_option maxHeartbeats 3000000 in
/-- **`SrcPart` across a paired barrier whose call raised.** `run`, `stop`: the source's silent run to the row, one for
every path; `row`: the raise there; `word`: the call's result is pinned to `THE_NON_VALUE` after it. -/
theorem srcPart_barrier_raised (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd X.segs.val[ci.val])
    {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (no2 : ar2.overflow = false)
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
    (nf : ¬ IsFunArity op imm)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {σs σ1 σ' : State World}
    {rv rv' : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv)
    -- the target's valuation before the step
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {Vw : BeamcProofs.Sim.HeapView → Prop}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {npin : Nat → Option (BitVec 64)}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn RT hv cm ma vn npin
      psT.lits (y.1, y.2.1)) (fa : Facts ar) (lk : X.LinkOk) (lf : X.LitFacts)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (small : X.f.blocks.val.length < 2 ^ 32)
    -- the call
    {trs : BeamcProofs.Spec.Trace} (run : ResVia (Quiet X.f X.base X.m) X.runtime X.code σs trs σ1)
    (stop : AtBarrier X.f X.base σ1) (row : RaisedStep X σ1 σ') {npin' : Nat → Option (BitVec 64)}
    (word : ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] →
      npin' r.val = some BeamcProofs.Sim.MachEv.theNonValue) :
    SrcPart X c σ' pi ci ar0 w0 ps' (excVn psT ps' npin vn) pw st2.epoch.val rv' ∨
      SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin' := by
  by_cases hoff : SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin'
  · exact .inr hoff
  refine .inl ?_
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hep : st.epoch = y.2.1.epoch := by
    have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R hi (.inr (fun k hk => by cases hk))
      (.inr ⟨.inl hy, rfl⟩)
    rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · cases hk
    · exact UScalar.eq_of_val_eq h
  have pre : y.1.nodes.val <+: ar.nodes.val :=
    rtg_grow R gcG (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  intro arS0 psS0 wS0 hs
  obtain ⟨-, -, -, hnb0, ⟨res, hbar⟩, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  obtain ⟨he2, -, -, bar0, hbS, hbT, hbe⟩ := barrier_lits R ht hy hs hpc hsg hi hte
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, σp, sil, sy, hnp, hmod, hpcσ, env, envT, hlit,
    hnames, ⟨link, vin⟩, hnd, pend, eps, reach, safe⟩ |
    ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
  swap
  · -- the source has left: it has no barrier pair to come
    exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hbar).1
    have hbars : psS.bars = psS0.bars := congrArg (·.1) g10
    rw [hbars] at g6
    omega
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma) (Vw := Vw) hep al pre
    hlit hnames
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ2, tr2, h1, h2, h5, hn, st1, er1, at1, -, g, pk1, hreadZ⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv termL hs sy hnp
      hmod hpcσ env S link (fun i t v hd hv u => (hnd i t v hd hv).2 u) eps reach safe
      (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
      (fun _ h => litTuplesOk_of_facts lf hlit hnames.1 h)
  obtain ⟨tr2, st1, -, -⟩ := sil.1.andThen st1 er1 pk1
  have hsb : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
    srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨⟨nov, bd, -⟩, preZ, logZ, curZ, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
  have gz : arS.nodes.val <+: z.1.nodes.val := ext_prefix (g.2 nov (by omega))
  obtain ⟨link', vin'⟩ := ValLinkV.grow gz vin link
  have pendZ : PendVal pw z.1 psT vn Es := pend.of_push gz rfl fun _ hb => hb
  obtain ⟨b1, k1, sb1, ins1, hb1, hi1, hpc1, t0, ht_ins1, tne, tb, htb, hpar⟩ :
      ∃ (b1 k1 : Nat) (sb1 : BeamcCore.Opt.ssa.SsaBlock) (ins1 : BeamcCore.Opt.ssa.SsaInstr),
      X.f.blocks.val[b1]? = some sb1 ∧ sb1.instrs.val[k1]? = some ins1 ∧
      σ1.frame.point.pc = blockPc X.f X.base b1 + k1 ∧
      ∃ (t : BeamcCore.Opt.ssa.BlockId),
        BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit ins1 = some t ∧
        (t : Std.U32) ≠ ssa_sym.sym.NONE ∧
        ∃ tb, X.f.blocks.val[t.val]? = some tb ∧ tb.params.val = [] := by
    rcases row with ⟨b1, k1, sb1, d, m, fn, xs, t, _, _, _, _, _, hb1, hi1, hpc1, -⟩ |
      ⟨b1, k1, sb1, ds, fn, xs, t, _, hb1, hi1, hpc1, -⟩
    · obtain ⟨tne, tb, htb, hpar⟩ := handler_ok S.struct small hb1 hi1
      exact ⟨b1, k1, sb1, _, hb1, hi1, hpc1, t, rfl, tne, tb, htb, hpar⟩
    · obtain ⟨tne, tb, htb, hpar⟩ := handler_ok_direct S.struct small hb1 hi1
      exact ⟨b1, k1, sb1, _, hb1, hi1, hpc1, t, rfl, tne, tb, htb, hpar⟩
  have lt1 := (List.getElem?_eq_some_iff.mp hi1).1
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, ar', ps1, w', hterm, -, -⟩ | hrais
  · -- the path claims that the call came back
    refine (hoff ?_).elim
    have h2' : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
      { h2 with rows := h2.rows.tail hstep, left := hl }
    obtain ⟨okZ', -⟩ := src_sync_facts_of hA hs
      (srcSync_row (b0 := cutBlock X c) (hpc := hpc) (hpx := hpx) h1 h2') hnb0 (fun _ he => absurd he hne)
    obtain ⟨arz, ps, w, k0, left⟩ := z
    have hleft0 := h2.left
    simp only at hleft0
    subst hleft0
    obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1', k1', -, hrow, hleft, -, -, rfl⟩ := blk_cont hstep
    simp only at hl
    subst hl
    have hr := row_left_none hleft
    subst hr
    cases takes with
    | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    | false =>
    simp only at hq hn at1 logZ curZ preZ okZ'
    obtain ⟨blk, ins, uses, argsv, ara, hb, hins, huses, hsy, nov1, hnn, hbr⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply hrow (fun e => by rw [e] at hq; omega)
    rcases hbr with ⟨hedge, s3, arb, hsym, nov2, hbn⟩ | ⟨dst, m, fn, bargs, exc, b2, handler, hins', hb2, hop, he, -, hcall⟩
    swap
    · rw [h2.hbu, h2.hsb] at hb
      cases hb
      obtain ⟨_, _, b3, _, hb3, -, -, hop3, -, -⟩ := BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_meta hcall
      have hbz : ps.bars.val[ps.next_bar.val]? =
          some { step, op, imm, args, results := res, epoch := st.epoch } := by
        rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
      rw [hbz] at hb3
      cases hb3
      obtain ⟨key, hkey⟩ : ∃ key, certcheck_mach.path_check.barrier_key ins = ok (some key) := by
        rw [hins']
        unfold certcheck_mach.path_check.barrier_key
        simp only [he, Std.bind_ok]
        obtain ⟨imm0, himm0⟩ : ∃ v, mach_verify.segprod.bif_imm m fn (handler != ssa_sym.sym.NONE) = ok v := by
          unfold mach_verify.segprod.bif_imm mach_verify.segprod.two
          have hmax : 2 < Usize.max := by
            rcases System.Platform.numBits_eq with h | h <;>
              simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
          have hlen0 : (alloc.vec.Vec.new Std.U64).val.length < Usize.max := by
            simp only [alloc.vec.Vec.new, List.length_nil]
            exact Nat.lt_trans (by decide : 0 < 2) hmax
          obtain ⟨v1, hv1, hvv1⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U64) (UScalar.cast .U64 m) hlen0)
          have hlen1 : v1.val.length < Usize.max := by
            rw [hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.length_singleton]
            exact Nat.lt_trans (by decide : 1 < 2) hmax
          obtain ⟨v2, hv2, hvv2⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec v1 (UScalar.cast .U64 fn) hlen1)
          cases hb_own : (handler != ssa_sym.sym.NONE)
          · exact ⟨v2, by
              simp only [lift, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
              rw [hv1, Std.bind_ok, hv2, Std.bind_ok]⟩
          · have hlen2 : v2.val.length < Usize.max := by
              rw [hvv2, hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.singleton_append,
                List.length_cons, List.length_nil]
              exact hmax
            obtain ⟨v3, hv3, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
              (alloc.vec.Vec.push_spec v2 1#u64 hlen2)
            exact ⟨v3, by
              simp only [lift, ↓reduceIte, Std.bind_ok]
              rw [hv1, Std.bind_ok, hv2, Std.bind_ok, hv3]⟩
        rw [himm0, Std.bind_ok, BeamcProofs.SsaSym.Ext.clone_valid bargs, Std.bind_ok]
        exact ⟨_, rfl⟩
      obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey (by rw [hins']; rfl) (by rw [hins']; rfl))
      obtain ⟨hse, hke⟩ := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1.symm.trans at1.pc)
      have hins0 := hins
      rw [hse, hke, hi1] at hins0
      obtain rfl := Option.some.inj hins0
      cases hins'
      cases exc with
      | none => simp [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit] at ht_ins1
      | some h =>
        simp [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit] at ht_ins1
        simp [certcheck_mach.path_check.exit_block] at he
        have hh_ne : handler ≠ ssa_sym.sym.NONE := by
          rw [← he, ht_ins1]; exact tne
        have hcb_ok := hcall
        unfold certcheck_mach.path_check.call_bif_apply_row at hcb_ok
        by_cases hnp : ps.next_pair ≥ X.cert.paths.val[pi.val].pairs.len
        · rw [if_pos hnp] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hnp] at hcb_ok
        by_cases hnb : ps.next_bar ≥ ps.bars.len
        · rw [if_pos hnb] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hnb] at hcb_ok
        obtain ⟨⟨ts, ss⟩, hpair_c, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨b', hbar', hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨imm_ok, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        by_cases h3 : (ts != b'.step) = true
        · rw [if_pos h3] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg h3] at hcb_ok
        by_cases h4 : (ss != ps.step) = true
        · rw [if_pos h4] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg h4] at hcb_ok
        by_cases h5 : (b'.op != certcheck_mach.path_check.B_CALL_APPLY) = true
        · rw [if_pos h5] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg h5] at hcb_ok
        by_cases h6 : imm_ok = true
        swap
        · rw [if_neg h6] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_pos h6] at hcb_ok
        obtain ⟨i1c, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        by_cases h7 : (b'.args.len != i1c) = true
        · rw [if_pos h7] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg h7] at hcb_ok
        obtain ⟨i4, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨⟨m_want, ar1c⟩, h_imm1, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨i5, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨⟨f_want, ar2c⟩, h_imm2, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        change (if ar2c.overflow = true then _ else _) = _ at hcb_ok
        by_cases hov2 : ar2c.overflow = true
        · rw [if_pos hov2] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hov2] at hcb_ok
        obtain ⟨m_got, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨f_got, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        by_cases hm : (m_got != m_want) = true
        · rw [if_pos hm] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hm] at hcb_ok
        by_cases hf : (f_got != f_want) = true
        · rw [if_pos hf] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hf] at hcb_ok
        obtain ⟨⟨ar3c, _, ok1⟩, hloop, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        change (if ok1 = true then _ else _) = _ at hcb_ok
        by_cases hok1 : ok1 = true
        swap
        · rw [if_neg hok1] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_pos hok1] at hcb_ok
        obtain ⟨b1c, hb1c, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨res_b, hres_b, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨i6c, hi6c, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨i7c, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨⟨s_instr, ar4c⟩, h_isym, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        change (if ar4c.overflow = true then _ else _) = _ at hcb_ok
        by_cases hov4 : ar4c.overflow = true
        · rw [if_pos hov4] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hov4] at hcb_ok
        change (if (s_instr.defs.len != res_b.len) = true then _ else _) = _ at hcb_ok
        by_cases hlen : (s_instr.defs.len != res_b.len) = true
        · rw [if_pos hlen] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hlen] at hcb_ok
        obtain ⟨b_rn, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        by_cases hbrn : b_rn = true
        swap
        · rw [if_neg hbrn] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_pos hbrn] at hcb_ok
        have hh_bne : (handler != ssa_sym.sym.NONE) = true := bne_iff_ne.mpr hh_ne
        rw [if_pos hh_bne] at hcb_ok
        obtain ⟨⟨ex, ar5c, ps1c, work2c⟩, hex_c, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        change (if ex = certcheck_mach.path_check.EXC_RAISED then _ else _) = _ at hcb_ok
        by_cases hexr : ex = certcheck_mach.path_check.EXC_RAISED
        · rw [if_pos hexr] at hcb_ok
          obtain ⟨_, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hexr] at hcb_ok
        change (if (ex != opt_verify.VALID) = true then _ else _) = _ at hcb_ok
        by_cases hexv : (ex != opt_verify.VALID) = true
        · rw [if_pos hexv] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hexv] at hcb_ok
        have hex_valid : ex = opt_verify.VALID := by
          by_contra hne_v
          exact hexv (bne_iff_ne.mpr hne_v)
        obtain ⟨_, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨_, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨⟨_, _⟩, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨⟨-, -⟩, rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective hcb_ok)
        obtain ⟨hlt_b, hg_b⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbar'
        have hbar'_eq : ps.bars.val[ps.next_bar.val]? = some b' :=
          (List.getElem?_eq_getElem hlt_b).trans (congrArg some hg_b.symm)
        rw [hbar'] at hb1c
        have hb1_eq : b' = b1c := Result.ok_injective hb1c
        rw [← hb1_eq] at hres_b
        have hres_eq : res_b = b'.results := by
          unfold alloc.vec.CloneVec.clone at hres_b
          obtain ⟨s, hs_c, hres_b⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres_b
          have sp := Slice.clone_spec (clone := liftFun1 core.clone.impls.CloneU32.clone) (s := b'.results.slice) (fun _ _ => rfl)
          rw [hs_c] at sp
          have hs' := (Aeneas.Std.WP.spec_ok _).mp sp
          subst hs'
          have := Result.ok_injective hres_b
          subst this
          rfl
        obtain ⟨nov1', bd1, -⟩ := okZ'
        have F : Fr arz ar1 :=
          (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
            ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ h_imm1).trans
              ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ h_imm2).trans
                ((BeamcProofs.RouteB.Checker.SrcFrame.gt_call_bif_apply_row_loop _ hloop).trans
                  ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ h_isym).trans
                    (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex_c)))))
        have pz : arz.nodes.val <+: ar1.nodes.val := ext_prefix (F.2 nov1' (by omega))
        have hi6_val : i6c.val = ps.next_bar.val + 1 := by
          have := UScalar.add_equiv ps.next_bar 1#usize
          rw [hi6c] at this
          simpa using this.2.1
        refine (hoff (srcOff_of_exc R ht hy hs hpc hsg hi hte hex_c (.inr ⟨hex_valid, hh_ne⟩)
          logZ (by simp only; rw [hi6_val, curZ, hn]) ?_
          (preZ.trans pz) fun bar r hb hr => ⟨_, word bar r hb hr, by simp⟩)).elim
        intro bar' hb'
        rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hb'] at hbar'_eq
        rw [hres_eq, Option.some.inj hbar'_eq]
    rcases hbn with ⟨hknd, key, psp, arp, rr, w1p, psq, arc, hkey, hpb, novp, -, hexc, hbind⟩ |
      ⟨-, key, psp, arp, rr, w1p, handler, hkey, hpb, novp, -, his, -⟩
    swap
    · exfalso
      rw [h2.hbu, h2.hsb] at hb; cases hb
      have hpos := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1)
      have hbz : ps.bars.val[ps.next_bar.val]? =
          some { step, op, imm, args, results := res, epoch := st.epoch } := by
        rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
      have hnm : op ≠ mach_verify.segprod.B_MUL := by
        intro hop
        obtain ⟨bar', hb', heop⟩ := pair_bar_op hpb
        rw [hbz] at hb'; cases hb'
        unfold certcheck_mach.path_check.is_prim_branch_only at his
        split at his
        · rename_i hk1
          exact absurd (heop.symm.trans hop) (by rw [hk1]; unfold certcheck_mach.path_check.B_PRIM mach_verify.segprod.B_MUL; decide)
        · exact absurd (Result.ok_injective his) (by decide)
      have hnas := pair_notArith hpb hkey hbz na hnm
      have hnfs := pair_notFunArity hpb hkey hbz nf
      obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey hnas hnfs)
      obtain ⟨hse, hke⟩ := hpos (hpc1.symm.trans at1.pc)
      rw [hse, hke, hi1] at hins
      obtain rfl := Option.some.inj hins
      unfold certcheck_mach.path_check.is_prim_branch_only at his
      split at his
      · rename_i hk1
        rcases row with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hb1', hi1', hpc1', -⟩ |
          ⟨_, _, _, _, _, _, _, _, hb1', hi1', hpc1', -⟩
        · obtain ⟨hse', hke'⟩ := pos_uniq hb1' hb1 (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
            (Nat.le_of_lt lt1) (hpc1'.symm.trans hpc1)
          have h' := hi1; rw [hse', hke', hi1'] at h'
          obtain rfl := Option.some.inj h'
          unfold certcheck_mach.path_check.barrier_key at hkey
          obtain ⟨_, -, hb1'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hb2'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1'
          obtain ⟨_, -, hb3'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb2'
          have := Option.some.inj (Result.ok_injective hb3')
          rw [← this] at hk1
          simp only [certcheck_mach.path_check.B_PRIM, certcheck_mach.path_check.B_CALL_BIF] at hk1
          exact absurd hk1 (by decide)
        · obtain ⟨hse', hke'⟩ := pos_uniq hb1' hb1 (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
            (Nat.le_of_lt lt1) (hpc1'.symm.trans hpc1)
          have h' := hi1; rw [hse', hke', hi1'] at h'
          obtain rfl := Option.some.inj h'
          unfold certcheck_mach.path_check.barrier_key at hkey
          obtain ⟨_, -, hb1'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
          obtain ⟨_, -, hb2'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1'
          obtain ⟨_, -, hb3'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb2'
          have := Option.some.inj (Result.ok_injective hb3')
          rw [← this] at hk1
          simp only [certcheck_mach.path_check.B_PRIM, certcheck_mach.path_check.B_CALL_DIRECT] at hk1
          exact absurd hk1 (by decide)
      · exact absurd (Result.ok_injective his) (by decide)
    rw [h2.hbu, h2.hsb] at hb
    cases hb
    have hbz : ps.bars.val[ps.next_bar.val]? =
        some { step, op, imm, args, results := res, epoch := st.epoch } := by
      rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
    have hnas := pair_notArith hpb hkey hbz na nm
    have hnfs := pair_notFunArity hpb hkey hbz nf
    obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey hnas hnfs)
    obtain ⟨hse, hke⟩ := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1.symm.trans at1.pc)
    have hins' := hins
    rw [hse, hke, hi1] at hins'
    obtain rfl := Option.some.inj hins'
    obtain ⟨handler, hexit, hex⟩ := hexc
    have hex_eq : s3.exit = some t0 := by
      rcases row with ⟨b1', k1', sb1', d, m, fn, xs, t, _, _, _, _, _, hb1', hi1', hpc1', -⟩ |
        ⟨b1', k1', sb1', ds, fn, xs, t, _, hb1', hi1', hpc1', -⟩
      · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
        have h' := hins; rw [hse', hke', hi1'] at h'
        obtain rfl := Option.some.inj h'
        have ht0' : t = t0 := by
          obtain ⟨hse0, hke0⟩ := pos_uniq hb1 hb1' (Nat.le_of_lt lt1)
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1) (hpc1.symm.trans hpc1')
          rw [hse0, hke0] at hi1'
          have := Option.some.inj (hi1.symm.trans hi1')
          rw [this] at ht_ins1
          exact Option.some.inj (by simpa [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit] using ht_ins1)
        rw [← ht0']
        exact callBif_sym_exit hsym
      · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
        have h' := hins; rw [hse', hke', hi1'] at h'
        obtain rfl := Option.some.inj h'
        have hd : ds.val.length = 1 := by
          by_contra hne1
          unfold certcheck_mach.path_check.instr_sym at hsym
          obtain ⟨⟨ins1', dst'⟩, hpre, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpre)
          change (if alloc.vec.Vec.len ds = 1#usize then _ else _) = ok _ at hsym
          have hlen : alloc.vec.Vec.len ds ≠ 1#usize := fun he => hne1 (congrArg (·.val) he)
          rw [if_neg hlen] at hsym
          simp only [ssa_sym.ssa.instr_sym_ext, ssa_sym.ssa.instr_sym,
            core.option.Option.is_some, ssa_sym.ssa.other, Std.bind_ok] at hsym
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hsym)
          rcases hknd with hknd | hknd <;> cases hknd
        have ht0' : t = t0 := by
          obtain ⟨hse0, hke0⟩ := pos_uniq hb1 hb1' (Nat.le_of_lt lt1)
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1) (hpc1.symm.trans hpc1')
          rw [hse0, hke0] at hi1'
          have := Option.some.inj (hi1.symm.trans hi1')
          rw [this] at ht_ins1
          exact Option.some.inj (by simpa [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit] using ht_ins1)
        rw [← ht0']
        exact callDirect_sym_exit hsym hd
    rw [hex_eq] at hexit
    have hh : handler = t0 := by
      unfold certcheck_mach.path_check.exit_block at hexit
      exact (Result.ok_injective hexit).symm
    rw [hh] at hex
    have novc := (BeamcProofs.SsaSym.Ext.exc_decide_facts hex).2.2 rfl novp
    -- the arenas
    have F : Fr arz arc := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
      ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym).trans
        ((BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans
          (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex)))
    have bdc : (absArena arc).length < NONE := by
      obtain ⟨nov1', bd1, -⟩ := okZ'
      have bd1' : (absArena ar1).length + 4 < NONE := bd1
      rw [hbind.arena] at bd1'
      omega
    have pz : arz.nodes.val <+: arc.nodes.val := ext_prefix (F.2 novc bdc)
    obtain ⟨nb1, held⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
    obtain ⟨bar1, hbar1, hrr, -, -⟩ := pair_barrier_shape hpb
    have logP : Log psp = Log ps := congrArg (·.1.1) held
    refine srcOff_of_exc R ht hy hs hpc hsg hi hte hex (.inr ⟨rfl, tne⟩) (logP.trans logZ) (by omega) ?_
      (preZ.trans pz) fun bar r hb hr => ⟨_, word bar r hb hr, by simp⟩
    intro bar' hb'
    rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hb'] at hbar1
    rw [hrr, Option.some.inj hbar1]
  · -- a `LeftTerm` is no `CallBif` row
    exfalso
    obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atBif h2.hsb hidx hterm)
    obtain ⟨hse, hke⟩ := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1) (Nat.le_of_eq hidx) (hpc1.symm.trans at1.pc)
    rw [hidx, hse] at hke
    omega
  -- the path claims the raise
  obtain ⟨z', t', a, hstep, hl, hq⟩ := id hrais
  obtain ⟨psr, st1', hzp, hrow, frn, frv⟩ := raisedAt_step hstep hl
  obtain ⟨t2, a2, ar2', ps2', w2', ins, uses, argsv, ara, -, hrow2, hins, huses, hsy, nov1, hnn,
    htk, ha⟩ := raisedAt_exc h2 hrais
  rw [hrow] at hrow2
  have er := Result.ok_injective hrow2
  simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at er
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := er
  have hnas : BeamcProofs.SsaSym.Ext.addSub ins = false := by
    rcases raised_call_exc (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais with
      ⟨_, _, _, _, _, hcbR⟩ | ⟨_, _, _, _, hcdR, -⟩ | ⟨_, _, _, hcbR⟩ <;>
    · obtain rfl := Option.some.inj (hins.symm.trans (by first | exact hcbR | exact hcdR))
      rfl
  have hnfs : BeamcProofs.SsaSym.Ext.funArityPrim ins = false := by
    rcases raised_call_exc (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais with
      ⟨_, _, _, _, _, hcbR⟩ | ⟨_, _, _, _, hcdR, -⟩ | ⟨_, _, _, hcbR⟩ <;>
    · obtain rfl := Option.some.inj (hins.symm.trans (by first | exact hcbR | exact hcdR))
      rfl
  have hkey0 : ∃ key, certcheck_mach.path_check.barrier_key ins = ok (some key) := by
    obtain ⟨ins', key, hins', hkey'⟩ := raisedAt_row h2 hrais
    rw [hins] at hins'; cases hins'; exact ⟨key, hkey'⟩
  obtain ⟨key0, hkey0⟩ := hkey0
  obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey0 hnas hnfs)
  obtain ⟨hse, hke⟩ := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1)
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1.symm.trans at1.pc)
  have hins' := hins
  rw [hse, hke, hi1] at hins'
  obtain rfl := Option.some.inj hins'
  have ⟨sync, ⟨novL, bdL, fuL⟩, logL, p_zz', n01, bar1, hbar1, hbb, h_af, hpair_eq, hreadZ', hdec1,
      md', pc', env', reach', safe'⟩ :
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 t'.val 0 z'.1 z'.2.1 ∧
      ArOK X.linked z'.1 ∧
      Log z'.2.1 = Log z.2.1 ∧
      BeamcProofs.SsaSym.Ext.absArena z.1 <+: BeamcProofs.SsaSym.Ext.absArena z'.1 ∧
      z.1.nodes.val <+: z'.1.nodes.val ∧
      ∃ bar1, z.2.1.bars.val[z.2.1.next_bar.val]? = some bar1 ∧ bar1 = bar0 ∧
      (∃ arF, z.1.nodes.val <+: arF.nodes.val ∧
        certcheck_mach.path_check.all_fresh arF (alloc.vec.Vec.deref bar0.results) = ok true) ∧
      (∃ barz, z.2.1.bars.val[z.2.1.next_bar.val]? = some barz ∧
        X.cert.paths.val[pi.val].pairs.val[z.2.1.next_pair.val]? = some (barz.step, z.2.1.step)) ∧
      ReadableSub z'.2.1 z.2.1 ∧
      z'.2.1.decided = z.2.1.decided ∧
      σ'.currentModule = X.m ∧ σ'.frame.point.pc = blockPc X.f X.base t'.val ∧
      BeamcProofs.SsaSym.Ext.EnvDenote (absArena z'.1) Es X.f X.entry z'.2.1 σ'.frame.regs (t'.val, 0) ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach X.f (t'.val, 0) ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' := by
    rcases htk with ⟨-, arb, s3, hsym, nov2, tk⟩ | ⟨dst, m, fn, bargs, exc, b2, hins_eq, hb2, hb2op, hexc, htne, hcb⟩
    swap
    · -- CallBif with B_CALL_APPLY arm
      have hcb_ok := hcb
      unfold certcheck_mach.path_check.call_bif_apply_row at hcb_ok
      by_cases hnp : z.2.1.next_pair ≥ X.cert.paths.val[pi.val].pairs.len
      · rw [if_pos hnp] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg hnp] at hcb_ok
      by_cases hnb : z.2.1.next_bar ≥ z.2.1.bars.len
      · rw [if_pos hnb] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg hnb] at hcb_ok
      obtain ⟨⟨ts, ss⟩, hpair_c, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨bar_c, hbar', hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨imm_ok, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      by_cases h3 : (ts != bar_c.step) = true
      · rw [if_pos h3] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg h3] at hcb_ok
      by_cases h4 : (ss != z.2.1.step) = true
      · rw [if_pos h4] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg h4] at hcb_ok
      by_cases h5 : (bar_c.op != certcheck_mach.path_check.B_CALL_APPLY) = true
      · rw [if_pos h5] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg h5] at hcb_ok
      by_cases h6 : imm_ok = true
      swap
      · rw [if_neg h6] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_pos h6] at hcb_ok
      obtain ⟨i1c, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      by_cases h7 : (bar_c.args.len != i1c) = true
      · rw [if_pos h7] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg h7] at hcb_ok
      obtain ⟨i4, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨⟨m_want, ar1c⟩, h_imm1, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨i5, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨⟨f_want, ar2c⟩, h_imm2, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      change (if ar2c.overflow = true then _ else _) = _ at hcb_ok
      by_cases hov2 : ar2c.overflow = true
      · rw [if_pos hov2] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg hov2] at hcb_ok
      obtain ⟨m_got, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨f_got, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      by_cases hm : (m_got != m_want) = true
      · rw [if_pos hm] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg hm] at hcb_ok
      by_cases hf : (f_got != f_want) = true
      · rw [if_pos hf] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg hf] at hcb_ok
      obtain ⟨⟨ar3c, _, ok1⟩, hloop, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      change (if ok1 = true then _ else _) = _ at hcb_ok
      by_cases hok1 : ok1 = true
      swap
      · rw [if_neg hok1] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_pos hok1] at hcb_ok
      obtain ⟨b1c, hb1c, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨res_b, hres_b, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨i6c, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨i7c, -, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨⟨s_instr, ar4c⟩, h_isym, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      change (if ar4c.overflow = true then _ else _) = _ at hcb_ok
      by_cases hov4 : ar4c.overflow = true
      · rw [if_pos hov4] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg hov4] at hcb_ok
      change (if (s_instr.defs.len != res_b.len) = true then _ else _) = _ at hcb_ok
      by_cases hlen : (s_instr.defs.len != res_b.len) = true
      · rw [if_pos hlen] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_neg hlen] at hcb_ok
      obtain ⟨b_rn, hb_rn, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      by_cases hbrn : b_rn = true
      swap
      · rw [if_neg hbrn] at hcb_ok
        exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_pos hbrn] at hcb_ok
      have hh_bne : (t' != ssa_sym.sym.NONE) = true := bne_iff_ne.mpr htne
      rw [if_pos hh_bne] at hcb_ok
      obtain ⟨⟨ex, ar5c, ps1c, work2c⟩, hex_c, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      change (if ex = certcheck_mach.path_check.EXC_RAISED then _ else _) = _ at hcb_ok
      by_cases hexr : ex = certcheck_mach.path_check.EXC_RAISED
      swap
      · rw [if_neg hexr] at hcb_ok
        change (if (ex != opt_verify.VALID) = true then _ else _) = _ at hcb_ok
        by_cases hexv : (ex != opt_verify.VALID) = true
        · rw [if_pos hexv] at hcb_ok
          exact absurd (Result.ok_injective hcb_ok) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
        rw [if_neg hexv] at hcb_ok
        obtain ⟨_, -, hcb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
        obtain ⟨_, -, hcb2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb1
        obtain ⟨⟨_, _⟩, -, hcb3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb2
        exact absurd (Result.ok_injective hcb3) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
      rw [if_pos hexr] at hcb_ok
      obtain ⟨ps2c, hcl_c, hcb_ok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcb_ok
      obtain ⟨⟨-, -⟩, rfl, rfl, -⟩ := Prod.mk.inj (Result.ok_injective hcb_ok)
      obtain ⟨hlt_b, hg_b⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbar'
      have hbar'_eq : z.2.1.bars.val[z.2.1.next_bar.val]? = some bar_c :=
        (List.getElem?_eq_getElem hlt_b).trans (congrArg some hg_b.symm)
      rw [hbar'] at hb1c
      have hb1_eq : bar_c = b1c := Result.ok_injective hb1c
      rw [← hb1_eq] at hres_b
      have hres_eq : res_b = bar_c.results := by
        unfold alloc.vec.CloneVec.clone at hres_b
        obtain ⟨s, hs_c, hres_b⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres_b
        have sp := Slice.clone_spec (clone := liftFun1 core.clone.impls.CloneU32.clone) (s := bar_c.results.slice) (fun _ _ => rfl)
        rw [hs_c] at sp
        have hs' := (Aeneas.Std.WP.spec_ok _).mp sp
        subst hs'
        have := Result.ok_injective hres_b
        subst this
        rfl
      have hbb : bar_c = bar0 := by
        have h := hbar'_eq
        rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbS] at h
        exact (Option.some.inj h).symm
      have htb_t : X.f.blocks.val[t'.val]? = some tb := by
        cases hins_eq
        cases exc with
        | none => simp [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit] at ht_ins1
        | some h =>
          simp [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit] at ht_ins1
          simp [certcheck_mach.path_check.exit_block] at hexc
          rw [← hexc, ht_ins1]; exact htb
      have sync : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 t'.val 0 z'.1 z'.2.1 := by
        obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
        obtain ⟨bi1, ⟨psL, hs1, hbk, hbd⟩ | ⟨hs1, hbl⟩⟩ := raised_walk (rtg_to_last h1 chE last) last nb h2 hstep hl
        · rw [bind_params_nil htb_t hpar ha] at hbd
          have hL : z'.2.1 = psL := by simpa using Result.ok_injective hbd
          rw [← hL] at hs1
          exact .inl ⟨hpc, hpx, .inr ⟨_, _, _, _, bi1, h1.tail hs1, hbk, .inl ⟨rfl, rfl, rfl⟩⟩⟩
        · obtain ⟨arm, harm, hfr⟩ := h2.harm
          obtain ⟨bb, hbb', hbv⟩ := Option.map_eq_some_iff.mp h2.blk
          rw [hbl] at harm hbb'
          have hexc_eq : exc = some t' := by
            rcases row with ⟨b1', k1', sb1', d, m', fn', xs, t, _, _, _, _, _, hb1', hi1', hpc1', -⟩ |
              ⟨b1', k1', sb1', ds, fn', xs, t, _, hb1', hi1', hpc1', -⟩
            · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
              have h' := hins; rw [hse', hke', hi1', hins_eq] at h'
              cases Option.some.inj h'
              simp [certcheck_mach.path_check.exit_block] at hexc
              exact congrArg some hexc
            · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
                (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
              have h' := hins; rw [hse', hke', hi1', hins_eq] at h'
              cases Option.some.inj h'
          refine .inr ⟨hpc, hpx, _, t', (alloc.vec.Vec.new Std.U32), bi1, false, h1.tail hs1, ?_, by rfl, ?_, rfl, rfl⟩
          · unfold walkBody certcheck_mach.path_check.src_walk_loop1.body; simp
          · cases hins_eq
            exact ⟨bb, arm, fr, sb, t', hbb', harm, by rw [hbv]; exact h2.hsb, hfr, frn,
              .inl ⟨dst, m, fn, bargs, by rw [frv, ← hexc_eq]; exact hins⟩⟩
      obtain ⟨⟨novL, bdL, fuL⟩, -, logL, -, -⟩ := src_sync_facts_of hA hs sync hnb0 (fun _ he => absurd he hne)
      obtain ⟨kids1, wf1, -⟩ := fuL _ (List.prefix_refl _)
      have p_zz' : absArena z.1 <+: absArena z'.1 :=
        ((BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
          ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ h_imm1).trans
            ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ h_imm2).trans
              ((BeamcProofs.RouteB.Checker.SrcFrame.gt_call_bif_apply_row_loop _ hloop).trans
                ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ h_isym).trans
                  (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex_c)))))).2 novL (by dsimp only; omega)
      have n01 : z.1.nodes.val <+: z'.1.nodes.val := ext_prefix p_zz'
      have h_af : ∃ arF, z.1.nodes.val <+: arF.nodes.val ∧
          certcheck_mach.path_check.all_fresh arF (alloc.vec.Vec.deref bar0.results) = ok true := by
        have hf := hb_rn
        subst hbrn
        simp only [certcheck_mach.path_check.results_named, ↓reduceIte] at hf
        rw [hres_eq, hbb] at hf
        have p_z4 : absArena z.1 <+: absArena ar4c :=
          ((BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
            ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ h_imm1).trans
              ((BeamcProofs.RouteB.Checker.ArenaFrame.gt_imm _ h_imm2).trans
                ((BeamcProofs.RouteB.Checker.SrcFrame.gt_call_bif_apply_row_loop _ hloop).trans
                  (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ h_isym))))).2
            (Bool.eq_false_iff.mpr hov4)
            (by
              have hlen := ((BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex_c).2 novL (by dsimp only; omega)).length_le
              dsimp only at hlen ⊢; omega)
        exact ⟨ar4c, ext_prefix p_z4, hf⟩
      rcases row with ⟨b1', k1', sb1', d, m', fn', xs, t, vs, exc', pr, trc, e, hb1', hi1', hpc1', hrd, hcb_s, hna, hbi, hres⟩ |
        ⟨b1', k1', sb1', ds, fn', xs, t, xt, hb1', hi1', hpc1', het, md', pc', regs', safe'⟩
      · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
        have h' := hins; rw [hse', hke', hi1'] at h'
        have e1 := Option.some.inj h'
        subst e1
        have htt' : t = t' := by
          cases hins_eq
          simp [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit] at ht_ins1
          simp [certcheck_mach.path_check.exit_block] at hexc
          obtain ⟨hse0, hke0⟩ := pos_uniq hb1 hb1' (Nat.le_of_lt lt1)
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1) (hpc1.symm.trans hpc1')
          rw [hse0, hke0] at hi1'
          have := Option.some.inj (hi1.symm.trans hi1')
          cases this
          exact hexc
        have htb_t' : X.f.blocks.val[t'.val]? = some tb := htb_t
        have ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex_c
        have hcl_s := BeamcProofs.SsaSym.Ext.clear_defs_ok hcl_c
        have env_ps1 : BeamcProofs.SsaSym.Ext.EnvDenote (absArena z.1) Es X.f X.entry ps1c σ1.frame.regs
            (b', z.2.2.2.1.val) :=
          BeamcProofs.SsaSym.Ext.envDenote_keep at1.env (by rw [hsh]; rfl) (by rw [hsh])
        have envc : BeamcProofs.SsaSym.Ext.EnvDenote (absArena z.1) Es X.f X.entry psr σ1.frame.regs
            (b', z.2.2.2.1.val) :=
          BeamcProofs.SsaSym.Ext.envDenote_cleared env_ps1 hcl_s
        have hreadZ' : ReadableSub z'.2.1 z.2.1 := fun w hw => by
          rw [hzp] at hw
          have hw2 := (hcl_s.2.2 w hw).1
          rw [hsh] at hw2
          exact hw2
        have hdec1 : z'.2.1.decided = z.2.1.decided := by
          obtain ⟨⟨_, _, hc⟩, -⟩ := hcl_s
          rw [hzp, hc, hsh]
        have hedge_step : BeamcProofs.Opt.Extracted.Sroa.PosEdge X.f (b', z.2.2.2.1.val) (t'.val, 0) :=
          ⟨sb, h2.hsb, .inr (.inl ⟨_, t, hins, by simp [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit],
            by simp [htt'], by rw [htt']; exact (List.getElem?_eq_some_iff.mp htb_t').1⟩)⟩
        have reach' : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (t'.val, 0) :=
          Relation.ReflTransGen.tail at1.reach hedge_step
        have safe' : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' :=
          BeamcProofs.SsaSym.Ext.safeFrom_next at1.safe hres
        obtain ⟨hmd', hpc', hreg_eq⟩ :
            σ'.currentModule = X.m ∧ σ'.frame.point.pc = blockPc X.f X.base t'.val ∧
            σ'.frame.regs = σ1.frame.regs := by
          obtain ⟨_, s', hs', -, hpc_s, hreg_s, hmd_s, -⟩ :=
            BeamcProofs.SsaSym.Ext.callBif_edge_raises X.runtime
              (S.rows _ (List.getElem?_eq_some_iff.mp hsb).1) hsb hins (by rwa [htt']) hpar
              ⟨at1.md, by rw [h2.hbu]; exact at1.pc⟩ at1.safe hrd hna hbi hcb_s
          have hres' := BeamcProofs.Top.resumeStep_next hs'
          rw [hres] at hres'
          cases hres'
          exact ⟨hmd_s.trans at1.md, by rw [hpc_s, htt'], hreg_s⟩
        have envc_edge : BeamcProofs.SsaSym.Ext.EnvDenote (absArena z'.1) Es X.f X.entry z'.2.1 σ'.frame.regs
            (t'.val, 0) := by
          rw [hreg_eq, hzp]
          refine BeamcProofs.SsaSym.Ext.envDenote_prefix ?_ p_zz'
          obtain ⟨ea, eb, ec, ed, ee⟩ := envc
          refine ⟨ea, eb, ?_, ed, ee⟩
          intro blk ins v n hbm him hrec hdom
          refine ec blk ins v n hbm him hrec ?_
          obtain ⟨bd, pd, hdef, hdom'⟩ := hdom
          refine ⟨bd, pd, hdef, ?_⟩
          rcases hdom' with h0 | hno
          · exact .inl h0
          · refine .inr fun hpa => hno ?_
            have hne_end : (bd, BeamcProofs.Opt.Extracted.Sroa.site pd) ≠ (t'.val, 0) := by
              intro he
              obtain ⟨hbd, hs0⟩ := Prod.mk.inj he
              cases pd with
              | some _ => simp [BeamcProofs.Opt.Extracted.Sroa.site] at hs0
              | none =>
                subst hbd
                obtain ⟨blk', hb', hmem⟩ := hdef
                rw [htb_t'] at hb'
                cases hb'
                simp [hpar] at hmem
            exact Relation.ReflTransGen.tail hpa ⟨hedge_step, hne_end.symm⟩
        have hpair_eq : ∃ barz, z.2.1.bars.val[z.2.1.next_bar.val]? = some barz ∧
            X.cert.paths.val[pi.val].pairs.val[z.2.1.next_pair.val]? = some (barz.step, z.2.1.step) :=
          ⟨bar_c, hbar'_eq, by
            have hts : ts = bar_c.step := by
              by_contra hne_ts; exact h3 (bne_iff_ne.mpr hne_ts)
            have hss : ss = z.2.1.step := by
              by_contra hne_ss; exact h4 (bne_iff_ne.mpr hne_ss)
            subst hts; subst hss
            obtain ⟨hlt_p, hg_p⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hpair_c
            exact (List.getElem?_eq_getElem hlt_p).trans (congrArg some hg_p.symm)⟩
        exact ⟨sync, ⟨novL, bdL, fuL⟩, logL.trans logZ.symm, p_zz', n01, bar_c, hbar'_eq, hbb, h_af, hpair_eq, hreadZ', hdec1,
          hmd', hpc', envc_edge, reach', safe'⟩
      · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
        have h' := hins; rw [hse', hke', hi1'] at h'
        have e1 := Option.some.inj h'
        cases hins_eq; cases e1
    have tkE := tk.resolve_right fun ⟨_, _, _, _, _, _, _, hkey', _, _, his', _⟩ => by
      unfold certcheck_mach.path_check.is_prim_branch_only at his'
      split at his'
      · rename_i hk1
        rcases row with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hb1', hi1', hpc1', -⟩ |
          ⟨_, _, _, _, _, _, _, _, hb1', hi1', hpc1', -⟩
        · obtain ⟨hse', hke'⟩ := pos_uniq hb1' hb1 (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
            (Nat.le_of_lt lt1) (hpc1'.symm.trans hpc1)
          have h' := hi1; rw [hse', hke', hi1'] at h'
          obtain rfl := Option.some.inj h'
          unfold certcheck_mach.path_check.barrier_key at hkey'
          obtain ⟨_, -, hb1'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey'
          obtain ⟨_, -, hb2'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1'
          obtain ⟨_, -, hb3'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb2'
          have := Option.some.inj (Result.ok_injective hb3')
          rw [← this] at hk1
          simp only [certcheck_mach.path_check.B_PRIM, certcheck_mach.path_check.B_CALL_BIF] at hk1
          exact absurd hk1 (by decide)
        · obtain ⟨hse', hke'⟩ := pos_uniq hb1' hb1 (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
            (Nat.le_of_lt lt1) (hpc1'.symm.trans hpc1)
          have h' := hi1; rw [hse', hke', hi1'] at h'
          obtain rfl := Option.some.inj h'
          unfold certcheck_mach.path_check.barrier_key at hkey'
          obtain ⟨_, -, hb1'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey'
          obtain ⟨_, -, hb2'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1'
          obtain ⟨_, -, hb3'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb2'
          have := Option.some.inj (Result.ok_injective hb3')
          rw [← this] at hk1
          simp only [certcheck_mach.path_check.B_PRIM, certcheck_mach.path_check.B_CALL_DIRECT] at hk1
          exact absurd hk1 (by decide)
      · exact absurd (Result.ok_injective his') (by decide)
    obtain ⟨-, hx, key, rr, ar3, ps1, w1, ps2, hkey, hp, nov3, -, hnm, hex, hcl⟩ := id tkE
    have htb_t : X.f.blocks.val[t'.val]? = some tb := by
      rcases row with ⟨b1', k1', sb1', d, m, fn, xs, t, _, _, _, _, _, hb1', hi1', hpc1', -⟩ |
        ⟨b1', k1', sb1', ds, fn, xs, t, _, hb1', hi1', hpc1', -⟩
      · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
        have h' := hins; rw [hse', hke', hi1'] at h'
        have e1 := Option.some.inj h'
        have htt' : t = t' := by
          rw [← e1] at hsym
          exact Option.some.inj ((callBif_sym_exit hsym).symm.trans hx)
        have ht0' : t = t0 := by
          obtain ⟨hse0, hke0⟩ := pos_uniq hb1 hb1' (Nat.le_of_lt lt1)
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1) (hpc1.symm.trans hpc1')
          rw [hse0, hke0] at hi1'
          have := Option.some.inj (hi1.symm.trans hi1')
          rw [this] at ht_ins1
          exact Option.some.inj (by simpa [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit] using ht_ins1)
        rw [← htt', ht0']; exact htb
      · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
        have h' := hins; rw [hse', hke', hi1'] at h'
        have e1 := Option.some.inj h'
        have hd : ds.val.length = 1 := by
          rcases raised_call_exc (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais with
            ⟨_, _, _, _, _, hcb⟩ | ⟨_, _, _, _, hcd, hd⟩ | ⟨_, _, _, hpr⟩
          · have := Option.some.inj (hins.symm.trans hcb); rw [← e1] at this; cases this
          · have := Option.some.inj (hins.symm.trans hcd); rw [← e1] at this; cases this; exact hd
          · have := Option.some.inj (hins.symm.trans hpr); rw [← e1] at this; cases this
        have htt' : t = t' := by
          rw [← e1] at hsym
          exact Option.some.inj ((callDirect_sym_exit hsym hd).symm.trans hx)
        have ht0' : t = t0 := by
          obtain ⟨hse0, hke0⟩ := pos_uniq hb1 hb1' (Nat.le_of_lt lt1)
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1) (hpc1.symm.trans hpc1')
          rw [hse0, hke0] at hi1'
          have := Option.some.inj (hi1.symm.trans hi1')
          rw [this] at ht_ins1
          exact Option.some.inj (by simpa [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit] using ht_ins1)
        rw [← htt', ht0']; exact htb
    -- where the walk is: at the edge's block, or past the last one
    have sync : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 t'.val 0 z'.1 z'.2.1 := by
      obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
      obtain ⟨bi1, ⟨psL, hs1, hbk, hbd⟩ | ⟨hs1, hbl⟩⟩ := raised_walk (rtg_to_last h1 chE last) last nb h2 hstep hl
      · rw [bind_params_nil htb_t hpar ha] at hbd
        have hL : z'.2.1 = psL := by
          have := Result.ok_injective hbd
          simpa using this
        rw [← hL] at hs1
        exact .inl ⟨hpc, hpx, .inr ⟨_, _, _, _, bi1, h1.tail hs1, hbk, .inl ⟨rfl, rfl, rfl⟩⟩⟩
      · obtain ⟨arm, harm, hfr⟩ := h2.harm
        obtain ⟨bb, hbb, hbv⟩ := Option.map_eq_some_iff.mp h2.blk
        rw [hbl] at harm hbb
        refine .inr ⟨hpc, hpx, _, t', a, bi1, false, h1.tail hs1, ?_, ha, ?_, rfl, rfl⟩
        · unfold walkBody certcheck_mach.path_check.src_walk_loop1.body; simp
        · rcases row with ⟨_, _, _, d, m, fn, xs, t, _, _, _, _, _, hb1', hi1', hpc1', -⟩ |
            ⟨_, _, _, ds, fn, xs, t, _, hb1', hi1', hpc1', -⟩
          · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
              (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
            have h' := hins; rw [hse', hke', hi1'] at h'
            exact ⟨bb, arm, fr, sb, t, hbb, harm, by rw [hbv]; exact h2.hsb, hfr, frn,
              .inl ⟨d, m, fn, xs, by rw [frv]; exact h' ▸ hins⟩⟩
          · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
              (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
            have h' := hins; rw [hse', hke', hi1'] at h'
            exact ⟨bb, arm, fr, sb, t, hbb, harm, by rw [hbv]; exact h2.hsb, hfr, frn,
              .inr (.inl ⟨ds, fn, xs, by rw [frv]; exact h' ▸ hins⟩)⟩
    obtain ⟨⟨novL, bdL, fuL⟩, -, logL, -, -⟩ := src_sync_facts_of hA hs sync hnb0 (fun _ he => absurd he hne)
    obtain ⟨kids1, wf1, -⟩ := fuL _ (List.prefix_refl _)
    -- the arenas
    have p3 : absArena ar3 <+: absArena z'.1 :=
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex).2 novL (by simp only; omega)
    have pz3 : absArena z.1 <+: absArena ar3 :=
      ((BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
        ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym).trans
          (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hp))).2 nov3 (by have := p3.length_le; simp only; omega)
    have n01 : z.1.nodes.val <+: z'.1.nodes.val := ext_prefix (pz3.trans p3)
    -- the pair's barrier is the target's
    obtain ⟨bar1, hbar1, hrr, henvP, hreadP, hdec⟩ := pair_barrier_shape hp
    have hbb : bar1 = bar0 := by
      have h := hbar1
      rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbS] at h
      exact (Option.some.inj h).symm
    -- the source's step
    have ⟨md', pc', env', reach', safe'⟩ :
        σ'.currentModule = X.m ∧ σ'.frame.point.pc = blockPc X.f X.base t'.val ∧
        BeamcProofs.SsaSym.Ext.EnvDenote (absArena z'.1) Es X.f X.entry psr σ'.frame.regs (t'.val, 0) ∧
        BeamcProofs.Opt.Extracted.Sroa.PReach X.f (t'.val, 0) ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' := by
      rcases row with ⟨b1', k1', sb1', d, m, fn, xs, t, vs, exc, pr, trc, e, hb1', hi1', hpc1', hrd, hcb, hna, hbi, hres⟩ |
        ⟨b1', k1', sb1', ds, fn, xs, t, xt, hb1', hi1', hpc1', het, md', pc', regs', safe'⟩
      · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
        have h' := hins; rw [hse', hke', hi1'] at h'
        have e1 := Option.some.inj h'
        subst e1
        have htt' : t = t' := Option.some.inj ((callBif_sym_exit hsym).symm.trans hx)
        have ht0' : t = t0 := by
          obtain ⟨hse0, hke0⟩ := pos_uniq hb1 hb1' (Nat.le_of_lt lt1)
            (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1) (hpc1.symm.trans hpc1')
          rw [hse0, hke0] at hi1'
          have := Option.some.inj (hi1.symm.trans hi1')
          rw [this] at ht_ins1
          exact Option.some.inj (by simpa [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit] using ht_ins1)
        have htb_t : X.f.blocks.val[t'.val]? = some tb := by rw [← htt', ht0']; exact htb
        obtain ⟨s', tr', hres', -, md', pc', env', -, reach'⟩ :=
          BeamcProofs.SsaSym.Ext.src_taken_exc_sound X.runtime X.code X.names (base := X.base) (m := X.m)
            (entry := X.entry) (link := X.link) (E := Es)
            (S.rows _ (List.getElem?_eq_some_iff.mp hsb).1) hsb hins huses hsy nov1 hnn hsym nov2 tkE ha
            (bind_params_nil htb_t hpar ha psr) ⟨at1.md, by rw [h2.hbu]; exact at1.pc⟩ (by rw [h2.hbu]; exact at1.env)
            at1.ok.2.1.1 bdL S.uniq S.pscope (by rw [h2.hbu]; exact at1.reach)
            (fun _ _ _ _ _ _ q1 q2 _ => ((BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ q1).trans
              (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ q2)).2 novL (by simp only; omega))
            wf1.1 at1.safe (by
              intro dst ma fa ys _ _ _ _ _ _ he _ _
              cases he
              exact ⟨vs, exc, pr, trc, hrd, hcb, hna, hbi⟩) S.raw
            (by rintro _ _ he; cases he) (by rintro _ _ _ _ he; cases he)
        obtain rfl : σ' = s' := by rw [hres] at hres'; injection hres'
        exact ⟨md', pc', env', reach', BeamcProofs.SsaSym.Ext.safeFrom_next at1.safe hres⟩
      · obtain ⟨hse', hke'⟩ := pos_uniq hb1' h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi1').1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1'.symm.trans at1.pc)
        have h' := hins; rw [hse', hke', hi1'] at h'
        have e1 := Option.some.inj h'
        subst e1
        have hd : ds.val.length = 1 := by
          rcases raised_call_exc (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais with
            ⟨_, _, _, _, _, hcb⟩ | ⟨_, _, _, _, hcd, hd⟩ | ⟨_, _, _, hpr⟩
          · cases (Option.some.inj (hins.symm.trans hcb))
          · have := Option.some.inj (hins.symm.trans hcd); cases this; exact hd
          · cases (Option.some.inj (hins.symm.trans hpr))
        have htt' : t = t' := Option.some.inj ((callDirect_sym_exit hsym hd).symm.trans hx)
        rw [htt'] at pc'
        have ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
        have env_ps2 : BeamcProofs.SsaSym.Ext.EnvDenote (absArena z.1) Es X.f X.entry ps2 σ1.frame.regs
            (b', z.2.2.2.1.val) :=
          BeamcProofs.SsaSym.Ext.envDenote_keep at1.env
            (by rw [hsh]; exact henvP)
            (by rw [hsh]; exact hreadP)
        have envc : BeamcProofs.SsaSym.Ext.EnvDenote (absArena z.1) Es X.f X.entry psr σ1.frame.regs
            (b', z.2.2.2.1.val) :=
          BeamcProofs.SsaSym.Ext.envDenote_cleared env_ps2 hcl
        have htb_lt : t'.val < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp htb_t).1
        have hedge_step : BeamcProofs.Opt.Extracted.Sroa.PosEdge X.f (b', z.2.2.2.1.val) (t'.val, 0) :=
          ⟨sb, h2.hsb, .inr (.inl ⟨_, t, hins, by simp [BeamcProofs.Opt.Extracted.MergeBlocksPreds.sideExit],
            by simp [htt'], by rwa [htt']⟩)⟩
        have hedge : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (t'.val, 0) :=
          Relation.ReflTransGen.tail at1.reach hedge_step
        have envc_edge : BeamcProofs.SsaSym.Ext.EnvDenote (absArena z.1) Es X.f X.entry psr σ1.frame.regs
            (t'.val, 0) := by
          obtain ⟨ea, eb, ec, ed, ee⟩ := envc
          refine ⟨ea, eb, ?_, ed, ee⟩
          intro blk ins v n hbm him hrec hdom
          refine ec blk ins v n hbm him hrec ?_
          obtain ⟨bd, pd, hdef, hdom'⟩ := hdom
          refine ⟨bd, pd, hdef, ?_⟩
          rcases hdom' with h0 | hno
          · exact .inl h0
          · refine .inr fun hpa => hno ?_
            have hne_end : (bd, BeamcProofs.Opt.Extracted.Sroa.site pd) ≠ (t'.val, 0) := by
              intro he
              obtain ⟨hbd, hs0⟩ := Prod.mk.inj he
              cases pd with
              | some _ => simp [BeamcProofs.Opt.Extracted.Sroa.site] at hs0
              | none =>
                subst hbd
                have htb' : X.f.blocks.val[t'.val]? = some tb := htb_t
                obtain ⟨blk', hb', hmem⟩ := hdef
                rw [htb'] at hb'
                cases hb'
                simp [hpar] at hmem
            exact Relation.ReflTransGen.tail hpa ⟨hedge_step, hne_end.symm⟩
        refine ⟨md', pc', ?_, hedge, safe'⟩
        rw [regs']
        exact BeamcProofs.SsaSym.Ext.envDenote_prefix envc_edge (pz3.trans p3)
    have h_af : ∃ arF, z.1.nodes.val <+: arF.nodes.val ∧
        certcheck_mach.path_check.all_fresh arF (alloc.vec.Vec.deref bar0.results) = ok true := by
      have hf := hnm
      unfold certcheck_mach.path_check.results_named at hf
      rw [if_pos rfl] at hf
      rw [hrr, hbb] at hf
      exact ⟨ar3, ext_prefix pz3, hf⟩
    have hreadZ' : ReadableSub z'.2.1 z.2.1 := fun w hw => by
      obtain ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
      rw [hzp] at hw
      have hw2 := (hcl.2.2 w hw).1
      rw [hsh, hreadP] at hw2
      exact hw2
    have hdec1 : z'.2.1.decided = z.2.1.decided := by
      refine Eq.trans ?_ hdec
      obtain ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
      obtain ⟨⟨_, _, hc⟩, -⟩ := hcl
      rw [hzp, hc, hsh]
    have hpair_eq : ∃ barz, z.2.1.bars.val[z.2.1.next_bar.val]? = some barz ∧
        X.cert.paths.val[pi.val].pairs.val[z.2.1.next_pair.val]? = some (barz.step, z.2.1.step) :=
      let ⟨barz, hb, hpz, _⟩ := pair_barrier_pairs hp; ⟨barz, hb, hpz⟩
    exact ⟨sync, ⟨novL, bdL, fuL⟩, logL.trans logZ.symm, pz3.trans p3, n01, bar1, hbar1, hbb, h_af, hpair_eq, hreadZ', hdec1,
      md', pc', by rw [hzp]; exact BeamcProofs.SsaSym.Ext.envDenote_keep env' rfl rfl, reach', safe'⟩
  -- no pending value is a result of the call: the path's results are `Fresh`
  have evn : excVn psT ps' npin vn = vn := by
    refine excVn_eq fun x hpx' hrx _ => ?_
    exfalso
    obtain ⟨bar, hbx, r, hrm, rfl⟩ := id hrx
    rw [hbT] at hbx
    obtain rfl := Option.some.inj hbx
    obtain ⟨arF, h_af_pre, hf⟩ := h_af
    obtain ⟨k', hk'⟩ := all_fresh_spec hf r (by rw [BeamcProofs.Ssa.deref_val]; exact hrm)
    rcases pendZ r.val hpx' with ⟨j, hj⟩ | ⟨_, ⟨v2, hv2, -⟩, -⟩
    · -- `r` is in `Pend psT` (`r ∈ e'.2.val` with `e' ∈ psT.bar_res.val`) and in `bar0.results.val`
      -- (from a raised `CallBif` row at `step`, whose `pair_results` entry is empty and whose
      -- freshly allocated results satisfy `ar.nodes.val.length ≤ r.val > ar4.nodes.val.length`).
      obtain ⟨vals, ar1, res, nw, prev, hv, l1, g1, -, -, -, hb1⟩ :=
        BeamcProofs.CertCheck.AliveStep.barrier_alive gcG.2 hte
      have hresB : bar0.results = res := by
        rw [hb1, List.getElem?_append_right (Nat.le_refl _)] at hbT
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbT
        rw [← hbT]
      rw [hresB] at hrm
      have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no2
      have ht_copy := ht
      unfold TgtAt at ht
      obtain ⟨_, _, _, w1, ar3t, st0', stM0', env, rd, ar4, br, bf, trs0, sp, ar4s, st2s, ps0, al0, -, -, hpr, -, -, -, -, hasp, hw⟩ := ht
      obtain ⟨-, -, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
      have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
      rcases l1.2.2.2 r hrm with hin | hnew
      · rcases hv with h0 | ⟨e, he, hes, rfl⟩
        · rw [h0] at hin; cases hin
        have hstep : e.1 = bar0.step := by
          rw [hb1, List.getElem?_append_right (Nat.le_refl _)] at hbT
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbT
          rw [← hbT]; exact hes
        have hbr' : e ∈ br.val := by
          have hbr1 : psT.bar_res = br := by simpa [startP, hps0] using hbr
          rw [← hbr1]; exact he
        obtain ⟨j', p', ⟨bu', kk', lf'⟩, hp', hep', hx', hnil'⟩ := paired_results_from_left hpr e hbr'
        -- `bars` along the full target walk are strictly increasing in `.step`
        obtain ⟨_, _, arET, stET, curET, stpET, eET, psET, runT, hlogT, -, -, -⟩ :=
          tgt_rest R ht_copy hy hs
        obtain ⟨nET, wET⟩ := walkRun_append_mstep runT hw
        obtain ⟨_, _, crun⟩ := ct
        have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
            { step := 0#u32, choice := 0#u32 } tr := by
          unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
        have hpwET : psET.bars.val.Pairwise (fun a b => a.step.val < b.step.val) :=
          bars_pairwise_lt sf wET rfl cr0 (by rw [hps0]; rfl)
        have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
          rw [show psS0.bars = psET.bars from congrArg (·.1) hlogT]; exact hpwET
        have hnodup : (psS0.bars.val.map (·.step)).Nodup := by
          refine List.Nodup.map_on ?_ hpwS.nodup
          intro a ha b hb hab
          have := List.pairwise_iff_getElem.mp hpwS
          by_contra hne_ab
          rcases List.getElem_of_mem ha with ⟨ia, hia, rfl⟩
          rcases List.getElem_of_mem hb with ⟨ib, hib, rfl⟩
          rcases Nat.lt_trichotomy ia ib with lt | eq | gt
          · exact absurd (congrArg UScalar.val hab) (Nat.ne_of_lt (this ia ib hia hib lt))
          · subst eq; exact hne_ab rfl
          · exact absurd (congrArg UScalar.val hab.symm) (Nat.ne_of_lt (this ib ia hib hia gt))
        -- compare `j'` with `z.2.1.next_pair.val` via `Paired` on the full src walk
        obtain ⟨_, _, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, hall⟩ :=
          src_walk_of_accepted hA
        obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs' hs
        have nbE : ∀ e', fo ≠ .Bad e' := by
          intro e' he'; have := hbad e' he'; subst this; exact src_walk_nv hwalk he'
        have ⟨hbarE, hpairE⟩ := hall nbE
        obtain ⟨biE, gE, chE, lastE⟩ := src_walk_trace hwalk nbE hne
        obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
        have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
          rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
        have paired0 : Paired X.cert.paths.val[pi.val] psS0 :=
          ⟨by omega, fun idx hidx => by omega⟩
        obtain ⟨cZ, pz⟩ := walk_count h1 nbE c0 paired0 (rtg_to_last h1 chE lastE) h2.going
        have hpairZ_eq : z.2.1.next_pair.val = psT.bars.val.length := by
          have e1 := pz.1
          have e2 := curZ
          omega
        have hlt_j : j' < psE.next_pair.val := by
          rw [hpairE]; exact (List.getElem?_eq_some_iff.mp hp').1
        have hpairE_inv : ∀ idx < psE.next_pair.val, ∃ q b,
            (X.cert.paths.val[pi.val]).pairs.val[idx]? = some q ∧ psE.bars.val[idx]? = some b ∧ q.1 = b.step := by
          cases hg : gE with
          | true =>
            intro idx hidx
            obtain ⟨q, b, hq, hb, hqb, -⟩ := (walk_count chE nbE c0 paired0 .refl hg).2.2 idx hidx
            exact ⟨q, b, hq, hb, hqb⟩
          | false =>
            subst hg
            have hne_end : (arS0, psS0, wS0, .Bad certcheck.CC_END, (0#usize : Std.Usize), true) ≠
                (arE, psE, wE, fo, biE, false) := by intro heq; cases heq
            rcases Relation.ReflTransGen.cases_tail chE with hrefl | ⟨xPrev, chPrev, stepLast⟩
            · exact absurd hrefl.symm hne_end
            · have gu : xPrev.2.2.2.2.2 = true := (walk_cont stepLast).1
              have hpPrev := (walk_count chPrev nbE c0 paired0 (.single stepLast) gu).2
              cases fo with
              | Edge tE aE =>
                intro idx hidx
                obtain ⟨q, b, hq, hb, hqb, -⟩ := (edge_paired stepLast nbE rfl hpPrev).2 idx hidx
                exact ⟨q, b, hq, hb, hqb⟩
              | Exit tsE =>
                obtain ⟨arP, psP, wP, outP, biP, gP⟩ := xPrev
                obtain ⟨-, -, o, more, ar1', ps1', w1', bi1', hblk', -, heq'⟩ := walk_cont stepLast
                simp only [Prod.mk.injEq] at heq'
                obtain ⟨_, heqE, _, heqO, _, _⟩ := heq'
                subst heqE
                subst heqO
                obtain ⟨bu', ps2', ⟨_, arm', sb', fr', _, arR', psR', wR', left', k1', _, _, hsb', _, _, chR', _, tl'⟩, after'⟩ :=
                  src_block_spec hblk' nbE
                have nbR' : ∀ e', left' ≠ some (.Bad e') := by
                  intro e' he'
                  rcases tl' with ⟨hl', -⟩ | ⟨hl', -⟩
                  · rw [he'] at hl'; exact nbE e' (Option.some.inj hl').symm
                  · rw [he'] at hl'; cases hl'
                obtain ⟨-, -, -, r4'⟩ := rows_count chR' rfl nbR'
                have hpR' := r4' hpPrev
                rcases after' with ⟨_, _, h', -⟩ | ⟨_, h', rfl⟩
                · cases h'
                · rcases tl' with ⟨_, -, rfl, -⟩ | ⟨_, -, ps3', st3', ⟨_, -, ht'⟩, _, rfl⟩
                  · intro idx hidx
                    obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx hidx
                    exact ⟨q, b, hq, hb, hqb⟩
                  · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb' nbE with kp' | ⟨c1', -, -, -, hbif'⟩
                    · intro idx hidx
                      have hp3 : Paired (X.cert.paths.val[pi.val]) ps3' :=
                        hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')
                      obtain ⟨q, b, hq, hb, hqb, -⟩ := hp3.2 idx hidx
                      exact ⟨q, b, hq, hb, hqb⟩
                    · obtain ⟨_, _, _, _, _, _, hpb', -⟩ := BeamcProofs.SsaSym.Ext.src_term_left ht' hsb' hbif'
                      obtain ⟨bar', hb', hq', _⟩ := pair_barrier_pairs hpb'
                      obtain ⟨-, hh'⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb'
                      have eb' : ps3'.bars = psR'.bars := congrArg (·.1.1.1) hh'
                      have e0' := hpR'.1
                      intro idx hidx
                      by_cases hlast : idx = psR'.next_pair.val
                      · subst hlast
                        exact ⟨_, bar', hq', by rw [eb', ← e0']; exact hb', rfl⟩
                      · have hltR : idx < psR'.next_pair.val := by
                          have hlt1 : idx < ps3'.next_pair.val := hidx
                          have hc1 : ps3'.next_pair.val = psR'.next_pair.val + 1 := c1'
                          omega
                        obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx hltR
                        exact ⟨q, b, hq, by rw [eb']; exact hb, hqb⟩
              | Raise cR rR =>
                obtain ⟨arP, psP, wP, outP, biP, gP⟩ := xPrev
                obtain ⟨-, -, o, more, ar1', ps1', w1', bi1', hblk', -, heq'⟩ := walk_cont stepLast
                simp only [Prod.mk.injEq] at heq'
                obtain ⟨_, heqE, _, heqO, _, _⟩ := heq'
                subst heqE
                subst heqO
                obtain ⟨bu', ps2', ⟨_, arm', sb', fr', _, arR', psR', wR', left', k1', _, _, hsb', _, _, chR', _, tl'⟩, after'⟩ :=
                  src_block_spec hblk' nbE
                have nbR' : ∀ e', left' ≠ some (.Bad e') := by
                  intro e' he'
                  rcases tl' with ⟨hl', -⟩ | ⟨hl', -⟩
                  · rw [he'] at hl'; exact nbE e' (Option.some.inj hl').symm
                  · rw [he'] at hl'; cases hl'
                obtain ⟨-, -, -, r4'⟩ := rows_count chR' rfl nbR'
                have hpR' := r4' hpPrev
                rcases after' with ⟨_, _, h', -⟩ | ⟨_, h', rfl⟩
                · cases h'
                · rcases tl' with ⟨_, -, rfl, -⟩ | ⟨_, -, ps3', st3', ⟨_, -, ht'⟩, _, rfl⟩
                  · intro idx hidx
                    obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx hidx
                    exact ⟨q, b, hq, hb, hqb⟩
                  · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb' nbE with kp' | ⟨-, -, -, ⟨_, h'⟩, -⟩
                    · intro idx hidx
                      have hp3 : Paired (X.cert.paths.val[pi.val]) ps3' :=
                        hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')
                      obtain ⟨q, b, hq, hb, hqb, -⟩ := hp3.2 idx hidx
                      exact ⟨q, b, hq, hb, hqb⟩
                    · cases h'
              | Bad eE => exact absurd rfl (nbE eE)
        have hbarZ_eq : psE.bars = psS0.bars :=
          congrArg (·.1) (walk_cursors chE nbE).log
        have hstep_eq : (psS0.bars.val[j']?).map (·.step) = some bar0.step := by
          obtain ⟨q', b', hq', hb', hqb'⟩ := hpairE_inv j' hlt_j
          rw [hp'] at hq'; obtain rfl := Option.some.inj hq'
          rw [hbarZ_eq] at hb'
          simp [hb', hqb'.symm.trans (hep'.symm.trans hstep)]
        have hj_eq : j' = psT.bars.val.length := by
          by_contra hne_j
          have hget1 : ∃ b1, psS0.bars.val[j']? = some b1 ∧ b1.step = bar0.step := by
            rcases Option.map_eq_some_iff.mp hstep_eq with ⟨b1, hb1', hbs1⟩
            exact ⟨b1, hb1', hbs1⟩
          obtain ⟨b1, hb1', hbs1⟩ := hget1
          have hlen1 := (List.getElem?_eq_some_iff.mp hb1').1
          have hlen2 := (List.getElem?_eq_some_iff.mp hbS).1
          have := List.nodup_iff_injective_getElem.mp hnodup
          have heq_idx : (⟨j', by simp [hlen1]⟩ : Fin (psS0.bars.val.map (·.step)).length) =
              ⟨psT.bars.val.length, by simp [hlen2]⟩ := by
            apply this
            simp only [List.getElem_map]
            rw [(List.getElem?_eq_some_iff.mp hb1').2, (List.getElem?_eq_some_iff.mp hbS).2]
            exact hbs1
          exact hne_j (congrArg Fin.val heq_idx)
        -- at `j' = z.2.1.next_pair.val`, `p'` is the current raised `CallBif` row
        have hj_z : j' = z.2.1.next_pair.val := hj_eq.trans hpairZ_eq.symm
        obtain ⟨barz, -, hpz⟩ := hpair_eq
        rw [hj_z, hpz] at hp'
        obtain rfl := Option.some.inj hp'
        obtain ⟨armZ, harmZ, hfrZ⟩ := h2.harm
        obtain ⟨biZ, hbiZ, hbuZ⟩ := Option.map_eq_some_iff.mp h2.blk
        obtain ⟨r1Z, -, -, -⟩ := rows_count h2.rows rfl (by intro e'; rw [h2.left]; simp)
        simp only at r1Z
        have z0 : (0#usize : Std.Usize).val = 0 := by first | rfl | simp
        have hss_eq : z.2.1.step.val = x'.2.1.step.val + z.2.2.2.1.val := by omega
        obtain ⟨b'', k'', hleft_eq⟩ := src_row_at_left cZ hbiZ
          (by rw [hbuZ]; exact h2.hsb) harmZ hfrZ hss_eq
          (by rw [← frv]; exact (List.getElem?_eq_some_iff.mp (by rw [frv]; exact hins)).1)
          frn frv.symm hx'
        have hlf_true : lf' = true := by
          simpa using congrArg (Option.map (·.2.2)) hleft_eq
        exact absurd hin (by rw [hnil' hlf_true]; simp)
      · obtain ⟨lo, -⟩ := hnew no1
        obtain ⟨e', he', -, v', hv', hvr'⟩ := hpx'
        have g4 : ar4.nodes.val <+: y.1.nodes.val := by
          obtain ⟨p4s, -, -, -⟩ := apply_src_projs_fields hasp
          exact p4s.trans (walkRun_grow R gcG (barGrows gcG) hw (.inl hy)).1
        have g42 := walkRun_grow R gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl)
        have no4 : ar4.overflow = false := by
          cases h0 : ar4.overflow
          · rfl
          · exfalso
            obtain ⟨-, o4s, -, -⟩ := apply_src_projs_fields hasp
            have := g42.2 (o4s h0); simp [no2] at this
        have gy := BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi
          (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)
        obtain ⟨_, hfr⟩ := BeamcProofs.CertCheck.PairedVal.paired_results_fresh hpr
        have hlen : v'.val < ar4.nodes.val.length := by
          rcases hfr e' (by rw [hbr, hps0] at he'; exact he') v' hv' with h | ⟨_, h, -⟩ | ⟨_, h, -⟩
          · rw [no4] at h; cases h
          · exact (List.getElem?_eq_some_iff.mp h).1
          · exact (List.getElem?_eq_some_iff.mp h).1
        have hlenG : ar4.nodes.val.length ≤ ar.nodes.val.length := (g4.trans gy.1).length_le
        omega
    · rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? h_af_pre hv2] at hk'
      simp at hk'
  rw [evn]
  have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
  have typed1 := typed_of_accepted hA _ _ _ hs _ _ _ _ sync
  refine .inl ⟨t'.val, 0, z'.1, z'.2.1, Es, σ', .refl _, sync, by rw [hbars, hq, hn]; simp, md', by rw [pc', Nat.add_zero], env',
    S.envT, S.literals, hnames, ValLinkV.grow n01 vin' link',
    (fun i t v hd hv =>
      have h0 := deadIsMapGet_of_env n01 vin' (deadIsMapGet_of_env gz vin hnd hreadZ (by
        have hlen : (BeamcProofs.SsaSym.Ext.absArena z.1).length = z.1.nodes.val.length := List.length_map _
        have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
        omega) at1.env) hreadZ'
        (by
          have hlen : (BeamcProofs.SsaSym.Ext.absArena z'.1).length = z'.1.nodes.val.length := List.length_map _
          have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
          omega) env' i t v hd hv
      ⟨by obtain ⟨bar, hb, hop, hi, r, hr, rfl⟩ := h0.1
          exact ⟨bar, by rw [hbars]; exact List.mem_append_left _ hb, hop, hi, r, hr, rfl⟩, h0.2⟩),
    pendZ.of_push n01 hps.1 hps.2, ?_, reach', safe'⟩
  -- the raise records no source decision
  refine ⟨(at1.ok.2.2.2.1.prefix p_zz').dec (BeamcProofs.SsaSym.Ext.NewDec.of_eq hdec1), ?_⟩
  -- the epochs up to the barrier's
  intro s0 lit pol ep hle hlt
  have lg : Log z'.2.1 = Log z.2.1 := logL
  simp only [Prod.mk.injEq] at lg
  have hle' : certcheck_mach.path_check.lit_ep_of z.2.1 s0 = ok (some (lit, pol, ep)) := by
    rw [← hle]
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, lg.2.2.1]
  obtain ⟨kids1, wf1, -⟩ := fuL _ (List.prefix_refl _)
  have ok1 := epochOk_at at1.ok hbar1 hle' (by rw [hbb, hbe]; omega)
  exact EpochOk.lits lg.1 lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2.1 lg.2.2.2.2.2.1 lg.2.2.2.2.2.2
    (ok1.extend n01 at1.ok.1 kids1 wf1 typed1 S.envT)

end BeamcProofs.CertCheck.CutWalk
