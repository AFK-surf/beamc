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

section Walk

variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
  {pc : BeamcCore.Opt.opt_verify.cut.PathCert}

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
  ∃ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (d : BeamcCore.Opt.ssa.ValId) (m fn : Std.U32)
    (xs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (t : BeamcCore.Opt.ssa.BlockId), ∃ vs exc process trace e,
    X.f.blocks.val[b]? = some sb ∧ sb.instrs.val[k]? = some (.CallBif d m fn xs (some t)) ∧
    σ1.frame.point.pc = blockPc X.f X.base b + k ∧
    (xs.val.map (operand X.entry)).mapM (FullSsa.Operand.read σ1.frame.regs) = some vs ∧
    X.runtime.callBif σ1.process σ1.currentModule m.val fn.val vs = (.raised exc, process, trace) ∧
    X.runtime.isApply m.val fn.val vs.length = false ∧ X.code.exports m.val fn.val vs.length = .builtin ∧
    BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ1 = .next e σ'

set_option maxHeartbeats 3000000 in
/-- **`SrcPart` across a paired barrier whose call raised.** `run`, `stop`: the source's silent run to the row, one for
every path; `row`: the raise there; `word`: the call's result is pinned to `THE_NON_VALUE` after it. -/
theorem srcPart_barrier_raised (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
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
    hnames, ⟨link, vin⟩, pend, eps, reach, safe⟩ |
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
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ2, tr2, h1, h2, h5, hn, st1, er1, at1, -, g, pk1⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv termL hs sy hnp
      hmod hpcσ env S link eps reach safe (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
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
  obtain ⟨b1, k1, sb1, d, m, fn, xs, t, vs, exc, pr, trc, e, hb1, hi1, hpc1, hrd, hcb, hna, hbi, hres⟩ := row
  have lt1 := (List.getElem?_eq_some_iff.mp hi1).1
  obtain ⟨tne, tb, htb, hpar⟩ := handler_ok S.struct small hb1 hi1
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
    rcases hbr with ⟨hedge, s3, arb, hsym, nov2, hbn⟩ | ⟨dst, m, fn, bargs, exc, b2, hins', hb2, hop, he, hcall⟩
    swap
    · exfalso
      rw [h2.hbu, h2.hsb] at hb
      cases hb
      obtain ⟨_, _, b3, _, hb3, -, -, hop3, -⟩ := BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_meta hcall
      have hbz : ps.bars.val[ps.next_bar.val]? =
          some { step, op, imm, args, results := res, epoch := st.epoch } := by
        rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
      rw [hbz] at hb3
      cases hb3
      obtain ⟨key, hkey⟩ : ∃ key, certcheck_mach.path_check.barrier_key ins = ok (some key) := by
        rw [hins']
        unfold certcheck_mach.path_check.barrier_key
        simp only [he, Std.bind_ok, ne_eq, bne_self_eq_false]
        obtain ⟨imm0, himm0⟩ : ∃ v, mach_verify.segprod.bif_imm m fn false = ok v := by
          unfold mach_verify.segprod.bif_imm mach_verify.segprod.two
          have hmax : 1 < Usize.max := by
            rcases System.Platform.numBits_eq with h | h <;>
              simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
          have hlen0 : (alloc.vec.Vec.new Std.U64).val.length < Usize.max := by
            simp only [alloc.vec.Vec.new, List.length_nil]
            exact Nat.lt_trans Nat.zero_lt_one hmax
          obtain ⟨v1, hv1, hvv1⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U64) (UScalar.cast .U64 m) hlen0)
          have hlen1 : v1.val.length < Usize.max := by
            rw [hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.length_singleton]; exact hmax
          obtain ⟨v2, hv2, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec v1 (UScalar.cast .U64 fn) hlen1)
          exact ⟨v2, by
            simp only [lift, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
            rw [hv1, Std.bind_ok, hv2, Std.bind_ok]⟩
        rw [himm0, Std.bind_ok, BeamcProofs.SsaSym.Ext.clone_valid bargs, Std.bind_ok]
        exact ⟨_, rfl⟩
      obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey (by rw [hins']; rfl))
      obtain ⟨hse, hke⟩ := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1.symm.trans at1.pc)
      have hins0 := hins
      rw [hse, hke, hi1] at hins0
      obtain rfl := Option.some.inj hins0
      cases hins'
      simp [certcheck_mach.path_check.exit_block] at he
      exact tne he
    obtain ⟨-, key, psp, arp, rr, w1p, psq, arc, hkey, hpb, novp, -, hexc, -, hbA, -⟩ := hbn
    rw [h2.hbu, h2.hsb] at hb
    cases hb
    have hbz : ps.bars.val[ps.next_bar.val]? =
        some { step, op, imm, args, results := res, epoch := st.epoch } := by
      rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
    have hnas := pair_notArith hpb hkey hbz na nm
    obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey hnas)
    obtain ⟨hse, hke⟩ := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1.symm.trans at1.pc)
    have hins' := hins
    rw [hse, hke, hi1] at hins'
    obtain rfl := Option.some.inj hins'
    obtain ⟨handler, hexit, hex⟩ := hexc
    rw [callBif_sym_exit hsym] at hexit
    have hh : handler = t := by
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
      subst hbA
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
  obtain ⟨t2, a2, ar2', ps2', w2', ins, uses, argsv, ara, arb, s3, -, hrow2, hins, huses, hsy, nov1, hnn, hec, hsym,
    nov2, tk, ha⟩ := raisedAt_exc h2 hrais
  rw [hrow] at hrow2
  have er := Result.ok_injective hrow2
  simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at er
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := er
  obtain ⟨-, hx, key, rr, ar3, ps1, w1, ps2, hkey, hp, nov3, -, hnm, hex, hcl⟩ := id tk
  obtain ⟨_, _, _, _, _, hcbR⟩ := raised_callBif (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais
  have hnas : BeamcProofs.SsaSym.Ext.addSub ins = false := by
    obtain rfl := Option.some.inj (hins.symm.trans hcbR)
    rfl
  obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey hnas)
  obtain ⟨hse, hke⟩ := pos_uniq hb1 h2.hsb (Nat.le_of_lt lt1)
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hpc1.symm.trans at1.pc)
  have hins' := hins
  rw [hse, hke, hi1] at hins'
  obtain rfl := Option.some.inj hins'
  have htt : t = t' := Option.some.inj ((callBif_sym_exit hsym).symm.trans hx)
  rw [htt] at htb
  -- where the walk is: at the edge's block, or past the last one
  have sync : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 t'.val 0 z'.1 z'.2.1 := by
    obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
    obtain ⟨bi1, ⟨psL, hs1, hbk, hbd⟩ | ⟨hs1, hbl⟩⟩ := raised_walk (rtg_to_last h1 chE last) last nb h2 hstep hl
    · rw [bind_params_nil htb hpar ha] at hbd
      have hL : z'.2.1 = psL := by
        have := Result.ok_injective hbd
        simpa using this
      rw [← hL] at hs1
      exact .inl ⟨hpc, hpx, .inr ⟨_, _, _, _, bi1, h1.tail hs1, hbk, .inl ⟨rfl, rfl, rfl⟩⟩⟩
    · obtain ⟨arm, harm, hfr⟩ := h2.harm
      obtain ⟨bb, hbb, hbv⟩ := Option.map_eq_some_iff.mp h2.blk
      rw [hbl] at harm hbb
      refine .inr ⟨hpc, hpx, _, t', a, bi1, false, h1.tail hs1, ?_, ha,
        ⟨bb, arm, fr, sb, d, m, fn, xs, t, hbb, harm, by rw [hbv]; exact h2.hsb, hfr, frn, by rw [frv]; exact hins⟩,
        rfl, rfl⟩
      unfold walkBody certcheck_mach.path_check.src_walk_loop1.body
      simp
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
  obtain ⟨bar1, hbar1, hrr, -, -, hdec⟩ := pair_barrier_shape hp
  have hbb : bar1 = bar0 := by
    have h := hbar1
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbS] at h
    exact (Option.some.inj h).symm
  -- the source's step
  obtain ⟨s', tr', hres', -, md', pc', env', -, reach'⟩ :=
    BeamcProofs.SsaSym.Ext.src_taken_exc_sound X.runtime X.code X.names (base := X.base) (m := X.m)
      (entry := X.entry) (link := X.link) (E := Es)
      (S.rows _ (List.getElem?_eq_some_iff.mp hsb).1) hsb hins huses hsy nov1 hnn hsym nov2 tk ha
      (bind_params_nil htb hpar ha psr) ⟨at1.md, by rw [h2.hbu]; exact at1.pc⟩ (by rw [h2.hbu]; exact at1.env)
      at1.ok.2.1.1 bdL S.uniq S.pscope (by rw [h2.hbu]; exact at1.reach)
      (fun _ _ _ _ _ _ q1 q2 _ => ((BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ q1).trans
        (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ q2)).2 novL (by simp only; omega))
      wf1.1 at1.safe (by
        intro dst ma fa ys _ _ _ _ _ _ he _ _
        cases he
        exact ⟨vs, exc, pr, trc, hrd, hcb, hna, hbi⟩) S.raw
  obtain rfl : σ' = s' := by
    rw [hres] at hres'
    injection hres'
  -- no pending value is a result of the call: the path's results are `Fresh`
  have evn : excVn psT ps' npin vn = vn := by
    refine excVn_eq fun x hpx' hrx _ => ?_
    exfalso
    obtain ⟨bar, hbx, r, hrm, rfl⟩ := id hrx
    rw [hbT] at hbx
    obtain rfl := Option.some.inj hbx
    have hf := hnm
    unfold certcheck_mach.path_check.results_named at hf
    rw [if_pos rfl] at hf
    obtain ⟨k', hk'⟩ := all_fresh_spec hf r (by rw [BeamcProofs.Ssa.deref_val, hrr, hbb]; exact hrm)
    obtain ⟨_, ⟨v2, hv2, -⟩, -⟩ := pendZ r.val hpx'
    rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? (ext_prefix pz3) hv2] at hk'
    simp at hk'
  rw [evn]
  have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
  obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
  have typed1 := typed_of_accepted hA _ _ _ hs _ _ _ _ sync
  refine .inl ⟨t'.val, 0, z'.1, z'.2.1, Es, σ', .refl _, sync, by rw [hbars, hq, hn]; simp, md', by rw [pc', Nat.add_zero], by
      rw [hzp]; exact BeamcProofs.SsaSym.Ext.envDenote_keep env' rfl rfl,
    S.envT, S.literals, hnames, ValLinkV.grow n01 vin' link', pendZ.of_push n01 hps.1 hps.2, ?_, reach',
    BeamcProofs.SsaSym.Ext.safeFrom_next at1.safe hres⟩
  -- the raise records no source decision
  have hdec1 : z'.2.1.decided = z.2.1.decided := by
    refine Eq.trans ?_ hdec
    obtain ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.exc_decide_shape hex
    obtain ⟨⟨_, _, hc⟩, -⟩ := hcl
    rw [hzp, hc, hsh]
  refine ⟨(at1.ok.2.2.2.1.prefix (pz3.trans p3)).dec (BeamcProofs.SsaSym.Ext.NewDec.of_eq hdec1), ?_⟩
  -- the epochs up to the barrier's
  intro s0 lit pol ep hle hlt
  have lg : Log z'.2.1 = Log z.2.1 := logL.trans logZ.symm
  simp only [Prod.mk.injEq] at lg
  have hle' : certcheck_mach.path_check.lit_ep_of z.2.1 s0 = ok (some (lit, pol, ep)) := by
    rw [← hle]
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, lg.2.2.1]
  have ok1 := epochOk_at at1.ok hbar1 hle' (by rw [hbb, hbe]; omega)
  exact EpochOk.lits lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2.1 lg.2.2.2.2.2
    (ok1.extend n01 at1.ok.1 kids1 wf1 typed1 S.envT)

end BeamcProofs.CertCheck.CutWalk
