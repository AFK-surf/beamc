import BeamcProofs.CertCheck.PathWords
import BeamcProofs.CertCheck.RetWords
import BeamcProofs.CertCheck.OpenTgt

/-!
# The return and argument registers at a path's end (CUT-P-ENDS; LV)

Where the machine stands at a `Ret` (`TgtPc`), the walk's end there is `Return` of the words the producer read in that
call (`ret_end_at`), and at a `TailJmpFunc` the tail call of the words of the callee's argument registers
(`tail_end_at`). Each of them is, in the end checks' valuation (`PathWords.path_val`), the word its register holds
(`end_regs`). With `ExitMatch` the registers so hold the values the source returns or passes: the consumers are
`StepW`'s `.ret` clause (`RetRepr`) and its `.tail` clause (`enter_arm`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.RetAt

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.E2 (branch_cases residual_err)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RetWords
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.SsaSym.W

/-! ## The end a `Ret` or a `TailJmpFunc` pushes -/

/-- The producer pushed the end `e`, at the one step it added. -/
def Pushed (p p' : mach_verify.segprod.Prod) (e : opt_verify.seg.SegEnd) : Prop :=
  ∃ i : U32, i.val = p.steps.val.length ∧ p'.steps.val.length = p.steps.val.length + 1 ∧
    p'.ends.val = p.ends.val ++ [(i, e)]

/-- The common tail of `one_op`'s end cases, for any answer: it returns no step to push, and where it did push a step
that step is the end `e`'s. -/
theorem end_tail_at {p p' : mach_verify.segprod.Prod} {e : opt_verify.seg.SegEnd} {first prev first' prev' : U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp sp' : I64} {on_path on' : alloc.vec.Vec U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result mach_verify.segprod.Op U16}
    (h : (do
      let (r, p1) ← mach_verify.segprod.push_end p e
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (p2, first1) ← mach_verify.segprod.link p1 first prev val
        ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p2, ar, sp, on_path, first1, prev,
          sub)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          mach_verify.segprod.Op (core.convert.FromSame Std.U16) residual
        ok (r1, p1, ar, sp, on_path, first, prev, sub)) =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    (∀ kind ws, r ≠ .Ok (.Step kind ws)) ∧
      (p.steps.val.length < p'.steps.val.length → ar' = ar ∧ Pushed p p' e) := by
  obtain ⟨⟨r0, p1⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨⟨p2, f1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, rfl, -⟩ := e1
    refine ⟨(fun _ _ h => by cases h), fun _ => ⟨rfl, ?_⟩⟩
    obtain ⟨-, hlen, -, hends⟩ := link_mono hl
    rcases push_end_ok hp with ⟨hn, -⟩ | ⟨i, -, hi, hs, -, he⟩
    · exact absurd rfl (hn v)
    · exact ⟨i, hi, by rw [hlen, hs]; simp, by rw [hends, he]⟩
  · obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, rfl, -⟩ := e1
    obtain ⟨c', rfl⟩ := residual_err hr
    refine ⟨(fun _ _ h => by cases h), fun hlt => ?_⟩
    rcases push_end_ok hp with ⟨-, rfl⟩ | ⟨i, hi, -⟩
    · exact absurd hlt (Nat.lt_irrefl _)
    · cases hi

variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos start : Usize}
  {sp sp' : I64} {on_path on' : alloc.vec.Vec U32} {first prev first' prev' : U32}
  {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result mach_verify.segprod.Op U16}

/-- **A `Ret`'s call**: the step it pushed is the end `Return` of its `ret_words`. -/
theorem ret_pushed (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start on_path first prev sub =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    (∀ kind ws, r ≠ .Ok (.Step kind ws)) ∧
      (p.steps.val.length < p'.steps.val.length → ∃ vals,
        mach_verify.segprod.ret_words p ar mf.nrets sp = ok (.Ok vals, ar') ∧ Pushed p p' (.Return vals)) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨⟨r0, ar1⟩, hrw, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨vals, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · dsimp only at h
    obtain ⟨h1, h2⟩ := end_tail_at h
    refine ⟨h1, fun hl => ?_⟩
    obtain ⟨rfl, hp⟩ := h2 hl
    exact ⟨vals, hrw, hp⟩
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, -⟩ := e1
    obtain ⟨c', rfl⟩ := residual_err hr
    exact ⟨(fun _ _ h => by cases h), fun hl => absurd hl (Nat.lt_irrefl _)⟩

/-- **A `TailJmpFunc`'s call**: the step it pushed is the end `TailCall` of its `arg_words`, for the callee's parameter
count. -/
theorem tail_pushed {func : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc func) pos sp start on_path first prev sub =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    (∀ kind ws, r ≠ .Ok (.Step kind ws)) ∧
      (p.steps.val.length < p'.steps.val.length → ∃ np nr args, sigs.val[func.val]? = some (np, nr) ∧
        mach_verify.segprod.arg_words p ar np sp = ok (.Ok args, ar') ∧
        Pushed p p' (.TailCall (.Direct func) (alloc.vec.Vec.new U64) args)) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨i0, hi0, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, -⟩ := e1
    exact ⟨(fun _ _ h => by cases h), fun hl => absurd hl (Nat.lt_irrefl _)⟩
  · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨np, nr⟩, hsig, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨r0, ar1⟩, haw, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf with ⟨args, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
    · dsimp only at h
      obtain ⟨h1, h2⟩ := end_tail_at h
      refine ⟨h1, fun hl => ?_⟩
      obtain ⟨rfl, hp⟩ := h2 hl
      refine ⟨np, nr, args, ?_, haw, hp⟩
      have e2 : UScalar.cast .Usize func = i2 := by
        first | exact Result.ok_injective hi2 | (simp only [lift] at hi2; exact Result.ok_injective hi2)
      have hv : i2.val = func.val := by
        rw [← e2]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      obtain ⟨hlt, hx⟩ := BeamcProofs.RouteB.E2.sidx_ok hsig
      rw [← hv, List.getElem?_eq_getElem hlt, hx]
    · dsimp only at h
      obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      have e1 := Result.ok_injective h
      simp only [Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl, -⟩ := e1
      obtain ⟨c', rfl⟩ := residual_err hr
      exact ⟨(fun _ _ h => by cases h), fun hl => absurd hl (Nat.lt_irrefl _)⟩

/-! ## The walk's end there -/

variable {World : Type}

/-- **The segment end the walk reads at a call that pushed one**: the end of the walk's step `y`, and the arena the
call left is an earlier one. `np`: the call returned no step to push (`ret_pushed`, `tail_pushed`). -/
theorem pushed_end {W : SegCalls} {s : opt_verify.seg.Segment} {C : Nat → Option (Call W.mf W.sigs W.atoms)}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF C)
    (en : EndsInv C s.steps.val s.ends.val) {j : U32} {a : SymStep} (ha : s.steps.val[j.val]? = some a)
    {c : Call W.mf W.sigs W.atoms} (hc : C j.val = some c) (np : ∀ kind ws, c.r ≠ .Ok (.Step kind ws)) :
    c.pB.steps.val.length < c.pA.steps.val.length ∧ Grows c.arA W.arF ∧
      ∀ e, Pushed c.pB c.pA e → certcheck_mach.end_of s j = ok (some e) := by
  obtain ⟨c1, hc1, o, -⟩ := I.get j.val a ha
  rw [hc] at hc1
  cases hc1
  cases o with
  | stepped hr _ _ _ => exact absurd hr (np _ _)
  | @inCall lo b hb same pre =>
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    refine ⟨by omega, pre, fun e => ?_⟩
    rintro ⟨i, hi, hl, he⟩
    have hij : i = j := UScalar.eq_of_val_eq (by omega)
    subst hij
    exact BeamcProofs.CertCheck.SegEnds.end_of_call_mem en hc (by rw [he]; simp)

section Walk
variable {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize} {σt : BeamcProofs.Sim.MachEv.State World}
  {y : BeamcProofs.RouteB.Checker.Walk.WState} {c : Call W.mf W.sigs W.atoms} {arms : Slice U32}
  {arE : BeamcCore.Opt.ssa_sym.sym.Arena} {stE : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : U32}
  {e : opt_verify.seg.SegEnd}

/-- **At a `Ret` the walk ends in the `Return` of its words**: the producer's `ret_words`, one per return value,
resolved at the walk's state. -/
theorem ret_end_at (hs : ci.val < X.segs.val.length)
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (hc : W.C ci y.2.2.1.step.val = some c) (hop : c.op = .Ret) (hy : y.2.2.2.2 = true)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val] arms y (arE, stE, cur, .End stp e, false)) :
    ∃ xs vals : alloc.vec.Vec U32, e = .Return vals ∧
      mach_verify.segprod.ret_words c.pB c.arB W.mf.nrets c.sp = ok (.Ok xs, c.arA) ∧ Grows c.arA W.arF ∧
      certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (vals, arE, stE) ∧
      ∀ j (hj : j < vals.val.length), vals.val[j] ≠ ssa_sym.sym.NONE := by
  obtain ⟨ary, sty, cury, evy, ry⟩ := y
  simp only at hc hy ⊢
  subst hy
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  obtain ⟨-, -, ⟨a, ha, -⟩, e0, hend, hres⟩ := BeamcProofs.CertCheck.CutEndLabel.body_end hi rfl
  have heq := c.eq
  rw [hop] at heq
  obtain ⟨np, hp⟩ := ret_pushed heq
  obtain ⟨hl, gr, he⟩ := pushed_end I en ha hc np
  obtain ⟨xs, hrw, hpush⟩ := hp hl
  have h0 := Result.ok_injective (hend.symm.trans (he _ hpush))
  cases h0
  obtain ⟨vals, h1, h2, h3⟩ := resolveEnd_return hres
  exact ⟨xs, vals, h1, hrw, gr, h2, h3⟩

/-- **At a `TailJmpFunc` the walk ends in the `TailCall` of its words**: the producer's `arg_words`, one per parameter
of the callee, resolved at the walk's state. -/
theorem tail_end_at (hs : ci.val < X.segs.val.length)
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (hc : W.C ci y.2.2.1.step.val = some c) {func : U32} (hop : c.op = .TailJmpFunc func) (hy : y.2.2.2.2 = true)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val] arms y (arE, stE, cur, .End stp e, false)) :
    ∃ (np nr : U32) (xs args : alloc.vec.Vec U32) (imm : alloc.vec.Vec U64), W.sigs.val[func.val]? = some (np, nr) ∧
      e = .TailCall (.Direct func) imm args ∧
      mach_verify.segprod.arg_words c.pB c.arB np c.sp = ok (.Ok xs, c.arA) ∧ Grows c.arA W.arF ∧
      certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (args, arE, stE) ∧
      ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE := by
  obtain ⟨ary, sty, cury, evy, ry⟩ := y
  simp only at hc hy ⊢
  subst hy
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  obtain ⟨-, -, ⟨a, ha, -⟩, e0, hend, hres⟩ := BeamcProofs.CertCheck.CutEndLabel.body_end hi rfl
  have heq := c.eq
  rw [hop] at heq
  obtain ⟨nps, hp⟩ := tail_pushed heq
  obtain ⟨hl, gr, he⟩ := pushed_end I en ha hc nps
  obtain ⟨np, nr, xs, hsig, hrw, hpush⟩ := hp hl
  have h0 := Result.ok_injective (hend.symm.trans (he _ hpush))
  cases h0
  obtain ⟨imm, args, h1, h2, h3⟩ := resolveEnd_tail hres
  exact ⟨np, nr, xs, args, imm, hsig, h1, hrw, gr, h2, h3⟩

/-! ## The registers -/

/-- **At an op that calls no resolver the machine is read as it is**, its stack pointer at the call's offset. -/
theorem plainOp_at (hpc : TgtPc X W pin ci σt y) (hc : W.C ci y.2.2.1.step.val = some c)
    (nf : ¬ BeamcProofs.RouteB.E2.ResOp c.op) :
    seen X W ci σt y = σt ∧ σt.m.regs c.pB.ri.ctx.val = pin.ctx ∧
      σt.m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv := by
  obtain ⟨-, -, c1, d, -, -, hc1, pos, hctx, hsp, -⟩ := hpc
  rw [hc] at hc1
  cases hc1
  have hd : c.sp = d := by
    rcases pos with ⟨h, -⟩ | h | h
    · exact BeamcProofs.CertCheck.OpenTgt.absorb_offset h
    · obtain ⟨⟨-, h, -⟩, -⟩ := h
      exact (nf h).elim
    · exact h.2.1.symm
  subst hd
  refine ⟨if_neg ?_, hctx, hsp⟩
  rintro ⟨c2, hc2, ⟨-, h, -⟩, -⟩
  rw [hc] at hc2
  cases hc2
  exact nf h

/-- **At an op that ends the activation the machine is read as it is** (`plainOp_at`). -/
theorem endOp_at (hpc : TgtPc X W pin ci σt y) (hc : W.C ci y.2.2.1.step.val = some c)
    (hop : c.op = .Ret ∨ ∃ f, c.op = .TailJmpFunc f) :
    seen X W ci σt y = σt ∧ σt.m.regs c.pB.ri.ctx.val = pin.ctx ∧
      σt.m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv :=
  plainOp_at hpc hc fun h => by
    rcases h with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rcases hop with h1 | ⟨_, h1⟩ <;> cases h1.symm.trans h

/-- **The words of an end's register locations hold the machine's registers**, in the end checks' valuation `ρ`;
`sp` is the stack offset the words were read at. -/
theorem end_regs (R : Reads) {rs : List U8} {sp : I64} {xs vals : alloc.vec.Vec U32}
    (runs : ∀ j (hj : j < xs.val.length), LocRun c.pB rs sp c.arA j xs.val[j]) (gr : Grows c.arA W.arF)
    (hr : certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (vals, arE, stE))
    (ne : ∀ j (hj : j < vals.val.length), vals.val[j] ≠ ssa_sym.sym.NONE) (ia : InArena (y.1, y.2.1))
    (no : W.arF.overflow = false) (pre : W.arF.nodes.val <+: arE.nodes.val)
    {hreg : U32} {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {st4 : certcheck_mach.MState}
    {psS0 : certcheck_mach.path_check.P} (er : EndRead hreg arE stE arS0 st4 psS0) (fa0 : Facts arS0)
    {m : BeamcProofs.Sim.MState} {ρ : Nat → BitVec 64} (ec : EndCoh (AtEntry pin) (Reads.ofState m) arS0 st4 ρ)
    (hctx : m.regs c.pB.ri.ctx.val = pin.ctx) (hsp : m.regs c.pB.ri.sp.val = pin.sp + sp.bv) :
    vals.val.length = xs.val.length ∧ ∀ j (hj : j < vals.val.length) (hr : j < rs.length),
      ρ vals.val[j].val = m.regs rs[j].val := by
  obtain ⟨Zn, E0, ρ0, φ0, ⟨hE1, hE2⟩, coh, old⟩ := ec
  have ss := er.step.1
  have faE : Facts arE := BeamcProofs.CertCheck.Walk.facts_back ss fa0
  obtain ⟨hl, hw⟩ := locs_reg (p := c.pB) (rs := rs) (sp := sp) (arP := c.arA) runs hr ne ss fa0.1
    ((gr.1.trans pre).trans ss.1.1) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gr no) fa0.2.2.2.1 coh
    ⟨hctx.trans hE1.symm, by rw [hsp, hE2]⟩
  refine ⟨hl, fun j hj hr' => ?_⟩
  rw [old _ (lt_of_lt_of_le (resolveAll_lt R hr ia faE.2.2.1 faE.1 j hj (ne j hj)) ss.1.1.length_le)]
  exact hw j hj hr'

end Walk

end BeamcProofs.CertCheck.RetAt
