import BeamcProofs.CertCheck.CutEndLabel
import BeamcProofs.CertCheck.CutFrame
import BeamcProofs.CertCheck.OpenTgt
import BeamcProofs.CertCheck.RetAt
import BeamcProofs.RouteB.Checker.EdgeAtPc
import BeamcProofs.RouteB.Checker.EmptyEnd

/-!
# The cut a path's edge leads to (CUT-P-ENDS; LV)

The walk's `End (Edge b _)` comes of a `Label`, a `Jmp` or a `Jcc` call, whose edge is to the cut `b` the producer has
for the label the edge leads to (`edge_end_at`). The certificate's cut with that number is at that label
(`FnFacts.cutOf`), where `EmptyEnd.cut_end` finds the machine: `edge_pc` gives `EdgeCut.edge_cut`'s premise
`σt'.pc = cutPc X ec`. The producer pushes the edge from the stack offset the cut's segment starts at, so the machine's
frame there is the cut's (`cutFrame_edge`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.EdgeLand

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.E2 (branch_cases residual_err push_edge_ok_end)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutFrame (CutFrame)
open BeamcProofs.CertCheck.JccSteps (edge_offset_congr inCall_end jcc_end edge_err)
open BeamcProofs.CertCheck.RetAt (Pushed pushed_end)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EdgeAtPc (edgeLabel_unique)
open BeamcProofs.RouteB.Checker.EmptyEnd (EdgeTo)
open BeamcProofs.RouteB.Checker.WalkPos

/-! ## The edge a `Label` or a `Jmp` pushes -/

/-- The common tail of `one_op`'s edges (`RetAt.end_tail_at` for `push_edge`). -/
theorem edge_tail_at {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {block : U32}
    {first prev first' prev' : U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp sp' : I64}
    {on_path on' : alloc.vec.Vec U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : (do
      let (r, p1) ← mach_verify.segprod.push_edge p mf block sp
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
      (p.steps.val.length < p'.steps.val.length → Pushed p p' (.Edge block (alloc.vec.Vec.new U32)) ∧
        mach_verify.segprod.edge_offset p mf block = ok sp) := by
  obtain ⟨⟨r0, p1⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨⟨p2, f1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, -⟩ := e1
    refine ⟨(fun _ _ h => by cases h), fun _ => ?_⟩
    obtain ⟨-, hlen, -, hends⟩ := link_mono hl
    rcases push_end_ok (push_edge_ok_end hp) with ⟨hn, -⟩ | ⟨i, -, hi, hs, -, he⟩
    · exact absurd rfl (hn v)
    · obtain ⟨o, ho, e2⟩ := BeamcProofs.RouteB.E2.push_edge_offset hp
      exact ⟨⟨i, hi, by rw [hlen, hs]; simp, by rw [hends, he]⟩, by rw [e2]; exact ho⟩
  · obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, -⟩ := e1
    obtain ⟨c', rfl⟩ := residual_err hr
    refine ⟨(fun _ _ h => by cases h), fun hlt => ?_⟩
    rw [edge_err (first := first) (prev := prev) hp] at hlt
    exact absurd hlt (Nat.lt_irrefl _)

section OneOp
variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos start : Usize}
  {sp sp' : I64} {on_path on' : alloc.vec.Vec U32} {first prev first' prev' : U32}
  {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result mach_verify.segprod.Op U16}

/-- The producer pushed the edge to the cut it has for `l`, from the stack offset the cut's segment starts at. -/
def EdgePushed (p p' : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (sp : I64) (l : U32) :
    Prop :=
  ∃ cc, mach_verify.segprod.cut_of p l = ok cc ∧ cc ≠ opt_verify.seg.NONE ∧
    mach_verify.segprod.edge_offset p mf cc = ok sp ∧
    Pushed p p' (.Edge cc (alloc.vec.Vec.new U32))

/-- **A `Jmp`'s call**: the step it pushed is the edge to its label's cut. -/
theorem jmp_pushed {l : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp l) pos sp start on_path first prev sub =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    (∀ kind ws, r ≠ .Ok (.Step kind ws)) ∧ (p.steps.val.length < p'.steps.val.length → EdgePushed p p' mf sp l) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨at_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, -⟩ := e1
    exact ⟨(fun _ _ h => by cases h), fun hl => absurd hl (Nat.lt_irrefl _)⟩
  · obtain ⟨cc, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i hne
      obtain ⟨h1, h2⟩ := edge_tail_at h
      exact ⟨h1, fun hl => ⟨cc, hcc, by simpa using hne, (h2 hl).2, (h2 hl).1⟩⟩
    · have e1 := Result.ok_injective h
      simp only [Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl, -⟩ := e1
      exact ⟨(fun _ _ h => by cases h), fun hl => absurd hl (Nat.lt_irrefl _)⟩

/-- **A `Label`'s call**: the step it pushed is the edge to its cut. -/
theorem label_pushed {l : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label l) pos sp start on_path first prev sub =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    (∀ kind ws, r ≠ .Ok (.Step kind ws)) ∧ (p.steps.val.length < p'.steps.val.length → EdgePushed p p' mf sp l) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨cc, hcc, h⟩ := (bind_eq_ok _ _ _).mp h
  have rest : ∀ {on1 : Result (alloc.vec.Vec U32)} {i : Result Usize},
      (do let o ← on1
          let i0 ← i
          ok (core.result.Result.Ok (mach_verify.segprod.Op.Goto i0), p, ar, sp, o, first, prev, sub)) =
        ok (r, p', ar', sp', on', first', prev', sub') →
      (∀ kind ws, r ≠ .Ok (.Step kind ws)) ∧ (p.steps.val.length < p'.steps.val.length → EdgePushed p p' mf sp l) := by
    intro on1 i h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, -⟩ := e1
    exact ⟨(fun _ _ h => by cases h), fun hl => absurd hl (Nat.lt_irrefl _)⟩
  have errs : ∀ {e : U16}, ok (core.result.Result.Err e, p, ar, sp, on_path, first, prev, sub) =
        ok (r, p', ar', sp', on', first', prev', sub') →
      (∀ kind ws, r ≠ .Ok (.Step kind ws)) ∧ (p.steps.val.length < p'.steps.val.length → EdgePushed p p' mf sp l) := by
    intro e h
    have e1 := Result.ok_injective h
    simp only [Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl, -⟩ := e1
    exact ⟨(fun _ _ h => by cases h), fun hl => absurd hl (Nat.lt_irrefl _)⟩
  split at h
  · split at h
    · rename_i hne
      obtain ⟨h1, h2⟩ := edge_tail_at h
      exact ⟨h1, fun hl => ⟨cc, hcc, by simpa using hne, (h2 hl).2, (h2 hl).1⟩⟩
    · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · exact errs h
      · exact rest h
  · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · exact errs h
    · exact rest h

end OneOp

/-! ## The walk's end there -/

variable {World : Type}

section Walk
variable {X : CutCtx World} {W : SegCalls} {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState}
  {c : Call W.mf W.sigs W.atoms} {arms : Slice U32} {arE : BeamcCore.Opt.ssa_sym.sym.Arena}
  {stE : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : U32} {e : opt_verify.seg.SegEnd}

/-- `resolve_end` keeps an `Edge` an `Edge`, to the same block. -/
theorem resolve_of_edge {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st1 : certcheck_mach.MState} {gb : U32}
    {args : alloc.vec.Vec U32} {e : opt_verify.seg.SegEnd}
    (h : certcheck_mach.resolve_end ar st (.Edge gb args) = ok (some e, ar1, st1)) : ∃ ws, e = .Edge gb ws := by
  unfold certcheck_mach.resolve_end at h
  try simp only at h
  obtain ⟨⟨a, ar2, st2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1
    · have e1 := Result.ok_injective h
      simp only [Prod.mk.injEq, Option.some.injEq] at e1
      exact ⟨a, e1.1.symm⟩
    · have e1 := Result.ok_injective h
      simp at e1
  · have e1 := Result.ok_injective h
    simp at e1

/-- **At a `Label`, a `Jmp` or a `Jcc` the walk ends in the edge to the cut of the label the edge leads to**, from the
stack offset the cut's segment starts at. -/
theorem edge_end_at (hs : ci.val < X.segs.val.length)
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (hc : W.C ci y.2.2.1.step.val = some c) {l' : U32} {q : Nat} (het : EdgeTo W c l' q) (hy : y.2.2.2.2 = true)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val] arms y
      (arE, stE, cur, .End stp e, false)) :
    ∃ b ws, e = .Edge b ws ∧ mach_verify.segprod.cut_of c.pB l' = ok b ∧ b ≠ opt_verify.seg.NONE ∧
        mach_verify.segprod.edge_offset c.pB W.mf b = ok c.sp := by
  obtain ⟨ary, sty, cury, evy, ry⟩ := y
  simp only at hc hy ⊢
  subst hy
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  obtain ⟨-, -, ⟨a, ha, hk⟩, e0, hend, hres⟩ := BeamcProofs.CertCheck.CutEndLabel.body_end hi rfl
  have heq := c.eq
  -- the edge of a call that pushed one step
  have one : (∀ kind ws, c.r ≠ .Ok (.Step kind ws)) ∧
      (c.pB.steps.val.length < c.pA.steps.val.length → EdgePushed c.pB c.pA W.mf c.sp l') →
      ∃ b ws, e = .Edge b ws ∧ mach_verify.segprod.cut_of c.pB l' = ok b ∧ b ≠ opt_verify.seg.NONE ∧
        mach_verify.segprod.edge_offset c.pB W.mf b = ok c.sp := by
    rintro ⟨np, hp⟩
    obtain ⟨hl, -, he⟩ := pushed_end I en ha hc np
    obtain ⟨cc, hcc, hne, ho, hpush⟩ := hp hl
    have h0 := Result.ok_injective (hend.symm.trans (he _ hpush))
    cases h0
    obtain ⟨ws, rfl⟩ := resolve_of_edge hres
    exact ⟨_, ws, rfl, hcc, hne, ho⟩
  rcases het with ⟨h, -⟩ | ⟨h, -⟩ | ⟨cond, l, h, el, -⟩
  · rw [h] at heq
    exact one (label_pushed heq)
  · rw [h] at heq
    exact one (jmp_pushed heq)
  · obtain ⟨lo, b1, hb, hbk⟩ := inCall_end I ha hk hc h
    obtain ⟨-, l2, _, e1, v, hl, -, -, -, hcc, ⟨hne, ho⟩, hv, he⟩ := jcc_end c h lo hb hbk
    have h2 : EdgeLabel W c l l2 := by
      rcases hl with ⟨h1, h2, -⟩ | ⟨sb, h1, h2, -⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨sb, h1, h2⟩
    obtain rfl := edgeLabel_unique h2 el
    have hv : v = cury.step := UScalar.eq_of_val_eq hv
    subst hv
    have h0 := Result.ok_injective
      (hend.symm.trans (BeamcProofs.CertCheck.SegEnds.end_of_call_mem en hc (by
        rw [he]; exact List.mem_append_right _ (List.mem_singleton_self _))))
    cases h0
    obtain ⟨ws, rfl⟩ := resolve_of_edge hres
    exact ⟨_, ws, rfl, hcc, hne, ho⟩

end Walk

/-- **Where the machine is at the edge is the certificate's cut**: `edge_cut`'s premise at the pc. -/
theorem edge_pc {P : WProg World} {g : Nat} (F : FnFacts P g) {ci : Usize}
    (hs : ci.val < (P.X g).segs.val.length)
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0
      (P.X g).segs.val[ci.val].steps.val (P.W g).arF ((P.W g).C ci))
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {arms : Slice U32}
    {arE : BeamcCore.Opt.ssa_sym.sym.Arena} {stE : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {stp b : U32} {ws : alloc.vec.Vec U32} (hc : (P.W g).C ci y.2.2.1.step.val = some c) {l' : U32} {q : Nat}
    (het : EdgeTo (P.W g) c l' q) (hy : y.2.2.2.2 = true)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (P.X g).segs.val[ci.val] arms y
      (arE, stE, cur, .End stp (.Edge b ws), false))
    {ec : U32} (hf : opt_verify.cut.find_cut (alloc.vec.Vec.deref (P.X g).cert.cut.cuts) b = ok ec)
    (hne : ec ≠ ssa_sym.sym.NONE) : q = cutPc (P.X g) ec.val := by
  obtain ⟨_, _, h0, hcc, hn, -⟩ := edge_end_at hs I (F.ends ci hs) hc het hy hi
  cases h0
  have hne : ec ≠ opt_verify.cut.NONE := by
    simpa only [opt_verify.cut.NONE, ssa_sym.sym.NONE] using hne
  have h := F.cutOf ci hs _ c l' b ec hc hcc hn hf hne
  rcases het with ⟨ho, hq⟩ | ⟨-, hq⟩ | ⟨_, _, -, -, hq⟩
  · rw [hq, ← h]
    refine (F.edgePc ci hs _ c l' b _ hc hcc hn ?_).symm
    rw [c.atOp, ho]
  · exact hq.trans h
  · exact hq.trans h

/-- **At the cut an edge leads to**: from the walk's position at the call that pushed the edge, which is no op that ends
the activation; the machine has moved its pc alone. -/
theorem cutFrame_edge {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize}
    {σt σt' : BeamcProofs.Sim.MachEv.State World}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : TgtPc X W pin ci σt y) {cl : Call W.mf W.sigs W.atoms}
    (hc : W.C ci y.2.2.1.step.val = some cl)
    (ops : (∃ l, cl.op = .Label l) ∨ (∃ l, cl.op = .Jmp l) ∨ ∃ cond l, cl.op = .Jcc cond l)
    (hri : W.p0.ri.sp.val = X.arch.spReg ∧ W.p0.ri.ctx.val = X.arch.ctxReg) {b : U32} {ec : Nat} {t : U32}
    (hec : X.cert.cut.cuts.val[ec]? = some (b, t))
    (ho : mach_verify.segprod.edge_offset cl.pB W.mf b = ok cl.sp)
    (hregs : σt'.m.regs = σt.m.regs) (hent : σt'.entered = σt.entered) : CutFrame X W pin ec σt' := by
  obtain ⟨-, hs, c, d, -, I, hc', pos, hctx, hsp, ei, un⟩ := h
  rw [hc] at hc'
  cases hc'
  have rest := (I.lp _ _ hc).2
  have nt : ¬ TailAt W cl σt d y := by
    rintro ⟨⟨-, h, -⟩, -⟩
    rcases h with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      rcases ops with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e.symm.trans h
  have hd : d = cl.sp := by
    rcases pos with ⟨a, -⟩ | h | h
    · exact (BeamcProofs.CertCheck.OpenTgt.absorb_offset a).symm
    · exact (nt h).elim
    · exact h.2.1
  subst hd
  refine ⟨cl.sp, ⟨_, hec, by rw [← edge_offset_congr rest.frame]; exact ho⟩, ?_, ?_, ?_, ?_⟩
  · rw [hregs, ← hri.2, ← rest.ri]; exact hctx
  · rw [hregs, ← hri.1, ← rest.ri]; exact hsp
  · exact ei.keep fun h => by rw [hent]; exact h
  · intro h0
    rcases un with h | h | h
    · rw [hent]; exact h h0
    · exfalso
      rcases ops with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h <;> exact h
    · exact (nt h).elim

end BeamcProofs.RouteB.Checker.EdgeLand
