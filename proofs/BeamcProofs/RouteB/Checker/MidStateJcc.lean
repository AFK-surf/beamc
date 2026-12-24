import BeamcProofs.RouteB.Checker.MidState
import BeamcProofs.CertCheck.SegprodAbsorbStep
import BeamcProofs.RouteB.E2.RtStub
import BeamcProofs.RouteB.E2.ApplyMfaRun

/-!
# GUARD-MID, a folded `Jcc` not taken (P4, on LV's `MidState`)

T11's exception check after a call, `CmpRI cret, k; Jcc Eq L` with `L` the propagation block
(`segprod.rs` `jcc`, the `p_prop` fold), is absorbed by the producer: `Goto (pos + 1)`, no step
pushed (`SegprodSound.jcc_goto`; a cold-stub `Jcc` pushes its Float / `Gc` pair, `RtStub.StubPair`,
so it is never absorbed). When the machine does not take it (the call did not raise), the step
only moves the pc to `pos + 1`, so `InvBody` holds there for the same walk state
(`MidState.invBody_goto`): `invBody_foldJcc`. The taken arm enters the propagation block, the
unwind's (MACRO-FACTS, rule 3).
-/

namespace BeamcProofs.RouteB.Checker.MidState

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {X : CutCtx World} {W : SegCalls}

/-- `one_op` on a `Jcc` is `jcc`, the offset and the walk's path kept. -/
theorem one_op_jcc_inv {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA} {cond : beamc_core.mach.Cond}
    {l : U32} {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc cond l) pos sp start onPath first prev
      sub = ok (r, p', ar', sp', onPath', first', prev', sub')) :
    mach_verify.segprod.jcc p mf ar pos sp cond l onPath first prev sub =
      ok (r, p', ar', first', prev', sub') ∧ sp' = sp := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  obtain ⟨⟨r1, p1, ar1, f1, pv1, s1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := e
  exact ⟨h1, rfl⟩

/-- **An absorbed `Jcc`** (a call returning `Goto q` with no step pushed) **is the T11 fold** and
goes on at `pos + 1`, the offset kept. -/
theorem absorbed_jcc (c : Call W.mf W.sigs W.atoms) {q : Usize} (hr : c.r = .Ok (.Goto q))
    (np : c.pA.steps.val.length = c.pB.steps.val.length) {cond : beamc_core.mach.Cond} {l : U32}
    (hl : c.op = .Jcc cond l) :
    q.val = c.pos.val + 1 ∧ c.sp' = c.sp ∧ cond = .Eq := by
  have e := c.eq
  rw [hr, hl] at e
  obtain ⟨hj, hsp⟩ := one_op_jcc_inv e
  have hj0 := hj
  unfold mach_verify.segprod.jcc at hj
  obtain ⟨o, ho, -⟩ := (bind_eq_ok _ _ _).mp hj
  cases o with
  | some stub =>
    exfalso
    obtain ⟨k, hk, ⟨st, hst, -, -⟩, -⟩ := BeamcProofs.RouteB.E2.jcc_stub_float_gc ho hj0
    have := (List.getElem?_eq_some_iff.mp hst).1
    omega
  | none =>
    obtain ⟨hg, -, -, -, -, -, hc, -⟩ := SegprodSound.jcc_goto hj0 ho
    exact ⟨hg, hsp, hc⟩

/-- `tgtPc_head` with the absorbed call's `np` (it pushes no step). -/
theorem tgtPc_head' {pin : EntryPin} {ci : Std.Usize} {σt : MachEv.State World}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : TgtPc X W pin ci σt y) :
    (∃ c, W.C ci y.2.2.1.step.val = some c ∧ c.pos.val = σt.m.pc) ∨
      (∃ (ca : Call W.mf W.sigs W.atoms) (q : Std.Usize), ca.pos.val = σt.m.pc ∧
        ca.r = .Ok (.Goto q) ∧ ca.pA.steps.val.length = ca.pB.steps.val.length ∧
        CallOk W.p0 ca ∧
        (ca.sp' = ca.sp → TgtPc X W pin ci (movePc σt q.val) y)) ∨
      (∃ c d, W.C ci y.2.2.1.step.val = some c ∧ TailAt W c σt d y) ∨
      ∃ c d, W.C ci y.2.2.1.step.val = some c ∧ EdgeAt W c σt d y := by
  obtain ⟨hfn, hs, c, d, hf, hI, hc, ha, hctx, hsp, hen, hun⟩ := h
  by_cases tl : TailAt W c σt d y
  · exact .inr (.inr (.inl ⟨c, d, hc, tl⟩))
  replace ha := ha.imp_right fun h => h.resolve_left tl
  rcases ha with ⟨ha, ent, -⟩ | ed
  rotate_left
  · exact .inr (.inr (.inr ⟨c, d, hc, ed⟩))
  replace hun := (or_assoc.mpr hun).resolve_right tl
  generalize hx : (σt.m.pc, d) = x at ha
  cases ha with
  | refl =>
    left
    exact ⟨c, hc, (congrArg Prod.fst hx).symm⟩
  | goto ca hca hr np lp nc rest =>
    right; left
    subst hx
    have hpos : ca.pos.val = σt.m.pc := congrArg Prod.fst hca
    have hd : ca.sp = d := congrArg Prod.snd hca
    refine ⟨ca, _, hpos, hr, np, lp, fun hsp' => ?_⟩
    have stop : BeamcProofs.CertCheck.SegprodTrace.Stop W.mf W.p0 (_, ca.sp') c.entry :=
      ⟨ca.landed_goto lp.pb.1.labOk hr, nc⟩
    rw [hsp', hd] at rest stop
    refine ⟨hfn, hs, c, d, hf, hI, hc, .inl ⟨rest, ent, .inl stop⟩, hctx, hsp, hen, ?_⟩
    rcases hun with h | h
    exacts [.inl h, .inr (.inl h)]

/-- **A folded `Jcc` not taken keeps `InvBody`**, for the same walk state: the machine is before the
current call, at an absorbed `Jcc` whose condition is false (the call before did not raise); the
step emits nothing and moves the pc to `pos + 1`. -/
theorem invBody_foldJcc {mabi : MachEv.Abi} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {σs : State World} {σt σt' : MachEv.State World}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {tr : Trace}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (step : MachEvStep X.arch mabi X.prog X.tbl X.runtime σt tr σt')
    (notCall : ∀ c, W.C ci y.2.2.1.step.val = some c → c.pos.val ≠ σt.m.pc)
    (notEdge : ∀ c d, W.C ci y.2.2.1.step.val = some c → ¬ EdgeAt W c σt d y)
    {cond : beamc_core.mach.Cond} {l : U32}
    (hop : X.prog.opAt σt.func σt.m.pc = some (.Jcc cond l))
    (hnot : σt.m.condition cond = some false) :
    tr = [] ∧ InvBody X entryCsr pin c cm ma pw W σs σt' pi ci ar0 w0 y psT := by
  obtain ⟨-, -, -, -, -, -, -, -, -, htp⟩ := id hb
  have hfn : X.prog.funcs[σt.func]? = some W.mf.ops.val := by
    rw [htp.1]; exact htp.2.choose_spec.choose_spec.choose_spec.1
  rcases tgtPc_head' htp with ⟨c, hc, hp⟩ | ⟨ca, q, hp, hr, np, lp, next⟩ | ⟨c, d, -, tl⟩ | ⟨c, d, hc, ed⟩
  · exact absurd hp (notCall c hc)
  rotate_right
  · exact absurd ed (notEdge c d hc)
  rotate_left
  · -- in a tail resolver's exit the machine is at its `FrameExit` / `TailJmpInd`
    exfalso
    rcases tailAt_op hfn tl with ⟨n, h⟩ | ⟨r, h⟩ <;> rw [h] at hop <;> cases hop
  · have hco := call_opAt ca hfn hp.symm
    have hcl : ca.op = .Jcc cond l := Option.some.inj (hco.symm.trans hop)
    obtain ⟨hq, hsp, -⟩ := absorbed_jcc ca hr np hcl
    obtain ⟨htr, rfl⟩ := BeamcProofs.RouteB.E2.step_jccNot hop hnot step
    refine ⟨htr, ?_⟩
    have hm : ({ σt with m := σt.m.adv } : MachEv.State World) = movePc σt q.val := by
      simp only [movePc, MState.adv, MState.goto, hq, hp]
    rw [hm]
    exact invBody_goto hb (next hsp)

end BeamcProofs.RouteB.Checker.MidState
