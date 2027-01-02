import BeamcProofs.CertCheck.ClobEff
import BeamcProofs.CertCheck.TailFloat
import BeamcProofs.RouteB.Checker.EmptySel
import BeamcProofs.RouteB.Checker.SilentOp

/-!
# `eff` at every silent step (HOP-OF-MACH, EFF-ENV-FIXED (c); V2)

A silent step's writes are what the machine does. Over the producer's table the step is one of four (`silent_kind`, on
`SilentOp.silent_call`): the step a data op returned (`HopEff.eff_data`), the step a frame op returned
(`HopEff.eff_frame`), the clobbers a collection call pushes first (`ClobEff.eff_clob`), or a tail resolver's `FrameExit`
(`TailFloat.eff_tail`). `eff_silent` puts the four together, and finds the walk's next step itself.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.SilentEff

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.ClobEff (GcCall)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.HopEff
open BeamcProofs.CertCheck.SegprodDispatch (DataOp Covered)
open BeamcProofs.CertCheck.SegprodLand (AdvOp OneStep)
open BeamcProofs.CertCheck.SegprodSound (StepEffectPin)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.EmptyMoved (LeadCall)
open BeamcProofs.RouteB.Checker.EventTgt (rt_answer)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.SilentOp
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.Sim

/-! ## A refused `Jcc` to a cold stub has a nonzero code -/

theorem push_edge_nz {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {block : U32} {s : I64}
    {x : core.result.Result U32 U16 × mach_verify.segprod.Prod}
    (hx : mach_verify.segprod.push_edge p mf block s = ok x) : ErrNZ x.1 := by
  obtain ⟨r, p'⟩ := x
  unfold mach_verify.segprod.push_edge at hx
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp hx
  split at h
  · rw [← ok_fst h]
    exact errNZ_err fun h0 => by
      have := congrArg UScalar.val h0
      simp [mach_verify.segprod.ERR_FRAME] at this
  · exact push_end_nz h

set_option maxHeartbeats 3000000 in
/-- `jcc` refuses a cold stub with an `ERR_*` constant, none of them 0. -/
theorem jcc_stub_nz {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {stub : mach_verify.segprod.Stub} {r : core.result.Result mach_verify.segprod.Op U16}
    (hst : mach_verify.segprod.stub_at p mf label = ok (some stub))
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub')) : ErrNZ r := by
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o0, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hst] at ho
  cases Result.ok_injective ho
  dsimp only at h
  repeat' (first
    | (have e := ok_fst h
       subst e
       first
         | (intro _ h0
            cases h0
            done)
         | exact ErrNZ.residual (by assumption) (by assumption) (by assumption)
         | (refine errNZ_err fun h0 => ?_
            have h1 := congrArg UScalar.val h0
            simp [mach_verify.segprod.ERR_GC_ROOTS, mach_verify.segprod.ERR_MISSING_LABEL] at h1
            done))
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       (first
         | (have hz := push_step_nz hx)
         | (have hz := push_edge_nz hx)
         | (have hz := push_rt_clobbers_nz hx)
         | skip)
       (try simp only [uncurry_eq] at h2)
       (try simp only at h2)
       have h := h2
       clear h2)
    | (split at h))

/-! ## The classification -/

theorem sil_of_or {k : opt_verify.seg.StepKind} (h : k = .Float ∨ k = .Stutter ∨ k = .Join) : Sil k := by
  rcases h with h | h | h <;> (rw [h]; exact trivial)

section Producer
variable {W : SegCalls} {ci : Usize} {steps : List SymStep} {c : Call W.mf W.sigs W.atoms}

/-- **The four silent steps** of call `c`, at index `j`. -/
inductive SilentAt (c : Call W.mf W.sigs W.atoms) (j : Nat) : Prop
  | data {kind ws} (hr : c.r = .Ok (.Step kind ws)) (hj : j = c.pA.steps.val.length) (dat : DataOp c.op)
  | frame {kind ws} (hr : c.r = .Ok (.Step kind ws)) (hj : j = c.pA.steps.val.length) (f : U32)
      (hop : c.op = .FrameEnter f ∧ f.val ≠ 0 ∨ c.op = .FrameExit f)
  | clob (g : GcCall c) (l : LeadCall c) (hj : j = c.pB.steps.val.length)
  | tail (t : TailRes W c) (hj : j = c.pB.steps.val.length + 1)

variable (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) {j : Nat} {a : SymStep}
  (ha : steps[j]? = some a) (hk : Sil a.kind) (hc : W.C ci j = some c)

include I ha hk hc in
/-- A silent step of a call that pushes `End`s only is the one it returned. -/
theorem stepped_of (np : ¬ BeamcProofs.CertCheck.SegprodTrace.PairOp c.op) :
    ∃ kind ws, c.r = .Ok (.Step kind ws) ∧ j = c.pA.steps.val.length := by
  obtain ⟨c1, h1, o, -⟩ := I.get j a ha
  rw [hc] at h1
  cases h1
  cases o with
  | stepped hr hj _ _ => exact ⟨_, _, hr, hj⟩
  | @inCall lo b hb same _ =>
    have h := sil_of_skel same.1 hk
    rw [isEnd_skel ((one_op_ie np c.eq).new j b lo hb).2] at h
    exact h.elim

include hc in
/-- A collection call that was not refused with a nonzero code is `ClobEff`'s. -/
theorem gcCall_of (ne : NoErr (W.C ci)) (l : LeadCall c) : GcCall c := by
  have ans : ∀ (ops : (∃ sym k, c.op = .CallRt sym k ∧ sym ≠ .Raise ∧ sym ≠ .ApplyMfa ∧ sym ≠ .ApplyFun) ∨
        ∃ n, c.op = .GrowStack n),
      ∃ kind ws, c.r = .Ok (.Step kind ws) := fun ops => by
    rcases rt_answer hc ne (ops.imp (fun ⟨s, k, h, r, _, _⟩ => ⟨s, k, h, r⟩) .inl) with h | ⟨-, ho⟩
    · exact h
    · rcases ops with ⟨_, _, h, -, na, nf⟩ | ⟨n, h⟩
      · rw [h] at ho
        exact (ho.callRt.elim na nf).elim
      · exact absurd h (ho.ne_growStack n)
  rcases l with ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨cond, l, sb, h, hs⟩
  · exact .inl ⟨by rw [h]; trivial, ans (.inr ⟨n, h⟩)⟩
  · exact .inl ⟨by rw [h]; trivial, ans (.inl ⟨_, n, h, nofun, nofun, nofun⟩)⟩
  · exact .inl ⟨by rw [h]; trivial, ans (.inl ⟨_, n, h, nofun, nofun, nofun⟩)⟩
  · refine .inr ⟨cond, l, sb, ?_⟩
    cases hr : c.r with
    | Ok o => exact ⟨o, h, hs, rfl⟩
    | Err e =>
      exfalso
      have eq := c.eq
      rw [h] at eq
      have na : c.r ≠ .Err mach_verify.segprod.ERR_ARITH_CHECK := fun h => by
        have h1 := congrArg UScalar.val (ne _ _ _ hc h)
        simp [mach_verify.segprod.ERR_ARITH_CHECK] at h1
      exact jcc_stub_nz hs (BeamcProofs.CertCheck.SegprodTrace.one_op_jcc_stub hs (by rw [c.atOp, h]) na eq).1 e hr (ne _ _ _ hc hr)

include I ha hk hc in
/-- **A silent step is one of the four.** -/
theorem silent_kind (ne : NoErr (W.C ci)) (ncl : ¬ HandlerClobStep W c j) : SilentAt c j := by
  by_cases nt : TailRes W c
  · obtain ⟨-, -, -, x, hx, h⟩ := tail_steps I hc (tailCall_of_tailRes nt)
    rw [ha] at hx
    cases hx
    rcases h with ⟨-, _, _, _, _, -, -, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · rw [h] at hk; exact hk.elim
    · exact .tail nt h
    · rw [h] at hk; exact hk.elim
  rcases silent_call I ha hk hc ne nt with adv | ⟨l, hj⟩ | hCl
  · have np : AdvOp c.op = true → ¬ BeamcProofs.CertCheck.SegprodTrace.PairOp c.op := by
      rintro h (⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩) <;> rw [e] at h <;> simp [AdvOp] at h
    by_cases hE : ∃ f, c.op = .FrameEnter f
    · obtain ⟨f, hf⟩ := hE
      obtain ⟨kind, ws, hr, hj⟩ := stepped_of I ha hk hc (np (by rw [hf]; rfl))
      have eq := c.eq
      rw [hr, hf] at eq
      refine .frame hr hj f (.inl ⟨hf, fun h0 => ?_⟩)
      exact (BeamcProofs.RouteB.E2.one_op_frameEnter_paired eq).2.1 (UScalar.eq_of_val_eq (by simpa using h0))
    by_cases hX : ∃ f, c.op = .FrameExit f
    · obtain ⟨f, hf⟩ := hX
      obtain ⟨kind, ws, hr, hj⟩ := stepped_of I ha hk hc (np (by rw [hf]; rfl))
      exact .frame hr hj f (.inr hf)
    have hadv := adv (fun f h => hE ⟨f, h⟩) fun f h => hX ⟨f, h⟩
    obtain ⟨kind, ws, hr, hj⟩ := stepped_of I ha hk hc (np hadv)
    refine .data hr hj ⟨?_, fun f h => hE ⟨f, h⟩, fun f h => hX ⟨f, h⟩⟩
    -- a `Label` hands back no step; every other op that falls through is covered
    have eq := c.eq
    rw [hr] at eq
    cases hop : c.op with
    | Label l =>
      rw [hop] at eq
      rcases (BeamcProofs.RouteB.E2.one_op_label eq).2.2 with ⟨h, -⟩ | ⟨_, h, -⟩ <;> cases h
    | Jmp _ | Jcc _ _ | CallFunc _ _ | CallRt _ _ | TailJmpFunc _ | GrowStack _ | Ret | Trap | CallInd _ _
    | TailJmpInd _ => rw [hop] at hadv; simp [AdvOp] at hadv
    | _ => exact trivial
  · exact .clob (gcCall_of hc ne l) l hj
  · exact absurd hCl ncl

end Producer

/-! ## The effect -/

/-- The walk's next step after the one a call returned is another call's (`MoveSel`). -/
theorem moveSel_stepped {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {choices : Slice U32} {y y' : WState}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (sf : SegFwd s)
    (hi : Iter s choices y y') (hr : y'.2.2.2.2 = true) (hnx : y'.2.2.1.step ≠ opt_verify.seg.NONE) {stp : SymStep}
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp) (hk : Sil stp.kind) {c : Call W.mf W.sigs W.atoms}
    (hc : W.C ci y.2.2.1.step.val = some c) (hj : y.2.2.1.step.val = c.pA.steps.val.length) : MoveSel W ci y y' := by
  refine moveSel_of I hi hr hnx fun c0 c' h0 hc' e => ?_
  rw [hc] at h0
  cases h0
  subst e
  obtain ⟨stp', hstp', hn⟩ := iter_silent_next hi hr
  rw [hstp] at hstp'
  cases hstp'
  have hlt : y.2.2.1.step.val < y'.2.2.1.step.val := by
    rw [hn]
    refine (sf _ _ hstp).1 ?_
    revert hk
    cases stp.kind <;> simp [Sil, BeamcProofs.CertCheck.ArmsReach.Plain]
  obtain ⟨c1, h1, o, -⟩ := I.get _ _ (List.getElem?_eq_getElem (I.lt hc'))
  rw [hc'] at h1
  cases h1
  cases o with
  | stepped _ h _ _ => omega
  | inCall _ hb _ _ =>
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega

/-- **`eff` at every silent step** (`HopMach.silent`'s `eff`; SP and `ctx` the producer's). Taken of the run: `one`, that
the hop is the one machine step of an op that falls through or moves the frame (`SegprodLand.OneStep`; from the hop by
`OneStepOf.oneStep_of_hop`); `stay`, that a collection's clobbers do not move the machine; at a tail resolver's `FrameExit`
the macro step (`mac`), the boundary after it (`bnd`) and `hab` (TAIL-MABI).
Of the walk: `fa`, `swf`, `grow`. Of the program: `env`, `logic`, `ff` (#2077). -/
theorem eff_silent {World : Type} {X : CutCtx World} {W : SegCalls} {mabi : MachEv.Abi}
    {T : BeamcProofs.CertCheck.CutChecked.MTrace X mabi} {B : Nat → Prop} {k k' : Nat} {evs} {ci : Usize}
    {s : opt_verify.seg.Segment} {choices : Slice U32} {y y' : WState} {stp : SymStep}
    {c : Call W.mf W.sigs W.atoms}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (ne : NoErr (W.C ci)) (sf : SegFwd s)
    (hi : Iter s choices y y') (hr : y'.2.2.2.2 = true) (hnx : y'.2.2.1.step ≠ opt_verify.seg.NONE)
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp) (hc : W.C ci y.2.2.1.step.val = some c)
    (mac : TailRes W c → T.macro B k evs k')
    (stay : LeadCall c ∧ y.2.2.1.step.val = c.pB.steps.val.length → T.st k' = T.st k)
    (one : AdvOp c.op = true → (∀ l, c.op ≠ .Label l) → OneStep X mabi W (T.st k) (T.st k') c)
    (bnd : TailRes W c → (T.st k).m.pc = c.pos.val + 3 → B (k + 1)) (hab : TailRes W c → mabi = X.mabi)
    (fa : BeamcProofs.SsaSym.W.Arena.WF (wArena y.1))
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes))
    (grow : BeamcProofs.CertCheck.AddSound.Grows W.arF y.1)
    (env : (T.st k).m.env = X.prog.consts X.func) (logic : (X.prog.consts X.func).logicFlags = true)
    (ff : ∀ f, (c.op = .FrameEnter f ∨ c.op = .FrameExit f ∨ (TailRes W c ∧ f = W.mf.frame_size)) →
      FrameFacts X W c f)
    (entryCsr : Nat → BitVec 64) (pin : EntryPin) (tp : TgtPc X W pin ci (T.st k) y)
    {Zn : BeamcProofs.CertCheck.Region.Zones} (E : WEnv) (ρ : Nat → BitVec 64) (φ : _)
    (co : BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState (seen X W ci (T.st k) y).m) y.1 y.2.1 E ρ φ)
    (we : BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E)
    (ncl : ¬ HandlerClobStep W c y.2.2.1.step.val) :
    StepEffectPin (wArena y.1) E (Reads.ofState (seen X W ci (T.st k) y).m)
      (Reads.ofState (seen X W ci (T.st k') y').m) (alloc.vec.Vec.deref stp.writes).val
      c.pB.ri.sp.val c.pB.ri.ctx.val := by
  have hk : Sil stp.kind := by
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    rcases y with ⟨ar, st, cur, ev, r⟩
    rcases y' with ⟨ar', st', cur', ev', r'⟩
    simp only at hy hr
    subst hy hr
    exact sil_of_or (BeamcProofs.CertCheck.CovIter.iter_run_kind _ _ _ hi hstp)
  obtain ⟨stp', hstp', hn⟩ := iter_silent_next hi hr
  rw [hstp] at hstp'
  cases hstp'
  rcases silent_kind I hstp hk hc ne ncl with ⟨h, hj, dat⟩ | ⟨h, hj, f, hop⟩ | ⟨g, l, hj⟩ | ⟨t, hj⟩
  · refine eff_pin (eff_data I hstp hc h dat
      (moveSel_stepped I sf hi hr hnx hstp hk hc hj) fa swf (one ?_ ?_) grow env logic entryCsr pin tp
      E ρ φ co we) _ _
    all_goals
      have cov := dat.1
      revert cov
      cases c.op <;> simp [Covered, AdvOp]
  · refine eff_frame I hstp hc h hop (ff f ?_) (moveSel_stepped I sf hi hr hnx hstp hk hc hj) fa
      (one ?_ ?_) grow entryCsr pin tp E ρ φ co we
    · rcases hop with ⟨h, -⟩ | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases hop with ⟨h, -⟩ | h <;> rw [h] <;> rfl
    · intro l hl
      rcases hop with ⟨h, -⟩ | h <;> rw [h] at hl <;> cases hl
  · rw [stay ⟨l, hj⟩]
    have hne : stp.next ≠ opt_verify.seg.NONE := hn ▸ hnx
    refine eff_pin (BeamcProofs.CertCheck.ClobEff.eff_clob I hstp hc g hj (fun c0 h0 => ?_) _ E) _ _
    rw [hc] at h0
    cases h0
    obtain ⟨c1, hc1, -, lk, -⟩ := I.get _ _ hstp
    obtain ⟨c', hc', -⟩ := lk hne
    rw [hn, hc', ((BeamcProofs.RouteB.Checker.EmptySel.lead_stays I l hstp hc hj).2 c' hc').1]
  · -- the walk's next step is the call's `End`
    obtain ⟨c1, hc1, -, lk, -⟩ := I.get _ _ hstp
    rw [hc] at hc1
    cases hc1
    obtain ⟨c', hc', hf⟩ := lk (hn ▸ hnx)
    obtain rfl : c = c' := by
      rcases hf with e | ⟨e, hx, -⟩
      · exact e
      · simp [Call.exit, t.1] at hx
    rw [← hn] at hc'
    have hlt : y.2.2.1.step.val < y'.2.2.1.step.val := by
      rw [hn]
      refine (sf _ _ hstp).1 ?_
      revert hk
      cases stp.kind <;> simp [Sil, BeamcProofs.CertCheck.ArmsReach.Plain]
    have hj' : y'.2.2.1.step.val = c.pB.steps.val.length + 2 := by
      obtain ⟨-, -, -, _, -, h⟩ := tail_steps I hc' (tailCall_of_tailRes t)
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    exact BeamcProofs.CertCheck.TailFloat.eff_tail (hab t) (mac t) I hstp hc t hj hc' hj' (bnd t)
      (ff _ (.inr (.inr ⟨t, rfl⟩))) fa grow entryCsr pin tp E ρ φ co we

end BeamcProofs.RouteB.Checker.SilentEff
