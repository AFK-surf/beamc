import BeamcProofs.CertCheck.HopEff
import BeamcProofs.CertCheck.TailCoh

/-! # The `Float` of a tail resolver call, on the cut walk (TAIL-COH, EFF-ENV-FIXED (c), SEGPROD, P4)

The second step of a tail resolver call carries the producer's `frame_exit_writes` at the call's offset,
in an arena the final one extends (`tail_float`, from the tail `one_op` inversion): `TailCoh.tail_eff`'s
`hw`. With the walk's position (`TgtPc`'s `TailAt`) and the function's saved registers (`FrameFacts`) the
machine's `FrameExit` is that step's effect (`eff_tail`), the form `HopMach.eff` asks. -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.TailFloat

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.HopEff (FrameFacts)
open BeamcProofs.Sim (MachEvStep)
open BeamcProofs.Sim.MachEv (Prog Arch)

/-- **A tail resolver call's `Float` carries its `FrameExit`'s writes.** -/
theorem tail_float {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {steps : List opt_verify.seg.SymStep}
    {ar : XA} {C : Nat → Option (SegprodTrace.Call mf sigs atoms)}
    (I : SegprodTrace.Inv mf sigs atoms p0 steps ar C) {j : Nat}
    {c : SegprodTrace.Call mf sigs atoms} (hc : C j = some c) (ht : SegprodTrace.TailCall c)
    (hj : j = c.pB.steps.val.length + 1) {stp : opt_verify.seg.SymStep}
    (hstp : steps[j]? = some stp) :
    ∃ ar1 ar2, mach_verify.segprod.frame_exit_writes mf ar1 c.sp
        (UScalar.hcast .I64 mf.frame_size) = ok (stp.writes, ar2) ∧
      BeamcProofs.CertCheck.AddSound.Grows ar2 ar := by
  have gA := SegprodDispatch.inv_call_grows I hc
  obtain ⟨hr, func, k, hf, hop⟩ := ht
  have heq := c.eq
  rw [hr, hop] at heq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wx, _, _, nd, v, _, _, _, _, _, ar3, ar4,
    _, _, _, _, _, hw, _, hi, _, _, _, _, _, _, s1, _⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_tail hf heq
  obtain ⟨c', hc', o, -⟩ := I.get j _ hstp
  rw [hc] at hc'
  cases hc'
  cases o with
  | stepped hr' _ _ _ => rw [hr] at hr'; cases hr'
  | @inCall lo b hb same pre =>
    rw [hj, s1] at hb
    cases hb
    refine ⟨ar3, ar4, ?_, SegprodTrace.Grows.trans (BeamcProofs.CertCheck.AddSound.intern_grows hi) gA⟩
    rw [← same.2.1]
    exact hw

/-- **`eff` at a tail resolver call's `Float`** (`HopMach.eff`, TAIL-COH): the macro step is the
`FrameExit` alone (`bnd`, as `tailLand_of`), read before and after with the resolver's result in the
return register (`seen`). `hab` is TAIL-MABI (the run's ABI is the one `seen` reads); `hc'` / `hj'` the
walk's next step, the call's `End` (as `tailLand_of` finds it); `grow` / `fa` as `HopEff.eff_data`. -/
theorem eff_tail {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {mabi : BeamcProofs.Sim.MachEv.Abi} (hab : mabi = X.mabi) {T : CutChecked.MTrace X mabi}
    {B : Nat → Prop} {k k' : Nat} {evs}
    {ci : Usize} {s : opt_verify.seg.Segment} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    {stp : opt_verify.seg.SymStep} {c : SegprodTrace.Call W.mf W.sigs W.atoms}
    (hm : T.macro B k evs k')
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp)
    (hc : W.C ci y.2.2.1.step.val = some c) (htr : CutWalk.TailRes W c)
    (hj : y.2.2.1.step.val = c.pB.steps.val.length + 1)
    (hc' : W.C ci y'.2.2.1.step.val = some c)
    (hj' : y'.2.2.1.step.val = c.pB.steps.val.length + 2)
    (bnd : (T.st k).m.pc = c.pos.val + 3 → B (k + 1))
    (ff : FrameFacts X W c W.mf.frame_size)
    (fa : BeamcProofs.SsaSym.W.Arena.WF (wArena y.1))
    (grow : BeamcProofs.CertCheck.AddSound.Grows W.arF y.1)
    (entryCsr : Nat → BitVec 64) (pin : CutWalk.EntryPin)
    (tp : CutWalk.TgtPc X W pin ci (T.st k) y)
    {Zn : BeamcProofs.CertCheck.Region.Zones} (E : WEnv) (ρ : Nat → BitVec 64)
    (φ : _)
    (co : BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState (CutWalk.seen X W ci (T.st k) y).m)
      y.1 y.2.1 E ρ φ)
    (we : BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E) :
    StepEffectPin (wArena y.1) E (Reads.ofState (CutWalk.seen X W ci (T.st k) y).m)
      (Reads.ofState (CutWalk.seen X W ci (T.st k') y').m) (alloc.vec.Vec.deref stp.writes).val
      c.pB.ri.sp.val c.pB.ri.ctx.val := by
  subst hab
  have hcall := CutWalk.tailCall_of_tailRes htr
  obtain ⟨-, hfe, -, -⟩ := SegprodTrace.tail_steps I hc hcall
  obtain ⟨ar1, ar2, hw, g⟩ := tail_float I hc hcall hj hstp
  obtain ⟨hf, -, c0, d, hops, -, hc0, ha, -, hsp, -, -⟩ := tp
  rw [hc] at hc0
  obtain rfl := Option.some.inj hc0
  -- the machine is at the `FrameExit`
  obtain ⟨hpc, hd⟩ : (T.st k).m.pc = c.pos.val + 3 ∧ d = c.sp := by
    rcases ha with ⟨-, h⟩ | ⟨-, ⟨-, h1, h2⟩ | ⟨h, -⟩⟩ | ⟨⟨-, ⟨_, _, hjc⟩, -⟩, -⟩
    · have := h.1 htr; omega
    · exact ⟨h1, h2⟩
    · omega
    · obtain ⟨-, _, _, _, _, -, ho, -⟩ := htr
      rw [ho] at hjc; cases hjc
  subst hd
  have hk' : k' = k + 0 + 1 :=
    SegprodLand.macro_end (n := 0) hm (bnd hpc) (fun j h1 h2 => by omega)
  subst hk'
  have hstep : MachEvStep X.arch X.mabi X.prog X.tbl X.runtime (T.st k) (T.ev k) (T.st (k + 1)) :=
    T.step k (fun L hL => hm.2.2.2.1 k (by omega) L hL)
  have hop : X.prog.opAt (T.st k).func (T.st k).m.pc = some (.FrameExit W.mf.frame_size) := by
    rw [Prog.opAt, hf, hops, hpc]; exact hfe
  obtain ⟨sv, hsv⟩ : ∃ sv, mach_verify.segprod.saved_csrs W.mf = ok sv := by
    have h := hw
    unfold mach_verify.segprod.frame_exit_writes at h
    obtain ⟨sv, hsv, -⟩ := (bind_eq_ok _ _ _).mp h
    exact ⟨sv, hsv⟩
  obtain ⟨h1, h2, -, -⟩ := ff.csrs sv hsv
  have hret : X.arch.retReg ∉ sv.val.map (·.val) := by
    rw [← h1, ff.arch]
    intro hx
    have hx := (BeamcProofs.Sim.F0.savedCsrs_sublist _ _).subset hx
    simp [Arch.x86] at hx
  have gw := SegprodTrace.Grows.trans g grow
  have no : ar2.overflow = false := by
    cases hA : ar2.overflow
    · rfl
    · exact absurd (gw.2 hA) (by simp [co.noOvf])
  have hs : X.arch.spReg = c.pB.ri.sp.val := by rw [ff.arch]; exact ff.spR.symm
  have out := (TailCoh.tail_eff (pin := pin) ff.arch hstep
    (y := y) (y' := y') ⟨c, hc, htr, by omega⟩ ⟨c, hc', htr, by omega⟩
    ⟨ar1, ar2, hw, gw.1, no⟩ hop (by rw [hs]; exact hsp) hsv
    (by rw [hf]; exact h1) h2 hret (E := E) (ρ := ρ) ⟨fa, co.small, co.pv⟩ we.1.2.1
    c.pB.ri.ctx.val).1
  rw [hs] at out
  rw [BeamcProofs.Ssa.deref_val]
  exact out

end BeamcProofs.CertCheck.TailFloat
