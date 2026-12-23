import BeamcProofs.CertCheck.SegprodLand
import BeamcProofs.CertCheck.BarStepOnce
import BeamcProofs.CertCheck.CovIter
import BeamcProofs.CertCheck.TailFirst

/-! # A tail resolver's `FrameExit` hop lands at its `TailJmpInd` (TAIL-LAND, SEGPROD, P4)

`TailLand` (`CutHopTgt`): the walk is at a step of a tail resolver call and goes on. That step is
the call's `Float` (`n + 1`): the `Barrier` (`n`) and the `End` (`n + 2`) stop the walk. The machine
is at the `FrameExit` (`TailAt`), runs it and stands at the `TailJmpInd`, the frame popped; the walk's
next step is the call's last one, the `End`. -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodLand

open BeamcCore.CertCheck beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- **A `MachEv` step at `FrameExit 0`** (`frameNop`): no event, same function, the pc to the next
op, every register kept. -/
theorem mev_frameExit0 {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    {f : U32} (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.FrameExit f)) (hf : f.val = 0) :
    tr = [] ∧ s'.func = s.func ∧ s'.m.pc = s.m.pc + 1 ∧ ∀ r, s'.m.regs r = s.m.regs r := by
  cases h with
  | localOp _ hfun st _ =>
    exfalso
    refine BeamcProofs.RouteB.E2.machStep_not_frame st (frame := f) (.inr ?_)
    rw [Prog.opAt, hfun] at hop
    exact hop
  | rtCall _ hc _ _ =>
    unfold AbiTable.calleeAt at hc; rw [hop] at hc; simp at hc
  | callFunc _ h2 => rw [hop] at h2; cases h2
  | callInd _ h2 => rw [hop] at h2; cases h2
  | ret _ h2 => rw [hop] at h2; cases h2
  | retTop _ h2 => rw [hop] at h2; cases h2
  | tailFunc _ h2 => rw [hop] at h2; cases h2
  | tailInd _ h2 => rw [hop] at h2; cases h2
  | xret _ h2 => rw [hop] at h2; cases h2
  | xretTop _ h2 => rw [hop] at h2; cases h2
  | callXret _ h2 => rw [hop] at h2; cases h2
  | frameNop _ _ _ => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | frameEnter _ h2 _ _ _ => rw [hop] at h2; cases h2
  | frameExit _ h2 hne _ => rw [hop] at h2; cases h2; exact absurd hf hne
  | trap _ h2 => rw [hop] at h2; cases h2
  | jumpTable _ h2 => rw [hop] at h2; cases h2

/-- **A `MachEv` step at `FrameExit f`** (`f = 0` or not): SP up by `f`, a register that is not SP,
a saved CSR or the link register kept. -/
theorem mev_frameExit_pins {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    {f : U32} (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.FrameExit f)) :
    s'.func = s.func ∧ s'.m.pc = s.m.pc + 1 ∧
      s'.m.regs arch.spReg = s.m.regs arch.spReg + BitVec.ofNat 64 f.val ∧
      ∀ r, r ≠ arch.spReg → r ∉ prog.saved arch s.func →
        (∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr) → s'.m.regs r = s.m.regs r := by
  by_cases hf : f.val = 0
  · obtain ⟨-, h1, h2, h3⟩ := mev_frameExit0 h hop hf
    exact ⟨h1, h2, by rw [h3, hf]; simp, fun r _ _ _ => h3 r⟩
  · obtain ⟨-, h1, -, h2, h3, h4⟩ := mev_frameExit h hop hf
    exact ⟨h1, h2, h3, h4⟩

/-- **A silent step of a tail resolver call is its `Float`**: the machine is at the call's `FrameExit`,
SP at the entry's plus the call's offset (`-frame_size`), and the walk goes on to the call's `End`. -/
theorem tail_float_pos {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {pin : CutWalk.EntryPin} {ci : Usize} {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {σt : MachEv.State World}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (sf : BarStepOnce.SegFwd s)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y') (hr : y'.2.2.2.2 = true)
    (hnx : y'.2.2.1.step ≠ opt_verify.seg.NONE)
    {c : SegprodTrace.Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c)
    (htr : CutWalk.TailRes W c) (htp : CutWalk.TgtPc X W pin ci σt y) :
    ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧ stp.kind = .Float ∧
      y.2.2.1.step.val = c.pB.steps.val.length + 1 ∧
      W.C ci y'.2.2.1.step.val = some c ∧ y'.2.2.1.step.val = c.pB.steps.val.length + 2 ∧
      W.mf.ops.val[c.pos.val + 3]? = some (.FrameExit W.mf.frame_size) ∧
      c.sp.val = -(W.mf.frame_size.val : Int) ∧ σt.m.pc = c.pos.val + 3 ∧
      σt.m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv := by
  obtain ⟨-, -, c0, d, -, -, hc0, ha, -, hsp, -, -⟩ := htp
  rw [hc] at hc0
  obtain rfl := Option.some.inj hc0
  -- the walk's step is the call's `Float`
  obtain ⟨stp, hstp, hnext⟩ := CutWalk.iter_silent_next hi hr
  have hk : stp.kind = .Float ∨ stp.kind = .Stutter ∨ stp.kind = .Join := by
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    rcases y with ⟨ar, st, cur, ev, run⟩
    rcases y' with ⟨ar', st', cur', ev', run'⟩
    simp only at hy hr
    subst hy hr
    exact CovIter.iter_run_kind s choices stp hi hstp
  obtain ⟨-, hfe, hspv, a0, ha0, hj⟩ :=
    SegprodTrace.tail_steps I hc (CutWalk.tailCall_of_tailRes htr)
  rw [hstp] at ha0
  obtain rfl := Option.some.inj ha0
  have hj1 : y.2.2.1.step.val = c.pB.steps.val.length + 1 := by
    rcases hj with ⟨-, imm, args, roots, e⟩ | ⟨h, -⟩ | ⟨-, e⟩
    · rw [e] at hk; simp at hk
    · exact h
    · rw [e] at hk; simp at hk
  have hfl : stp.kind = .Float := by
    rcases hj with ⟨h, -⟩ | ⟨-, e⟩ | ⟨h, -⟩
    · omega
    · exact e
    · omega
  -- the machine is at the `FrameExit`
  obtain ⟨hpc, hd⟩ : σt.m.pc = c.pos.val + 3 ∧ d = c.sp := by
    rcases ha with ⟨-, h⟩ | ⟨-, ⟨-, h1, h2⟩ | ⟨h, -⟩⟩ | ⟨⟨-, ⟨_, _, hj⟩, -⟩, -⟩
    · have := h htr; omega
    · exact ⟨h1, h2⟩
    · omega
    · -- a tail resolver is no `Jcc`
      obtain ⟨-, _, _, _, _, -, ho, -⟩ := htr
      rw [ho] at hj; cases hj
  subst hd
  -- the walk's next step is the call's `End`
  obtain ⟨c1, hc1, -, hl, -⟩ := I.get _ _ hstp
  rw [hc] at hc1
  obtain rfl := Option.some.inj hc1
  obtain ⟨c', hc', hfo⟩ := hl (hnext ▸ hnx)
  have hcc : c' = c := by
    rcases hfo with e | ⟨e, hx, -⟩
    · exact e.symm
    · simp [SegprodTrace.Call.exit, htr.1] at hx
  subst hcc
  have hc2 : W.C ci y'.2.2.1.step.val = some c' := by rw [hnext]; exact hc'
  have hlt : y.2.2.1.step.val < y'.2.2.1.step.val := by
    rw [hnext]; exact (sf _ _ hstp).1 (.inr hfl)
  have hj2 : y'.2.2.1.step.val = c'.pB.steps.val.length + 2 := by
    obtain ⟨-, -, -, _, -, h⟩ :=
      SegprodTrace.tail_steps I hc2 (CutWalk.tailCall_of_tailRes htr)
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  exact ⟨stp, hstp, hfl, hj1, hc2, hj2, hfe, hspv, hpc, hsp⟩

/-- **`TailLand` from the producer's table**: at a silent step of a tail resolver call (its
`Float`), the macro step is the `FrameExit` alone (`bnd`: MACRO-FACTS puts a boundary at the
`TailJmpInd`), and the position after it is the `TailJmpInd`'s, the walk at the call's `End`.
`reg` follows from `produce` (x86-64): `landPrem_ri` and `landPrem_sv`. -/
theorem tailLand_of {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {mabi : MachEv.Abi} {T : CutChecked.MTrace X mabi} {B : Nat → Prop} {k k' : Nat} {evs}
    {pin : CutWalk.EntryPin} {ci : Usize} {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (hm : T.macro B k evs k')
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (sf : BarStepOnce.SegFwd s)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y') (hr : y'.2.2.2.2 = true)
    (hnx : y'.2.2.1.step ≠ opt_verify.seg.NONE)
    (bnd : ∀ c, W.C ci y.2.2.1.step.val = some c → CutWalk.TailRes W c →
      (T.st k).m.pc = c.pos.val + 3 → B (k + 1))
    (reg : ∀ c, W.C ci y.2.2.1.step.val = some c →
      c.pB.ri.sp.val = X.arch.spReg ∧ c.pB.ri.ctx.val ≠ X.arch.spReg ∧
        c.pB.ri.ctx.val ∉ X.prog.saved X.arch X.func ∧
        ∀ lr slot, X.arch.lr = some (lr, slot) → c.pB.ri.ctx.val ≠ lr) :
    CutWalk.TailLand X W pin ci y y' (T.st k) (T.st k') := by
  intro c hc htr htp
  obtain ⟨hf, hs, c0, d, hops, hinv, hc0, -, hctx, -, -, -⟩ := id htp
  rw [hc] at hc0
  obtain rfl := Option.some.inj hc0
  obtain ⟨-, -, -, -, hc2, hj2, hfe, hspv, hpc, hsp⟩ := tail_float_pos I sf hi hr hnx hc htr htp
  -- the macro step is the `FrameExit`
  have hk' : k' = k + 0 + 1 := macro_end (n := 0) hm (bnd c hc htr hpc) (fun j h1 h2 => by omega)
  subst hk'
  have hstep : MachEvStep X.arch mabi X.prog X.tbl X.runtime (T.st k) (T.ev k) (T.st (k + 1)) :=
    T.step k (fun L hL => hm.2.2.2.1 k (by omega) L hL)
  have hop : X.prog.opAt (T.st k).func (T.st k).m.pc = some (.FrameExit W.mf.frame_size) := by
    rw [Prog.opAt, hf, hops, hpc]; exact hfe
  obtain ⟨h1, h2, h3, h4⟩ := mev_frameExit_pins hstep hop
  obtain ⟨rsp, rctx, rsv, rlr⟩ := reg c hc
  have tail : CutWalk.TailAt W c (T.st (k + 0 + 1)) 0#i64 y' :=
    ⟨htr, .inr ⟨hj2, by show (T.st (k + 1)).m.pc = _; rw [h2, hpc], by simp⟩⟩
  refine ⟨by show (T.st (k + 1)).func = _; rw [h1, hf], hs, c, 0#i64, hops, hinv, hc2, .inr (.inl tail),
    ?_, ?_, ?_, .inr (.inr tail)⟩
  · show (T.st (k + 1)).m.regs _ = _
    rw [h4 _ rctx (by rw [hf]; exact rsv) rlr]
    exact hctx
  · show (T.st (k + 1)).m.regs _ = _
    rw [rsp] at hsp ⊢
    rw [h3, hsp, ← BitVec.ofInt_natCast]
    apply sp_shift
    rw [hspv]
    simp
  · exact .inl (by simp)

end BeamcProofs.CertCheck.SegprodLand
