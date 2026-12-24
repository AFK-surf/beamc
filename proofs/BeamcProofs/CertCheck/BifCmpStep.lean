import BeamcProofs.CertCheck.SegprodBifCmp
import BeamcProofs.CertCheck.SegprodAbsorbStep
import BeamcProofs.CertCheck.CutInv

/-!
# BIFCMP-STEP-PREM: the producer's and the machine's side of a `B_BIFCMP` step (P4, for FRAME-KEPT)

What the segment composition owes `FrameKeptBridge.kept_bifCmp` (P1) at the walk's `B_BIFCMP` step:

* `bifcmp_call`: the step is the one a `one_op` call on `CallRt BifCmp` returned, with the step's
  own operands and writes, and the arena that call left is a prefix of the producer's final one;
* `at_call`: from the walk position before the absorbed `Label` / `Jmp` prefix (`TgtPc`'s
  register pins and `EnterInv` at its offset `d`), the machine at the call: at the call's op, SP at
  the entry SP plus the call's offset, `ctx` the entry word, `EnterInv` at that offset;
* `bifcmp_step_prem`: the two together, with the producer's SP register the machine's (x86-64, the
  only target `produce` accepts).

Premises left: the prefix is silent (`AbsorbS`, from `AbsorbLJ`, E2-SEGSOUND-PREMISES (7)), the
walk's arena `ar` grows from the producer's final one (`gw`; LV, with `CutFnData.Accepts`), and the
frame size the machine's program gives the function is the compiled function's (`hfs`, a fact of how
the program is built).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BifCmpStep

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SegprodBifCmp
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.Sim (MachEvStep)
open BeamcProofs.Sim.MachEv (Arch Abi Prog AbiTable)

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- **The call behind a `B_BIFCMP` step**: it is `CallRt BifCmp`'s `one_op`, which returned exactly
this barrier and these writes; its arena is a prefix of `arF`. -/
theorem bifcmp_call {c : Call mf sigs atoms} {arF : XA} {j : Nat} {a : SymStep}
    (o : OriginAt c arF j a) (hop : RtOp c.op)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : a.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args roots) :
    ∃ k, c.op = .CallRt .BifCmp k ∧ mach_verify.segprod.one_op c.pB mf sigs atoms c.arB (.CallRt .BifCmp k) c.pos c.sp c.start
        c.onPath c.first c.prev c.sub =
      ok (.Ok (.Step (.Barrier mach_verify.segprod.B_BIFCMP imm args roots) a.writes), c.pA, c.arA,
        c.sp', c.onPath', c.first', c.prev', c.sub') ∧ Grows c.arA arF := by
  cases o with
  | inCall lo hb same pre =>
    exact absurd rfl (((one_op_extB hop c.eq).new _ _ lo hb).same same _ _ _ _ hk)
  | @stepped kind ws hr hj same pre =>
    have hkind : kind = .Barrier mach_verify.segprod.B_BIFCMP imm args roots := by
      have s1 := same.1
      simp only [fresh] at s1
      rw [hk] at s1
      cases kind <;> simp_all [skel]
    subst hkind
    have hw : ws = a.writes := same.2.1
    subst hw
    have heq := c.eq
    rw [hr] at heq
    obtain ⟨k, hk'⟩ := step_bifcmp_op hop heq
    exact ⟨k, hk', by rw [← hk']; exact heq, pre⟩

/-- **The machine at the call**, after the absorbed prefix: only the pc moved, so the pins and
`EnterInv` at the walk position's offset `d` hold at the call's, which is the same. -/
theorem at_call {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {d : I64} {pin : CutWalk.EntryPin}
    (c : Call mf sigs atoms) (st : Nat → BeamcProofs.Sim.MachEv.State W)
    (ev : Nat → BeamcProofs.Spec.Trace) (k n : Nat)
    (step : ∀ j, j < n →
      MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : AbsorbS arch abi prog tbl runtime mf sigs atoms ((st k).m.pc, d) c.entry n)
    (hctx : (st k).m.regs c.pB.ri.ctx.val = pin.ctx)
    (hsp : (st k).m.regs c.pB.ri.sp.val = pin.sp + d.bv)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st k) d.val) :
    (st (k + n)).func = (st k).func ∧
      prog.opAt (st (k + n)).func (st (k + n)).m.pc = some c.op ∧
      (st (k + n)).m.regs c.pB.ri.ctx.val = pin.ctx ∧
      (st (k + n)).m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv ∧
      BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n)) c.sp.val := by
  obtain ⟨-, hd, hst⟩ := absorb_run a st ev k step hfun rfl
  have hd' : d = c.sp := hd
  subst hd'
  refine ⟨by rw [hst], call_opAt c (by rw [hst]; exact hfun) (by rw [hst]; rfl), ?_, ?_, ?_⟩
  · rw [hst]; exact hctx
  · rw [hst]; exact hsp
  · rw [hst]; exact inv

/-- **BIFCMP-STEP-PREM**: at the walk's `B_BIFCMP` step `stp`, whose call `c` the machine runs as a
runtime call (`hop`), the producer's step (`one_op` on `CallRt BifCmp`, its arena a prefix of the
walk's) and the machine at the call (SP and `ctx` pinned at the call's offset, `EnterInv` at the
frame size the program gives the function), the SP register being the machine's. -/
theorem bifcmp_step_prem {World : Type} {W : CutWalk.SegCalls} {ci : Usize}
    {s : opt_verify.seg.Segment}
    (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    {abi : Abi} {prog : Prog} {tbl : AbiTable World} {runtime : BeamcProofs.Spec.Runtime World}
    (hsp0 : W.p0.ri.sp.val = Arch.x86.spReg) {ar : XA} (gw : Grows W.arF ar)
    {step : Nat} {stp : SymStep} (hstp : s.steps.val[step]? = some stp)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args roots)
    {c : Call W.mf W.sigs W.atoms} (hc : W.C ci step = some c) (hop : RtOp c.op)
    {d : I64} {pin : CutWalk.EntryPin}
    (st : Nat → BeamcProofs.Sim.MachEv.State World) (ev : Nat → BeamcProofs.Spec.Trace) (k n : Nat)
    (run : ∀ j, j < n →
      MachEvStep Arch.x86 abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some W.mf.ops.val)
    (hfs : prog.frameSize (st k).func = W.mf.frame_size.val)
    (a : AbsorbS Arch.x86 abi prog tbl runtime W.mf W.sigs W.atoms ((st k).m.pc, d) c.entry n)
    (hctx : (st k).m.regs c.pB.ri.ctx.val = pin.ctx)
    (hsp : (st k).m.regs c.pB.ri.sp.val = pin.sp + d.bv)
    (inv : BeamcProofs.RouteB.E2.EnterInv W.mf.frame_size.val (st k) d.val) :
    (∃ kc, mach_verify.segprod.one_op c.pB W.mf W.sigs W.atoms c.arB (.CallRt .BifCmp kc) c.pos c.sp
        c.start c.onPath c.first c.prev c.sub =
      ok (.Ok (.Step (.Barrier mach_verify.segprod.B_BIFCMP imm args roots) stp.writes), c.pA,
        c.arA, c.sp', c.onPath', c.first', c.prev', c.sub') ∧
      prog.opAt (st (k + n)).func (st (k + n)).m.pc = some (.CallRt .BifCmp kc)) ∧
    Grows c.arA ar ∧ c.pB.ri.sp.val = Arch.x86.spReg ∧
    (st (k + n)).m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv ∧
    (st (k + n)).m.regs c.pB.ri.ctx.val = pin.ctx ∧
    BeamcProofs.RouteB.E2.EnterInv (prog.frameSize (st (k + n)).func) (st (k + n)) c.sp.val := by
  obtain ⟨c', hc', o, -⟩ := I.get _ _ hstp
  rw [hc] at hc'
  cases hc'
  obtain ⟨kc, hopc, h1, g⟩ := bifcmp_call o hop hk
  obtain ⟨hf, hat, h2, h3, h4⟩ := at_call c st ev k n run hfun a hctx hsp inv
  exact ⟨⟨kc, h1, hopc ▸ hat⟩, g.trans gw, by rw [(I.lp _ _ hc).2.ri]; exact hsp0, h3, h2,
    by rw [hf, hfs]; exact h4⟩

end BeamcProofs.CertCheck.BifCmpStep
