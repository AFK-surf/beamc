import BeamcProofs.CertCheck.SegprodLand
import BeamcProofs.CertCheck.SegprodDispatch
import BeamcProofs.CertCheck.MachSymsEnv
import BeamcProofs.CertCheck.FrameCoh
import BeamcProofs.CertCheck.TailLandOf

/-! # The machine does a silent step's writes (EFF-ENV-FIXED (c), SEGPROD, P4)

At a silent step of the cut walk whose call is a data op, the hop `T.st k → T.st k'` runs the
absorbed prefix (only the pc moves) and the op, so the step's writes are the machine's effect
(`StepEffect`), in every environment coherent with the walk that the activation's constants fix
(`WalkEnv`): the per-op result (`SegprodDispatch.segSound_step_full`) with

* `OpPrem`'s `hop` / `st` from the trajectory (`mev_local`: a step at a data op is a `MachStep`),
  `syms` from `WalkEnv` (`MachSyms.envSyms_of_machSyms`), `logic` from the function's constants;
* `PinInv` from the machine position (`TgtPc`: SP and `ctx` are the entry words moved by the
  producer's offset);
* the arena from coherence and the walk's arena extending the producer's.

`setcc` is the segment check's (`setcc_of_segWF`) and `idx` the step's own (`loadIdx_step`). A frame op's step
(`eff_frame`) moves SP, which no write says: its effect leaves SP and `ctx` out (`StepEffectPin`). -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.HopEff

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodDispatch
open BeamcProofs.Sim (MachEvStep)
open BeamcProofs.Sim.MachEv (Prog AbiTable Abi Arch)

/-- A machine step at a `LoadIdx` has a size of 1, 2, 4 or 8. -/
theorem loadIdx_step {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState} {dst base index size : U8}
    (hop : ops[m.pc]? = some (.LoadIdx dst base index size)) (st : BeamcProofs.Sim.MachStep ops m m') :
    size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8 := by
  cases st <;> simp_all [BeamcProofs.Sim.LoadIdxSize]

/-- **A `MachEv` step at a data op is a local machine step.** -/
theorem mev_local {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {s s' : BeamcProofs.Sim.MachEv.State W}
    {tr : BeamcProofs.Spec.Trace} {op : beamc_core.mach.MachOp} {ops : List beamc_core.mach.MachOp}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (hf : prog.funcs[s.func]? = some ops)
    (hop : prog.opAt s.func s.m.pc = some op) (dat : DataOp op) :
    BeamcProofs.Sim.MachStep ops s.m s'.m := by
  obtain ⟨cov, nE, nX⟩ := dat
  cases h with
  | localOp _ hfun st _ =>
    rw [hf] at hfun
    cases hfun
    exact st
  | rtCall _ hc _ _ =>
    exfalso
    unfold AbiTable.calleeAt at hc
    rw [hop] at hc
    cases op <;> simp_all [Covered]
  | callFunc _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim
  | callInd _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim
  | ret _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim
  | retTop _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim
  | tailFunc _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim
  | tailInd _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim
  | xret _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim
  | xretTop _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim
  | callXret _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim
  | frameNop _ h2 _ =>
    rcases h2 with h2 | h2 <;> rw [hop] at h2 <;> cases h2
    · exact absurd rfl (nE _)
    · exact absurd rfl (nX _)
  | frameEnter _ h2 _ _ _ => rw [hop] at h2; cases h2; exact absurd rfl (nE _)
  | frameExit _ h2 _ _ => rw [hop] at h2; cases h2; exact absurd rfl (nX _)
  | trap _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim
  | jumpTable _ h2 => rw [hop] at h2; cases h2; exact (cov : False).elim

/-- The part of `one_op_data_same`'s proof an op is in: one declaration for all of them passes the audit's
heartbeat limit. -/
private def part : beamc_core.mach.MachOp → Nat
  | .AluRR .. | .LoadIdx .. | .CmpRR .. | .Shift .. | .FloatBin .. | .Bswap .. | .MovRR .. | .FloatCmp .. => 0
  | .AluRI .. | .Store .. | .CmpRI .. | .MulOvf .. | .FloatNeg .. | .RorRI .. | .MovRI .. | .FloatSqrt .. => 1
  | _ => 2

/-- `one_op_data_same` at the ops of one part. -/
local macro "data_same " op:ident dat:ident hp:ident h:ident : tactic => `(tactic| (
  obtain ⟨cov, nE, nX⟩ := $dat
  cases $op:ident
  all_goals first
    | exact (cov : False).elim
    | exact absurd rfl (nE _)
    | exact absurd rfl (nX _)
    | (exfalso; simp [part] at $hp:ident; done)
    | (unfold mach_verify.segprod.one_op at $h:ident
       simp only at $h:ident
       repeat' (first
         | (rw [bind_eq_ok] at $h:ident; obtain ⟨_, _, $h:ident⟩ := $h)
         | (split at $h:ident)
         | (simp only [BeamcProofs.CertCheck.SegprodTrace.uncurry_eq] at $h:ident))
       all_goals first
         | (simp at $h:ident; done)
         | (cases Result.ok_injective $h; rfl))))

set_option maxHeartbeats 3000000 in
private theorem data_same_0 {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp}
    (dat : DataOp op) (hp : part op = 0)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : p' = p := by
  data_same op dat hp h

set_option maxHeartbeats 3000000 in
private theorem data_same_1 {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp}
    (dat : DataOp op) (hp : part op = 1)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : p' = p := by
  data_same op dat hp h

set_option maxHeartbeats 3000000 in
private theorem data_same_2 {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp}
    (dat : DataOp op) (hp : part op = 2)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : p' = p := by
  data_same op dat hp h

/-- **A data op's call leaves the producer as it was**: it pushes no step itself (the walk pushes the
one it returns). -/
theorem one_op_data_same {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp}
    (dat : DataOp op)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : p' = p := by
  have hp : part op = 0 ∨ part op = 1 ∨ part op = 2 := by
    cases op <;> simp [part]
  rcases hp with hp | hp | hp
  · exact data_same_0 dat hp h
  · exact data_same_1 dat hp h
  · exact data_same_2 dat hp h

/-- The walk reads the machine as it is at a call's `Step`: no tail resolver's later step. -/
theorem seen_step {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls} {ci : Usize}
    {σ : BeamcProofs.Sim.MachEv.State World} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {c : SegprodTrace.Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c)
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hr : c.r = .Ok (.Step kind ws)) : CutWalk.seen X W ci σ y = σ :=
  if_neg fun ⟨c', h', ht, _⟩ => by
    rw [hc] at h'
    cases h'
    have := ht.1
    rw [hr] at this
    cases this

/-- After a macro step the walk is at the first step of its next call, so it reads the machine as
it is (`MoveSel`). -/
theorem seen_move {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls} {ci : Usize}
    {σ : BeamcProofs.Sim.MachEv.State World} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (ms : CutWalk.MoveSel W ci y y') {c : SegprodTrace.Call W.mf W.sigs W.atoms}
    (hc : W.C ci y.2.2.1.step.val = some c) : CutWalk.seen X W ci σ y' = σ := by
  obtain ⟨c', e, hc', -, -, h0⟩ := ms c hc
  refine if_neg ?_
  rintro ⟨c2, h2, ht, lt⟩
  rw [hc'] at h2
  cases h2
  have := h0.2 ht
  omega

/-- The step's writes are those its call returned (a call that returns a `Step` and pushes nothing
itself). -/
theorem writes_eq {W : CutWalk.SegCalls} {ci : Usize} {steps : List opt_verify.seg.SymStep} {j : Nat}
    {stp : opt_verify.seg.SymStep} {c : SegprodTrace.Call W.mf W.sigs W.atoms}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
    (hstp : steps[j]? = some stp) (hc : W.C ci j = some c)
    (hr : c.r = .Ok (.Step kind ws)) (e : c.pA = c.pB) : ws = stp.writes := by
  obtain ⟨c1, hc1, o, -⟩ := I.get _ _ hstp
  rw [hc] at hc1
  cases hc1
  cases o with
  | stepped hr1 _ same _ =>
    rw [hr] at hr1
    cases hr1
    exact same.2.1
  | inCall lo hb _ _ =>
    exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    rw [e] at hlt
    omega

/-- **The machine at the call's op** (`OneStep`), with SP and `ctx` the entry words moved by its offset. -/
theorem at_call {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {mabi : Abi} {T : CutChecked.MTrace X mabi} {k k' : Nat}
    {ci : Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {c : SegprodTrace.Call W.mf W.sigs W.atoms}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hc : W.C ci y.2.2.1.step.val = some c) (hr : c.r = .Ok (.Step kind ws))
    (one : SegprodLand.OneStep X mabi W (T.st k) (T.st k') c)
    {pin : CutWalk.EntryPin} (tp : CutWalk.TgtPc X W pin ci (T.st k) y) :
    ∃ (σ : BeamcProofs.Sim.MachEv.State World) (tr : BeamcProofs.Spec.Trace),
      MachEvStep X.arch mabi X.prog X.tbl X.runtime σ tr (T.st k') ∧
      σ.func = X.func ∧ X.prog.funcs[σ.func]? = some W.mf.ops.val ∧
      σ.m = { (T.st k).m with pc := c.pos.val } ∧
      σ.m.regs c.pB.ri.ctx.val = pin.ctx ∧ σ.m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv := by
  obtain ⟨hfx, _, c2, d, hops, -, hc2, pos, hctx, hsp, -, -⟩ := tp
  rw [hc] at hc2
  cases hc2
  have ha : SegprodTrace.Absorb W.mf W.sigs W.atoms W.p0 ((T.st k).m.pc, d) c.entry := by
    rcases pos with ⟨h, -⟩ | h | h
    · exact h
    · exact absurd (h.1.1.symm.trans hr) (by simp)
    · exact absurd (h.1.1.symm.trans hr) (by simp)
  obtain ⟨rfl, tr, h⟩ := one d ha
  exact ⟨_, tr, h, hfx, by rw [hfx]; exact hops, rfl, hctx, hsp⟩

/-- **A `SetCC` step of an accepted segment has a compare condition**: the segment check admits a `SetCC` node at the
codes `0..11` only (`allowedW`), and the producer writes the condition's own code. -/
theorem setcc_of_segWF {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {c : SegprodTrace.Call mf sigs atoms} {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    {cond : beamc_core.mach.Cond} {dst : U8} {T : XA} (hr : c.r = .Ok (.Step kind ws)) (hop : c.op = .SetCC cond dst)
    (pre : c.arA.nodes.val <+: T.nodes.val) (no : c.arA.overflow = false) (sm : T.nodes.val.length ≤ 4294967295)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws)) :
    cond ≠ .MulOvf ∧ cond ≠ .Unord ∧ cond ≠ .Ord := by
  have h := c.eq
  rw [hop, hr] at h
  obtain ⟨f, _, i, v, -, hi, hv, -, -, -, hws, -, -⟩ := one_op_setCC h
  have hn := (BeamcProofs.CertCheck.AddSound.intern_node hv pre no).1
  have hw : (wArena T)[v.val]? = some (.SetCC i f f) := by
    simpa [ofExtracted] using w_node hn (by simp [decodeLeaf])
  have hne : v ≠ ssa_sym.sym.NONE := by
    intro e
    have := ne_none_of_lt (List.getElem?_eq_some_iff.mp hn).1 sm
    exact this (by rw [e]; simp [ssa_sym.sym.NONE, noneIdx, core.num.U32.MAX, U32.rMax])
  have mt := swf.1 0 (by simp [BeamcProofs.Ssa.deref_val, hws]) (by
    simp only [BeamcProofs.Ssa.deref_val, hws, List.getElem_cons_zero]
    exact hne)
  simp only [BeamcProofs.Ssa.deref_val, hws, List.getElem_cons_zero] at mt
  rcases mt with mt | ⟨-, _, _, _, _, hc, -⟩
  · obtain ⟨hw', hal, -, -, -⟩ := mt
    rw [hw] at hw'
    cases hw'
    have le : i.val ≤ 11 := by simpa [EvalStable.allowedW] using hal
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp only [ssa_sym.sym.cond_code] at hi <;>
      (obtain rfl := Result.ok_injective hi) <;> revert le <;> decide
  · rw [hw] at hc
    cases hc

/-- **`eff` at a silent data step** (`HopMach.eff`, EFF-ENV-FIXED (c)): in every environment
coherent with the walk's state that holds the activation's constants, the step's writes are the
effect of the hop on the machine as the walk reads it. Premises of the composition: `one`
(`OneStep`: the hop is the call's one machine step over absorbed ops), `grow`
(the walk's arena extends the producer's), `env` / `logic` (the state runs with its function's
constants, whose logic ops set the flags: x86). -/
theorem eff_data {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {mabi : Abi} {T : CutChecked.MTrace X mabi} {k k' : Nat}
    {ci : Usize} {s : opt_verify.seg.Segment} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    {stp : opt_verify.seg.SymStep} {c : SegprodTrace.Call W.mf W.sigs W.atoms}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp)
    (hc : W.C ci y.2.2.1.step.val = some c)
    (hr : c.r = .Ok (.Step kind ws)) (dat : DataOp c.op)
    (ms : CutWalk.MoveSel W ci y y')
    (fa : BeamcProofs.SsaSym.W.Arena.WF (wArena y.1))
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes))
    (one : SegprodLand.OneStep X mabi W (T.st k) (T.st k') c)
    (grow : BeamcProofs.CertCheck.AddSound.Grows W.arF y.1)
    (env : (T.st k).m.env = X.prog.consts X.func)
    (logic : (X.prog.consts X.func).logicFlags = true)
    (entryCsr : Nat → BitVec 64) (pin : CutWalk.EntryPin)
    (tp : CutWalk.TgtPc X W pin ci (T.st k) y)
    {Zn : BeamcProofs.CertCheck.Region.Zones} (E : WEnv) (ρ : Nat → BitVec 64)
    (φ : _)
    (co : BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState (CutWalk.seen X W ci (T.st k) y).m)
      y.1 y.2.1 E ρ φ)
    (we : BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E) :
    StepEffect (wArena y.1) E (Reads.ofState (CutWalk.seen X W ci (T.st k) y).m)
      (Reads.ofState (CutWalk.seen X W ci (T.st k') y').m) (alloc.vec.Vec.deref stp.writes).val := by
  rw [seen_step hc hr, seen_move ms hc]
  obtain rfl := writes_eq I hstp hc hr (one_op_data_same dat c.eq)
  obtain ⟨σ, tr, hs, hfx, hfun, hm0, hctx, hsp⟩ := at_call hc hr one tp
  have hpc : σ.m.pc = c.pos.val := by simp [hm0]
  have st := mev_local hs hfun (SegprodTrace.call_opAt c hfun hpc) dat
  have envN : σ.m.env = X.prog.consts X.func := by rw [hm0]; exact env
  have reads : Reads.ofState σ.m = Reads.ofState (T.st k).m := by rw [hm0]; rfl
  have gc := (inv_call_grows I hc).trans grow
  have no : c.arA.overflow = false := by
    cases hA : c.arA.overflow
    · rfl
    · exact absurd (gc.2 hA) (by simp [co.noOvf])
  have P : OpPrem W.mf c.pB c.op E W.mf.ops.val σ.m (T.st k').m :=
    { hop := by rw [hpc]; exact c.atOp
      st := fun _ _ => st
      logic := by rw [envN]; exact logic
      syms := MachSyms.envSyms_of_machSyms we.2 envN
      setcc := fun _ _ h => setcc_of_segWF hr h gc.1 no co.small swf
      idx := fun dst base index size h => by
        have hop := c.atOp
        rw [h, ← hpc] at hop
        exact loadIdx_step hop st
      frameSp := fun f h => (h.elim (dat.2.1 f) (dat.2.2 f)).elim
      enter := fun f h => absurd h (dat.2.1 f)
      exit := fun f h => absurd h (dat.2.2 f) }
  have pin' : PinInv c.pB E σ.m c.sp := by
    obtain ⟨⟨-, hspE, hctxE⟩, -⟩ := we
    exact ⟨hctx.trans hctxE.symm, by rw [hspE]; exact hsp⟩
  have out := segSound_step_full c hr dat ⟨fa, co.small, co.pv⟩ gc.1 no swf P pin'
  rw [← reads, BeamcProofs.Ssa.deref_val]
  exact out.2.1

/-- `eff_data` in the form V2's `HopMach` asks: SP and `ctx` left out. -/
theorem eff_pin {A : WArena} {E : WEnv} {R R' : Reads} {ws : List opt_verify.seg.Write}
    (e : StepEffect A E R R' ws) (spR ctxR : Nat) : StepEffectPin A E R R' ws spR ctxR :=
  effPin e spR ctxR

/-! ## Frame ops -/

/-- `one_op`'s `FrameExit` returns `frame_exit_writes`' writes and keeps the producer. -/
theorem one_op_exit_writes {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {frame : U32} {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit frame) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    mach_verify.segprod.frame_exit_writes mf ar sp (UScalar.hcast .I64 frame) = ok (ws, ar') ∧
      p' = p := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h; simp at e
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ws1, ar1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sp1, hsp, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, mach_verify.segprod.Op.Step.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, -, -, -, -⟩ := e
  have hf' := Result.ok_injective hf
  subst hf'
  exact ⟨hl, rfl⟩

/-- **A `FrameExit` step's reads** (x86; of frame 0 too): each saved CSR reloaded from its slot,
every register but SP kept, the memory kept. -/
theorem exitReads_of_step {W : Type} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {s s' : BeamcProofs.Sim.MachEv.State W}
    {tr : BeamcProofs.Spec.Trace} {f : U32}
    (h : MachEvStep Arch.x86 abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.FrameExit f)) {sv : List U32}
    (hsv : prog.saved Arch.x86 s.func = sv.map (·.val)) (room : 8 * sv.length ≤ f.val) :
    FrameCoh.ExitReads sv f.val (s.m.regs Arch.x86.spReg) Arch.x86.spReg
      (Reads.ofState s.m) (Reads.ofState s'.m) := by
  have h0 : (0 : Nat) ∉ sv.map (·.val) := by
    rw [← hsv]
    intro hm
    have hx := (BeamcProofs.Sim.F0.savedCsrs_sublist _ _).subset hm
    simp [Arch.x86] at hx
  obtain ⟨x, hmem, -, -⟩ :=
    FrameCoh.frameExit_set h hop hsv room (r0 := 0) (by simp [Arch.x86]) h0 (0#64)
  refine ⟨room, fun j hj => ?_, fun r hr1 hr2 => ?_, hmem⟩
  · have hjr : sv[j].val ≠ 0 := fun e => h0 (e ▸ List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
    have hx := x.reload j hj
    have e : (Reads.ofState (s'.m.set 0 (0#64))).reg sv[j].val = s'.m.regs sv[j].val :=
      Function.update_of_ne hjr _ _
    rw [e] at hx
    exact hx
  · by_cases hf : f.val = 0
    · exact (SegprodLand.mev_frameExit0 h hop hf).2.2.2 r
    · exact (SegprodLand.mev_frameExit h hop hf).2.2.2.2.2 r hr1 (by rw [hsv]; exact hr2)
        (fun lr slot e => by simp [Arch.x86] at e)

/-- A `MachEv` step at a nonzero `FrameEnter` is the prologue. -/
theorem enterPost_of_step {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {s s' : BeamcProofs.Sim.MachEv.State W}
    {tr : BeamcProofs.Spec.Trace} {f : U32} (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.FrameEnter f)) (hf : f.val ≠ 0) :
    BeamcProofs.Sim.MachEv.FrameEnterPost arch (prog.saved arch s.func) f.val s.m s'.m := by
  cases h with
  | localOp _ hfun st _ =>
    exfalso
    refine BeamcProofs.RouteB.E2.machStep_not_frame st (frame := f) (.inl ?_)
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
  | frameNop _ h2 h0 =>
    rcases h2 with h2 | h2 <;> rw [hop] at h2 <;> cases h2
    exact absurd h0 hf
  | frameEnter _ h2 _ _ post => rw [hop] at h2; cases h2; exact post
  | frameExit _ h2 _ _ => rw [hop] at h2; cases h2
  | trap _ h2 => rw [hop] at h2; cases h2
  | jumpTable _ h2 => rw [hop] at h2; cases h2

/-- **What a frame op's step takes of the target and the function** (x86): the producer's SP is the
machine's and `ctx` is not SP; the program's saved CSRs of `X.func` are the producer's; the frame
holds them (#2077 `frame_nums`, `saved_csrs_small`). -/
structure FrameFacts {World : Type} (X : CutWalk.CutCtx World) (W : CutWalk.SegCalls)
    (c : SegprodTrace.Call W.mf W.sigs W.atoms) (frame : U32) : Prop where
  arch : X.arch = Arch.x86
  spR : c.pB.ri.sp.val = Arch.x86.spReg
  ctxR : c.pB.ri.ctx.val ≠ Arch.x86.spReg
  csrs : ∀ sv, mach_verify.segprod.saved_csrs W.mf = ok sv →
    X.prog.saved X.arch X.func = sv.val.map (·.val) ∧ 8 * sv.val.length ≤ frame.val ∧
      frame.val % 8 = 0 ∧ ∀ r ∈ sv.val, r.val < 65536

/-- **`eff` at a silent frame step** (`HopMach.eff`): as `eff_data`, for a `FrameEnter` or a
`FrameExit` outside a tail resolver's call; SP moves and no write says so (`StepEffectPin`). -/
theorem eff_frame {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {mabi : Abi} {T : CutChecked.MTrace X mabi} {k k' : Nat}
    {ci : Usize} {s : opt_verify.seg.Segment} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    {stp : opt_verify.seg.SymStep} {c : SegprodTrace.Call W.mf W.sigs W.atoms}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (hstp : s.steps.val[y.2.2.1.step.val]? = some stp)
    (hc : W.C ci y.2.2.1.step.val = some c)
    (hr : c.r = .Ok (.Step kind ws))
    {frame : U32} (hop : c.op = .FrameEnter frame ∧ frame.val ≠ 0 ∨ c.op = .FrameExit frame)
    (ff : FrameFacts X W c frame)
    (ms : CutWalk.MoveSel W ci y y')
    (fa : BeamcProofs.SsaSym.W.Arena.WF (wArena y.1))
    (one : SegprodLand.OneStep X mabi W (T.st k) (T.st k') c)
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
  rw [seen_step hc hr, seen_move ms hc]
  obtain ⟨σ, tr, hs, hfx, hfun, hm0, hctx, hsp⟩ := at_call hc hr one tp
  have hpc : σ.m.pc = c.pos.val := by simp [hm0]
  have hopN := SegprodTrace.call_opAt c hfun hpc
  have reads : Reads.ofState σ.m = Reads.ofState (T.st k).m := by rw [hm0]; rfl
  have gc := (inv_call_grows I hc).trans grow
  have no : c.arA.overflow = false := by
    cases hA : c.arA.overflow
    · rfl
    · exact absurd (gc.2 hA) (by simp [co.noOvf])
  have pin' : PinInv c.pB E σ.m c.sp := by
    obtain ⟨⟨-, hspE, hctxE⟩, -⟩ := we
    exact ⟨hctx.trans hctxE.symm, by rw [hspE]; exact hsp⟩
  have cs : CS E ρ y.1 := ⟨fa, co.small, co.pv⟩
  have eq := c.eq
  rw [hr] at eq
  rw [ff.arch] at hs
  rcases hop with ⟨ho, hf0⟩ | ho
  · rw [ho] at eq hopN
    have out := e2_frameEnter eq cs gc.1 no ff.spR (fun sv hsv => by
      obtain ⟨h1, h2, h3, h4⟩ := ff.csrs sv hsv
      have post := enterPost_of_step hs hopN hf0
      rw [hfx, ← ff.arch, h1, ff.arch] at post
      exact ⟨post, h2, h3, h4, ff.ctxR⟩) pin'
    obtain rfl := writes_eq I hstp hc hr out.2.2.2.2
    rw [← reads, BeamcProofs.Ssa.deref_val]
    exact out.2.1
  · rw [ho] at eq hopN
    obtain ⟨hw, same⟩ := one_op_exit_writes eq
    obtain rfl := writes_eq I hstp hc hr same
    obtain ⟨sv, hsv⟩ : ∃ sv, mach_verify.segprod.saved_csrs W.mf = ok sv := by
      have h := hw
      unfold mach_verify.segprod.frame_exit_writes at h
      obtain ⟨sv, hsv, -⟩ := (bind_eq_ok _ _ _).mp h
      exact ⟨sv, hsv⟩
    obtain ⟨h1, h2, -, -⟩ := ff.csrs sv hsv
    have x := exitReads_of_step hs hopN (sv := sv.val) (by rw [hfx, ← ff.arch]; exact h1) h2
    have spw : σ.m.regs Arch.x86.spReg = E.spEntry + c.sp.bv := by rw [← ff.spR]; exact pin'.2
    rw [spw, ← ff.spR] at x
    rw [← reads, BeamcProofs.Ssa.deref_val]
    exact (FrameCoh.exitWrites_effect hw cs gc.1 no _ hsv x).1

end BeamcProofs.CertCheck.HopEff
