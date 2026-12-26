import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.CertCheck.SegprodLinkWalk

/-!
# E2 `SegSound`, the dispatcher (P4)

`segSound_step`: a `one_op` call (layer 2's `Call`, the origin of a step) that returned
`Step kind ws` on an op V2's T1–T5 lemmas cover is the machine step's effect: by cases on the op,
each arm is V2's `e2_X`. Eight covered ops (`Bswap`, `RorRI`, `FloatBin`, `FloatSqrt`, `FloatNeg`,
`IntToFloat`, `FloatToInt`, `DivRem`) are refused only: the producer does return a `Step` for them,
but its writes break `SegWF` (`e2_X_absurd`), so those arms hold vacuously.

The ops not covered here (`Covered` is false) are the steps others own: `GrowStack` / `CallRt`
safepoints (`Gc`, T6), `CallFunc` / `CallRt Send` (barriers), `CallRt BifCmp` and the BIF thunks
(T11). `CallInd` never returns `Step` (`Goto`, absorbed; the barrier's composite step, lead ruling
12-19 20:40), nor do the control ops (`Label`, `Jmp`, `Jcc`, `Ret`, `TailJmp*`, `Trap`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodDispatch

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodTrace (Call)

/-- The ops whose `Step` V2's T1–T5 lemmas cover (the last eight refused only: their `Step` breaks
`SegWF`). -/
def Covered : beamc_core.mach.MachOp → Prop
  | .MovRR .. | .MovRI .. | .Load .. | .Store .. | .Lea .. | .AluRR .. | .AluRI .. | .MulOvf ..
  | .Shift .. | .CmpRR .. | .CmpRI .. | .SetCC .. | .LoadIdx .. | .LeaSym .. | .PrimDesc ..
  | .FloatCmp .. | .FrameEnter .. | .FrameExit .. | .Bswap .. | .RorRI .. | .FloatBin ..
  | .FloatSqrt .. | .FloatNeg .. | .IntToFloat .. | .FloatToInt .. | .DivRem .. => True
  | _ => False

/-- **The machine side of one dispatched step**: the op at `m.pc` and the step `m → m'`, with the
side conditions V2's lemmas take: `logic` and `syms` are facts about the machine's environment
(asked whatever the op; `AluRR` / `AluRI` and `LeaSym` / `PrimDesc` use them), the others each
constrain only their own op. -/
structure OpPrem (mf : BeamcCore.Mach.mach.PhysMachFunction) (p : mach_verify.segprod.Prod)
    (op : beamc_core.mach.MachOp) (E : WEnv) (ops : List beamc_core.mach.MachOp)
    (m m' : BeamcProofs.Sim.MState) : Prop where
  hop : ops[m.pc]? = some op
  /-- Of a local op only: no `MachStep` runs a `FrameEnter` / `FrameExit` (`MachEv` edges,
  `EnterInv.machStep_not_frame`), whose step `enter` / `exit` give. -/
  st : (∀ f, op ≠ .FrameEnter f) → (∀ f, op ≠ .FrameExit f) → BeamcProofs.Sim.MachStep ops m m'
  /-- `AluRR` / `AluRI`: the machine computes logic-op flags. -/
  logic : m.env.logicFlags = true
  /-- `LeaSym` / `PrimDesc`: the environment's symbols are the machine's. -/
  syms : EnvSyms E m
  setcc : ∀ cond dst, op = .SetCC cond dst → cond ≠ .MulOvf ∧ cond ≠ .Unord ∧ cond ≠ .Ord
  idx : ∀ dst base index size, op = .LoadIdx dst base index size →
    size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8
  /-- `FrameEnter` / `FrameExit`: the producer's SP register is the machine's. -/
  frameSp : ∀ frame, (op = .FrameEnter frame ∨ op = .FrameExit frame) →
    p.ri.sp.val = BeamcProofs.Sim.MachEv.Arch.x86.spReg
  enter : ∀ frame, op = .FrameEnter frame → ∀ sv, mach_verify.segprod.saved_csrs mf = ok sv →
    BeamcProofs.Sim.MachEv.FrameEnterPost BeamcProofs.Sim.MachEv.Arch.x86 (sv.val.map (·.val))
      frame.val m m' ∧ 8 * sv.val.length ≤ frame.val ∧ frame.val % 8 = 0 ∧
      (∀ r ∈ sv.val, r.val < 65536) ∧ p.ri.ctx.val ≠ BeamcProofs.Sim.MachEv.Arch.x86.spReg
  exit : ∀ frame, op = .FrameExit frame → ∀ sv, mach_verify.segprod.saved_csrs mf = ok sv →
    BeamcProofs.Sim.MachEv.FrameExitPost BeamcProofs.Sim.MachEv.Arch.x86 (sv.val.map (·.val))
      frame.val m m' ∧ 8 * sv.val.length ≤ frame.val ∧ p.ri.ctx.val ∉ sv.val.map (·.val) ∧
      p.ri.ctx.val ≠ BeamcProofs.Sim.MachEv.Arch.x86.spReg

/-- A full `StepEffect` is a `StepEffectPin` for any pinned registers. -/
theorem effPin {A : WArena} {E : WEnv} {R R' : Reads} {ws : List SegWrite}
    (e : StepEffect A E R R' ws) (spR ctxR : Nat) : StepEffectPin A E R R' ws spR ctxR :=
  ⟨e.regW, fun r _ _ h => e.regK r h, e.flagsW, e.flagsK, e.mem⟩

/-- What a dispatched step delivers: a `Float` step whose writes are the machine step's effect
(SP / `ctx` tracked by `PinInv`), the next op, the producer's invariant after the call, and the
call's producer state unchanged (`p' = p`: a covered op's call changes nothing but the step it
pushes). -/
def StepOut (p p' : mach_verify.segprod.Prod) (sp' : I64) (T : XA) (E : WEnv)
    (m m' : BeamcProofs.Sim.MState) (kind : opt_verify.seg.StepKind)
    (ws : alloc.vec.Vec opt_verify.seg.Write) : Prop :=
  kind = .Float ∧
    StepEffectPin (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val p.ri.sp.val p.ri.ctx.val ∧
    m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p

theorem out_of {p p' : mach_verify.segprod.Prod} {sp sp' : I64} {T : XA} {E : WEnv}
    {m m' : BeamcProofs.Sim.MState} {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp) :
    StepOut p p' sp' T E m m' kind ws :=
  ⟨h.1, effPin h.2.1 _ _, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem out_pin {p p' : mach_verify.segprod.Prod} {sp' : I64} {T : XA} {E : WEnv}
    {m m' : BeamcProofs.Sim.MState} {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : kind = .Float ∧
      StepEffectPin (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val p.ri.sp.val p.ri.ctx.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p) :
    StepOut p p' sp' T E m m' kind ws :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

set_option maxHeartbeats 1000000 in
/-- **`segSound_step`**: a covered op's `Step` is the machine step's effect, in any well-formed
arena `T` extending the call's (`CS`), given the producer's invariant before the call. -/
theorem segSound_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws)) (cov : Covered c.op)
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (cs : CS E ρ T) (pre : c.arA.nodes.val <+: T.nodes.val)
    (no : c.arA.overflow = false)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws))
    {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (P : OpPrem mf c.pB c.op E ops m m') (pin : PinInv c.pB E m c.sp) :
    StepOut c.pB c.pA c.sp' T E m m' kind ws := by
  have h := c.eq
  rw [hr] at h
  generalize c.op = op at h cov P
  obtain ⟨wf, sm, pv⟩ := cs
  cases op with
  | MovRR d s =>
    exact out_of (e2_movRR h wf pre no sm pv P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | MovRI d i =>
    exact out_of (e2_movRI h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | Load d b o =>
    exact out_of (e2_load h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | Store s b o =>
    exact out_of (e2_store h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | Lea d b o =>
    exact out_of (e2_lea h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | AluRR a d s =>
    exact out_of (e2_aluRR h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) P.logic pin)
  | AluRI a d i =>
    exact out_of (e2_aluRI h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) P.logic pin)
  | MulOvf d s =>
    exact out_of (e2_mulOvf h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | Shift o d a =>
    exact out_of (e2_shift h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | CmpRR a b =>
    exact out_of (e2_cmpRR h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | CmpRI a i =>
    exact out_of (e2_cmpRI h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | SetCC cd d =>
    exact out_of (e2_setCC h (P.setcc _ _ rfl) ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | LoadIdx d b i s =>
    exact out_of (e2_loadIdx h (P.idx _ _ _ _ rfl) ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | LeaSym d s =>
    exact out_of (e2_leaSym h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin P.syms)
  | PrimDesc d l =>
    exact out_of (e2_primDesc h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin P.syms)
  | FloatCmp a b =>
    exact out_of (e2_floatCmp h P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | FrameEnter f =>
    exact out_pin (e2_frameEnter h ⟨wf, sm, pv⟩ pre no (P.frameSp f (.inl rfl)) (P.enter f rfl) pin)
  | FrameExit f =>
    exact out_pin (e2_frameExit h ⟨wf, sm, pv⟩ pre no (P.frameSp f (.inr rfl)) (P.exit f rfl) pin)
  | Bswap d w => exact (e2_bswap_absurd h pre no sm swf).elim
  | RorRI d a => exact (e2_rorRI_absurd h pre no sm swf).elim
  | FloatBin o d l r => exact (e2_floatBin_absurd h pre no sm swf).elim
  | FloatNeg d s => exact (e2_floatNeg_absurd h pre no sm swf).elim
  | DivRem r => exact (e2_divRem_absurd h pre no sm swf).elim
  | FloatSqrt d s => exact (e2_floatUn_absurd (.inl ⟨d, s, rfl⟩) h pre no sm swf).elim
  | IntToFloat d s => exact (e2_floatUn_absurd (.inr (.inl ⟨d, s, rfl⟩)) h pre no sm swf).elim
  | FloatToInt d s => exact (e2_floatUn_absurd (.inr (.inr ⟨d, s, rfl⟩)) h pre no sm swf).elim
  | _ => exact (cov : False).elim

/-- The data ops: the covered ops other than `FrameEnter` / `FrameExit`, whose step writes every
register it changes (SP and `ctx` included), so their effect is a full `StepEffect`. -/
def DataOp (op : beamc_core.mach.MachOp) : Prop :=
  Covered op ∧ (∀ f, op ≠ .FrameEnter f) ∧ (∀ f, op ≠ .FrameExit f)

/-- What a dispatched data step delivers: a `Float` step whose writes are the machine step's full
effect (`StepEffect`, every unwritten register kept), the next op, the producer's invariant, and
the call's producer state unchanged (`p' = p`). -/
def StepOutFull (p p' : mach_verify.segprod.Prod) (sp' : I64) (T : XA) (E : WEnv)
    (m m' : BeamcProofs.Sim.MState) (kind : opt_verify.seg.StepKind)
    (ws : alloc.vec.Vec opt_verify.seg.Write) : Prop :=
  kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
    m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p

theorem full_of {p p' : mach_verify.segprod.Prod} {sp sp' : I64} {T : XA} {E : WEnv}
    {m m' : BeamcProofs.Sim.MState} {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : kind = .Float ∧ StepEffect (wArena T) E (Reads.ofState m) (Reads.ofState m') ws.val ∧
      m'.pc = m.pc + 1 ∧ PinInv p' E m' sp' ∧ p' = p ∧ sp' = sp) :
    StepOutFull p p' sp' T E m m' kind ws :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

set_option maxHeartbeats 1000000 in
/-- **`segSound_step_full`**: a data op's `Step` is the machine step's full `StepEffect` (no SP /
`ctx` pinning: a data op writes every register it changes). `StepPrem.eff` for a data step. -/
theorem segSound_step_full {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws)) (dat : DataOp c.op)
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (cs : CS E ρ T) (pre : c.arA.nodes.val <+: T.nodes.val)
    (no : c.arA.overflow = false)
    (swf : BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws))
    {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (P : OpPrem mf c.pB c.op E ops m m') (pin : PinInv c.pB E m c.sp) :
    StepOutFull c.pB c.pA c.sp' T E m m' kind ws := by
  have h := c.eq
  rw [hr] at h
  obtain ⟨cov, nE, nX⟩ := dat
  generalize c.op = op at h cov P nE nX
  obtain ⟨wf, sm, pv⟩ := cs
  cases op with
  | MovRR d s => exact full_of (e2_movRR h wf pre no sm pv P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | MovRI d i => exact full_of (e2_movRI h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | Load d b o => exact full_of (e2_load h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | Store s b o => exact full_of (e2_store h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | Lea d b o => exact full_of (e2_lea h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | AluRR a d s => exact full_of (e2_aluRR h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) P.logic pin)
  | AluRI a d i => exact full_of (e2_aluRI h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) P.logic pin)
  | MulOvf d s => exact full_of (e2_mulOvf h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | Shift o d a => exact full_of (e2_shift h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | CmpRR a b => exact full_of (e2_cmpRR h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | CmpRI a i => exact full_of (e2_cmpRI h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | SetCC cd d => exact full_of (e2_setCC h (P.setcc _ _ rfl) ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | LoadIdx d b i s => exact full_of (e2_loadIdx h (P.idx _ _ _ _ rfl) ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | LeaSym d s => exact full_of (e2_leaSym h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin P.syms)
  | PrimDesc d l => exact full_of (e2_primDesc h ⟨wf, sm, pv⟩ pre no P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin P.syms)
  | FloatCmp a b => exact full_of (e2_floatCmp h P.hop (P.st (fun _ => nofun) (fun _ => nofun)) pin)
  | FrameEnter f => exact absurd rfl (nE f)
  | FrameExit f => exact absurd rfl (nX f)
  | Bswap d w => exact (e2_bswap_absurd h pre no sm swf).elim
  | RorRI d a => exact (e2_rorRI_absurd h pre no sm swf).elim
  | FloatBin o d l r => exact (e2_floatBin_absurd h pre no sm swf).elim
  | FloatNeg d s => exact (e2_floatNeg_absurd h pre no sm swf).elim
  | DivRem r => exact (e2_divRem_absurd h pre no sm swf).elim
  | FloatSqrt d s => exact (e2_floatUn_absurd (.inl ⟨d, s, rfl⟩) h pre no sm swf).elim
  | IntToFloat d s => exact (e2_floatUn_absurd (.inr (.inl ⟨d, s, rfl⟩)) h pre no sm swf).elim
  | FloatToInt d s => exact (e2_floatUn_absurd (.inr (.inr ⟨d, s, rfl⟩)) h pre no sm swf).elim
  | _ => exact (cov : False).elim

open BeamcProofs.CertCheck.SegprodTrace in
/-- A step's call, once the step is in the segment: its arena is a prefix of the final one. -/
theorem inv_call_grows {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {steps : List SymStep} {ar : SegprodSound.XA}
    {C : Nat → Option (Call mf sigs atoms)} (I : Inv mf sigs atoms p0 steps ar C) {j : Nat}
    {c : Call mf sigs atoms} (hc : C j = some c) : Grows c.arA ar := by
  have hj : j < steps.length := by
    by_contra hn
    rw [Inv.out I j (by omega)] at hc
    cases hc
  obtain ⟨c', hc', o, -⟩ := I.get j _ (List.getElem?_eq_getElem hj)
  rw [hc] at hc'
  cases hc'
  cases o with
  | stepped _ _ _ pre => exact pre
  | inCall _ _ _ pre => exact pre

open BeamcProofs.CertCheck.SegprodTrace in
set_option maxHeartbeats 1000000 in
/-- **`segSound`** (E2, P4): every segment the producer returns assigns each step the `one_op`
call that pushed it, with its origin and links (layer 3), every call reading the producer's state
`p0` (register roles from `reg_info target`), its first step reached from its cut's start, the starts
being `produce`'s own (`StartsOf` / `FramedOf`: op 0 at offset 0 for the entry, else the cut label's
position at the framed offset; `SegsSome` / `SegsAt`); and, for any such assignment (`Inv` against `p0`), every step a call on a covered op pushed is that op's machine step's effect, in any
well-formed arena extending the producer's final one. Uncovered ops (`Covered` false) are the
premises their owners discharge. -/
theorem segSound {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {ar arF : SegprodSound.XA} {target : BeamcCore.Opt.Target} {nb : Usize}
    {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut}
    (na : NoArith mf)
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = ok (.Ok out, arF)) :
    ∃ (p0 : mach_verify.segprod.Prod) (starts : Slice Usize) (sps : Slice I64) (fr : I64),
      (∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
        mach_verify.segprod.regs_of ri = ok p0.ri) ∧
      FramedOf mf p0 fr ∧ StartsOf p0.label_pos.val out.cut_labels.val fr starts.val sps.val ∧
      SegsSome mf sigs atoms p0 out.segs.val arF starts sps ∧
      (out.segs.val.length = out.cut_labels.val.length →
        SegsAt mf sigs atoms p0 out.segs.val arF starts sps) ∧
      ∀ (s : opt_verify.seg.Segment) (C : Nat → Option (Call mf sigs atoms)),
      Inv mf sigs atoms p0 s.steps.val arF C →
      ∀ j (c : Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
        {ws : alloc.vec.Vec opt_verify.seg.Write}, C j = some c →
        c.r = .Ok (.Step kind ws) → Covered c.op →
        ∀ {E : WEnv} {ρ : Nat → BitVec 64} {T : SegprodSound.XA}, CS E ρ T → Grows arF T →
        T.overflow = false →
        BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws) →
        ∀ {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState},
        OpPrem mf c.pB c.op E ops m m' → PinInv c.pB E m c.sp →
        StepOut c.pB c.pA c.sp' T E m m' kind ws := by
  obtain ⟨p0, starts, sps, fr, hri, hfr, hst, hs, hat⟩ := (produce_link h).2 na
  refine ⟨p0, starts, sps, fr, hri, hfr, hst, hs, hat, ?_⟩
  intro s C I j c kind ws hc hr cov E ρ T cs g no swf ops m m' P pin
  have gc := (inv_call_grows I hc).trans g
  exact segSound_step c hr cov cs gc.1 (by
      cases hA : c.arA.overflow
      · rfl
      · exact absurd (gc.2 hA) (by simp [no])) swf P pin

open BeamcProofs.CertCheck.SegprodTrace in
set_option maxHeartbeats 1000000 in
/-- **`segSound_full`**: `segSound` for the data ops, with the full `StepEffect` (`StepPrem.eff` of
a data step). -/
theorem segSound_full {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {ar arF : SegprodSound.XA} {target : BeamcCore.Opt.Target} {nb : Usize}
    {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut}
    (na : NoArith mf)
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = ok (.Ok out, arF)) :
    ∃ (p0 : mach_verify.segprod.Prod) (starts : Slice Usize) (sps : Slice I64) (fr : I64),
      (∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
        mach_verify.segprod.regs_of ri = ok p0.ri) ∧
      FramedOf mf p0 fr ∧ StartsOf p0.label_pos.val out.cut_labels.val fr starts.val sps.val ∧
      SegsSome mf sigs atoms p0 out.segs.val arF starts sps ∧
      (out.segs.val.length = out.cut_labels.val.length →
        SegsAt mf sigs atoms p0 out.segs.val arF starts sps) ∧
      ∀ (s : opt_verify.seg.Segment) (C : Nat → Option (Call mf sigs atoms)),
      Inv mf sigs atoms p0 s.steps.val arF C →
      ∀ j (c : Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
        {ws : alloc.vec.Vec opt_verify.seg.Write}, C j = some c →
        c.r = .Ok (.Step kind ws) → DataOp c.op →
        ∀ {E : WEnv} {ρ : Nat → BitVec 64} {T : SegprodSound.XA}, CS E ρ T → Grows arF T →
        T.overflow = false →
        BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref ws) →
        ∀ {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState},
        OpPrem mf c.pB c.op E ops m m' → PinInv c.pB E m c.sp →
        StepOutFull c.pB c.pA c.sp' T E m m' kind ws := by
  obtain ⟨p0, starts, sps, fr, hri, hfr, hst, hs, hat⟩ := (produce_link h).2 na
  refine ⟨p0, starts, sps, fr, hri, hfr, hst, hs, hat, ?_⟩
  intro s C I j c kind ws hc hr dat E ρ T cs g no swf ops m m' P pin
  have gc := (inv_call_grows I hc).trans g
  exact segSound_step_full c hr dat cs gc.1 (by
      cases hA : c.arA.overflow
      · rfl
      · exact absurd (gc.2 hA) (by simp [no])) swf P pin

end BeamcProofs.CertCheck.SegprodDispatch
