import BeamcProofs.CertCheck.CutHopTgt
import BeamcProofs.CertCheck.SegprodLabelPos
import BeamcProofs.CertCheck.SegprodCont
import BeamcProofs.CertCheck.SegprodRi
import BeamcProofs.CertCheck.CovIter
import BeamcProofs.CertCheck.TailFirst
import BeamcProofs.Sim.F0.CertPinned
import BeamcProofs.Sim.F0.Frame
import BeamcProofs.Sim.MachToIsa.Effects

/-!
# `CallLand` for local and frame ops, machine side (SEGPROD, P4)

`CallLand` (`CutHopTgt`) is needed at silent walk steps only (`Hop.tgt`), whose kinds are `Float`,
`Stutter` and `Join`: every call op (`CallFunc`, `CallRt`, `CallInd`, `GrowStack`) pushes a
`Barrier`, an `End` or a `Gc`, all walk events. So the call `c` of a silent step is a local op
(the `localOp` edge) or a frame op (`frameNop` / `frameEnter` / `frameExit`):

* `machStep_pc_succ`: a local step at an op other than `Jmp` / `Jcc` moves the pc to the next op;
* `mev_adv`: a `MachEv` step at an op that falls through (`AdvOp`: no jump, call, return, tail
  jump or trap) emits nothing, stays in the function and moves the pc to the next op.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.SegprodLand

open BeamcCore.CertCheck beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- **A local step off the jumps moves the pc to the next op.** -/
theorem machStep_pc_succ {ops : List beamc_core.mach.MachOp} {m m' : MState}
    (h : MachStep ops m m') (nj : ∀ l, ops[m.pc]? ≠ some (.Jmp l))
    (nc : ∀ c l, ops[m.pc]? ≠ some (.Jcc c l)) : m'.pc = m.pc + 1 := by
  cases h with
  | jmp hop _ => exact absurd hop (nj _)
  | jccTaken hop _ _ => exact absurd hop (nc _ _)
  | jccNot hop _ => exact absurd hop (nc _ _)
  | _ =>
    simp only [MState.adv, MState.alu_pc, MState.shift_pc, MState.floatNeg_pc, MState.fcmp,
      MState.setFlags, MState.set, MState.mulOvf, MState.load64, MState.store64, MState.divRem]

/-- The ops that fall through to the next op: no jump, call, return, tail jump or trap. -/
def AdvOp : beamc_core.mach.MachOp → Bool
  | .Jmp _ | .Jcc _ _ | .CallFunc _ _ | .CallRt _ _ | .TailJmpFunc _ | .GrowStack _ | .Ret | .Trap
  | .CallInd _ _ | .TailJmpInd _ => false
  | _ => true

/-- **A `MachEv` step at a falling-through op** emits nothing, keeps the function and the call
stack, and moves the pc to the next op. -/
theorem mev_adv {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace} {op : beamc_core.mach.MachOp}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (hop : prog.opAt s.func s.m.pc = some op)
    (ha : AdvOp op = true) :
    tr = [] ∧ s'.func = s.func ∧ s'.frames = s.frames ∧ s'.m.pc = s.m.pc + 1 := by
  cases h with
  | localOp _ hf st _ =>
    refine ⟨rfl, rfl, rfl, machStep_pc_succ st (fun l e => ?_) (fun c l e => ?_)⟩
    · have h3 : prog.opAt s.func s.m.pc = some (.Jmp l) := by
        simp only [Prog.opAt, hf]; exact e
      rw [hop] at h3; cases h3; simp [AdvOp] at ha
    · have h3 : prog.opAt s.func s.m.pc = some (.Jcc c l) := by
        simp only [Prog.opAt, hf]; exact e
      rw [hop] at h3; cases h3; simp [AdvOp] at ha
  | rtCall _ hc _ _ =>
    unfold AbiTable.calleeAt at hc
    rw [hop] at hc
    cases op <;> simp_all [AdvOp]
  | callFunc _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | callInd _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | ret _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | retTop _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | tailFunc _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | tailInd _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | xret _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | xretTop _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | callXret _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | frameNop _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | frameEnter _ _ _ _ post =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := post
    exact ⟨rfl, rfl, rfl, hpc⟩
  | frameExit _ _ _ post =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := post
    exact ⟨rfl, rfl, rfl, hpc⟩
  | trap _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | jumpTable _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha

/-- **A step at a falling-through or frame op keeps the outcome** (E2-SEGSOUND-PREMISES (5)'s
`run`): only a return, a tail jump, a trap or a call edge changes it, and none of them is such an
op. -/
theorem mev_outcome {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace} {op : beamc_core.mach.MachOp}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (hop : prog.opAt s.func s.m.pc = some op)
    (ha : (∀ f, op ≠ .FrameEnter f) → (∀ f, op ≠ .FrameExit f) → AdvOp op = true) :
    s'.outcome = s.outcome := by
  cases h with
  | localOp => rfl
  | rtCall _ hc _ _ =>
    exfalso
    unfold AbiTable.calleeAt at hc
    rw [hop] at hc
    cases op <;> simp_all [AdvOp]
  | callFunc _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | callInd _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | ret _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | retTop _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | tailFunc _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | tailInd _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | xret _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | xretTop _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | callXret _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | frameNop => rfl
  | frameEnter => rfl
  | frameExit => rfl
  | trap _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | jumpTable _ h2 => exfalso; rw [hop] at h2; cases h2; simp [AdvOp] at ha

/-- **A stepped call at a falling-through op lands at its exit**: from the machine at call `c`'s op,
one `MachEv` step emits nothing, keeps the function and moves the pc to where `c` leaves the walk
(`c.exit`, the next op). -/
theorem land_step {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : SegprodTrace.Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hf : prog.funcs[s.func]? = some mf.ops.val) (hpc : s.m.pc = c.pos.val) (ha : AdvOp c.op = true) :
    c.exit = some (c.pos.val + 1, c.sp') ∧ tr = [] ∧ s'.func = s.func ∧ s'.frames = s.frames ∧
      s'.m.pc = c.pos.val + 1 := by
  have hop := SegprodTrace.call_opAt c hf hpc
  obtain ⟨h1, h2, h3, h4⟩ := mev_adv h hop ha
  refine ⟨?_, h1, h2, h3, by rw [h4, hpc]⟩
  unfold SegprodTrace.Call.exit
  rw [hr]

/-- **A macro step through a stepped call, machine side**: along a trajectory, from a state whose op
reaches call `c`'s over absorbed ops at offset `d`, the machine runs the absorbed prefix silently,
then `c`'s falling-through op, and lands at `c`'s exit (`c.pos + 1`) in the same function, after
`n + 1` silent steps; the offset was `c.sp` (`d = c.sp`). -/
theorem macro_land {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {d : I64}
    (c : SegprodTrace.Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws)) (ha : AdvOp c.op = true)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (step : ∀ j, MachEvStep arch abi prog tbl runtime (st j) (ev j) (st (j + 1)))
    (k : Nat) (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    {n : Nat} (a : SegprodTrace.AbsorbS arch abi prog tbl runtime mf sigs atoms ((st k).m.pc, d) c.entry n) :
    ∃ n, (∀ j < n + 1, ev (k + j) = []) ∧ d = c.sp ∧
      (st (k + n + 1)).func = (st k).func ∧ (st (k + n + 1)).m.pc = c.pos.val + 1 := by
  obtain ⟨hn, hd, hst⟩ := SegprodTrace.absorb_run a st ev k (fun j _ => step (k + j)) hfun rfl
  have hfunN : prog.funcs[(st (k + n)).func]? = some mf.ops.val := by rw [hst]; exact hfun
  have hpcN : (st (k + n)).m.pc = c.pos.val := by rw [hst]; rfl
  obtain ⟨-, h1, h2, -, h4⟩ := land_step c hr (step (k + n)) hfunN hpcN ha
  refine ⟨n, fun j hj => ?_, hd, by rw [h2, hst], h4⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
  · exact hn j hj
  · exact h1

/-- **A `MachEv` step at a falling-through op other than a nonzero frame op keeps every pinned
register** (`P`), given cert check 62 on the function (`CertPinned.machStep_keeps`: no op writes the
configuration or names a pinned register as its destination). -/
theorem mev_keeps {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    {op : beamc_core.mach.MachOp} {ops : List beamc_core.mach.MachOp} {P : List Nat}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (hf : prog.funcs[s.func]? = some ops)
    (hop : prog.opAt s.func s.m.pc = some op) (ha : AdvOp op = true)
    (nE : ∀ f, op = .FrameEnter f → f.val = 0) (nX : ∀ f, op = .FrameExit f → f.val = 0)
    (ok : ∀ (k : Nat) op, ops[k]? = some op →
      BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
      ∀ d, BeamcProofs.Sim.F0.CertCheck.localDst op = some d → d ∉ P) :
    ∀ r ∈ P, s'.m.regs r = s.m.regs r := by
  cases h with
  | localOp _ hf' st _ =>
    rw [hf] at hf'
    cases hf'
    exact BeamcProofs.Sim.F0.CertCheck.machStep_keeps ok st
  | rtCall _ hc _ _ =>
    unfold AbiTable.calleeAt at hc
    rw [hop] at hc
    cases op <;> simp_all [AdvOp]
  | callFunc _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | callInd _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | ret _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | retTop _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | tailFunc _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | tailInd _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | xret _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | xretTop _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | callXret _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | frameNop _ _ _ => intro r _; rfl
  | frameEnter _ h2 hne _ _ =>
    rw [hop] at h2; cases h2; exact absurd (nE _ rfl) hne
  | frameExit _ h2 hne _ =>
    rw [hop] at h2; cases h2; exact absurd (nX _ rfl) hne
  | trap _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha
  | jumpTable _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha

/-- **A macro step through a stepped non-frame call keeps the pinned registers**: `macro_land`
with the registers of `P` unchanged (the absorbed prefix only moves the pc, the call's op is a
local step or `FrameEnter 0` / `FrameExit 0`, `mev_keeps`). -/
theorem macro_land_keeps {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {d : I64} {P : List Nat}
    (c : SegprodTrace.Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws)) (ha : AdvOp c.op = true)
    (nE : ∀ f, c.op = .FrameEnter f → f.val = 0) (nX : ∀ f, c.op = .FrameExit f → f.val = 0)
    (ok : ∀ (k : Nat) op, mf.ops.val[k]? = some op →
      BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
      ∀ d, BeamcProofs.Sim.F0.CertCheck.localDst op = some d → d ∉ P)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (step : ∀ j, MachEvStep arch abi prog tbl runtime (st j) (ev j) (st (j + 1)))
    (k : Nat) (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    {n : Nat} (a : SegprodTrace.AbsorbS arch abi prog tbl runtime mf sigs atoms ((st k).m.pc, d) c.entry n) :
    ∃ n, (∀ j < n + 1, ev (k + j) = []) ∧ d = c.sp ∧
      (st (k + n + 1)).func = (st k).func ∧ (st (k + n + 1)).m.pc = c.pos.val + 1 ∧
      ∀ r ∈ P, (st (k + n + 1)).m.regs r = (st k).m.regs r := by
  obtain ⟨hn, hd, hst⟩ := SegprodTrace.absorb_run a st ev k (fun j _ => step (k + j)) hfun rfl
  have hfunN : prog.funcs[(st (k + n)).func]? = some mf.ops.val := by rw [hst]; exact hfun
  have hpcN : (st (k + n)).m.pc = c.pos.val := by rw [hst]; rfl
  obtain ⟨-, h1, h2, -, h4⟩ := land_step c hr (step (k + n)) hfunN hpcN ha
  have hk := mev_keeps (step (k + n)) hfunN (SegprodTrace.call_opAt c hfunN hpcN) ha nE nX ok
  refine ⟨n, fun j hj => ?_, hd, by rw [h2, hst], h4, fun r hr' => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
    · exact hn j hj
    · exact h1
  · rw [hk r hr', hst]

/-- **The pinned SP moved by a frame op** (`FrameEnter` / `FrameExit`): the machine moves SP by the
frame, the producer its offset by the same amount, so `SP = pin + offset` is kept. -/
theorem sp_shift (P : BitVec 64) (y z : I64) (f : Int)
    (hz : z.val = y.val + f) :
    P + y.bv + BitVec.ofInt 64 f = P + z.bv := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toInt_eq
  have hy : y.val = y.bv.toInt := rfl
  have hz' : z.val = z.bv.toInt := rfl
  rw [BitVec.toInt_add, BitVec.toInt_ofInt, ← hz', ← hy, hz]
  have b := z.hmin
  have b' := z.hmax
  rw [Int.add_bmod_bmod]
  rw [← hz]
  exact Int.bmod_eq_of_le (by simp at b b' ⊢; omega) (by simp at b b' ⊢; omega)

/-- **A `MachEv` step at `FrameEnter f` (`f ≠ 0`)**: no event, same function and call stack, the
pc to the next op, SP down by `f`, every other register kept. -/
theorem mev_frameEnter {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    {f : U32} (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.FrameEnter f)) (hf : f.val ≠ 0) :
    tr = [] ∧ s'.func = s.func ∧ s'.frames = s.frames ∧ s'.m.pc = s.m.pc + 1 ∧
      s'.m.regs arch.spReg = s.m.regs arch.spReg - BitVec.ofNat 64 f.val ∧
      ∀ r, r ≠ arch.spReg → s'.m.regs r = s.m.regs r := by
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
  | frameEnter _ h2 _ _ post =>
    rw [hop] at h2; cases h2
    obtain ⟨hsp, hr, -, -, -, hpc, -⟩ := post
    exact ⟨rfl, rfl, rfl, hpc, hsp, hr⟩
  | frameExit _ h2 _ _ => rw [hop] at h2; cases h2
  | trap _ h2 => rw [hop] at h2; cases h2
  | jumpTable _ h2 => rw [hop] at h2; cases h2

/-- **A `MachEv` step at `FrameExit f` (`f ≠ 0`)**: no event, same function and call stack, the pc
to the next op, SP up by `f`, every register other than SP, the saved CSRs and the link register
kept. -/
theorem mev_frameExit {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    {f : U32} (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.FrameExit f)) (hf : f.val ≠ 0) :
    tr = [] ∧ s'.func = s.func ∧ s'.frames = s.frames ∧ s'.m.pc = s.m.pc + 1 ∧
      s'.m.regs arch.spReg = s.m.regs arch.spReg + BitVec.ofNat 64 f.val ∧
      ∀ r, r ≠ arch.spReg → r ∉ prog.saved arch s.func →
        (∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr) → s'.m.regs r = s.m.regs r := by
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
  | frameNop _ h2 h0 =>
    rcases h2 with h2 | h2 <;> rw [hop] at h2 <;> cases h2
    exact absurd h0 hf
  | frameEnter _ h2 _ _ _ => rw [hop] at h2; cases h2
  | frameExit _ h2 _ post =>
    rw [hop] at h2; cases h2
    obtain ⟨hsp, -, -, hr, -, hpc, -⟩ := post
    exact ⟨rfl, rfl, rfl, hpc, hsp, hr⟩
  | trap _ h2 => rw [hop] at h2; cases h2
  | jumpTable _ h2 => rw [hop] at h2; cases h2

/-- `sp_shift` for SP going down by `n`. -/
theorem sp_shift_sub (P : BitVec 64) (y z : I64) (n : Nat) (hz : z.val = y.val - n) :
    P + y.bv - BitVec.ofNat 64 n = P + z.bv := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_ofNat_eq_ofInt_neg]
  exact sp_shift P y z _ (by rw [hz]; omega)

/-- **A `FrameEnter` call lands at its exit with the pins moved**: one `MachEv` step at call `c`'s
`FrameEnter f` (the producer's: `f` the frame size, offset `0` to `-f`) emits nothing, keeps the
function, moves the pc to the next op and SP from `P + c.sp` to `P + c.sp'`, and keeps `ctx`. -/
theorem land_frameEnter {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : SegprodTrace.Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    {f : U32} (hc : c.op = .FrameEnter f)
    {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hf : prog.funcs[s.func]? = some mf.ops.val) (hpc : s.m.pc = c.pos.val)
    (hsp : c.pB.ri.sp.val = arch.spReg) (hctx : c.pB.ri.ctx.val ≠ arch.spReg) {P : BitVec 64}
    (hpin : s.m.regs c.pB.ri.sp.val = P + c.sp.bv) :
    tr = [] ∧ s'.func = s.func ∧ s'.m.pc = c.pos.val + 1 ∧
      s'.m.regs c.pB.ri.sp.val = P + c.sp'.bv ∧
      s'.m.regs c.pB.ri.ctx.val = s.m.regs c.pB.ri.ctx.val := by
  have e := c.eq
  rw [hr, hc] at e
  obtain ⟨hfr, hne, hsp0, hsp'⟩ := BeamcProofs.RouteB.E2.one_op_frameEnter_paired e
  have hop : prog.opAt s.func s.m.pc = some (.FrameEnter f) := by
    rw [← hc]; exact SegprodTrace.call_opAt c hf hpc
  have hf0 : f.val ≠ 0 := fun h0 => hne (UScalar.eq_of_val_eq (by simpa using h0))
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := mev_frameEnter h hop hf0
  refine ⟨h1, h2, by rw [h4, hpc], ?_, h6 _ hctx⟩
  rw [hsp] at hpin ⊢
  rw [h5, hpin]
  apply sp_shift_sub
  have h0 : c.sp.val = 0 := by rw [hsp0]; rfl
  have hfv : f.val = mf.frame_size.val := by rw [hfr]
  rw [hsp', h0, hfv]
  omega

/-- **A `FrameExit` call lands at its exit with the pins moved**: one `MachEv` step at call `c`'s
`FrameExit f` (`f ≠ 0`; the producer's: `f` the frame size, offset `-f` to `0`) emits nothing, keeps the
function, moves the pc to the next op and SP from `P + c.sp` to `P + c.sp'`, and keeps `ctx` (not SP,
not a saved CSR, not the link register). -/
theorem land_frameExit {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : SegprodTrace.Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    {f : U32} (hc : c.op = .FrameExit f) (hf0 : f.val ≠ 0)
    {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hf : prog.funcs[s.func]? = some mf.ops.val) (hpc : s.m.pc = c.pos.val)
    (hsp : c.pB.ri.sp.val = arch.spReg) (hctx : c.pB.ri.ctx.val ≠ arch.spReg)
    (hsv : c.pB.ri.ctx.val ∉ prog.saved arch s.func)
    (hlr : ∀ lr slot, arch.lr = some (lr, slot) → c.pB.ri.ctx.val ≠ lr) {P : BitVec 64}
    (hpin : s.m.regs c.pB.ri.sp.val = P + c.sp.bv) :
    tr = [] ∧ s'.func = s.func ∧ s'.m.pc = c.pos.val + 1 ∧
      s'.m.regs c.pB.ri.sp.val = P + c.sp'.bv ∧
      s'.m.regs c.pB.ri.ctx.val = s.m.regs c.pB.ri.ctx.val := by
  have e := c.eq
  rw [hr, hc] at e
  obtain ⟨hfr, -, -, -, -⟩ := BeamcProofs.RouteB.E2.one_op_frameExit_paired e
  obtain ⟨-, hadd⟩ := (SegprodTrace.call_offset c hr).2.1 f hc
  have hop : prog.opAt s.func s.m.pc = some (.FrameExit f) := by
    rw [← hc]; exact SegprodTrace.call_opAt c hf hpc
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := mev_frameExit h hop hf0
  refine ⟨h1, h2, by rw [h4, hpc], ?_, h6 _ hctx hsv hlr⟩
  rw [hsp] at hpin ⊢
  rw [h5, hpin, ← BitVec.ofInt_natCast]
  apply sp_shift
  have hfv : f.val = mf.frame_size.val := by rw [hfr]
  rw [← hadd, hfv]

/-- **A `FrameExit 0` call lands at its exit**: the machine takes `frameNop` (every register kept, pc
to the next op), the producer keeps the offset (`c.sp' = c.sp`, the frame size being `0`). -/
theorem land_frameExit0 {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : SegprodTrace.Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    {f : U32} (hc : c.op = .FrameExit f) (hf0 : f.val = 0)
    {s s' : MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hf : prog.funcs[s.func]? = some mf.ops.val) (hpc : s.m.pc = c.pos.val) :
    tr = [] ∧ s'.func = s.func ∧ s'.m.pc = c.pos.val + 1 ∧ c.sp'.bv = c.sp.bv ∧
      ∀ r, s'.m.regs r = s.m.regs r := by
  have e := c.eq
  rw [hr, hc] at e
  obtain ⟨hfr, -, -, -, -⟩ := BeamcProofs.RouteB.E2.one_op_frameExit_paired e
  obtain ⟨-, hadd⟩ := (SegprodTrace.call_offset c hr).2.1 f hc
  have hop : prog.opAt s.func s.m.pc = some (.FrameExit f) := by
    rw [← hc]; exact SegprodTrace.call_opAt c hf hpc
  have hfs : (mf.frame_size.val : Int) = 0 := by rw [← hfr]; exact_mod_cast hf0
  have hbv : c.sp'.bv = c.sp.bv := by
    apply BitVec.eq_of_toInt_eq
    have h1 : c.sp'.val = c.sp'.bv.toInt := rfl
    have h2 : c.sp.val = c.sp.bv.toInt := rfl
    rw [← h1, ← h2, ← hadd, hfs]; omega
  cases h with
  | localOp _ hfun st _ =>
    exfalso
    refine BeamcProofs.RouteB.E2.machStep_not_frame st (frame := f) (.inr ?_)
    rw [Prog.opAt, hfun] at hop
    exact hop
  | rtCall _ hc' _ _ =>
    unfold AbiTable.calleeAt at hc'; rw [hop] at hc'; simp at hc'
  | callFunc _ h2 => rw [hop] at h2; cases h2
  | callInd _ h2 => rw [hop] at h2; cases h2
  | ret _ h2 => rw [hop] at h2; cases h2
  | retTop _ h2 => rw [hop] at h2; cases h2
  | tailFunc _ h2 => rw [hop] at h2; cases h2
  | tailInd _ h2 => rw [hop] at h2; cases h2
  | xret _ h2 => rw [hop] at h2; cases h2
  | xretTop _ h2 => rw [hop] at h2; cases h2
  | callXret _ h2 => rw [hop] at h2; cases h2
  | frameNop _ _ _ => exact ⟨rfl, rfl, by rw [← hpc]; rfl, hbv, fun _ => rfl⟩
  | frameEnter _ h2 _ _ _ => rw [hop] at h2; cases h2
  | frameExit _ h2 hne _ => rw [hop] at h2; cases h2; exact absurd hf0 hne
  | trap _ h2 => rw [hop] at h2; cases h2
  | jumpTable _ h2 => rw [hop] at h2; cases h2

/-- **Where a macro step ends**: if `k + n + 1` is a boundary and none lies in `(k, k + n]`, the
macro step from `k` ends at `k + n + 1` (`macro` stops at the first boundary after `k`). -/
theorem macro_end {W : Type} {X : CutWalk.CutCtx W} {mabi : MachEv.Abi} {T : CutChecked.MTrace X mabi}
    {B : Nat → Prop} {k k' n : Nat} {evs}
    (hm : T.macro B k evs k') (hB : B (k + n + 1)) (hnB : ∀ j, k < j → j ≤ k + n → ¬ B j) :
    k' = k + n + 1 := by
  obtain ⟨hlt, hBk', hbetween, -, -⟩ := hm
  rcases Nat.lt_trichotomy k' (k + n + 1) with h | h | h
  · exact absurd hBk' (hnB k' hlt (by omega))
  · exact h
  · exact absurd hB (hbetween _ (by omega) h)

/-- **A macro step through a stepped local call, machine side, with the walk position**: from a
state at offset `d` whose op reaches call `c`'s over absorbed ops, pinned as `TgtPc` says (`ctx`, SP
at `pin.sp + d`), with both directions of `entered`, the trajectory runs the absorbed prefix and
`c`'s local op (no frame op) silently and lands at `c`'s exit `c.pos + 1` in the same function, with
the pins at `c`'s new offset for the next call's register roles (`hri`: the producer's roles are
one) and `EnterInv` / `Unent` there. -/
theorem land_local {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {d : I64} {P : List Nat}
    {pin : CutWalk.EntryPin} {saved : List Nat}
    (c c' : SegprodTrace.Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws)) (ha : AdvOp c.op = true)
    (nE : ∀ f, c.op ≠ .FrameEnter f) (nX : ∀ f, c.op ≠ .FrameExit f)
    (ok : ∀ (k : Nat) op, mf.ops.val[k]? = some op →
      BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
      ∀ d, BeamcProofs.Sim.F0.CertCheck.localDst op = some d → d ∉ P)
    (hri : c'.pB.ri = c.pB.ri) (hP : c.pB.ri.ctx.val ∈ P ∧ c.pB.ri.sp.val ∈ P)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (k n : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : SegprodTrace.AbsorbS arch abi prog tbl runtime mf sigs atoms ((st k).m.pc, d) c.entry n)
    (hctx : (st k).m.regs c.pB.ri.ctx.val = pin.ctx) (hsp : (st k).m.regs c.pB.ri.sp.val = pin.sp + d.bv)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st k) d.val)
    (un : BeamcProofs.RouteB.E2.Unent saved (st k) d.val)
    (cont : (st (k + n + 1)).outcome = .running ∧
      ((st (k + n + 1)).m.pc = 0 → c.sp'.val = 0)) :
    (∀ j < n + 1, ev (k + j) = []) ∧ (st (k + n + 1)).func = (st k).func ∧
      (st (k + n + 1)).m.pc = c.pos.val + 1 ∧
      (st (k + n + 1)).m.regs c'.pB.ri.ctx.val = pin.ctx ∧
      (st (k + n + 1)).m.regs c'.pB.ri.sp.val = pin.sp + c.sp'.bv ∧
      BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n + 1)) c.sp'.val ∧
      BeamcProofs.RouteB.E2.Unent saved (st (k + n + 1)) c.sp'.val := by
  have nE' : ∀ f, c.op = .FrameEnter f → f.val = 0 := fun f h => absurd h (nE f)
  have nX' : ∀ f, c.op = .FrameExit f → f.val = 0 := fun f h => absurd h (nX f)
  have nRet : c.op ≠ .Ret := fun h => by rw [h] at ha; simp [AdvOp] at ha
  have nT : ∀ r, c.op ≠ .TailJmpInd r := fun r h => by rw [h] at ha; simp [AdvOp] at ha
  obtain ⟨hn, hd, hst⟩ := SegprodTrace.absorb_run a st ev k (fun j hj => step j (by omega)) hfun rfl
  have hd' : d = c.sp := hd
  have hfunN : prog.funcs[(st (k + n)).func]? = some mf.ops.val := by rw [hst]; exact hfun
  have hpcN : (st (k + n)).m.pc = c.pos.val := by rw [hst]; rfl
  have hop := SegprodTrace.call_opAt c hfunN hpcN
  obtain ⟨-, h1, h2, -, h4⟩ := land_step c hr (step n le_rfl) hfunN hpcN ha
  have hk := mev_keeps (step n le_rfl) hfunN hop ha nE' nX' ok
  have inv' : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n)) c.sp.val := by
    rw [hst]; exact hd' ▸ inv
  have un' : BeamcProofs.RouteB.E2.Unent saved (st (k + n)) c.sp.val := by
    rw [hst]; exact hd' ▸ un
  have hsp' : c.sp' = c.sp := (SegprodTrace.call_offset c hr).2.2 nE nX
  refine ⟨fun j hj => ?_, by rw [h2, hst], h4, ?_, ?_,
    SegprodTrace.call_enterInv_step c hr (step n le_rfl) hop inv' cont,
    SegprodTrace.call_unent_step c hr (step n le_rfl) hop un' (fun f e => nX f e) nRet nT⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
    · exact hn j hj
    · exact h1
  · rw [hri, hk _ hP.1, hst]; exact hctx
  · rw [hri, hk _ hP.2, hst, hsp', ← hd']; exact hsp

/-- **`land_local` for a `FrameEnter` call** (the producer's: offset `0` to `-frame`): the trajectory
runs the absorbed prefix and the `FrameEnter`, landing at `c.pos + 1` with `ctx` kept and SP at
`pin.sp + c.sp'`, `EnterInv` / `Unent` at the new offset. -/
theorem land_frameEnterT {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {d : I64}
    {pin : CutWalk.EntryPin} {saved : List Nat}
    (c c' : SegprodTrace.Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    {f : U32} (hc : c.op = .FrameEnter f)
    (hri : c'.pB.ri = c.pB.ri) (hspR : c.pB.ri.sp.val = arch.spReg) (hctxR : c.pB.ri.ctx.val ≠ arch.spReg)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (k n : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : SegprodTrace.AbsorbS arch abi prog tbl runtime mf sigs atoms ((st k).m.pc, d) c.entry n)
    (hctx : (st k).m.regs c.pB.ri.ctx.val = pin.ctx) (hsp : (st k).m.regs c.pB.ri.sp.val = pin.sp + d.bv)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st k) d.val)
    (un : BeamcProofs.RouteB.E2.Unent saved (st k) d.val)
    (cont : (st (k + n + 1)).outcome = .running ∧
      ((st (k + n + 1)).m.pc = 0 → c.sp'.val = 0)) :
    (∀ j < n + 1, ev (k + j) = []) ∧ (st (k + n + 1)).func = (st k).func ∧
      (st (k + n + 1)).m.pc = c.pos.val + 1 ∧
      (st (k + n + 1)).m.regs c'.pB.ri.ctx.val = pin.ctx ∧
      (st (k + n + 1)).m.regs c'.pB.ri.sp.val = pin.sp + c.sp'.bv ∧
      BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n + 1)) c.sp'.val ∧
      BeamcProofs.RouteB.E2.Unent saved (st (k + n + 1)) c.sp'.val := by
  obtain ⟨hn, hd, hst⟩ := SegprodTrace.absorb_run a st ev k (fun j hj => step j (by omega)) hfun rfl
  have hd' : d = c.sp := hd
  have hfunN : prog.funcs[(st (k + n)).func]? = some mf.ops.val := by rw [hst]; exact hfun
  have hpcN : (st (k + n)).m.pc = c.pos.val := by rw [hst]; rfl
  have hop := SegprodTrace.call_opAt c hfunN hpcN
  have hpinN : (st (k + n)).m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv := by
    rw [hst, ← hd']; exact hsp
  obtain ⟨h1, h2, h4, h5, h6⟩ :=
    land_frameEnter c hr hc (step n le_rfl) hfunN hpcN hspR hctxR hpinN
  have inv' : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n)) c.sp.val := by
    rw [hst]; exact hd' ▸ inv
  have un' : BeamcProofs.RouteB.E2.Unent saved (st (k + n)) c.sp.val := by
    rw [hst]; exact hd' ▸ un
  have nX : ∀ g, c.op ≠ .FrameExit g := fun g h => by rw [hc] at h; cases h
  have nRet : c.op ≠ .Ret := fun h => by rw [hc] at h; cases h
  have nT : ∀ r, c.op ≠ .TailJmpInd r := fun r h => by rw [hc] at h; cases h
  refine ⟨fun j hj => ?_, by rw [h2, hst], h4, ?_, by rw [hri]; exact h5,
    SegprodTrace.call_enterInv_step c hr (step n le_rfl) hop inv' cont,
    SegprodTrace.call_unent_step c hr (step n le_rfl) hop un' nX nRet nT⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
    · exact hn j hj
    · exact h1
  · rw [hri, h6, hst]; exact hctx

/-- A `FrameExit` call is followed by the activation's end (`ends_after_exit`): the op after
`c.pos` is `Ret` or a tail jump (`EndOp`). -/
theorem frameExit_endOp {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : SegprodTrace.Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    {f : U32} (hc : c.op = .FrameExit f) :
    ∃ op, mf.ops.val[c.pos.val + 1]? = some op ∧ CutWalk.EndOp op := by
  have e := c.eq
  rw [hr, hc] at e
  obtain ⟨-, -, hend, -⟩ := BeamcProofs.RouteB.E2.one_op_frameExit_paired e
  obtain ⟨i, mo, hi, hmo, hk⟩ := BeamcProofs.RouteB.E2.ends_after_exit_true hend
  have hiv : i.val = c.pos.val + 1 := by
    have := BeamcProofs.RouteB.E2.uadd_val' hi; simpa using this
  have hget : mf.ops.val[i.val]? = some mo := by
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
      alloc.vec.Vec.getElem?_Nat_eq] at hmo
    rcases hx : mf.ops.val[i.val]? with _ | y
    · rw [hx] at hmo; simp at hmo
    · rw [hx] at hmo; exact congrArg some (Result.ok_injective hmo)
  refine ⟨mo, hiv ▸ hget, ?_⟩
  rcases hk with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial

/-- **`land_local` for a `FrameExit f` call, `f ≠ 0`** (the producer's: offset `-frame` to `0`): the
trajectory runs the absorbed prefix and the `FrameExit`, landing at `c.pos + 1` with `ctx` kept (not
SP, not a saved CSR, not the link register) and SP at `pin.sp + c.sp'`, `EnterInv` at the new offset;
`Unent` is replaced by the next op ending the activation (`frameExit_endOp`). -/
theorem land_frameExitT {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {d : I64}
    {pin : CutWalk.EntryPin}
    (c c' : SegprodTrace.Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    {f : U32} (hc : c.op = .FrameExit f) (hf0 : f.val ≠ 0)
    (hri : c'.pB.ri = c.pB.ri) (hspR : c.pB.ri.sp.val = arch.spReg) (hctxR : c.pB.ri.ctx.val ≠ arch.spReg)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (k n : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (hsv : c.pB.ri.ctx.val ∉ prog.saved arch (st k).func)
    (hlr : ∀ lr slot, arch.lr = some (lr, slot) → c.pB.ri.ctx.val ≠ lr)
    (a : SegprodTrace.AbsorbS arch abi prog tbl runtime mf sigs atoms ((st k).m.pc, d) c.entry n)
    (hctx : (st k).m.regs c.pB.ri.ctx.val = pin.ctx) (hsp : (st k).m.regs c.pB.ri.sp.val = pin.sp + d.bv)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st k) d.val)
    (cont : (st (k + n + 1)).outcome = .running ∧
      ((st (k + n + 1)).m.pc = 0 → c.sp'.val = 0)) :
    (∀ j < n + 1, ev (k + j) = []) ∧ (st (k + n + 1)).func = (st k).func ∧
      (st (k + n + 1)).m.pc = c.pos.val + 1 ∧
      (st (k + n + 1)).m.regs c'.pB.ri.ctx.val = pin.ctx ∧
      (st (k + n + 1)).m.regs c'.pB.ri.sp.val = pin.sp + c.sp'.bv ∧
      BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n + 1)) c.sp'.val ∧
      ∃ op, mf.ops.val[c.pos.val + 1]? = some op ∧ CutWalk.EndOp op := by
  obtain ⟨hn, hd, hst⟩ := SegprodTrace.absorb_run a st ev k (fun j hj => step j (by omega)) hfun rfl
  have hd' : d = c.sp := hd
  have hfunN : prog.funcs[(st (k + n)).func]? = some mf.ops.val := by rw [hst]; exact hfun
  have hpcN : (st (k + n)).m.pc = c.pos.val := by rw [hst]; rfl
  have hop := SegprodTrace.call_opAt c hfunN hpcN
  have hpinN : (st (k + n)).m.regs c.pB.ri.sp.val = pin.sp + c.sp.bv := by
    rw [hst, ← hd']; exact hsp
  have hsvN : c.pB.ri.ctx.val ∉ prog.saved arch (st (k + n)).func := by rw [hst]; exact hsv
  obtain ⟨h1, h2, h4, h5, h6⟩ :=
    land_frameExit c hr hc hf0 (step n le_rfl) hfunN hpcN hspR hctxR hsvN hlr hpinN
  have inv' : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n)) c.sp.val := by
    rw [hst]; exact hd' ▸ inv
  refine ⟨fun j hj => ?_, by rw [h2, hst], h4, ?_, by rw [hri]; exact h5,
    SegprodTrace.call_enterInv_step c hr (step n le_rfl) hop inv' cont,
    frameExit_endOp c hr hc⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
    · exact hn j hj
    · exact h1
  · rw [hri, h6, hst]; exact hctx

/-- A call at an op ending the activation does not return `Goto` (`Ret` / `TailJmpFunc`: `Done`;
`TailJmpInd`: refused by `one_op`). -/
theorem call_endOp_not_goto {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : SegprodTrace.Call mf sigs atoms) (he : CutWalk.EndOp c.op) {q : Usize}
    (hr : c.r = .Ok (.Goto q)) : False := by
  have e := c.eq
  rw [hr] at e
  generalize hop : c.op = op at e he
  cases op <;> simp only [CutWalk.EndOp] at he
  case Ret => exact absurd (BeamcProofs.RouteB.E2.one_op_ret e).1 (by simp)
  case TailJmpFunc => exact absurd (BeamcProofs.RouteB.E2.one_op_tailJmpFunc e).1 (by simp)
  case TailJmpInd =>
    unfold mach_verify.segprod.one_op at e
    simp at e

/-- **Nothing is absorbed at an op ending the activation**: an absorption from such a point to a
call's entry is the identity. -/
theorem absorb_endOp {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {p0 : mach_verify.segprod.Prod}
    {x : SegprodTrace.Pt}
    {op : beamc_core.mach.MachOp} (hx : mf.ops.val[x.1]? = some op) (he : CutWalk.EndOp op)
    {y : SegprodTrace.Pt} (a : SegprodTrace.Absorb mf sigs atoms p0 x y) : y = x := by
  cases a with
  | refl => rfl
  | goto c0 hx0 hr0 _ _ _ _ =>
    exfalso
    have hp : c0.pos.val = x.1 := by rw [← hx0]; rfl
    have hop : c0.op = op := by
      have := c0.atOp
      rw [hp, hx] at this
      exact (Option.some.inj this).symm
    exact call_endOp_not_goto c0 (hop ▸ he) hr0

/-- After a `FrameExit` call `c`, the walk's next call `c'` (reached from `c`'s exit over
absorbed ops) is at the op ending the activation: `EndOp c'.op`. -/
theorem frameExit_next_endOp {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {p0 : mach_verify.segprod.Prod}
    (c c' : SegprodTrace.Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    {f : U32} (hc : c.op = .FrameExit f) {e : SegprodTrace.Pt} (hx : e.1 = c.pos.val + 1)
    (a : SegprodTrace.Absorb mf sigs atoms p0 e c'.entry) : CutWalk.EndOp c'.op := by
  obtain ⟨op, hop, he⟩ := frameExit_endOp c hr hc
  have hy := absorb_endOp (hx ▸ hop) he a
  have hp : c'.pos.val = c.pos.val + 1 := by
    have := congrArg Prod.fst hy; simpa [SegprodTrace.Call.entry, hx] using this
  have := c'.atOp
  rw [hp, hop] at this
  exact (Option.some.inj this) ▸ he

/-- **The producer's register roles are one** (named premise, P4): every call in `W`'s table of
segment `ci` sees the same `ri` (`segprod.rs`: `ri` is set once by `Prod::new` from the target and
no primitive changes it, `SegprodTrace.Rest.ri`). Discharged where `W` is fixed from
`produce_link`. -/
def RiConst (W : CutWalk.SegCalls) (ci : Usize) : Prop :=
  ∀ j j' c c', W.C ci j = some c → W.C ci j' = some c' → c'.pB.ri = c.pB.ri

/-- **`RiConst` from the producer's invariant**: every call of segment `ci`'s table reads `W.p0`'s
register roles (`Inv.lp`: `Rest p0`), so they are one. -/
theorem riConst_of_inv {W : CutWalk.SegCalls} {ci : Usize} {steps : List SegprodTrace.SymStep}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci)) : RiConst W ci :=
  fun j j' c c' hc hc' => ((I.lp j' c' hc').2.ri).trans ((I.lp j c hc).2.ri).symm

/-- **`land_local` for a `FrameExit 0` call** (`frameNop`: every register kept, `c.sp' = c.sp`). -/
theorem land_frameExit0T {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {d : I64}
    {pin : CutWalk.EntryPin}
    (c c' : SegprodTrace.Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    {f : U32} (hc : c.op = .FrameExit f) (hf0 : f.val = 0)
    (hri : c'.pB.ri = c.pB.ri)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (k n : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : SegprodTrace.AbsorbS arch abi prog tbl runtime mf sigs atoms ((st k).m.pc, d) c.entry n)
    (hctx : (st k).m.regs c.pB.ri.ctx.val = pin.ctx) (hsp : (st k).m.regs c.pB.ri.sp.val = pin.sp + d.bv)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st k) d.val)
    (cont : (st (k + n + 1)).outcome = .running ∧
      ((st (k + n + 1)).m.pc = 0 → c.sp'.val = 0)) :
    (∀ j < n + 1, ev (k + j) = []) ∧ (st (k + n + 1)).func = (st k).func ∧
      (st (k + n + 1)).m.pc = c.pos.val + 1 ∧
      (st (k + n + 1)).m.regs c'.pB.ri.ctx.val = pin.ctx ∧
      (st (k + n + 1)).m.regs c'.pB.ri.sp.val = pin.sp + c.sp'.bv ∧
      BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n + 1)) c.sp'.val ∧
      ∃ op, mf.ops.val[c.pos.val + 1]? = some op ∧ CutWalk.EndOp op := by
  obtain ⟨hn, hd, hst⟩ := SegprodTrace.absorb_run a st ev k (fun j hj => step j (by omega)) hfun rfl
  have hd' : d = c.sp := hd
  have hfunN : prog.funcs[(st (k + n)).func]? = some mf.ops.val := by rw [hst]; exact hfun
  have hpcN : (st (k + n)).m.pc = c.pos.val := by rw [hst]; rfl
  have hop := SegprodTrace.call_opAt c hfunN hpcN
  obtain ⟨h1, h2, h4, hbv, h6⟩ := land_frameExit0 c hr hc hf0 (step n le_rfl) hfunN hpcN
  have inv' : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n)) c.sp.val := by
    rw [hst]; exact hd' ▸ inv
  refine ⟨fun j hj => ?_, by rw [h2, hst], h4, ?_, ?_,
    SegprodTrace.call_enterInv_step c hr (step n le_rfl) hop inv' cont,
    frameExit_endOp c hr hc⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
    · exact hn j hj
    · exact h1
  · rw [hri, h6, hst]; exact hctx
  · rw [hri, h6, hst, hbv, ← hd']; exact hsp

/-- **`CallLand`'s machine side along a trajectory, all four classes**: a silent step's call `c`
(a `Step` result at a falling-through local op, a `FrameEnter`, or a `FrameExit`) is reached over
absorbed ops from boundary `k`; the trajectory runs the prefix and `c`'s op silently and lands at
`c.pos + 1` (`c.exit`) in the same function, with the pins at `c.sp'` for the next call `c'`
(`hri`), `EnterInv` there, and `Unent` there or, after a `FrameExit`, `c'` at the op ending the
activation (`frameExit_next_endOp`, from `c'` reached from the exit, `MoveSel`). -/
theorem land_call {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {d : I64} {P : List Nat}
    {pin : CutWalk.EntryPin}
    (c c' : SegprodTrace.Call mf sigs atoms) {kind : opt_verify.seg.StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write} (hr : c.r = .Ok (.Step kind ws))
    (hadv : (∀ f, c.op ≠ .FrameEnter f) → (∀ f, c.op ≠ .FrameExit f) → AdvOp c.op = true)
    (ok : ∀ (k : Nat) op, mf.ops.val[k]? = some op →
      BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
      ∀ d, BeamcProofs.Sim.F0.CertCheck.localDst op = some d → d ∉ P)
    (hri : c'.pB.ri = c.pB.ri) (hP : c.pB.ri.ctx.val ∈ P ∧ c.pB.ri.sp.val ∈ P)
    (hspR : c.pB.ri.sp.val = arch.spReg) (hctxR : c.pB.ri.ctx.val ≠ arch.spReg)
    (hlr : ∀ lr slot, arch.lr = some (lr, slot) → c.pB.ri.ctx.val ≠ lr)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (k n : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (hsv : c.pB.ri.ctx.val ∉ prog.saved arch (st k).func)
    (a : SegprodTrace.AbsorbS arch abi prog tbl runtime mf sigs atoms ((st k).m.pc, d) c.entry n)
    (a' : SegprodTrace.Absorb mf sigs atoms p0 (c.pos.val + 1, c.sp') c'.entry)
    (hctx : (st k).m.regs c.pB.ri.ctx.val = pin.ctx) (hsp : (st k).m.regs c.pB.ri.sp.val = pin.sp + d.bv)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st k) d.val)
    (un : BeamcProofs.RouteB.E2.Unent (prog.saved arch (st k).func) (st k) d.val ∨ CutWalk.EndOp c.op)
    (cont : (st (k + n + 1)).outcome = .running ∧
      ((st (k + n + 1)).m.pc = 0 → c.sp'.val = 0)) :
    (∀ j < n + 1, ev (k + j) = []) ∧ (st (k + n + 1)).func = (st k).func ∧
      (st (k + n + 1)).m.pc = c.pos.val + 1 ∧
      (st (k + n + 1)).m.regs c'.pB.ri.ctx.val = pin.ctx ∧
      (st (k + n + 1)).m.regs c'.pB.ri.sp.val = pin.sp + c.sp'.bv ∧
      BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n + 1)) c.sp'.val ∧
      (BeamcProofs.RouteB.E2.Unent (prog.saved arch (st k).func) (st (k + n + 1)) c.sp'.val ∨
        CutWalk.EndOp c'.op) := by
  by_cases hX : ∃ f, c.op = .FrameExit f
  · obtain ⟨f, hc⟩ := hX
    have hend := frameExit_next_endOp c c' hr hc rfl a'
    by_cases hf0 : f.val = 0
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ :=
        land_frameExit0T (pin := pin) c c' hr hc hf0 hri st ev k n step hfun a hctx hsp inv cont
      exact ⟨h1, h2, h3, h4, h5, h6, .inr hend⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ :=
        land_frameExitT (pin := pin) c c' hr hc hf0 hri hspR hctxR st ev k n step hfun hsv hlr a
          hctx hsp inv cont
      exact ⟨h1, h2, h3, h4, h5, h6, .inr hend⟩
  have nX : ∀ f, c.op ≠ .FrameExit f := fun f h => hX ⟨f, h⟩
  by_cases hE : ∃ f, c.op = .FrameEnter f
  · obtain ⟨f, hc⟩ := hE
    have un' : BeamcProofs.RouteB.E2.Unent (prog.saved arch (st k).func) (st k) d.val := by
      rcases un with u | u
      · exact u
      · rw [hc] at u; exact u.elim
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
      land_frameEnterT (pin := pin) c c' hr hc hri hspR hctxR st ev k n step hfun a hctx hsp inv un'
        cont
    exact ⟨h1, h2, h3, h4, h5, h6, .inl h7⟩
  have nE : ∀ f, c.op ≠ .FrameEnter f := fun f h => hE ⟨f, h⟩
  have ha := hadv nE nX
  have un' : BeamcProofs.RouteB.E2.Unent (prog.saved arch (st k).func) (st k) d.val := by
    rcases un with u | u
    · exact u
    · exfalso
      generalize hop : c.op = op at ha u
      cases op <;> simp_all [AdvOp, CutWalk.EndOp]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    land_local (pin := pin) c c' hr ha nE nX ok hri hP st ev k n step hfun a hctx hsp inv un' cont
  exact ⟨h1, h2, h3, h4, h5, h6, .inl h7⟩

/-- **What `CallLand` needs of a silent step's call** (named premises, P4): its result is a `Step`
at a falling-through local op or a frame op (a silent walk step's kinds, `Float` / `Stutter` /
`Join`: every call op pushes a walk event), and its register roles are the target's with `ctx`
neither SP, the link register nor a saved CSR (`landPrem_ri` / `landPrem_sv`, from `produce`), and
in `P`, the registers the function never writes (`pinned`: cert why 62). -/
structure LandPrem {World : Type} (X : CutWalk.CutCtx World) (P : List Nat)
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c : SegprodTrace.Call mf sigs atoms) : Prop where
  step : ∃ kind ws, c.r = .Ok (.Step kind ws)
  adv : (∀ f, c.op ≠ .FrameEnter f) → (∀ f, c.op ≠ .FrameExit f) → AdvOp c.op = true
  spR : c.pB.ri.sp.val = X.arch.spReg
  ctxR : c.pB.ri.ctx.val ≠ X.arch.spReg
  lr : ∀ lr slot, X.arch.lr = some (lr, slot) → c.pB.ri.ctx.val ≠ lr
  sv : c.pB.ri.ctx.val ∉ X.prog.saved X.arch X.func
  pinned : c.pB.ri.ctx.val ∈ P ∧ c.pB.ri.sp.val ∈ P

/-- **A silent step's call does not land at op 0 by itself** (E2-SEGSOUND-PREMISES (5)'s `land`):
its op is a falling-through op (`AdvOp`) or a frame op, none of them `LandsZero`. -/
theorem landPrem_not_landsZero {World : Type} {X : CutWalk.CutCtx World} {P : List Nat}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {c : SegprodTrace.Call mf sigs atoms} (pr : LandPrem X P c) : ¬ SegprodTrace.LandsZero c.op := by
  intro hl
  by_cases hE : ∃ f, c.op = .FrameEnter f
  · obtain ⟨f, hf⟩ := hE
    rw [hf] at hl
    simp [SegprodTrace.LandsZero] at hl
  by_cases hX : ∃ f, c.op = .FrameExit f
  · obtain ⟨f, hf⟩ := hX
    rw [hf] at hl
    simp [SegprodTrace.LandsZero] at hl
  have ha := pr.adv (fun f h => hE ⟨f, h⟩) (fun f h => hX ⟨f, h⟩)
  revert ha hl
  generalize c.op = op
  cases op <;> simp [AdvOp, SegprodTrace.LandsZero]

/-- **The register conjuncts of `LandPrem` from `produce`** (`SegprodRi.ri_of_produce`): on
x86-64, every call of the producer's table (its state `c.pB` with `p0`'s roles, `Rest`) reads SP
as `rsp` and `ctx` as `r15`, which is not SP and there is no link register (`produce` accepts no
other target, `SegprodRi.produce_target`). -/
theorem landPrem_ri {World : Type} {X : CutWalk.CutCtx World} (harch : X.arch = Arch.x86)
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena} {target : BeamcCore.Opt.Target} {nb : Usize} {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut} {p0 : mach_verify.segprod.Prod}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = Result.ok (.Ok out, arF))
    (hri : ∃ ri, BeamcCore.CertCheck.mach.reg_info target = Result.ok ri ∧
      mach_verify.segprod.regs_of ri = Result.ok p0.ri)
    {c : SegprodTrace.Call mf sigs atoms} (hrest : SegprodTrace.Rest p0 c.pB) :
    c.pB.ri.sp.val = X.arch.spReg ∧ c.pB.ri.ctx.val ≠ X.arch.spReg ∧
      ∀ lr slot, X.arch.lr = some (lr, slot) → c.pB.ri.ctx.val ≠ lr := by
  obtain ⟨hs, hc⟩ := SegprodRi.ri_of_produce h hri
  rw [harch, hrest.ri]
  refine ⟨hs, ?_, fun lr slot hl => ?_⟩
  · rw [hc]; simp [Arch.x86]
  · simp [Arch.x86] at hl

/-- **`LandPrem.sv` from `produce`**: on x86-64 (the only target `produce` accepts,
`SegprodRi.produce_target`) no function saves `ctx`: the saved CSRs are chosen from the target's
`csrs` (`rbx`, `rbp`, `r12`), and `ctx` is `r15`. -/
theorem landPrem_sv {World : Type} {X : CutWalk.CutCtx World} (harch : X.arch = Arch.x86)
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)} {atoms : Slice String}
    {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena} {target : BeamcCore.Opt.Target} {nb : Usize} {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut} {p0 : mach_verify.segprod.Prod}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = Result.ok (.Ok out, arF))
    (hri : ∃ ri, BeamcCore.CertCheck.mach.reg_info target = Result.ok ri ∧
      mach_verify.segprod.regs_of ri = Result.ok p0.ri)
    {c : SegprodTrace.Call mf sigs atoms} (hrest : SegprodTrace.Rest p0 c.pB) :
    c.pB.ri.ctx.val ∉ X.prog.saved X.arch X.func := by
  obtain ⟨-, hc⟩ := SegprodRi.ri_of_produce h hri
  rw [harch, hrest.ri, hc]
  intro hm
  have hx := (BeamcProofs.Sim.F0.savedCsrs_sublist _ _).subset hm
  simp [Arch.x86] at hx

/-- **`sil` from the inversion (7)** (`AbsorbLJ`: the absorbed calls of a silent step are `Label` /
`Jmp` only) and (1) / (2) (`LabelsBelow`, `LabelsUnique`, `produce_labels_below_unique` on #2071):
`AbsorbLJ.silent`. -/
theorem sil_of_lj {World : Type} {X : CutWalk.CutCtx World} {mabi : MachEv.Abi} {W : CutWalk.SegCalls}
    {x y : SegprodTrace.Pt}
    (lj : SegprodTrace.AbsorbLJ W.mf W.sigs W.atoms W.p0 x y)
    (below : SegprodTrace.LabelsBelow W.mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique W.mf.ops.val) :
    ∃ n, SegprodTrace.AbsorbS X.arch mabi X.prog X.tbl X.runtime W.mf W.sigs W.atoms x y n :=
  lj.silent below uniq

/-- **A macro step's run to its call** (named premise): if the machine at boundary `k` reaches call
`c`'s op over absorbed ops, it does so silently (`AbsorbS`, `n` steps), with no boundary on the way and
one just past the call's op. One `n` is given, not every one an `AbsorbS` could have. -/
def SilentRun {World : Type} (X : CutWalk.CutCtx World) (mabi : MachEv.Abi) (W : CutWalk.SegCalls)
    (T : CutChecked.MTrace X mabi) (B : Nat → Prop) (k : Nat) (d : I64)
    (c : SegprodTrace.Call W.mf W.sigs W.atoms) : Prop :=
  SegprodTrace.Absorb W.mf W.sigs W.atoms W.p0 ((T.st k).m.pc, d) c.entry →
    ∃ n, SegprodTrace.AbsorbS X.arch mabi X.prog X.tbl X.runtime W.mf W.sigs W.atoms
        ((T.st k).m.pc, d) c.entry n ∧
      (∀ j, k < j → j ≤ k + n → ¬ B j) ∧ B (k + n + 1)

/-- **A macro step is its call's one machine step** (named premise): reached over absorbed ops, which move the pc
alone, call `c`'s op takes the machine from `σ` with the pc at it to `σ'`, at the walk's stack offset. Of a
folded `Jcc` among the absorbed ops it asks no more than of a `Label` or `Jmp`, where `SilentRun` asks for an
`AbsorbS`, which has no `Jcc` (E2-SEGSOUND-PREMISES (7)). -/
def OneStep {World : Type} (X : CutWalk.CutCtx World) (mabi : MachEv.Abi) (W : CutWalk.SegCalls)
    (σ σ' : MachEv.State World) (c : SegprodTrace.Call W.mf W.sigs W.atoms) : Prop :=
  ∀ d, SegprodTrace.Absorb W.mf W.sigs W.atoms W.p0 (σ.m.pc, d) c.entry → d = c.sp ∧
    ∃ tr, MachEvStep X.arch mabi X.prog X.tbl X.runtime { σ with m := { σ.m with pc := c.pos.val } } tr σ'

/-- `OneStep` from the macro step and `SilentRun`. -/
theorem oneStep_of_run {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {mabi : MachEv.Abi} {T : CutChecked.MTrace X mabi} {B : Nat → Prop} {k k' : Nat} {evs}
    {c : SegprodTrace.Call W.mf W.sigs W.atoms} (hm : T.macro B k evs k')
    (hfun : X.prog.funcs[(T.st k).func]? = some W.mf.ops.val)
    (run : ∀ d, SilentRun X mabi W T B k d c) : OneStep X mabi W (T.st k) (T.st k') c := by
  intro d ha
  obtain ⟨n, aN, nb, bb⟩ := run d ha
  obtain rfl : k' = k + n + 1 := macro_end hm bb nb
  have hstep : ∀ j, j ≤ n → MachEvStep X.arch mabi X.prog X.tbl X.runtime (T.st (k + j))
      (T.ev (k + j)) (T.st (k + j + 1)) := fun j hj =>
    T.step (k + j) (fun L hL => hm.2.2.2.1 (k + j) (by omega) L hL)
  obtain ⟨-, hd, hst⟩ :=
    SegprodTrace.absorb_run aN T.st T.ev k (fun j hj => hstep j (by omega)) hfun rfl
  have h := hstep n le_rfl
  rw [hst] at h
  exact ⟨hd, _, h⟩

/-- **`CallLand` at a call's one machine step** (`OneStep`; `land_call` on the run of two states that starts at the op,
with nothing absorbed). -/
theorem callLand_of {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {mabi : MachEv.Abi} {σ σ' : MachEv.State World}
    {pin : CutWalk.EntryPin} {ci : Usize} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    {P : List Nat}
    (ri : RiConst W ci)
    (prem : ∀ c, W.C ci y.2.2.1.step.val = some c → LandPrem X P c)
    (ok : ∀ (j : Nat) op, W.mf.ops.val[j]? = some op →
      BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
      ∀ d, BeamcProofs.Sim.F0.CertCheck.localDst op = some d → d ∉ P)
    (sel : CutWalk.MoveSel W ci y y')
    (one : ∀ c, W.C ci y.2.2.1.step.val = some c → OneStep X mabi W σ σ' c) :
    CutWalk.CallLand X W pin ci y y' σ σ' := by
  intro c c' d e hc hc' hfunX hfx ha hctx hsp hen hun hx
  have pr := prem c hc
  obtain ⟨kind, ws, hr⟩ := pr.step
  obtain ⟨rfl, tr, hs⟩ := one c hc d ha
  have he : e = (c.pos.val + 1, c.sp') := by
    have := hx; simp only [SegprodTrace.Call.exit, hr] at this; exact (Option.some.inj this).symm
  subst he
  obtain ⟨c2, e2, hc2, hx2, ha2, -⟩ := sel c hc
  rw [hc'] at hc2
  obtain rfl := Option.some.inj hc2
  rw [hx] at hx2
  obtain rfl := Option.some.inj hx2
  have hfun : X.prog.funcs[σ.func]? = some W.mf.ops.val := by rw [hfx]; exact hfunX
  -- the machine at the call's op
  generalize hq : ({ σ with m := { σ.m with pc := c.pos.val } } : MachEv.State World) = q at hs
  have qf : q.func = σ.func := by rw [← hq]
  have qpc : q.m.pc = c.pos.val := by rw [← hq]
  have qr : q.m.regs = σ.m.regs := by rw [← hq]
  have qe : q.entered = σ.entered := by rw [← hq]
  have hfunq : X.prog.funcs[q.func]? = some W.mf.ops.val := by rw [qf]; exact hfun
  have hop := SegprodTrace.call_opAt c hfunq qpc
  have cont : σ'.outcome = .running ∧ (σ'.m.pc = 0 → c.sp'.val = 0) :=
    SegprodTrace.cont_of_run hs hop
      ((mev_outcome hs hop pr.adv).trans (SegprodTrace.MachEvStep.running hs))
      (fun hl => absurd hl (landPrem_not_landsZero pr))
  let st : Nat → MachEv.State World := fun j => if j = 0 then q else σ'
  have hsv : c.pB.ri.ctx.val ∉ X.prog.saved X.arch q.func := by rw [qf, hfx]; exact pr.sv
  have un : BeamcProofs.RouteB.E2.Unent (X.prog.saved X.arch q.func) q c.sp.val ∨
      CutWalk.EndOp c.op := by
    rw [qf, hfx, ← hq]; exact hun
  have a0 : SegprodTrace.AbsorbS X.arch mabi X.prog X.tbl X.runtime W.mf W.sigs W.atoms
      (q.m.pc, c.sp) c.entry 0 := by rw [qpc]; exact .refl _
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ :=
    land_call (pin := pin) c c' hr pr.adv ok (ri _ _ _ _ hc hc') pr.pinned pr.spR pr.ctxR pr.lr
      st (fun _ => tr) 0 0 (fun j hj => by obtain rfl : j = 0 := by omega
                                           exact hs)
      hfunq hsv a0 ha2 (by show q.m.regs _ = _; rw [qr]; exact hctx)
      (by show q.m.regs _ = _; rw [qr]; exact hsp) (hen.keep fun h => qe.trans h) un cont
  have h2 : σ'.func = q.func := h2
  refine ⟨by rw [h2, qf, hfx], h3, h4, h5, h6, ?_⟩
  rw [← hfx, ← qf]; exact h7

/-- **A silent step is no `Jcc`'s cut edge**: the edge is an `End`, a walk event. -/
theorem not_edgeStep {W : CutWalk.SegCalls} {ci : Usize} {s : opt_verify.seg.Segment}
    {choices : Slice U32} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y') (hr : y'.2.2.2.2 = true)
    {c : SegprodTrace.Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c) :
    ¬ CutWalk.EdgeStep W c y.2.2.1.step.val := by
  rintro ⟨hd, -, b, hb, hbk⟩
  obtain ⟨stp, hstp, -⟩ := CutWalk.iter_silent_next hi hr
  have hk : stp.kind = .Float ∨ stp.kind = .Stutter ∨ stp.kind = .Join := by
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    rcases y with ⟨ar, st, cur, ev, run⟩
    rcases y' with ⟨ar', st', cur', ev', run'⟩
    simp only at hy hr
    subst hy hr
    exact CovIter.iter_run_kind s choices stp hi hstp
  obtain ⟨c', hc', o, -⟩ := I.get _ _ hstp
  rw [hc] at hc'
  cases hc'
  cases o with
  | stepped hs _ _ _ => rw [hd] at hs; cases hs
  | inCall _ hb' same _ =>
    rw [hb] at hb'
    cases hb'
    have e := SegprodTrace.kind_of_skel same.1 (fun _ _ _ h => by rw [hbk] at h; cases h)
    rw [e, hbk] at hk
    simp at hk

/-- **P4's selection `TgtSel` from the producer's table**: below `E k` the walk's next step is
one more of the current call's (`staySel_of`), at `E k` it is another call's, reached from where
the current call leaves the walk (`moveSel_of`), and the machine lands there (`callLand_of`). `E`'s
truth to the walk (`same` / `diff`) and `callLand_of`'s premises are named premises, fixed with `E`
/ `W` / `B` at the top, except `RiConst`, which the producer's invariant gives (`riConst_of_inv`);
the silent step is its call's one machine step (`one`, `OneStep`), whatever the producer absorbed before it, a folded
`Jcc` too (E2-SEGSOUND-PREMISES (7)); from the run by `OneStepOf.oneStep_of_hop`; (5)'s `cont` is proved
(`callLand_of`: the call is a falling-through or frame op, which keeps the machine running,
`mev_outcome`, and never lands at op 0, `landPrem_not_landsZero`); `ok` is what
certificate check 62 (`pinnedSafeB`) checks per op (no `writesConfig` op, no local destination in
`P`). -/
theorem tgtSel_of {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {mabi : MachEv.Abi} {T : CutChecked.MTrace X mabi} {B : Nat → Prop} {E : Nat → Nat}
    {k k' : Nat × Nat} {evs} {ci : Usize} {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {P : List Nat}
    (hop : T.hop B E k evs k')
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y')
    (hnx : y'.2.2.2.2 = true → y'.2.2.1.step ≠ opt_verify.seg.NONE)
    (same : k.2 < E k.1 → ∀ c c', W.C ci y.2.2.1.step.val = some c →
      W.C ci y'.2.2.1.step.val = some c' → c' = c)
    (prem : ∀ c, W.C ci y.2.2.1.step.val = some c → LandPrem X P c)
    (ok : ∀ (j : Nat) op, W.mf.ops.val[j]? = some op →
      BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
      ∀ d, BeamcProofs.Sim.F0.CertCheck.localDst op = some d → d ∉ P)
    (one : k.2 = E k.1 → ∀ c, W.C ci y.2.2.1.step.val = some c → OneStep X mabi W (T.st k.1) (T.st k'.1) c)
    (notail : k.2 < E k.1 → ∀ c, W.C ci y.2.2.1.step.val = some c → ¬ CutWalk.TailRes W c)
    (noedge : k.2 < E k.1 → ∀ c, W.C ci y.2.2.1.step.val = some c → ¬ CutWalk.EdgeStep W c y'.2.2.1.step.val)
    (nocl : k.2 < E k.1 → ∀ c, W.C ci y.2.2.1.step.val = some c → ¬ CutWalk.HandlerClobStep W c y.2.2.1.step.val)
    (nocl' : k.2 < E k.1 → ∀ c, W.C ci y.2.2.1.step.val = some c → ¬ CutWalk.HandlerClobStep W c y'.2.2.1.step.val)
    (pin : CutWalk.EntryPin)
    (diff : y'.2.2.2.2 = true → k.2 = E k.1 → (∀ c c', W.C ci y.2.2.1.step.val = some c →
        W.C ci y'.2.2.1.step.val = some c' → c' ≠ c) ∨
      ((∃ c, W.C ci y.2.2.1.step.val = some c ∧ CutWalk.TailRes W c) ∧
        CutWalk.TailLand X W pin ci y y' (T.st k.1) (T.st k'.1))) :
    CutWalk.TgtSel X W T E pin ci k k' y y' := by
  intro hr
  refine ⟨fun hlt => ⟨CutWalk.staySel_of I hi hr (hnx hr) (same hlt),
    fun c hc => ⟨notail hlt c hc, not_edgeStep I hi hr hc,
      fun hCl => absurd hCl (nocl hlt c hc),
      fun _ => noedge hlt c hc,
      fun _ hCl => absurd hCl (nocl' hlt c hc)⟩⟩, fun heq => ?_⟩
  rcases diff hr heq with dne | tl
  swap
  · exact .inr tl
  have ms := CutWalk.moveSel_of I hi hr (hnx hr) dne
  refine .inl ⟨ms, ?_⟩
  rcases hop with ⟨hlt, -⟩ | -
  · omega
  · exact callLand_of (riConst_of_inv I) prem ok ms (one heq)

end BeamcProofs.CertCheck.SegprodLand
