import BeamcProofs.CertCheck.CutHopTgt
import BeamcProofs.CertCheck.SegprodLabelPos
import BeamcProofs.Sim.F0.CertPinned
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
  | frameNop _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | frameEnter _ _ _ _ post =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := post
    exact ⟨rfl, rfl, rfl, hpc⟩
  | frameExit _ _ _ post =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := post
    exact ⟨rfl, rfl, rfl, hpc⟩
  | trap _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha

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
    (good : ∀ (c : SegprodTrace.Call mf sigs atoms) q, c.r = .Ok (.Goto q) →
      SegprodTrace.GotoStep arch abi prog tbl runtime c q)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (step : ∀ j, MachEvStep arch abi prog tbl runtime (st j) (ev j) (st (j + 1)))
    (k : Nat) (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : SegprodTrace.Absorb mf sigs atoms ((st k).m.pc, d) c.entry) :
    ∃ n, (∀ j < n + 1, ev (k + j) = []) ∧ d = c.sp ∧
      (st (k + n + 1)).func = (st k).func ∧ (st (k + n + 1)).m.pc = c.pos.val + 1 := by
  obtain ⟨n, hn, hd, hst⟩ := SegprodTrace.absorb_run a good st ev step k hfun rfl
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
  | frameNop _ _ _ => intro r _; rfl
  | frameEnter _ h2 hne _ _ =>
    rw [hop] at h2; cases h2; exact absurd (nE _ rfl) hne
  | frameExit _ h2 hne _ =>
    rw [hop] at h2; cases h2; exact absurd (nX _ rfl) hne
  | trap _ h2 => rw [hop] at h2; cases h2; simp [AdvOp] at ha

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
    (good : ∀ (c : SegprodTrace.Call mf sigs atoms) q, c.r = .Ok (.Goto q) →
      SegprodTrace.GotoStep arch abi prog tbl runtime c q)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (step : ∀ j, MachEvStep arch abi prog tbl runtime (st j) (ev j) (st (j + 1)))
    (k : Nat) (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : SegprodTrace.Absorb mf sigs atoms ((st k).m.pc, d) c.entry) :
    ∃ n, (∀ j < n + 1, ev (k + j) = []) ∧ d = c.sp ∧
      (st (k + n + 1)).func = (st k).func ∧ (st (k + n + 1)).m.pc = c.pos.val + 1 ∧
      ∀ r ∈ P, (st (k + n + 1)).m.regs r = (st k).m.regs r := by
  obtain ⟨n, hn, hd, hst⟩ := SegprodTrace.absorb_run a good st ev step k hfun rfl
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
  | frameNop _ h2 h0 =>
    rcases h2 with h2 | h2 <;> rw [hop] at h2 <;> cases h2
    exact absurd h0 hf
  | frameEnter _ h2 _ _ post =>
    rw [hop] at h2; cases h2
    obtain ⟨hsp, hr, -, -, -, hpc, -⟩ := post
    exact ⟨rfl, rfl, rfl, hpc, hsp, hr⟩
  | frameExit _ h2 _ _ => rw [hop] at h2; cases h2
  | trap _ h2 => rw [hop] at h2; cases h2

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
  | frameNop _ h2 h0 =>
    rcases h2 with h2 | h2 <;> rw [hop] at h2 <;> cases h2
    exact absurd h0 hf
  | frameEnter _ h2 _ _ _ => rw [hop] at h2; cases h2
  | frameExit _ h2 _ post =>
    rw [hop] at h2; cases h2
    obtain ⟨hsp, -, -, hr, -, hpc, -⟩ := post
    exact ⟨rfl, rfl, rfl, hpc, hsp, hr⟩
  | trap _ h2 => rw [hop] at h2; cases h2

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
  | frameNop _ _ _ => exact ⟨rfl, rfl, by rw [← hpc]; rfl, hbv, fun _ => rfl⟩
  | frameEnter _ h2 _ _ _ => rw [hop] at h2; cases h2
  | frameExit _ h2 hne _ => rw [hop] at h2; cases h2; exact absurd hf0 hne
  | trap _ h2 => rw [hop] at h2; cases h2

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

/-- **An absorption with its length** (`Absorb` counting its absorbed calls): the number of
machine steps the absorbed prefix takes (`absorb_runN`). -/
inductive AbsorbN (mf : BeamcCore.Mach.mach.PhysMachFunction) (sigs : Slice (U32 × U32))
    (atoms : Slice String) : SegprodTrace.Pt → SegprodTrace.Pt → Nat → Prop
  | refl (x : SegprodTrace.Pt) : AbsorbN mf sigs atoms x x 0
  | goto (c : SegprodTrace.Call mf sigs atoms) {x y : SegprodTrace.Pt} {q : Usize} {n : Nat}
      (hx : c.entry = x) (hr : c.r = .Ok (.Goto q))
      (rest : AbsorbN mf sigs atoms (q.val, c.sp') y n) : AbsorbN mf sigs atoms x y (n + 1)

theorem Absorb.toN {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {x y : SegprodTrace.Pt} (a : SegprodTrace.Absorb mf sigs atoms x y) :
    ∃ n, AbsorbN mf sigs atoms x y n := by
  induction a with
  | refl x => exact ⟨0, .refl x⟩
  | goto c hx hr _ _ _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .goto c hx hr h⟩

/-- **`absorb_run` with its length and steps only where needed**: along `n` `MachEv` steps from
`k` (a finite trajectory's prefix), an absorption of length `n` runs silently and only moves the
pc. -/
theorem absorb_runN {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {x y : SegprodTrace.Pt} {n : Nat}
    (a : AbsorbN mf sigs atoms x y n)
    (good : ∀ (c : SegprodTrace.Call mf sigs atoms) q, c.r = .Ok (.Goto q) →
      SegprodTrace.GotoStep arch abi prog tbl runtime c q)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace) (k : Nat)
    (step : ∀ j, j < n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val) (hpc : (st k).m.pc = x.1) :
    (∀ j < n, ev (k + j) = []) ∧ x.2 = y.2 ∧
      st (k + n) = { st k with m := { (st k).m with pc := y.1 } } := by
  induction a generalizing k with
  | refl x =>
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), rfl, ?_⟩
    rw [← hpc]
    rfl
  | @goto c x y q n hx hr rest ih =>
    obtain ⟨hsp, gs⟩ := good c q hr
    have hpc' : (st k).m.pc = c.pos.val := by rw [hpc, ← hx]; rfl
    obtain ⟨he, hs⟩ := gs (st k) (st (k + 1)) (ev k) hfun hpc' (by simpa using step 0 (by omega))
    have hfun1 : prog.funcs[(st (k + 1)).func]? = some mf.ops.val := by rw [hs]; exact hfun
    have hpc1 : (st (k + 1)).m.pc = (q.val, c.sp').1 := by rw [hs]; rfl
    obtain ⟨hn, hd, hst⟩ := ih (k + 1) (fun j hj => by
      have := step (j + 1) (by omega)
      rwa [show k + (j + 1) = k + 1 + j by omega] at this) hfun1 hpc1
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · rcases j with _ | j
      · simpa using he
      · have := hn j (by omega)
        rwa [show k + (j + 1) = k + 1 + j by omega]
    · rw [← hx]
      show c.sp = y.2
      rw [← hsp]
      exact hd
    · rw [show k + (n + 1) = k + 1 + n by omega, hst, hs]
      rfl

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
    (good : ∀ (c : SegprodTrace.Call mf sigs atoms) q, c.r = .Ok (.Goto q) →
      SegprodTrace.GotoStep arch abi prog tbl runtime c q)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (k n : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : AbsorbN mf sigs atoms ((st k).m.pc, d) c.entry n)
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
  obtain ⟨hn, hd, hst⟩ := absorb_runN a good st ev k (fun j hj => step j (by omega)) hfun rfl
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
    (good : ∀ (c : SegprodTrace.Call mf sigs atoms) q, c.r = .Ok (.Goto q) →
      SegprodTrace.GotoStep arch abi prog tbl runtime c q)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (k n : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : AbsorbN mf sigs atoms ((st k).m.pc, d) c.entry n)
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
  obtain ⟨hn, hd, hst⟩ := absorb_runN a good st ev k (fun j hj => step j (by omega)) hfun rfl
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
    (good : ∀ (c : SegprodTrace.Call mf sigs atoms) q, c.r = .Ok (.Goto q) →
      SegprodTrace.GotoStep arch abi prog tbl runtime c q)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (k n : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (hsv : c.pB.ri.ctx.val ∉ prog.saved arch (st k).func)
    (hlr : ∀ lr slot, arch.lr = some (lr, slot) → c.pB.ri.ctx.val ≠ lr)
    (a : AbsorbN mf sigs atoms ((st k).m.pc, d) c.entry n)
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
  obtain ⟨hn, hd, hst⟩ := absorb_runN a good st ev k (fun j hj => step j (by omega)) hfun rfl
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
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {x : SegprodTrace.Pt}
    {op : beamc_core.mach.MachOp} (hx : mf.ops.val[x.1]? = some op) (he : CutWalk.EndOp op)
    {y : SegprodTrace.Pt} (a : SegprodTrace.Absorb mf sigs atoms x y) : y = x := by
  cases a with
  | refl => rfl
  | goto c0 hx0 hr0 _ _ _ =>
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
    {sigs : Slice (U32 × U32)} {atoms : Slice String}
    (c c' : SegprodTrace.Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    {f : U32} (hc : c.op = .FrameExit f) {e : SegprodTrace.Pt} (hx : e.1 = c.pos.val + 1)
    (a : SegprodTrace.Absorb mf sigs atoms e c'.entry) : CutWalk.EndOp c'.op := by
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

/-- **`land_local` for a `FrameExit 0` call** (`frameNop`: every register kept, `c.sp' = c.sp`). -/
theorem land_frameExit0T {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : BeamcProofs.Spec.Runtime W} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {d : I64}
    {pin : CutWalk.EntryPin}
    (c c' : SegprodTrace.Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    {f : U32} (hc : c.op = .FrameExit f) (hf0 : f.val = 0)
    (hri : c'.pB.ri = c.pB.ri)
    (good : ∀ (c : SegprodTrace.Call mf sigs atoms) q, c.r = .Ok (.Goto q) →
      SegprodTrace.GotoStep arch abi prog tbl runtime c q)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (k n : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : AbsorbN mf sigs atoms ((st k).m.pc, d) c.entry n)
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
  obtain ⟨hn, hd, hst⟩ := absorb_runN a good st ev k (fun j hj => step j (by omega)) hfun rfl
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
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {d : I64} {P : List Nat}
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
    (good : ∀ (c : SegprodTrace.Call mf sigs atoms) q, c.r = .Ok (.Goto q) →
      SegprodTrace.GotoStep arch abi prog tbl runtime c q)
    (st : Nat → MachEv.State W) (ev : Nat → BeamcProofs.Spec.Trace)
    (k n : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (hsv : c.pB.ri.ctx.val ∉ prog.saved arch (st k).func)
    (a : AbsorbN mf sigs atoms ((st k).m.pc, d) c.entry n)
    (a' : SegprodTrace.Absorb mf sigs atoms (c.pos.val + 1, c.sp') c'.entry)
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
        land_frameExit0T (pin := pin) c c' hr hc hf0 hri good st ev k n step hfun a hctx hsp inv cont
      exact ⟨h1, h2, h3, h4, h5, h6, .inr hend⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ :=
        land_frameExitT (pin := pin) c c' hr hc hf0 hri hspR hctxR good st ev k n step hfun hsv hlr a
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
      land_frameEnterT (pin := pin) c c' hr hc hri hspR hctxR good st ev k n step hfun a hctx hsp inv un'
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
    land_local (pin := pin) c c' hr ha nE nX ok hri hP good st ev k n step hfun a hctx hsp inv un' cont
  exact ⟨h1, h2, h3, h4, h5, h6, .inl h7⟩

/-- **What `CallLand` needs of a silent step's call** (named premises, P4): its result is a `Step`
at a falling-through local op or a frame op (a silent walk step's kinds, `Float` / `Stutter` /
`Join`: every call op pushes a walk event), and its register roles are the target's with `ctx`
neither SP, the link register, a saved CSR, nor written (`P`: cert why 62). -/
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

/-- **`CallLand` at a macro step of `T`**: the macro step from boundary `k` to `k'` runs the
absorbed prefix and the call (`land_call`), its steps inside the trajectory (`macro`'s bound) once
the boundaries are where the producer's walk puts them (`brun`: none inside the absorbed run, one
just past the call; named premise, discharged with `B`'s definition at the top). -/
theorem callLand_of {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {mabi : MachEv.Abi} {T : CutChecked.MTrace X mabi} {B : Nat → Prop} {k k' : Nat} {evs}
    {pin : CutWalk.EntryPin} {ci : Usize} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    {P : List Nat}
    (hm : T.macro B k evs k')
    (ri : RiConst W ci)
    (prem : ∀ c, W.C ci y.2.2.1.step.val = some c → LandPrem X P c)
    (ok : ∀ (j : Nat) op, W.mf.ops.val[j]? = some op →
      BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
      ∀ d, BeamcProofs.Sim.F0.CertCheck.localDst op = some d → d ∉ P)
    (good : ∀ (c : SegprodTrace.Call W.mf W.sigs W.atoms) q, c.r = .Ok (.Goto q) →
      SegprodTrace.GotoStep X.arch mabi X.prog X.tbl X.runtime c q)
    (sel : CutWalk.MoveSel W ci y y')
    (brun : ∀ c d n, W.C ci y.2.2.1.step.val = some c →
      AbsorbN W.mf W.sigs W.atoms ((T.st k).m.pc, d) c.entry n →
      (∀ j, k < j → j ≤ k + n → ¬ B j) ∧ B (k + n + 1))
    (cont : ∀ c, W.C ci y.2.2.1.step.val = some c →
      (T.st k').outcome = .running ∧ ((T.st k').m.pc = 0 → c.sp'.val = 0)) :
    CutWalk.CallLand X W pin ci y y' (T.st k) (T.st k') := by
  intro c c' d e hc hc' hfunX hfx ha hctx hsp hen hun hx
  have pr := prem c hc
  obtain ⟨kind, ws, hr⟩ := pr.step
  obtain ⟨n, aN⟩ := Absorb.toN ha
  obtain ⟨nb, bb⟩ := brun c d n hc aN
  have hk' : k' = k + n + 1 := macro_end hm bb nb
  subst hk'
  have hstep : ∀ j, j ≤ n → MachEvStep X.arch mabi X.prog X.tbl X.runtime (T.st (k + j))
      (T.ev (k + j)) (T.st (k + j + 1)) := fun j hj =>
    T.step (k + j) (fun L hL => hm.2.2.2.1 (k + j) (by omega) L hL)
  have he : e = (c.pos.val + 1, c.sp') := by
    have := hx; simp only [SegprodTrace.Call.exit, hr] at this; exact (Option.some.inj this).symm
  subst he
  obtain ⟨c2, e2, hc2, hx2, ha2⟩ := sel c hc
  rw [hc'] at hc2
  obtain rfl := Option.some.inj hc2
  rw [hx] at hx2
  obtain rfl := Option.some.inj hx2
  have hfun : X.prog.funcs[(T.st k).func]? = some W.mf.ops.val := by rw [hfx]; exact hfunX
  have hsv : c.pB.ri.ctx.val ∉ X.prog.saved X.arch (T.st k).func := by rw [hfx]; exact pr.sv
  have un : BeamcProofs.RouteB.E2.Unent (X.prog.saved X.arch (T.st k).func) (T.st k) d.val ∨
      CutWalk.EndOp c.op := by rw [hfx]; exact hun
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ :=
    land_call (pin := pin) c c' hr pr.adv ok (ri _ _ _ _ hc hc') pr.pinned pr.spR pr.ctxR pr.lr good
      T.st T.ev k n hstep hfun hsv aN ha2 hctx hsp hen un (cont c hc)
  refine ⟨by rw [h2, hfx], h3, h4, h5, h6, ?_⟩
  rw [← hfx]; exact h7

/-- **P4's selection `TgtSel` from the producer's table**: below `E k` the walk's next step is
one more of the current call's (`staySel_of`), at `E k` it is another call's, reached from where
the current call leaves the walk (`moveSel_of`), and the machine lands there (`callLand_of`). `E`'s
truth to the walk (`same` / `diff`) and `callLand_of`'s premises are named premises, fixed with `E`
/ `W` / `B` at the top; `ok` is what certificate check 62 (`pinnedSafeB`) checks per op (no
`writesConfig` op, no local destination in `P`). -/
theorem tgtSel_of {World : Type} {X : CutWalk.CutCtx World} {W : CutWalk.SegCalls}
    {mabi : MachEv.Abi} {T : CutChecked.MTrace X mabi} {B : Nat → Prop} {E : Nat → Nat}
    {k k' : Nat × Nat} {evs} {ci : Usize} {s : opt_verify.seg.Segment} {choices : Slice U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {P : List Nat}
    (hop : T.hop B E k evs k')
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms s.steps.val W.arF (W.C ci))
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y')
    (hnx : y'.2.2.2.2 = true → y'.2.2.1.step ≠ opt_verify.seg.NONE)
    (same : k.2 < E k.1 → ∀ c c', W.C ci y.2.2.1.step.val = some c →
      W.C ci y'.2.2.1.step.val = some c' → c' = c)
    (diff : k.2 = E k.1 → ∀ c c', W.C ci y.2.2.1.step.val = some c →
      W.C ci y'.2.2.1.step.val = some c' → c' ≠ c)
    (ri : RiConst W ci)
    (prem : ∀ c, W.C ci y.2.2.1.step.val = some c → LandPrem X P c)
    (ok : ∀ (j : Nat) op, W.mf.ops.val[j]? = some op →
      BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
      ∀ d, BeamcProofs.Sim.F0.CertCheck.localDst op = some d → d ∉ P)
    (good : ∀ (c : SegprodTrace.Call W.mf W.sigs W.atoms) q, c.r = .Ok (.Goto q) →
      SegprodTrace.GotoStep X.arch mabi X.prog X.tbl X.runtime c q)
    (brun : ∀ c d n, W.C ci y.2.2.1.step.val = some c →
      AbsorbN W.mf W.sigs W.atoms ((T.st k.1).m.pc, d) c.entry n →
      (∀ j, k.1 < j → j ≤ k.1 + n → ¬ B j) ∧ B (k.1 + n + 1))
    (cont : ∀ c, W.C ci y.2.2.1.step.val = some c →
      (T.st k'.1).outcome = .running ∧ ((T.st k'.1).m.pc = 0 → c.sp'.val = 0))
    (pin : CutWalk.EntryPin) :
    CutWalk.TgtSel X W T E pin ci k k' y y' := by
  intro hr
  refine ⟨fun hlt => CutWalk.staySel_of I hi hr (hnx hr) (same hlt), fun heq => ?_⟩
  have ms := CutWalk.moveSel_of I hi hr (hnx hr) (diff heq)
  refine ⟨ms, ?_⟩
  rcases hop with ⟨hlt, -⟩ | ⟨-, -, hm⟩
  · omega
  · exact callLand_of hm ri prem ok good ms brun cont

end BeamcProofs.CertCheck.SegprodLand
