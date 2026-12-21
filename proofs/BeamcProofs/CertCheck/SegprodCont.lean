import BeamcProofs.CertCheck.SegprodAbsorbStep

/-!
# The landing premise `cont` of `macro_run` (E2-SEGSOUND-PREMISES (5), P4)

`macro_run` (SegprodAbsorbStep) takes `cont` at its landing state: the machine still runs, and it
lands at op `0` only at offset `0` (`edge_offset`, block `0`). Both halves come from the machine
semantics here, not from the walk:

* **running**: every `MachEvStep` edge starts from a running state (`MachEvStep.running`), so a
  trajectory with a step after the landing gives it (`macro_run_next`, `step` up to `n + 1`); a run
  cut at the landing state gives it to `macro_run_lands` directly (`run`).
* **op 0**: only a jump, a call, a tail call, a runtime call (a `restart` row) or a return lands at
  op `0` (`MachEvStep.land_zero`); every other op advances the pc (`adv`) or stops. So for any
  other op the offset condition is vacuous, and `macro_run_lands` keeps only `LandsZero c.op`
  ops in its premise (`land`): the jumps (`Jmp` / `Jcc`) and the calls, which a silent walk step
  does not end in (`CUT-P-BARRIER`), given by the consumer (#1989).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.MachStepEffect
open BeamcProofs.RouteB.Checker.PProp

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W}

/-- **Every edge starts running.** -/
theorem MachEvStep.running {s s' : BeamcProofs.Sim.MachEv.State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') : s.outcome = .running := by
  cases h <;> assumption

/-- The ops whose machine step may land at op `0`: the jumps, the calls and tail calls (a
function's entry), the runtime calls (a `restart` row) and `Ret` (a frame's return op). -/
def LandsZero : beamc_core.mach.MachOp → Prop
  | .Jmp _ | .Jcc _ _ | .TailJmpInd _ | .TailJmpFunc _ | .CallFunc _ _ | .CallInd _ _
  | .CallRt _ _ | .GrowStack _ | .Ret => True
  | _ => False

/-- **A local step lands at op `0` only by a jump.** -/
theorem MachStep.land_zero {ops : List beamc_core.mach.MachOp} {m m' : MState}
    (h : MachStep ops m m') (hz : m'.pc = 0) :
    ∃ op, ops[m.pc]? = some op ∧ LandsZero op := by
  cases h
  case jmp hop _ => exact ⟨_, hop, trivial⟩
  case jccTaken hop _ _ => exact ⟨_, hop, trivial⟩
  all_goals simp [MState.adv] at hz

/-- **A running landing at op `0`** follows an op of `LandsZero`: every other edge advances the
pc or stops the machine. -/
theorem MachEvStep.land_zero {s s' : BeamcProofs.Sim.MachEv.State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (hz : s'.m.pc = 0)
    (hrun : s'.outcome = .running) :
    ∃ op, prog.opAt s.func s.m.pc = some op ∧ LandsZero op := by
  cases h
  case localOp ops m' _ hf ms _ =>
    obtain ⟨op, hop, hl⟩ := MachStep.land_zero ms hz
    exact ⟨op, by simp [Prog.opAt, hf, hop], hl⟩
  case rtCall c _ hc _ _ =>
    unfold AbiTable.calleeAt at hc
    revert hc
    cases hop : prog.opAt s.func s.m.pc with
    | none => intro hc; cases hc
    | some op =>
      intro hc
      refine ⟨op, rfl, ?_⟩
      cases op <;> first | trivial | simp at hc
  case callFunc hop _ _ _ _ => exact ⟨_, hop, trivial⟩
  case callInd hop _ _ _ _ _ => exact ⟨_, hop, trivial⟩
  case ret hop _ _ _ _ => exact ⟨_, hop, trivial⟩
  case retTop => simp at hrun
  case tailFunc hop _ _ _ => exact ⟨_, hop, trivial⟩
  case tailInd hop _ _ _ _ => exact ⟨_, hop, trivial⟩
  case xret hop _ _ _ _ _ => exact ⟨_, hop, trivial⟩
  case xretTop => simp at hrun
  case callXret hop _ _ _ _ _ => exact ⟨_, hop, trivial⟩
  case frameNop => simp [MState.adv] at hz
  case frameEnter post =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := post
    simp [hpc] at hz
  case frameExit post =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := post
    simp [hpc] at hz
  case trap => simp at hrun
  case jumpTable hop _ _ _ _ _ _ => exact ⟨_, hop, trivial⟩

/-- **`cont` from `running`**: at the landing state of op `op` (the op at `s`), a running landing
at op `0` needs `LandsZero op` (`land`, for those ops only). -/
theorem cont_of_run {s s' : BeamcProofs.Sim.MachEv.State W} {tr : Trace} {op : beamc_core.mach.MachOp}
    {d' : Int} (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some op) (hrun : s'.outcome = .running)
    (land : LandsZero op → s'.m.pc = 0 → d' = 0) :
    s'.outcome = .running ∧ (s'.m.pc = 0 → d' = 0) := by
  refine ⟨hrun, fun hz => land ?_ hz⟩
  obtain ⟨op', hop', hl⟩ := MachEvStep.land_zero h hz hrun
  rw [hop] at hop'
  cases hop'
  exact hl

/-- **`cont` from the trajectory**: a next step gives `running` (`MachEvStep.running`). -/
theorem cont_of_next {s s' : BeamcProofs.Sim.MachEv.State W} {tr : Trace} {op : beamc_core.mach.MachOp}
    {d' : Int} (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some op)
    (nxt : ∃ tr' s'', MachEvStep arch abi prog tbl runtime s' tr' s'')
    (land : LandsZero op → s'.m.pc = 0 → d' = 0) :
    s'.outcome = .running ∧ (s'.m.pc = 0 → d' = 0) := by
  obtain ⟨_, _, hn⟩ := nxt
  exact cont_of_run h hop (MachEvStep.running hn) land

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- **`macro_run` without `cont`** (E2-SEGSOUND-PREMISES (5)): the landing state's `running`
(`run`) and its offset at op `0` only for an op of `LandsZero` (`land`: a jump or a call, which
the consumer gives or excludes; vacuous for every other op). `macro_run_next` takes the
trajectory's next step for `run` instead. -/
theorem macro_run_lands {d : I64} {n : Nat} (c : Call mf sigs atoms) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o)
    (st : Nat → BeamcProofs.Sim.MachEv.State W) (ev : Nat → Trace) (k : Nat)
    (step : ∀ j, j ≤ n → MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : AbsorbS arch abi prog tbl runtime mf sigs atoms ((st k).m.pc, d) c.entry n)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st k) d.val)
    {saved : List Nat} (un : BeamcProofs.RouteB.E2.Unent saved (st k) d.val)
    (nX : ∀ f, c.op ≠ .FrameExit f) (nRet : c.op ≠ .Ret) (nT : ∀ r, c.op ≠ .TailJmpInd r)
    (run : (st (k + n + 1)).outcome = .running)
    (land : LandsZero c.op → (st (k + n + 1)).m.pc = 0 → c.sp'.val = 0) :
    (∀ j < n, ev (k + j) = []) ∧ d = c.sp ∧
      (st (k + n)).m.pc = c.pos.val ∧ (st (k + n)).func = (st k).func ∧
      BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n + 1)) c.sp'.val ∧
      BeamcProofs.RouteB.E2.Unent saved (st (k + n + 1)) c.sp'.val := by
  obtain ⟨-, -, hst⟩ := absorb_run a st ev k (fun j hj => step j (by omega)) hfun rfl
  have hfunN : prog.funcs[(st (k + n)).func]? = some mf.ops.val := by rw [hst]; exact hfun
  have hpcN : (st (k + n)).m.pc = c.pos.val := by rw [hst]; rfl
  have hop := call_opAt c hfunN hpcN
  have cont := cont_of_run (step n le_rfl) hop run land
  exact macro_run c hr st ev k step hfun a inv un nX nRet nT cont

/-- **`macro_run_lands` along a trajectory that runs on** past the landing (`step` up to
`n + 1`): the next step gives `running`. For a run cut at the landing state, `macro_run_lands`
takes `running` directly. -/
theorem macro_run_next {d : I64} {n : Nat} (c : Call mf sigs atoms) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o)
    (st : Nat → BeamcProofs.Sim.MachEv.State W) (ev : Nat → Trace) (k : Nat)
    (step : ∀ j, j ≤ n + 1 →
      MachEvStep arch abi prog tbl runtime (st (k + j)) (ev (k + j)) (st (k + j + 1)))
    (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : AbsorbS arch abi prog tbl runtime mf sigs atoms ((st k).m.pc, d) c.entry n)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st k) d.val)
    {saved : List Nat} (un : BeamcProofs.RouteB.E2.Unent saved (st k) d.val)
    (nX : ∀ f, c.op ≠ .FrameExit f) (nRet : c.op ≠ .Ret) (nT : ∀ r, c.op ≠ .TailJmpInd r)
    (land : LandsZero c.op → (st (k + n + 1)).m.pc = 0 → c.sp'.val = 0) :
    (∀ j < n, ev (k + j) = []) ∧ d = c.sp ∧
      (st (k + n)).m.pc = c.pos.val ∧ (st (k + n)).func = (st k).func ∧
      BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n + 1)) c.sp'.val ∧
      BeamcProofs.RouteB.E2.Unent saved (st (k + n + 1)) c.sp'.val := by
  have h1 := step (n + 1) le_rfl
  rw [← Nat.add_assoc] at h1
  exact macro_run_lands c hr st ev k (fun j hj => step j (by omega)) hfun a inv un nX nRet nT
    (MachEvStep.running h1) land

end BeamcProofs.CertCheck.SegprodTrace
