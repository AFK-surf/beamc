import BeamcProofs.Spec.FullSsaFrame
import BeamcProofs.Opt.FullPassSound.Licm.Budget

/-!
# A frame step does not read the reduction budget

Two runs of the same function whose processes differ only in `reds` (`SameProcess`) take the
same frame steps: the outcomes agree once the scheduler's yield events are erased and the budget
is forgotten (`FrameOut.observed`). The budget is read only by `charge`, whose trace is yield
events alone; primitives and BIFs never see it (`Licm.primitive_budget`).

This is what lets an unchanged function (`FunSim.refl`) sit next to certified ones, whose
processes agree only up to `reds` because the two sides run different numbers of `RedsCheck`.
-/

namespace BeamcProofs.Refine.FrameBudget

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Spec.FullSsa.Frame
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.FullPassSound.Licm (outcomeBudget primitive_budget)

variable {World : Type}

/-- A frame outcome with yield events erased and the budget forgotten. -/
def observed : FrameOut World → FrameOut World
  | .next tr frame pushed process => .next (eraseInternalEvents tr) frame pushed { process with reds := 0 }
  | .blocked tr frame pushed process =>
    .blocked (eraseInternalEvents tr) frame pushed { process with reds := 0 }
  | .ret tr values process => .ret (eraseInternalEvents tr) values { process with reds := 0 }
  | .raise tr exc process => .raise (eraseInternalEvents tr) exc { process with reds := 0 }
  | .final tr fin => .final (eraseInternalEvents tr) fin
  | .stuck => .stuck

/-- The state with another budget. -/
abbrev rb (s : State World) (b : Nat) : State World := { s with process := { s.process with reds := b } }

theorem observed_prepend (tr : Trace) (out : FrameOut World) :
    observed (out.prepend tr) = (observed out).prepend (eraseInternalEvents tr) := by
  cases out <;> simp [observed, FrameOut.prepend, eraseInternalEvents_append]

theorem erase_charge (slice reds cost : Nat) :
    eraseInternalEvents (Spec.charge slice reds cost).1 = [] := by
  unfold Spec.charge
  split <;> simp [yieldTrace, eraseInternalEvents]

theorem prepend_nil (out : FrameOut World) : out.prepend [] = out := by
  cases out <;> rfl

@[simp] theorem rb_process (s : State World) (b : Nat) :
    (rb s b).process = { s.process with reds := b } := rfl
@[simp] theorem rb_advance_frame (s : State World) (b : Nat) :
    (rb s b).advance.frame = s.advance.frame := rfl
@[simp] theorem rb_frame (s : State World) (b : Nat) : (rb s b).frame = s.frame := rfl
@[simp] theorem rb_stack (s : State World) (b : Nat) : (rb s b).stack = s.stack := rfl
@[simp] theorem rb_currentModule (s : State World) (b : Nat) :
    (rb s b).currentModule = s.currentModule := rfl
@[simp] theorem rb_mailbox (s : State World) (b : Nat) :
    (rb s b).process.mailbox = s.process.mailbox := rfl
@[simp] theorem rb_world (s : State World) (b : Nat) : (rb s b).process.world = s.process.world := rfl
@[simp] theorem rb_pid (s : State World) (b : Nat) : (rb s b).process.pid = s.process.pid := rfl

/-- Charging the state with another budget: the same state with the charged budget. -/
theorem charge_rb (runtime : Runtime World) (s : State World) (b cost : Nat) :
    (rb s b).charge runtime cost =
      ((Spec.charge runtime.sliceReds b cost).1, rb s (Spec.charge runtime.sliceReds b cost).2) := by
  show (match Spec.charge runtime.sliceReds b cost with
    | (tr, reds) => (tr, { (rb s b) with process := { (rb s b).process with reds } })) = _
  rcases Spec.charge runtime.sliceReds b cost with ⟨tr, r⟩
  rfl

theorem charge_s (runtime : Runtime World) (s : State World) (cost : Nat) :
    s.charge runtime cost =
      ((Spec.charge runtime.sliceReds s.process.reds cost).1,
        rb s (Spec.charge runtime.sliceReds s.process.reds cost).2) := by
  show (match Spec.charge runtime.sliceReds s.process.reds cost with
    | (tr, reds) => (tr, { s with process := { s.process with reds } })) = _
  rcases Spec.charge runtime.sliceReds s.process.reds cost with ⟨tr, r⟩
  rfl

/-- Split the first `match`/`if` and reduce the same one on the other side. -/
local macro "fsplit" : tactic => `(tactic| (split <;> try simp only [*]))

/-- Charge both sides, then close an `ofState` goal. -/
local macro "cfin" : tactic => `(tactic| (rw [charge_rb, charge_s]; dsimp only; (try simp only [observed, FrameOut.ofState, State.atPc, erase_charge, rb_frame, rb_currentModule]); first | done | rfl))

/-- Normalise both charges of a goal, then erase their (yield-only) traces. -/
local macro "charges" : tactic => `(tactic| (rw [charge_rb, charge_s]; dsimp only; try simp only [observed_prepend, erase_charge, prepend_nil, rb_frame, rb_currentModule]))

theorem unwindFrame_same {p q : Process World} (h : { p with reds := 0 } = { q with reds := 0 })
    (exc : Exception) (frame : Frame) :
    observed (unwindFrame p exc frame) = observed (unwindFrame q exc frame) := by
  unfold unwindFrame
  cases frame.handlers <;> simp only [observed, h]

theorem ofState_budget (tr : Trace) (s : State World) (b : Nat) :
    observed (FrameOut.ofState tr (rb s b)) = observed (FrameOut.ofState tr s) := rfl

theorem fJump_budget (runtime : Runtime World) (s : State World) (b target : Nat) :
    observed (fJump runtime (rb s b) target) = observed (fJump runtime s target) := by
  unfold fJump
  simp only [rb_frame]
  fsplit <;> first | rfl | cfin

theorem fReturnValues_budget (s : State World) (b : Nat) (values : List FullVal) :
    observed (fReturnValues (rb s b) values) = observed (fReturnValues s values) := rfl

theorem fEnterCall_budget (s : State World) (b : Nat) (point : Point) (args : List FullVal)
    (mode : CallMode) :
    observed (fEnterCall (rb s b) point args mode) = observed (fEnterCall s point args mode) := by
  unfold fEnterCall
  cases mode <;> rfl

theorem fCallLocal_budget (runtime : Runtime World) (s : State World) (b pc : Nat)
    (args : List FullVal) (mode : CallMode) :
    observed (fCallLocal runtime (rb s b) pc args mode) = observed (fCallLocal runtime s pc args mode) := by
  unfold fCallLocal
  charges
  exact (fEnterCall_budget _ _ _ _ _).trans (fEnterCall_budget _ _ _ _ _).symm

theorem fReturnCall_budget (s : State World) (b : Nat) (mode : CallMode) (val : FullVal) :
    observed (fReturnCall (rb s b) mode val) = observed (fReturnCall s mode val) := by
  unfold fReturnCall
  fsplit <;> rfl

theorem callBif_budget (runtime : Runtime World) (process : Process World) (b caller m n : Nat)
    (args : List FullVal) :
    runtime.callBif { process with reds := b } caller m n args =
      ((runtime.callBif process caller m n args).1,
        { (runtime.callBif process caller m n args).2.1 with reds := b },
        (runtime.callBif process caller m n args).2.2) := by
  rcases h : runtime.bifCall process caller m n args with ⟨o, w, t⟩
  rw [Runtime.callBif_of_bifStep (process := { process with reds := b }) h,
    Runtime.callBif_of_bifStep h]

theorem fInvokeResolved_budget (runtime : Runtime World) (exports : Exports) (s : State World)
    (b modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    observed (fInvokeResolved runtime exports (rb s b) modAtom funAtom args mode) =
      observed (fInvokeResolved runtime exports s modAtom funAtom args mode) := by
  unfold fInvokeResolved
  fsplit
  · exact fEnterCall_budget s b _ args mode
  · simp only [State.currentModule, callBif_budget, observed_prepend]
    congr 1
    fsplit
    · exact fReturnCall_budget { s with process := (runtime.callBif s.process _ _ _ args).2.1 } b _ _
    · exact unwindFrame_same (by rfl) _ _
  · exact unwindFrame_same (by rfl) _ _

theorem fEnterLocalFun_budget (runtime : Runtime World) (funs : FunEntries) (s : State World) (b : Nat) (funVal : FullVal)
    (modAtom index arity : Nat) (captures args : List FullVal) (mode : CallMode) :
    observed (fEnterLocalFun runtime funs (rb s b) funVal modAtom index arity captures args mode) =
      observed (fEnterLocalFun runtime funs s funVal modAtom index arity captures args mode) := by
  unfold fEnterLocalFun
  repeat' (first
    | rfl
    | exact unwindFrame_same (by rfl) _ _
    | exact fEnterCall_budget s b _ _ mode
    | fsplit)

theorem fInvokeExport_budget (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (b modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    observed (fInvokeExport runtime exports funs (rb s b) modAtom funAtom args mode) =
      observed (fInvokeExport runtime exports funs s modAtom funAtom args mode) := by
  unfold fInvokeExport
  split
  · cases unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      dsimp only
      rw [charge_rb, charge_s]
      dsimp only
      simp only [observed_prepend]
      simp only [fInvokeResolved_budget, erase_charge]
    | localFun funVal m index arity captures xs evs cost =>
      dsimp only
      rw [charge_rb, charge_s]
      dsimp only
      simp only [observed_prepend]
      simp only [fEnterLocalFun_budget, erase_charge]
    | raise exc evs cost =>
      dsimp only
      rw [charge_rb, charge_s]
      dsimp only
      simp only [observed_prepend, erase_charge]
      congr 2
      exact unwindFrame_same (by rfl) _ _
  · exact fInvokeResolved_budget runtime exports s b modAtom funAtom args mode

theorem fCallExt_budget (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (b modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    observed (fCallExt runtime exports funs (rb s b) modAtom funAtom args mode) =
      observed (fCallExt runtime exports funs s modAtom funAtom args mode) := by
  unfold fCallExt
  charges
  exact (fInvokeExport_budget _ _ _ _ _ _ _ _ _).trans (fInvokeExport_budget _ _ _ _ _ _ _ _ _).symm

theorem fApply_budget (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World) (b : Nat)
    (modVal funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    observed (fApply runtime exports funs (rb s b) modVal funVal args mode) =
      observed (fApply runtime exports funs s modVal funVal args mode) := by
  unfold fApply
  charges
  fsplit
  · simp only [observed_prepend, fInvokeExport_budget]
  · exact unwindFrame_same (by rfl) _ _

theorem fCallFun_budget (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (b : Nat) (funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    observed (fCallFun runtime exports funs (rb s b) funVal args mode) =
      observed (fCallFun runtime exports funs s funVal args mode) := by
  unfold fCallFun
  charges
  repeat' (first
    | rfl
    | exact unwindFrame_same (by rfl) _ _
    | exact (fEnterCall_budget _ _ _ _ _).trans (fEnterCall_budget _ _ _ _ _).symm
    | exact (fInvokeExport_budget _ _ _ _ _ _ _ _ _).trans (fInvokeExport_budget _ _ _ _ _ _ _ _ _).symm
    | (simp only [observed_prepend]; congr 1)
    | fsplit)

theorem fWaitTimeout_budget (runtime : Runtime World) (s : State World) (b resume : Nat)
    (timeout : FullVal) :
    observed (fWaitTimeout runtime (rb s b) resume timeout) =
      observed (fWaitTimeout runtime s resume timeout) := by
  unfold fWaitTimeout
  dsimp only
  fsplit
  · exact unwindFrame_same (by rfl) _ _
  · rename_i duration _
    fsplit
    · rfl
    · rw [show runtime.waitIn (rb s b).process duration = _ from
        Runtime.waitIn_setReds runtime s.process b duration]
      cases runtime.waitIn s.process duration with
      | arrived process =>
        simp only [WaitResult.map, observed_prepend]
        exact congrArg (fun o => FrameOut.prepend _ o) (fJump_budget runtime { s with process } b resume)
      | timedOut process => rfl
      | blocked process => rfl

/-- `ExtPrim.eval` does not read the budget either. -/
theorem extPrim_budget (runtime : Runtime World) (caller : Nat) (process : Process World) (b : Nat) :
    ∀ (op : ExtPrim) (args : List FullVal),
      op.eval runtime caller { process with reds := b } args =
        outcomeBudget b (op.eval runtime caller process args) := by
  intro op
  induction op with
  | reference op => intro args; exact primitive_budget runtime caller process b op args
  | test op boxed =>
    intro args
    simp only [ExtPrim.eval, primitive_budget]
    cases op.eval runtime caller process args <;> rfl
  | boxBool inner ih =>
    intro args
    simp only [ExtPrim.eval, ih]
    cases h : inner.eval runtime caller process args with
    | values defs next events =>
      simp only [outcomeBudget]
      fsplit <;> simp_all [outcomeBudget]
    | failed exc next events => rfl
    | malformed => rfl
  | _ =>
    intro args
    unfold ExtPrim.eval
    repeat' (first | rfl | contradiction | exact primitive_budget runtime caller process b _ _ | fsplit)

theorem fExecPrim_budget (runtime : Runtime World) (s : State World) (b : Nat) (block : PrimBlock) :
    observed (fExecPrim runtime (rb s b) block) = observed (fExecPrim runtime s block) := by
  unfold fExecPrim
  simp only [State.currentModule, rb_frame]
  fsplit <;> try rfl
  rw [primitive_budget runtime _ s.process b]
  cases block.op.eval runtime s.frame.point.modAtom s.process _ with
  | malformed => rfl
  | values defs process tr =>
    simp only [outcomeBudget]
    fsplit <;> try rfl
  | failed exc process tr =>
    simp only [outcomeBudget, observed_prepend]
    congr 1
    fsplit <;> first
      | exact fJump_budget runtime { s with process } b _
      | exact unwindFrame_same (by rfl) _ _

theorem fExecEdge_budget (runtime : Runtime World) (s : State World) (b : Nat) (edge : Edge) :
    observed (fExecEdge runtime (rb s b) edge) = observed (fExecEdge runtime s edge) := by
  unfold fExecEdge
  simp only [rb_frame]
  fsplit <;> first | rfl | exact fJump_budget runtime (s.withRegs _) b edge.target

theorem fPopHandler_budget (s : State World) (b slot : Nat) (kind : HandlerKind) :
    observed (fPopHandler (rb s b) slot kind) = observed (fPopHandler s slot kind) := by
  unfold fPopHandler
  simp only [rb_frame]
  repeat' (first | rfl | fsplit)

theorem fTryCase_budget (s : State World) (b slot : Nat) :
    observed (fTryCase (rb s b) slot) = observed (fTryCase s slot) := by
  unfold fTryCase
  simp only [rb_frame]
  repeat' (first | rfl | fsplit)

theorem fCatchEnd_budget (runtime : Runtime World) (s : State World) (b slot : Nat) :
    observed (fCatchEnd runtime (rb s b) slot) = observed (fCatchEnd runtime s slot) := by
  unfold fCatchEnd
  simp only [rb_frame]
  fsplit
  · repeat' (first | rfl | fsplit)
  · exact fPopHandler_budget s b slot _

theorem fExecTerm_budget (runtime : Runtime World) (p : Program) (s : State World) (b : Nat)
    (term : Term) :
    observed (fExecTerm runtime p (rb s b) term) = observed (fExecTerm runtime p s term) := by
  cases term <;> simp only [fExecTerm, rb_frame, rb_currentModule]
  case branch => exact fJump_budget runtime s b _
  case condBr => fsplit <;> first | rfl | exact fExecEdge_budget runtime s b _
  case installHandler => rfl
  case removeTry => exact fPopHandler_budget s b _ _
  case landingPad => exact fTryCase_budget s b _
  case raiseTryClause => fsplit <;> first | rfl | exact unwindFrame_same (by rfl) _ _
  case finishCatch => exact fCatchEnd_budget runtime s b _
  case throwException => fsplit <;> first | rfl | exact unwindFrame_same (by rfl) _ _
  case callDirect => fsplit <;> first | rfl | exact fCallLocal_budget runtime s b _ _ _
  case reenterLocal => fsplit <;> first | rfl | cfin
  case callWorker =>
    repeat' (first | rfl | exact fCallLocal_budget runtime s b _ _ _ | fsplit)
  case callImport => fsplit <;> first | rfl | exact fCallExt_budget runtime _ _ s b _ _ _ _
  case callClosure => fsplit <;> first | rfl | exact fCallFun_budget runtime _ _ s b _ _ _
  case callApply => fsplit <;> first | rfl | exact fApply_budget runtime _ _ s b _ _ _ _
  case recvWait => fsplit <;> first | rfl | exact fWaitTimeout_budget runtime s b _ _
  case recvWaitForever => exact fWaitTimeout_budget runtime s b _ _
  case checkReductions =>
    charges
    simp only [observed, FrameOut.ofState, erase_charge]
    rfl
  case ret => fsplit <;> rfl
  case retMany => fsplit <;> rfl

/-- Processes equal up to the budget: one is the other with its own budget. -/
theorem same_rb {p q : Process World} (h : { p with reds := 0 } = { q with reds := 0 }) :
    p = { q with reds := p.reds } := by
  cases p; cases q
  cases h
  rfl

/-- A budget-blind frame computation gives the same observed outcome on states whose processes
agree up to the budget. -/
theorem of_same {F : State World → FrameOut World}
    (hF : ∀ s b, observed (F (rb s b)) = observed (F s)) {frame : Frame} {stack : List Continuation}
    {p q : Process World} (h : { p with reds := 0 } = { q with reds := 0 }) :
    observed (F ⟨frame, stack, p⟩) = observed (F ⟨frame, stack, q⟩) := by
  have e : observed (F ⟨frame, stack, { q with reds := p.reds }⟩) = observed (F ⟨frame, stack, q⟩) :=
    hF ⟨frame, stack, q⟩ p.reds
  rw [← same_rb h] at e
  exact e

theorem fExecExtPrimitive_budget (runtime : Runtime World) (s : State World) (b : Nat)
    (op : ExtPrim) (args : List Operand) (writes : List Nat)
    (fail : State World → Exception → FrameOut World)
    (hfail : ∀ (p q : Process World) exc, { p with reds := 0 } = { q with reds := 0 } →
      observed (fail { s with process := p } exc) = observed (fail { s with process := q } exc)) :
    observed (fExecExtPrimitive runtime (rb s b) op args writes fail) =
      observed (fExecExtPrimitive runtime s op args writes fail) := by
  unfold fExecExtPrimitive
  simp only [State.currentModule, rb_frame]
  fsplit <;> try rfl
  rw [extPrim_budget runtime _ s.process b]
  cases op.eval runtime s.frame.point.modAtom s.process _ with
  | malformed => rfl
  | values defs process tr =>
    simp only [outcomeBudget]
    fsplit <;> try rfl
  | failed exc process tr =>
    simp only [outcomeBudget, observed_prepend]
    congr 1
    exact hfail _ _ exc (by rfl)

theorem finish_ret (handler : Handler) (t₁ t₂ : Trace) (values : List FullVal)
    (p₁ p₂ : Process World) (ht : eraseInternalEvents t₁ = eraseInternalEvents t₂) :
    observed (fFinishCaughtCall handler (.ret t₁ values p₁)) =
      observed (fFinishCaughtCall handler (.ret t₂ values p₂)) := by
  rcases values with _ | ⟨v, _ | ⟨w, rest⟩⟩ <;>
    simp [fFinishCaughtCall, FrameOut.resume, pre_eq, returnInto, TracedStep.prepend, observed,
      eraseInternalEvents_append, ht]

theorem finish_same (handler : Handler) {i j : FrameOut World} (h : observed i = observed j) :
    observed (fFinishCaughtCall handler i) = observed (fFinishCaughtCall handler j) := by
  cases i <;> cases j <;> simp only [observed, reduceCtorEq, FrameOut.next.injEq,
    FrameOut.blocked.injEq, FrameOut.ret.injEq, FrameOut.raise.injEq, FrameOut.final.injEq] at h
  all_goals first
    | rfl
    | (obtain ⟨ht, rfl, rfl, hp⟩ := h
       simp only [fFinishCaughtCall, FrameOut.resume, observed, ht, hp]; done)
    | (obtain ⟨ht, rfl⟩ := h
       simp only [fFinishCaughtCall, FrameOut.resume, observed, ht]; done)
    | (obtain ⟨ht, rfl, -⟩ := h
       simp [fFinishCaughtCall, FrameOut.resume, pre_eq, unwindCallers, TracedStep.prepend, observed,
         eraseInternalEvents_append, ht]; done)
    | (obtain ⟨ht, rfl, -⟩ := h
       exact finish_ret _ _ _ _ _ _ ht)

@[simp] theorem waitExpires_rb (runtime : Runtime World) (s : State World) (b : Nat) (v : FullVal) :
    waitExpires runtime (rb s b) v = waitExpires runtime s v := by
  unfold waitExpires
  rcases timeoutValue runtime v with _ | _ | ticks
  · rfl
  · rfl
  · dsimp only
    rw [show runtime.waitIn (rb s b).process (some ticks) = _ from
      Runtime.waitIn_setReds runtime s.process b (some ticks)]
    cases runtime.waitIn s.process (some ticks) <;> rfl

theorem fExecWait_budget (runtime : Runtime World) (s : State World) (b : Nat) (value : FullVal)
    (timedOut : Option Nat) (resume : Edge) :
    observed (fExecWait runtime (rb s b) value timedOut resume) =
      observed (fExecWait runtime s value timedOut resume) := by
  unfold fExecWait
  have hw := fWaitTimeout_budget runtime s b s.advance.frame.point.pc value
  have hx : waitExpires runtime (rb s b) value = waitExpires runtime s value := waitExpires_rb runtime s b value
  have hpc : (rb s b).advance.frame.point.pc = s.advance.frame.point.pc := rfl
  rw [hx, hpc]
  generalize fWaitTimeout runtime (rb s b) s.advance.frame.point.pc value = o1 at hw ⊢
  generalize fWaitTimeout runtime s s.advance.frame.point.pc value = o2 at hw ⊢
  cases o1 <;> cases o2 <;> (try dsimp only) <;>
    first
    | exact hw
    | (simp only [observed, reduceCtorEq] at hw; done)
    | skip
  case next.next =>
    simp only [observed, FrameOut.next.injEq] at hw
    obtain ⟨ht, rfl, -, hp⟩ := hw
    repeat' (first
      | (simp only [observed, FrameOut.ofState, State.atPc, ht, hp]; done)
      | (simp only [observed_prepend, ht]
         exact congrArg _ (of_same (F := fun st => fExecEdge runtime st resume)
           (fun s b => fExecEdge_budget runtime s b resume) hp))
      | fsplit)

theorem fExecExt_budget (runtime : Runtime World) (p : Program) (s : State World) (b : Nat)
    (block : ExtBlock) :
    observed (fExecExt runtime p (rb s b) block) = observed (fExecExt runtime p s block) := by
  cases block <;> simp only [fExecExt, rb_frame]
  case primitive op args writes failure =>
    refine fExecExtPrimitive_budget runtime s b op args writes _ ?_
    intro p q exc h
    cases failure with
    | some target =>
      exact of_same (F := fun st => fJump runtime st target) (fun s b => fJump_budget runtime s b target) h
    | none => exact unwindFrame_same h _ _
  case caughtPrimitive op args writes handler =>
    refine fExecExtPrimitive_budget runtime s b op args writes _ ?_
    intro p q exc h
    simp only [fExceptionEdge, observed, FrameOut.ofState, State.atPc, h]
  case caughtCall call handler =>
    fsplit <;> first
      | rfl
      | exact finish_same _ (fExecTerm_budget runtime p { s with frame := _, stack := [] } b call)
  case select => repeat' (first | rfl | exact fExecEdge_budget runtime s b _ | fsplit)
  case recvPeek =>
    simp only [rb_process, Runtime.lookIn_setReds]
    rfl
  case recvWait => repeat' (first | rfl | exact fExecWait_budget runtime s b _ _ _ | fsplit)
  case recvWaitForever => exact fExecWait_budget runtime s b _ _ _
  case nifStart =>
    try simp only [rb_world]
    repeat' (first | rfl | exact fApply_budget runtime nifExports nifFuns s b _ _ _ _ | fsplit)
  case landing => repeat' (first | rfl | fsplit)

theorem fExec_budget (runtime : Runtime World) (p : Program) (s : State World) (b : Nat)
    (block : Block) :
    observed (fExec runtime p (rb s b) block) = observed (fExec runtime p s block) := by
  cases block with
  | prim block => exact fExecPrim_budget runtime s b block
  | control term => exact fExecTerm_budget runtime p s b term
  | ext block => exact fExecExt_budget runtime p s b block

/-- **A frame step does not read the budget**: processes equal up to `reds` give the same
observed outcome. -/
theorem frameStep_same (runtime : Runtime World) (p : Program) (frame : Frame)
    {π₁ π₂ : Process World} (h : { π₁ with reds := 0 } = { π₂ with reds := 0 }) :
    observed (frameStep runtime p frame π₁) = observed (frameStep runtime p frame π₂) := by
  unfold frameStep
  fsplit <;> first
    | rfl
    | exact of_same (F := fun st => fExec runtime p st _) (fun s b => fExec_budget runtime p s b _) h

end BeamcProofs.Refine.FrameBudget
