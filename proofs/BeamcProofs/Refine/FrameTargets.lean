import BeamcProofs.Spec.FullSsaFrame

/-!
# Where a frame step lands

One frame step either continues in the same module at a target of the row it ran (or at a
landing of a handler the frame holds), keeping only handlers among those, or enters a callee
with no handlers, after saving callers that resume at targets of the row. `frameStep_lands`
states this for every row, with the row's static targets (`localTargets`), call targets
(`callTargets`) and the program's export and closure entries as parameters.

`FunSim.refl` needs it (`closed`): an unchanged function whose row targets all lie in it, run
from a frame whose handlers land in it, stays in it or enters a callee.
-/

namespace BeamcProofs.Refine.FrameTargets

open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Spec.FullSsa.Frame

variable {World : Type}

/-- The handler landings a frame holds lie in `P`. -/
def FrameIn (P : Nat → Prop) (fr : Frame) : Prop :=
  (∀ h ∈ fr.handlers, P h.target) ∧ ∀ h e, fr.caught = some (h, e) → P h.target

/-- A frame in module `m` at a PC in `P`, holding handlers that land in `P`. -/
def LocalAt (P : Nat → Prop) (m : Nat) (fr : Frame) : Prop :=
  fr.point.modAtom = m ∧ P fr.point.pc ∧ FrameIn P fr

/-- A saved caller that resumes (or catches) in `P`. -/
def ContIn (P : Nat → Prop) (m : Nat) (c : Continuation) : Prop :=
  LocalAt P m c.frame ∧ ∀ h, c.callHandler = some h → P h.target

/-- A frame outcome that stays local, or enters a callee (`C`) with no handlers after saving
callers that resume locally. -/
def Lands (P : Nat → Prop) (m : Nat) (C : Point → Prop) : FrameOut World → Prop
  | .next _ fr pu _ =>
    (pu = [] ∧ LocalAt P m fr) ∨ (fr.handlers = [] ∧ fr.caught = none ∧ C fr.point ∧ ∀ c ∈ pu, ContIn P m c)
  | .blocked _ fr pu _ =>
    (pu = [] ∧ LocalAt P m fr) ∨ (fr.handlers = [] ∧ fr.caught = none ∧ C fr.point ∧ ∀ c ∈ pu, ContIn P m c)
  | _ => True

/-- The static targets of a control row. -/
def termTargets (pc : Nat) : Term → List Nat
  | .branch t => [t]
  | .condBr _ yes no => [yes.target, no.target]
  | .installHandler _ t _ => [pc + 1, t]
  | .removeTry _ | .landingPad _ | .finishCatch _ | .checkReductions _ => [pc + 1]
  | .reenterLocal t _ => [t]
  | .callDirect .. | .callWorker .. | .callImport .. | .callClosure .. | .callApply .. => [pc + 1]
  | .recvWait r _ | .recvWaitForever r => [pc + 1, r]
  | _ => []

/-- The static targets of a row in its own module. -/
def localTargets (pc : Nat) : Block → List Nat
  | .prim b => (pc + 1) :: b.failBlock.toList
  | .control t => termTargets pc t
  | .ext b => b.targets pc

/-- The local entries a call term names. -/
def termCalls : Term → List Nat
  | .callDirect t _ _ | .callWorker t _ _ _ => [t]
  | _ => []

/-- The local entries a row calls. -/
def callTargets : Block → List Nat
  | .control t => termCalls t
  | .ext (.caughtCall t _) => termCalls t
  | _ => []

variable {P : Nat → Prop} {m : Nat} {C : Point → Prop}

theorem lands_prepend {x : FrameOut World} (tr : Trace) (h : Lands P m C x) :
    Lands P m C (x.prepend tr) := by
  cases x <;> exact h

theorem lands_ofState {s : State World} (tr : Trace) (h : LocalAt P m s.frame) :
    Lands P m C (FrameOut.ofState tr s) :=
  .inl ⟨rfl, h⟩

theorem localAt_atPc {s : State World} {t : Nat} (mod : s.frame.point.modAtom = m)
    (fin : FrameIn P s.frame) (ht : P t) : LocalAt P m (s.atPc t).frame :=
  ⟨mod, ht, fin⟩

theorem lands_fJump (runtime : Runtime World) {s : State World} {t : Nat}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame) (ht : P t) :
    Lands P m C (fJump runtime s t) := by
  unfold fJump
  split
  · exact lands_ofState _ (localAt_atPc mod fin ht)
  · exact lands_ofState _ (localAt_atPc mod fin ht)

theorem lands_unwind (process : Process World) (exc : Exception) {frame : Frame}
    (mod : frame.point.modAtom = m) (fin : FrameIn P frame) :
    Lands P m C (unwindFrame process exc frame) := by
  unfold unwindFrame
  split
  · rename_i handler handlers hh
    refine .inl ⟨rfl, mod, fin.1 handler (by simp [hh]), ?_, ?_⟩
    · intro h member
      exact fin.1 h (by simp [hh, member])
    · intro h e caught
      simp only [Option.some.injEq, Prod.mk.injEq] at caught
      obtain ⟨rfl, -⟩ := caught
      exact fin.1 _ (by simp [hh])
  · trivial

theorem lands_enterCall {s : State World} {point : Point} {args : List FullVal} {mode : CallMode}
    (callee : C point) (caller : LocalAt P m s.advance.frame) :
    Lands P m C (fEnterCall s point args mode) := by
  unfold fEnterCall
  refine .inr ⟨rfl, rfl, callee, ?_⟩
  intro c hc
  cases mode <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;> subst hc <;>
    exact ⟨caller, fun h hh => by cases hh⟩

theorem lands_returnCall {s : State World} {mode : CallMode} {val : FullVal}
    (caller : LocalAt P m s.advance.frame) : Lands P m C (fReturnCall s mode val) := by
  unfold fReturnCall
  split
  · trivial
  · exact lands_ofState _ caller
  · exact lands_ofState _ caller
  · trivial

/-- The program's export and closure entries are callees. -/
structure Entries (C : Point → Prop) (p : Program) : Prop where
  exports : ∀ m n a pc, p.exports m n a = .function pc → C ⟨m, pc⟩
  funs : ∀ m i e, p.funs m i = some e → C ⟨m, e.pc⟩

theorem lands_invokeExport (runtime : Runtime World) {p : Program} (entries : Entries C p)
    {s : State World} {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (caller : LocalAt P m s.advance.frame) :
    Lands P m C (fInvokeExport runtime p.exports s modAtom funAtom args mode) := by
  unfold fInvokeExport
  split
  · rename_i pc hpc
    exact lands_enterCall (entries.exports _ _ _ _ hpc) caller
  · apply lands_prepend
    split
    · exact lands_returnCall caller
    · exact lands_unwind _ _ mod fin
  · exact lands_unwind _ _ mod fin

theorem lands_mono {C' : Point → Prop} (weaker : ∀ pt, C pt → C' pt) {x : FrameOut World}
    (h : Lands P m C x) : Lands P m C' x := by
  cases x with
  | next tr fr pu π =>
    rcases h with h | ⟨a, b, c, d⟩
    · exact .inl h
    · exact .inr ⟨a, b, weaker _ c, d⟩
  | blocked tr fr pu π =>
    rcases h with h | ⟨a, b, c, d⟩
    · exact .inl h
    · exact .inr ⟨a, b, weaker _ c, d⟩
  | _ => trivial

theorem lands_callLocal (runtime : Runtime World) {s : State World} {pc : Nat}
    {args : List FullVal} {mode : CallMode} (callee : C ⟨s.frame.point.modAtom, pc⟩)
    (caller : LocalAt P m s.advance.frame) : Lands P m C (fCallLocal runtime s pc args mode) := by
  unfold fCallLocal State.charge
  dsimp only
  exact lands_prepend _ (lands_enterCall callee caller)

theorem lands_callExt (runtime : Runtime World) {p : Program} (entries : Entries C p)
    {s : State World} {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (caller : LocalAt P m s.advance.frame) :
    Lands P m C (fCallExt runtime p.exports s modAtom funAtom args mode) := by
  unfold fCallExt State.charge
  dsimp only
  exact lands_prepend _ (lands_invokeExport runtime entries mod fin caller)

theorem lands_apply (runtime : Runtime World) {p : Program} (entries : Entries C p)
    {s : State World} {modVal funVal : FullVal} {args : List FullVal} {mode : CallMode}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (caller : LocalAt P m s.advance.frame) :
    Lands P m C (fApply runtime p.exports s modVal funVal args mode) := by
  unfold fApply State.charge
  dsimp only
  apply lands_prepend
  split
  · exact lands_prepend _ (lands_invokeExport runtime entries mod fin caller)
  · exact lands_unwind _ _ mod fin

theorem lands_callFun (runtime : Runtime World) {p : Program} (entries : Entries C p)
    {s : State World} {funVal : FullVal} {args : List FullVal} {mode : CallMode}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (caller : LocalAt P m s.advance.frame) :
    Lands P m C (fCallFun runtime p.exports p.funs s funVal args mode) := by
  unfold fCallFun State.charge
  dsimp only
  apply lands_prepend
  split
  · apply lands_prepend
    split
    · split
      · exact lands_unwind _ _ mod fin
      · split
        · rename_i entry found
          split
          · exact lands_enterCall (entries.funs _ _ _ found) caller
          · trivial
        · trivial
    · split
      · exact lands_invokeExport runtime entries mod fin caller
      · exact lands_unwind _ _ mod fin
    · trivial
  · exact lands_unwind _ _ mod fin

theorem lands_waitTimeout (runtime : Runtime World) {s : State World} {resume : Nat}
    {timeout : FullVal} (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (hpc : P s.frame.point.pc) (hnext : P (s.frame.point.pc + 1)) (hres : P resume) :
    Lands P m C (fWaitTimeout runtime s resume timeout) := by
  unfold fWaitTimeout
  repeat' (first | split | dsimp only)
  all_goals first
    | trivial
    | exact lands_unwind _ _ mod fin
    | exact lands_fJump _ mod fin hres
    | exact lands_prepend _ (lands_fJump _ mod fin hres)
    | exact lands_ofState _ ⟨mod, hnext, fin⟩
    | exact .inl ⟨rfl, mod, hpc, fin⟩

theorem lands_execPrim (runtime : Runtime World) {s : State World} {b : PrimBlock}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (hnext : P (s.frame.point.pc + 1)) (hfail : ∀ t ∈ b.failBlock.toList, P t) :
    Lands P m C (fExecPrim runtime s b) := by
  unfold fExecPrim
  repeat' (first | split | (dsimp only; done) | dsimp only)
  all_goals first
    | trivial
    | exact lands_ofState _ ⟨mod, hnext, fin⟩
    | exact lands_prepend _ (lands_fJump _ mod fin (hfail _ (by simp [*])))
    | exact lands_fJump _ mod fin (hfail _ (by simp [*]))
    | exact lands_prepend _ (lands_unwind _ _ mod fin)
    | exact lands_unwind _ _ mod fin

theorem lands_execEdge (runtime : Runtime World) {s : State World} {e : Edge}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame) (ht : P e.target) :
    Lands P m C (fExecEdge runtime s e) := by
  unfold fExecEdge
  split
  · trivial
  · exact lands_fJump _ mod fin ht

theorem lands_pushHandler {s : State World} {slot target : Nat} {kind : HandlerKind}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (hnext : P (s.frame.point.pc + 1)) (ht : P target) :
    Lands P m C (fPushHandler s slot target kind) := by
  unfold fPushHandler
  refine lands_ofState _ ⟨mod, hnext, ?_, fin.2⟩
  intro h hh
  simp only [State.advance, State.atPc, List.mem_cons] at hh
  rcases hh with rfl | hh
  · exact ht
  · exact fin.1 h hh

theorem lands_popHandler {s : State World} {slot : Nat} {kind : HandlerKind}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (hnext : P (s.frame.point.pc + 1)) : Lands P m C (fPopHandler s slot kind) := by
  unfold fPopHandler
  split
  · rename_i handler rest hh
    split
    · refine lands_ofState _ ⟨mod, hnext, fun h member => fin.1 h ?_, fin.2⟩
      rw [hh]
      exact List.mem_cons_of_mem _ member
    · trivial
  · trivial

theorem lands_tryCase {s : State World} {slot : Nat}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (hnext : P (s.frame.point.pc + 1)) : Lands P m C (fTryCase s slot) := by
  unfold fTryCase
  repeat' split
  all_goals first
    | trivial
    | exact lands_ofState _ ⟨mod, hnext, fin.1, (fun _ _ h => by cases h)⟩

theorem lands_catchEnd (runtime : Runtime World) {s : State World} {slot : Nat}
    (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (hnext : P (s.frame.point.pc + 1)) : Lands P m C (fCatchEnd runtime s slot) := by
  unfold fCatchEnd
  repeat' split
  all_goals first
    | trivial
    | exact lands_ofState _ ⟨mod, hnext, fin.1, (fun _ _ h => by cases h)⟩
    | exact lands_popHandler mod fin hnext

theorem lands_execTerm (runtime : Runtime World) {p : Program} (entries : Entries C p)
    {s : State World} {t : Term} (mod : s.frame.point.modAtom = m) (fin : FrameIn P s.frame)
    (hpc : P s.frame.point.pc)
    (hT : ∀ x ∈ termTargets s.frame.point.pc t, P x) (hC : ∀ x ∈ termCalls t, C ⟨m, x⟩) :
    Lands P m C (fExecTerm runtime p s t) := by
  have caller (h : P (s.frame.point.pc + 1)) : LocalAt P m s.advance.frame := ⟨mod, h, fin⟩
  cases t with
  | branch x => exact lands_fJump _ mod fin (hT x (by simp [termTargets]))
  | condBr c yes no =>
    simp only [fExecTerm]
    split
    · split
      · exact lands_execEdge _ mod fin (hT _ (by simp [termTargets]))
      · exact lands_execEdge _ mod fin (hT _ (by simp [termTargets]))
    · trivial
  | installHandler slot x kind =>
    exact lands_pushHandler mod fin (hT _ (by simp [termTargets])) (hT x (by simp [termTargets]))
  | removeTry slot => exact lands_popHandler mod fin (hT _ (by simp [termTargets]))
  | landingPad slot => exact lands_tryCase mod fin (hT _ (by simp [termTargets]))
  | raiseTryClause o =>
    simp only [fExecTerm]
    split
    · exact lands_unwind _ _ mod fin
    · trivial
  | finishCatch slot => exact lands_catchEnd _ mod fin (hT _ (by simp [termTargets]))
  | throwException cls r st =>
    simp only [fExecTerm]
    split
    · exact lands_unwind _ _ mod fin
    · trivial
  | callDirect x args mode =>
    simp only [fExecTerm]
    split
    · exact lands_callLocal _ (by rw [mod]; exact hC x (by simp [termCalls]))
        (caller (hT _ (by simp [termTargets])))
    · trivial
  | reenterLocal x args =>
    simp only [fExecTerm, State.charge]
    split
    · trivial
    · exact lands_ofState _ ⟨mod, hT x (by simp [termTargets]), (fun _ h => by cases h),
        (fun _ _ h => by cases h)⟩
  | callWorker x params args mode =>
    simp only [fExecTerm]
    split
    · split
      · exact lands_callLocal _ (by rw [mod]; exact hC x (by simp [termCalls]))
          (caller (hT _ (by simp [termTargets])))
      · trivial
    · trivial
  | callImport ma fa args mode =>
    simp only [fExecTerm]
    split
    · exact lands_callExt _ entries mod fin (caller (hT _ (by simp [termTargets])))
    · trivial
  | callClosure fo args mode =>
    simp only [fExecTerm]
    split
    · exact lands_callFun _ entries mod fin (caller (hT _ (by simp [termTargets])))
    · trivial
  | callApply mo fo args mode =>
    simp only [fExecTerm]
    split
    · exact lands_apply _ entries mod fin (caller (hT _ (by simp [termTargets])))
    · trivial
  | recvWait r o =>
    simp only [fExecTerm]
    split
    · exact lands_waitTimeout _ mod fin hpc (hT _ (by simp [termTargets]))
        (hT r (by simp [termTargets]))
    · trivial
  | recvWaitForever r =>
    exact lands_waitTimeout _ mod fin hpc (hT _ (by simp [termTargets]))
      (hT r (by simp [termTargets]))
  | checkReductions cost =>
    simp only [fExecTerm, State.charge]
    exact lands_ofState _ ⟨mod, hT (s.frame.point.pc + 1) (by simp [termTargets]), fin⟩
  | ret o =>
    simp only [fExecTerm]
    split <;> trivial
  | retMany os =>
    simp only [fExecTerm]
    split <;> trivial

end BeamcProofs.Refine.FrameTargets
