import BeamcProofs.Opt.Extracted.SroaLock
/-
  Lockstep of a relocated block.

  A control instruction is moved when its call targets move by one map and
  its edges by another (`MovedTerm`); a primitive is moved when its failure
  exit moves (`MovedBlock`). A block and its moved copy step in lockstep from
  related states, given related tables, landing points and resumption
  (`Related.term`, `Related.block`). Relocating a reference block by one PC
  map moves it (`moved_rewrite`).
-/

namespace BeamcProofs.Opt.Extracted.SroaLock

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess)
open BeamcProofs.Opt.Extracted.SinkLock (charge_erased)

section Lock

variable {World : Type} {rel : Point → Point → Prop} {inWrap : Point → Point → Bool} {wrap : Continuation → Prop}

/-- A control instruction whose call targets move by one map and whose
edges move by another. -/
def MovedTerm (callPc edgePc : Nat → Nat) : Term → Term → Prop
  | .callDirect pc args mode, term' => term' = .callDirect (callPc pc) args mode
  | .callWorker pc params args mode, term' => term' = .callWorker (callPc pc) params args mode
  | .callImport m n args mode, term' => term' = .callImport m n args mode
  | .callClosure f args mode, term' => term' = .callClosure f args mode
  | .callApply m f args mode, term' => term' = .callApply m f args mode
  | .checkReductions cost, term' => term' = .checkReductions cost
  | .ret operand, term' => term' = .ret operand
  | .retMany operands, term' => term' = .retMany operands
  | .condBr c yes no, term' =>
    term' = .condBr c ⟨edgePc yes.target, yes.arguments⟩ ⟨edgePc no.target, no.arguments⟩
  | _, _ => False

/-- The call mode of a control instruction, if it calls. -/
def callMode : Term → Option CallMode
  | .callDirect _ _ mode | .callWorker _ _ _ mode | .callImport _ _ _ mode | .callClosure _ _ mode
  | .callApply _ _ _ mode => some mode
  | _ => none

/-- The direct call target of a control instruction. -/
def callTarget : Term → Option Nat
  | .callDirect pc _ _ | .callWorker pc _ _ _ => some pc
  | _ => none

/-- The edges of a conditional. -/
def edges : Term → List Edge
  | .condBr _ yes no => [yes, no]
  | _ => []

/-- **A control instruction and its relocation step in lockstep**, given
related tables, landing points and resumption. -/
theorem Related.term (runtime : Runtime World) {source target : Program}
    (tables : ExportsRel rel inWrap source.exports target.exports)
    (closures : FunsRel rel inWrap source.funs target.funs) {s t : State World}
    (related : Related rel inWrap wrap s t) {callPc edgePc : Nat → Nat} {term term' : Term}
    (moved : MovedTerm callPc edgePc term term')
    (entries : ∀ pc, callTarget term = some pc → rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, callPc pc⟩ ∧
      inWrap ⟨s.currentModule, pc⟩ ⟨s.currentModule, callPc pc⟩ = false)
    (landing : ∀ e ∈ edges term, rel ⟨s.currentModule, e.target⟩ ⟨s.currentModule, edgePc e.target⟩ ∧
      inWrap ⟨s.currentModule, e.target⟩ ⟨s.currentModule, edgePc e.target⟩ = inWrap s.frame.point t.frame.point ∧
      (edgePc e.target ≤ t.frame.point.pc ↔ e.target ≤ s.frame.point.pc))
    (resumes : (∃ mode, callMode term = some mode ∧ mode ≠ .tail) ∨ (∃ cost, term = .checkReductions cost) →
      Resumes rel inWrap s t)
    (flat : (∃ operand, term = .ret operand) ∨ (∃ operands, term = .retMany operands) ∨ callMode term = some .tail →
      inWrap s.frame.point t.frame.point = false) :
    LockStep rel inWrap wrap (execTerm runtime source s term) (execTerm runtime target t term') := by
  have readsOne {operand : Operand} {v : FullVal} (found : operand.read t.frame.regs = some v) :
      operand.read s.frame.regs = some v := related.frame.regs.read found
  have readsAll {operands : List Operand} {vs : List FullVal} (found : operands.mapM (Operand.read t.frame.regs) = some vs) :
      operands.mapM (Operand.read s.frame.regs) = some vs := related.frame.regs.reads found
  cases term with
  | callDirect pc args mode =>
    subst moved
    obtain ⟨entry, entered⟩ := entries pc rfl
    simp only [FullSsa.execTerm]
    cases found : args.mapM (Operand.read t.frame.regs) with
    | none => exact LockStep.stuck _
    | some values =>
      rw [readsAll found]
      exact related.callLocal runtime entry entered values mode (fun notTail => resumes (.inl ⟨mode, rfl, notTail⟩))
        (fun isTail => flat (.inr (.inr (by rw [isTail]; rfl))))
  | callWorker pc params args mode =>
    subst moved
    obtain ⟨entry, entered⟩ := entries pc rfl
    simp only [FullSsa.execTerm]
    cases found : args.mapM (Operand.read t.frame.regs) with
    | none => exact LockStep.stuck _
    | some values =>
      rw [readsAll found]
      simp only
      split
      · exact related.callLocal runtime entry entered values mode (fun notTail => resumes (.inl ⟨mode, rfl, notTail⟩))
          (fun isTail => flat (.inr (.inr (by rw [isTail]; rfl))))
      · exact LockStep.stuck _
  | callImport m n args mode =>
    subst moved
    simp only [FullSsa.execTerm]
    cases found : args.mapM (Operand.read t.frame.regs) with
    | none => exact LockStep.stuck _
    | some values =>
      rw [readsAll found]
      exact related.callExt runtime tables closures (fun notTail => resumes (.inl ⟨mode, rfl, notTail⟩))
        (fun isTail => flat (.inr (.inr (by rw [isTail]; rfl))))
  | callClosure f args mode =>
    subst moved
    simp only [FullSsa.execTerm]
    cases foundF : f.read t.frame.regs with
    | none => exact LockStep.stuck _
    | some funVal =>
      cases found : args.mapM (Operand.read t.frame.regs) with
      | none => exact LockStep.stuck _
      | some values =>
        rw [readsOne foundF, readsAll found]
        exact related.callFun runtime tables closures funVal (fun notTail => resumes (.inl ⟨mode, rfl, notTail⟩))
          (fun isTail => flat (.inr (.inr (by rw [isTail]; rfl))))
  | callApply m f args mode =>
    subst moved
    simp only [FullSsa.execTerm]
    cases foundM : m.read t.frame.regs with
    | none => exact LockStep.stuck _
    | some modVal =>
      cases foundF : f.read t.frame.regs with
      | none => exact LockStep.stuck _
      | some funVal =>
        cases found : args.mapM (Operand.read t.frame.regs) with
        | none => exact LockStep.stuck _
        | some values =>
          rw [readsOne foundM, readsOne foundF, readsAll found]
          exact related.apply runtime tables closures modVal funVal (fun notTail => resumes (.inl ⟨mode, rfl, notTail⟩))
            (fun isTail => flat (.inr (.inr (by rw [isTail]; rfl))))
  | checkReductions cost =>
    subst moved
    simp only [FullSsa.execTerm]
    have charged := related.charge (runtime := runtime) cost
    obtain ⟨frame, resumeFlat⟩ := resumes (.inr ⟨cost, rfl⟩)
    refine ⟨(charge_erased runtime s cost).trans (charge_erased runtime t cost).symm,
      ⟨frame, ?_, charged.process, charged.saved, charged.savedTarget⟩⟩
    change Stack rel inWrap wrap (inWrap s.advance.frame.point t.advance.frame.point) s.stack t.stack
    rw [resumeFlat]
    exact related.stack
  | ret operand =>
    subst moved
    simp only [FullSsa.execTerm]
    cases found : operand.read t.frame.regs with
    | none => exact LockStep.stuck _
    | some value =>
      rw [readsOne found]
      exact related.returnValues (flat (.inl ⟨operand, rfl⟩)) [value]
  | retMany operands =>
    subst moved
    simp only [FullSsa.execTerm]
    cases found : operands.mapM (Operand.read t.frame.regs) with
    | none => exact LockStep.stuck _
    | some values =>
      rw [readsAll found]
      exact related.returnValues (flat (.inr (.inl ⟨operands, rfl⟩))) values
  | condBr c yes no =>
    subst moved
    simp only [FullSsa.execTerm]
    cases found : c.read t.frame.regs with
    | none => exact LockStep.stuck _
    | some value =>
      rw [readsOne found]
      cases value
      case bool choice =>
        simp only
        cases choice
        · obtain ⟨landed, flatNo, backward⟩ := landing no (by simp [edges])
          exact related.edge runtime no _ landed flatNo backward
        · obtain ⟨landed, flatYes, backward⟩ := landing yes (by simp [edges])
          exact related.edge runtime yes _ landed flatYes backward
      all_goals exact LockStep.stuck _
  | _ => exact absurd moved (by simp [MovedTerm])

/-- A block moved by a call map, an edge map and a failure-exit map. -/
def MovedBlock (callPc edgePc side : Nat → Nat) : Block → Block → Prop
  | .prim body, block' => block' = .prim { body with failBlock := body.failBlock.map side }
  | .control term, .control term' => MovedTerm callPc edgePc term term'
  | .control _, .prim _ => False
  | _, _ => False

/-- The successors a moved block needs related: its next PC for a primitive
or a resuming call, its failure exit, its call targets and its edges. -/
structure BlockLanding (rel : Point → Point → Prop) (inWrap : Point → Point → Bool) (s t : State World)
    (callPc edgePc side : Nat → Nat) (block : Block) : Prop where
  next : (∃ body, block = .prim body) ∨
      (∃ term, block = .control term ∧
        ((∃ mode, callMode term = some mode ∧ mode ≠ .tail) ∨ (∃ cost, term = .checkReductions cost))) →
    Resumes rel inWrap s t
  exit : ∀ body fb, block = .prim body → body.failBlock = some fb →
    rel ⟨s.currentModule, fb⟩ ⟨s.currentModule, side fb⟩ ∧
      inWrap ⟨s.currentModule, fb⟩ ⟨s.currentModule, side fb⟩ = inWrap s.frame.point t.frame.point ∧
      (side fb ≤ t.frame.point.pc ↔ fb ≤ s.frame.point.pc)
  entries : ∀ term pc, block = .control term → callTarget term = some pc →
    rel ⟨s.currentModule, pc⟩ ⟨s.currentModule, callPc pc⟩ ∧
      inWrap ⟨s.currentModule, pc⟩ ⟨s.currentModule, callPc pc⟩ = false
  landing : ∀ term, block = .control term → ∀ e ∈ edges term,
    rel ⟨s.currentModule, e.target⟩ ⟨s.currentModule, edgePc e.target⟩ ∧
      inWrap ⟨s.currentModule, e.target⟩ ⟨s.currentModule, edgePc e.target⟩ = inWrap s.frame.point t.frame.point ∧
      (edgePc e.target ≤ t.frame.point.pc ↔ e.target ≤ s.frame.point.pc)
  flat : ∀ term, block = .control term →
    (∃ operand, term = .ret operand) ∨ (∃ operands, term = .retMany operands) ∨ callMode term = some .tail →
    inWrap s.frame.point t.frame.point = false

/-- **A block and its moved copy step in lockstep.** -/
theorem Related.block (runtime : Runtime World) {source target : Program}
    (tables : ExportsRel rel inWrap source.exports target.exports)
    (closures : FunsRel rel inWrap source.funs target.funs) {s t : State World}
    (related : Related rel inWrap wrap s t) {callPc edgePc side : Nat → Nat} {block block' : Block}
    (moved : MovedBlock callPc edgePc side block block')
    (landing : BlockLanding rel inWrap s t callPc edgePc side block) :
    LockStep rel inWrap wrap (exec runtime source s block) (exec runtime target t block') := by
  cases block with
  | prim body =>
    subst moved
    have resumes := landing.next (.inl ⟨body, rfl⟩)
    have sameModule : t.frame.point.modAtom = s.frame.point.modAtom := related.frame.module
    have point := resumes.frame.point
    have flat := resumes.flat
    simp only [State.advance, State.atPc] at point flat
    rw [sameModule] at point flat
    exact related.primitive runtime body side ⟨point, flat⟩ (fun fb found => landing.exit body fb rfl found)
  | control term =>
    cases block' with
    | prim => exact absurd moved (by simp [MovedBlock])
    | control term' =>
      exact related.term runtime tables closures moved (fun pc found => landing.entries term pc rfl found)
        (fun e member => landing.landing term rfl e member)
        (fun cases => landing.next (.inr ⟨term, rfl, cases⟩)) (fun cases => landing.flat term rfl cases)
    | ext => exact absurd moved (by simp [MovedBlock])
  | ext body => exact absurd moved (by simp [MovedBlock])

open Lean Elab Tactic in
local elab "unfold_rewrite_control" : tactic => do
  let mod := `BeamcProofs.Opt.FullPassSound.Layout
  let ns := `BeamcProofs.Opt.FullPassSound
  let control := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteControl))
  let edge := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteEdge))
  evalTactic (← `(tactic| simp only [rewriteBlock, $control:ident, $edge:ident, id_eq, List.map_id]))

/-- **Relocating a reference block by one PC map moves it.** -/
theorem moved_rewrite (pc : Nat → Nat) {block : Block} (shape : Gvn.ReferenceBlock block) :
    MovedBlock pc pc pc block (rewriteBlock pc id block) := by
  cases block with
  | prim body =>
    simp only [MovedBlock, rewriteBlock, List.map_id]
  | control term =>
    cases term <;> simp only [Gvn.ReferenceBlock] at shape
    all_goals unfold_rewrite_control
    all_goals simp [MovedBlock, MovedTerm]
  | ext body => exact absurd shape (by simp [Gvn.ReferenceBlock])

/-- Returning the same values into related stacks, from any frames. -/
theorem Stack.returnValues {sf tf : Frame} {S T : List Continuation} {sp tp : Process World}
    (paired : Stack rel inWrap wrap false S T) (process : SameProcess sp tp)
    (saved : ∀ c ∈ S, c.frame.handlers = [] ∧ c.callHandler = none)
    (savedTarget : ∀ c ∈ T, c.frame.handlers = [] ∧ c.callHandler = none)
    (values : List FullVal) :
    LockStep rel inWrap wrap (returnValues (⟨sf, S, sp⟩ : State World) values)
      (returnValues (⟨tf, T, tp⟩ : State World) values) := by
  unfold FullMachine.returnValues
  simp only
  cases paired with
  | nil => rcases values with _ | ⟨v, _ | ⟨w, rest⟩⟩ <;> simp [LockStep]
  | @cons caller caller' rest rest' head tail =>
    obtain ⟨frame, dst, workers⟩ := head
    dsimp only
    rw [workers, dst]
    cases written : caller'.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values with
    | none => exact LockStep.stuck _
    | some regs =>
      obtain ⟨regs', written', le⟩ := frame.regs.writeMany written
      rw [written']
      exact ⟨rfl, ⟨⟨frame.point, frame.module, le, frame.handlers, frame.targetHandlers⟩, tail,
        process, fun c member => saved c (List.mem_cons_of_mem _ member),
        fun c member => savedTarget c (List.mem_cons_of_mem _ member)⟩⟩

end Lock

end BeamcProofs.Opt.Extracted.SroaLock
