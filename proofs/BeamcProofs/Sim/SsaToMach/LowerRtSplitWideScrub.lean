/-
L1 Ext port: **scrubbing fresh registers commutes with a step.**

`In` marks the points of one function placement and `F` the fresh slots of its frames (registers
`T`'s chains write and `U` never reads). `scrub` forgets those slots in every frame at an `In`
point. A row that reads and writes no fresh slot, and whose local targets stay inside (or
outside) the placement, steps the scrubbed state to the scrubbed successor.
-/
import BeamcProofs.Spec.FullSsaSpec
import BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Scrub

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open Classical

variable {World : Type} (In : FullMachine.Point → Prop) (F : Nat → Prop)

noncomputable def regs (pt : FullMachine.Point) (r : RegFile) : RegFile :=
  fun k => if In pt ∧ F k then none else r k

noncomputable def frame (fr : Frame) : Frame := { fr with regs := regs In F fr.point fr.regs }

noncomputable def cont (c : Continuation) : Continuation := { c with frame := frame In F c.frame }

noncomputable def state (s : State World) : State World :=
  { s with frame := frame In F s.frame, stack := s.stack.map (cont In F) }

noncomputable def step : TracedStep (State World) → TracedStep (State World)
  | .next tr s => .next tr (state In F s)
  | .blocked tr s => .blocked tr (state In F s)
  | .done tr f => .done tr f
  | .stuck => .stuck

variable {In F}

/-- The slot is not fresh at the point. -/
def Clean (pt : FullMachine.Point) (k : Nat) : Prop := ¬ (In pt ∧ F k)

/-- The operand reads no fresh slot at the point. -/
def CleanOp (pt : FullMachine.Point) (o : Operand) : Prop := ∀ k, o = .param (k + 1) → Clean (In := In) (F := F) pt k

theorem step_prepend (t : TracedStep (State World)) (tr : Trace) :
    step In F (t.prepend tr) = (step In F t).prepend tr := by
  cases t <;> rfl

theorem read_regs {pt : FullMachine.Point} {r : RegFile} {o : Operand} (h : CleanOp (In := In) (F := F) pt o) :
    o.read (regs In F pt r) = o.read r := by
  cases o with
  | constant v => rfl
  | param n =>
    cases n with
    | zero => rfl
    | succ k => simp only [Operand.read, regs]; rw [if_neg (h k rfl)]

theorem mapM_read_regs {pt : FullMachine.Point} {r : RegFile} :
    ∀ {os : List Operand}, (∀ o ∈ os, CleanOp (In := In) (F := F) pt o) →
      os.mapM (Operand.read (regs In F pt r)) = os.mapM (Operand.read r)
  | [], _ => rfl
  | o :: os, h => by
    simp only [List.mapM_cons, read_regs (h o List.mem_cons_self),
      mapM_read_regs (fun o' m => h o' (List.mem_cons_of_mem _ m))]

theorem write_regs {pt : FullMachine.Point} {r : RegFile} {d : Nat} (h : Clean (In := In) (F := F) pt d) (v : FullVal) :
    regs In F pt (r.write d v) = (regs In F pt r).write d v := by
  funext k
  simp only [regs, RegFile.write]
  by_cases e : d = k
  · subst e; simp only [if_true]; rw [if_neg h]
  · simp [e]

theorem fold_regs {pt : FullMachine.Point} {r : RegFile} :
    ∀ {ws : List (Nat × FullVal)}, (∀ w ∈ ws, Clean (In := In) (F := F) pt w.1) →
      regs In F pt (ws.foldl (fun v (slot, value) => v.write slot value) r) =
        ws.foldl (fun v (slot, value) => v.write slot value) (regs In F pt r)
  | [], _ => rfl
  | (d, v) :: ws, h => by
    simp only [List.foldl_cons]
    rw [fold_regs (r := r.write d v) (fun w m => h w (List.mem_cons_of_mem _ m)),
      write_regs (h (d, v) List.mem_cons_self)]

theorem bindResults_regs {pt : FullMachine.Point} {r : RegFile} {ws : List Nat}
    (h : ∀ w ∈ ws, Clean (In := In) (F := F) pt w) (vs : List FullVal) :
    bindResults (regs In F pt r) ws vs = (bindResults r ws vs).map (regs In F pt) := by
  unfold bindResults
  split
  · simp only [Option.map_some]
    rw [fold_regs]
    intro w m
    exact h w.1 (List.of_mem_zip m).1
  · rfl

theorem writeMany_regs {pt : FullMachine.Point} :
    ∀ {r : RegFile} {ws : List Nat} {vs : List FullVal}, (∀ w ∈ ws, Clean (In := In) (F := F) pt w) →
      (regs In F pt r).writeMany ws vs = (r.writeMany ws vs).map (regs In F pt)
  | _, [], [], _ => rfl
  | _, [], _ :: _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | r, d :: ds, v :: vs, h => by
    simp only [RegFile.writeMany]
    rw [← write_regs (h d List.mem_cons_self)]
    exact writeMany_regs (fun w m => h w (List.mem_cons_of_mem _ m))

/-- The two points are on the same side of the placement. -/
def Same (pt pt' : FullMachine.Point) : Prop := In pt ↔ In pt'

theorem regs_same {pt pt' : FullMachine.Point} (h : Same (In := In) pt pt') (r : RegFile) :
    regs In F pt r = regs In F pt' r := by
  funext k
  have h' : In pt ↔ In pt' := h
  simp only [regs, h']

theorem atPc_state {s : State World} {pc : Nat}
    (h : Same (In := In) s.frame.point { s.frame.point with pc }) :
    (state In F s).atPc pc = state In F (s.atPc pc) := by
  simp only [state, frame, State.atPc]
  rw [regs_same h]

theorem advance_state {s : State World}
    (h : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 }) :
    (state In F s).advance = state In F s.advance := atPc_state h

theorem withRegs_state {s : State World} (r : RegFile) :
    (state In F s).withRegs (regs In F s.frame.point r) = state In F (s.withRegs r) := rfl

theorem charge_state (s : State World) (runtime : Runtime World) (cost : Nat) :
    (state In F s).charge runtime cost = ((s.charge runtime cost).1, state In F (s.charge runtime cost).2) := rfl

theorem withProcess_state (s : State World) (p : Process World) :
    { state In F s with process := p } = state In F { s with process := p } := rfl

theorem jump_state (runtime : Runtime World) {s : State World} {t : Nat}
    (h : Same (In := In) s.frame.point { s.frame.point with pc := t }) :
    jump runtime (state In F s) t = step In F (jump runtime s t) := by
  unfold jump
  have hp : (state In F s).frame.point = s.frame.point := rfl
  rw [hp]
  split
  · simp only [charge_state, step]
    rw [atPc_state (s := (s.charge runtime 1).2) h]
  · simp only [step]
    rw [atPc_state h]

/-- A frame's handlers land on the frame's own side of the placement. -/
def HFrame (fr : Frame) : Prop :=
  ∀ h ∈ fr.handlers, Same (In := In) fr.point { fr.point with pc := h.target }

/-- A saved caller's handlers, protected-call handler and return slots fit its side. -/
def HCont (c : Continuation) : Prop :=
  HFrame (In := In) c.frame ∧
    (∀ h, c.callHandler = some h → Same (In := In) c.frame.point { c.frame.point with pc := h.target }) ∧
    ∀ d ∈ c.workerDsts.getD [c.dst], Clean (In := In) (F := F) c.frame.point d

theorem unwind_state (process : Process World) (exc : Exception) :
    ∀ (stack : List Continuation) (fr : Frame), HFrame (In := In) fr →
      (∀ c ∈ stack, HCont (In := In) (F := F) c) →
      unwind process exc (frame In F fr) (stack.map (cont In F)) = step In F (unwind process exc fr stack)
  | stack, fr, hf, hs => by
    conv_lhs => rw [unwind.eq_def]
    conv_rhs => rw [unwind.eq_def]
    dsimp only
    have hh : (frame In F fr).handlers = fr.handlers := rfl
    rw [hh]
    cases hl : fr.handlers with
    | cons h hs' =>
      simp only [step, state, frame]
      have same := hf h (by rw [hl]; exact List.mem_cons_self)
      rw [regs_same same]
    | nil =>
      cases stack with
      | nil => rfl
      | cons caller rest =>
        simp only [List.map_cons]
        have hc := hs caller List.mem_cons_self
        have hcc : (cont In F caller).callHandler = caller.callHandler := rfl
        rw [hcc]
        cases hch : caller.callHandler with
        | some h =>
          simp only [step, state, frame, cont]
          rw [regs_same (hc.2.1 h hch)]
        | none =>
          exact unwind_state process exc rest caller.frame hc.1 (fun c m => hs c (List.mem_cons_of_mem _ m))
termination_by stack => stack.length

theorem raise_state {s : State World} (hf : HFrame (In := In) s.frame)
    (hs : ∀ c ∈ s.stack, HCont (In := In) (F := F) c) (exc : Exception) :
    (state In F s).raise exc = step In F (s.raise exc) :=
  unwind_state s.process exc s.stack s.frame hf hs

theorem enterCall_state {s : State World} {point : FullMachine.Point} {args : List FullVal} {mode : CallMode}
    (adv : mode ≠ .tail → Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 })
    (fits : ∀ r, In point → F r → args.length ≤ r) :
    enterCall (state In F s) point args mode = step In F (enterCall s point args mode) := by
  have newRegs : regs In F point (fun reg => args[reg]?) = (fun reg => args[reg]?) := by
    funext r
    simp only [regs]
    split
    · rename_i h
      exact (List.getElem?_eq_none (fits r h.1 h.2)).symm
    · rfl
  cases mode with
  | tail =>
    simp only [enterCall, step, state, frame]
    rw [newRegs]
  | keep dst =>
    simp only [enterCall, step, state, frame, List.map_cons, cont, State.advance, State.atPc]
    rw [newRegs, regs_same (adv (by simp))]
  | keepMany dsts =>
    simp only [enterCall, step, state, frame, List.map_cons, cont, State.advance, State.atPc]
    rw [newRegs, regs_same (adv (by simp))]

theorem returnValues_state {s : State World}
    (hs : ∀ c ∈ s.stack, HCont (In := In) (F := F) c) (values : List FullVal) :
    returnValues (state In F s) values = step In F (returnValues s values) := by
  unfold returnValues
  cases hst : s.stack with
  | nil =>
    simp only [state, hst, List.map_nil]
    split <;> rfl
  | cons caller rest =>
    have hc := hs caller (by rw [hst]; exact List.mem_cons_self)
    simp only [state, hst, List.map_cons, cont, frame]
    rw [writeMany_regs hc.2.2]
    cases caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values with
    | none => rfl
    | some r => rfl

/-- The state-level invariants the commuting lemmas read. -/
structure Inv (s : State World) : Prop where
  frame : HFrame (In := In) s.frame
  stack : ∀ c ∈ s.stack, HCont (In := In) (F := F) c

theorem Inv.withProcess {s : State World} (h : Inv (In := In) (F := F) s) (p : Process World) :
    Inv (In := In) (F := F) { s with process := p } := ⟨h.frame, h.stack⟩

theorem Inv.charge {s : State World} (h : Inv (In := In) (F := F) s) (runtime : Runtime World) (cost : Nat) :
    Inv (In := In) (F := F) (s.charge runtime cost).2 := ⟨h.frame, h.stack⟩

private abbrev returnCallImpl {World : Type} := @BeamcProofs.Spec.FullMachine.returnCall World

theorem returnCall_state {s : State World} (inv : Inv (In := In) (F := F) s) {mode : CallMode}
    (adv : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 })
    (dsts : ∀ d ∈ mode.writes, Clean (In := In) (F := F) s.frame.point d) (val : FullVal) :
    returnCallImpl (state In F s) mode val = step In F (returnCallImpl s mode val) := by
  have one : ∀ d, Clean (In := In) (F := F) s.frame.point d →
      TracedStep.next [] ((state In F s).advance.withRegs ((state In F s).frame.regs.write d val)) =
        step In F (.next [] (s.advance.withRegs (s.frame.regs.write d val))) := by
    intro d hd
    simp only [step, state, frame, State.advance, State.atPc, State.withRegs]
    rw [← regs_same adv, write_regs hd]
  cases mode with
  | tail => exact returnValues_state inv.stack [val]
  | keep dst => exact one dst (dsts dst (by simp [CallMode.writes]))
  | keepMany ds =>
    cases ds with
    | nil => rfl
    | cons d rest =>
      cases rest with
      | nil => exact one d (dsts d (by simp [CallMode.writes]))
      | cons _ _ => rfl

/-- The facts a call needs: it resumes on its own side and writes clean slots; an entry it
takes into the placement gets no more arguments than the first fresh slot. -/
structure CallOk (s : State World) (mode : CallMode) : Prop where
  adv : mode ≠ .tail → Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 }
  dsts : ∀ d ∈ mode.writes, Clean (In := In) (F := F) s.frame.point d

theorem returnCall_ok {s : State World} (inv : Inv (In := In) (F := F) s) {mode : CallMode}
    (ok : CallOk (In := In) (F := F) s mode) (val : FullVal) :
    returnCallImpl (state In F s) mode val = step In F (returnCallImpl s mode val) := by
  by_cases t : mode = .tail
  · subst t; exact returnValues_state inv.stack [val]
  · exact returnCall_state inv (ok.adv t) ok.dsts val

theorem invokeResolved_state (runtime : Runtime World) (exports : Exports) {s : State World}
    (inv : Inv (In := In) (F := F) s) {mode : CallMode} (ok : CallOk (In := In) (F := F) s mode)
    (m n : Nat) (args : List FullVal)
    (fits : ∀ pc, exports m n args.length = .function pc → ∀ r, In ⟨m, pc⟩ → F r → args.length ≤ r) :
    invokeResolved runtime exports (state In F s) m n args mode =
      step In F (invokeResolved runtime exports s m n args mode) := by
  unfold invokeResolved
  split
  · rename_i pc found
    exact enterCall_state ok.adv (fits pc found)
  · have cm : (state In F s).currentModule = s.currentModule := rfl
    have pr : (state In F s).process = s.process := rfl
    rw [cm, pr]
    cases runtime.callBif s.process s.currentModule m n args with
    | mk outcome rest =>
      cases rest with
      | mk process event =>
        dsimp only
        rw [step_prepend]
        congr 1
        cases outcome
        · exact returnCall_ok (s := { s with process }) (inv.withProcess process) ⟨ok.adv, ok.dsts⟩ _
        · exact raise_state (s := { s with process }) inv.frame inv.stack _
  · exact raise_state inv.frame inv.stack _

theorem callLocal_state (runtime : Runtime World) {s : State World} {mode : CallMode}
    (ok : CallOk (In := In) (F := F) s mode) (pc : Nat) (args : List FullVal)
    (fits : ∀ r, In ⟨s.currentModule, pc⟩ → F r → args.length ≤ r) :
    callLocal runtime (state In F s) pc args mode = step In F (callLocal runtime s pc args mode) := by
  unfold callLocal
  rw [charge_state]
  dsimp only
  rw [step_prepend]
  congr 1
  exact enterCall_state (s := (s.charge runtime 1).2) ok.adv fits

/-- Every export entry inside the placement takes no more arguments than the first fresh slot. -/
def ExportsFit (exports : Exports) : Prop :=
  ∀ m n a pc, exports m n a = .function pc → ∀ r, In ⟨m, pc⟩ → F r → a ≤ r

/-- Every closure entry inside the placement takes no more values than the first fresh slot. -/
def FunsFit (funs : FunEntries) : Prop :=
  ∀ m i e, funs m i = some e → ∀ r, In ⟨m, e.pc⟩ → F r →
    e.signature.arity + e.signature.captures ≤ r

theorem enterLocalFun_state {runtime : Runtime World} {funs : FunEntries} (ff : FunsFit (In := In) (F := F) funs)
    {s : State World} (inv : Inv (In := In) (F := F) s) {mode : CallMode} (ok : CallOk (In := In) (F := F) s mode)
    (funVal : FullVal) (m index arity : Nat) (captures args : List FullVal) :
    enterLocalFun runtime funs (state In F s) funVal m index arity captures args mode =
      step In F (enterLocalFun runtime funs s funVal m index arity captures args mode) := by
  unfold enterLocalFun
  split
  · exact raise_state inv.frame inv.stack _
  · rename_i counted
    split
    · rename_i entry found
      split
      · rename_i sig
        refine enterCall_state ok.adv fun r hin hf => ?_
        have := ff _ _ _ found r hin hf
        rw [sig] at this
        simp only [List.length_append] at this ⊢
        have : args.length = arity := not_not.mp counted
        omega
      · exact raise_state inv.frame inv.stack _
    · exact raise_state inv.frame inv.stack _

/-- `invokeExport`, `erlang:apply/2,3` unwrapping included, commutes with the scrub: unwrapping
reads only the runtime and the values, the charge keeps the frame and the stack. -/
theorem invokeExport_state (runtime : Runtime World) {exports : Exports} {funs : FunEntries}
    (ef : ExportsFit (In := In) (F := F) exports) (ff : FunsFit (In := In) (F := F) funs)
    {s : State World} (inv : Inv (In := In) (F := F) s) {mode : CallMode} (ok : CallOk (In := In) (F := F) s mode)
    (m n : Nat) (args : List FullVal) :
    invokeExport runtime exports funs (state In F s) m n args mode =
      step In F (invokeExport runtime exports funs s m n args mode) := by
  unfold invokeExport
  split
  · split
    · rename_i m' f' xs evs cost _
      rw [charge_state]
      dsimp only
      rw [step_prepend, step_prepend]
      exact congrArg (fun t => TracedStep.prepend _ (TracedStep.prepend evs t))
        (invokeResolved_state (s := (s.charge runtime cost).2) runtime exports (inv.charge runtime cost)
          ⟨ok.adv, ok.dsts⟩ m' f' xs (fun pc h => ef _ _ _ pc h))
    · rename_i funVal m' index arity captures xs evs cost _
      rw [charge_state]
      dsimp only
      rw [step_prepend, step_prepend]
      exact congrArg (fun t => TracedStep.prepend _ (TracedStep.prepend evs t))
        (enterLocalFun_state (s := (s.charge runtime cost).2) ff (inv.charge runtime cost) ⟨ok.adv, ok.dsts⟩
          funVal m' index arity captures xs)
    · rename_i exc evs cost _
      rw [charge_state]
      dsimp only
      rw [step_prepend, step_prepend]
      exact congrArg (fun t => TracedStep.prepend _ (TracedStep.prepend evs t))
        (raise_state (s := (s.charge runtime cost).2) inv.frame inv.stack exc)
  · exact invokeResolved_state runtime exports inv ok m n args (fun pc h => ef _ _ _ pc h)

theorem callExt_state (runtime : Runtime World) {exports : Exports} {funs : FunEntries}
    (ef : ExportsFit (In := In) (F := F) exports) (ff : FunsFit (In := In) (F := F) funs)
    {s : State World} (inv : Inv (In := In) (F := F) s) {mode : CallMode} (ok : CallOk (In := In) (F := F) s mode)
    (m n : Nat) (args : List FullVal) :
    callExt runtime exports funs (state In F s) m n args mode =
      step In F (callExt runtime exports funs s m n args mode) := by
  unfold callExt
  rw [charge_state]
  dsimp only
  rw [step_prepend]
  congr 1
  exact invokeExport_state (s := (s.charge runtime 1).2) runtime ef ff (inv.charge runtime 1) ⟨ok.adv, ok.dsts⟩ m n args

theorem apply_state (runtime : Runtime World) {exports : Exports} {funs : FunEntries}
    (ef : ExportsFit (In := In) (F := F) exports) (ff : FunsFit (In := In) (F := F) funs)
    {s : State World} (inv : Inv (In := In) (F := F) s) {mode : CallMode} (ok : CallOk (In := In) (F := F) s mode)
    (mv fv : FullVal) (args : List FullVal) :
    FullMachine.apply runtime exports funs (state In F s) mv fv args mode =
      step In F (FullMachine.apply runtime exports funs s mv fv args mode) := by
  unfold FullMachine.apply
  rw [charge_state]
  dsimp only
  rw [step_prepend]
  congr 1
  split
  · rw [step_prepend]
    congr 1
    exact invokeExport_state (s := (s.charge runtime 1).2) runtime ef ff (inv.charge runtime 1) ⟨ok.adv, ok.dsts⟩ _ _ args
  · exact raise_state (s := (s.charge runtime 1).2) inv.frame inv.stack _

theorem callFun_state (runtime : Runtime World) {exports : Exports} {funs : FunEntries}
    (ef : ExportsFit (In := In) (F := F) exports) (ff : FunsFit (In := In) (F := F) funs)
    {s : State World} (inv : Inv (In := In) (F := F) s) {mode : CallMode} (ok : CallOk (In := In) (F := F) s mode)
    (fv : FullVal) (args : List FullVal) :
    callFun runtime exports funs (state In F s) fv args mode =
      step In F (callFun runtime exports funs s fv args mode) := by
  unfold callFun
  rw [charge_state]
  dsimp only
  rw [step_prepend]
  congr 1
  have inv' := inv.charge runtime 1
  split
  · rename_i target captures
    rw [step_prepend]
    congr 1
    split
    · rename_i m index arity
      split
      · exact raise_state (s := (s.charge runtime 1).2) inv.frame inv.stack _
      · rename_i counted
        split
        · rename_i entry found
          split
          · rename_i sig
            refine enterCall_state (s := (s.charge runtime 1).2) ok.adv fun r hin hf => ?_
            have := ff _ _ _ found r hin hf
            rw [sig] at this
            simp only [List.length_append] at this ⊢
            have : args.length = arity := not_not.mp counted
            omega
          · exact raise_state (s := (s.charge runtime 1).2) inv.frame inv.stack _
        · exact raise_state (s := (s.charge runtime 1).2) inv.frame inv.stack _
    · split
      · exact invokeExport_state (s := (s.charge runtime 1).2) runtime ef ff inv' ⟨ok.adv, ok.dsts⟩ _ _ args
      · exact raise_state (s := (s.charge runtime 1).2) inv.frame inv.stack _
    · exact raise_state (s := (s.charge runtime 1).2) inv.frame inv.stack _
  · exact raise_state (s := (s.charge runtime 1).2) inv.frame inv.stack _

theorem advance_withRegs_state {s : State World} {r : RegFile}
    (adv : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 }) :
    (state In F s).advance.withRegs (regs In F s.frame.point r) = state In F (s.advance.withRegs r) := by
  simp only [state, frame, State.advance, State.atPc, State.withRegs]
  rw [regs_same adv]

theorem execEdge_state (runtime : Runtime World) {s : State World} {e : Edge}
    (args : ∀ a ∈ e.arguments, Clean (In := In) (F := F) s.frame.point a.1 ∧
      CleanOp (In := In) (F := F) s.frame.point a.2)
    (tgt : Same (In := In) s.frame.point { s.frame.point with pc := e.target }) :
    execEdge runtime (state In F s) e = step In F (execEdge runtime s e) := by
  unfold execEdge
  have reads := StackMapCheck.LiveStep.mapM_pairs_agree (r1 := (state In F s).frame.regs)
    (r2 := s.frame.regs) e.arguments (fun a m => read_regs (args a m).2)
  rw [reads]
  cases hv : e.arguments.mapM (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) with
  | none => rfl
  | some vals =>
    have fst := StackMapCheck.LiveStep.mapM_pairs_fst e.arguments hv
    have wr : ∀ w ∈ vals, Clean (In := In) (F := F) s.frame.point w.1 := by
      intro w m
      have : w.1 ∈ e.arguments.map Prod.fst := by rw [← fst]; exact List.mem_map_of_mem m
      obtain ⟨a, ma, ea⟩ := List.mem_map.mp this
      rw [← ea]; exact (args a ma).1
    have fold := fold_regs (r := s.frame.regs) wr
    have hj := jump_state (In := In) (F := F)
      (s := s.withRegs (vals.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs)) runtime tgt
    refine Eq.trans ?_ hj
    dsimp only
    congr 1
    show (state In F s).withRegs (vals.foldl _ (regs In F s.frame.point s.frame.regs)) = _
    rw [← fold]; rfl

theorem execPrim_state (runtime : Runtime World) {s : State World} (inv : Inv (In := In) (F := F) s)
    {b : PrimBlock}
    (reads : ∀ o ∈ b.args, CleanOp (In := In) (F := F) s.frame.point o)
    (writes : ∀ d ∈ b.replacements, Clean (In := In) (F := F) s.frame.point d)
    (adv : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 })
    (fail : ∀ t, b.failBlock = some t → Same (In := In) s.frame.point { s.frame.point with pc := t }) :
    execPrim runtime (state In F s) b = step In F (execPrim runtime s b) := by
  unfold execPrim
  have hr : b.args.mapM (Operand.read (state In F s).frame.regs) = b.args.mapM (Operand.read s.frame.regs) :=
    mapM_read_regs reads
  rw [hr]
  split
  · rfl
  · rename_i vals _
    have cm : (state In F s).currentModule = s.currentModule := rfl
    have pr : (state In F s).process = s.process := rfl
    rw [cm, pr]
    split
    · rfl
    · rename_i defs process tr _
      have hb : bindResults ({ state In F s with process }).frame.regs b.replacements defs =
          (bindResults s.frame.regs b.replacements defs).map (regs In F s.frame.point) :=
        bindResults_regs writes defs
      dsimp only
      rw [hb]
      cases bindResults s.frame.regs b.replacements defs with
      | none => rfl
      | some r =>
        simp only [Option.map_some]
        exact congrArg (TracedStep.next tr) (advance_withRegs_state (s := { s with process }) adv)
    · rename_i exc process tr _
      dsimp only
      rw [step_prepend]
      congr 1
      cases hf : b.failBlock with
      | some t => exact jump_state (s := { s with process }) runtime (fail t hf)
      | none => exact raise_state (s := { s with process }) inv.frame inv.stack exc

theorem Same.trans' {a b c : FullMachine.Point} (h1 : Same (In := In) a b) (h2 : Same (In := In) b c) :
    Same (In := In) a c := Iff.trans h1 h2

theorem Same.symm' {a b : FullMachine.Point} (h : Same (In := In) a b) : Same (In := In) b a := Iff.symm h

theorem clean_same {a b : FullMachine.Point} (h : Same (In := In) a b) {k : Nat}
    (c : Clean (In := In) (F := F) a k) : Clean (In := In) (F := F) b k :=
  fun ⟨hb, hk⟩ => c ⟨h.mpr hb, hk⟩

theorem cleanOp_same {a b : FullMachine.Point} (h : Same (In := In) a b) {o : Operand}
    (c : CleanOp (In := In) (F := F) a o) : CleanOp (In := In) (F := F) b o :=
  fun k e => clean_same h (c k e)

theorem pushHandler_state {s : State World}
    (adv : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 })
    (slot target : Nat) (kind : HandlerKind) :
    pushHandler (state In F s) slot target kind = step In F (pushHandler s slot target kind) := by
  simp only [pushHandler, step, state, frame, State.advance, State.atPc]
  rw [regs_same adv]

theorem popHandler_state {s : State World}
    (adv : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 })
    (slot : Nat) (kind : HandlerKind) :
    popHandler (state In F s) slot kind = step In F (popHandler s slot kind) := by
  unfold popHandler
  have hh : (state In F s).frame.handlers = s.frame.handlers := rfl
  rw [hh]
  split
  · split
    · simp only [step, state, frame, State.advance, State.atPc]
      rw [regs_same adv]
    · rfl
  · rfl

theorem tryCase_state {s : State World}
    (adv : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 })
    (fixed : ∀ d < 3, Clean (In := In) (F := F) s.frame.point d) (slot : Nat) :
    tryCase (state In F s) slot = step In F (tryCase s slot) := by
  unfold tryCase
  have hc : (state In F s).frame.caught = s.frame.caught := rfl
  rw [hc]
  split
  · split
    · simp only [step, state, frame, State.advance, State.atPc]
      rw [← regs_same adv, write_regs (fixed 2 (by omega)), write_regs (fixed 1 (by omega)),
        write_regs (fixed 0 (by omega))]
    · rfl
  · rfl

theorem catchEnd_state (runtime : Runtime World) {s : State World}
    (adv : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 })
    (fixed : ∀ d < 3, Clean (In := In) (F := F) s.frame.point d) (slot : Nat) :
    catchEnd runtime (state In F s) slot = step In F (catchEnd runtime s slot) := by
  unfold catchEnd
  have hc : (state In F s).frame.caught = s.frame.caught := rfl
  rw [hc]
  split
  · split
    · simp only [step, state, frame, State.advance, State.atPc]
      rw [← regs_same adv, write_regs (fixed 0 (by omega))]
    · rfl
  · exact popHandler_state adv slot .catchHandler

theorem waitTimeout_state (runtime : Runtime World) {s : State World} (inv : Inv (In := In) (F := F) s)
    {resume : Nat}
    (adv : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 })
    (res : Same (In := In) s.frame.point { s.frame.point with pc := resume }) (v : FullVal) :
    waitTimeout runtime (state In F s) resume v = step In F (waitTimeout runtime s resume v) := by
  have J : ∀ p : Process World, jump runtime { state In F s with process := p } resume =
      step In F (jump runtime { s with process := p } resume) :=
    fun p => jump_state (s := { s with process := p }) runtime res
  unfold waitTimeout
  have pr : (state In F s).process = s.process := rfl
  rw [pr]
  split
  · exact raise_state (s := { s with process := { s.process with mailbox := s.process.mailbox.reset } })
      inv.frame inv.stack _
  · split
    · simp only [step, state, frame, State.advance, State.atPc]
      rw [regs_same adv]
    · dsimp only
      split
      · rw [step_prepend]
        congr 1
        exact J _
      · split
        · simp only [step, state, frame, State.advance, State.atPc]
          rw [regs_same adv]
        · rfl
      · rfl

theorem execWait_state (runtime : Runtime World) {s : State World} (inv : Inv (In := In) (F := F) s)
    (adv : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 })
    {v : FullVal} {timedOut : Option Nat} {resume : Edge}
    (tmo : ∀ t, timedOut = some t → Same (In := In) s.frame.point { s.frame.point with pc := t })
    (args : ∀ a ∈ resume.arguments, Clean (In := In) (F := F) s.frame.point a.1 ∧
      CleanOp (In := In) (F := F) s.frame.point a.2)
    (tgt : Same (In := In) s.frame.point { s.frame.point with pc := resume.target }) :
    execWait runtime (state In F s) v timedOut resume = step In F (execWait runtime s v timedOut resume) := by
  unfold execWait
  have hw := waitTimeout_state runtime inv adv adv v (resume := s.advance.frame.point.pc)
  have hp : (state In F s).advance.frame.point.pc = s.advance.frame.point.pc := rfl
  rw [hp, hw]
  cases hr : waitTimeout runtime s s.advance.frame.point.pc v with
  | next trace t =>
    simp only [step]
    have we : waitExpires runtime (state In F s) v = waitExpires runtime s v := rfl
    rw [we]
    split
    · rfl
    · rename_i notNone
      have valid : (timeoutValue runtime v).isSome := by
        cases h : timeoutValue runtime v <;> simp_all
      obtain ⟨hm, -, hpc⟩ := waitTimeout_frame valid hr
      have hpc' : t.frame.point.pc = s.frame.point.pc + 1 := by
        rcases hpc with h | h <;> simpa [State.advance, State.atPc] using h
      have tpt : t.frame.point = { s.frame.point with pc := s.frame.point.pc + 1 } := by
        rw [show t.frame.point = ⟨t.frame.point.modAtom, t.frame.point.pc⟩ from rfl, hm, hpc']
      have sameT : Same (In := In) s.frame.point t.frame.point := by rw [tpt]; exact adv
      have ex : ∀ x, ({ t.frame.point with pc := x } : FullMachine.Point) = { s.frame.point with pc := x } :=
        fun x => by rw [tpt]
      split
      · congr 1
        apply atPc_state
        cases ht : timedOut with
        | none => exact Iff.rfl
        | some x =>
          show Same (In := In) t.frame.point { t.frame.point with pc := x }
          rw [ex x]
          exact (sameT.symm').trans' (tmo x ht)
      · rw [execEdge_state runtime
          (fun a m => ⟨clean_same sameT (args a m).1, cleanOp_same sameT (args a m).2⟩)
          (by show Same (In := In) t.frame.point { t.frame.point with pc := resume.target }
              rw [ex]; exact (sameT.symm').trans' tgt)]
        exact (step_prepend _ _).symm
  | done => rfl
  | blocked => rfl
  | stuck => rfl

theorem execExtPrimitive_state (runtime : Runtime World) {s : State World}
    {op : ExtPrim} {args : List Operand} {writes : List Nat}
    {fail fail' : State World → Exception → TracedStep (State World)}
    (reads : ∀ o ∈ args, CleanOp (In := In) (F := F) s.frame.point o)
    (wr : ∀ d ∈ writes, Clean (In := In) (F := F) s.frame.point d)
    (adv : Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 })
    (hfail : ∀ (p : Process World) exc, fail' (state In F { s with process := p }) exc =
      step In F (fail { s with process := p } exc)) :
    execExtPrimitive runtime (state In F s) op args writes fail' =
      step In F (execExtPrimitive runtime s op args writes fail) := by
  unfold execExtPrimitive
  have hr : args.mapM (Operand.read (state In F s).frame.regs) = args.mapM (Operand.read s.frame.regs) :=
    mapM_read_regs reads
  rw [hr]
  split
  · rfl
  · have cm : (state In F s).currentModule = s.currentModule := rfl
    have pr : (state In F s).process = s.process := rfl
    rw [cm, pr]
    split
    · rfl
    · rename_i defs process tr _
      have hb : bindResults (state In F s).frame.regs writes defs =
          (bindResults s.frame.regs writes defs).map (regs In F s.frame.point) := bindResults_regs wr defs
      rw [hb]
      cases bindResults s.frame.regs writes defs with
      | none => rfl
      | some r =>
        simp only [Option.map_some]
        congr 1
        rw [advance_withRegs_state adv]
        rfl
    · rename_i exc process tr _
      rw [step_prepend]
      congr 1
      exact hfail process exc

theorem exceptionEdge_state {s : State World} {target : Nat}
    (tgt : Same (In := In) s.frame.point { s.frame.point with pc := target })
    (handler : Handler) (exc : Exception) :
    exceptionEdge (state In F s) target handler exc = step In F (exceptionEdge s target handler exc) := by
  simp only [exceptionEdge, step, state, frame, State.atPc]
  rw [regs_same tgt]

theorem finishCaughtCall_state (s : State World) (handler : Handler) (X : TracedStep (State World)) :
    finishCaughtCall (state In F s) handler (step In F X) = step In F (finishCaughtCall s handler X) := by
  cases X with
  | next events next =>
    simp only [finishCaughtCall, step, state, frame, List.map_append, List.map_map]
    rfl
  | done => rfl
  | blocked events suspended =>
    simp only [finishCaughtCall, step, state, List.map_append]
  | stuck => rfl

theorem mapM_read_length {r : RegFile} :
    ∀ {os : List Operand} {vs : List FullVal}, os.mapM (Operand.read r) = some vs → vs.length = os.length
  | [], vs, h => by simp at h; subst h; rfl
  | o :: os, vs, h => by
    cases ho : o.read r with
    | none => simp [List.mapM_cons, ho] at h
    | some v =>
      cases hr : os.mapM (Operand.read r) with
      | none => simp [List.mapM_cons, ho, hr] at h
      | some ws =>
        simp [List.mapM_cons, ho, hr] at h
        subst h
        simp [mapM_read_length hr]

/-- An edge reads and writes clean slots and lands on the row's side. -/
def EdgeOk (pt : FullMachine.Point) (e : Edge) : Prop :=
  (∀ a ∈ e.arguments, Clean (In := In) (F := F) pt a.1 ∧ CleanOp (In := In) (F := F) pt a.2) ∧
    Same (In := In) pt { pt with pc := e.target }

/-- The per-terminator facts the commuting lemma reads. -/
def TermOk (s : State World) : Term → Prop
  | .branch t => Same (In := In) s.frame.point { s.frame.point with pc := t }
  | .condBr c y n => CleanOp (In := In) (F := F) s.frame.point c ∧
      EdgeOk (In := In) (F := F) s.frame.point y ∧ EdgeOk (In := In) (F := F) s.frame.point n
  | .installHandler .. | .removeTry _ | .checkReductions _ =>
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 }
  | .landingPad _ | .finishCatch _ =>
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 } ∧
        ∀ d < 3, Clean (In := In) (F := F) s.frame.point d
  | .raiseTryClause o => CleanOp (In := In) (F := F) s.frame.point o
  | .throwException _ r st => CleanOp (In := In) (F := F) s.frame.point r ∧
      CleanOp (In := In) (F := F) s.frame.point st
  | .callDirect t args mode | .callWorker t _ args mode =>
      (∀ o ∈ args, CleanOp (In := In) (F := F) s.frame.point o) ∧ CallOk (In := In) (F := F) s mode ∧
        ∀ r, In ⟨s.currentModule, t⟩ → F r → args.length ≤ r
  | .reenterLocal t args => (∀ o ∈ args, CleanOp (In := In) (F := F) s.frame.point o) ∧
      ∀ r, In ⟨s.currentModule, t⟩ → F r → args.length ≤ r
  | .callImport _ _ args mode => (∀ o ∈ args, CleanOp (In := In) (F := F) s.frame.point o) ∧
      CallOk (In := In) (F := F) s mode
  | .callClosure f args mode => CleanOp (In := In) (F := F) s.frame.point f ∧
      (∀ o ∈ args, CleanOp (In := In) (F := F) s.frame.point o) ∧ CallOk (In := In) (F := F) s mode
  | .callApply m f args mode => CleanOp (In := In) (F := F) s.frame.point m ∧
      CleanOp (In := In) (F := F) s.frame.point f ∧
      (∀ o ∈ args, CleanOp (In := In) (F := F) s.frame.point o) ∧ CallOk (In := In) (F := F) s mode
  | .recvWait resume timeout => CleanOp (In := In) (F := F) s.frame.point timeout ∧
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 } ∧
      Same (In := In) s.frame.point { s.frame.point with pc := resume }
  | .recvWaitForever resume =>
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 } ∧
      Same (In := In) s.frame.point { s.frame.point with pc := resume }
  | .ret o => CleanOp (In := In) (F := F) s.frame.point o
  | .retMany os => ∀ o ∈ os, CleanOp (In := In) (F := F) s.frame.point o

theorem execTerm_state (runtime : Runtime World) {P : FullSsa.Program}
    (ef : ExportsFit (In := In) (F := F) P.exports) (ff : FunsFit (In := In) (F := F) P.funs)
    {s : State World} (inv : Inv (In := In) (F := F) s) {t : Term} (ok : TermOk (In := In) (F := F) s t) :
    execTerm runtime P (state In F s) t = step In F (execTerm runtime P s t) := by
  have rd : ∀ {o : Operand}, CleanOp (In := In) (F := F) s.frame.point o →
      o.read (state In F s).frame.regs = o.read s.frame.regs := fun h => read_regs h
  have rds : ∀ {os : List Operand}, (∀ o ∈ os, CleanOp (In := In) (F := F) s.frame.point o) →
      os.mapM (Operand.read (state In F s).frame.regs) = os.mapM (Operand.read s.frame.regs) :=
    fun h => mapM_read_regs h
  cases t with
  | branch target => exact jump_state runtime ok
  | condBr c y n =>
    simp only [execTerm]
    rw [rd ok.1]
    split
    · rename_i b _
      cases b
      · exact execEdge_state runtime ok.2.2.1 ok.2.2.2
      · exact execEdge_state runtime ok.2.1.1 ok.2.1.2
    · rfl
  | installHandler slot target kind => exact pushHandler_state ok slot target kind
  | removeTry slot => exact popHandler_state ok slot .tryHandler
  | landingPad slot => exact tryCase_state ok.1 ok.2 slot
  | raiseTryClause o =>
    simp only [execTerm]
    rw [rd ok]
    split
    · exact raise_state inv.frame inv.stack _
    · rfl
  | finishCatch slot => exact catchEnd_state runtime ok.1 ok.2 slot
  | throwException cls r st =>
    simp only [execTerm]
    rw [rd ok.1, rd ok.2]
    split
    · exact raise_state inv.frame inv.stack _
    · rfl
  | callDirect target args mode =>
    simp only [execTerm]
    rw [rds ok.1]
    split
    · rename_i values hv
      have len := mapM_read_length hv
      exact callLocal_state runtime ok.2.1 target values (fun r h1 h2 => by
        have := ok.2.2 r h1 h2; omega)
    · rfl
  | reenterLocal target args =>
    simp only [execTerm]
    rw [rds ok.1]
    split
    · rfl
    · rename_i values hv
      have len := mapM_read_length hv
      have newRegs : regs In F ⟨s.currentModule, target⟩ (fun slot => values[slot]?) =
          (fun slot => values[slot]?) := by
        funext r
        simp only [regs]
        split
        · rename_i h
          exact (List.getElem?_eq_none (by have := ok.2 r h.1 h.2; omega)).symm
        · rfl
      rw [charge_state]
      simp only [step, state, frame, State.currentModule]
      simp only [State.currentModule] at newRegs
      rw [newRegs]
  | callWorker target params args mode =>
    simp only [execTerm]
    rw [rds ok.1]
    split
    · rename_i values hv
      split
      · have len := mapM_read_length hv
        exact callLocal_state runtime ok.2.1 target values (fun r h1 h2 => by
          have := ok.2.2 r h1 h2; omega)
      · rfl
    · rfl
  | callImport m n args mode =>
    simp only [execTerm]
    rw [rds ok.1]
    split
    · exact callExt_state runtime ef ff inv ok.2 m n _
    · rfl
  | callClosure f args mode =>
    simp only [execTerm]
    rw [rd ok.1, rds ok.2.1]
    split
    · exact callFun_state runtime ef ff inv ok.2.2 _ _
    · rfl
  | callApply m f args mode =>
    simp only [execTerm]
    rw [rd ok.1, rd ok.2.1, rds ok.2.2.1]
    split
    · exact apply_state runtime ef ff inv ok.2.2.2 _ _ _
    · rfl
  | recvWait resume timeout =>
    simp only [execTerm]
    rw [rd ok.1]
    split
    · exact waitTimeout_state runtime inv ok.2.1 ok.2.2 _
    · rfl
  | recvWaitForever resume => exact waitTimeout_state runtime inv ok.1 ok.2 _
  | checkReductions cost =>
    simp only [execTerm, charge_state, step]
    rw [advance_state (s := (s.charge runtime cost).2) ok]
  | ret o =>
    simp only [execTerm]
    rw [rd ok]
    split
    · exact returnValues_state inv.stack _
    · rfl
  | retMany os =>
    simp only [execTerm]
    rw [rds ok]
    split
    · exact returnValues_state inv.stack _
    · rfl

theorem selectDestination_mem (kind : SelectKind) (v : FullVal) (cases : List (FullVal × Edge)) (fb : Edge) :
    selectDestination kind v cases fb = fb ∨ ∃ c ∈ cases, selectDestination kind v cases fb = c.2 := by
  unfold selectDestination
  cases h : cases.find? (fun (key, _) => kind.matches v key) with
  | none => exact .inl rfl
  | some c => exact .inr ⟨c, List.mem_of_find?_eq_some h, rfl⟩

/-- The per-extended-row facts the commuting lemma reads. -/
def ExtOk (s : State World) : ExtBlock → Prop
  | .primitive _ args writes failure => (∀ o ∈ args, CleanOp (In := In) (F := F) s.frame.point o) ∧
      (∀ d ∈ writes, Clean (In := In) (F := F) s.frame.point d) ∧
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 } ∧
      ∀ t, failure = some t → Same (In := In) s.frame.point { s.frame.point with pc := t }
  | .landing _ writes => (∀ d ∈ writes, Clean (In := In) (F := F) s.frame.point d) ∧
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 }
  | .caughtPrimitive _ args writes h => (∀ o ∈ args, CleanOp (In := In) (F := F) s.frame.point o) ∧
      (∀ d ∈ writes, Clean (In := In) (F := F) s.frame.point d) ∧
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 } ∧
      Same (In := In) s.frame.point { s.frame.point with pc := h.pc }
  | .caughtCall call h =>
      TermOk (In := In) (F := F) { s with frame := { s.frame with handlers := [h.handler] }, stack := [] } call ∧
      Same (In := In) s.frame.point { s.frame.point with pc := h.pc }
  | .select _ v cases fb => CleanOp (In := In) (F := F) s.frame.point v ∧
      EdgeOk (In := In) (F := F) s.frame.point fb ∧ ∀ c ∈ cases, EdgeOk (In := In) (F := F) s.frame.point c.2
  | .recvPeek m fl => Clean (In := In) (F := F) s.frame.point m ∧ Clean (In := In) (F := F) s.frame.point fl ∧
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 }
  | .recvWait d tmo resume => CleanOp (In := In) (F := F) s.frame.point d ∧
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 } ∧
      Same (In := In) s.frame.point { s.frame.point with pc := tmo } ∧ EdgeOk (In := In) (F := F) s.frame.point resume
  | .recvWaitForever resume =>
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 } ∧
      EdgeOk (In := In) (F := F) s.frame.point resume
  | .nifStart mo fo ao args writes _ => CleanOp (In := In) (F := F) s.frame.point mo ∧
      CleanOp (In := In) (F := F) s.frame.point fo ∧ CleanOp (In := In) (F := F) s.frame.point ao ∧
      (∀ o ∈ args, CleanOp (In := In) (F := F) s.frame.point o) ∧
      (∀ d ∈ writes, Clean (In := In) (F := F) s.frame.point d) ∧
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 }

theorem nifExports_fit : ExportsFit (In := In) (F := F) nifExports := by
  intro m n a pc h
  cases h


theorem nifFuns_fit : FunsFit (In := In) (F := F) nifFuns := by
  intro m i e h
  simp [nifFuns] at h

theorem execExt_state (runtime : Runtime World) {P : FullSsa.Program}
    (ef : ExportsFit (In := In) (F := F) P.exports) (ff : FunsFit (In := In) (F := F) P.funs)
    {s : State World} (inv : Inv (In := In) (F := F) s) {b : ExtBlock} (ok : ExtOk (In := In) (F := F) s b) :
    execExt runtime P (state In F s) b = step In F (execExt runtime P s b) := by
  have rd : ∀ {o : Operand}, CleanOp (In := In) (F := F) s.frame.point o →
      o.read (state In F s).frame.regs = o.read s.frame.regs := fun h => read_regs h
  have rds : ∀ {os : List Operand}, (∀ o ∈ os, CleanOp (In := In) (F := F) s.frame.point o) →
      os.mapM (Operand.read (state In F s).frame.regs) = os.mapM (Operand.read s.frame.regs) :=
    fun h => mapM_read_regs h
  cases b with
  | primitive op args writes failure =>
    obtain ⟨hr, hw, adv, hf⟩ := ok
    simp only [execExt]
    refine execExtPrimitive_state runtime hr hw adv fun p exc => ?_
    cases hfl : failure with
    | some t => exact jump_state (s := { s with process := p }) runtime (hf t hfl)
    | none => exact raise_state (s := { s with process := p }) inv.frame inv.stack exc
  | landing kind writes =>
    obtain ⟨hw, adv⟩ := ok
    simp only [execExt]
    have hc : (state In F s).frame.caught = s.frame.caught := rfl
    rw [hc]
    split
    · rename_i handler exc _
      split
      · have hb := bindResults_regs (r := s.frame.regs) hw (landingValues runtime kind exc)
        rw [show (state In F s).frame.regs = regs In F s.frame.point s.frame.regs from rfl, hb]
        cases bindResults s.frame.regs writes _ with
        | none => rfl
        | some r =>
          simp only [Option.map_some, step, state, frame, State.advance, State.atPc]
          rw [regs_same adv]
      · rfl
    · rfl
  | caughtPrimitive op args writes h =>
    obtain ⟨hr, hw, adv, hh⟩ := ok
    simp only [execExt]
    exact execExtPrimitive_state runtime hr hw adv fun p exc =>
      exceptionEdge_state (s := { s with process := p }) hh h.handler exc
  | caughtCall call h =>
    obtain ⟨tok, hh⟩ := ok
    simp only [execExt]
    have hhd : (state In F s).frame.handlers = s.frame.handlers := rfl
    rw [hhd]
    split
    · rfl
    · have innerInv : Inv (In := In) (F := F)
          ({ s with frame := { s.frame with handlers := [h.handler] }, stack := [] } : State World) :=
        ⟨fun hd m => by
          simp only [List.mem_singleton] at m
          subst m
          exact hh, fun c m => by cases m⟩
      have e := execTerm_state runtime ef ff innerInv tok
      exact (congrArg (finishCaughtCall (state In F s) h.handler) e).trans (finishCaughtCall_state s h.handler _)
  | select kind v cases fb =>
    obtain ⟨hv, hfb, hcs⟩ := ok
    simp only [execExt]
    rw [rd hv]
    split
    · rfl
    · rename_i value _
      have eo : EdgeOk (In := In) (F := F) s.frame.point (selectDestination kind value cases fb) := by
        rcases selectDestination_mem kind value cases fb with e | ⟨c, m, e⟩
        · rw [e]; exact hfb
        · rw [e]; exact hcs c m
      exact execEdge_state runtime eo.1 eo.2
  | recvPeek m fl =>
    obtain ⟨hm, hfl, adv⟩ := ok
    simp only [execExt, step]
    have pk : (fun slot => if m = slot then (runtime.lookIn s.process).mailbox.peek.map (·.value)
        else (state In F s).frame.regs slot : RegFile) =
        regs In F s.frame.point (fun slot => if m = slot then (runtime.lookIn s.process).mailbox.peek.map (·.value)
          else s.frame.regs slot) := by
      funext k
      simp only [state, frame, regs]
      by_cases e : m = k
      · subst e; simp only [if_true]; rw [if_neg hm]
      · simp [e]
    have pr : (state In F s).process = s.process := rfl
    rw [pr, pk, ← write_regs hfl]
    simp only [state, frame, State.advance, State.atPc, State.withRegs]
    rw [regs_same adv]
  | recvWait d tmo resume =>
    obtain ⟨hd, adv, ht, he⟩ := ok
    simp only [execExt]
    rw [rd hd]
    split
    · exact execWait_state runtime inv adv (fun t e => by cases e; exact ht) he.1 he.2
    · rfl
  | recvWaitForever resume =>
    obtain ⟨adv, he⟩ := ok
    exact execWait_state runtime inv adv (fun t e => by cases e) he.1 he.2
  | nifStart mo fo ao args writes boxed =>
    obtain ⟨hmo, hfo, hao, hargs, hw, adv⟩ := ok
    simp only [execExt]
    unfold execNifStart
    rw [rd hmo, rd hfo, rd hao]
    have pr : (state In F s).process = s.process := rfl
    have hhd : (state In F s).frame.handlers = s.frame.handlers := rfl
    rw [pr, hhd]
    split
    · split
      · split
        · rw [rds hargs]
          split
          · rename_i modAtom funAtom values _ _
            unfold nifCall
            exact apply_state runtime nifExports_fit nifFuns_fit inv ⟨fun h => absurd rfl h, by simp [CallMode.writes]⟩ _ _ _
          · rfl
        · rfl
      · have hb := bindResults_regs (r := s.frame.regs) hw (writes.map fun _ => nifFalse boxed)
        rw [show (state In F s).frame.regs = regs In F s.frame.point s.frame.regs from rfl, hb]
        cases bindResults s.frame.regs writes _ with
        | none => rfl
        | some r =>
          simp only [Option.map_some]
          exact congrArg (TracedStep.next []) (advance_withRegs_state adv)
    · rfl

/-- The per-row facts the commuting lemma reads. -/
def BlockOk (s : State World) : Block → Prop
  | .prim b => (∀ o ∈ b.args, CleanOp (In := In) (F := F) s.frame.point o) ∧
      (∀ d ∈ b.replacements, Clean (In := In) (F := F) s.frame.point d) ∧
      Same (In := In) s.frame.point { s.frame.point with pc := s.frame.point.pc + 1 } ∧
      ∀ t, b.failBlock = some t → Same (In := In) s.frame.point { s.frame.point with pc := t }
  | .control t => TermOk (In := In) (F := F) s t
  | .ext b => ExtOk (In := In) (F := F) s b

theorem exec_state (runtime : Runtime World) {P : FullSsa.Program}
    (ef : ExportsFit (In := In) (F := F) P.exports) (ff : FunsFit (In := In) (F := F) P.funs)
    {s : State World} (inv : Inv (In := In) (F := F) s) {b : Block} (ok : BlockOk (In := In) (F := F) s b) :
    exec runtime P (state In F s) b = step In F (exec runtime P s b) := by
  cases b with
  | prim b => exact execPrim_state runtime inv ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | control t => exact execTerm_state runtime ef ff inv ok
  | ext b => exact execExt_state runtime ef ff inv ok

/-- **Scrubbing commutes with a step** of a row that reads and writes no fresh slot. -/
theorem step_state (runtime : Runtime World) {P : FullSsa.Program}
    (ef : ExportsFit (In := In) (F := F) P.exports) (ff : FunsFit (In := In) (F := F) P.funs)
    {s : State World} (inv : Inv (In := In) (F := F) s)
    (ok : ∀ b, (P.blocks s.currentModule)[s.frame.point.pc]? = some b → BlockOk (In := In) (F := F) s b) :
    FullSsa.step runtime P (state In F s) = step In F (FullSsa.step runtime P s) := by
  unfold FullSsa.step
  have cm : (state In F s).currentModule = s.currentModule := rfl
  have pc : (state In F s).frame.point.pc = s.frame.point.pc := rfl
  rw [cm, pc]
  split
  · rfl
  · rename_i b hb
    exact exec_state runtime ef ff inv (ok b hb)

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Scrub
