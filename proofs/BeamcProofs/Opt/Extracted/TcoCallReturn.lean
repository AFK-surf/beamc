/-
  Front A-26: Zero-Callback Concrete Bridge for `opt.tco.tco` on `CoreToFullSsa.program`

  Part 3c (`TcoCallReturn.lean`):
  Shared call, return, raise, export, closure, and apply step lemmas
  for both `.body` (inside `fi`) and `.ext` (outside `fi`) frames.
-/
import BeamcProofs.Opt.Extracted.TcoTailSteps
import BeamcProofs.Opt.FullPassSound.Licm.Budget

namespace BeamcProofs.Opt.Extracted.TcoConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation (SameProcess)

namespace TcoEnv

variable {p q : ssa.SsaProgram} {fi : Usize}
  {external : Exports} {source target : Program}
  {edit : TcoConcreteEdit p q fi} {hpwf : TcoProgramWf p fi external}
  {hsrc : CoreToFullSsa.program p external = some source}
  {htgt : CoreToFullSsa.program q external = some target}

/-! ### 1. Process, trace & primitive invariance under `SameProcess` -/

theorem sameProcess_eq_with_reds {World : Type} {pS pT : Process World} (h : SameProcess pS pT) :
    pS = { pT with reds := pS.reds } := by
  cases pS; cases pT
  simp only [SameProcess, Process.mk.injEq] at h
  obtain ⟨rfl, _, rfl, rfl, rfl⟩ := h
  rfl

theorem prim_eval_sameProcess {World : Type} (runtime : Runtime World) (caller : Nat)
    {pS pT : Process World} (hproc : SameProcess pS pT) (op : Prim) (args : List FullVal) :
    op.eval runtime caller pS args =
      FullPassSound.Licm.outcomeBudget pS.reds (op.eval runtime caller pT args) := by
  rw [sameProcess_eq_with_reds hproc]
  exact FullPassSound.Licm.primitive_budget runtime caller pT pS.reds op args

theorem sameProcess_withWorld {World : Type} {pS pT : Process World}
    (h : SameProcess pS pT) (w : World) :
    SameProcess { pS with world := w } { pT with world := w } := by
  rw [sameProcess_eq_with_reds h]; rfl

theorem sameProcess_withMailbox {World : Type} {pS pT : Process World}
    (h : SameProcess pS pT) (mb : Mailbox) :
    SameProcess { pS with mailbox := mb } { pT with mailbox := mb } := by
  rw [sameProcess_eq_with_reds h]; rfl

theorem sameProcess_withWorldMailbox {World : Type} {pS pT : Process World}
    (h : SameProcess pS pT) (w : World) (mb : Mailbox) :
    SameProcess { pS with world := w, mailbox := mb } { pT with world := w, mailbox := mb } := by
  rw [sameProcess_eq_with_reds h]; rfl

theorem eraseRuntimeEvents_append (a b : Trace) :
    eraseRuntimeEvents (a ++ b) = eraseRuntimeEvents a ++ eraseRuntimeEvents b := by
  induction a with
  | nil => rfl
  | cons e rest ih =>
    unfold eraseRuntimeEvents at ih ⊢
    simp only [List.cons_append, List.filter_cons]
    split <;> simp [ih]

theorem tracedStep_prepend_prepend {α : Type} (a b : Trace) (x : TracedStep α) :
    (x.prepend b).prepend a = x.prepend (a ++ b) := by
  cases x <;> simp [TracedStep.prepend, List.append_assoc]

/-! ### 2. Exception unwinding (`raise`) with empty handlers -/

theorem unwind_empty_handlers {World : Type} (proc : Process World) (exc : Exception)
    (frame : Frame) (stack : List Continuation)
    (hf : frame.handlers = []) (hs : ∀ c ∈ stack, c.frame.handlers = [])
    (hp : ∀ c ∈ stack, c.callHandler = none) :
    unwind proc exc frame stack = .done [.evExit exc] (.exited exc) := by
  induction stack generalizing frame with
  | nil =>
    unfold unwind; rw [hf]
  | cons c rest ih =>
    unfold unwind; rw [hf]
    simp only [hp c (List.mem_cons_self ..)]
    exact ih c.frame (hs c (List.mem_cons_self ..)) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))

theorem stack_plain (env : TcoEnv edit hpwf hsrc htgt)
    {sStk tStk : List Continuation} (hstack : List.Forall₂ env.TcoContRel sStk tStk) :
    (∀ c ∈ sStk, c.callHandler = none) ∧ (∀ c ∈ tStk, c.callHandler = none) := by
  induction hstack with
  | nil => exact ⟨by simp, by simp⟩
  | cons hc _ ih =>
    cases hc with
    | body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpS hpT =>
      exact ⟨fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hpS; exact ih.1 c h,
             fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hpT; exact ih.2 c h⟩
    | ext _ _ _ _ _ _ _ _ _ _ hpS hpT =>
      exact ⟨fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hpS; exact ih.1 c h,
             fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hpT; exact ih.2 c h⟩

theorem stack_handlers_empty (env : TcoEnv edit hpwf hsrc htgt)
    {sStk tStk : List Continuation} (hstack : List.Forall₂ env.TcoContRel sStk tStk) :
    (∀ c ∈ sStk, c.frame.handlers = []) ∧ (∀ c ∈ tStk, c.frame.handlers = []) := by
  induction hstack with
  | nil => exact ⟨by simp, by simp⟩
  | cons hc _ ih =>
    cases hc with
    | body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hhS hhT _ _ _ _ =>
      exact ⟨fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hhS; exact ih.1 c h,
             fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hhT; exact ih.2 c h⟩
    | ext _ _ _ _ hhS hhT _ _ _ _ =>
      exact ⟨fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hhS; exact ih.1 c h,
             fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hhT; exact ih.2 c h⟩

theorem tco_raise_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t s1 t1 : State World}
    {preS preT : Trace} {exc : Exception}
    (hstepS : FullSsa.step runtime source s = (s1.raise exc).prepend preS)
    (hstepT : FullSsa.step runtime target t = (t1.raise exc).prepend preT)
    (hpre : eraseRuntimeEvents preS = eraseRuntimeEvents preT)
    (hhS : s1.frame.handlers = []) (hhT : t1.frame.handlers = [])
    (hstack : List.Forall₂ env.TcoContRel s1.stack t1.stack) :
    TcoStepResult runtime env s t := by
  obtain ⟨hsH, htH⟩ := env.stack_handlers_empty hstack
  obtain ⟨hsP, htP⟩ := env.stack_plain hstack
  have hS : FullSsa.step runtime source s = .done (preS ++ [.evExit exc]) (.exited exc) := by
    rw [hstepS, State.raise, unwind_empty_handlers _ _ _ _ hhS hsH hsP]; rfl
  have hT : FullSsa.step runtime target t = .done (preT ++ [.evExit exc]) (.exited exc) := by
    rw [hstepT, State.raise, unwind_empty_handlers _ _ _ _ hhT htH htP]; rfl
  exact TcoStepResult.of_lockstep_done hS hT
    (by rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, hpre])

/-! ### 3. Continuation resume & `returnValues` -/

theorem tco_cont_resume (env : TcoEnv edit hpwf hsrc htgt) {cS cT : Continuation}
    (hc : env.TcoContRel cS cT) (vals : List FullVal) :
    (cS.frame.regs.writeMany (cS.workerDsts.getD [cS.dst]) vals = none ∧
     cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals = none) ∨
    ∃ rS rT,
      cS.frame.regs.writeMany (cS.workerDsts.getD [cS.dst]) vals = some rS ∧
      cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals = some rT ∧
      env.TcoFrameRel { cS.frame with regs := rS } { cT.frame with regs := rT } := by
  cases hc with
  | body b pos origBlk relBlk rewBlk dsts hb hrelB hrewB hpos _ hstep hptS hptT hregs hhS hhT hcS hcT hdS hdT =>
    rw [hdS, hdT]
    have hwriteLen : ∀ (ds : List Nat) (r : RegFile) (vs : List FullVal),
        (r.writeMany ds vs = none ∧ ds.length ≠ vs.length) ∨
        (∃ r', r.writeMany ds vs = some r' ∧ ds.length = vs.length) := by
      intro ds; induction ds with
      | nil =>
        intro r vs; cases vs with
        | nil => exact .inr ⟨r, rfl, rfl⟩
        | cons _ _ => exact .inl ⟨rfl, by simp⟩
      | cons d rest ih =>
        intro r vs; cases vs with
        | nil => exact .inl ⟨rfl, by simp⟩
        | cons v ws =>
          rcases ih (r.write d v) ws with ⟨hn, hne⟩ | ⟨r', hs, heq⟩
          · exact .inl ⟨hn, by simp [hne]⟩
          · exact .inr ⟨r', hs, by simp [heq]⟩
    rcases hwriteLen (dsts.map (CoreToFullSsa.slot env.entryS)) cS.frame.regs vals with ⟨hnS, hne⟩ | ⟨rS, hsS, heq⟩
    · rcases hwriteLen (dsts.map (CoreToFullSsa.slot env.entryT)) cT.frame.regs vals with ⟨hnT, _⟩ | ⟨_, _, heqT⟩
      · exact .inl ⟨hnS, hnT⟩
      · simp at hne heqT; omega
    · rcases hwriteLen (dsts.map (CoreToFullSsa.slot env.entryT)) cT.frame.regs vals with ⟨_, hneT⟩ | ⟨rT, hsT, _⟩
      · simp at heq hneT; omega
      · refine .inr ⟨rS, rT, hsS, hsT, .body b (pos + 1) origBlk relBlk rewBlk hb hrelB hrewB
          (Nat.succ_le_of_lt hpos) hptS hptT ?_ hhS hhT hcS hcT⟩
        exact env.bodyRegs_writeMany hregs hstep hsS hsT
  | ext hmod hok hpc hregs hhS hhT hcS hcT hdst hwDsts =>
    rw [hregs, hdst, hwDsts]
    cases hw : cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r' => exact .inr ⟨r', r', rfl, rfl, .ext hmod hok hpc rfl hhS hhT hcS hcT⟩

theorem tco_returnValues_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t s1 t1 : State World}
    {preS preT : Trace} {vals : List FullVal}
    (hstepS : FullSsa.step runtime source s = (returnValues s1 vals).prepend preS)
    (hstepT : FullSsa.step runtime target t = (returnValues t1 vals).prepend preT)
    (hpre : eraseRuntimeEvents preS = eraseRuntimeEvents preT)
    (hstack : List.Forall₂ env.TcoContRel s1.stack t1.stack)
    (hproc : SameProcess s1.process t1.process) :
    TcoStepResult runtime env s t := by
  cases hsStk : s1.stack with
  | nil =>
    rw [hsStk] at hstack
    have htStk : t1.stack = [] := List.forall₂_nil_left_iff.mp hstack
    cases vals with
    | nil => exact TcoStepResult.of_stuck (by rw [hstepT]; simp [returnValues, htStk, TracedStep.prepend])
    | cons v rest =>
      cases rest with
      | nil =>
        have hS : FullSsa.step runtime source s = .done (preS ++ [.evReturn v]) (.returned v) := by
          rw [hstepS]; simp [returnValues, hsStk, TracedStep.prepend]
        have hT : FullSsa.step runtime target t = .done (preT ++ [.evReturn v]) (.returned v) := by
          rw [hstepT]; simp [returnValues, htStk, TracedStep.prepend]
        exact TcoStepResult.of_lockstep_done hS hT
          (by rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, hpre])
      | cons _ _ =>
        exact TcoStepResult.of_stuck (by rw [hstepT]; simp [returnValues, htStk, TracedStep.prepend])
  | cons cS restS =>
    rw [hsStk] at hstack
    cases htStk : t1.stack with
    | nil => rw [htStk] at hstack; cases hstack
    | cons cT restT =>
      rw [htStk] at hstack
      cases hstack with
      | cons hc hrest =>
        rcases env.tco_cont_resume hc vals with ⟨_, hnT⟩ | ⟨rS, rT, hsS, hsT, hfr⟩
        · exact TcoStepResult.of_stuck (by rw [hstepT]; simp [returnValues, htStk, hnT, TracedStep.prepend])
        · have hS : FullSsa.step runtime source s = .next (preS ++ []) ⟨{ cS.frame with regs := rS }, restS, s1.process⟩ := by
            rw [hstepS]; simp [returnValues, hsStk, hsS, TracedStep.prepend]
          have hT : FullSsa.step runtime target t = .next (preT ++ []) ⟨{ cT.frame with regs := rT }, restT, t1.process⟩ := by
            rw [hstepT]; simp [returnValues, htStk, hsT, TracedStep.prepend]
          exact TcoStepResult.of_lockstep_next hS hT
            (by simp [List.append_nil, hpre]) ⟨hfr, hrest, hproc⟩

/-! ### 4. Call mode relation & `enterCall` / `callLocal` / `invokeExport` / `callExt` / `apply` / `callFun` -/

/-- Correspondence between call modes of matching call sites in `source` and `target`. -/
inductive TcoCallModeRel {World : Type} (env : TcoEnv edit hpwf hsrc htgt)
    (s t : State World) : CallMode → CallMode → Prop where
  | tail : TcoCallModeRel env s t .tail .tail
  | keep (dstS dstT : Nat)
      (hcont : env.TcoContRel ⟨s.advance.frame, dstS, none, none⟩ ⟨t.advance.frame, dstT, none, none⟩) :
      TcoCallModeRel env s t (.keep dstS) (.keep dstT)
  | keepMany (dstsS dstsT : List Nat)
      (hcont : env.TcoContRel ⟨s.advance.frame, 0, some dstsS, none⟩ ⟨t.advance.frame, 0, some dstsT, none⟩)
      (hlen : dstsS.length = dstsT.length) :
      TcoCallModeRel env s t (.keepMany dstsS) (.keepMany dstsT)

theorem tco_enterCall_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t s1 t1 : State World}
    {preS preT : Trace} {m pcS pcT : Nat} {vals : List FullVal} {modeS modeT : CallMode}
    (hstepS : FullSsa.step runtime source s = (enterCall s1 ⟨m, pcS⟩ vals modeS).prepend preS)
    (hstepT : FullSsa.step runtime target t = (enterCall t1 ⟨m, pcT⟩ vals modeT).prepend preT)
    (hpre : eraseRuntimeEvents preS = eraseRuntimeEvents preT)
    (hfrEqS : s1.frame = s.frame) (hfrEqT : t1.frame = t.frame)
    (hstkEqS : s1.stack = s.stack) (hstkEqT : t1.stack = t.stack)
    (hmode : env.TcoCallModeRel s t modeS modeT)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s1.process t1.process)
    (htgtPt : (m = env.modAtom ∧ pcS = env.base ∧ pcT = env.base) ∨
              (env.extPcOk m pcS ∧ pcT = env.shiftPc m pcS)) :
    TcoStepResult runtime env s t := by
  have hfrNext : env.TcoFrameRel
      ⟨⟨m, pcS⟩, fun reg => vals[reg]?, [], none⟩
      ⟨⟨m, pcT⟩, fun reg => vals[reg]?, [], none⟩ := by
    rcases htgtPt with ⟨rfl, rfl, rfl⟩ | ⟨hok, hpc⟩
    · exact .trampoline rfl rfl (fun _ _ => rfl) rfl rfl rfl rfl
    · exact .ext rfl hok hpc rfl rfl rfl rfl rfl
  have hadvS : s1.advance.frame = s.advance.frame := by simp [State.advance, State.atPc, hfrEqS]
  have hadvT : t1.advance.frame = t.advance.frame := by simp [State.advance, State.atPc, hfrEqT]
  cases hmode with
  | tail =>
    exact TcoStepResult.of_lockstep_next
      (s' := ⟨⟨⟨m, pcS⟩, fun reg => vals[reg]?, [], none⟩, s1.stack, s1.process⟩)
      (t' := ⟨⟨⟨m, pcT⟩, fun reg => vals[reg]?, [], none⟩, t1.stack, t1.process⟩)
      (hstepS.trans (by simp [enterCall, TracedStep.prepend]))
      (hstepT.trans (by simp [enterCall, TracedStep.prepend]))
      hpre ⟨hfrNext, by rw [hstkEqS, hstkEqT]; exact hstack, hproc⟩
  | keep dstS dstT hcont =>
    exact TcoStepResult.of_lockstep_next
      (s' := ⟨⟨⟨m, pcS⟩, fun reg => vals[reg]?, [], none⟩, ⟨s1.advance.frame, dstS, none, none⟩ :: s1.stack, s1.process⟩)
      (t' := ⟨⟨⟨m, pcT⟩, fun reg => vals[reg]?, [], none⟩, ⟨t1.advance.frame, dstT, none, none⟩ :: t1.stack, t1.process⟩)
      (hstepS.trans (by simp [enterCall, TracedStep.prepend]))
      (hstepT.trans (by simp [enterCall, TracedStep.prepend]))
      hpre ⟨hfrNext, by rw [hadvS, hadvT, hstkEqS, hstkEqT]; exact .cons hcont hstack, hproc⟩
  | keepMany dstsS dstsT hcont _ =>
    exact TcoStepResult.of_lockstep_next
      (s' := ⟨⟨⟨m, pcS⟩, fun reg => vals[reg]?, [], none⟩, ⟨s1.advance.frame, 0, some dstsS, none⟩ :: s1.stack, s1.process⟩)
      (t' := ⟨⟨⟨m, pcT⟩, fun reg => vals[reg]?, [], none⟩, ⟨t1.advance.frame, 0, some dstsT, none⟩ :: t1.stack, t1.process⟩)
      (hstepS.trans (by simp [enterCall, TracedStep.prepend]))
      (hstepT.trans (by simp [enterCall, TracedStep.prepend]))
      hpre ⟨hfrNext, by rw [hadvS, hadvT, hstkEqS, hstkEqT]; exact .cons hcont hstack, hproc⟩

theorem tco_callLocal_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    {pcS pcT : Nat} {vals : List FullVal} {modeS modeT : CallMode}
    (hstepS : FullSsa.step runtime source s = callLocal runtime s pcS vals modeS)
    (hstepT : FullSsa.step runtime target t = callLocal runtime t pcT vals modeT)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hmode : env.TcoCallModeRel s t modeS modeT)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s.process t.process)
    (htgtPt : (s.frame.point.modAtom = env.modAtom ∧ pcS = env.base ∧ pcT = env.base) ∨
              (env.extPcOk s.frame.point.modAtom pcS ∧ pcT = env.shiftPc s.frame.point.modAtom pcS)) :
    TcoStepResult runtime env s t := by
  have hS : FullSsa.step runtime source s =
      (enterCall (s.charge runtime 1).2 ⟨s.frame.point.modAtom, pcS⟩ vals modeS).prepend (s.charge runtime 1).1 := by
    rw [hstepS]; rfl
  have hT : FullSsa.step runtime target t =
      (enterCall (t.charge runtime 1).2 ⟨s.frame.point.modAtom, pcT⟩ vals modeT).prepend (t.charge runtime 1).1 := by
    rw [hstepT]; simp only [callLocal, State.currentModule, State.charge, hmod]
  exact env.tco_enterCall_step runtime hS hT
    ((charge_erase_eq runtime s.process.reds 1).trans (charge_erase_eq runtime t.process.reds 1).symm)
    rfl rfl rfl rfl hmode hstack (sameProcess_charge runtime hproc 1 1) htgtPt

theorem tco_invokeExport_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t s1 t1 : State World}
    {preS preT : Trace} {modA funA : Nat} {vals : List FullVal} {modeS modeT : CallMode}
    (hstepS : FullSsa.step runtime source s =
      (invokeExport runtime source.exports s1 modA funA vals modeS).prepend preS)
    (hstepT : FullSsa.step runtime target t =
      (invokeExport runtime target.exports t1 modA funA vals modeT).prepend preT)
    (hpre : eraseRuntimeEvents preS = eraseRuntimeEvents preT)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hfrEqS : s1.frame = s.frame) (hfrEqT : t1.frame = t.frame)
    (hstkEqS : s1.stack = s.stack) (hstkEqT : t1.stack = t.stack)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hmode : env.TcoCallModeRel s t modeS modeT)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s1.process t1.process) :
    TcoStepResult runtime env s t := by
  have hbuiltin : ∀ (expS : source.exports modA funA vals.length = .builtin)
      (expT : target.exports modA funA vals.length = .builtin), TcoStepResult runtime env s t := by
    intro expS expT
    have hmod1 : s1.currentModule = t1.currentModule := by simp [State.currentModule, hfrEqS, hfrEqT, hmod]
    have hpeq := sameProcess_eq_with_reds hproc
    have hworld : s1.process.world = t1.process.world := by rw [hpeq]
    cases hinv : runtime.invokeBif t1.process.world
        (BifRequest.at runtime.atoms t1.currentModule modA funA vals) with
    | mk outcome world' =>
      have hcbS : runtime.callBif s1.process s1.currentModule modA funA vals =
          (outcome, { s1.process with world := world' },
           (BifRequest.at runtime.atoms t1.currentModule modA funA vals).event outcome) := by
        simp only [Runtime.callBif, hmod1, hworld, hinv]
      have hcbT : runtime.callBif t1.process t1.currentModule modA funA vals =
          (outcome, { t1.process with world := world' },
           (BifRequest.at runtime.atoms t1.currentModule modA funA vals).event outcome) := by
        simp only [Runtime.callBif, hinv]
      set ev := (BifRequest.at runtime.atoms t1.currentModule modA funA vals).event outcome
      have hproc' : SameProcess { s1.process with world := world' } { t1.process with world := world' } :=
        sameProcess_withWorld hproc world'
      cases outcome with
      | raised exc =>
        have hS : FullSsa.step runtime source s =
            (({ s1 with process := { s1.process with world := world' } }).raise exc).prepend (preS ++ [ev]) := by
          rw [hstepS]; simp only [invokeExport, expS, hcbS, tracedStep_prepend_prepend]
        have hT : FullSsa.step runtime target t =
            (({ t1 with process := { t1.process with world := world' } }).raise exc).prepend (preT ++ [ev]) := by
          rw [hstepT]; simp only [invokeExport, expT, hcbT, tracedStep_prepend_prepend]
        exact env.tco_raise_step runtime hS hT
          (by rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, hpre])
          (by simp [hfrEqS, hhS]) (by simp [hfrEqT, hhT]) (by simp [hstkEqS, hstkEqT, hstack])
      | returned val =>
        cases hmode with
        | tail =>
          have hS : FullSsa.step runtime source s =
              (returnValues { s1 with process := { s1.process with world := world' } } [val]).prepend (preS ++ [ev]) := by
            rw [hstepS]; simp only [invokeExport, expS, hcbS, tracedStep_prepend_prepend]; rfl
          have hT : FullSsa.step runtime target t =
              (returnValues { t1 with process := { t1.process with world := world' } } [val]).prepend (preT ++ [ev]) := by
            rw [hstepT]; simp only [invokeExport, expT, hcbT, tracedStep_prepend_prepend]; rfl
          exact env.tco_returnValues_step runtime hS hT
            (by rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, hpre])
            (by simp [hstkEqS, hstkEqT, hstack]) hproc'
        | keep dstS dstT hcont =>
          rcases env.tco_cont_resume hcont [val] with ⟨_, hnT⟩ | ⟨rS, rT, hsS, hsT, hfr⟩
          · simp [RegFile.writeMany] at hnT
          · simp only [Option.getD, RegFile.writeMany, Option.some.injEq] at hsS hsT
            subst rS; subst rT
            have hS : FullSsa.step runtime source s = .next ((preS ++ [ev]) ++ [])
                (({ s1 with process := { s1.process with world := world' } }).advance.withRegs
                  (s1.frame.regs.write dstS val)) := by
              rw [hstepS]; simp only [invokeExport, expS, hcbS, tracedStep_prepend_prepend]; rfl
            have hT : FullSsa.step runtime target t = .next ((preT ++ [ev]) ++ [])
                (({ t1 with process := { t1.process with world := world' } }).advance.withRegs
                  (t1.frame.regs.write dstT val)) := by
              rw [hstepT]; simp only [invokeExport, expT, hcbT, tracedStep_prepend_prepend]; rfl
            have hfr' : env.TcoFrameRel
                (({ s1 with process := { s1.process with world := world' } }).advance.withRegs
                  (s1.frame.regs.write dstS val)).frame
                (({ t1 with process := { t1.process with world := world' } }).advance.withRegs
                  (t1.frame.regs.write dstT val)).frame := by
              simpa [State.advance, State.atPc, State.withRegs, hfrEqS, hfrEqT] using hfr
            exact TcoStepResult.of_lockstep_next hS hT
              (by simp only [List.append_nil]; rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, hpre])
              ⟨hfr', by simpa [State.advance, State.atPc, State.withRegs, hstkEqS, hstkEqT] using hstack, hproc'⟩
        | keepMany dstsS dstsT hcont hlen =>
          cases dstsS with
          | nil =>
            cases dstsT with
            | nil => exact TcoStepResult.of_stuck (by rw [hstepT]; simp [invokeExport, expT, hcbT, tracedStep_prepend_prepend]; rfl)
            | cons _ _ => simp at hlen
          | cons dS restS =>
            cases dstsT with
            | nil => simp at hlen
            | cons dT restT =>
              cases restS with
              | cons _ _ =>
                cases restT with
                | nil => simp at hlen
                | cons _ _ =>
                  exact TcoStepResult.of_stuck (by rw [hstepT]; simp [invokeExport, expT, hcbT, tracedStep_prepend_prepend]; rfl)
              | nil =>
                cases restT with
                | cons _ _ => simp at hlen
                | nil =>
                  rcases env.tco_cont_resume hcont [val] with ⟨_, hnT⟩ | ⟨rS, rT, hsS, hsT, hfr⟩
                  · simp [RegFile.writeMany] at hnT
                  · simp only [Option.getD, RegFile.writeMany, Option.some.injEq] at hsS hsT
                    subst rS; subst rT
                    have hS : FullSsa.step runtime source s = .next ((preS ++ [ev]) ++ [])
                        (({ s1 with process := { s1.process with world := world' } }).advance.withRegs
                          (s1.frame.regs.write dS val)) := by
                      rw [hstepS]; simp only [invokeExport, expS, hcbS, tracedStep_prepend_prepend]; rfl
                    have hT : FullSsa.step runtime target t = .next ((preT ++ [ev]) ++ [])
                        (({ t1 with process := { t1.process with world := world' } }).advance.withRegs
                          (t1.frame.regs.write dT val)) := by
                      rw [hstepT]; simp only [invokeExport, expT, hcbT, tracedStep_prepend_prepend]; rfl
                    have hfr' : env.TcoFrameRel
                        (({ s1 with process := { s1.process with world := world' } }).advance.withRegs
                          (s1.frame.regs.write dS val)).frame
                        (({ t1 with process := { t1.process with world := world' } }).advance.withRegs
                          (t1.frame.regs.write dT val)).frame := by
                      simpa [State.advance, State.atPc, State.withRegs, hfrEqS, hfrEqT] using hfr
                    exact TcoStepResult.of_lockstep_next hS hT
                      (by simp only [List.append_nil]; rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, hpre])
                      ⟨hfr', by simpa [State.advance, State.atPc, State.withRegs, hstkEqS, hstkEqT] using hstack, hproc'⟩
  have hundef : ∀ (expS : source.exports modA funA vals.length = .undefined)
      (expT : target.exports modA funA vals.length = .undefined), TcoStepResult runtime env s t := by
    intro expS expT
    exact env.tco_raise_step runtime
      (by rw [hstepS]; simp only [invokeExport, expS]; rfl)
      (by rw [hstepT]; simp only [invokeExport, expT]; rfl)
      hpre (by rw [hfrEqS]; exact hhS) (by rw [hfrEqT]; exact hhT)
      (by rw [hstkEqS, hstkEqT]; exact hstack)
  cases hexpId : (CoreToFullSsa.programLink p).exportId modA funA vals.length with
  | none =>
    obtain ⟨hSext, hText⟩ := env.info.exportsEqExternal modA funA vals.length hexpId
    cases hext : external modA funA vals.length with
    | builtin => exact hbuiltin (hSext.trans hext) (hText.trans hext)
    | undefined => exact hundef (hSext.trans hext) (hText.trans hext)
    | function pc =>
      have hneMod : modA ≠ env.modAtom := fun heq => by
        subst heq; exact hpwf.externalNoMod edit.original edit.sourceFn funA vals.length pc hext
      exact env.tco_enterCall_step runtime
        (by rw [hstepS]; simp only [invokeExport, hSext, hext]; rfl)
        (by rw [hstepT]; simp only [invokeExport, hText, hext]; rfl)
        hpre hfrEqS hfrEqT hstkEqS hstkEqT hmode hstack hproc
        (.inr ⟨fun hm => absurd hm hneMod, by simp [shiftPc, hneMod]⟩)
  | some id =>
    obtain ⟨⟨hSnb, hTnb⟩, hUndefIff, hFnS, hFnT⟩ := env.info.exportsInternal modA funA vals.length id hexpId
    cases hse : source.exports modA funA vals.length with
    | builtin => exact absurd hse hSnb
    | undefined => exact hundef hse (hUndefIff.mp hse)
    | function sp =>
      obtain ⟨tp, hte, hrel⟩ := hFnS sp hse
      have htgtPt : (modA = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
          (env.extPcOk modA sp ∧ tp = env.shiftPc modA sp) := by
        rcases hrel with ⟨hm, hsp, htp, _⟩ | ⟨hok, htp⟩
        · exact .inl ⟨hm, hsp, htp⟩
        · exact .inr ⟨hok, htp⟩
      exact env.tco_enterCall_step runtime
        (by rw [hstepS]; simp only [invokeExport, hse]; rfl)
        (by rw [hstepT]; simp only [invokeExport, hte])
        hpre hfrEqS hfrEqT hstkEqS hstkEqT hmode hstack hproc htgtPt

theorem tco_callExt_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    {modA funA : Nat} {vals : List FullVal} {modeS modeT : CallMode}
    (hstepS : FullSsa.step runtime source s = callExt runtime source.exports s modA funA vals modeS)
    (hstepT : FullSsa.step runtime target t = callExt runtime target.exports t modA funA vals modeT)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hmode : env.TcoCallModeRel s t modeS modeT)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s.process t.process) :
    TcoStepResult runtime env s t :=
  env.tco_invokeExport_step runtime hstepS hstepT
    ((charge_erase_eq runtime s.process.reds 1).trans (charge_erase_eq runtime t.process.reds 1).symm)
    hmod rfl rfl rfl rfl hhS hhT hmode hstack (sameProcess_charge runtime hproc 1 1)

theorem tco_apply_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    {modVal funVal : FullVal} {vals : List FullVal} {modeS modeT : CallMode}
    (hstepS : FullSsa.step runtime source s = apply runtime source.exports s modVal funVal vals modeS)
    (hstepT : FullSsa.step runtime target t = apply runtime target.exports t modVal funVal vals modeT)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hmode : env.TcoCallModeRel s t modeS modeT)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s.process t.process) :
    TcoStepResult runtime env s t := by
  have hchPre : eraseRuntimeEvents (s.charge runtime 1).1 = eraseRuntimeEvents (t.charge runtime 1).1 :=
    (charge_erase_eq runtime s.process.reds 1).trans (charge_erase_eq runtime t.process.reds 1).symm
  cases modVal with
  | atom modA =>
    cases funVal with
    | atom funA =>
      exact env.tco_invokeExport_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
        (by rw [hstepS]; simp only [apply, tracedStep_prepend_prepend]; rfl)
        (by rw [hstepT]; simp only [apply, tracedStep_prepend_prepend]; rfl)
        (by rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, hchPre])
        hmod rfl rfl rfl rfl hhS hhT hmode hstack (sameProcess_charge runtime hproc 1 1)
    | _ =>
      exact env.tco_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
        (by rw [hstepS]; rfl) (by rw [hstepT]; rfl) hchPre hhS hhT hstack
  | _ =>
    exact env.tco_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
      (by rw [hstepS]; rfl) (by rw [hstepT]; rfl) hchPre hhS hhT hstack

theorem tco_callFun_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    {funVal : FullVal} {vals : List FullVal} {modeS modeT : CallMode}
    (hstepS : FullSsa.step runtime source s = callFun runtime source.exports source.funs s funVal vals modeS)
    (hstepT : FullSsa.step runtime target t = callFun runtime target.exports target.funs t funVal vals modeT)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hmode : env.TcoCallModeRel s t modeS modeT)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s.process t.process) :
    TcoStepResult runtime env s t := by
  have hchPre : eraseRuntimeEvents (s.charge runtime 1).1 = eraseRuntimeEvents (t.charge runtime 1).1 :=
    (charge_erase_eq runtime s.process.reds 1).trans (charge_erase_eq runtime t.process.reds 1).symm
  cases funVal with
  | fn tgt captures =>
    have hpreEv : eraseRuntimeEvents ((s.charge runtime 1).1 ++ [.evFunCall tgt vals]) =
        eraseRuntimeEvents ((t.charge runtime 1).1 ++ [.evFunCall tgt vals]) := by
      rw [eraseRuntimeEvents_append, eraseRuntimeEvents_append, hchPre]
    cases tgt with
    | «local» modA idx arity =>
      by_cases har : vals.length ≠ arity
      · exact env.tco_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
          (by rw [hstepS]; dsimp only [callFun]; rw [tracedStep_prepend_prepend]; simp [har]; rfl)
          (by rw [hstepT]; dsimp only [callFun]; rw [tracedStep_prepend_prepend]; simp [har])
          hpreEv hhS hhT hstack
      · cases hft : target.funs modA idx with
        | none =>
          exact TcoStepResult.of_stuck
            (by rw [hstepT]; simp only [callFun, har, ↓reduceIte, hft, TracedStep.prepend])
        | some te =>
          obtain ⟨se, hfs, hsig, hrel⟩ := env.info.funsRelT modA idx te hft
          by_cases hsigOk : te.signature = ⟨arity, captures.length⟩
          · have hsigOkS : se.signature = ⟨arity, captures.length⟩ := hsig.symm ▸ hsigOk
            have htgtPt : (modA = env.modAtom ∧ se.pc = env.base ∧ te.pc = env.base) ∨
                (env.extPcOk modA se.pc ∧ te.pc = env.shiftPc modA se.pc) := by
              rcases hrel with ⟨hm, hsp, htp, _, _⟩ | ⟨hok, htp⟩
              · exact .inl ⟨hm, hsp, htp⟩
              · exact .inr ⟨hok, htp⟩
            exact env.tco_enterCall_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
              (by rw [hstepS]; simp only [callFun, har, ↓reduceIte, hfs, hsigOkS, tracedStep_prepend_prepend]; rfl)
              (by rw [hstepT]; simp only [callFun, har, ↓reduceIte, hft, hsigOk, tracedStep_prepend_prepend])
              hpreEv rfl rfl rfl rfl hmode hstack (sameProcess_charge runtime hproc 1 1) htgtPt
          · exact TcoStepResult.of_stuck
              (by rw [hstepT]; simp only [callFun, har, ↓reduceIte, hft, hsigOk, TracedStep.prepend])
    | exported modA funA arity =>
      by_cases har : vals.length = arity
      · exact env.tco_invokeExport_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
          (by rw [hstepS]; simp only [callFun, har, ↓reduceIte, tracedStep_prepend_prepend]; rfl)
          (by rw [hstepT]; simp only [callFun, har, ↓reduceIte, tracedStep_prepend_prepend])
          hpreEv hmod rfl rfl rfl rfl hhS hhT hmode hstack (sameProcess_charge runtime hproc 1 1)
      · exact env.tco_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
          (by rw [hstepS]; simp only [callFun, har, ↓reduceIte, tracedStep_prepend_prepend]; rfl)
          (by rw [hstepT]; simp only [callFun, har, ↓reduceIte, tracedStep_prepend_prepend])
          hpreEv hhS hhT hstack
    | legacy _ =>
      exact TcoStepResult.of_stuck (by rw [hstepT]; simp [callFun, TracedStep.prepend])
  | _ =>
    exact env.tco_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
      (by rw [hstepS]; rfl) (by rw [hstepT]; rfl) hchPre hhS hhT hstack

end TcoEnv

end BeamcProofs.Opt.Extracted.TcoConcrete
