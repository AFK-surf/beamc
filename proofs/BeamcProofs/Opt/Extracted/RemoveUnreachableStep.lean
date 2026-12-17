import BeamcProofs.Opt.Extracted.RemoveUnreachableCalls
import BeamcProofs.Opt.Extracted.TcoTailSteps

namespace BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.Extracted.RemoveUnreachable (Layout)
open BeamcProofs.Opt.Extracted.TcoConcrete.TcoEnv
  (blockPc_lt_function_size blockPc_ge_base' blockPc_sub_base_eq function_off_cases
   jump_eq_charge read_const_bool_true)

namespace RuEnv

variable {p q : ssa.SsaProgram} {fi : Usize}
  {f f' : ssa.SsaFunction} {external : Exports} {source target : Program}
  {layout : Layout f f'} {hwf : RuProgramWf p fi external}
  {hfi : p.functions.val[fi.val]? = some f}
  {hq : q = { p with functions := p.functions.set fi f' }}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

/-- Shared callee relocation bridge for both `.ext` and `.body` frames. -/
theorem relCallee (env : RuEnv layout hwf hfi hq hsrc htgt) (callerMod : Nat) :
    ∀ id fS pcS, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (fS, pcS) →
      ∃ fT pcT, (CoreToFullSsa.programLink (funIndex := none) q).callee id = some (fT, pcT) ∧
        fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
        fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
        (fS.mod_atom.val = callerMod →
          (callerMod = env.modAtom ∧ pcS = env.base ∧ pcT = env.base) ∨
          (env.extPcOk callerMod pcS ∧ pcT = env.shiftPc callerMod pcS)) := by
  intro id fS pcS hcs
  rcases env.info.calleeRel id fS pcS hcs with ⟨_, rfl, rfl, hct⟩ | ⟨_, hokC, hct⟩
  · exact ⟨f', env.base, hct, by rw [layout.shape], by rw [layout.shape],
      by rw [layout.shape], by rw [layout.shape], by rw [layout.shape],
      fun hm => .inl ⟨hm.symm, rfl, rfl⟩⟩
  · exact ⟨fS, env.shiftPc fS.mod_atom.val pcS, hct, rfl, rfl, rfl, rfl, rfl,
      fun hm => .inr ⟨by rw [← hm]; exact hokC, by rw [← hm]⟩⟩

/-- The mapped destination preserves the direction of the edge and the
destination frame after writing the same registers. -/
structure RuJumpRel (env : RuEnv layout hwf hfi hq hsrc htgt)
    (s t : Frame) (sp tp : Nat) : Prop where
  direction : tp ≤ t.point.pc ↔ sp ≤ s.point.pc
  landed : ∀ regs, env.RuFrameRel
    { s with point := ⟨s.point.modAtom, sp⟩, regs }
    { t with point := ⟨t.point.modAtom, tp⟩, regs }

theorem ru_jump_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t u v : State World}
    {sp tp : Nat} {pre : Trace}
    (edge : env.RuJumpRel u.frame v.frame sp tp)
    (hS : step runtime source s = (jump runtime u sp).prepend pre)
    (hT : step runtime target t = (jump runtime v tp).prepend pre)
    (stack : List.Forall₂ env.RuContRel u.stack v.stack)
    (process : u.process = v.process)
    (regs : u.frame.regs = v.frame.regs) :
    RuStepResult runtime env s t := by
  rw [jump_eq_charge, TracedStep.prepend] at hS hT
  simp only [← edge.direction, process] at hS
  exact .of_lockstep_next hS hT
    ⟨by simpa only [State.atPc, regs] using edge.landed v.frame.regs, stack, rfl⟩

theorem ru_prim_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World}
    {pbS pbT : PrimBlock}
    (hstepAtS : CoreToFullSsa.codeAt source s = some (.prim pbS))
    (hstepAtT : CoreToFullSsa.codeAt target t = some (.prim pbT))
    (hop : pbS.op = pbT.op) (hargs : pbS.args = pbT.args)
    (hrep : pbS.replacements = pbT.replacements)
    (hfail : match pbS.failBlock, pbT.failBlock with
      | none, none => True
      | some sp, some tp => env.RuJumpRel s.frame t.frame sp tp
      | _, _ => False)
    (hAdvFr : env.RuFrameRel s.advance.frame t.advance.frame)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hregs : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s.process = t.process) :
    RuStepResult runtime env s t := by
  unfold CoreToFullSsa.codeAt at hstepAtS hstepAtT
  cases hread : pbT.args.mapM (Operand.read t.frame.regs) with
  | none => exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread])
              (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hargs, hregs, hread])
  | some vals =>
    have hreadS : pbS.args.mapM (Operand.read s.frame.regs) = some vals := by rw [hargs, hregs, hread]
    cases hev : pbT.op.eval runtime t.currentModule t.process vals with
    | malformed =>
      have hevS : pbS.op.eval runtime s.currentModule s.process vals = .malformed := by
        simpa [hop, State.currentModule, hmod, hproc] using hev
      exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev])
        (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS])
    | values defs proc' tr =>
      have hevS : pbS.op.eval runtime s.currentModule s.process vals = .values defs proc' tr := by
        simpa [hop, State.currentModule, hmod, hproc] using hev
      cases hbind : bindResults t.frame.regs pbT.replacements defs with
      | none =>
        have hbindS : bindResults s.frame.regs pbS.replacements defs = none := by
          rw [hregs, hrep, hbind]
        exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hbind])
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS, hbindS])
      | some regs' =>
        have hbindS : bindResults s.frame.regs pbS.replacements defs = some regs' := by
          rw [hregs, hrep, hbind]
        exact .of_lockstep_next (ev := tr)
          (s' := ({ s with process := proc' } : State World).advance.withRegs regs')
          (t' := ({ t with process := proc' } : State World).advance.withRegs regs')
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS, hbindS])
          (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hbind])
          ⟨hAdvFr.withRegs regs', hstack, rfl⟩
    | failed exc proc' tr =>
      have hevS : pbS.op.eval runtime s.currentModule s.process vals = .failed exc proc' tr := by
        simpa [hop, State.currentModule, hmod, hproc] using hev
      cases hfbS : pbS.failBlock with
      | none =>
        cases hfbT : pbT.failBlock with
        | some _ => rw [hfbS, hfbT] at hfail; exact False.elim hfail
        | none =>
          exact env.ru_raise_step runtime
            (s1 := { s with process := proc' }) (t1 := { t with process := proc' })
            (pre := tr) (exc := exc)
            (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS, hfbS])
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hfbT])
            hhS hhT hstack
      | some fS =>
        cases hfbT : pbT.failBlock with
        | none => rw [hfbS, hfbT] at hfail; exact False.elim hfail
        | some fT =>
          rw [hfbS, hfbT] at hfail
          exact env.ru_jump_step runtime (u := { s with process := proc' })
            (v := { t with process := proc' }) (pre := tr) hfail
            (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS, hfbS])
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hfbT])
            hstack rfl hregs

/-- Execution relation for projected non-branching control. -/
inductive RuControl (env : RuEnv layout hwf hfi hq hsrc htgt)
    (s t : Frame) : Term → Term → Prop where
  | localCall (sp tp : Nat) (reps : Option (List CallRep)) (args : List Operand) (mode : CallMode) :
      ((s.point.modAtom = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
       (env.extPcOk s.point.modAtom sp ∧ tp = env.shiftPc s.point.modAtom sp)) →
      RuControl env s t (ProgramSimulation.localCallTerm sp reps args mode)
        (ProgramSimulation.localCallTerm tp reps args mode)
  | importCall (m n : Nat) (args : List Operand) (mode : CallMode) :
      RuControl env s t (.callImport m n args mode) (.callImport m n args mode)
  | closureCall (fv : Operand) (args : List Operand) (mode : CallMode) :
      RuControl env s t (.callClosure fv args mode) (.callClosure fv args mode)
  | applyCall (mv fv : Operand) (args : List Operand) (mode : CallMode) :
      RuControl env s t (.callApply mv fv args mode) (.callApply mv fv args mode)

theorem ru_call_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World}
    {termS termT : Term}
    (hstepAtS : CoreToFullSsa.codeAt source s = some (.control termS))
    (hstepAtT : CoreToFullSsa.codeAt target t = some (.control termT))
    (site : env.RuControl s.frame t.frame termS termT)
    (hAdvance : ∀ mode, (match termT with
      | .callDirect _ _ m | .callWorker _ _ _ m | .callImport _ _ _ m
      | .callClosure _ _ m | .callApply _ _ _ m => m = mode
      | _ => False) → mode ≠ .tail → env.RuFrameRel s.advance.frame t.advance.frame)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hregs : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s.process = t.process) :
    RuStepResult runtime env s t := by
  unfold CoreToFullSsa.codeAt at hstepAtS hstepAtT
  cases site with
  | localCall sp tp reps args mode hrelPt =>
    cases reps with
    | none =>
      cases hread : args.mapM (Operand.read t.frame.regs) with
      | none => exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [ProgramSimulation.localCallTerm, exec, execTerm, hread])
                  (by unfold FullSsa.step; rw [hstepAtS]; simp [ProgramSimulation.localCallTerm, exec, execTerm, hregs, hread])
      | some vals =>
        exact env.ru_callLocal_step runtime (vals := vals)
          (by unfold FullSsa.step; rw [hstepAtS]; simp [ProgramSimulation.localCallTerm, exec, execTerm, hregs, hread])
          (by unfold FullSsa.step; rw [hstepAtT]; simp [ProgramSimulation.localCallTerm, exec, execTerm, hread])
          hmod (fun h => hAdvance _ rfl h) hstack hproc hrelPt
    | some params =>
      cases hread : args.mapM (Operand.read t.frame.regs) with
      | none => exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [ProgramSimulation.localCallTerm, exec, execTerm, hread])
                  (by unfold FullSsa.step; rw [hstepAtS]; simp [ProgramSimulation.localCallTerm, exec, execTerm, hregs, hread])
      | some vals =>
        by_cases hacc : CallRep.acceptsAll params vals
        · exact env.ru_callLocal_step runtime (vals := vals)
            (by unfold FullSsa.step; rw [hstepAtS]; simp [ProgramSimulation.localCallTerm, exec, execTerm, hregs, hread, hacc])
            (by unfold FullSsa.step; rw [hstepAtT]; simp [ProgramSimulation.localCallTerm, exec, execTerm, hread, hacc])
            hmod (fun h => hAdvance _ rfl h) hstack hproc hrelPt
        · exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [ProgramSimulation.localCallTerm, exec, execTerm, hread, hacc])
            (by unfold FullSsa.step; rw [hstepAtS]; simp [ProgramSimulation.localCallTerm, exec, execTerm, hregs, hread, hacc])
  | importCall m n args mode =>
    cases hread : args.mapM (Operand.read t.frame.regs) with
    | none => exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hread])
    | some vals =>
      exact env.ru_callExt_step runtime (modA := m) (funA := n) (vals := vals)
        (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hread])
        (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
        hmod hregs hhS hhT (fun h => hAdvance _ rfl h) hstack hproc
  | closureCall fv args mode =>
    cases hfv : fv.read t.frame.regs with
    | none => exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv])
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hfv])
    | some funVal =>
      cases hread : args.mapM (Operand.read t.frame.regs) with
      | none => exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv, hread])
                  (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hfv, hread])
      | some vals =>
        exact env.ru_callFun_step runtime (funVal := funVal) (vals := vals)
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hfv, hread])
          (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv, hread])
          hmod hregs hhS hhT (fun h => hAdvance _ rfl h) hstack hproc
  | applyCall mv fv args mode =>
    cases hmv : mv.read t.frame.regs with
    | none => exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv])
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hmv])
    | some modVal =>
      cases hfv : fv.read t.frame.regs with
      | none => exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv])
                  (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hmv, hfv])
      | some funVal =>
        cases hread : args.mapM (Operand.read t.frame.regs) with
        | none => exact .of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv, hread])
                    (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hmv, hfv, hread])
        | some vals =>
          exact env.ru_apply_step runtime (modVal := modVal) (funVal := funVal) (vals := vals)
            (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hmv, hfv, hread])
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv, hread])
            hmod hregs hhS hhT (fun h => hAdvance _ rfl h) hstack hproc

theorem ru_reductions_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World} {cost : Nat}
    (left : CoreToFullSsa.codeAt source s = some (.control (.checkReductions cost)))
    (right : CoreToFullSsa.codeAt target t = some (.control (.checkReductions cost)))
    (advance : env.RuFrameRel s.advance.frame t.advance.frame)
    (stack : List.Forall₂ env.RuContRel s.stack t.stack)
    (process : s.process = t.process) :
    RuStepResult runtime env s t := by
  unfold CoreToFullSsa.codeAt at left right
  have chargeEq : (s.charge runtime cost).1 = (t.charge runtime cost).1 := by
    simp only [State.charge, process]
  exact .of_lockstep_next (ev := (t.charge runtime cost).1)
    (s' := (s.charge runtime cost).2.advance) (t' := (t.charge runtime cost).2.advance)
    (by unfold FullSsa.step; rw [left]; simp [exec, execTerm, chargeEq])
    (by unfold FullSsa.step; rw [right]; simp [exec, execTerm])
    ⟨advance, stack, by simp [State.charge, State.advance, State.atPc, process]⟩

theorem ru_return_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World} {args : List Operand}
    (left : CoreToFullSsa.codeAt source s = some (.control (.retMany args)))
    (right : CoreToFullSsa.codeAt target t = some (.control (.retMany args)))
    (regs : s.frame.regs = t.frame.regs)
    (stack : List.Forall₂ env.RuContRel s.stack t.stack)
    (process : s.process = t.process) :
    RuStepResult runtime env s t := by
  unfold CoreToFullSsa.codeAt at left right
  cases read : args.mapM (Operand.read t.frame.regs) with
  | none => exact .of_stuck (by unfold FullSsa.step; rw [right]; simp [exec, execTerm, read])
              (by unfold FullSsa.step; rw [left]; simp [exec, execTerm, regs, read])
  | some vals =>
    have noPrefix : ∀ {α : Type} (x : TracedStep α), x.prepend [] = x := by
      intro α x; cases x <;> rfl
    exact env.ru_returnValues_step runtime (pre := []) (vals := vals)
      (by unfold FullSsa.step; rw [left]; simp [exec, execTerm, regs, read, noPrefix])
      (by unfold FullSsa.step; rw [right]; simp [exec, execTerm, read, noPrefix])
      stack process

structure RuEdgeRel (env : RuEnv layout hwf hfi hq hsrc htgt)
    (s t : Frame) (left right : Edge) : Prop where
  arguments : left.arguments = right.arguments
  jump : env.RuJumpRel s t left.target right.target

theorem ru_cond_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World} {test : Operand}
    {ys ns yt nt : Edge}
    (left : CoreToFullSsa.codeAt source s = some (.control (.condBr test ys ns)))
    (right : CoreToFullSsa.codeAt target t = some (.control (.condBr test yt nt)))
    (yes : env.RuEdgeRel s.frame t.frame ys yt)
    (no : env.RuEdgeRel s.frame t.frame ns nt)
    (regs : s.frame.regs = t.frame.regs)
    (stack : List.Forall₂ env.RuContRel s.stack t.stack)
    (process : s.process = t.process) :
    RuStepResult runtime env s t := by
  unfold CoreToFullSsa.codeAt at left right
  have takeEdge : ∀ {es et : Edge}, env.RuEdgeRel s.frame t.frame es et →
      FullSsa.step runtime source s = execEdge runtime s es →
      FullSsa.step runtime target t = execEdge runtime t et →
      RuStepResult runtime env s t := by
    intro es et edge stepS stepT
    cases read : et.arguments.mapM (fun (d, op) => (op.read t.frame.regs).map (d, ·)) with
    | none => exact .of_stuck (by simp [stepT, execEdge, read])
                (by simp [stepS, execEdge, edge.arguments, regs, read])
    | some pairs =>
      let written := pairs.foldl (fun r (d, v) => r.write d v) t.frame.regs
      have noPrefix : ∀ {α : Type} (x : TracedStep α), x.prepend [] = x := by
        intro α x; cases x <;> rfl
      exact env.ru_jump_step runtime (u := s.withRegs written) (v := t.withRegs written) (pre := [])
        ⟨edge.jump.direction, edge.jump.landed⟩
        (by simp [stepS, execEdge, edge.arguments, regs, read, written, noPrefix])
        (by simp [stepT, execEdge, read, written, noPrefix]) stack process rfl
  cases chosen : test.read t.frame.regs with
  | none => exact .of_stuck (by unfold FullSsa.step; rw [right]; simp [exec, execTerm, chosen])
              (by unfold FullSsa.step; rw [left]; simp [exec, execTerm, regs, chosen])
  | some value =>
    cases value with
    | bool selected =>
      cases selected with
      | false =>
        exact takeEdge no
          (by unfold FullSsa.step; rw [left]; simp [exec, execTerm, regs, chosen])
          (by unfold FullSsa.step; rw [right]; simp [exec, execTerm, chosen])
      | true =>
        exact takeEdge yes
          (by unfold FullSsa.step; rw [left]; simp [exec, execTerm, regs, chosen])
          (by unfold FullSsa.step; rw [right]; simp [exec, execTerm, chosen])
    | _ => exact .of_stuck (by unfold FullSsa.step; rw [right]; simp [exec, execTerm, chosen])
             (by unfold FullSsa.step; rw [left]; simp [exec, execTerm, regs, chosen])

end RuEnv

end BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete
