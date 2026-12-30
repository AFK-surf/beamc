/-
  Front A-27: Zero-Callback Concrete Bridge for `opt.rewrite.remove_unreachable` on `CoreToFullSsa.program`

  Part 3 (`RemoveUnreachableCalls.lean`):
  Shared call, export, closure, and apply step lemmas (`ru_callLocal_step`,
  `ru_invokeExport_step`, `ru_callExt_step`, `ru_apply_step`, `ru_callFun_step`)
  for both `.body` (inside `fi`) and `.ext` (outside `fi`) frames.
-/
import BeamcProofs.Opt.Extracted.RemoveUnreachableBridge

namespace BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.Extracted.RemoveUnreachable (Layout)

namespace RuEnv

variable {p q : ssa.SsaProgram} {fi : Usize}
  {f f' : ssa.SsaFunction} {external : Exports} {source target : Program}
  {layout : Layout f f'} {hwf : RuProgramWf p fi external}
  {hfi : p.functions.val[fi.val]? = some f}
  {hq : q = { p with functions := p.functions.set fi f' }}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

private theorem tracedStep_prepend_prepend {α : Type} (a b : Trace) (x : TracedStep α) :
    (x.prepend b).prepend a = x.prepend (a ++ b) := by
  cases x <;> simp [TracedStep.prepend, List.append_assoc]

theorem ru_callLocal_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World}
    {pcS pcT : Nat} {vals : List FullVal} {mode : CallMode}
    (hstepS : FullSsa.step runtime source s = callLocal runtime s pcS vals mode)
    (hstepT : FullSsa.step runtime target t = callLocal runtime t pcT vals mode)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hadvFrame : mode ≠ .tail → env.RuFrameRel s.advance.frame t.advance.frame)
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s.process = t.process)
    (htgtPt : (s.frame.point.modAtom = env.modAtom ∧ pcS = env.base ∧ pcT = env.base) ∨
              (env.extPcOk s.frame.point.modAtom pcS ∧ pcT = env.shiftPc s.frame.point.modAtom pcS)) :
    RuStepResult runtime env s t := by
  have hchEq : (s.charge runtime 1).1 = (t.charge runtime 1).1 := by
    simp only [State.charge, hproc]
  have hS : FullSsa.step runtime source s =
      (enterCall (s.charge runtime 1).2 ⟨s.frame.point.modAtom, pcS⟩ vals mode).prepend (t.charge runtime 1).1 := by
    rw [hstepS, ← hchEq]; rfl
  have hT : FullSsa.step runtime target t =
      (enterCall (t.charge runtime 1).2 ⟨s.frame.point.modAtom, pcT⟩ vals mode).prepend (t.charge runtime 1).1 := by
    rw [hstepT]; simp only [callLocal, State.currentModule, State.charge, hmod]
  have hfrCallee : env.RuFrameRel
      ⟨⟨s.frame.point.modAtom, pcS⟩, fun reg => vals[reg]?, [], none⟩
      ⟨⟨s.frame.point.modAtom, pcT⟩, fun reg => vals[reg]?, [], none⟩ := by
    rcases htgtPt with ⟨hm, hsp, htp⟩ | ⟨hok, htp⟩
    · rw [hm, hsp, htp]; exact env.entry_frame_rel _
    · exact .ext rfl hok htp rfl rfl rfl rfl rfl
  exact env.ru_enterCall_step runtime hS hT hfrCallee
    (fun dst h => ⟨by simpa [State.charge, State.advance, State.atPc] using hadvFrame (by rw [h]; simp), rfl, rfl, ⟨rfl, rfl⟩⟩)
    (fun dsts h => ⟨by simpa [State.charge, State.advance, State.atPc] using hadvFrame (by rw [h]; simp), rfl, rfl, ⟨rfl, rfl⟩⟩)
    hstack (by simp [State.charge, hproc])

theorem ru_invokeResolved_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t s1 t1 : State World}
    {pre : Trace} {modA funA : Nat} {vals : List FullVal} {mode : CallMode}
    (hstepS : FullSsa.step runtime source s =
      (invokeResolved runtime source.exports s1 modA funA vals mode).prepend pre)
    (hstepT : FullSsa.step runtime target t =
      (invokeResolved runtime target.exports t1 modA funA vals mode).prepend pre)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hfrEqS : s1.frame = s.frame) (hfrEqT : t1.frame = t.frame)
    (hstkEqS : s1.stack = s.stack) (hstkEqT : t1.stack = t.stack)
    (hregEq : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hadvFrame : mode ≠ .tail → env.RuFrameRel s.advance.frame t.advance.frame)
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s1.process = t1.process) :
    RuStepResult runtime env s t := by
  have hbuiltin : ∀ (expS : source.exports modA funA vals.length = .builtin)
      (expT : target.exports modA funA vals.length = .builtin), RuStepResult runtime env s t := by
    intro expS expT
    have hmod1 : s1.currentModule = t1.currentModule := by
      simp only [State.currentModule, hfrEqS, hfrEqT, hmod]
    cases transform : runtime.callBif t1.process t1.currentModule modA funA vals with
    | mk outcome payload =>
      obtain ⟨proc, ev⟩ := payload
      have resultS : runtime.callBif s1.process s1.currentModule modA funA vals =
          (outcome, proc, ev) := by rw [hproc, hmod1, transform]
      let sB := { s1 with process := proc }
      let tB := { t1 with process := proc }
      have raisesS : sB.frame.handlers = [] := by simpa [sB, hfrEqS] using hhS
      have raisesT : tB.frame.handlers = [] := by simpa [tB, hfrEqT] using hhT
      have stackB : List.Forall₂ env.RuContRel sB.stack tB.stack := by
        simpa only [sB, tB, hstkEqS, hstkEqT] using hstack
      cases outcome with
      | raised exc =>
        exact env.ru_raise_step runtime (s1 := sB) (t1 := tB) (pre := pre ++ ev) (exc := exc)
          (by rw [hstepS]; simp only [invokeResolved, expS, resultS, tracedStep_prepend_prepend]; rfl)
          (by rw [hstepT]; simp only [invokeResolved, expT, transform, tracedStep_prepend_prepend]; rfl)
          raisesS raisesT stackB
      | returned val =>
        have keepFrame : ∀ dst, mode ≠ .tail →
            env.RuFrameRel (sB.advance.withRegs (sB.frame.regs.write dst val)).frame
              (tB.advance.withRegs (tB.frame.regs.write dst val)).frame := by
          intro dst h
          simpa only [sB, tB, State.advance, State.atPc, State.withRegs, hfrEqS, hfrEqT, hregEq]
            using (hadvFrame h).withRegs (t.frame.regs.write dst val)
        cases mode with
        | tail =>
          exact env.ru_returnValues_step runtime (s1 := sB) (t1 := tB)
            (pre := pre ++ ev) (vals := [val])
            (by rw [hstepS]; simp only [invokeResolved, expS, resultS, tracedStep_prepend_prepend]; rfl)
            (by rw [hstepT]; simp only [invokeResolved, expT, transform, tracedStep_prepend_prepend]; rfl)
            stackB rfl
        | keep dst =>
          exact .of_lockstep_next (ev := pre ++ ev)
            (s' := sB.advance.withRegs (sB.frame.regs.write dst val))
            (t' := tB.advance.withRegs (tB.frame.regs.write dst val))
            (by rw [hstepS]; simp only [invokeResolved, expS, resultS, tracedStep_prepend_prepend];
                change TracedStep.next (pre ++ ev ++ []) _ = _; rw [List.append_nil])
            (by rw [hstepT]; simp only [invokeResolved, expT, transform, tracedStep_prepend_prepend];
                change TracedStep.next (pre ++ ev ++ []) _ = _; rw [List.append_nil])
            ⟨keepFrame dst (by simp), stackB, rfl⟩
        | keepMany dsts =>
          cases dsts with
          | nil =>
            exact .of_stuck (by rw [hstepT]; simp only [invokeResolved, expT, transform]; rfl)
              (by rw [hstepS]; simp only [invokeResolved, expS, resultS]; rfl)
          | cons dst rest =>
            cases rest with
            | cons _ _ =>
              exact .of_stuck (by rw [hstepT]; simp only [invokeResolved, expT, transform]; rfl)
                (by rw [hstepS]; simp only [invokeResolved, expS, resultS]; rfl)
            | nil =>
              exact .of_lockstep_next (ev := pre ++ ev)
                (s' := sB.advance.withRegs (sB.frame.regs.write dst val))
                (t' := tB.advance.withRegs (tB.frame.regs.write dst val))
                (by rw [hstepS]; simp only [invokeResolved, expS, resultS, tracedStep_prepend_prepend];
                    change TracedStep.next (pre ++ ev ++ []) _ = _; rw [List.append_nil])
                (by rw [hstepT]; simp only [invokeResolved, expT, transform, tracedStep_prepend_prepend];
                    change TracedStep.next (pre ++ ev ++ []) _ = _; rw [List.append_nil])
                ⟨keepFrame dst (by simp), stackB, rfl⟩
  have hundef : ∀ (expS : source.exports modA funA vals.length = .undefined)
      (expT : target.exports modA funA vals.length = .undefined), RuStepResult runtime env s t := by
    intro expS expT
    exact env.ru_raise_step runtime (s1 := s1) (t1 := t1) (pre := pre)
      (exc := ⟨.error, .atom atomUndef, .nil⟩)
      (by rw [hstepS]; simp only [invokeResolved, expS])
      (by rw [hstepT]; simp only [invokeResolved, expT])
      (by rw [hfrEqS]; exact hhS) (by rw [hfrEqT]; exact hhT)
      (by rw [hstkEqS, hstkEqT]; exact hstack)
  have hcontK : ∀ dst, mode = .keep dst →
      env.RuContRel ⟨s1.advance.frame, dst, none, none⟩ ⟨t1.advance.frame, dst, none, none⟩ := fun dst h =>
    ⟨by simpa [State.advance, State.atPc, hfrEqS, hfrEqT] using hadvFrame (by rw [h]; simp), rfl, rfl, ⟨rfl, rfl⟩⟩
  have hcontM : ∀ dsts, mode = .keepMany dsts →
      env.RuContRel ⟨s1.advance.frame, 0, some dsts, none⟩ ⟨t1.advance.frame, 0, some dsts, none⟩ := fun dsts h =>
    ⟨by simpa [State.advance, State.atPc, hfrEqS, hfrEqT] using hadvFrame (by rw [h]; simp), rfl, rfl, ⟨rfl, rfl⟩⟩
  cases hexpId : (CoreToFullSsa.programLink (funIndex := none) p).exportId modA funA vals.length with
  | none =>
    obtain ⟨hSext, hText⟩ := env.info.exportsEqExternal modA funA vals.length hexpId
    cases hext : external modA funA vals.length with
    | builtin => exact hbuiltin (hSext.trans hext) (hText.trans hext)
    | undefined => exact hundef (hSext.trans hext) (hText.trans hext)
    | function pc =>
      have hneMod : modA ≠ env.modAtom := fun heq => by
        subst heq; exact hwf.externalNoMod f hfi funA vals.length pc hext
      exact env.ru_enterCall_step runtime (s1 := s1) (t1 := t1) (pre := pre)
        (m := modA) (pcS := pc) (pcT := pc) (vals := vals) (mode := mode)
        (by rw [hstepS]; simp only [invokeResolved, hSext, hext])
        (by rw [hstepT]; simp only [invokeResolved, hText, hext])
        (.ext rfl (fun hm => absurd hm hneMod) (by simp [shiftPc, hneMod]) rfl rfl rfl rfl rfl)
        hcontK hcontM (by rw [hstkEqS, hstkEqT]; exact hstack) hproc
  | some id =>
    obtain ⟨⟨hSnb, _⟩, hUndefIff, hFnS, _⟩ := env.info.exportsInternal modA funA vals.length id hexpId
    cases hse : source.exports modA funA vals.length with
    | builtin => exact absurd hse hSnb
    | undefined => exact hundef hse (hUndefIff.mp hse)
    | function sp =>
      obtain ⟨tp, hte, hrel⟩ := hFnS sp hse
      have hfrCallee : env.RuFrameRel
          ⟨⟨modA, sp⟩, fun reg => vals[reg]?, [], none⟩
          ⟨⟨modA, tp⟩, fun reg => vals[reg]?, [], none⟩ := by
        rcases hrel with ⟨hm, hsp, htp, _⟩ | ⟨hok, htp⟩
        · rw [hm, hsp, htp]; exact env.entry_frame_rel _
        · exact .ext rfl hok htp rfl rfl rfl rfl rfl
      exact env.ru_enterCall_step runtime (s1 := s1) (t1 := t1) (pre := pre)
        (m := modA) (pcS := sp) (pcT := tp) (vals := vals) (mode := mode)
        (by rw [hstepS]; simp only [invokeResolved, hse])
        (by rw [hstepT]; simp only [invokeResolved, hte])
        hfrCallee hcontK hcontM (by rw [hstkEqS, hstkEqT]; exact hstack) hproc

/-- Entering a local fun (`apply(Fun, As)` after unwrapping): the closure tables are related
as for `callFun`. -/
theorem ru_enterLocalFun_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t s1 t1 : State World}
    {pre : Trace} {funVal : FullVal} {modA idx arity : Nat} {captures vals : List FullVal}
    {mode : CallMode}
    (hstepS : FullSsa.step runtime source s =
      (enterLocalFun runtime source.funs s1 funVal modA idx arity captures vals mode).prepend pre)
    (hstepT : FullSsa.step runtime target t =
      (enterLocalFun runtime target.funs t1 funVal modA idx arity captures vals mode).prepend pre)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hfrEqS : s1.frame = s.frame) (hfrEqT : t1.frame = t.frame)
    (hstkEqS : s1.stack = s.stack) (hstkEqT : t1.stack = t.stack)
    (hregEq : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hadvFrame : mode ≠ .tail → env.RuFrameRel s.advance.frame t.advance.frame)
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s1.process = t1.process) :
    RuStepResult runtime env s t := by
  by_cases har : vals.length ≠ arity
  · exact env.ru_raise_step runtime (s1 := s1) (t1 := t1) (pre := pre)
      (exc := ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, vals.foldr FullVal.cons .nil]], .nil⟩)
      (by rw [hstepS]; simp only [enterLocalFun, if_pos har])
      (by rw [hstepT]; simp only [enterLocalFun, if_pos har])
      (by rw [hfrEqS]; exact hhS) (by rw [hfrEqT]; exact hhT)
      (by rw [hstkEqS, hstkEqT]; exact hstack)
  · cases hft : target.funs modA idx with
    | none =>
      have hfs : source.funs modA idx = none := by
        cases found : source.funs modA idx with
        | none => rfl
        | some se =>
          obtain ⟨te, hte, _⟩ := env.info.funsRelS modA idx se found
          rw [hft] at hte
          cases hte
      exact env.ru_raise_step runtime (s1 := s1) (t1 := t1) (pre := pre)
        (exc := unresolvedLocalExc runtime funVal modA vals captures)
        (by rw [hstepS]; simp only [enterLocalFun, har, ↓reduceIte, hfs])
        (by rw [hstepT]; simp only [enterLocalFun, har, ↓reduceIte, hft])
        (by rw [hfrEqS]; exact hhS) (by rw [hfrEqT]; exact hhT)
        (by rw [hstkEqS, hstkEqT]; exact hstack)
    | some te =>
      obtain ⟨se, hfs, hsig, hrel⟩ := env.info.funsRelT modA idx te hft
      by_cases hsigOk : te.signature = ⟨arity, captures.length⟩
      · have hsigOkS : se.signature = ⟨arity, captures.length⟩ := hsig.symm ▸ hsigOk
        have hfrCallee : env.RuFrameRel
            ⟨⟨modA, se.pc⟩, fun reg => (vals ++ captures)[reg]?, [], none⟩
            ⟨⟨modA, te.pc⟩, fun reg => (vals ++ captures)[reg]?, [], none⟩ := by
          rcases hrel with ⟨hm, hsp, htp, _, _⟩ | ⟨hok, htp⟩
          · rw [hm, hsp, htp]; exact env.entry_frame_rel _
          · exact .ext rfl hok htp rfl rfl rfl rfl rfl
        exact env.ru_enterCall_step runtime (s1 := s1) (t1 := t1)
          (pre := pre) (m := modA) (pcS := se.pc) (pcT := te.pc) (vals := vals ++ captures) (mode := mode)
          (by rw [hstepS]; simp only [enterLocalFun, har, ↓reduceIte, hfs, hsigOkS])
          (by rw [hstepT]; simp only [enterLocalFun, har, ↓reduceIte, hft, hsigOk])
          hfrCallee
          (fun dst h => ⟨by simpa [State.advance, State.atPc, hfrEqS, hfrEqT] using hadvFrame (by rw [h]; simp), rfl, rfl, ⟨rfl, rfl⟩⟩)
          (fun dsts h => ⟨by simpa [State.advance, State.atPc, hfrEqS, hfrEqT] using hadvFrame (by rw [h]; simp), rfl, rfl, ⟨rfl, rfl⟩⟩)
          (by rw [hstkEqS, hstkEqT]; exact hstack) hproc
      · have hsigBadS : ¬ se.signature = ⟨arity, captures.length⟩ := fun h => hsigOk (hsig.symm.trans h)
        exact env.ru_raise_step runtime (s1 := s1) (t1 := t1) (pre := pre)
          (exc := unresolvedLocalExc runtime funVal modA vals captures)
          (by rw [hstepS]; simp only [enterLocalFun, har, ↓reduceIte, hfs, hsigBadS])
          (by rw [hstepT]; simp only [enterLocalFun, har, ↓reduceIte, hft, hsigOk])
          (by rw [hfrEqS]; exact hhS) (by rw [hfrEqT]; exact hhT)
          (by rw [hstkEqS, hstkEqT]; exact hstack)

/-- An external call, through any `erlang:apply/2,3` unwrapping: both sides unwrap alike (the
unwrap reads only the runtime and the arguments), then resolve, enter a local fun, or raise. -/
theorem ru_invokeExport_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t s1 t1 : State World}
    {pre : Trace} {modA funA : Nat} {vals : List FullVal} {mode : CallMode}
    (hstepS : FullSsa.step runtime source s =
      (invokeExport runtime source.exports source.funs s1 modA funA vals mode).prepend pre)
    (hstepT : FullSsa.step runtime target t =
      (invokeExport runtime target.exports target.funs t1 modA funA vals mode).prepend pre)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hfrEqS : s1.frame = s.frame) (hfrEqT : t1.frame = t.frame)
    (hstkEqS : s1.stack = s.stack) (hstkEqT : t1.stack = t.stack)
    (hregEq : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hadvFrame : mode ≠ .tail → env.RuFrameRel s.advance.frame t.advance.frame)
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s1.process = t1.process) :
    RuStepResult runtime env s t := by
  by_cases ap : runtime.isApply modA funA vals.length = true
  · cases hu : unwrapApply runtime modA funA vals with
    | call m f xs evs cost =>
      rcases hs : s1.charge runtime cost with ⟨trS, s2⟩
      rcases ht : t1.charge runtime cost with ⟨trT, t2⟩
      have es : (s1.charge runtime cost).2 = s2 := by rw [hs]
      have et : (t1.charge runtime cost).2 = t2 := by rw [ht]
      have tr : trS = trT := by
        have a : (s1.charge runtime cost).1 = trS := by rw [hs]
        have b : (t1.charge runtime cost).1 = trT := by rw [ht]
        rw [← a, ← b]; simp only [State.charge, hproc]
      subst tr
      exact env.ru_invokeResolved_step runtime (s1 := s2) (t1 := t2) (pre := pre ++ (trS ++ evs))
        (modA := m) (funA := f) (vals := xs) (mode := mode)
        (by rw [hstepS]; simp only [invokeExport, ap, hu, ↓reduceIte, hs, tracedStep_prepend_prepend])
        (by rw [hstepT]; simp only [invokeExport, ap, hu, ↓reduceIte, ht, tracedStep_prepend_prepend])
        hmod (by rw [← es]; exact hfrEqS) (by rw [← et]; exact hfrEqT)
        (by rw [← es]; exact hstkEqS) (by rw [← et]; exact hstkEqT) hregEq hhS hhT hadvFrame hstack
        (by rw [← es, ← et]; simp only [State.charge, hproc])
    | localFun funVal m idx arity captures xs evs cost =>
      rcases hs : s1.charge runtime cost with ⟨trS, s2⟩
      rcases ht : t1.charge runtime cost with ⟨trT, t2⟩
      have es : (s1.charge runtime cost).2 = s2 := by rw [hs]
      have et : (t1.charge runtime cost).2 = t2 := by rw [ht]
      have tr : trS = trT := by
        have a : (s1.charge runtime cost).1 = trS := by rw [hs]
        have b : (t1.charge runtime cost).1 = trT := by rw [ht]
        rw [← a, ← b]; simp only [State.charge, hproc]
      subst tr
      exact env.ru_enterLocalFun_step runtime (s1 := s2) (t1 := t2) (pre := pre ++ (trS ++ evs))
        (funVal := funVal) (modA := m) (idx := idx) (arity := arity) (captures := captures) (vals := xs)
        (mode := mode)
        (by rw [hstepS]; simp only [invokeExport, ap, hu, ↓reduceIte, hs, tracedStep_prepend_prepend])
        (by rw [hstepT]; simp only [invokeExport, ap, hu, ↓reduceIte, ht, tracedStep_prepend_prepend])
        hmod (by rw [← es]; exact hfrEqS) (by rw [← et]; exact hfrEqT)
        (by rw [← es]; exact hstkEqS) (by rw [← et]; exact hstkEqT) hregEq hhS hhT hadvFrame hstack
        (by rw [← es, ← et]; simp only [State.charge, hproc])
    | raise exc evs cost =>
      rcases hs : s1.charge runtime cost with ⟨trS, s2⟩
      rcases ht : t1.charge runtime cost with ⟨trT, t2⟩
      have es : (s1.charge runtime cost).2 = s2 := by rw [hs]
      have et : (t1.charge runtime cost).2 = t2 := by rw [ht]
      have tr : trS = trT := by
        have a : (s1.charge runtime cost).1 = trS := by rw [hs]
        have b : (t1.charge runtime cost).1 = trT := by rw [ht]
        rw [← a, ← b]; simp only [State.charge, hproc]
      subst tr
      exact env.ru_raise_step runtime (s1 := s2) (t1 := t2) (pre := pre ++ (trS ++ evs)) (exc := exc)
        (by rw [hstepS]; simp only [invokeExport, ap, hu, ↓reduceIte, hs, tracedStep_prepend_prepend])
        (by rw [hstepT]; simp only [invokeExport, ap, hu, ↓reduceIte, ht, tracedStep_prepend_prepend])
        (by rw [← es]; show s1.frame.handlers = []; rw [hfrEqS]; exact hhS)
        (by rw [← et]; show t1.frame.handlers = []; rw [hfrEqT]; exact hhT)
        (by rw [← es, ← et]; show List.Forall₂ env.RuContRel s1.stack t1.stack; rw [hstkEqS, hstkEqT]; exact hstack)
  · have notApply : runtime.isApply modA funA vals.length = false := by simpa using ap
    exact env.ru_invokeResolved_step runtime (s1 := s1) (t1 := t1) (pre := pre)
      (by rw [hstepS, invokeExport_of_not_apply _ _ _ _ _ notApply])
      (by rw [hstepT, invokeExport_of_not_apply _ _ _ _ _ notApply])
      hmod hfrEqS hfrEqT hstkEqS hstkEqT hregEq hhS hhT hadvFrame hstack hproc

theorem ru_callExt_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World}
    {modA funA : Nat} {vals : List FullVal} {mode : CallMode}
    (hstepS : FullSsa.step runtime source s = callExt runtime source.exports source.funs s modA funA vals mode)
    (hstepT : FullSsa.step runtime target t = callExt runtime target.exports target.funs t modA funA vals mode)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hregEq : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hadvFrame : mode ≠ .tail → env.RuFrameRel s.advance.frame t.advance.frame)
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s.process = t.process) :
    RuStepResult runtime env s t := by
  have hchEq : (s.charge runtime 1).1 = (t.charge runtime 1).1 := by simp only [State.charge, hproc]
  exact env.ru_invokeExport_step runtime (s1 := (s.charge runtime 1).2)
    (t1 := (t.charge runtime 1).2) (pre := (t.charge runtime 1).1)
    (modA := modA) (funA := funA) (vals := vals) (mode := mode)
    (by rw [hstepS, ← hchEq]; rfl) hstepT hmod rfl rfl rfl rfl hregEq hhS hhT hadvFrame hstack
    (by simp [State.charge, hproc])

theorem ru_apply_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World}
    {modVal funVal : FullVal} {vals : List FullVal} {mode : CallMode}
    (hstepS : FullSsa.step runtime source s = apply runtime source.exports source.funs s modVal funVal vals mode)
    (hstepT : FullSsa.step runtime target t = apply runtime target.exports target.funs t modVal funVal vals mode)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hregEq : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hadvFrame : mode ≠ .tail → env.RuFrameRel s.advance.frame t.advance.frame)
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s.process = t.process) :
    RuStepResult runtime env s t := by
  have hchEq : (s.charge runtime 1).1 = (t.charge runtime 1).1 := by simp only [State.charge, hproc]
  cases modVal with
  | atom modA =>
    cases funVal with
    | atom funA =>
      exact env.ru_invokeExport_step runtime (s1 := (s.charge runtime 1).2)
        (t1 := (t.charge runtime 1).2)
        (pre := (t.charge runtime 1).1 ++ [.evApply modA funA vals])
        (modA := modA) (funA := funA) (vals := vals) (mode := mode)
        (by rw [hstepS]; simp only [apply, tracedStep_prepend_prepend, hchEq])
        (by rw [hstepT]; simp only [apply, tracedStep_prepend_prepend])
        hmod rfl rfl rfl rfl hregEq hhS hhT hadvFrame hstack (by simp [State.charge, hproc])
    | _ =>
      exact env.ru_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
        (pre := (t.charge runtime 1).1) (exc := badarg)
        (by rw [hstepS, ← hchEq]; rfl) (hstepT.trans rfl) hhS hhT hstack
  | _ =>
    exact env.ru_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
      (pre := (t.charge runtime 1).1) (exc := badarg)
      (by rw [hstepS, ← hchEq]; rfl) (hstepT.trans rfl) hhS hhT hstack

theorem ru_callFun_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World}
    {funVal : FullVal} {vals : List FullVal} {mode : CallMode}
    (hstepS : FullSsa.step runtime source s = callFun runtime source.exports source.funs s funVal vals mode)
    (hstepT : FullSsa.step runtime target t = callFun runtime target.exports target.funs t funVal vals mode)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hregEq : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hadvFrame : mode ≠ .tail → env.RuFrameRel s.advance.frame t.advance.frame)
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s.process = t.process) :
    RuStepResult runtime env s t := by
  have hchEq : (s.charge runtime 1).1 = (t.charge runtime 1).1 := by simp only [State.charge, hproc]
  cases funVal with
  | fn callee captures =>
    let pre := (t.charge runtime 1).1 ++ [.evFunCall callee vals]
    let badArity : Exception :=
      ⟨.error, .tuple [.atom atomBadarity, .tuple [.fn callee captures, vals.foldr FullVal.cons .nil]], .nil⟩
    cases callee with
    | «local» modA idx arity =>
      by_cases har : vals.length ≠ arity
      · exact env.ru_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
          (pre := pre) (exc := badArity)
          (by rw [hstepS]; simp only [callFun, if_pos har, tracedStep_prepend_prepend, pre, badArity, hchEq])
          (by rw [hstepT]; simp only [callFun, if_pos har, tracedStep_prepend_prepend, pre, badArity])
          hhS hhT hstack
      · cases hft : target.funs modA idx with
        | none =>
          have hfs : source.funs modA idx = none := by
            cases found : source.funs modA idx with
            | none => rfl
            | some se =>
              obtain ⟨te, hte, _⟩ := env.info.funsRelS modA idx se found
              rw [hft] at hte
              cases hte
          exact env.ru_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
            (pre := pre) (exc := unresolvedLocalExc runtime (.fn (.local modA idx arity) captures) modA vals captures)
            (by rw [hstepS]; simp only [callFun, har, ↓reduceIte, hfs, tracedStep_prepend_prepend, pre, hchEq])
            (by rw [hstepT]; simp only [callFun, har, ↓reduceIte, hft, tracedStep_prepend_prepend, pre])
            hhS hhT hstack
        | some te =>
          obtain ⟨se, hfs, hsig, hrel⟩ := env.info.funsRelT modA idx te hft
          by_cases hsigOk : te.signature = ⟨arity, captures.length⟩
          · have hsigOkS : se.signature = ⟨arity, captures.length⟩ := hsig.symm ▸ hsigOk
            have hfrCallee : env.RuFrameRel
                ⟨⟨modA, se.pc⟩, fun reg => (vals ++ captures)[reg]?, [], none⟩
                ⟨⟨modA, te.pc⟩, fun reg => (vals ++ captures)[reg]?, [], none⟩ := by
              rcases hrel with ⟨hm, hsp, htp, _, _⟩ | ⟨hok, htp⟩
              · rw [hm, hsp, htp]; exact env.entry_frame_rel _
              · exact .ext rfl hok htp rfl rfl rfl rfl rfl
            exact env.ru_enterCall_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
              (pre := pre) (m := modA) (pcS := se.pc) (pcT := te.pc) (vals := vals ++ captures) (mode := mode)
              (by rw [hstepS]; simp only [callFun, har, ↓reduceIte, hfs, hsigOkS, tracedStep_prepend_prepend, pre, hchEq])
              (by rw [hstepT]; simp only [callFun, har, ↓reduceIte, hft, hsigOk, tracedStep_prepend_prepend, pre])
              hfrCallee
              (fun dst h => ⟨by simpa [State.charge, State.advance, State.atPc] using hadvFrame (by rw [h]; simp), rfl, rfl, ⟨rfl, rfl⟩⟩)
              (fun dsts h => ⟨by simpa [State.charge, State.advance, State.atPc] using hadvFrame (by rw [h]; simp), rfl, rfl, ⟨rfl, rfl⟩⟩)
              hstack (by simp [State.charge, hproc])
          · have hsigBadS : ¬ se.signature = ⟨arity, captures.length⟩ := fun h => hsigOk (hsig.symm.trans h)
            exact env.ru_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
              (pre := pre) (exc := unresolvedLocalExc runtime (.fn (.local modA idx arity) captures) modA vals captures)
              (by rw [hstepS]; simp only [callFun, har, ↓reduceIte, hfs, hsigBadS, tracedStep_prepend_prepend, pre, hchEq])
              (by rw [hstepT]; simp only [callFun, har, ↓reduceIte, hft, hsigOk, tracedStep_prepend_prepend, pre])
              hhS hhT hstack
    | exported modA funA arity =>
      by_cases har : vals.length = arity
      · exact env.ru_invokeExport_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
          (pre := pre) (modA := modA) (funA := funA) (vals := vals) (mode := mode)
          (by rw [hstepS]; simp only [callFun, har, ↓reduceIte, tracedStep_prepend_prepend, pre, hchEq])
          (by rw [hstepT]; simp only [callFun, har, ↓reduceIte, tracedStep_prepend_prepend, pre])
          hmod rfl rfl rfl rfl hregEq hhS hhT hadvFrame hstack (by simp [State.charge, hproc])
      · exact env.ru_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
          (pre := pre) (exc := badArity)
          (by rw [hstepS]; simp only [callFun, har, ↓reduceIte, tracedStep_prepend_prepend, pre, badArity, hchEq])
          (by rw [hstepT]; simp only [callFun, har, ↓reduceIte, tracedStep_prepend_prepend, pre, badArity])
          hhS hhT hstack
    | legacy e =>
      exact env.ru_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
        (pre := pre) (exc := legacyFunExc (.fn (.legacy e) captures))
        (by rw [hstepS]; simp only [callFun, tracedStep_prepend_prepend, pre, hchEq])
        (by rw [hstepT]; simp only [callFun, tracedStep_prepend_prepend, pre])
        hhS hhT hstack
  | _ =>
    refine env.ru_raise_step runtime (s1 := (s.charge runtime 1).2) (t1 := (t.charge runtime 1).2)
      (pre := (t.charge runtime 1).1) (exc := ?_) ?_ ?_ hhS hhT hstack
    rotate_left
    · rw [hstepS, ← hchEq]; rfl
    · exact hstepT.trans rfl

end RuEnv

end BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete
