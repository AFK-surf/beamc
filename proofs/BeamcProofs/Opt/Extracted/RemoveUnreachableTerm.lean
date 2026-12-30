import BeamcProofs.Opt.Extracted.RemoveUnreachableStep

namespace BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete.RuEnv

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.RemoveUnreachable (Layout)

/-- Terminators representable by the reference lowering, with the destinations of
jumps and branches related by the pass's block map. -/
inductive MappedTerm (rel : ssa.BlockId → ssa.BlockId → Prop) :
    ssa.SsaTerm → ssa.SsaTerm → Prop where
  | jump {a b} (args) : rel a b → MappedTerm rel (.Jump a args) (.Jump b args)
  | branch {sy sn ty tn} (cond ys ns) : rel sy ty → rel sn tn →
      MappedTerm rel (.Branch cond sy ys sn ns) (.Branch cond ty ys tn ns)
  | ret (values) : MappedTerm rel (.Return values) (.Return values)
  | localTail (callee args) :
      MappedTerm rel (.TailCallDirect callee args) (.TailCallDirect callee args)
  | importTail (m n args) :
      MappedTerm rel (.TailCallBif m n args) (.TailCallBif m n args)
  | closureTail (fv args) :
      MappedTerm rel (.TailCallFun fv args) (.TailCallFun fv args)
  | applyTail (mv fv args) :
      MappedTerm rel (.TailCallApply mv fv args) (.TailCallApply mv fv args)
  | unreachable : MappedTerm rel .Unreachable .Unreachable

variable {p q : ssa.SsaProgram} {fi : Usize}
  {f f' : ssa.SsaFunction} {external : Exports} {source target : Program}
  {layout : Layout f f'} {hwf : RuProgramWf p fi external}
  {hfi : p.functions.val[fi.val]? = some f}
  {hq : q = { p with functions := p.functions.set fi f' }}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

/-- Lift a projected pair of matching terminators into an actual execution step. -/
theorem ru_term_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt)
    {s t : State World} {g g' : ssa.SsaFunction} {baseS baseT : Nat}
    {entry : List ssa.ValId} {rawS rawT : ssa.SsaTerm} {tmS tmT : Term}
    {destRel : ssa.BlockId → ssa.BlockId → Prop}
    (mapped : MappedTerm destRel rawS rawT)
    (hmodS : g.mod_atom.val = s.currentModule)
    (hmodT : g'.mod_atom = g.mod_atom)
    (translateS : CoreToFullSsa.term g baseS entry (fun _ => none) rawS env.linkS = some tmS)
    (translateT : CoreToFullSsa.term g' baseT entry (fun _ => none) rawT env.linkT = some tmT)
    (placedS : CoreToFullSsa.codeAt source s = some (.control tmS))
    (placedT : CoreToFullSsa.codeAt target t = some (.control tmT))
    (land : ∀ {old new args es et}, destRel old new →
      CoreToFullSsa.edge g baseS entry old args = some es →
      CoreToFullSsa.edge g' baseT entry new args = some et →
      env.RuEdgeRel s.frame t.frame es et)
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hregs : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s.process = t.process) :
    RuStepResult runtime env s t := by
  cases mapped with
  | jump args dst =>
    simp only [CoreToFullSsa.term, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at translateS translateT
    obtain ⟨es, hs, rfl⟩ := translateS
    obtain ⟨et, ht, rfl⟩ := translateT
    have edge := land dst hs ht
    exact env.ru_cond_step runtime placedS placedT edge edge hregs hstack hproc
  | branch cond ys ns yes no =>
    simp only [CoreToFullSsa.term, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at translateS translateT
    obtain ⟨esy, hsy, esn, hsn, rfl⟩ := translateS
    obtain ⟨ety, hty, etn, htn, rfl⟩ := translateT
    exact env.ru_cond_step runtime placedS placedT
      (land yes hsy hty) (land no hsn htn) hregs hstack hproc
  | ret values =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at translateS translateT
    subst tmS; subst tmT
    exact env.ru_return_step runtime placedS placedT hregs hstack hproc
  | localTail callee args =>
    simp only [CoreToFullSsa.term] at translateS translateT
    cases found : env.linkS.callee callee with
    | none => simp [found] at translateS
    | some row =>
      obtain ⟨fn, pc⟩ := row
      obtain ⟨_, _, foundT, _⟩ := env.relCallee g.mod_atom.val callee fn pc found
      rw [found] at translateS
      rw [foundT] at translateT
      simp only [hmodT] at translateT
      rcases CoreToFullSsa.directCall_relocate_info
          (Rel := fun m sp tp _ => (m = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
            (env.extPcOk m sp ∧ tp = env.shiftPc m sp))
          translateS translateT (env.relCallee g.mod_atom.val) env.info.exportIdEq with
        ⟨sp, tp, reps, rfl, rfl, link⟩ | ⟨m, n, rfl, rfl⟩
      · exact env.ru_call_step runtime placedS placedT
          (.localCall sp tp reps _ .tail (by simpa only [hmodS, State.currentModule] using link))
          (by cases reps <;> intro mode eq ne <;> cases eq <;> exact (ne rfl).elim)
          hmod hregs hhS hhT hstack hproc
      · exact env.ru_call_step runtime placedS placedT (.importCall m n _ .tail)
          (fun _ eq ne => (ne eq.symm).elim) hmod hregs hhS hhT hstack hproc
  | importTail m n args =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at translateS translateT
    subst tmS; subst tmT
    exact env.ru_call_step runtime placedS placedT (.importCall _ _ _ .tail)
      (fun _ eq ne => (ne eq.symm).elim) hmod hregs hhS hhT hstack hproc
  | closureTail fv args =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at translateS translateT
    subst tmS; subst tmT
    exact env.ru_call_step runtime placedS placedT (.closureCall _ _ .tail)
      (fun _ eq ne => (ne eq.symm).elim) hmod hregs hhS hhT hstack hproc
  | applyTail mv fv args =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at translateS translateT
    subst tmS; subst tmT
    exact env.ru_call_step runtime placedS placedT (.applyCall _ _ _ .tail)
      (fun _ eq ne => (ne eq.symm).elim) hmod hregs hhS hhT hstack hproc
  | unreachable =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at translateS translateT
    subst tmS; subst tmT
    unfold CoreToFullSsa.codeAt at placedS placedT
    exact .of_stuck (by unfold FullSsa.step; rw [placedT]; rfl)
      (by unfold FullSsa.step; rw [placedS]; rfl)

end BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete.RuEnv
