/-
  Front A-27: Zero-Callback Concrete Bridge for `opt.rewrite.remove_unreachable` on `CoreToFullSsa.program`

  Part 4 (`RemoveUnreachableExtStep.lean`):
  External-function lockstep handler `ru_ext_step`: handles every frame outside
  function `fi` via `env.info.extBlockAt` and `CoreToFullSsa.instr_relocate_info` /
  `CoreToFullSsa.directCall_relocate_info`.
-/
import BeamcProofs.Opt.Extracted.CoreToFullSsaInstructionRelocation
import BeamcProofs.Opt.Extracted.RemoveUnreachableTerm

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

/-- Unified step handler for any `.ext` frame (outside function `fi`). -/
theorem ru_ext_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World}
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hok : env.extPcOk s.frame.point.modAtom s.frame.point.pc)
    (hpc : t.frame.point.pc = env.shiftPc s.frame.point.modAtom s.frame.point.pc)
    (hregs : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hstack : List.Forall₂ env.RuContRel s.stack t.stack)
    (hproc : s.process = t.process) :
    RuStepResult runtime env s t := by
  rcases env.info.extBlockAt s.frame.point.modAtom s.frame.point.pc t.frame.point.pc hok hpc with
    ⟨hnoneS, hnoneT⟩ | ⟨g, baseS, baseT, off, arrS, arrT, hoffT, hsize, hgMod, hpcS, hpcT, hlo, hhi, hbaseT, hfS, hfT, hcodeS, hcodeT⟩
  · exact .of_stuck (by unfold FullSsa.step; simp [State.currentModule, ← hmod, hnoneT])
      (by unfold FullSsa.step; simp [State.currentModule, hnoneS])
  · have hoffS : off < arrS.size := hsize.symm ▸ hoffT
    have hstepAtS : (source.blocks s.currentModule)[s.frame.point.pc]? = some (arrS[off]'hoffS) := hcodeS
    have hstepAtT : (target.blocks t.currentModule)[t.frame.point.pc]? = some (arrT[off]'hoffT) := by
      simpa [State.currentModule, hmod] using hcodeT
    have hInFn : ∀ k, k < arrS.size →
        env.extPcOk s.frame.point.modAtom (baseS + k) ∧
        baseT + k = env.shiftPc s.frame.point.modAtom (baseS + k) := by
      intro k hk
      constructor
      · intro hm
        by_cases hlt : baseS < env.base
        · exact .inl (by have := hlo hm hlt; dsimp [base] at *; omega)
        · exact .inr (by have := hhi hm hlt; dsimp [base] at *; omega)
      · unfold shiftPc
        by_cases hm : s.frame.point.modAtom = env.modAtom
        · simp only [hm, ↓reduceIte] at hbaseT ⊢
          by_cases hlt : baseS < env.base
          · have hlt' : baseS + k < env.base := by have := hlo hm hlt; dsimp [base] at *; omega
            simp only [hlt, hlt', ↓reduceIte] at hbaseT ⊢; omega
          · have hge : env.base + env.info.arrS.size ≤ baseS := hhi hm hlt
            have hlt' : ¬ (baseS + k < env.base) := by omega
            simp only [hlt, hlt', ↓reduceIte] at hbaseT ⊢; dsimp [base] at *; omega
        · simp only [hm, ↓reduceIte] at hbaseT ⊢; omega
    have jumpRel : ∀ (fb : ssa.BlockId), g.blocks.val[fb.val]?.isSome = true →
        env.RuJumpRel s.frame t.frame (CoreToFullSsa.blockPc g baseS fb.val)
          (CoreToFullSsa.blockPc g baseT fb.val) := by
      intro fb hfb
      have shifted := blockPc_sub_base_eq g baseS baseT fb.val
      have lowerS := blockPc_ge_base' g baseS fb.val
      have lowerT := blockPc_ge_base' g baseT fb.val
      obtain ⟨outside, pc⟩ := hInFn _ (blockPc_lt_function_size hfS hfb)
      rw [show baseS + (CoreToFullSsa.blockPc g baseS fb.val - baseS) =
        CoreToFullSsa.blockPc g baseS fb.val by omega] at outside pc
      rw [show baseT + (CoreToFullSsa.blockPc g baseS fb.val - baseS) =
        CoreToFullSsa.blockPc g baseT fb.val by omega] at pc
      exact ⟨by rw [hpcS, hpcT]; omega,
        fun _ => .ext hmod outside pc rfl hhS hhT hcS hcT⟩
    obtain ⟨eb, blk, _, hcases⟩ := function_off_cases hfS hfT hoffS hoffT
    rcases hcases with ⟨pos, ins, _, hoff1, hiS, hiT⟩ | ⟨tmS, tmT, htmEqS, htmEqT, htmS, htmT⟩
    · have hAdvOk : env.extPcOk s.frame.point.modAtom s.advance.frame.point.pc ∧
          t.advance.frame.point.pc = env.shiftPc s.frame.point.modAtom s.advance.frame.point.pc := by
        have := hInFn (off + 1) hoff1
        simpa [State.advance, State.atPc, hpcS, hpcT, Nat.add_assoc] using this
      have hAdvFr : env.RuFrameRel s.advance.frame t.advance.frame :=
        .ext (by simpa [State.advance, State.atPc] using hmod)
          hAdvOk.1 hAdvOk.2 (by simpa [State.advance, State.atPc] using hregs) hhS hhT hcS hcT
      rcases CoreToFullSsa.instr_relocate_info
          (Rel := fun m sp tp _ => (m = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
            (env.extPcOk m sp ∧ tp = env.shiftPc m sp))
          hiS hiT env.info.literalEq (env.relCallee g.mod_atom.val) env.info.exportIdEq
          (fun m idx feS hf => by
            obtain ⟨feT, hft, hsig, _⟩ := env.info.funsRelS m idx feS (env.info.funsTables.1.symm ▸ hf)
            exact ⟨feT, env.info.funsTables.2 ▸ hft, hsig⟩) with
        ⟨pbS, pbT, hblkS, hblkT, hop, hargs, hrep, _, hfail⟩ |
        ⟨cost, hblkS, hblkT⟩ |
        ⟨sp, tp, reps, args, mode, hblkS, hblkT, _, _, hrelPt⟩ |
        ⟨m, n, args, mode, hblkS, hblkT, _, _⟩ |
        ⟨fv, args, mode, hblkS, hblkT, _, _, _⟩ |
        ⟨mv, fv, args, mode, hblkS, hblkT, _, _, _, _⟩
      · have guarded : match pbS.failBlock, pbT.failBlock with
          | none, none => True
          | some sp, some tp => env.RuJumpRel s.frame t.frame sp tp
          | _, _ => False := by
          cases hs : pbS.failBlock <;> cases ht : pbT.failBlock
          · trivial
          · simp [hs, ht] at hfail
          · simp [hs, ht] at hfail
          · simp only [hs, ht] at hfail
            obtain ⟨fb, atBlock, rfl, rfl⟩ := hfail
            exact jumpRel fb atBlock
        exact env.ru_prim_step runtime (hstepAtS.trans (congrArg some hblkS))
          (hstepAtT.trans (congrArg some hblkT)) hop hargs hrep guarded hAdvFr
          hmod hregs hhS hhT hstack hproc
      · exact env.ru_reductions_step runtime (hstepAtS.trans (congrArg some hblkS))
          (hstepAtT.trans (congrArg some hblkT)) hAdvFr hstack hproc
      · refine env.ru_call_step runtime
          (termS := ProgramSimulation.localCallTerm sp reps args mode)
          (termT := ProgramSimulation.localCallTerm tp reps args mode) ?_ ?_
          (.localCall sp tp reps args mode (by simpa only [hgMod] using hrelPt))
          (fun _ _ _ => hAdvFr) hmod hregs hhS hhT hstack hproc
        · cases reps <;> exact hstepAtS.trans (congrArg some hblkS)
        · cases reps <;> exact hstepAtT.trans (congrArg some hblkT)
      · exact env.ru_call_step runtime (hstepAtS.trans (congrArg some hblkS))
          (hstepAtT.trans (congrArg some hblkT)) (.importCall m n args mode)
          (fun _ _ _ => hAdvFr) hmod hregs hhS hhT hstack hproc
      · exact env.ru_call_step runtime (hstepAtS.trans (congrArg some hblkS))
          (hstepAtT.trans (congrArg some hblkT)) (.closureCall fv args mode)
          (fun _ _ _ => hAdvFr) hmod hregs hhS hhT hstack hproc
      · exact env.ru_call_step runtime (hstepAtS.trans (congrArg some hblkS))
          (hstepAtT.trans (congrArg some hblkT)) (.applyCall mv fv args mode)
          (fun _ _ _ => hAdvFr) hmod hregs hhS hhT hstack hproc
    · have termShape : MappedTerm Eq blk.term blk.term := by
        cases raw : blk.term <;> first
          | exact .ret _
          | exact .jump _ rfl
          | exact .branch _ _ _ rfl rfl
          | exact .localTail _ _
          | exact .importTail _ _ _
          | exact .closureTail _ _
          | exact .applyTail _ _ _
          | exact .unreachable
          | rw [raw] at htmS; simp [CoreToFullSsa.term] at htmS
      refine env.ru_term_step runtime termShape hgMod rfl htmS htmT
        (hstepAtS.trans (congrArg some htmEqS)) (hstepAtT.trans (congrArg some htmEqT))
        ?_ hmod hregs hhS hhT hstack hproc
      intro old new args es et same heS heT
      subst new
      unfold CoreToFullSsa.edge at heS heT
      cases row : g.blocks.val[old.val]? with
      | none => simp [row] at heS
      | some b =>
        simp only [row, Option.bind_eq_bind, Option.bind_some] at heS heT
        split at heS
        · rename_i valid
          simp only [valid, ↓reduceIte] at heS heT
          cases heS; cases heT
          exact ⟨rfl, jumpRel old (by simp [row])⟩
        · cases heS

end RuEnv

end BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete
