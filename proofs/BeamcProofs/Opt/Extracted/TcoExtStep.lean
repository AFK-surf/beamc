/-
  Front A-26: Zero-Callback Concrete Bridge for `opt.tco.tco` on `CoreToFullSsa.program`

  Part 3d (`TcoExtStep.lean`):
  External-function lockstep handler `tco_ext_step`: handles every frame outside
  function `fi` via `env.info.extBlockAt` and `CoreToFullSsa.instr_relocate_info` /
  `CoreToFullSsa.directCall_relocate_info`.
-/
import BeamcProofs.Opt.Extracted.CoreToFullSsaInstructionRelocation
import BeamcProofs.Opt.Extracted.TcoCallReturn

namespace BeamcProofs.Opt.Extracted.TcoConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation (SameProcess)

namespace TcoEnv

variable {p q : ssa.SsaProgram} {fi : Usize}
  {external : Exports} {source target : Program}
  {edit : TcoConcreteEdit p q fi} {hpwf : TcoProgramWf p fi external}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

/-! ### External-function lockstep handler `tco_ext_step` -/

/-- Unified step handler for any `.ext` frame (outside function `fi`). -/
theorem tco_ext_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    (hmod : s.frame.point.modAtom = t.frame.point.modAtom)
    (hok : env.extPcOk s.frame.point.modAtom s.frame.point.pc)
    (hpc : t.frame.point.pc = env.shiftPc s.frame.point.modAtom s.frame.point.pc)
    (hregs : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s.process t.process) :
    TcoStepResult runtime env s t := by
  rcases env.info.extBlockAt s.frame.point.modAtom s.frame.point.pc t.frame.point.pc hok hpc with
    ⟨_, hnoneT⟩ | ⟨g, baseS, baseT, off, arrS, arrT, hoffT, hsize, hgMod, hpcS, hpcT, hlo, hhi, hbaseT, hfS, hfT, hcodeS, hcodeT⟩
  · exact TcoStepResult.of_stuck (by unfold FullSsa.step; simp [State.currentModule, ← hmod, hnoneT])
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
    have hBlkTarget : ∀ (fb : ssa.BlockId), g.blocks.val[fb.val]?.isSome = true →
        env.extPcOk s.frame.point.modAtom (CoreToFullSsa.blockPc g baseS fb.val) ∧
        CoreToFullSsa.blockPc g baseT fb.val = env.shiftPc s.frame.point.modAtom (CoreToFullSsa.blockPc g baseS fb.val) := by
      intro fb hfb
      have hlt := blockPc_lt_function_size hfS hfb
      have hgeS := blockPc_ge_base' g baseS fb.val
      have hgeT := blockPc_ge_base' g baseT fb.val
      have hsub := blockPc_sub_base_eq g baseS baseT fb.val
      have h1 := hInFn (CoreToFullSsa.blockPc g baseS fb.val - baseS) hlt
      have hEqS : baseS + (CoreToFullSsa.blockPc g baseS fb.val - baseS) = CoreToFullSsa.blockPc g baseS fb.val := by omega
      have hEqT : baseT + (CoreToFullSsa.blockPc g baseS fb.val - baseS) = CoreToFullSsa.blockPc g baseT fb.val := by omega
      rw [hEqS, hEqT] at h1
      exact h1
    have hRelCallee : ∀ id fS pcS, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (fS, pcS) →
        ∃ fT pcT, (CoreToFullSsa.programLink (funIndex := none) q).callee id = some (fT, pcT) ∧
          fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
          fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
          (fS.mod_atom.val = g.mod_atom.val →
            (g.mod_atom.val = env.modAtom ∧ pcS = env.base ∧ pcT = env.base) ∨
            (env.extPcOk g.mod_atom.val pcS ∧ pcT = env.shiftPc g.mod_atom.val pcS)) := by
      intro id fS pcS hcs
      rcases env.info.calleeRel id fS pcS hcs with ⟨_, rfl, rfl, hct⟩ | ⟨_, hokC, hct⟩
      · exact ⟨edit.rewritten, env.base, hct, edit.metaMod, edit.metaFun, edit.metaConv,
          edit.metaParamTypes, edit.metaRetTypes, fun hm => .inl ⟨hm.symm, rfl, rfl⟩⟩
      · exact ⟨fS, env.shiftPc fS.mod_atom.val pcS, hct, rfl, rfl, rfl, rfl, rfl,
          fun hm => .inr ⟨by rw [← hm]; exact hokC, by rw [← hm]⟩⟩
    obtain ⟨eb, blk, _, hcases⟩ := function_off_cases hfS hfT hoffS hoffT
    rcases hcases with ⟨pos, ins, _, hoff1, hiS, hiT⟩ | ⟨tmS, tmT, htmEqS, htmEqT, htmS, htmT⟩
    · -- Instruction case: delegate to `CoreToFullSsa.instr_relocate_info`
      have hAdvOk : env.extPcOk s.frame.point.modAtom s.advance.frame.point.pc ∧
          t.advance.frame.point.pc = env.shiftPc s.frame.point.modAtom s.advance.frame.point.pc := by
        have := hInFn (off + 1) hoff1
        simpa [State.advance, State.atPc, hpcS, hpcT, Nat.add_assoc] using this
      have hModeKeep : ∀ d, env.TcoCallModeRel s t (.keep d) (.keep d) := fun d =>
        .keep d d (.ext (by simpa [State.advance, State.atPc] using hmod)
          hAdvOk.1 hAdvOk.2 (by simpa [State.advance, State.atPc] using hregs) hhS hhT hcS hcT rfl rfl rfl rfl)
      have hModeMany : ∀ ds, env.TcoCallModeRel s t (.keepMany ds) (.keepMany ds) := fun ds =>
        .keepMany ds ds (.ext (by simpa [State.advance, State.atPc] using hmod)
          hAdvOk.1 hAdvOk.2 (by simpa [State.advance, State.atPc] using hregs) hhS hhT hcS hcT rfl rfl rfl rfl) rfl
      have hModeRel : ∀ mode, mode ≠ .tail → env.TcoCallModeRel s t mode mode := by
        intro mode hne; cases mode with
        | tail => exact absurd rfl hne
        | keep d => exact hModeKeep d
        | keepMany ds => exact hModeMany ds
      rcases CoreToFullSsa.instr_relocate_info
          (Rel := fun m sp tp _ => (m = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
            (env.extPcOk m sp ∧ tp = env.shiftPc m sp))
          hiS hiT env.info.literalEq hRelCallee env.info.exportIdEq
          (fun m idx feS hf => by
            obtain ⟨feT, hft, hsig, _⟩ := env.info.funsRelS m idx feS (env.info.funsTables.1.symm ▸ hf)
            exact ⟨feT, env.info.funsTables.2 ▸ hft, hsig⟩) with
        ⟨pbS, pbT, hblkS, hblkT, hop, hargs, hrep, _, hfail⟩ |
        ⟨cost, hblkS, hblkT⟩ |
        ⟨sp, tp, reps, args, mode, hblkS, hblkT, hneTail, _, hrelPt⟩ |
        ⟨m, n, args, mode, hblkS, hblkT, hneTail, _⟩ |
        ⟨fv, args, mode, hblkS, hblkT, hneTail, _, _⟩ |
        ⟨mv, fv, args, mode, hblkS, hblkT, hneTail, _, _, _⟩
      · -- PrimBlock
        rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
        cases hread : pbT.args.mapM (Operand.read t.frame.regs) with
        | none =>
          exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread])
        | some vals =>
          have hreadS : pbS.args.mapM (Operand.read s.frame.regs) = some vals := by rw [hargs, hregs, hread]
          have hevalEq := prim_eval_sameProcess runtime t.currentModule hproc pbT.op vals
          cases hev : pbT.op.eval runtime t.currentModule t.process vals with
          | malformed =>
            exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev])
          | values defs procT tr =>
            rw [hev] at hevalEq
            have hevS : pbS.op.eval runtime s.currentModule s.process vals =
                .values defs { procT with reds := s.process.reds } tr := by
              simpa [hop, State.currentModule, hmod, FullPassSound.Licm.outcomeBudget] using hevalEq
            cases hbind : bindResults t.frame.regs pbT.replacements defs with
            | none =>
              exact TcoStepResult.of_stuck
                (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hbind])
            | some regs' =>
              have hbindS : bindResults s.frame.regs pbS.replacements defs = some regs' := by
                rw [hregs, hrep, hbind]
              exact TcoStepResult.of_lockstep_next
                (s' := ({ s with process := { procT with reds := s.process.reds } }).advance.withRegs regs')
                (t' := ({ t with process := procT }).advance.withRegs regs')
                (trS := tr) (trT := tr)
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS, hbindS])
                (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hbind])
                rfl
                ⟨.ext (by simpa [State.advance, State.atPc, State.withRegs] using hmod)
                  hAdvOk.1 hAdvOk.2 rfl hhS hhT hcS hcT,
                  hstack, by rfl⟩
          | failed exc procT tr =>
            rw [hev] at hevalEq
            have hevS : pbS.op.eval runtime s.currentModule s.process vals =
                .failed exc { procT with reds := s.process.reds } tr := by
              simpa [hop, State.currentModule, hmod, FullPassSound.Licm.outcomeBudget] using hevalEq
            cases hfbS : pbS.failBlock with
            | none =>
              cases hfbT : pbT.failBlock with
              | some _ => rw [hfbS, hfbT] at hfail; exact False.elim hfail
              | none =>
                exact env.tco_raise_step runtime
                  (s1 := { s with process := { procT with reds := s.process.reds } })
                  (t1 := { t with process := procT })
                  (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS, hfbS]; rfl)
                  (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hfbT])
                  rfl hhS hhT hstack
            | some fS =>
              cases hfbT : pbT.failBlock with
              | none => rw [hfbS, hfbT] at hfail; exact False.elim hfail
              | some fT =>
                rw [hfbS, hfbT] at hfail
                obtain ⟨fb, hfb, rfl, rfl⟩ := hfail
                obtain ⟨hokFb, hpcFb⟩ := hBlkTarget fb hfb
                have hS : FullSsa.step runtime source s =
                    (jump runtime { s with process := { procT with reds := s.process.reds } }
                      (CoreToFullSsa.blockPc g baseS fb.val)).prepend tr := by
                  unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS, hfbS]
                have hT : FullSsa.step runtime target t =
                    (jump runtime { t with process := procT }
                      (CoreToFullSsa.blockPc g baseT fb.val)).prepend tr := by
                  unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hfbT]
                rw [jump_eq_charge, TracedStep.prepend] at hS hT
                exact TcoStepResult.of_lockstep_next hS hT
                  (by rw [eraseInternalEvents_append, eraseInternalEvents_append,
                        charge_erase_eq, charge_erase_eq])
                  ⟨.ext (by simpa [State.atPc] using hmod) hokFb hpcFb hregs hhS hhT hcS hcT,
                    hstack, by rfl⟩
      · -- checkReductions
        rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
        exact TcoStepResult.of_lockstep_next
          (s' := (s.charge runtime cost).2.advance)
          (t' := (t.charge runtime cost).2.advance)
          (trS := (s.charge runtime cost).1) (trT := (t.charge runtime cost).1)
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm])
          (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm])
          ((charge_erase_eq runtime s.process.reds cost).trans (charge_erase_eq runtime t.process.reds cost).symm)
          ⟨.ext (by simpa [State.charge, State.advance, State.atPc] using hmod)
            hAdvOk.1 hAdvOk.2 hregs hhS hhT hcS hcT,
            hstack, sameProcess_charge runtime hproc cost cost⟩
      · -- callDirect / callWorker
        rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
        have hrelPt' : (s.frame.point.modAtom = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
            (env.extPcOk s.frame.point.modAtom sp ∧ tp = env.shiftPc s.frame.point.modAtom sp) := by
          rw [← hgMod]; exact hrelPt
        cases reps with
        | none =>
          cases hread : args.mapM (Operand.read t.frame.regs) with
          | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
          | some vals =>
            exact env.tco_callLocal_step runtime
              (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hread]; rfl)
              (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
              hmod (hModeRel mode hneTail) hstack hproc hrelPt'
        | some params =>
          cases hread : args.mapM (Operand.read t.frame.regs) with
          | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
          | some vals =>
            by_cases hacc : CallRep.acceptsAll params vals
            · exact env.tco_callLocal_step runtime
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hread, hacc]; rfl)
                (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread, hacc])
                hmod (hModeRel mode hneTail) hstack hproc hrelPt'
            · exact TcoStepResult.of_stuck
                (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread, hacc])
      · -- callImport
        rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
        cases hread : args.mapM (Operand.read t.frame.regs) with
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
        | some vals =>
          exact env.tco_callExt_step runtime
            (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hread]; rfl)
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
            hmod hhS hhT (hModeRel mode hneTail) hstack hproc
      · -- callClosure
        rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
        cases hfv : fv.read t.frame.regs with
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv])
        | some funVal =>
          cases hread : args.mapM (Operand.read t.frame.regs) with
          | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv, hread])
          | some vals =>
            exact env.tco_callFun_step runtime
              (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hfv, hread]; rfl)
              (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv, hread])
              hmod hhS hhT (hModeRel mode hneTail) hstack hproc
      · -- callApply
        rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
        cases hmv : mv.read t.frame.regs with
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv])
        | some modVal =>
          cases hfv : fv.read t.frame.regs with
          | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv])
          | some funVal =>
            cases hread : args.mapM (Operand.read t.frame.regs) with
            | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv, hread])
            | some vals =>
              exact env.tco_apply_step runtime
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hmv, hfv, hread]; rfl)
                (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv, hread])
                hmod hhS hhT (hModeRel mode hneTail) hstack hproc
    · -- Terminator case
      rw [htmEqS] at hstepAtS; rw [htmEqT] at hstepAtT
      have hEdgeStep : ∀ (dst : ssa.BlockId) (args : List ssa.ValId) (eS eT : Edge),
          CoreToFullSsa.edge g baseS eb.params.val dst args = some eS →
          CoreToFullSsa.edge g baseT eb.params.val dst args = some eT →
          FullSsa.step runtime source s = execEdge runtime s eS →
          FullSsa.step runtime target t = execEdge runtime t eT →
          TcoStepResult runtime env s t := by
        intro dst args eS eT heS heT hS hT
        unfold CoreToFullSsa.edge at heS heT
        cases hdb : g.blocks.val[dst.val]? with
        | none => simp [hdb] at heS
        | some dblk =>
          simp only [hdb, Option.bind_eq_bind, Option.bind_some] at heS heT
          split at heS
          · rename_i hlen
            simp only [hlen, ↓reduceIte] at heS heT
            cases heS; cases heT
            obtain ⟨hokDst, hpcDst⟩ := hBlkTarget dst (by simp [hdb])
            cases hread : (dblk.params.val.zip args).map (fun (p, a) =>
                (CoreToFullSsa.slot eb.params.val p, CoreToFullSsa.operand eb.params.val a)) |>.mapM
                (fun (d, op) => (op.read t.frame.regs).map (d, ·)) with
            | none => exact TcoStepResult.of_stuck (by rw [hT]; simp [execEdge, hread])
            | some pairs =>
              have hS' : FullSsa.step runtime source s =
                  jump runtime (s.withRegs (pairs.foldl (fun r (d, v) => r.write d v) s.frame.regs))
                    (CoreToFullSsa.blockPc g baseS dst.val) := by
                rw [hS]; simp [execEdge, hregs, hread]
              have hT' : FullSsa.step runtime target t =
                  jump runtime (t.withRegs (pairs.foldl (fun r (d, v) => r.write d v) t.frame.regs))
                    (CoreToFullSsa.blockPc g baseT dst.val) := by
                rw [hT]; simp [execEdge, hread]
              rw [jump_eq_charge] at hS' hT'
              exact TcoStepResult.of_lockstep_next hS' hT'
                ((charge_erase_eq runtime s.process.reds _).trans (charge_erase_eq runtime t.process.reds _).symm)
                ⟨.ext (by simpa [State.atPc, State.withRegs] using hmod) hokDst hpcDst
                  (by simp [State.atPc, State.withRegs, hregs]) hhS hhT hcS hcT,
                  hstack, sameProcess_charge runtime hproc _ _⟩
          · cases heS
      cases hbt : blk.term with
      | Return values =>
        rw [hbt] at htmS htmT
        simp only [CoreToFullSsa.term, Option.some.injEq] at htmS htmT
        subst htmS; subst htmT
        cases hread : (values.val.map (CoreToFullSsa.operand eb.params.val)).mapM (Operand.read t.frame.regs) with
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
        | some vals =>
          have hpNil : ∀ {α : Type} (x : TracedStep α), x.prepend [] = x := fun x => by cases x <;> rfl
          exact env.tco_returnValues_step runtime (preS := []) (preT := []) (vals := vals)
            (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hread, hpNil])
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread, hpNil])
            rfl hstack hproc
      | Jump dst args =>
        rw [hbt] at htmS htmT
        simp only [CoreToFullSsa.term, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at htmS htmT
        obtain ⟨eS, heS, htmSE⟩ := htmS; cases htmSE
        obtain ⟨eT, heT, htmTE⟩ := htmT; cases htmTE
        exact hEdgeStep dst args.val eS eT heS heT
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, read_const_bool_true])
          (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, read_const_bool_true])
      | Branch cond yes ys no ns =>
        rw [hbt] at htmS htmT
        simp only [CoreToFullSsa.term, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at htmS htmT
        obtain ⟨yS, hyS, nS, hnS, htmSE⟩ := htmS; cases htmSE
        obtain ⟨yT, hyT, nT, hnT, htmTE⟩ := htmT; cases htmTE
        cases hc : (CoreToFullSsa.operand eb.params.val cond).read t.frame.regs with
        | some val =>
          cases val with
          | bool bval =>
            cases bval with
            | true =>
              exact hEdgeStep yes ys.val yS yT hyS hyT
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hc])
                (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hc])
            | false =>
              exact hEdgeStep no ns.val nS nT hnS hnT
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hc])
                (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hc])
          | _ => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hc])
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hc])
      | TailCallDirect callee args =>
        rw [hbt] at htmS htmT
        simp only [CoreToFullSsa.term] at htmS htmT
        cases hcal : (CoreToFullSsa.programLink (funIndex := none) p).callee callee with
        | none => simp [hcal] at htmS
        | some cp =>
          obtain ⟨fC, pcC⟩ := cp
          obtain ⟨fCT, pcCT, hcalT, _, _, _, _, _, _⟩ := hRelCallee callee fC pcC hcal
          rw [hcal] at htmS; rw [hcalT] at htmT
          rcases CoreToFullSsa.directCall_relocate_info
              (Rel := fun m sp tp _ => (m = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
                (env.extPcOk m sp ∧ tp = env.shiftPc m sp))
              htmS htmT hRelCallee env.info.exportIdEq with
            ⟨sp, tp, reps, rfl, rfl, hrelPt⟩ | ⟨m, n, rfl, rfl⟩
          · have hrelPt' : (s.frame.point.modAtom = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
                (env.extPcOk s.frame.point.modAtom sp ∧ tp = env.shiftPc s.frame.point.modAtom sp) := by
              rw [← hgMod]; exact hrelPt
            cases reps with
            | none =>
              cases hread : (args.val.map (CoreToFullSsa.operand eb.params.val)).mapM (Operand.read t.frame.regs) with
              | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
              | some vals =>
                exact env.tco_callLocal_step runtime
                  (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hread]; rfl)
                  (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
                  hmod .tail hstack hproc hrelPt'
            | some params =>
              cases hread : (args.val.map (CoreToFullSsa.operand eb.params.val)).mapM (Operand.read t.frame.regs) with
              | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
              | some vals =>
                by_cases hacc : CallRep.acceptsAll params vals
                · exact env.tco_callLocal_step runtime
                    (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hread, hacc]; rfl)
                    (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread, hacc])
                    hmod .tail hstack hproc hrelPt'
                · exact TcoStepResult.of_stuck
                    (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread, hacc])
          · cases hread : (args.val.map (CoreToFullSsa.operand eb.params.val)).mapM (Operand.read t.frame.regs) with
            | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
            | some vals =>
              exact env.tco_callExt_step runtime
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hread]; rfl)
                (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
                hmod hhS hhT .tail hstack hproc
      | TailCallBif m n args =>
        rw [hbt] at htmS htmT
        simp only [CoreToFullSsa.term, Option.some.injEq] at htmS htmT
        subst htmS; subst htmT
        cases hread : (args.val.map (CoreToFullSsa.operand eb.params.val)).mapM (Operand.read t.frame.regs) with
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
        | some vals =>
          exact env.tco_callExt_step runtime
            (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hread]; rfl)
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
            hmod hhS hhT .tail hstack hproc
      | TailCallFun id args =>
        rw [hbt] at htmS htmT
        simp only [CoreToFullSsa.term, Option.some.injEq] at htmS htmT
        subst htmS; subst htmT
        cases hfv : (CoreToFullSsa.operand eb.params.val id).read t.frame.regs with
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv])
        | some funVal =>
          cases hread : (args.val.map (CoreToFullSsa.operand eb.params.val)).mapM (Operand.read t.frame.regs) with
          | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv, hread])
          | some vals =>
            exact env.tco_callFun_step runtime
              (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hfv, hread]; rfl)
              (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv, hread])
              hmod hhS hhT .tail hstack hproc
      | TailCallApply modId funId args =>
        rw [hbt] at htmS htmT
        simp only [CoreToFullSsa.term, Option.some.injEq] at htmS htmT
        subst htmS; subst htmT
        cases hmv : (CoreToFullSsa.operand eb.params.val modId).read t.frame.regs with
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv])
        | some modVal =>
          cases hfv : (CoreToFullSsa.operand eb.params.val funId).read t.frame.regs with
          | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv])
          | some funVal =>
            cases hread : (args.val.map (CoreToFullSsa.operand eb.params.val)).mapM (Operand.read t.frame.regs) with
            | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv, hread])
            | some vals =>
              exact env.tco_apply_step runtime
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hregs, hmv, hfv, hread]; rfl)
                (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv, hread])
                hmod hhS hhT .tail hstack hproc
      | Unreachable =>
        rw [hbt] at htmT
        simp only [CoreToFullSsa.term, Option.some.injEq] at htmT
        subst htmT
        exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, Operand.read])
      | _ => rw [hbt] at htmS; simp [CoreToFullSsa.term] at htmS

end TcoEnv

end BeamcProofs.Opt.Extracted.TcoConcrete
