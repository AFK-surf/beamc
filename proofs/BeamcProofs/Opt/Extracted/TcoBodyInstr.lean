/-
  Front A-26: Zero-Callback Concrete Bridge for `opt.tco.tco` on `CoreToFullSsa.program`

  Part 3e (`TcoBodyInstr.lean`):
  In-function instruction lockstep handler `tco_body_instr_step` for `pos < origBlk.instrs.val.length`,
  using `CoreToFullSsa.instr_remap_body_info`.
-/
import BeamcProofs.Opt.Extracted.CoreToFullSsaBodyRemap
import BeamcProofs.Opt.Extracted.TcoExtStep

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

private theorem instrDests_eq (oi : ssa.SsaInstr) :
    CoreToFullSsa.instrDests oi = tcoInstrDests oi := by
  cases oi <;> rfl

private theorem instrOperands_eq (oi : ssa.SsaInstr) :
    CoreToFullSsa.instrOperands oi = tcoInstrOperands oi := by
  cases oi <;> rfl

private theorem instrFailBlock_to_pred {oi : ssa.SsaInstr} {fb : ssa.BlockId}
    (h : CoreToFullSsa.instrFailBlock oi = some fb) :
    TcoInstrFail oi fb := by
  cases oi with
  | UnboxI64 _ _ f | IntDiv _ _ _ f | IntRem _ _ _ f =>
    simp [CoreToFullSsa.instrFailBlock] at h; exact h
  | Add _ _ _ f | Sub _ _ _ f | Mul _ _ _ f | Prim _ _ _ f =>
    cases f with
    | none => simp [CoreToFullSsa.instrFailBlock] at h
    | some fb0 => simp [CoreToFullSsa.instrFailBlock] at h; exact h
  | _ => simp [CoreToFullSsa.instrFailBlock] at h

private theorem read_const_operands_eq (rS rT : RegFile) (ops : List Operand)
    (hconst : ∀ op ∈ ops, ∃ v, op = .constant v) :
    ops.mapM (Operand.read rS) = ops.mapM (Operand.read rT) := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨v, rfl⟩ := hconst op (List.mem_cons_self ..)
    simp only [List.mapM_cons, Operand.read]
    rw [ih (fun x hx => hconst x (List.mem_cons_of_mem _ hx))]

private theorem bindResults_eq_writeMany (regs : RegFile) (ds : List Nat) (vals : List FullVal) :
    bindResults regs ds vals = regs.writeMany ds vals := by
  unfold bindResults
  induction ds generalizing regs vals with
  | nil =>
    cases vals with
    | nil => rfl
    | cons _ _ => rfl
  | cons d rest ih =>
    cases vals with
    | nil => rfl
    | cons v ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.foldl_cons,
        RegFile.writeMany]
      exact ih (regs.write d v) ws

/-- Lockstep handler for any instruction position `pos < origBlk.instrs.val.length` inside `fi`. -/
theorem tco_body_instr_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    {b pos : Nat} {origBlk relBlk rewBlk : ssa.SsaBlock}
    (hb : edit.original.blocks.val[b]? = some origBlk)
    (hrelB : edit.relocated.blocks.val[env.targetBlock b]? = some relBlk)
    (hrewB : edit.rewritten.blocks.val[env.targetBlock b]? = some rewBlk)
    (hpos : pos < origBlk.instrs.val.length)
    (hsPt : s.frame.point = ⟨env.modAtom, env.srcPc b pos⟩)
    (htPt : t.frame.point = ⟨env.modAtom, env.tgtPc (env.targetBlock b) pos⟩)
    (hregs : env.BodyRegs b pos s.frame.regs t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s.process t.process) :
    TcoStepResult runtime env s t := by
  have hrelB' : edit.relocated.blocks.val[if b = 0 then edit.original.blocks.val.length else b]? = some relBlk := hrelB
  obtain ⟨relB', hrelB'', _, hrelILen, hrelIns, _⟩ := edit.blockRel b origBlk hb
  cases Option.some.inj (hrelB'.symm.trans hrelB'')
  obtain ⟨oi, ri, hoi, hri, hrm⟩ := hrelIns pos hpos
  obtain ⟨_, rewB', hrewB', htr⟩ := edit.blockRewrite (env.targetBlock b) relBlk hrelB
  cases Option.some.inj (hrewB.symm.trans hrewB')
  have hrewIns : rewBlk.instrs.val[pos]? = some ri := by
    have hprefix : rewBlk.instrs.val = relBlk.instrs.val ∨
        rewBlk.instrs.val = relBlk.instrs.val ++ [.RedsCheck 1#u32] := by
      unfold TailRewrite at htr
      split at htr
      · split at htr
        · have hrc := htr.2.2.2.2
          cases hc : edit.charges with
          | true => simp [hc] at hrc; exact .inl hrc
          | false => simp [hc] at hrc; exact .inr hrc
        · rw [htr.2]; exact .inl rfl
      · rw [htr.2]; exact .inl rfl
    rcases hprefix with heq | heq
    · rw [heq]; exact hri
    · rw [heq, List.getElem?_append_left (by omega)]; exact hri
  obtain ⟨bcS, hoffS, hbcS, harrS, hgeS⟩ :=
    function_block_instr_at env.info.funcS env.origEntry_head hb hoi
  obtain ⟨bcT, hoffT, hbcT, harrT, hgeT⟩ :=
    function_block_instr_at env.info.funcT env.rewEntry_head hrewB hrewIns
  have hplacedS := env.info.placedS _ hoffS
  have hplacedT := env.info.placedT _ hoffT
  rw [harrS] at hplacedS; rw [harrT] at hplacedT
  have hpcEqS : env.base + (CoreToFullSsa.blockPc edit.original env.base b - env.base + pos) = env.srcPc b pos := by
    unfold srcPc base; omega
  have hpcEqT : env.base + (CoreToFullSsa.blockPc edit.rewritten env.base (env.targetBlock b) - env.base + pos) =
      env.tgtPc (env.targetBlock b) pos := by
    unfold tgtPc base; omega
  rw [hpcEqS] at hplacedS; rw [hpcEqT] at hplacedT
  have hstepAtS : (source.blocks s.currentModule)[s.frame.point.pc]? = some bcS := by
    simp only [State.currentModule, hsPt, hplacedS]
  have hstepAtT : (target.blocks t.currentModule)[t.frame.point.pc]? = some bcT := by
    simp only [State.currentModule, htPt, hplacedT]
  have hmod : s.frame.point.modAtom = t.frame.point.modAtom := by rw [hsPt, htPt]
  have hdstsEq : CoreToFullSsa.instrDests oi = tcoInstrDests oi := instrDests_eq oi
  have hdefBounds : ∀ v ∈ CoreToFullSsa.instrDests oi, v.val < edit.original.val_types.val.length := by
    rw [hdstsEq]
    exact (hpwf.defsInBounds edit.original edit.sourceFn origBlk (List.mem_of_getElem? hb)).2 oi
      (List.mem_of_getElem? hoi)
  have huseBounds : ∀ v ∈ tcoInstrOperands oi, v.val < edit.original.val_types.val.length :=
    (hpwf.usesInBounds edit.original edit.sourceFn origBlk (List.mem_of_getElem? hb)).1 oi
      (List.mem_of_getElem? hoi)
  have huseDefs : ∀ v ∈ tcoInstrOperands oi, env.defUse.defined b pos v := fun v hv =>
    env.defUse.instr_uses_def b pos origBlk oi v hb hoi hv
  have hstepDef : ∀ v, env.defUse.defined b (pos + 1) v →
      v ∈ CoreToFullSsa.instrDests oi ∨ env.defUse.defined b pos v := by
    rw [hdstsEq]
    exact fun v hv => env.defUse.step_instr b pos origBlk oi v hb hoi hv
  have hadvS : s.advance.frame.point = ⟨env.modAtom, env.srcPc b (pos + 1)⟩ := by
    simp only [State.advance, State.atPc, hsPt, srcPc, Nat.add_assoc]
  have hadvT : t.advance.frame.point = ⟨env.modAtom, env.tgtPc (env.targetBlock b) (pos + 1)⟩ := by
    simp only [State.advance, State.atPc, htPt, tgtPc, Nat.add_assoc]
  have hRelCallee : ∀ id cS pcS, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (cS, pcS) →
      ∃ cT pcT, (CoreToFullSsa.programLink (funIndex := none) q).callee id = some (cT, pcT) ∧
        cT.mod_atom = cS.mod_atom ∧ cT.fun_atom = cS.fun_atom ∧
        cT.conv = cS.conv ∧ cT.param_types = cS.param_types ∧ cT.ret_types = cS.ret_types ∧
        (cS.mod_atom.val = edit.original.mod_atom.val →
          (edit.original.mod_atom.val = env.modAtom ∧ pcS = env.base ∧ pcT = env.base) ∨
          (env.extPcOk edit.original.mod_atom.val pcS ∧ pcT = env.shiftPc edit.original.mod_atom.val pcS)) := by
    intro id cS pcS hcs
    rcases env.info.calleeRel id cS pcS hcs with ⟨_, rfl, rfl, hct⟩ | ⟨_, hokC, hct⟩
    · exact ⟨edit.rewritten, env.base, hct, edit.metaMod, edit.metaFun, edit.metaConv,
        edit.metaParamTypes, edit.metaRetTypes, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨cS, env.shiftPc cS.mod_atom.val pcS, hct, rfl, rfl, rfl, rfl, rfl,
        fun hm => .inr ⟨by rw [← hm]; exact hokC, by rw [← hm]⟩⟩
  have huseB' : ∀ v ∈ CoreToFullSsa.instrOperands oi, v.val < edit.original.val_types.val.length := by
    rw [instrOperands_eq]; exact huseBounds
  have hModeKeep : ∀ d, CoreToFullSsa.instrDests oi = [d] →
      env.TcoCallModeRel s t (.keep (CoreToFullSsa.slot env.entryS d)) (.keep (CoreToFullSsa.slot env.entryT d)) := by
    intro d hd
    refine .keep _ _ (.body b pos origBlk relBlk rewBlk [d] hb hrelB hrewB hpos
      (fun x hx => hdefBounds x (by rw [hd]; exact hx))
      (fun v hv => by rw [← hd]; exact hstepDef v hv)
      hadvS hadvT hregs hhS hhT hcS hcT rfl rfl rfl rfl)
  have hModeMany : env.TcoCallModeRel s t
      (.keepMany ((CoreToFullSsa.instrDests oi).map (CoreToFullSsa.slot env.entryS)))
      (.keepMany ((CoreToFullSsa.instrDests oi).map (CoreToFullSsa.slot env.entryT))) :=
    .keepMany _ _ (.body b pos origBlk relBlk rewBlk (CoreToFullSsa.instrDests oi) hb hrelB hrewB hpos
      hdefBounds hstepDef hadvS hadvT hregs hhS hhT hcS hcT rfl rfl rfl rfl) (by simp)
  rcases CoreToFullSsa.instr_remap_body_info
      (Rel := fun m sp tp _ => (m = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
        (env.extPcOk m sp ∧ tp = env.shiftPc m sp))
      hrm hbcS hbcT edit.metaMod (fun v hv => edit.vtPrefix v.val hv) hdefBounds huseB'
      env.info.literalEq hRelCallee env.info.exportIdEq
      (fun m idx feS hf => by
        obtain ⟨feT, hft, hsig, _⟩ := env.info.funsRelS m idx feS (env.info.funsTables.1.symm ▸ hf)
        exact ⟨feT, env.info.funsTables.2 ▸ hft, hsig⟩) with
    ⟨pbS, pbT, hblkS, hblkT, hop, hrepS, hrepT, hargsRel, hfailRel⟩ |
    ⟨cost, hblkS, hblkT, hnoDests⟩ |
    ⟨sp, tp, reps, args, hargsIn, hblkS, hblkT, hrelPt⟩ |
    ⟨m, n, args, hargsIn, hblkCases⟩ |
    ⟨fn, args, d, hdEq, hfnIn, haIn, hblkS, hblkT⟩ |
    ⟨mv, fv, args, d, hdEq, hmvIn, hfvIn, haIn, hblkS, hblkT⟩
  · -- 1. PrimBlock
    rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
    have hreadEq : pbS.args.mapM (Operand.read s.frame.regs) = pbT.args.mapM (Operand.read t.frame.regs) := by
      rcases hargsRel with ⟨heq, hconst⟩ | ⟨us, hus, haS, haT⟩
      · rw [← heq]; exact read_const_operands_eq s.frame.regs t.frame.regs pbS.args hconst
      · rw [haS, haT]
        have huIn : ∀ u ∈ us, u ∈ tcoInstrOperands oi := fun u hu => by rw [← instrOperands_eq]; exact hus u hu
        exact env.bodyRegs_read_operands hregs (fun u hu => huseBounds u (huIn u hu))
          (fun u hu => huseDefs u (huIn u hu))
    cases hread : pbT.args.mapM (Operand.read t.frame.regs) with
    | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread])
    | some vals =>
      have hreadS : pbS.args.mapM (Operand.read s.frame.regs) = some vals := hreadEq.trans hread
      have hevalEq := prim_eval_sameProcess runtime t.currentModule hproc pbT.op vals
      cases hev : pbT.op.eval runtime t.currentModule t.process vals with
      | malformed =>
        exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev])
      | values defs procT tr =>
        rw [hev] at hevalEq
        have hevS : pbS.op.eval runtime s.currentModule s.process vals =
            .values defs { procT with reds := s.process.reds } tr := by
          simpa [hop, State.currentModule, hmod, FullPassSound.Licm.outcomeBudget] using hevalEq
        cases hbindT : bindResults t.frame.regs pbT.replacements defs with
        | none =>
          exact TcoStepResult.of_stuck
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hbindT])
        | some regsT' =>
          have hlenEq : (CoreToFullSsa.instrDests oi).length = defs.length := by
            unfold bindResults at hbindT
            split at hbindT
            · rename_i h; rw [hrepT, List.length_map] at h; exact h
            · cases hbindT
          have hwT : t.frame.regs.writeMany ((CoreToFullSsa.instrDests oi).map (CoreToFullSsa.slot env.entryT)) defs =
              some regsT' := by
            rw [← hrepT, ← bindResults_eq_writeMany]; exact hbindT
          have hbindS : ∃ regsS', bindResults s.frame.regs pbS.replacements defs = some regsS' := by
            unfold bindResults; rw [hrepS, List.length_map, hlenEq]; simp
          obtain ⟨regsS', hbindS⟩ := hbindS
          have hwS : s.frame.regs.writeMany ((CoreToFullSsa.instrDests oi).map (CoreToFullSsa.slot env.entryS)) defs =
              some regsS' := by
            rw [← hrepS, ← bindResults_eq_writeMany]; exact hbindS
          have hregs' : env.BodyRegs b (pos + 1) regsS' regsT' :=
            env.bodyRegs_writeMany hregs hstepDef hwS hwT
          exact TcoStepResult.of_lockstep_next
            (s' := ({ s with process := { procT with reds := s.process.reds } }).advance.withRegs regsS')
            (t' := ({ t with process := procT }).advance.withRegs regsT')
            (trS := tr) (trT := tr)
            (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS, hbindS])
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hbindT])
            rfl
            ⟨.body b (pos + 1) origBlk relBlk rewBlk hb hrelB hrewB (Nat.succ_le_of_lt hpos)
              (by simpa [State.advance, State.atPc, State.withRegs] using hadvS)
              (by simpa [State.advance, State.atPc, State.withRegs] using hadvT)
              hregs' hhS hhT hcS hcT, hstack, by rfl⟩
      | failed exc procT tr =>
        rw [hev] at hevalEq
        have hevS : pbS.op.eval runtime s.currentModule s.process vals =
            .failed exc { procT with reds := s.process.reds } tr := by
          simpa [hop, State.currentModule, hmod, FullPassSound.Licm.outcomeBudget] using hevalEq
        cases hfbS : pbS.failBlock with
        | none =>
          cases hfbT : pbT.failBlock with
          | some _ => rw [hfbS, hfbT] at hfailRel; exact False.elim hfailRel
          | none =>
            exact env.tco_raise_step runtime
              (s1 := { s with process := { procT with reds := s.process.reds } })
              (t1 := { t with process := procT })
              (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS, hfbS]; rfl)
              (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hfbT])
              rfl hhS hhT hstack
        | some pS =>
          cases hfbT : pbT.failBlock with
          | none => rw [hfbS, hfbT] at hfailRel; exact False.elim hfailRel
          | some pT =>
            rw [hfbS, hfbT] at hfailRel
            obtain ⟨fb, fb', hfailMatch, hmapFb, hisFb, rfl, rfl⟩ := hfailRel
            cases hfbAt : edit.original.blocks.val[fb.val]? with
            | none => simp [hfbAt] at hisFb
            | some origFb =>
              have hfbLt : fb.val < edit.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hfbAt).1
              obtain ⟨u, huAt, huVal⟩ := edit.mapAt fb.val hfbLt
              have hfb'Eq : fb' = u := by
                simp [alloc.vec.Vec.deref] at hmapFb
                exact Option.some.inj (hmapFb.symm.trans huAt)
              have hfb'Val : fb'.val = env.targetBlock fb.val := by rw [hfb'Eq]; exact huVal
              obtain ⟨relFb, hrelFb, _, _, _, _⟩ := edit.blockRel fb.val origFb hfbAt
              obtain ⟨_, rewFb, hrewFb, _⟩ := edit.blockRewrite (env.targetBlock fb.val) relFb hrelFb
              have hfailPred : TcoInstrFail oi fb := instrFailBlock_to_pred hfailMatch
              have hregsFb : env.BodyRegs fb.val 0 s.frame.regs t.frame.regs := fun v hv hdef =>
                hregs v hv (env.defUse.step_fail b pos origBlk oi fb origFb v hb hoi hfailPred hfbAt hdef)
              have hS : FullSsa.step runtime source s =
                  (jump runtime { s with process := { procT with reds := s.process.reds } }
                    (CoreToFullSsa.blockPc edit.original env.base fb.val)).prepend tr := by
                unfold FullSsa.step; rw [hstepAtS]; simp [exec, execPrim, hreadS, hevS, hfbS]
              have hT : FullSsa.step runtime target t =
                  (jump runtime { t with process := procT }
                    (CoreToFullSsa.blockPc edit.rewritten env.base fb'.val)).prepend tr := by
                unfold FullSsa.step; rw [hstepAtT]; simp [exec, execPrim, hread, hev, hfbT]
              rw [jump_eq_charge, TracedStep.prepend] at hS hT
              exact TcoStepResult.of_lockstep_next hS hT
                (by rw [eraseInternalEvents_append, eraseInternalEvents_append,
                      charge_erase_eq, charge_erase_eq])
                ⟨.body fb.val 0 origFb relFb rewFb hfbAt hrelFb hrewFb (Nat.zero_le _)
                  (by simp [State.atPc, hsPt, srcPc])
                  (by simp [State.atPc, htPt, tgtPc, hfb'Val])
                  hregsFb hhS hhT hcS hcT, hstack, by rfl⟩
  · -- 2. checkReductions
    rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
    have hregs' : env.BodyRegs b (pos + 1) s.frame.regs t.frame.regs := fun v hv hdef => by
      apply hregs v hv
      rcases hstepDef v hdef with hmem | h0
      · rw [hnoDests] at hmem; simp at hmem
      · exact h0
    exact TcoStepResult.of_lockstep_next
      (s' := (s.charge runtime cost).2.advance) (t' := (t.charge runtime cost).2.advance)
      (trS := (s.charge runtime cost).1) (trT := (t.charge runtime cost).1)
      (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm])
      (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm])
      ((charge_erase_eq runtime s.process.reds cost).trans (charge_erase_eq runtime t.process.reds cost).symm)
      ⟨.body b (pos + 1) origBlk relBlk rewBlk hb hrelB hrewB (Nat.succ_le_of_lt hpos)
        (by simpa [State.charge, State.advance, State.atPc] using hadvS)
        (by simpa [State.charge, State.advance, State.atPc] using hadvT)
        hregs' hhS hhT hcS hcT, hstack, sameProcess_charge runtime hproc cost cost⟩
  · -- 3. callDirect / callWorker
    rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
    have huIn : ∀ u ∈ args, u ∈ tcoInstrOperands oi := fun u hu => by rw [← instrOperands_eq]; exact hargsIn u hu
    have hreadEq := env.bodyRegs_read_operands hregs (fun u hu => huseBounds u (huIn u hu))
      (fun u hu => huseDefs u (huIn u hu))
    have hrelPt' : (s.frame.point.modAtom = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
        (env.extPcOk s.frame.point.modAtom sp ∧ tp = env.shiftPc s.frame.point.modAtom sp) := by
      rw [hsPt]; exact hrelPt
    cases reps with
    | none =>
      cases hread : (args.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
      | some vals =>
        exact env.tco_callLocal_step runtime
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hreadEq.trans hread]; rfl)
          (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
          hmod hModeMany hstack hproc hrelPt'
    | some params =>
      cases hread : (args.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
      | some vals =>
        by_cases hacc : CallRep.acceptsAll params vals
        · exact env.tco_callLocal_step runtime
            (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hreadEq.trans hread, hacc]; rfl)
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread, hacc])
            hmod hModeMany hstack hproc hrelPt'
        · exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread, hacc])
  · -- 4. callImport
    have huIn : ∀ u ∈ args, u ∈ tcoInstrOperands oi := fun u hu => by rw [← instrOperands_eq]; exact hargsIn u hu
    have hreadEq := env.bodyRegs_read_operands hregs (fun u hu => huseBounds u (huIn u hu))
      (fun u hu => huseDefs u (huIn u hu))
    rcases hblkCases with ⟨hblkS, hblkT⟩ | ⟨d, hdEq, hblkS, hblkT⟩
    · rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
      cases hread : (args.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
      | some vals =>
        exact env.tco_callExt_step runtime
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hreadEq.trans hread]; rfl)
          (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
          hmod hhS hhT hModeMany hstack hproc
    · rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
      cases hread : (args.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
      | some vals =>
        exact env.tco_callExt_step runtime
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hreadEq.trans hread]; rfl)
          (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hread])
          hmod hhS hhT (hModeKeep d hdEq) hstack hproc
  · -- 5. callClosure
    rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
    have hfnIn' : fn ∈ tcoInstrOperands oi := by rw [← instrOperands_eq]; exact hfnIn
    have haIn' : ∀ u ∈ args, u ∈ tcoInstrOperands oi := fun u hu => by rw [← instrOperands_eq]; exact haIn u hu
    have hfnEq : (CoreToFullSsa.operand env.entryS fn).read s.frame.regs =
        (CoreToFullSsa.operand env.entryT fn).read t.frame.regs :=
      hregs fn (huseBounds fn hfnIn') (huseDefs fn hfnIn')
    have hreadEq := env.bodyRegs_read_operands hregs (fun u hu => huseBounds u (haIn' u hu))
      (fun u hu => huseDefs u (haIn' u hu))
    cases hfv : (CoreToFullSsa.operand env.entryT fn).read t.frame.regs with
    | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv])
    | some funVal =>
      cases hread : (args.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv, hread])
      | some vals =>
        exact env.tco_callFun_step runtime
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hfnEq.trans hfv, hreadEq.trans hread]; rfl)
          (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv, hread])
          hmod hhS hhT (hModeKeep d hdEq) hstack hproc
  · -- 6. callApply
    rw [hblkS] at hstepAtS; rw [hblkT] at hstepAtT
    have hmvIn' : mv ∈ tcoInstrOperands oi := by rw [← instrOperands_eq]; exact hmvIn
    have hfvIn' : fv ∈ tcoInstrOperands oi := by rw [← instrOperands_eq]; exact hfvIn
    have haIn' : ∀ u ∈ args, u ∈ tcoInstrOperands oi := fun u hu => by rw [← instrOperands_eq]; exact haIn u hu
    have hmvEq : (CoreToFullSsa.operand env.entryS mv).read s.frame.regs =
        (CoreToFullSsa.operand env.entryT mv).read t.frame.regs :=
      hregs mv (huseBounds mv hmvIn') (huseDefs mv hmvIn')
    have hfvEq : (CoreToFullSsa.operand env.entryS fv).read s.frame.regs =
        (CoreToFullSsa.operand env.entryT fv).read t.frame.regs :=
      hregs fv (huseBounds fv hfvIn') (huseDefs fv hfvIn')
    have hreadEq := env.bodyRegs_read_operands hregs (fun u hu => huseBounds u (haIn' u hu))
      (fun u hu => huseDefs u (haIn' u hu))
    cases hmv : (CoreToFullSsa.operand env.entryT mv).read t.frame.regs with
    | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv])
    | some modVal =>
      cases hfv : (CoreToFullSsa.operand env.entryT fv).read t.frame.regs with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv])
      | some funVal =>
        cases hread : (args.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv, hread])
        | some vals =>
          exact env.tco_apply_step runtime
            (by unfold FullSsa.step; rw [hstepAtS]
                simp [exec, execTerm, hmvEq.trans hmv, hfvEq.trans hfv, hreadEq.trans hread]; rfl)
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv, hread])
            hmod hhS hhT (hModeKeep d hdEq) hstack hproc

end TcoEnv

end BeamcProofs.Opt.Extracted.TcoConcrete
