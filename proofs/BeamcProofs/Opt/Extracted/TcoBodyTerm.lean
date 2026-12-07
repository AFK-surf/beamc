/-
  Front A-26: Zero-Callback Concrete Bridge for `opt.tco.tco` on `CoreToFullSsa.program`

  Part 3f (`TcoBodyTerm.lean`):
  - `tco_body_term_step`: lockstep / stuttering handler for all terminators inside `fi`
    (dispatches self-tail calls to `tco_charge_step` / `tco_tail_step` and handles all
    non-self-tail terminators via `opt.ir.term_remap_blocks`).
  - `tco_step_site`: unified single-step handler for any `env.TcoRel s t`.
-/
import BeamcProofs.Opt.Extracted.TcoBodyInstr

namespace BeamcProofs.Opt.Extracted.TcoConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted (TailRewrite)
open ProgramSimulation (SameProcess)
open InstDceFull (readArguments writeArguments)

namespace TcoEnv

variable {p q : ssa.SsaProgram} {fi : Usize}
  {external : Exports} {source target : Program}
  {edit : TcoConcreteEdit p q fi} {hpwf : TcoProgramWf p fi external}
  {hsrc : CoreToFullSsa.program p external = some source}
  {htgt : CoreToFullSsa.program q external = some target}

private theorem term_remap_slice_at {map : Slice U32} {b nb : U32}
    (h : Slice.index_usize map (UScalar.cast .Usize b) = ok nb) :
    map.val[b.val]? = some nb := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i v hget
    have hv : v = nb := Result.ok_injective h
    subst hv
    have hcast : (UScalar.cast .Usize b).val = b.val := by scalar_tac
    simpa [hcast] using hget

private theorem list_mapM_len {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at h; cases h; rfl
  | cons x rest ih =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, ws, hws, heq⟩ := h; cases heq; simp [ih hws]

private theorem writeArguments_eq_writeMany (regs : RegFile) (ds : List Nat) (vals : List FullVal)
    (hlen : ds.length = vals.length) :
    regs.writeMany ds vals = some (writeArguments regs (ds.zip vals)) := by
  induction ds generalizing regs vals with
  | nil =>
    cases vals with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons d rest ih =>
    cases vals with
    | nil => simp at hlen
    | cons v ws =>
      simp only [RegFile.writeMany, writeArguments, List.zip_cons_cons, List.foldl_cons]
      exact ih (regs.write d v) ws (by simpa using hlen)

/-- Terminator step handler for `pos = origBlk.instrs.val.length` inside function `fi`. -/
theorem tco_body_term_step {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    {b : Nat} {origBlk relBlk rewBlk : ssa.SsaBlock}
    (hb : edit.original.blocks.val[b]? = some origBlk)
    (hrelB : edit.relocated.blocks.val[env.targetBlock b]? = some relBlk)
    (hrewB : edit.rewritten.blocks.val[env.targetBlock b]? = some rewBlk)
    (hsPt : s.frame.point = ⟨env.modAtom, env.srcPc b origBlk.instrs.val.length⟩)
    (htPt : t.frame.point = ⟨env.modAtom, env.tgtPc (env.targetBlock b) origBlk.instrs.val.length⟩)
    (hregs : env.BodyRegs b origBlk.instrs.val.length s.frame.regs t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (hstack : List.Forall₂ env.TcoContRel s.stack t.stack)
    (hproc : SameProcess s.process t.process) :
    TcoStepResult runtime env s t := by
  by_cases hself : ∃ args, origBlk.term = .TailCallDirect edit.original.id args
  · obtain ⟨args, htm⟩ := hself
    cases hch : edit.charges with
    | false =>
      exact env.tco_charge_step runtime hb hrelB hrewB htm hch hsPt htPt hregs hhS hhT hcS hcT hstack hproc
    | true =>
      have hrelB' : edit.relocated.blocks.val[if b = 0 then edit.original.blocks.val.length else b]? = some relBlk := hrelB
      obtain ⟨relB', hrelB'', _, hrelILen, _, hrelT⟩ := edit.blockRel b origBlk hb
      cases Option.some.inj (hrelB'.symm.trans hrelB'')
      obtain ⟨_, rewB', hrewB', htr⟩ := edit.blockRewrite (env.targetBlock b) relBlk hrelB
      cases Option.some.inj (hrewB.symm.trans hrewB')
      have hrelTm : relBlk.term = .TailCallDirect edit.original.id args := by
        rw [htm] at hrelT; simp [opt.ir.term_remap_blocks] at hrelT; exact hrelT.symm
      unfold TailRewrite at htr
      simp only [hrelTm, ↓reduceIte, hch, List.append_nil] at htr
      have hrewILen : rewBlk.instrs.val.length = origBlk.instrs.val.length := by
        rw [htr.2.2.2.2, hrelILen]
      exact env.tco_tail_step runtime hb hrelB hrewB htm hsPt (by rw [hrewILen]; exact htPt)
        hregs hhS hhT hcS hcT hstack hproc
  · have hnotSelf : ∀ args, origBlk.term ≠ .TailCallDirect edit.original.id args := fun args h => hself ⟨args, h⟩
    have hrelB' : edit.relocated.blocks.val[if b = 0 then edit.original.blocks.val.length else b]? = some relBlk := hrelB
    obtain ⟨relB', hrelB'', _, hrelILen, _, hrelT⟩ := edit.blockRel b origBlk hb
    cases Option.some.inj (hrelB'.symm.trans hrelB'')
    obtain ⟨_, rewB', hrewB', htr⟩ := edit.blockRewrite (env.targetBlock b) relBlk hrelB
    cases Option.some.inj (hrewB.symm.trans hrewB')
    have hrelNotSelf : ∀ args, relBlk.term ≠ .TailCallDirect edit.original.id args := by
      intro args hrelEq
      cases hbt : origBlk.term with
      | TailCallDirect callee _ =>
        rw [hbt] at hrelT; simp [opt.ir.term_remap_blocks] at hrelT
        rw [← hrelT] at hrelEq; cases hrelEq; exact hnotSelf args hbt
      | Jump _ _ =>
        rw [hbt] at hrelT; unfold opt.ir.term_remap_blocks at hrelT
        simp only [lift, bind_ok] at hrelT
        rw [bind_eq_ok] at hrelT; obtain ⟨_, _, h⟩ := hrelT
        have h := Result.ok_injective h; rw [← h] at hrelEq; cases hrelEq
      | Branch _ _ _ _ _ =>
        rw [hbt] at hrelT; unfold opt.ir.term_remap_blocks at hrelT
        simp only [lift, bind_ok] at hrelT
        rw [bind_eq_ok] at hrelT; obtain ⟨_, _, h⟩ := hrelT
        rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
        have h := Result.ok_injective h; rw [← h] at hrelEq; cases hrelEq
      | Switch _ _ _ _ _ =>
        rw [hbt] at hrelT; unfold opt.ir.term_remap_blocks at hrelT
        simp only [lift, bind_ok] at hrelT
        rw [bind_eq_ok] at hrelT; obtain ⟨_, _, h⟩ := hrelT
        rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
        have h := Result.ok_injective h; rw [← h] at hrelEq; cases hrelEq
      | _ =>
        rw [hbt] at hrelT; simp [opt.ir.term_remap_blocks] at hrelT
        rw [← hrelT] at hrelEq; cases hrelEq
    have hrewEqRel : rewBlk = relBlk := by
      unfold TailRewrite at htr
      split at htr
      · rename_i callee args hrelTm
        by_cases heq : callee = edit.original.id
        · exact absurd (heq ▸ hrelTm) (hrelNotSelf args)
        · simp only [heq, ↓reduceIte] at htr; exact htr.2
      · exact htr.2
    have hrewILen : rewBlk.instrs.val.length = origBlk.instrs.val.length := by rw [hrewEqRel]; exact hrelILen
    obtain ⟨tmS, hoffS, htmS, harrS, hgeS⟩ :=
      function_block_term_at env.info.funcS env.origEntry_head hb
    obtain ⟨tmT, hoffT, htmT, harrT, hgeT⟩ :=
      function_block_term_at env.info.funcT env.rewEntry_head hrewB
    have hplacedS := env.info.placedS _ hoffS
    have hplacedT := env.info.placedT _ hoffT
    rw [harrS] at hplacedS; rw [harrT] at hplacedT
    have hpcEqS : env.base + (CoreToFullSsa.blockPc edit.original env.base b - env.base + origBlk.instrs.val.length) =
        env.srcPc b origBlk.instrs.val.length := by unfold srcPc base; omega
    have hpcEqT : env.base + (CoreToFullSsa.blockPc edit.rewritten env.base (env.targetBlock b) - env.base +
        rewBlk.instrs.val.length) = env.tgtPc (env.targetBlock b) origBlk.instrs.val.length := by
      unfold tgtPc base; rw [hrewILen]; omega
    rw [hpcEqS] at hplacedS; rw [hpcEqT] at hplacedT
    have hstepAtS : (source.blocks s.currentModule)[s.frame.point.pc]? = some (.control tmS) := by
      simp only [State.currentModule, hsPt, hplacedS]
    have hstepAtT : (target.blocks t.currentModule)[t.frame.point.pc]? = some (.control tmT) := by
      simp only [State.currentModule, htPt, hplacedT]
    have hmod : s.frame.point.modAtom = t.frame.point.modAtom := by rw [hsPt, htPt]
    have huseBounds : ∀ u ∈ tcoTermOperands origBlk.term, u.val < edit.original.val_types.val.length :=
      (hpwf.usesInBounds edit.original edit.sourceFn origBlk (List.mem_of_getElem? hb)).2
    have huseDefs : ∀ u ∈ tcoTermOperands origBlk.term, env.defUse.defined b origBlk.instrs.val.length u := fun u hu =>
      env.defUse.term_uses_def b origBlk u hb hu
    have hEdgeStep : ∀ (dst dst' : ssa.BlockId) (args : List ssa.ValId) (eS eT : Edge),
        TcoTermJump origBlk.term dst args →
        edit.map.deref.val[dst.val]? = some dst' →
        (∀ u ∈ args, u ∈ tcoTermOperands origBlk.term) →
        CoreToFullSsa.edge edit.original env.base env.entryS dst args = some eS →
        CoreToFullSsa.edge edit.rewritten env.base env.entryT dst' args = some eT →
        FullSsa.step runtime source s = execEdge runtime s eS →
        FullSsa.step runtime target t = execEdge runtime t eT →
        TcoStepResult runtime env s t := by
      intro dst dst' args eS eT hjump hmapDst hargsIn heS heT hS hT
      unfold CoreToFullSsa.edge at heS heT
      cases hdb : edit.original.blocks.val[dst.val]? with
      | none => simp [hdb] at heS
      | some origDst =>
        have hdstLt : dst.val < edit.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hdb).1
        obtain ⟨u, huAt, huVal⟩ := edit.mapAt dst.val hdstLt
        have hdst'Eq : dst' = u := by
          simp [alloc.vec.Vec.deref] at hmapDst
          exact Option.some.inj (hmapDst.symm.trans huAt)
        have hdst'Val : dst'.val = env.targetBlock dst.val := by rw [hdst'Eq]; exact huVal
        obtain ⟨relDst, hrelDst, hrelDstPar, _, _, _⟩ := edit.blockRel dst.val origDst hdb
        obtain ⟨_, rewDst, hrewDst, htrDst⟩ := edit.blockRewrite (env.targetBlock dst.val) relDst hrelDst
        have hrewDstPar : rewDst.params = origDst.params := by
          have h1 : rewDst.params = relDst.params := by
            unfold TailRewrite at htrDst
            split at htrDst
            · split at htrDst
              · exact htrDst.2.2.1
              · rw [htrDst.2]
            · rw [htrDst.2]
          exact h1.trans hrelDstPar
        have hrewDstAt : edit.rewritten.blocks.val[dst'.val]? = some rewDst := by rw [hdst'Val]; exact hrewDst
        simp only [hdb, hrewDstAt, hrewDstPar, Option.bind_eq_bind, Option.bind_some] at heS heT
        split at heS
        · rename_i hlen
          simp only [hlen, ↓reduceIte] at heS heT
          cases heS; cases heT
          have hreadEq := env.bodyRegs_read_operands hregs (fun x hx => huseBounds x (hargsIn x hx))
            (fun x hx => huseDefs x (hargsIn x hx))
          cases hreadT : (args.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
          | none =>
            have hnone := readArguments_none_of_mapM_none
              (origDst.params.val.map (CoreToFullSsa.slot env.entryT))
              (args.map (CoreToFullSsa.operand env.entryT))
              t.frame.regs (by simp [hlen]) hreadT
            unfold readArguments at hnone
            exact TcoStepResult.of_stuck (by rw [hT]; simp only [execEdge, zip_map_pair]; rw [hnone])
          | some vals =>
            have hreadS : (args.map (CoreToFullSsa.operand env.entryS)).mapM (Operand.read s.frame.regs) = some vals :=
              hreadEq.trans hreadT
            have hvalsLen : vals.length = origDst.params.val.length := by
              have := list_mapM_len hreadT; simp at this; omega
            have hraS := readArguments_zip_eq
              (origDst.params.val.map (CoreToFullSsa.slot env.entryS))
              (args.map (CoreToFullSsa.operand env.entryS))
              s.frame.regs vals (by simp [hlen]) hreadS
            have hraT := readArguments_zip_eq
              (origDst.params.val.map (CoreToFullSsa.slot env.entryT))
              (args.map (CoreToFullSsa.operand env.entryT))
              t.frame.regs vals (by simp [hlen]) hreadT
            unfold readArguments at hraS hraT
            have hS' : FullSsa.step runtime source s =
                jump runtime (s.withRegs (writeArguments s.frame.regs
                  ((origDst.params.val.map (CoreToFullSsa.slot env.entryS)).zip vals)))
                  (CoreToFullSsa.blockPc edit.original env.base dst.val) := by
              rw [hS]; simp only [execEdge, zip_map_pair]; rw [hraS]; rfl
            have hT' : FullSsa.step runtime target t =
                jump runtime (t.withRegs (writeArguments t.frame.regs
                  ((origDst.params.val.map (CoreToFullSsa.slot env.entryT)).zip vals)))
                  (CoreToFullSsa.blockPc edit.rewritten env.base dst'.val) := by
              rw [hT]; simp only [execEdge, zip_map_pair]; rw [hraT]; rfl
            rw [jump_eq_charge] at hS' hT'
            have hregsNext : env.BodyRegs dst.val 0
                (writeArguments s.frame.regs ((origDst.params.val.map (CoreToFullSsa.slot env.entryS)).zip vals))
                (writeArguments t.frame.regs ((origDst.params.val.map (CoreToFullSsa.slot env.entryT)).zip vals)) :=
              env.bodyRegs_writeMany hregs
                (fun v hv => env.defUse.step_jump b origBlk dst origDst args v hb hjump hdb hv)
                (writeArguments_eq_writeMany s.frame.regs _ vals (by simp [hvalsLen]))
                (writeArguments_eq_writeMany t.frame.regs _ vals (by simp [hvalsLen]))
            exact TcoStepResult.of_lockstep_next hS' hT'
              ((charge_erase_eq runtime s.process.reds _).trans (charge_erase_eq runtime t.process.reds _).symm)
              ⟨.body dst.val 0 origDst relDst rewDst hdb hrelDst hrewDst (Nat.zero_le _)
                (by simp [State.atPc, State.withRegs, hsPt, srcPc])
                (by simp [State.atPc, State.withRegs, htPt, tgtPc, hdst'Val])
                hregsNext hhS hhT hcS hcT, hstack, sameProcess_charge runtime hproc _ _⟩
        · cases heS
    rw [hrewEqRel] at htmT
    cases hbt : origBlk.term with
    | Return values =>
      rw [hbt] at hrelT htmS
      simp only [opt.ir.term_remap_blocks, Result.ok.injEq] at hrelT
      rw [← hrelT] at htmT
      simp only [CoreToFullSsa.term, Option.some.injEq] at htmS htmT
      subst htmS; subst htmT
      have hreadEq := env.bodyRegs_read_operands (us := values.val) hregs
        (fun x hx => huseBounds x (by simp [hbt, tcoTermOperands, hx]))
        (fun x hx => huseDefs x (by simp [hbt, tcoTermOperands, hx]))
      cases hreadT : (values.val.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT])
      | some vals =>
        have hpNil : ∀ {α : Type} (x : TracedStep α), x.prepend [] = x := fun x => by cases x <;> rfl
        exact env.tco_returnValues_step runtime (preS := []) (preT := []) (vals := vals)
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hreadEq.trans hreadT, hpNil])
          (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT, hpNil])
          rfl hstack hproc
    | Jump dst args =>
      rw [hbt] at hrelT htmS
      unfold opt.ir.term_remap_blocks at hrelT
      simp only [lift, bind_ok] at hrelT
      rw [bind_eq_ok] at hrelT; obtain ⟨dst', hdst', hrelEq⟩ := hrelT
      have hrelEq := Result.ok_injective hrelEq; rw [← hrelEq] at htmT
      simp only [CoreToFullSsa.term, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at htmS htmT
      obtain ⟨eS, heS, htmSE⟩ := htmS; cases htmSE
      obtain ⟨eT, heT, htmTE⟩ := htmT; cases htmTE
      exact hEdgeStep dst dst' args.val eS eT (by simp [hbt, TcoTermJump]) (term_remap_slice_at hdst')
        (fun x hx => by simp [hbt, tcoTermOperands, hx]) heS heT
        (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, read_const_bool_true])
        (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, read_const_bool_true])
    | Branch cond yes ys no ns =>
      rw [hbt] at hrelT htmS
      unfold opt.ir.term_remap_blocks at hrelT
      simp only [lift, bind_ok] at hrelT
      rw [bind_eq_ok] at hrelT; obtain ⟨yes', hyes', hrelT⟩ := hrelT
      rw [bind_eq_ok] at hrelT; obtain ⟨no', hno', hrelEq⟩ := hrelT
      have hrelEq := Result.ok_injective hrelEq; rw [← hrelEq] at htmT
      simp only [CoreToFullSsa.term, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at htmS htmT
      obtain ⟨yS, hyS, nS, hnS, htmSE⟩ := htmS; cases htmSE
      obtain ⟨yT, hyT, nT, hnT, htmTE⟩ := htmT; cases htmTE
      have hcEq : (CoreToFullSsa.operand env.entryS cond).read s.frame.regs =
          (CoreToFullSsa.operand env.entryT cond).read t.frame.regs :=
        hregs cond (huseBounds cond (by simp [hbt, tcoTermOperands])) (huseDefs cond (by simp [hbt, tcoTermOperands]))
      cases hc : (CoreToFullSsa.operand env.entryT cond).read t.frame.regs with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hc])
      | some val =>
        cases val with
        | bool bval =>
          cases bval with
          | true =>
            exact hEdgeStep yes yes' ys.val yS yT (by simp [hbt, TcoTermJump]) (term_remap_slice_at hyes')
              (fun x hx => by simp [hbt, tcoTermOperands, hx]) hyS hyT
              (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hcEq.trans hc])
              (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hc])
          | false =>
            exact hEdgeStep no no' ns.val nS nT (by simp [hbt, TcoTermJump]) (term_remap_slice_at hno')
              (fun x hx => by simp [hbt, tcoTermOperands, hx]) hnS hnT
              (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hcEq.trans hc])
              (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hc])
        | _ => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hc])
    | TailCallDirect callee args =>
      rw [hbt] at hrelT htmS
      simp only [opt.ir.term_remap_blocks, Result.ok.injEq] at hrelT
      rw [← hrelT] at htmT
      have hRelCallee : ∀ id cS pcS, (CoreToFullSsa.programLink p).callee id = some (cS, pcS) →
          ∃ cT pcT, (CoreToFullSsa.programLink q).callee id = some (cT, pcT) ∧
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
      simp only [CoreToFullSsa.term] at htmS htmT
      cases hcal : (CoreToFullSsa.programLink p).callee callee with
      | none => simp [hcal] at htmS
      | some cp =>
        obtain ⟨fC, pcC⟩ := cp
        obtain ⟨fCT, pcCT, hcalT, _, _, _, _, _, _⟩ := hRelCallee callee fC pcC hcal
        rw [hcal] at htmS; rw [hcalT, edit.metaMod] at htmT
        have hreadEq := env.bodyRegs_read_operands (us := args.val) hregs
          (fun x hx => huseBounds x (by simp [hbt, tcoTermOperands, hx]))
          (fun x hx => huseDefs x (by simp [hbt, tcoTermOperands, hx]))
        rcases CoreToFullSsa.directCall_relocate_entry_info
            (Rel := fun m sp tp _ => (m = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
              (env.extPcOk m sp ∧ tp = env.shiftPc m sp))
            htmS htmT hRelCallee env.info.exportIdEq with
          ⟨sp, tp, reps, rfl, rfl, hrelPt⟩ | ⟨m, n, rfl, rfl⟩
        · have hrelPt' : (s.frame.point.modAtom = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
              (env.extPcOk s.frame.point.modAtom sp ∧ tp = env.shiftPc s.frame.point.modAtom sp) := by
            rw [hsPt]; exact hrelPt
          cases reps with
          | none =>
            cases hreadT : (args.val.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
            | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT])
            | some vals =>
              exact env.tco_callLocal_step runtime
                (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hreadEq.trans hreadT]; rfl)
                (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT])
                hmod .tail hstack hproc hrelPt'
          | some params =>
            cases hreadT : (args.val.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
            | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT])
            | some vals =>
              by_cases hacc : CallRep.acceptsAll params vals
              · exact env.tco_callLocal_step runtime
                  (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hreadEq.trans hreadT, hacc]; rfl)
                  (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT, hacc])
                  hmod .tail hstack hproc hrelPt'
              · exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT, hacc])
        · cases hreadT : (args.val.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
          | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT])
          | some vals =>
            exact env.tco_callExt_step runtime
              (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hreadEq.trans hreadT]; rfl)
              (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT])
              hmod hhS hhT .tail hstack hproc
    | TailCallBif m n args =>
      rw [hbt] at hrelT htmS
      simp only [opt.ir.term_remap_blocks, Result.ok.injEq] at hrelT
      rw [← hrelT] at htmT
      simp only [CoreToFullSsa.term, Option.some.injEq] at htmS htmT
      subst htmS; subst htmT
      have hreadEq := env.bodyRegs_read_operands (us := args.val) hregs
        (fun x hx => huseBounds x (by simp [hbt, tcoTermOperands, hx]))
        (fun x hx => huseDefs x (by simp [hbt, tcoTermOperands, hx]))
      cases hreadT : (args.val.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT])
      | some vals =>
        exact env.tco_callExt_step runtime
          (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hreadEq.trans hreadT]; rfl)
          (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hreadT])
          hmod hhS hhT .tail hstack hproc
    | TailCallFun id args =>
      rw [hbt] at hrelT htmS
      simp only [opt.ir.term_remap_blocks, Result.ok.injEq] at hrelT
      rw [← hrelT] at htmT
      simp only [CoreToFullSsa.term, Option.some.injEq] at htmS htmT
      subst htmS; subst htmT
      have hfnEq : (CoreToFullSsa.operand env.entryS id).read s.frame.regs =
          (CoreToFullSsa.operand env.entryT id).read t.frame.regs :=
        hregs id (huseBounds id (by simp [hbt, tcoTermOperands])) (huseDefs id (by simp [hbt, tcoTermOperands]))
      have hreadEq := env.bodyRegs_read_operands (us := args.val) hregs
        (fun x hx => huseBounds x (by simp [hbt, tcoTermOperands, hx]))
        (fun x hx => huseDefs x (by simp [hbt, tcoTermOperands, hx]))
      cases hfv : (CoreToFullSsa.operand env.entryT id).read t.frame.regs with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv])
      | some funVal =>
        cases hreadT : (args.val.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv, hreadT])
        | some vals =>
          exact env.tco_callFun_step runtime
            (by unfold FullSsa.step; rw [hstepAtS]; simp [exec, execTerm, hfnEq.trans hfv, hreadEq.trans hreadT]; rfl)
            (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hfv, hreadT])
            hmod hhS hhT .tail hstack hproc
    | TailCallApply modId funId args =>
      rw [hbt] at hrelT htmS
      simp only [opt.ir.term_remap_blocks, Result.ok.injEq] at hrelT
      rw [← hrelT] at htmT
      simp only [CoreToFullSsa.term, Option.some.injEq] at htmS htmT
      subst htmS; subst htmT
      have hmvEq : (CoreToFullSsa.operand env.entryS modId).read s.frame.regs =
          (CoreToFullSsa.operand env.entryT modId).read t.frame.regs :=
        hregs modId (huseBounds modId (by simp [hbt, tcoTermOperands])) (huseDefs modId (by simp [hbt, tcoTermOperands]))
      have hfvEq : (CoreToFullSsa.operand env.entryS funId).read s.frame.regs =
          (CoreToFullSsa.operand env.entryT funId).read t.frame.regs :=
        hregs funId (huseBounds funId (by simp [hbt, tcoTermOperands])) (huseDefs funId (by simp [hbt, tcoTermOperands]))
      have hreadEq := env.bodyRegs_read_operands (us := args.val) hregs
        (fun x hx => huseBounds x (by simp [hbt, tcoTermOperands, hx]))
        (fun x hx => huseDefs x (by simp [hbt, tcoTermOperands, hx]))
      cases hmv : (CoreToFullSsa.operand env.entryT modId).read t.frame.regs with
      | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv])
      | some modVal =>
        cases hfv : (CoreToFullSsa.operand env.entryT funId).read t.frame.regs with
        | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv])
        | some funVal =>
          cases hreadT : (args.val.map (CoreToFullSsa.operand env.entryT)).mapM (Operand.read t.frame.regs) with
          | none => exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv, hreadT])
          | some vals =>
            exact env.tco_apply_step runtime
              (by unfold FullSsa.step; rw [hstepAtS]
                  simp [exec, execTerm, hmvEq.trans hmv, hfvEq.trans hfv, hreadEq.trans hreadT]; rfl)
              (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, hmv, hfv, hreadT])
              hmod hhS hhT .tail hstack hproc
    | Unreachable =>
      rw [hbt] at hrelT
      simp only [opt.ir.term_remap_blocks, Result.ok.injEq] at hrelT
      rw [← hrelT] at htmT
      simp only [CoreToFullSsa.term, Option.some.injEq] at htmT
      subst htmT
      exact TcoStepResult.of_stuck (by unfold FullSsa.step; rw [hstepAtT]; simp [exec, execTerm, Operand.read])
    | _ => rw [hbt] at htmS; simp [CoreToFullSsa.term] at htmS

/-! ### Unified single-step dispatcher `tco_step_site` -/

/-- Unified single-step simulation + stuttering-progress theorem for any `env.TcoRel s t`. -/
theorem tco_step_site {World : Type} (runtime : Runtime World)
    (env : TcoEnv edit hpwf hsrc htgt) {s t : State World}
    (hrel : env.TcoRel s t) :
    TcoStepResult runtime env s t := by
  rcases hrel with ⟨hfr, hstack, hproc⟩
  cases hfr with
  | trampoline hsPt htPt htramp hhS hhT hcS hcT =>
    exact env.tco_trampoline_step runtime hsPt htPt htramp hhS hhT hcS hcT hstack hproc
  | body b pos origBlk relBlk rewBlk hb hrelB hrewB hposLe hsPt htPt hregs hhS hhT hcS hcT =>
    by_cases hlt : pos < origBlk.instrs.val.length
    · exact env.tco_body_instr_step runtime hb hrelB hrewB hlt hsPt htPt hregs hhS hhT hcS hcT hstack hproc
    · have hposEq : pos = origBlk.instrs.val.length := by omega
      subst hposEq
      exact env.tco_body_term_step runtime hb hrelB hrewB hsPt htPt hregs hhS hhT hcS hcT hstack hproc
  | bodyAfterCharge b origBlk relBlk rewBlk args hb hrelB hrewB htm hch hsPt htPt hregs hhS hhT hcS hcT =>
    have hrelB' : edit.relocated.blocks.val[if b = 0 then edit.original.blocks.val.length else b]? = some relBlk := hrelB
    obtain ⟨relB', hrelB'', _, hrelILen, _, hrelT⟩ := edit.blockRel b origBlk hb
    cases Option.some.inj (hrelB'.symm.trans hrelB'')
    obtain ⟨_, rewB', hrewB', htr⟩ := edit.blockRewrite (env.targetBlock b) relBlk hrelB
    cases Option.some.inj (hrewB.symm.trans hrewB')
    have hrelTm : relBlk.term = .TailCallDirect edit.original.id args := by
      rw [htm] at hrelT; simp [opt.ir.term_remap_blocks] at hrelT; exact hrelT.symm
    unfold TailRewrite at htr
    simp only [hrelTm, ↓reduceIte, hch] at htr
    have hrewILen : rewBlk.instrs.val.length = origBlk.instrs.val.length + 1 := by
      simp only [htr.2.2.2.2, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton, hrelILen]
    exact env.tco_tail_step runtime hb hrelB hrewB htm hsPt (by rw [hrewILen]; exact htPt)
      hregs hhS hhT hcS hcT hstack hproc
  | ext hmod hok hpc hregs hhS hhT hcS hcT =>
    exact env.tco_ext_step runtime hmod hok hpc hregs hhS hhT hcS hcT hstack hproc

end TcoEnv

end BeamcProofs.Opt.Extracted.TcoConcrete
