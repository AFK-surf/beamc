import BeamcProofs.Opt.Extracted.CoreToFullSsaBodyRemap
import BeamcProofs.Opt.Extracted.RemoveUnreachableTerm

namespace BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete.RuEnv

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted (Reaches)
open BeamcProofs.Ssa (termTargets)
open BeamcProofs.Opt.Extracted.RemoveUnreachable (Layout)
open BeamcProofs.Opt.Extracted.TcoConcrete.TcoEnv
  (function_block_instr_at function_block_term_at blockPc_strict_mono)

variable {p q : ssa.SsaProgram} {fi : Usize}
  {f f' : ssa.SsaFunction} {external : Exports} {source target : Program}
  {layout : Layout f f'} {hwf : RuProgramWf p fi external}
  {hfi : p.functions.val[fi.val]? = some f}
  {hq : q = { p with functions := p.functions.set fi f' }}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

private theorem placed_offset {base pc : Nat} (position : Nat) (lower : base ≤ pc) :
    base + (pc - base + position) = pc + position := by omega

private theorem before_position (g : ssa.SsaFunction) (base : Nat)
    {i j pos : Nat} {b : ssa.SsaBlock}
    (row : g.blocks.val[i]? = some b) (target : j < g.blocks.val.length)
    (position : pos ≤ b.instrs.val.length) :
    CoreToFullSsa.blockPc g base j ≤ CoreToFullSsa.blockPc g base i + pos ↔ j ≤ i := by
  constructor
  · intro earlier
    exact (LiftLayout.edge_before_terminator_iff g base row target).mp (by omega)
  · intro earlier
    rcases Nat.lt_or_eq_of_le earlier with before | rfl
    · have pc := blockPc_strict_mono g base before (Nat.le_of_lt (List.getElem?_eq_some_iff.mp row).1)
      omega
    · omega

private theorem body_jump (env : RuEnv layout hwf hfi hq hsrc htgt)
    {s t : Frame} {b pos : Nat} {dense : U32} {orig out : ssa.SsaBlock}
    (origin : f.blocks.val[b]? = some orig) (placed : f'.blocks.val[dense.val]? = some out)
    (reachable : Reaches layout.graph b) (atMap : layout.ids.val[b]? = some dense)
    (posS : pos ≤ orig.instrs.val.length) (posT : pos ≤ out.instrs.val.length)
    (sp : s.point = ⟨env.modAtom, env.srcPc b pos⟩)
    (tp : t.point = ⟨env.modAtom, env.tgtPc dense.val pos⟩)
    (hhS : s.handlers = []) (hhT : t.handlers = [])
    (hcS : s.caught = none) (hcT : t.caught = none)
    {old new : U32} {dst : ssa.SsaBlock}
    (atDst : f.blocks.val[old.val]? = some dst)
    (mapped : layout.ids.val[old.val]? = some new)
    (edge : FullPassSound.Gvn.blockSideExit orig old ∨ old ∈ termTargets orig.term) :
    (∃ outDst, f'.blocks.val[new.val]? = some outDst ∧ outDst.params = dst.params) ∧
    env.RuJumpRel s t (CoreToFullSsa.blockPc f env.base old.val)
      (CoreToFullSsa.blockPc f' env.base new.val) := by
  have rawBound := (List.getElem?_eq_some_iff.mp atDst).1
  have sizeBound := hwf.blocksBound f hfi
  have bound : old < UScalar.cast .U32 f.blocks.len := by scalar_tac
  have reachDst := layout.edge_reachable origin reachable bound edge
  obtain ⟨new', outDst, newIndex, newAt, outAt, _, params, _, _⟩ := layout.retained atDst reachDst
  have newEq := Option.some.inj (newAt.symm.trans mapped)
  rw [newEq] at newIndex outAt
  obtain ⟨current, _, currentIndex, currentAt, _, _, _, _, _⟩ := layout.retained origin reachable
  have currentDense := Option.some.inj (currentAt.symm.trans atMap)
  rw [currentDense] at currentIndex
  refine ⟨⟨outDst, outAt, params⟩, ⟨?_, ?_⟩⟩
  · rw [sp, tp]
    change CoreToFullSsa.blockPc f' env.base new.val ≤
        CoreToFullSsa.blockPc f' env.base dense.val + pos ↔
      CoreToFullSsa.blockPc f env.base old.val ≤ CoreToFullSsa.blockPc f env.base b + pos
    rw [before_position f env.base origin rawBound posS,
      before_position f' env.base placed (List.getElem?_eq_some_iff.mp outAt).1 posT]
    exact RemoveUnreachable.retained_order _ _ currentIndex newIndex
  · intro regs
    exact .body old.val dst new outDst 0 reachDst atDst mapped outAt (Nat.zero_le _)
      (by simp [sp, srcPc]) (by simp [tp, tgtPc]) rfl hhS hhT hcS hcT

private theorem raw_term_mapping {old new : ssa.SsaTerm} {ids : Slice U32}
    {g : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {tm : Term}
    (rename : ssa.verify.remap_term old ids = ok new)
    (lowered : CoreToFullSsa.term g base entry (fun _ => none) old link = some tm) :
    MappedTerm (fun left right => ids.val[left.val]? = some right ∧ left ∈ termTargets old) old new := by
  cases old with
  | Jump dst args =>
    obtain ⟨dst', mapped, rfl⟩ := LiftEdges.remap_jump rename
    exact .jump _ ⟨mapped, by simp [termTargets]⟩
  | Branch test yes ys no ns =>
    obtain ⟨yes', no', my, mn, rfl⟩ := LiftEdges.remap_branch rename
    exact .branch _ _ _ ⟨my, by simp [termTargets]⟩ ⟨mn, by simp [termTargets]⟩
  | Return vals =>
    cases Result.ok_injective rename; exact .ret vals
  | TailCallDirect fn args =>
    cases Result.ok_injective rename; exact .localTail fn args
  | TailCallBif m n args =>
    cases Result.ok_injective rename; exact .importTail m n args
  | TailCallFun fn args =>
    cases Result.ok_injective rename; exact .closureTail fn args
  | TailCallApply mod fn args =>
    cases Result.ok_injective rename; exact .applyTail mod fn args
  | Unreachable =>
    cases Result.ok_injective rename; exact .unreachable
  | _ => simp [CoreToFullSsa.term] at lowered

private theorem failure_is_edge {ins : ssa.SsaInstr} {label : ssa.BlockId}
    (fail : CoreToFullSsa.instrFailBlock ins = some label) :
    BeamcProofs.Ssa.edgeOf ins = some label := by
  cases ins <;> first | exact fail | cases fail

theorem ru_body_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t : State World}
    {b pos : Nat} {dense : U32} {orig out : ssa.SsaBlock}
    (reachable : Reaches layout.graph b) (origin : f.blocks.val[b]? = some orig)
    (mapping : layout.ids.val[b]? = some dense) (placed : f'.blocks.val[dense.val]? = some out)
    (position : pos ≤ orig.instrs.val.length)
    (sp : s.frame.point = ⟨env.modAtom, env.srcPc b pos⟩)
    (tp : t.frame.point = ⟨env.modAtom, env.tgtPc dense.val pos⟩)
    (regs : s.frame.regs = t.frame.regs)
    (hhS : s.frame.handlers = []) (hhT : t.frame.handlers = [])
    (hcS : s.frame.caught = none) (hcT : t.frame.caught = none)
    (stack : List.Forall₂ env.RuContRel s.stack t.stack)
    (process : s.process = t.process) :
    RuStepResult runtime env s t := by
  obtain ⟨dense', out', _, mapping', placed', _, _, runInstrs, runTerm⟩ :=
    layout.retained origin reachable
  have sameIndex := Option.some.inj (mapping'.symm.trans mapping)
  rw [sameIndex] at placed'
  have sameOutput := Option.some.inj (placed'.symm.trans placed)
  subst out'
  obtain ⟨width, rows⟩ := RemoveUnreachable.remapped_instruction_rows runInstrs
  have hEntry : env.outEntry.params.val = env.entry := congrArg alloc.vec.Vec.val env.entryParamsEq
  have modEq : f'.mod_atom = f.mod_atom := by rw [layout.shape]
  have typesEq : f'.val_types = f.val_types := by rw [layout.shape]
  have hmod : s.frame.point.modAtom = t.frame.point.modAtom := by rw [sp, tp]
  have land : ∀ {old new dst}, f.blocks.val[old.val]? = some dst →
      layout.ids.val[old.val]? = some new →
      (FullPassSound.Gvn.blockSideExit orig old ∨ old ∈ termTargets orig.term) →
      (∃ outDst, f'.blocks.val[new.val]? = some outDst ∧ outDst.params = dst.params) ∧
      env.RuJumpRel s.frame t.frame (CoreToFullSsa.blockPc f env.base old.val)
        (CoreToFullSsa.blockPc f' env.base new.val) :=
    body_jump env origin placed reachable mapping position (by omega) sp tp hhS hhT hcS hcT
  by_cases inside : pos < orig.instrs.val.length
  · let ins := orig.instrs.val[pos]
    have atIns : orig.instrs.val[pos]? = some ins := List.getElem?_eq_getElem inside
    obtain ⟨ins', atIns', remapped⟩ := rows pos ins atIns
    obtain ⟨bcS, os, projectionS, valueS, lowerS⟩ :=
      function_block_instr_at env.info.funcS env.origEntry_head origin atIns
    obtain ⟨bcT, ot, projectionT, valueT, lowerT⟩ :=
      function_block_instr_at env.info.funcT env.outEntry_head placed atIns'
    rw [hEntry] at projectionT
    have codeS : CoreToFullSsa.codeAt source s = some bcS := by
      have placedAt := env.info.placedS _ os
      rw [placed_offset pos lowerS, valueS] at placedAt
      simpa only [CoreToFullSsa.codeAt, State.currentModule, sp, srcPc] using placedAt
    have codeT : CoreToFullSsa.codeAt target t = some bcT := by
      have placedAt := env.info.placedT _ ot
      rw [placed_offset pos lowerT, valueT] at placedAt
      simpa only [CoreToFullSsa.codeAt, State.currentModule, tp, tgtPc] using placedAt
    have advance : env.RuFrameRel s.advance.frame t.advance.frame :=
      .body b orig dense out (pos + 1) reachable origin mapping placed (by omega)
        (by simp [State.advance, State.atPc, sp, srcPc, Nat.add_assoc])
        (by simp [State.advance, State.atPc, tp, tgtPc, Nat.add_assoc]) regs hhS hhT hcS hcT
    obtain ⟨defs, uses⟩ := hwf.instrBounds f orig ins hfi
      (List.mem_of_getElem? origin) (List.mem_of_getElem? atIns)
    rcases CoreToFullSsa.instr_remap_body_info
        (Rel := fun m sp tp _ => (m = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
          (env.extPcOk m sp ∧ tp = env.shiftPc m sp))
        remapped projectionS projectionT modEq (fun _ _ => by rw [typesEq]) defs uses
        env.info.literalEq (env.relCallee env.modAtom) env.info.exportIdEq
        (fun m idx feS hf => by
          obtain ⟨feT, hft, hsig, _⟩ := env.info.funsRelS m idx feS (env.info.funsTables.1.symm ▸ hf)
          exact ⟨feT, env.info.funsTables.2 ▸ hft, hsig⟩) with
      ⟨pbS, pbT, hs, ht, op, dstS, dstT, args, fail⟩ |
      ⟨cost, hs, ht, _⟩ |
      ⟨pcS, pcT, reps, args, _, hs, ht, callee⟩ |
      ⟨m, n, args, _, branches⟩ |
      ⟨fv, args, d, _, _, _, hs, ht⟩ |
      ⟨mv, fv, args, d, _, _, _, _, hs, ht⟩
    · have argsEq : pbS.args = pbT.args := by
        rcases args with ⟨eq, _⟩ | ⟨_, _, eqS, eqT⟩
        · exact eq
        · rw [eqS, eqT]
      refine env.ru_prim_step runtime (codeS.trans (congrArg some hs))
        (codeT.trans (congrArg some ht)) op argsEq (dstS.trans dstT.symm) ?_
        advance hmod regs hhS hhT stack process
      cases hfs : pbS.failBlock <;> cases hft : pbT.failBlock
      · trivial
      · simp [hfs, hft] at fail
      · simp [hfs, hft] at fail
      · simp only [hfs, hft] at fail
        obtain ⟨old, new, isFailure, atMap, read, rfl, rfl⟩ := fail
        cases atDst : f.blocks.val[old.val]? with
        | none => simp [atDst] at read
        | some dst =>
          exact (land atDst (by simpa using atMap)
            (.inl ⟨ins, List.mem_of_getElem? atIns, failure_is_edge isFailure⟩)).2
    · exact env.ru_reductions_step runtime (codeS.trans (congrArg some hs))
        (codeT.trans (congrArg some ht)) advance stack process
    · exact env.ru_call_step runtime (codeS.trans (congrArg some hs))
        (codeT.trans (congrArg some ht)) (.localCall pcS pcT reps _ _ (by simpa [sp] using callee))
        (fun _ _ _ => advance) hmod regs hhS hhT stack process
    · rcases branches with ⟨hs, ht⟩ | ⟨_, _, hs, ht⟩
      all_goals
        exact env.ru_call_step runtime (codeS.trans (congrArg some hs))
          (codeT.trans (congrArg some ht)) (.importCall m n _ _)
          (fun _ _ _ => advance) hmod regs hhS hhT stack process
    · exact env.ru_call_step runtime (codeS.trans (congrArg some hs))
        (codeT.trans (congrArg some ht)) (.closureCall _ _ _)
        (fun _ _ _ => advance) hmod regs hhS hhT stack process
    · exact env.ru_call_step runtime (codeS.trans (congrArg some hs))
        (codeT.trans (congrArg some ht)) (.applyCall _ _ _ _)
        (fun _ _ _ => advance) hmod regs hhS hhT stack process
  · have atEnd : pos = orig.instrs.val.length := by omega
    obtain ⟨tmS, os, translateS, valueS, lowerS⟩ :=
      function_block_term_at env.info.funcS env.origEntry_head origin
    obtain ⟨tmT, ot, translateT, valueT, lowerT⟩ :=
      function_block_term_at env.info.funcT env.outEntry_head placed
    rw [hEntry] at translateT
    have codeS : CoreToFullSsa.codeAt source s = some (.control tmS) := by
      have placedAt := env.info.placedS _ os
      rw [placed_offset orig.instrs.val.length lowerS, valueS] at placedAt
      simpa only [CoreToFullSsa.codeAt, State.currentModule, sp, srcPc, atEnd] using placedAt
    have codeT : CoreToFullSsa.codeAt target t = some (.control tmT) := by
      have placedAt := env.info.placedT _ ot
      rw [placed_offset out.instrs.val.length lowerT, valueT, width] at placedAt
      simpa only [CoreToFullSsa.codeAt, State.currentModule, tp, tgtPc, atEnd] using placedAt
    refine env.ru_term_step runtime (g := f) (g' := f') (baseS := env.base) (baseT := env.base)
      (raw_term_mapping runTerm translateS) (by simp [State.currentModule, sp])
      modEq translateS translateT codeS codeT ?_ hmod regs hhS hhT stack process
    intro old new args es et ⟨mapped, occurs⟩ heS heT
    unfold CoreToFullSsa.edge at heS heT
    cases atDst : f.blocks.val[old.val]? with
    | none => simp [atDst] at heS
    | some dst =>
      obtain ⟨⟨dst', atDst', params⟩, jump⟩ := land atDst (by simpa using mapped) (.inr occurs)
      by_cases arity : dst.params.val.length = args.length
      · simp [atDst, arity] at heS
        simp [atDst', params, arity] at heT
        subst es; subst et
        exact ⟨rfl, jump⟩
      · simp [atDst, arity] at heS

end BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete.RuEnv
