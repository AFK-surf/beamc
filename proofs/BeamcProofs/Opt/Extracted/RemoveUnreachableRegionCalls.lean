import BeamcProofs.Opt.Extracted.RemoveUnreachableRegionTables
import BeamcProofs.Opt.Extracted.RemoveUnreachableStep
import BeamcProofs.Opt.Extracted.CoreToFullSsaInstructionRelocation

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.RemoveUnreachable

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa FullPassSound
open RemoveUnreachableConcrete
open TcoConcrete.TcoEnv (blockPc_succ blockPc_ge_base' blockPc_lt_function_size
  blockPc_sub_base_eq function_off_cases)
open private rewriteControl rewriteEdge from BeamcProofs.Opt.FullPassSound.Layout

variable {p q : ssa.SsaProgram} {fi : Usize}
  {f g : ssa.SsaFunction} {external : Exports} {source target : Program}
  {layout : Layout f g} {wf : RuProgramWf p fi external}
  {atFn : p.functions.val[fi.val]? = some f}
  {replace : q = {p with functions := p.functions.set fi g}}
  {before : CoreToFullSsa.program (funIndex := none) p external = some source}
  {after : CoreToFullSsa.program (funIndex := none) q external = some target}

private theorem next_dense {live : opt.util.BitSet} {n i j k : Nat}
    (current : (liveIndices live n)[j]? = some i)
    (following : (liveIndices live n)[k]? = some (i + 1)) :
    k = j + 1 := by
  have ordered := retained_order live n current following
  have bound := (List.getElem?_eq_some_iff.mp following).1
  by_contra! gap
  have room : j + 1 < (liveIndices live n).length := by omega
  let middle := (liveIndices live n)[j + 1]
  have mid : (liveIndices live n)[j + 1]? = some middle := List.getElem?_eq_getElem room
  have below := retained_order live n current mid
  have above := retained_order live n mid following
  omega

private theorem last_dense {layout : Layout f g} {i j : Nat}
    (current : (liveIndices layout.live f.blocks.val.length)[j]? = some i)
    (suffix : ∀ later, i < later → ¬ Reaches layout.graph later) :
    j + 1 = g.blocks.val.length := by
  have bound := (List.getElem?_eq_some_iff.mp current).1
  rw [layout.rows.length_eq] at bound
  by_contra! notLast
  have room : j + 1 < (liveIndices layout.live f.blocks.val.length).length := by
    rw [layout.rows.length_eq]
    omega
  let next := (liveIndices layout.live f.blocks.val.length)[j + 1]
  have following : (liveIndices layout.live f.blocks.val.length)[j + 1]? = some next :=
    List.getElem?_eq_getElem room
  have rank := retained_order layout.live f.blocks.val.length current following
  have reachable := (layout.reach next).mp (List.mem_filter.mp (List.mem_of_getElem? following)).2
  exact suffix next (by omega) reachable

theorem regionPc_after_tail (env : RuEnv layout wf atFn replace before after)
    {i : Nat} {block output : ssa.SsaBlock} {dense : U32}
    (read : f.blocks.val[i]? = some block) (reach : Reaches layout.graph i)
    (mapped : layout.ids.val[i]? = some dense) (placed : g.blocks.val[dense.val]? = some output)
    (width : output.instrs.val.length = block.instrs.val.length)
    (position : RegionTailPosition layout i) :
    layout.regionPc env.base env.shiftPc env.modAtom
        (CoreToFullSsa.blockPc f env.base i + block.instrs.val.length + 1) =
    layout.regionPc env.base env.shiftPc env.modAtom
        (CoreToFullSsa.blockPc f env.base i + block.instrs.val.length) + 1 := by
  obtain ⟨actual, _, rank, atId, _, _, _, _, _⟩ := layout.retained read reach
  have same := Option.some.inj (atId.symm.trans mapped)
  rw [same] at rank
  rw [← blockPc_succ f env.base i read,
    layout.regionPc_offset env.base env.shiftPc read reach mapped le_rfl,
    ← width, ← blockPc_succ g env.base dense.val placed]
  rcases position with ⟨next, readNext, reachNext⟩ | deadSuffix
  · obtain ⟨nextId, _, nextRank, nextMap, _, _, _, _, _⟩ := layout.retained readNext reachNext
    rw [layout.regionPc_entry env.base env.shiftPc readNext reachNext nextMap,
      next_dense rank nextRank]
  · have unretained := layout.regionPc_of_unretained env.base env.shiftPc
      (m := env.modAtom) (pc := CoreToFullSsa.blockPc f env.base (i + 1))
    rw [unretained, last_dense rank deadSuffix]
    · have lower := blockPc_ge_base' f env.base (i + 1)
      have upper := CoreToFullSsa.blockPc_mono_for_replacement f env.base
        (i + 1) f.blocks.val.length
        (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp read).1) le_rfl
      have bound : CoreToFullSsa.blockPc f env.base (i + 1) ≤ env.base + env.info.arrS.size := by
        rwa [CoreToFullSsa.blockPc_eq_add_zero_local f env.base f.blocks.val.length,
          ← CoreToFullSsa.function_size_eq_blockPc0 env.info.funcS] at upper
      rw [CoreToFullSsa.blockPc_eq_add_zero_local g env.base g.blocks.val.length,
        ← CoreToFullSsa.function_size_eq_blockPc0 env.info.funcT]
      simp [RuEnv.shiftPc, Nat.not_lt.mpr lower, Nat.sub_eq_zero_of_le bound]
    · intro other alternative atOther _ upper reachable
      apply deadSuffix other _ reachable
      by_contra! earlier
      have separating := blockPc_after_block (base := env.base) atOther
        (show other < i + 1 by omega) (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp read).1)
      omega

theorem relocated_tail {fS fT : ssa.SsaFunction} (env : RuEnv layout wf atFn replace before after)
    {baseS baseT : Nat} {entry : List ssa.ValId} {raw : ssa.SsaTerm} {left right : Term}
    (sameModule : fT.mod_atom = fS.mod_atom)
    (supported : RegionTailTerm raw)
    (lowerS : CoreToFullSsa.term fS baseS entry (fun _ => none) raw env.linkS = some left)
    (lowerT : CoreToFullSsa.term fT baseT entry (fun _ => none) raw env.linkT = some right) :
    .control right = rewriteBlock (layout.regionPc env.base env.shiftPc fS.mod_atom.val) id (.control left) ∧
      ∀ destination, ¬ RelocatedCodeRegion.JumpTarget (.control left) destination := by
  cases raw <;> try contradiction
  case TailCallDirect callee args =>
    simp only [CoreToFullSsa.term] at lowerS lowerT
    cases atCallee : env.linkS.callee callee with
    | none => simp [atCallee] at lowerS
    | some found =>
      obtain ⟨fn, pc⟩ := found
      obtain ⟨_, _, newCallee, _⟩ := env.relCallee fS.mod_atom.val callee fn pc atCallee
      rw [atCallee] at lowerS
      rw [newCallee, sameModule] at lowerT
      rcases CoreToFullSsa.directCall_relocate_info
          (Rel := fun m sp tp _ => (m = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
            (env.extPcOk m sp ∧ tp = env.shiftPc m sp))
          lowerS lowerT (env.relCallee fS.mod_atom.val) env.info.exportIdEq with
        ⟨sp, tp, reps, rfl, rfl, link⟩ | ⟨m, n, rfl, rfl⟩
      · have point := regionPc_linked_entry env link
        cases reps <;> simp [rewriteBlock, rewriteControl, point, RelocatedCodeRegion.JumpTarget]
      · simp [rewriteBlock, rewriteControl, RelocatedCodeRegion.JumpTarget]
  all_goals
    simp only [CoreToFullSsa.term, Option.some.injEq] at lowerS lowerT
    subst left
    subst right
    simp [rewriteBlock, rewriteControl, RelocatedCodeRegion.JumpTarget]


private theorem regionPc_after_external (env : RuEnv layout wf atFn replace before after)
    {m pc : Nat} (outside : env.extPcOk m pc) :
    layout.regionPc env.base env.shiftPc m (pc + 1) =
      layout.regionPc env.base env.shiftPc m pc + 1 := by
  rw [regionPc_external env outside]
  by_cases same : m = env.modAtom
  · subst m
    rcases outside rfl with earlier | later
    · by_cases boundary : pc + 1 = env.base
      · rw [boundary, regionPc_first env]
        simpa [RuEnv.shiftPc, earlier] using boundary.symm
      · have stillBefore : pc + 1 < env.base := by omega
        rw [regionPc_external env (fun _ => .inl stillBefore)]
        simp [RuEnv.shiftPc, earlier, stillBefore]
    · have next : env.base + env.info.arrS.size ≤ pc + 1 := by omega
      have afterBase : ¬pc < env.base := by omega
      have nextAfter : ¬pc + 1 < env.base := by omega
      rw [regionPc_external env (fun _ => .inr next)]
      simp only [RuEnv.shiftPc, ite_true, ite_eq_right afterBase, ite_eq_right nextAfter]
      omega
  · rw [layout.regionPc_other_module env.base env.shiftPc same]
    simp [RuEnv.shiftPc, same]

private theorem unchanged_edge {body : ssa.SsaFunction} {baseS baseT m : Nat} {entry : List ssa.ValId}
    {pc : PcLayout} {label : U32} {args : List ssa.ValId} {left : Edge}
    (address : ∀ dest, body.blocks.val[dest]?.isSome = true →
      pc m (CoreToFullSsa.blockPc body baseS dest) = CoreToFullSsa.blockPc body baseT dest)
    (lowerS : CoreToFullSsa.edge body baseS entry label args = some left) :
    body.blocks.val[label.val]?.isSome = true ∧
      left.target = CoreToFullSsa.blockPc body baseS label.val ∧
      CoreToFullSsa.edge body baseT entry label args = some (rewriteEdge (pc m) id left) := by
  unfold CoreToFullSsa.edge at lowerS ⊢
  cases atBlock : body.blocks.val[label.val]? with
  | none => simp [atBlock] at lowerS
  | some block =>
    by_cases arity : block.params.val.length = args.length
    · simp only [atBlock, Option.bind_eq_bind, Option.bind_some, ite_eq_left arity,
        Option.pure_def, Option.some.injEq] at lowerS ⊢
      subst left
      simp [rewriteEdge, address label.val (by simp [atBlock])]
    · simp [atBlock, arity] at lowerS

private theorem external_term (env : RuEnv layout wf atFn replace before after)
    {body : ssa.SsaFunction} {baseS baseT offset : Nat} {entry : List ssa.ValId}
    {raw : ssa.SsaTerm} {left right : Term}
    (outside : env.extPcOk body.mod_atom.val (baseS + offset))
    (atLabel : ∀ label, body.blocks.val[label]?.isSome = true →
      layout.regionPc env.base env.shiftPc body.mod_atom.val (CoreToFullSsa.blockPc body baseS label) =
        CoreToFullSsa.blockPc body baseT label ∧
      (CoreToFullSsa.blockPc body baseT label ≤ baseT + offset ↔
        CoreToFullSsa.blockPc body baseS label ≤ baseS + offset))
    (placed : layout.regionPc env.base env.shiftPc body.mod_atom.val (baseS + offset) = baseT + offset)
    (lowerS : CoreToFullSsa.term body baseS entry (fun _ => none) raw env.linkS = some left)
    (lowerT : CoreToFullSsa.term body baseT entry (fun _ => none) raw env.linkT = some right) :
    .control right = rewriteBlock (layout.regionPc env.base env.shiftPc body.mod_atom.val) id (.control left) ∧
      RelocatedCodeRegion.RowLayout (layout.regionPc env.base env.shiftPc)
        ⟨body.mod_atom.val, baseS + offset⟩ (.control left) := by
  let address := layout.regionPc env.base env.shiftPc
  have edge {label args original} (lowered : CoreToFullSsa.edge body baseS entry label args = some original) :
      CoreToFullSsa.edge body baseT entry label args =
        some (rewriteEdge (address body.mod_atom.val) id original) ∧
      (address body.mod_atom.val original.target ≤ address body.mod_atom.val (baseS + offset) ↔
        original.target ≤ baseS + offset) := by
    obtain ⟨valid, originalPc, targetEdge⟩ := unchanged_edge
      (pc := address) (m := body.mod_atom.val)
      (fun label read => (atLabel label read).1) lowered
    refine ⟨targetEdge, ?_⟩
    dsimp only [address]
    rw [originalPc, placed, (atLabel label.val valid).1]
    exact (atLabel label.val valid).2
  by_cases isTail : RegionTailTerm raw
  · have ⟨rewrite, noJump⟩ := relocated_tail env rfl isTail lowerS lowerT
    exact ⟨rewrite, fun _ => regionPc_after_external env outside, fun _ hit => (noJump _ hit).elim, fun _ h => by first | cases h | simp [rewriteBlock, rewriteControl] at h⟩
  cases raw <;> try exact (isTail trivial).elim
  case Jump label args =>
    cases read : CoreToFullSsa.edge body baseS entry label args.val with
    | none => simp [CoreToFullSsa.term, read] at lowerS
    | some original =>
      obtain ⟨mapped, direction⟩ := edge read
      simp [CoreToFullSsa.term, read] at lowerS
      simp [CoreToFullSsa.term, mapped] at lowerT
      subst left
      subst right
      refine ⟨rfl, fun h => h.elim, ?_, fun _ h => by first | cases h | simp [rewriteBlock, rewriteControl] at h⟩
      intro _ hit
      rcases hit with rfl | rfl <;> exact direction
  case Branch cond yes ys no ns =>
    cases whenYes : CoreToFullSsa.edge body baseS entry yes ys.val <;>
      simp [CoreToFullSsa.term, whenYes] at lowerS
    cases whenNo : CoreToFullSsa.edge body baseS entry no ns.val <;> simp [whenNo] at lowerS
    obtain ⟨mappedYes, yesDir⟩ := edge whenYes
    obtain ⟨mappedNo, noDir⟩ := edge whenNo
    simp [CoreToFullSsa.term, mappedYes, mappedNo] at lowerT
    subst left
    subst right
    refine ⟨rfl, fun h => h.elim, ?_, fun _ h => by first | cases h | simp [rewriteBlock, rewriteControl] at h⟩
    intro _ hit
    rcases hit with rfl | rfl
    · exact yesDir
    · exact noDir
  case Return | Unreachable =>
    simp only [CoreToFullSsa.term, Option.some.injEq] at lowerS lowerT
    subst left
    subst right
    exact ⟨by simp [rewriteBlock, rewriteControl], fun h => h.elim, fun _ h => h.elim, fun _ h => by first | cases h | simp [rewriteBlock, rewriteControl] at h⟩
  all_goals cases lowerS

private theorem external_instr (env : RuEnv layout wf atFn replace before after)
    {body : ssa.SsaFunction} {baseS baseT offset : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {left right : Block}
    (outside : env.extPcOk body.mod_atom.val (baseS + offset))
    (atLabel : ∀ label, body.blocks.val[label]?.isSome = true →
      layout.regionPc env.base env.shiftPc body.mod_atom.val (CoreToFullSsa.blockPc body baseS label) =
        CoreToFullSsa.blockPc body baseT label ∧
      (CoreToFullSsa.blockPc body baseT label ≤ baseT + offset ↔
        CoreToFullSsa.blockPc body baseS label ≤ baseS + offset))
    (placed : layout.regionPc env.base env.shiftPc body.mod_atom.val (baseS + offset) = baseT + offset)
    (lowerS : CoreToFullSsa.instr body baseS entry ins env.linkS = some left)
    (lowerT : CoreToFullSsa.instr body baseT entry ins env.linkT = some right) :
    right = rewriteBlock (layout.regionPc env.base env.shiftPc body.mod_atom.val) id left ∧
      RelocatedCodeRegion.RowLayout (layout.regionPc env.base env.shiftPc)
        ⟨body.mod_atom.val, baseS + offset⟩ left := by
  have adjacent := regionPc_after_external env outside
  rcases CoreToFullSsa.instr_relocate_info
      (Rel := fun m sp tp _ => (m = env.modAtom ∧ sp = env.base ∧ tp = env.base) ∨
        (env.extPcOk m sp ∧ tp = env.shiftPc m sp))
      lowerS lowerT env.info.literalEq (env.relCallee body.mod_atom.val) env.info.exportIdEq
      (fun m index entry lookup => by
        obtain ⟨output, found, signature, _⟩ :=
          env.info.funsRelS m index entry (env.info.funsTables.1.symm ▸ lookup)
        exact ⟨output, env.info.funsTables.2 ▸ found, signature⟩) with
    ⟨lhs, rhs, rfl, rfl, op, args, slots, _, failure⟩ |
    ⟨cost, rfl, rfl⟩ |
    ⟨src, tgt, reps, args, mode, rfl, rfl, _, _, link⟩ |
    ⟨m, n, args, mode, rfl, rfl, _, _⟩ |
    ⟨fv, args, mode, rfl, rfl, _, _, _⟩ |
    ⟨mv, fv, args, mode, rfl, rfl, _, _, _, _⟩
  · let address := layout.regionPc env.base env.shiftPc body.mod_atom.val
    have side :
        rhs.failBlock = lhs.failBlock.map address ∧
        ∀ destination ∈ lhs.failBlock, address destination ≤ address (baseS + offset) ↔
          destination ≤ baseS + offset := by
      cases hS : lhs.failBlock <;> cases hT : rhs.failBlock
      · exact ⟨rfl, by simp⟩
      · simp [hS, hT] at failure
      · simp [hS, hT] at failure
      · simp only [hS, hT] at failure
        obtain ⟨label, valid, rfl, rfl⟩ := failure
        obtain ⟨moved, direction⟩ := atLabel label.val valid
        refine ⟨congrArg some moved.symm, ?_⟩
        intro dest member
        have same : CoreToFullSsa.blockPc body baseS label.val = dest := by simpa using member
        subst dest
        dsimp only [address]
        rw [moved, placed]
        exact direction
    refine ⟨?_, fun _ => adjacent, side.2, fun _ h => by first | cases h | simp [rewriteBlock, rewriteControl] at h⟩
    have bodyEq : rhs = {lhs with failBlock := lhs.failBlock.map address} := by
      cases lhs
      cases rhs
      simp only at op args slots side ⊢
      rw [← op, ← args, ← slots, side.1]
    rw [bodyEq]
    simp [rewriteBlock, address]
  · exact ⟨rfl, fun _ => adjacent, fun _ h => h.elim, fun _ h => by first | cases h | simp [rewriteBlock, rewriteControl] at h⟩
  · have moved := regionPc_linked_entry env link
    cases reps <;>
      refine ⟨?_, fun _ => adjacent, fun _ h => h.elim, fun _ h => by first | cases h | simp [rewriteBlock, rewriteControl] at h⟩ <;>
      simp [rewriteBlock, rewriteControl, moved]
  all_goals
    refine ⟨?_, fun _ => adjacent, fun _ h => h.elim, fun _ h => by first | cases h | simp [rewriteBlock, rewriteControl] at h⟩
    simp [rewriteBlock, rewriteControl]

/-- Unchanged functions use their own lowering to determine every relocated
row. Neither their code nor their call and branch targets need a site witness. -/
theorem relocated_external (env : RuEnv layout wf atFn replace before after)
    (point : Point) (outside : env.extPcOk point.modAtom point.pc) :
    let address := layout.regionPc env.base env.shiftPc
    (target.blocks point.modAtom)[address point.modAtom point.pc]? =
      ((source.blocks point.modAtom)[point.pc]?).map (rewriteBlock (address point.modAtom) id) ∧
    ∀ row, (source.blocks point.modAtom)[point.pc]? = some row →
      RelocatedCodeRegion.RowLayout address point row := by
  dsimp only
  rw [regionPc_external env outside]
  rcases env.info.extBlockAt point.modAtom point.pc (env.shiftPc point.modAtom point.pc) outside rfl with
    ⟨absentS, absentT⟩ |
    ⟨body, baseS, baseT, offset, arrS, arrT, within, size, modEq, pcS, pcT, low, high, shift,
      funcS, funcT, fromCode, toCode⟩
  · simp [absentS, absentT]
  · change (point.modAtom = env.modAtom → baseS < env.base → baseS + arrS.size ≤ env.base) at low
    change (point.modAtom = env.modAtom → ¬baseS < env.base → env.base + env.info.arrS.size ≤ baseS) at high
    change baseT = env.shiftPc point.modAtom baseS at shift
    have inFn : ∀ k, k < arrS.size →
        env.extPcOk point.modAtom (baseS + k) ∧
        layout.regionPc env.base env.shiftPc point.modAtom (baseS + k) = baseT + k := by
      intro k bound
      have out : env.extPcOk point.modAtom (baseS + k) := by
        intro same
        by_cases early : baseS < env.base
        · have limit := low same early
          exact .inl (by omega)
        · have limit := high same early
          exact .inr (by omega)
      refine ⟨out, ?_⟩
      rw [regionPc_external env out]
      by_cases same : point.modAtom = env.modAtom
      · simp only [RuEnv.shiftPc, same, ite_true] at shift ⊢
        by_cases early : baseS < env.base
        · have limit := low same early
          have earlyAdd : baseS + k < env.base := by omega
          simp only [early, earlyAdd, ite_true] at shift ⊢
          omega
        · have limit := high same early
          have lateAdd : ¬baseS + k < env.base := by omega
          simp only [early, lateAdd, ite_false] at shift ⊢
          omega
      · simp only [RuEnv.shiftPc, same, ite_false] at shift ⊢
        omega
    have placement : ∀ label, body.blocks.val[label]?.isSome = true →
        layout.regionPc env.base env.shiftPc body.mod_atom.val (CoreToFullSsa.blockPc body baseS label) =
          CoreToFullSsa.blockPc body baseT label ∧
        (CoreToFullSsa.blockPc body baseT label ≤ baseT + offset ↔
          CoreToFullSsa.blockPc body baseS label ≤ baseS + offset) := by
      intro label valid
      have difference := blockPc_sub_base_eq body baseS baseT label
      have lowerS := blockPc_ge_base' body baseS label
      have lowerT := blockPc_ge_base' body baseT label
      obtain ⟨_, address⟩ := inFn _ (blockPc_lt_function_size funcS valid)
      rw [show baseS + (CoreToFullSsa.blockPc body baseS label - baseS) =
        CoreToFullSsa.blockPc body baseS label by omega,
        show baseT + (CoreToFullSsa.blockPc body baseS label - baseS) =
          CoreToFullSsa.blockPc body baseT label by omega, ← modEq] at address
      exact ⟨address, by omega⟩
    have withinS := size.symm ▸ within
    obtain ⟨entry, block, _, positions⟩ := function_off_cases funcS funcT withinS within
    have here : env.extPcOk body.mod_atom.val (baseS + offset) ∧
        layout.regionPc env.base env.shiftPc body.mod_atom.val (baseS + offset) = baseT + offset := by
      rw [modEq]
      exact inFn offset withinS
    have checked :
        arrT[offset]'within = rewriteBlock (layout.regionPc env.base env.shiftPc body.mod_atom.val)
          id (arrS[offset]'withinS) ∧
        RelocatedCodeRegion.RowLayout (layout.regionPc env.base env.shiftPc)
          ⟨body.mod_atom.val, baseS + offset⟩ (arrS[offset]'withinS) := by
      rcases positions with ⟨pos, ins, read, _, lowerS, lowerT⟩ |
        ⟨termS, termT, atS, atT, lowerS, lowerT⟩
      · exact external_instr env here.1 placement here.2 lowerS lowerT
      · rw [atS, atT]
        exact external_term env here.1 placement here.2 lowerS lowerT
    rw [fromCode, toCode, Option.map_some]
    refine ⟨?_, ?_⟩
    · rw [← modEq, checked.1]
    · intro row eq
      cases Option.some.inj eq
      rw [modEq, ← pcS] at checked
      cases point
      exact checked.2

end BeamcProofs.Opt.Extracted.RemoveUnreachable
