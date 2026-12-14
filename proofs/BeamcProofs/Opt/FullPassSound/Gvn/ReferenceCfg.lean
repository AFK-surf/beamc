import BeamcProofs.Opt.FullPassSound.Gvn.Successors
import BeamcProofs.Opt.FullPassSound.ReachingDefs
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierDefinitions

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted
open Extracted.CoreToFullSsa (Link blockPc operand)
open BeamcProofs.Ssa (edgeOf termTargets)

theorem instructionCount_cons (block : ssa.SsaBlock) (tail : List ssa.SsaBlock) :
    instructionCount (block :: tail) = block.instrs.val.length + instructionCount tail := by
  simp [instructionCount]

theorem fold_blockPc (blocks : List ssa.SsaBlock) (base : Nat) :
    blocks.foldl (fun pc block => pc + block.instrs.val.length + 1) base =
      base + instructionCount blocks + blocks.length := by
  induction blocks generalizing base with
  | nil => simp [instructionCount]
  | cons block tail ih =>
    simp only [List.foldl_cons, List.length_cons, instructionCount_cons, ih]
    omega

theorem lowered_block_pc {f : ssa.SsaFunction} {before after : List ssa.SsaBlock}
    {block : ssa.SsaBlock} (layout : f.blocks.val = before ++ block :: after) (base : Nat) :
    blockPc f base before.length = base + instructionCount before + before.length := by
  unfold blockPc
  rw [layout, List.take_left, fold_blockPc]

private theorem lowering_size {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {resolve : ssa.FuncId → Option Nat} {link : Link}
    {b : ssa.SsaBlock} {lowered : List Block}
    (run : CoreToFullSsa.block f base entry resolve b link = some lowered) :
    lowered.length = b.instrs.val.length + 1 := by
  unfold CoreToFullSsa.block at run
  cases loweredInstrs : b.instrs.val.mapM (fun i => CoreToFullSsa.instr f base entry i link) with
  | none => simp [loweredInstrs] at run
  | some code =>
    cases loweredTerm : CoreToFullSsa.term f base entry resolve b.term link with
    | none => simp [loweredInstrs, loweredTerm] at run
    | some exit =>
      rw [loweredInstrs, loweredTerm] at run
      change some (code ++ [.control exit]) = some lowered at run
      rw [← Option.some.inj run, List.length_append, List.length_singleton,
        ← (List.mapM_eq_some_iff_forall₂.mp loweredInstrs).length_eq]

private theorem lowered_prefix_length {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {resolve : ssa.FuncId → Option Nat} {link : Link}
    {blocks : List ssa.SsaBlock} {output : List (List Block)}
    (relates : List.Forall₂ (fun b code => CoreToFullSsa.block f base entry resolve b link = some code)
      blocks output) :
    output.flatten.length = instructionCount blocks + blocks.length := by
  induction relates with
  | nil => simp [instructionCount]
  | @cons b code later rest translated relates ih =>
    simp only [List.flatten_cons, List.length_append, instructionCount_cons, List.length_cons, ih,
      lowering_size translated]
    omega

private theorem forall₂_split {α β : Type} {relates : α → β → Prop}
    {earlier later : List α} {current : α} {output : List β}
    (related : List.Forall₂ relates (earlier ++ current :: later) output) :
    ∃ before after : List β, ∃ actual : β,
      output = before ++ actual :: after ∧ List.Forall₂ relates earlier before ∧
      relates current actual ∧ List.Forall₂ relates later after := by
  induction earlier generalizing output with
  | nil =>
    cases related with
    | cons translated rest => exact ⟨[], _, _, rfl, .nil, translated, rest⟩
  | cons head tail ih =>
    cases related with
    | cons translated rest =>
      obtain ⟨before, after, actual, rfl, known, atCurrent, suffix⟩ := ih rest
      exact ⟨_ :: before, after, actual, rfl, .cons translated known, atCurrent, suffix⟩

/-- A successful reference lowering puts each source block at its exact
module-local address and preserves every instruction position in the block. -/
theorem lowered_function_block {f : ssa.SsaFunction} {base : Nat}
    {resolve : ssa.FuncId → Option Nat} {link : Link} {compiled : Array Block}
    {entry : ssa.SsaBlock} {before after : List ssa.SsaBlock} {block : ssa.SsaBlock}
    (head : f.blocks.val.head? = some entry)
    (layout : f.blocks.val = before ++ block :: after)
    (run : CoreToFullSsa.function f base resolve link = some compiled) :
    ∃ lowered : List Block,
      CoreToFullSsa.block f base entry.params.val resolve block link = some lowered ∧
      lowered.length = block.instrs.val.length + 1 ∧
      ∀ index < lowered.length,
        compiled[blockPc f base before.length - base + index]? = lowered[index]? := by
  unfold CoreToFullSsa.function at run
  rw [head] at run
  let compileBlock := fun b => CoreToFullSsa.block f base entry.params.val resolve b link
  change (do let output ← f.blocks.val.mapM compileBlock
             some output.flatten.toArray) = some compiled at run
  cases lowered : f.blocks.val.mapM compileBlock with
  | none => simp [lowered] at run
  | some output =>
    rw [lowered] at run
    change some output.flatten.toArray = some compiled at run
    have related := List.mapM_eq_some_iff_forall₂.mp lowered
    rw [layout] at related
    obtain ⟨previous, later, current, joined, compiledBefore, here, _⟩ := forall₂_split related
    refine ⟨current, here, lowering_size here, ?_⟩
    intro index inside
    have previousLength := lowered_prefix_length compiledBefore
    have offset : blockPc f base before.length - base + index =
        previous.flatten.length + index := by
      rw [lowered_block_pc layout, previousLength]
      omega
    rw [← Option.some.inj run, joined, List.flatten_append, List.flatten_cons,
      List.getElem?_toArray, offset,
      List.getElem?_append_right (by omega : previous.flatten.length ≤ previous.flatten.length + index)]
    rw [Nat.add_sub_cancel_left, List.getElem?_append_left inside]


theorem foreach_flatten_position {α β : Type} {R : α → List β → Prop}
    {src : List α} {chunks : List (List β)} (related : List.Forall₂ R src chunks)
    {offset : Nat} {value : β} (atOffset : chunks.flatten[offset]? = some value) :
    ∃ (before after : List α) (item : α) (previous : List (List β))
      (current : List β) (index : Nat),
      src = before ++ item :: after ∧ List.Forall₂ R before previous ∧
      R item current ∧ offset = previous.flatten.length + index ∧
      current[index]? = some value := by
  induction related generalizing offset with
  | nil => simp at atOffset
  | @cons hd chunk tl rest atHead suffix ih =>
    rw [List.flatten_cons] at atOffset
    by_cases inside : offset < chunk.length
    · rw [List.getElem?_append_left inside] at atOffset
      exact ⟨[], tl, hd, [], chunk, offset, rfl, .nil, atHead, by simp, atOffset⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at atOffset
      obtain ⟨before, after, item, previous, current, index, layout, related,
        found, positioned, atIndex⟩ := ih atOffset
      refine ⟨hd :: before, after, item, chunk :: previous, current, index,
        by simp only [List.cons_append, layout], .cons atHead related, found, ?_, atIndex⟩
      simp only [List.flatten_cons, List.length_append]
      omega

theorem forall₂_at_index {α β : Type} {R : α → β → Prop}
    {src : List α} {dst : List β} (related : List.Forall₂ R src dst)
    {index : Nat} {value : β} (atIndex : dst[index]? = some value) :
    ∃ item : α, src[index]? = some item ∧ R item value := by
  induction related generalizing index with
  | nil => simp at atIndex
  | @cons hd target tl rest atHead suffix ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst value
      exact ⟨hd, rfl, atHead⟩
    | succ index =>
      simp only [List.getElem?_cons_succ] at atIndex
      obtain ⟨item, found, translates⟩ := ih atIndex
      exact ⟨item, found, translates⟩

private theorem lowered_block_position {f : ssa.SsaFunction} {base index : Nat}
    {entry : List ssa.ValId} {resolve : ssa.FuncId → Option Nat} {link : Link}
    {b : ssa.SsaBlock} {lowered : List Block} {actual : Block}
    (run : CoreToFullSsa.block f base entry resolve b link = some lowered)
    (atIndex : lowered[index]? = some actual) :
    (∃ instr, b.instrs.val[index]? = some instr ∧
        CoreToFullSsa.instr f base entry instr link = some actual) ∨
    (∃ term, index = b.instrs.val.length ∧ actual = .control term ∧
        CoreToFullSsa.term f base entry resolve b.term link = some term) := by
  unfold CoreToFullSsa.block at run
  cases found : b.instrs.val.mapM (fun i => CoreToFullSsa.instr f base entry i link) with
  | none => simp [found] at run
  | some body =>
    cases loweredTerm : CoreToFullSsa.term f base entry resolve b.term link with
    | none => simp [found, loweredTerm] at run
    | some term =>
      rw [found, loweredTerm] at run
      change some (body ++ [.control term]) = some lowered at run
      rw [← Option.some.inj run] at atIndex
      have related := List.mapM_eq_some_iff_forall₂.mp found
      by_cases inside : index < body.length
      · rw [List.getElem?_append_left inside] at atIndex
        exact .inl (forall₂_at_index related atIndex)
      · rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at atIndex
        have insideTail := (List.getElem?_eq_some_iff.mp atIndex).1
        simp only [List.length_singleton] at insideTail
        have last : index - body.length = 0 := by omega
        rw [last, List.getElem?_cons_zero] at atIndex
        exact .inr ⟨term, by have size := related.length_eq; omega,
          (Option.some.inj atIndex).symm, rfl⟩

/-- Each translated PC in the function identifies an original instruction
or the terminator of a particular source block. -/
theorem lowered_function_position {f : ssa.SsaFunction} {base offset : Nat}
    {resolve : ssa.FuncId → Option Nat} {link : Link} {compiled : Array Block}
    {entry : ssa.SsaBlock} {actual : Block}
    (head : f.blocks.val.head? = some entry)
    (run : CoreToFullSsa.function f base resolve link = some compiled)
    (atOffset : compiled[offset]? = some actual) :
    ∃ (before after : List ssa.SsaBlock) (block : ssa.SsaBlock) (index : Nat),
      f.blocks.val = before ++ block :: after ∧
      base + offset = blockPc f base before.length + index ∧
      ((∃ instr, block.instrs.val[index]? = some instr ∧
          CoreToFullSsa.instr f base entry.params.val instr link = some actual) ∨
       (∃ term, index = block.instrs.val.length ∧ actual = .control term ∧
          CoreToFullSsa.term f base entry.params.val resolve block.term link = some term)) := by
  unfold CoreToFullSsa.function at run
  rw [head] at run
  let compileBlock := fun b => CoreToFullSsa.block f base entry.params.val resolve b link
  change (do let output ← f.blocks.val.mapM compileBlock
             some output.flatten.toArray) = some compiled at run
  cases lowered : f.blocks.val.mapM compileBlock with
  | none => simp [lowered] at run
  | some output =>
    rw [lowered] at run
    change some output.flatten.toArray = some compiled at run
    rw [← Option.some.inj run, List.getElem?_toArray] at atOffset
    obtain ⟨before, after, block, previous, current, index,
      layout, loweredBefore, here, positioned, found⟩ :=
        foreach_flatten_position (List.mapM_eq_some_iff_forall₂.mp lowered) atOffset
    refine ⟨before, after, block, index, layout, ?_, lowered_block_position here found⟩
    rw [lowered_block_pc layout, positioned, lowered_prefix_length loweredBefore]
    omega


/-- A successful function layout allocates an instruction slot and a terminator slot. -/
theorem lowered_function_size {f : ssa.SsaFunction} {base : Nat}
    {resolve : ssa.FuncId → Option Nat} {link : Link} {compiled : Array Block}
    {entry : ssa.SsaBlock} (head : f.blocks.val.head? = some entry)
    (run : CoreToFullSsa.function f base resolve link = some compiled) :
    compiled.size = instructionCount f.blocks.val + f.blocks.val.length := by
  unfold CoreToFullSsa.function at run
  rw [head] at run
  let compileBlock := fun b => CoreToFullSsa.block f base entry.params.val resolve b link
  change (do let output ← f.blocks.val.mapM compileBlock
             some output.flatten.toArray) = some compiled at run
  cases lowered : f.blocks.val.mapM compileBlock with
  | none => simp [lowered] at run
  | some output =>
    rw [lowered] at run
    change some output.flatten.toArray = some compiled at run
    rw [← Option.some.inj run, List.size_toArray]
    exact lowered_prefix_length (List.mapM_eq_some_iff_forall₂.mp lowered)

private theorem reference_edge_target {f : ssa.SsaFunction} {base : Nat}
    {entry args : List ssa.ValId} {target : ssa.BlockId} {actual : Edge}
    (lowered : CoreToFullSsa.edge f base entry target args = some actual) :
    ∃ block, f.blocks.val[target.val]? = some block ∧
      actual.target = blockPc f base target.val ∧
      actual.arguments.map Prod.fst = block.params.val.map (CoreToFullSsa.slot entry) := by
  unfold CoreToFullSsa.edge at lowered
  cases present : f.blocks.val[target.val]? with
  | none => simp [present] at lowered
  | some block =>
    rw [present] at lowered
    change (if block.params.val.length = args.length then _ else none) = some actual at lowered
    split at lowered
    · rename_i arity
      cases Option.some.inj lowered
      refine ⟨block, rfl, rfl, ?_⟩
      rw [List.map_map]
      change (block.params.val.zip args).map (CoreToFullSsa.slot entry ∘ Prod.fst) =
        block.params.val.map (CoreToFullSsa.slot entry)
      rw [← List.map_map, List.map_fst_zip (Nat.le_of_eq arity)]
    · cases lowered


-- Expose the private lowering combinators by definitional equality, so the
-- instruction and terminator proofs consume the same checked call shapes.
private def linkedCall (f : ssa.SsaFunction) (entry : List ssa.ValId) (link : Link)
    (id : ssa.FuncId) (args : List ssa.ValId) (mode : CallMode) : Option Term := do
  let (callee, pc) ← link.callee id
  if callee.param_types.val.length ≠ args.length then none else
  let returnsMatch := match mode with
    | .keep _ => callee.ret_types.val.length == 1
    | .keepMany dsts => callee.ret_types.val.length == dsts.length
    | .tail => true
  if !returnsMatch then none else
  let operands := args.map (operand entry)
  match callee.conv with
  | .Boxed =>
    if callee.mod_atom.val = f.mod_atom.val then some (.callDirect pc operands mode)
    else if link.exportId callee.mod_atom.val callee.fun_atom.val args.length = some id then
      some (.callImport callee.mod_atom.val callee.fun_atom.val operands mode)
    else none
  | .UnboxedWorker => do
    if callee.mod_atom.val ≠ f.mod_atom.val then none else
    let params ← callee.param_types.val.mapM fun ty => match ty with
      | .Term => some CallRep.term
      | .I64 => some CallRep.i64
      | .F64 => some CallRep.f64
      | _ => none
    return .callWorker pc params operands mode

private def localCallSuccessors (pc : Nat) : CallMode → List (Nat × List Nat)
  | .keep dst => [(pc + 1, [dst])]
  | .keepMany dsts => [(pc + 1, dsts)]
  | .tail => []

private theorem linked_call_successors {f : ssa.SsaFunction} {entry args : List ssa.ValId}
    {link : Link} {id : ssa.FuncId} {mode : CallMode} {actual : Term}
    (lowered : linkedCall f entry link id args mode = some actual) (pc : Nat) :
    controlSuccessors pc [] actual = localCallSuccessors pc mode := by
  unfold linkedCall at lowered
  cases found : link.callee id with
  | none => rw [found] at lowered; cases lowered
  | some loc =>
    obtain ⟨fn, address⟩ := loc
    rw [found] at lowered
    change (if fn.param_types.val.length ≠ args.length then none else _) = some actual at lowered
    split at lowered
    · cases lowered
    · let returnsMatch := match mode with
        | .keep _ => fn.ret_types.val.length == 1
        | .keepMany dsts => fn.ret_types.val.length == dsts.length
        | .tail => true
      change (if !returnsMatch then none else _) = some actual at lowered
      by_cases rejects : (!returnsMatch) = true
      · rw [ite_eq_left rejects] at lowered
        cases lowered
      · rw [ite_eq_right rejects] at lowered
        dsimp only at lowered
        cases convention : fn.conv with
        | Boxed =>
          rw [convention] at lowered
          dsimp only at lowered
          by_cases same : fn.mod_atom.val = f.mod_atom.val
          · rw [ite_eq_left same] at lowered
            cases Option.some.inj lowered
            cases mode <;> rfl
          · rw [ite_eq_right same] at lowered
            by_cases publ : link.exportId fn.mod_atom.val fn.fun_atom.val args.length = some id
            · rw [ite_eq_left publ] at lowered
              cases Option.some.inj lowered
              cases mode <;> rfl
            · rw [ite_eq_right publ] at lowered
              cases lowered
        | UnboxedWorker =>
          rw [convention] at lowered
          dsimp only at lowered
          by_cases same : fn.mod_atom.val = f.mod_atom.val
          · rw [ite_eq_right (fun unequal => unequal same)] at lowered
            let translated := fn.param_types.val.mapM (fun ty => match ty with
              | .Term => some CallRep.term
              | .I64 => some CallRep.i64
              | .F64 => some CallRep.f64
              | _ => none)
            change (do
              let params ← translated
              some (.callWorker address params (args.map (operand entry)) mode)) =
                some actual at lowered
            cases foundParams : translated with
            | none => rw [foundParams] at lowered; cases lowered
            | some params =>
              rw [foundParams] at lowered
              change some (.callWorker address params (args.map (operand entry)) mode) =
                some actual at lowered
              cases Option.some.inj lowered
              cases mode <;> rfl
          · have mismatch : fn.mod_atom.val ≠ f.mod_atom.val := same
            rw [ite_eq_left mismatch] at lowered
            cases lowered

/-- Every same-function successor of a translated terminator is the
address of a source terminator target. The tail-call forms have no local successor. -/
theorem lowered_terminator_transfer {f : ssa.SsaFunction} {base pc next : Nat}
    {entry : List ssa.ValId} {resolve : ssa.FuncId → Option Nat} {link : Link}
    {source : ssa.SsaTerm} {actual : Term} {writes : List Nat}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual)
    (takes : (next, writes) ∈ controlSuccessors pc [] actual) :
    ∃ target ∈ termTargets source, ∃ block, f.blocks.val[target.val]? = some block ∧
      next = blockPc f base target.val ∧ writes = block.params.val.map (CoreToFullSsa.slot entry) := by
  cases source <;> simp only [CoreToFullSsa.term] at lowered
  all_goals try cases lowered
  all_goals try
    have impossible : (next, writes) ∈ ([] : List (Nat × List Nat)) := takes
    exact (List.not_mem_nil impossible).elim
  case Jump target args =>
    cases accepted : CoreToFullSsa.edge f base entry target args.val with
    | none => simp [accepted] at lowered
    | some destination =>
      rw [accepted] at lowered
      change some (.condBr (.constant (.bool true)) destination destination) = some actual at lowered
      cases Option.some.inj lowered
      obtain ⟨block, inside, address, locals⟩ := reference_edge_target accepted
      simp only [controlSuccessors, List.mem_cons, List.mem_nil_iff, or_false, or_self, Prod.mk.injEq] at takes
      exact ⟨target, by simp [termTargets], block, inside, takes.1.trans address, takes.2.trans locals⟩
  case Branch cond yes yesArgs no noArgs =>
    cases yesAt : CoreToFullSsa.edge f base entry yes yesArgs.val with
    | none => simp [yesAt] at lowered
    | some left =>
      cases noAt : CoreToFullSsa.edge f base entry no noArgs.val with
      | none => simp [yesAt, noAt] at lowered
      | some right =>
        rw [yesAt, noAt] at lowered
        change some (.condBr (operand entry cond) left right) = some actual at lowered
        cases Option.some.inj lowered
        simp only [controlSuccessors, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at takes
        rcases takes with ⟨nextAt, transferred⟩ | ⟨nextAt, transferred⟩
        · obtain ⟨block, inside, address, locals⟩ := reference_edge_target yesAt
          exact ⟨yes, by simp [termTargets], block, inside, nextAt.trans address, transferred.trans locals⟩
        · obtain ⟨block, inside, address, locals⟩ := reference_edge_target noAt
          exact ⟨no, by simp [termTargets], block, inside, nextAt.trans address, transferred.trans locals⟩
  case TailCallDirect callee args =>
    cases found : link.callee callee with
    | none =>
      simp only [found] at lowered
      cases target : resolve callee with
      | none => simp [target] at lowered
      | some offset =>
        simp only [target, Option.map_some] at lowered
        cases Option.some.inj lowered
        exact (List.not_mem_nil takes).elim
    | some loc =>
      rw [found] at lowered
      have describe := linked_call_successors
        (f := f) (entry := entry) (link := link) (id := callee)
        (args := args.val) (mode := .tail) lowered pc
      rw [describe] at takes
      exact (List.not_mem_nil takes).elim

theorem lowered_terminator_successor {f : ssa.SsaFunction} {base pc next : Nat}
    {entry : List ssa.ValId} {resolve : ssa.FuncId → Option Nat} {link : Link}
    {source : ssa.SsaTerm} {actual : Term} {writes : List Nat}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual)
    (takes : (next, writes) ∈ controlSuccessors pc [] actual) :
    ∃ target ∈ termTargets source, target.val < f.blocks.val.length ∧
      next = blockPc f base target.val := by
  obtain ⟨target, branch, _, inside, address, _⟩ := lowered_terminator_transfer lowered takes
  exact ⟨target, branch, (List.getElem?_eq_some_iff.mp inside).1, address⟩

/-- A source terminator target remains a symbolic branch successor after
successful reference lowering. -/
theorem lowered_terminator_cfg_edge {f : ssa.SsaFunction} {base pc : Nat}
    {entry : List ssa.ValId} {resolve : ssa.FuncId → Option Nat} {link : Link}
    {source : ssa.SsaTerm} {actual : Term} {target : ssa.BlockId}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual)
    (member : target ∈ termTargets source) :
    ∃ writes, (blockPc f base target.val, writes) ∈ controlSuccessors pc [] actual := by
  cases source <;> simp only [CoreToFullSsa.term] at lowered
  all_goals try solve | simp [termTargets] at member
  all_goals try solve | cases lowered
  case Jump destination args =>
    have same : target = destination := List.mem_singleton.mp member
    subst destination
    obtain ⟨edge, compiled, equal⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj equal
    obtain ⟨_, _, address, _⟩ := reference_edge_target compiled
    exact ⟨_, by rw [← address]; exact List.mem_cons_self⟩
  case Branch cond yes ys no ns =>
    obtain ⟨left, leftAt, rest⟩ := Option.bind_eq_some_iff.mp lowered
    obtain ⟨right, rightAt, equal⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj equal
    simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · obtain ⟨_, _, address, _⟩ := reference_edge_target leftAt
      exact ⟨_, by rw [← address]; exact List.mem_cons_self⟩
    · obtain ⟨_, _, address, _⟩ := reference_edge_target rightAt
      exact ⟨_, by rw [← address]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- The local CFG successors of a lowered block with no exception handlers. -/
def referenceSuccessors (pc : Nat) : Block → List (Nat × List Nat)
  | .prim body => primitiveSuccessors pc [] body
  | .control term => controlSuccessors pc [] term
  | .ext body => extSuccessors pc [] body

private def fromContinuation (f : ssa.SsaFunction) (base : Nat) :
    Option ssa.BlockId → Option (Option Nat)
  | none => some none
  | some target => do
    let block ← f.blocks.val[target.val]?
    if block.params.val.isEmpty then some (some (blockPc f base target.val)) else none

/-- The source positions represented by an instruction step. -/
def LocalInstructionEdge (f : ssa.SsaFunction) (base pc next : Nat)
    (failure : Option ssa.BlockId) : Prop :=
  next = pc + 1 ∨
    ∃ target, failure = some target ∧ target.val < f.blocks.val.length ∧
      next = blockPc f base target.val

/-- Successful instruction edges write the translated SSA destinations.
A failure edge enters its handler without defining those destinations. -/
def LocalInstructionTransfer (f : ssa.SsaFunction) (base pc next : Nat)
    (writes destinations : List Nat) (failure : Option ssa.BlockId) : Prop :=
  (next = pc + 1 ∧ writes = destinations) ∨
    ∃ target, failure = some target ∧ target.val < f.blocks.val.length ∧
      next = blockPc f base target.val ∧ writes = [] ∧
      ∀ block, f.blocks.val[target.val]? = some block → block.params.val = []

private theorem linear_transfer {pc next : Nat} {slotList writes : List Nat}
    (takes : (next, writes) ∈ [(pc + 1, slotList)]) : next = pc + 1 ∧ writes = slotList := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at takes
  exact takes

private theorem primitive_local_edge {f : ssa.SsaFunction}
    {base pc next : Nat} {op : Prim} {args : List Operand} {slots writes : List Nat}
    {failure : Option ssa.BlockId} {actual : Block}
    (lowered : (do
      let exit ← fromContinuation f base failure
      some (.prim ⟨op, args, slots, exit⟩ : Block)) = some actual)
    (takes : (next, writes) ∈ referenceSuccessors pc actual) :
    LocalInstructionTransfer f base pc next writes slots failure := by
  cases failure with
  | none =>
    change some (.prim ⟨op, args, slots, none⟩) = some actual at lowered
    cases Option.some.inj lowered
    exact .inl (linear_transfer takes)
  | some target =>
    simp only [fromContinuation] at lowered
    cases found : f.blocks.val[target.val]? with
    | none => rw [found] at lowered; cases lowered
    | some block =>
      rw [found] at lowered
      change Option.bind
        (if block.params.val.isEmpty then some (some (blockPc f base target.val)) else none)
        (fun exit => some (.prim ⟨op, args, slots, exit⟩ : Block)) = some actual at lowered
      by_cases empty : block.params.val.isEmpty = true
      · rw [ite_eq_left empty] at lowered
        change some (.prim ⟨op, args, slots, some (blockPc f base target.val)⟩) = some actual at lowered
        cases Option.some.inj lowered
        simp only [referenceSuccessors, primitiveSuccessors, List.mem_cons, List.mem_nil_iff,
          or_false, Prod.mk.injEq] at takes
        rcases takes with linear | ⟨nextPc, unchanged⟩
        · exact .inl linear
        · refine .inr ⟨target, rfl, (List.getElem?_eq_some_iff.mp found).1, nextPc, unchanged, ?_⟩
          intro row placed
          cases Option.some.inj (found.symm.trans placed)
          exact List.isEmpty_iff.mp empty
      · rw [ite_eq_right empty] at lowered
        cases lowered


private theorem lowered_division_edge {f : ssa.SsaFunction}
    {base pc next : Nat} {entry : List ssa.ValId}
    {dst lhs rhs : ssa.ValId} {fail : ssa.BlockId} {remainder : Bool}
    {actual : Block} {writes : List Nat}
    (lowered : (do
      let raw ← match f.val_types.val[dst.val]?, f.val_types.val[lhs.val]?,
          f.val_types.val[rhs.val]? with
        | some .Term, some .Term, some .Term => some false
        | some .I64, some .I64, some .I64 => some true
        | _, _, _ => none
      let exit ← fromContinuation f base (some fail)
      let op := if remainder then Prim.intRem raw else Prim.intDiv raw
      some (.prim ⟨op, [operand entry lhs, operand entry rhs],
        [CoreToFullSsa.slot entry dst], exit⟩ : Block)) = some actual)
    (takes : (next, writes) ∈ referenceSuccessors pc actual) :
    LocalInstructionTransfer f base pc next writes [CoreToFullSsa.slot entry dst] (some fail) := by
  dsimp only at lowered
  split at lowered
  · exact primitive_local_edge lowered takes
  · exact primitive_local_edge lowered takes
  · cases lowered

/-- A translated instruction's intra-function edge is a fallthrough or the
entry of its original explicit failure target. -/
theorem lowered_instruction_transfer {f : ssa.SsaFunction} {base pc next : Nat}
    {entry : List ssa.ValId} {link : Link} {source : ssa.SsaInstr} {actual : Block}
    {writes : List Nat}
    (lowered : CoreToFullSsa.instr f base entry source link = some actual)
    (takes : (next, writes) ∈ referenceSuccessors pc actual) :
    LocalInstructionTransfer f base pc next writes
      ((verifierDestinations source).map (CoreToFullSsa.slot entry)) (edgeOf source) := by
  cases source <;> simp only [CoreToFullSsa.instr, edgeOf, verifierDestinations, List.map_cons, List.map_nil] at lowered ⊢
  all_goals try (change (none : Option Block) = some actual at lowered; cases lowered)
  all_goals try (cases lowered; exact .inl (linear_transfer takes))
  case UnboxI64 dst src fail =>
    exact primitive_local_edge lowered takes
  case Add dst lhs rhs fail =>
    exact primitive_local_edge lowered takes
  case Sub dst lhs rhs fail =>
    exact primitive_local_edge lowered takes
  case Mul dst lhs rhs fail =>
    exact primitive_local_edge lowered takes
  case IntDiv dst lhs rhs fail =>
    exact lowered_division_edge (remainder := false) lowered takes
  case IntRem dst lhs rhs fail =>
    exact lowered_division_edge (remainder := true) lowered takes
  case ConstSmall dst n =>
    let scalar := match f.val_types.val[dst.val]? with
      | some .Term => some (FullVal.int n.val)
      | some .I64 => some (.i64 (Int64.ofInt n.val))
      | some .Bool => if n.val = 0 then some (.bool false) else if n.val = 1 then some (.bool true) else none
      | _ => none
    change (do
      let val ← scalar
      some (.prim ⟨.move, [.constant val], [CoreToFullSsa.slot entry dst], none⟩ : Block)) =
      some actual at lowered
    cases atValue : scalar with
    | none => rw [atValue] at lowered; cases lowered
    | some val =>
      rw [atValue] at lowered
      change some (.prim ⟨.move, [.constant val], [CoreToFullSsa.slot entry dst], none⟩) =
        some actual at lowered
      cases Option.some.inj lowered
      exact .inl (linear_transfer takes)
  case ConstLiteral dst id =>
    change (do
      let ty ← f.val_types.val[dst.val]?
      match ty with
      | .Term => do
        let val ← link.literal id.val
        some (.prim ⟨.move, [.constant val], [CoreToFullSsa.slot entry dst], none⟩ : Block)
      | _ => none) = some actual at lowered
    cases typed : f.val_types.val[dst.val]? with
    | none => rw [typed] at lowered; cases lowered
    | some ty =>
      rw [typed] at lowered
      cases ty <;> try (change (none : Option Block) = some actual at lowered; cases lowered)
      change (do
        let val ← link.literal id.val
        some (.prim ⟨.move, [.constant val], [CoreToFullSsa.slot entry dst], none⟩ : Block)) =
          some actual at lowered
      cases atValue : link.literal id.val with
      | none => rw [atValue] at lowered; cases lowered
      | some val =>
        rw [atValue] at lowered
        change some (.prim ⟨.move, [.constant val], [CoreToFullSsa.slot entry dst], none⟩) =
          some actual at lowered
        cases Option.some.inj lowered
        exact .inl (linear_transfer takes)
  case ConstFloatBits dst bits =>
    change (match f.val_types.val[dst.val]? with
      | some .Term => some (.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))],
          [CoreToFullSsa.slot entry dst], none⟩ : Block)
      | some .F64 => some (.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))],
          [CoreToFullSsa.slot entry dst], none⟩)
      | _ => none) = some actual at lowered
    split at lowered
    · cases Option.some.inj lowered
      exact .inl (linear_transfer takes)
    · cases Option.some.inj lowered
      exact .inl (linear_transfer takes)
    · cases lowered
  case CmpEq dst lhs rhs =>
    split at lowered
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
      exact .inl (linear_transfer takes)
    · cases lowered
  case CmpLt dst lhs rhs =>
    split at lowered
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
      exact .inl (linear_transfer takes)
    · cases lowered
  case Prim dsts op args fail =>
    cases op <;> cases fail
    case Bif.none =>
      cases destinations : dsts.val with
      | nil => simp [destinations] at lowered
      | cons dst rest =>
        cases rest with
        | nil =>
          simp only [destinations] at lowered ⊢
          cases Option.some.inj lowered
          exact .inl (linear_transfer takes)
        | cons other rest => simp [destinations] at lowered
    all_goals try (cases ‹ssa.TypeTest›)
    all_goals simp only [CoreToFullSsa.prim] at lowered
    all_goals first | contradiction | exact primitive_local_edge lowered takes
  case MakeFun dst id free =>
    cases atCallee : link.callee id with
    | none => rw [atCallee] at lowered; cases lowered
    | some loc =>
      obtain ⟨fn, address⟩ := loc
      rw [atCallee] at lowered
      change (do
        let fnEntry ← link.funs fn.mod_atom.val (link.closureKey fn.mod_atom.val id.val)
        if fnEntry.signature.captures = free.val.length then
          some (.prim ⟨.makeFun (.local fn.mod_atom.val (link.closureKey fn.mod_atom.val id.val) fnEntry.signature.arity),
            free.val.map (operand entry), [CoreToFullSsa.slot entry dst], none⟩ : Block)
        else none) = some actual at lowered
      cases atEntry : link.funs fn.mod_atom.val (link.closureKey fn.mod_atom.val id.val) with
      | none => rw [atEntry] at lowered; cases lowered
      | some known =>
        rw [atEntry] at lowered
        change (if known.signature.captures = free.val.length then _ else none) =
          some actual at lowered
        split at lowered
        · cases Option.some.inj lowered
          exact .inl (linear_transfer takes)
        · cases lowered
  case CallBif dst modAtom funAtom args fail =>
    cases fail <;> cases lowered
    exact .inl (linear_transfer takes)
  case CallApply dst modId funId args fail =>
    cases fail <;> cases lowered
    exact .inl (linear_transfer takes)
  case CallFun dst funId args fail =>
    cases fail <;> cases lowered
    exact .inl (linear_transfer takes)
  case CallDirect dsts id args fail =>
    cases fail with
    | some _ => cases lowered
    | none =>
      let mode := CallMode.keepMany (dsts.val.map (CoreToFullSsa.slot entry))
      change (linkedCall f entry link id args.val mode).map Block.control = some actual at lowered
      cases result : linkedCall f entry link id args.val mode with
      | none => rw [result] at lowered; cases lowered
      | some term =>
        rw [result] at lowered
        change some (.control term) = some actual at lowered
        cases Option.some.inj lowered
        change (next, writes) ∈ controlSuccessors pc [] term at takes
        rw [linked_call_successors result pc] at takes
        exact .inl (linear_transfer takes)

private theorem primitive_cfg_edges {f : ssa.SsaFunction} {base pc : Nat}
    {op : Prim} {args : List Operand} {slots : List Nat}
    {failure : Option ssa.BlockId} {actual : Block}
    (lowered : (do
      let exit ← fromContinuation f base failure
      some (.prim ⟨op, args, slots, exit⟩ : Block)) = some actual) :
    (pc + 1, slots) ∈ referenceSuccessors pc actual ∧
      ∀ destination, failure = some destination →
        (blockPc f base destination.val, []) ∈ referenceSuccessors pc actual := by
  obtain ⟨exit, translated, formed⟩ := Option.bind_eq_some_iff.mp lowered
  cases Option.some.inj formed
  refine ⟨List.mem_cons_self, ?_⟩
  intro destination equality
  subst failure
  unfold fromContinuation at translated
  obtain ⟨block, _, checked⟩ := Option.bind_eq_some_iff.mp translated
  split at checked
  · cases Option.some.inj checked
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · cases checked

private theorem lowered_division_cfg_edges {f : ssa.SsaFunction}
    {base pc : Nat} {entry : List ssa.ValId}
    {dst lhs rhs : ssa.ValId} {fail : ssa.BlockId} {remainder : Bool}
    {actual : Block}
    (lowered : (do
      let raw ← match f.val_types.val[dst.val]?, f.val_types.val[lhs.val]?,
          f.val_types.val[rhs.val]? with
        | some .Term, some .Term, some .Term => some false
        | some .I64, some .I64, some .I64 => some true
        | _, _, _ => none
      let exit ← fromContinuation f base (some fail)
      let op := if remainder then Prim.intRem raw else Prim.intDiv raw
      some (.prim ⟨op, [operand entry lhs, operand entry rhs],
        [CoreToFullSsa.slot entry dst], exit⟩ : Block)) = some actual)
    : (pc + 1, [CoreToFullSsa.slot entry dst]) ∈ referenceSuccessors pc actual ∧
      ∀ destination, some fail = some destination →
        (blockPc f base destination.val, []) ∈ referenceSuccessors pc actual := by
  dsimp only at lowered
  split at lowered
  · exact primitive_cfg_edges lowered
  · exact primitive_cfg_edges lowered
  · cases lowered

/-- The reference CFG contains the fallthrough and any explicit failure
edge of each successfully lowered instruction. -/
theorem lowered_instruction_cfg_edges {f : ssa.SsaFunction} {base pc : Nat}
    {entry : List ssa.ValId} {link : Link} {source : ssa.SsaInstr} {actual : Block}
    (lowered : CoreToFullSsa.instr f base entry source link = some actual) :
    (pc + 1, (verifierDestinations source).map (CoreToFullSsa.slot entry)) ∈
      referenceSuccessors pc actual ∧
      ∀ destination, edgeOf source = some destination →
        (blockPc f base destination.val, []) ∈ referenceSuccessors pc actual := by
  cases source <;> simp only [CoreToFullSsa.instr, edgeOf, verifierDestinations, List.map_cons, List.map_nil] at lowered ⊢
  all_goals try (change (none : Option Block) = some actual at lowered; cases lowered)
  all_goals try (cases lowered; exact ⟨List.mem_cons_self, by simp⟩)
  case UnboxI64 dst src fail =>
    exact primitive_cfg_edges lowered
  case Add dst lhs rhs fail =>
    exact primitive_cfg_edges lowered
  case Sub dst lhs rhs fail =>
    exact primitive_cfg_edges lowered
  case Mul dst lhs rhs fail =>
    exact primitive_cfg_edges lowered
  case IntDiv dst lhs rhs fail =>
    exact lowered_division_cfg_edges (remainder := false) lowered
  case IntRem dst lhs rhs fail =>
    exact lowered_division_cfg_edges (remainder := true) lowered
  case ConstSmall dst n =>
    let scalar := match f.val_types.val[dst.val]? with
      | some .Term => some (FullVal.int n.val)
      | some .I64 => some (.i64 (Int64.ofInt n.val))
      | some .Bool => if n.val = 0 then some (.bool false) else if n.val = 1 then some (.bool true) else none
      | _ => none
    change (do
      let val ← scalar
      some (.prim ⟨.move, [.constant val], [CoreToFullSsa.slot entry dst], none⟩ : Block)) =
      some actual at lowered
    cases atValue : scalar with
    | none => rw [atValue] at lowered; cases lowered
    | some val =>
      rw [atValue] at lowered
      change some (.prim ⟨.move, [.constant val], [CoreToFullSsa.slot entry dst], none⟩) =
        some actual at lowered
      cases Option.some.inj lowered
      exact ⟨List.mem_cons_self, by simp⟩
  case ConstLiteral dst id =>
    change (do
      let ty ← f.val_types.val[dst.val]?
      match ty with
      | .Term => do
        let val ← link.literal id.val
        some (.prim ⟨.move, [.constant val], [CoreToFullSsa.slot entry dst], none⟩ : Block)
      | _ => none) = some actual at lowered
    cases typed : f.val_types.val[dst.val]? with
    | none => rw [typed] at lowered; cases lowered
    | some ty =>
      rw [typed] at lowered
      cases ty <;> try (change (none : Option Block) = some actual at lowered; cases lowered)
      change (do
        let val ← link.literal id.val
        some (.prim ⟨.move, [.constant val], [CoreToFullSsa.slot entry dst], none⟩ : Block)) =
          some actual at lowered
      cases atValue : link.literal id.val with
      | none => rw [atValue] at lowered; cases lowered
      | some val =>
        rw [atValue] at lowered
        change some (.prim ⟨.move, [.constant val], [CoreToFullSsa.slot entry dst], none⟩) =
          some actual at lowered
        cases Option.some.inj lowered
        exact ⟨List.mem_cons_self, by simp⟩
  case ConstFloatBits dst bits =>
    change (match f.val_types.val[dst.val]? with
      | some .Term => some (.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))],
          [CoreToFullSsa.slot entry dst], none⟩ : Block)
      | some .F64 => some (.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))],
          [CoreToFullSsa.slot entry dst], none⟩)
      | _ => none) = some actual at lowered
    split at lowered
    · cases Option.some.inj lowered
      exact ⟨List.mem_cons_self, by simp⟩
    · cases Option.some.inj lowered
      exact ⟨List.mem_cons_self, by simp⟩
    · cases lowered
  case CmpEq dst lhs rhs =>
    split at lowered
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
      exact ⟨List.mem_cons_self, by simp⟩
    · cases lowered
  case CmpLt dst lhs rhs =>
    split at lowered
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp lowered
      exact ⟨List.mem_cons_self, by simp⟩
    · cases lowered
  case Prim dsts op args fail =>
    cases op <;> cases fail
    case Bif.none =>
      cases destinations : dsts.val with
      | nil => simp [destinations] at lowered
      | cons dst rest =>
        cases rest with
        | nil =>
          simp only [destinations] at lowered ⊢
          cases Option.some.inj lowered
          exact ⟨List.mem_cons_self, by simp⟩
        | cons other rest => simp [destinations] at lowered
    all_goals try (cases ‹ssa.TypeTest›)
    all_goals simp only [CoreToFullSsa.prim] at lowered
    all_goals first | contradiction | exact primitive_cfg_edges lowered
  case MakeFun dst id free =>
    cases atCallee : link.callee id with
    | none => rw [atCallee] at lowered; cases lowered
    | some loc =>
      obtain ⟨fn, address⟩ := loc
      rw [atCallee] at lowered
      change (do
        let fnEntry ← link.funs fn.mod_atom.val (link.closureKey fn.mod_atom.val id.val)
        if fnEntry.signature.captures = free.val.length then
          some (.prim ⟨.makeFun (.local fn.mod_atom.val (link.closureKey fn.mod_atom.val id.val) fnEntry.signature.arity),
            free.val.map (operand entry), [CoreToFullSsa.slot entry dst], none⟩ : Block)
        else none) = some actual at lowered
      cases atEntry : link.funs fn.mod_atom.val (link.closureKey fn.mod_atom.val id.val) with
      | none => rw [atEntry] at lowered; cases lowered
      | some known =>
        rw [atEntry] at lowered
        change (if known.signature.captures = free.val.length then _ else none) =
          some actual at lowered
        split at lowered
        · cases Option.some.inj lowered
          exact ⟨List.mem_cons_self, by simp⟩
        · cases lowered
  case CallBif dst modAtom funAtom args fail =>
    cases fail <;> cases lowered
    exact ⟨List.mem_cons_self, by simp⟩
  case CallApply dst modId funId args fail =>
    cases fail <;> cases lowered
    exact ⟨List.mem_cons_self, by simp⟩
  case CallFun dst funId args fail =>
    cases fail <;> cases lowered
    exact ⟨List.mem_cons_self, by simp⟩
  case CallDirect dsts id args fail =>
    cases fail with
    | some _ => cases lowered
    | none =>
      let mode := CallMode.keepMany (dsts.val.map (CoreToFullSsa.slot entry))
      change (linkedCall f entry link id args.val mode).map Block.control = some actual at lowered
      cases result : linkedCall f entry link id args.val mode with
      | none => rw [result] at lowered; cases lowered
      | some term =>
        rw [result] at lowered
        change some (.control term) = some actual at lowered
        cases Option.some.inj lowered
        constructor
        · change _ ∈ controlSuccessors pc [] term
          rw [linked_call_successors result pc]
          exact List.mem_cons_self
        · simp

theorem lowered_instruction_successor {f : ssa.SsaFunction} {base pc next : Nat}
    {entry : List ssa.ValId} {link : Link} {source : ssa.SsaInstr} {actual : Block}
    {writes : List Nat}
    (lowered : CoreToFullSsa.instr f base entry source link = some actual)
    (takes : (next, writes) ∈ referenceSuccessors pc actual) :
    LocalInstructionEdge f base pc next (edgeOf source) := by
  rcases lowered_instruction_transfer lowered takes with ⟨linear, _⟩ | ⟨target, side, inside, atTarget, _, _⟩
  · exact .inl linear
  · exact .inr ⟨target, side, inside, atTarget⟩

end BeamcProofs.Opt.FullPassSound.Gvn
