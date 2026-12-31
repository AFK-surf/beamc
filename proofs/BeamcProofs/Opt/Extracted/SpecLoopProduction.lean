import BeamcProofs.Opt.Extracted.SpecLoopCandidates
import BeamcProofs.Opt.Extracted.SpecLoopGuards
import BeamcProofs.Opt.Extracted.SpecLoopResume

namespace BeamcProofs.Opt.Extracted.SpecLoop

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open Specret (Blocks Instructions Values read_row open_row written_row)
open MergeBlocks (clone_vals)

structure Preparation (p prepared : ssa.SsaProgram) (fi h : Usize) (facts known : opt.facts.Facts) where
  source : ssa.SsaFunction
  sourceAt : p.functions.val[fi.val]? = some source
  graph : opt.cfg.Cfg
  built : opt.cfg.build source = ok graph
  loops : opt.cfg.Loops
  natural : opt.cfg.natural_loops source graph = ok loops
  index : Usize
  header : U32
  atHeader : loops.headers.val[index.val]? = some header
  headerValue : UScalar.cast .Usize header = h
  body : opt.util.BitSet
  clonedBody : opt.util.BitSet
  atBody : loops.bodies.val[index.val]? = some clonedBody
  cloneBody : opt.util.BitSet.Insts.CoreCloneClone.clone clonedBody = ok body
  replayable : opt.spec.spec_one_loop1 body true source 0#usize = ok true
  preheader : Option Usize
  preparedBy : opt.licm.preheader p fi facts h body = ok (preheader, prepared, known)

abbrev Edit := opt.facts.Facts × ssa.FuncId × U32 × U32 × U16 × ssa.CallConv ×
  alloc.vec.Vec ssa.ValType × alloc.vec.Vec ssa.ValType × Blocks × alloc.vec.Vec ssa.ValType

def Edit.function : Edit → ssa.SsaFunction
  | (_, id, modAtom, funAtom, arity, conv, params, rets, blocks, types) =>
    ⟨id, modAtom, funAtom, arity, conv, params, rets, blocks, types⟩

def Edit.rewind (edit : Edit) (fi h : Usize) (restore : Values) (deopt : U32) : Result Edit :=
  let (facts, id, modAtom, funAtom, arity, conv, params, rets, blocks, types) := edit
  opt.spec.spec_one_loop19 fi facts h restore 0#usize id modAtom funAtom arity conv params rets blocks types deopt

def Edit.recover (edit : Edit) (fi : Usize) (contexts : alloc.vec.Vec Usize)
    (deopt failure : U32) : Result Edit :=
  let (facts, id, modAtom, funAtom, arity, conv, params, rets, blocks, types) := edit
  opt.spec.spec_one_loop20 fi facts 0#usize contexts id modAtom funAtom arity conv params rets blocks types deopt failure

structure Version (prepared target : ssa.SsaProgram) (fi h worker : Usize)
    (body : opt.util.BitSet) (preheader : Option Usize) (known updated : opt.facts.Facts) where
  ph : Usize
  preheaderFound : preheader = some ph
  source : ssa.SsaFunction
  sourceAt : prepared.functions.val[fi.val]? = some source
  graph : opt.cfg.Cfg
  built : opt.cfg.build source = ok graph
  region : opt.util.BitSet
  reachable : opt.spec.reach_from graph h source.blocks.len = ok region
  cost : Usize
  regionCheck : opt.spec.spec_one_loop2 h source.blocks source.blocks.len graph region 0#usize 0#usize false =
    ok (cost, false)
  withinLimit : cost ≤ opt.spec.SPEC_MAX_REGION_INSTRS
  outside : opt.util.BitSet.contains region ph = ok false
  entry : ssa.SsaBlock
  entryAt : source.blocks.val[ph.val]? = some entry
  label : ssa.BlockId
  entryArgs : Values
  jump : entry.term = .Jump label entryArgs
  jumpToHeader : UScalar.cast .Usize label = h
  headerRow : ssa.SsaBlock
  headerAt : source.blocks.val[h.val]? = some headerRow
  defs : alloc.vec.Vec opt.cfg.DefSite
  edges : alloc.vec.Vec (alloc.vec.Vec (U32 × U32))
  restore : Values
  restorable : opt.spec.restorable_ctxs source defs.deref edges.deref body h = ok (some restore)
  contexts : alloc.vec.Vec Usize
  contextIndices : opt.spec.spec_one_loop12 h source.blocks restore 0#usize (alloc.vec.Vec.new Usize) = ok contexts
  selected : opt.util.BitSet
  kinds : alloc.vec.Vec opt.spec.Kind
  headerParam : opt.spec.spec_one_loop6 selected false headerRow.params 0#usize = ok true
  unproven : opt.spec.spec_one_loop7 fi known source.val_types.len kinds selected 0#usize false = ok true
  outer : Values
  withResume : ssa.SsaProgram
  afterResume : opt.facts.Facts
  buildResume : opt.spec.build_resume prepared fi known h region outer.deref contexts.deref =
    ok (worker, withResume, afterResume)
  deopt : U32
  failure : U32
  failureLabel : deopt + 1#u32 = ok failure
  shadow : Values
  reboxed : Instructions
  iteration : Values
  boxing : ResumeArguments selected headerRow.params shadow headerRow.params.val.length reboxed.val iteration.val
  iterationArgs : Values
  failureArgs : Values
  iterationCaptures : iterationArgs.val = iteration.val ++ outer.val
  failureCaptures : failureArgs.val = entryArgs.val ++ outer.val
  beforeGuard : ssa.SsaFunction
  recovery : Blocks
  recoveryRows : recovery.val = beforeGuard.blocks.val ++ [resumeTail worker deopt reboxed iterationArgs,
    resumeTail worker failure (alloc.vec.Vec.new ssa.SsaInstr) failureArgs]
  factsBeforeGuard : opt.facts.Facts
  checked : opt.util.BitSet
  guarded : Edit
  fastShadow : Values
  substitutions : alloc.vec.Vec (ssa.ValId × ssa.ValId)
  guardEdit : opt.spec.spec_one_loop15 fi factsBeforeGuard body ph defs edges source.val_types.len kinds selected
    0#usize checked beforeGuard.id beforeGuard.mod_atom beforeGuard.fun_atom beforeGuard.arity beforeGuard.conv
    beforeGuard.param_types beforeGuard.ret_types recovery beforeGuard.val_types shadow failure
    (alloc.vec.Vec.new (ssa.ValId × ssa.ValId)) =
    ok (guarded.1, guarded.function.id, guarded.function.mod_atom, guarded.function.fun_atom, guarded.function.arity,
      guarded.function.conv, guarded.function.param_types, guarded.function.ret_types, guarded.function.blocks,
      guarded.function.val_types, fastShadow, substitutions)
  rewired : Blocks
  edgeEdit : opt.spec.spec_one_loop16 body ph source.blocks.len 0#usize selected guarded.function.blocks fastShadow = ok rewired
  identity : Values
  identitySubst : opt.rewrite.identity_subst guarded.function.val_types.len = ok identity
  subst : Values
  assignedSubst : opt.spec.spec_one_loop17 substitutions identity 0#usize = ok subst
  firstBox : Usize
  fast : Edit
  fastRows : opt.spec.spec_one_loop18 fi guarded.1 body source.blocks.len 0#usize kinds selected firstBox
    guarded.function.id guarded.function.mod_atom guarded.function.fun_atom guarded.function.arity
    guarded.function.conv guarded.function.param_types guarded.function.ret_types rewired
    guarded.function.val_types fastShadow deopt subst = ok fast
  rewound : Edit
  rewind : fast.rewind fi h restore deopt = ok rewound
  recovered : Edit
  recover : rewound.recover fi contexts deopt failure = ok recovered
  finalFacts : recovered.1 = updated
  installed : target.functions.val = withResume.functions.val.set fi.val recovered.function
  installedAt : target.functions.val[fi.val]? = some recovered.function
  program : target = { withResume with functions := target.functions }

inductive Outcome (p : ssa.SsaProgram) (fi h : Usize) (facts : opt.facts.Facts) :
    Option Usize → ssa.SsaProgram → opt.facts.Facts → Prop where
  | unchanged : Outcome p fi h facts none p facts
  | prepared {q known} : Preparation p q fi h facts known → Outcome p fi h facts none q known
  | versioned {prepared q known updated worker} : (prep : Preparation p prepared fi h facts known) →
      Version prepared q fi h worker prep.body prep.preheader known updated →
      Outcome p fi h facts (some worker) q updated

set_option maxHeartbeats 2500000 in
theorem production_attempt {p q : ssa.SsaProgram} {fi h : Usize} {facts updated : opt.facts.Facts}
    {result : Option Usize}
    (run : opt.spec.spec_one p fi facts h = ok (result, q, updated)) :
    Outcome p fi h facts result q updated := by
  simp (config := { maxSteps := 150000 }) only [opt.spec.spec_one, clone_vals, lift, bind_ok] at run
  by_cases isEntry : h = 0#usize
  · rw [ite_eq_left isEntry] at run
    cases Result.ok_injective run
    exact .unchanged
  rw [ite_eq_right isEntry] at run
  obtain ⟨source, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨graph, built, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨loops, natural, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, index⟩, searched, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, picked⟩ := find_header searched
  change (if index = core.num.Usize.MAX then _ else _) = _ at run
  by_cases found : index = core.num.Usize.MAX
  · rw [ite_eq_left found] at run
    cases Result.ok_injective run
    exact .unchanged
  rw [ite_eq_right found] at run
  obtain ⟨header, headerAt, headerValue⟩ := picked.resolve_left found
  obtain ⟨clonedBody, atBody, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨body, cloned, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [read, bind_ok] at run
  obtain ⟨replayable, replayed, run⟩ := (bind_eq_ok _ _ _).mp run
  cases replayable <;> simp (config := { maxSteps := 150000 }) only [Bool.false_eq_true, ↓reduceIte] at run
  · cases Result.ok_injective run
    exact .unchanged
  obtain ⟨⟨preheader, prepared, known⟩, preparedBy, run⟩ := (bind_eq_ok _ _ _).mp run
  let prep : Preparation p prepared fi h facts known := ⟨source, read_row read, graph, built, loops, natural,
    index, header, headerAt, headerValue, body, clonedBody, read_row atBody, cloned, replayed, preheader, preparedBy⟩
  cases preheader with
  | none =>
    cases Result.ok_injective run
    exact .prepared prep
  | some ph =>
    obtain ⟨current, currentAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨newGraph, newBuilt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨region, reachable, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨cost, nested⟩, checkedRegion, run⟩ := (bind_eq_ok _ _ _).mp run
    change (if nested = true then _ else _) = _ at run
    cases nested <;> simp (config := { maxSteps := 150000 }) only [Bool.false_eq_true, ↓reduceIte] at run
    case true => cases Result.ok_injective run; exact .prepared prep
    by_cases beyond : opt.spec.SPEC_MAX_REGION_INSTRS < cost
    · rw [ite_eq_left beyond] at run
      cases Result.ok_injective run
      exact .prepared prep
    rw [ite_eq_right beyond] at run
    obtain ⟨inRegion, phInRegion, run⟩ := (bind_eq_ok _ _ _).mp run
    cases inRegion <;> simp (config := { maxSteps := 150000 }) only [Bool.false_eq_true, ↓reduceIte] at run
    case true => cases Result.ok_injective run; exact .prepared prep
    obtain ⟨defs, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨edges, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨restorable, restored, run⟩ := (bind_eq_ok _ _ _).mp run
    cases restorable with
    | none => cases Result.ok_injective run; exact .prepared prep
    | some restore =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨kinds, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨selected, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨headerRow, headerRead, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨hasParam, headerParam, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨hasUnproven, unproven, run⟩ := (bind_eq_ok _ _ _).mp run
      cases hasParam <;> simp (config := { maxSteps := 150000 }) only [Bool.false_eq_true, ↓reduceIte] at run
      case false => cases Result.ok_injective run; exact .prepared prep
      cases hasUnproven <;> simp (config := { maxSteps := 150000 }) only [Bool.false_eq_true, ↓reduceIte] at run
      case false => cases Result.ok_injective run; exact .prepared prep
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨checked, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨outer, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨entry, entryRead, run⟩ := (bind_eq_ok _ _ _).mp run
      cases entryTerm : entry.term <;> simp only [entryTerm] at run
      all_goals try solve | cases Result.ok_injective run; exact .prepared prep
      rename_i label entryArgs
      by_cases jumpToHeader : UScalar.cast .Usize label = h
      · rw [ite_eq_left jumpToHeader] at run
        obtain ⟨contexts, contextIndices, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨worker, withResume, afterResume⟩, buildResume, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨_, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨_, _, shadow⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨failure, failureLabel, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨guardFacts, firstBox, beforeGuard, code, iteration⟩, recoveryArgs, run⟩ :=
          (bind_eq_ok _ _ _).mp run
        obtain ⟨iterationArgs, appendedIteration, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, pushedDeopt, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨failureArgs, appendedEntry, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨recovery, pushedFailure, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨fx, id, modAtom, funAtom, arity, conv, params, rets, guardedBlocks, types, fastShadow, pairs⟩,
          guardEdit, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨rewired, edgeEdit, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨identity, identitySubst, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨subst, assignedSubst, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨fx₀, id₀, mod₀, fun₀, arity₀, conv₀, params₀, rets₀, fastBlocks, types₀⟩, fastRows, run⟩ :=
          (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨fx₁, id₁, mod₁, fun₁, arity₁, conv₁, params₁, rets₁, blocks₁, types₁⟩, rewind, run⟩ :=
          (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨fx₂, id₂, mod₂, fun₂, arity₂, conv₂, params₂, rets₂, blocks₂, types₂⟩, recover, run⟩ :=
          (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
        obtain ⟨rows, iterationCaptures, failureCaptures⟩ :=
          recovery_rows appendedIteration appendedEntry pushedDeopt pushedFailure
        refine .versioned prep {
          ph, preheaderFound := rfl
          source := current, sourceAt := read_row currentAt
          graph := newGraph, built := newBuilt, region, reachable
          cost, regionCheck := checkedRegion, withinLimit := le_of_not_gt beyond, outside := phInRegion
          entry, entryAt := read_row entryRead, label, entryArgs, jump := entryTerm, jumpToHeader
          headerRow, headerAt := read_row headerRead, defs, edges, restore, restorable := restored
          contexts, contextIndices, selected, kinds, headerParam, unproven, outer, withResume, afterResume, buildResume
          deopt := _, failure, failureLabel, shadow, reboxed := code, iteration
          boxing := recovery_arguments recoveryArgs
          iterationArgs, failureArgs
          iterationCaptures := by simpa only [deref_val] using iterationCaptures
          failureCaptures := by simpa only [deref_val] using failureCaptures
          recovery, recoveryRows := rows
          beforeGuard, factsBeforeGuard := guardFacts, checked
          guarded := (fx, id, modAtom, funAtom, arity, conv, params, rets, guardedBlocks, types)
          fastShadow, substitutions := pairs, guardEdit
          rewired, edgeEdit, identity, identitySubst, subst, assignedSubst, firstBox
          fast := (fx₀, id₀, mod₀, fun₀, arity₀, conv₀, params₀, rets₀, fastBlocks, types₀)
          fastRows
          rewound := (fx₁, id₁, mod₁, fun₁, arity₁, conv₁, params₁, rets₁, blocks₁, types₁)
          rewind
          recovered := (updated, id₂, mod₂, fun₂, arity₂, conv₂, params₂, rets₂, blocks₂, types₂)
          recover, finalFacts := rfl, installed := ?_, installedAt := written_row opened, program := rfl }
        obtain ⟨_, rfl⟩ := open_row opened
        exact alloc.vec.Vec.set_val_eq _ _ _
      · rw [ite_eq_right jumpToHeader] at run
        cases Result.ok_injective run
        exact .prepared prep

/-- The final function-table write keeps the freshly appended resume row
at the id used by the recovery tails. -/
theorem Version.installed_resume {prepared target : ssa.SsaProgram} {fi h worker : Usize}
    {body : opt.util.BitSet} {preheader : Option Usize} {known updated : opt.facts.Facts}
    (version : Version prepared target fi h worker body preheader known updated) :
    ∃ resume : Resume prepared version.withResume fi h worker version.region
        version.outer.deref version.contexts.deref,
      target.functions.val[worker.val]? = some resume.target := by
  obtain ⟨resume⟩ := build_resume_production version.buildResume
  refine ⟨resume, ?_⟩
  have inside := (List.getElem?_eq_some_iff.mp version.sourceAt).1
  have fresh : worker.val = prepared.functions.val.length := by simp [resume.freshWorker]
  rw [version.installed, List.getElem?_set_ne (by omega), resume.functions, fresh,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

end BeamcProofs.Opt.Extracted.SpecLoop
