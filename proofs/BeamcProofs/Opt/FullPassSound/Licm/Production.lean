import BeamcProofs.Opt.FullPassSound.Licm
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Extracted.TrivialPhisSteps

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private theorem preheader_none {p p' : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {header : Usize} {body : opt.util.BitSet}
    (out : opt.licm.preheader p fi fx header body = ok (none, p', fx')) :
    p' = p ∧ fx' = fx := by
  unfold opt.licm.preheader at out
  repeat' (rw [bind_eq_ok] at out; obtain ⟨_, _, out⟩ := out)
  split at out
  · cases Result.ok_injective out
    exact ⟨rfl, rfl⟩
  · dsimp only at out
    split at out
    · repeat' (rw [bind_eq_ok] at out; obtain ⟨_, _, out⟩ := out)
      split at out
      · have impossible := congrArg Prod.fst (Result.ok_injective out)
        cases impossible
      · split at out
        · cases Result.ok_injective out
          exact ⟨rfl, rfl⟩
        ·
          iterate 2
            rw [bind_eq_ok] at out
            obtain ⟨_, _, out⟩ := out
          rw [bind_eq_ok] at out
          obtain ⟨⟨_, _, params⟩, _, out⟩ := out
          change Std.bind (alloc.vec.Vec.index_mut _ _ _) _ = _ at out
          rw [bind_eq_ok] at out
          obtain ⟨⟨_, _⟩, _, out⟩ := out
          simp only [lift, bind_ok] at out
          change Std.bind (alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone params) _ = _ at out
          repeat' (rw [bind_eq_ok] at out; obtain ⟨_, _, out⟩ := out)
          have impossible := congrArg Prod.fst (Result.ok_injective out)
          cases impossible
    · split at out
      · cases Result.ok_injective out
        exact ⟨rfl, rfl⟩
      ·
        iterate 3
          rw [bind_eq_ok] at out
          obtain ⟨_, _, out⟩ := out
        rw [bind_eq_ok] at out
        obtain ⟨⟨_, _, params⟩, _, out⟩ := out
        change Std.bind (alloc.vec.Vec.index_mut _ _ _) _ = _ at out
        rw [bind_eq_ok] at out
        obtain ⟨⟨_, _⟩, _, out⟩ := out
        simp only [lift, bind_ok] at out
        change Std.bind (alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone params) _ = _ at out
        repeat' (rw [bind_eq_ok] at out; obtain ⟨_, _, out⟩ := out)
        have impossible := congrArg Prod.fst (Result.ok_injective out)
        cases impossible

abbrev CandidatePositions := alloc.vec.Vec (U32 × U32)

/-- The actual scan, started with an empty moved set for this round. -/
def scanCandidates (p : ssa.SsaProgram) (fi : Usize) (fx : opt.facts.Facts)
    (graph : opt.cfg.Cfg) (body : opt.util.BitSet) : Result CandidatePositions := do
  let f ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi
  let defs ← opt.cfg.def_sites f
  let moved ← opt.util.BitSet.new (alloc.vec.Vec.len f.val_types)
  let scanned ←
    opt.licm.licm_loop0_loop1 p.atom_table p.functions p.exports p.literals
      p.on_load p.records fi fx graph body defs moved (alloc.vec.Vec.new _) 0#usize
  ok scanned.2.2.2.2.2.2.2

/-- The three production traversals that take, compact and append the candidates. -/
def moveCandidates (f : ssa.SsaFunction) (ph : Usize) (body : opt.util.BitSet)
    (candidates : CandidatePositions) : Result (ssa.SsaFunction × U32) := do
  let taken ← opt.licm.licm_loop0_loop2 candidates f
    (alloc.vec.Vec.with_capacity ssa.SsaInstr (alloc.vec.Vec.len candidates)) 0#usize
  let compacted ← opt.licm.licm_loop0_loop3 body candidates taken.1 0#usize
  let appended ← opt.licm.licm_loop0_loop4 ph compacted.2.2.2.2.2.2.2.1 taken.2 0#usize
  let count ← lift (UScalar.cast .U32 (alloc.vec.Vec.len appended.2))
  let (id, modAtom, funAtom, arity, conv, params, rets, _, types) := compacted
  ok (⟨id, modAtom, funAtom, arity, conv, params, rets, appended.1, types⟩, count)

private theorem findLoop_sound {loops : opt.cfg.Loops} {header index : Usize}
    {headers : alloc.vec.Vec U32} {bodies : alloc.vec.Vec opt.util.BitSet} {depth : alloc.vec.Vec U32}
    (run : opt.licm.licm_loop0_loop0 loops header core.num.Usize.MAX 0#usize =
      ok (headers, bodies, depth, index)) :
    headers = loops.headers ∧ bodies = loops.bodies ∧ depth = loops.depth ∧
      (index = core.num.Usize.MAX ∨
        ∃ raw, loops.headers.val[index.val]? = some raw ∧ UScalar.cast .Usize raw = header) := by
  let valid (found : Usize) :=
    found = core.num.Usize.MAX ∨
      ∃ raw, loops.headers.val[found.val]? = some raw ∧ UScalar.cast .Usize raw = header
  unfold opt.licm.licm_loop0_loop0 at run
  refine Extracted.loop_partial _ (fun (found, _) => valid found)
    (fun (hs, bs, ds, found) =>
      hs = loops.headers ∧ bs = loops.bodies ∧ ds = loops.depth ∧ valid found)
    ?_ _ (.inl rfl) _ run
  rintro ⟨found, k⟩ earlier
  constructor
  · intro output done
    simp only [opt.licm.licm_loop0_loop0.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact ⟨rfl, rfl, rfl, earlier⟩
  · rintro ⟨picked, next⟩ step
    simp only [opt.licm.licm_loop0_loop0.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨value, atValue, step⟩ := step
    simp only [lift, bind_ok] at step
    split at step
    · rename_i same
      simp only [bind_ok, bind_eq_ok] at step
      obtain ⟨n, _, step⟩ := step
      cases ControlFlow.cont.inj (Result.ok_injective step)
      obtain ⟨bound, actual⟩ := vidx_ok _ _ _ atValue
      exact .inr ⟨value, List.getElem?_eq_some_iff.mpr ⟨bound, actual.symm⟩, same⟩
    · simp only [bind_ok, bind_eq_ok] at step
      obtain ⟨n, _, step⟩ := step
      cases ControlFlow.cont.inj (Result.ok_injective step)
      exact earlier

private theorem scan_keeps_graph {p : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {graph : opt.cfg.Cfg} {body defs moved candidates cursor}
    {succs preds rpo rpoIndex idom domPre domLast selected}
    (run : opt.licm.licm_loop0_loop1 p.atom_table p.functions p.exports p.literals p.on_load p.records
      fi fx graph body defs moved candidates cursor =
        ok (succs, preds, rpo, rpoIndex, idom, domPre, domLast, selected)) :
    (⟨succs, preds, rpo, rpoIndex, idom, domPre, domLast⟩ : opt.cfg.Cfg) = graph := by
  unfold opt.licm.licm_loop0_loop1 at run
  refine Extracted.loop_partial _ (fun _ => True)
    (fun (a, b, c, d, e, f, g, _) => (⟨a, b, c, d, e, f, g⟩ : opt.cfg.Cfg) = graph)
    ?_ _ trivial _ run
  rintro ⟨currentMarks, currentCandidates, currentRow⟩ _
  refine ⟨?_, fun _ _ => trivial⟩
  intro result done
  simp only [opt.licm.licm_loop0_loop1.body] at done
  split at done
  · simp only [bind_eq_ok, lift, bind_ok] at done
    obtain ⟨_, _, visit, _, done⟩ := done
    cases visit <;> simp [bind_eq_ok] at done
  · cases Result.ok_injective done
    cases graph
    rfl

/-- One successful production hoist, including the preheader creation and arena write. -/
structure HoistRound (fi : Usize) (p p' : ssa.SsaProgram) (fx fx' : opt.facts.Facts) where
  source : ssa.SsaFunction
  graph : opt.cfg.Cfg
  loops : opt.cfg.Loops
  loopIndex : Usize
  rawHeader : U32
  originalBody : opt.util.BitSet
  body : opt.util.BitSet
  header : Usize
  preheader : Usize
  candidates : CandidatePositions
  prepared : ssa.SsaProgram
  original : ssa.SsaFunction
  result : ssa.SsaFunction
  count : U32
  sourceRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
    p.functions fi = ok source
  built : opt.cfg.build source = ok graph
  natural : opt.cfg.natural_loops source graph = ok loops
  headerAt : loops.headers.val[loopIndex.val]? = some rawHeader
  headerValue : UScalar.cast .Usize rawHeader = header
  bodyAt : loops.bodies.val[loopIndex.val]? = some originalBody
  copied : opt.util.BitSet.Insts.CoreCloneClone.clone originalBody = ok body
  selected : scanCandidates p fi fx graph body = ok candidates
  hasCandidates : alloc.vec.Vec.is_empty candidates = ok false
  prepare : opt.licm.preheader p fi fx header body = ok (some preheader, prepared, fx')
  functionAt : prepared.functions.val[fi.val]? = some original
  move : moveCandidates original preheader body candidates = ok (result, count)
  output : p' = { prepared with functions := prepared.functions.set fi result }

/-- The successful rounds in the order used by the extracted outer loop. -/
inductive HoistRounds (fi : Usize) (p : ssa.SsaProgram) (fx : opt.facts.Facts) :
    ssa.SsaProgram → opt.facts.Facts → Prop
  | start : HoistRounds fi p fx p fx
  | trivialPhis {before beforeFacts} {f out : ssa.SsaFunction}
      (earlier : HoistRounds fi p fx before beforeFacts)
      (sourceAt : before.functions.val[fi.val]? = some f)
      (step : Extracted.TrivialPhis.Step f beforeFacts fi out) :
      HoistRounds fi p fx { before with functions := before.functions.set fi out } beforeFacts
  | hoist {before after beforeFacts afterFacts}
      (earlier : HoistRounds fi p fx before beforeFacts)
      (round : HoistRound fi before after beforeFacts afterFacts) :
      HoistRounds fi p fx after afterFacts

private abbrev LoopState :=
  ssa.SsaProgram × opt.facts.Facts × opt.cfg.Cfg × alloc.vec.Vec U32 ×
    alloc.vec.Vec opt.util.BitSet × alloc.vec.Vec U32 × U32 × Bool × Usize

private def FreshGraph (fi : Usize) : LoopState → Prop
  | (p, _, graph, hs, bs, ds, _, dirty, _) =>
    dirty = false → ∃ f,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi = ok f ∧
      opt.cfg.build f = ok graph ∧
      opt.cfg.natural_loops f graph = ok ⟨hs, bs, ds⟩

private theorem loop_round {fi : Usize} {headers : alloc.vec.Vec U32}
    (current : LoopState) (fresh : FreshGraph fi current)
    (flow : ControlFlow LoopState (U32 × ssa.SsaProgram × opt.facts.Facts))
    (step : (fun (p, fx, g, hs, bs, ds, count, dirty, k) =>
      opt.licm.licm_loop0.body fi headers p fx g hs bs ds count dirty k) current = ok flow) :
    match flow with
    | .done output => output.2.1 = current.1 ∧ output.2.2 = current.2.1
    | .cont next => FreshGraph fi next ∧
      ((next.1 = current.1 ∧ next.2.1 = current.2.1) ∨
        Nonempty (HoistRound fi current.1 next.1 current.2.1 next.2.1)) := by
  rcases current with ⟨p, fx, graph, hs, bs, ds, count, dirty, k⟩
  simp only [opt.licm.licm_loop0.body] at step
  split at step
  swap
  · cases Result.ok_injective step
    exact ⟨rfl, rfl⟩
  rw [bind_eq_ok] at step
  obtain ⟨k', _, step⟩ := step
  rw [bind_eq_ok] at step
  obtain ⟨rawHeader, _, step⟩ := step
  simp only [lift, bind_ok] at step
  rw [bind_eq_ok] at step
  obtain ⟨⟨p₁, graph', loops, dirty'⟩, refreshed, step⟩ := step
  have refreshedGraph : p₁ = p ∧ ∃ source,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi = ok source ∧
      opt.cfg.build source = ok graph' ∧ opt.cfg.natural_loops source graph' = ok loops := by
    cases dirty
    · simp only [Bool.false_eq_true, ite_false] at refreshed
      have returned := Result.ok_injective refreshed
      have sameP : p = p₁ := congrArg Prod.fst returned
      have sameG : graph = graph' := congrArg (fun result => result.2.1) returned
      have sameLoop : (⟨hs, bs, ds⟩ : opt.cfg.Loops) = loops :=
        congrArg (fun result => result.2.2.1) returned
      obtain ⟨f, read, built, natural⟩ := fresh rfl
      exact ⟨sameP.symm, f, read, built.trans (congrArg ok sameG),
        by rw [← sameG, ← sameLoop]; exact natural⟩
    · simp only [ite_true, bind_eq_ok] at refreshed
      obtain ⟨f, read, g, built, ls, natural, refreshed⟩ := refreshed
      have returned := Result.ok_injective refreshed
      have sameP : p = p₁ := congrArg Prod.fst returned
      have sameG : g = graph' := congrArg (fun result => result.2.1) returned
      have sameLoop : ls = loops := congrArg (fun result => result.2.2.1) returned
      exact ⟨sameP.symm, f, read, built.trans (congrArg ok sameG),
        by rw [← sameG, ← sameLoop]; exact natural⟩
  obtain ⟨sameProgram, source, sourceRead, built, natural⟩ := refreshedGraph
  subst p₁
  change Std.bind
    (opt.licm.licm_loop0_loop0 loops (UScalar.cast .Usize rawHeader) core.num.Usize.MAX 0#usize)
      _ = _ at step
  rw [bind_eq_ok] at step
  obtain ⟨⟨hs', bs', ds', loopIndex⟩, searched, step⟩ := step
  obtain ⟨sameHeaders, sameBodies, sameDepth, choice⟩ := findLoop_sound searched
  have atGraph {scan : opt.cfg.Cfg} (same : scan = graph') (next : Usize) :
      FreshGraph fi (p, fx, scan, hs', bs', ds', count, dirty', next) := by
    intro _
    subst scan
    refine ⟨source, sourceRead, built, ?_⟩
    rw [sameHeaders, sameBodies, sameDepth]
    cases loops
    exact natural
  change (if (loopIndex != core.num.Usize.MAX) = true
      then _
      else ok (cont (p, fx, graph', hs', bs', ds', count, dirty', k'))) = ok flow at step
  split at step
  swap
  · cases Result.ok_injective step
    exact ⟨atGraph rfl _, Or.inl ⟨rfl, rfl⟩⟩
  rename_i found
  obtain ⟨raw, headerAt, headerVal⟩ := choice.resolve_left (by
    intro same
    simp [same] at found)
  rw [bind_eq_ok] at step
  obtain ⟨originalBody, readBody, step⟩ := step
  rw [bind_eq_ok] at step
  obtain ⟨body, copied, step⟩ := step
  obtain ⟨bound, located⟩ := vidx_ok _ _ _ readBody
  have bodyAt : loops.bodies.val[loopIndex.val]? = some originalBody := by
    rw [← sameBodies]
    exact List.getElem?_eq_some_iff.mpr ⟨bound, located.symm⟩
  rw [bind_eq_ok] at step
  obtain ⟨f, functionRead, step⟩ := step
  rw [bind_eq_ok] at step
  obtain ⟨defs, defRead, step⟩ := step
  rw [bind_eq_ok] at step
  obtain ⟨moved, movedInit, step⟩ := step
  rw [bind_eq_ok] at step
  obtain ⟨⟨succs, preds, rpo, rpoIndex, idom, domPre, domLast, candidates⟩, scanned, step⟩ := step
  let scannedGraph : opt.cfg.Cfg := ⟨succs, preds, rpo, rpoIndex, idom, domPre, domLast⟩
  have unchangedGraph : scannedGraph = graph' := scan_keeps_graph (p := p) scanned
  change Std.bind (alloc.vec.Vec.is_empty candidates) _ = _ at step
  rw [bind_eq_ok] at step
  obtain ⟨empty, emptiness, step⟩ := step
  cases empty
  · simp only [Bool.false_eq_true, ite_false] at step
    rw [bind_eq_ok] at step
    obtain ⟨⟨ph, prepared, preparedFacts⟩, preparedAt, step⟩ := step
    cases ph with
    | none =>
      change ok (cont (prepared, preparedFacts, scannedGraph, hs', bs', ds', count, dirty', k')) =
        ok flow at step
      obtain ⟨sameProgram, sameFacts⟩ := preheader_none preparedAt
      rw [sameProgram, sameFacts] at step
      cases Result.ok_injective step
      exact ⟨atGraph unchangedGraph _, Or.inl ⟨rfl, rfl⟩⟩
    | some ph =>
      change Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _)
        prepared.functions fi) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨before, put⟩, functionAt, step⟩ := step
      change Std.bind (opt.licm.licm_loop0_loop2 candidates before
        (alloc.vec.Vec.with_capacity _ (alloc.vec.Vec.len candidates)) 0#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨marked, taken⟩, takeAt, step⟩ := step
      change Std.bind (opt.licm.licm_loop0_loop3 body candidates marked 0#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨id, modAtom, funAtom, arity, conv, params, rets, blocks, types⟩, compactAt, step⟩ := step
      change Std.bind (opt.licm.licm_loop0_loop4 ph blocks taken 0#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨⟨blocks', taken'⟩, appendAt, step⟩ := step
      let extra := UScalar.cast .U32 (alloc.vec.Vec.len taken')
      change Std.bind (count + extra) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨hoisted, _, step⟩ := step
      let updated : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, params, rets, blocks', types⟩
      change ok (cont ({ prepared with functions := put updated }, preparedFacts, scannedGraph,
        hs', bs', ds', hoisted, true, k')) = ok flow at step
      obtain ⟨bounded, read, rfl⟩ := vidx_mut_ok _ _ _ _ functionAt
      cases Result.ok_injective step
      refine ⟨(by intro impossible; cases impossible), Or.inr ⟨{
        source := source, graph := graph', loops := loops, loopIndex := loopIndex,
        rawHeader := raw, originalBody := originalBody, body := body,
        header := UScalar.cast .Usize rawHeader, preheader := ph, candidates := candidates,
        prepared := prepared, original := before, result := updated, count := extra,
        sourceRead := sourceRead, built := built, natural := natural, headerAt := headerAt,
        headerValue := headerVal, bodyAt := bodyAt, copied := copied, selected := ?_,
        hasCandidates := emptiness, prepare := preparedAt,
        functionAt := List.getElem?_eq_some_iff.mpr ⟨bounded, read.symm⟩, move := ?_, output := rfl }⟩⟩
      · unfold scanCandidates
        rw [functionRead, bind_ok, defRead, bind_ok, movedInit, bind_ok, scanned, bind_ok]
      · unfold moveCandidates
        rw [takeAt, bind_ok]
        change Std.bind (opt.licm.licm_loop0_loop3 body candidates marked 0#usize) _ = _
        rw [compactAt, bind_ok]
        change Std.bind (opt.licm.licm_loop0_loop4 ph blocks taken 0#usize) _ = _
        rw [appendAt, bind_ok]
        simp only [lift, bind_ok]
        rfl
  · change ok (cont (p, fx, scannedGraph, hs', bs', ds', count, dirty', k')) = ok flow at step
    cases Result.ok_injective step
    exact ⟨atGraph unchangedGraph _, Or.inl ⟨rfl, rfl⟩⟩

private theorem hoistRounds_of_trivialPhis {p : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {f out : ssa.SsaFunction}
    (steps : Extracted.TrivialPhis.Steps fx fi f out)
    (atF : p.functions.val[fi.val]? = some f) :
    HoistRounds fi p fx { p with functions := p.functions.set fi out } fx := by
  have helper : ∀ {a b : ssa.SsaFunction} (cur : ssa.SsaProgram),
      HoistRounds fi p fx cur fx →
      cur.functions.val[fi.val]? = some a →
      Extracted.TrivialPhis.Steps fx fi a b →
      HoistRounds fi p fx { cur with functions := cur.functions.set fi b } fx := by
    intro a b cur prior atA st
    induction st generalizing cur with
    | refl x =>
      have heq : ({ cur with functions := cur.functions.set fi x } : ssa.SsaProgram) = cur := by
        cases cur with
        | mk funs syms modt =>
          congr 1
          apply alloc.vec.Vec.ext
          simp only [alloc.vec.Vec.set_val_eq]
          have hi := (List.getElem?_eq_some_iff.mp atA).1
          have hval := (List.getElem?_eq_some_iff.mp atA).2
          rw [← hval, List.set_getElem_self hi]
      rw [heq]
      exact prior
    | @step x mid y first rest ih =>
      have nextPrior := HoistRounds.trivialPhis prior atA first
      have nextAt : ({ cur with functions := cur.functions.set fi mid } : ssa.SsaProgram).functions.val[fi.val]? =
          some mid := by
        have hi := (List.getElem?_eq_some_iff.mp atA).1
        simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hi]
      have res := ih { cur with functions := cur.functions.set fi mid } nextPrior nextAt
      have setEq : ({ { cur with functions := cur.functions.set fi mid } with
          functions := (cur.functions.set fi mid).set fi y } : ssa.SsaProgram) =
          { cur with functions := cur.functions.set fi y } := by
        dsimp only
        congr 1
        apply alloc.vec.Vec.ext
        simp [alloc.vec.Vec.set_val_eq, List.set_set]
      rwa [setEq] at res
  exact helper p .start atF steps

/-- Every program edit made by the extracted LICM run comes from a successful
round of the scan, preheader and motion traversals (preceded by any trivial-phi
elimination steps). -/
theorem production_licm_rounds {p p' : ssa.SsaProgram} {fi : Usize}
    {fx fx' : opt.facts.Facts} {count : U32}
    (run : opt.licm.licm p fi fx = ok (count, p', fx')) :
    HoistRounds fi p fx p' fx' := by
  unfold opt.licm.licm at run
  rw [bind_eq_ok] at run
  obtain ⟨f, functionRead, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨retreat, _, run⟩ := run
  cases retreat
  · cases Result.ok_injective run
    exact .start
  · simp only [ite_true] at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨sf1, back⟩, readMut, run⟩ := run
    obtain ⟨hfi, sf1Eq, rfl⟩ := vidx_mut_ok _ _ _ _ readMut
    have sf1At : p.functions.val[fi.val]? = some sf1 :=
      List.getElem?_eq_some_iff.mpr ⟨hfi, sf1Eq.symm⟩
    change Std.bind (opt.rewrite.eliminate_trivial_phis _ _ _) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨_, sf2⟩, trivRun, run⟩ := run
    change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) (p.functions.set fi sf2) fi) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨sf3, sf3Read, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨graph, built, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨loops, natural, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨headers, _, run⟩ := run
    have initRounds : HoistRounds fi p fx { p with functions := p.functions.set fi sf2 } fx :=
      hoistRounds_of_trivialPhis (Extracted.TrivialPhis.production_steps trivRun) sf1At
    unfold opt.licm.licm_loop0 at run
    refine Extracted.loop_partial _
      (fun (current : LoopState) => HoistRounds fi p fx current.1 current.2.1 ∧ FreshGraph fi current)
      (fun output : U32 × ssa.SsaProgram × opt.facts.Facts =>
        HoistRounds fi p fx output.2.1 output.2.2) ?_ _
        ⟨initRounds, fun _ => ⟨sf3, sf3Read, built, by cases loops; exact natural⟩⟩ _ run
    intro current checked
    constructor
    · intro output step
      obtain ⟨same, sameFacts⟩ := loop_round current checked.2 (.done output) step
      rw [same, sameFacts]
      exact checked.1
    · intro next step
      obtain ⟨following, nextRound⟩ := loop_round current checked.2 (.cont next) step
      refine ⟨?_, following⟩
      rcases nextRound with ⟨same, sameFacts⟩ | moved
      · rw [same, sameFacts]
        exact checked.1
      · obtain ⟨round⟩ := moved
        exact .hoist checked.1 round

end BeamcProofs.Opt.FullPassSound.Licm
