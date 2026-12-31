import BeamcCore.Beam.Funs
import BeamcCore.Lift.Funs
import BeamcProofs.Lift.AtomCollect
import BeamcProofs.Opt.EscapeLoop

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteralArena

open Aeneas Aeneas.Std Result Lean.Order Aeneas.Data.Coinductive beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open beam.etf (EtfReader EtfNode EtfTerm)
open BeamcCore.Opt.ssa.program (ModCtx)

unseal Result

private theorem push_root {state after : EtfReader} {node : EtfNode} {root : U32}
    (run : EtfReader.push state node = ok (root, after)) : root.val < after.nodes.val.length := by
  unfold EtfReader.push at run
  obtain ⟨nodes, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, offset, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [UScalar.cast_val_eq]
  change last.val % 2 ^ 32 < nodes.val.length
  have bound : nodes.val.length = last.val + 1 := by
    have h := UScalar.sub_equiv (alloc.vec.Vec.len nodes) 1#usize
    rw [offset] at h
    exact h.2.1
  exact (Nat.mod_le ..).trans_lt (by omega)

private def SuccessfulReturns (run : Result α) (post : α → Prop) : Prop :=
  ∀ out, run = ok out → post out

private theorem successful_bind {first : Result α} {next : α → Result β} {post : β → Prop}
    (rest : ∀ value, first = ok value → SuccessfulReturns (next value) post) :
    SuccessfulReturns (Std.bind first next) post := by
  intro out run
  obtain ⟨value, step, run⟩ := (bind_eq_ok _ _ _).mp run
  exact rest value step out run

private theorem successful_ok {value : α} {post : α → Prop} (answer : post value) :
    SuccessfulReturns (ok value) post := by
  intro out success
  obtain rfl := (Result.ok_injective success).symm
  exact answer

open Lean Meta in
private partial def splitEtfProducts (goal : MVarId) (value : FVarId) : MetaM MVarId :=
  goal.withContext do
    let type ← whnf (← inferType (mkFVar value))
    if type.isAppOf ``Prod then
      let subgoals ← goal.cases value
      let some subgoal := subgoals[0]? | throwError "expected one product case"
      let goal ← splitEtfProducts subgoal.mvarId subgoal.fields[0]!.fvarId!
      splitEtfProducts goal subgoal.fields[1]!.fvarId!
    else pure goal

open Lean Meta Elab Tactic in
-- Normalize tuple destructuring in extracted continuations as we invert
-- the actual Result binds of the decoder.
local elab "etf_bind" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOf ``SuccessfulReturns do
    throwError "expected an ETF result postcondition (head {target.getAppFn}, let {target.isLet})"
  let some run := target.getAppArgs[1]? | throwError "expected an ETF action"
  let action := run.consumeMData.headBeta
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isFVar then
    let changed ← splitEtfProducts goal action.getAppArgs.back!.fvarId!
    if changed == goal then throwError "expected ETF tuple scrutinee"
    replaceMainGoal [changed]
    return
  unless action.isAppOf ``Aeneas.Std.bind || action.isAppOf ``Bind.bind do
    throwError "expected a bind"
  let subAction := action.getAppArgs[action.getAppNumArgs - 2]!.consumeMData
  let branch : Option Expr ←
    if subAction.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch then
      pure (some subAction.getAppArgs.back!)
    else do
      let some head := subAction.getAppFn.constName? | pure none
      let some info ← getMatcherInfo? head | pure none
      if info.numDiscrs = 1 then pure subAction.getAppArgs[info.numParams + 1]?
      else pure none
  if let some arg := branch then
    if arg.isFVar && (← whnf (← inferType arg)).isAppOf ``core.result.Result then
      replaceMainGoal ((← goal.cases arg.fvarId!).toList.map (·.mvarId))
      evalTactic (← `(tactic| all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]))
      return
  let next ← goal.apply (← mkConstWithFreshMVarLevels ``successful_bind)
  let (value, next) ← next[0]!.intro1
  let (_, next) ← next.intro1
  replaceMainGoal [← splitEtfProducts next value]

private theorem residual_no_success {r : core.result.Result Never CompileError}
    {out : core.result.Result U32 CompileError} {root : U32}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      U32 (core.convert.FromSame CompileError) r = ok out)
    (success : out = .Ok root) : False := by
  subst out
  cases r with
  | Ok never => cases never
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

private abbrev Pool := alloc.vec.Vec BeamcCore.Opt.ssa.LitNode
private abbrev Ids := alloc.vec.Vec U32

private def RootsWithin (roots : Ids) (size : Nat) : Prop :=
  ∀ root ∈ roots.val, root.val < size

private def DecodedRoots (terms : List EtfTerm) : Prop :=
  ∀ term ∈ terms, term.root.val < term.nodes.val.length

/-- Arena indices retained in the literal conversion. Native record field
names and export atoms are resolved to atom IDs and have no pool edges. -/
def decodedChildren : beam.etf.EtfNode → List U32
  | .Tuple el => el.val
  | .Cons hd tl => [hd, tl]
  | .Map keys values => keys.val ++ values.val
  | .NativeRecord _ _ _ _ values => values.val
  | _ => []

/-- The indices read from the prepared arena by this SSA literal. -/
def literalChildren : ssa.LitNode → List U32
  | .Tuple el => el.val
  | .Cons hd tl => [hd, tl]
  | .Map keys values => keys.val ++ values.val
  | .NativeRecord _ _ _ _ values => values.val
  | _ => []

private def ChildrenBelow (pool : List ssa.LitNode) (limit : Nat) : Prop :=
  ∀ node ∈ pool, ∀ child ∈ literalChildren node, child.val < limit

def ChildrenWithin (pool : List ssa.LitNode) : Prop := ChildrenBelow pool pool.length

def DecodedChildrenWithin (term : EtfTerm) : Prop :=
  ∀ node ∈ term.nodes.val, ∀ child ∈ decodedChildren node, child.val < term.nodes.val.length

private abbrev EtfNodes := alloc.vec.Vec EtfNode

/-- The decoder's arena is in post-order: every child of node `i` sits at a smaller index
(`etf.rs` `term` pushes a node only after its children). -/
def DecodedChildrenOrdered (term : EtfTerm) : Prop :=
  ∀ (i : Nat) (node : EtfNode), term.nodes.val[i]? = some node →
    ∀ child ∈ decodedChildren node, child.val < i

private def EtfChildrenWithin (nodes : EtfNodes) : Prop :=
  ∀ (i : Nat) (node : EtfNode), nodes.val[i]? = some node →
    ∀ child ∈ decodedChildren node, child.val < i

private structure EtfArenaStep (before after : EtfNodes) : Prop where
  grows : before.val.length ≤ after.val.length
  closed : EtfChildrenWithin before → EtfChildrenWithin after

private theorem EtfArenaStep.refl (nodes : EtfNodes) : EtfArenaStep nodes nodes :=
  ⟨Nat.le_refl _, id⟩

private theorem EtfArenaStep.trans {first middle last : EtfNodes}
    (left : EtfArenaStep first middle) (right : EtfArenaStep middle last) :
    EtfArenaStep first last := ⟨left.grows.trans right.grows, right.closed ∘ left.closed⟩

private theorem EtfArenaStep.retain {before after : EtfNodes} (step : EtfArenaStep before after)
    {id : U32} (present : id.val < before.val.length) : id.val < after.val.length :=
  present.trans_le step.grows

private theorem EtfArenaStep.retain_roots {before after : EtfNodes} (step : EtfArenaStep before after)
    {roots : Ids} (bounded : RootsWithin roots before.val.length) :
    RootsWithin roots after.val.length :=
  fun _ member => step.retain (bounded _ member)

private theorem etf_push_fields {before after : EtfReader} {root : U32} {node : EtfNode}
    (pushed : EtfReader.push before node = ok (root, after)) :
    after.nodes.val = before.nodes.val ++ [node] := by
  unfold EtfReader.push at pushed
  obtain ⟨values, append, pushed⟩ := (bind_eq_ok _ _ _).mp pushed
  obtain ⟨_, _, pushed⟩ := (bind_eq_ok _ _ _).mp pushed
  simp only [lift, bind_ok] at pushed
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective pushed)
  exact push_ok _ _ _ append

private theorem etf_push_arena {before after : EtfReader} {root : U32} {node : EtfNode}
    (pushed : EtfReader.push before node = ok (root, after))
    (children : ∀ child ∈ decodedChildren node, child.val < before.nodes.val.length) :
    EtfArenaStep before.nodes after.nodes := by
  have contents := etf_push_fields pushed
  have growth : before.nodes.val.length ≤ after.nodes.val.length := by
    rw [contents, List.length_append]
    exact Nat.le_add_right ..
  refine ⟨growth, ?_⟩
  intro closed i entry found child edge
  rw [contents] at found
  by_cases old : i < before.nodes.val.length
  · rw [List.getElem?_append_left old] at found
    exact closed i entry found child edge
  · have last : i = before.nodes.val.length := by
      have := (List.getElem?_eq_some_iff.mp found).1
      simp only [List.length_append, List.length_singleton] at this
      omega
    subst last
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    exact children child edge

private theorem etf_cons_children {head tail : U32} {nodes : EtfNodes}
    (first : head.val < nodes.val.length) (last : tail.val < nodes.val.length) :
    ∀ child ∈ decodedChildren (.Cons head tail), child.val < nodes.val.length := by
  simp only [decodedChildren, List.mem_cons, List.not_mem_nil, or_false]
  intro child member
  rcases member with rfl | rfl
  · exact first
  · exact last

private theorem etf_roots_push {roots next : Ids} {root : U32} {size : Nat}
    (prior : RootsWithin roots size) (bounded : root.val < size)
    (pushed : alloc.vec.Vec.push roots root = ok next) : RootsWithin next size := by
  intro id member
  rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact prior id member
  · exact bounded

private def ReaderNodesUnchanged (before : EtfReader) (out : α × EtfReader) : Prop :=
  out.2.nodes = before.nodes

open Lean Meta Elab Tactic in
local elab "etf_forward " op:ident " with " rule:ident : tactic => withMainContext do
  let operation ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo op
  let theoremName ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo rule
  let mut goal ← getMainGoal
  for decl in ← getLCtx do
    let type := decl.type
    unless type.isAppOfArity ``Eq 3 do continue
    let lhs := type.getAppArgs[1]!
    unless lhs.isAppOf operation do continue
    let some proof ← observing? (mkAppM theoremName #[mkFVar decl.fvarId]) | continue
    let proposition ← whnf (← inferType proof)
    let factName ← mkFreshUserName (Name.mkSimple "arena")
    let (_, next) ← (← goal.assert factName proposition proof).intro1
    goal := next
  replaceMainGoal [goal]

private theorem read_byte_nodes {reader : EtfReader} :
    SuccessfulReturns (EtfReader.u8 reader) (ReaderNodesUnchanged reader) := by
  intro out run
  unfold EtfReader.u8 at run
  dsimp only at run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    rfl
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    rfl

private theorem read_byte_eq {before after : EtfReader} {status}
    (run : EtfReader.u8 before = ok (status, after)) : after.nodes = before.nodes :=
  read_byte_nodes _ run

private theorem read_short_nodes {reader : EtfReader} :
    SuccessfulReturns (EtfReader.u16 reader) (ReaderNodesUnchanged reader) := by
  unfold EtfReader.u16
  repeat' first
    | simp only [uncurry_apply_pair]
    | etf_bind
    | (apply successful_ok
       unfold ReaderNodesUnchanged
       etf_forward EtfReader.u8 with read_byte_eq
       simp_all only)

private theorem read_short_eq {before after : EtfReader} {status}
    (run : EtfReader.u16 before = ok (status, after)) : after.nodes = before.nodes :=
  read_short_nodes _ run

private theorem read_word_nodes {reader : EtfReader} :
    SuccessfulReturns (EtfReader.u32 reader) (ReaderNodesUnchanged reader) := by
  unfold EtfReader.u32
  repeat' first
    | simp only [uncurry_apply_pair]
    | etf_bind
    | (apply successful_ok
       unfold ReaderNodesUnchanged
       etf_forward EtfReader.u16 with read_short_eq
       simp_all only)

private theorem take_nodes {reader : EtfReader} {count : Usize} :
    SuccessfulReturns (EtfReader.take reader count) (ReaderNodesUnchanged reader) := by
  intro out run
  unfold EtfReader.take at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    rfl
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    rfl

private theorem atom_text_nodes {reader : EtfReader} {count : Usize} {latin1 : Bool} :
    SuccessfulReturns (EtfReader.atom_text reader count latin1) (ReaderNodesUnchanged reader) := by
  unfold EtfReader.atom_text
  repeat' first
    | simp only [uncurry_apply_pair]
    | etf_bind
    | (apply successful_ok
       unfold ReaderNodesUnchanged
       dsimp only
       exact take_nodes _ (by assumption))
    | split

private theorem big_trim_nodes {reader : EtfReader} {bytes : alloc.vec.Vec U8} {n : Usize}
    {data pos nodes count}
    (run : EtfReader.big_loop0 reader bytes n = ok (data, pos, nodes, count)) :
    nodes = reader.nodes := by
  rw [EtfReader.big_loop0.eq_1] at run
  split at run
  · obtain ⟨next, lower, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · exact big_trim_nodes run
    · obtain ⟨_, _, rfl, _⟩ := (Result.ok_injective run).symm
      rfl
  · obtain ⟨_, _, rfl, _⟩ := (Result.ok_injective run).symm
    rfl
termination_by n.val
decreasing_by
  have difference := UScalar.sub_equiv n 1#usize
  rw [lower] at difference
  have step : n.val = next.val + 1 := difference.2.1
  omega

private theorem string_tail_arena {reader : EtfReader} {bytes : alloc.vec.Vec U8} {tail : U32}
    {remaining : Usize} {data pos nodes root}
    (inside : tail.val < reader.nodes.val.length)
    (run : EtfReader.term_loop0 reader bytes tail remaining = ok (data, pos, nodes, root)) :
    EtfArenaStep reader.nodes nodes ∧ root.val < nodes.val.length := by
  rw [EtfReader.term_loop0.eq_1] at run
  split at run
  · simp only [lift, bind_ok] at run
    obtain ⟨next, lowered, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, writeHead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, writeCons, run⟩ := (bind_eq_ok _ _ _).mp run
    have headStep := etf_push_arena writeHead (by simp [decodedChildren])
    have consStep := etf_push_arena writeCons (etf_cons_children (push_root writeHead) (headStep.retain inside))
    obtain ⟨later, bounded⟩ := string_tail_arena (push_root writeCons) run
    exact ⟨headStep.trans (consStep.trans later), bounded⟩
  · obtain ⟨_, _, rfl, rfl⟩ := (Result.ok_injective run).symm
    exact ⟨EtfArenaStep.refl _, inside⟩
termination_by remaining.val
decreasing_by
  have difference := UScalar.sub_equiv remaining 1#usize
  rw [lowered] at difference
  have step : remaining.val = next.val + 1 := difference.2.1
  omega

private theorem list_tail_arena {reader : EtfReader} {elements : Ids} {tail : U32}
    {remaining : Usize} {data pos nodes root}
    (inside : tail.val < reader.nodes.val.length) (elementsInside : RootsWithin elements reader.nodes.val.length)
    (run : EtfReader.term_loop1 reader elements tail remaining = ok (data, pos, nodes, root)) :
    EtfArenaStep reader.nodes nodes ∧ root.val < nodes.val.length := by
  rw [EtfReader.term_loop1.eq_1] at run
  split at run
  · obtain ⟨next, lowered, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨head, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inList, atIndex⟩ := vidx_ok _ _ _ read
    have headInside := elementsInside head (atIndex ▸ List.getElem_mem inList)
    have step := etf_push_arena pushed (etf_cons_children headInside inside)
    obtain ⟨later, bounded⟩ := list_tail_arena (push_root pushed) (step.retain_roots elementsInside) run
    exact ⟨step.trans later, bounded⟩
  · obtain ⟨_, _, rfl, rfl⟩ := (Result.ok_injective run).symm
    exact ⟨EtfArenaStep.refl _, inside⟩
termination_by remaining.val
decreasing_by
  have difference := UScalar.sub_equiv remaining 1#usize
  rw [lowered] at difference
  have step : remaining.val = next.val + 1 := difference.2.1
  omega

private def ParsedRoot (reader : EtfReader) (out : core.result.Result U32 CompileError × EtfReader) : Prop :=
  ∀ root, out.1 = .Ok root → EtfArenaStep reader.nodes out.2.nodes ∧ root.val < out.2.nodes.val.length

private def TermPreservesArena (depth : U32) : Prop :=
  ∀ reader, SuccessfulReturns (EtfReader.term reader depth) (ParsedRoot reader)

private theorem atom_node_arena {reader : EtfReader} {depth : U32}
    (term : TermPreservesArena depth) :
    SuccessfulReturns (EtfReader.atom_node reader depth) (ParsedRoot reader) := by
  unfold EtfReader.atom_node
  repeat' first
    | simp only [uncurry_apply_pair]
    | etf_bind
    | (apply successful_ok
       intro root eq
       dsimp only at eq ⊢
       solve
       | cases eq
       | exact False.elim (residual_no_success (by assumption) eq)
       | (obtain rfl := core.result.Result.Ok.inj eq
          exact term reader _ (by assumption) _ rfl))
    | split

private abbrev ArrayDecodeResult := Slice U8 × Usize × EtfNodes × Ids × Option CompileError

private theorem etf_array_arena
    {parse : EtfReader → U32 → Result (core.result.Result U32 CompileError × EtfReader)}
    {walk : EtfReader → U32 → U32 → Ids → Option CompileError → U32 → Result ArrayDecodeResult}
    (unroll : ∀ reader n depth acc err i, walk reader n depth acc err i = (do
      if i < n then
        let (status, next) ← parse reader depth
        match status with
        | .Ok root => do
          let roots ← alloc.vec.Vec.push acc root
          let j ← i + 1#u32
          walk next n depth roots err j
        | .Err error => walk next n depth acc (some error) n
      else ok (reader.data, reader.pos, reader.nodes, acc, err)))
    {reader : EtfReader} {n depth : U32} {prior : Ids} {i : U32} {data pos nodes roots}
    (parseArena : ∀ state, SuccessfulReturns (parse state depth) (ParsedRoot state))
    (priorBound : RootsWithin prior reader.nodes.val.length)
    (run : walk reader n depth prior none i = ok (data, pos, nodes, roots, none)) :
    EtfArenaStep reader.nodes nodes ∧ RootsWithin roots nodes.val.length := by
  rw [unroll] at run
  split at run
  · rename_i more
    obtain ⟨⟨status, next⟩, parsed, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err error =>
      dsimp only at run
      rw [unroll next n depth prior (some error) n, ite_eq_right (lt_irrefl n)] at run
      cases Result.ok_injective run
    | Ok root =>
      obtain ⟨updated, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨j, advanced, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨arena, rootBound⟩ := parseArena reader _ parsed root rfl
      obtain ⟨rest, rootsBound⟩ := etf_array_arena unroll parseArena
        (etf_roots_push (arena.retain_roots priorBound) rootBound pushed) run
      exact ⟨arena.trans rest, rootsBound⟩
  · obtain ⟨_, _, rfl, rfl, _⟩ := (Result.ok_injective run).symm
    exact ⟨EtfArenaStep.refl _, priorBound⟩
termination_by n.val - i.val
decreasing_by
  have sum := UScalar.add_equiv i 1#u32
  rw [advanced] at sum
  have step : j.val = i.val + 1 := sum.2.1
  have inside : i.val < n.val := by assumption
  omega

private def ParsedRoots (reader : EtfReader)
    (out : core.result.Result Ids CompileError × EtfReader) : Prop :=
  ∀ roots, out.1 = .Ok roots → EtfArenaStep reader.nodes out.2.nodes ∧ RootsWithin roots out.2.nodes.val.length

private theorem terms_arena {reader : EtfReader} {depth n : U32}
    (term : TermPreservesArena depth) :
    SuccessfulReturns (EtfReader.terms reader n depth) (ParsedRoots reader) := by
  unfold EtfReader.terms
  apply successful_bind
  intro count _
  apply successful_bind
  rintro ⟨data, pos, nodes, roots, status⟩ loop
  cases status with
  | some err => exact successful_ok (fun _ eq => by cases eq)
  | none =>
    refine successful_ok fun _ eq => ?_
    obtain rfl := (core.result.Result.Ok.inj eq).symm
    exact etf_array_arena EtfReader.terms_loop.eq_1 term (by simp [RootsWithin, alloc.vec.Vec.with_capacity]) loop

private theorem atom_nodes_arena {reader : EtfReader} {depth n : U32}
    (term : TermPreservesArena depth) :
    SuccessfulReturns (EtfReader.atom_nodes reader n depth) (ParsedRoots reader) := by
  unfold EtfReader.atom_nodes
  apply successful_bind
  intro count _
  apply successful_bind
  rintro ⟨data, pos, nodes, roots, status⟩ loop
  cases status with
  | some err => exact successful_ok (fun _ eq => by cases eq)
  | none =>
    refine successful_ok fun _ eq => ?_
    obtain rfl := (core.result.Result.Ok.inj eq).symm
    exact etf_array_arena EtfReader.atom_nodes_loop.eq_1
      (fun _ => atom_node_arena term) (by simp [RootsWithin, alloc.vec.Vec.with_capacity]) loop

private theorem etf_map_loop_arena {reader : EtfReader} {depth n i : U32}
    {keys values : Ids} {data pos nodes outK outV}
    (term : TermPreservesArena depth)
    (keyBounds : RootsWithin keys reader.nodes.val.length)
    (valueBounds : RootsWithin values reader.nodes.val.length)
    (run : EtfReader.map_pairs_loop reader n depth keys values none i =
      ok (data, pos, nodes, outK, outV, none)) :
    EtfArenaStep reader.nodes nodes ∧ RootsWithin outK nodes.val.length ∧ RootsWithin outV nodes.val.length := by
  rw [EtfReader.map_pairs_loop.eq_1] at run
  split at run
  · rename_i more
    obtain ⟨⟨status, afterKey⟩, parseKey, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err error =>
      change EtfReader.map_pairs_loop afterKey n depth keys values (some error) n = _ at run
      rw [EtfReader.map_pairs_loop.eq_1, ite_eq_right (lt_irrefl n)] at run
      cases Result.ok_injective run
    | Ok key =>
      obtain ⟨newKeys, addedKey, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨status, afterValue⟩, parseValue, run⟩ := (bind_eq_ok _ _ _).mp run
      cases status with
      | Err error =>
        change EtfReader.map_pairs_loop afterValue n depth newKeys values (some error) n = _ at run
        rw [EtfReader.map_pairs_loop.eq_1, ite_eq_right (lt_irrefl n)] at run
        cases Result.ok_injective run
      | Ok value =>
        obtain ⟨newValues, addedValue, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨j, advanced, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨keyStep, keyInside⟩ := term reader _ parseKey key rfl
        obtain ⟨valueStep, valueInside⟩ := term afterKey _ parseValue value rfl
        have growth := keyStep.trans valueStep
        obtain ⟨last, keysInside, valuesInside⟩ := etf_map_loop_arena term
          (etf_roots_push (growth.retain_roots keyBounds) (valueStep.retain keyInside) addedKey)
          (etf_roots_push (growth.retain_roots valueBounds) valueInside addedValue) run
        exact ⟨growth.trans last, keysInside, valuesInside⟩
  · obtain ⟨_, _, rfl, rfl, rfl, _⟩ := (Result.ok_injective run).symm
    exact ⟨EtfArenaStep.refl _, keyBounds, valueBounds⟩
termination_by n.val - i.val
decreasing_by
  have sum := UScalar.add_equiv i 1#u32
  rw [advanced] at sum
  have step : j.val = i.val + 1 := sum.2.1
  have inside : i.val < n.val := by assumption
  omega

private def ParsedMap (reader : EtfReader)
    (out : core.result.Result (Ids × Ids) CompileError × EtfReader) : Prop :=
  ∀ keys values, out.1 = .Ok (keys, values) →
    EtfArenaStep reader.nodes out.2.nodes ∧ RootsWithin keys out.2.nodes.val.length ∧
      RootsWithin values out.2.nodes.val.length

private theorem map_arena {reader : EtfReader} {depth n : U32} (term : TermPreservesArena depth) :
    SuccessfulReturns (EtfReader.map_pairs reader n depth) (ParsedMap reader) := by
  unfold EtfReader.map_pairs
  apply successful_bind
  intro keyCount _
  apply successful_bind
  intro valueCount _
  apply successful_bind
  rintro ⟨data, pos, nodes, keys, values, status⟩ loop
  cases status with
  | some err => exact successful_ok (fun _ _ eq => by cases eq)
  | none =>
    refine successful_ok fun _ _ eq => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj eq).symm
    exact etf_map_loop_arena term (by simp [RootsWithin, alloc.vec.Vec.with_capacity])
      (by simp [RootsWithin, alloc.vec.Vec.with_capacity]) loop

private theorem read_word_eq {before after : EtfReader} {status}
    (run : EtfReader.u32 before = ok (status, after)) : after.nodes = before.nodes :=
  read_word_nodes _ run

private theorem take_nodes_eq {before after : EtfReader} {count : Usize} {status}
    (run : EtfReader.take before count = ok (status, after)) : after.nodes = before.nodes :=
  take_nodes _ run

private theorem atom_text_eq {before after : EtfReader} {count : Usize} {latin1 : Bool} {status}
    (run : EtfReader.atom_text before count latin1 = ok (status, after)) : after.nodes = before.nodes :=
  atom_text_nodes _ run

local macro "etf_read_facts" : tactic =>
  `(tactic| (
    etf_forward EtfReader.u8 with read_byte_eq
    etf_forward EtfReader.u16 with read_short_eq
    etf_forward EtfReader.u32 with read_word_eq
    etf_forward EtfReader.take with take_nodes_eq
    etf_forward EtfReader.atom_text with atom_text_eq))

private theorem finish_etf_push {initial before after : EtfReader} {root : U32} {node : EtfNode}
    (run : EtfReader.push before node = ok (root, after))
    (first : EtfArenaStep initial.nodes before.nodes)
    (children : ∀ child ∈ decodedChildren node, child.val < before.nodes.val.length) :
    EtfArenaStep initial.nodes after.nodes ∧ root.val < after.nodes.val.length :=
  ⟨first.trans (etf_push_arena run children), push_root run⟩

set_option maxHeartbeats 700000 in
private theorem big_arena {reader : EtfReader} {count : Usize} :
    SuccessfulReturns (EtfReader.big reader count) (ParsedRoot reader) := by
  unfold EtfReader.big
  repeat' first
    | simp only [uncurry_apply_pair]
    | etf_bind
    | (apply successful_ok
       intro root eq
       try dsimp only at eq ⊢
       solve
       | cases eq
       | exact False.elim (residual_no_success (by assumption) eq)
       | (obtain rfl := (core.result.Result.Ok.inj eq).symm
          etf_read_facts
          etf_forward EtfReader.big_loop0 with big_trim_nodes
          apply finish_etf_push (initial := reader) (run := by assumption)
          · simp_all only [EtfArenaStep.refl]
          · simp [decodedChildren]))
    | split

private theorem parsed_root_prepend {before middle : EtfReader}
    {run : Result (core.result.Result U32 CompileError × EtfReader)}
    (parsed : SuccessfulReturns run (ParsedRoot middle)) (first : EtfArenaStep before.nodes middle.nodes) :
    SuccessfulReturns run (ParsedRoot before) := by
  intro out run root successful
  obtain ⟨rest, inside⟩ := parsed out run root successful
  exact ⟨first.trans rest, inside⟩

private theorem term_arena_fields {before after : EtfReader} {depth root : U32}
    (run : EtfReader.term before depth = ok (.Ok root, after)) (parse : TermPreservesArena depth) :
    EtfArenaStep before.nodes after.nodes ∧ root.val < after.nodes.val.length :=
  parse before _ run _ rfl

private theorem atom_arena_fields {before after : EtfReader} {depth root : U32}
    (run : EtfReader.atom_node before depth = ok (.Ok root, after)) (parse : TermPreservesArena depth) :
    EtfArenaStep before.nodes after.nodes ∧ root.val < after.nodes.val.length :=
  atom_node_arena parse _ run _ rfl

private theorem terms_arena_fields {before after : EtfReader} {depth count : U32} {out : Ids}
    (run : EtfReader.terms before count depth = ok (.Ok out, after)) (parse : TermPreservesArena depth) :
    EtfArenaStep before.nodes after.nodes ∧ RootsWithin out after.nodes.val.length :=
  terms_arena parse _ run _ rfl

private theorem atoms_arena_fields {before after : EtfReader} {depth count : U32} {out : Ids}
    (run : EtfReader.atom_nodes before count depth = ok (.Ok out, after)) (parse : TermPreservesArena depth) :
    EtfArenaStep before.nodes after.nodes ∧ RootsWithin out after.nodes.val.length :=
  atom_nodes_arena parse _ run _ rfl

private theorem map_arena_fields {before after : EtfReader} {depth count : U32} {keys values : Ids}
    (run : EtfReader.map_pairs before count depth = ok (.Ok (keys, values), after))
    (parse : TermPreservesArena depth) :
    EtfArenaStep before.nodes after.nodes ∧ RootsWithin keys after.nodes.val.length ∧ RootsWithin values after.nodes.val.length :=
  map_arena parse _ run _ _ rfl

open Lean Meta Elab Tactic in
private partial def addArenaFacts (goal : MVarId) (proof : Expr) : MetaM MVarId := goal.withContext do
  let type ← whnf (← inferType proof)
  if type.isAppOfArity ``And 2 then
    let left ← mkAppM ``And.left #[proof]
    let right ← mkAppM ``And.right #[proof]
    let extended ← addArenaFacts goal left
    addArenaFacts extended right
  else
    let factName ← mkFreshUserName (Name.mkSimple "arena")
    let (_, next) ← (← goal.assert factName type proof).intro1
    pure next

open Lean Meta Elab Tactic in
local elab "etf_recursive_facts " recurse:ident : tactic => withMainContext do
  let inductionHyp ← Lean.Elab.Term.elabTerm recurse none
  let hypotheses ← getLCtx
  let mut goal ← getMainGoal
  for decl in hypotheses do
    let type := decl.type
    unless type.isAppOfArity ``Eq 3 do continue
    let lhs := type.getAppArgs[1]!
    let rhs := type.getAppArgs[2]!
    let rule ←
      match lhs.getAppFn.constName? with
      | some operation =>
        if operation == ``EtfReader.term then pure ``term_arena_fields
        else if operation == ``EtfReader.atom_node then pure ``atom_arena_fields
        else if operation == ``EtfReader.terms then pure ``terms_arena_fields
        else if operation == ``EtfReader.atom_nodes then pure ``atoms_arena_fields
        else if operation == ``EtfReader.map_pairs then pure ``map_arena_fields
        else continue
      | none => continue
    unless rhs.isAppOf ``Result.ok do continue
    let out := rhs.getAppArgs.back!
    unless out.isAppOf ``Prod.mk && out.getAppArgs[out.getAppNumArgs - 2]!.isAppOf ``core.result.Result.Ok do continue
    let smaller := mkApp inductionHyp lhs.getAppArgs.back!
    let wanted := (← inferType smaller).bindingDomain!
    let mut depthStep := none
    for candidate in hypotheses do
      if ← isDefEq wanted candidate.type then
        depthStep := some (mkFVar candidate.fvarId)
        break
    let some pickedStep := depthStep | throwError "expected the recursive ETF depth increment"
    let proof ← mkAppM rule #[mkFVar decl.fvarId, mkApp smaller pickedStep]
    goal ← addArenaFacts goal proof
  replaceMainGoal [goal]

private theorem nil_etf_arena {before after : EtfReader} {root : U32}
    (run : EtfReader.push before .Nil = ok (root, after)) :
    EtfArenaStep before.nodes after.nodes :=
  etf_push_arena run (by simp [decodedChildren])

private theorem finish_string_tail {initial before : EtfReader} {bytes : alloc.vec.Vec U8} {tail : U32}
    {remaining : Usize} {data pos nodes root}
    (run : EtfReader.term_loop0 before bytes tail remaining = ok (data, pos, nodes, root))
    (first : EtfArenaStep initial.nodes before.nodes) (inside : tail.val < before.nodes.val.length) :
    EtfArenaStep initial.nodes nodes ∧ root.val < nodes.val.length := by
  obtain ⟨step, bounded⟩ := string_tail_arena inside run
  exact ⟨first.trans step, bounded⟩

private theorem finish_list_tail {initial before : EtfReader} {els : Ids} {tail : U32}
    {remaining : Usize} {data pos nodes root}
    (run : EtfReader.term_loop1 before els tail remaining = ok (data, pos, nodes, root))
    (first : EtfArenaStep initial.nodes before.nodes) (inside : tail.val < before.nodes.val.length)
    (elements : RootsWithin els before.nodes.val.length) :
    EtfArenaStep initial.nodes nodes ∧ root.val < nodes.val.length := by
  obtain ⟨step, bounded⟩ := list_tail_arena inside elements run
  exact ⟨first.trans step, bounded⟩

private theorem etf_map_children {keys values : Ids} {bound : Nat}
    (keysInside : RootsWithin keys bound) (valuesInside : RootsWithin values bound) :
    ∀ child ∈ decodedChildren (.Map keys values), child.val < bound := by
  intro child edge
  rcases List.mem_append.mp edge with key | value
  · exact keysInside child key
  · exact valuesInside child value

set_option maxHeartbeats 3000000 in
private theorem term_arena {depth : U32} : TermPreservesArena depth := by
  intro reader
  rw [beam.etf.EtfReader.term.eq_1]
  by_cases tooDeep : depth > beam.etf.MAX_ETF_DEPTH
  · rw [ite_eq_left tooDeep]
    apply successful_bind
    intro _ _
    exact successful_ok (fun _ eq => by cases eq)
  · rw [ite_eq_right tooDeep]
    have deeper (next : U32) (increment : depth + 1#u32 = ok next) : TermPreservesArena next :=
      term_arena (depth := next)
    repeat' first
      | simp only [uncurry_apply_pair]
      | etf_bind
      | (apply parsed_root_prepend big_arena
         etf_read_facts
         simp_all only [EtfArenaStep.refl])
      | (apply successful_ok
         intro root eq
         try dsimp only at eq ⊢
         solve
         | cases eq
         | exact False.elim (residual_no_success (by assumption) eq)
         | (obtain rfl := (core.result.Result.Ok.inj eq).symm
            etf_read_facts
            etf_recursive_facts deeper
            etf_forward EtfReader.push with nil_etf_arena
            first
            | (apply finish_etf_push (initial := reader) (run := by assumption)
               · simp_all only
                 solve_by_elim (maxDepth := 9) only [EtfArenaStep.trans, EtfArenaStep.refl, *]
               · simp [decodedChildren])
            | (apply finish_string_tail (initial := reader) (run := by assumption)
               · simp_all only
               · exact push_root (by assumption))
            | (apply finish_list_tail (initial := reader) (run := by assumption)
               · simp_all only
                 solve_by_elim (maxDepth := 9) only [EtfArenaStep.trans, EtfArenaStep.refl, *]
               · assumption
               · solve_by_elim (maxDepth := 5) only [EtfArenaStep.retain_roots, *])))
      | split
    all_goals
      apply successful_ok
      intro root eq
      dsimp only at eq ⊢
      obtain rfl := (core.result.Result.Ok.inj eq).symm
      etf_read_facts
      etf_recursive_facts deeper
      apply finish_etf_push (initial := reader) (run := by assumption)
      · solve
        | simp_all only
        | (simp_all only
           solve_by_elim (maxDepth := 9) only [EtfArenaStep.trans, EtfArenaStep.refl, *])
      · first
        | exact etf_map_children (by assumption) (by assumption)
        | assumption
termination_by beam.etf.MAX_ETF_DEPTH.val + 1 - depth.val
decreasing_by
  have sum := UScalar.add_equiv depth 1#u32
  rw [increment] at sum
  have step : next.val = depth.val + 1 := sum.2.1
  have within : ¬ beam.etf.MAX_ETF_DEPTH.val < depth.val := by assumption
  omega

/-- A successful production ETF decode returns both an in-range root
and in-range child references throughout the decoded arena. -/
theorem decoded_arena_ordered {bytes : Slice U8} {term : EtfTerm}
    (decoded : beam.etf.decode_etf bytes = ok (.Ok term)) :
    term.root.val < term.nodes.val.length ∧ DecodedChildrenOrdered term := by
  unfold beam.etf.decode_etf at decoded
  obtain ⟨empty, _, decoded⟩ := (bind_eq_ok _ _ _).mp decoded
  cases empty
  · simp only [Bool.false_eq_true, ite_false] at decoded
    obtain ⟨_, _, decoded⟩ := (bind_eq_ok _ _ _).mp decoded
    split at decoded
    · obtain ⟨_, _, decoded⟩ := (bind_eq_ok _ _ _).mp decoded
      cases Result.ok_injective decoded
    · obtain ⟨⟨resolved, reader⟩, parsed, decoded⟩ := (bind_eq_ok _ _ _).mp decoded
      cases resolved with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at decoded
      | Ok root =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue root)) _ = _ at decoded
        rw [bind_ok] at decoded
        dsimp only at decoded
        split at decoded
        · obtain ⟨_, _, decoded⟩ := (bind_eq_ok _ _ _).mp decoded
          cases Result.ok_injective decoded
        · obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective decoded)).symm
          obtain ⟨step, rootInside⟩ := term_arena _ _ parsed _ rfl
          refine ⟨rootInside, step.closed ?_⟩
          simp [EtfChildrenWithin, alloc.vec.Vec.new]
  · simp only [ite_true] at decoded
    obtain ⟨_, _, decoded⟩ := (bind_eq_ok _ _ _).mp decoded
    cases Result.ok_injective decoded

/-- A successful production ETF decode returns both an in-range root
and in-range child references throughout the decoded arena. -/
theorem decoded_arena_bounds {bytes : Slice U8} {term : EtfTerm}
    (decoded : beam.etf.decode_etf bytes = ok (.Ok term)) :
    term.root.val < term.nodes.val.length ∧ DecodedChildrenWithin term := by
  obtain ⟨root, ordered⟩ := decoded_arena_ordered decoded
  refine ⟨root, fun node member child edge => ?_⟩
  obtain ⟨i, inside, found⟩ := List.getElem_of_mem member
  exact (ordered i node (by rw [List.getElem?_eq_getElem inside, found]) child edge).trans inside

/-- The decoded arena is in post-order. -/
theorem decoded_children_ordered {bytes : Slice U8} {term : EtfTerm}
    (decoded : beam.etf.decode_etf bytes = ok (.Ok term)) : DecodedChildrenOrdered term :=
  (decoded_arena_ordered decoded).2

theorem decoded_root_in_bounds {bytes : Slice U8} {term : EtfTerm}
    (decoded : beam.etf.decode_etf bytes = ok (.Ok term)) :
    term.root.val < term.nodes.val.length :=
  (decoded_arena_bounds decoded).1

theorem decoded_children_in_bounds {bytes : Slice U8} {term : EtfTerm}
    (decoded : beam.etf.decode_etf bytes = ok (.Ok term)) :
    DecodedChildrenWithin term :=
  (decoded_arena_bounds decoded).2

/-- Root validity at the boundary of a successful production ETF decode. -/
def DecoderRootsInBounds : Prop :=
  ∀ {bytes : Slice U8} {term : EtfTerm},
    beam.etf.decode_etf bytes = ok (.Ok term) → term.root.val < term.nodes.val.length

theorem decoder_roots_in_bounds : DecoderRootsInBounds := fun decoded => decoded_root_in_bounds decoded

private theorem pushed_shifted_child {base : U32} {source before after : Ids}
    {bound : Nat} {i : Usize} {child shifted : U32}
    (sourceInside : RootsWithin source bound) (prior : RootsWithin before (base.val + bound))
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) source i = ok child)
    (addition : base + child = ok shifted) (pushed : alloc.vec.Vec.push before shifted = ok after) :
    RootsWithin after (base.val + bound) := by
  intro value member
  rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at member
  rcases member with old | equal
  · exact prior value old
  · subst value
    obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
    have good := sourceInside child (atIndex ▸ List.getElem_mem inside)
    have arithmetic := UScalar.add_equiv base child
    rw [addition] at arithmetic
    have sum : shifted.val = base.val + child.val := arithmetic.2.1
    omega

private theorem converted_tuple_children {base : U32} {input out : Ids} {width : Nat}
    (bounded : RootsWithin input width)
    (run : convert_node_loop0 base input (alloc.vec.Vec.with_capacity U32 input.len) 0#usize = ok out) :
    RootsWithin out (base.val + width) := by
  unfold convert_node_loop0 at run
  refine loop_success _ (fun (cursor : Ids × Usize) => RootsWithin cursor.1 (base.val + width))
    (fun out => RootsWithin out (base.val + width)) ?_ ?_ _ _ ?_ run
  · rintro ⟨previous, i⟩ next inv step
    simp only [convert_node_loop0.body] at step
    split at step
    · obtain ⟨_, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, added, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      exact pushed_shifted_child bounded inv read added pushed
    · cases Result.ok_injective step
  · rintro ⟨previous, i⟩ out inv step
    simp only [convert_node_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact inv
  · simp [RootsWithin, alloc.vec.Vec.with_capacity]

private theorem converted_map_children {base : U32} {keys values outK outV : Ids} {width : Nat}
    (keyBounds : RootsWithin keys width) (valueBounds : RootsWithin values width)
    (run : convert_node_loop1 base keys values (alloc.vec.Vec.with_capacity U32 keys.len)
      (alloc.vec.Vec.with_capacity U32 values.len) 0#usize = ok (outK, outV)) :
    RootsWithin outK (base.val + width) ∧ RootsWithin outV (base.val + width) := by
  unfold convert_node_loop1 at run
  refine loop_success _ (fun (cursor : Ids × Ids × Usize) =>
    RootsWithin cursor.1 (base.val + width) ∧ RootsWithin cursor.2.1 (base.val + width))
    (fun out => RootsWithin out.1 (base.val + width) ∧ RootsWithin out.2 (base.val + width))
    ?_ ?_ _ _ ?_ run
  · rintro ⟨ks, vs, i⟩ next ⟨ki, vi⟩ step
    simp only [convert_node_loop1.body] at step
    split at step
    · obtain ⟨_, readK, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, addK, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, pushK, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, readV, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, addV, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, pushV, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      exact ⟨pushed_shifted_child keyBounds ki readK addK pushK,
        pushed_shifted_child valueBounds vi readV addV pushV⟩
    · cases Result.ok_injective step
  · rintro ⟨ks, vs, i⟩ out inv step
    simp only [convert_node_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact inv
  · simp [RootsWithin, alloc.vec.Vec.with_capacity]

private theorem converted_record_children {base module recordName root : U32} {keys values : Ids}
    {flags : U8} {width : Nat} {nodes : alloc.vec.Vec beam.etf.EtfNode}
    {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {out : ssa.LitNode}
    (bounds : RootsWithin values width)
    (run : convert_node_loop2 nodes root atoms base flags module recordName keys values
      (alloc.vec.Vec.with_capacity U32 keys.len) (alloc.vec.Vec.with_capacity U32 values.len)
      0#usize = ok (.Ok out)) :
    ∀ child ∈ literalChildren out, child.val < base.val + width := by
  unfold convert_node_loop2 at run
  let Post (answer : core.result.Result ssa.LitNode CompileError) :=
    ∀ node, answer = .Ok node → ∀ child ∈ literalChildren node, child.val < base.val + width
  refine (loop_success _ (fun (cursor : Ids × Ids × Usize) => RootsWithin cursor.2.1 (base.val + width))
    Post ?_ ?_ _ _ ?_ run) out rfl
  · rintro ⟨ks, vs, i⟩ next inv step
    simp only [convert_node_loop2.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok value =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, read, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, add, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact pushed_shifted_child bounds inv read add pushed
    · -- The record's flags select its export (0 or 1); any other value is an error.
      split at step
      · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        | Ok value =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
          obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases status <;>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        | Ok value =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
          obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases status <;>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · rintro ⟨ks, vs, i⟩ result inv step node success
    simp only [convert_node_loop2.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        cases step.trans success
      | Ok value =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · split at step
      · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
          cases step.trans success
        | Ok value =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
          obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases status with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
            cases step.trans success
          | Ok value =>
            simp only [bind_ok] at step
            obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
            obtain rfl := (core.result.Result.Ok.inj success).symm
            exact inv
      · obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
          cases step.trans success
        | Ok value =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
          obtain ⟨status, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases status with
          | Err err =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
            cases step.trans success
          | Ok value =>
            simp only [bind_ok] at step
            obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
            obtain rfl := (core.result.Result.Ok.inj success).symm
            exact inv
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
  · simp [RootsWithin, alloc.vec.Vec.with_capacity]

private theorem integer_node_leaf {value : I64} {node : ssa.LitNode}
    (run : int_node value = ok node) : literalChildren node = [] := by
  unfold int_node at run
  obtain ⟨small, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases small
  · simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    rfl
  · obtain rfl := (Result.ok_injective run).symm
    rfl

/-- Every child retained by a successful node conversion lies within the
decoded term's arena at its actual conversion offset. -/
theorem converted_literal_children {term : EtfTerm} {i : Usize}
    {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {base : U32} {node : ssa.LitNode}
    (bounds : DecodedChildrenWithin term)
    (run : convert_node term i atoms base = ok (.Ok node)) :
    ∀ child ∈ literalChildren node, child.val < base.val + term.nodes.val.length := by
  unfold convert_node at run
  obtain ⟨source, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
  have bounded := bounds source (atIndex ▸ List.getElem_mem inside)
  cases source with
  | Int value =>
    obtain ⟨converted, make, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    simp [integer_node_leaf make]
  | BigInt _ _ | Binary _ _ =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    simp [literalChildren]
  | Atom text =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨id, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases id with
    | none =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    | some value =>
      obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
      simp [literalChildren]
  | Nil | FloatBits _ =>
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    simp [literalChildren]
  | Tuple el =>
    obtain ⟨elements, converted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    exact converted_tuple_children bounded converted
  | Cons head tail =>
    obtain ⟨h, sumH, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨t, sumT, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    have addH := UScalar.add_equiv base head
    have addT := UScalar.add_equiv base tail
    rw [sumH] at addH
    rw [sumT] at addT
    have bh := bounded head (by simp [decodedChildren])
    have bt := bounded tail (by simp [decodedChildren])
    have hBound : h.val < base.val + term.nodes.val.length := by
      have hEq : h.val = base.val + head.val := addH.2.1
      omega
    have tBound : t.val < base.val + term.nodes.val.length := by
      have tEq : t.val = base.val + tail.val := addT.2.1
      omega
    intro child member
    simp only [literalChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    exact member.elim (· ▸ hBound) (· ▸ tBound)
  | Map keys values =>
    obtain ⟨⟨outK, outV⟩, converted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
    have ⟨ks, vs⟩ := converted_map_children
      (fun key member => bounded key (List.mem_append_left _ member))
      (fun value member => bounded value (List.mem_append_right _ member)) converted
    intro child member
    rcases List.mem_append.mp member with key | value
    · exact ks child key
    · exact vs child value
  | Export _ _ _ =>
    obtain ⟨status, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases status with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok atom =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨status, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases status with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok atom =>
        simp only [bind_ok] at run
        obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective run)).symm
        simp [literalChildren]
  | NativeRecord _ _ _ keys values =>
    -- A literal with a repeated field name is an error (`record_keys_distinct`).
    obtain ⟨distinct, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · exact converted_record_children bounded run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run

/-- The real append loop preserves existing children and bounds new ones
by the final arena size, which permits forward references within the term. -/
theorem append_literal_bounds {term : EtfTerm} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {before after : Pool} {root : U32}
    (rootBound : term.root.val < term.nodes.val.length)
    (run : append_literal term atoms before = ok (.Ok root, after)) :
    after.val.length = before.val.length + term.nodes.val.length ∧ root.val < after.val.length ∧
      (ChildrenWithin before.val → DecodedChildrenWithin term → ChildrenWithin after.val) := by
  let base := UScalar.cast .U32 (alloc.vec.Vec.len before)
  have baseBound : base.val ≤ before.val.length := by
    dsimp only [base]
    rw [UScalar.cast_val_eq]
    exact Nat.mod_le ..
  unfold append_literal at run
  simp only [lift, bind_ok] at run
  let body (cursor : Pool × Usize) :=
    append_literal_loop.body term atoms base cursor.1 cursor.2
  let Inv (cursor : Pool × Usize) :=
    cursor.1.val.length = before.val.length + cursor.2.val ∧ cursor.2.val ≤ term.nodes.val.length ∧
      (ChildrenWithin before.val → DecodedChildrenWithin term →
        ChildrenBelow cursor.1.val (before.val.length + term.nodes.val.length))
  let Post (out : core.result.Result U32 CompileError × Pool) :=
    ∀ root, out.1 = .Ok root →
      out.2.val.length = before.val.length + term.nodes.val.length ∧ root.val < out.2.val.length ∧
        (ChildrenWithin before.val → DecodedChildrenWithin term → ChildrenWithin out.2.val)
  have start : Inv (before, 0#usize) := by
    refine ⟨by simp, by simp, ?_⟩
    intro old _ node present child member
    exact (old node present child member).trans_le (Nat.le_add_right ..)
  have result := loop_success body Inv Post ?_ ?_ _ _ start run
  · exact result root rfl
  · rintro ⟨pool, i⟩ out ⟨size, within, children⟩ step
    change pool.val.length = before.val.length + i.val at size
    change i.val ≤ term.nodes.val.length at within
    simp only [body, append_literal_loop.body] at step
    split at step
    · rename_i inside
      obtain ⟨converted, conversion, step⟩ := (bind_eq_ok _ _ _).mp step
      cases converted with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok node =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        have equal := ControlFlow.cont.inj (Result.ok_injective step)
        subst out
        have index := BeamcProofs.Ssa.add1_ok _ _ advanced
        change i.val < term.nodes.val.length at inside
        dsimp only [Inv]
        refine ⟨?_, by rw [index]; omega, ?_⟩
        · rw [push_ok _ _ _ pushed, List.length_append, size, index]
          rfl
        · intro old decoded candidate present child member
          rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at present
          rcases present with prior | rfl
          · exact children old decoded candidate prior child member
          · exact (converted_literal_children decoded conversion child member).trans_le
              (Nat.add_le_add_right baseBound _)
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨pool, i⟩ out ⟨size, within, children⟩ step root success
    change pool.val.length = before.val.length + i.val at size
    change i.val ≤ term.nodes.val.length at within
    simp only [body, append_literal_loop.body] at step
    split at step
    · obtain ⟨converted, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases converted with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        cases success
      | Ok node =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i stop
      obtain ⟨computed, addition, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj success
      change ¬ i.val < term.nodes.val.length at stop
      have endAt : i.val = term.nodes.val.length := by omega
      have sum := UScalar.add_equiv base term.root
      rw [addition] at sum
      have sumVal : computed.val = base.val + term.root.val := sum.2.1
      change pool.val.length = before.val.length + term.nodes.val.length ∧
        computed.val < pool.val.length ∧
        (ChildrenWithin before.val → DecodedChildrenWithin term → ChildrenWithin pool.val)
      have width : pool.val.length = before.val.length + term.nodes.val.length := by omega
      refine ⟨width, by omega, ?_⟩
      intro old decoded
      unfold ChildrenWithin
      rw [width]
      exact children old decoded


/-- A validated decoded root remains valid after rebasing into the pool. -/
theorem append_literal_root {term : EtfTerm} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {before after : Pool} {root : U32} (rootBound : term.root.val < term.nodes.val.length)
    (run : append_literal term atoms before = ok (.Ok root, after)) :
    after.val.length = before.val.length + term.nodes.val.length ∧ root.val < after.val.length := by
  obtain ⟨length, root, _⟩ := append_literal_bounds rootBound run
  exact ⟨length, root⟩

/-- Successful production module-literal construction preserves closure
when its decoded rows carry valid child indices. -/
theorem module_literal_bounds {decoded : Slice EtfTerm} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {before after : Pool} {roots : Ids} (bounded : DecodedRoots decoded.val)
    (run : module_literals decoded atoms before = ok (.Ok roots, after)) :
    before.val.length ≤ after.val.length ∧ RootsWithin roots after.val.length ∧
      (ChildrenWithin before.val → (∀ term ∈ decoded.val, DecodedChildrenWithin term) →
        ChildrenWithin after.val) := by
  unfold module_literals module_literals_loop at run
  let body (cursor : Pool × Ids × Usize) :=
    module_literals_loop.body decoded atoms cursor.1 cursor.2.1 cursor.2.2
  let Inv (cursor : Pool × Ids × Usize) :=
    before.val.length ≤ cursor.1.val.length ∧ RootsWithin cursor.2.1 cursor.1.val.length ∧
      (ChildrenWithin before.val → (∀ term ∈ decoded.val, DecodedChildrenWithin term) →
        ChildrenWithin cursor.1.val)
  let Post (out : core.result.Result Ids CompileError × Pool) :=
    ∀ roots, out.1 = .Ok roots → before.val.length ≤ out.2.val.length ∧ RootsWithin roots out.2.val.length ∧
      (ChildrenWithin before.val → (∀ term ∈ decoded.val, DecodedChildrenWithin term) →
        ChildrenWithin out.2.val)
  refine (loop_success body Inv Post ?_ ?_ _ _ ?_ run) roots rfl
  · rintro ⟨pool, map, i⟩ next ⟨size, closed, children⟩ step
    change before.val.length ≤ pool.val.length at size
    change RootsWithin map pool.val.length at closed
    simp only [body, module_literals_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨term, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, updated⟩, appended, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err => cases Result.ok_injective step
      | Ok root =>
        obtain ⟨map', pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨inside, read⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ indexed
        have member : term ∈ decoded.val := read ▸ List.getElem_mem inside
        obtain ⟨width, valid, closedAfter⟩ := append_literal_bounds (bounded term member) appended
        refine ⟨by change _ ≤ updated.val.length; omega, ?_, ?_⟩
        · intro id present
          change id ∈ map'.val at present
          rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at present
          rcases present with prev | rfl
          · have old := closed id prev
            change id.val < updated.val.length
            omega
          · exact valid
        · intro old decodedChildren
          exact closedAfter (children old decodedChildren) (decodedChildren term member)
  · rintro ⟨pool, map, i⟩ out inv step roots ok
    simp only [body, module_literals_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj ok
      exact inv
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases ok
      | Ok root =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · exact ⟨Nat.le_refl _, by simp [RootsWithin, alloc.vec.Vec.with_capacity], fun closed _ => closed⟩


private theorem collected_module_property {m : beam.BeamModule} {collector after : BeamcCore.Lift.ssa.atoms.AtomCollector}
    {terms : alloc.vec.Vec EtfTerm} {property : EtfTerm → Prop}
    (decode : ∀ bytes term, beam.etf.decode_etf bytes = ok (.Ok term) → property term)
    (run : collect_module m collector = ok (.Ok terms, after)) :
    ∀ term ∈ terms.val, property term := by
  unfold collect_module at run
  obtain ⟨⟨literals, atoms⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold collect_module_loop1 at run
  let body (cursor : BeamcCore.Lift.ssa.atoms.AtomCollector × alloc.vec.Vec EtfTerm × Usize) :=
    collect_module_loop1.body literals cursor.1 cursor.2.1 cursor.2.2
  let Inv (cursor : BeamcCore.Lift.ssa.atoms.AtomCollector × alloc.vec.Vec EtfTerm × Usize) := ∀ term ∈ cursor.2.1.val, property term
  let Post (out : core.result.Result (alloc.vec.Vec EtfTerm) CompileError × BeamcCore.Lift.ssa.atoms.AtomCollector) :=
    ∀ ts, out.1 = .Ok ts → ∀ term ∈ ts.val, property term
  refine (loop_success body Inv Post ?_ ?_ _ _ ?_ run) terms rfl
  · rintro ⟨col, before, i⟩ out inv step
    simp only [body, collect_module_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, parsed, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok term =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨updated, appended, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        intro node member
        change node ∈ updated.val at member
        rw [push_ok _ _ _ appended, List.mem_append, List.mem_singleton] at member
        rcases member with before | rfl
        · exact inv node before
        · exact decode _ _ parsed
    · cases Result.ok_injective step
  · rintro ⟨col, before, i⟩ out inv step ts success
    simp only [body, collect_module_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        cases success
      | Ok term =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj success
      exact inv
  · simp [Inv, alloc.vec.Vec.with_capacity]

private abbrev Decoded := alloc.vec.Vec (alloc.vec.Vec EtfTerm)

private def CollectedRoots (decoded : List (alloc.vec.Vec EtfTerm)) : Prop :=
  ∀ terms ∈ decoded, DecodedRoots terms.val

private theorem collected_input_property {prog : BeamcCore.Lift.beam.BeamProgram} {collector after : BeamcCore.Lift.ssa.atoms.AtomCollector}
    {bases : Ids} {decoded : Decoded} {property : EtfTerm → Prop}
    (decode : ∀ bytes term, beam.etf.decode_etf bytes = ok (.Ok term) → property term)
    (run : collect_input_modules prog collector = ok (.Ok (bases, decoded), after)) :
    ∀ group ∈ decoded.val, ∀ term ∈ group.val, property term := by
  replace run := (BeamcProofs.Lift.AtomTable.collect_input_modules_ok run).1
  unfold collect_modules collect_modules_loop at run
  refine (loop_success _ (fun (c : BeamcCore.Lift.ssa.atoms.AtomCollector × Ids × Decoded × Usize) =>
    ∀ group ∈ c.2.2.1.val, ∀ term ∈ group.val, property term)
    (fun (out : core.result.Result (Ids × Decoded) CompileError × BeamcCore.Lift.ssa.atoms.AtomCollector) =>
      ∀ r, out.1 = .Ok r → ∀ group ∈ r.2.val, ∀ term ∈ group.val, property term) ?_ ?_ _ _ ?_ run) (bases, decoded) rfl
  · rintro ⟨col, idx, terms, i⟩ out inv step
    simp only [collect_modules_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, collected, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err => cases Result.ok_injective step
      | Ok ts =>
        obtain ⟨updated, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        intro group member
        change group ∈ updated.val at member
        rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at member
        rcases member with prior | rfl
        · exact inv group prior
        · exact collected_module_property decode collected
  · rintro ⟨col, idx, terms, i⟩ out inv step rows success
    simp only [collect_modules_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := (core.result.Result.Ok.inj success).symm
      exact inv
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
      | Ok ts =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · simp [alloc.vec.Vec.with_capacity]

private theorem register_function_pool {mi : Usize} {m : beam.BeamModule} {modAtom : U32}
    {atomMap labelFunc labels : Slice U32} {before after : Tables} {row : Usize × Usize × Usize}
    {r : core.result.Result Unit CompileError}
    (run : register_function mi m modAtom atomMap labelFunc before row = ok (r, labels, after)) :
    after.literals = before.literals := by
  rcases row with ⟨start, info, finish⟩
  unfold register_function at run
  repeat' first
    | (solve | obtain ⟨_, _, rfl⟩ := (Result.ok_injective run).symm; rfl)
    | simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, lift, bind_ok] at run
    | obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run

private theorem module_functions_pool {mi : Usize} {m : beam.BeamModule} {modAtom : U32}
    {atomMap : Slice U32} {before after : Tables} {labels : Ids}
    (run : module_functions mi m modAtom atomMap before = ok (.Ok labels, after)) :
    after.literals = before.literals := by
  unfold module_functions at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨scan, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases scan with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok functions =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    unfold module_functions_loop at run
    refine loop_success _ (fun (c : Tables × Ids × Usize) => c.1.literals = before.literals)
      (fun (out : core.result.Result Ids CompileError × Tables) => out.2.literals = before.literals)
      ?_ ?_ _ _ rfl run
    · rintro ⟨table, label, f⟩ next inv step
      simp only [module_functions_loop.body] at step
      split at step
      · cases Result.ok_injective step
      · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [lift, bind_ok] at step
        obtain ⟨⟨r, _, updated⟩, registered, step⟩ := (bind_eq_ok _ _ _).mp step
        cases r with
        | Err err => cases Result.ok_injective step
        | Ok value =>
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          exact (register_function_pool registered).trans inv
    · rintro ⟨table, label, f⟩ out inv step
      simp only [module_functions_loop.body] at step
      split at step
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact inv
      · obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [lift, bind_ok] at step
        obtain ⟨⟨r, _, updated⟩, registered, step⟩ := (bind_eq_ok _ _ _).mp step
        cases r with
        | Err err =>
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact (register_function_pool registered).trans inv
        | Ok value => cases Result.ok_injective step

private theorem build_module_bounds {mi : Usize} {base : Usize} {m : beam.BeamModule}
    {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {decoded : Slice EtfTerm} {before after : Tables} {ctx : ModCtx}
    (valid : DecodedRoots decoded.val)
    (run : build_module mi m atoms base decoded before = ok (.Ok ctx, after)) :
    before.literals.val.length ≤ after.literals.val.length ∧ RootsWithin ctx.lit_map after.literals.val.length ∧
      (ChildrenWithin before.literals.val → (∀ term ∈ decoded.val, DecodedChildrenWithin term) →
        ChildrenWithin after.literals.val) := by
  unfold build_module at run
  obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, lits⟩, compiled, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok roots =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue roots)) _ = _ at run
    rw [bind_ok] at run
    obtain ⟨⟨r, tab⟩, functions, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok labels =>
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue labels)) _ = _ at run
      rw [bind_ok] at run
      obtain ⟨⟨r, exports⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok value =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at run
        rw [bind_ok] at run
        obtain ⟨ctxEq, afterEq⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain rfl := (core.result.Result.Ok.inj ctxEq).symm
        subst after
        have pool := module_functions_pool functions
        change tab.literals = lits at pool
        change before.literals.val.length ≤ tab.literals.val.length ∧ RootsWithin roots tab.literals.val.length ∧
          (ChildrenWithin before.literals.val → (∀ term ∈ decoded.val, DecodedChildrenWithin term) →
            ChildrenWithin tab.literals.val)
        rw [pool]
        exact module_literal_bounds valid compiled

private def ModuleRoots (mods : List ModCtx) (size : Nat) : Prop :=
  ∀ mc ∈ mods, RootsWithin mc.lit_map size

private theorem built_table_bounds {prog : BeamcCore.Lift.beam.BeamProgram} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {bases : Slice U32} {decoded : Slice (alloc.vec.Vec EtfTerm)} {before after : Tables}
    {mods : alloc.vec.Vec ModCtx} {keys : alloc.vec.Vec (U64 × U32)}
    (valid : CollectedRoots decoded.val)
    (run : build_module_tables prog atoms bases decoded before = ok (.Ok (mods, keys), after)) :
    ModuleRoots mods.val after.literals.val.length ∧
      (ChildrenWithin before.literals.val →
        (∀ group ∈ decoded.val, ∀ term ∈ group.val, DecodedChildrenWithin term) →
        ChildrenWithin after.literals.val) := by
  unfold build_module_tables build_module_tables_loop at run
  refine (loop_success _ (fun (c : Tables × alloc.vec.Vec ModCtx × alloc.vec.Vec (U64 × U32) × Usize) =>
    ModuleRoots c.2.1.val c.1.literals.val.length ∧
      (ChildrenWithin before.literals.val →
        (∀ group ∈ decoded.val, ∀ term ∈ group.val, DecodedChildrenWithin term) →
        ChildrenWithin c.1.literals.val))
    (fun (res : core.result.Result (alloc.vec.Vec ModCtx × alloc.vec.Vec (U64 × U32)) CompileError × Tables) =>
      ∀ rows, res.1 = .Ok rows → ModuleRoots rows.1.val res.2.literals.val.length ∧
        (ChildrenWithin before.literals.val →
          (∀ group ∈ decoded.val, ∀ term ∈ group.val, DecodedChildrenWithin term) →
          ChildrenWithin res.2.literals.val)) ?_ ?_ _ _ ?_ run) (mods, keys) rfl
  · rintro ⟨tab, prior, keys, index⟩ next ⟨inv, priorChildren⟩ step
    simp only [build_module_tables_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨decodedRow, fetched, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, updated⟩, built, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err => cases Result.ok_injective step
      | Ok ctx =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨mods', pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨i, read⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ fetched
        have atRow : decodedRow ∈ decoded.val := read ▸ List.getElem_mem i
        have inputs : DecodedRoots (alloc.vec.Vec.deref decodedRow).val := by
          rw [BeamcProofs.Ssa.deref_val]
          exact valid _ atRow
        obtain ⟨growth, new, children⟩ := build_module_bounds inputs built
        refine ⟨?_, ?_⟩
        · intro mc member
          change mc ∈ mods'.val at member
          rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at member
          rcases member with existing | rfl
          · exact fun root h => (inv mc existing root h).trans_le growth
          · exact new
        · intro old decodedBound
          exact children (priorChildren old decodedBound)
            (by simpa only [BeamcProofs.Ssa.deref_val] using decodedBound decodedRow atRow)
  · rintro ⟨tab, prior, keys, index⟩ result inv step rows success
    simp only [build_module_tables_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := (core.result.Result.Ok.inj success).symm
      exact inv
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
      | Ok ctx =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · exact ⟨by simp [ModuleRoots, alloc.vec.Vec.with_capacity], fun old _ => old⟩

private def PoolGrowth (old new : Pool) : Prop :=
  old.val <+: new.val ∧ (ChildrenWithin old.val → ChildrenWithin new.val)

private theorem pool_growth_refl (pool : Pool) : PoolGrowth pool pool :=
  ⟨List.prefix_refl _, id⟩

private theorem pool_growth_trans {first middle last : Pool}
    (before : PoolGrowth first middle) (after : PoolGrowth middle last) :
    PoolGrowth first last :=
  ⟨before.1.trans after.1, fun closed => after.2 (before.2 closed)⟩

private theorem bigint_node_leaf {bytes : Slice U8} {node : ssa.LitNode}
    (run : bigint_node bytes = ok node) : literalChildren node = [] := by
  unfold bigint_node at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
    rfl
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
    rfl

private def DefaultRoots (defaults : alloc.vec.Vec (Option U32)) (size : Nat) : Prop :=
  ∀ root, some root ∈ defaults.val → root.val < size

private abbrev RecordRows := alloc.vec.Vec ssa.SsaRecordDef
private abbrev ModuleRows := Slice ModCtx

private def RecordDefaultsWithin (records : RecordRows) (size : Nat) : Prop :=
  ∀ row ∈ records.val, DefaultRoots row.field_defaults size

private theorem pushed_default_roots {defaults next : alloc.vec.Vec (Option U32)}
    {value : Option U32} {size : Nat} (prior : DefaultRoots defaults size)
    (bounded : ∀ root, value = some root → root.val < size)
    (run : alloc.vec.Vec.push defaults value = ok next) : DefaultRoots next size := by
  intro root member
  rw [push_ok _ _ _ run, List.mem_append, List.mem_singleton] at member
  exact member.elim (prior root) (fun equal => bounded root equal.symm)

private theorem default_node_bounds {default : Option beam.BeamArg} {mc : ModCtx} {old new : Pool}
    {r : core.result.Result (Option U32) CompileError}
    (roots : RootsWithin mc.lit_map old.val.length)
    (run : default_node default mc old = ok (r, new)) :
    PoolGrowth old new ∧ (∀ root, r = .Ok (some root) → root.val < new.val.length) := by
  have unchanged (result : core.result.Result (Option U32) CompileError)
      (bounded : ∀ root, result = .Ok (some root) → root.val < old.val.length)
      (same : ok (result, old) = ok (r, new)) :
      PoolGrowth old new ∧ (∀ root, r = .Ok (some root) → root.val < new.val.length) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
    exact ⟨pool_growth_refl _, bounded⟩
  have appended {node : ssa.LitNode} {pool : Pool} {last : Usize}
      (pushed : alloc.vec.Vec.push old node = ok pool) (leaf : literalChildren node = [])
      (offset : pool.len - 1#usize = ok last)
      (same : ok (.Ok (some (UScalar.cast .U32 last)), pool) = ok (r, new)) :
      PoolGrowth old new ∧ (∀ root, r = .Ok (some root) → root.val < new.val.length) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
    have contents := push_ok _ _ _ pushed
    have growth : old.val.length ≤ pool.val.length := by
      rw [contents, List.length_append]
      exact Nat.le_add_right ..
    refine ⟨⟨by rw [contents]; exact List.prefix_append _ _, ?_⟩, ?_⟩
    · intro closed value member child edge
      rw [contents, List.mem_append, List.mem_singleton] at member
      rcases member with existing | rfl
      · exact (closed value existing child edge).trans_le growth
      · simp [leaf] at edge
    · intro root eq
      obtain rfl := Option.some.inj (core.result.Result.Ok.inj eq).symm
      rw [UScalar.cast_val_eq]
      have subtraction := UScalar.sub_equiv pool.len 1#usize
      rw [offset] at subtraction
      have length : pool.val.length = last.val + 1 := subtraction.2.1
      exact (Nat.mod_le ..).trans_lt (by omega)
  cases default with
  | none => exact unchanged _ (fun _ eq => by cases eq) run
  | some arg =>
    cases arg <;> simp only [default_node, lift, bind_ok] at run
    case LiteralInt | BigInt =>
      obtain ⟨_, made, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, offset, run⟩ := (bind_eq_ok _ _ _).mp run
      apply appended pushed _ offset run
      first | exact integer_node_leaf made | exact bigint_node_leaf made
    case Atom =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, offset, run⟩ := (bind_eq_ok _ _ _).mp run
      exact appended pushed rfl offset run
    case FloatBits | Nil =>
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, offset, run⟩ := (bind_eq_ok _ _ _).mp run
      exact appended pushed rfl offset run
    case LiteralRef =>
      obtain ⟨_, read, run⟩ := (bind_eq_ok _ _ _).mp run
      refine unchanged _ (fun root eq => ?_) run
      obtain rfl := Option.some.inj (core.result.Result.Ok.inj eq).symm
      obtain ⟨present, slot⟩ := vidx_ok _ _ _ read
      exact roots _ (slot ▸ List.getElem_mem present)
    all_goals
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      exact unchanged _ (fun _ eq => by cases eq) run

private theorem lowered_record_bounds {r : beam.NativeRecordDef} {mc : ModCtx} {old new : Pool}
    {result : core.result.Result BeamcCore.Opt.ssa.SsaRecordDef CompileError}
    (roots : RootsWithin mc.lit_map old.val.length)
    (run : lower_record r mc old = ok (result, new)) :
    PoolGrowth old new ∧
      (∀ row, result = .Ok row → DefaultRoots row.field_defaults new.val.length) := by
  unfold lower_record lower_record_loop at run
  refine loop_success _ (fun (c : Pool × Ids × alloc.vec.Vec (Option U32) × Usize) =>
    PoolGrowth old c.1 ∧ DefaultRoots c.2.2.1 c.1.val.length)
    (fun res => PoolGrowth old res.2 ∧
      ∀ row, res.1 = .Ok row → DefaultRoots row.field_defaults res.2.val.length)
    ?_ ?_ _ _ ⟨pool_growth_refl _, by simp [DefaultRoots, alloc.vec.Vec.with_capacity]⟩ run
  · rintro ⟨pool, atoms, defaults, i⟩ next ⟨growth, bounded⟩ step
    simp only [lower_record_loop.body] at step
    split at step
    · split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨status, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        | Ok value =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
          rw [bind_ok] at step
          obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          obtain ⟨increased, root⟩ := default_node_bounds
            (fun _ member => (roots _ member).trans_le growth.1.length_le) lowered
          exact ⟨pool_growth_trans growth increased,
            pushed_default_roots (fun _ member => (bounded _ member).trans_le increased.1.length_le)
              (fun id eq => root id (congrArg core.result.Result.Ok eq)) pushed⟩
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨pool, atoms, defaults, i⟩ out ⟨growth, bounded⟩ step
    simp only [lower_record_loop.body] at step
    split at step
    · split at step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨status, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
        cases status with
        | Err err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
          subst out
          have increased := (default_node_bounds
            (fun _ member => (roots _ member).trans_le growth.1.length_le) lowered).1
          exact ⟨pool_growth_trans growth increased, fun _ impossible => by cases impossible⟩
        | Ok value =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
          rw [bind_ok] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨growth, fun _ eq => (core.result.Result.Ok.inj eq) ▸ bounded⟩
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨growth, fun _ eq => (core.result.Result.Ok.inj eq) ▸ bounded⟩

private theorem lowered_module_records_bounds {m : beam.BeamModule} {ctx : ModCtx} {old new : Pool}
    {records output : RecordRows} {result : core.result.Result Unit CompileError}
    (roots : RootsWithin ctx.lit_map old.val.length)
    (prior : RecordDefaultsWithin records old.val.length)
    (run : lower_module_records m ctx old records = ok (result, new, output)) :
    PoolGrowth old new ∧ RecordDefaultsWithin output new.val.length := by
  unfold lower_module_records lower_module_records_loop at run
  refine loop_success _ (fun (c : Pool × RecordRows × Usize) =>
    PoolGrowth old c.1 ∧ RecordDefaultsWithin c.2.1 c.1.val.length)
    (fun res => PoolGrowth old res.2.1 ∧ RecordDefaultsWithin res.2.2 res.2.1.val.length)
    ?_ ?_ _ _ ⟨pool_growth_refl _, prior⟩ run
  · rintro ⟨pool, rows, i⟩ next ⟨growth, bounded⟩ step
    simp only [lower_module_records_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok value =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
        rw [bind_ok] at step
        obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨increased, defaults⟩ := lowered_record_bounds
          (fun _ member => (roots _ member).trans_le growth.1.length_le) lowered
        refine ⟨pool_growth_trans growth increased, ?_⟩
        intro row member
        rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at member
        rcases member with existing | rfl
        · exact fun _ edge => (bounded row existing _ edge).trans_le increased.1.length_le
        · exact defaults _ rfl
    · cases Result.ok_injective step
  · rintro ⟨pool, rows, i⟩ out ⟨growth, bounded⟩ step
    simp only [lower_module_records_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        have increased := (lowered_record_bounds
          (fun _ member => (roots _ member).trans_le growth.1.length_le) lowered).1
        exact ⟨pool_growth_trans growth increased,
          fun row member root edge => (bounded row member root edge).trans_le increased.1.length_le⟩
      | Ok value =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
        rw [bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨growth, bounded⟩

private theorem resolved_row_bounds {m : beam.BeamModule} {exports deferred : Slice (U64 × U32)}
    {ctx updated : ModCtx} {old new : Pool} {records output : RecordRows}
    {result : core.result.Result Unit CompileError}
    (roots : RootsWithin ctx.lit_map old.val.length)
    (prior : RecordDefaultsWithin records old.val.length)
    (run : resolve_module_tables_row m exports deferred ctx old records = ok (result, updated, new, output)) :
    updated.lit_map = ctx.lit_map ∧ PoolGrowth old new ∧ RecordDefaultsWithin output new.val.length := by
  unfold resolve_module_tables_row at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    obtain ⟨_, rfl, rfl, rfl⟩ := run
    exact ⟨rfl, pool_growth_refl _, prior⟩
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨_, _, _⟩, lowered, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, tail⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨ctxEq, tail⟩ := Prod.mk.inj tail
    obtain ⟨poolEq, rowsEq⟩ := Prod.mk.inj tail
    subst updated new output
    exact ⟨rfl, lowered_module_records_bounds (ctx := { ctx with imports := value }) roots prior lowered⟩

private theorem resolved_table_bounds {prog : BeamcCore.Lift.beam.BeamProgram} {exports deferred : Slice (U64 × U32)}
    {mods updated : ModuleRows} {old new : Pool} {records : RecordRows}
    (bounded : ModuleRoots mods.val old.val.length)
    (run : resolve_module_tables prog exports deferred mods old = ok (.Ok records, updated, new)) :
    ModuleRoots updated.val new.val.length ∧ PoolGrowth old new ∧ RecordDefaultsWithin records new.val.length := by
  unfold resolve_module_tables resolve_module_tables_loop at run
  refine (loop_success _ (fun (c : ModuleRows × Pool × RecordRows × Usize) =>
    ModuleRoots c.1.val c.2.1.val.length ∧ PoolGrowth old c.2.1 ∧
      RecordDefaultsWithin c.2.2.1 c.2.1.val.length)
    (fun (res : core.result.Result RecordRows CompileError × ModuleRows × Pool) =>
      ∀ r, res.1 = .Ok r → ModuleRoots res.2.1.val res.2.2.val.length ∧ PoolGrowth old res.2.2 ∧
        RecordDefaultsWithin r res.2.2.val.length)
    ?_ ?_ _ _ ⟨bounded, pool_growth_refl _, by simp [RecordDefaultsWithin, alloc.vec.Vec.new]⟩ run) records rfl
  · rintro ⟨mods, pool, rows, i⟩ next inv step
    simp only [resolve_module_tables_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ctx, back⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨result, mc, lits, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Err err => cases Result.ok_injective step
      | Ok value =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        unfold Slice.index_mut_usize at indexed
        obtain ⟨before, fetched, indexed⟩ := (bind_eq_ok _ _ _).mp indexed
        obtain ⟨inside, read⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ fetched
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective indexed)
        have present : before ∈ mods.val := read ▸ List.getElem_mem inside
        obtain ⟨same, growth, defaults⟩ := resolved_row_bounds (inv.1 before present) inv.2.2 lowered
        refine ⟨?_, pool_growth_trans inv.2.1 growth, defaults⟩
        intro context member root rooted
        change context ∈ (mods.set i mc).val at member
        rw [Slice.set_val_eq] at member
        obtain ⟨j, atIndex⟩ := List.mem_iff_getElem?.mp member
        by_cases equal : i.val = j
        · subst j
          rw [List.getElem?_set_self inside] at atIndex
          obtain rfl := Option.some.inj atIndex
          exact (inv.1 before present root (same ▸ rooted)).trans_le growth.1.length_le
        · rw [List.getElem?_set_ne equal] at atIndex
          exact (inv.1 context (List.mem_of_getElem? atIndex) root rooted).trans_le growth.1.length_le
  · rintro ⟨mods, pool, rows, i⟩ out inv step records success
    simp only [resolve_module_tables_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := (core.result.Result.Ok.inj success).symm
      exact inv
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨result, _, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
      | Ok value =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step

/-- Successful preparation bounds every module literal root. It also preserves
child bounds from the decoded input through module concatenation, import
resolution and native-record default lowering. -/
theorem prepared_literal_arena_bounds {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {deferOnLoad : Bool} (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan)) :
    (∀ ctx ∈ plan.ctx.mods.val, ∀ root ∈ ctx.lit_map.val, root.val < plan.literals.val.length) ∧
      ChildrenWithin plan.literals.val ∧
      RecordDefaultsWithin plan.records plan.literals.val.length := by
  unfold lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, collect, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, _⟩, build, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    cases built with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, keys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, keys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        have decodedBound : CollectedRoots decoded.val :=
          collected_input_property (fun _ _ => decoded_root_in_bounds) collect
        obtain ⟨original, originalChildren⟩ := built_table_bounds
          (by simpa only [BeamcProofs.Ssa.deref_val] using decodedBound) build
        cases deferOnLoad
        case' false =>
          simp only [Bool.false_eq_true, ite_false] at prepared
        case' true =>
          simp only [ite_true] at prepared
          obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        all_goals
          obtain ⟨⟨resolved, _, _⟩, resolve, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          cases resolved with
          | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
          | Ok records =>
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
            rw [bind_ok] at prepared
            obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective prepared)).symm
            obtain ⟨roots, growth, defaults⟩ := resolved_table_bounds original resolve
            refine ⟨roots, growth.2 (originalChildren ?_ ?_), defaults⟩
            · simp [ChildrenWithin, ChildrenBelow, alloc.vec.Vec.new]
            · have bounded := collected_input_property (fun _ _ => decoded_children_in_bounds) collect
              simpa only [BeamcProofs.Ssa.deref_val] using bounded

/-- Each child in the prepared arena refers to a node of that arena. -/
theorem prepared_literal_children {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {deferOnLoad : Bool} (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan)) :
    ChildrenWithin plan.literals.val :=
  (prepared_literal_arena_bounds prepared).2.1

/-- The prepared arena's child bounds use the literal base of the
production emitter when its pool length is representable as U32. -/
theorem prepared_literal_children_at_base
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan} {deferOnLoad : Bool}
    (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan))
    (fits : plan.literals.val.length < 2 ^ 32)
    {node : ssa.LitNode} (member : node ∈ plan.literals.val)
    {child : U32} (edge : child ∈ literalChildren node) :
    child.val < (UScalar.cast .U32 plan.literals.len).val := by
  rw [UScalar.cast_val_eq]
  change child.val < plan.literals.val.length % 2 ^ 32
  rw [Nat.mod_eq_of_lt fits]
  exact prepared_literal_children prepared node member child edge

/-- Every literal map of a successfully prepared production program
refers inside the prepared arena. -/
theorem prepared_module_roots {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan} {ctx : ModCtx}
    {deferOnLoad : Bool} (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan))
    (member : ctx ∈ plan.ctx.mods.val) :
    ∀ root ∈ ctx.lit_map.val, root.val < plan.literals.val.length :=
  (prepared_literal_arena_bounds prepared).1 ctx member

/-- Every native-record default in the production plan refers inside its
final literal arena, including defaults that reuse a module literal root. -/
theorem prepared_record_defaults {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan} {deferOnLoad : Bool}
    (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan))
    {row : ssa.SsaRecordDef} (selected : row ∈ plan.records.val)
    {root : U32} (value : some root ∈ row.field_defaults.val) :
    root.val < plan.literals.val.length :=
  (prepared_literal_arena_bounds prepared).2.2 row selected root value

/-! ### What the prepared pool holds (`READ-IMM-LINK`, literals)

`append_literal` pushes every node of a decoded term, converted by `convert_node` against the base
`pool.len() as u32`, and returns the rebased root; later stages only push (`PoolGrowth`). So a
module's `lit_map[j]` is the root of its `j`-th decoded literal, whose nodes sit converted from the
pool position the term started at. -/

/-- `term` sits in `pool` from `start`: node `k`, converted against the base `start as u32`, at
`start + k`; `root` is that base plus the term's root. -/
def TermPlaced (atoms : BeamcCore.Lift.ssa.atoms.AtomTable) (pool : List ssa.LitNode) (term : EtfTerm)
    (start : Nat) (root : U32) : Prop :=
  ∃ base : U32, base.val = start % 2 ^ 32 ∧ root.val = base.val + term.root.val ∧
    ∀ k : Usize, k.val < term.nodes.val.length → ∃ node,
      convert_node term k atoms base = ok (.Ok node) ∧ pool[start + k.val]? = some node

theorem prefix_getElem? {α : Type} {l l' : List α} (grown : l <+: l') {i : Nat} {x : α}
    (h : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := grown
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem TermPlaced.extend {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {pool pool' : List ssa.LitNode}
    {term : EtfTerm} {start : Nat} {root : U32}
    (placed : TermPlaced atoms pool term start root) (grown : pool <+: pool') :
    TermPlaced atoms pool' term start root := by
  obtain ⟨base, b, r, nodes⟩ := placed
  exact ⟨base, b, r, fun k hk => (nodes k hk).imp fun _ h => ⟨h.1, prefix_getElem? grown h.2⟩⟩

/-- `append_literal` places the term at the pool's end and returns its rebased root. -/
theorem append_literal_content {term : EtfTerm} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {before after : Pool} {root : U32}
    (run : append_literal term atoms before = ok (.Ok root, after)) :
    before.val <+: after.val ∧ TermPlaced atoms after.val term before.val.length root := by
  let base := UScalar.cast .U32 (alloc.vec.Vec.len before)
  have baseVal : base.val = before.val.length % 2 ^ 32 := by
    dsimp only [base]
    rw [UScalar.cast_val_eq]
    rfl
  unfold append_literal at run
  simp only [lift, bind_ok] at run
  let body (cursor : Pool × Usize) := append_literal_loop.body term atoms base cursor.1 cursor.2
  let Inv (cursor : Pool × Usize) :=
    cursor.2.val ≤ term.nodes.val.length ∧ ∃ added : List ssa.LitNode,
      cursor.1.val = before.val ++ added ∧ added.length = cursor.2.val ∧
      ∀ k : Usize, k.val < cursor.2.val → ∃ node,
        convert_node term k atoms base = ok (.Ok node) ∧ added[k.val]? = some node
  let Post (out : core.result.Result U32 CompileError × Pool) :=
    ∀ root, out.1 = .Ok root →
      before.val <+: out.2.val ∧ TermPlaced atoms out.2.val term before.val.length root
  have start : Inv (before, 0#usize) :=
    ⟨by simp, [], by simp, by simp, fun k hk => by simp at hk⟩
  refine loop_success body Inv Post ?_ ?_ _ _ start run root rfl
  · rintro ⟨pool, i⟩ out ⟨within, added, contents, width, converted⟩ step
    change i.val ≤ term.nodes.val.length at within
    change added.length = i.val at width
    change ∀ k : Usize, k.val < i.val → _ at converted
    change pool.val = before.val ++ added at contents
    simp only [body, append_literal_loop.body] at step
    split at step
    · rename_i inside
      obtain ⟨r, conversion, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok node =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨pool', pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨next, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have index := BeamcProofs.Ssa.add1_ok _ _ advanced
        change i.val < term.nodes.val.length at inside
        dsimp only [Inv]
        refine ⟨by omega, added ++ [node], ?_, ?_, ?_⟩
        · rw [push_ok _ _ _ pushed, contents, List.append_assoc]
        · simp [width, index]
        · intro k hk
          change k.val < next.val at hk
          by_cases old : k.val < i.val
          · obtain ⟨n, c, found⟩ := converted k old
            exact ⟨n, c, by rw [List.getElem?_append_left (by omega)]; exact found⟩
          · have same : k = i := UScalar.eq_of_val_eq (by omega)
            subst same
            exact ⟨node, conversion, by
              rw [List.getElem?_append_right (by omega), width, Nat.sub_self]; rfl⟩
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨pool, i⟩ out ⟨within, added, contents, width, converted⟩ step root success
    change i.val ≤ term.nodes.val.length at within
    change added.length = i.val at width
    change ∀ k : Usize, k.val < i.val → _ at converted
    change pool.val = before.val ++ added at contents
    simp only [body, append_literal_loop.body] at step
    split at step
    · obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        cases success
      | Ok node =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i stop
      obtain ⟨computed, addition, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj success
      change ¬ i.val < term.nodes.val.length at stop
      have sum := UScalar.add_equiv base term.root
      rw [addition] at sum
      refine ⟨by change before.val <+: pool.val; rw [contents]; exact List.prefix_append _ _,
        base, baseVal, sum.2.1, ?_⟩
      intro k hk
      obtain ⟨n, c, found⟩ := converted k (by omega)
      refine ⟨n, c, ?_⟩
      change pool.val[_]? = _
      rw [contents, List.getElem?_append_right (by omega)]
      simpa using found

/-- A literal map whose entry `j` is the root of the placed term `terms[j]`. -/
def MapPlaced (atoms : BeamcCore.Lift.ssa.atoms.AtomTable) (pool : List ssa.LitNode)
    (terms : List EtfTerm) (map : List U32) : Prop :=
  ∀ (j : Nat) (id : U32), map[j]? = some id →
    ∃ term start, terms[j]? = some term ∧ TermPlaced atoms pool term start id

theorem MapPlaced.extend {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {pool pool' : List ssa.LitNode}
    {terms : List EtfTerm} {map : List U32}
    (placed : MapPlaced atoms pool terms map) (grown : pool <+: pool') :
    MapPlaced atoms pool' terms map := fun j id found =>
  (placed j id found).imp fun _ => Exists.imp fun _ h => ⟨h.1, h.2.extend grown⟩

/-- `module_literals` places each decoded term and records its root at the term's index. -/
theorem module_literals_content {decoded : Slice EtfTerm} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {before after : Pool} {map : Ids}
    (run : module_literals decoded atoms before = ok (.Ok map, after)) :
    before.val <+: after.val ∧ MapPlaced atoms after.val decoded.val map.val ∧
      map.val.length = decoded.val.length := by
  unfold module_literals module_literals_loop at run
  let body (cursor : Pool × Ids × Usize) :=
    module_literals_loop.body decoded atoms cursor.1 cursor.2.1 cursor.2.2
  let Inv (cursor : Pool × Ids × Usize) :=
    before.val <+: cursor.1.val ∧ cursor.2.1.val.length = cursor.2.2.val ∧
      MapPlaced atoms cursor.1.val decoded.val cursor.2.1.val
  let Post (out : core.result.Result Ids CompileError × Pool) :=
    ∀ map, out.1 = .Ok map → before.val <+: out.2.val ∧ MapPlaced atoms out.2.val decoded.val map.val ∧
      map.val.length = decoded.val.length
  refine (loop_success body Inv Post ?_ ?_ _ _ ?_ run) map rfl
  · rintro ⟨pool, map, i⟩ next ⟨grown, width, placed⟩ step
    change map.val.length = i.val at width
    simp only [body, module_literals_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨term, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, updated⟩, appended, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err => cases Result.ok_injective step
      | Ok root =>
        obtain ⟨map', pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨next', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨inside, read⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ indexed
        obtain ⟨more, here⟩ := append_literal_content appended
        have index := BeamcProofs.Ssa.add1_ok _ _ advanced
        dsimp only [Inv]
        refine ⟨grown.trans more, ?_, ?_⟩
        · rw [push_ok _ _ _ pushed, List.length_append, width, index]
          rfl
        · intro j id found
          rw [push_ok _ _ _ pushed] at found
          by_cases old : j < map.val.length
          · rw [List.getElem?_append_left old] at found
            exact (placed j id found).imp fun _ => Exists.imp fun _ h => ⟨h.1, h.2.extend more⟩
          · rw [List.getElem?_append_right (by omega)] at found
            have zero : j - map.val.length = 0 := by
              rcases h : j - map.val.length with _ | n
              · rfl
              · rw [h] at found
                simp at found
            rw [zero] at found
            simp only [List.getElem?_cons_zero, Option.some.injEq] at found
            subst found
            have atI : j = i.val := by omega
            subst atI
            refine ⟨term, pool.val.length, ?_, here⟩
            rw [List.getElem?_eq_getElem inside, read]
  · rintro ⟨pool, map, i⟩ out ⟨grown, width, placed⟩ step result success
    change map.val.length = i.val at width
    simp only [body, module_literals_loop.body] at step
    split at step
    · rename_i atEnd
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj success
      refine ⟨grown, placed, ?_⟩
      rw [width, atEnd]; simp
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
      | Ok root =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · exact ⟨List.prefix_refl _, by simp [alloc.vec.Vec.with_capacity],
      fun j id found => by simp [alloc.vec.Vec.with_capacity] at found⟩

/-- `build_module`'s atom-map loop hands back the atom table it read. -/
private theorem build_module_loop_atoms {v : alloc.vec.Vec String} {atoms atoms' : BeamcCore.Lift.ssa.atoms.AtomTable}
    {base : Usize} {map out : Ids} {a : Usize}
    (run : build_module_loop v atoms base map a = ok (atoms', out)) : atoms' = atoms := by
  unfold build_module_loop at run
  refine loop_success _ (fun _ => True) (fun (r : BeamcCore.Lift.ssa.atoms.AtomTable × Ids) => r.1 = atoms)
    ?_ ?_ _ _ trivial run
  · intros; trivial
  · rintro ⟨map, a⟩ out _ step
    simp only [build_module_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rfl

private theorem build_module_content {mi : Usize} {base : Usize} {m : beam.BeamModule}
    {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {decoded : Slice EtfTerm} {before after : Tables} {ctx : ModCtx}
    (run : build_module mi m atoms base decoded before = ok (.Ok ctx, after)) :
    before.literals.val <+: after.literals.val ∧
      MapPlaced atoms after.literals.val decoded.val ctx.lit_map.val ∧
      ctx.lit_map.val.length = decoded.val.length := by
  unfold build_module at run
  obtain ⟨⟨atoms1, _⟩, atomLoop, run⟩ := (bind_eq_ok _ _ _).mp run
  have sameAtoms := build_module_loop_atoms atomLoop
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, lits⟩, compiled, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok roots =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue roots)) _ = _ at run
    rw [bind_ok] at run
    obtain ⟨⟨r, tab⟩, functions, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok labels =>
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue labels)) _ = _ at run
      rw [bind_ok] at run
      obtain ⟨⟨r, exports⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok value =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at run
        rw [bind_ok] at run
        obtain ⟨ctxEq, afterEq⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain rfl := (core.result.Result.Ok.inj ctxEq).symm
        subst after
        have pool := module_functions_pool functions
        change tab.literals = lits at pool
        change before.literals.val <+: tab.literals.val ∧ MapPlaced atoms tab.literals.val decoded.val roots.val ∧
          roots.val.length = decoded.val.length
        rw [pool, ← sameAtoms]
        exact module_literals_content compiled

/-- Each built module's literal map against its decoded terms, by module index. -/
def ModulesPlaced (atoms : BeamcCore.Lift.ssa.atoms.AtomTable) (pool : List ssa.LitNode)
    (decoded : List (alloc.vec.Vec EtfTerm)) (mods : List ModCtx) : Prop :=
  ∀ (k : Nat) (mc : ModCtx), mods[k]? = some mc →
    ∃ terms, decoded[k]? = some terms ∧ MapPlaced atoms pool terms.val mc.lit_map.val ∧
      mc.lit_map.val.length = terms.val.length

private theorem built_table_content {prog : BeamcCore.Lift.beam.BeamProgram} {atoms : BeamcCore.Lift.ssa.atoms.AtomTable}
    {bases : Slice U32} {decoded : Slice (alloc.vec.Vec EtfTerm)} {before after : Tables}
    {mods : alloc.vec.Vec ModCtx} {keys : alloc.vec.Vec (U64 × U32)}
    (run : build_module_tables prog atoms bases decoded before = ok (.Ok (mods, keys), after)) :
    before.literals.val <+: after.literals.val ∧
      ModulesPlaced atoms after.literals.val decoded.val mods.val := by
  unfold build_module_tables build_module_tables_loop at run
  refine (loop_success _ (fun (c : Tables × alloc.vec.Vec ModCtx × alloc.vec.Vec (U64 × U32) × Usize) =>
    c.2.1.val.length = c.2.2.2.val ∧ before.literals.val <+: c.1.literals.val ∧
      ModulesPlaced atoms c.1.literals.val decoded.val c.2.1.val)
    (fun (res : core.result.Result (alloc.vec.Vec ModCtx × alloc.vec.Vec (U64 × U32)) CompileError × Tables) =>
      ∀ rows, res.1 = .Ok rows → before.literals.val <+: res.2.literals.val ∧
        ModulesPlaced atoms res.2.literals.val decoded.val rows.1.val) ?_ ?_ _ _ ?_ run) (mods, keys) rfl
  · rintro ⟨tab, prior, keys, index⟩ next ⟨width, grown, placed⟩ step
    change prior.val.length = index.val at width
    simp only [build_module_tables_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨decodedRow, fetched, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, updated⟩, built, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err => cases Result.ok_injective step
      | Ok ctx =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨mods', pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨next', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨inside, read⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ fetched
        obtain ⟨more, here, hereLen⟩ := build_module_content built
        have counted := BeamcProofs.Ssa.add1_ok _ _ advanced
        refine ⟨?_, grown.trans more, ?_⟩
        · change mods'.val.length = next'.val
          rw [push_ok _ _ _ pushed, List.length_append, width, counted]
          rfl
        · intro k mc found
          change mods'.val[k]? = some mc at found
          rw [push_ok _ _ _ pushed] at found
          by_cases old : k < prior.val.length
          · rw [List.getElem?_append_left old] at found
            obtain ⟨terms, atK, pl, len⟩ := placed k mc found
            exact ⟨terms, atK, pl.extend more, len⟩
          · rw [List.getElem?_append_right (by omega)] at found
            have zero : k - prior.val.length = 0 := by
              rcases h : k - prior.val.length with _ | n
              · rfl
              · rw [h] at found
                simp at found
            rw [zero] at found
            simp only [List.getElem?_cons_zero, Option.some.injEq] at found
            subst found
            have atI : k = index.val := by omega
            subst atI
            refine ⟨decodedRow, by rw [List.getElem?_eq_getElem inside, read], ?_, ?_⟩
            · simpa only [BeamcProofs.Ssa.deref_val] using here
            · simpa only [BeamcProofs.Ssa.deref_val] using hereLen
  · rintro ⟨tab, prior, keys, index⟩ result ⟨_, grown, placed⟩ step rows success
    simp only [build_module_tables_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := (core.result.Result.Ok.inj success).symm
      exact ⟨grown, placed⟩
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨status, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases status with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
      | Ok ctx =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · exact ⟨by simp [alloc.vec.Vec.with_capacity], List.prefix_refl _,
      fun k mc found => by simp [alloc.vec.Vec.with_capacity] at found⟩

/-- Import resolution keeps every module's literal map, by module index. -/
private def SameLitMaps (before after : List ModCtx) : Prop :=
  ∀ (k : Nat) (changed : ModCtx), after[k]? = some changed →
    ∃ mc, before[k]? = some mc ∧ changed.lit_map = mc.lit_map

private theorem resolve_row_lit_map {module : beam.BeamModule} {keys deferred : Slice (U64 × U32)}
    {ctx after : ModCtx} {literals literals' : Pool} {records records' : RecordRows} {r}
    (run : resolve_module_tables_row module keys deferred ctx literals records =
      ok (r, after, literals', records')) : after.lit_map = ctx.lit_map := by
  unfold resolve_module_tables_row at run
  obtain ⟨resolved, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases resolved with
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1]
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1]

private theorem same_lit_maps_set {mods current : List ModCtx} {i : Nat} {entry changed : ModCtx}
    (held : SameLitMaps mods current) (atI : current[i]? = some entry)
    (kept : changed.lit_map = entry.lit_map) : SameLitMaps mods (current.set i changed) := by
  intro k found' found
  by_cases here : i = k
  · subst here
    rw [List.getElem?_set_self'] at found
    obtain ⟨_, inside, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [atI] at inside
    obtain rfl := Option.some.inj inside
    obtain ⟨original, atOriginal, same⟩ := held i entry atI
    exact ⟨original, atOriginal, kept.trans same⟩
  · rw [List.getElem?_set_ne here] at found
    exact held k found' found

private theorem resolved_lit_maps {prog : BeamcCore.Lift.beam.BeamProgram} {exports deferred : Slice (U64 × U32)}
    {mods updated : ModuleRows} {old new : Pool} {records : RecordRows}
    (run : resolve_module_tables prog exports deferred mods old = ok (.Ok records, updated, new)) :
    SameLitMaps mods.val updated.val := by
  unfold resolve_module_tables resolve_module_tables_loop at run
  refine (loop_success _ (fun (c : ModuleRows × Pool × RecordRows × Usize) => SameLitMaps mods.val c.1.val)
    (fun (res : core.result.Result RecordRows CompileError × ModuleRows × Pool) =>
      SameLitMaps mods.val res.2.1.val) ?_ ?_ _ _ (fun k mc found => ⟨mc, found, rfl⟩) run)
  · rintro ⟨current, pool, rows, i⟩ next held step
    change SameLitMaps mods.val current.val at held
    simp only [resolve_module_tables_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ctx, back⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨result, mc, lits, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      have kept := resolve_row_lit_map lowered
      unfold Slice.index_mut_usize at indexed
      obtain ⟨before, fetched, indexed⟩ := (bind_eq_ok _ _ _).mp indexed
      obtain ⟨inside, read⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ fetched
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective indexed)
      have atI : current.val[i.val]? = some before := by
        rw [List.getElem?_eq_getElem inside, read]
      cases result with
      | Err err => cases Result.ok_injective step
      | Ok value =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        change SameLitMaps mods.val (current.set i mc).val
        rw [Slice.set_val_eq]
        exact same_lit_maps_set held atI kept
  · rintro ⟨current, pool, rows, i⟩ out held step
    change SameLitMaps mods.val current.val at held
    simp only [resolve_module_tables_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact held
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ctx, back⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨result, mc, lits, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      have kept := resolve_row_lit_map lowered
      unfold Slice.index_mut_usize at indexed
      obtain ⟨before, fetched, indexed⟩ := (bind_eq_ok _ _ _).mp indexed
      obtain ⟨inside, read⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ fetched
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective indexed)
      have atI : current.val[i.val]? = some before := by
        rw [List.getElem?_eq_getElem inside, read]
      cases result with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        change SameLitMaps mods.val (current.set i mc).val
        rw [Slice.set_val_eq]
        exact same_lit_maps_set held atI kept
      | Ok value =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step

/-- Decoded module `k`'s terms are the decodings of module `k`'s literal chunks, in order. -/
def DecodedAt (prog : BeamcCore.Lift.beam.BeamProgram) (decoded : List (alloc.vec.Vec EtfTerm)) : Prop :=
  ∀ (k : Nat) (terms : alloc.vec.Vec EtfTerm), decoded[k]? = some terms →
    ∃ m, prog.modules.val[k]? = some m ∧ terms.val.length = m.literals.val.length ∧
      ∀ (j : Nat) (term : EtfTerm), terms.val[j]? = some term → ∃ bytes,
        m.literals.val[j]? = some bytes ∧ beam.etf.decode_etf (alloc.vec.Vec.deref bytes) = ok (.Ok term)

private theorem collect_module_terms {m : beam.BeamModule} {collector after : BeamcCore.Lift.ssa.atoms.AtomCollector}
    {terms : alloc.vec.Vec EtfTerm}
    (run : collect_module m collector = ok (.Ok terms, after)) :
    terms.val.length = m.literals.val.length ∧
    ∀ (j : Nat) (term : EtfTerm), terms.val[j]? = some term → ∃ bytes,
      m.literals.val[j]? = some bytes ∧ beam.etf.decode_etf (alloc.vec.Vec.deref bytes) = ok (.Ok term) := by
  unfold collect_module at run
  obtain ⟨⟨literals, atoms⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := (BeamcProofs.Lift.AtomTable.module_loop0_atoms m _ collector 0#usize literals atoms rfl first).1
  unfold collect_module_loop1 at run
  let body (cursor : BeamcCore.Lift.ssa.atoms.AtomCollector × alloc.vec.Vec EtfTerm × Usize) :=
    collect_module_loop1.body m.literals cursor.1 cursor.2.1 cursor.2.2
  let Inv (cursor : BeamcCore.Lift.ssa.atoms.AtomCollector × alloc.vec.Vec EtfTerm × Usize) :=
    cursor.2.1.val.length = cursor.2.2.val ∧ cursor.2.2.val ≤ m.literals.val.length ∧
      ∀ (j : Nat) (term : EtfTerm), cursor.2.1.val[j]? = some term → ∃ bytes,
        m.literals.val[j]? = some bytes ∧ beam.etf.decode_etf (alloc.vec.Vec.deref bytes) = ok (.Ok term)
  let Post (out : core.result.Result (alloc.vec.Vec EtfTerm) CompileError × BeamcCore.Lift.ssa.atoms.AtomCollector) :=
    ∀ ts, out.1 = .Ok ts → ts.val.length = m.literals.val.length ∧
      ∀ (j : Nat) (term : EtfTerm), ts.val[j]? = some term → ∃ bytes,
      m.literals.val[j]? = some bytes ∧ beam.etf.decode_etf (alloc.vec.Vec.deref bytes) = ok (.Ok term)
  refine (loop_success body Inv Post ?_ ?_ _ _ ?_ run) terms rfl
  · rintro ⟨col, before, i⟩ out ⟨width, bound, held⟩ step
    change before.val.length = i.val at width
    change i.val ≤ m.literals.val.length at bound
    simp only [body, collect_module_loop1.body] at step
    split at step
    · rename_i hlt
      have hlt' : i.val < m.literals.val.length := by
        have : i.val < (alloc.vec.Vec.len m.literals).val := by
          first | exact hlt | exact UScalar.lt_equiv.mp hlt | simpa using hlt
        simpa [alloc.vec.Vec.len] using this
      obtain ⟨bytes, fetched, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, parsed, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
      | Ok term =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨updated, appended, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨next, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨inside, read⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok fetched
        have index := BeamcProofs.Ssa.add1_ok _ _ advanced
        refine ⟨?_, ?_, ?_⟩
        · change updated.val.length = next.val
          rw [push_ok _ _ _ appended, List.length_append, width, index]
          rfl
        · change next.val ≤ m.literals.val.length
          rw [index]; omega
        · intro j term' found
          change updated.val[j]? = some term' at found
          rw [push_ok _ _ _ appended] at found
          by_cases old : j < before.val.length
          · rw [List.getElem?_append_left old] at found
            exact held j term' found
          · rw [List.getElem?_append_right (by omega)] at found
            have zero : j - before.val.length = 0 := by
              rcases h : j - before.val.length with _ | n
              · rfl
              · rw [h] at found
                simp at found
            rw [zero] at found
            simp only [List.getElem?_cons_zero, Option.some.injEq] at found
            subst found
            have atI : j = i.val := by omega
            subst atI
            exact ⟨bytes, by rw [List.getElem?_eq_getElem inside, read], parsed⟩
    · cases Result.ok_injective step
  · rintro ⟨col, before, i⟩ out ⟨width, bound, held⟩ step ts success
    change before.val.length = i.val at width
    change i.val ≤ m.literals.val.length at bound
    simp only [body, collect_module_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        cases success
      | Ok term =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i hge
      have hge' : ¬ i.val < m.literals.val.length := by
        have : ¬ i.val < (alloc.vec.Vec.len m.literals).val := by
          first | exact hge | (intro h; exact hge (UScalar.lt_equiv.mpr h)) | simpa using hge
        simpa [alloc.vec.Vec.len] using this
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := core.result.Result.Ok.inj success
      exact ⟨by change before.val.length = _; omega, held⟩
  · exact ⟨by simp [alloc.vec.Vec.with_capacity], by simp, fun j term found => by
      simp [alloc.vec.Vec.with_capacity] at found⟩

private theorem collected_terms {prog : BeamcCore.Lift.beam.BeamProgram} {collector after : BeamcCore.Lift.ssa.atoms.AtomCollector}
    {bases : Ids} {decoded : Decoded}
    (run : collect_input_modules prog collector = ok (.Ok (bases, decoded), after)) :
    DecodedAt prog decoded.val := by
  replace run := (BeamcProofs.Lift.AtomTable.collect_input_modules_ok run).1
  unfold collect_modules collect_modules_loop at run
  refine (loop_success _ (fun (c : BeamcCore.Lift.ssa.atoms.AtomCollector × Ids × Decoded × Usize) =>
    c.2.2.1.val.length = c.2.2.2.val ∧ DecodedAt prog c.2.2.1.val)
    (fun (out : core.result.Result (Ids × Decoded) CompileError × BeamcCore.Lift.ssa.atoms.AtomCollector) =>
      ∀ r, out.1 = .Ok r → DecodedAt prog r.2.val) ?_ ?_ _ _ ?_ run) (bases, decoded) rfl
  · rintro ⟨col, idx, terms, i⟩ out ⟨width, held⟩ step
    change terms.val.length = i.val at width
    simp only [collect_modules_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨bm, fetched, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, collected, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err => cases Result.ok_injective step
      | Ok ts =>
        obtain ⟨updated, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨next, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨inside, read⟩ := BeamcProofs.Lift.AtomTable.vec_index_ok fetched
        have index := BeamcProofs.Ssa.add1_ok _ _ advanced
        refine ⟨?_, ?_⟩
        · change updated.val.length = next.val
          rw [push_ok _ _ _ pushed, List.length_append, width, index]
          rfl
        · intro k group found
          change updated.val[k]? = some group at found
          rw [push_ok _ _ _ pushed] at found
          by_cases old : k < terms.val.length
          · rw [List.getElem?_append_left old] at found
            exact held k group found
          · rw [List.getElem?_append_right (by omega)] at found
            have zero : k - terms.val.length = 0 := by
              rcases h : k - terms.val.length with _ | n
              · rfl
              · rw [h] at found
                simp at found
            rw [zero] at found
            simp only [List.getElem?_cons_zero, Option.some.injEq] at found
            subst found
            have atI : k = i.val := by omega
            subst atI
            exact ⟨bm, by rw [List.getElem?_eq_getElem inside, read], (collect_module_terms collected).1,
              (collect_module_terms collected).2⟩
  · rintro ⟨col, idx, terms, i⟩ out ⟨_, held⟩ step rows success
    simp only [collect_modules_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      obtain rfl := (core.result.Result.Ok.inj success).symm
      exact held
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases success
      | Ok ts =>
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
  · exact ⟨by simp [alloc.vec.Vec.with_capacity], fun k group found => by
      simp [alloc.vec.Vec.with_capacity] at found⟩

/-- **The prepared literal pool.** In a successful preparation, entry `j` of module `k`'s literal
map is the root of the decoding of module `k`'s `j`-th literal chunk, whose nodes sit converted
(against the plan's atom table) in the prepared arena from where the term was appended. -/
theorem prepared_literal_content {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {deferOnLoad : Bool} (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan))
    {k : Nat} {mc : ModCtx} (atCtx : plan.ctx.mods.val[k]? = some mc)
    {j : Nat} {id : U32} (mapped : mc.lit_map.val[j]? = some id) :
    ∃ m bytes term start, prog.modules.val[k]? = some m ∧ m.literals.val[j]? = some bytes ∧
      beam.etf.decode_etf (alloc.vec.Vec.deref bytes) = ok (.Ok term) ∧
      TermPlaced plan.ctx.atoms plan.literals.val term start id := by
  unfold lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, collect, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨atoms, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨atoms1, extra1⟩, extraLoop, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    have sameAtoms := BeamcProofs.Lift.AtomTable.prepare_loop0_atoms _ atoms _ _ 0#usize atoms1 extra1 rfl extraLoop
    obtain ⟨⟨built, _⟩, build, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    cases built with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, keys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, keys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        have decodedBound : CollectedRoots decoded.val :=
          collected_input_property (fun _ _ => decoded_root_in_bounds) collect
        obtain ⟨original, _⟩ := built_table_bounds
          (by simpa only [BeamcProofs.Ssa.deref_val] using decodedBound) build
        obtain ⟨_, placedBuilt⟩ := built_table_content build
        have positions := collected_terms collect
        cases deferOnLoad
        case' false =>
          simp only [Bool.false_eq_true, ite_false] at prepared
        case' true =>
          simp only [ite_true] at prepared
          obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        all_goals
          obtain ⟨⟨resolved, _, _⟩, resolve, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          cases resolved with
          | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
          | Ok records =>
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
            rw [bind_ok] at prepared
            obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective prepared)).symm
            obtain ⟨_, growth, _⟩ := resolved_table_bounds original resolve
            have same := resolved_lit_maps resolve
            obtain ⟨built, atBuilt, sameMap⟩ := same k mc atCtx
            obtain ⟨terms, atTerms, mapPlaced, -⟩ := placedBuilt k built atBuilt
            rw [sameMap] at mapped
            obtain ⟨term, start, atTerm, placed⟩ := mapPlaced j id mapped
            obtain ⟨m, atModule, -, chunks⟩ := positions k terms
              (by simpa only [BeamcProofs.Ssa.deref_val] using atTerms)
            obtain ⟨bytes, atBytes, decodes⟩ := chunks j term atTerm
            refine ⟨m, bytes, term, start, atModule, atBytes, decodes, ?_⟩
            have result := placed.extend growth.1
            first
              | exact result
              | (rw [sameAtoms]; exact result)
              | (rw [← sameAtoms] at result; exact result)

/-- **Every literal chunk has a literal-map entry.** In a successful preparation, module `k`'s literal
map covers each of module `k`'s literal chunks (`collect_module` decodes them all, `module_literals`
maps each decoded term, import resolution keeps the map). -/
theorem prepared_lit_map_complete {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {deferOnLoad : Bool} (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan))
    {k : Nat} {m : beam.BeamModule} {mc : ModCtx}
    (atModule : prog.modules.val[k]? = some m) (atCtx : plan.ctx.mods.val[k]? = some mc) :
    ∀ j < m.literals.val.length, ∃ id, mc.lit_map.val[j]? = some id := by
  unfold lift_prepare_with_on_load at prepared
  simp only [lift, bind_ok] at prepared
  obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨_, _⟩, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  obtain ⟨⟨collected, _⟩, collect, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
  cases collected with
  | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
  | Ok result =>
    obtain ⟨bases, decoded⟩ := result
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (bases, decoded))) _ = _ at prepared
    rw [bind_ok] at prepared
    obtain ⟨atoms, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    obtain ⟨⟨built, _⟩, build, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
    cases built with
    | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
    | Ok result =>
      obtain ⟨mods, keys⟩ := result
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue (mods, keys))) _ = _ at prepared
      rw [bind_ok] at prepared
      obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      obtain ⟨unique, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
      cases unique with
      | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
      | Ok checked =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue checked)) _ = _ at prepared
        rw [bind_ok] at prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        obtain ⟨_, placedBuilt⟩ := built_table_content build
        have positions := collected_terms collect
        cases deferOnLoad
        case' false =>
          simp only [Bool.false_eq_true, ite_false] at prepared
        case' true =>
          simp only [ite_true] at prepared
          obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          obtain ⟨_, _, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
        all_goals
          obtain ⟨⟨resolved, _, _⟩, resolve, prepared⟩ := (bind_eq_ok _ _ _).mp prepared
          cases resolved with
          | Err err => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at prepared
          | Ok records =>
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue records)) _ = _ at prepared
            rw [bind_ok] at prepared
            obtain rfl := (core.result.Result.Ok.inj (Result.ok_injective prepared)).symm
            have same := resolved_lit_maps resolve
            obtain ⟨built, atBuilt, sameMap⟩ := same k mc atCtx
            obtain ⟨terms, atTerms, -, mapLen⟩ := placedBuilt k built atBuilt
            obtain ⟨m', atModule', termsLen, -⟩ := positions k terms
              (by simpa only [BeamcProofs.Ssa.deref_val] using atTerms)
            rw [atModule] at atModule'
            obtain rfl := Option.some.inj atModule'
            intro j hj
            rw [sameMap]
            exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

end BeamcProofs.Sim.BeamToSsa.LiftLiteralArena
