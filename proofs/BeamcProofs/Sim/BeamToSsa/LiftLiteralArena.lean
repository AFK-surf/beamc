import BeamcCore.Beam.Funs
import BeamcCore.Lift.Funs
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

private theorem string_tail_root {reader : EtfReader} {bytes : alloc.vec.Vec U8} {tail : U32}
    {remaining : Usize} {data pos nodes root}
    (inside : tail.val < reader.nodes.val.length)
    (run : EtfReader.term_loop0 reader bytes tail remaining = ok (data, pos, nodes, root)) :
    root.val < nodes.val.length := by
  rw [EtfReader.term_loop0.eq_1] at run
  split at run
  · rename_i more
    simp only [lift, bind_ok] at run
    obtain ⟨next, lowered, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨nextTail, nextReader⟩, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    exact string_tail_root (push_root pushed) run
  · obtain ⟨_, _, rfl, rfl⟩ := (Result.ok_injective run).symm
    exact inside
termination_by remaining.val
decreasing_by
  have diff := UScalar.sub_equiv remaining 1#usize
  rw [lowered] at diff
  have := diff.2.1
  change remaining.val = next.val + 1 at this
  omega

private theorem list_tail_root {reader : EtfReader} {elements : alloc.vec.Vec U32} {tail : U32}
    {remaining : Usize} {data pos nodes root}
    (inside : tail.val < reader.nodes.val.length)
    (run : EtfReader.term_loop1 reader elements tail remaining = ok (data, pos, nodes, root)) :
    root.val < nodes.val.length := by
  rw [EtfReader.term_loop1.eq_1] at run
  split at run
  · rename_i more
    obtain ⟨next, lowered, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨nextTail, nextReader⟩, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    exact list_tail_root (push_root pushed) run
  · obtain ⟨_, _, rfl, rfl⟩ := (Result.ok_injective run).symm
    exact inside
termination_by remaining.val
decreasing_by
  have diff := UScalar.sub_equiv remaining 1#usize
  rw [lowered] at diff
  have := diff.2.1
  change remaining.val = next.val + 1 at this
  omega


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

private def ValidRoot (ans : core.result.Result U32 CompileError × EtfReader) : Prop :=
  ∀ root, ans.1 = .Ok root → root.val < ans.2.nodes.val.length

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
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOf ``SuccessfulReturns do
    throwError "expected an ETF result postcondition"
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

set_option maxHeartbeats 450000 in
private theorem big_returns {reader : EtfReader} {n : Usize} :
    SuccessfulReturns (EtfReader.big reader n) ValidRoot := by
  unfold EtfReader.big
  repeat' first
    | simp only [uncurry_apply_pair]
    | etf_bind
    | (apply successful_ok
       intro root eq
       dsimp only at eq ⊢
       solve
       | cases eq
       | exact False.elim (residual_no_success (by assumption) eq)
       | (have same := core.result.Result.Ok.inj eq
          subst root
          exact push_root (by assumption)))
    | split

set_option maxHeartbeats 1000000 in
private theorem term_returns {reader : EtfReader} {depth : U32} :
    SuccessfulReturns (EtfReader.term reader depth) ValidRoot := by
  rw [beam.etf.EtfReader.term.eq_1]
  by_cases tooDeep : depth > beam.etf.MAX_ETF_DEPTH
  · rw [ite_eq_left tooDeep]
    apply successful_bind
    intro _ _
    apply successful_ok
    intro _ eq
    cases eq
  · rw [ite_eq_right tooDeep]
    repeat' first
      | simp only [uncurry_apply_pair]
      | etf_bind
      | exact big_returns
      | (apply successful_ok
         intro root eq
         try dsimp only at eq ⊢
         solve
         | cases eq
         | exact False.elim (residual_no_success (by assumption) eq)
         | (have same := core.result.Result.Ok.inj eq
            subst root
            exact push_root (by assumption))
         | (have same := core.result.Result.Ok.inj eq
            subst root
            apply string_tail_root (run := by assumption)
            exact push_root (by assumption))
         | (have same := core.result.Result.Ok.inj eq
            subst root
            apply list_tail_root (run := by assumption)
            exact term_returns _ (by assumption) _ rfl))
      | split
termination_by beam.etf.MAX_ETF_DEPTH.val + 1 - depth.val
decreasing_by
  have deeper (d : U32) (inc : depth + 1#u32 = ok d) :
      beam.etf.MAX_ETF_DEPTH.val + 1 - d.val < beam.etf.MAX_ETF_DEPTH.val + 1 - depth.val := by
    have sum := UScalar.add_equiv depth 1#u32
    rw [inc] at sum
    have step : d.val = depth.val + 1 := sum.2.1
    change ¬ beam.etf.MAX_ETF_DEPTH.val < depth.val at tooDeep
    omega
  exact deeper _ (by assumption)

/-- A successful production ETF decoder returns an in-range arena root. -/
theorem decoded_root_in_bounds {bytes : Slice U8} {term : EtfTerm}
    (decoded : beam.etf.decode_etf bytes = ok (.Ok term)) :
    term.root.val < term.nodes.val.length := by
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
          exact term_returns _ parsed _ rfl
  · simp only [ite_true] at decoded
    obtain ⟨_, _, decoded⟩ := (bind_eq_ok _ _ _).mp decoded
    cases Result.ok_injective decoded

/-- Root validity at the boundary of a successful production ETF decode. -/
def DecoderRootsInBounds : Prop :=
  ∀ {bytes : Slice U8} {term : EtfTerm},
    beam.etf.decode_etf bytes = ok (.Ok term) → term.root.val < term.nodes.val.length

theorem decoder_roots_in_bounds : DecoderRootsInBounds := fun decoded => decoded_root_in_bounds decoded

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
  | .NativeRecord _ _ _ values => values.val
  | _ => []

private def ChildrenBelow (pool : List ssa.LitNode) (limit : Nat) : Prop :=
  ∀ node ∈ pool, ∀ child ∈ literalChildren node, child.val < limit

def ChildrenWithin (pool : List ssa.LitNode) : Prop := ChildrenBelow pool pool.length

def DecodedChildrenWithin (term : EtfTerm) : Prop :=
  ∀ node ∈ term.nodes.val, ∀ child ∈ decodedChildren node, child.val < term.nodes.val.length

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
    {width : Nat} {nodes : alloc.vec.Vec beam.etf.EtfNode}
    {atoms : BeamcCore.Lift.ssa.atoms.AtomTable} {out : ssa.LitNode}
    (bounds : RootsWithin values width)
    (run : convert_node_loop2 nodes root atoms base module recordName keys values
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
    exact converted_record_children bounded run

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
  unfold collect_input_modules collect_input_modules_loop at run
  refine (loop_success _ (fun (c : BeamcCore.Lift.ssa.atoms.AtomCollector × Ids × Decoded × Usize) =>
    ∀ group ∈ c.2.2.1.val, ∀ term ∈ group.val, property term)
    (fun (out : core.result.Result (Ids × Decoded) CompileError × BeamcCore.Lift.ssa.atoms.AtomCollector) =>
      ∀ r, out.1 = .Ok r → ∀ group ∈ r.2.val, ∀ term ∈ group.val, property term) ?_ ?_ _ _ ?_ run) (bases, decoded) rfl
  · rintro ⟨col, idx, terms, i⟩ out inv step
    simp only [collect_input_modules_loop.body] at step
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
    simp only [collect_input_modules_loop.body] at step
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
  old.val.length ≤ new.val.length ∧ (ChildrenWithin old.val → ChildrenWithin new.val)

private theorem pool_growth_refl (pool : Pool) : PoolGrowth pool pool :=
  ⟨Nat.le_refl _, id⟩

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

private theorem default_node_grows {default : Option beam.BeamArg} {mc : ModCtx} {old new : Pool}
    {r : core.result.Result (Option U32) CompileError}
    (run : default_node default mc old = ok (r, new)) : PoolGrowth old new := by
  have unchanged (result : core.result.Result (Option U32) CompileError)
      (same : ok (result, old) = ok (r, new)) : PoolGrowth old new := by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
    exact pool_growth_refl _
  have appended (result : core.result.Result (Option U32) CompileError) {node : ssa.LitNode}
      {pool : Pool} (pushed : alloc.vec.Vec.push old node = ok pool)
      (leaf : literalChildren node = []) (same : ok (result, pool) = ok (r, new)) :
      PoolGrowth old new := by
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
    have contents := push_ok _ _ _ pushed
    have growth : old.val.length ≤ pool.val.length := by
      rw [contents, List.length_append]
      exact Nat.le_add_right ..
    refine ⟨growth, ?_⟩
    intro closed value member child edge
    rw [contents, List.mem_append, List.mem_singleton] at member
    rcases member with existing | rfl
    · exact (closed value existing child edge).trans_le growth
    · simp [leaf] at edge
  cases default with
  | none => exact unchanged _ run
  | some arg =>
    cases arg <;> simp only [default_node, lift, bind_ok] at run
    case LiteralInt | BigInt =>
      obtain ⟨_, made, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      apply appended _ pushed _ run
      first | exact integer_node_leaf made | exact bigint_node_leaf made
    case Atom =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      exact appended _ pushed rfl run
    case FloatBits | Nil =>
      obtain ⟨_, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      exact appended _ pushed rfl run
    all_goals
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      exact unchanged _ run

private theorem lowered_record_grows {r : beam.NativeRecordDef} {mc : ModCtx} {old new : Pool}
    {result : core.result.Result BeamcCore.Opt.ssa.SsaRecordDef CompileError}
    (run : lower_record r mc old = ok (result, new)) : PoolGrowth old new := by
  unfold lower_record lower_record_loop at run
  refine loop_success _ (fun (c : Pool × Ids × alloc.vec.Vec (Option U32) × Usize) =>
    PoolGrowth old c.1) (fun res => PoolGrowth old res.2) ?_ ?_ _ _ (pool_growth_refl _) run
  · rintro ⟨pool, atoms, defaults, i⟩ next inv step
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
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          exact pool_growth_trans inv (default_node_grows lowered)
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
  · rintro ⟨pool, atoms, defaults, i⟩ out inv step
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
          exact pool_growth_trans inv (default_node_grows lowered)
        | Ok value =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
          rw [bind_ok] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · simp only [lift, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact inv
    · simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact inv

private abbrev RecordRows := alloc.vec.Vec BeamcCore.Opt.ssa.SsaRecordDef
private abbrev ModuleRows := Slice ModCtx

private theorem lowered_module_records_grows {m : beam.BeamModule} {ctx : ModCtx} {old new : Pool}
    {records output : RecordRows} {result : core.result.Result Unit CompileError}
    (run : lower_module_records m ctx old records = ok (result, new, output)) :
    PoolGrowth old new := by
  unfold lower_module_records lower_module_records_loop at run
  refine loop_success _ (fun (c : Pool × RecordRows × Usize) => PoolGrowth old c.1)
    (fun res => PoolGrowth old res.2.1) ?_ ?_ _ _ (pool_growth_refl _) run
  · rintro ⟨pool, rows, i⟩ next inv step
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
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact pool_growth_trans inv (lowered_record_grows lowered)
    · cases Result.ok_injective step
  · rintro ⟨pool, rows, i⟩ out inv step
    simp only [lower_module_records_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, _⟩, lowered, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Err err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at step
        subst out
        exact pool_growth_trans inv (lowered_record_grows lowered)
      | Ok value =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue value)) _ = _ at step
        rw [bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact inv

private theorem resolved_row_roots {m : beam.BeamModule} {exports deferred : Slice (U64 × U32)}
    {ctx updated : ModCtx} {old new : Pool} {records output : RecordRows}
    {result : core.result.Result Unit CompileError}
    (run : resolve_module_tables_row m exports deferred ctx old records = ok (result, updated, new, output)) :
    updated.lit_map = ctx.lit_map ∧ PoolGrowth old new := by
  unfold resolve_module_tables_row at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok] at run
    obtain ⟨_, rfl, rfl, rfl⟩ := run
    exact ⟨rfl, pool_growth_refl _⟩
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨_, _, _⟩, lowered, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, tail⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨ctxEq, tail⟩ := Prod.mk.inj tail
    obtain ⟨poolEq, _⟩ := Prod.mk.inj tail
    subst updated new
    exact ⟨rfl, lowered_module_records_grows lowered⟩

private theorem resolved_table_bounds {prog : BeamcCore.Lift.beam.BeamProgram} {exports deferred : Slice (U64 × U32)}
    {mods updated : ModuleRows} {old new : Pool} {records : RecordRows}
    (bounded : ModuleRoots mods.val old.val.length)
    (run : resolve_module_tables prog exports deferred mods old = ok (.Ok records, updated, new)) :
    ModuleRoots updated.val new.val.length ∧ PoolGrowth old new := by
  unfold resolve_module_tables resolve_module_tables_loop at run
  refine (loop_success _ (fun (c : ModuleRows × Pool × RecordRows × Usize) =>
    ModuleRoots c.1.val c.2.1.val.length ∧ PoolGrowth old c.2.1)
    (fun (res : core.result.Result RecordRows CompileError × ModuleRows × Pool) =>
      ∀ r, res.1 = .Ok r → ModuleRoots res.2.1.val res.2.2.val.length ∧ PoolGrowth old res.2.2)
    ?_ ?_ _ _ ⟨bounded, pool_growth_refl _⟩ run) records rfl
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
        obtain ⟨same, growth⟩ := resolved_row_roots lowered
        refine ⟨?_, pool_growth_trans inv.2 growth⟩
        intro context member root rooted
        change context ∈ (mods.set i mc).val at member
        rw [Slice.set_val_eq] at member
        obtain ⟨j, atIndex⟩ := List.mem_iff_getElem?.mp member
        by_cases equal : i.val = j
        · subst j
          rw [List.getElem?_set_self inside] at atIndex
          obtain rfl := Option.some.inj atIndex
          have present : before ∈ mods.val := read ▸ List.getElem_mem inside
          exact (inv.1 before present root (same ▸ rooted)).trans_le growth.1
        · rw [List.getElem?_set_ne equal] at atIndex
          exact (inv.1 context (List.mem_of_getElem? atIndex) root rooted).trans_le growth.1
  · rintro ⟨mods, pool, rows, i⟩ out inv step records success
    simp only [resolve_module_tables_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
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
      ((∀ collector bases decoded after,
          collect_input_modules prog collector = ok (.Ok (bases, decoded), after) →
          ∀ group ∈ decoded.val, ∀ term ∈ group.val, DecodedChildrenWithin term) →
        ChildrenWithin plan.literals.val) := by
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
            obtain ⟨roots, growth⟩ := resolved_table_bounds original resolve
            refine ⟨roots, fun children => growth.2 (originalChildren ?_ ?_)⟩
            · simp [ChildrenWithin, ChildrenBelow, alloc.vec.Vec.new]
            · simpa only [BeamcProofs.Ssa.deref_val] using children _ _ _ _ collect

/-- A child-bound theorem for successful ETF decoding lifts through
both modes of production preparation to every child in the finished pool. -/
theorem prepared_literal_children {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {deferOnLoad : Bool} (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan))
    (decoderChildren : ∀ bytes term, beam.etf.decode_etf bytes = ok (.Ok term) →
      DecodedChildrenWithin term) :
    ChildrenWithin plan.literals.val :=
  (prepared_literal_arena_bounds prepared).2 fun _ _ _ _ collect =>
    collected_input_property decoderChildren collect

/-- The prepared arena's child bounds use the literal base of the
production emitter when its pool length is representable as U32. -/
theorem prepared_literal_children_at_base
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan} {deferOnLoad : Bool}
    (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan))
    (decoderChildren : ∀ bytes term, beam.etf.decode_etf bytes = ok (.Ok term) →
      DecodedChildrenWithin term) (fits : plan.literals.val.length < 2 ^ 32)
    {node : ssa.LitNode} (member : node ∈ plan.literals.val)
    {child : U32} (edge : child ∈ literalChildren node) :
    child.val < (UScalar.cast .U32 plan.literals.len).val := by
  rw [UScalar.cast_val_eq]
  change child.val < plan.literals.val.length % 2 ^ 32
  rw [Nat.mod_eq_of_lt fits]
  exact prepared_literal_children prepared decoderChildren node member child edge

/-- Every literal map of a successfully prepared production program
refers inside the prepared arena. -/
theorem prepared_module_roots {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan} {ctx : ModCtx}
    {deferOnLoad : Bool} (prepared : lift_prepare_with_on_load prog deferOnLoad = ok (.Ok plan))
    (member : ctx ∈ plan.ctx.mods.val) :
    ∀ root ∈ ctx.lit_map.val, root.val < plan.literals.val.length :=
  (prepared_literal_arena_bounds prepared).1 ctx member

end BeamcProofs.Sim.BeamToSsa.LiftLiteralArena
