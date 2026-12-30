import BeamcProofs.Sim.BeamToSsa.LiftLiteral
import BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth
import BeamcProofs.Opt.Extracted.LiftEmission

/-! # Only `try_case` emits `GetException` (`LABEL-NOT-TRY`)

`excRows state` lists, row by row, the `GetException` instructions emitted so far. A dispatch of any opcode
but `try_case` (106) keeps it (`LiftExcRows.lift_instr_rows`). The automation is `LiftBoundsFields`', with
this list as the table, the opcode exclusion of `LiftCloseFields`, and a side condition at every emitted
instruction: it is not `GetException`.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftExcRows

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- The primitive a `try_case` starts its block with. -/
def excOp : ssa.PrimOp → Bool
  | .GetException => true
  | _ => false

/-- An instruction that runs it. -/
def isExc : ssa.SsaInstr → Bool
  | .Prim _ op _ _ => excOp op
  | _ => false

/-- The opcode that emits it: `try_case`. -/
def excOpcode (op : U16) : Bool := op.bv = 106#16

abbrev EffectTable := Nat → List ssa.SsaInstr

/-- The `GetException` instructions of each row. -/
def excRows (rows : List ssa.SsaBlock) : EffectTable := fun i =>
  ((rows[i]?).map fun row => row.instrs.val.filter isExc).getD []

def effectTable (state : FnLift) : EffectTable := excRows state.blocks.val

/-- An operation's table: empty unless it is `GetException`. -/
def opTable (op : ssa.PrimOp) : EffectTable := fun _ => if excOp op then [.ConstNil 0#u32] else []

theorem excRows_set {rows : List ssa.SsaBlock} {i : Nat} {row next : ssa.SsaBlock} (found : rows[i]? = some row)
    (same : next.instrs.val.filter isExc = row.instrs.val.filter isExc) :
    excRows (rows.set i next) = excRows rows := by
  funext j
  unfold excRows
  by_cases here : i = j
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, found]
    simp only [Option.map_some, Option.getD_some, same]
  · rw [List.getElem?_set_ne here]

theorem excRows_push {rows : List ssa.SsaBlock} {fresh : ssa.SsaBlock} (empty : fresh.instrs.val = []) :
    excRows (rows ++ [fresh]) = excRows rows := by
  funext j
  unfold excRows
  by_cases here : j < rows.length
  · rw [List.getElem?_append_left here]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := rows) (by omega)]
    rcases j - rows.length with _ | n
    · simp [empty]
    · simp

/-! ## The constructors of the emitted instructions -/

namespace Made

theorem constant_instr {dst : ssa.ValId} {constant : ssa.lift.TermConstant} {ins : ssa.SsaInstr}
    (made : ssa.lift.constant_instr dst constant = ok ins) : isExc ins = false := by
  unfold ssa.lift.constant_instr at made
  cases constant <;> (obtain rfl := Result.ok_injective made; rfl)

theorem comparison_instr {dst lhs rhs : ssa.ValId} {op : ssa.CmpOp} {ins : ssa.SsaInstr}
    (made : ssa.lift.comparison_instr dst op lhs rhs = ok ins) : isExc ins = false := by
  unfold ssa.lift.comparison_instr at made
  obtain ⟨_, _, made⟩ := (bind_eq_ok _ _ _).mp made
  obtain ⟨_, _, made⟩ := (bind_eq_ok _ _ _).mp made
  obtain ⟨_, _, made⟩ := (bind_eq_ok _ _ _).mp made
  obtain rfl := Result.ok_injective made
  rfl

theorem make_tuple_instr {dst : ssa.ValId} {elems : alloc.vec.Vec ssa.ValId} {ins : ssa.SsaInstr}
    (made : ssa.lift.make_tuple_instr dst elems = ok ins) : isExc ins = false := by
  obtain rfl := Result.ok_injective made
  rfl

theorem tuple_element_instr {dst tuple : ssa.ValId} {idx : U32} {ins : ssa.SsaInstr}
    (made : ssa.lift.tuple_element_instr dst tuple idx = ok ins) : isExc ins = false := by
  obtain rfl := Result.ok_injective made
  rfl

theorem cons_element_instr {dst list : ssa.ValId} {head : Bool} {ins : ssa.SsaInstr}
    (made : ssa.lift.cons_element_instr dst list head = ok ins) : isExc ins = false := by
  unfold ssa.lift.cons_element_instr at made
  split at made <;> (obtain rfl := Result.ok_injective made; rfl)

theorem result_primitive {dst : ssa.ValId} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (made : ssa.lift.result_primitive dst op args fail = ok ins) : isExc ins = excOp op := by
  unfold ssa.lift.result_primitive at made
  obtain ⟨_, _, made⟩ := (bind_eq_ok _ _ _).mp made
  obtain rfl := Result.ok_injective made
  rfl

theorem effect_primitive {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (made : ssa.lift.effect_primitive op args fail = ok ins) : isExc ins = excOp op := by
  obtain rfl := Result.ok_injective made
  rfl

theorem map_put_instr {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
    {exact : Bool} {ins : ssa.SsaInstr} (made : ssa.lift.map_put_instr dst args fail exact = ok ins) :
    isExc ins = false := by
  unfold ssa.lift.map_put_instr at made
  obtain ⟨op, chosen, made⟩ := (bind_eq_ok _ _ _).mp made
  rw [result_primitive made]
  split at chosen <;> (obtain rfl := Result.ok_injective chosen; rfl)

theorem record_update_instr {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {size : U32}
    {idxs : alloc.vec.Vec U32} {inplace : Bool} {ins : ssa.SsaInstr}
    (made : ssa.lift.record_update_instr dst args size idxs inplace = ok ins) : isExc ins = false := by
  unfold ssa.lift.record_update_instr at made
  rw [result_primitive made]
  rfl

/-- The same read off the row the lifter takes apart to set its edge. -/
theorem record_update_op {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {size : U32}
    {idxs : alloc.vec.Vec U32} {inplace : Bool} {dsts args' : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {fail : Option ssa.BlockId}
    (made : ssa.lift.record_update_instr dst args size idxs inplace = ok (.Prim dsts op args' fail)) :
    excOp op = false :=
  record_update_instr made

theorem bitstring_create_instr {dst : ssa.ValId} {args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
    {unit : U32} {segments : alloc.vec.Vec ssa.BsSegment} {ins : ssa.SsaInstr}
    (made : ssa.lift.bitstring_create_instr dst args fail unit segments = ok ins) : isExc ins = false := by
  unfold ssa.lift.bitstring_create_instr at made
  rw [result_primitive made]
  rfl

theorem bif_instr {dst : ssa.ValId} {modAtom funAtom : U32} {args : alloc.vec.Vec ssa.ValId}
    {exc : Option ssa.BlockId} {arithmetic : Option ssa.lift.ArithmeticOp} {ins : ssa.SsaInstr}
    (made : ssa.lift.bif_instr dst modAtom funAtom args exc arithmetic = ok ins) : isExc ins = false := by
  unfold ssa.lift.bif_instr at made
  cases arithmetic with
  | none => obtain rfl := Result.ok_injective made; rfl
  | some op =>
    cases op <;>
      (obtain ⟨_, _, made⟩ := (bind_eq_ok _ _ _).mp made
       obtain ⟨_, _, made⟩ := (bind_eq_ok _ _ _).mp made
       obtain rfl := Result.ok_injective made
       rfl)

theorem make_fun_instr {dst : ssa.ValId} {callee : ssa.FuncId} {free : alloc.vec.Vec ssa.ValId}
    {ins : ssa.SsaInstr} (made : ssa.lift.make_fun_instr dst callee free = ok ins) : isExc ins = false := by
  obtain rfl := Result.ok_injective made
  rfl

theorem send_instr {dst pid msg : ssa.ValId} {ins : ssa.SsaInstr}
    (made : ssa.lift.send_instr dst pid msg = ok ins) : isExc ins = false := by
  obtain rfl := Result.ok_injective made
  rfl

theorem receive_peek_instr {dst has : ssa.ValId} {ins : ssa.SsaInstr}
    (made : ssa.lift.receive_peek_instr dst has = ok ins) : isExc ins = false := by
  obtain rfl := Result.ok_injective made
  rfl

theorem receive_wait_instr {timeout : Option ssa.ValId} {next : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (made : ssa.lift.receive_wait_instr timeout next = ok ins) : isExc ins = false := by
  obtain rfl := Result.ok_injective made
  rfl

theorem call_instr {dst : ssa.ValId} {target : ssa.lift.CallTarget} {args : alloc.vec.Vec ssa.ValId}
    {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (made : ssa.lift.call_instr dst target args exc = ok ins) : isExc ins = false := by
  unfold ssa.lift.call_instr at made
  cases target with
  | Direct callee =>
    obtain ⟨_, _, made⟩ := (bind_eq_ok _ _ _).mp made
    obtain rfl := Result.ok_injective made
    rfl
  | _ => obtain rfl := Result.ok_injective made; rfl

end Made

def Preserves (action : Result α) (table : α → EffectTable) (before : EffectTable) : Prop :=
  ∀ value, action = ok value → table value = before

theorem preserves_bind {first : Result α} {next : α → Result β}
    {table : β → EffectTable} {before : EffectTable}
    (rest : ∀ value, first = ok value → Preserves (next value) table before) :
    Preserves (Std.bind first next) table before := by
  intro out run
  obtain ⟨value, step, run⟩ := (bind_eq_ok _ _ _).mp run
  exact rest value step out run

theorem preserves_ok {value : α} {table : α → EffectTable} {before : EffectTable}
    (same : table value = before) : Preserves (ok value) table before := by
  intro out run
  obtain rfl := Result.ok_injective run
  exact same

theorem preserves_fail {error : Error} {table : α → EffectTable} {before : EffectTable} :
    Preserves (fail error) table before := by
  intro _ run
  exact (fail_not_ok run).elim

theorem preserves_ite {condition : Prop} [Decidable condition]
    {yes no : Result α} {table : α → EffectTable} {before : EffectTable}
    (whenTrue : condition → Preserves yes table before)
    (whenFalse : ¬condition → Preserves no table before) :
    Preserves (if condition then yes else no) table before := by
  by_cases h : condition
  · simpa only [ite_eq_left h] using whenTrue h
  · simpa only [ite_eq_right h] using whenFalse h

theorem preserves_dite {condition : Prop} [Decidable condition]
    {yes : condition → Result α} {no : ¬condition → Result α}
    {table : α → EffectTable} {before : EffectTable}
    (whenTrue : ∀ h, Preserves (yes h) table before)
    (whenFalse : ∀ h, Preserves (no h) table before) :
    Preserves (dite condition yes no) table before := by
  by_cases h : condition
  · simpa only [dite_eq_left h] using whenTrue h
  · simpa only [dite_eq_right h] using whenFalse h

theorem preserves_transport {i j : ι} {cast : j = i}
    {action : Result α} {table : α → EffectTable} {before : EffectTable}
    (preserved : Preserves action table before) :
    Preserves (Eq.ndrec_symm (motive := fun _ => Result α) action cast) table before := by
  cases cast
  exact preserved

theorem preserves_from {action : Result α} {table : α → EffectTable}
    {before current : EffectTable}
    (run : Preserves action table current) (fields : current = before) :
    Preserves action table before := fun value out => (run value out).trans fields

theorem preserves_lift {value : α} {next : α → Result β} {table : β → EffectTable} {before : EffectTable}
    (rest : Preserves (next value) table before) : Preserves (Std.bind (lift value) next) table before := by
  simpa only [lift, bind_ok] using rest

/-- An operation chosen by a computation that keeps the empty operation table is not `GetException`. -/
theorem op_plain {action : Result ssa.PrimOp} {op : ssa.PrimOp} (chosen : action = ok op)
    (kept : Preserves action opTable (fun _ => [])) : excOp op = false := by
  have same := congrFun (kept op chosen) 0
  unfold opTable at same
  cases h : excOp op with
  | false => rfl
  | true => rw [h] at same; simp at same

def stackLoopFields (out : (alloc.vec.Vec ssa.LitNode) × U32 × ssa.program.FuncInfo ×
    U32 × U32 × U32 × (alloc.vec.Vec Usize) × (alloc.vec.Vec Usize) × (alloc.vec.Vec U32) ×
    (alloc.vec.Vec ssa.lift.Eff) × (alloc.vec.Vec (Option (alloc.vec.Vec (U32 × U32 × Bool)))) ×
    (alloc.vec.Vec U64) × (alloc.vec.Vec ssa.SsaBlock) × (alloc.vec.Vec ssa.ValType) ×
    (alloc.vec.Vec U32) × (alloc.vec.Vec (alloc.vec.Vec U32)) ×
    (alloc.vec.Vec (Option ssa.ValId)) × (Option U32) × (alloc.vec.Vec (U32 × U32 × Bool))) :
    EffectTable :=
  match out with
  | (_, _, _, _, _, _, _, _, _, _, _, _, blocks, _, _, _, _, _, _) => excRows blocks.val

def flowTable (cursor : α → EffectTable) (done : β → EffectTable) :
    ControlFlow α β → EffectTable
  | .cont next => cursor next
  | .done out => done out

theorem preserves_loop {α β : Type} {body : α → Result (ControlFlow α β)}
    {cursor : α → EffectTable} {done : β → EffectTable} {start : α}
    (step : ∀ a, Preserves (body a) (flowTable cursor done) (cursor a)) :
    Preserves (loop body start) done (cursor start) := by
  intro out run
  exact BeamcProofs.Opt.Escape.loop_success body (fun a => cursor a = cursor start)
    (fun x => done x = cursor start)
    (fun a b invariant edge => by
      have same : cursor b = cursor a := step a (.cont b) edge
      exact same.trans invariant)
    (fun a b invariant edge => by
      have same : done b = cursor a := step a (.done b) edge
      exact same.trans invariant)
    start out rfl run

open Lean Meta Elab Tactic in
partial def splitProducts (goal : MVarId) (value : FVarId) : MetaM MVarId := goal.withContext do
  let type ← whnf (← inferType (mkFVar value))
  unless type.isAppOf ``Prod do return goal
  let #[subgoal] ← goal.cases value | throwError "expected a single product case"
  let goal ← splitProducts subgoal.mvarId subgoal.fields[0]!.fvarId!
  splitProducts goal subgoal.fields[1]!.fvarId!

/-- Side conditions of the emitters: an instruction or operation that is not `GetException`, or the
caller's opcode premise. Completed below, once the automation is there. -/
scoped syntax "plain_side" : tactic

open Lean Meta in
def operationProof (action : Expr) : MetaM (Option Expr) := do
  let some operation := action.getAppFn.constName? | pure none
  let proofName := if (``FnLift).isPrefixOf operation then
      Name.str `BeamcProofs.Sim.BeamToSsa.LiftExcRows.Worker operation.getString!
    else Name.str `BeamcProofs.Sim.BeamToSsa.LiftExcRows.Finish operation.getString!
  unless (← getEnv).contains proofName do return none
  return some (mkAppN (mkConst proofName) action.getAppArgs)

open Lean Meta Elab Tactic in
/-- Discharge the premises of a worker theorem. -/
def withPremises (proof : Expr) : TacticM Expr := do
  let mut proof := proof
  repeat
    let type ← whnfR (← inferType proof)
    let .forallE _ premise _ _ := type | break
    unless ← isProp premise do break
    let goal ← mkFreshExprMVar premise
    let saved ← getGoals
    setGoals [goal.mvarId!]
    evalTactic (← `(tactic| plain_side))
    setGoals saved
    proof := mkApp proof (← instantiateMVars goal)
  return proof

open Lean Meta in
partial def proveFields (left right : Expr) (seen : Array FVarId := #[]) : MetaM Expr := do
  if ← isDefEq left right then return ← mkEqRefl right
  for decl in ← getLCtx do
    if !seen.contains decl.fvarId then
      if let some (_, a, b) := decl.type.eq? then
        if decl.userName == `retained || a.headBeta.getAppFn.isConstOf ``effectTable then
          if ← isDefEq left a then
            return ← mkEqTrans (mkFVar decl.fvarId) (← proveFields b right (seen.push decl.fvarId))
  throwError "emission fields do not follow from earlier operations: {left} = {right}"

open Lean Meta in
partial def projectedState (type value : Expr) : MetaM (Option Expr) := do
  let type ← whnf type
  if type.isConstOf ``FnLift then return some value
  if !type.isAppOf ``Prod then return none
  if let some field ← projectedState type.appFn!.appArg! (.proj ``Prod 0 value) then
    return some field
  projectedState type.appArg! (.proj ``Prod 1 value)

open Lean Meta in
def stateProjector (type : Expr) : MetaM (Option Expr) := do
  if !type.isAppOf ``Result then return none
  withLocalDeclD `out type.appArg! fun value => do
    let some state ← projectedState type.appArg! value | return none
    return some (← mkLambdaFVars #[value] (mkApp (mkConst ``effectTable) state))

open Lean Meta Elab Tactic in
/-- The state a leaf builds on keeps the table, by the earlier operations. -/
scoped elab "kept_state" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, a, b) := (← instantiateMVars (← goal.getType)).eq? | throwError "expected a table equality"
  goal.assign (← proveFields a.headBeta b)
  replaceMainGoal []

/-- Setting a row's terminator keeps the table. -/
theorem term_row {state : FnLift} {i : Usize} {row : ssa.SsaBlock}
    {put : ssa.SsaBlock → alloc.vec.Vec ssa.SsaBlock} {term : ssa.SsaTerm} {before : EffectTable}
    (opened : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) state.blocks i =
      ok (row, put)) (kept : effectTable state = before) :
    excRows (put { row with term }).val = before := by
  obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ opened
  dsimp only at found stored
  subst stored
  rw [alloc.vec.Vec.set_val_eq, excRows_set (next := { row with term }) found rfl]
  exact kept

open Lean Meta in
/-- Structure projections written as projection functions, so that tests and
premises that print alike also match alike. -/
def projToApp (type : Expr) : MetaM Expr :=
  Meta.transform type (post := fun e => do
    match e with
    | Expr.proj s i v =>
      let some info := getStructureInfo? (← getEnv) s | return .continue
      let some field := info.fieldNames[i]? | return .continue
      return .done (← mkAppM (s ++ field) #[v])
    | _ => return .continue)

open Lean Meta in
/-- The matcher tests `ins.1.bv`; the premises name `ins.opcode.bv`. Restate the
test with projection functions so rewriting finds it. -/
def opcodeProjection (goal : MVarId) (cond : FVarId) : MetaM MVarId := goal.withContext do
  let type ← instantiateMVars (← cond.getType)
  let restated ← projToApp type
  if restated == type then return goal
  goal.replaceLocalDeclDefEq cond restated

open Lean Meta Elab Tactic in
/-- An opcode test that selects an arm the caller's premise excludes closes
the branch at once, before its body is followed. -/
def excludedArm (goal : MVarId) (cond : FVarId) : TacticM Bool := goal.withContext do
  let some other := (← getLCtx).findFromUserName? `other | return false
  let some (_, lhs, rhs) := (← instantiateMVars (← cond.getType)).eq? | return false
  -- The premise at the read instruction: the caller's, or the dispatcher's
  -- instantiated at each instruction read in scope.
  let mut facts := #[mkFVar other.fvarId]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some fact ← observing? (mkAppOptM' (mkFVar other.fvarId) #[none, some (mkFVar decl.fvarId)]) then
      facts := facts.push fact
  for fact in facts do
    let state ← saveState
    let closed ← try
        let factType ← projToApp (← Core.betaReduce (← deltaExpand (← instantiateMVars (← inferType fact))
          (fun n => n == ``LiftExcRows.excOpcode || n == ``Aeneas.Std.U16.bv)))
        let pattern ← withTransparency .default (kabstract factType lhs)
        unless pattern.hasLooseBVars do
          throwError "opcode test does not occur in the premise"
        let motive := Expr.lam `x (← inferType lhs) pattern .default
        let tested ← mkEqNDRec motive (← mkExpectedTypeHint fact factType) (mkFVar cond)
        let (_, g) ← goal.note `excludedOpcode tested (pattern.instantiate1 rhs)
        setGoals [g]
        let t := mkIdent `excludedOpcode
        evalTactic (← `(tactic| (exfalso; revert $t:ident; decide)))
        pure (← getGoals).isEmpty
      catch _ => pure false
    if closed then
      setGoals state.tactic.goals
      return true
    state.restore
  return false

open Lean Meta Elab Tactic in
scoped elab "emission_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOf ``Preserves do throwError "expected a production emission postcondition"
  let #[_, action, _, before] := target.getAppArgs | throwError "incorrect postcondition"
  let written := action.consumeMData.headBeta
  let action ← if written.isAppOf ``Eq.ndrec_symm then pure written else whnfCore written
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isAppOf ``alloc.vec.Vec.deref_mut then
    let args := action.getAppArgs
    let pair ← unfoldDefinition args.back!
    let opened ← whnfCore (← unfoldDefinition (mkAppN action.getAppFn (args.set! (args.size - 1) pair)))
    replaceMainGoal [← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 1 opened))]
    return
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isFVar then
    let changed ← splitProducts goal action.getAppArgs.back!.fvarId!
    if changed == goal then throwError "expected a product"
    replaceMainGoal [changed]
    return
  -- The large opcode matcher is a chain of dependent tests. Unfold its
  -- actual body instead of asking Lean to generate its branch equations.
  if let some matcher := action.getAppFn.constName? then
    if (``FnLift.lift_instr).isPrefixOf matcher && (← getMatcherInfo? matcher).isSome then
      let info ← getConstInfo matcher
      let some value := info.value? | throwError "missing production opcode matcher"
      let expanded := mkAppN
        (value.instantiateLevelParams info.levelParams action.getAppFn.constLevels!) action.getAppArgs
      let normalized ← goal.replaceTargetDefEq
        (mkAppN target.getAppFn (target.getAppArgs.set! 1 (← whnfCore expanded)))
      replaceMainGoal [normalized]
      return
  if action.isAppOf ``dite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``preserves_dite)
    let mut kept := #[]
    for b in branches do
      let (cond, b) ← b.intro `branchCond
      let b ← opcodeProjection b cond
      if !(← excludedArm b cond) then
        let b ← (do b.clear cond) <|> pure b
        kept := kept.push b
    replaceMainGoal kept.toList
    return
  if action.isAppOf ``Eq.ndrec_symm then
    replaceMainGoal (← goal.apply (← mkConstWithFreshMVarLevels ``preserves_transport))
    evalTactic (← `(tactic| all_goals try assumption))
    return
  if action.isAppOf ``ite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``preserves_ite)
    let mut kept := #[]
    for b in branches do
      let (cond, b) ← b.intro `branchCond
      let b ← opcodeProjection b cond
      if !(← excludedArm b cond) then
        let b ← (do b.clear cond) <|> pure b
        kept := kept.push b
    replaceMainGoal kept.toList
    return
  if action.isAppOf ``Result.ok then
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``preserves_ok)
      | throwError "expected a field equality"
    let closed ← sub.withContext do
      let some (_, a, b) := (← instantiateMVars (← sub.getType)).eq?
        | throwError "missing field equality"
      try
        sub.assign (← proveFields a.headBeta b)
        pure true
      catch _ => pure false
    if closed then
      replaceMainGoal []
    else
      replaceMainGoal [sub]
      evalTactic (← `(tactic| (exact term_row (by assumption) (by kept_state))))
    return
  if action.isAppOf ``Aeneas.Std.bind || action.isAppOf ``Bind.bind then
    let first := action.getAppArgs[action.getAppNumArgs - 2]!.consumeMData.headBeta
    if first.isAppOf ``Aeneas.Std.lift && first.appArg!.isAppOf ``alloc.vec.Vec.deref_mut then
      let normalized ← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 1 action))
      replaceMainGoal (← normalized.apply (← mkConstWithFreshMVarLevels ``preserves_lift))
      return
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``preserves_bind)
      | throwError "expected a continuation"
    let (value, sub) ← sub.intro1
    let (step, sub) ← sub.intro1
    let (sub, earlier) ← sub.withContext do
      if let some proof ← operationProof first then
        let proof ← withPremises proof
        let (_, sub) ← sub.note `retained (mkApp2 proof (mkFVar value) (mkFVar step))
        pure (sub, [])
      else if let some project ← stateProjector (← inferType first) then
        let property ← mkAppM ``Preserves #[first, project, before]
        let proof ← mkFreshExprSyntheticOpaqueMVar property
        let (_, sub) ← sub.note `retained (mkApp2 proof (mkFVar value) (mkFVar step))
        pure (sub, [proof.mvarId!])
      else pure (sub, [])
    replaceMainGoal (earlier ++ [← splitProducts sub value])
    return
  if let some proof ← operationProof action then
    let proof ← withPremises proof
    let pr := (← instantiateMVars (← inferType proof)).getAppArgs
    let unchanged ← proveFields pr.back! before
    let term ← mkAppM ``preserves_from #[proof, unchanged]
    goal.assign term
    replaceMainGoal []
    return
  let normalized ← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 1 action))
  replaceMainGoal [normalized]
  evalTactic (← `(tactic| first
    | exact preserves_fail
    | (intro _ _; exfalso; revert $(mkIdent `other):ident; decide)
    | (intro _ _; exfalso; have t := $(mkIdent `other) _ (by assumption);
        simp only [excOpcode] at t; rw [$(mkIdent `branchCond):ident] at t; revert t; decide)
    | split
    | simp only [uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift, bind_ok]
    | simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | (exfalso; apply (fun (n : Aeneas.Std.Never) => nomatch n); assumption)
    | exact fun _ _ => rfl))

scoped macro "emission_effects" : tactic =>
  `(tactic| repeat' emission_step)


open Lean Meta Elab Tactic in
/-- An operation read from an earlier choice (`match … = ok op`). -/
scoped elab "chosen_op" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, left, _) := (← instantiateMVars (← goal.getType)).eq? | throwError "expected an equality"
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some (_, _, right) := (← instantiateMVars decl.type).eq? then
      if right.isAppOf ``Result.ok && right.appArg! == left.appArg! then
        let kept := (← goal.apply (← mkAppM ``op_plain #[mkFVar decl.fvarId]))
        setGoals kept
        evalTactic (← `(tactic| emission_effects))
        return
  throwError "no earlier choice of the operation"

macro_rules
  | `(tactic| plain_side) => `(tactic| first
    | assumption
    | exact $(Lean.mkIdent `other) _ (by assumption)
    | rfl
    | exact Made.constant_instr (by assumption)
    | exact Made.comparison_instr (by assumption)
    | exact Made.make_tuple_instr (by assumption)
    | exact Made.tuple_element_instr (by assumption)
    | exact Made.cons_element_instr (by assumption)
    | exact Made.map_put_instr (by assumption)
    | exact Made.record_update_instr (by assumption)
    | exact Made.record_update_op (by assumption)
    | exact Made.bitstring_create_instr (by assumption)
    | exact Made.bif_instr (by assumption)
    | exact Made.make_fun_instr (by assumption)
    | exact Made.send_instr (by assumption)
    | exact Made.receive_peek_instr (by assumption)
    | exact Made.receive_wait_instr (by assumption)
    | exact Made.call_instr (by assumption)
    | (refine (Made.result_primitive (by assumption)).trans ?_; plain_side)
    | (refine (Made.effect_primitive (by assumption)).trans ?_; plain_side)
    | chosen_op)

/-! ## The operations that write rows -/

namespace Finish

private theorem closes (blocks : Slice ssa.SsaBlock) (current : Option U32) (term : ssa.SsaTerm) :
    Preserves (ssa.lift.terminate_block blocks current term) (fun out => excRows out.1.val)
      (excRows blocks.val) := by
  rintro ⟨out, next⟩ run
  cases current with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  | some c =>
    by_cases inside : c.val < blocks.val.length
    · obtain ⟨actual, done, rows⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec blocks c term inside
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans run))
      show excRows actual.val = _
      rw [rows]
      exact excRows_set (next := { blocks.val[c.val] with term }) (List.getElem?_eq_getElem inside) rfl
    · exfalso
      simp only [ssa.lift.terminate_block, lift, bind_ok] at run
      obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp run
      unfold Slice.index_mut_usize at read
      obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
      rw [BeamcProofs.Ssa.cast_usize] at bound
      exact inside bound

theorem terminate_block (blocks : Slice ssa.SsaBlock) (current : Option U32) (term : ssa.SsaTerm) :
    Preserves (ssa.lift.terminate_block blocks current term) (fun out => excRows out.1.val)
      (excRows blocks.val) := closes _ _ _

theorem finish_tail_call (blocks : Slice ssa.SsaBlock) (current : Option U32) (target : ssa.lift.CallTarget)
    (args : alloc.vec.Vec ssa.ValId) :
    Preserves (ssa.lift.finish_tail_call blocks current target args) (fun out => excRows out.1.val)
      (excRows blocks.val) := preserves_bind fun _ _ => closes _ _ _

theorem finish_return (blocks : Slice ssa.SsaBlock) (current : Option U32) (value : ssa.ValId) :
    Preserves (ssa.lift.finish_return blocks current value) (fun out => excRows out.1.val)
      (excRows blocks.val) := preserves_bind fun _ _ => closes _ _ _

theorem finish_raise (blocks : Slice ssa.SsaBlock) (current : Option U32) (cls : U64) (reason : ssa.ValId) :
    Preserves (ssa.lift.finish_raise blocks current cls reason) (fun out => excRows out.1.val)
      (excRows blocks.val) := closes _ _ _

theorem finish_jump (blocks : Slice ssa.SsaBlock) (current : Option U32) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId) :
    Preserves (ssa.lift.finish_jump blocks current target args) (fun out => excRows out.1.val)
      (excRows blocks.val) := closes _ _ _

theorem finish_branch (blocks : Slice ssa.SsaBlock) (current : Option U32) (cond : ssa.ValId)
    (next failure : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId) :
    Preserves (ssa.lift.finish_branch blocks current cond next failure args) (fun out => excRows out.1.val)
      (excRows blocks.val) := preserves_bind fun value step => preserves_ok (closes _ _ _ value step)

theorem finish_switch (blocks : Slice ssa.SsaBlock) (current : Option U32) (value : ssa.ValId)
    (kind : ssa.SwitchKind) (cases : alloc.vec.Vec ssa.SwitchCase) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId) :
    Preserves (ssa.lift.finish_switch blocks current value kind cases target args) (fun out => excRows out.1.val)
      (excRows blocks.val) := closes _ _ _

end Finish

/-- Appending a plain instruction to a row keeps the table. -/
private theorem appended {rows : alloc.vec.Vec ssa.SsaBlock} {i : Usize} {row : ssa.SsaBlock}
    {body : alloc.vec.Vec ssa.SsaInstr} {ins : ssa.SsaInstr} (found : rows.val[i.val]? = some row)
    (push : alloc.vec.Vec.push row.instrs ins = ok body) (plain : isExc ins = false) :
    excRows (rows.set i { row with instrs := body }).val = excRows rows.val := by
  rw [alloc.vec.Vec.set_val_eq]
  refine excRows_set found ?_
  show body.val.filter isExc = _
  rw [BeamcProofs.Ssa.push_ok _ _ _ push, List.filter_append]
  simp [plain]

namespace Worker

theorem emit (self : FnLift) (ins : ssa.SsaInstr) (plain : isExc ins = false) :
    Preserves (FnLift.emit self ins) effectTable (effectTable self) := by
  intro out run
  unfold FnLift.emit at run
  split at run
  · obtain rfl := Result.ok_injective run
    rfl
  · simp only [lift, bind_ok] at run
    obtain ⟨⟨row, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨body, push, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ opened
    dsimp only at found stored
    subst stored
    obtain rfl := Result.ok_injective run
    exact appended found push plain

theorem new_val (self : FnLift) (t : ssa.ValType) :
    Preserves (FnLift.new_val self t) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.new_val
  emission_effects

theorem emit_constant (self : FnLift) (constant : ssa.lift.TermConstant) :
    Preserves (FnLift.emit_constant self constant) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.emit_constant
  emission_effects

theorem const_atom_g (self : FnLift) (g : U32) :
    Preserves (FnLift.const_atom_g self g) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.const_atom_g
  emission_effects

theorem clobber_x_loop.body (self : FnLift) (r : U32) :
    Preserves (FnLift.clobber_x_loop.body self r) (flowTable (fun cursor => effectTable cursor.1)
      stackLoopFields) (effectTable self) := by
  unfold FnLift.clobber_x_loop.body
  emission_effects

theorem clobber_x_loop (self : FnLift) (r : U32) :
    Preserves (FnLift.clobber_x_loop self r) stackLoopFields (effectTable self) := by
  unfold FnLift.clobber_x_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × U32) => effectTable cursor.1)
  rintro ⟨x0, x1⟩
  apply clobber_x_loop.body

theorem clobber_x (self : FnLift) :
    Preserves (FnLift.clobber_x self) effectTable (effectTable self) := by
  unfold FnLift.clobber_x
  emission_effects

theorem emit_in (self : FnLift) (b : U32) (ins : ssa.SsaInstr) (plain : isExc ins = false) :
    Preserves (FnLift.emit_in self b ins) effectTable (effectTable self) := by
  intro out run
  unfold FnLift.emit_in at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨row, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨body, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ opened
  dsimp only at found stored
  subst stored
  obtain rfl := Result.ok_injective run
  exact appended found push plain

theorem new_block (self : FnLift) :
    Preserves (FnLift.new_block self) (fun out => effectTable out.2) (effectTable self) := by
  intro out run
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨blocks, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  show excRows blocks.val = _
  rw [BeamcProofs.Ssa.push_ok _ _ _ push]
  exact excRows_push rfl

theorem trampoline (self : FnLift) (input : LiftInput) (lab : U32) («at» : Usize) :
    Preserves (FnLift.trampoline self input lab «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.trampoline
  emission_effects

theorem exc_edge (self : FnLift) (input : LiftInput) («at» : Usize) :
    Preserves (FnLift.exc_edge self input «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.exc_edge
  emission_effects

theorem push_lit (self : FnLift) (n : ssa.LitNode) :
    Preserves (FnLift.push_lit self n) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.push_lit
  emission_effects

theorem const_small (self : FnLift) (v : I64) :
    Preserves (FnLift.const_small self v) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.const_small
  emission_effects

theorem read (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.read self input a «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.read
  emission_effects

theorem read_list_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc :
    ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (l : Slice beam.BeamArg) («at» : Usize) (self : FnLift)
    (v : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.read_list_loop.body s a bm mc s1 l «at» self v k) (flowTable (fun cursor =>
      effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self) := by
  unfold FnLift.read_list_loop.body
  emission_effects

theorem read_list_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (l : Slice beam.BeamArg) («at» : Usize) (v :
    alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.read_list_loop self s a bm mc s1 l «at» v k) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.read_list_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.ValId) × Usize) =>
    effectTable cursor.1)
  rintro ⟨x0, x1, x2⟩
  apply read_list_loop.body

theorem read_list (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.read_list self input l «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.read_list
  emission_effects

theorem terminate (self : FnLift) (t : ssa.SsaTerm) :
    Preserves (FnLift.terminate self t) effectTable (effectTable self) := by
  unfold FnLift.terminate
  emission_effects

theorem write (self : FnLift) (input : LiftInput) (a : beam.BeamArg) (v : ssa.ValId) («at» : Usize) :
    Preserves (FnLift.write self input a v «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.write
  emission_effects

theorem lift_apply_or_make_fun (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16)
    (idx : Usize) :
    Preserves (FnLift.lift_apply_or_make_fun self input a op idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_apply_or_make_fun
  emission_effects

theorem fail_edge (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    Preserves (FnLift.fail_edge self input a «at») (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.fail_edge
  emission_effects

theorem lift_bs_segment (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (k : Usize) (args :
    alloc.vec.Vec ssa.ValId) (idx : Usize) :
    Preserves (FnLift.lift_bs_segment self input l k args idx) (fun out => effectTable out.2.1)
      (effectTable self) := by
  unfold FnLift.lift_bs_segment
  emission_effects

theorem lift_bs_segments_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule) (mc
    : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg) (idx : Usize) (self :
    FnLift) (segments : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.lift_bs_segments_loop.body s a bm mc s1 entries idx self segments args k)
      (flowTable (fun cursor => effectTable cursor.1) (fun out => effectTable out.2)) (effectTable self)
      := by
  unfold FnLift.lift_bs_segments_loop.body
  emission_effects

theorem lift_bs_segments_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize) (bm :
    beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (entries : Slice beam.BeamArg)
    (idx : Usize) (segments : alloc.vec.Vec ssa.BsSegment) (args : alloc.vec.Vec ssa.ValId) (k : Usize) :
    Preserves (FnLift.lift_bs_segments_loop self s a bm mc s1 entries idx segments args k) (fun out =>
      effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_bs_segments_loop
  apply preserves_loop (cursor := fun (cursor : FnLift × (alloc.vec.Vec ssa.BsSegment) × (alloc.vec.Vec
    ssa.ValId) × Usize) => effectTable cursor.1)
  rintro ⟨x0, x1, x2, x3⟩
  apply lift_bs_segments_loop.body

theorem lift_bs_segments (self : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (idx : Usize) :
    Preserves (FnLift.lift_bs_segments self input entries idx) (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.lift_bs_segments
  emission_effects

theorem lift_bs_create (self : FnLift) (input : LiftInput) (idx : Usize) :
    Preserves (FnLift.lift_bs_create self input idx) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.lift_bs_create
  emission_effects

theorem prim0 (self : FnLift) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (fail1 : Option ssa.BlockId)
    (plain : excOp op = false) :
    Preserves (FnLift.prim0 self op args fail1) effectTable (effectTable self) := by
  unfold FnLift.prim0
  emission_effects

theorem prim1 (self : FnLift) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType) (fail1
    : Option ssa.BlockId)
    (plain : excOp op = false) :
    Preserves (FnLift.prim1 self op args t fail1) (fun out => effectTable out.2) (effectTable self) := by
  unfold FnLift.prim1
  emission_effects

theorem branch_on (self : FnLift) (input : LiftInput) (cond : ssa.ValId) (fail_lab : U32) («at» : Usize) :
    Preserves (FnLift.branch_on self input cond fail_lab «at») (fun out => effectTable out.2)
      (effectTable self) := by
  unfold FnLift.branch_on
  emission_effects

theorem test (self : FnLift) (input : LiftInput) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
    (fail_lab : U32) («at» : Usize)
    (plain : excOp op = false) :
    Preserves (FnLift.test self input op args fail_lab «at») (fun out => effectTable out.2) (effectTable
      self) := by
  unfold FnLift.test
  emission_effects

theorem lift_bs_match_command (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (k : Usize)
    (ctx_v : ssa.ValId) (fail_lab : U32) (idx : Usize) :
    Preserves (FnLift.lift_bs_match_command self input l k ctx_v fail_lab idx) (fun out => effectTable
      out.2) (effectTable self) := by
  unfold FnLift.lift_bs_match_command
  emission_effects

end Worker

end BeamcProofs.Sim.BeamToSsa.LiftExcRows
