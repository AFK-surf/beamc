import BeamcCore.Lift.Funs
import BeamcCore.Opt.Stages
import BeamcProofs.Opt.FullPassSound.Fold.Cloning
import BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

def vec (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs fits

def fixture : beamc_core.beam.BeamModule where
  «name» := "m"
  atoms := vec ["m", "f", "load_nif"]
  exports := vec [⟨1#u32, 1#u32, 2#u32⟩]
  imports := vec []
  funs := vec []
  literals := vec []
  records := vec []
  lines := vec []
  type_chunk := vec []
  code := vec [⟨1#u16, vec [.Unsigned 1#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 2#u64]⟩, ⟨19#u16, vec []⟩, ⟨3#u16, vec []⟩]
  max_opcode := 19#u32
  label_count := 3#u32
  function_count := 1#u32
  locals := vec []
  strings := vec []
  line_files := vec []
  meta_chunk := vec []
  attr_chunk := vec []
  cinf_chunk := vec []
  on_load := none
  nifs := vec []
  code_format := 0#u32

def input : BeamcCore.Lift.beam.BeamProgram := ⟨vec [fixture]⟩

-- Keep opaque extracted loops and monadic binds available for their proved
-- equations while evaluating the closed fixture.
attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail
attribute [local cbv_eval] Slice.from_val

open Lean Meta in
local cbv_simproc ↓ resolvePlatformWidth (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolvePlatformWidthProjection ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max

@[local cbv_eval] private theorem pureResultEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem usizeMaxEq : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem u32MaxEq : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem unsignedMaxEq (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem unsignedSizeEq (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem signedMaxEq (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem signedMinEq (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]


attribute [local cbv_opaque] alloc.vec.CloneVec.clone
open Lean Meta in
local cbv_simproc ↓ cloneFixtureVec (alloc.vec.CloneVec.clone _ _) := fun e => withTransparency .all do
  let v := e.appArg!
  let inst := e.appFn!.appArg!
  let elem := e.appFn!.appFn!.appArg!
  let same ← withLocalDeclD `item elem fun x => do
    let copy ← mkAppM ``core.clone.Clone.clone #[inst, x]
    let result ← mkAppM ``Aeneas.Std.Result.ok #[x]
    unless ← isDefEq copy result do return none
    return some (← mkLambdaFVars #[x] (← mkEqRefl result))
  let some refl := same | return .rfl
  let theoremProof ← mkAppM ``BeamcProofs.Opt.FullPassSound.Fold.clone_vector #[inst, refl, v]
  let some (_, _, out) := (← inferType theoremProof).eq? | return .rfl
  return .step out theoremProof

private theorem cloneValType (ty : ssa.ValType) :
    ssa.ValType.Insts.CoreCloneClone.clone ty = ok ty := by cases ty <;> rfl

@[local cbv_eval] private theorem cloneVecValTypes (types : alloc.vec.Vec ssa.ValType) :
    alloc.vec.CloneVec.clone ({ clone := ssa.ValType.Insts.CoreCloneClone.clone } :
        core.clone.Clone ssa.ValType) types = ok types :=
  BeamcProofs.Opt.FullPassSound.Fold.clone_vector _ cloneValType types

attribute [local cbv_opaque] Slice.clone List.mapM_with_length

@[local cbv_eval] private theorem cloneSliceValTypes (types : Slice ssa.ValType) :
    Slice.clone ssa.ValType.Insts.CoreCloneClone.clone types = ok types := by
  obtain ⟨s, ran, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := types) (clone := ssa.ValType.Insts.CoreCloneClone.clone)
      (fun ty _ => cloneValType ty))
  exact same ▸ ran

@[local cbv_eval] private theorem cloneListValTypes (types : List ssa.ValType) :
    List.mapM_with_length ssa.ValType.Insts.CoreCloneClone.clone types =
      ok ⟨types, rfl⟩ := by
  obtain ⟨s, ran, same, _⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (List.clone_spec (l := types) (clone := ssa.ValType.Insts.CoreCloneClone.clone)
      (fun ty _ => cloneValType ty))
  have h : s = ⟨types, rfl⟩ := Subtype.ext same
  exact h ▸ ran

attribute [local cbv_eval] UScalar.cast_val_eq

private theorem copyList {α : Type} (clone : α → Result α)
    (identity : ∀ x, clone x = ok x) (items : List α) :
    List.mapM_with_length clone items = ok ⟨items, rfl⟩ := by
  obtain ⟨out, copied, same, _⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (List.clone_spec (l := items) (clone := clone) (fun x _ => identity x))
  have original : out = ⟨items, rfl⟩ := Subtype.ext same
  exact original ▸ copied

open Lean Meta in
local cbv_simproc ↓ copyFixtureList (List.mapM_with_length _ _) := fun e => withTransparency .all do
  let items := e.appArg!
  let clone := e.appFn!.appArg!
  let elem := e.appFn!.appFn!.appArg!
  let identity ← withLocalDeclD `item elem fun x => do
    let result ← mkAppM ``Aeneas.Std.Result.ok #[x]
    unless ← isDefEq (mkApp clone x) result do return none
    return some (← mkLambdaFVars #[x] (← mkEqRefl result))
  let some refl := identity | return .rfl
  let proof ← mkAppM ``copyList #[clone, refl, items]
  let some (_, _, out) := (← inferType proof).eq? | return .rfl
  return .step out proof

private theorem replicateValTypes (n : Usize) :
    alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term n =
      ok (alloc.vec.Vec.from (List.replicate n.val .Term) (by simp; scalar_tac)) := by
  obtain ⟨v, made, values, _⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.from_elem_global_spec ssa.ValType.Insts.CoreCloneClone .Term n rfl)
  have same : v = alloc.vec.Vec.from (List.replicate n.val .Term) (by simp; scalar_tac) :=
    (alloc.vec.Vec.eq_iff _ _).mpr (by simpa using values)
  exact same ▸ made

open Lean Meta in
local cbv_simproc ↓ fixtureParamTypes (alloc.vec.from_elem_global _ ssa.ValType.Term _) := fun e => do
  let proof ← mkAppM ``replicateValTypes #[e.appArg!]
  let some (_, lhs, rhs) := (← inferType proof).eq? | return .rfl
  unless ← withTransparency .all (isDefEq lhs e) do return .rfl
  return .step rhs proof

private theorem knownBind {α β : Type} (action : Result α) (value : α)
    (rest : α → Result β) (done : action = ok value) :
    Aeneas.Std.bind action rest = rest value := by rw [done, bind_ok]

-- Expose selected dispatcher branches without constructing congruence
-- proofs for every opcode in the generated matcher.
open Lean Meta in
private def reduceKnown (preserveBranches : Bool) : Nat → Expr → MetaM (Expr × Expr)
  | 0, e => return (e, ← mkEqRefl e)
  | fuel + 1, e => withTransparency .all do
    let head ← withCanUnfoldPred (fun _ i => pure (i.name != ``Aeneas.Std.bind &&
      i.name != ``Bind.bind && i.name != ``Aeneas.Std.Result.ok &&
      i.name != ``Aeneas.Std.Result.fail && i.name != ``Aeneas.Std.loop &&
      i.name != ``alloc.vec.CloneVec.clone && i.name != ``Slice.clone &&
      i.name != ``List.mapM_with_length && i.name != ``alloc.vec.from_elem_global &&
      (!preserveBranches || (i.name != ``ite && i.name != ``dite)))) <| whnf e
    unless head.isAppOf ``Aeneas.Std.bind do return (head, ← mkEqRefl head)
    let action := head.appFn!.appArg!
    let rest := head.appArg!
    let (solved, justification) ← reduceKnown preserveBranches fuel action
    unless solved.isAppOf ``Aeneas.Std.Result.ok do return (head, ← mkEqRefl head)
    let value := solved.appArg!
    let reduced ← mkAppM ``knownBind #[action, value, rest, justification]
    let (out, proof) ← reduceKnown preserveBranches fuel (mkApp rest value)
    return (out, ← mkEqTrans reduced proof)

open Lean Meta in
local cbv_simproc ↓ reduceFixtureEffect (ssa.lift.FnLift.effect_of _ _ _) := fun e => do
  let (body, proof) ← reduceKnown false 12 e
  if body == e then return .rfl
  return .step body proof

open Lean Meta in
local cbv_simproc ↓ reduceFixtureDispatch (ssa.lift.FnLift.lift_instr _ _ _ _) := fun e => do
  let (body, proof) ← reduceKnown false 16 e
  if body == e then return .rfl
  return .step body proof

@[local cbv_eval] private theorem usizeSliceIndex (s : Slice α) (i : Usize) :
    core.slice.index.Usize.index i s = s.index_usize i := rfl

@[local cbv_eval] private theorem usizeSliceIndexMut (s : Slice α) (i : Usize) :
    core.slice.index.Usize.index_mut i s = s.index_mut_usize i := rfl

-- Continue with proved bind and loop equations when reduction stops at an
-- opaque head. This is used only by the closed compilation check below.
open Lean Meta in
private def finishReduction : Nat → Expr → MetaM (Expr × Expr)
  | 0, e => throwError "lift evaluation stopped at {e.getAppFn.constName?}"
  | fuel + 1, e => withTransparency .all do
    let (head, prefixProof) ← reduceKnown true 18 e
    if head.isAppOf ``Aeneas.Std.Result.ok || head.isAppOf ``Aeneas.Std.Result.fail then
      return (head, prefixProof)
    if head.isAppOf ``Aeneas.Std.bind then
      let action := head.appFn!.appArg!
      let rest := head.appArg!
      let (solved, solvedBy) ← finishReduction fuel action
      unless solved.isAppOf ``Aeneas.Std.Result.ok do
        throwError "lift failed: {solved}"
      let value := solved.appArg!
      let continuation ← mkAppM ``knownBind #[action, value, rest, solvedBy]
      let (out, outBy) ← finishReduction fuel (mkApp rest value)
      return (out, ← mkEqTrans prefixProof (← mkEqTrans continuation outBy))
    if head.isAppOf ``Aeneas.Std.loop then
      let once ← mkAppM ``Aeneas.Std.loop.eq_1 #[head.appFn!.appArg!, head.appArg!]
      let some (_, _, next) := (← inferType once).eq? | throwError "expected loop equation"
      let (out, outBy) ← finishReduction fuel next
      return (out, ← mkEqTrans prefixProof (← mkEqTrans once outBy))
    match ← Lean.Meta.Tactic.Cbv.cbvEntry head with
    | .step next evaluated .. =>
      let (out, outBy) ← finishReduction fuel next
      return (out, ← mkEqTrans prefixProof (← mkEqTrans evaluated outBy))
    | .rfl .. =>
      let localRules ← ({} : SimpTheorems).addConst ``BeamcProofs.Ssa.cast_usize
      let ctx ← Simp.mkContext (config := {decide := true, maxSteps := 40000})
        (simpTheorems := #[← getSimpTheorems, localRules]) (congrTheorems := ← getSimpCongrTheorems)
      let (simpler, _) ← Meta.simp head ctx #[← Simp.getSimprocs]
      if simpler.expr == head then throwError "stuck: {head}"
      let (out, outBy) ← finishReduction fuel simpler.expr
      return (out, ← mkEqTrans prefixProof (← mkEqTrans (← simpler.getProof) outBy))

open Lean Meta Elab Tactic in
scoped elab "finish_lift_reduction" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, lhs, rhs) := (← goal.getType).eq? | throwError "expected equality"
  let (computed, justification) ← finishReduction 128 lhs
  if ← withAssignableSyntheticOpaque <| withTransparency .all (isDefEq computed rhs) then
    goal.assign justification
  else
    match ← Lean.Meta.Tactic.Cbv.cbvEntry computed with
    | .step reduced proof .. =>
      unless ← withAssignableSyntheticOpaque <| withTransparency .all (isDefEq reduced rhs) do
        throwError "computed {reduced}"
      goal.assign (← mkEqTrans justification proof)
    | .rfl .. => throwError "computed {computed}"

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
def echoFn : ssa.SsaFunction :=
  ⟨0#u32, 31#u32, 32#u32, 1#u16, .Boxed, vec [.Term], vec [.Term],
    vec [⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump 1#u32 (vec [0#u32])⟩,
      ⟨1#u32, vec [1#u32], vec [], .Return (vec [1#u32])⟩], vec [.Term, .Term, .Term]⟩

def echoCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  ⟨atoms, vec [echoFn], vec [(31#u32, 32#u32, 1#u32, 0#u32)], vec [], vec [], vec []⟩


def echoAtoms : List String :=
  ["false", "true", "ok", "error", "undefined", "badarg", "badarith", "badmatch",
    "function_clause", "case_clause", "if_clause", "undef", "badarity", "badfun",
    "badmap", "badkey", "badrecord", "system_limit", "normal", "kill", "killed", "exit",
    "throw", "nil", "dynamic_code_loading_disabled", "erlang", "!", "try_clause", "all",
    "error_handler", "undefined_function", "m", "f", "load_nif"]

def seedFacts : opt.facts.Facts :=
  ⟨vec [vec [.Any, .Any, .Any]], vec [vec [.Any]], vec [⟨vec [3#u64]⟩], ⟨vec [0#u64]⟩⟩

theorem echo_opt (atoms : alloc.vec.Vec String) :
    opt.facts.Facts.all_any (echoCore atoms) = ok seedFacts ∧
      opt.fold.canon_cmps (echoCore atoms) 0#usize seedFacts = ok (0#u32, echoCore atoms, seedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    constructor <;> (conv_lhs => cbv) <;> with_unfolding_all rfl

def EchoCompilation : Prop :=
  ∃ (plan : LiftPlan) (mc : ssa.program.ModCtx),
    lift_prepare input = ok (.Ok plan) ∧
    lift_planned plan 0#usize = ok (.Ok (echoFn, vec [])) ∧
    lift_finish plan (vec [echoFn]) (vec [vec []]) = ok (.Ok (echoCore plan.ctx.atoms.names)) ∧
    plan.prog.modules.val = [fixture] ∧ plan.ctx.mods.val = [mc] ∧ mc.mod_atom.val = 31 ∧
    plan.ctx.atoms.names.val = echoAtoms ∧ plan.literals.val = []

private structure PreparedEcho where
  plan : LiftPlan
  context : ssa.program.ModCtx
  prepared : lift_prepare input = ok (.Ok plan)
  moduleAt : plan.prog.modules.val = [fixture]
  contextAt : plan.ctx.mods.val = [context]
  named : context.mod_atom.val = 31
  atoms : plan.ctx.atoms.names.val = echoAtoms
  literals : plan.literals.val = []

private noncomputable def prepareEcho32 (bits : System.Platform.numBits = 32) : PreparedEcho := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def prepareEcho64 (bits : System.Platform.numBits = 64) : PreparedEcho := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl, rfl⟩

private theorem echoCompiles32 (bits : System.Platform.numBits = 32) : EchoCompilation := by
  let prep := prepareEcho32 bits
  refine ⟨prep.plan, prep.context, prep.prepared, ?_, ?_, prep.moduleAt, prep.contextAt,
    prep.named, prep.atoms, prep.literals⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem echoCompiles64 (bits : System.Platform.numBits = 64) : EchoCompilation := by
  let prep := prepareEcho64 bits
  refine ⟨prep.plan, prep.context, prep.prepared, ?_, ?_, prep.moduleAt, prep.contextAt,
    prep.named, prep.atoms, prep.literals⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

/-- Evaluate on both platform widths supported by the extracted program.
Each reduction step carries an equality checked by Lean. -/
theorem echoCompiles : EchoCompilation :=
  System.Platform.numBits_eq.elim echoCompiles32 echoCompiles64

def echoMergedFn : ssa.SsaFunction :=
  { echoFn with blocks := vec [
      ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Return (vec [0#u32])⟩,
      ⟨1#u32, vec [], vec [], .Unreachable⟩] }

theorem echo_merge :
    opt.rewrite.merge_blocks echoFn = ok (1#u32, echoMergedFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl


open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

def echoLiftInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, fixture, mc,
    alloc.vec.Vec.deref (vec [])⟩

private def echoInfo : ssa.program.FuncInfo :=
  ⟨0#u32, 0#usize, 1#usize, 4#usize, 32#u32, 1#u32⟩

private def echoLabels : alloc.vec.Vec U32 :=
  vec [BeamcCore.Lift.ssa.program.NONE, 0#u32, 1#u32]

private def echoEffect : BeamcCore.Lift.ssa.lift.Eff :=
  ⟨vec [], vec [], vec [], false, false, 0#u32, vec [], false, none, false, false, none, none⟩

private def echoSplit (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l echoInfo echoLabels with
    lit_base := 0#u32, bstart := vec [0#usize, 2#usize], bend := vec [2#usize, 4#usize] }

private def echoLayoutState (l : LiftInput) : FnLift :=
  { echoSplit l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

private def echoEffects (l : LiftInput) : FnLift :=
  { echoLayoutState l with effs := vec [echoEffect, { echoEffect with terminator := true },
    echoEffect, { echoEffect with uses := vec [0#u32], terminator := true }] }

private def echoHandlers (l : LiftInput) : FnLift :=
  { echoEffects l with entry_state := vec [some (vec []), some (vec [])] }

private def echoAnalyzed (l : LiftInput) : FnLift :=
  { echoHandlers l with live := vec [0#u64, 1#u64] }

def echoRawEntry : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump 2#u32 (vec [0#u32])⟩

def echoRawBefore : ssa.SsaBlock :=
  ⟨2#u32, vec [1#u32], vec [], .Unreachable⟩

def echoRawReturn : ssa.SsaBlock :=
  { echoRawBefore with term := .Return (vec [1#u32]) }

private def echoRawDead : ssa.SsaBlock :=
  ⟨1#u32, vec [], vec [.ConstAtom 2#u32 8#u32], .Raise 2#u64 2#u32⟩

private def echoScheduled (l : LiftInput) : FnLift :=
  { echoAnalyzed l with
    blocks := vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := vec [some 0#u32, none, none] }

private def echoAfterInfo (l : LiftInput) : FnLift :=
  { echoScheduled l with
    blocks := vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

def echoReturnCursor (l : LiftInput) : FnLift :=
  { echoAfterInfo l with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

private def echoEmitted (l : LiftInput) : FnLift :=
  { echoReturnCursor l with blocks := vec [echoRawEntry, echoRawDead, echoRawReturn], cur := none }

private theorem echoAnalysis (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (echoLiftInput plan mc) echoInfo (echoAnalyzed (echoLiftInput plan mc)) := by
  let l := echoLiftInput plan mc
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨vec (List.replicate 3 BeamcCore.Lift.ssa.program.NONE), echoSplit l, echoLayoutState l,
      echoEffects l, echoEffects l, echoHandlers l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem echoFirstBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (echoScheduled (echoLiftInput plan mc)) (echoLiftInput plan mc) 0#usize =
      ok (.Ok (), echoAfterInfo (echoLiftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem echoReturnBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (echoAfterInfo (echoLiftInput plan mc)) (echoLiftInput plan mc) 1#usize =
      ok (.Ok (), echoEmitted (echoLiftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem echoEmitAll (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_all (echoAnalyzed (echoLiftInput plan mc)) (echoLiftInput plan mc) =
      ok (.Ok (), echoEmitted (echoLiftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

def echoRawBlocks : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead, echoRawReturn]

private theorem echoCompact :
    ssa.verify.compact_and_mark_loops_core echoRawBlocks = ok (.Ok echoFn.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem echoStarted (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftLiteral.BlockStarts (echoAfterInfo (echoLiftInput plan mc)) 1#usize
      (echoReturnCursor (echoLiftInput plan mc), 3#usize) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨vec [none, none, none], ?_, ?_⟩
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

private theorem echoReturnSteps (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := echoLiftInput plan mc
    LiftCfgSim.EmissionSteps l 1#usize (echoReturnCursor l, 3#usize) (echoEmitted l, 4#usize) := by
  dsimp only
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem echoReturnDone (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := echoLiftInput plan mc
    LiftCfgSim.blockBody l 1#usize (echoEmitted l, 4#usize) = ok (.done (.Ok (), echoEmitted l)) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- The return cursor is reinstated from the production schedule before
its row is renumbered by compaction. -/
theorem echoReturnEmission (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (emptyLiterals : plan.literals.val = []) :
    ∃ linked : LiftMixed.LinkedLift (echoCore plan.ctx.atoms.names) echoFn,
      linked.input =
        ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, fixture, mc,
          alloc.vec.Vec.deref plan.literals⟩ ∧
      linked.emitted.blocks = echoRawBlocks ∧
      linked.emitsIn 1#usize 3#usize (echoReturnCursor (echoLiftInput plan mc)) := by
  let l := echoLiftInput plan mc
  have first := echoFirstBlock plan mc
  have last := echoReturnBlock plan mc
  have schedule : LiftCfgSim.FunctionEmissionSteps l (echoScheduled l, 0#usize)
      (echoAfterInfo l, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ first rfl
  let linked : LiftMixed.LinkedLift (echoCore plan.ctx.atoms.names) echoFn :=
    ⟨l, echoAnalyzed l, echoEmitted l, by simp [echoCore, vec], ⟨echoInfo, echoAnalysis plan mc⟩,
      echoEmitAll plan mc, echoCompact, echoScheduled l, rfl, 2#usize,
      .emit schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ last rfl⟩
  have literals : plan.literals = vec [] :=
    (alloc.vec.Vec.eq_iff _ _).mpr emptyLiterals
  have inputEq : linked.input =
      ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, fixture, mc,
        alloc.vec.Vec.deref plan.literals⟩ := by rw [literals]; rfl
  exact ⟨linked, inputEq, rfl, 2#usize, echoAfterInfo l, echoEmitted l,
    (echoReturnCursor l, 3#usize), (echoEmitted l, 4#usize), schedule, last, rfl, .refl,
    echoStarted plan mc, .refl, echoReturnSteps plan mc, echoReturnDone plan mc⟩

theorem echoEntrySuccessors :
    ssa.verify.block_succs echoRawEntry (alloc.vec.Vec.new U32) = ok (vec [2#u32]) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem echoReturnSuccessors :
    ssa.verify.block_succs echoRawReturn (alloc.vec.Vec.new U32) = ok (vec []) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
