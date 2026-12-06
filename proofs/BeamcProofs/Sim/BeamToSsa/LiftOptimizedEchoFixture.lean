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


namespace Branch

private def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩
private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩
private def move (value : I64) : beam.BeamInstr := ⟨64#u16, vec [.LiteralInt value, .XReg 0#u32]⟩

def bytecode : beam.BeamInstr :=
  ⟨59#u16, vec [.XReg 0#u32, .Label 4#u32, .List (vec [.LiteralInt 0#i64, .Label 3#u32]) ]⟩

def beamModule : beam.BeamModule :=
  { fixture with
    code := vec [label 1#u64, ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64]⟩,
      label 2#u64, bytecode, label 4#u64, move 9#i64, ret, label 3#u64, move 7#i64, ret,
      ⟨3#u16, vec []⟩]
    max_opcode := 64#u32
    label_count := 5#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

private def entryRow (branch : U32) : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump branch (vec [0#u32])⟩

private def switchRow (id hit fallback : U32) : ssa.SsaBlock :=
  ⟨id, vec [1#u32], vec [], .Switch 1#u32 .Exact (vec [⟨.Small 0#i64, hit, vec []⟩]) fallback (vec [])⟩

private def returnRow (id result : U32) (value : I64) : ssa.SsaBlock :=
  ⟨id, vec [], vec [.ConstSmall result value], .Return (vec [result])⟩

def function : ssa.SsaFunction :=
  { echoFn with
    blocks := vec [entryRow 1#u32, switchRow 1#u32 3#u32 2#u32, returnRow 2#u32 3#u32 9#i64,
      returnRow 3#u32 4#u32 7#i64]
    val_types := vec [.Term, .Term, .Term, .Term, .Term] }

def core (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions := vec [function] }

private def liftInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc, alloc.vec.Vec.deref (vec [])⟩

private def info : ssa.program.FuncInfo :=
  ⟨0#u32, 0#usize, 1#usize, 10#usize, 32#u32, 1#u32⟩

private def labels : alloc.vec.Vec U32 :=
  vec [BeamcCore.Lift.ssa.program.NONE, 0#u32, 1#u32, 3#u32, 2#u32]

private def split (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l info labels with
    lit_base := 0#u32
    bstart := vec [0#usize, 2#usize, 4#usize, 7#usize]
    bend := vec [2#usize, 4#usize, 7#usize, 10#usize] }

private def layout (l : LiftInput) : FnLift :=
  { split l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

private def selected : BeamcCore.Lift.ssa.lift.Eff :=
  { echoEffect with uses := vec [0#u32], edges := vec [4#u32, 3#u32], terminator := true }

private def moved : BeamcCore.Lift.ssa.lift.Eff :=
  { echoEffect with defs := vec [0#u32] }

private def returned : BeamcCore.Lift.ssa.lift.Eff :=
  { echoEffect with uses := vec [0#u32], terminator := true }

private def effects (l : LiftInput) : FnLift :=
  { layout l with effs := vec [echoEffect, { echoEffect with terminator := true }, echoEffect,
    selected, echoEffect, moved, returned, echoEffect, moved, returned] }

private def handlers (l : LiftInput) : FnLift :=
  { effects l with entry_state := vec [some (vec []), some (vec []), some (vec []), some (vec [])] }

private def analyzed (l : LiftInput) : FnLift :=
  { handlers l with live := vec [0#u64, 1#u64, 0#u64, 0#u64] }

private def blank (id : U32) (args : alloc.vec.Vec U32 := vec []) : ssa.SsaBlock :=
  ⟨id, args, vec [], .Unreachable⟩

private def rawEntry : ssa.SsaBlock := entryRow 2#u32
private def rawSwitch : ssa.SsaBlock := switchRow 2#u32 4#u32 3#u32
private def rawDefault : ssa.SsaBlock := returnRow 3#u32 3#u32 9#i64
private def rawHit : ssa.SsaBlock := returnRow 4#u32 4#u32 7#i64

def blocks : alloc.vec.Vec ssa.SsaBlock :=
  vec [rawEntry, echoRawDead, rawSwitch, rawDefault, rawHit]

private def scheduled (l : LiftInput) : FnLift :=
  { analyzed l with
    blocks := vec [rawEntry, blank 1#u32, blank 2#u32 (vec [1#u32]), blank 3#u32, blank 4#u32]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32, 3#u32, 4#u32]
    param_regs := vec [vec [], vec [0#u32], vec [], vec []]
    regs := vec [some 0#u32, none, none] }

private def afterInfo (l : LiftInput) : FnLift :=
  { scheduled l with
    blocks := vec [rawEntry, echoRawDead, blank 2#u32 (vec [1#u32]), blank 3#u32, blank 4#u32]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

private def beforeSelect (l : LiftInput) : FnLift :=
  { afterInfo l with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

private def afterSelect (l : LiftInput) : FnLift :=
  { beforeSelect l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, blank 3#u32, blank 4#u32],
    cur := none }

private def beforeDefault (l : LiftInput) : FnLift :=
  { afterSelect l with regs := vec [none, none, none], cur := some 3#u32 }

private def defaultReturn (l : LiftInput) : FnLift :=
  { beforeDefault l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, { rawDefault with term := .Unreachable }, blank 4#u32]
    regs := vec [some 3#u32, none, none]
    val_types := vec [.Term, .Term, .Term, .Term] }

private def afterDefault (l : LiftInput) : FnLift :=
  { defaultReturn l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, rawDefault, blank 4#u32],
    cur := none }

private def beforeHit (l : LiftInput) : FnLift :=
  { afterDefault l with regs := vec [none, none, none], cur := some 4#u32 }

private def hitReturn (l : LiftInput) : FnLift :=
  { beforeHit l with
    blocks := vec [rawEntry, echoRawDead, rawSwitch, rawDefault, { rawHit with term := .Unreachable }]
    regs := vec [some 4#u32, none, none]
    val_types := vec [.Term, .Term, .Term, .Term, .Term] }

private def emitted (l : LiftInput) : FnLift :=
  { hitReturn l with blocks, cur := none }

private theorem analysis (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (liftInput plan mc) info (analyzed (liftInput plan mc)) := by
  let l := liftInput plan mc
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨vec (List.replicate 5 BeamcCore.Lift.ssa.program.NONE), split l, layout l,
      effects l, effects l, handlers l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

private theorem dispatchSelect (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeSelect (liftInput plan mc)) (liftInput plan mc) 3#usize 1#usize =
      ok (.Ok 0#usize, afterSelect (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem dispatchDefault (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeDefault (liftInput plan mc)) (liftInput plan mc) 5#usize 2#usize =
      ok (.Ok 0#usize, defaultReturn (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem dispatchHit (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (beforeHit (liftInput plan mc)) (liftInput plan mc) 8#usize 3#usize =
      ok (.Ok 0#usize, hitReturn (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction


/-- Live cursors for the source instructions with emitted SSA rows. -/
inductive Site where
  | branch | defaultMove | defaultRet | hitMove | hitRet

def Site.index : Site → Usize
  | .branch => 3#usize
  | .defaultMove => 5#usize
  | .defaultRet => 6#usize
  | .hitMove => 8#usize
  | .hitRet => 9#usize

def Site.block : Site → Usize
  | .branch => 1#usize
  | .defaultMove | .defaultRet => 2#usize
  | .hitMove | .hitRet => 3#usize

def Site.current : Site → U32
  | .branch => 2#u32
  | .defaultMove | .defaultRet => 3#u32
  | .hitMove | .hitRet => 4#u32

def Site.dense : Site → U32
  | .branch => 1#u32
  | .defaultMove | .defaultRet => 2#u32
  | .hitMove | .hitRet => 3#u32

def Site.targetPc : Site → Nat
  | .branch => 2
  | .defaultMove => 3
  | .defaultRet => 4
  | .hitMove => 5
  | .hitRet => 6

def Site.offset : Site → Nat
  | .defaultRet | .hitRet => 1
  | _ => 0

def Site.frameState (plan : LiftPlan) (mc : ssa.program.ModCtx) (site : Site) : FnLift :=
  let l := liftInput plan mc
  match site with
  | .branch => beforeSelect l
  | .defaultMove => beforeDefault l
  | .defaultRet => defaultReturn l
  | .hitMove => beforeHit l
  | .hitRet => hitReturn l

def Site.original : Site → ssa.SsaBlock
  | .branch => rawSwitch
  | .defaultMove | .defaultRet => rawDefault
  | .hitMove | .hitRet => rawHit

def Site.prefixRow : Site → ssa.SsaBlock
  | .branch => blank 2#u32 (vec [1#u32])
  | .defaultMove => blank 3#u32
  | .defaultRet => { rawDefault with term := .Unreachable }
  | .hitMove => blank 4#u32
  | .hitRet => { rawHit with term := .Unreachable }

def Site.finalRow : Site → ssa.SsaBlock
  | .branch => switchRow 1#u32 3#u32 2#u32
  | .defaultMove | .defaultRet => returnRow 2#u32 3#u32 9#i64
  | .hitMove | .hitRet => returnRow 3#u32 4#u32 7#i64

private theorem dispatchReturnDefault (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (defaultReturn (liftInput plan mc)) (liftInput plan mc) 6#usize 2#usize =
      ok (.Ok 0#usize, afterDefault (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem dispatchReturnHit (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_instr (hitReturn (liftInput plan mc)) (liftInput plan mc) 9#usize 3#usize =
      ok (.Ok 0#usize, emitted (liftInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

attribute [local cbv_eval] dispatchSelect dispatchDefault dispatchHit dispatchReturnDefault dispatchReturnHit

private theorem emitBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    FnLift.lift_block (scheduled l) l 0#usize = ok (.Ok (), afterInfo l) ∧
    FnLift.lift_block (afterInfo l) l 1#usize = ok (.Ok (), afterSelect l) ∧
    FnLift.lift_block (afterSelect l) l 2#usize = ok (.Ok (), afterDefault l) ∧
    FnLift.lift_block (afterDefault l) l 3#usize = ok (.Ok (), emitted l) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem emitAll (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    FnLift.lift_all (analyzed l) l = ok (.Ok (), emitted l) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem compact :
    ssa.verify.compact_and_mark_loops_core blocks = ok (.Ok function.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem blockStart (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftLiteral.BlockStarts (afterInfo l) 1#usize (beforeSelect l, 3#usize) ∧
    LiftLiteral.BlockStarts (afterSelect l) 2#usize (beforeDefault l, 5#usize) ∧
    LiftLiteral.BlockStarts (afterDefault l) 3#usize (beforeHit l, 8#usize) := by
  dsimp only
  unfold LiftLiteral.BlockStarts
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨⟨vec [none, none, none], ?_, ?_⟩, ⟨vec [none, none, none], ?_, ?_⟩,
      ⟨vec [none, none, none], ?_, ?_⟩⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem cursorSteps (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftCfgSim.EmissionSteps l 1#usize (beforeSelect l, 3#usize) (afterSelect l, 4#usize) ∧
    LiftCfgSim.EmissionSteps l 2#usize (beforeDefault l, 5#usize) (defaultReturn l, 6#usize) ∧
    LiftCfgSim.EmissionSteps l 2#usize (defaultReturn l, 6#usize) (afterDefault l, 7#usize) ∧
    LiftCfgSim.EmissionSteps l 3#usize (beforeHit l, 8#usize) (hitReturn l, 9#usize) ∧
    LiftCfgSim.EmissionSteps l 3#usize (hitReturn l, 9#usize) (emitted l, 10#usize) := by
  dsimp only
  refine ⟨.next .refl ?_ (dispatchSelect plan mc) rfl, .next .refl ?_ (dispatchDefault plan mc) rfl,
    .next .refl ?_ (dispatchReturnDefault plan mc) rfl, .next .refl ?_ (dispatchHit plan mc) rfl,
    .next .refl ?_ (dispatchReturnHit plan mc) rfl⟩
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem blockDone (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    let l := liftInput plan mc
    LiftCfgSim.blockBody l 1#usize (afterSelect l, 4#usize) = ok (.done (.Ok (), afterSelect l)) ∧
    LiftCfgSim.blockBody l 2#usize (afterDefault l, 7#usize) = ok (.done (.Ok (), afterDefault l)) ∧
    LiftCfgSim.blockBody l 3#usize (emitted l, 10#usize) = ok (.done (.Ok (), emitted l)) := by
  dsimp only
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem append_emission {l : LiftInput} {b : Usize} {first mid last : FnLift × Usize}
    (prefixRun : LiftCfgSim.EmissionSteps l b first mid) (suffix : LiftCfgSim.EmissionSteps l b mid last) :
    LiftCfgSim.EmissionSteps l b first last := by
  induction suffix with
  | refl => exact prefixRun
  | next _ step dispatch width ih => exact .next ih step dispatch width

theorem emitted_sites (plan : LiftPlan) (mc : ssa.program.ModCtx) (emptyLiterals : plan.literals.val = []) :
    ∃ linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) function,
      linked.input =
        ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc,
          alloc.vec.Vec.deref plan.literals⟩ ∧
      linked.emitted.blocks = blocks ∧
      ∀ tag : Site, linked.emitsIn tag.block tag.index (tag.frameState plan mc) := by
  let l := liftInput plan mc
  obtain ⟨info, select, default, hit⟩ := emitBlock plan mc
  obtain ⟨startSelect, startDefault, startHit⟩ := blockStart plan mc
  obtain ⟨selectStep, defaultMove, defaultRet, hitMove, hitRet⟩ := cursorSteps plan mc
  obtain ⟨doneSelect, doneDefault, doneHit⟩ := blockDone plan mc
  have infoSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterInfo l, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ info rfl
  have selectSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterSelect l, 2#usize) :=
    .emit infoSchedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ select rfl
  have defaultSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterDefault l, 3#usize) :=
    .emit selectSchedule ⟨3#u32, rfl, by with_unfolding_all decide⟩ default rfl
  let linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) function :=
    ⟨l, analyzed l, emitted l, by simp [core, vec], ⟨_, analysis plan mc⟩, emitAll plan mc, compact,
      scheduled l, rfl, 4#usize, .emit defaultSchedule ⟨4#u32, rfl, by with_unfolding_all decide⟩ hit rfl⟩
  have literals : plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr emptyLiterals
  refine ⟨linked, ?_, rfl, ?_⟩
  · rw [literals]
    rfl
  · intro tag
    have hitSchedule : LiftCfgSim.FunctionEmissionSteps l (afterDefault l, 3#usize) (emitted l, 4#usize) :=
      .emit .refl ⟨4#u32, rfl, by with_unfolding_all decide⟩ hit rfl
    have suffixSelect :
        LiftCfgSim.FunctionEmissionSteps l (afterSelect l, 2#usize) (emitted l, 4#usize) :=
      .emit (.emit .refl ⟨3#u32, rfl, by with_unfolding_all decide⟩ default rfl)
        ⟨4#u32, rfl, by with_unfolding_all decide⟩ hit rfl
    cases tag
    · exact ⟨2#usize, afterInfo l, afterSelect l, (beforeSelect l, 3#usize), (afterSelect l, 4#usize),
        infoSchedule, select, rfl, suffixSelect, startSelect, .refl, selectStep, doneSelect⟩
    · exact ⟨3#usize, afterSelect l, afterDefault l, (beforeDefault l, 5#usize), (afterDefault l, 7#usize),
        selectSchedule, default, rfl, hitSchedule, startDefault, .refl, append_emission defaultMove defaultRet, doneDefault⟩
    · exact ⟨3#usize, afterSelect l, afterDefault l, (beforeDefault l, 5#usize), (afterDefault l, 7#usize),
        selectSchedule, default, rfl, hitSchedule, startDefault, defaultMove, defaultRet, doneDefault⟩
    · exact ⟨4#usize, afterDefault l, emitted l, (beforeHit l, 8#usize), (emitted l, 10#usize),
        defaultSchedule, hit, rfl, .refl, startHit, .refl, append_emission hitMove hitRet, doneHit⟩
    · exact ⟨4#usize, afterDefault l, emitted l, (beforeHit l, 8#usize), (emitted l, 10#usize),
        defaultSchedule, hit, rfl, .refl, startHit, hitMove, hitRet, doneHit⟩

private def discoverySeed : alloc.vec.Vec U32 :=
  vec [0#u32, ssa.verify.NONE, ssa.verify.NONE, ssa.verify.NONE, ssa.verify.NONE]

def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32, 3#u32, 2#u32]

private theorem discover :
    ssa.verify.compact_and_mark_loops_core_loop0 blocks blocks.len discoverySeed (vec [0#u32]) 0#usize false =
      ok (visited, false) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem visitedRows (i : Nat) :
    BeamcProofs.Ssa.marked visited.val i ↔ LiftReachability.Reachable blocks i := by
  have onlyFirst : ∀ j, BeamcProofs.Ssa.marked discoverySeed.val j → j = 0 := by
    intro j seen
    cases j with
    | zero => rfl
    | succ j =>
      rcases j with _ | _ | _ | _ | j
      all_goals
        exact (seen (by with_unfolding_all rfl)).elim
  have fits : blocks.val.length < ssa.verify.NONE.val := by
    rw [BeamcProofs.Ssa.none_val]
    change 5 < U32.max
    scalar_tac
  exact (LiftReachability.visit_reachable fits rfl rfl onlyFirst rfl discover).2.2 i

private structure PreparedBranch where
  plan : LiftPlan
  context : ssa.program.ModCtx
  prepared : lift_prepare beamProgram = ok (.Ok plan)
  modules : plan.prog.modules.val = [beamModule]
  contexts : plan.ctx.mods.val = [context]
  functions : plan.ctx.funcs.val = [info]
  named : context.mod_atom.val = 31
  atoms : plan.ctx.atoms.names.val = echoAtoms
  literals : plan.literals.val = []

private noncomputable def prepareBranch32 (bits : System.Platform.numBits = 32) : PreparedBranch := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def prepareBranch64 (bits : System.Platform.numBits = 64) : PreparedBranch := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem verify :
    ssa.verify.verify_function function = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits <;> (conv_lhs => cbv)

private theorem plannedBranch (prep : PreparedBranch) :
    lift_planned prep.plan 0#usize = ok (.Ok (function, vec [])) := by
  have modules : prep.plan.prog.modules = vec [beamModule] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.modules
  have contexts : prep.plan.ctx.mods = vec [prep.context] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.contexts
  have infos : prep.plan.ctx.funcs = vec [info] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.functions
  have literals : prep.plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr prep.literals
  have fnId : UScalar.cast .U32 (0#usize) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    simp
  have offset : UScalar.cast .Usize (0#u32) = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp
  have params : alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term
      (UScalar.cast .Usize info.arity) = ok (vec [.Term]) := by
    rw [replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [vec, alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl
  have infoRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.ctx.funcs (UScalar.cast .Usize (0#u32)) = ok info := by
    rw [infos, offset]
    with_unfolding_all rfl
  have moduleRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.prog.modules (UScalar.cast .Usize info.module) = ok beamModule := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [modules, offset]
    with_unfolding_all rfl
  have contextRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.ctx.mods (UScalar.cast .Usize info.module) = ok prep.context := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [contexts, offset]
    with_unfolding_all rfl
  have compiled := LiftFunction.lift_function_of_emission infoRun moduleRun contextRun
    (analysis prep.plan prep.context) (emitAll prep.plan prep.context) compact params
  have named : prep.context.mod_atom = 31#u32 := UScalar.eq_of_val_eq prep.named
  rw [named] at compiled
  have lifted : BeamcCore.Lift.ssa.lift.lift_function prep.plan.prog prep.plan.ctx
      (alloc.vec.Vec.deref prep.plan.literals) 0#u32 = ok (.Ok (function, vec [])) := by
    rw [literals]
    exact compiled
  simp only [lift_planned, lift, bind_ok, fnId, lifted, core.result.Result.Insts.CoreOpsTry.branch]
  change Aeneas.Std.bind (ssa.verify.verify_function function) _ = _
  simp only [verify, bind_ok]

def Compilation : Prop :=
  ∃ (plan : LiftPlan) (mc : ssa.program.ModCtx),
    lift_prepare beamProgram = ok (.Ok plan) ∧
    lift_planned plan 0#usize = ok (.Ok (function, vec [])) ∧
    lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names)) ∧
    plan.prog.modules.val = [beamModule] ∧ plan.ctx.mods.val = [mc] ∧ mc.mod_atom.val = 31 ∧
    plan.ctx.atoms.names.val = echoAtoms ∧ plan.literals.val = []

theorem compiles : Compilation := by
  rcases System.Platform.numBits_eq with bits | bits
  · let prep := prepareBranch32 bits
    refine ⟨prep.plan, prep.context, prep.prepared, plannedBranch prep, ?_, prep.modules, prep.contexts,
      prep.named, prep.atoms, prep.literals⟩
    conv_lhs => cbv
    with_unfolding_all rfl
  · let prep := prepareBranch64 bits
    refine ⟨prep.plan, prep.context, prep.prepared, plannedBranch prep, ?_, prep.modules, prep.contexts,
      prep.named, prep.atoms, prep.literals⟩
    conv_lhs => cbv
    with_unfolding_all rfl

attribute [local cbv_eval] BeamcProofs.Opt.FullPassSound.Fold.clone_terminator

private def branchFacts : opt.facts.Facts :=
  ⟨vec [vec [.Any, .Any, .Any, .Any, .Any]], vec [vec [.Any]], vec [⟨vec [15#u64]⟩], ⟨vec [0#u64]⟩⟩

private theorem useCounts :
    opt.cfg.use_counts function = ok (vec [1#u32, 1#u32, 0#u32, 1#u32, 1#u32]) := by
  rcases System.Platform.numBits_eq with bits | bits <;>
    (conv_lhs => cbv) <;> with_unfolding_all rfl

-- None of these terminators is a conditional branch on a comparison
-- value, so the production loop leaves both accumulators unchanged.
private theorem canonLoop (facts : opt.facts.Facts) (uses : alloc.vec.Vec U32) :
    opt.fold.canon_cmps_loop0 0#usize facts uses function.blocks 0#u32 function.blocks.len 0#usize =
      ok (facts, function.blocks, 0#u32) := by
  rcases System.Platform.numBits_eq with bits | bits <;>
    (conv_lhs => cbv) <;> with_unfolding_all rfl

theorem canon (atoms : alloc.vec.Vec String) :
    ∃ facts next, opt.facts.Facts.all_any (core atoms) = ok facts ∧
      opt.fold.canon_cmps (core atoms) 0#usize facts = ok (0#u32, core atoms, next) := by
  refine ⟨branchFacts, branchFacts, ?_, ?_⟩
  · rcases System.Platform.numBits_eq with bits | bits <;>
      (conv_lhs => cbv) <;> with_unfolding_all rfl
  · have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) (core atoms).functions 0#usize =
        ok function := by with_unfolding_all rfl
    have write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) (core atoms).functions 0#usize =
        ok (function, (core atoms).functions.set 0#usize) := by
      rw [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
        ← alloc.vec.Vec.index_slice_index, read]
      change Aeneas.Std.bind (ok function) _ = _
      rw [bind_ok]
    unfold opt.fold.canon_cmps
    rw [read, bind_ok, useCounts, bind_ok, write, bind_ok]
    change Aeneas.Std.bind (opt.fold.canon_cmps_loop0 0#usize branchFacts
      (vec [1#u32, 1#u32, 0#u32, 1#u32, 1#u32]) function.blocks 0#u32 function.blocks.len 0#usize) _ = _
    simp only [canonLoop, bind_ok]
    with_unfolding_all rfl

/-- The actual entry passes its incoming value to the block containing
SELECT_VAL. Block merging substitutes that parameter into the switch. -/
private def branchTerm (onMatch onDefault : U32) : ssa.SsaTerm :=
  .Switch 0#u32 .Exact (vec [⟨.Small 0#i64, onMatch, vec []⟩]) onDefault (vec [])

def merged : ssa.SsaFunction :=
  { function with blocks := vec [
    ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], branchTerm 3#u32 2#u32⟩,
    ⟨1#u32, vec [], vec [], .Unreachable⟩, function.blocks.val[2], function.blocks.val[3]] }

def compacted : ssa.SsaFunction :=
  { function with blocks := vec [
    ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], branchTerm 2#u32 1#u32⟩,
    { function.blocks.val[2] with id := 1#u32 }, { function.blocks.val[3] with id := 2#u32 }] }

set_option maxHeartbeats 2000000 in
theorem mergeProduction : opt.rewrite.merge_blocks function = ok (1#u32, merged) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

set_option maxHeartbeats 2000000 in
theorem compactProduction : opt.rewrite.remove_unreachable merged = ok compacted := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end Branch

namespace TailCall

private def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩

private def funcInfo (fn : U32) : beam.BeamInstr :=
  ⟨2#u16, vec [.Atom 0#u32, .Atom fn, .Unsigned 1#u64]⟩

def bytecode : beam.BeamInstr := ⟨6#u16, vec [.Unsigned 1#u64, .Label 4#u32]⟩

def beamModule : beam.BeamModule :=
  { fixture with
    atoms := vec ["m", "f", "g", "load_nif"]
    code := vec [label 1#u64, funcInfo 1#u32, label 2#u64, bytecode,
      label 3#u64, funcInfo 2#u32, label 4#u64, ⟨19#u16, vec []⟩, ⟨3#u16, vec []⟩]
    label_count := 5#u32
    function_count := 2#u32 }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def caller : ssa.SsaFunction :=
  { echoFn with blocks := vec [echoFn.blocks.val[0],
      { echoFn.blocks.val[1] with term := .TailCallDirect 1#u32 (vec [1#u32]) }] }

def callee : ssa.SsaFunction := { echoFn with id := 1#u32, fun_atom := 33#u32 }

def core (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions := vec [caller, callee] }

def functions : alloc.vec.Vec ssa.SsaFunction := vec [caller, callee]

def pools : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode) := vec [vec [], vec []]

def atoms : List String :=
  echoAtoms.take 33 ++ ["g", "load_nif"]

structure Prepared where
  plan : LiftPlan
  context : ssa.program.ModCtx
  ready : lift_prepare beamProgram = ok (.Ok plan)
  moduleAt : plan.prog.modules.val = [beamModule]
  contextAt : plan.ctx.mods.val = [context]
  moduleName : context.mod_atom.val = 31
  atomNames : plan.ctx.atoms.names.val = atoms
  noLiterals : plan.literals.val = []

private noncomputable def prepared32 (bits : System.Platform.numBits = 32) : Prepared := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def prepared64 (bits : System.Platform.numBits = 64) : Prepared := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl, rfl⟩

def Compiles : Prop :=
  ∃ prep : Prepared,
    lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])) ∧
    lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])) ∧
    lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names))

private theorem compiles32 (bits : System.Platform.numBits = 32) : Compiles := by
  let prep := prepared32 bits
  refine ⟨prep, ?_, ?_, ?_⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem compiles64 (bits : System.Platform.numBits = 64) : Compiles := by
  let prep := prepared64 bits
  refine ⟨prep, ?_, ?_, ?_⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem compiles : Compiles :=
  System.Platform.numBits_eq.elim compiles32 compiles64

def mergedCallee : ssa.SsaFunction := { echoMergedFn with id := 1#u32, fun_atom := 33#u32 }

def compactedCallee : ssa.SsaFunction :=
  { mergedCallee with blocks := vec [mergedCallee.blocks.val[0]] }

theorem merge_callee : opt.rewrite.merge_blocks callee = ok (1#u32, mergedCallee) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem compact_callee : opt.rewrite.remove_unreachable mergedCallee = ok compactedCallee := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl


private def calleeInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc, alloc.vec.Vec.deref (vec [])⟩

private def calleeInfo : ssa.program.FuncInfo :=
  ⟨0#u32, 4#usize, 5#usize, 8#usize, 33#u32, 1#u32⟩

private def calleeSplit (l : LiftInput) : FnLift :=
  let none := BeamcCore.Lift.ssa.program.NONE
  { LiftFunction.initialState l calleeInfo (vec [none, none, none, 0#u32, 1#u32]) with
    lit_base := 0#u32, bstart := vec [4#usize, 6#usize], bend := vec [6#usize, 8#usize] }

private def calleeLayout (l : LiftInput) : FnLift :=
  { calleeSplit l with lay := ⟨3#u32, 0#u32, 0#u32⟩ }

private def calleeEffects (l : LiftInput) : FnLift :=
  { calleeLayout l with effs := vec [echoEffect, { echoEffect with terminator := true },
    echoEffect, { echoEffect with uses := vec [0#u32], terminator := true }] }

private def calleeHandlers (l : LiftInput) : FnLift :=
  { calleeEffects l with entry_state := vec [some (vec []), some (vec [])] }

private def calleeAnalyzed (l : LiftInput) : FnLift :=
  { calleeHandlers l with live := vec [0#u64, 1#u64] }

private def calleeScheduled (l : LiftInput) : FnLift :=
  { calleeAnalyzed l with
    blocks := vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := vec [some 0#u32, none, none] }

private def calleeAfterInfo (l : LiftInput) : FnLift :=
  { calleeScheduled l with
    blocks := vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := vec [.Term, .Term, .Term]
    regs := vec [none, none, none] }

def returnCursor (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { calleeAfterInfo (calleeInput plan mc) with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

private def calleeEmitted (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { returnCursor plan mc with blocks := echoRawBlocks, cur := none }

private theorem calleeAnalysis (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (calleeInput plan mc) calleeInfo (calleeAnalyzed (calleeInput plan mc)) := by
  let l := calleeInput plan mc
  rcases System.Platform.numBits_eq with bits | bits <;>
    refine ⟨vec (List.replicate 5 BeamcCore.Lift.ssa.program.NONE), calleeSplit l, calleeLayout l,
      calleeEffects l, calleeEffects l, calleeHandlers l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem calleeFirstBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (calleeScheduled (calleeInput plan mc)) (calleeInput plan mc) 0#usize =
      ok (.Ok (), calleeAfterInfo (calleeInput plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem calleeReturnBlock (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (calleeAfterInfo (calleeInput plan mc)) (calleeInput plan mc) 1#usize =
      ok (.Ok (), calleeEmitted plan mc) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem calleeEmitAll (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_all (calleeAnalyzed (calleeInput plan mc)) (calleeInput plan mc) =
      ok (.Ok (), calleeEmitted plan mc) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem calleeStarted (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftLiteral.BlockStarts (calleeAfterInfo (calleeInput plan mc)) 1#usize
      (returnCursor plan mc, 7#usize) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨vec [none, none, none], ?_, ?_⟩
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

private theorem calleeReturnSteps (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.EmissionSteps (calleeInput plan mc) 1#usize
      (returnCursor plan mc, 7#usize) (calleeEmitted plan mc, 8#usize) := by
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem calleeReturnDone (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.blockBody (calleeInput plan mc) 1#usize (calleeEmitted plan mc, 8#usize) =
      ok (.done (.Ok (), calleeEmitted plan mc)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- The real callee's return cursor, with its label skipped by the production
block scheduler and its return row numbered by the production compactor. -/
theorem returnEmitted (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    ∃ linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) callee,
      linked.input.m = beamModule ∧ linked.emitted.blocks = echoRawBlocks ∧
      linked.emitsIn 1#usize 7#usize (returnCursor plan mc) := by
  let l := calleeInput plan mc
  have first := calleeFirstBlock plan mc
  have last := calleeReturnBlock plan mc
  have schedule : LiftCfgSim.FunctionEmissionSteps l (calleeScheduled l, 0#usize)
      (calleeAfterInfo l, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ first rfl
  let linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) callee :=
    ⟨l, calleeAnalyzed l, calleeEmitted plan mc, by simp [core, vec], ⟨calleeInfo, calleeAnalysis plan mc⟩,
      calleeEmitAll plan mc, echoCompact, calleeScheduled l, rfl, 2#usize,
      .emit schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ last rfl⟩
  exact ⟨linked, rfl, rfl, 2#usize, calleeAfterInfo l, calleeEmitted plan mc,
    (returnCursor plan mc, 7#usize), (calleeEmitted plan mc, 8#usize), schedule, last, rfl, .refl,
    calleeStarted plan mc, .refl, calleeReturnSteps plan mc, calleeReturnDone plan mc⟩


end TailCall

namespace TailLoop

def bytecode : beam.BeamInstr := ⟨6#u16, vec [.Unsigned 1#u64, .Label 2#u32]⟩

def beamModule : beam.BeamModule :=
  { fixture with code := vec [fixture.code.val[0], fixture.code.val[1], fixture.code.val[2],
      bytecode, fixture.code.val[4]] }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def fn : ssa.SsaFunction :=
  { echoFn with blocks := vec [echoFn.blocks.val[0],
      { echoFn.blocks.val[1] with term := .TailCallDirect 0#u32 (vec [1#u32]) }] }

def core (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions := vec [fn] }

def labels : alloc.vec.Vec U32 :=
  vec [ssa.program.NONE, ssa.program.NONE, 0#u32]

structure Prepared where
  plan : LiftPlan
  context : ssa.program.ModCtx
  ready : lift_prepare beamProgram = ok (.Ok plan)
  moduleAt : plan.prog.modules.val = [beamModule]
  contextAt : plan.ctx.mods.val = [context]
  moduleName : context.mod_atom.val = 31
  labelMap : context.label_func = labels
  atomNames : plan.ctx.atoms.names.val = echoAtoms
  noLiterals : plan.literals.val = []

private noncomputable def prepared32 (bits : System.Platform.numBits = 32) : Prepared :=
  ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, by with_unfolding_all rfl, rfl, rfl⟩

private noncomputable def prepared64 (bits : System.Platform.numBits = 64) : Prepared :=
  ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, by with_unfolding_all rfl, rfl, rfl⟩

def Compiles : Prop :=
  ∃ prep : Prepared,
    lift_planned prep.plan 0#usize = ok (.Ok (fn, vec [])) ∧
    lift_finish prep.plan (vec [fn]) (vec [vec []]) = ok (.Ok (core prep.plan.ctx.atoms.names))

private theorem compiles32 (bits : System.Platform.numBits = 32) : Compiles := by
  let prep := prepared32 bits
  refine ⟨prep, ?_, ?_⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem compiles64 (bits : System.Platform.numBits = 64) : Compiles := by
  let prep := prepared64 bits
  refine ⟨prep, ?_, ?_⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem compiles : Compiles :=
  System.Platform.numBits_eq.elim compiles32 compiles64

/-- The comparison pass examines the actual tail-recursive function.
There are no comparisons to rewrite. -/
theorem canon (atoms : alloc.vec.Vec String) :
    opt.fold.canon_cmps (core atoms) 0#usize seedFacts = ok (0#u32, core atoms, seedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end TailLoop

namespace TailCursor

inductive CallFixture where
  | transfer
  | loop

def CallFixture.beam : CallFixture → beam.BeamModule
  | .transfer => TailCall.beamModule
  | .loop => TailLoop.beamModule

def CallFixture.id : CallFixture → U32
  | .transfer => 1#u32
  | .loop => 0#u32

def CallFixture.fn : CallFixture → ssa.SsaFunction
  | .transfer => TailCall.caller
  | .loop => TailLoop.fn

def CallFixture.core : CallFixture → alloc.vec.Vec String → ssa.SsaProgram
  | .transfer => TailCall.core
  | .loop => TailLoop.core

def CallFixture.labelMap : CallFixture → alloc.vec.Vec U32
  | .transfer => vec [ssa.program.NONE, ssa.program.NONE, 0#u32, ssa.program.NONE, 1#u32]
  | .loop => TailLoop.labels

def bodyRow (f : CallFixture) : ssa.SsaBlock :=
  { echoRawBefore with term := .TailCallDirect f.id (vec [1#u32]) }

def rawRows (f : CallFixture) : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead, bodyRow f]

private def input (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, f.beam,
    { mc with label_func := f.labelMap }, alloc.vec.Vec.deref (vec [])⟩

private def blockLabels : CallFixture → alloc.vec.Vec U32
  | .transfer => vec [ssa.program.NONE, 0#u32, 1#u32, ssa.program.NONE, ssa.program.NONE]
  | .loop => echoLabels

private def split (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoSplit l with label_block := blockLabels f }

private def layout (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoLayoutState l with label_block := blockLabels f }

private def effects (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoEffects l with label_block := blockLabels f }

private def handlers (f : CallFixture) (l : LiftInput) : FnLift :=
  { echoHandlers l with label_block := blockLabels f }

private def analyzed (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { echoAnalyzed (input f plan mc) with label_block := blockLabels f }

private def scheduled (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { echoScheduled (input f plan mc) with label_block := blockLabels f }

private def afterInfo (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { echoAfterInfo (input f plan mc) with label_block := blockLabels f }

def cursor (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { afterInfo f plan mc with regs := vec [some 1#u32, none, none], cur := some 2#u32 }

private def emitted (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) : FnLift :=
  { cursor f plan mc with blocks := rawRows f, cur := none }

private theorem analysis (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (input f plan mc) echoInfo (analyzed f plan mc) := by
  let initial := vec (List.replicate f.beam.label_count.val ssa.program.NONE)
  let l := input f plan mc
  refine ⟨initial, split f l, layout f l, effects f l, effects f l, handlers f l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

private theorem firstBlock (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (scheduled f plan mc) (input f plan mc) 0#usize =
      ok (.Ok (), afterInfo f plan mc) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem lastBlock (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_block (afterInfo f plan mc) (input f plan mc) 1#usize =
      ok (.Ok (), emitted f plan mc) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem fullEmission (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_all (analyzed f plan mc) (input f plan mc) = ok (.Ok (), emitted f plan mc) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem started (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftLiteral.BlockStarts (afterInfo f plan mc) 1#usize (cursor f plan mc, 3#usize) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨vec [none, none, none], ?_, ?_⟩
  all_goals
    cases f <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

private theorem tailSteps (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.EmissionSteps (input f plan mc) 1#usize
      (cursor f plan mc, 3#usize) (emitted f plan mc, 4#usize) := by
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    cases f <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem tailDone (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftCfgSim.blockBody (input f plan mc) 1#usize (emitted f plan mc, 4#usize) =
      ok (.done (.Ok (), emitted f plan mc)) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem body_successors (f : CallFixture) :
    ssa.verify.block_succs (bodyRow f) (alloc.vec.Vec.new U32) = ok (vec []) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem compact (f : CallFixture) :
    ssa.verify.compact_and_mark_loops_core (rawRows f) = ok (.Ok f.fn.blocks) := by
  cases f <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

/-- Both the cross-function call and the self call use the actual emitted
terminator, including the production label lookup and compacted row. -/
theorem emitted_call (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (labels : mc.label_func = f.labelMap) :
    ∃ linked : LiftMixed.LinkedLift (f.core plan.ctx.atoms.names) f.fn,
      linked.input.m = f.beam ∧ linked.input.mc = mc ∧ linked.emitted.blocks = rawRows f ∧
      linked.emitsIn 1#usize 3#usize (cursor f plan mc) := by
  let l := input f plan mc
  have first := firstBlock f plan mc
  have last := lastBlock f plan mc
  have member : f.fn ∈ (f.core plan.ctx.atoms.names).functions.val := by
    cases f <;> exact List.mem_cons_self ..
  have schedule : LiftCfgSim.FunctionEmissionSteps l (scheduled f plan mc, 0#usize)
      (afterInfo f plan mc, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ first rfl
  let linked : LiftMixed.LinkedLift (f.core plan.ctx.atoms.names) f.fn :=
    ⟨l, analyzed f plan mc, emitted f plan mc, member, ⟨echoInfo, analysis f plan mc⟩,
      fullEmission f plan mc, compact f, scheduled f plan mc, rfl, 2#usize,
      .emit schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ last rfl⟩
  have same : l.mc = mc := by
    change { mc with label_func := f.labelMap } = mc
    rw [← labels]
  exact ⟨linked, rfl, same, rfl, 2#usize, afterInfo f plan mc, emitted f plan mc,
    (cursor f plan mc, 3#usize), (emitted f plan mc, 4#usize), schedule, last, rfl, .refl,
    started f plan mc, .refl, tailSteps f plan mc, tailDone f plan mc⟩

theorem transfer_labels (prep : TailCall.Prepared) :
    prep.context.label_func = CallFixture.transfer.labelMap := by
  have fromPrepared (checked : TailCall.Prepared)
      (known : checked.context.label_func = CallFixture.transfer.labelMap) :
      prep.context.label_func = CallFixture.transfer.labelMap := by
    have same := core.result.Result.Ok.inj (Result.ok_injective (prep.ready.symm.trans checked.ready))
    have rows := congrArg (fun p : LiftPlan => p.ctx.mods.val) same
    have ctx := (List.cons.inj (prep.contextAt.symm.trans (rows.trans checked.contextAt))).1
    exact (congrArg ssa.program.ModCtx.label_func ctx).trans known
  rcases System.Platform.numBits_eq with bits | bits
  · exact fromPrepared (TailCall.prepared32 bits) (by with_unfolding_all rfl)
  · exact fromPrepared (TailCall.prepared64 bits) (by with_unfolding_all rfl)

end TailCursor

namespace NonTailCall

private def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩
private def funcInfo (fn : U32) : beam.BeamInstr :=
  ⟨2#u16, vec [.Atom 0#u32, .Atom fn, .Unsigned 1#u64]⟩
def allocate : beam.BeamInstr := ⟨12#u16, vec [.Unsigned 1#u64, .Unsigned 1#u64]⟩
def save : beam.BeamInstr := ⟨64#u16, vec [.XReg 0#u32, .YReg 0#u32]⟩
def changeArg : beam.BeamInstr := ⟨64#u16, vec [.LiteralInt 27#i64, .XReg 0#u32]⟩
def call : beam.BeamInstr := ⟨4#u16, vec [.Unsigned 1#u64, .Label 4#u32]⟩
def restore : beam.BeamInstr := ⟨64#u16, vec [.YReg 0#u32, .XReg 0#u32]⟩
def deallocate : beam.BeamInstr := ⟨18#u16, vec [.Unsigned 1#u64]⟩
private def ret : beam.BeamInstr := ⟨19#u16, vec []⟩
def beamModule : beam.BeamModule :=
  { fixture with
    atoms := vec ["m", "f", "g", "load_nif"]
    code := vec [label 1#u64, funcInfo 1#u32, label 2#u64, allocate, save, changeArg, call,
      restore, deallocate, ret, label 3#u64, funcInfo 2#u32, label 4#u64, ret, ⟨3#u16, vec []⟩]
    max_opcode := 64#u32
    label_count := 5#u32
    function_count := 2#u32 }
def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩
def callInstr : ssa.SsaInstr := .CallDirect (vec [4#u32]) 1#u32 (vec [3#u32]) none
def row : ssa.SsaBlock := ⟨1#u32, vec [1#u32], vec [.ConstSmall 3#u32 27#i64, callInstr],
  .Return (vec [1#u32])⟩
def caller : ssa.SsaFunction :=
  { echoFn with
    blocks := vec [echoFn.blocks.val[0], row],
    val_types := vec [.Term, .Term, .Term, .Term, .Term] }

def callee : ssa.SsaFunction := TailCall.callee

def functions : alloc.vec.Vec ssa.SsaFunction := vec [caller, callee]

def pools : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode) := TailCall.pools

def core (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions }

def labelFunctions : alloc.vec.Vec U32 := TailCursor.CallFixture.transfer.labelMap

structure Prepared where
  plan : LiftPlan
  context : ssa.program.ModCtx
  ready : lift_prepare beamProgram = ok (.Ok plan)
  moduleAt : plan.prog.modules.val = [beamModule]
  contextAt : plan.ctx.mods.val = [context]
  moduleName : context.mod_atom.val = 31
  labelFuncs : context.label_func = labelFunctions
  atomNames : plan.ctx.atoms.names.val = TailCall.atoms
  noLiterals : plan.literals.val = []

private noncomputable def prepared32 (bits : System.Platform.numBits = 32) : Prepared := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, by with_unfolding_all rfl, rfl, rfl⟩

private noncomputable def prepared64 (bits : System.Platform.numBits = 64) : Prepared := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, by with_unfolding_all rfl, rfl, rfl⟩

def Compiles : Prop :=
  ∃ prep : Prepared,
    lift_planned prep.plan 0#usize = ok (.Ok (caller, vec [])) ∧
    lift_planned prep.plan 1#usize = ok (.Ok (callee, vec [])) ∧
    lift_finish prep.plan functions pools = ok (.Ok (core prep.plan.ctx.atoms.names))

private theorem compiles32 (bits : System.Platform.numBits = 32) : Compiles := by
  let prep := prepared32 bits
  refine ⟨prep, ?_, ?_, ?_⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem compiles64 (bits : System.Platform.numBits = 64) : Compiles := by
  let prep := prepared64 bits
  refine ⟨prep, ?_, ?_, ?_⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem compiles : Compiles :=
  System.Platform.numBits_eq.elim compiles32 compiles64

/-- Run the extracted comparison stage on the emitted caller.
This program has no comparisons to rewrite. -/
theorem canon (atoms : alloc.vec.Vec String) :
    ∃ facts finalFacts,
      opt.facts.Facts.all_any (core atoms) = ok facts ∧
      opt.fold.canon_cmps (core atoms) 0#usize facts = ok (0#u32, core atoms, finalFacts) := by
  let facts : opt.facts.Facts :=
    ⟨vec [vec [.Any, .Any, .Any, .Any, .Any], vec [.Any, .Any, .Any]],
     vec [vec [.Any], vec [.Any]], vec [⟨vec [3#u64]⟩, ⟨vec [3#u64]⟩], ⟨vec [0#u64]⟩⟩
  refine ⟨facts, facts, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

def input (prep : Prepared) : LiftInput :=
  ⟨alloc.vec.Vec.deref prep.plan.ctx.atoms.names, prep.plan.ctx.extra, beamModule,
    { prep.context with label_func := labelFunctions }, alloc.vec.Vec.deref (vec [])⟩

private theorem checkedInput (prep : Prepared) :
    input prep = ⟨alloc.vec.Vec.deref prep.plan.ctx.atoms.names, prep.plan.ctx.extra, beamModule,
      prep.context, alloc.vec.Vec.deref prep.plan.literals⟩ := by
  have context : { prep.context with label_func := labelFunctions } = prep.context := by
    rw [← prep.labelFuncs]
  have literals : prep.plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr prep.noLiterals
  unfold input
  rw [context, literals]

private def functionInfo (isCaller : Bool) : ssa.program.FuncInfo :=
  if isCaller then ⟨0#u32, 0#usize, 1#usize, 10#usize, 32#u32, 1#u32⟩
  else ⟨0#u32, 10#usize, 11#usize, 14#usize, 33#u32, 1#u32⟩

private def localLabels (isCaller : Bool) : alloc.vec.Vec U32 :=
  let none := ssa.program.NONE
  if isCaller then vec [none, 0#u32, 1#u32, none, none]
  else vec [none, none, none, 0#u32, 1#u32]

private def split (isCaller : Bool) (l : LiftInput) : FnLift :=
  { LiftFunction.initialState l (functionInfo isCaller) (localLabels isCaller) with
    lit_base := 0#u32
    bstart := if isCaller then vec [0#usize, 2#usize] else vec [10#usize, 12#usize]
    bend := if isCaller then vec [2#usize, 10#usize] else vec [12#usize, 14#usize] }

private def layout (isCaller : Bool) (l : LiftInput) : FnLift :=
  { split isCaller l with lay := ⟨3#u32, if isCaller then 1#u32 else 0#u32, 0#u32⟩ }

private def effects (isCaller : Bool) (l : LiftInput) : FnLift :=
  let returned := { echoEffect with uses := vec [0#u32], terminator := true }
  let head := [echoEffect, { echoEffect with terminator := true }, echoEffect]
  let reset := { echoEffect with kill_y := true }
  let body := [reset, { echoEffect with uses := vec [0#u32], defs := vec [3#u32] },
    { echoEffect with defs := vec [0#u32] },
    { echoEffect with uses := vec [0#u32], defs := vec [0#u32], kill_x := true, raises := true },
    { echoEffect with uses := vec [3#u32], defs := vec [0#u32] }, reset]
  { layout isCaller l with effs := vec (head ++ (if isCaller then body else []) ++ [returned]) (by
      cases isCaller <;> scalar_tac) }

private def handlers (isCaller : Bool) (l : LiftInput) : FnLift :=
  { effects isCaller l with entry_state := vec [some (vec []), some (vec [])] }

private def analyzed (isCaller : Bool) (l : LiftInput) : FnLift :=
  { handlers isCaller l with live := vec [0#u64, 1#u64] }

private def fn (isCaller : Bool) : ssa.SsaFunction := if isCaller then caller else callee

def original (isCaller : Bool) : ssa.SsaBlock :=
  if isCaller then { row with id := 2#u32 } else echoRawReturn

def rawRows (isCaller : Bool) : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead, original isCaller]

private def initialRegisters (isCaller : Bool) (val : Option U32) :
    alloc.vec.Vec (Option ssa.ValId) :=
  if isCaller then vec [val, none, none, none] else vec [val, none, none]

private def scheduled (isCaller : Bool) (l : LiftInput) : FnLift :=
  { analyzed isCaller l with
    blocks := vec [echoRawEntry, ⟨1#u32, vec [], vec [], .Unreachable⟩, echoRawBefore]
    val_types := vec [.Term, .Term]
    ssa_of := vec [1#u32, 2#u32]
    param_regs := vec [vec [], vec [0#u32]]
    regs := initialRegisters isCaller (some 0#u32) }

private def afterInfo (isCaller : Bool) (l : LiftInput) : FnLift :=
  { scheduled isCaller l with
    blocks := vec [echoRawEntry, echoRawDead, echoRawBefore]
    val_types := vec [.Term, .Term, .Term]
    regs := initialRegisters isCaller none }

private def beforeBody (isCaller : Bool) (l : LiftInput) : FnLift :=
  { afterInfo isCaller l with regs := initialRegisters isCaller (some 1#u32), cur := some 2#u32 }

inductive CallerSite where
  | allocate | save | argument | call | restore | deallocate | returning

def CallerSite.index : CallerSite → Usize
  | .allocate => 3#usize
  | .save => 4#usize
  | .argument => 5#usize
  | .call => 6#usize
  | .restore => 7#usize
  | .deallocate => 8#usize
  | .returning => 9#usize

def CallerSite.prefixRow : CallerSite → ssa.SsaBlock
  | .allocate | .save | .argument => echoRawBefore
  | .call => { echoRawBefore with instrs := vec [.ConstSmall 3#u32 27#i64] }
  | .restore | .deallocate | .returning => { echoRawBefore with instrs := row.instrs }

def CallerSite.cursor (site : CallerSite) (l : LiftInput) : FnLift :=
  let before := beforeBody true l
  match site with
  | .allocate | .save => before
  | .argument => { before with regs := vec [some 1#u32, none, none, some 1#u32] }
  | .call =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := vec [.Term, .Term, .Term, .Term]
      regs := vec [some 3#u32, none, none, some 1#u32] }
  | .restore =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := caller.val_types
      regs := vec [some 4#u32, none, none, some 1#u32] }
  | .deallocate =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := caller.val_types
      regs := vec [some 1#u32, none, none, some 1#u32] }
  | .returning =>
    { before with
      blocks := vec [echoRawEntry, echoRawDead, site.prefixRow]
      val_types := caller.val_types }

def calleeCursor (l : LiftInput) : FnLift := beforeBody false l

private def emitted (isCaller : Bool) (l : LiftInput) : FnLift :=
  { (if isCaller then CallerSite.returning.cursor l else calleeCursor l) with
    blocks := rawRows isCaller
    cur := none }

private theorem analysis (isCaller : Bool) (prep : Prepared) :
    LiftFunction.Prepared (input prep) (functionInfo isCaller) (analyzed isCaller (input prep)) := by
  let l := input prep
  refine ⟨vec (List.replicate 5 ssa.program.NONE), split isCaller l, layout isCaller l,
    effects isCaller l, effects isCaller l, handlers isCaller l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

private theorem firstBlock (isCaller : Bool) (prep : Prepared) :
    FnLift.lift_block (scheduled isCaller (input prep)) (input prep) 0#usize =
      ok (.Ok (), afterInfo isCaller (input prep)) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem lastBlock (isCaller : Bool) (prep : Prepared) :
    FnLift.lift_block (afterInfo isCaller (input prep)) (input prep) 1#usize =
      ok (.Ok (), emitted isCaller (input prep)) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem emitAll (isCaller : Bool) (prep : Prepared) :
    FnLift.lift_all (analyzed isCaller (input prep)) (input prep) = ok (.Ok (), emitted isCaller (input prep)) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

private theorem compact (isCaller : Bool) :
    ssa.verify.compact_and_mark_loops_core (rawRows isCaller) = ok (.Ok (fn isCaller).blocks) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem body_successors (isCaller : Bool) :
    ssa.verify.block_succs (original isCaller) (alloc.vec.Vec.new U32) = ok (vec []) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private def firstIndex (isCaller : Bool) : Usize :=
  if isCaller then 3#usize else 13#usize

private def stopIndex (isCaller : Bool) : Usize :=
  if isCaller then 10#usize else 14#usize

private theorem started (isCaller : Bool) (prep : Prepared) :
    LiftLiteral.BlockStarts (afterInfo isCaller (input prep)) 1#usize
      (beforeBody isCaller (input prep), firstIndex isCaller) := by
  unfold LiftLiteral.BlockStarts
  refine ⟨initialRegisters isCaller none, ?_, ?_⟩
  all_goals cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem done (isCaller : Bool) (prep : Prepared) :
    LiftCfgSim.blockBody (input prep) 1#usize (emitted isCaller (input prep), stopIndex isCaller) =
      ok (.done (.Ok (), emitted isCaller (input prep))) := by
  cases isCaller <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private def CallerSite.next : CallerSite → Option CallerSite
  | .allocate => some .save
  | .save => some .argument
  | .argument => some .call
  | .call => some .restore
  | .restore => some .deallocate
  | .deallocate => some .returning
  | .returning => none

private theorem dispatch (prep : Prepared) (site : CallerSite) :
    let after := (site.next.map (fun next => next.cursor (input prep))).getD (emitted true (input prep))
    FnLift.lift_instr (site.cursor (input prep)) (input prep) site.index 1#usize = ok (.Ok 0#usize, after) := by
  cases site <;> rcases System.Platform.numBits_eq with bits | bits
  all_goals
    dsimp only
    conv_lhs => cbv
    finish_lift_reduction

private theorem callerCursorSteps (prep : Prepared) (site : CallerSite) :
    let l := input prep
    let after := (site.next.map (fun next => (next.cursor l, next.index))).getD (emitted true l, 10#usize)
    LiftCfgSim.EmissionSteps l 1#usize (site.cursor l, site.index) after := by
  have lifted := dispatch prep site
  cases site
  all_goals
    refine .next (skip := 0#usize) .refl ?_ lifted rfl
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem calleeSteps (prep : Prepared) :
    LiftCfgSim.EmissionSteps (input prep) 1#usize (calleeCursor (input prep), 13#usize)
      (emitted false (input prep), 14#usize) := by
  refine .next (skip := 0#usize) .refl ?_ ?_ rfl
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      finish_lift_reduction

private theorem callerSuffix (prep : Prepared) (site : CallerSite) :
    LiftCfgSim.EmissionSteps (input prep) 1#usize (site.cursor (input prep), site.index)
      (emitted true (input prep), 10#usize) := by
  have returning := callerCursorSteps prep .returning
  have deallocated := Branch.append_emission (callerCursorSteps prep .deallocate) returning
  have restored := Branch.append_emission (callerCursorSteps prep .restore) deallocated
  have called := Branch.append_emission (callerCursorSteps prep .call) restored
  have argument := Branch.append_emission (callerCursorSteps prep .argument) called
  have saved := Branch.append_emission (callerCursorSteps prep .save) argument
  cases site
  · exact Branch.append_emission (callerCursorSteps prep .allocate) saved
  · exact saved
  · exact argument
  · exact called
  · exact restored
  · exact deallocated
  · exact returning

private theorem callerPrefix (prep : Prepared) (site : CallerSite) :
    LiftCfgSim.EmissionSteps (input prep) 1#usize (beforeBody true (input prep), 3#usize)
      (site.cursor (input prep), site.index) := by
  have first := callerCursorSteps prep .allocate
  have saved := Branch.append_emission first (callerCursorSteps prep .save)
  have argument := Branch.append_emission saved (callerCursorSteps prep .argument)
  have called := Branch.append_emission argument (callerCursorSteps prep .call)
  have restored := Branch.append_emission called (callerCursorSteps prep .restore)
  have deallocated := Branch.append_emission restored (callerCursorSteps prep .deallocate)
  cases site
  · exact .refl
  · exact first
  · exact saved
  · exact argument
  · exact called
  · exact restored
  · exact deallocated

private theorem infoSchedule (isCaller : Bool) (prep : Prepared) :
    LiftCfgSim.FunctionEmissionSteps (input prep) (scheduled isCaller (input prep), 0#usize)
      (afterInfo isCaller (input prep), 1#usize) := by
  exact .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ (firstBlock isCaller prep) rfl

private def linked (isCaller : Bool) (prep : Prepared) :
    LiftMixed.LinkedLift (core prep.plan.ctx.atoms.names) (fn isCaller) :=
  ⟨input prep, analyzed isCaller (input prep), emitted isCaller (input prep),
    by cases isCaller <;> simp [fn, core, functions, vec],
    ⟨functionInfo isCaller, analysis isCaller prep⟩, emitAll isCaller prep, compact isCaller,
    scheduled isCaller (input prep), rfl, 2#usize,
    .emit (infoSchedule isCaller prep) ⟨2#u32, rfl, by with_unfolding_all decide⟩ (lastBlock isCaller prep) rfl⟩

theorem caller_sites (prep : Prepared) :
    ∃ lifted : LiftMixed.LinkedLift (core prep.plan.ctx.atoms.names) caller,
      lifted.input = ⟨alloc.vec.Vec.deref prep.plan.ctx.atoms.names, prep.plan.ctx.extra, beamModule,
        prep.context, alloc.vec.Vec.deref prep.plan.literals⟩ ∧ lifted.emitted.blocks = rawRows true ∧
      ∀ site : CallerSite, lifted.emitsIn 1#usize site.index (site.cursor (input prep)) := by
  refine ⟨linked true prep, checkedInput prep, rfl, fun site => ?_⟩
  exact ⟨2#usize, afterInfo true (input prep), emitted true (input prep),
    (beforeBody true (input prep), 3#usize), (emitted true (input prep), 10#usize),
    infoSchedule true prep, lastBlock true prep, rfl, .refl, started true prep,
    callerPrefix prep site, callerSuffix prep site, done true prep⟩

theorem callee_site (prep : Prepared) :
    ∃ lifted : LiftMixed.LinkedLift (core prep.plan.ctx.atoms.names) callee,
      lifted.input = ⟨alloc.vec.Vec.deref prep.plan.ctx.atoms.names, prep.plan.ctx.extra, beamModule,
        prep.context, alloc.vec.Vec.deref prep.plan.literals⟩ ∧ lifted.emitted.blocks = rawRows false ∧
      lifted.emitsIn 1#usize 13#usize (calleeCursor (input prep)) := by
  refine ⟨linked false prep, checkedInput prep, rfl, ?_⟩
  exact ⟨2#usize, afterInfo false (input prep), emitted false (input prep),
    (calleeCursor (input prep), 13#usize), (emitted false (input prep), 14#usize),
    infoSchedule false prep, lastBlock false prep, rfl, .refl, started false prep, .refl,
    calleeSteps prep, done false prep⟩

end NonTailCall

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
