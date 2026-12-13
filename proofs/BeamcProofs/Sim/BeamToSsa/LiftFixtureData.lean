import BeamcCore.Lift.Funs
import BeamcCore.Opt.Stages
import BeamcProofs.Opt.FullPassSound.Fold.Cloning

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

namespace Evaluation

-- Keep opaque extracted loops and monadic binds available for their proved
-- equations while evaluating the closed fixture.
attribute [scoped cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [scoped cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail
attribute [scoped cbv_eval] Slice.from_val

open Lean Meta in
scoped cbv_simproc ↓ resolvePlatformWidth (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
scoped cbv_simproc ↓ resolvePlatformWidthProjection ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [scoped cbv_opaque] System.Platform.numBits U32.max Usize.max

-- The fixtures keep the lifter's atom table abstract (`table` with `table.names = atoms`); the
-- program's export filter (`visible_exports`) reads the names, so they come from that hypothesis.
open Lean Meta in
scoped cbv_simproc ↓ resolveAtomNames (ssa.atoms.AtomTable.names _) := fun e => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isAppOf ``BeamcCore.Lift.ssa.atoms.AtomTable.names then
      if ← withReducible (isDefEq lhs e) then
        return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

@[scoped cbv_eval] private theorem pureResultEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[scoped cbv_eval] private theorem usizeMaxEq : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[scoped cbv_eval] private theorem u32MaxEq : U32.max = 4294967295 := by scalar_tac
@[scoped cbv_eval] private theorem unsignedMaxEq (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[scoped cbv_eval] private theorem unsignedSizeEq (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[scoped cbv_eval] private theorem signedMaxEq (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[scoped cbv_eval] private theorem signedMinEq (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]


attribute [scoped cbv_opaque] alloc.vec.CloneVec.clone
open Lean Meta in
scoped cbv_simproc ↓ cloneFixtureVec (alloc.vec.CloneVec.clone _ _) := fun e => withTransparency .all do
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

@[scoped cbv_eval] private theorem cloneVecValTypes (types : alloc.vec.Vec ssa.ValType) :
    alloc.vec.CloneVec.clone ({ clone := ssa.ValType.Insts.CoreCloneClone.clone } :
        core.clone.Clone ssa.ValType) types = ok types :=
  BeamcProofs.Opt.FullPassSound.Fold.clone_vector _ cloneValType types

attribute [scoped cbv_opaque] Slice.clone List.mapM_with_length

@[scoped cbv_eval] private theorem cloneSliceValTypes (types : Slice ssa.ValType) :
    Slice.clone ssa.ValType.Insts.CoreCloneClone.clone types = ok types := by
  obtain ⟨s, ran, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := types) (clone := ssa.ValType.Insts.CoreCloneClone.clone)
      (fun ty _ => cloneValType ty))
  exact same ▸ ran

@[scoped cbv_eval] private theorem cloneListValTypes (types : List ssa.ValType) :
    List.mapM_with_length ssa.ValType.Insts.CoreCloneClone.clone types =
      ok ⟨types, rfl⟩ := by
  obtain ⟨s, ran, same, _⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (List.clone_spec (l := types) (clone := ssa.ValType.Insts.CoreCloneClone.clone)
      (fun ty _ => cloneValType ty))
  have h : s = ⟨types, rfl⟩ := Subtype.ext same
  exact h ▸ ran

attribute [scoped cbv_eval] UScalar.cast_val_eq

private theorem copyList {α : Type} (clone : α → Result α)
    (identity : ∀ x, clone x = ok x) (items : List α) :
    List.mapM_with_length clone items = ok ⟨items, rfl⟩ := by
  obtain ⟨out, copied, same, _⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (List.clone_spec (l := items) (clone := clone) (fun x _ => identity x))
  have original : out = ⟨items, rfl⟩ := Subtype.ext same
  exact original ▸ copied

open Lean Meta in
scoped cbv_simproc ↓ copyFixtureList (List.mapM_with_length _ _) := fun e => withTransparency .all do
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

theorem replicateValTypes (n : Usize) :
    alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term n =
      ok (alloc.vec.Vec.from (List.replicate n.val .Term) (by simp; scalar_tac)) := by
  obtain ⟨v, made, values, _⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.from_elem_global_spec ssa.ValType.Insts.CoreCloneClone .Term n rfl)
  have same : v = alloc.vec.Vec.from (List.replicate n.val .Term) (by simp; scalar_tac) :=
    (alloc.vec.Vec.eq_iff _ _).mpr (by simpa using values)
  exact same ▸ made

open Lean Meta in
scoped cbv_simproc ↓ fixtureParamTypes (alloc.vec.from_elem_global _ ssa.ValType.Term _) := fun e => do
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
scoped cbv_simproc ↓ reduceFixtureEffect (ssa.lift.FnLift.effect_of _ _ _) := fun e => do
  let (body, proof) ← reduceKnown false 12 e
  if body == e then return .rfl
  return .step body proof

open Lean Meta in
scoped cbv_simproc ↓ reduceFixtureDispatch (ssa.lift.FnLift.lift_instr _ _ _ _) := fun e => do
  let (body, proof) ← reduceKnown false 16 e
  if body == e then return .rfl
  return .step body proof

@[scoped cbv_eval] private theorem usizeSliceIndex (s : Slice α) (i : Usize) :
    core.slice.index.Usize.index i s = s.index_usize i := rfl

@[scoped cbv_eval] private theorem usizeSliceIndexMut (s : Slice α) (i : Usize) :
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

end Evaluation

open scoped Evaluation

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

namespace TailCall


def label (n : U64) : beam.BeamInstr := ⟨1#u16, vec [.Unsigned n]⟩

def funcInfo (fn : U32) : beam.BeamInstr :=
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

end TailCall

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
