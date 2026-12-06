import BeamcCore.Lift.Funs
import BeamcProofs.Opt.FullPassSound.Fold.Cloning
import Aeneas
import BeamcProofs.Sim.BeamToSsa.LiftOptimized
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcCore.Opt.Stages

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho

open Spec FullMachine LiftGuard
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound
open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

private def vec (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs fits

private def fixture : beamc_core.beam.BeamModule where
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

private def input : BeamcCore.Lift.beam.BeamProgram := ⟨vec [fixture]⟩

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
private def echoFn : ssa.SsaFunction :=
  ⟨0#u32, 31#u32, 32#u32, 1#u16, .Boxed, vec [.Term], vec [.Term],
    vec [⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump 1#u32 (vec [0#u32])⟩,
      ⟨1#u32, vec [1#u32], vec [], .Return (vec [1#u32])⟩], vec [.Term, .Term, .Term]⟩

private def echoCore (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  ⟨atoms, vec [echoFn], vec [(31#u32, 32#u32, 1#u32, 0#u32)], vec [], vec [], vec []⟩


private def debitBytes : List U8 := [73#u8, 131#u8, 238#u8, 1#u8]
private def conditionalBytes : List U8 := [15#u8, 142#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def jumpBytes : List U8 := [233#u8, 0#u8, 0#u8, 0#u8, 0#u8]
private def returnBytes : List U8 := [195#u8]
private def echoBytes := debitBytes ++ conditionalBytes ++ jumpBytes ++ returnBytes

private def echoCPU : X86St :=
  ⟨0, fun i => if i = 0 then (encodeSmall 27).toBitVec else if i = 14 then 10 else 0, ⟨none, none, false, none, none⟩,
    fun addr => if addr = 0 then 16 else 0⟩

private def echoStart : EventState X86St Unit := ⟨echoCPU, ()⟩
private def echoMiddle : EventState X86St Unit := ⟨(echoCPU.alu .Sub 14 1).adv 10, ()⟩
private def echoReady : EventState X86St Unit := ⟨echoMiddle.cpu.adv 5, ()⟩
private def echoFinal : EventState X86St Unit := ⟨echoReady.cpu.ret, ()⟩

private def echoCosts (pc : Nat) : Option Nat := if pc = 0 then some 1 else none

private def echoAbi : EventABI X86St Unit where
  definingModule := fun _ => 31
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  exitAt := fun _ _ => False
  returnAt := fun cpu value => cpu.pc = 16 ∧ cpu.r 0 = (encodeSmall 27).toBitVec ∧ value = .int 27
  otherEvent := fun _ _ _ _ _ => False

private abbrev EchoEdge (runtime : Runtime Unit) :=
  EventEdge (x86LTS echoBytes) echoAbi runtime (x86RedsBackend echoBytes) echoCosts

private theorem echoDebit (runtime : Runtime Unit) : EchoEdge runtime echoStart [] echoMiddle := by
  change EchoEdge runtime echoStart (yieldTrace false) echoMiddle
  apply EventEdge.reduction (cost := 1) rfl
  change X86Reduction echoBytes echoCPU 1 false echoMiddle.cpu
  refine ⟨debitBytes, conditionalBytes, 0x83, [1], 0, 0, 0, 0, by decide, rfl,
    ⟨[], conditionalBytes ++ jumpBytes ++ returnBytes, rfl, rfl⟩, ?_,
    ⟨debitBytes, jumpBytes ++ returnBytes, rfl, rfl⟩, ?_, ?_, ?_⟩
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · with_unfolding_all rfl
  · exact .jccNot (n := 6) (cc := 14#8) (by decide) (by with_unfolding_all rfl)

private theorem echoBranch (runtime : Runtime Unit) : EchoEdge runtime echoMiddle [] echoReady := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, jumpBytes, ⟨0, false, [0xE9], 0, none, [0, 0, 0, 0]⟩,
    ⟨debitBytes ++ conditionalBytes, returnBytes, rfl, rfl⟩, ?_, ?_⟩
  · with_unfolding_all rfl
  · exact .jmp (t := 15) (by rfl)

private theorem echoReturn (runtime : Runtime Unit) : EchoEdge runtime echoReady [] echoFinal := by
  apply EventEdge.instruction rfl
  refine ⟨rfl, returnBytes, ⟨0, false, [0xC3], 0, none, []⟩,
    ⟨debitBytes ++ conditionalBytes ++ jumpBytes, [], rfl, rfl⟩, ?_, .ret⟩
  with_unfolding_all rfl

private theorem echoTerminal : EventFinal echoAbi echoFinal [.evReturn (.int 27)] (.returned (.int 27)) :=
  .returned ⟨by with_unfolding_all rfl, rfl, rfl⟩

private def echoLayout : SsaToMach.FullTrace.Placement where
  place _ slot := .gpr slot
  slot _ location := match location with
    | .gpr slot => some slot
    | _ => none
  recover _ _ := rfl

private theorem nativePc {a b : EventState X86St Unit} (h : a = b) : a.cpu.pc = b.cpu.pc :=
  congrArg (fun s => s.cpu.pc) h

private def echoSelection {runtime : Runtime Unit} {prog : FullSsa.Program}
    {entry middle ready : State Unit}
    (debit : FullSsa.step runtime prog entry = .next [] middle)
    (branch : FullSsa.step runtime prog middle = .next [] ready)
    (returns : FullSsa.step runtime prog ready = .done [.evReturn (.int 27)] (.returned (.int 27))) :
    EndToEnd.TraceSelection (x86LTS echoBytes) echoAbi runtime (x86RedsBackend echoBytes)
      echoCosts (SsaToMach.FullTrace.step runtime prog echoLayout) where
  represents := fun s n =>
    (s = entry ∧ n = echoStart) ∨ (s = middle ∧ n = echoMiddle) ∨ (s = ready ∧ n = echoReady)
  group := fun before events after => events = [] ∧
    ((before = echoStart ∧ after = echoMiddle) ∨ (before = echoMiddle ∧ after = echoReady))
  stops := fun native events final => native = echoReady ∧ events = [.evReturn (.int 27)] ∧
    final = .returned (.int 27)
  groupPath := by
    rintro _ _ _ ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .step (echoDebit runtime) (.refl _)
    · exact .step (echoBranch runtime) (.refl _)
  stopPath := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨echoFinal, [], _, .step (echoReturn runtime) (.refl _), echoTerminal, rfl⟩
  step := by
    rintro s _ _ _ linked ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases linked with ⟨rfl, _⟩ | ⟨_, bad⟩ | ⟨_, bad⟩
      · exact ⟨middle, [], by rw [SsaToMach.FullTrace.step_correct]; exact debit,
          .inr (.inl ⟨rfl, rfl⟩), rfl⟩
      · nomatch nativePc bad
      · nomatch nativePc bad
    · rcases linked with ⟨_, bad⟩ | ⟨rfl, _⟩ | ⟨_, bad⟩
      · nomatch nativePc bad
      · exact ⟨ready, [], by rw [SsaToMach.FullTrace.step_correct]; exact branch,
          .inr (.inr ⟨rfl, rfl⟩), rfl⟩
      · nomatch nativePc bad
  finish := by
    rintro s _ _ _ linked ⟨rfl, rfl, rfl⟩
    rcases linked with ⟨_, bad⟩ | ⟨_, bad⟩ | ⟨rfl, _⟩
    · nomatch nativePc bad
    · nomatch nativePc bad
    · exact ⟨_, by rw [SsaToMach.FullTrace.step_correct]; exact returns, rfl⟩

private theorem echoSelectedTraces {runtime : Runtime Unit} {prog : FullSsa.Program}
    {entry middle ready : State Unit}
    (debit : FullSsa.step runtime prog entry = .next [] middle)
    (branch : FullSsa.step runtime prog middle = .next [] ready)
    (returns : FullSsa.step runtime prog ready = .done [.evReturn (.int 27)] (.returned (.int 27)))
    {native : EventState X86St Unit} {events : Trace}
    (run : EndToEnd.SelectedTrace (echoSelection debit branch returns).group
      (echoSelection debit branch returns).stops native events) :
    events = [] ∨ events = [.evReturn (.int 27)] := by
  induction run with
  | empty => exact .inl rfl
  | step group _ ih =>
    obtain ⟨rfl, _⟩ := group
    exact ih
  | final stop => exact .inr stop.2.1


private def external : Exports := fun _ _ _ => .undefined

private theorem projectEcho_exists (atoms : alloc.vec.Vec String) :
    (CoreToFullSsa.program (echoCore atoms) external).isSome = true := by
  with_unfolding_all rfl

private def echoProgram (atoms : alloc.vec.Vec String) : FullSsa.Program :=
  (CoreToFullSsa.program (echoCore atoms) external).get (projectEcho_exists atoms)

private theorem projectEcho (atoms : alloc.vec.Vec String) :
    CoreToFullSsa.program (echoCore atoms) external = some (echoProgram atoms) :=
  (Option.some_get _).symm

private def echoRuntime : Runtime Unit where
  atoms := ⟨25, 33⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

private def echoProcess : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩
private def echoSSAStart : State Unit := State.initial ⟨31, 0⟩ echoProcess [.int 27]

private theorem echoSteps (atoms : alloc.vec.Vec String) :
    ∃ middle ready, FullSsa.step echoRuntime (echoProgram atoms) echoSSAStart = .next [] middle ∧
      FullSsa.step echoRuntime (echoProgram atoms) middle = .next [] ready ∧
      FullSsa.step echoRuntime (echoProgram atoms) ready =
        .done [.evReturn (.int 27)] (.returned (.int 27)) := by
  refine ⟨_, _, by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

private def echoAtoms : List String :=
  ["false", "true", "ok", "error", "undefined", "badarg", "badarith", "badmatch",
    "function_clause", "case_clause", "if_clause", "undef", "badarity", "badfun",
    "badmap", "badkey", "badrecord", "system_limit", "normal", "kill", "killed", "exit",
    "throw", "nil", "dynamic_code_loading_disabled", "erlang", "!", "try_clause", "all",
    "error_handler", "undefined_function", "m", "f", "load_nif"]

private def echoLink : Frontend.Linkage := ⟨echoAtoms, fun _ _ _ => false⟩

private theorem echoRawSteps (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (module : plan.prog.modules.val = [fixture])
    (ctx : plan.ctx.mods.val = [mc]) (named : mc.mod_atom.val = 31) :
    ∃ raw ids, LiftSourceNames.projectModules echoLink plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧
      TracedStep.run (sourceStep echoRuntime raw) 2 (State.initial ⟨31, 2⟩ echoProcess [.int 27]) =
        ([.evReturn (.int 27)], some (.inl (.returned (.int 27)))) := by
  have map : LiftIndirect.closureNames fixture mc = [] := by with_unfolding_all rfl
  have row : LiftSourceNames.preparedModule echoLink plan (fun _ => []) 0 =
      (LiftGuard.projectSource echoLink fixture []).map fun source => (31, source, []) := by
    unfold LiftSourceNames.preparedModule
    rw [module, ctx]
    simp [named, map, show Frontend.atomId echoLink fixture 0 = some 31 from by with_unfolding_all rfl]
    cases projectSource echoLink fixture [] <;> rfl
  have rawModule : (LiftGuard.projectSource echoLink fixture []).isSome = true := by
    with_unfolding_all rfl
  have run : ∃ out, LiftSourceNames.projectModules echoLink plan (fun _ => []) = some out := by
    unfold LiftSourceNames.projectModules
    rw [module]
    obtain ⟨_, witness⟩ := Option.isSome_iff_exists.mp rawModule
    have okRow := row.trans (congrArg _ witness)
    simp [List.range_one, List.mapM, List.mapM.loop, okRow]
  obtain ⟨⟨raw, ids⟩, projected⟩ := run
  let source := (LiftGuard.projectSource echoLink fixture []).get rawModule
  have sourceProjected : LiftGuard.projectSource echoLink fixture [] = some source :=
    (Option.some_get _).symm
  obtain ⟨_, exports, _, fetched⟩ := LiftSourceNames.project_module_at projected
    (i := 0) (m := fixture) (mc := mc) (source := source)
    (by rw [module]; rfl) (by rw [ctx]; rfl)
    (by rw [named]; with_unfolding_all rfl) sourceProjected
    (by simp [map]) (by simp [map])
  rw [named] at exports fetched
  refine ⟨raw, ids, projected, ?_, ?_⟩
  · rw [exports]
    with_unfolding_all rfl
  · have label : raw.fetch ⟨31, 2⟩ = some (.reference (.jump 3)) :=
      (fetched 2).trans (by with_unfolding_all rfl)
    have ret : raw.fetch ⟨31, 3⟩ = some (.reference (.ret (.reg 0))) :=
      (fetched 3).trans (by with_unfolding_all rfl)
    let entry := State.initial ⟨31, 2⟩ echoProcess [.int 27]
    have step := source_fetch_reference echoRuntime raw entry label
    have returned := source_fetch_reference echoRuntime raw (entry.atPc 3) ret
    change sourceStep echoRuntime raw entry = .next [] (entry.atPc 3) at step
    change sourceStep echoRuntime raw (entry.atPc 3) =
      .done [.evReturn (.int 27)] (.returned (.int 27)) at returned
    change TracedStep.run (sourceStep echoRuntime raw) 2 entry = _
    simp only [TracedStep.run, step, returned, List.nil_append]

private def seedFacts : opt.facts.Facts :=
  ⟨vec [vec [.Any, .Any, .Any]], vec [vec [.Any]], vec [⟨vec [3#u64]⟩], ⟨vec [0#u64]⟩⟩

private theorem echo_opt (atoms : alloc.vec.Vec String) :
    opt.facts.Facts.all_any (echoCore atoms) = ok seedFacts ∧
      opt.fold.canon_cmps (echoCore atoms) 0#usize seedFacts = ok (0#u32, echoCore atoms, seedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    constructor <;> (conv_lhs => cbv) <;> with_unfolding_all rfl

private def echoCall : ExportedCall := ⟨31, 32, [.int 27]⟩

private theorem echoSequential {plan : LiftPlan}
    (prepared : lift_prepare input = ok (.Ok plan))
    (planned : lift_planned plan 0#usize = ok (.Ok (echoFn, vec [])))
    (finished : lift_finish plan (vec [echoFn]) (vec [vec []]) = ok (.Ok (echoCore plan.ctx.atoms.names))) :
    lift_program input = ok (.Ok (echoCore plan.ctx.atoms.names)) := by
  refine LiftParallel.sequential_at_prepared_base prepared finished ?_ ?_
  · intro i inside
    change i < 1 at inside
    obtain rfl : i = 0 := by omega
    simp [LiftAssembly.poolPrefix]
  · intro i f localLits atFunction atLits
    have inside := (List.getElem?_eq_some_iff.mp atFunction).1
    change i.val < 1 at inside
    have value : i.val = 0 := by omega
    have index : i = 0#usize := UScalar.eq_of_val_eq value
    subst i
    change some echoFn = some f at atFunction
    change some (vec []) = some localLits at atLits
    obtain rfl := Option.some.inj atFunction
    obtain rfl := Option.some.inj atLits
    exact planned

private def EchoCompilation : Prop :=
  ∃ (plan : LiftPlan) (mc : ssa.program.ModCtx),
    lift_prepare input = ok (.Ok plan) ∧
    lift_planned plan 0#usize = ok (.Ok (echoFn, vec [])) ∧
    lift_finish plan (vec [echoFn]) (vec [vec []]) = ok (.Ok (echoCore plan.ctx.atoms.names)) ∧
    plan.prog.modules.val = [fixture] ∧ plan.ctx.mods.val = [mc] ∧ mc.mod_atom.val = 31 ∧
    plan.ctx.atoms.names.val = echoAtoms

private structure PreparedEcho where
  plan : LiftPlan
  context : ssa.program.ModCtx
  prepared : lift_prepare input = ok (.Ok plan)
  moduleAt : plan.prog.modules.val = [fixture]
  contextAt : plan.ctx.mods.val = [context]
  named : context.mod_atom.val = 31
  atoms : plan.ctx.atoms.names.val = echoAtoms

private noncomputable def prepareEcho32 (bits : System.Platform.numBits = 32) : PreparedEcho := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl⟩

private noncomputable def prepareEcho64 (bits : System.Platform.numBits = 64) : PreparedEcho := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl⟩

private theorem echoCompiles32 (bits : System.Platform.numBits = 32) : EchoCompilation := by
  let prep := prepareEcho32 bits
  refine ⟨prep.plan, prep.context, prep.prepared, ?_, ?_, prep.moduleAt, prep.contextAt,
    prep.named, prep.atoms⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

private theorem echoCompiles64 (bits : System.Platform.numBits = 64) : EchoCompilation := by
  let prep := prepareEcho64 bits
  refine ⟨prep.plan, prep.context, prep.prepared, ?_, ?_, prep.moduleAt, prep.contextAt,
    prep.named, prep.atoms⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

/-- Evaluate on both platform widths supported by the extracted program.
Each reduction step carries an equality checked by Lean. -/
private theorem echoCompiles : EchoCompilation :=
  System.Platform.numBits_eq.elim echoCompiles32 echoCompiles64

/-- The same exported identity function is lifted by both production entries,
traversed by comparison canonicalization, and selected to a decoded x86
reduction check, jump and return. The target returns the encoded argument,
and every selected finite trace is matched by the raw BEAM execution. -/
theorem production_echo_returns :
    ∃ (plan : LiftPlan) (raw : SourceProgram) (ids : LiftSourceNames.ModuleNames)
      (target : LiftSsaExt.Program)
      (selection : EndToEnd.TraceSelection (x86LTS echoBytes) echoAbi echoRuntime
        (x86RedsBackend echoBytes) echoCosts
        (SsaToMach.FullTrace.step echoRuntime (echoProgram plan.ctx.atoms.names) echoLayout)),
      lift_prepare input = ok (.Ok plan) ∧
      lift_program input = ok (.Ok (echoCore plan.ctx.atoms.names)) ∧
      lift_planned plan 0#usize = ok (.Ok (echoFn, vec [])) ∧
      lift_finish plan (vec [echoFn]) (vec [vec []]) = ok (.Ok (echoCore plan.ctx.atoms.names)) ∧
      LiftSourceNames.projectModules echoLink plan (fun _ => []) = some (raw, ids) ∧
      raw.tables.exports 31 32 1 = .function 2 ∧
      echoLink.names = plan.ctx.atoms.names.val ∧
      LiftSsaExt.program (echoCore plan.ctx.atoms.names) external = some target ∧
      LiftVertical.Representable target ∧ LiftVertical.project target = echoProgram plan.ctx.atoms.names ∧
      opt.facts.Facts.all_any (echoCore plan.ctx.atoms.names) = ok seedFacts ∧
      opt.fold.canon_cmps (echoCore plan.ctx.atoms.names) 0#usize seedFacts =
        ok (0#u32, echoCore plan.ctx.atoms.names, seedFacts) ∧
      ProductionPipeline (fun _ => True) (LiftVertical.project target) (echoProgram plan.ctx.atoms.names) ∧
      echoCall.entry (echoProgram plan.ctx.atoms.names) = some ⟨31, 0⟩ ∧
      selection.represents echoSSAStart echoStart ∧
      EndToEnd.SelectedTrace selection.group selection.stops echoStart [.evReturn (.int 27)] ∧
      ObservableTraceRefines (EndToEnd.SelectedTrace selection.group selection.stops echoStart)
        (fun trace => ∃ fuel,
          (TracedStep.run (sourceStep echoRuntime raw) fuel (State.initial ⟨31, 2⟩ echoProcess [.int 27])).1 =
            trace) := by
  obtain ⟨plan, mc, prepared, planned, finished, moduleAt, ctx, named, names⟩ := echoCompiles
  obtain ⟨raw, ids, projected, exported, rawRun⟩ := echoRawSteps plan mc moduleAt ctx named
  let atoms := plan.ctx.atoms.names
  obtain ⟨middle, ready, debit, branch, returned⟩ := echoSteps atoms
  obtain ⟨target, targetProjected, representable, bridge⟩ :=
    LiftVertical.linked_reference_project (projectEcho atoms)
  obtain ⟨allAny, optimized⟩ := echo_opt atoms
  -- The extracted comparison pass leaves this comparison-free program unchanged.
  have pipeline : ProductionPipeline (fun _ => True) (LiftVertical.project target) (echoProgram atoms) :=
    .single (.ofIdentity _ bridge)
  let selection := echoSelection debit branch returned
  refine ⟨plan, raw, ids, target, selection, prepared, echoSequential prepared planned finished,
    planned, finished, projected, exported, names.symm, targetProjected, representable, bridge, allAny, optimized,
    pipeline, by with_unfolding_all rfl, .inl ⟨rfl, rfl⟩, ?_, ?_⟩
  · exact .step (first := []) (t := echoMiddle) ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      (.step (first := []) (t := echoReady) ⟨rfl, .inr ⟨rfl, rfl⟩⟩
        (.final (final := .returned (.int 27)) ⟨rfl, rfl, rfl⟩))
  · apply ObservableTraceRefines.of_traceRefines
    intro events ran
    rcases echoSelectedTraces debit branch returned ran with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, congrArg Prod.fst rawRun⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho
