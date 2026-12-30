import BeamcProofs.Opt.FullPassSound.All12.SroaPlanFixture
import BeamcProofs.Opt.Extracted.KernelEvalHelpers

/-! Check concrete extracted Result computations by replaying each bind and loop
step. All equations emitted by the elaborator are checked by the Lean kernel. -/

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Lean Meta Elab Tactic

private theorem bind_replay {action : Result α} {value : α}
    (ran : action = ok value) (next : α → Result β) :
    Std.bind action next = next value := by
  rw [ran, bind_ok]

private def afterLoop (body : α → Result (ControlFlow α β)) (result : ControlFlow α β) :
    Result β :=
  match result with
  | .cont next => Std.loop body next
  | .done value => ok value

private theorem loop_replay {body : α → Result (ControlFlow α β)} {state : α}
    {result : ControlFlow α β} (ran : body state = ok result) :
    Std.loop body state = afterLoop body result := by
  rw [loop.eq_1, ran, bind_ok]
  rfl

private abbrev ReplayFacts := _root_.Array (Lean.Name × Expr × Expr × Expr)

private def normalizeHead (facts : ReplayFacts) (e : Expr) : MetaM Expr :=
  withTransparency .all <| whnfHeadPred e fun step => do
    let constant := step.getAppFn.constName?
    return !([some ``Std.bind, some ``Std.loop, some ``Result.ok,
      some ``Result.fail, some ``ite, some ``dite, some ``Slice.index_usize,
      some ``alloc.vec.Vec.index_usize, some ``Result.ofOption].contains constant ||
      facts.any (fun (declName, _, _, _) => some declName == constant))

private theorem scalar_eq_iff {ty : UScalarTy} (x y : UScalar ty) :
    x = y ↔ x.val = y.val :=
  ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

private def replay (reducers : Simp.Context) (facts : ReplayFacts) (e : Expr) : Nat → MetaM (Expr × Expr)
  | 0 => throwError "replay nesting limit at {e.getAppFn}"
  | remaining + 1 => withIncRecDepth do
    let head ← normalizeHead facts e
    for (declName, left, right, proof) in facts do
      if head.isAppOf declName && (← withTransparency .all (isDefEq head left)) then
        let (value, tail) ← replay reducers facts right remaining
        return (value, ← mkEqTrans proof tail)
    let head ← if facts.any (fun (declName, _, _, _) => head.isAppOf declName) then
        normalizeHead #[] head
      else pure head
    let args := head.getAppArgs
    if head.isAppOfArity ``Result.ok 2 || head.isAppOfArity ``Result.fail 2 then
      return (head, ← mkEqRefl head)
    if head.isAppOfArity ``Std.bind 4 then
      let (result, proof) ← replay reducers facts args[2]! remaining
      if result.isAppOfArity ``Result.ok 2 then
        let step ← mkAppM ``bind_replay #[proof, args[3]!]
        let (value, tail) ← replay reducers facts (mkApp args[3]! result.appArg!) remaining
        return (value, ← mkEqTrans step tail)
      if result.isAppOfArity ``Result.fail 2 then
        let same ← mkAppM ``congrArg #[
          ← withLocalDeclD `action (← inferType args[2]!) fun action =>
            mkLambdaFVars #[action] (mkApp2 (mkApp2 head.getAppFn args[0]! args[1]!) action args[3]!),
          proof]
        let failure ← mkAppM ``bind_fail #[result.appArg!, args[3]!]
        let some (_, _, value) := (← inferType failure).eq? | throwError "bad bind equation"
        return (value, ← mkEqTrans same failure)
    if head.isAppOfArity ``Std.loop 4 then
      let (result, proof) ← replay reducers facts (mkApp args[2]! args[3]!) remaining
      unless result.isAppOfArity ``Result.ok 2 do
        throwError "failed loop body: {result}"
      let step ← mkAppOptM ``loop_replay
        #[args[0]!, args[1]!, args[2]!, args[3]!, result.appArg!, proof]
      let some (_, _, next) := (← inferType step).eq? | throwError "bad loop equation"
      let (value, tail) ← replay reducers facts next remaining
      return (value, ← mkEqTrans step tail)

    if head.isAppOfArity ``ite 5 || head.isAppOfArity ``dite 5 then
      let condition := args[1]!
      let decision ← withTransparency .reducible (whnf args[2]!)
      let positive := decision.isAppOfArity ``Decidable.isTrue 2
      let negative := decision.isAppOfArity ``Decidable.isFalse 2
      let simplified ← if positive || negative then pure none else
        pure (some (← simp condition reducers #[← Simp.getSimprocs, ← Aeneas.Std.globalSimprocExt.getSimprocs]).1)
      let holds := positive || (simplified.any (·.expr.isConstOf ``True))
      let rejects := negative || (simplified.any (·.expr.isConstOf ``False))
      if holds || rejects then
        let evidence ← if positive || negative then pure decision.appArg! else do
          let some result := simplified | throwError "missing condition proof"
          mkAppM (if holds then ``of_eq_true else ``of_eq_false) #[← result.getProof]
        let theoremName := if head.isAppOf ``ite then
            (if holds then ``if_pos else ``if_neg)
          else (if holds then ``dif_pos else ``dif_neg)
        let step ← mkAppOptM theoremName #[condition, args[2]!, evidence, args[0]!, args[3]!, args[4]!]
        let some (_, _, next) := (← inferType step).eq? | throwError "bad if equation"
        let (value, tail) ← replay reducers facts next remaining
        return (value, ← mkEqTrans step tail)
      else throwError "cannot decide {condition}; reduced to {simplified.map (·.expr)}"
    let (out, _) ← simp head reducers #[← Simp.getSimprocs, ← Aeneas.Std.globalSimprocExt.getSimprocs]
    if out.expr != head then
      let (value, tail) ← replay reducers facts out.expr remaining
      return (value, ← mkEqTrans (← out.getProof) tail)
    throwError "cannot replay ({head.getAppFn}): {head}"

private theorem one_word : (1 ⌈/⌉ 64 : Nat) = 1 := by decide
private theorem size_div (x y : BitVec System.Platform.numBits) :
    (UScalar.mk (ty := UScalarTy.Usize) (x / y)).val = x.toNat / y.toNat := BitVec.toNat_udiv

private theorem size_mod (x y : BitVec System.Platform.numBits) :
    (UScalar.mk (ty := UScalarTy.Usize) (x % y)).val = x.toNat % y.toNat := BitVec.toNat_umod

private theorem size_literal (n : Nat) :
    (UScalar.mk (ty := UScalarTy.Usize) (BitVec.ofNat System.Platform.numBits n)).val =
      n % 2 ^ System.Platform.numBits := BitVec.toNat_ofNat _ _

private theorem platform_room {n : Nat} (small : n < 4294967296) :
    n < 2 ^ System.Platform.numBits :=
  Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (n := 2) (by decide) System.Platform.le_numBits)

private theorem platform_max {n : Nat} (small : n < 4294967296) :
    n ≤ 2 ^ System.Platform.numBits - 1 := by
  have := platform_room small
  omega

private theorem platform_mod {n : Nat} (small : n < 4294967296) :
    n % (2 ^ System.Platform.numBits) = n := Nat.mod_eq_of_lt (platform_room small)

attribute [scoped simp high] platform_room platform_max platform_mod
attribute [scoped simp] one_word
attribute [scoped simp high] size_div size_mod size_literal
attribute [scoped simp] sourceFunction vec ssa.ValType.read_discriminant
  alloc.vec.Vec.from alloc.vec.Vec.deref Slice.from_val UScalarTy.Usize_numBits_eq
  UScalar.tryMkOpt UScalar.check_bounds UScalar.inBounds Result.ofOption
  List.resize opt.cfg.DefSite.read_discriminant
  alloc.vec.Vec.new U32.max Usize.max UScalar.max
  Usize.numBits U32.numBits alloc.vec.Vec.val
  alloc.vec.Vec.with_capacity input output plan wrapper worker
  ssa.CallConv.read_discriminant InlineAndTco.inlineMainBeforeFn
  begun folded replaced prepared unknown bitSet effects
  BitVec.toNat_udiv BitVec.toNat_umod Slice.len_val Slice.index_usize alloc.vec.Vec.index_usize
  opt.OptStats.mk.injEq opt.util.BitSet.mk.injEq Slice.set_val_eq
  UScalar.shiftLeft_UScalar UScalar.shiftLeft
  opt.OptRun.mk.injEq opt.facts.Facts.mk.injEq ssa.SsaProgram.mk.injEq
  ssa.SsaFunction.mk.injEq ssa.verify.SegGraph.mk.injEq alloc.vec.Vec.eq_iff

elab "replay_sroa_example" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← whnfR (← goal.getType)
  let some (_, left, right) := target.eq? | throwError "expected an equality, got {target}"
  let mut theorems : SimpTheoremsArray := #[← getSimpTheorems, ← Aeneas.Std.globalSimpExt.getTheorems]
  let mut facts : ReplayFacts := #[]
  for id in (← getLCtx).getFVarIds do
    if (← id.getDecl).isImplementationDetail then continue
    if let some (_, lhs, rhs) := (← inferType (.fvar id)).eq? then
      theorems ← theorems.addTheorem (.fvar id) (.fvar id)
      if rhs.isAppOf ``Result.ok then
        if let some declName := lhs.getAppFn.constName? then
          facts := facts.push (declName, lhs, rhs, .fvar id)
  theorems ← theorems.addTheorem (.decl ``BeamcProofs.Ssa.cast_usize) (mkConst ``BeamcProofs.Ssa.cast_usize)
  theorems ← theorems.addTheorem (.decl ``UScalar.cast_val_eq) (mkConst ``UScalar.cast_val_eq)
  theorems ← theorems.addTheorem (.decl ``scalar_eq_iff) (mkConst ``scalar_eq_iff)
  let reducers ← Simp.mkContext {decide := true, maxSteps := 3000}
    (simpTheorems := theorems) (congrTheorems := ← getSimpCongrTheorems)
  let (computed, proof) ← replay reducers facts left 320
  if ← withReducible <| isDefEq computed right then
    goal.assign proof
  else
    let equality ← mkEq computed right
    let (answer, _) ← simp equality reducers #[← Simp.getSimprocs, ← Aeneas.Std.globalSimprocExt.getSimprocs]
    if answer.expr.isConstOf ``True then
      goal.assign (← mkEqTrans proof (← mkAppM ``of_eq_true #[← answer.getProof]))
    else
      throwError "unequal fields: {answer.expr}"
  replaceMainGoal []

end BeamcProofs.Opt.FullPassSound.SroaPlanExample
