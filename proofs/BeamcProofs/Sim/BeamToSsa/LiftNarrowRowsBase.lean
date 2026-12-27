import BeamcProofs.Sim.BeamToSsa.LiftNarrowMakeFun
import BeamcProofs.Sim.BeamToSsa.LiftEmissionEffectsBase

/-!
# Automation for handler-tolerant `DirectRow` / `DirectTerm` preservation

Mirrors `LiftExcRowsBase`, but tracks `DGood direct made s` (`DirectRowsOk direct made s.blocks.val`)
instead of `excRows`. Every non-`CallDirect` / non-`MakeFun` instruction and every
non-`TailCallDirect` terminator satisfies `DirectRow` / `DirectTerm` trivially, with no
`hstack = []` and no `admitted_not_push` / `admitted_not_handler` premise.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftNarrowRows

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Sim.BeamToSsa.LiftNarrowCall (DirectRow DirectTerm DirectRowsOk DGood
  emit_direct terminate_direct terminate_block_direct exc_edge_direct rows_append)

/-- `DirectRowsOk` predicate lifted to `Result` values. -/
def Holds (direct made : ssa.FuncId → Nat → Prop) {α : Type}
    (action : Result α) (good : α → Prop) (pre : Prop) : Prop :=
  pre → ∀ value, action = ok value → good value

theorem holds_bind {direct made : ssa.FuncId → Nat → Prop} {α β : Type}
    {first : Result α} {next : α → Result β} {good : β → Prop} {pre : Prop}
    (rest : pre → ∀ value, first = ok value → Holds direct made (next value) good pre) :
    Holds direct made (Std.bind first next) good pre := by
  intro hp out run
  obtain ⟨value, step, run⟩ := (bind_eq_ok _ _ _).mp run
  exact rest hp value step hp out run

theorem holds_bind_mid {direct made : ssa.FuncId → Nat → Prop} {α β : Type}
    {first : Result α} {next : α → Result β} {mid : α → Prop} {good : β → Prop} {pre : Prop}
    (h1 : Holds direct made first mid pre)
    (h2 : ∀ value, first = ok value → Holds direct made (next value) good (mid value)) :
    Holds direct made (Std.bind first next) good pre := by
  intro hp out run
  obtain ⟨value, step, run⟩ := (bind_eq_ok _ _ _).mp run
  exact h2 value step (h1 hp value step) out run

theorem holds_ok {direct made : ssa.FuncId → Nat → Prop} {α : Type}
    {value : α} {good : α → Prop} {pre : Prop}
    (same : pre → good value) : Holds direct made (ok value) good pre := by
  intro hp out run
  obtain rfl := Result.ok_injective run
  exact same hp

theorem holds_fail {direct made : ssa.FuncId → Nat → Prop} {α : Type}
    {error : Error} {good : α → Prop} {pre : Prop} :
    Holds direct made (fail error) good pre := by
  intro _ _ run
  exact (fail_not_ok run).elim

theorem holds_ite {direct made : ssa.FuncId → Nat → Prop} {α : Type}
    {condition : Prop} [Decidable condition]
    {yes no : Result α} {good : α → Prop} {pre : Prop}
    (whenTrue : condition → Holds direct made yes good pre)
    (whenFalse : ¬condition → Holds direct made no good pre) :
    Holds direct made (if condition then yes else no) good pre := by
  by_cases h : condition
  · simpa only [ite_eq_left h] using whenTrue h
  · simpa only [ite_eq_right h] using whenFalse h

theorem holds_dite {direct made : ssa.FuncId → Nat → Prop} {α : Type}
    {condition : Prop} [Decidable condition]
    {yes : condition → Result α} {no : ¬condition → Result α} {good : α → Prop} {pre : Prop}
    (whenTrue : ∀ h, Holds direct made (yes h) good pre)
    (whenFalse : ∀ h, Holds direct made (no h) good pre) :
    Holds direct made (dite condition yes no) good pre := by
  by_cases h : condition
  · simpa only [dite_eq_left h] using whenTrue h
  · simpa only [dite_eq_right h] using whenFalse h

theorem holds_transport {direct made : ssa.FuncId → Nat → Prop} {α ι : Type}
    {i j : ι} {cast : j = i} {action : Result α} {good : α → Prop} {pre : Prop}
    (h : Holds direct made action good pre) :
    Holds direct made (Eq.ndrec_symm (motive := fun _ => Result α) action cast) good pre := by
  cases cast
  exact h

theorem holds_lift {direct made : ssa.FuncId → Nat → Prop} {α β : Type}
    {value : α} {next : α → Result β} {good : β → Prop} {pre : Prop}
    (rest : Holds direct made (next value) good pre) :
    Holds direct made (Std.bind (lift value) next) good pre := by
  simpa only [lift, bind_ok] using rest

theorem holds_mono {direct made : ssa.FuncId → Nat → Prop} {α : Type}
    {action : Result α} {good : α → Prop} {pre pre' : Prop}
    (h : Holds direct made action good pre') (imp : pre → pre') :
    Holds direct made action good pre :=
  fun hp => h (imp hp)

def flowGood {α β : Type} (cursor : α → Prop) (done : β → Prop) : ControlFlow α β → Prop
  | .cont next => cursor next
  | .done out => done out

theorem holds_loop {direct made : ssa.FuncId → Nat → Prop} {α β : Type}
    {body : α → Result (ControlFlow α β)}
    {cursor : α → Prop} {done : β → Prop} {start : α}
    (step : ∀ a, Holds direct made (body a) (flowGood cursor done) (cursor a)) :
    Holds direct made (loop body start) done (cursor start) := by
  intro hp out run
  exact BeamcProofs.Opt.Escape.loop_success body cursor done
    (fun a b inv edge => step a inv (.cont b) edge)
    (fun a b inv edge => step a inv (.done b) edge)
    start out hp run

def stackLoopGood (direct made : ssa.FuncId → Nat → Prop)
    (out : (alloc.vec.Vec ssa.LitNode) × U32 × ssa.program.FuncInfo ×
      U32 × U32 × U32 × (alloc.vec.Vec Usize) × (alloc.vec.Vec Usize) × (alloc.vec.Vec U32) ×
      (alloc.vec.Vec ssa.lift.Eff) × (alloc.vec.Vec (Option (alloc.vec.Vec (U32 × U32 × Bool)))) ×
      (alloc.vec.Vec U64) × (alloc.vec.Vec ssa.SsaBlock) × (alloc.vec.Vec ssa.ValType) ×
      (alloc.vec.Vec U32) × (alloc.vec.Vec (alloc.vec.Vec U32)) ×
      (alloc.vec.Vec (Option ssa.ValId)) × (Option U32) × (alloc.vec.Vec (U32 × U32 × Bool))) : Prop :=
  match out with
  | (_, _, _, _, _, _, _, _, _, _, _, _, blocks, _, _, _, _, _, _) =>
    DirectRowsOk direct made blocks.val

def isDirectInstr : ssa.SsaInstr → Bool
  | .CallDirect _ _ _ _ => true
  | .MakeFun _ _ _ => true
  | _ => false

def isDirectTerm : ssa.SsaTerm → Bool
  | .TailCallDirect _ _ => true
  | _ => false

theorem directRow_of_false {direct made : ssa.FuncId → Nat → Prop} {ins : ssa.SsaInstr}
    (h : isDirectInstr ins = false) : DirectRow direct made ins := by
  cases ins <;> simp_all [isDirectInstr, DirectRow]

theorem directTerm_of_false {direct : ssa.FuncId → Nat → Prop} {t : ssa.SsaTerm}
    (h : isDirectTerm t = false) : DirectTerm direct t := by
  cases t <;> simp_all [isDirectTerm, DirectTerm]

/-! ## Constructors of non-direct instructions -/

namespace Made

theorem constant_instr {dst : ssa.ValId} {c : ssa.lift.TermConstant} {ins : ssa.SsaInstr}
    (h : ssa.lift.constant_instr dst c = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.constant_instr at h
  cases c <;> (obtain rfl := Result.ok_injective h; rfl)

theorem comparison_instr {dst lhs rhs : ssa.ValId} {op : ssa.CmpOp} {ins : ssa.SsaInstr}
    (h : ssa.lift.comparison_instr dst op lhs rhs = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.comparison_instr at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h
  rfl

theorem make_tuple_instr {dst : ssa.ValId} {elems : alloc.vec.Vec ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.make_tuple_instr dst elems = ok ins) : isDirectInstr ins = false := by
  obtain rfl := Result.ok_injective h
  rfl

theorem tuple_element_instr {dst tuple : ssa.ValId} {idx : U32} {ins : ssa.SsaInstr}
    (h : ssa.lift.tuple_element_instr dst tuple idx = ok ins) : isDirectInstr ins = false := by
  obtain rfl := Result.ok_injective h
  rfl

theorem cons_element_instr {dst list : ssa.ValId} {head : Bool} {ins : ssa.SsaInstr}
    (h : ssa.lift.cons_element_instr dst list head = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.cons_element_instr at h
  split at h <;> (obtain rfl := Result.ok_injective h; rfl)

theorem effect_primitive {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.effect_primitive op args fail1 = ok ins) : isDirectInstr ins = false := by
  obtain rfl := Result.ok_injective h
  rfl

theorem call_closure_instr {dst callee : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.call_instr dst (.Closure callee) args exc = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.call_instr at h
  dsimp only at h
  obtain rfl := Result.ok_injective h
  rfl

theorem call_import_instr {dst m f : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.call_instr dst (.Import m f) args exc = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.call_instr at h
  dsimp only at h
  obtain rfl := Result.ok_injective h
  rfl

theorem call_apply_instr {dst m f : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.call_instr dst (.Apply m f) args exc = ok ins) : isDirectInstr ins = false := by
  unfold ssa.lift.call_instr at h
  dsimp only at h
  obtain rfl := Result.ok_injective h
  rfl

theorem call_target_not_direct {s s' : FnLift} {c : ssa.program.Callee} {t : ssa.lift.CallTarget}
    (notDirect : ∀ f, c ≠ .Direct f) (run : FnLift.call_target s c = ok (t, s')) : ∀ f, t ≠ .Direct f := by
  intro f eq
  unfold FnLift.call_target at run
  cases c with
  | Direct g => exact absurd rfl (notDirect g)
  | Bif _ _ =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
    cases eq
  | Apply _ _ =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
    cases eq

theorem call_target_direct_eq {s s' : FnLift} {c : ssa.program.Callee} {t : ssa.lift.CallTarget}
    (run : FnLift.call_target s c = ok (t, s')) :
    (∀ f, t ≠ .Direct f) → ∀ f, t ≠ .Direct f := id

end Made

/-! ## Finishers -/

namespace Finish

theorem terminate_block {direct made : ssa.FuncId → Nat → Prop}
    (blocks : Slice ssa.SsaBlock) (current : Option U32) (term : ssa.SsaTerm)
    (plain : isDirectTerm term = false) :
    Holds direct made (ssa.lift.terminate_block blocks current term)
      (fun out => DirectRowsOk direct made out.1.val) (DirectRowsOk direct made blocks.val) := by
  intro okBlocks ⟨actual, o⟩ run
  cases current with
  | none =>
    simp only [ssa.lift.terminate_block] at run
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
    exact okBlocks
  | some c =>
    by_cases inside : c.val < blocks.val.length
    · obtain ⟨actual', done, rows⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec blocks c term inside
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans run))
      rw [rows]
      exact BeamcProofs.Sim.BeamToSsa.LiftNarrowCall.rows_set_term okBlocks
        (List.getElem?_eq_getElem inside) (directTerm_of_false plain)
    · exfalso
      simp only [ssa.lift.terminate_block, lift, bind_ok] at run
      obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp run
      unfold Slice.index_mut_usize at read
      obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
      rw [BeamcProofs.Ssa.cast_usize] at bound
      exact inside bound

theorem finish_tail_call_nondirect {direct made : ssa.FuncId → Nat → Prop}
    (blocks : Slice ssa.SsaBlock) (current : Option U32) (target : ssa.lift.CallTarget)
    (args : alloc.vec.Vec ssa.ValId) (notDirect : ∀ f, target ≠ .Direct f) :
    Holds direct made (ssa.lift.finish_tail_call blocks current target args)
      (fun out => DirectRowsOk direct made out.1.val) (DirectRowsOk direct made blocks.val) := by
  intro okBlocks out run
  unfold ssa.lift.finish_tail_call at run
  obtain ⟨term, termRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have plain : isDirectTerm term = false := by
    cases target with
    | Direct f => exact absurd rfl (notDirect f)
    | Import _ _ => obtain rfl := Result.ok_injective termRun; rfl
    | Apply _ _ => obtain rfl := Result.ok_injective termRun; rfl
    | Closure _ => obtain rfl := Result.ok_injective termRun; rfl
  exact terminate_block blocks current term plain okBlocks out run

theorem finish_return {direct made : ssa.FuncId → Nat → Prop}
    (blocks : Slice ssa.SsaBlock) (current : Option U32) (value : ssa.ValId) :
    Holds direct made (ssa.lift.finish_return blocks current value)
      (fun out => DirectRowsOk direct made out.1.val) (DirectRowsOk direct made blocks.val) :=
  holds_bind fun _ _ _ => terminate_block blocks current _ rfl

theorem finish_raise {direct made : ssa.FuncId → Nat → Prop}
    (blocks : Slice ssa.SsaBlock) (current : Option U32) (cls : U64) (reason : ssa.ValId) :
    Holds direct made (ssa.lift.finish_raise blocks current cls reason)
      (fun out => DirectRowsOk direct made out.1.val) (DirectRowsOk direct made blocks.val) :=
  terminate_block blocks current _ rfl

theorem finish_jump {direct made : ssa.FuncId → Nat → Prop}
    (blocks : Slice ssa.SsaBlock) (current : Option U32) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId) :
    Holds direct made (ssa.lift.finish_jump blocks current target args)
      (fun out => DirectRowsOk direct made out.1.val) (DirectRowsOk direct made blocks.val) :=
  terminate_block blocks current _ rfl

theorem finish_branch {direct made : ssa.FuncId → Nat → Prop}
    (blocks : Slice ssa.SsaBlock) (current : Option U32) (cond : ssa.ValId)
    (next failure : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId) :
    Holds direct made (ssa.lift.finish_branch blocks current cond next failure args)
      (fun out => DirectRowsOk direct made out.1.val) (DirectRowsOk direct made blocks.val) := by
  intro hp out run
  unfold ssa.lift.finish_branch at run
  obtain ⟨⟨b1, o1⟩, tRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have eq : b1 = out.1 := (Prod.mk.inj (Result.ok_injective run)).1
  rw [← eq]
  exact terminate_block blocks current _ rfl hp (b1, o1) tRun

theorem finish_switch {direct made : ssa.FuncId → Nat → Prop}
    (blocks : Slice ssa.SsaBlock) (current : Option U32) (value : ssa.ValId)
    (kind : ssa.SwitchKind) (cases : alloc.vec.Vec ssa.SwitchCase) (target : ssa.BlockId)
    (args : alloc.vec.Vec ssa.ValId) :
    Holds direct made (ssa.lift.finish_switch blocks current value kind cases target args)
      (fun out => DirectRowsOk direct made out.1.val) (DirectRowsOk direct made blocks.val) :=
  terminate_block blocks current _ rfl

end Finish

/-! ## Core workers -/

namespace Worker

variable {direct made : ssa.FuncId → Nat → Prop}

theorem emit (self : FnLift) (ins : ssa.SsaInstr) (plain : DirectRow direct made ins) :
    Holds direct made (FnLift.emit self ins) (DGood direct made) (DGood direct made self) :=
  fun okS out run => (emit_direct self ins plain okS out run).1

theorem emit_in (self : FnLift) (b : U32) (ins : ssa.SsaInstr) (plain : DirectRow direct made ins) :
    Holds direct made (FnLift.emit_in self b ins) (DGood direct made) (DGood direct made self) := by
  intro okS out run
  unfold FnLift.emit_in at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨row, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨body, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ opened
  dsimp only at found stored
  subst stored
  obtain rfl := Result.ok_injective run
  change DirectRowsOk direct made (self.blocks.set _ _).val
  rw [alloc.vec.Vec.set_val_eq]
  refine BeamcProofs.Sim.BeamToSsa.LiftNarrowCall.rows_set_instrs okS found ?_ rfl
  intro x mem
  change x ∈ body.val at mem
  rw [push_ok _ _ _ push] at mem
  rcases List.mem_append.mp mem with old | new
  · exact (okS _ _ found).1 x old
  · obtain rfl := List.mem_singleton.mp new
    exact plain

theorem new_val (self : FnLift) (t : ssa.ValType) :
    Holds direct made (FnLift.new_val self t) (fun out => DGood direct made out.2) (DGood direct made self) :=
  fun okS out run => (LiftNarrowCall.new_val_direct self t okS out run).1

theorem emit_constant (self : FnLift) (c : ssa.lift.TermConstant) :
    Holds direct made (FnLift.emit_constant self c) (fun out => DGood direct made out.2) (DGood direct made self) :=
  fun okS out run => (LiftNarrowCall.emit_constant_direct self c okS out run).1

theorem const_atom_g (self : FnLift) (g : U32) :
    Holds direct made (FnLift.const_atom_g self g) (fun out => DGood direct made out.2) (DGood direct made self) :=
  fun okS out run => (LiftNarrowCall.const_atom_g_direct self g okS out run).1

theorem new_block (self : FnLift) :
    Holds direct made (FnLift.new_block self) (fun out => DGood direct made out.2) (DGood direct made self) := by
  intro okS out run
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨blocks, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  show DirectRowsOk direct made blocks.val
  rw [push_ok _ _ _ push]
  exact rows_append okS (fun _ h => nomatch h) trivial

theorem terminate (self : FnLift) (t : ssa.SsaTerm) (plain : DirectTerm direct t) :
    Holds direct made (FnLift.terminate self t) (DGood direct made) (DGood direct made self) :=
  fun okS out run => (terminate_direct self t plain okS out run).1

theorem push_lit (self : FnLift) (n : ssa.LitNode) :
    Holds direct made (FnLift.push_lit self n) (fun out => DGood direct made out.2) (DGood direct made self) :=
  fun okS out run => LiftNarrowCall.push_lit_direct self n okS out run

theorem const_small (self : FnLift) (v : I64) :
    Holds direct made (FnLift.const_small self v) (fun out => DGood direct made out.2) (DGood direct made self) :=
  fun okS out run => LiftNarrowCall.const_small_direct self v okS out run

theorem read (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    Holds direct made (FnLift.read self input a «at») (fun out => DGood direct made out.2) (DGood direct made self) :=
  fun okS out run => LiftNarrowCall.read_direct self input a «at» okS out run

theorem read_list (self : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) («at» : Usize) :
    Holds direct made (FnLift.read_list self input l «at») (fun out => DGood direct made out.2) (DGood direct made self) :=
  fun okS out run => LiftNarrowCall.read_list_direct self input l «at» okS out run

theorem write (self : FnLift) (input : LiftInput) (a : beam.BeamArg) (v : ssa.ValId) («at» : Usize) :
    Holds direct made (FnLift.write self input a v «at») (fun out => DGood direct made out.2) (DGood direct made self) :=
  fun okS out run => LiftNarrowCall.write_direct self input a v «at» okS out run

/-! ## `direct_effects` tactic -/

open Lean Meta Elab Tactic in
partial def splitProducts (goal : MVarId) (value : FVarId) : MetaM MVarId := goal.withContext do
  let type ← whnf (← inferType (mkFVar value))
  unless type.isAppOf ``Prod do return goal
  let #[subgoal] ← goal.cases value | throwError "expected a single product case"
  let goal ← splitProducts subgoal.mvarId subgoal.fields[0]!.fvarId!
  splitProducts goal subgoal.fields[1]!.fvarId!

/-- Side conditions of the direct-row workers: a non-direct instruction or terminator. -/
scoped syntax "direct_side" : tactic

open Lean Meta in
def workerProof (action : Expr) : MetaM (Option Expr) := do
  let some operation := action.getAppFn.constName? | pure none
  let proofName := if (``FnLift).isPrefixOf operation then
      Name.str `BeamcProofs.Sim.BeamToSsa.LiftNarrowRows.Worker operation.getString!
    else Name.str `BeamcProofs.Sim.BeamToSsa.LiftNarrowRows.Finish operation.getString!
  unless (← getEnv).contains proofName do return none
  return some (mkAppN (mkConst proofName) action.getAppArgs)

open Lean Meta Elab Tactic in
def directWorkerProof (direct made : Expr) (action : Expr) : TacticM (Option Expr) := do
  let some operation := action.getAppFn.constName? | return none
  let proofName := if (``FnLift).isPrefixOf operation then
      Name.str `BeamcProofs.Sim.BeamToSsa.LiftNarrowRows.Worker operation.getString!
    else Name.str `BeamcProofs.Sim.BeamToSsa.LiftNarrowRows.Finish operation.getString!
  unless (← getEnv).contains proofName do return none
  let proof := mkAppN (mkApp2 (mkConst proofName) direct made) action.getAppArgs
  let mut res := proof
  repeat
    let type ← whnfR (← inferType res)
    let .forallE _ premise _ _ := type | break
    unless ← isProp premise do break
    let goal ← mkFreshExprMVar premise
    let saved ← getGoals
    setGoals [goal.mvarId!]
    let ok ← try
        evalTactic (← `(tactic| direct_side))
        pure (← getGoals).isEmpty
      catch _ => pure false
    setGoals saved
    unless ok do return none
    res := mkApp res (← instantiateMVars goal)
  return some res

open Lean Meta Elab Tactic in
scoped elab "direct_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData.headBeta
  unless target.isAppOf ``Holds do throwError "expected a Holds goal, got {target}"
  let #[direct, made, _, action, _, pre] := target.getAppArgs | throwError "bad Holds arity"
  let written := action.consumeMData.headBeta
  let action ← if written.isAppOf ``Eq.ndrec_symm then pure written else whnfCore written
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isAppOf ``alloc.vec.Vec.deref_mut then
    let args := action.getAppArgs
    let pair ← unfoldDefinition args.back!
    let opened ← whnfCore (← unfoldDefinition (mkAppN action.getAppFn (args.set! (args.size - 1) pair)))
    replaceMainGoal [← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 3 opened))]
    return
  if action.isAppOf ``Aeneas.Std.uncurry && action.getAppArgs.back!.isFVar then
    let changed ← splitProducts goal action.getAppArgs.back!.fvarId!
    if changed == goal then throwError "expected a product"
    replaceMainGoal [changed]
    return
  if let some matcher := action.getAppFn.constName? then
    if (``FnLift.lift_instr).isPrefixOf matcher && (← getMatcherInfo? matcher).isSome then
      let info ← getConstInfo matcher
      let some value := info.value? | throwError "missing opcode matcher"
      let expanded := mkAppN
        (value.instantiateLevelParams info.levelParams action.getAppFn.constLevels!) action.getAppArgs
      let normalized ← goal.replaceTargetDefEq
        (mkAppN target.getAppFn (target.getAppArgs.set! 3 (← whnfCore expanded)))
      replaceMainGoal [normalized]
      return
  if action.isAppOf ``dite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``holds_dite)
    let mut kept := #[]
    for b in branches do
      let (_, b) ← b.intro `branchCond
      kept := kept.push b
    replaceMainGoal kept.toList
    return
  if action.isAppOf ``Eq.ndrec_symm then
    replaceMainGoal (← goal.apply (← mkConstWithFreshMVarLevels ``holds_transport))
    evalTactic (← `(tactic| all_goals try assumption))
    return
  if action.isAppOf ``ite then
    let branches ← goal.apply (← mkConstWithFreshMVarLevels ``holds_ite)
    let mut kept := #[]
    for b in branches do
      let (_, b) ← b.intro `branchCond
      kept := kept.push b
    replaceMainGoal kept.toList
    return
  if action.isAppOf ``Result.ok then
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``holds_ok) | throwError "expected ok subgoal"
    replaceMainGoal [sub]
    evalTactic (← `(tactic| (
      intro _hp
      first
      | assumption
      | trivial
      | (dsimp only [DGood, DirectRowsOk, stackLoopGood, flowGood] at *; assumption)
      | (refine LiftNarrowCall.rows_set_term (by assumption) ?_ (by direct_side))
      | (exact LiftNarrowCall.rows_set_term (by assumption) (by assumption) (by direct_side)))))
    return
  if action.isAppOf ``Aeneas.Std.bind || action.isAppOf ``Bind.bind then
    let first := action.getAppArgs[action.getAppNumArgs - 2]!.consumeMData.headBeta
    if first.isAppOf ``Aeneas.Std.lift && first.appArg!.isAppOf ``alloc.vec.Vec.deref_mut then
      let normalized ← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 3 action))
      replaceMainGoal (← normalized.apply (← mkConstWithFreshMVarLevels ``holds_lift))
      return
    if let some proof ← directWorkerProof direct made first then
      let proofTy ← whnfR (← inferType proof)
      if proofTy.isAppOf ``Holds then
        let args := proofTy.getAppArgs
        if args.size != 6 then
          throwError "bad worker Holds arity {args.size}: {proofTy}"
        let pPre := args[5]!
        let mono ← mkFreshExprSyntheticOpaqueMVar (← mkArrow pre pPre)
        let saved ← getGoals
        setGoals [mono.mvarId!]
        let monoOk ← try
            evalTactic (← `(tactic| first
              | exact id
              | assumption
              | (intro h; exact h)
              | (intro _; assumption)
              | (intro _; dsimp only [DGood, DirectRowsOk] at *; assumption)
              | (intro _; change DirectRowsOk _ _ _; dsimp only [DGood] at *; assumption)))
            pure (← getGoals).isEmpty
          catch _ => pure false
        setGoals saved
        if monoOk then
          let pMono ← mkAppM ``holds_mono #[proof, ← instantiateMVars mono]
          let gs ← goal.apply (← mkConstWithFreshMVarLevels ``holds_bind_mid)
          let (h1, sub) ← match gs with
            | [h1, sub] => pure (h1, sub)
            | [h1, sub, _] => pure (h1, sub)
            | _ => throwError "expected bind_mid subgoals, got {gs.length}"
          let okAssign ← isDefEq (← h1.getType) (← inferType pMono)
          unless okAssign do throwError "bind_mid h1 type mismatch"
          h1.assign pMono
          let (value, sub) ← sub.intro1
          let (_, sub) ← sub.intro1
          replaceMainGoal [← splitProducts sub value]
          return
    let [sub] ← goal.apply (← mkConstWithFreshMVarLevels ``holds_bind)
      | throwError "expected bind continuation"
    let (_, sub) ← sub.intro1
    let (value, sub) ← sub.intro1
    let (_, sub) ← sub.intro1
    replaceMainGoal [← splitProducts sub value]
    return
  if let some proof ← directWorkerProof direct made action then
    let proofTy ← whnfR (← inferType proof)
    if proofTy.isAppOf ``Holds then
      let #[_, _, _, _, _, pPre] := proofTy.getAppArgs | throwError "bad worker Holds"
      let mono ← mkFreshExprSyntheticOpaqueMVar (← mkArrow pre pPre)
      let saved ← getGoals
      setGoals [mono.mvarId!]
      evalTactic (← `(tactic| first | exact id | assumption | (intro h; exact h)))
      setGoals saved
      let pMono ← mkAppM ``holds_mono #[proof, ← instantiateMVars mono]
      goal.assign pMono
      replaceMainGoal []
      return
  let normalized ← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 3 action))
  replaceMainGoal [normalized]
  evalTactic (← `(tactic| first
    | exact holds_fail
    | split
    | simp only [uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift, bind_ok]
    | simp only [core.result.Result.Insts.CoreOpsTry.branch]
    | simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | (exfalso; apply (fun (n : Aeneas.Std.Never) => nomatch n); assumption)))

scoped macro "direct_effects" : tactic =>
  `(tactic| repeat' direct_step)

macro_rules
  | `(tactic| direct_side) => `(tactic| first
    | assumption
    | trivial
    | rfl
    | (exact directRow_of_false (by rfl))
    | (exact directTerm_of_false (by rfl))
    | (exact Made.call_target_not_direct (by assumption))
    | (exact directRow_of_false (Made.constant_instr (by assumption)))
    | (exact directRow_of_false (Made.comparison_instr (by assumption)))
    | (exact directRow_of_false (Made.make_tuple_instr (by assumption)))
    | (exact directRow_of_false (Made.tuple_element_instr (by assumption)))
    | (exact directRow_of_false (Made.cons_element_instr (by assumption)))
    | (exact directRow_of_false (Made.effect_primitive (by assumption)))
    | (exact directRow_of_false (Made.call_closure_instr (by assumption)))
    | (exact directRow_of_false (Made.call_import_instr (by assumption)))
    | (exact directRow_of_false (Made.call_apply_instr (by assumption))))

theorem trampoline (self : FnLift) (input : LiftInput) (lab : U32) («at» : Usize) :
    Holds direct made (FnLift.trampoline self input lab «at») (fun out => DGood direct made out.2) (DGood direct made self) := by
  intro okS ⟨res, after⟩ run
  unfold FnLift.trampoline at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact okS
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨t, s1⟩, blkRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have ok1 := new_block self okS _ blkRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ idxRun
    dsimp only at found stored
    subst stored
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    change DirectRowsOk direct made (s1.blocks.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    exact BeamcProofs.Sim.BeamToSsa.LiftNarrowCall.rows_set_term ok1 found trivial

theorem exc_edge (self : FnLift) (input : LiftInput) («at» : Usize) :
    Holds direct made (FnLift.exc_edge self input «at») (fun out => DGood direct made out.2) (DGood direct made self) := by
  intro okS ⟨res, after⟩ run
  cases he : self.hstack.val with
  | nil =>
    have h := BeamcProofs.Sim.BeamToSsa.LiftF0Rows.exc_edge_empty self input «at» he
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (h.symm.trans run))
    exact okS
  | cons _ _ =>
    unfold FnLift.exc_edge at run
    simp only [alloc.vec.Vec.is_empty, bind_ok] at run
    have hne : decide (self.hstack.length = 0) = false := by simp [alloc.vec.Vec.length, he]
    rw [hne] at run
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, lab, is_catch⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [uncurry_apply_pair] at run
    cases is_catch
    · simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨⟨made', s1⟩, trRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have ok1 := trampoline self input lab «at» okS _ trRun
      obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases made' with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ok1
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ok1
    · simp only [↓reduceIte] at run
      obtain ⟨resolution, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases resolution with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact okS
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact okS
        · obtain ⟨⟨t, s1⟩, blkRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have ok1 := new_block self okS _ blkRun
          obtain ⟨⟨v, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have ok2 := new_val s1 _ ok1 _ valRun
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have ok3 := emit_in s2 t _ (by trivial) ok2 _ emitRun
          obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r1 with
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
            obtain rfl := Result.ok_injective cf1Run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨found, stored⟩ := LiftEmissionGrowth.index_mut_post _ _ _ idxRun
            dsimp only at found stored
            subst stored
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            change DirectRowsOk direct made (s3.blocks.set _ _).val
            rw [alloc.vec.Vec.set_val_eq]
            exact BeamcProofs.Sim.BeamToSsa.LiftNarrowCall.rows_set_term ok3 found trivial
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
            obtain rfl := Result.ok_injective cf1Run
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact ok3

theorem clobber_x_loop.body (self : FnLift) (r : U32) :
    Holds direct made (FnLift.clobber_x_loop.body self r)
      (flowGood (fun cursor => DGood direct made cursor.1) (stackLoopGood direct made))
      (DGood direct made self) := by
  unfold FnLift.clobber_x_loop.body
  direct_effects

theorem clobber_x_loop (self : FnLift) (r : U32) :
    Holds direct made (FnLift.clobber_x_loop self r) (stackLoopGood direct made) (DGood direct made self) := by
  unfold FnLift.clobber_x_loop
  refine holds_loop (cursor := fun (cursor : FnLift × U32) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1⟩
  exact clobber_x_loop.body x0 x1

theorem clobber_x (self : FnLift) :
    Holds direct made (FnLift.clobber_x self) (DGood direct made) (DGood direct made self) := by
  unfold FnLift.clobber_x
  refine holds_bind_mid (clobber_x_loop self 0#u32) fun out _ => ?_
  rcases out with ⟨v, i, fi, i1, i2, i3, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, o, v12⟩
  exact holds_ok id

theorem fail_edge (self : FnLift) (input : LiftInput) (a : beam.BeamArg) («at» : Usize) :
    Holds direct made (FnLift.fail_edge self input a «at») (fun out => DGood direct made out.2) (DGood direct made self) := by
  intro okS ⟨res, after⟩ run
  unfold FnLift.fail_edge at run
  cases a with
  | Label l =>
    dsimp only at run
    split at run
    · exact exc_edge self input «at» okS _ run
    · obtain ⟨⟨r, s1⟩, trRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have ok1 := trampoline self input l «at» okS _ trRun
      obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ok1
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ok1
  | _ =>
    exact exc_edge self input «at» okS _ run

theorem prim0 (self : FnLift) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (fail1 : Option ssa.BlockId) :
    Holds direct made (FnLift.prim0 self op args fail1) (DGood direct made) (DGood direct made self) := by
  unfold FnLift.prim0
  direct_effects

theorem prim1 (self : FnLift) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType)
    (fail1 : Option ssa.BlockId) :
    Holds direct made (FnLift.prim1 self op args t fail1) (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.prim1
  refine holds_bind_mid (new_val self t) fun ⟨d, s1⟩ _ => holds_bind fun _ si hsi => ?_
  unfold ssa.lift.result_primitive at hsi
  obtain ⟨_, _, hsi⟩ := (bind_eq_ok _ _ _).mp hsi
  obtain rfl := Result.ok_injective hsi
  exact holds_bind_mid (emit s1 _ (by trivial)) fun s2 _ => holds_ok id

theorem branch_on (self : FnLift) (input : LiftInput) (cond : ssa.ValId) (fail_lab : U32) («at» : Usize) :
    Holds direct made (FnLift.branch_on self input cond fail_lab «at») (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  intro okS ⟨res, after⟩ run
  unfold FnLift.branch_on at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact okS
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨cont1, s1⟩, blkRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have ok1 := new_block self okS _ blkRun
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at run
    obtain ⟨⟨s2, o⟩, brRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have ok2 := Finish.finish_branch s1.blocks.slice s1.cur cond cont1 _ _
      (show DirectRowsOk direct made s1.blocks.slice.val by exact ok1) (s2, o) brRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ok2

theorem test (self : FnLift) (input : LiftInput) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
    (fail_lab : U32) («at» : Usize) :
    Holds direct made (FnLift.test self input op args fail_lab «at») (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.test
  exact holds_bind_mid (prim1 self op args ssa.ValType.Bool none) fun ⟨c, s1⟩ _ =>
    branch_on s1 input c fail_lab «at»

theorem init_y_nil_loop.body (n : U32) (self : FnLift) (y : U32) :
    Holds direct made (FnLift.init_y_nil_loop.body n self y)
      (flowGood (fun cursor => DGood direct made cursor.1) (DGood direct made)) (DGood direct made self) := by
  unfold FnLift.init_y_nil_loop.body
  refine holds_ite (fun _ => ?_) (fun _ => holds_ok id)
  refine holds_ite (fun _ => ?_) (fun _ => holds_ok id)
  refine holds_bind_mid (new_val self ssa.ValType.Term) fun ⟨d, s1⟩ _ =>
    holds_bind_mid (emit s1 (ssa.SsaInstr.ConstNil d) (by trivial)) fun s2 _ =>
      holds_bind fun _ _ _ => holds_bind fun _ _ _ =>
        holds_bind fun _ _ _ => holds_bind fun _ _ _ => holds_ok id

theorem init_y_nil_loop (self : FnLift) (n : U32) (y : U32) :
    Holds direct made (FnLift.init_y_nil_loop self n y) (DGood direct made) (DGood direct made self) := by
  unfold FnLift.init_y_nil_loop
  refine holds_loop (cursor := fun (cursor : FnLift × U32) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1⟩
  exact init_y_nil_loop.body n x0 x1

theorem init_y_nil (self : FnLift) (n : U32) :
    Holds direct made (FnLift.init_y_nil self n) (DGood direct made) (DGood direct made self) := by
  unfold FnLift.init_y_nil
  exact init_y_nil_loop self n 0#u32

theorem kill_y_loop.body (self : FnLift) (y : U32) :
    Holds direct made (FnLift.kill_y_loop.body self y)
      (flowGood (fun cursor => DGood direct made cursor.1) (stackLoopGood direct made)) (DGood direct made self) := by
  unfold FnLift.kill_y_loop.body
  direct_effects

theorem kill_y_loop (self : FnLift) (y : U32) :
    Holds direct made (FnLift.kill_y_loop self y) (stackLoopGood direct made) (DGood direct made self) := by
  unfold FnLift.kill_y_loop
  refine holds_loop (cursor := fun (cursor : FnLift × U32) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1⟩
  exact kill_y_loop.body x0 x1

theorem kill_y (self : FnLift) :
    Holds direct made (FnLift.kill_y self) (DGood direct made) (DGood direct made self) := by
  unfold FnLift.kill_y
  refine holds_bind_mid (kill_y_loop self 0#u32) fun out _ => ?_
  rcases out with ⟨v, i, fi, i1, i2, i3, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, o, v12⟩
  exact holds_ok id

theorem lift_init_yregs_loop.body (s : Slice String) (a : Array U32 7#usize) (bm : beam.BeamModule)
    (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (idx : Usize) (l : Slice beam.BeamArg) (self : FnLift)
    (k : Usize) :
    Holds direct made (FnLift.lift_init_yregs_loop.body s a bm mc s1 idx l self k)
      (flowGood (fun cursor => DGood direct made cursor.1) (fun out => DGood direct made out.2))
      (DGood direct made self) := by
  unfold FnLift.lift_init_yregs_loop.body
  refine holds_ite (fun _ => ?_) (fun _ => holds_ok id)
  refine holds_bind_mid (new_val self ssa.ValType.Term) fun ⟨d, s1'⟩ _ =>
    holds_bind_mid (emit s1' (ssa.SsaInstr.ConstNil d) (by trivial)) fun s2 _ =>
      holds_bind fun _ ba _ =>
        holds_bind_mid (write s2 { atoms := s, extra := a, m := bm, mc := mc, lits := s1 } ba d idx)
          fun ⟨r, s3⟩ _ => ?_
  intro ok3 out run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    exact ok3
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    exact ok3

theorem lift_init_yregs_loop (self : FnLift) (s : Slice String) (a : Array U32 7#usize)
    (bm : beam.BeamModule) (mc : ssa.program.ModCtx) (s1 : Slice ssa.LitNode) (idx : Usize)
    (l : Slice beam.BeamArg) (k : Usize) :
    Holds direct made (FnLift.lift_init_yregs_loop self s a bm mc s1 idx l k)
      (fun out => DGood direct made out.2) (DGood direct made self) := by
  unfold FnLift.lift_init_yregs_loop
  refine holds_loop (cursor := fun (cursor : FnLift × Usize) => DGood direct made cursor.1) ?_
  rintro ⟨x0, x1⟩
  exact lift_init_yregs_loop.body s a bm mc s1 idx l x0 x1

theorem lift_init_yregs (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (idx : Usize) :
    Holds direct made (FnLift.lift_init_yregs self input a idx) (fun out => DGood direct made out.2)
      (DGood direct made self) := by
  unfold FnLift.lift_init_yregs
  direct_effects

end Worker

end BeamcProofs.Sim.BeamToSsa.LiftNarrowRows
