import BeamcProofs.Sim.BeamToSsa.LiftF0Compact
import BeamcProofs.Sim.BeamToSsa.LiftF0Split
import BeamcProofs.Sim.BeamToSsa.LiftAdmit
import BeamcProofs.Opt.Extracted.LiftCompare
import BeamcProofs.Sim.BeamToSsa.LiftSwitchKeys

/-! The lifter's emitters on instructions of the F0 fragment: they append only
F0 rows, write only `Return`, tail-call, `Raise` (at `func_info`) or jump
terminators, and leave the block numbering and boundaries alone. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Emit F0TermOk RowsOk)

open Lean Meta Elab Tactic in
/-- Evaluate an opcode matcher in a hypothesis once the opcode is a literal. -/
scoped elab "reduce_at " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "expected an equation"
  let reduced ← withTransparency .default <| whnfCore lhs
  replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq decl.fvarId (← mkEq reduced rhs)]

/-! ## The fragment -/

/-! The fragment is the admission table `LiftAdmit.admittedSpecs` (`LiftAdmit.Admitted`); the
operand predicates `F0Src` / `F0Arg` are defined there. -/

open BeamcProofs.Sim.BeamToSsa.LiftAdmit

/-- What the module's direct calls tell of the callees they reach: the call the lifter
builds from a site's operands meets `direct`.
* `call_ext` / `call_ext_last` / `call_ext_only` (7 / 8 / 78, `lift_named_call`): count `uval a₀` cast to `u32`, callee
  `mc.imports[uval a₁]`, arguments `x_args`;
* `call` / `call_last` / `call_only` (4 / 5 / 6): count `uval a₀` cast to `u32`, callee the
  function the label `label_of a₁` enters (`local_callee`), arguments `x_args`.

And what its closure creations tell of the functions they close over: `make_fun3` (171) builds a
`MakeFun` of the function the label of the FunT entry `m.funs[uval a₀]` enters (`local_callee`),
capturing one value per element of its list operand `a₂`, and meets `made`.

Any input meets it for `fun _ _ => True`. -/
def CallsDirect (direct made : ssa.FuncId → Nat → Prop) (input : LiftInput) : Prop :=
  (∀ ins ∈ input.m.code.val, (ins.opcode = 7#u16 ∨ ins.opcode = 8#u16 ∨ ins.opcode = 78#u16) →
    ∀ (a0 a1 : beam.BeamArg) (n k : U64) (c : ssa.FuncId) (st : FnLift) (idx : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      ins.args.val[0]? = some a0 → ssa.lift.uval a0 = ok n →
      ins.args.val[1]? = some a1 → ssa.lift.uval a1 = ok k →
      input.mc.imports.val[(UScalar.cast .Usize k).val]? = some (.Direct c) →
      FnLift.x_args st input (UScalar.cast .U32 n) idx = ok (.Ok args) → direct c args.val.length) ∧
  (∀ ins ∈ input.m.code.val, (ins.opcode = 4#u16 ∨ ins.opcode = 5#u16 ∨ ins.opcode = 6#u16) →
    ∀ (a0 a1 : beam.BeamArg) (n : U64) (l : U32) (c : ssa.FuncId) (st : FnLift) (idx : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      ins.args.val[0]? = some a0 → ssa.lift.uval a0 = ok n →
      ins.args.val[1]? = some a1 → ssa.lift.label_of a1 = ok l →
      FnLift.local_callee st input l idx = ok (.Ok c) →
      FnLift.x_args st input (UScalar.cast .U32 n) idx = ok (.Ok args) → direct c args.val.length) ∧
  (∀ ins ∈ input.m.code.val, ins.opcode = 171#u16 →
    ∀ (a0 : beam.BeamArg) (i : U64) (fe : beam.FunEntry) (c : ssa.FuncId) (st : FnLift) (idx : Usize)
      (l : alloc.vec.Vec beam.BeamArg),
      ins.args.val[0]? = some a0 → ssa.lift.uval a0 = ok i →
      input.m.funs.val[(UScalar.cast .Usize i).val]? = some fe →
      FnLift.local_callee st input fe.label idx = ok (.Ok c) →
      ins.args.val[2]? = some (.List l) → made c l.val.length)

theorem callsDirect_true (input : LiftInput) : CallsDirect (fun _ _ => True) (fun _ _ => True) input :=
  ⟨by intros; trivial, by intros; trivial, by intros; trivial⟩

/-! ## The emitter state -/

variable {direct made : ssa.FuncId → Nat → Prop}

/-- Every row is an F0 row (`RowsOk` reads the whole block list, blocks a step appends included),
and there are at least `rows` rows: blocks are only appended (`new_block`). The block-id bound is
not kept here; it comes once, at the end of `lift_function`, from `ids_fit_u32`. -/
def Good (direct made : ssa.FuncId → Nat → Prop) (avoid rows : Nat) (s : FnLift) : Prop := RowsOk direct made avoid s.blocks.val ∧ rows ≤ s.blocks.val.length

/-- The block numbering and boundaries. -/
def Frame (s t : FnLift) : Prop :=
  t.ssa_of = s.ssa_of ∧ t.bstart = s.bstart ∧ t.bend = s.bend ∧ t.label_block = s.label_block ∧ t.fi = s.fi

theorem Frame.refl (s : FnLift) : Frame s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Frame.trans {s t u : FnLift} (first : Frame s t) (second : Frame t u) : Frame s u :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.1.trans first.2.2.1,
    second.2.2.2.1.trans first.2.2.2.1, second.2.2.2.2.trans first.2.2.2.2⟩

/-- A step that keeps the rows good, the frame and the cursor. -/
def Steps (direct made : ssa.FuncId → Nat → Prop) (avoid rows : Nat) (s t : FnLift) : Prop := Good direct made avoid rows t ∧ Frame s t ∧ t.cur = s.cur

theorem Steps.refl {avoid rows : Nat} {s : FnLift} (good : Good direct made avoid rows s) : Steps direct made avoid rows s s :=
  ⟨good, Frame.refl s, rfl⟩

theorem Steps.trans {avoid rows : Nat} {s t u : FnLift} (first : Steps direct made avoid rows s t)
    (second : Steps direct made avoid rows t u) : Steps direct made avoid rows s u :=
  ⟨second.1, first.2.1.trans second.2.1, second.2.2.trans first.2.2⟩

theorem rows_set_instrs {avoid : Nat} {l : List ssa.SsaBlock} {i : Nat} {row next : ssa.SsaBlock}
    (rows : RowsOk direct made avoid l) (found : l[i]? = some row) (instrs : ∀ ins ∈ next.instrs.val, F0Emit direct made ins)
    (term : next.term = row.term) : RowsOk direct made avoid (l.set i next) := by
  intro k blk atK
  by_cases same : k = i
  · subst same
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_set_self inside] at atK
    obtain rfl := Option.some.inj atK
    exact ⟨instrs, term ▸ (rows k row found).2⟩
  · rw [List.getElem?_set_ne (Ne.symm same)] at atK
    exact rows k blk atK

theorem rows_set_term {avoid : Nat} {l : List ssa.SsaBlock} {i : Nat} {row : ssa.SsaBlock} {t : ssa.SsaTerm}
    (rows : RowsOk direct made avoid l) (found : l[i]? = some row) (allowed : F0TermOk direct avoid i t) :
    RowsOk direct made avoid (l.set i { row with term := t }) := by
  intro k blk atK
  by_cases same : k = i
  · subst same
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_set_self inside] at atK
    obtain rfl := Option.some.inj atK
    exact ⟨(rows k row found).1, allowed⟩
  · rw [List.getElem?_set_ne (Ne.symm same)] at atK
    exact rows k blk atK

/-! ## Emitters -/

theorem emit_f0 {avoid rows : Nat} (s : FnLift) (ins : ssa.SsaInstr) (shape : F0Emit direct made ins)
    (good : Good direct made avoid rows s) : Post (FnLift.emit s ins) (fun out => Steps direct made avoid rows s out) := by
  intro out run
  unfold FnLift.emit at run
  split at run
  · obtain rfl := Result.ok_injective run
    exact Steps.refl good
  · simp only [lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, rfl, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    refine ⟨⟨?_, ?_⟩, Frame.refl _ |>.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · change RowsOk direct made avoid (s.blocks.set _ _).val
      rw [alloc.vec.Vec.set_val_eq]
      refine rows_set_instrs good.1 (List.getElem?_eq_getElem inside) ?_ rfl
      intro x member
      change x ∈ v.val at member
      rw [push_ok _ _ _ pushed] at member
      rcases List.mem_append.mp member with old | new
      · exact (good.1 _ _ (List.getElem?_eq_getElem inside)).1 x old
      · obtain rfl := List.mem_singleton.mp new
        exact shape
    · change rows ≤ (s.blocks.set _ _).val.length
      simp [alloc.vec.Vec.set_val_eq, good.2]

/-- A terminator written by index (`trampoline`, `exc_edge`: `blocks[t].term`), not through the
cursor: the rows stay good where the terminator is allowed at that index. -/
theorem rows_set_term_at {avoid rows : Nat} (s : FnLift) (i : Usize) {sb : ssa.SsaBlock}
    {back : ssa.SsaBlock → alloc.vec.Vec ssa.SsaBlock} (good : Good direct made avoid rows s)
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) s.blocks i = ok (sb, back))
    (term : ssa.SsaTerm) (allowed : F0TermOk direct avoid i.val term) :
    Steps direct made avoid rows s { s with blocks := back { sb with term := term } } := by
  obtain ⟨inside, rfl, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ run
  refine ⟨⟨?_, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · change RowsOk direct made avoid (s.blocks.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    exact rows_set_term good.1 (List.getElem?_eq_getElem inside) allowed
  · change rows ≤ (s.blocks.set _ _).val.length
    simp [alloc.vec.Vec.set_val_eq, good.2]

/-- `new_block` appends an empty `Unreachable` block, an F0 row (no instruction, `F0TermOk` of
`Unreachable` holds): the rows stay good, the frame and the cursor are kept. No claim on the id
(the `u32` cast of the length wraps; the bound comes at the end of `lift_function`). -/
theorem new_block_good {avoid rows : Nat} (s : FnLift) (good : Good direct made avoid rows s) :
    Post (FnLift.new_block s) (fun out => Steps direct made avoid rows s out.2 ∧
      out.2.blocks.val = s.blocks.val ++
        [{ id := out.1, params := alloc.vec.Vec.new _, instrs := alloc.vec.Vec.new _, term := .Unreachable }]) := by
  rintro ⟨id, after⟩ run
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have appended := push_ok _ _ _ pushed
  refine ⟨⟨⟨?_, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, appended⟩
  · change RowsOk direct made avoid v.val
    rw [appended]
    intro k blk atK
    by_cases lt : k < s.blocks.val.length
    · rw [List.getElem?_append_left lt] at atK
      exact good.1 k blk atK
    · rw [List.getElem?_append_right (by omega)] at atK
      have small : k - s.blocks.val.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp atK).1
        simp only [List.length_singleton] at this
        omega
      rw [small] at atK
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atK
      subst atK
      exact ⟨fun x member => (by change x ∈ ([] : List ssa.SsaInstr) at member; cases member), trivial⟩
  · change rows ≤ v.val.length
    rw [appended]
    simp only [List.length_append, List.length_singleton]
    have := good.2
    omega

theorem new_val_shape (s : FnLift) (t : ssa.ValType) :
    Post (FnLift.new_val s t) (fun out => out.2 = { s with val_types := out.2.val_types }) := by
  rintro ⟨id, after⟩ run
  unfold FnLift.new_val at run
  obtain ⟨types, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rfl

theorem new_val_steps {avoid rows : Nat} (s : FnLift) (t : ssa.ValType) (good : Good direct made avoid rows s) :
    Post (FnLift.new_val s t) (fun out => Steps direct made avoid rows s out.2) := by
  intro out run
  rw [new_val_shape s t out run]
  exact ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The constants the F0 emitters write: every constant row is an F0 row (a module literal's
`ConstLiteral` too, since the literal-move switch). -/
def F0Const : ssa.lift.TermConstant → Prop
  | _ => True

theorem emit_constant_f0 {avoid rows : Nat} (s : FnLift) (c : ssa.lift.TermConstant) (shape : F0Const c)
    (good : Good direct made avoid rows s) : Post (FnLift.emit_constant s c) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨d, after⟩ run
  unfold FnLift.emit_constant at run
  obtain ⟨⟨d', s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := new_val_steps s _ good _ valRun
  obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have row : F0Emit direct made si := by
    cases c <;> simp only [ssa.lift.constant_instr] at siRun <;> simp only [F0Const] at shape
    all_goals (obtain rfl := Result.ok_injective siRun; trivial)
  obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact first.trans (emit_f0 s1 si row first.1 _ emitRun)

theorem const_atom_g_f0 {avoid rows : Nat} (s : FnLift) (g : U32) (good : Good direct made avoid rows s) :
    Post (FnLift.const_atom_g s g) (fun out => Steps direct made avoid rows s out.2) := by
  unfold FnLift.const_atom_g
  exact emit_constant_f0 s (.Atom g) (by simp [F0Const]) good

theorem const_small_f0 {avoid rows : Nat} (s : FnLift) (v : I64) (fits : ssa.program.small_fits v = ok true)
    (good : Good direct made avoid rows s) : Post (FnLift.const_small s v) (fun out => Steps direct made avoid rows s out.2) := by
  intro out run
  unfold FnLift.const_small at run
  rw [fits, bind_ok] at run
  exact emit_constant_f0 s (.Small v) (by simp [F0Const]) good _ run

/-- `const_small` on any value: a small constant row, or a pushed literal node and its
`ConstLiteral` row. Either way the rows stay good, the frame and the cursor are kept. -/
theorem const_small_steps {avoid rows : Nat} (s : FnLift) (v : I64) (good : Good direct made avoid rows s) :
    Post (FnLift.const_small s v) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨d, after⟩ run
  unfold FnLift.const_small at run
  obtain ⟨fits, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · exact emit_constant_f0 s (.Small v) trivial good _ run
  · obtain ⟨node, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨lit, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first : Steps direct made avoid rows s s1 := by
      unfold FnLift.push_lit at litRun
      obtain ⟨nodes, _, litRun⟩ := (bind_eq_ok _ _ _).mp litRun
      obtain ⟨_, _, litRun⟩ := (bind_eq_ok _ _ _).mp litRun
      simp only [lift, bind_ok] at litRun
      obtain ⟨_, _, litRun⟩ := (bind_eq_ok _ _ _).mp litRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective litRun)
      exact ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    exact first.trans (emit_constant_f0 s1 _ trivial first.1 _ run)

theorem push_lit_steps {avoid rows : Nat} (s : FnLift) (n : ssa.LitNode) (good : Good direct made avoid rows s) :
    Post (FnLift.push_lit s n) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨i, after⟩ run
  unfold FnLift.push_lit at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Reading any operand appends at most one constant row. -/
theorem read_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : beam.BeamArg) (at' : Usize)
    (good : Good direct made avoid rows s) :
    Post (FnLift.read s input a at') (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.read at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | some r =>
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact Steps.refl good
  | none =>
    cases a <;> reduce_at run
    case LiteralInt v =>
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_steps s _ good _ valRun
    case Char c =>
      simp only [lift, bind_ok] at run
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_small_steps s _ good _ valRun
    case Unsigned v =>
      simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact Steps.refl good
      · obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact const_small_steps s _ good _ valRun
    case Atom i =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact const_atom_g_f0 s _ good _ valRun
    case Nil =>
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_f0 s _ trivial good _ valRun
    case LiteralRef i =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact emit_constant_f0 s _ trivial good _ valRun
    case BigInt bytes =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have first := push_lit_steps s _ good _ litRun
      exact first.trans (emit_constant_f0 s1 _ trivial first.1 _ valRun)
    case FloatBits b =>
      obtain ⟨⟨_, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have first := push_lit_steps s _ good _ litRun
      exact first.trans (emit_constant_f0 s1 _ trivial first.1 _ valRun)
    -- not a source: an error, the state unchanged
    all_goals
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact Steps.refl good

theorem read_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : beam.BeamArg) (at' : Usize)
    (_ : F0Src a) (good : Good direct made avoid rows s) :
    Post (FnLift.read s input a at') (fun out => Steps direct made avoid rows s out.2) :=
  read_steps s input a at' good

theorem write_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : beam.BeamArg) (v : ssa.ValId)
    (at' : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.write s input a v at') (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.write at run
  obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact Steps.refl good
  | some r =>
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem call_target_f0 {avoid rows : Nat} (s : FnLift) (c : ssa.program.Callee) (good : Good direct made avoid rows s) :
    Post (FnLift.call_target s c) (fun out => Steps direct made avoid rows s out.2 ∧ ∀ f, out.1 ≠ .Closure f) := by
  intro out run
  unfold FnLift.call_target at run
  cases c with
  | Direct _ =>
    obtain rfl := Result.ok_injective run
    exact ⟨Steps.refl good, fun _ => nofun⟩
  | Bif _ _ =>
    obtain rfl := Result.ok_injective run
    exact ⟨Steps.refl good, fun _ => nofun⟩
  | Apply _ _ =>
    obtain ⟨⟨_, s1⟩, firstRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := const_atom_g_f0 s _ good _ firstRun
    obtain ⟨⟨_, s2⟩, secondRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := const_atom_g_f0 s1 _ first.1 _ secondRun
    obtain rfl := Result.ok_injective run
    exact ⟨first.trans second, fun _ => nofun⟩

/-! ## Terminators -/

theorem terminate_f0 {avoid : Nat} (blocks : Slice ssa.SsaBlock) (cur : Option U32) (t : ssa.SsaTerm)
    (rows : RowsOk direct made avoid blocks.val) (allowed : ∀ c, cur = some c → F0TermOk direct avoid c.val t) :
    Post (ssa.lift.terminate_block blocks cur t)
      (fun out => RowsOk direct made avoid out.1.val ∧ out.1.val.length = blocks.val.length ∧ out.2 = none) := by
  rintro ⟨out, o⟩ run
  cases cur with
  | none =>
    simp only [ssa.lift.terminate_block] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rows, rfl, rfl⟩
  | some c =>
    by_cases inside : c.val < blocks.val.length
    · obtain ⟨actual, done, shape⟩ := BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec blocks c t inside
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans run))
      refine ⟨?_, by simp [shape], rfl⟩
      rw [shape]
      exact rows_set_term rows (List.getElem?_eq_getElem inside) (allowed c rfl)
    · simp only [ssa.lift.terminate_block, lift, bind_ok] at run
      obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp run
      unfold Slice.index_mut_usize at read
      obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
      rw [BeamcProofs.Ssa.cast_usize] at bound
      exact (inside bound).elim

/-- Closing the open row with an allowed terminator keeps the rows good and the frame. -/
theorem close_steps {avoid rows : Nat} {s : FnLift} {s1 : Slice ssa.SsaBlock} {o : Option U32}
    (good : Good direct made avoid rows s) (t : ssa.SsaTerm) (allowed : ∀ c, s.cur = some c → F0TermOk direct avoid c.val t)
    (run : ssa.lift.terminate_block (alloc.vec.Vec.deref_mut s.blocks).1 s.cur t = ok (s1, o)) :
    Good direct made avoid rows { s with blocks := (alloc.vec.Vec.deref_mut s.blocks).2 s1, cur := o } ∧ o = none := by
  obtain ⟨rowsOk, len, closed⟩ := terminate_f0 _ _ t good.1 allowed _ run
  refine ⟨⟨rowsOk, ?_⟩, closed⟩
  change rows ≤ s1.val.length
  rw [len]
  exact good.2

/-! ## Instructions -/

set_option hygiene false in
/-- After a step to `s1`, the rest of an arm only forwards the status. -/
scoped macro "forward_state" : tactic => `(tactic| (
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases r with _ | _
  all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
  all_goals obtain rfl := Result.ok_injective cfRun
  all_goals reduce_at run
  on_goal 2 => obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)))

theorem lift_metadata_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize) (opIs : op = 1#u16 ∨ op = 153#u16) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_metadata s input a op idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_metadata at run
  rcases opIs with rfl | rfl
  · reduce_at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact Steps.refl good
  · reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · dsimp only at run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨s1, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact emit_f0 s _ (by trivial) good _ emitRun
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact Steps.refl good
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact Steps.refl good
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact Steps.refl good

/-- What an instruction step leaves: good rows, the frame, and a cursor that stays, is closed,
or points at some block in range (that it is a block this step created is derived where it is
used, from the end-of-function bound: `new_block` numbers by a wrapping `len as u32`). -/
def Lifted (direct made : ssa.FuncId → Nat → Prop) (avoid rows : Nat) (s t : FnLift) : Prop :=
  Good direct made avoid rows t ∧ Frame s t ∧
    (t.cur = none ∨ t.cur = s.cur ∨ ∃ c, t.cur = some c ∧ c.val < t.blocks.val.length)

theorem Steps.lifted {avoid rows : Nat} {s t : FnLift} (step : Steps direct made avoid rows s t) : Lifted direct made avoid rows s t :=
  ⟨step.1, step.2.1, .inr (.inl step.2.2)⟩

/-- A direct call target comes from an import that resolves to that function. -/
theorem call_target_direct {s after : FnLift} {c : ssa.program.Callee} {fid : ssa.FuncId}
    (run : FnLift.call_target s c = ok (ssa.lift.CallTarget.Direct fid, after)) : c = .Direct fid := by
  unfold FnLift.call_target at run
  cases c with
  | Direct g =>
    have e := (Prod.mk.inj (Result.ok_injective run)).1
    cases e; rfl
  | Bif _ _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Apply _ _ =>
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective run)).1

/-- The callee `import` reads is the module's import row at the operand's index. -/
theorem import_row {s : FnLift} {input : LiftInput} {a : beam.BeamArg} {c : ssa.program.Callee}
    (run : FnLift.import s input a = ok c) :
    ∃ k, ssa.lift.uval a = ok k ∧ input.mc.imports.val[(UScalar.cast .Usize k).val]? = some c := by
  unfold FnLift.import at run
  obtain ⟨k, kRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨k', k'Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl : UScalar.cast .Usize k = k' := Result.ok_injective k'Run
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ run
  exact ⟨k, kRun, by rw [found]; exact List.getElem?_eq_getElem inside⟩

/-- The operand `index_usize` reads. -/
theorem operand_at {a : Slice beam.BeamArg} {i : Usize} {x : beam.BeamArg} (run : Slice.index_usize a i = ok x) :
    a.val[i.val]? = some x := by
  obtain ⟨inside, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ run
  rw [e]; exact List.getElem?_eq_getElem inside

theorem lift_named_call_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (idx : Usize) (opIs : op = 8#u16 ∨ op = 78#u16) (good : Good direct made avoid rows s)
    (calls : ∀ (a0 a1 : beam.BeamArg) (n k : U64) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.uval a1 = ok k →
      input.mc.imports.val[(UScalar.cast .Usize k).val]? = some (.Direct c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    Post (FnLift.lift_named_call s input a op idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_named_call at run
  rcases opIs with rfl | rfl
  all_goals
    reduce_at run
    -- refused while a handler is open
    obtain ⟨empty, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases empty
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (Steps.refl good).lifted
    simp only [↓reduceIte] at run
    obtain ⟨a0, a0Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n32, n32Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨r, xRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Ok args =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at run
      obtain ⟨a1, a1Run, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨c, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨target, s1⟩, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨step, notClosure⟩ := call_target_f0 s c good _ targetRun
      simp only [lift, bind_ok] at run
      obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      unfold ssa.lift.finish_tail_call at finRun
      obtain ⟨term, termRun, finRun⟩ := (bind_eq_ok _ _ _).mp finRun
      have allowed : ∀ cur, s1.cur = some cur → F0TermOk direct avoid cur.val term := by
        intro cur _
        cases target with
        | Direct fid =>
          obtain rfl := Result.ok_injective termRun
          obtain rfl := call_target_direct targetRun
          obtain ⟨k, kRun, imported⟩ := import_row cRun
          obtain rfl : UScalar.cast .U32 n = n32 := Result.ok_injective n32Run
          have at0 : a.val[0]? = some a0 := by simpa using operand_at a0Run
          have at1 : a.val[1]? = some a1 := by simpa using operand_at a1Run
          exact calls a0 a1 n k fid s idx args at0 nRun at1 kRun imported xRun
        | Import _ _ => obtain rfl := Result.ok_injective termRun; trivial
        | Apply _ _ => obtain rfl := Result.ok_injective termRun; trivial
        | Closure f => exact absurd rfl (notClosure f)
      obtain ⟨goodOut, closed⟩ := close_steps step.1 term allowed finRun
      exact ⟨goodOut, step.2.1.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl closed⟩
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (Steps.refl good).lifted

/-- A local tail call (`call_last` 5 / `call_only` 6) closes the open row with a direct tail call to
the function its label enters, which meets `direct`. -/
theorem lift_local_tail_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (isLocal : op = 5#u16 ∨ op = 6#u16) (idx : Usize) (good : Good direct made avoid rows s)
    (calls : ∀ (a0 a1 : beam.BeamArg) (n : U64) (l : U32) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.label_of a1 = ok l →
      FnLift.local_callee st input l j = ok (.Ok c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    Post (FnLift.lift_named_call s input a op idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_named_call at run
  rcases isLocal with rfl | rfl <;> reduce_at run <;>
  · obtain ⟨empty, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases empty
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (Steps.refl good).lifted
    simp only [↓reduceIte] at run
    obtain ⟨a0, a0Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n32, n32Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨a1, a1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨l, lRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨r, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (Steps.refl good).lifted
    | Ok c =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at run
      obtain ⟨r1, xRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        reduce_at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact (Steps.refl good).lifted
      | Ok args =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        reduce_at run
        simp only [lift, bind_ok] at run
        obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        unfold ssa.lift.finish_tail_call at finRun
        obtain ⟨term, termRun, finRun⟩ := (bind_eq_ok _ _ _).mp finRun
        obtain rfl := Result.ok_injective termRun
        have at0 : a.val[0]? = some a0 := by
          obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0Run
          rw [e]; simp
        have at1 : a.val[1]? = some a1 := by
          obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a1Run
          rw [e]; simp
        obtain rfl : UScalar.cast .U32 n = n32 := Result.ok_injective n32Run
        have allowed : ∀ cur, s.cur = some cur → F0TermOk direct avoid cur.val (.TailCallDirect c args) :=
          fun _ _ => calls a0 a1 n l c s idx args at0 nRun at1 lRun cRun xRun
        obtain ⟨goodOut, closed⟩ := close_steps good _ allowed finRun
        exact ⟨goodOut, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl closed⟩

/-- `exc_edge` with no handler open gives no edge and leaves the state. -/
theorem exc_edge_empty (s : FnLift) (input : LiftInput) (idx : Usize) (empty : s.hstack.val = []) :
    FnLift.exc_edge s input idx = ok (.Ok none, s) := by
  unfold FnLift.exc_edge
  have isEmpty : alloc.vec.Vec.is_empty s.hstack = ok true := by
    simp [alloc.vec.Vec.is_empty, empty]
  rw [isEmpty, bind_ok]
  rfl

/-- **A local non-tail call (`call`, 4)** with no handler open: `CallDirect [d] callee args none`
on the open row, a fresh result value, the x bank clobbered. -/
theorem lift_local_call_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) (noHandler : s.hstack.val = [])
    (calls : ∀ (a0 a1 : beam.BeamArg) (n : U64) (l : U32) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.label_of a1 = ok l →
      FnLift.local_callee st input l j = ok (.Ok c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    Post (FnLift.lift_named_call s input a 4#u16 idx)
      (fun out => Lifted direct made avoid rows s out.2 ∧ out.2.hstack = s.hstack) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_named_call at run
  reduce_at run
  obtain ⟨a0, a0Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n32, n32Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a1, a1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨l, lRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨(Steps.refl good).lifted, rfl⟩
  | Ok c =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨r1, xRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨(Steps.refl good).lifted, rfl⟩
    | Ok args =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      rw [exc_edge_empty s input idx noHandler, bind_ok] at run
      obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
      obtain rfl := Result.ok_injective cf2Run
      reduce_at run
      obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have first := new_val_steps s _ good _ valRun
      have valShape := new_val_shape s _ _ valRun
      obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
      unfold ssa.lift.call_instr at siRun
      obtain ⟨dsts, pushed, siRun⟩ := (bind_eq_ok _ _ _).mp siRun
      obtain rfl := Result.ok_injective siRun
      have at0 : a.val[0]? = some a0 := by
        obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0Run
        rw [e]; simp
      have at1 : a.val[1]? = some a1 := by
        obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a1Run
        rw [e]; simp
      have n32Eq : UScalar.cast .U32 n = n32 := Result.ok_injective n32Run
      have row : F0Emit direct made (.CallDirect dsts c args none) := by
        refine ⟨?_, calls a0 a1 n l c s idx args at0 nRun at1 lRun cRun (by rw [n32Eq]; exact xRun)⟩
        have := push_ok _ _ _ pushed
        simp [this, alloc.vec.Vec.with_capacity]
      obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have second := emit_f0 s2 _ row first.1 _ emitRun
      obtain ⟨s4, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨clobShape, _⟩ := LiftFrame.clobber_x_fields clobRun
      obtain ⟨⟨_, back⟩, slot, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have emitShape : s3 = { s2 with blocks := s3.blocks } := by
        unfold FnLift.emit at emitRun
        split at emitRun
        · obtain rfl := Result.ok_injective emitRun; rfl
        · simp only [lift, bind_ok] at emitRun
          obtain ⟨_, _, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
          obtain ⟨_, _, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
          obtain rfl := Result.ok_injective emitRun; rfl
      have steps := first.trans second
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [clobShape]
        exact steps.1
      · rw [clobShape]
        exact steps.2.1
      · refine .inr (.inl ?_)
        rw [clobShape]
        exact steps.2.2
      · rw [clobShape]
        change s3.hstack = s.hstack
        have v : s2 = { s with val_types := s2.val_types } := valShape
        rw [emitShape, v]

/-- **A remote non-tail call (`call_ext`, 7)** with no handler open: a `CallDirect`, `CallBif` or
`CallApply` row with no exception edge on the open row, a fresh result value, the x bank clobbered. -/
theorem lift_ext_call_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) (noHandler : s.hstack.val = [])
    (calls : ∀ (a0 a1 : beam.BeamArg) (n k : U64) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.uval a1 = ok k →
      input.mc.imports.val[(UScalar.cast .Usize k).val]? = some (.Direct c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    Post (FnLift.lift_named_call s input a 7#u16 idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_named_call at run
  reduce_at run
  obtain ⟨a0, a0Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n32, n32Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, xRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Steps.refl good).lifted
  | Ok args =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    rw [exc_edge_empty s input idx noHandler, bind_ok] at run
    obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
    obtain rfl := Result.ok_injective cf1Run
    reduce_at run
    obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have first := new_val_steps s _ good _ valRun
    obtain ⟨a1, a1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨c, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨target, s3⟩, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨targetStep, notClosure⟩ := call_target_f0 s2 c first.1 _ targetRun
    have second := first.trans targetStep
    obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have row : F0Emit direct made si := by
      unfold ssa.lift.call_instr at siRun
      cases target with
      | Direct fid =>
        obtain ⟨dsts, pushed, siRun⟩ := (bind_eq_ok _ _ _).mp siRun
        obtain rfl := Result.ok_injective siRun
        obtain rfl := call_target_direct targetRun
        obtain ⟨k, kRun, imported⟩ := import_row cRun
        obtain rfl : UScalar.cast .U32 n = n32 := Result.ok_injective n32Run
        have at0 : a.val[0]? = some a0 := by simpa using operand_at a0Run
        have at1 : a.val[1]? = some a1 := by simpa using operand_at a1Run
        refine ⟨?_, calls a0 a1 n k fid s idx args at0 nRun at1 kRun imported xRun⟩
        have := push_ok _ _ _ pushed
        simp [this, alloc.vec.Vec.with_capacity]
      | Import _ _ => obtain rfl := Result.ok_injective siRun; trivial
      | Apply _ _ => obtain rfl := Result.ok_injective siRun; trivial
      | Closure f => exact absurd rfl (notClosure f)
    obtain ⟨s4, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have steps := second.trans (emit_f0 s3 _ row second.1 _ emitRun)
    obtain ⟨s5, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨clobShape, _⟩ := LiftFrame.clobber_x_fields clobRun
    obtain ⟨⟨_, back⟩, slot, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨?_, ?_, .inr (.inl ?_)⟩
    · rw [clobShape]
      exact steps.1
    · rw [clobShape]
      exact steps.2.1
    · rw [clobShape]
      exact steps.2.2

/-! ### Closures (`make_fun3` 171, `call_fun` 75, `call_fun2` 178) -/

theorem emit_shape (s : FnLift) (ins : ssa.SsaInstr) :
    Post (FnLift.emit s ins) (fun out => out = { s with blocks := out.blocks }) := by
  intro out run
  unfold FnLift.emit at run
  split at run
  · obtain rfl := Result.ok_injective run; rfl
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run; rfl

theorem emit_constant_hstack (s : FnLift) (c : ssa.lift.TermConstant) :
    Post (FnLift.emit_constant s c) (fun out => out.2.hstack = s.hstack) := by
  rintro ⟨d, after⟩ run
  unfold FnLift.emit_constant at run
  obtain ⟨⟨d', s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first : s1 = { s with val_types := s1.val_types } := new_val_shape s _ _ valRun
  obtain ⟨si, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have second : s2 = { s1 with blocks := s2.blocks } := emit_shape s1 si s2 emitRun
  have h2 : s2.hstack = s1.hstack := by rw [second]
  have h1 : s1.hstack = s.hstack := by rw [first]
  exact h2.trans h1

/-- Reading an F0 source leaves the handler stack. -/
theorem read_hstack (s : FnLift) (input : LiftInput) (a : beam.BeamArg) (at' : Usize) (src : F0Src a) :
    Post (FnLift.read s input a at') (fun out => out.2.hstack = s.hstack) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.read at run
  cases a <;> simp only [F0Src] at src
  · -- LiteralInt
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨⟨vi, s1⟩, smallRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold FnLift.const_small at smallRun
    rw [src, bind_ok] at smallRun
    exact emit_constant_hstack s _ _ smallRun
  · -- Atom
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨vi, s1⟩, atomRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold FnLift.const_atom_g at atomRun
    exact emit_constant_hstack s _ _ atomRun
  · -- XReg
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  · -- YReg: a register read emits nothing
    obtain ⟨o, ho, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [FnLift.rid] at ho
    obtain ⟨i, _, ho⟩ := (bind_eq_ok _ _ _).mp ho
    obtain rfl := (Result.ok_injective ho).symm
    simp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  · -- LiteralRef: the constant row of the module literal (main's literal move)
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨vi, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact emit_constant_hstack s _ _ litRun
  · -- Nil
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨⟨vi, s1⟩, nilRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact emit_constant_hstack s _ _ nilRun

/-- Reading a list of operands (`put_tuple2`'s elements) keeps the rows good and the frame. -/
theorem read_list_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (at' : Usize)
    (good : Good direct made avoid rows s) :
    Post (FnLift.read_list s input l at') (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.read_list FnLift.read_list_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : FnLift × alloc.vec.Vec ssa.ValId × Usize => Steps direct made avoid rows s state.1)
    (fun out : (core.result.Result (alloc.vec.Vec ssa.ValId) CompileError) × FnLift =>
      Steps direct made avoid rows s out.2) ?_ ?_ _ _ (Steps.refl good) run
  · rintro ⟨cur, v, k⟩ next held step
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have second := read_steps cur _ ba at' held.1 _ readRun
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        exact held.trans second
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨cur, v, k⟩ final held step
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have second := read_steps cur _ ba at' held.1 _ readRun
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact held.trans second
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact held

/-- `read_list` reads one value per element. -/
theorem read_list_length (s : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (at' : Usize) :
    Post (FnLift.read_list s input l at') (fun out => ∀ vs, out.1 = .Ok vs → vs.val.length = l.val.length) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.read_list FnLift.read_list_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : FnLift × alloc.vec.Vec ssa.ValId × Usize =>
      state.2.1.val.length = state.2.2.val ∧ state.2.2.val ≤ l.val.length)
    (fun out : (core.result.Result (alloc.vec.Vec ssa.ValId) CompileError) × FnLift =>
      ∀ vs, out.1 = .Ok vs → vs.val.length = l.val.length) ?_ ?_ _ _
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ run
  · rintro ⟨cur, v, k⟩ next ⟨len, bound⟩ step
    simp only at len bound
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · rename_i lt
      have lt' : k.val < l.val.length := by scalar_tac
      obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨v1, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k1, added, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        refine ⟨?_, ?_⟩
        · change v1.val.length = k1.val
          rw [push_ok _ _ _ pushed, add1_ok _ _ added]; simp [len]
        · change k1.val ≤ l.val.length
          rw [add1_ok _ _ added]; omega
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨cur, v, k⟩ final ⟨len, bound⟩ step
    simp only at len bound
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · obtain ⟨ba, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s1⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cf, cfRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r with
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        reduce_at step
        obtain ⟨r1, r1Run, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        cases r1 with
        | Ok vs' =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at r1Run
        | Err e =>
          intro vs h
          simp at h
    · rename_i ge
      have ge' : ¬ k.val < l.val.length := by scalar_tac
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro vs h
      cases h
      change v.val.length = l.val.length
      omega

theorem Steps.then_lifted {avoid rows : Nat} {s t u : FnLift} (first : Steps direct made avoid rows s t)
    (second : Lifted direct made avoid rows t u) : Lifted direct made avoid rows s u :=
  ⟨second.1, first.2.1.trans second.2.1,
    second.2.2.elim .inl (fun rest => rest.elim (fun same => .inr (.inl (same.trans first.2.2))) (fun moved => .inr (.inr moved)))⟩

set_option hygiene false in
/-- The common tail of `call_fun` / `call_fun2` once the closure value is read in state `ready`
(`stepR : Steps s ready`, `noR : ready.hstack.val = []`): the argument registers, then either a
`TailCallFun` closing the row (a tail site) or `CallFun … none` on the open row, a fresh result,
the x bank clobbered and `x0` bound. -/
scoped macro "closure_call_tail" : tactic => `(tactic| (
  obtain ⟨rx, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cfx, cfxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases rx with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfxRun
    obtain rfl := Result.ok_injective cfxRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact stepR.lifted
  | Ok vals =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfxRun
    obtain rfl := Result.ok_injective cfxRun
    reduce_at run
    obtain ⟨tail, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · simp only [lift, bind_ok] at run
      obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      unfold ssa.lift.finish_tail_call at finRun
      obtain ⟨term, termRun, finRun⟩ := (bind_eq_ok _ _ _).mp finRun
      obtain rfl := Result.ok_injective termRun
      obtain ⟨goodOut, closed⟩ := close_steps stepR.1 _ (fun _ _ => by trivial) finRun
      exact stepR.then_lifted ⟨goodOut, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl closed⟩
    · rw [exc_edge_empty _ input idx noR, bind_ok] at run
      obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
      obtain rfl := Result.ok_injective cf2Run
      reduce_at run
      obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have first := new_val_steps _ _ stepR.1 _ valRun
      obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [ssa.lift.call_instr] at siRun
      obtain rfl := Result.ok_injective siRun
      obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have second := emit_f0 s2 _ (by trivial) first.1 _ emitRun
      obtain ⟨s4, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨clobShape, _⟩ := LiftFrame.clobber_x_fields clobRun
      obtain ⟨⟨_, back⟩, slot, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have steps := stepR.trans (first.trans second)
      refine ⟨?_, ?_, .inr (.inl ?_)⟩
      · rw [clobShape]
        exact steps.1
      · rw [clobShape]
        exact steps.2.1
      · rw [clobShape]
        exact steps.2.2))

/-- A closure operand of `call_fun2` (including a typed X register) leaves `hstack` unchanged. -/
private theorem read_hstack_fun (s : FnLift) (input : LiftInput) (a : beam.BeamArg) (at' : Usize)
    (src : F0FunSrc a) :
    Post (FnLift.read s input a at') (fun out => out.2.hstack = s.hstack) := by
  cases a with
  | TypedReg r isY ty =>
    have hfalse : isY = false := by simpa [F0FunSrc] using src
    subst hfalse
    rintro ⟨res, after⟩ run
    unfold FnLift.read at run
    simp only [FnLift.rid, Bool.false_eq_true, ↓reduceIte, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    rfl
  | XReg r => exact read_hstack s input (.XReg r) at' (by simp [F0Src])
  | Atom k => exact read_hstack s input (.Atom k) at' (by simp [F0Src])
  | Nil => exact read_hstack s input .Nil at' (by simp [F0Src])
  | LiteralInt v => exact read_hstack s input (.LiteralInt v) at' (by simpa [F0FunSrc, F0Src] using src)
  | _ => exact absurd src (by simp [F0FunSrc])

/-- **A closure call (`call_fun` 75 / `call_fun2` 178)** with no handler open: a tail site closes
the row with `TailCallFun`, any other site appends `CallFun … none`. `call_fun2`'s function operand
is an `F0FunSrc` (which also allows a typed X register). -/
theorem lift_fun_call_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (isFun : op = 75#u16 ∨ op = 178#u16) (idx b : Usize) (good : Good direct made avoid rows s)
    (noHandler : s.hstack.val = []) (src : op = 178#u16 → ∀ f, a.val[2]? = some f → F0FunSrc f) :
    Post (FnLift.lift_fun_call s input a op idx b) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_fun_call at run
  rcases isFun with rfl | rfl
  · obtain ⟨_, -, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [if_pos (show (75#u16 : U16) = beam.opcodes.OP_CALL_FUN by unfold beam.opcodes.OP_CALL_FUN; rfl)] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨rc, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rc with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact (Steps.refl good).lifted
    | Ok closure =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at run
      have stepR : Steps direct made avoid rows s s := Steps.refl good
      have noR : s.hstack.val = [] := noHandler
      closure_call_tail
  · obtain ⟨_, -, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [if_neg (show (178#u16 : U16) ≠ beam.opcodes.OP_CALL_FUN by unfold beam.opcodes.OP_CALL_FUN; decide)] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨fa, faAt, run⟩ := (bind_eq_ok _ _ _).mp run
    have fSrc : F0FunSrc fa := src rfl fa (by
      obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ faAt
      rw [e]; simp)
    obtain ⟨⟨rc, ready⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have stepR := read_steps s input fa idx good _ readRun
    have noR : ready.hstack.val = [] := by
      rw [read_hstack_fun s input fa idx fSrc _ readRun]; exact noHandler
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rc with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact stepR.lifted
    | Ok closure =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at run
      closure_call_tail

/-- **`make_fun3` (171)**: the free variables are read, then `MakeFun` on the open
row and the destination written. -/
theorem lift_make_fun_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s)
    (isList : ∀ x, a.val[2]? = some x → ∃ l, x = .List l)
    (mades : ∀ (a0 : beam.BeamArg) (i : U64) (fe : beam.FunEntry) (c : ssa.FuncId) (st : FnLift)
      (l : alloc.vec.Vec beam.BeamArg),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok i →
      input.m.funs.val[(UScalar.cast .Usize i).val]? = some fe →
      FnLift.local_callee st input fe.label idx = ok (.Ok c) →
      a.val[2]? = some (.List l) → made c l.val.length) :
    Post (FnLift.lift_apply_or_make_fun s input a 171#u16 idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_apply_or_make_fun at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, iRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i1, i1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fe, feAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rc, calleeRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases rc with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact Steps.refl good
  | Ok callee =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨envArg, envAt, run⟩ := (bind_eq_ok _ _ _).mp run
    have envAt' : a.val[2]? = some envArg := by
      obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ envAt
      rw [e]; simp
    obtain ⟨l, rfl⟩ := isList envArg envAt'
    obtain ⟨elems, elemsRun, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [ssa.lift.list_of] at elemsRun
    obtain rfl := Result.ok_injective elemsRun
    obtain ⟨⟨rr, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have readLen := read_list_length s input _ idx _ readRun
    have first := read_list_steps s input _ idx good _ readRun
    obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rr with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact first
    | Ok vs =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact first
      · obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have second := new_val_steps s1 _ first.1 _ valRun
        obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
        simp only [ssa.lift.make_fun_instr] at siRun
        obtain rfl := Result.ok_injective siRun
        obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have made' : made callee vs.val.length := by
          rw [readLen vs rfl, BeamcProofs.Ssa.deref_val]
          refine mades a0 i fe callee s l ?_ iRun ?_ calleeRun envAt'
          · obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0At
            rw [e]; simp
          · obtain rfl : UScalar.cast .Usize i = i1 := by
              simp only [lift] at i1Run; exact Result.ok_injective i1Run
            obtain ⟨hi, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ feAt
            rw [e]; exact List.getElem?_eq_getElem hi
        have third := emit_f0 s2 (.MakeFun d callee vs) made' second.1 _ emitRun
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨r2, s4⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have fourth := write_steps s3 input _ d idx third.1 _ writeRun
        have all := first.trans (second.trans (third.trans fourth))
        obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r2 with
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
          obtain rfl := Result.ok_injective cf2Run
          reduce_at run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact all
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
          obtain rfl := Result.ok_injective cf2Run
          reduce_at run
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact all

/-- `swap`: the lifter reads both operands and writes each into the other's binding; no row is
emitted, so the rows stay good and the frame is kept. -/
theorem lift_swap_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_data s input a 169#u16 idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_data at run
  obtain ⟨ba, baAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_steps s input ba idx good _ readRun
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact first
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨bb, bbAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s2⟩, readRun1, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.trans (read_steps s1 input bb idx first.1 _ readRun1)
    obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact second
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨⟨r2, s3⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have third := second.trans (write_steps s2 input ba val1 idx second.1 _ writeRun)
      obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r2 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
        obtain rfl := Result.ok_injective cf2Run
        reduce_at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact third
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
        obtain rfl := Result.ok_injective cf2Run
        reduce_at run
        obtain ⟨⟨r3, s4⟩, writeRun1, run⟩ := (bind_eq_ok _ _ _).mp run
        have fourth := third.trans (write_steps s3 input bb val idx third.1 _ writeRun1)
        obtain ⟨cf3, cf3Run, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r3 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf3Run
          obtain rfl := Result.ok_injective cf3Run
          reduce_at run
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact fourth
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf3Run
          obtain rfl := Result.ok_injective cf3Run
          reduce_at run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact fourth

/-! ## One instruction (the `emits` field of the admission table)

`EmitOk spec`: the lifter's dispatcher on an instruction of `spec`'s opcode and shape keeps the
rows good and the frame. Each entry's case is its arm of the old opcode split of
`lift_instr_f0` (`LiftF0EmitFlow.lean`), moved out verbatim behind the common `emit_start` preamble. -/

/-- The `emits` field: one admitted instruction keeps the rows good and the frame. A raise
may be in any block (`F0TermOk`), so the premise on `func_info`'s block is not needed by any entry. -/
def EmitOk (spec : OpSpec) : Prop :=
  ∀ {direct made : ssa.FuncId → Nat → Prop} {avoid rows : Nat} (s : FnLift) (input : LiftInput) (idx b : Usize)
    (ins : beam.BeamInstr),
    input.m.code.val[idx.val]? = some ins → ins.opcode.val = spec.opcode → spec.shape ins →
    CallsDirect direct made input → Good direct made avoid rows s → s.hstack.val = [] →
    (ins.opcode = 2#u16 → ∀ c, s.cur = some c → c.val = avoid) →
    Post (FnLift.lift_instr s input idx b) (fun out => Lifted direct made avoid rows s out.2)

set_option hygiene false in
/-- Open the dispatcher at the instruction `ins` (`atIdx`, `insMem`). -/
scoped macro "emit_start" : tactic => `(tactic| (
  intro direct made avoid rows s input idx b ins atIdx op shape calls good noHandler raiseAt
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_instr at run
  obtain ⟨ins', indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, insEq⟩ := vidx_ok _ _ _ indexed
  obtain rfl : ins = ins' := Option.some.inj (atIdx.symm.trans (by rw [insEq]; exact List.getElem?_eq_getElem inside))
  have insMem : ins ∈ input.m.code.val := insEq ▸ List.getElem_mem inside
  ))

theorem emit_label : EmitOk specLabel := by
  emit_start
  have h : ins.opcode = 1#u16 := UScalar.eq_of_val_eq (by simpa [specLabel] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, metaRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_metadata_f0 s input _ _ idx (.inl rfl) good _ metaRun
  forward_state <;> exact step.lifted

theorem emit_funcInfo : EmitOk specFuncInfo := by
  emit_start
  have h : ins.opcode = 2#u16 := UScalar.eq_of_val_eq (by simpa [specFuncInfo] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨empty, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases empty
  · -- a handler is open: refused, the state is unchanged
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Steps.refl good).lifted
  simp only [↓reduceIte] at run
  obtain ⟨⟨r, s1⟩, atomRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := const_atom_g_f0 s _ good _ atomRun
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  unfold ssa.lift.finish_raise at finRun
  obtain ⟨goodOut, closed⟩ := close_steps step.1 _ (fun _ _ => by exact rfl) finRun
  exact ⟨goodOut, step.2.1.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl closed⟩

/-- `int_code_end`: not lifted. -/
theorem emit_intCodeEnd : EmitOk specIntCodeEnd := by
  emit_start
  have h : ins.opcode = 3#u16 := UScalar.eq_of_val_eq (by simpa [specIntCodeEnd] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact (Steps.refl good).lifted

theorem emit_call : EmitOk specCall := by
  emit_start
  have h : ins.opcode = 4#u16 := UScalar.eq_of_val_eq (by simpa [specCall] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, callRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := (lift_local_call_f0 s input _ idx good noHandler
    (fun a0 a1 n l c st j args at0 n0 at1 l1 callee xs => calls.2.1 ins insMem (.inl h) a0 a1 n l c st j args
      (by simpa only [BeamcProofs.Ssa.deref_val] using at0) n0
      (by simpa only [BeamcProofs.Ssa.deref_val] using at1) l1 callee xs) _ callRun).1
  forward_state <;> exact step

theorem emit_callLast : EmitOk specCallLast := by
  emit_start
  have h : ins.opcode = 5#u16 := UScalar.eq_of_val_eq (by simpa [specCallLast] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, callRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_local_tail_f0 s input _ (.inl rfl) idx good
    (fun a0 a1 n l c st j args at0 n0 at1 l1 callee xs => calls.2.1 ins insMem (.inr (.inl h)) a0 a1 n l c st j args
      (by simpa only [BeamcProofs.Ssa.deref_val] using at0) n0
      (by simpa only [BeamcProofs.Ssa.deref_val] using at1) l1 callee xs) _ callRun
  forward_state <;> exact step

theorem emit_callOnly : EmitOk specCallOnly := by
  emit_start
  have h : ins.opcode = 6#u16 := UScalar.eq_of_val_eq (by simpa [specCallOnly] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, callRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_local_tail_f0 s input _ (.inr rfl) idx good
    (fun a0 a1 n l c st j args at0 n0 at1 l1 callee xs => calls.2.1 ins insMem (.inr (.inr h)) a0 a1 n l c st j args
      (by simpa only [BeamcProofs.Ssa.deref_val] using at0) n0
      (by simpa only [BeamcProofs.Ssa.deref_val] using at1) l1 callee xs) _ callRun
  forward_state <;> exact step

theorem emit_return : EmitOk specReturn := by
  emit_start
  have h : ins.opcode = 19#u16 := UScalar.eq_of_val_eq (by simpa [specReturn] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    simp only [lift, bind_ok] at run
    obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold ssa.lift.finish_return at finRun
    obtain ⟨_, _, finRun⟩ := (bind_eq_ok _ _ _).mp finRun
    obtain ⟨goodOut, closed⟩ := close_steps good _ (fun _ _ => by trivial) finRun
    exact ⟨goodOut, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl closed⟩
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Steps.refl good).lifted

/-- A stricter shape emits too. -/
theorem EmitOk.mono {n : Nat} {weak strict : beam.BeamInstr → Prop} (h : EmitOk ⟨n, weak⟩)
    (sub : ∀ ins, strict ins → weak ins) : EmitOk ⟨n, strict⟩ :=
  fun s input idx b ins atIdx op shape => h s input idx b ins atIdx op (sub ins shape)

theorem emit_move {operands : beam.BeamInstr → Prop} : EmitOk ⟨64, operands⟩ := by
  emit_start
  have h : ins.opcode = 64#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_steps s input ba idx good _ readRun
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s2⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := write_steps s1 input _ val idx first.1 _ writeRun
    forward_state <;> exact (first.trans second).lifted
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact first.lifted

theorem emit_callExtOnly : EmitOk specCallExtOnly := by
  emit_start
  have h : ins.opcode = 78#u16 := UScalar.eq_of_val_eq (by simpa [specCallExtOnly] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, callRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_named_call_f0 s input _ idx (.inr rfl) good
    (fun a0 a1 n k c st j args at0 n0 at1 k1 imp xs => calls.1 ins insMem (.inr (.inr h)) a0 a1 n k c st j args
      (by simpa only [BeamcProofs.Ssa.deref_val] using at0) n0
      (by simpa only [BeamcProofs.Ssa.deref_val] using at1) k1 imp xs) _ callRun
  forward_state <;> exact step

theorem emit_callExt {operands : beam.BeamInstr → Prop} : EmitOk ⟨7, operands⟩ := by
  emit_start
  have h : ins.opcode = 7#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, callRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_ext_call_f0 s input _ idx good noHandler
    (fun a0 a1 n k c st j args at0 n0 at1 k1 imp xs => calls.1 ins insMem (.inl h) a0 a1 n k c st j args
      (by simpa only [BeamcProofs.Ssa.deref_val] using at0) n0
      (by simpa only [BeamcProofs.Ssa.deref_val] using at1) k1 imp xs) _ callRun
  forward_state <;> exact step

theorem emit_callExtLast {operands : beam.BeamInstr → Prop} : EmitOk ⟨8, operands⟩ := by
  emit_start
  have h : ins.opcode = 8#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, callRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_named_call_f0 s input _ idx (.inl rfl) good
    (fun a0 a1 n k c st j args at0 n0 at1 k1 imp xs => calls.1 ins insMem (.inr (.inl h)) a0 a1 n k c st j args
      (by simpa only [BeamcProofs.Ssa.deref_val] using at0) n0
      (by simpa only [BeamcProofs.Ssa.deref_val] using at1) k1 imp xs) _ callRun
  forward_state <;> exact step

theorem emit_line : EmitOk specLine := by
  emit_start
  have h : ins.opcode = 153#u16 := UScalar.eq_of_val_eq (by simpa [specLine] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, metaRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_metadata_f0 s input _ _ idx (.inr rfl) good _ metaRun
  forward_state <;> exact step.lifted

/-- A `line` keeps the cursor (`Steps`, not only `Lifted`): the head block's annotations before
`func_info` leave the open row where `func_info` raises. -/
theorem lift_instr_line_steps {avoid rows : Nat} (s : FnLift) (input : LiftInput) (idx b : Usize)
    (line : ∀ ins, input.m.code.val[idx.val]? = some ins → ins.opcode = 153#u16)
    (good : Good direct made avoid rows s) :
    Post (FnLift.lift_instr s input idx b) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_instr at run
  obtain ⟨ins, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, insEq⟩ := vidx_ok _ _ _ indexed
  have h := line ins (by rw [insEq]; exact List.getElem?_eq_getElem inside)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, metaRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_metadata_f0 s input _ _ idx (.inr rfl) good _ metaRun
  forward_state <;> exact step

/-- `test_heap`: `lift_stack` emits one `HeapCheck`. -/
theorem emit_testHeap : EmitOk specTestHeap := by
  emit_start
  have h : ins.opcode = 16#u16 := UScalar.eq_of_val_eq (by simpa [specTestHeap] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, stackRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Steps direct made avoid rows s s1 := by
    unfold FnLift.lift_stack at stackRun
    obtain ⟨_, _, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    obtain ⟨_, _, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    obtain ⟨s2, emitRun, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective stackRun)
    exact emit_f0 s _ (by simp [F0Emit]) good _ emitRun
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step.lifted
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step.lifted

theorem emit_callFun : EmitOk specCallFun := by
  emit_start
  have h : ins.opcode = 75#u16 := UScalar.eq_of_val_eq (by simpa [specCallFun] using op)
  rw [h] at run
  reduce_at run
  exact lift_fun_call_f0 s input _ (.inl rfl) idx b good noHandler (fun e => absurd e (by decide)) _ run

/-- `make_fun3` whose third operand is a list. -/
theorem emit_makeFun {operands : beam.BeamInstr → Prop}
    (list : ∀ ins, operands ins → ∃ a b l, ins.args.val = [a, b, .List l]) : EmitOk ⟨171, operands⟩ := by
  emit_start
  have h : ins.opcode = 171#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨_, _, l, argsEq⟩ := list ins shape
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, funRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_make_fun_f0 s input _ idx good
    (fun x at2 => by
      simp only [BeamcProofs.Ssa.deref_val, argsEq] at at2
      exact ⟨l, (Option.some.inj at2).symm⟩)
    (fun a0 i fe c st l' at0 i0 feAt callee at2 => calls.2.2 ins insMem h a0 i fe c st idx l'
      (by simpa only [BeamcProofs.Ssa.deref_val] using at0) i0 feAt callee
      (by simpa only [BeamcProofs.Ssa.deref_val] using at2)) _ funRun
  forward_state <;> exact step.lifted

theorem emit_callFun2 : EmitOk specCallFun2 := by
  emit_start
  have h : ins.opcode = 178#u16 := UScalar.eq_of_val_eq (by simpa [specCallFun2] using op)
  obtain ⟨tag, fArg, n, argsEq, _, fSrc⟩ := shape
  rw [h] at run
  reduce_at run
  exact lift_fun_call_f0 s input _ (.inr rfl) idx b good noHandler (fun _ f at2 => by
    simp only [BeamcProofs.Ssa.deref_val, argsEq] at at2
    obtain rfl := (Option.some.inj at2).symm
    exact fSrc) _ run

/-- `jump Label`: a `Jump` to the label's block, any block (a clause that does not match may jump
to the `func_info` block, `REFERENCE-F0-RAISE`). -/
theorem emit_jump : EmitOk specJump := by
  emit_start
  have h : ins.opcode = 61#u16 := UScalar.eq_of_val_eq (by simpa [specJump] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    simp only [lift, bind_ok] at run
    obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold ssa.lift.finish_jump at finRun
    obtain ⟨goodOut, closed⟩ := close_steps good _ (fun _ _ => by trivial) finRun
    exact ⟨goodOut, ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl closed⟩
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Steps.refl good).lifted
/-- Clearing the Y bindings (`kill_y`) touches only the registers: the rows, the frame and the
cursor stay. -/
theorem kill_y_steps {avoid rows : Nat} (s : FnLift) (good : Good direct made avoid rows s) :
    Post (FnLift.kill_y s) (fun after => Steps direct made avoid rows s after) := by
  intro after run
  rw [(LiftFrame.kill_y_fields run).1]
  exact ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- `init_yregs`: one `ConstNil` row and one register write per listed Y register. -/
theorem lift_init_yregs_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_init_yregs s input a idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_init_yregs at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.lift_init_yregs_loop at run
  refine LiftEmissionGrowth.post_loop (invariant := fun (c : FnLift × Usize) => Steps direct made avoid rows s c.1)
    (property := fun out : (core.result.Result Unit CompileError) × FnLift => Steps direct made avoid rows s out.2)
    (Steps.refl good) ?_ _ run
  rintro ⟨cur, k⟩ held out step
  unfold FnLift.lift_init_yregs_loop.body at step
  dsimp only at step
  split at step
  · obtain ⟨⟨d, s1⟩, valRun, step⟩ := (bind_eq_ok _ _ _).mp step
    have st1 := new_val_steps cur _ held.1 _ valRun
    obtain ⟨s2, emitRun, step⟩ := (bind_eq_ok _ _ _).mp step
    have st2 := emit_f0 s1 _ (by simp [F0Emit]) st1.1 _ emitRun
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨⟨r, s3⟩, writeRun, step⟩ := (bind_eq_ok _ _ _).mp step
    have st3 := write_steps s2 _ _ d idx st2.1 _ writeRun
    have all := held.trans (st1.trans (st2.trans st3))
    obtain ⟨cf, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := Result.ok_injective step
      exact all
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := Result.ok_injective step
      exact all
  · obtain rfl := Result.ok_injective step
    exact held

private theorem not_allocate_zero : ¬ (12#u16 = beam.opcodes.OP_ALLOCATE_ZERO) := by
  unfold beam.opcodes.OP_ALLOCATE_ZERO; decide

private theorem not_allocate_heap_zero : ¬ (13#u16 = beam.opcodes.OP_ALLOCATE_HEAP_ZERO) := by
  unfold beam.opcodes.OP_ALLOCATE_HEAP_ZERO; decide

/-- `allocate`: `lift_stack` clears the Y bindings and emits nothing. -/
theorem emit_allocate : EmitOk specAllocate := by
  emit_start
  have h : ins.opcode = 12#u16 := UScalar.eq_of_val_eq (by simpa [specAllocate] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, stackRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Steps direct made avoid rows s s1 := by
    unfold FnLift.lift_stack at stackRun
    obtain ⟨s2, killRun, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    have killed := kill_y_steps s good _ killRun
    rw [if_neg not_allocate_zero] at stackRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective stackRun)
    exact killed
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step.lifted
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step.lifted

/-- `deallocate`: `lift_stack` clears the Y bindings and emits nothing. -/
theorem emit_deallocate : EmitOk specDeallocate := by
  emit_start
  have h : ins.opcode = 18#u16 := UScalar.eq_of_val_eq (by simpa [specDeallocate] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, stackRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Steps direct made avoid rows s s1 := by
    unfold FnLift.lift_stack at stackRun
    obtain ⟨s2, killRun, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    have killed := kill_y_steps s good _ killRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective stackRun)
    exact killed
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step.lifted
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step.lifted

/-- `allocate_heap`: `lift_stack` clears the Y bindings and emits one `HeapCheck`. -/
theorem emit_allocateHeap : EmitOk specAllocateHeap := by
  emit_start
  have h : ins.opcode = 13#u16 := UScalar.eq_of_val_eq (by simpa [specAllocateHeap] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, stackRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Steps direct made avoid rows s s1 := by
    unfold FnLift.lift_stack at stackRun
    obtain ⟨s2, killRun, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    have killed := kill_y_steps s good _ killRun
    obtain ⟨_, _, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    obtain ⟨_, _, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    obtain ⟨s3, emitRun, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    have emitted := emit_f0 s2 _ (by simp [F0Emit]) killed.1 _ emitRun
    rw [if_neg not_allocate_heap_zero] at stackRun
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective stackRun)
    exact killed.trans emitted
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step.lifted
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step.lifted

/-- `init_yregs`: a `ConstNil` row and a Y register write per listed register. -/
theorem emit_initYregs : EmitOk specInitYregs := by
  emit_start
  have h : ins.opcode = 172#u16 := UScalar.eq_of_val_eq (by simpa [specInitYregs] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, stackRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Steps direct made avoid rows s s1 := by
    unfold FnLift.lift_stack at stackRun
    obtain ⟨⟨r', s2⟩, initRun, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    have inited := lift_init_yregs_f0 s input _ idx good _ initRun
    obtain ⟨cf, _, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
    split at stackRun
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective stackRun)
      exact inited
    · obtain ⟨_, _, stackRun⟩ := (bind_eq_ok _ _ _).mp stackRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective stackRun)
      exact inited
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step.lifted
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact step.lifted


theorem emit_swap {operands : beam.BeamInstr → Prop} : EmitOk ⟨169, operands⟩ := by
  emit_start
  have h : ins.opcode = 169#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, dataRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_swap_f0 s input _ idx good _ dataRun
  forward_state <;> exact step.lifted

/-! ## `nif_start` (179): the `-nifs` stub's query (NIFSTART-PLACED (a))

The lifter (`lift_nif_start`) emits `Prim [loaded] NifStart [M, F, A] none` on the open row, two
fresh rows, a `Branch loaded nif cont` closing the open row, a `TailCallApply M F x_args` closing
`nif`, and leaves the cursor on `cont` (the third case of `Lifted`). An arity beyond the register
file or an open handler gives the legacy marker `Prim [] NifStart [] none` on the open row instead.
All of it is F0 (`F0Prim NifStart`, `F0TermOk` of `Branch` and `TailCallApply`). -/

/-- The id `new_block` returns is at most the old block count (`len as u32` wraps, so only `≤`). -/
theorem new_block_id_le (s : FnLift) : Post (FnLift.new_block s) (fun out => out.1.val ≤ s.blocks.val.length) := by
  rintro ⟨id, after⟩ run
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨v, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rw [UScalar.cast_val_eq]
  exact Nat.mod_le _ _

/-- `FnLift.terminate` with an allowed terminator: the rows stay good, the frame is kept, the cursor
is closed and the block count is unchanged. -/
theorem terminate_good_emit {avoid rows : Nat} (s : FnLift) (t : ssa.SsaTerm) (good : Good direct made avoid rows s)
    (allowed : ∀ c, s.cur = some c → F0TermOk direct avoid c.val t) :
    Post (FnLift.terminate s t) (fun out => Good direct made avoid rows out ∧ Frame s out ∧ out.cur = none ∧
      out.blocks.val.length = s.blocks.val.length) := by
  intro out run
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s1, o⟩, termRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  obtain ⟨rowsOk, len, closed⟩ := terminate_f0 _ _ t good.1 allowed _ termRun
  refine ⟨⟨rowsOk, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, closed, len⟩
  change rows ≤ s1.val.length
  rw [len]
  exact good.2

/-- The legacy marker `prim0 NifStart []`: one F0 row on the open row. -/
theorem prim0_nifStart_f0 {avoid rows : Nat} (s : FnLift) (good : Good direct made avoid rows s) :
    Post (FnLift.prim0 s .NifStart (alloc.vec.Vec.new ssa.ValId) none)
      (fun out => Steps direct made avoid rows s out) := by
  intro out run
  unfold FnLift.prim0 at run
  obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [ssa.lift.effect_primitive] at siRun
  obtain rfl := Result.ok_injective siRun
  exact emit_f0 s _ (by trivial) good _ run

/-- **`lift_nif_start`**: the query row and the `Branch` into two fresh rows, the cursor left on the
fresh `cont` row (`Lifted`'s third case), or the legacy marker on the open row. -/
theorem lift_nif_start_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (idx : Usize)
    (good : Good direct made avoid rows s) :
    Post (FnLift.lift_nif_start s input idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_nif_start at run
  obtain ⟨i, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨s1, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (prim0_nifStart_f0 s good _ primRun).lifted
  obtain ⟨empty, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  swap
  · obtain ⟨s1, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (prim0_nifStart_f0 s good _ primRun).lifted
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Steps.refl good).lifted
  | Ok args =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨⟨mv, s1⟩, mRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have st1 := const_atom_g_f0 s _ good _ mRun
    obtain ⟨⟨fv, s2⟩, fRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have st2 := const_atom_g_f0 s1 _ st1.1 _ fRun
    obtain ⟨i1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨av, s3⟩, aRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have st3 := const_small_steps s2 _ st2.1 _ aRun
    obtain ⟨⟨loaded, s4⟩, vRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have st4 := new_val_steps s3 _ st3.1 _ vRun
    obtain ⟨y, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨y1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s5, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have st5 := emit_f0 s4 _ (by trivial) st4.1 _ emitRun
    obtain ⟨⟨nif, s6⟩, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have st6 := (new_block_good s5 st5.1 _ nRun).1
    obtain ⟨⟨cont, s7⟩, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have st7 := new_block_good s6 st6.1 _ cRun
    have contLe : cont.val ≤ s6.blocks.val.length := new_block_id_le s6 _ cRun
    have grown : s7.blocks.val.length = s6.blocks.val.length + 1 := by
      have appended := st7.2
      dsimp only at appended
      rw [appended, List.length_append, List.length_singleton]
    have steps : Steps direct made avoid rows s s7 :=
      st1.trans (st2.trans (st3.trans (st4.trans (st5.trans (st6.trans st7.1)))))
    obtain ⟨s8, t1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    have t1 := terminate_good_emit s7 _ steps.1 (fun _ _ => by trivial) _ t1Run
    obtain ⟨s9, t2Run, run⟩ := (bind_eq_ok _ _ _).mp run
    have t2 := terminate_good_emit { s8 with cur := some nif } _ t1.1 (fun _ _ => by trivial) _ t2Run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have f8 : Frame s7 s8 := t1.2.1
    have f9 : Frame s8 s9 := t2.2.1
    have e8 : s8.blocks.val.length = s7.blocks.val.length := t1.2.2.2
    have e9 : s9.blocks.val.length = s8.blocks.val.length := t2.2.2.2
    refine ⟨t2.1, steps.2.1.trans (f8.trans f9), .inr (.inr ⟨cont, rfl, ?_⟩)⟩
    show cont.val < s9.blocks.val.length
    omega

/-- `lift_metadata` on `nif_start` forwards `lift_nif_start`. -/
theorem lift_metadata_nifStart_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_metadata s input a 179#u16 idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_metadata at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, nifRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_nif_start_f0 s input idx good _ nifRun
  forward_state <;> exact step

/-- **NIFSTART-PLACED (a), `emit_nifStart`**: the `emits` field of `nif_start` (179). Its admission
(the table entry) is #1916's; the field is proved here so the entry can name it. -/
theorem emit_nifStart : EmitOk specNifStart := by
  emit_start
  have h : ins.opcode = 179#u16 := UScalar.eq_of_val_eq (by simpa [specNifStart] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, metaRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_metadata_nifStart_f0 s input _ idx good _ metaRun
  forward_state <;> exact step

/-- `get_hd`: the lifter reads the cons, takes a fresh value, emits `ConsHead` (an F0 row) and
writes the destination; the rows stay good and the frame is kept. -/
theorem lift_get_hd_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_data s input a 162#u16 idx) (fun out => Steps direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_data at run
  obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_steps s input ba idx good _ readRun
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact first
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨⟨d, s2⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.trans (new_val_steps s1 _ first.1 _ newRun)
    obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have siEq : si = .ConsHead d val := by
      simp [ssa.lift.cons_element_instr, beam.opcodes.OP_GET_HD] at siRun
      exact siRun.symm
    subst siEq
    obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have third := second.trans (emit_f0 s2 _ (by simp [F0Emit]) second.1 s3 emitRun)
    obtain ⟨bb, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s4⟩, writeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have fourth := third.trans (write_steps s3 input bb d idx third.1 _ writeRun)
    obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact fourth
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact fourth

theorem emit_getHd {operands : beam.BeamInstr → Prop} : EmitOk ⟨162, operands⟩ := by
  emit_start
  have h : ins.opcode = 162#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, dataRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_get_hd_f0 s input _ idx good _ dataRun
  forward_state <;> exact step.lifted

/-- `branch_on`: the open row closes with a `Branch` (an F0 terminator) and the cursor moves to the
fresh continuation block, which is in range. -/
theorem branch_on_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (cond : ssa.ValId) (lab : U32)
    (at' : Usize) (good : Good direct made avoid rows s) :
    Post (FnLift.branch_on s input cond lab at') (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.branch_on at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Steps.refl good).lifted
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨⟨cont, s1⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨first, appended⟩ := new_block_good s good _ newRun
    have idLe := new_block_id_le s _ newRun
    simp only [lift, bind_ok] at run
    obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold ssa.lift.finish_branch at finRun
    obtain ⟨⟨blocks1, o1⟩, termRun, finRun⟩ := (bind_eq_ok _ _ _).mp finRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finRun)
    obtain ⟨rowsOk, len, _⟩ := terminate_f0 _ _ _ first.1.1 (fun _ _ => by simp [F0TermOk]) _ termRun
    simp only at first appended idLe
    have lenEq : blocks1.val.length = s.blocks.val.length + 1 := by
      rw [len]
      change s1.blocks.val.length = _
      rw [appended]; simp
    refine ⟨⟨rowsOk, ?_⟩, first.2.1, .inr (.inr ⟨cont, rfl, ?_⟩)⟩
    · change rows ≤ blocks1.val.length
      have := good.2
      omega
    · change cont.val < blocks1.val.length
      omega

/-- `is_eq_exact` (43, `lift_guard`): two reads, a `Bool` comparison row (an F0 row) and
`branch_on`. -/
theorem lift_eq_exact_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made avoid rows s) (srcs : ∀ x ∈ a.val.drop 1, F0Src x) :
    Post (FnLift.lift_guard s input a 43#u16 idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_guard at run
  reduce_at run
  obtain ⟨cop, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ba, baAt, run⟩ := (bind_eq_ok _ _ _).mp run
  have srcA : F0Src ba := by
    obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ baAt
    refine srcs ba ?_
    rw [e, List.mem_drop_iff_getElem]
    exact ⟨0, by simp at hi ⊢; omega, by simp⟩
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_f0 s input ba idx srcA good _ readRun
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact first.lifted
  | Ok x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨bb, bbAt, run⟩ := (bind_eq_ok _ _ _).mp run
    have srcB : F0Src bb := by
      obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ bbAt
      refine srcs bb ?_
      rw [e, List.mem_drop_iff_getElem]
      exact ⟨1, by simp at hi ⊢; omega, by simp⟩
    obtain ⟨⟨r1, s2⟩, readRun1, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := first.trans (read_f0 s1 input bb idx srcB first.1 _ readRun1)
    obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact second.lifted
    | Ok y =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨⟨cond, s3⟩, newRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have third := second.trans (new_val_steps s2 _ second.1 _ newRun)
      obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨dsts, args, rfl, _, _⟩ := BeamcProofs.Opt.Extracted.LiftCompare.comparison_emission siRun
      obtain ⟨s4, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have fourth := third.trans (emit_f0 s3 _ (by simp [F0Emit, LiftF0Compact.F0Prim]) third.1 s4 emitRun)
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨lab, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r2, s5⟩, branchRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have fifth := fourth.then_lifted (branch_on_f0 s4 input cond lab idx fourth.1 _ branchRun)
      obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r2 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
        obtain rfl := Result.ok_injective cf2Run
        reduce_at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact fifth
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
        obtain rfl := Result.ok_injective cf2Run
        reduce_at run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact fifth

theorem emit_eqExact : EmitOk specEqExact := by
  emit_start
  have h : ins.opcode = 43#u16 := UScalar.eq_of_val_eq (by simpa [specEqExact] using op)
  obtain ⟨l, xa, xb, argsEq, _, ca, cb⟩ := shape
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_eq_exact_f0 s input _ idx good (fun x member => by
    simp only [BeamcProofs.Ssa.deref_val, argsEq, List.drop_succ_cons, List.drop_zero, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ca.src
    · exact cb.src) _ guardRun
  forward_state <;> exact step

/-- `select_val` / `select_tuple_arity` (59 / 60, `lift_select`) on table keys: the subject read, then the row
closes with one `Switch` (an F0 terminator); the compare-chain fallback is never taken, every key
having a table shape (`LiftB0Select.switch_cases_keys`). -/
theorem lift_select_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (idx : Usize)
    (ins : beam.BeamInstr) (atIdx : input.m.code.val[idx.val]? = some ins) (shape : selectShape (fun _ => True) ins)
    (good : Good direct made avoid rows s) :
    Post (FnLift.lift_select s input idx) (fun out => Lifted direct made avoid rows s out.2) := by
  obtain ⟨a, f, items, args, _, _, _, _, pairs⟩ := shape
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_select at run
  obtain ⟨bi, biAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨biInside, biEq⟩ := vidx_ok _ _ _ biAt
  obtain rfl : ins = bi :=
    Option.some.inj (atIdx.symm.trans (by rw [biEq]; exact List.getElem?_eq_getElem biInside))
  have argAt : ∀ (k : Usize) (a : beam.BeamArg),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args k = ok a →
      ins.args.val[k.val]? = some a := fun k a indexed => by
    obtain ⟨inside, value⟩ := vidx_ok _ _ _ indexed
    rw [List.getElem?_eq_getElem inside, value]
  obtain ⟨ba, baAt, run⟩ := (bind_eq_ok _ _ _).mp run
  have baIs : ba = a := by
    have := argAt _ _ baAt
    rw [args] at this
    simpa using this.symm
  subst baIs
  obtain ⟨⟨r0, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_steps s input ba idx good _ readRun
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r0 with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact first.lifted
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨ba1, ba1At, run⟩ := (bind_eq_ok _ _ _).mp run
    have ba1Is : ba1 = .List items := by
      have := argAt _ _ ba1At
      rw [args] at this
      simpa using this.symm
    subst ba1Is
    obtain ⟨l, listed, run⟩ := (bind_eq_ok _ _ _).mp run
    have lVal : l.val = items.val := by
      simp only [ssa.lift.list_of] at listed
      rw [← Result.ok_injective listed]
      exact BeamcProofs.Ssa.deref_val items
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact first.lifted
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      reduce_at run
      obtain ⟨r2, switched, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r2 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
        obtain rfl := Result.ok_injective cf2Run
        reduce_at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact first.lifted
      | Ok val2 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
        obtain rfl := Result.ok_injective cf2Run
        reduce_at run
        obtain ⟨cases, allKeys⟩ := val2
        have keys : BeamcProofs.Top.LiftB0Select.SwitchKeys l.val := by
          intro m a even _ found
          rw [lVal] at found
          obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp found
          have key := (pairs m hm).1 even
          cases h : items.val[m] <;> rw [h] at key <;>
            simp_all [F0SwitchKey, BeamcProofs.Top.LiftB0Select.SwitchKeyShape]
        obtain ⟨allTrue, _, _⟩ := BeamcProofs.Top.LiftB0Select.switch_cases_keys keys switched
        subst allTrue
        simp only [↓reduceIte] at run
        obtain ⟨kind, _, run⟩ := (bind_eq_ok _ _ _).mp run
        simp only [lift, bind_ok] at run
        obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        unfold ssa.lift.finish_switch at finRun
        obtain ⟨goodOut, closed⟩ := close_steps first.1 _ (fun _ _ => by simp [F0TermOk]) finRun
        exact ⟨goodOut, first.2.1, .inl closed⟩

/-- `lift_guard`'s 59 / 60 arm is `lift_select`. -/
theorem lift_guard_select_f0 {avoid rows : Nat} (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16)
    (idx : Usize) (opIs : op = 59#u16 ∨ op = 60#u16) (ins : beam.BeamInstr)
    (atIdx : input.m.code.val[idx.val]? = some ins) (shape : selectShape (fun _ => True) ins) (good : Good direct made avoid rows s) :
    Post (FnLift.lift_guard s input a op idx) (fun out => Lifted direct made avoid rows s out.2) := by
  rintro ⟨res, after⟩ guardRun
  unfold FnLift.lift_guard at guardRun
  rcases opIs with rfl | rfl
  all_goals
    reduce_at guardRun
    obtain ⟨⟨r', s1'⟩, selRun, guardRun⟩ := (bind_eq_ok _ _ _).mp guardRun
    have inner := lift_select_f0 s input idx ins atIdx shape good _ selRun
    obtain ⟨cf, cfRun, guardRun⟩ := (bind_eq_ok _ _ _).mp guardRun
    cases r' with
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at guardRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective guardRun)
      exact inner
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at guardRun
      obtain ⟨_, _, guardRun⟩ := (bind_eq_ok _ _ _).mp guardRun
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective guardRun)
      exact inner

theorem emit_selectVal : EmitOk ⟨59, selectShape fun _ => True⟩ := by
  emit_start
  have h : ins.opcode = 59#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_guard_select_f0 s input _ _ idx (.inl rfl) ins atIdx shape good _ guardRun
  forward_state <;> exact step

theorem emit_selectArity : EmitOk ⟨60, selectShape fun _ => True⟩ := by
  emit_start
  have h : ins.opcode = 60#u16 := UScalar.eq_of_val_eq (by simpa using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_guard_select_f0 s input _ _ idx (.inr rfl) ins atIdx shape good _ guardRun
  forward_state <;> exact step

/-- **The `emits` field of every entry.** -/
theorem emits_all : ∀ spec ∈ admittedSpecs, EmitOk spec :=
  forall_spec emit_label emit_funcInfo emit_intCodeEnd emit_call emit_callLast emit_callOnly emit_return
    emit_move emit_callExtOnly emit_line emit_testHeap
    emit_callFun (emit_makeFun fun _ ⟨_, _, _, args, _⟩ => ⟨_, _, _, args⟩) emit_callFun2 emit_jump emit_allocate emit_allocateHeap emit_deallocate
    emit_initYregs emit_swap emit_getHd emit_eqExact
    (emit_selectVal.mono fun _ => selectValShape.any) (emit_selectArity.mono fun _ => selectValShape.any)
    emit_nifStart

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
