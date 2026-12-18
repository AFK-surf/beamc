import BeamcProofs.Sim.BeamToSsa.LiftF0Compact
import BeamcProofs.Sim.BeamToSsa.LiftF0Split
import BeamcProofs.Sim.BeamToSsa.LiftAdmit

/-! The lifter's emitters on admitted instructions: they append only F0 rows, write only F0
terminators, may open fresh empty rows (a test's continuation), and leave the block numbering of
labels and the boundaries alone. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Emit F0TermOut RowsOk)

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

/-- What the module's direct tail calls tell of the callees they reach: the tail call the lifter
builds from a site's operands meets `direct`.
* `call_ext_only` (78, `lift_named_call`): count `uval a₀` cast to `u32`, callee
  `mc.imports[uval a₁]`, arguments `x_args`;
* `call` / `call_last` / `call_only` (4 / 5 / 6): count `uval a₀` cast to `u32`, callee the
  function the label `label_of a₁` enters (`local_callee`), arguments `x_args`.

And what its closure creations tell of the functions they close over: `make_fun3` (171) builds a
`MakeFun` of the function the label of the FunT entry `m.funs[uval a₀]` enters (`local_callee`),
capturing one value per element of its list operand `a₂`, and meets `made`.

Any input meets it for `fun _ _ => True`. -/
def CallsDirect (direct made : ssa.FuncId → Nat → Prop) (input : LiftInput) : Prop :=
  (∀ ins ∈ input.m.code.val, ins.opcode = 78#u16 →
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

/-- Every row is an F0 row. -/
def Good (direct made : ssa.FuncId → Nat → Prop) (s : FnLift) : Prop := RowsOk direct made s.blocks.val

/-- The block numbering and boundaries. -/
def Frame (s t : FnLift) : Prop :=
  t.ssa_of = s.ssa_of ∧ t.bstart = s.bstart ∧ t.bend = s.bend ∧ t.label_block = s.label_block ∧ t.fi = s.fi

theorem Frame.refl (s : FnLift) : Frame s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Frame.trans {s t u : FnLift} (first : Frame s t) (second : Frame t u) : Frame s u :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.1.trans first.2.2.1,
    second.2.2.2.1.trans first.2.2.2.1, second.2.2.2.2.trans first.2.2.2.2⟩

/-- A step that keeps the rows good, the frame and the cursor. -/
def Steps (direct made : ssa.FuncId → Nat → Prop) (s t : FnLift) : Prop := Good direct made t ∧ Frame s t ∧ t.cur = s.cur

theorem Steps.refl {s : FnLift} (good : Good direct made s) : Steps direct made s s :=
  ⟨good, Frame.refl s, rfl⟩

theorem Steps.trans {s t u : FnLift} (first : Steps direct made s t)
    (second : Steps direct made t u) : Steps direct made s u :=
  ⟨second.1, first.2.1.trans second.2.1, second.2.2.trans first.2.2⟩

theorem rows_set_instrs {l : List ssa.SsaBlock} {i : Nat} {row next : ssa.SsaBlock}
    (rows : RowsOk direct made l) (found : l[i]? = some row) (instrs : ∀ ins ∈ next.instrs.val, F0Emit direct made ins)
    (term : next.term = row.term) : RowsOk direct made (l.set i next) := by
  intro blk member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact rows blk old
  · exact ⟨instrs, term ▸ (rows row (List.mem_of_getElem? found)).2⟩

theorem rows_set_term {l : List ssa.SsaBlock} {i : Nat} {row : ssa.SsaBlock} {t : ssa.SsaTerm}
    (rows : RowsOk direct made l) (found : l[i]? = some row) (allowed : F0TermOut direct t) :
    RowsOk direct made (l.set i { row with term := t }) := by
  intro blk member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact rows blk old
  · exact ⟨(rows row (List.mem_of_getElem? found)).1, allowed⟩

/-- A fresh empty row (`new_block`: no instructions, `Unreachable`) keeps the rows F0. -/
theorem rows_push_blank {l : List ssa.SsaBlock} (rows : RowsOk direct made l) (blk : ssa.SsaBlock)
    (empty : blk.instrs.val = []) (unreachable : blk.term = .Unreachable) : RowsOk direct made (l ++ [blk]) := by
  intro b member
  rcases List.mem_append.mp member with old | new
  · exact rows b old
  · obtain rfl := List.mem_singleton.mp new
    refine ⟨fun ins inside => ?_, by rw [unreachable]; trivial⟩
    rw [empty] at inside
    cases inside

/-! ## Emitters -/

theorem emit_f0 (s : FnLift) (ins : ssa.SsaInstr) (shape : F0Emit direct made ins)
    (good : Good direct made s) : Post (FnLift.emit s ins) (fun out => Steps direct made s out) := by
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
    refine ⟨?_, Frame.refl _ |>.trans ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    change RowsOk direct made (s.blocks.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    refine rows_set_instrs good (List.getElem?_eq_getElem inside) ?_ rfl
    intro x member
    change x ∈ v.val at member
    rw [push_ok _ _ _ pushed] at member
    rcases List.mem_append.mp member with old | new
    · exact (good _ (List.getElem_mem inside)).1 x old
    · obtain rfl := List.mem_singleton.mp new
      exact shape

theorem new_val_shape (s : FnLift) (t : ssa.ValType) :
    Post (FnLift.new_val s t) (fun out => out.2 = { s with val_types := out.2.val_types }) := by
  rintro ⟨id, after⟩ run
  unfold FnLift.new_val at run
  obtain ⟨types, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  rfl

theorem new_val_steps (s : FnLift) (t : ssa.ValType) (good : Good direct made s) :
    Post (FnLift.new_val s t) (fun out => Steps direct made s out.2) := by
  intro out run
  rw [new_val_shape s t out run]
  exact ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The constants the F0 emitters write: every constant row is an F0 row (a module literal's
`ConstLiteral` too, since the literal-move switch). -/
def F0Const : ssa.lift.TermConstant → Prop
  | _ => True

theorem emit_constant_f0 (s : FnLift) (c : ssa.lift.TermConstant) (shape : F0Const c)
    (good : Good direct made s) : Post (FnLift.emit_constant s c) (fun out => Steps direct made s out.2) := by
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

theorem const_atom_g_f0 (s : FnLift) (g : U32) (good : Good direct made s) :
    Post (FnLift.const_atom_g s g) (fun out => Steps direct made s out.2) := by
  unfold FnLift.const_atom_g
  exact emit_constant_f0 s (.Atom g) (by simp [F0Const]) good

theorem const_small_f0 (s : FnLift) (v : I64) (fits : ssa.program.small_fits v = ok true)
    (good : Good direct made s) : Post (FnLift.const_small s v) (fun out => Steps direct made s out.2) := by
  intro out run
  unfold FnLift.const_small at run
  rw [fits, bind_ok] at run
  exact emit_constant_f0 s (.Small v) (by simp [F0Const]) good _ run

theorem read_f0 (s : FnLift) (input : LiftInput) (a : beam.BeamArg) (at' : Usize)
    (src : F0Src a) (good : Good direct made s) :
    Post (FnLift.read s input a at') (fun out => Steps direct made s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.read at run
  cases a <;> simp only [F0Src] at src
  · -- LiteralInt
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨⟨vi, s1⟩, smallRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact const_small_f0 s _ src good _ smallRun
  · -- Atom
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨vi, s1⟩, atomRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact const_atom_g_f0 s _ good _ atomRun
  · -- XReg
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact Steps.refl good
  · -- YReg: a register read emits nothing
    obtain ⟨o, ho, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [FnLift.rid] at ho
    obtain ⟨i, _, ho⟩ := (bind_eq_ok _ _ _).mp ho
    obtain rfl := (Result.ok_injective ho).symm
    simp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact Steps.refl good
  · -- LiteralRef: the constant row of the module literal `lit_map[i]`
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨vi, s1⟩, litRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact emit_constant_f0 s _ (by simp [F0Const]) good _ litRun
  · -- Nil
    simp only [FnLift.rid, bind_ok] at run
    obtain ⟨⟨vi, s1⟩, nilRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact emit_constant_f0 s .Nil (by simp [F0Const]) good _ nilRun

theorem write_steps (s : FnLift) (input : LiftInput) (a : beam.BeamArg) (v : ssa.ValId)
    (at' : Usize) (good : Good direct made s) :
    Post (FnLift.write s input a v at') (fun out => Steps direct made s out.2) := by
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

theorem call_target_f0 (s : FnLift) (c : ssa.program.Callee) (good : Good direct made s) :
    Post (FnLift.call_target s c) (fun out => Steps direct made s out.2 ∧ ∀ f, out.1 ≠ .Closure f) := by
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

theorem terminate_f0 (blocks : Slice ssa.SsaBlock) (cur : Option U32) (t : ssa.SsaTerm)
    (rows : RowsOk direct made blocks.val) (allowed : F0TermOut direct t) :
    Post (ssa.lift.terminate_block blocks cur t)
      (fun out => RowsOk direct made out.1.val ∧ out.1.val.length = blocks.val.length ∧ out.2 = none) := by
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
      exact rows_set_term rows (List.getElem?_eq_getElem inside) allowed
    · simp only [ssa.lift.terminate_block, lift, bind_ok] at run
      obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp run
      unfold Slice.index_mut_usize at read
      obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
      rw [BeamcProofs.Ssa.cast_usize] at bound
      exact (inside bound).elim

/-- Closing the open row with an allowed terminator keeps the rows good and the frame. -/
theorem close_steps {s : FnLift} {s1 : Slice ssa.SsaBlock} {o : Option U32}
    (good : Good direct made s) (t : ssa.SsaTerm) (allowed : F0TermOut direct t)
    (run : ssa.lift.terminate_block (alloc.vec.Vec.deref_mut s.blocks).1 s.cur t = ok (s1, o)) :
    Good direct made { s with blocks := (alloc.vec.Vec.deref_mut s.blocks).2 s1, cur := o } ∧ o = none := by
  obtain ⟨rowsOk, _, closed⟩ := terminate_f0 _ _ t good allowed _ run
  exact ⟨rowsOk, closed⟩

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

theorem lift_metadata_f0 (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize) (opIs : op = 1#u16 ∨ op = 153#u16) (good : Good direct made s) :
    Post (FnLift.lift_metadata s input a op idx) (fun out => Steps direct made s out.2) := by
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

/-- What an instruction step leaves: good rows and the frame. -/
def Lifted (direct made : ssa.FuncId → Nat → Prop) (s t : FnLift) : Prop :=
  Good direct made t ∧ Frame s t

theorem Steps.lifted {s t : FnLift} (step : Steps direct made s t) : Lifted direct made s t :=
  ⟨step.1, step.2.1⟩

/-! ## Tests -/

/-- A fresh row (`new_block`: no instructions, `Unreachable`) keeps the rows good, the frame and the
cursor. -/
theorem new_block_f0 (s : FnLift) (good : Good direct made s) :
    Post (FnLift.new_block s) (fun out => Steps direct made s out.2) := by
  rintro ⟨id, after⟩ run
  unfold FnLift.new_block at run
  simp only [lift, bind_ok] at run
  obtain ⟨pushed, pushRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  change RowsOk direct made pushed.val
  rw [push_ok _ _ _ pushRun]
  exact rows_push_blank good _ rfl rfl

/-- `branch_on` closes the open row with a `Branch` to the fail label's block and a fresh
continuation row, which becomes the cursor. -/
theorem branch_on_f0 (s : FnLift) (input : LiftInput) (cond : ssa.ValId) (label : U32) (at' : Usize)
    (good : Good direct made s) :
    Post (FnLift.branch_on s input cond label at') (fun out => Lifted direct made s out.2) := by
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
  | Ok pair =>
    obtain ⟨eb, eargs⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨⟨cont, s1⟩, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := new_block_f0 s good _ blockRun
    simp only [lift, bind_ok] at run
    obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold ssa.lift.finish_branch at finRun
    obtain ⟨⟨s3, o3⟩, termRun, finRun⟩ := (bind_eq_ok _ _ _).mp finRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finRun)
    obtain ⟨rowsOk, _, _⟩ := terminate_f0 _ _ _ step.1 (by trivial) _ termRun
    exact ⟨rowsOk, step.2.1.trans ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `prim1` of a guard primitive with no failure edge appends one F0 row. -/
theorem prim1_f0 (s : FnLift) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (t : ssa.ValType)
    (shape : LiftF0Compact.GuardPrim op) (good : Good direct made s) :
    Post (FnLift.prim1 s op args t none) (fun out => Steps direct made s out.2) := by
  rintro ⟨d, after⟩ run
  unfold FnLift.prim1 at run
  obtain ⟨⟨d', s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := new_val_steps s t good _ valRun
  obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold ssa.lift.result_primitive at siRun
  obtain ⟨dsts, pushed, siRun⟩ := (bind_eq_ok _ _ _).mp siRun
  obtain rfl := Result.ok_injective siRun
  obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have row : F0Emit direct made (.Prim dsts op args none) := by
    refine ⟨?_, shape⟩
    rw [push_ok _ _ _ pushed]
    rfl
  exact first.trans (emit_f0 s1 _ row first.1 _ emitRun)

/-- **A test** (`FnLift.test`): the guard primitive on the open row, then `branch_on`. -/
theorem test_f0 (s : FnLift) (input : LiftInput) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
    (label : U32) (at' : Usize) (shape : LiftF0Compact.GuardPrim op) (good : Good direct made s) :
    Post (FnLift.test s input op args label at') (fun out => Lifted direct made s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.test at run
  obtain ⟨⟨c, s1⟩, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := prim1_f0 s op args _ shape good _ primRun
  have second := branch_on_f0 s1 input c label at' first.1 _ run
  exact ⟨second.1, first.2.1.trans second.2⟩

theorem lift_named_call_f0 (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made s)
    (calls : ∀ (a0 a1 : beam.BeamArg) (n k : U64) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.uval a1 = ok k →
      input.mc.imports.val[(UScalar.cast .Usize k).val]? = some (.Direct c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    Post (FnLift.lift_named_call s input a 78#u16 idx) (fun out => Lifted direct made s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_named_call at run
  reduce_at run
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
    have allowed : F0TermOut direct term := by
      cases target with
      | Direct fid =>
        obtain rfl := Result.ok_injective termRun
        have callee : c = .Direct fid := by
          cases c with
          | Direct g =>
            simp only [FnLift.call_target] at targetRun
            have e := (Prod.mk.inj (Result.ok_injective targetRun)).1
            cases e; rfl
          | Bif _ _ =>
            simp only [FnLift.call_target] at targetRun
            cases (Prod.mk.inj (Result.ok_injective targetRun)).1
          | Apply _ _ =>
            simp only [FnLift.call_target] at targetRun
            obtain ⟨⟨_, _⟩, _, targetRun⟩ := (bind_eq_ok _ _ _).mp targetRun
            obtain ⟨⟨_, _⟩, _, targetRun⟩ := (bind_eq_ok _ _ _).mp targetRun
            cases (Prod.mk.inj (Result.ok_injective targetRun)).1
        subst callee
        unfold FnLift.import at cRun
        obtain ⟨k, kRun, cRun⟩ := (bind_eq_ok _ _ _).mp cRun
        obtain ⟨k', k'Run, cRun⟩ := (bind_eq_ok _ _ _).mp cRun
        obtain rfl : UScalar.cast .Usize k = k' := Result.ok_injective k'Run
        obtain ⟨inside, found⟩ := vidx_ok _ _ _ cRun
        obtain rfl : UScalar.cast .U32 n = n32 := Result.ok_injective n32Run
        have at0 : a.val[0]? = some a0 := by
          obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0Run
          rw [e]; simp
        have at1 : a.val[1]? = some a1 := by
          obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a1Run
          rw [e]; simp
        have imported : input.mc.imports.val[(UScalar.cast .Usize k).val]? = some (.Direct fid) := by
          rw [found]; exact List.getElem?_eq_getElem inside
        exact calls a0 a1 n k fid s idx args at0 nRun at1 kRun imported xRun
      | Import _ _ => obtain rfl := Result.ok_injective termRun; trivial
      | Apply _ _ => obtain rfl := Result.ok_injective termRun; trivial
      | Closure f => exact absurd rfl (notClosure f)
    obtain ⟨goodOut, closed⟩ := close_steps step.1 term allowed finRun
    exact ⟨goodOut, step.2.1.trans ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Steps.refl good).lifted

/-- A local tail call (`call_last` 5 / `call_only` 6) closes the open row with a direct tail call to
the function its label enters, which meets `direct`. -/
theorem lift_local_tail_f0 (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (isLocal : op = 5#u16 ∨ op = 6#u16) (idx : Usize) (good : Good direct made s)
    (calls : ∀ (a0 a1 : beam.BeamArg) (n : U64) (l : U32) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.label_of a1 = ok l →
      FnLift.local_callee st input l j = ok (.Ok c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    Post (FnLift.lift_named_call s input a op idx) (fun out => Lifted direct made s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_named_call at run
  rcases isLocal with rfl | rfl <;> reduce_at run <;>
  · obtain ⟨a0, a0Run, run⟩ := (bind_eq_ok _ _ _).mp run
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
        have allowed : F0TermOut direct (.TailCallDirect c args) :=
          calls a0 a1 n l c s idx args at0 nRun at1 lRun cRun xRun
        exact ⟨(close_steps good _ allowed finRun).1, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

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
theorem lift_local_call_f0 (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made s) (noHandler : s.hstack.val = [])
    (calls : ∀ (a0 a1 : beam.BeamArg) (n : U64) (l : U32) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.label_of a1 = ok l →
      FnLift.local_callee st input l j = ok (.Ok c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    Post (FnLift.lift_named_call s input a 4#u16 idx)
      (fun out => Lifted direct made s out.2 ∧ out.2.hstack = s.hstack) := by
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
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [clobShape]
        exact steps.1
      · rw [clobShape]
        exact steps.2.1
      · rw [clobShape]
        change s3.hstack = s.hstack
        have v : s2 = { s with val_types := s2.val_types } := valShape
        rw [emitShape, v]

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

/-- Reading a list of F0 sources (`make_fun3`'s free variables) keeps the rows good and the frame. -/
theorem read_list_f0 (s : FnLift) (input : LiftInput) (l : Slice beam.BeamArg) (at' : Usize)
    (srcs : ∀ a ∈ l.val, F0Src a) (good : Good direct made s) :
    Post (FnLift.read_list s input l at') (fun out => Steps direct made s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.read_list FnLift.read_list_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : FnLift × alloc.vec.Vec ssa.ValId × Usize => Steps direct made s state.1)
    (fun out : (core.result.Result (alloc.vec.Vec ssa.ValId) CompileError) × FnLift =>
      Steps direct made s out.2) ?_ ?_ _ _ (Steps.refl good) run
  · rintro ⟨cur, v, k⟩ next held step
    simp only [FnLift.read_list_loop.body] at step
    split at step
    · obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
      have src : F0Src ba := by
        obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ baAt
        rw [e]; exact srcs _ (List.getElem_mem hi)
      obtain ⟨⟨r, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have second := read_f0 cur _ ba at' src held.1 _ readRun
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
    · obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
      have src : F0Src ba := by
        obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ baAt
        rw [e]; exact srcs _ (List.getElem_mem hi)
      obtain ⟨⟨r, s1⟩, readRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have second := read_f0 cur _ ba at' src held.1 _ readRun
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

theorem Steps.then_lifted {s t u : FnLift} (first : Steps direct made s t)
    (second : Lifted direct made t u) : Lifted direct made s u :=
  ⟨second.1, first.2.1.trans second.2⟩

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
      obtain ⟨goodOut, _⟩ := close_steps stepR.1 _ (by trivial) finRun
      exact stepR.then_lifted ⟨goodOut, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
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
      refine ⟨?_, ?_⟩
      · rw [clobShape]
        exact steps.1
      · rw [clobShape]
        exact steps.2.1))

/-- **A closure call (`call_fun` 75 / `call_fun2` 178)** with no handler open: a tail site closes
the row with `TailCallFun`, any other site appends `CallFun … none`. `call_fun2`'s function operand
is an F0 source. -/
theorem lift_fun_call_f0 (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (isFun : op = 75#u16 ∨ op = 178#u16) (idx b : Usize) (good : Good direct made s)
    (noHandler : s.hstack.val = []) (src : op = 178#u16 → ∀ f, a.val[2]? = some f → F0Src f) :
    Post (FnLift.lift_fun_call s input a op idx b) (fun out => Lifted direct made s out.2) := by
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
      have stepR : Steps direct made s s := Steps.refl good
      have noR : s.hstack.val = [] := noHandler
      closure_call_tail
  · obtain ⟨_, -, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [if_neg (show (178#u16 : U16) ≠ beam.opcodes.OP_CALL_FUN by unfold beam.opcodes.OP_CALL_FUN; decide)] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨fa, faAt, run⟩ := (bind_eq_ok _ _ _).mp run
    have fSrc : F0Src fa := src rfl fa (by
      obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ faAt
      rw [e]; simp)
    obtain ⟨⟨rc, ready⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have stepR := read_f0 s input fa idx fSrc good _ readRun
    have noR : ready.hstack.val = [] := by
      rw [read_hstack s input fa idx fSrc _ readRun]; exact noHandler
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

/-- **`make_fun3` (171)**: the free variables are read as F0 sources, then `MakeFun` on the open
row and the destination written. -/
theorem lift_make_fun_f0 (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made s)
    (srcs : ∀ l, a.val[2]? = some (.List l) → ∀ x ∈ l.val, F0Src x)
    (isList : ∀ x, a.val[2]? = some x → ∃ l, x = .List l)
    (mades : ∀ (a0 : beam.BeamArg) (i : U64) (fe : beam.FunEntry) (c : ssa.FuncId) (st : FnLift)
      (l : alloc.vec.Vec beam.BeamArg),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok i →
      input.m.funs.val[(UScalar.cast .Usize i).val]? = some fe →
      FnLift.local_callee st input fe.label idx = ok (.Ok c) →
      a.val[2]? = some (.List l) → made c l.val.length) :
    Post (FnLift.lift_apply_or_make_fun s input a 171#u16 idx) (fun out => Steps direct made s out.2) := by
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
    have first := read_list_f0 s input _ idx (by
      intro x member
      simp only [BeamcProofs.Ssa.deref_val] at member
      exact srcs l envAt' x member) good _ readRun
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

/-! ## Guards (the tests/branches family) -/

theorem comparison_f0 {dst lhs rhs : ssa.ValId} {cop : ssa.CmpOp} {si : ssa.SsaInstr}
    (run : ssa.lift.comparison_instr dst cop lhs rhs = ok si) : F0Emit direct made si := by
  unfold ssa.lift.comparison_instr at run
  obtain ⟨args1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨args2, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dsts, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  refine ⟨?_, trivial⟩
  rw [push_ok _ _ _ pushed]
  rfl

set_option hygiene false in
/-- A `?` on a step that went to `s1`: the error arm returns `s1`. -/
scoped macro "break_arm" first:ident : tactic => `(tactic| (
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
  obtain rfl := Result.ok_injective cfRun
  reduce_at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact $first:ident))

set_option hygiene false in
/-- The tail of a guard arm after `test` / `branch_on` to `s2`: `?` forwards the status. -/
scoped macro "finish_arm" : tactic => `(tactic| (
  obtain ⟨cf2, cf2Run, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases r2 with _ | _
  all_goals simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
  all_goals obtain rfl := Result.ok_injective cf2Run
  all_goals reduce_at run
  on_goal 2 => obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  all_goals obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  all_goals exact done))

set_option hygiene false in
/-- A unary type test: read `a[1]`, test it, branch to `a[0]`'s label. -/
scoped macro "unary_arm" : tactic => `(tactic| (
  obtain ⟨tt, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ba, baRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_f0 s input ba idx (srcs _ ba baRun (.inl rfl)) good _ readRun
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases r with val | _
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨y, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ba1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨i, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r2, s2⟩, testRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have second := test_f0 s1 input _ _ i idx (by trivial) first.1 _ testRun
    have done : Lifted direct made s s2 := ⟨second.1, first.2.1.trans second.2⟩
    finish_arm
  · break_arm first.lifted))

set_option hygiene false in
/-- A comparison: read `a[1]` and `a[2]`, compare into a fresh Boolean, branch to `a[0]`'s label. -/
scoped macro "compare_arm" : tactic => `(tactic| (
  obtain ⟨cop, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ba, baRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_f0 s input ba idx (srcs _ ba baRun (.inl rfl)) good _ readRun
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases r with val | _
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨ba1, baRun1, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r1, s1'⟩, readRun1, run⟩ := (bind_eq_ok _ _ _).mp run
    have firstB := first.trans (read_f0 s1 input ba1 idx (srcs _ ba1 baRun1 (.inr rfl)) first.1 _ readRun1)
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    rcases r1 with val1 | _
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      reduce_at run
      obtain ⟨⟨cond, s3⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have third := firstB.trans (new_val_steps s1' _ firstB.1 _ valRun)
      obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨s4, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have fourth := third.trans (emit_f0 s3 si (comparison_f0 siRun) third.1 _ emitRun)
      obtain ⟨ba2, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨i, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r2, s2⟩, branchRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have fifth := branch_on_f0 s4 input cond i idx fourth.1 _ branchRun
      have done : Lifted direct made s s2 := ⟨fifth.1, fourth.2.1.trans fifth.2⟩
      finish_arm
    · break_arm firstB.lifted
  · break_arm first.lifted))

/-- A guard of the tests/branches family (`lift_guard` on a comparison or a type test) keeps the
rows good and the frame: it reads its operands (F0 sources), appends the guard primitive and closes
the row with `branch_on`. -/
theorem lift_guard_f0 (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (member : op.val ∈ testOpcodes)
    (srcs : ∀ (k : Usize) b, Slice.index_usize a k = ok b → (k.val = 1 ∨ k.val = 2) → F0Src b)
    (good : Good direct made s) :
    Post (FnLift.lift_guard s input a op idx) (fun out => Lifted direct made s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_guard at run
  simp only [testOpcodes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with member | member | member | member | member | member | member | member | member | member | member | member | member | member | member | member | member
  · obtain rfl : op = 39#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    compare_arm
  · obtain rfl : op = 40#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    compare_arm
  · obtain rfl : op = 41#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    compare_arm
  · obtain rfl : op = 42#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    compare_arm
  · obtain rfl : op = 43#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    compare_arm
  · obtain rfl : op = 44#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    compare_arm
  · obtain rfl : op = 45#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm
  · obtain rfl : op = 46#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm
  · obtain rfl : op = 47#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm
  · obtain rfl : op = 49#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm
  · obtain rfl : op = 50#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm
  · obtain rfl : op = 51#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm
  · obtain rfl : op = 53#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm
  · obtain rfl : op = 55#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm
  · obtain rfl : op = 77#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm
  · obtain rfl : op = 114#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm
  · obtain rfl : op = 129#u16 := UScalar.eq_of_val_eq (by simpa using member)
    reduce_at run
    unary_arm

/-! ## One instruction (the `emits` field of the admission table)

`EmitOk spec`: the lifter's dispatcher on an instruction of `spec`'s opcode and shape keeps the
rows good and the frame. Each entry's case is its arm of the old opcode split of
`lift_instr_f0`, moved out verbatim behind the common `emit_start` preamble. -/

/-- The `emits` field: one admitted instruction keeps the rows good and the frame. -/
def EmitOk (spec : OpSpec) : Prop :=
  ∀ {direct made : ssa.FuncId → Nat → Prop} (s : FnLift) (input : LiftInput) (idx b : Usize)
    (ins : beam.BeamInstr),
    input.m.code.val[idx.val]? = some ins → ins.opcode.val = spec.opcode → spec.shape ins →
    CallsDirect direct made input → Good direct made s → s.hstack.val = [] →
    Post (FnLift.lift_instr s input idx b) (fun out => Lifted direct made s out.2)

set_option hygiene false in
/-- Open the dispatcher at the instruction `ins` (`atIdx`, `insMem`). -/
scoped macro "emit_start" : tactic => `(tactic| (
  intro direct made s input idx b ins atIdx op shape calls good noHandler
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
  exact ⟨(close_steps step.1 _ (by simp [LiftF0Compact.F0TermOut, beamc_core.abi.EXC_ERROR]) finRun).1, step.2.1.trans ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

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
    exact ⟨(close_steps good _ (by trivial) finRun).1, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Steps.refl good).lifted

theorem emit_move : EmitOk specMove := by
  emit_start
  have h : ins.opcode = 64#u16 := UScalar.eq_of_val_eq (by simpa [specMove] using op)
  rw [h] at run
  reduce_at run
  have srcOk := shape.1
  obtain ⟨ba, baAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨baInside, baEq⟩ := vidx_ok _ _ _ baAt
  have src : F0Src ba := srcOk ba (by rw [baEq]; exact List.getElem?_eq_getElem baInside)
  obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have first := read_f0 s input ba idx src good _ readRun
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
  have step := lift_named_call_f0 s input _ idx good
    (fun a0 a1 n k c st j args at0 n0 at1 k1 imp xs => calls.1 ins insMem h a0 a1 n k c st j args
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

/-- `test_heap`: `lift_stack` emits one `HeapCheck`. -/
theorem emit_testHeap : EmitOk specTestHeap := by
  emit_start
  have h : ins.opcode = 16#u16 := UScalar.eq_of_val_eq (by simpa [specTestHeap] using op)
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, stackRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step : Steps direct made s s1 := by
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

theorem emit_makeFun : EmitOk specMakeFun := by
  emit_start
  have h : ins.opcode = 171#u16 := UScalar.eq_of_val_eq (by simpa [specMakeFun] using op)
  obtain ⟨i, r, l, argsEq, freeSrc⟩ := shape
  rw [h] at run
  reduce_at run
  obtain ⟨⟨r, s1⟩, funRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have step := lift_make_fun_f0 s input _ idx good
    (fun l' at2 x member => by
      simp only [BeamcProofs.Ssa.deref_val, argsEq] at at2
      obtain rfl := beam.BeamArg.List.inj (Option.some.inj at2).symm
      exact (freeSrc x member).src)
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
    exact fSrc.f0Src) _ run

private theorem index_some {α : Type} {sl : Slice α} {k : Usize} {b : α}
    (h : Slice.index_usize sl k = ok b) : sl.val[k.val]? = some b := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h
  exact List.getElem?_eq_getElem inside

/-- The operands a guard reads (index 1, and 2 for a comparison) are F0 sources. -/
private theorem guard_srcs {ins : beam.BeamInstr} {l : U32} {rest : List beam.BeamArg}
    (argsEq : ins.args.val = .Label l :: rest) (sources : ∀ a ∈ rest, F0Src a) :
    ∀ (k : Usize) b, Slice.index_usize (alloc.vec.Vec.deref ins.args) k = ok b → 1 ≤ k.val → F0Src b := by
  intro k b hb hk
  apply sources
  have e : (alloc.vec.Vec.deref ins.args).val = .Label l :: rest := by
    rw [BeamcProofs.Ssa.deref_val, argsEq]
  have hx := index_some hb
  rw [e] at hx
  obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
  rw [hj, List.getElem?_cons_succ] at hx
  exact List.mem_of_getElem? hx

theorem emit_test {o : Nat} (member : o ∈ testOpcodes) : EmitOk (specTest o) := by
  emit_start
  obtain ⟨l, rest, argsEq, _, _, sources⟩ := shape
  have srcs := guard_srcs argsEq sources
  have opv : ins.opcode.val = o := by simpa [specTest] using op
  simp only [testOpcodes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : ins.opcode = 39#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 40#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 41#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 42#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 43#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 44#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 45#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 46#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 47#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 49#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 50#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 51#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 53#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 55#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 77#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 114#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step
  · have h : ins.opcode = 129#u16 := UScalar.eq_of_val_eq (by simp [opv])
    rw [h] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, guardRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have step := lift_guard_f0 (direct := direct) (made := made) s input _ _ idx (by decide)
      (fun k b hb hk => srcs k b hb (by omega)) good _ guardRun
    forward_state <;> exact step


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
    exact ⟨(close_steps good _ (by trivial) finRun).1, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (Steps.refl good).lifted
/-- Clearing the Y bindings (`kill_y`) touches only the registers: the rows, the frame and the
cursor stay. -/
theorem kill_y_steps (s : FnLift) (good : Good direct made s) :
    Post (FnLift.kill_y s) (fun after => Steps direct made s after) := by
  intro after run
  rw [(LiftFrame.kill_y_fields run).1]
  exact ⟨good, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- `init_yregs`: one `ConstNil` row and one register write per listed Y register. -/
theorem lift_init_yregs_f0 (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : Good direct made s) :
    Post (FnLift.lift_init_yregs s input a idx) (fun out => Steps direct made s out.2) := by
  rintro ⟨res, after⟩ run
  unfold FnLift.lift_init_yregs at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  unfold FnLift.lift_init_yregs_loop at run
  refine LiftEmissionGrowth.post_loop (invariant := fun (c : FnLift × Usize) => Steps direct made s c.1)
    (property := fun out : (core.result.Result Unit CompileError) × FnLift => Steps direct made s out.2)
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
  have step : Steps direct made s s1 := by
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
  have step : Steps direct made s s1 := by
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
  have step : Steps direct made s s1 := by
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
  have step : Steps direct made s s1 := by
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

/-- **The `emits` field of every entry.** -/
theorem emits_all : ∀ spec ∈ admittedSpecs, EmitOk spec :=
  forall_spec emit_label emit_funcInfo emit_intCodeEnd emit_call emit_callLast emit_callOnly emit_return
    emit_move emit_callExtOnly emit_line emit_testHeap
    emit_callFun emit_makeFun emit_callFun2 emit_jump emit_allocate emit_allocateHeap emit_deallocate
    emit_initYregs (fun _ member => emit_test member)

/-- One admitted instruction keeps the rows good and the frame. -/
theorem lift_instr_f0 (s : FnLift) (input : LiftInput) (idx b : Usize)
    (code : ∀ ins ∈ input.m.code.val, Admitted ins) (calls : CallsDirect direct made input)
    (good : Good direct made s) (noHandler : s.hstack.val = []) :
    Post (FnLift.lift_instr s input idx b) (fun out => Lifted direct made s out.2) := by
  rintro ⟨res, after⟩ run
  have run' := run
  unfold FnLift.lift_instr at run'
  obtain ⟨ins, indexed, _⟩ := (bind_eq_ok _ _ _).mp run'
  obtain ⟨inside, insEq⟩ := vidx_ok _ _ _ indexed
  have atIdx : input.m.code.val[idx.val]? = some ins := by
    rw [insEq]; exact List.getElem?_eq_getElem inside
  obtain ⟨spec, mem, op, shape, _⟩ := code ins (insEq ▸ List.getElem_mem inside)
  exact emits_all spec mem s input idx b ins atIdx op shape calls good noHandler _ run

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows
