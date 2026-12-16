import BeamcCore.Lift.Funs

/-! **The F0 admission table (C3 design 12-15, Level 0).** An instruction is admitted when one
entry of `admittedSpecs` names its opcode and its operand shape holds, and every operand is an F0
operand. `LiftHopGeneric.F0Only` is `Admitted` for every instruction of the real program.

Each per-opcode fact the lift hop needs is one theorem of the form `∀ s ∈ admittedSpecs, Field s`,
proved by one `forall_spec` dispatch whose cases are that opcode's existing lemmas. Consumers
destructure `Admitted` and apply the field theorem; they never case-split on the opcode.

**Adding an opcode.**
1. Add its `OpSpec` here (opcode + operand shape) and list it in `admittedSpecs` and in
   `forall_spec`; the narrow build's check must imply its shape (`Top/Narrow.lean`,
   `narrow_instr_true`).
2. Add its case to each field theorem (the build fails at each one that lacks it):
   * width: `Top/LiftHopF0Decodes.lean` `width_all` (`Frontend.instructionWidth = 1`);
   * lowering: `Top/LiftHopF0Lowered.lean` `lowers_all` (one `LiftAdmitKinds.AdmittedSource`);
   * emitter: `Sim/BeamToSsa/LiftF0Emit.lean` `emits_all` (the lifter keeps the rows good);
   * decode projection: `Top/DecodeProj.lean` `projects_all` (the reference front end lowers it);
   * placed site: `Top/LiftAdmitPlaced.lean` `placed_all` (continuing site and frame, or stop site).
3. Opcode-only facts (`handlerOpcode`, no `allocate`, not `try`/`catch`) are `decide` over
   `admittedSpecs` and need no case. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Rows

open Aeneas Aeneas.Std Result beamc_core
open BeamcCore.Lift

/-- The sources an F0 `move` reads: an x register, an atom, `[]`, or a small integer. -/
def F0Src : beam.BeamArg → Prop
  | .XReg _ | .Atom _ | .Nil => True
  | .LiteralInt v => ssa.program.small_fits v = ok true
  | _ => False

/-- A scalar operand of an F0 instruction: `u`, an atom, `[]`, an integer, an x register or a label
(no y or float register: `compute_layout` then counts only x registers). -/
def F0Leaf : beam.BeamArg → Prop
  | .Unsigned _ | .Atom _ | .Nil | .LiteralInt _ | .XReg _ | .Label _ => True
  | _ => False

/-- An operand of an F0 instruction: a scalar operand, or a list of them (`make_fun3`'s free
variables, `makeFunShape`). -/
def F0Arg : beam.BeamArg → Prop
  | .List l => ∀ a ∈ l.val, F0Leaf a
  | a => F0Leaf a

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows

namespace BeamcProofs.Sim.BeamToSsa.LiftAdmit

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (F0Src F0Arg)

/-- One admitted BEAM opcode: its number and the operand shape the proofs rely on. -/
structure OpSpec where
  opcode : Nat
  shape : beam.BeamInstr → Prop

/-! ### Operand shapes -/

/-- `move Src Dst`: an F0 source into an x register (`MOVE-DST-PLAIN`, narrowed to x for `F0NoY`). -/
def moveShape (ins : beam.BeamInstr) : Prop :=
  (∀ a, ins.args.val[0]? = some a → F0Src a) ∧ (∀ a b, ins.args.val = [a, b] → ∃ r, b = .XReg r)

/-- `call Arity Label` / `call_only Arity Label`: a local call of at most 255 arguments. -/
def localCallShape (ins : beam.BeamInstr) : Prop :=
  ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255

/-- `call_last Arity Label 0`: a local tail call of at most 255 arguments that frees no stack. -/
def callLastShape (ins : beam.BeamInstr) : Prop :=
  ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l, .Unsigned 0#u64] ∧ a.val ≤ 255

/-- `call_ext_only Arity Import`: at most 255 arguments (`CALL-ARITY-BELOW`). -/
def callExtOnlyShape (ins : beam.BeamInstr) : Prop :=
  ∀ n i, ins.args.val = [.Unsigned n, .Unsigned i] → n.val ≤ 255

/-- `make_fun3 Index Dst [Free...]`: a FunT index, an x register destination, and a list of
free variables (`ssa::program::make_fun_narrow`). -/
def makeFunShape (ins : beam.BeamInstr) : Prop :=
  ∃ (i : U64) (r : U32) (l : alloc.vec.Vec beam.BeamArg), ins.args.val = [.Unsigned i, .XReg r, .List l]

/-- `call_fun Arity`: a closure call of at most 255 arguments. -/
def callFunShape (ins : beam.BeamInstr) : Prop :=
  ∃ n : U64, ins.args.val = [.Unsigned n] ∧ n.val ≤ 255

/-- `call_fun2 Tag Arity Func`: a closure call of at most 255 arguments. -/
def callFun2Shape (ins : beam.BeamInstr) : Prop :=
  ∃ (tag f : beam.BeamArg) (n : U64), ins.args.val = [tag, .Unsigned n, f] ∧ n.val ≤ 255

/-- `is_function Fail Src`. -/
def isFunctionShape (ins : beam.BeamInstr) : Prop :=
  ∃ (l : U32) (src : beam.BeamArg), ins.args.val = [.Label l, src]

/-- `is_function2 Fail Src Arity`. -/
def isFunction2Shape (ins : beam.BeamInstr) : Prop :=
  ∃ (l : U32) (src arity : beam.BeamArg), ins.args.val = [.Label l, src, arity]

/-! ### The table -/

def specLabel : OpSpec := ⟨1, fun _ => True⟩
def specFuncInfo : OpSpec := ⟨2, fun _ => True⟩
def specIntCodeEnd : OpSpec := ⟨3, fun _ => True⟩
def specCall : OpSpec := ⟨4, localCallShape⟩
def specCallLast : OpSpec := ⟨5, callLastShape⟩
def specCallOnly : OpSpec := ⟨6, localCallShape⟩
def specReturn : OpSpec := ⟨19, fun _ => True⟩
def specMove : OpSpec := ⟨64, moveShape⟩
def specCallExtOnly : OpSpec := ⟨78, callExtOnlyShape⟩
def specLine : OpSpec := ⟨153, fun _ => True⟩
def specTestHeap : OpSpec := ⟨16, fun _ => True⟩
def specCallFun : OpSpec := ⟨75, callFunShape⟩
def specIsFunction : OpSpec := ⟨77, isFunctionShape⟩
def specIsFunction2 : OpSpec := ⟨115, isFunction2Shape⟩
def specMakeFun : OpSpec := ⟨171, makeFunShape⟩
def specCallFun2 : OpSpec := ⟨178, callFun2Shape⟩

/-- **The admitted opcodes.** Order is irrelevant; opcodes are distinct (`opcodes_nodup`). -/
def admittedSpecs : List OpSpec :=
  [specLabel, specFuncInfo, specIntCodeEnd, specCall, specCallLast, specCallOnly, specReturn, specMove,
    specCallExtOnly, specLine, specTestHeap, specCallFun, specIsFunction, specIsFunction2, specMakeFun,
    specCallFun2]

theorem mem_label : specLabel ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_funcInfo : specFuncInfo ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_intCodeEnd : specIntCodeEnd ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_call : specCall ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_callLast : specCallLast ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_callOnly : specCallOnly ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_return : specReturn ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_move : specMove ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_callExtOnly : specCallExtOnly ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_line : specLine ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_testHeap : specTestHeap ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_callFun : specCallFun ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_isFunction : specIsFunction ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_isFunction2 : specIsFunction2 ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_makeFun : specMakeFun ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_callFun2 : specCallFun2 ∈ admittedSpecs := by simp [admittedSpecs]

/-- **An admitted instruction (replaces `F0Instr`).** -/
def Admitted (ins : beam.BeamInstr) : Prop :=
  ∃ s ∈ admittedSpecs, ins.opcode.val = s.opcode ∧ s.shape ins ∧ ∀ a ∈ ins.args.val, F0Arg a

/-- **The one dispatch over the table.** A field theorem `∀ s ∈ admittedSpecs, P s` is this
applied to one lemma per opcode. -/
theorem forall_spec {P : OpSpec → Prop} (label : P specLabel) (funcInfo : P specFuncInfo)
    (intCodeEnd : P specIntCodeEnd) (call : P specCall) (callLast : P specCallLast)
    (callOnly : P specCallOnly) (ret : P specReturn) (move : P specMove)
    (callExtOnly : P specCallExtOnly) (line : P specLine) (testHeap : P specTestHeap)
    (callFun : P specCallFun) (isFunction : P specIsFunction) (isFunction2 : P specIsFunction2)
    (makeFun : P specMakeFun) (callFun2 : P specCallFun2) :
    ∀ s ∈ admittedSpecs, P s := by
  intro s mem
  simp only [admittedSpecs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> assumption

theorem opcodes_eq : admittedSpecs.map OpSpec.opcode =
    [1, 2, 3, 4, 5, 6, 19, 64, 78, 153, 16, 75, 77, 115, 171, 178] := rfl

theorem opcodes_nodup : (admittedSpecs.map OpSpec.opcode).Nodup := by
  rw [opcodes_eq]; decide

theorem opcodes_small : ∀ s ∈ admittedSpecs, s.opcode < 2 ^ 16 :=
  forall_spec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Two entries with one opcode are one entry. -/
theorem spec_eq {s t : OpSpec} (hs : s ∈ admittedSpecs) (ht : t ∈ admittedSpecs)
    (op : s.opcode = t.opcode) : s = t :=
  List.inj_on_of_nodup_map opcodes_nodup hs ht op

namespace Admitted

variable {ins : beam.BeamInstr}

theorem args (h : Admitted ins) : ∀ a ∈ ins.args.val, F0Arg a := by
  obtain ⟨_, _, _, _, args⟩ := h; exact args

theorem opcode_mem (h : Admitted ins) : ins.opcode.val ∈ admittedSpecs.map OpSpec.opcode := by
  obtain ⟨s, mem, op, _⟩ := h
  exact List.mem_map.mpr ⟨s, mem, op.symm⟩

/-- The shape of the entry an admitted instruction's opcode names. -/
theorem shape_of (h : Admitted ins) {s : OpSpec} (mem : s ∈ admittedSpecs) (op : ins.opcode.val = s.opcode) :
    s.shape ins := by
  obtain ⟨t, tmem, top, sh, _⟩ := h
  obtain rfl := spec_eq mem tmem (op.symm.trans top)
  exact sh

/-- The admitted opcodes as `u16` literals, for opcode-only facts (`rw` then `decide`). -/
theorem opcode_cases (h : Admitted ins) :
    ins.opcode = 1#u16 ∨ ins.opcode = 2#u16 ∨ ins.opcode = 3#u16 ∨ ins.opcode = 4#u16 ∨
      ins.opcode = 5#u16 ∨ ins.opcode = 6#u16 ∨ ins.opcode = 19#u16 ∨
      ins.opcode = 64#u16 ∨ ins.opcode = 78#u16 ∨ ins.opcode = 153#u16 ∨ ins.opcode = 16#u16 ∨
      ins.opcode = 75#u16 ∨ ins.opcode = 77#u16 ∨ ins.opcode = 115#u16 ∨ ins.opcode = 171#u16 ∨
      ins.opcode = 178#u16 := by
  have member := h.opcode_mem
  rw [opcodes_eq] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact .inl (UScalar.eq_of_val_eq (by simp [h]))
  · exact .inr (.inl (UScalar.eq_of_val_eq (by simp [h])))
  · exact .inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))
  · exact .inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))
  · exact .inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (UScalar.eq_of_val_eq (by simp [h]))))))))))))))))

theorem move (h : Admitted ins) (op : ins.opcode.val = 64) : moveShape ins :=
  h.shape_of mem_move op

/-! Operand facts of one opcode, read from the entry its opcode names. -/

theorem moveSrc (h : Admitted ins) (op : ins.opcode = 64#u16) :
    ∀ a, ins.args.val[0]? = some a → F0Src a :=
  (h.move (by simp [op])).1

theorem moveDst (h : Admitted ins) (op : ins.opcode = 64#u16) :
    ∀ a b, ins.args.val = [a, b] → ∃ r, b = .XReg r :=
  (h.move (by simp [op])).2

theorem arity (h : Admitted ins) (op : ins.opcode = 78#u16) : callExtOnlyShape ins :=
  h.shape_of mem_callExtOnly (by simp [op, specCallExtOnly])

theorem call (h : Admitted ins) (op : ins.opcode = 4#u16) : localCallShape ins :=
  h.shape_of mem_call (by simp [op, specCall])

theorem callOnly (h : Admitted ins) (op : ins.opcode = 6#u16) : localCallShape ins :=
  h.shape_of mem_callOnly (by simp [op, specCallOnly])

theorem callLast (h : Admitted ins) (op : ins.opcode = 5#u16) : callLastShape ins :=
  h.shape_of mem_callLast (by simp [op, specCallLast])

theorem callFun (h : Admitted ins) (op : ins.opcode = 75#u16) : callFunShape ins :=
  h.shape_of mem_callFun (by simp [op, specCallFun])

theorem callFun2 (h : Admitted ins) (op : ins.opcode = 178#u16) : callFun2Shape ins :=
  h.shape_of mem_callFun2 (by simp [op, specCallFun2])

theorem isFunction (h : Admitted ins) (op : ins.opcode = 77#u16) : isFunctionShape ins :=
  h.shape_of mem_isFunction (by simp [op, specIsFunction])

theorem isFunction2 (h : Admitted ins) (op : ins.opcode = 115#u16) : isFunction2Shape ins :=
  h.shape_of mem_isFunction2 (by simp [op, specIsFunction2])

theorem makeFun (h : Admitted ins) (op : ins.opcode = 171#u16) : makeFunShape ins :=
  h.shape_of mem_makeFun (by simp [op, specMakeFun])

end Admitted

/-! ### The certified build's allowlist

Every opcode the narrow build's `CERTIFIED_OPCODES` lets through has an entry (the direction
soundness needs; `narrow_instr_true` proves `Admitted` with each entry's shape). Today the two
lists are equal; an entry the build does not let through would be harmless. -/

open BeamcCore.Lift in
theorem certified_sub_admitted :
    ∀ o ∈ ssa.program.CERTIFIED_OPCODES.val, o.val ∈ admittedSpecs.map OpSpec.opcode := by
  rw [opcodes_eq]
  simp [ssa.program.CERTIFIED_OPCODES, Array.make]

end BeamcProofs.Sim.BeamToSsa.LiftAdmit
