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

/-- An atomic operand of an F0 instruction: `u`, an atom, `[]`, an integer or an x register (no y or
float register: `compute_layout` counts only x registers). -/
def F0Atom : beam.BeamArg → Prop
  | .Unsigned _ | .Atom _ | .Nil | .LiteralInt _ | .XReg _ | .Label _ => True
  | _ => False

/-- An operand of an F0 instruction: an atomic one, or one level of a list of atomic ones (the
record operations' field lists; `compute_layout` reads the elements through `max_reg_in`). -/
def F0Arg : beam.BeamArg → Prop
  | .List l => ∀ b ∈ l.val, F0Atom b
  | a => F0Atom a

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

/-- `jump Label`: one label operand. -/
def jumpShape (ins : beam.BeamInstr) : Prop :=
  ∃ l : U32, ins.args.val = [.Label l]

/-- `call_ext_only Arity Import`: at most 255 arguments (`CALL-ARITY-BELOW`). -/
def callExtOnlyShape (ins : beam.BeamInstr) : Prop :=
  ∀ n i, ins.args.val = [.Unsigned n, .Unsigned i] → n.val ≤ 255

/-- A test of opcode `op` of the tests/branches family: a fail label naming a block (not 0), then the
F0 sources the lifter reads into one value each, two for a comparison (`op ≤ 44`) and one for a type
test. -/
def testShape (op : Nat) (ins : beam.BeamInstr) : Prop :=
  ∃ (l : U32) (rest : List beam.BeamArg), ins.args.val = .Label l :: rest ∧ l.val ≠ 0 ∧
    rest.length = (if op ≤ 44 then 2 else 1) ∧ ∀ a ∈ rest, F0Src a

/-- The comparisons (`is_lt` .. `is_ne_exact`, 39–44) and type tests the narrow build admits
(`ssa::program::test_opcode`): those the reference front end lowers (`Frontend.lowerInstruction`).
The type guards it decodes as `LiftGuard.SourceGuard` (`is_atom` 48, `is_nil` 52,
`is_nonempty_list` 56, `is_tuple` 57, `test_arity` 58) are not admitted: their source is no
reference instruction. -/
def testOpcodes : List Nat :=
  [39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 55, 77, 114, 129]

/-- A `select_val` case key the lifter's table takes (`switch_key` gives `some`;
`ssa::program::switch_key_narrow`): an atom, a small integer literal, or an unsigned integer
below `2 ^ 59`. -/
def SwitchKeyShape : beam.BeamArg → Prop
  | .Atom _ => True
  | .LiteralInt x => BeamcCore.Lift.ssa.program.small_fits x = ok true
  | .Unsigned n => n.val < 2 ^ 59
  | _ => False

/-- `select_val Src Fail [Key Label ...]` (`ssa::program::select_val_narrow`): an x register
subject, a nonzero fail label, and a list of whole key/label pairs (every even position has a
label after it) whose keys take the lifter's table path and whose targets are nonzero labels. -/
def selectValShape (ins : beam.BeamInstr) : Prop :=
  ∃ (r f : U32) (l : alloc.vec.Vec beam.BeamArg), ins.args.val = [.XReg r, .Label f, .List l] ∧
    f.val ≠ 0 ∧
    (∀ (m : Nat) (a : beam.BeamArg), m % 2 = 0 → l.val[m]? = some a →
      m + 1 < l.val.length ∧ SwitchKeyShape a) ∧
    ∀ (m : Nat) (a : beam.BeamArg), m % 2 = 1 → l.val[m]? = some a → ∃ g : U32, a = .Label g ∧ g.val ≠ 0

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
def specJump : OpSpec := ⟨61, jumpShape⟩
def specTest (op : Nat) : OpSpec := ⟨op, testShape op⟩
def specSelectVal : OpSpec := ⟨59, selectValShape⟩
/-- `select_tuple_arity Src Fail [Arity Label ...]` (60): the shape of `select_val` (one narrow check,
`ssa::program::select_val_narrow`, and one table-dispatch site with kind `TupleArity`). -/
def specSelectTupleArity : OpSpec := ⟨60, selectValShape⟩

/-- **The admitted opcodes.** Order is irrelevant; opcodes are distinct (`opcodes_nodup`). -/
def admittedSpecs : List OpSpec :=
  [specLabel, specFuncInfo, specIntCodeEnd, specCall, specCallLast, specCallOnly, specReturn, specMove,
    specCallExtOnly, specLine, specTestHeap, specJump, specSelectVal,
    specSelectTupleArity] ++ testOpcodes.map specTest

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
theorem mem_jump : specJump ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_selectVal : specSelectVal ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_selectTupleArity : specSelectTupleArity ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_test {op : Nat} (member : op ∈ testOpcodes) : specTest op ∈ admittedSpecs := by
  simp only [admittedSpecs, List.mem_append, List.mem_map]
  exact .inr ⟨op, member, rfl⟩

/-- **An admitted instruction (replaces `F0Instr`).** -/
def Admitted (ins : beam.BeamInstr) : Prop :=
  ∃ s ∈ admittedSpecs, ins.opcode.val = s.opcode ∧ s.shape ins ∧ ∀ a ∈ ins.args.val, F0Arg a

/-- **The one dispatch over the table.** A field theorem `∀ s ∈ admittedSpecs, P s` is this
applied to one lemma per opcode. -/
theorem forall_spec {P : OpSpec → Prop} (label : P specLabel) (funcInfo : P specFuncInfo)
    (intCodeEnd : P specIntCodeEnd) (call : P specCall) (callLast : P specCallLast)
    (callOnly : P specCallOnly) (ret : P specReturn) (move : P specMove)
    (callExtOnly : P specCallExtOnly) (line : P specLine) (testHeap : P specTestHeap)
    (jump : P specJump) (selectVal : P specSelectVal) (selectTupleArity : P specSelectTupleArity)
    (test : ∀ op ∈ testOpcodes, P (specTest op)) :
    ∀ s ∈ admittedSpecs, P s := by
  intro s mem
  simp only [admittedSpecs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    ⟨op, member, rfl⟩
  all_goals first | assumption | exact test op member

theorem opcodes_eq : admittedSpecs.map OpSpec.opcode =
    [1, 2, 3, 4, 5, 6, 19, 64, 78, 153, 16, 61, 59, 60, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 55,
      77, 114, 129] := rfl

theorem opcodes_nodup : (admittedSpecs.map OpSpec.opcode).Nodup := by
  rw [opcodes_eq]; decide

theorem opcodes_small : ∀ s ∈ admittedSpecs, s.opcode < 2 ^ 16 := by
  intro s mem
  have member := List.mem_map_of_mem (f := OpSpec.opcode) mem
  rw [opcodes_eq] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  omega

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

/-- The admitted opcodes are none of the handler opcodes (`try` 104, `try_end` 105, `try_case` 106,
`catch` 62, `catch_end` 63, `try_case_end` 136). -/
theorem opcode_not_handler (h : Admitted ins) :
    ins.opcode.val ≠ 62 ∧ ins.opcode.val ≠ 63 ∧ ins.opcode.val ≠ 104 ∧ ins.opcode.val ≠ 105 ∧
      ins.opcode.val ≠ 106 ∧ ins.opcode.val ≠ 136 := by
  have member := h.opcode_mem
  rw [opcodes_eq] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  omega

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

theorem jump (h : Admitted ins) (op : ins.opcode = 61#u16) : jumpShape ins :=
  h.shape_of mem_jump (by simp [op, specJump])

/-- The table keys of a `select_val` shape (`LiftSelectKeys.SwitchKeys`'s form). -/
theorem selectVal_keys {l : List beam.BeamArg}
    (keys : ∀ (m : Nat) (a : beam.BeamArg), m % 2 = 0 → l[m]? = some a → m + 1 < l.length ∧ SwitchKeyShape a) :
    ∀ (m : Nat) (a : beam.BeamArg), m % 2 = 0 → m + 1 < l.length → l[m]? = some a → SwitchKeyShape a :=
  fun m a ev _ at' => (keys m a ev at').2

theorem selectVal (h : Admitted ins) (op : ins.opcode = 59#u16) : selectValShape ins :=
  h.shape_of mem_selectVal (by simp [op, specSelectVal])

theorem selectTupleArity (h : Admitted ins) (op : ins.opcode = 60#u16) : selectValShape ins :=
  h.shape_of mem_selectTupleArity (by simp [op, specSelectTupleArity])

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
