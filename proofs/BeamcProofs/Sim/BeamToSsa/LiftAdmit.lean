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

/-- The sources an F0 `move` reads: an x or y register, an atom, `[]`, a small integer, or a module
literal (`move {literal, i}`, the literal-move switch; a literal only into an x register, `moveShape`). -/
def F0Src : beam.BeamArg → Prop
  | .XReg _ | .YReg _ | .Atom _ | .Nil | .LiteralRef _ => True
  | .LiteralInt v => ssa.program.small_fits v = ok true
  | _ => False

/-- A `make_fun3` free variable of F0: an x register, an atom, `[]`, a small integer or a module
literal; not a y register (the narrow check takes any source: `makeFunWideShape`). -/
def F0SrcX : beam.BeamArg → Prop
  | .XReg _ | .Atom _ | .Nil | .LiteralRef _ => True
  | .LiteralInt v => ssa.program.small_fits v = ok true
  | _ => False

theorem F0SrcX.src {a : beam.BeamArg} (h : F0SrcX a) : F0Src a := by
  cases a <;> simp_all [F0SrcX, F0Src]

/-- A comparison operand of F0 (`is_eq_exact`): an x or y register, an atom, `[]`
or a small integer; not a module literal. -/
def F0CmpSrc : beam.BeamArg → Prop
  | .XReg _ | .YReg _ | .Atom _ | .Nil => True
  | .LiteralInt v => ssa.program.small_fits v = ok true
  | _ => False

theorem F0CmpSrc.src {a : beam.BeamArg} (h : F0CmpSrc a) : F0Src a := by
  cases a <;> simp_all [F0CmpSrc, F0Src]

/-- A scalar operand of an F0 instruction: `u`, an atom, `[]`, an integer, a plain x or y register,
a label, a module literal, the alloc list of a heap need (`test_heap`, `allocate_heap`) or an x
register with a type hint (no float register: `compute_layout` counts x and y registers only). -/
def F0Leaf : beam.BeamArg → Prop
  | .Unsigned _ | .Atom _ | .Nil | .LiteralInt _ | .XReg _ | .YReg _ | .Label _ | .LiteralRef _
  | .AllocList _ => True
  | .TypedReg _ isY _ => isY = false
  | _ => False

/-- An operand of an F0 instruction: a scalar operand, or a list of them (`make_fun3`'s free
variables, `makeFunShape`). -/
def F0Arg : beam.BeamArg → Prop
  | .List l => ∀ a ∈ l.val, F0Leaf a
  | a => F0Leaf a

end BeamcProofs.Sim.BeamToSsa.LiftF0Rows

namespace BeamcProofs.Sim.BeamToSsa.LiftAdmit

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (F0Src F0Arg F0SrcX F0CmpSrc)

/-- One admitted BEAM opcode: its number and the operand shape the proofs rely on. -/
structure OpSpec where
  opcode : Nat
  shape : beam.BeamInstr → Prop

/-! ### Operand shapes -/

/-- `move Src Dst`: an F0 source into a plain x or y register (`MOVE-DST-PLAIN`). -/
def moveShape (ins : beam.BeamInstr) : Prop :=
  (∀ a, ins.args.val[0]? = some a → F0Src a) ∧
    (∀ a b, ins.args.val = [a, b] → ∃ r, b = .XReg r ∨ (b = .YReg r ∧ ∀ i, a ≠ .LiteralRef i))

/-- `call Arity Label` / `call_only Arity Label`: a local call of at most 255 arguments. -/
def localCallShape (ins : beam.BeamInstr) : Prop :=
  ∃ (a : U64) (l : U32), ins.args.val = [.Unsigned a, .Label l] ∧ a.val ≤ 255

/-- `call_last Arity Label N`: a local tail call of at most 255 arguments after `deallocate N`
(the lifter drops every y binding, `kill_y`; the reference machine keeps y slots implicitly, so
`N` is read by neither). -/
def callLastShape (ins : beam.BeamInstr) : Prop :=
  ∃ (a : U64) (l : U32) (n : U64), ins.args.val = [.Unsigned a, .Label l, .Unsigned n] ∧ a.val ≤ 255

/-- `func_info Module Function Arity`: an arity of at most 255, the bound `CALL-ARITY-BELOW` places on
the calls (registered there, `scoreboard/ABI_ROWSAT.md`; OTP's `MAX_ARG`, 0 hello88 functions
refused). -/
def funcInfoShape (ins : beam.BeamInstr) : Prop :=
  ∃ (a b : beam.BeamArg) (n : U64), ins.args.val = [a, b, .Unsigned n] ∧ n.val ≤ 255

/-- `allocate StackNeed Live`: two unsigned counts. -/
def twoUnsignedShape (ins : beam.BeamInstr) : Prop :=
  ∃ (n m : U64), ins.args.val = [.Unsigned n, .Unsigned m]

/-- `allocate_heap StackNeed HeapNeed Live`: two unsigned counts around a heap need, which is a
number of words or an alloc list (what `Frontend.heapNeed` reads; the decoder checks it,
`heap_need_ok_true`). -/
def allocateHeapShape (ins : beam.BeamInstr) : Prop :=
  ∃ (n : U64) (h : beam.BeamArg) (m : U64), ins.args.val = [.Unsigned n, h, .Unsigned m]

/-- `deallocate N`. -/
def deallocateShape (ins : beam.BeamInstr) : Prop :=
  ∃ (n : U64), ins.args.val = [.Unsigned n]

/-- `init_yregs [y...]`: one list of plain y registers. -/
def initYregsShape (ins : beam.BeamInstr) : Prop :=
  ∃ items, ins.args.val = [.List items] ∧ ∀ a ∈ items.val, ∃ r, a = .YReg r

/-- `jump Label`: one label operand. -/
def jumpShape (ins : beam.BeamInstr) : Prop :=
  ∃ l : U32, ins.args.val = [.Label l]

/-- `call_ext_only Arity Import`: at most 255 arguments (`CALL-ARITY-BELOW`). -/
def callExtOnlyShape (ins : beam.BeamInstr) : Prop :=
  ∀ n i, ins.args.val = [.Unsigned n, .Unsigned i] → n.val ≤ 255

/-- `make_fun3 Index Dst [Free...]`: a FunT index, an x register destination, and a list of
free variables, each an F0 source (`ssa::program::make_fun_narrow` takes more: `makeFunWideShape`). -/
def makeFunShape (ins : beam.BeamInstr) : Prop :=
  ∃ (i : U64) (r : U32) (l : alloc.vec.Vec beam.BeamArg), ins.args.val = [.Unsigned i, .XReg r, .List l] ∧
    ∀ a ∈ l.val, F0SrcX a

/-- `call_fun Arity`: a closure call of at most 255 arguments. -/
def callFunShape (ins : beam.BeamInstr) : Prop :=
  ∃ n : U64, ins.args.val = [.Unsigned n] ∧ n.val ≤ 255

/-- The closure operand of an F0 `call_fun2`: an F0 source that is not a module literal (an x
register, plain or typed, an atom, `[]` or a small integer; a literal closure call is not admitted). -/
def F0FunSrc : beam.BeamArg → Prop
  | .XReg _ | .Atom _ | .Nil => True
  | .TypedReg _ isY _ => isY = false
  | .LiteralInt v => BeamcCore.Lift.ssa.program.small_fits v = ok true
  | _ => False

/-- A `call_fun2` closure operand that names an X register (plain or with a type hint). -/
def isXRegOrTyped (a : beam.BeamArg) (r : U32) : Prop :=
  a = .XReg r ∨ ∃ ty, a = .TypedReg r false ty

/-- `call_fun2 Tag Arity Func`: a closure call of at most 255 arguments of an F0 closure operand
(`F0FunSrc`). -/
def callFun2Shape (ins : beam.BeamInstr) : Prop :=
  ∃ (tag f : beam.BeamArg) (n : U64), ins.args.val = [tag, .Unsigned n, f] ∧ n.val ≤ 255 ∧ F0FunSrc f

/-- `swap R1 R2` between two x registers. The certified build takes `swap` of any registers by
`LiftAdmitWide.wideOps`; this entry stays as the F0 case. -/
def swapShape (ins : beam.BeamInstr) : Prop :=
  ∃ (a b : U32), ins.args.val = [.XReg a, .XReg b]

/-- `get_hd Src Dst` from an x register into an x register (`LiftB0Tuples.cons_element_site`; a y
operand waits for the frame family). -/
def getHdShape (ins : beam.BeamInstr) : Prop :=
  ∃ (a b : U32), ins.args.val = [.XReg a, .XReg b]

/-- `is_eq_exact Fail A B`: a fail label other than 0 (a block, not the exception edge) and two
comparison operands (the build itself takes any comparison, `data_opcode`). -/
def eqExactShape (ins : beam.BeamInstr) : Prop :=
  ∃ (l : U32) (a b : beam.BeamArg), ins.args.val = [.Label l, a, b] ∧ l.val ≠ 0 ∧ F0CmpSrc a ∧ F0CmpSrc b

/-- A `select_val` / `select_tuple_arity` key of the table path (`switch_key_shape`): an atom, a small integer, or an
unsigned below `2 ^ 59`. -/
def F0SwitchKey : beam.BeamArg → Prop
  | .Atom _ => True
  | .LiteralInt x => BeamcCore.Lift.ssa.program.small_fits x = ok true
  | .Unsigned n => n.val < 2 ^ 59
  | _ => False

/-- `a` is x register `r`, plain or with a type hint: an F0 select's subject (`reg_subject` takes y registers too: `selectWideShape`). -/
def XSubject (a : beam.BeamArg) (r : U32) : Prop :=
  a = .XReg r ∨ ∃ hint, a = .TypedReg r false hint

theorem XSubject.f0Arg {a : beam.BeamArg} {r : U32} (h : XSubject a r) : F0Arg a := by
  rcases h with rfl | ⟨hint, rfl⟩ <;> simp [F0Arg, LiftF0Rows.F0Leaf]

/-- The lifter reads a hinted x register as the register. -/
theorem XSubject.read_eq {a : beam.BeamArg} {r : U32} (h : XSubject a r)
    (s : BeamcCore.Lift.ssa.lift.FnLift) (input : BeamcCore.Lift.ssa.lift.LiftInput) (at' : Usize) :
    BeamcCore.Lift.ssa.lift.FnLift.read s input a at' =
      BeamcCore.Lift.ssa.lift.FnLift.read s input (.XReg r) at' := by
  rcases h with rfl | ⟨hint, rfl⟩
  · rfl
  · simp [BeamcCore.Lift.ssa.lift.FnLift.read, BeamcCore.Lift.ssa.lift.FnLift.rid]

/-- `select_val` / `select_tuple_arity Src Fail [Key, Label, ...]`: an x register subject (`XSubject`), a non-zero fail label, and an
even list of at least two pairs, each a table key (`F0SwitchKey`) and a non-zero label
(`select_val_narrow`; a one-pair `select_val` lowers by its fallthrough pc, scope `SELECT-ONE-PAIR`). -/
def selectValShape (ins : beam.BeamInstr) : Prop :=
  ∃ (a : beam.BeamArg) (r f : U32) (items : alloc.vec.Vec beam.BeamArg),
    ins.args.val = [a, .Label f, .List items] ∧ XSubject a r ∧ f.val ≠ 0 ∧ items.val.length % 2 = 0 ∧ 4 ≤ items.val.length ∧
    ∀ (k : Nat) (hk : k < items.val.length),
      (k % 2 = 0 → F0SwitchKey items.val[k]) ∧ (k % 2 = 1 → ∃ l : U32, items.val[k] = .Label l ∧ l.val ≠ 0)

/-- A switch's operands with a subject that meets `subject`; otherwise `selectValShape`. The certified
build takes any register (`LiftAdmitWide.selectWideShape`). -/
def selectShape (subject : beam.BeamArg → Prop) (ins : beam.BeamInstr) : Prop :=
  ∃ (a : beam.BeamArg) (f : U32) (items : alloc.vec.Vec beam.BeamArg),
    ins.args.val = [a, .Label f, .List items] ∧ subject a ∧ f.val ≠ 0 ∧ items.val.length % 2 = 0 ∧ 4 ≤ items.val.length ∧
    ∀ (k : Nat) (hk : k < items.val.length),
      (k % 2 = 0 → F0SwitchKey items.val[k]) ∧ (k % 2 = 1 → ∃ l : U32, items.val[k] = .Label l ∧ l.val ≠ 0)

theorem selectShape.any {subject : beam.BeamArg → Prop} {ins : beam.BeamInstr} (h : selectShape subject ins) :
    selectShape (fun _ => True) ins := by
  obtain ⟨a, f, items, args, _, rest⟩ := h
  exact ⟨a, f, items, args, trivial, rest⟩

theorem selectValShape.any {ins : beam.BeamInstr} (h : selectValShape ins) : selectShape (fun _ => True) ins := by
  obtain ⟨a, _, f, items, args, _, rest⟩ := h
  exact ⟨a, f, items, args, trivial, rest⟩

/-! ### The table -/

def specLabel : OpSpec := ⟨1, fun _ => True⟩
def specFuncInfo : OpSpec := ⟨2, funcInfoShape⟩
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
def specMakeFun : OpSpec := ⟨171, makeFunShape⟩
def specCallFun2 : OpSpec := ⟨178, callFun2Shape⟩
def specJump : OpSpec := ⟨61, jumpShape⟩
def specAllocate : OpSpec := ⟨12, twoUnsignedShape⟩
def specAllocateHeap : OpSpec := ⟨13, allocateHeapShape⟩
def specDeallocate : OpSpec := ⟨18, deallocateShape⟩
def specInitYregs : OpSpec := ⟨172, initYregsShape⟩
def specSwap : OpSpec := ⟨169, swapShape⟩
def specGetHd : OpSpec := ⟨162, getHdShape⟩
def specEqExact : OpSpec := ⟨43, eqExactShape⟩
def specSelectVal : OpSpec := ⟨59, selectValShape⟩
def specSelectArity : OpSpec := ⟨60, selectValShape⟩

/-- `nif_start` (no operands), a `-nifs` stub's check. Its five fields are proved (`width_nifStart`,
`proj_nifStart`, `lowers_nifStart`, `emit_nifStart`, `LiftNifLoaded.placed_nifStart_proved`).
Its decode projection rests on the validator's module prologue (no instruction but
`label` / `line` before the first `func_info`, `beam::validate::check_prologue`):
`Frontend.lowerNifStart` reads the nearest earlier `func_info`. -/
def nifStartShape (ins : beam.BeamInstr) : Prop := ins.args.val = []

def specNifStart : OpSpec := ⟨179, nifStartShape⟩

/-- **The admitted opcodes.** Order is irrelevant; opcodes are distinct (`opcodes_nodup`). -/
def admittedSpecs : List OpSpec :=
  [specLabel, specFuncInfo, specIntCodeEnd, specCall, specCallLast, specCallOnly, specReturn, specMove,
    specCallExtOnly, specLine, specTestHeap, specCallFun, specMakeFun, specCallFun2, specJump,
    specAllocate, specAllocateHeap, specDeallocate, specInitYregs, specSwap, specGetHd, specEqExact,
    specSelectVal, specSelectArity, specNifStart]

/-- **The admitted opcodes the reference front end does not lower** (`Frontend.lowerInstruction` is
`none` on them): `swap` lowers only through `LiftGuard.decodeData` to a `.data` source instruction,
`select_val` and `select_tuple_arity` only through `LiftGuard.decodeSelect` to a `.select` one. Every other admitted opcode
lowers through the reference front end (`LiftHopF0Lowered.f0_lowered_reference`). -/
def dataOpcodes : List Nat := [169, 59, 60]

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
theorem mem_makeFun : specMakeFun ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_callFun2 : specCallFun2 ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_jump : specJump ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_allocate : specAllocate ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_allocateHeap : specAllocateHeap ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_deallocate : specDeallocate ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_initYregs : specInitYregs ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_swap : specSwap ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_getHd : specGetHd ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_eqExact : specEqExact ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_selectVal : specSelectVal ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_selectArity : specSelectArity ∈ admittedSpecs := by simp [admittedSpecs]
theorem mem_nifStart : specNifStart ∈ admittedSpecs := by simp [admittedSpecs]

/-- **An admitted instruction (replaces `F0Instr`).** -/
def Admitted (ins : beam.BeamInstr) : Prop :=
  ∃ s ∈ admittedSpecs, ins.opcode.val = s.opcode ∧ s.shape ins ∧ ∀ a ∈ ins.args.val, F0Arg a

/-- **The one dispatch over the table.** A field theorem `∀ s ∈ admittedSpecs, P s` is this
applied to one lemma per opcode. -/
theorem forall_spec {P : OpSpec → Prop} (label : P specLabel) (funcInfo : P specFuncInfo)
    (intCodeEnd : P specIntCodeEnd) (call : P specCall) (callLast : P specCallLast)
    (callOnly : P specCallOnly) (ret : P specReturn) (move : P specMove)
    (callExtOnly : P specCallExtOnly) (line : P specLine) (testHeap : P specTestHeap)
    (callFun : P specCallFun) (makeFun : P specMakeFun) (callFun2 : P specCallFun2)
    (jump : P specJump) (allocate : P specAllocate) (allocateHeap : P specAllocateHeap)
    (deallocate : P specDeallocate) (initYregs : P specInitYregs)
    (swap : P specSwap) (getHd : P specGetHd) (eqExact : P specEqExact) (selectVal : P specSelectVal)
    (selectArity : P specSelectArity) (nifStart : P specNifStart) :
    ∀ s ∈ admittedSpecs, P s := by
  intro s mem
  simp only [admittedSpecs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem opcodes_eq : admittedSpecs.map OpSpec.opcode =
    [1, 2, 3, 4, 5, 6, 19, 64, 78, 153, 16, 75, 171, 178, 61, 12, 13, 18, 172, 169, 162, 43, 59, 60, 179] := rfl

theorem opcodes_nodup : (admittedSpecs.map OpSpec.opcode).Nodup := by
  rw [opcodes_eq]; decide

theorem opcodes_small : ∀ s ∈ admittedSpecs, s.opcode < 2 ^ 16 :=
  forall_spec (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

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
    ins.opcode = 1#u16 ∨ ins.opcode = 2#u16 ∨ ins.opcode = 3#u16 ∨ ins.opcode = 4#u16 ∨ ins.opcode = 5#u16 ∨ ins.opcode = 6#u16 ∨ ins.opcode = 19#u16 ∨ ins.opcode = 64#u16 ∨ ins.opcode = 78#u16 ∨ ins.opcode = 153#u16 ∨ ins.opcode = 16#u16 ∨ ins.opcode = 75#u16 ∨ ins.opcode = 171#u16 ∨ ins.opcode = 178#u16 ∨ ins.opcode = 61#u16 ∨ ins.opcode = 12#u16 ∨ ins.opcode = 13#u16 ∨ ins.opcode = 18#u16 ∨ ins.opcode = 172#u16 ∨ ins.opcode = 169#u16 ∨ ins.opcode = 162#u16 ∨ ins.opcode = 43#u16 ∨ ins.opcode = 59#u16 ∨ ins.opcode = 60#u16 ∨ ins.opcode = 179#u16 := by
  have member := h.opcode_mem
  rw [opcodes_eq] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h]))))))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simp [h])))))))))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (UScalar.eq_of_val_eq (by simp [h])))))))))))))))))))))))))

theorem move (h : Admitted ins) (op : ins.opcode.val = 64) : moveShape ins :=
  h.shape_of mem_move op

/-! Operand facts of one opcode, read from the entry its opcode names. -/

theorem moveSrc (h : Admitted ins) (op : ins.opcode = 64#u16) :
    ∀ a, ins.args.val[0]? = some a → F0Src a :=
  (h.move (by simp [op])).1

theorem moveDst (h : Admitted ins) (op : ins.opcode = 64#u16) :
    ∀ a b, ins.args.val = [a, b] → ∃ r, b = .XReg r ∨ b = .YReg r := by
  intro a b ab
  obtain ⟨r, hr⟩ := (h.move (by simp [op])).2 a b ab
  exact ⟨r, hr.imp id And.left⟩

/-- A module literal is moved only into an x register (the literal-move switch). -/
theorem moveLiteralDst (h : Admitted ins) (op : ins.opcode = 64#u16) :
    ∀ i b, ins.args.val = [.LiteralRef i, b] → ∃ r, b = .XReg r := by
  intro i b ab
  obtain ⟨r, hr⟩ := (h.move (by simp [op])).2 _ b ab
  rcases hr with hx | ⟨_, notLit⟩
  · exact ⟨r, hx⟩
  · exact absurd rfl (notLit i)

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

theorem makeFun (h : Admitted ins) (op : ins.opcode = 171#u16) : makeFunShape ins :=
  h.shape_of mem_makeFun (by simp [op, specMakeFun])

theorem jump (h : Admitted ins) (op : ins.opcode = 61#u16) : jumpShape ins :=
  h.shape_of mem_jump (by simp [op, specJump])

theorem swap (h : Admitted ins) (op : ins.opcode = 169#u16) : swapShape ins :=
  h.shape_of mem_swap (by simp [op, specSwap])

theorem getHd (h : Admitted ins) (op : ins.opcode = 162#u16) : getHdShape ins :=
  h.shape_of mem_getHd (by simp [op, specGetHd])

theorem eqExact (h : Admitted ins) (op : ins.opcode = 43#u16) : eqExactShape ins :=
  h.shape_of mem_eqExact (by simp [op, specEqExact])

theorem selectVal (h : Admitted ins) (op : ins.opcode = 59#u16) : selectValShape ins :=
  h.shape_of mem_selectVal (by simp [op, specSelectVal])

theorem selectArity (h : Admitted ins) (op : ins.opcode = 60#u16) : selectValShape ins :=
  h.shape_of mem_selectArity (by simp [op, specSelectArity])

end Admitted

/-! ### The certified build's allowlist

Every opcode the narrow build's `CERTIFIED_OPCODES` lets through has an entry (the direction
soundness needs; `narrow_instr_true` proves `Admitted` with each entry's shape). The build also takes
the data and test opcodes (`data_opcode`), which have no entry but `specGetHd`'s, `specEqExact`'s and `specSwap`'s
(`LiftAdmitWide.lean`, `Certified`); an entry the build does not let through is harmless. -/

open BeamcCore.Lift in
theorem certified_sub_admitted :
    ∀ o ∈ ssa.program.CERTIFIED_OPCODES.val, o.val ∈ admittedSpecs.map OpSpec.opcode := by
  rw [opcodes_eq]
  simp [ssa.program.CERTIFIED_OPCODES, Array.make]

end BeamcProofs.Sim.BeamToSsa.LiftAdmit
