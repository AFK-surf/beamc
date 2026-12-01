import BeamcProofs.Opt.Extracted.Fold
import BeamcProofs.Opt.Extracted.TcoLayout
import BeamcProofs.Opt.FullPassSound.Trace

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

/-- Entry parameters use their ABI slots. Other SSA ids get a disjoint range.
This lets an ordinary call enter a function with the argument registers
installed by the FullSsa machine. -/
def slot (entry : List ssa.ValId) (id : ssa.ValId) : Nat :=
  match entry.idxOf? id with
  | some i => i
  | none => entry.length + id.val

def operand (entry : List ssa.ValId) (id : ssa.ValId) : Operand :=
  .param (slot entry id + 1)

def blockPc (f : ssa.SsaFunction) (base index : Nat) : Nat :=
  (f.blocks.val.take index).foldl (fun pc b => pc + b.instrs.val.length + 1) base

def edge (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (target : ssa.BlockId) (args : List ssa.ValId) : Option Edge := do
  let b ← f.blocks.val[target.val]?
  if b.params.val.length = args.length then
    return ⟨blockPc f base target.val, (b.params.val.zip args).map
      (fun (dst, arg) => (slot entry dst, operand entry arg))⟩
  else none

private def continuation (f : ssa.SsaFunction) (base : Nat) :
    Option ssa.BlockId → Option (Option Nat)
  | none => some none
  | some target => do
    let b ← f.blocks.val[target.val]?
    if b.params.val.isEmpty then some (some (blockPc f base target.val)) else none

private def operation (entry : List ssa.ValId) (op : Prim) (dst : ssa.ValId)
    (args : List Operand) (fail : Option Nat := none) : Block :=
  .prim ⟨op, args, [slot entry dst], fail⟩

private def valueType (f : ssa.SsaFunction) (id : ssa.ValId) : Option ssa.ValType :=
  f.val_types.val[id.val]?

private def isI64 (f : ssa.SsaFunction) (id : ssa.ValId) : Bool :=
  match valueType f id with
  | some .I64 => true
  | _ => false

private def smallValue (f : ssa.SsaFunction) (dst : ssa.ValId) (n : Int) : Option FullVal :=
  match valueType f dst with
  | some .Term => some (.int n)
  | some .I64 => some (.i64 (Int64.ofInt n))
  | some .Bool => if n = 0 then some (.bool false) else if n = 1 then some (.bool true) else none
  | _ => none

private def arith (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (op : I64Op) (dst lhs rhs : ssa.ValId) (fail : Option ssa.BlockId) : Option Block := do
  let exit ← continuation f base fail
  let prim := if isI64 f dst then .checkedI64 op else
    match op with
    | .add => .add
    | .sub => .sub
    | .mul => .mul
  return operation entry prim dst [operand entry lhs, operand entry rhs] exit

/-- The reference forms used by the bridge. The arithmetic preservation
lemma below applies on successful reference steps, where the Rust operand
facts exclude overflow. Raw arithmetic with no Rust overflow exit uses the
checked reference primitive on that successful fragment. -/
def instr (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) :
    ssa.SsaInstr → Option Block
  | .ConstSmall dst n => do
    let value ← smallValue f dst n.val
    return operation entry .move dst [.constant value]
  | .ConstAtom dst atom => some (operation entry .move dst [.constant (.atom atom.val)])
  | .ConstNil dst => some (operation entry .move dst [.constant .nil])
  | .ConstFloatBits dst bits =>
    let bits := UInt64.ofNat bits.val
    match valueType f dst with
    | some .Term => some (operation entry .move dst [.constant (.floatBits bits)])
    | some .F64 => some (operation entry .move dst [.constant (.f64 bits)])
    | _ => none
  | .BoxI64 dst src => some (operation entry .boxI64 dst [operand entry src])
  | .UnboxI64 dst src fail => do
    let exit ← continuation f base (some fail)
    return operation entry .unboxI64 dst [operand entry src] exit
  | .Add dst lhs rhs fail => arith f base entry .add dst lhs rhs fail
  | .Sub dst lhs rhs fail => arith f base entry .sub dst lhs rhs fail
  | .Mul dst lhs rhs fail => arith f base entry .mul dst lhs rhs fail
  | .CmpEq dst lhs rhs =>
    if isI64 f lhs && isI64 f rhs then
      some (operation entry .cmpI64Eq dst [operand entry lhs, operand entry rhs])
    else none
  | .CmpLt dst lhs rhs =>
    if isI64 f lhs && isI64 f rhs then
      some (operation entry .cmpI64Lt dst [operand entry lhs, operand entry rhs])
    else none
  | .RedsCheck cost => some (.control (.checkReductions cost.val))
  | .HeapCheck words => some (.prim ⟨.gcSafepoint words.val, [], [], none⟩)
  | .Line _ => some (.prim ⟨.discard, [.constant .nil], [], none⟩)
  | _ => none

def term (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) : ssa.SsaTerm → Option Term
  | .Return values => some (.retMany (values.val.map (operand entry)))
  | .Jump dst args => do
    let destination ← edge f base entry dst args.val
    return .condBr (.constant (.bool true)) destination destination
  | .Branch cond yes ys no ns => do
    let yes ← edge f base entry yes ys.val
    let no ← edge f base entry no ns.val
    return .condBr (operand entry cond) yes no
  | .TailCallDirect callee args => do
    let target ← localEntry callee
    return .callDirect target (args.val.map (operand entry)) .tail
  | .Unreachable => some (.ret (.param 0))
  | _ => none

def block (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (b : ssa.SsaBlock) : Option (List Block) := do
  let body ← b.instrs.val.mapM (instr f base entry)
  let last ← term f base entry localEntry b.term
  return body ++ [.control last]

/-- Translate a function at a supplied module-local base PC. The resolver
contains only functions in that module. An unsupported instruction, missing
target, or wrong edge arity fails the translation. -/
def function (f : ssa.SsaFunction) (base : Nat)
    (localEntry : ssa.FuncId → Option Nat) : Option (Array Block) := do
  let entry ← f.blocks.val.head?
  let blocks ← f.blocks.val.mapM (block f base entry.params.val localEntry)
  return blocks.flatten.toArray

private def placeFunctions : List ssa.SsaFunction → Nat → List (ssa.SsaFunction × Nat)
  | [], _ => []
  | f :: rest, pc => (f, pc) :: placeFunctions rest (blockPc f pc f.blocks.val.length)

private def moduleLayout (p : ssa.SsaProgram) (modAtom : Nat) :
    List (ssa.SsaFunction × Nat) :=
  placeFunctions (p.functions.val.filter (fun f => f.mod_atom.val == modAtom)) 0

private def findEntry (layout : List (ssa.SsaFunction × Nat)) (id : ssa.FuncId) : Option Nat :=
  layout.findSome? fun (f, base) => if f.id.val = id.val then some base else none

private def moduleCode (p : ssa.SsaProgram) (modAtom : Nat) : Option (Nat × Array Block) := do
  let layout := moduleLayout p modAtom
  let members ← layout.mapM fun (f, base) => function f base (findEntry layout)
  return (modAtom, members.foldl (· ++ ·) #[])

/-- Translate all functions in the supported fragment with module-local pc
spaces. The external resolver supplies BIFs and declarations outside this
closed-world program. -/
def program (p : ssa.SsaProgram) (external : Exports) : Option Program := do
  let modules := (p.functions.val.map (·.mod_atom.val)).eraseDups
  let code ← modules.mapM (moduleCode p)
  return {
    blocks := fun m => (code.lookup m).getD #[]
    exports := fun m n a =>
      match p.exports.val.findSome? (fun (modAtom, funAtom, arity, id) =>
        if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => ((findEntry (moduleLayout p m) id).map Export.function).getD .undefined
      | none => external m n a
  }

/-- A translated instruction executes through the actual FullSsa instruction
lookup, using the register slots selected by the bridge. -/
theorem step_instr (runtime : Runtime World) (code : Program) (state : State World)
    {f base entry i body} (translated : instr f base entry i = some body)
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      instr f base entry i) :
    step runtime code state = exec runtime code state body := by
  simp [step, placed, translated]

private theorem arith_failure_edge_inactive (runtime : Runtime World) (state : State World)
    {f base entry op dst lhs rhs fail source target}
    (before : arith f base entry op dst lhs rhs (some fail) = some (.prim source))
    (after : arith f base entry op dst lhs rhs none = some (.prim target))
    (success : ∃ args values process trace,
      source.args.mapM (Operand.read state.frame.regs) = some args ∧
      source.op.eval runtime state.currentModule state.process args = .values values process trace) :
    execPrim runtime state target = execPrim runtime state source := by
  unfold arith at before after
  cases exit : continuation f base (some fail) with
  | none => simp [exit] at before
  | some exitPc =>
    simp [exit, operation] at before
    simp [continuation, operation] at after
    subst source
    subst target
    obtain ⟨args, values, process, trace, read, eval⟩ := success
    simp only at read eval
    simp only [execPrim, read, eval]

private theorem overflow_only {f fi fx ins out}
    (run : opt.fold.fold_instr f fi fx ins = ok (some out))
    (noConstant : ∀ middle, middle = ins ∨ ClearedOverflow fi fx ins middle →
      opt.fold.materialize_constant f fi fx middle = ok none) :
    ClearedOverflow fi fx ins out := by
  unfold opt.fold.fold_instr at run
  rw [BeamcProofs.Ssa.bind_eq_ok] at run
  obtain ⟨middle, check, run⟩ := run
  cases middle with
  | none =>
    change opt.fold.materialize_constant f fi fx ins = ok (some out) at run
    rw [noConstant ins (.inl rfl)] at run
    simp at run
  | some changed =>
    have shape := without_overflow_sound check
    change Std.bind (opt.fold.materialize_constant f fi fx changed) _ = _ at run
    rw [noConstant changed (.inr shape), bind_ok] at run
    simp only [Result.ok.injEq, Option.some.injEq] at run
    rwa [← run]

/-- A Rust fold that only removes an overflow edge preserves the FullSsa
step when the translated arithmetic succeeds. For checked arithmetic, the
operand facts are what justify this local execution premise. -/
theorem fold_instr_overflow_step (runtime : Runtime World) (source target : Program)
    (state : State World) {f fi fx ins out base entry before after}
    (run : opt.fold.fold_instr f fi fx ins = ok (some out))
    (noConstant : ∀ middle, middle = ins ∨ ClearedOverflow fi fx ins middle →
      opt.fold.materialize_constant f fi fx middle = ok none)
    (hBefore : instr f base entry ins = some (.prim before))
    (hAfter : instr f base entry out = some (.prim after))
    (sourceCode : (source.blocks state.currentModule)[state.frame.point.pc]? =
      instr f base entry ins)
    (targetCode : (target.blocks state.currentModule)[state.frame.point.pc]? =
      instr f base entry out)
    (success : ∃ args values process trace,
      before.args.mapM (Operand.read state.frame.regs) = some args ∧
      before.op.eval runtime state.currentModule state.process args = .values values process trace) :
    step runtime target state = step runtime source state := by
  rw [step_instr runtime target state hAfter targetCode,
    step_instr runtime source state hBefore sourceCode]
  have shape := overflow_only run noConstant
  cases shape <;> exact arith_failure_edge_inactive runtime state hBefore hAfter success

/-- A runtime call depends on the world and request. The scheduler register is
preserved through the call and has no effect on its observable reply. -/
theorem callBif_set_reds (runtime : Runtime World) (process : Process World)
    (reds caller m n : Nat) (args : List FullVal) :
    runtime.callBif { process with reds } caller m n args =
      let (outcome, next, event) := runtime.callBif process caller m n args
      (outcome, { next with reds }, event) := by
  unfold Runtime.callBif
  cases runtime.invokeBif process.world (BifRequest.at runtime.atoms caller m n args)
  rfl

private theorem read_edge_arguments (regs : RegFile) (destinations : List Nat)
    (operands : List Operand) {values : List FullVal}
    (lengths : destinations.length = operands.length)
    (evaluated : operands.mapM (Operand.read regs) = some values) :
    ((destinations.zip operands).mapM fun (dst, arg) =>
      (arg.read regs).map (dst, ·)) = some (destinations.zip values) := by
  induction destinations generalizing operands values with
  | nil =>
    cases operands with
    | nil => rfl
    | cons => simp at lengths
  | cons dst rest ih =>
    cases operands with
    | nil => simp at lengths
    | cons arg args =>
      simp only [List.mapM_cons, Option.bind_eq_bind, List.zip_cons_cons] at evaluated ⊢
      cases argVal : arg.read regs with
      | none => simp [argVal] at evaluated
      | some val =>
        cases argsVal : args.mapM (Operand.read regs) with
        | none => simp [argVal, argsVal] at evaluated
        | some restValues =>
          simp only [argVal, argsVal, Option.bind_some] at evaluated
          have same : val :: restValues = values := Option.some.inj evaluated
          subst values
          have restLength : rest.length = args.length := by simpa using lengths
          simp [ih args restLength argsVal]

/-- The actual Rust TCO emits a jump to the relocated header. FullSsa's edge
reads the same argument tuple before committing the parameter writes, even
when argument and destination registers overlap. This theorem describes the
jump step after any inserted reduction check has executed. -/
theorem tco_backedge_step (runtime : Runtime World) (target : Program)
    (state : State World) {p q : ssa.SsaProgram} {fi : Std.Usize}
    (output : TcoOutput p q fi) {index : Nat} {old : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId} {base : Nat} {entry : List ssa.ValId}
    {values : List FullVal} (localEntry : ssa.FuncId → Option Nat)
    (blockAt : output.relocated.blocks.val[index]? = some old)
    (selfTail : old.term = .TailCallDirect output.original.id args)
    {header : ssa.SsaBlock}
    (headerAt : output.rewritten.blocks.val[output.header.val]? = some header)
    (arity : header.params.val.length = args.val.length)
    (evaluated : (args.val.map (operand entry)).mapM (Operand.read state.frame.regs) = some values)
    (placed : (target.blocks state.currentModule)[state.frame.point.pc]? =
      (output.rewritten.blocks.val[index]?.bind fun b =>
        (term output.rewritten base entry localEntry b.term).map Block.control)) :
    step runtime target state = jump runtime
      (state.withRegs (((header.params.val.map (slot entry)).zip values).foldl
        (fun regs (dest, value) => regs.write dest value) state.frame.regs))
      (blockPc output.rewritten base output.header.val) := by
  obtain ⟨out, rewrittenAt, jumpTerm, _⟩ := output.tail_charge blockAt selfTail
  have zipMap (destinations sources : List ssa.ValId) :
      (destinations.zip sources).map (fun (dest, src) => (slot entry dest, operand entry src)) =
        (destinations.map (slot entry)).zip (sources.map (operand entry)) := by
    induction destinations generalizing sources with
    | nil => simp
    | cons dest rest ih =>
      cases sources with
      | nil => simp
      | cons src srcs => simp [List.zip_cons_cons, ih srcs]
  have pairMap := zipMap header.params.val args.val
  have lengths : (header.params.val.map (slot entry)).length =
      (args.val.map (operand entry)).length := by simpa using arity
  have read := read_edge_arguments state.frame.regs (header.params.val.map (slot entry))
    (args.val.map (operand entry)) lengths evaluated
  simp [step, placed, rewrittenAt, jumpTerm, term, edge, headerAt, arity,
    exec, execTerm, Operand.read, pairMap]
  rw [execEdge, read]

end BeamcProofs.Opt.Extracted.CoreToFullSsa
