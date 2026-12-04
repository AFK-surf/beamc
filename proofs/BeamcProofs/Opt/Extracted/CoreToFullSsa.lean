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

/-- The ABI interval and the shifted SSA ids are disjoint. Every mapping
chosen by the bridge is injective, even if an invalid entry repeats a value. -/
theorem slot_injective (entry : List ssa.ValId) : Function.Injective (slot entry) := by
  intro left right equal
  unfold slot at equal
  cases atLeft : entry.idxOf? left <;> cases atRight : entry.idxOf? right
  · simp only [atLeft, atRight] at equal
    apply le_antisymm
    · change left.val ≤ right.val
      omega
    · change right.val ≤ left.val
      omega
  · rename_i index
    obtain ⟨inside, _, _⟩ := List.idxOf?_eq_some_iff.mp atRight
    simp only [atLeft, atRight] at equal
    omega
  · rename_i index
    obtain ⟨inside, _, _⟩ := List.idxOf?_eq_some_iff.mp atLeft
    simp only [atLeft, atRight] at equal
    omega
  · rename_i i j
    obtain ⟨hi, atI, _⟩ := List.idxOf?_eq_some_iff.mp atLeft
    obtain ⟨hj, atJ, _⟩ := List.idxOf?_eq_some_iff.mp atRight
    have same : i = j := by simpa only [atLeft, atRight] using equal
    subst j
    exact atI.symm.trans atJ

def operand (entry : List ssa.ValId) (id : ssa.ValId) : Operand :=
  .param (slot entry id + 1)

/-- Relocating the ABI slots preserves each paired write and each other
SSA value that was already related. -/
theorem write_renamed_slot (sourceEntry targetEntry : List ssa.ValId)
    (source target : RegFile) (dest read : ssa.ValId) (value : FullVal)
    (agree : source (slot sourceEntry read) = target (slot targetEntry read)) :
    (source.write (slot sourceEntry dest) value) (slot sourceEntry read) =
      (target.write (slot targetEntry dest) value) (slot targetEntry read) := by
  by_cases same : dest = read
  · simp [same, RegFile.write]
  · have before : slot sourceEntry dest ≠ slot sourceEntry read :=
      fun h => same (slot_injective sourceEntry h)
    have after : slot targetEntry dest ≠ slot targetEntry read :=
      fun h => same (slot_injective targetEntry h)
    simpa [RegFile.write, before, after] using agree

def blockPc (f : ssa.SsaFunction) (base index : Nat) : Nat :=
  (f.blocks.val.take index).foldl (fun pc b => pc + b.instrs.val.length + 1) base

theorem blockPc_pos {f : ssa.SsaFunction} {base index : Nat}
    (positive : 0 < index) (within : index ≤ f.blocks.val.length) :
    base < blockPc f base index := by
  induction index with
  | zero => omega
  | succ index ih =>
    have inside : index < f.blocks.val.length := by omega
    unfold blockPc
    rw [List.take_succ_eq_append_getElem inside, List.foldl_append]
    have grows : base ≤ (f.blocks.val.take index).foldl
        (fun pc b => pc + b.instrs.val.length + 1) base := by
      cases index with
      | zero => simp
      | succ n => exact Nat.le_of_lt (ih (by omega) (by omega))
    simp only [List.foldl_cons, List.foldl_nil]
    omega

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

/-- Use the result representation selected by the production comparison. -/
def intComparison (equality : Bool) : Option ssa.ValType → Option Prim
  | some .Bool => some (if equality then .cmpI64Eq else .cmpI64Lt)
  | some .Term => some (if equality then .cmpI64EqTerm else .cmpI64LtTerm)
  | _ => none

theorem intComparison_numberable {equality : Bool} {ty : Option ssa.ValType} {op : Prim}
    (selected : intComparison equality ty = some op) : op.valueNumberable = true := by
  cases ty with
  | none => cases selected
  | some ty =>
    cases ty <;> cases equality <;> cases selected <;> rfl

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

private def literalNode (records : List ssa.SsaRecordDef) (earlier : Array (Option FullVal)) :
    ssa.LitNode → Option FullVal :=
  let child := fun id : U32 => earlier[id.val]?.join
  fun node => do
    match node with
    | .Small n => return .int n.val
    | .BigInt negative bytes =>
      let magnitude : Nat := bytes.val.foldr (fun byte total => total * 256 + byte.val) 0
      let value : Int := magnitude
      return .int (if negative then -value else value)
    | .Atom id => return .atom id.val
    | .Nil => return .nil
    | .FloatBits bits => return .floatBits (UInt64.ofNat bits.val)
    | .Tuple ids => return .tuple (← ids.val.mapM child)
    | .Cons head tail => return .cons (← child head) (← child tail)
    | .Binary bytes size =>
      let bits := BitSlice.ofBytes (bytes.val.map fun byte => UInt8.ofNat byte.val)
      return .bitstring (← bits.extract 0 size.val)
    | .Map keys values =>
      if keys.val.length ≠ values.val.length then none else
      return .map (← (keys.val.zip values.val).mapM fun (key, value) => do
        return (← child key, ← child value))
    | .ExternalFun m n arity => return .fn (.exported m.val n.val arity.val) []
    | .NativeRecord m n names values =>
      let layout ← records.find? fun r => r.mod_atom == m && r.name_atom == n
      if names.val.length ≠ values.val.length then
        none
      else
        let fields ← (names.val.zip values.val).mapM fun (fieldId, value) => do
          return (fieldId.val, ← child value)
        let visibility := if layout.exported then RecordVisibility.exportedFields else .privateFields
        return .record m.val n.val visibility fields

/-- Translate the literal arena in index order. Failed nodes preserve their
slots and cannot be read by later nodes. A child must already have a slot. -/
def literalTable (p : ssa.SsaProgram) : Array (Option FullVal) :=
  p.literals.val.foldl (fun values node => values.push (literalNode p.records.val values node)) #[]

theorem literalTable_congr {p q : ssa.SsaProgram} (literals : p.literals = q.literals)
    (records : p.records = q.records) : literalTable p = literalTable q := by
  simp only [literalTable, literals, records]

theorem literalTable_size (p : ssa.SsaProgram) : (literalTable p).size = p.literals.val.length := by
  have count (nodes : List ssa.LitNode) (values : Array (Option FullVal)) :
      (nodes.foldl (fun es node => es.push (literalNode p.records.val es node)) values).size =
        values.size + nodes.length := by
    induction nodes generalizing values with
    | nil => simp
    | cons node rest ih =>
        simp only [List.foldl_cons, ih, Array.size_push, List.length_cons, Nat.add_assoc,
          Nat.add_comm 1 rest.length]
  simpa [literalTable] using count p.literals.val #[]

/-- The functions and closure identities available at a linked call site. -/
structure Link where
  callee : ssa.FuncId → Option (ssa.SsaFunction × Nat) := fun _ => none
  exportId : Nat → Nat → Nat → Option ssa.FuncId := fun _ _ _ => none
  funs : FunEntries := fun _ _ => none
  literal : Nat → Option FullVal := fun _ => none

private def callRep : ssa.ValType → Option CallRep
  | .Term => some .term
  | .I64 => some .i64
  | .F64 => some .f64
  | _ => none

private def directCall (caller : Nat) (entry : List ssa.ValId) (link : Link)
    (id : ssa.FuncId) (args : List ssa.ValId) (mode : CallMode) : Option Term := do
  let (callee, pc) ← link.callee id
  if callee.param_types.val.length ≠ args.length then none else
  let returnsMatch := match mode with
    | .keep _ => callee.ret_types.val.length == 1
    | .keepMany dsts => callee.ret_types.val.length == dsts.length
    | .tail => true
  if !returnsMatch then none else
  let operands := args.map (operand entry)
  match callee.conv with
  | .Boxed =>
    if callee.mod_atom.val = caller then some (.callDirect pc operands mode)
    else if link.exportId callee.mod_atom.val callee.fun_atom.val args.length = some id then
      some (.callImport callee.mod_atom.val callee.fun_atom.val operands mode)
    else none
  | .UnboxedWorker => do
    if callee.mod_atom.val ≠ caller then none else
    let params ← callee.param_types.val.mapM callRep
    return .callWorker pc params operands mode

private def divide (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (remainder : Bool) (dst lhs rhs : ssa.ValId) (fail : ssa.BlockId) : Option Block := do
  let raw ← match valueType f dst, valueType f lhs, valueType f rhs with
    | some .Term, some .Term, some .Term => some false
    | some .I64, some .I64, some .I64 => some true
    | _, _, _ => none
  let exit ← continuation f base (some fail)
  let prim := if remainder then Prim.intRem raw else Prim.intDiv raw
  return operation entry prim dst [operand entry lhs, operand entry rhs] exit

/-- CoreSSA primitives whose argument and result shapes are represented by
the reference machine. The compiler-only tuple reuse hint has no result effect. -/
def prim : ssa.PrimOp → Option Prim
  | .TypeTest .Float => some .isFloat
  | .FloatBox => some .floatBox
  | .FloatUnbox => some .floatUnbox
  | .FloatFromTerm => some .floatFromTerm
  | .MapGetElements => some .getMapElements
  | .MapPutAssoc => some .putMapAssoc
  | .MapPutExact => some .putMapExact
  | .UpdateRecord size indices _ => some (.updateRecord size.val (indices.val.map (·.val)))
  | .GetRecordElements keys => some (.getRecordElements (keys.val.map (·.val)))
  | .BuildStacktrace => some .buildStacktrace
  | .RawRaise => some .rawRaise
  | .ReRaise => some .reRaise
  | .BsStartMatch => some .bsStartMatch
  | .BsGetPosition => some .bsGetPosition
  | .BsEnsureAtLeast bits unit => some (.bsEnsureAtLeast bits.val unit.val false)
  | .BsSetPosition => some .bsSetPosition
  | .BsGetTail => some .bsGetTail
  | .RecvNext => some .recvNext
  | .RecvMarkerReserve => some .recvMarkerReserve
  | .RecvMarkerBind => some .recvMarkerBind
  | .RecvMarkerUse => some .recvMarkerUse
  | .RecvMarkerClear => some .recvMarkerClear
  | _ => none

/-- The reference forms used by the bridge. The arithmetic preservation
lemma below applies on successful reference steps, where the Rust operand
facts exclude overflow. Raw arithmetic with no Rust overflow exit uses the
checked reference primitive on that successful fragment. -/
def instr (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId) :
    ssa.SsaInstr → (link : Link := {}) → Option Block
  | .ConstSmall dst n, _ => do
    let value ← smallValue f dst n.val
    return operation entry .move dst [.constant value]
  | .ConstAtom dst atom, _ => some (operation entry .move dst [.constant (.atom atom.val)])
  | .ConstNil dst, _ => some (operation entry .move dst [.constant .nil])
  | .ConstLiteral dst id, link => do
    let .Term ← valueType f dst | none
    let value ← link.literal id.val
    return operation entry .move dst [.constant value]
  | .ConstFloatBits dst bits, _ =>
    let bits := UInt64.ofNat bits.val
    match valueType f dst with
    | some .Term => some (operation entry .move dst [.constant (.floatBits bits)])
    | some .F64 => some (operation entry .move dst [.constant (.f64 bits)])
    | _ => none
  | .BoxI64 dst src, _ => some (operation entry .boxI64 dst [operand entry src])
  | .UnboxI64 dst src fail, _ => do
    let exit ← continuation f base (some fail)
    return operation entry .unboxI64 dst [operand entry src] exit
  | .Add dst lhs rhs fail, _ => arith f base entry .add dst lhs rhs fail
  | .Sub dst lhs rhs fail, _ => arith f base entry .sub dst lhs rhs fail
  | .Mul dst lhs rhs fail, _ => arith f base entry .mul dst lhs rhs fail
  | .IntDiv dst lhs rhs fail, _ => divide f base entry false dst lhs rhs fail
  | .IntRem dst lhs rhs fail, _ => divide f base entry true dst lhs rhs fail
  | .CmpEq dst lhs rhs, _ =>
    if isI64 f lhs && isI64 f rhs then
      (intComparison true (valueType f dst)).map
        (fun op => operation entry op dst [operand entry lhs, operand entry rhs])
    else none
  | .CmpLt dst lhs rhs, _ =>
    if isI64 f lhs && isI64 f rhs then
      (intComparison false (valueType f dst)).map
        (fun op => operation entry op dst [operand entry lhs, operand entry rhs])
    else none
  | .Prim dsts op args fail, _ =>
    match op, fail with
    | .Bif _ modAtom funAtom, none =>
      match dsts.val with
      | [dst] => some (.control (.callImport modAtom.val funAtom.val (args.val.map (operand entry))
          (.keep (slot entry dst))))
      | _ => none
    | _, _ => do
      let translated ← prim op
      let exit ← continuation f base fail
      return .prim ⟨translated, args.val.map (operand entry), dsts.val.map (slot entry), exit⟩
  | .CallDirect dsts id args none, link =>
    (directCall f.mod_atom.val entry link id args.val (.keepMany (dsts.val.map (slot entry)))).map
      Block.control
  | .CallBif dst modAtom funAtom args none, _ =>
    some (.control (.callImport modAtom.val funAtom.val (args.val.map (operand entry))
      (.keep (slot entry dst))))
  | .CallApply dst modValue funValue args none, _ =>
    some (.control (.callApply (operand entry modValue) (operand entry funValue)
      (args.val.map (operand entry)) (.keep (slot entry dst))))
  | .CallFun dst funId args none, _ =>
    some (.control (.callClosure (operand entry funId) (args.val.map (operand entry))
      (.keep (slot entry dst))))
  | .MakeFun dst id free, link => do
    let (callee, _) ← link.callee id
    let fnEntry ← link.funs callee.mod_atom.val id.val
    if fnEntry.signature.captures = free.val.length then
      some (operation entry (.makeFun (.local callee.mod_atom.val id.val fnEntry.signature.arity))
        dst (free.val.map (operand entry)))
    else none
  | .MakeTuple dst args _, _ => some (operation entry .makeTuple dst (args.val.map (operand entry)))
  | .TupleGet dst src index, _ => some (operation entry (.tupleGet index.val) dst [operand entry src])
  | .ConsHead dst src, _ => some (operation entry .consHead dst [operand entry src])
  | .ConsTail dst src, _ => some (operation entry .consTail dst [operand entry src])
  | .Send dst pid msg _, _ => some (operation entry .send dst [operand entry pid, operand entry msg])
  | .RecvRemove, _ => some (.prim ⟨.removeMessage, [], [], none⟩)
  | .RedsCheck cost, _ => some (.control (.checkReductions cost.val))
  | .HeapCheck words, _ => some (.prim ⟨.gcSafepoint words.val, [], [], none⟩)
  | .Line _, _ => some (.prim ⟨.discard, [.constant .nil], [], none⟩)
  | _, _ => none

theorem instr_bsEnsureAtLeast_bool {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {dsts args : alloc.vec.Vec ssa.ValId}
    {dst context : ssa.ValId} {bits : U64} {unit : U32}
    (destinations : dsts.val = [dst]) (arguments : args.val = [context]) :
    instr f base entry (.Prim dsts (.BsEnsureAtLeast bits unit) args none) link =
      some (.prim ⟨.bsEnsureAtLeast bits.val unit.val false, [operand entry context],
        [slot entry dst], none⟩) := by
  simp [instr, prim, destinations, arguments, continuation]

/-- The integer read admitted by the bitstring unroll recognizer uses unit
one. Its flags use the BEAM field encoding, with native order little-endian
on the supported compiler targets. -/
def unrollIntegerRead (flags : U32) : Prim :=
  let endian := if flags.val.testBit 1 || flags.val.testBit 4 then Endian.little else Endian.big
  .bsGetInteger 1 endian (flags.val.testBit 2)

def unrollInstr (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (instruction : ssa.SsaInstr) (link : Link := {}) : Option Block :=
  match instruction with
  | .Prim dsts (.BsGet .Integer unit flags) args fail =>
    if unit = 1#u32 then do
      let exit ← continuation f base fail
      return .prim ⟨unrollIntegerRead flags, args.val.map (operand entry),
        dsts.val.map (slot entry), exit⟩
    else instr f base entry instruction link
  | _ => instr f base entry instruction link

theorem unrollInstr_integer_read {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {dsts args : alloc.vec.Vec ssa.ValId} {flags : U32}
    {dst context size : ssa.ValId}
    (one : dsts.val = [dst]) (two : args.val = [context, size]) :
    unrollInstr f base entry (.Prim dsts (.BsGet .Integer 1#u32 flags) args none) link =
      some (.prim ⟨unrollIntegerRead flags, [operand entry context, operand entry size],
        [slot entry dst], none⟩) := by
  simp [unrollInstr, continuation, one, two]

theorem instr_checkedAdd {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {dst lhs rhs : ssa.ValId} {failure : ssa.BlockId} {block : ssa.SsaBlock}
    (raw : f.val_types.val[dst.val]? = some .I64)
    (target : f.blocks.val[failure.val]? = some block)
    (parameterless : block.params.val = []) :
    instr f base entry (.Add dst lhs rhs (some failure)) link =
      some (.prim ⟨.checkedI64 .add, [operand entry lhs, operand entry rhs],
        [slot entry dst], some (blockPc f base failure.val)⟩) := by
  simp [instr, arith, continuation, operation, valueType, isI64, raw, target, parameterless]

def term (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) : ssa.SsaTerm → (link : Link := {}) → Option Term
  | .Return values, _ => some (.retMany (values.val.map (operand entry)))
  | .Jump dst args, _ => do
    let destination ← edge f base entry dst args.val
    return .condBr (.constant (.bool true)) destination destination
  | .Branch cond yes ys no ns, _ => do
    let yes ← edge f base entry yes ys.val
    let no ← edge f base entry no ns.val
    return .condBr (operand entry cond) yes no
  | .TailCallDirect callee args, link =>
    match link.callee callee with
    | some _ => directCall f.mod_atom.val entry link callee args.val .tail
    | none => (localEntry callee).map fun target =>
      .callDirect target (args.val.map (operand entry)) .tail
  | .TailCallBif modAtom funAtom args, _ =>
    some (.callImport modAtom.val funAtom.val (args.val.map (operand entry)) .tail)
  | .TailCallFun id args, _ => some (.callClosure (operand entry id) (args.val.map (operand entry)) .tail)
  | .TailCallApply modId funId args, _ =>
    some (.callApply (operand entry modId) (operand entry funId) (args.val.map (operand entry)) .tail)
  | .Unreachable, _ => some (.ret (.param 0))
  | _, _ => none

def block (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (b : ssa.SsaBlock) (link : Link := {}) :
    Option (List Block) := do
  let body ← b.instrs.val.mapM fun i => instr f base entry i link
  let last ← term f base entry localEntry b.term link
  return body ++ [.control last]

/-- Translate a function at a supplied module-local base PC. The resolver
contains only functions in that module. An unsupported instruction, missing
target, or wrong edge arity fails the translation. -/
def function (f : ssa.SsaFunction) (base : Nat)
    (localEntry : ssa.FuncId → Option Nat) (link : Link := {}) : Option (Array Block) := do
  let entry ← f.blocks.val.head?
  let blocks ← f.blocks.val.mapM fun b => block f base entry.params.val localEntry b link
  return blocks.flatten.toArray

private def placeFunctions : List ssa.SsaFunction → Nat → List (ssa.SsaFunction × Nat)
  | [], _ => []
  | f :: rest, pc => (f, pc) :: placeFunctions rest (blockPc f pc f.blocks.val.length)

private def moduleLayout (p : ssa.SsaProgram) (modAtom : Nat) :
    List (ssa.SsaFunction × Nat) :=
  placeFunctions (p.functions.val.filter (fun f => f.mod_atom.val == modAtom)) 0

/-- The function occupies this base PC in the translation of its module. -/
def ModuleFunctionAt (p : ssa.SsaProgram) (f : ssa.SsaFunction) (base : Nat) : Prop :=
  (f, base) ∈ moduleLayout p f.mod_atom.val

private def findEntry (layout : List (ssa.SsaFunction × Nat)) (id : ssa.FuncId) : Option Nat :=
  layout.findSome? fun (f, base) => if f.id.val = id.val then some base else none

private def exportId (p : ssa.SsaProgram) (m n a : Nat) : Option ssa.FuncId :=
  p.exports.val.findSome? fun (modAtom, funAtom, arity, id) =>
    if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none

private def callee (p : ssa.SsaProgram) (id : ssa.FuncId) : Option (ssa.SsaFunction × Nat) := do
  let f ← p.functions.val[id.val]?
  if f.id.val ≠ id.val then none else
  let pc ← findEntry (moduleLayout p f.mod_atom.val) id
  return (f, pc)

private def captureCounts (p : ssa.SsaProgram) : List (Nat × Nat) :=
  p.functions.val.flatMap fun f => f.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
    | .MakeFun _ id free => some (id.val, free.val.length)
    | _ => none

/-- At the SSA stage a local closure names a function-table index. The
loader's original BEAM reflection metadata is carried outside `SsaProgram`. -/
private def closureEntries (p : ssa.SsaProgram) : FunEntries :=
  let captures := captureCounts p
  fun m index => do
    let f ← p.functions.val[index]?
    if f.id.val ≠ index ∨ f.mod_atom.val ≠ m then none else
    let n ← captures.lookup index
    if n > f.param_types.val.length then none else
    match f.conv with
    | .UnboxedWorker => none
    | .Boxed => do
      let pc ← findEntry (moduleLayout p m) f.id
      return ⟨pc, ⟨f.param_types.val.length - n, n⟩⟩

def programLink (p : ssa.SsaProgram) : Link :=
  let literals := literalTable p
  ⟨callee p, exportId p, closureEntries p, fun id => literals[id]?.join⟩

theorem programLink_exportId (p : ssa.SsaProgram) (m n a : Nat) :
    (programLink p).exportId m n a =
      p.exports.val.findSome? (fun (modAtom, funAtom, arity, id) =>
        if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) := rfl

private theorem placeFunctions_contains (functions : List ssa.SsaFunction)
    (pc : Nat) {f : ssa.SsaFunction} (member : f ∈ functions) :
    ∃ entry, (f, entry) ∈ placeFunctions functions pc := by
  induction functions generalizing pc with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with equal | later
    · subst first
      exact ⟨pc, List.mem_cons_self ..⟩
    · obtain ⟨entry, found⟩ := ih _ later
      exact ⟨entry, List.mem_cons_of_mem _ found⟩

/-- A function table row with its own function ID is callable in the bridge. -/
theorem programLink_callee_of_function {p : ssa.SsaProgram} {id : ssa.FuncId}
    {f : ssa.SsaFunction} (row : p.functions.val[id.val]? = some f) (same : f.id = id) :
    ∃ pc, (programLink p).callee id = some (f, pc) := by
  have member : f ∈ p.functions.val := List.mem_of_getElem? row
  have lay : ∃ entry, (f, entry) ∈ moduleLayout p f.mod_atom.val :=
    placeFunctions_contains _ _ (List.mem_filter.mpr ⟨member, by simp⟩)
  obtain ⟨entry, found⟩ := lay
  cases h : findEntry (moduleLayout p f.mod_atom.val) id with
  | none =>
    have absent := List.findSome?_eq_none_iff.mp h (f, entry) found
    simp [same] at absent
  | some pc =>
    exact ⟨pc, by simp [programLink, callee, row, same, h]⟩

/-- A translated literal instruction necessarily refers to a successfully
decoded slot in the production Rust program's literal arena. -/
theorem instr_literal_resolved {p : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {dst : ssa.ValId} {id : U32} {code : Block}
    (translated : instr f base entry (.ConstLiteral dst id) (programLink p) = some code) :
    ∃ value, (literalTable p)[id.val]? = some (some value) ∧
      code = operation entry .move dst [.constant value] := by
  unfold instr at translated
  cases typed : valueType f dst with
  | none => simp [typed] at translated
  | some ty =>
      cases ty <;> simp only [typed] at translated
      all_goals try contradiction
      cases found : (literalTable p)[id.val]? with
      | none => simp [programLink, found] at translated
      | some candidate =>
          cases candidate with
          | none => simp [programLink, found] at translated
          | some value =>
              refine ⟨value, rfl, ?_⟩
              simpa [programLink, found] using translated.symm

theorem instr_term_small {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst : ssa.ValId} {integer : I64} {link : Link}
    (typed : f.val_types.val[dst.val]? = some .Term) :
    instr f base entry (.ConstSmall dst integer) link =
      some (.prim ⟨.move, [.constant (.int integer.val)], [slot entry dst], none⟩) := by
  simp [instr, smallValue, valueType, typed, operation]

private def moduleCode (p : ssa.SsaProgram) (link : Link) (modAtom : Nat) :
    Option (Nat × Array Block) := do
  let layout := moduleLayout p modAtom
  let members ← layout.mapM fun (f, base) => function f base (fun _ => none) link
  return (modAtom, members.foldl (· ++ ·) #[])

/-- Translate all functions in the supported fragment with module-local pc
spaces. The external resolver supplies BIFs and declarations outside this
closed-world program. -/
def program (p : ssa.SsaProgram) (external : Exports) : Option Program := do
  let modules := (p.functions.val.map (·.mod_atom.val)).eraseDups
  let link := programLink p
  let code ← modules.mapM (moduleCode p link)
  return {
    blocks := fun m => (code.lookup m).getD #[]
    atomTable := p.atom_table.val
    funs := link.funs
    exports := fun m n a =>
      match link.exportId m n a with
      | some id => ((findEntry (moduleLayout p m) id).map Export.function).getD .undefined
      | none => external m n a
  }

theorem program_tables {p : ssa.SsaProgram} {external : Exports} {code : Program}
    (built : program p external = some code) :
    code.atomTable = p.atom_table.val ∧ code.funs = (programLink p).funs := by
  let rows := (p.functions.val.map (·.mod_atom.val)).eraseDups
  change (do
    let runs ← rows.mapM (moduleCode p (programLink p))
    some { blocks := fun m => (runs.lookup m).getD #[]
           atomTable := p.atom_table.val
           funs := (programLink p).funs
           exports := fun m n a =>
             match (programLink p).exportId m n a with
             | some id => ((findEntry (moduleLayout p m) id).map Export.function).getD .undefined
             | none => external m n a }) = some code at built
  cases encoded : rows.mapM (moduleCode p (programLink p)) with
  | none =>
    rw [encoded] at built
    change (none : Option Program) = some code at built
    cases built
  | some runs =>
    rw [encoded] at built
    have same := Option.some.inj built
    cases same
    exact ⟨rfl, rfl⟩

theorem instr_worker_call {f worker : ssa.SsaFunction} {base pc : Nat} {entry : List ssa.ValId}
    {link : Link} {id : ssa.FuncId} {args dsts : alloc.vec.Vec ssa.ValId}
    {params : List CallRep} (resolved : link.callee id = some (worker, pc))
    (sameModule : worker.mod_atom.val = f.mod_atom.val)
    (workerConv : worker.conv = .UnboxedWorker)
    (arity : worker.param_types.val.length = args.val.length)
    (results : worker.ret_types.val.length = dsts.val.length)
    (signature : worker.param_types.val.mapM callRep = some params) :
    instr f base entry (.CallDirect dsts id args none) link =
      some (.control (.callWorker pc params (args.val.map (operand entry))
        (.keepMany (dsts.val.map (slot entry))))) := by
  simp [instr, directCall, resolved, arity, results, workerConv, sameModule, signature]

theorem instr_boxed_local_call {f callee : ssa.SsaFunction} {base pc : Nat}
    {entry : List ssa.ValId} {link : Link} {id : ssa.FuncId}
    {args dsts : alloc.vec.Vec ssa.ValId}
    (resolved : link.callee id = some (callee, pc))
    (sameModule : callee.mod_atom.val = f.mod_atom.val) (conv : callee.conv = .Boxed)
    (arity : callee.param_types.val.length = args.val.length)
    (results : callee.ret_types.val.length = dsts.val.length) :
    instr f base entry (.CallDirect dsts id args none) link =
      some (.control (.callDirect pc (args.val.map (operand entry))
        (.keepMany (dsts.val.map (slot entry))))) := by
  simp [instr, directCall, resolved, sameModule, conv, arity, results]

theorem term_boxed_local_tail {f callee : ssa.SsaFunction} {base pc : Nat}
    {entry : List ssa.ValId} {link : Link} {id : ssa.FuncId}
    {localEntry : ssa.FuncId → Option Nat} {args : alloc.vec.Vec ssa.ValId}
    (resolved : link.callee id = some (callee, pc))
    (sameModule : callee.mod_atom.val = f.mod_atom.val) (conv : callee.conv = .Boxed)
    (arity : callee.param_types.val.length = args.val.length) :
    term f base entry localEntry (.TailCallDirect id args) link =
      some (.callDirect pc (args.val.map (operand entry)) .tail) := by
  simp [term, directCall, resolved, sameModule, conv, arity]

/-- A translated instruction executes through the actual FullSsa instruction
lookup, using the register slots selected by the bridge. -/
theorem step_instr (runtime : Runtime World) (code : Program) (state : State World)
    {f base entry i body link} (translated : instr f base entry i link = some body)
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      instr f base entry i link) :
    step runtime code state = exec runtime code state body := by
  simp [step, placed, translated]

/-- Loading a resolved production literal writes its value and advances
without a runtime event. -/
theorem step_literal (runtime : Runtime World) (code : Program) (state : State World)
    {p : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst : ssa.ValId} {id : U32} {body : Block}
    (translated : instr f base entry (.ConstLiteral dst id) (programLink p) = some body)
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      instr f base entry (.ConstLiteral dst id) (programLink p)) :
    ∃ value, (literalTable p)[id.val]? = some (some value) ∧
      step runtime code state =
        .next [] (state.advance.withRegs (state.frame.regs.write (slot entry dst) value)) := by
  obtain ⟨value, decoded, rfl⟩ := instr_literal_resolved translated
  refine ⟨value, decoded, ?_⟩
  rw [step_instr runtime code state translated placed]
  cases state
  simp [operation, FullSsa.exec, execPrim, Operand.read, Prim.eval, bindResults]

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

/-- Counter differences left by TCO survive a caller-sensitive BIF without
changing its values, exceptions, external event, or world update. -/
theorem eval_callBif_set_reds (runtime : Runtime World) (process : Process World)
    (reds caller m n : Nat) (args : List FullVal) :
    Prim.eval runtime caller { process with reds } (.callBif m n) args =
      match Prim.eval runtime caller process (.callBif m n) args with
      | .values values updated trace => .values values { updated with reds } trace
      | .failed exc updated trace => .failed exc { updated with reds } trace
      | .malformed => .malformed := by
  simp only [Prim.eval]
  rw [callBif_set_reds]
  generalize runtime.callBif process caller m n args = response
  rcases response with ⟨outcome, updated, event⟩
  cases outcome <;> rfl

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

private theorem translated_jump_step (runtime : Runtime World) (target : Program)
    (state : State World) {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {header : ssa.SsaBlock} {base : Nat} {dest : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    {values : List FullVal} (localEntry : ssa.FuncId → Option Nat)
    (headerAt : f.blocks.val[dest.val]? = some header)
    (arity : header.params.val.length = args.val.length)
    (evaluated : (args.val.map (operand entry)).mapM (Operand.read state.frame.regs) = some values)
    (placed : (target.blocks state.currentModule)[state.frame.point.pc]? =
      (term f base entry localEntry (.Jump dest args)).map Block.control) :
    step runtime target state = jump runtime
      (state.withRegs (((header.params.val.map (slot entry)).zip values).foldl
        (fun regs (dest, value) => regs.write dest value) state.frame.regs))
      (blockPc f base dest.val) := by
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
  simp [step, placed, term, edge, headerAt, arity, exec, execTerm, Operand.read, pairMap]
  rw [execEdge, read]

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
  exact translated_jump_step runtime target state localEntry headerAt arity evaluated
    (by simpa only [rewrittenAt, Option.bind_some, jumpTerm] using placed)

/-- The actual fresh entry forwards its ABI tuple to the relocated header
in one silent forward jump, so the trampoline does not charge reductions. -/
theorem tco_entry_step (runtime : Runtime World) (target : Program) (state : State World)
    {p q : ssa.SsaProgram} {fi : Std.Usize} (output : TcoOutput p q fi)
    {header : ssa.SsaBlock} {base : Nat} {values : List FullVal}
    (localEntry : ssa.FuncId → Option Nat)
    (bound : output.original.blocks.val.length ≤ Std.U32.max)
    (pc : state.frame.point.pc = base)
    (headerAt : output.rewritten.blocks.val[output.header.val]? = some header)
    (arity : header.params.val.length = output.params.val.length)
    (evaluated : (output.params.val.map (operand output.params.val)).mapM
      (Operand.read state.frame.regs) = some values)
    (placed : (target.blocks state.currentModule)[state.frame.point.pc]? =
      (output.rewritten.blocks.val[0]?.bind fun b =>
        (term output.rewritten base output.params.val localEntry b.term).map Block.control)) :
    step runtime target state = .next []
      ((state.withRegs (((header.params.val.map (slot output.params.val)).zip values).foldl
        (fun regs (dest, value) => regs.write dest value) state.frame.regs)).atPc
        (blockPc output.rewritten base output.header.val)) := by
  have entry := output.entry_trampoline bound
  rw [translated_jump_step runtime target state localEntry headerAt arity evaluated
    (by simpa only [entry, Option.bind_some] using placed)]
  have headerPos : 0 < output.header.val := by
    have splice := prepend_entry_layout (by simpa only [output.allocatedBlocks] using bound)
      output.relocation
    obtain ⟨_, originalEntry, _⟩ := output.guard
    have nonempty := (List.getElem?_eq_some_iff.mp originalEntry).1
    rw [splice.1, output.allocatedBlocks]
    exact nonempty
  have headerIn := (List.getElem?_eq_some_iff.mp headerAt).1
  have forward := blockPc_pos (base := base) headerPos (Nat.le_of_lt headerIn)
  simp [jump, State.withRegs, pc, Nat.not_le.mpr forward]

private theorem charge_unobservable (slice budget cost : Nat) :
    FullPassSound.eraseRuntimeEvents (Spec.charge slice budget cost).1 = [] := by
  unfold Spec.charge
  split <;> simp [Spec.yieldTrace, FullPassSound.eraseRuntimeEvents]

/-- Both sides of a rewritten self tail call reach the corresponding entry
without any language-level event. Only the scheduler counter can differ
from the process data before either transition. -/
theorem tail_call_and_jump (runtime : Runtime World) (s t : State World)
    (sourcePc targetPc : Nat) (args : List FullVal) (regs : RegFile) :
    ∃ sourceTrace targetTrace sourceNext targetNext,
      callLocal runtime s sourcePc args .tail = .next sourceTrace sourceNext ∧
      jump runtime (t.withRegs regs) targetPc = .next targetTrace targetNext ∧
      FullPassSound.eraseRuntimeEvents sourceTrace = [] ∧
      FullPassSound.eraseRuntimeEvents targetTrace = [] ∧
      sourceNext.stack = s.stack ∧ targetNext.stack = t.stack ∧
      sourceNext.frame = ⟨⟨s.currentModule, sourcePc⟩, fun n => args[n]?, [], none⟩ ∧
      targetNext.frame = ((t.withRegs regs).atPc targetPc).frame ∧
      { sourceNext.process with reds := s.process.reds } = s.process ∧
      { targetNext.process with reds := t.process.reds } = t.process := by
  let sourceCharge := Spec.charge runtime.sliceReds s.process.reds 1
  let sourceNext : State World :=
    { frame := ⟨⟨s.currentModule, sourcePc⟩, fun n => args[n]?, [], none⟩
      stack := s.stack
      process := { s.process with reds := sourceCharge.2 } }
  have source :
      callLocal runtime s sourcePc args .tail = .next sourceCharge.1 sourceNext := by
    simp [callLocal, State.charge, enterCall, TracedStep.prepend, sourceNext, sourceCharge,
      State.currentModule]
  have reset (process : Process World) (reds : Nat) :
      { { process with reds } with reds := process.reds } = process := by
    cases process
    rfl
  by_cases back : targetPc ≤ t.frame.point.pc
  · let targetCharge := Spec.charge runtime.sliceReds t.process.reds 1
    let targetNext := { ((t.withRegs regs).atPc targetPc) with
      process := { t.process with reds := targetCharge.2 } }
    refine ⟨sourceCharge.1, targetCharge.1, sourceNext, targetNext, source, ?_,
      charge_unobservable _ _ _, charge_unobservable _ _ _, rfl, rfl, rfl, rfl,
      reset s.process _, reset t.process _⟩
    simp [jump, State.charge, State.withRegs, State.atPc, back, targetNext, targetCharge]
  · refine ⟨sourceCharge.1, [], sourceNext, (t.withRegs regs).atPc targetPc, source, ?_,
      charge_unobservable _ _ _, rfl, rfl, rfl, rfl, rfl,
      reset s.process _, reset t.process t.process.reds⟩
    simp [jump, State.withRegs, back]

/-- The actual rewritten tail terminator and its old direct call have the
same visible trace for any reduction budgets. The argument reads can use
different SSA slots on the two sides. -/
theorem tco_tail_steps (runtime : Runtime World) (source target : Program)
    (s t : State World) {p q : ssa.SsaProgram} {fi : Std.Usize}
    (output : TcoOutput p q fi) {index : Nat} {old header : ssa.SsaBlock}
    {args : alloc.vec.Vec ssa.ValId} {sourceArgs : List Operand} {values : List FullVal}
    {sourcePc base : Nat} {entry : List ssa.ValId}
    (localEntry : ssa.FuncId → Option Nat)
    (sourceCode : (source.blocks s.currentModule)[s.frame.point.pc]? =
      some (.control (.callDirect sourcePc sourceArgs .tail)))
    (sourceRead : sourceArgs.mapM (Operand.read s.frame.regs) = some values)
    (blockAt : output.relocated.blocks.val[index]? = some old)
    (selfTail : old.term = .TailCallDirect output.original.id args)
    (headerAt : output.rewritten.blocks.val[output.header.val]? = some header)
    (arity : header.params.val.length = args.val.length)
    (targetRead : (args.val.map (operand entry)).mapM (Operand.read t.frame.regs) = some values)
    (targetCode : (target.blocks t.currentModule)[t.frame.point.pc]? =
      (output.rewritten.blocks.val[index]?.bind fun b =>
        (term output.rewritten base entry localEntry b.term).map Block.control)) :
    ∃ sourceTrace targetTrace sourceNext targetNext,
      step runtime source s = .next sourceTrace sourceNext ∧
      step runtime target t = .next targetTrace targetNext ∧
      FullPassSound.eraseRuntimeEvents sourceTrace =
        FullPassSound.eraseRuntimeEvents targetTrace ∧
      sourceNext.stack = s.stack ∧ targetNext.stack = t.stack ∧
      sourceNext.frame = ⟨⟨s.currentModule, sourcePc⟩, fun n => values[n]?, [], none⟩ ∧
      targetNext.frame = ((t.withRegs (((header.params.val.map (slot entry)).zip values).foldl
        (fun regs (dest, value) => regs.write dest value) t.frame.regs)).atPc
          (blockPc output.rewritten base output.header.val)).frame ∧
      { sourceNext.process with reds := s.process.reds } = s.process ∧
      { targetNext.process with reds := t.process.reds } = t.process := by
  have oldStep : step runtime source s = callLocal runtime s sourcePc values .tail := by
    simp only [step, sourceCode, exec, execTerm, sourceRead]
  rw [oldStep, tco_backedge_step runtime target t output localEntry
    blockAt selfTail headerAt arity targetRead targetCode]
  obtain ⟨st, tt, sn, tn, hSource, hTarget, erasedSource, erasedTarget, related⟩ :=
    tail_call_and_jump runtime s t sourcePc (blockPc output.rewritten base output.header.val)
      values (((header.params.val.map (slot entry)).zip values).foldl
        (fun regs (dest, value) => regs.write dest value) t.frame.regs)
  exact ⟨st, tt, sn, tn, hSource, hTarget, erasedSource.trans erasedTarget.symm, related⟩

private inductive FoldRewrite (fi : Std.Usize) (facts : opt.facts.Facts)
    (ins out : ssa.SsaInstr) : Prop
  | edge : ClearedOverflow fi facts ins out → FoldRewrite fi facts ins out
  | constant (dst : ssa.ValId) (fact : witness.ValFact) :
    foldDestination ins = some dst →
    opt.facts.Facts.val facts fi dst = ok fact →
    ConstantFromFact dst fact out →
    FoldRewrite fi facts ins out

private theorem fold_rewrite {f fi facts ins out}
    (run : opt.fold.fold_instr f fi facts ins = ok (some out)) :
    FoldRewrite fi facts ins out := by
  unfold opt.fold.fold_instr at run
  rw [BeamcProofs.Ssa.bind_eq_ok] at run
  obtain ⟨middle, check, run⟩ := run
  cases middle with
  | none =>
    change opt.fold.materialize_constant f fi facts ins = ok (some out) at run
    obtain ⟨dst, fact, definition, value, translation⟩ := materialize_constant_sound run
    exact .constant dst fact definition value translation
  | some changed =>
    have changedBy := without_overflow_sound check
    have sameDst : foldDestination changed = foldDestination ins := by cases changedBy <;> rfl
    change Std.bind (opt.fold.materialize_constant f fi facts changed) _ = _ at run
    rw [BeamcProofs.Ssa.bind_eq_ok] at run
    obtain ⟨constant, materialized, run⟩ := run
    cases constant with
    | none =>
      have eq : changed = out := by simpa using run
      subst out
      exact .edge changedBy
    | some value =>
      have eq : value = out := by simpa using run
      subst out
      obtain ⟨dst, fact, definition, known, replaces⟩ := materialize_constant_sound materialized
      exact .constant dst fact (sameDst ▸ definition) known replaces

/-- A singleton integer fact denotes a tagged or raw value according to the
destination type. Atoms always retain their linked atom id. -/
def singletonValue (f : ssa.SsaFunction) (dst : ssa.ValId) :
    witness.ValFact → Option FullVal
  | .SmallInt lower upper => if lower = upper then smallValue f dst lower.val else none
  | .Atom id => some (.atom id.val)
  | _ => none

/-- The result fact used by the actual folder holds at the current state
and the defining operation has no observable effect other than the write. -/
def SingletonResult (runtime : Runtime World) (state : State World)
    (f : ssa.SsaFunction) (fi : Std.Usize) (facts : opt.facts.Facts)
    (entry : List ssa.ValId) (ins : ssa.SsaInstr) (body : PrimBlock) : Prop :=
  ∀ dst fact value, foldDestination ins = some dst →
    opt.facts.Facts.val facts fi dst = ok fact → singletonValue f dst fact = some value →
      body.replacements = [slot entry dst] ∧
        ∃ args, body.args.mapM (Operand.read state.frame.regs) = some args ∧
          body.op.eval runtime state.currentModule state.process args =
            .values [value] state.process []

private theorem constant_translation {f base entry dst fact out target}
    (constant : ConstantFromFact dst fact out)
    (translated : instr f base entry out = some (.prim target)) :
    ∃ value, singletonValue f dst fact = some value ∧
      Block.prim target = operation entry .move dst [.constant value] := by
  cases out <;> try exact False.elim constant
  case ConstSmall d n =>
    obtain ⟨rfl, rfl⟩ := constant
    cases eq : smallValue f d n.val with
    | none => simp [instr, eq] at translated
    | some value =>
      refine ⟨value, by simp [singletonValue, eq], ?_⟩
      simpa [instr, eq] using translated.symm
  case ConstAtom d a =>
    obtain ⟨rfl, rfl⟩ := constant
    exact ⟨.atom a.val, rfl, Option.some.inj translated.symm⟩

private theorem singleton_step (runtime : Runtime World) (state : State World)
    {f fi facts base entry ins out before after dst fact}
    (assumes : SingletonResult runtime state f fi facts entry ins before)
    (definition : foldDestination ins = some dst)
    (known : opt.facts.Facts.val facts fi dst = ok fact)
    (constant : ConstantFromFact dst fact out)
    (translation : instr f base entry out = some (.prim after)) :
    execPrim runtime state after = execPrim runtime state before := by
  obtain ⟨value, shape, result⟩ := constant_translation constant translation
  obtain ⟨bindTo, args, read, evaluated⟩ := assumes dst fact value definition known shape
  unfold operation at result
  have same := Block.prim.inj result
  subst after
  have moveRead : [Operand.constant value].mapM (Operand.read state.frame.regs) =
      some [value] := rfl
  have moveEval : Prim.eval runtime state.currentModule state.process .move [value] =
      .values [value] state.process [] := rfl
  simp only [execPrim, read, moveRead, moveEval, evaluated, bindTo]

/-- The executable Rust fold preserves the reference instruction step when
the source operand and singleton-result facts used at this site hold. -/
theorem fold_instr_full_step (runtime : Runtime World) (state : State World)
    {f fi facts ins out base entry before after}
    (run : opt.fold.fold_instr f fi facts ins = ok (some out))
    (sourceCode : instr f base entry ins = some (.prim before))
    (targetCode : instr f base entry out = some (.prim after))
    (success : ∀ changed, ClearedOverflow fi facts ins changed →
      ∃ args values process trace,
        before.args.mapM (Operand.read state.frame.regs) = some args ∧
        before.op.eval runtime state.currentModule state.process args = .values values process trace)
    (singleton : SingletonResult runtime state f fi facts entry ins before) :
    execPrim runtime state after = execPrim runtime state before := by
  cases fold_rewrite run with
  | edge shape =>
    have values := success _ shape
    cases shape <;> exact arith_failure_edge_inactive runtime state sourceCode targetCode values
  | constant d fact definition known materialized =>
    exact singleton_step runtime state singleton definition known materialized targetCode

/-- The Rust input, output and fact obligations at a replaced instruction PC. -/
structure FoldSite (runtime : Runtime World) (state : State World) (source target : Block) where
  function : ssa.SsaFunction
  functionIndex : Std.Usize
  facts : opt.facts.Facts
  base : Nat
  entry : List ssa.ValId
  input : ssa.SsaInstr
  output : ssa.SsaInstr
  before : PrimBlock
  after : PrimBlock
  run : opt.fold.fold_instr function functionIndex facts input = ok (some output)
  sourceCode : instr function base entry input = some source
  targetCode : instr function base entry output = some target
  sourcePrimitive : source = .prim before
  targetPrimitive : target = .prim after
  success : ∀ changed, ClearedOverflow functionIndex facts input changed →
    ∃ args values process trace,
      before.args.mapM (Operand.read state.frame.regs) = some args ∧
      before.op.eval runtime state.currentModule state.process args = .values values process trace
  singleton : SingletonResult runtime state function functionIndex facts entry input before

def codeAt (program : Program) (state : State World) : Option Block :=
  (program.blocks state.currentModule)[state.frame.point.pc]?

/-- A linked program obtained by applying the Rust folder at its changed
instruction PCs preserves complete observable traces. The source invariant
supplies the checked facts for each reachable replacement. -/
theorem fold_program_trace_refine (runtime : Runtime World) (source target : Program)
    (initial : State World) (invariant : State World → Prop)
    (start : invariant initial)
    (closed : ∀ s s' trace, invariant s → step runtime source s = .next trace s' → invariant s')
    (exports : target.exports = source.exports)
    (funEntries : target.funs = source.funs)
    (covered : ∀ s, invariant s → codeAt target s = codeAt source s ∨
      ∃ before after, codeAt source s = some before ∧ codeAt target s = some after ∧
        Nonempty (FoldSite runtime s before after)) :
    FullPassSound.ObservableTraceRefines (FullPassSound.executionTraces runtime target initial)
      (FullPassSound.executionTraces runtime source initial) := by
  have equalStep (s : State World) (within : invariant s) :
      step runtime target s = step runtime source s := by
    change (match codeAt target s with
      | none => TracedStep.stuck | some b => exec runtime target s b) =
      (match codeAt source s with
      | none => TracedStep.stuck | some b => exec runtime source s b)
    rcases covered s within with unchanged | ⟨before, after, origin, optimized, ⟨site⟩⟩
    · rw [unchanged]
      cases codeAt source s with
      | none => rfl
      | some body =>
        cases body with
        | prim _ => rfl
        | control term => cases term <;> simp [exec, execTerm, exports, funEntries]
    · have sourceCode := site.sourceCode.trans (congrArg some site.sourcePrimitive)
      have targetCode := site.targetCode.trans (congrArg some site.targetPrimitive)
      simp only [origin, optimized, site.sourcePrimitive, site.targetPrimitive, exec]
      exact fold_instr_full_step runtime s site.run sourceCode targetCode site.success site.singleton
  have sameRun (fuel : Nat) (s : State World) (within : invariant s) :
      TracedStep.run (step runtime target) fuel s = TracedStep.run (step runtime source) fuel s := by
    induction fuel generalizing s with
    | zero => rfl
    | succ fuel ih =>
      simp only [TracedStep.run, equalStep s within]
      cases result : step runtime source s <;> simp only
      rename_i event s'
      rw [ih s' (closed s s' event within result)]
  apply FullPassSound.ObservableTraceRefines.of_traceRefines
  rintro trace ⟨fuel, run⟩
  rw [sameRun fuel initial start] at run
  exact ⟨fuel, run⟩

end BeamcProofs.Opt.Extracted.CoreToFullSsa
