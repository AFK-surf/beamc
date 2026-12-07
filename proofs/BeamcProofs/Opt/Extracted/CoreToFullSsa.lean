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

/-- Exact SSA destination list defined by any `ssa.SsaInstr` (aligned with `ssa::verify::instr_defs`). -/
def instrDests : ssa.SsaInstr → List ssa.ValId
  | .ConstSmall dst _ | .ConstAtom dst _ | .ConstNil dst
  | .ConstLiteral dst _ | .ConstFloatBits dst _
  | .BoxI64 dst _ | .UnboxI64 dst _ _
  | .Add dst _ _ _ | .Sub dst _ _ _ | .Mul dst _ _ _ | .IntDiv dst _ _ _ | .IntRem dst _ _ _
  | .CmpEq dst _ _ | .CmpLt dst _ _
  | .CallBif dst _ _ _ _ | .CallApply dst _ _ _ _ | .CallFun dst _ _ _
  | .MakeFun dst _ _ | .MakeTuple dst _ _ | .TupleGet dst _ _
  | .MakeCons dst _ _ | .ConsHead dst _ | .ConsTail dst _ | .Send dst _ _ _ => [dst]
  | .RecvPeek dst hasMsg => [dst, hasMsg]
  | .Prim dsts _ _ _ | .CallDirect dsts _ _ _ => dsts.val
  | _ => []

private theorem continuation_some_info {f : ssa.SsaFunction} {base : Nat}
    {fail : Option ssa.BlockId} {p : Nat}
    (h : continuation f base fail = some (some p)) :
    ∃ fb blk, fail = some fb ∧ f.blocks.val[fb.val]? = some blk ∧
      p = blockPc f base fb.val := by
  cases fail with
  | none => cases h
  | some fb =>
    unfold continuation at h
    cases hblk : f.blocks.val[fb.val]? with
    | none => simp [hblk] at h
    | some blk =>
      cases hpar : blk.params.val with
      | cons _ _ => simp [hblk, hpar] at h
      | nil =>
        simp only [hblk, hpar, List.isEmpty_nil, ↓reduceIte, Bind.bind, Option.bind, Option.some.injEq] at h
        exact ⟨fb, blk, rfl, hblk, h.symm⟩

private theorem prim_eq_bsStartMatch {op : ssa.PrimOp} (h : prim op = some .bsStartMatch) :
    op = .BsStartMatch := by
  cases op with
  | BsStartMatch => rfl
  | TypeTest t => cases t <;> simp [prim] at h
  | _ => simp [prim] at h

/-- Structural characterization of every `.prim` block emitted by `CoreToFullSsa.instr`. -/
protected theorem instr_prim_info {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {link : Link} {pb : PrimBlock}
    (h : instr f base entry ins link = some (.prim pb)) :
    pb.replacements = (instrDests ins).map (slot entry) ∧
    (pb.op = .bsStartMatch → ∃ dsts args fail, ins = .Prim dsts .BsStartMatch args fail) ∧
    (∀ p, pb.failBlock = some p →
      ∃ fb blk,
        (match ins with
          | .UnboxI64 _ _ fail | .IntDiv _ _ _ fail | .IntRem _ _ _ fail => fb = fail
          | .Add _ _ _ (some fail) | .Sub _ _ _ (some fail) | .Mul _ _ _ (some fail)
          | .Prim _ _ _ (some fail) => fb = fail
          | _ => False) ∧
        f.blocks.val[fb.val]? = some blk ∧
        p = blockPc f base fb.val) := by
  cases ins with
  | ConstSmall dst n =>
    simp only [instr, Option.bind_eq_bind] at h
    cases hs : smallValue f dst n.val <;> simp only [hs, Option.bind_none, Option.bind_some,
      Option.pure_def, Option.some.injEq] at h
    · cases h
    · unfold operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | ConstAtom dst atom =>
    simp only [instr, Option.some.injEq] at h
    unfold operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | ConstNil dst =>
    simp only [instr, Option.some.injEq] at h
    unfold operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | ConstLiteral dst id =>
    simp only [instr, Option.bind_eq_bind] at h
    cases hvt : valueType f dst <;> simp only [hvt] at h
    · cases h
    · rename_i ty
      cases ty with
      | Term =>
        cases hlit : link.literal id.val <;> simp only [hlit, Option.bind_none, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        · cases h
        · unfold operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
      | _ => simp at h
  | ConstFloatBits dst bits =>
    simp only [instr] at h
    cases hvt : valueType f dst <;> simp only [hvt] at h
    · cases h
    · rename_i ty
      cases ty with
      | Term => unfold operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
      | F64 => unfold operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
      | _ => simp at h
  | BoxI64 dst src =>
    simp only [instr, Option.some.injEq] at h
    unfold operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | UnboxI64 dst src fail =>
    simp only [instr, Option.bind_eq_bind] at h
    cases hc : continuation f base (some fail) <;> simp only [hc, Option.bind_none, Option.bind_some,
      Option.pure_def, Option.some.injEq] at h
    · cases h
    · unfold operation at h; cases h
      refine ⟨rfl, fun hcc => (by cases hcc), fun p hp => ?_⟩
      dsimp only at hp
      obtain ⟨fb, blk, hfb, hblk, hpEq⟩ := continuation_some_info (hp ▸ hc)
      cases Option.some.inj hfb
      exact ⟨fail, blk, rfl, hblk, hpEq⟩
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    simp only [instr, arith, Bind.bind, Option.bind] at h
    cases hc : continuation f base fail
    · rw [hc] at h; cases h
    · rw [hc] at h; dsimp only at h
      unfold operation at h; cases h
      refine ⟨rfl, fun hcc => ?_, fun p hp => ?_⟩
      · dsimp only at hcc; split at hcc <;> cases hcc
      · dsimp only at hp
        obtain ⟨fb, blk, hfb, hblk, hpEq⟩ := continuation_some_info (hp ▸ hc)
        subst hfb
        exact ⟨fb, blk, rfl, hblk, hpEq⟩
  | IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    simp only [instr, divide, Bind.bind, Option.bind] at h
    split at h <;> try cases h
    all_goals
      cases hc : continuation f base (some fail)
      · rw [hc] at h; cases h
      · rw [hc] at h; dsimp only at h
        unfold operation at h; cases h
        refine ⟨rfl, fun hcc => ?_, fun p hp => ?_⟩
        · dsimp only at hcc; split at hcc <;> cases hcc
        · dsimp only at hp
          obtain ⟨fb, blk, hfb, hblk, hpEq⟩ := continuation_some_info (hp ▸ hc)
          cases Option.some.inj hfb
          exact ⟨fail, blk, rfl, hblk, hpEq⟩
  | CmpEq dst lhs rhs | CmpLt dst lhs rhs =>
    simp only [instr] at h
    split at h
    · cases hi : intComparison _ (valueType f dst)
      · rw [hi] at h; cases h
      · rw [hi] at h; simp only [Option.map_some, Option.some.injEq] at h
        unfold operation at h; cases h
        refine ⟨rfl, fun hcc => ?_, fun _ hc => (by cases hc)⟩
        dsimp only at hcc; subst hcc
        unfold intComparison at hi
        cases hvt : valueType f dst with
        | none => rw [hvt] at hi; cases hi
        | some ty => rw [hvt] at hi; cases ty <;> simp at hi
    · cases h
  | Prim dsts op args fail =>
    simp only [instr] at h
    split at h
    · split at h <;> cases h
    · simp only [Bind.bind, Option.bind] at h
      cases hp : prim op
      · rw [hp] at h; cases h
      · rw [hp] at h; dsimp only at h
        cases hc : continuation f base fail
        · rw [hc] at h; cases h
        · rw [hc] at h; dsimp only at h; cases h
          refine ⟨rfl, fun hst => ?_, fun p hfail => ?_⟩
          · dsimp only at hst; subst hst
            have hop := prim_eq_bsStartMatch hp
            subst hop
            exact ⟨dsts, args, fail, rfl⟩
          · dsimp only at hfail
            obtain ⟨fb, blk, hfb, hblk, hpEq⟩ := continuation_some_info (hfail ▸ hc)
            subst hfb
            exact ⟨fb, blk, rfl, hblk, hpEq⟩
  | CallDirect dsts id args fail =>
    cases fail <;> simp only [instr] at h
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h⟩; cases h
    · cases h
  | CallBif _ _ _ _ fail | CallApply _ _ _ _ fail | CallFun _ _ _ fail =>
    cases fail <;> simp only [instr] at h <;> cases h
  | MakeFun dst id free =>
    simp only [instr, Option.bind_eq_bind] at h
    cases hc : link.callee id <;> simp only [hc, Option.bind_none, Option.bind_some] at h
    · cases h
    · rename_i p; cases p with
      | mk callee _ =>
        cases hf : link.funs callee.mod_atom.val id.val <;> simp only [hf, Option.bind_none, Option.bind_some] at h
        · cases h
        · split at h
          · unfold operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
          · cases h
  | MakeTuple dst args _ | TupleGet dst _ _ | ConsHead dst _ | ConsTail dst _ | Send dst _ _ _ =>
    simp only [instr, Option.some.injEq] at h
    unfold operation at h; cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | RecvRemove | HeapCheck _ | Line _ =>
    simp only [instr, Option.some.injEq] at h
    cases h; exact ⟨rfl, fun hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | RedsCheck _ => simp only [instr] at h; cases h
  | _ => simp only [instr] at h; cases h

/-- `.Prim dsts .BsStartMatch args fail` only projects to `.prim pb` with `pb.op = .bsStartMatch`. -/
protected theorem instr_bsStartMatch_eq_prim {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {link : Link} {blk : Block}
    (h : instr f base entry (.Prim dsts .BsStartMatch args fail) link = some blk) :
    ∃ pb, blk = .prim pb ∧ pb.op = .bsStartMatch := by
  simp only [instr, prim, Bind.bind, Option.bind] at h
  cases hc : continuation f base fail with
  | none => rw [hc] at h; cases h
  | some ex => rw [hc] at h; cases h; exact ⟨_, rfl, rfl⟩

/-- Structural characterization of every `.control` block emitted by `CoreToFullSsa.instr`. -/
protected theorem instr_control_info {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {link : Link} {ct : Term}
    (h : instr f base entry ins link = some (.control ct)) :
    (∀ dsts args fail, ins ≠ .Prim dsts .BsStartMatch args fail) ∧
    ((∃ cost, ct = .checkReductions cost ∧ instrDests ins = []) ∨
     (∃ pc args, ct = .callDirect pc args (.keepMany ((instrDests ins).map (slot entry)))) ∨
     (∃ pc params args, ct = .callWorker pc params args (.keepMany ((instrDests ins).map (slot entry)))) ∨
     (∃ m n args, ct = .callImport m n args (.keepMany ((instrDests ins).map (slot entry)))) ∨
     (∃ m n args d, instrDests ins = [d] ∧ ct = .callImport m n args (.keep (slot entry d))) ∨
     (∃ fv args d, instrDests ins = [d] ∧ ct = .callClosure fv args (.keep (slot entry d))) ∨
     (∃ mv fv args d, instrDests ins = [d] ∧ ct = .callApply mv fv args (.keep (slot entry d)))) := by
  have hneStart : ∀ dsts args fail, ins ≠ .Prim dsts .BsStartMatch args fail := by
    intro dsts args fail hEq
    rw [hEq] at h
    obtain ⟨pb, hblk, _⟩ := CoreToFullSsa.instr_bsStartMatch_eq_prim h
    cases hblk
  refine ⟨hneStart, ?_⟩
  cases ins with
  | RedsCheck cost =>
    simp only [instr, Option.some.injEq] at h
    cases h; exact Or.inl ⟨cost.val, rfl, rfl⟩
  | CallBif dst m n args fail =>
    cases fail <;> simp only [instr, Option.some.injEq] at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, _, dst, rfl, rfl⟩))))
    · cases h
  | CallFun dst fv args fail =>
    cases fail <;> simp only [instr, Option.some.injEq] at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, dst, rfl, rfl⟩)))))
    · cases h
  | CallApply dst mv fv args fail =>
    cases fail <;> simp only [instr, Option.some.injEq] at h
    · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, dst, rfl, rfl⟩)))))
    · cases h
  | Prim dsts op args fail =>
    simp only [instr] at h
    split at h
    · rename_i idx m n
      cases hds : dsts.val with
      | nil => simp [hds] at h
      | cons d rest =>
        cases rest with
        | cons _ _ => simp [hds] at h
        | nil =>
          simp only [hds, Option.some.injEq] at h
          cases h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, _, d, by simp [instrDests, hds], rfl⟩))))
    · simp only [Bind.bind, Option.bind] at h
      cases hp : prim op
      · rw [hp] at h; cases h
      · rw [hp] at h; dsimp only at h
        cases hc : continuation f base fail
        · rw [hc] at h; cases h
        · rw [hc] at h; dsimp only at h; cases h
  | CallDirect dsts id args fail =>
    cases fail with
    | some _ => simp only [instr] at h; cases h
    | none =>
      simp only [instr, Option.map_eq_some_iff] at h
      obtain ⟨t', hd, hEq⟩ := h
      cases hEq
      unfold directCall at hd
      dsimp only [Bind.bind, Option.bind] at hd
      cases hc : link.callee id <;> simp only [hc] at hd
      · cases hd
      · rename_i p; cases p with
        | mk callee pc =>
          split at hd
          · cases hd
          · split at hd
            · cases hd
            · cases hconv : callee.conv with
              | Boxed =>
                simp only [hconv] at hd
                split at hd
                · cases hd; exact Or.inr (Or.inl ⟨pc, _, rfl⟩)
                · split at hd
                  · cases hd
                    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨callee.mod_atom.val, callee.fun_atom.val, _, rfl⟩)))
                  · cases hd
              | UnboxedWorker =>
                simp only [hconv] at hd
                split at hd
                · cases hd
                · cases hreps : callee.param_types.val.mapM callRep <;> simp only [hreps] at hd
                  · cases hd
                  · cases hd; exact Or.inr (Or.inr (Or.inl ⟨pc, _, _, rfl⟩))
  | _ =>
    simp only [instr] at h
    repeat (first
      | cases h
      | split at h
      | (simp only [Bind.bind, Option.bind] at h; split at h)
      | (unfold arith at h; dsimp only [Bind.bind, Option.bind] at h; split at h)
      | (unfold divide at h; dsimp only [Bind.bind, Option.bind] at h; split at h)
      | (unfold operation at h; cases h)
      | (simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h⟩; cases h))

/-- Structural characterization of `CoreToFullSsa.term` on `.TailCallDirect`. -/
protected theorem term_tailCallDirect_info {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {loc : ssa.FuncId → Option Nat} {link : Link}
    {callee : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId} {ft : Term}
    (h : term f base entry loc (.TailCallDirect callee args) link = some ft) :
    (∃ pc, ft = .callDirect pc (args.val.map (operand entry)) .tail) ∨
    (∃ m n, ft = .callImport m n (args.val.map (operand entry)) .tail) ∨
    (∃ pc params, ft = .callWorker pc params (args.val.map (operand entry)) .tail) := by
  simp only [term] at h
  cases hlc : link.callee callee with
  | none =>
    simp only [hlc, Option.map_eq_some_iff] at h
    obtain ⟨pc, _, rfl⟩ := h
    exact Or.inl ⟨pc, rfl⟩
  | some p =>
    cases p with
    | mk fCallee pc =>
      simp only [hlc, directCall, Bind.bind, Option.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · cases hconv : fCallee.conv with
        | Boxed =>
          simp only [hconv] at h
          split at h
          · cases h; exact Or.inl ⟨pc, rfl⟩
          · split at h
            · cases h; exact Or.inr (Or.inl ⟨fCallee.mod_atom.val, fCallee.fun_atom.val, rfl⟩)
            · cases h
        | UnboxedWorker =>
          simp only [hconv] at h
          split at h
          · cases h
          · cases hreps : fCallee.param_types.val.mapM callRep <;> simp only [hreps] at h
            · cases h
            · cases h; exact Or.inr (Or.inr ⟨pc, _, rfl⟩)

/-- Structural relocation lemma for `CoreToFullSsa.directCall` under link-table correspondence. -/
protected theorem directCall_relocate_info {caller : Nat} {entry : List ssa.ValId}
    {linkS linkT : Link} {id : ssa.FuncId} {args : List ssa.ValId} {mode : CallMode}
    {tS tT : Term} {Rel : Nat → Nat → Nat → Nat → Prop}
    (hS : directCall caller entry linkS id args mode = some tS)
    (hT : directCall caller entry linkT id args mode = some tT)
    (hcallee : ∀ id fS pcS, linkS.callee id = some (fS, pcS) →
      ∃ fT pcT, linkT.callee id = some (fT, pcT) ∧
        fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
        fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
        (fS.mod_atom.val = caller → Rel caller pcS pcT fS.param_types.val.length))
    (hexp : ∀ m n a, linkT.exportId m n a = linkS.exportId m n a) :
    (∃ sp tp reps,
      tS = (match reps with | none => .callDirect sp (args.map (operand entry)) mode
                            | some r => .callWorker sp r (args.map (operand entry)) mode) ∧
      tT = (match reps with | none => .callDirect tp (args.map (operand entry)) mode
                            | some r => .callWorker tp r (args.map (operand entry)) mode) ∧
      Rel caller sp tp args.length) ∨
    (∃ m n,
      tS = .callImport m n (args.map (operand entry)) mode ∧
      tT = .callImport m n (args.map (operand entry)) mode) := by
  unfold directCall at hS hT
  simp only [Bind.bind, Option.bind] at hS hT
  cases hcS : linkS.callee id with
  | none => rw [hcS] at hS; cases hS
  | some pS =>
    cases pS with
    | mk fS pcS =>
      obtain ⟨fT, pcT, hcT, hmod, hfun, hconv, hpt, hrt, hrel⟩ := hcallee id fS pcS hcS
      rw [hcS] at hS; rw [hcT] at hT
      simp only [hmod, hfun, hconv, hpt, hrt, hexp] at hT
      dsimp only at hS hT
      split at hS
      · cases hS
      · rename_i hlenEq
        have hlenS : fS.param_types.val.length = args.length := by omega
        simp only [hlenEq, ↓reduceIte] at hT
        cases hrm : (match mode with
            | .keep _ => fS.ret_types.val.length == 1
            | .keepMany dsts => fS.ret_types.val.length == dsts.length
            | .tail => true) with
        | false => simp [hrm] at hS
        | true =>
          simp only [hrm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hS hT
          cases hc : fS.conv with
          | Boxed =>
            simp only [hc] at hS hT
            split at hS
            · rename_i hmEq
              simp only [hmEq, ↓reduceIte] at hT
              cases hS; cases hT
              exact Or.inl ⟨pcS, pcT, none, rfl, rfl, hlenS ▸ hrel hmEq⟩
            · rename_i hmNe
              simp only [hmNe, ↓reduceIte] at hT
              split at hS
              · rename_i heid
                simp only [heid, ↓reduceIte] at hT
                cases hS; cases hT
                exact Or.inr ⟨fS.mod_atom.val, fS.fun_atom.val, rfl, rfl⟩
              · cases hS
          | UnboxedWorker =>
            simp only [hc] at hS hT
            split at hS
            · cases hS
            · rename_i hmNe
              have hmEq : fS.mod_atom.val = caller := by omega
              simp only [hmNe, ↓reduceIte] at hT
              cases hreps : fS.param_types.val.mapM callRep with
              | none => simp [hreps] at hS
              | some reps =>
                simp only [hreps, Option.pure_def, Option.some.injEq] at hS hT
                cases hS; cases hT
                exact Or.inl ⟨pcS, pcT, some reps, rfl, rfl, hlenS ▸ hrel hmEq⟩

/-- Structural relocation lemma for every instruction emitted by `CoreToFullSsa.instr` in an
unchanged external function `g` placed at `(baseS, baseT)` under link-table correspondence. -/
protected theorem instr_relocate_info {g : ssa.SsaFunction} {baseS baseT : Nat}
    {entry : List ssa.ValId} {ins : ssa.SsaInstr} {linkS linkT : Link}
    {blkS blkT : Block} {Rel : Nat → Nat → Nat → Nat → Prop}
    (hS : instr g baseS entry ins linkS = some blkS)
    (hT : instr g baseT entry ins linkT = some blkT)
    (hlit : ∀ id, linkT.literal id = linkS.literal id)
    (hcallee : ∀ id fS pcS, linkS.callee id = some (fS, pcS) →
      ∃ fT pcT, linkT.callee id = some (fT, pcT) ∧
        fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
        fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
        (fS.mod_atom.val = g.mod_atom.val → Rel g.mod_atom.val pcS pcT fS.param_types.val.length))
    (hexp : ∀ m n a, linkT.exportId m n a = linkS.exportId m n a)
    (hfuns : ∀ m idx feS, linkS.funs m idx = some feS →
      ∃ feT, linkT.funs m idx = some feT ∧ feT.signature = feS.signature) :
    (∃ pbS pbT, blkS = .prim pbS ∧ blkT = .prim pbT ∧
      pbS.op = pbT.op ∧ pbS.args = pbT.args ∧ pbS.replacements = pbT.replacements ∧
      (∀ op ∈ pbS.args, (∃ v, op = .constant v) ∨ (∃ n, op = .param (n + 1))) ∧
      (match pbS.failBlock, pbT.failBlock with
        | none, none => True
        | some fS, some fT => ∃ fb : ssa.BlockId, g.blocks.val[fb.val]?.isSome = true ∧
            fS = blockPc g baseS fb.val ∧ fT = blockPc g baseT fb.val
        | _, _ => False)) ∨
    (∃ cost, blkS = .control (.checkReductions cost) ∧ blkT = .control (.checkReductions cost)) ∨
    (∃ sp tp reps args mode,
      blkS = .control (match reps with | none => .callDirect sp args mode | some r => .callWorker sp r args mode) ∧
      blkT = .control (match reps with | none => .callDirect tp args mode | some r => .callWorker tp r args mode) ∧
      mode ≠ .tail ∧ (∀ op ∈ args, ∃ n, op = .param (n + 1)) ∧ Rel g.mod_atom.val sp tp args.length) ∨
    (∃ m n args mode,
      blkS = .control (.callImport m n args mode) ∧ blkT = .control (.callImport m n args mode) ∧
      mode ≠ .tail ∧ (∀ op ∈ args, ∃ n, op = .param (n + 1))) ∨
    (∃ fv args mode,
      blkS = .control (.callClosure fv args mode) ∧ blkT = .control (.callClosure fv args mode) ∧
      mode ≠ .tail ∧ (∃ n, fv = .param (n + 1)) ∧ (∀ op ∈ args, ∃ n, op = .param (n + 1))) ∨
    (∃ mv fv args mode,
      blkS = .control (.callApply mv fv args mode) ∧ blkT = .control (.callApply mv fv args mode) ∧
      mode ≠ .tail ∧ (∃ n, mv = .param (n + 1)) ∧ (∃ n, fv = .param (n + 1)) ∧
      (∀ op ∈ args, ∃ n, op = .param (n + 1))) := by
  have hcontRel : ∀ (fail : Option ssa.BlockId) (exS exT : Option Nat),
      continuation g baseS fail = some exS →
      continuation g baseT fail = some exT →
      match exS, exT with
      | none, none => True
      | some fS, some fT => ∃ fb : ssa.BlockId, g.blocks.val[fb.val]?.isSome = true ∧
          fS = blockPc g baseS fb.val ∧ fT = blockPc g baseT fb.val
      | _, _ => False := by
    intro fail exS exT hcS hcT
    cases fail with
    | none => cases hcS; cases hcT; trivial
    | some fb =>
      unfold continuation at hcS hcT
      cases hblk : g.blocks.val[fb.val]? with
      | none => simp [hblk] at hcS
      | some blk =>
        simp only [hblk, Bind.bind, Option.bind] at hcS hcT
        split at hcS
        · rename_i hemp
          simp only [hemp, ↓reduceIte, Option.some.injEq] at hcS hcT
          subst hcS; subst hcT
          exact ⟨fb, by simp [hblk], rfl, rfl⟩
        · cases hcS
  have hmapOp : ∀ (vs : List ssa.ValId), ∀ op ∈ vs.map (operand entry), ∃ n, op = .param (n + 1) := by
    intro vs op hop; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hop; exact ⟨slot entry v, rfl⟩
  have hmapOp' : ∀ (vs : List ssa.ValId), ∀ op ∈ vs.map (operand entry),
      (∃ v, op = .constant v) ∨ (∃ n, op = .param (n + 1)) := by
    intro vs op hop; exact Or.inr (hmapOp vs op hop)
  cases ins with
  | ConstSmall dst n =>
    simp only [instr, Bind.bind, Option.bind] at hS hT
    cases hs : smallValue g dst n.val <;> simp only [hs] at hS hT
    · cases hS
    · cases hS; cases hT
      exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inl ⟨_, rfl⟩, trivial⟩
  | ConstAtom dst atom | ConstNil dst =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inl ⟨_, rfl⟩, trivial⟩
  | ConstLiteral dst id =>
    simp only [instr, Bind.bind, Option.bind, hlit] at hS hT
    rw [hS] at hT; cases Option.some.inj hT
    cases hvt : valueType g dst <;> simp only [hvt] at hS
    · cases hS
    · rename_i ty; cases ty <;> simp only at hS
      all_goals try cases hS
      cases hl : linkS.literal id.val <;> simp only [hl] at hS
      · cases hS
      · cases hS
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inl ⟨_, rfl⟩, trivial⟩
  | ConstFloatBits dst bits =>
    simp only [instr] at hS hT
    rw [hS] at hT; cases Option.some.inj hT
    cases hvt : valueType g dst <;> simp only [hvt] at hS
    · cases hS
    · rename_i ty; cases ty <;> simp only at hS
      all_goals cases hS
      all_goals exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inl ⟨_, rfl⟩, trivial⟩
  | BoxI64 dst src | TupleGet dst src _ | ConsHead dst src | ConsTail dst src =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inr ⟨_, rfl⟩, trivial⟩
  | UnboxI64 dst src fail =>
    simp only [instr, Bind.bind, Option.bind] at hS hT
    cases hcS : continuation g baseS (some fail) <;> simp only [hcS] at hS
    · cases hS
    · cases hcT : continuation g baseT (some fail) <;> simp only [hcT] at hT
      · cases hT
      · cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          fun op hop => by simp at hop; subst hop; exact Or.inr ⟨_, rfl⟩, hcontRel _ _ _ hcS hcT⟩
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    simp only [instr, arith, Bind.bind, Option.bind] at hS hT
    cases hcS : continuation g baseS fail <;> simp only [hcS] at hS
    · cases hS
    · cases hcT : continuation g baseT fail <;> simp only [hcT] at hT
      · cases hT
      · cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          fun op hop => by simp at hop; rcases hop with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩,
          hcontRel _ _ _ hcS hcT⟩
  | IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    simp only [instr, divide, Bind.bind, Option.bind] at hS hT
    cases hvtD : valueType g dst with
    | none => simp [hvtD] at hS
    | some td =>
      cases hvtL : valueType g lhs with
      | none => simp [hvtD, hvtL] at hS
      | some tl =>
        cases hvtR : valueType g rhs with
        | none => simp [hvtD, hvtL, hvtR] at hS
        | some tr =>
          cases td <;> cases tl <;> cases tr <;> simp only [hvtD, hvtL, hvtR] at hS hT
          all_goals try cases hS
          all_goals
            cases hcS : continuation g baseS (some fail)
            · rw [hcS] at hS; cases hS
            · rw [hcS] at hS; dsimp only at hS
              cases hcT : continuation g baseT (some fail)
              · rw [hcT] at hT; cases hT
              · rw [hcT] at hT; dsimp only at hT
                cases hS; cases hT
                exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
                  fun op hop => by simp at hop; rcases hop with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩,
                  hcontRel _ _ _ hcS hcT⟩
  | CmpEq dst lhs rhs =>
    simp only [instr] at hS hT
    rw [hS] at hT; cases Option.some.inj hT
    split at hS
    · cases hi : intComparison true (valueType g dst) <;> simp only [hi, Option.map_none, Option.map_some] at hS
      · cases hS
      · cases hS
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          fun op hop => by simp at hop; rcases hop with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩, trivial⟩
    · cases hS
  | CmpLt dst lhs rhs =>
    simp only [instr] at hS hT
    rw [hS] at hT; cases Option.some.inj hT
    split at hS
    · cases hi : intComparison false (valueType g dst) <;> simp only [hi, Option.map_none, Option.map_some] at hS
      · cases hS
      · cases hS
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          fun op hop => by simp at hop; rcases hop with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩, trivial⟩
    · cases hS
  | Prim dsts op args fail =>
    simp only [instr] at hS hT
    split at hS
    · rename_i idx m n
      simp only at hT
      cases hds : dsts.val with
      | nil => simp [hds] at hS
      | cons d rest =>
        cases rest with
        | cons _ _ => simp [hds] at hS
        | nil =>
          simp only [hds, Option.some.injEq] at hS hT; subst hS; subst hT
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, _, _, rfl, rfl, fun hc => (by cases hc), hmapOp args.val⟩)))
    · rename_i hnotBif
      simp only [Bind.bind, Option.bind] at hS hT
      cases hp : prim op <;> simp only [hp] at hS hT
      · cases hS
      · cases hcS : continuation g baseS fail <;> simp only [hcS] at hS
        · cases hS
        · cases hcT : continuation g baseT fail <;> simp only [hcT] at hT
          · cases hT
          · cases hS; cases hT
            exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, hmapOp' args.val, hcontRel _ _ _ hcS hcT⟩
  | CallDirect dsts id args fail =>
    cases fail with
    | some _ => simp [instr] at hS
    | none =>
      simp only [instr, Option.map_eq_some_iff] at hS hT
      obtain ⟨tS, hdS, hblkS⟩ := hS
      obtain ⟨tT, hdT, hblkT⟩ := hT
      subst hblkS; subst hblkT
      rcases CoreToFullSsa.directCall_relocate_info hdS hdT hcallee hexp with
        ⟨sp, tp, reps, htS, htT, hrel⟩ | ⟨m, n, htS, htT⟩
      · subst htS; subst htT
        exact Or.inr (Or.inr (Or.inl ⟨sp, tp, reps, args.val.map (operand entry),
          .keepMany (dsts.val.map (slot entry)), (by cases reps <;> rfl), (by cases reps <;> rfl),
          fun hc => (by cases hc), hmapOp args.val, by simpa only [List.length_map] using hrel⟩))
      · subst htS; subst htT
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n, _, _, rfl, rfl, fun hc => (by cases hc), hmapOp args.val⟩)))
  | CallBif dst m n args fail =>
    cases fail <;> simp only [instr, Option.some.injEq] at hS hT
    · subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, _, _, rfl, rfl, fun hc => (by cases hc), hmapOp args.val⟩)))
    · cases hS
  | CallFun dst fv args fail =>
    cases fail <;> simp only [instr, Option.some.injEq] at hS hT
    · subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, fun hc => (by cases hc), ⟨_, rfl⟩, hmapOp args.val⟩))))
    · cases hS
  | CallApply dst mv fv args fail =>
    cases fail <;> simp only [instr, Option.some.injEq] at hS hT
    · subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, fun hc => (by cases hc), ⟨_, rfl⟩, ⟨_, rfl⟩, hmapOp args.val⟩))))
    · cases hS
  | MakeFun dst id free =>
    simp only [instr, Bind.bind, Option.bind] at hS hT
    cases hcS : linkS.callee id with
    | none => rw [hcS] at hS; cases hS
    | some pS =>
      cases pS with
      | mk fS pcS =>
        obtain ⟨fT, pcT, hcT, hmod, _, _, _, _, _⟩ := hcallee id fS pcS hcS
        rw [hcS] at hS; rw [hcT] at hT; dsimp only at hS hT
        cases hfS : linkS.funs fS.mod_atom.val id.val with
        | none => rw [hfS] at hS; cases hS
        | some feS =>
          obtain ⟨feT, hfT, hsig⟩ := hfuns fS.mod_atom.val id.val feS hfS
          rw [hfS] at hS; rw [hmod, hfT] at hT; dsimp only at hS hT
          rw [hsig] at hT
          split at hS
          · rename_i hcap
            simp only [hcap, ↓reduceIte] at hT
            cases hS; cases hT
            exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, hmapOp' free.val, trivial⟩
          · cases hS
  | MakeTuple dst args _ =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, hmapOp' args.val, trivial⟩
  | Send dst pid msg _ =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
      fun op hop => by simp at hop; rcases hop with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩, trivial⟩
  | RecvRemove | HeapCheck _ =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop, trivial⟩
  | Line _ =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inl ⟨_, rfl⟩, trivial⟩
  | RedsCheck cost =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inr (Or.inl ⟨cost.val, rfl, rfl⟩)
  | _ => simp [instr] at hS

/-- Structural result of replacing a single function `p.functions[fi]` (`before → after`) with
unchanged signature/module/capture-counts in `CoreToFullSsa.program p external = some source`
vs `CoreToFullSsa.program q external = some target`. -/
structure ProgramReplaceInfo (p q : ssa.SsaProgram) (fi : Usize) (before after : ssa.SsaFunction)
    (external : Exports) (source target : Program) where
  baseBefore : Nat
  arrS : Array Block
  arrT : Array Block
  funcS : function before baseBefore (fun _ => none) (programLink p) = some arrS
  funcT : function after baseBefore (fun _ => none) (programLink q) = some arrT
  placedS : ∀ off (hoff : off < arrS.size),
    (source.blocks before.mod_atom.val)[baseBefore + off]? = some (arrS[off]'hoff)
  placedT : ∀ off (hoff : off < arrT.size),
    (target.blocks before.mod_atom.val)[baseBefore + off]? = some (arrT[off]'hoff)
  calleeRel : ∀ id fS pcS, (programLink p).callee id = some (fS, pcS) →
    (id.val = fi.val ∧ fS = before ∧ pcS = baseBefore ∧
      (programLink q).callee id = some (after, baseBefore)) ∨
    (id.val ≠ fi.val ∧
      (fS.mod_atom.val = before.mod_atom.val → pcS < baseBefore ∨ baseBefore + arrS.size ≤ pcS) ∧
      (programLink q).callee id = some (fS,
        if fS.mod_atom.val = before.mod_atom.val then
          if pcS < baseBefore then pcS else baseBefore + arrT.size + (pcS - (baseBefore + arrS.size))
        else pcS))
  calleeNone : ∀ id, (programLink p).callee id = none → (programLink q).callee id = none
  exportIdEq : ∀ m n a, (programLink q).exportId m n a = (programLink p).exportId m n a
  literalEq : ∀ id, (programLink q).literal id = (programLink p).literal id
  exportsEqExternal : ∀ m n a, (programLink p).exportId m n a = none →
    source.exports m n a = external m n a ∧ target.exports m n a = external m n a
  exportsInternal : ∀ m n a id, (programLink p).exportId m n a = some id →
    (source.exports m n a ≠ .builtin ∧ target.exports m n a ≠ .builtin) ∧
    (source.exports m n a = .undefined ↔ target.exports m n a = .undefined) ∧
    (∀ sp, source.exports m n a = .function sp →
      ∃ tp, target.exports m n a = .function tp ∧
        ((m = before.mod_atom.val ∧ sp = baseBefore ∧ tp = baseBefore ∧ id.val = fi.val) ∨
         ((m = before.mod_atom.val → sp < baseBefore ∨ baseBefore + arrS.size ≤ sp) ∧
          tp = if m = before.mod_atom.val then
                 if sp < baseBefore then sp else baseBefore + arrT.size + (sp - (baseBefore + arrS.size))
               else sp))) ∧
    (∀ tp, target.exports m n a = .function tp → ∃ sp, source.exports m n a = .function sp)
  funsTables : source.funs = (programLink p).funs ∧ target.funs = (programLink q).funs
  funsRelS : ∀ m idx se, source.funs m idx = some se →
    ∃ te, target.funs m idx = some te ∧ te.signature = se.signature ∧
      ((m = before.mod_atom.val ∧ se.pc = baseBefore ∧ te.pc = baseBefore ∧ idx = fi.val ∧
        se.signature.arity + se.signature.captures = before.param_types.val.length) ∨
       ((m = before.mod_atom.val → se.pc < baseBefore ∨ baseBefore + arrS.size ≤ se.pc) ∧
        te.pc = if m = before.mod_atom.val then
                  if se.pc < baseBefore then se.pc else baseBefore + arrT.size + (se.pc - (baseBefore + arrS.size))
                else se.pc))
  funsRelT : ∀ m idx te, target.funs m idx = some te →
    ∃ se, source.funs m idx = some se ∧ se.signature = te.signature ∧
      ((m = before.mod_atom.val ∧ se.pc = baseBefore ∧ te.pc = baseBefore ∧ idx = fi.val ∧
        te.signature.arity + te.signature.captures = before.param_types.val.length) ∨
       ((m = before.mod_atom.val → se.pc < baseBefore ∨ baseBefore + arrS.size ≤ se.pc) ∧
        te.pc = if m = before.mod_atom.val then
                  if se.pc < baseBefore then se.pc else baseBefore + arrT.size + (se.pc - (baseBefore + arrS.size))
                else se.pc))
  extBlockAt : ∀ m pcS pcT,
    (m = before.mod_atom.val → pcS < baseBefore ∨ baseBefore + arrS.size ≤ pcS) →
    pcT = (if m = before.mod_atom.val then
             if pcS < baseBefore then pcS else baseBefore + arrT.size + (pcS - (baseBefore + arrS.size))
           else pcS) →
    ((source.blocks m)[pcS]? = none ∧ (target.blocks m)[pcT]? = none) ∨
    ∃ (g : ssa.SsaFunction) (baseS baseT off : Nat) (arrG_S arrG_T : Array Block)
      (hoff : off < arrG_T.size) (hsize : arrG_S.size = arrG_T.size),
      g.mod_atom.val = m ∧
      pcS = baseS + off ∧ pcT = baseT + off ∧
      (m = before.mod_atom.val → baseS < baseBefore → baseS + arrG_S.size ≤ baseBefore) ∧
      (m = before.mod_atom.val → ¬ (baseS < baseBefore) → baseBefore + arrS.size ≤ baseS) ∧
      baseT = (if m = before.mod_atom.val then
                 if baseS < baseBefore then baseS else baseBefore + arrT.size + (baseS - (baseBefore + arrS.size))
               else baseS) ∧
      function g baseS (fun _ => none) (programLink p) = some arrG_S ∧
      function g baseT (fun _ => none) (programLink q) = some arrG_T ∧
      (source.blocks m)[pcS]? = some (arrG_S[off]'(hsize.symm ▸ hoff)) ∧
      (target.blocks m)[pcT]? = some (arrG_T[off]'hoff)

private theorem blockPc_add_shift (f : ssa.SsaFunction) (base d index : Nat) :
    blockPc f (base + d) index = blockPc f base index + d := by
  unfold blockPc
  generalize hxs : f.blocks.val.take index = xs
  clear hxs
  induction xs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons]
    have h1 : base + d + b.instrs.val.length + 1 = (base + b.instrs.val.length + 1) + d := by omega
    rw [h1, ih]

private theorem blockPc_eq_add_zero_local (f : ssa.SsaFunction) (base index : Nat) :
    blockPc f base index = base + blockPc f 0 index := by
  have h := blockPc_add_shift f 0 base index
  simp only [Nat.zero_add] at h
  omega

private theorem list_mapM_length_local {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs' ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hxs : xs'.mapM f with
      | none => simp [List.mapM_cons, ha, hxs] at h
      | some bs =>
        simp only [List.mapM_cons, ha, hxs, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h; simp [ih hxs]

private theorem function_size_eq_blockPc0 {f : ssa.SsaFunction} {base : Nat}
    {loc : ssa.FuncId → Option Nat} {link : Link} {arr : Array Block}
    (hfunc : function f base loc link = some arr) :
    arr.size = blockPc f 0 f.blocks.val.length := by
  unfold function at hfunc
  cases hentry : f.blocks.val.head? with
  | none => rw [hentry] at hfunc; cases hfunc
  | some entryBlk =>
    simp only [hentry, Option.bind_eq_bind, Option.bind_some] at hfunc
    cases hmap : f.blocks.val.mapM (fun b => block f base entryBlk.params.val loc b link) with
    | none => simp [hmap] at hfunc
    | some blks =>
      simp only [hmap, Option.bind_some, Option.pure_def, Option.some.injEq] at hfunc
      subst arr
      have hlen : ∀ (xs : List ssa.SsaBlock) (ys : List (List Block)),
          xs.mapM (fun b => block f base entryBlk.params.val loc b link) = some ys →
          ys.flatten.length = xs.foldl (fun acc b => acc + b.instrs.val.length + 1) 0 := by
        intro xs
        induction xs with
        | nil => intro ys h; cases h; rfl
        | cons x rest ih =>
          intro ys h
          cases hx : block f base entryBlk.params.val loc x link with
          | none => simp [List.mapM_cons, hx] at h
          | some bx =>
            cases hrest : rest.mapM (fun b => block f base entryBlk.params.val loc b link) with
            | none => simp [List.mapM_cons, hx, hrest] at h
            | some bys =>
              simp only [List.mapM_cons, hx, hrest, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Option.some.injEq] at h
              subst ys
              have hbxLen : bx.length = x.instrs.val.length + 1 := by
                unfold block at hx
                cases hm : x.instrs.val.mapM (fun i => instr f base entryBlk.params.val i link) with
                | none => simp [hm] at hx
                | some body =>
                  simp only [hm, Option.bind_eq_bind, Option.bind_some] at hx
                  cases ht : term f base entryBlk.params.val loc x.term link with
                  | none => simp [ht] at hx
                  | some last =>
                    simp only [ht, Option.bind_some, Option.pure_def, Option.some.injEq] at hx
                    subst bx; simp [list_mapM_length_local hm]
              have hshift : ∀ (zs : List ssa.SsaBlock) (k : Nat),
                  zs.foldl (fun acc b => acc + b.instrs.val.length + 1) k =
                    k + zs.foldl (fun acc b => acc + b.instrs.val.length + 1) 0 := by
                intro zs; induction zs with
                | nil => intro k; simp
                | cons z zs' ihz =>
                  intro k; simp only [List.foldl_cons, Nat.zero_add]
                  rw [ihz (k + z.instrs.val.length + 1), ihz (z.instrs.val.length + 1)]; omega
              simp only [List.flatten_cons, List.length_append, hbxLen, List.foldl_cons, Nat.zero_add]
              rw [ih bys hrest, hshift rest (x.instrs.val.length + 1)]
      unfold blockPc
      rw [List.take_of_length_le (Nat.le_refl _)]
      exact hlen f.blocks.val blks hmap

private def funcsSpan (fs : List ssa.SsaFunction) (pc : Nat) : Nat :=
  fs.foldl (fun acc f => blockPc f acc f.blocks.val.length) pc

private theorem funcsSpan_add (fs : List ssa.SsaFunction) (pc d : Nat) :
    funcsSpan fs (pc + d) = funcsSpan fs pc + d := by
  unfold funcsSpan
  induction fs generalizing pc with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.foldl_cons, blockPc_add_shift]
    exact ih _

private theorem funcsSpan_ge (fs : List ssa.SsaFunction) (pc : Nat) :
    pc ≤ funcsSpan fs pc := by
  have h := funcsSpan_add fs 0 pc
  simp only [Nat.zero_add] at h
  omega

private theorem placeFunctions_shift (fs : List ssa.SsaFunction) (pc d : Nat) :
    placeFunctions fs (pc + d) = (placeFunctions fs pc).map (fun (f, b) => (f, b + d)) := by
  induction fs generalizing pc with
  | nil => rfl
  | cons f rest ih =>
    simp only [placeFunctions, List.map_cons, blockPc_add_shift]
    exact congrArg _ (ih _)

private theorem placeFunctions_append (xs ys : List ssa.SsaFunction) (pc : Nat) :
    placeFunctions (xs ++ ys) pc = placeFunctions xs pc ++ placeFunctions ys (funcsSpan xs pc) := by
  induction xs generalizing pc with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.cons_append, placeFunctions, funcsSpan, List.foldl_cons]
    exact congrArg _ (ih _)

private theorem placeFunctions_mem_bounds {fs : List ssa.SsaFunction} {pc : Nat}
    {g : ssa.SsaFunction} {b : Nat} (h : (g, b) ∈ placeFunctions fs pc) :
    pc ≤ b ∧ b + blockPc g 0 g.blocks.val.length ≤ funcsSpan fs pc := by
  induction fs generalizing pc with
  | nil => simp [placeFunctions] at h
  | cons f rest ih =>
    simp only [placeFunctions, List.mem_cons] at h
    rcases h with hEq | hrest
    · cases hEq
      have hge := funcsSpan_ge rest (blockPc g b g.blocks.val.length)
      have h1 : blockPc g b g.blocks.val.length = b + blockPc g 0 g.blocks.val.length :=
        blockPc_eq_add_zero_local g b g.blocks.val.length
      exact ⟨Nat.le_refl _, by rw [← h1]; exact hge⟩
    · obtain ⟨h1, h2⟩ := ih hrest
      have hge : pc ≤ blockPc f pc f.blocks.val.length := by
        rw [blockPc_eq_add_zero_local]; omega
      exact ⟨Nat.le_trans hge h1, by simpa [funcsSpan] using h2⟩

private theorem array_foldl_append_size (arrs : List (Array Block)) (acc : Array Block) :
    (arrs.foldl (· ++ ·) acc).size = acc.size + (arrs.map Array.size).sum := by
  induction arrs generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (acc ++ a), Array.size_append]; omega

private theorem array_foldl_append_prefix (arrs : List (Array Block)) (acc : Array Block)
    {i : Nat} (hi : i < acc.size) :
    (arrs.foldl (· ++ ·) acc)[i]? = some (acc[i]'hi) := by
  induction arrs generalizing acc with
  | nil => simp [Array.getElem?_eq_getElem hi]
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hi' : i < (acc ++ a).size := by rw [Array.size_append]; omega
    rw [ih (acc ++ a) hi']
    congr 1
    exact Array.getElem_append_left hi

private theorem placeFunctions_moduleCode_props {fs : List ssa.SsaFunction} {link : Link}
    {pc0 : Nat} {arrs : List (Array Block)} (acc : Array Block)
    (hacc : acc.size = pc0)
    (hmap : (placeFunctions fs pc0).mapM (fun (f, b) => function f b (fun _ => none) link) = some arrs) :
    let code := arrs.foldl (· ++ ·) acc
    code.size = funcsSpan fs pc0 ∧
    (∀ f b, (f, b) ∈ placeFunctions fs pc0 →
      ∃ arr, function f b (fun _ => none) link = some arr ∧
        ∀ off (hoff : off < arr.size), code[b + off]? = some (arr[off]'hoff)) ∧
    (∀ pc, pc0 ≤ pc → pc < code.size →
      ∃ (f : ssa.SsaFunction) (b : Nat) (arr : Array Block) (hbLe : b ≤ pc) (hbLt : pc < b + arr.size),
        (f, b) ∈ placeFunctions fs pc0 ∧
        function f b (fun _ => none) link = some arr ∧
        code[pc]? = some (arr[pc - b]'(by omega))) := by
  induction fs generalizing pc0 arrs acc with
  | nil =>
    cases hmap
    refine ⟨by simpa [funcsSpan] using hacc, fun _ _ hm => by simp [placeFunctions] at hm,
      fun pc hge hlt => by simp [hacc] at hlt; omega⟩
  | cons f rest ih =>
    simp only [placeFunctions, List.mapM_cons] at hmap
    cases hf : function f pc0 (fun _ => none) link with
    | none => simp [hf] at hmap
    | some arr =>
      cases hrest : (placeFunctions rest (blockPc f pc0 f.blocks.val.length)).mapM
          (fun (f, b) => function f b (fun _ => none) link) with
      | none => simp [hf, hrest, Bind.bind, Option.bind] at hmap
      | some restArrs =>
        simp only [hf, hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hmap
        subst arrs
        have harrSize : arr.size = blockPc f 0 f.blocks.val.length := function_size_eq_blockPc0 hf
        have hacc' : (acc ++ arr).size = blockPc f pc0 f.blocks.val.length := by
          rw [Array.size_append, hacc, harrSize, ← blockPc_eq_add_zero_local]
        obtain ⟨hsz, hmem, hdec⟩ := ih (acc ++ arr) hacc' hrest
        refine ⟨by simpa only [List.foldl_cons, funcsSpan] using hsz, ?_, ?_⟩
        · intro g b hgb
          simp only [placeFunctions, List.mem_cons] at hgb
          rcases hgb with hEq | hlater
          · cases hEq
            refine ⟨arr, hf, fun off hoff => ?_⟩
            have hi : pc0 + off < (acc ++ arr).size := by rw [Array.size_append, hacc]; omega
            simp only [List.foldl_cons]
            rw [array_foldl_append_prefix restArrs (acc ++ arr) hi]
            congr 1
            have hge : acc.size ≤ pc0 + off := by omega
            rw [Array.getElem_append_right hge]
            congr 1; omega
          · obtain ⟨arrG, hfG, hplG⟩ := hmem g b hlater
            exact ⟨arrG, hfG, hplG⟩
        · intro pc hge hlt
          by_cases hltF : pc < pc0 + arr.size
          · refine ⟨f, pc0, arr, hge, hltF, List.mem_cons_self .., hf, ?_⟩
            have hi : pc < (acc ++ arr).size := by rw [Array.size_append, hacc]; omega
            simp only [List.foldl_cons]
            rw [array_foldl_append_prefix restArrs (acc ++ arr) hi]
            congr 1
            have hgeA : acc.size ≤ pc := by omega
            rw [Array.getElem_append_right hgeA]
            congr 1; omega
          · have hgeNext : blockPc f pc0 f.blocks.val.length ≤ pc := by
              rw [blockPc_eq_add_zero_local]; omega
            obtain ⟨g, b, arrG, hbLe, hbLt, hmemG, hfG, hcodeAt⟩ := hdec pc hgeNext hlt
            exact ⟨g, b, arrG, hbLe, hbLt, List.mem_cons_of_mem _ hmemG, hfG, hcodeAt⟩

private theorem list_filter_set_ne {xs : List ssa.SsaFunction} {i : Nat}
    {before after : ssa.SsaFunction} {m : Nat}
    (hat : xs[i]? = some before) (hmod : after.mod_atom = before.mod_atom)
    (hne : before.mod_atom.val ≠ m) :
    (xs.set i after).filter (fun f => f.mod_atom.val == m) =
      xs.filter (fun f => f.mod_atom.val == m) := by
  induction xs generalizing i with
  | nil => simp at hat
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hat
      subst before
      have h1 : (x.mod_atom.val == m) = false := beq_false_of_ne hne
      have h2 : (after.mod_atom.val == m) = false := by rw [hmod]; exact h1
      simp [List.set_cons_zero, h1, h2]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hat
      simp only [List.set_cons_succ, List.filter_cons]
      rw [ih hat]

private theorem list_filter_set_eq {xs : List ssa.SsaFunction} {i : Nat}
    {before after : ssa.SsaFunction}
    (hat : xs[i]? = some before) (hmod : after.mod_atom = before.mod_atom) :
    let m := before.mod_atom.val
    let pre := (xs.take i).filter (fun f => f.mod_atom.val == m)
    let post := (xs.drop (i + 1)).filter (fun f => f.mod_atom.val == m)
    xs.filter (fun f => f.mod_atom.val == m) = pre ++ before :: post ∧
    (xs.set i after).filter (fun f => f.mod_atom.val == m) = pre ++ after :: post := by
  induction xs generalizing i with
  | nil => simp at hat
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hat
      subst before
      have h2 : (after.mod_atom.val == x.mod_atom.val) = true := by rw [hmod]; exact beq_self_eq_true _
      simp [List.set_cons_zero, h2]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hat
      obtain ⟨h1, h2⟩ := ih hat
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.filter_cons]
      split <;> simp [h1, h2]

private theorem list_map_mod_atom_set {xs : List ssa.SsaFunction} {i : Nat}
    {before after : ssa.SsaFunction}
    (hat : xs[i]? = some before) (hmod : after.mod_atom = before.mod_atom) :
    (xs.set i after).map (·.mod_atom.val) = xs.map (·.mod_atom.val) := by
  induction xs generalizing i with
  | nil => simp at hat
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hat
      subst before; simp [List.set_cons_zero, hmod]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hat
      simp [List.set_cons_succ, ih hat]

private theorem findEntry_append (xs ys : List (ssa.SsaFunction × Nat)) (id : ssa.FuncId) :
    findEntry (xs ++ ys) id = (findEntry xs id).or (findEntry ys id) := by
  unfold findEntry
  induction xs with
  | nil => simp
  | cons p rest ih =>
    simp only [List.cons_append, List.findSome?_cons]
    cases h : (if p.1.id.val = id.val then some p.2 else none) with
    | none => exact ih
    | some v => rfl

private theorem findEntry_map_shift (xs : List (ssa.SsaFunction × Nat)) (d : Nat) (id : ssa.FuncId) :
    findEntry (xs.map (fun (f, b) => (f, b + d))) id = (findEntry xs id).map (· + d) := by
  unfold findEntry
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    cases pair with
    | mk f b =>
      simp only [List.map_cons, List.findSome?_cons]
      by_cases h : f.id.val = id.val
      · simp [h]
      · simp only [h, ↓reduceIte]; exact ih

private theorem findEntry_none_of_forall {xs : List (ssa.SsaFunction × Nat)} {id : ssa.FuncId}
    (hall : ∀ p ∈ xs, p.1.id.val ≠ id.val) : findEntry xs id = none := by
  unfold findEntry
  apply List.findSome?_eq_none_iff.mpr
  intro p hp
  simp [hall p hp]

private theorem findEntry_some_mem {xs : List (ssa.SsaFunction × Nat)} {id : ssa.FuncId} {pc : Nat}
    (h : findEntry xs id = some pc) :
    ∃ f, (f, pc) ∈ xs ∧ f.id.val = id.val := by
  unfold findEntry at h
  obtain ⟨⟨f, b⟩, hmem, hf⟩ := List.exists_of_findSome?_eq_some h
  by_cases heq : f.id.val = id.val
  · simp only [heq, ↓reduceIte, Option.some.injEq] at hf
    subst hf; exact ⟨f, hmem, heq⟩
  · simp [heq] at hf

private theorem placeFunctions_fst_mem {fs : List ssa.SsaFunction} {pc : Nat}
    {f : ssa.SsaFunction} {b : Nat} (h : (f, b) ∈ placeFunctions fs pc) : f ∈ fs := by
  induction fs generalizing pc with
  | nil => simp [placeFunctions] at h
  | cons x rest ih =>
    simp only [placeFunctions, List.mem_cons] at h
    rcases h with hEq | hrest
    · cases hEq; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hrest)

private theorem moduleCode_lookup {p : ssa.SsaProgram} {link : Link}
    {mods : List Nat} {runs : List (Nat × Array Block)}
    (hmap : mods.mapM (moduleCode p link) = some runs)
    (m : Nat) :
    (m ∈ mods → ∃ code, moduleCode p link m = some (m, code) ∧ runs.lookup m = some code) ∧
    (m ∉ mods → runs.lookup m = none) := by
  induction mods generalizing runs with
  | nil =>
    cases hmap
    exact ⟨fun hm => by simp at hm, fun _ => rfl⟩
  | cons a rest ih =>
    simp only [List.mapM_cons] at hmap
    cases ha : moduleCode p link a with
    | none => simp [ha] at hmap
    | some pair =>
      cases hrest : rest.mapM (moduleCode p link) with
      | none => simp [ha, hrest] at hmap
      | some restRuns =>
        simp only [ha, hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hmap
        subst runs
        have hpair1 : pair.1 = a := by
          unfold moduleCode at ha
          cases h1 : (moduleLayout p a).mapM (fun (f, b) => function f b (fun _ => none) link) with
          | none => simp [h1] at ha
          | some ms => simp [h1] at ha; cases ha; rfl
        cases pair with
        | mk k v =>
          dsimp only at hpair1; subst k
          constructor
          · intro hm
            by_cases hma : m = a
            · subst hma; exact ⟨v, ha, by simp [List.lookup]⟩
            · have hm' : m ∈ rest := by
                rcases List.mem_cons.mp hm with rfl | hr
                · exact absurd rfl hma
                · exact hr
              obtain ⟨code, hmc, hlk⟩ := (ih hrest).1 hm'
              exact ⟨code, hmc, by simp [List.lookup, beq_false_of_ne hma, hlk]⟩
          · intro hnot
            have hne : m ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
            have hnot' : m ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
            simp [List.lookup, beq_false_of_ne hne, (ih hrest).2 hnot']

private theorem captureCounts_set_eq {p q : ssa.SsaProgram} {fi : Usize}
    {before after : ssa.SsaFunction}
    (hpAt : p.functions.val[fi.val]? = some before)
    (hqEq : q = { p with functions := p.functions.set fi after })
    (hcapFn :
      (after.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
        | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) =
      (before.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
        | .MakeFun _ id free => some (id.val, free.val.length) | _ => none)) :
    captureCounts q = captureCounts p := by
  subst hqEq
  unfold captureCounts
  simp only [alloc.vec.Vec.set_val_eq]
  have hgen : ∀ (xs : List ssa.SsaFunction) (i : Nat),
      xs[i]? = some before →
      (xs.set i after).flatMap (fun f => f.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
        | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) =
      xs.flatMap (fun f => f.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
        | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) := by
    intro xs
    induction xs with
    | nil => intro i h; simp at h
    | cons x rest ih =>
      intro i h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst before; simp [List.set_cons_zero, hcapFn]
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        simp [List.set_cons_succ, ih j h]
  exact hgen p.functions.val fi.val hpAt

/-- Constructive single-function replacement layout theorem for `CoreToFullSsa.program`. -/
protected theorem program_replaceFunction_info {p q : ssa.SsaProgram} {fi : Usize}
    {before after : ssa.SsaFunction} {external : Exports} {source target : Program}
    (hpAt : p.functions.val[fi.val]? = some before)
    (hqEq : q = { p with functions := p.functions.set fi after })
    (hid : after.id = before.id)
    (hmod : after.mod_atom = before.mod_atom)
    (hconv : after.conv = before.conv)
    (hpt : after.param_types = before.param_types)
    (hcapFn :
      (after.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
        | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) =
      (before.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
        | .MakeFun _ id free => some (id.val, free.val.length) | _ => none))
    (hids : ∀ (i : Nat) (f : ssa.SsaFunction), p.functions.val[i]? = some f → f.id.val = i)
    (hsrc : program p external = some source)
    (htgt : program q external = some target) :
    Nonempty (ProgramReplaceInfo p q fi before after external source target) := by
  have hbeforeId : before.id.val = fi.val := hids fi.val before hpAt
  have hqAt : q.functions.val[fi.val]? = some after := by
    rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]
    have hlt := (List.getElem?_eq_some_iff.mp hpAt).1
    rw [List.getElem?_set_self hlt]
  have hqAtNe : ∀ j, j ≠ fi.val → q.functions.val[j]? = p.functions.val[j]? := by
    intro j hj; rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_ne (Ne.symm hj)
  have hqIds : ∀ (i : Nat) (f : ssa.SsaFunction), q.functions.val[i]? = some f → f.id.val = i := by
    intro i f hf
    by_cases hi : i = fi.val
    · subst hi; cases Option.some.inj (hf.symm.trans hqAt); rw [hid, hbeforeId]
    · rw [hqAtNe i hi] at hf; exact hids i f hf
  have hcapEq : captureCounts q = captureCounts p := captureCounts_set_eq hpAt hqEq hcapFn
  -- Unpack `program p external = some source` and `program q external = some target`
  let mods := (p.functions.val.map (·.mod_atom.val)).eraseDups
  have hmodsEq : (q.functions.val.map (·.mod_atom.val)).eraseDups = mods := by
    rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq, list_map_mod_atom_set hpAt hmod]; rfl
  unfold program at hsrc htgt
  dsimp only at hsrc htgt
  rw [hmodsEq] at htgt
  change (mods.mapM (moduleCode p (programLink p))).bind _ = some source at hsrc
  change (mods.mapM (moduleCode q (programLink q))).bind _ = some target at htgt
  cases hrunsS : mods.mapM (moduleCode p (programLink p)) with
  | none => rw [hrunsS] at hsrc; cases hsrc
  | some runsS =>
    cases hrunsT : mods.mapM (moduleCode q (programLink q)) with
    | none => rw [hrunsT] at htgt; cases htgt
    | some runsT =>
      rw [hrunsS] at hsrc; rw [hrunsT] at htgt
      simp only [Option.bind_some] at hsrc htgt
      cases Option.some.inj hsrc
      cases Option.some.inj htgt
      -- Split `moduleLayout` of `before.mod_atom.val` into `pre ++ before/after :: post`
      let m0 := before.mod_atom.val
      let pre := (p.functions.val.take fi.val).filter (fun f => f.mod_atom.val == m0)
      let post := (p.functions.val.drop (fi.val + 1)).filter (fun f => f.mod_atom.val == m0)
      obtain ⟨hfiltS, hfiltT⟩ := list_filter_set_eq hpAt hmod
      have hlayS0 : moduleLayout p m0 =
          placeFunctions pre 0 ++ (before, funcsSpan pre 0) ::
            placeFunctions post (blockPc before (funcsSpan pre 0) before.blocks.val.length) := by
        unfold moduleLayout
        rw [hfiltS, placeFunctions_append]; rfl
      have hlayT0 : moduleLayout q m0 =
          placeFunctions pre 0 ++ (after, funcsSpan pre 0) ::
            placeFunctions post (blockPc after (funcsSpan pre 0) after.blocks.val.length) := by
        unfold moduleLayout
        rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]
        rw [hfiltT, placeFunctions_append]; rfl
      have hlayNe : ∀ m, m ≠ m0 → moduleLayout q m = moduleLayout p m := by
        intro m hne
        unfold moduleLayout
        rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]
        rw [list_filter_set_ne hpAt hmod (Ne.symm hne)]
      -- Extract `moduleCode` for `m0` in `p` and `q`
      have hm0In : m0 ∈ mods := by
        have hmem : m0 ∈ p.functions.val.map (·.mod_atom.val) :=
          List.mem_map.mpr ⟨before, List.mem_of_getElem? hpAt, rfl⟩
        exact List.mem_eraseDups.mpr hmem
      obtain ⟨codeS0, hmcS0, hlkS0⟩ := (moduleCode_lookup hrunsS m0).1 hm0In
      obtain ⟨codeT0, hmcT0, hlkT0⟩ := (moduleCode_lookup hrunsT m0).1 hm0In
      have hmcArrs : ∀ (prog : ssa.SsaProgram) (m : Nat) (code : Array Block),
          moduleCode prog (programLink prog) m = some (m, code) →
          ∃ arrs, (moduleLayout prog m).mapM (fun (f, b) => function f b (fun _ => none) (programLink prog)) = some arrs ∧
            code = arrs.foldl (· ++ ·) #[] := by
        intro prog m code hmc
        unfold moduleCode at hmc
        cases hm : (moduleLayout prog m).mapM (fun (f, b) => function f b (fun _ => none) (programLink prog)) with
        | none => simp [hm] at hmc
        | some arrs =>
          simp only [hm, Bind.bind, Option.bind, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hmc
          exact ⟨arrs, rfl, hmc.2.symm⟩
      obtain ⟨arrsS0, hmapS0, hcodeS0Eq⟩ := hmcArrs p m0 codeS0 hmcS0
      obtain ⟨arrsT0, hmapT0, hcodeT0Eq⟩ := hmcArrs q m0 codeT0 hmcT0
      let base0 := funcsSpan pre 0
      have hmemBefore : (before, base0) ∈ moduleLayout p m0 := by
        rw [hlayS0]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hmemAfter : (after, base0) ∈ moduleLayout q m0 := by
        rw [hlayT0]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hpropsS0 := placeFunctions_moduleCode_props (acc := #[]) rfl hmapS0
      have hpropsT0 := placeFunctions_moduleCode_props (acc := #[]) rfl hmapT0
      obtain ⟨arrS, hfuncS, hplacedS0⟩ := hpropsS0.2.1 before base0 hmemBefore
      obtain ⟨arrT, hfuncT, hplacedT0⟩ := hpropsT0.2.1 after base0 hmemAfter
      have harrSSize : arrS.size = blockPc before 0 before.blocks.val.length := function_size_eq_blockPc0 hfuncS
      have harrTSize : arrT.size = blockPc after 0 after.blocks.val.length := function_size_eq_blockPc0 hfuncT
      have hpostStartS : blockPc before base0 before.blocks.val.length = base0 + arrS.size := by
        rw [blockPc_eq_add_zero_local, harrSSize]
      have hpostStartT : blockPc after base0 after.blocks.val.length = base0 + arrT.size := by
        rw [blockPc_eq_add_zero_local, harrTSize]
      -- Helper: `id` membership in `pre` vs `post` vs `fi`
      have hpreLt : ∀ f ∈ pre, f.id.val < fi.val := by
        intro f hf
        have hfTake := (List.mem_filter.mp hf).1
        obtain ⟨k, hk, hkf⟩ := List.mem_iff_getElem.mp hfTake
        have hkLt : k < fi.val := by
          have := List.length_take_le fi.val p.functions.val; omega
        have hkAt : p.functions.val[k]? = some f := by
          rw [List.getElem?_eq_getElem (Nat.lt_trans hkLt (List.getElem?_eq_some_iff.mp hpAt).1)]
          simpa [List.getElem_take] using congrArg some hkf
        rw [hids k f hkAt]; exact hkLt
      have hpostGt : ∀ f ∈ post, fi.val < f.id.val := by
        intro f hf
        have hfDrop := (List.mem_filter.mp hf).1
        obtain ⟨k, hk, hkf⟩ := List.mem_iff_getElem.mp hfDrop
        have hkAt : p.functions.val[fi.val + 1 + k]? = some f := by
          have hlt : fi.val + 1 + k < p.functions.val.length := by
            simp only [List.length_drop] at hk; omega
          rw [List.getElem?_eq_getElem hlt]
          simpa [List.getElem_drop] using congrArg some hkf
        rw [hids (fi.val + 1 + k) f hkAt]; omega
      -- Core `findEntry` correspondence on `before.mod_atom.val`
      have hfindM0 : ∀ id : ssa.FuncId,
          (id.val = fi.val → findEntry (moduleLayout p before.mod_atom.val) id = some base0 ∧
            findEntry (moduleLayout q before.mod_atom.val) id = some base0) ∧
          (id.val ≠ fi.val →
            (findEntry (moduleLayout p before.mod_atom.val) id = none → findEntry (moduleLayout q before.mod_atom.val) id = none) ∧
            (∀ pcS, findEntry (moduleLayout p before.mod_atom.val) id = some pcS →
              (pcS < base0 ∨ base0 + arrS.size ≤ pcS) ∧
              findEntry (moduleLayout q before.mod_atom.val) id = some
                (if pcS < base0 then pcS else base0 + arrT.size + (pcS - (base0 + arrS.size))))) := by
        intro id
        have hlayS' : moduleLayout p m0 =
            placeFunctions pre 0 ++ (before, base0) ::
              (placeFunctions post 0).map (fun (f, b) => (f, b + (base0 + arrS.size))) := by
          rw [hlayS0, hpostStartS, ← placeFunctions_shift post 0 (base0 + arrS.size), Nat.zero_add]
        have hlayT' : moduleLayout q m0 =
            placeFunctions pre 0 ++ (after, base0) ::
              (placeFunctions post 0).map (fun (f, b) => (f, b + (base0 + arrT.size))) := by
          rw [hlayT0, hpostStartT, ← placeFunctions_shift post 0 (base0 + arrT.size), Nat.zero_add]
        constructor
        · intro hidEq
          have hpreNone : findEntry (placeFunctions pre 0) id = none :=
            findEntry_none_of_forall fun pair hp => by
              have := hpreLt pair.1 (placeFunctions_fst_mem hp); omega
          rw [hlayS', hlayT', findEntry_append, findEntry_append, hpreNone]
          simp [findEntry, hid, hbeforeId, hidEq]
        · intro hidNe
          have hmidS : (if before.id.val = id.val then some base0 else none) = none := by
            simp [hbeforeId, Ne.symm hidNe]
          have hmidT : (if after.id.val = id.val then some base0 else none) = none := by
            simp [hid, hbeforeId, Ne.symm hidNe]
          rw [hlayS', hlayT', findEntry_append, findEntry_append]
          have hconsS : findEntry ((before, base0) :: (placeFunctions post 0).map (fun (f, b) => (f, b + (base0 + arrS.size)))) id =
              (findEntry (placeFunctions post 0) id).map (· + (base0 + arrS.size)) := by
            simp only [findEntry, List.findSome?_cons, hmidS]
            exact findEntry_map_shift (placeFunctions post 0) (base0 + arrS.size) id
          have hconsT : findEntry ((after, base0) :: (placeFunctions post 0).map (fun (f, b) => (f, b + (base0 + arrT.size)))) id =
              (findEntry (placeFunctions post 0) id).map (· + (base0 + arrT.size)) := by
            simp only [findEntry, List.findSome?_cons, hmidT]
            exact findEntry_map_shift (placeFunctions post 0) (base0 + arrT.size) id
          rw [hconsS, hconsT]
          cases hfePre : findEntry (placeFunctions pre 0) id with
          | some pcPre =>
            obtain ⟨fPre, hfPreMem, _⟩ := findEntry_some_mem hfePre
            obtain ⟨_, hpreBound⟩ := placeFunctions_mem_bounds hfPreMem
            -- Every function in `pre` has `blockPc fPre 0 fPre.blocks.val.length ≥ 1` (since `function` succeeded!)
            have hmemM0 : (fPre, pcPre) ∈ moduleLayout p m0 := by
              rw [hlayS0]; exact List.mem_append_left _ hfPreMem
            obtain ⟨arrPre, hfuncPre, _⟩ := hpropsS0.2.1 fPre pcPre hmemM0
            have hposPre : 0 < blockPc fPre 0 fPre.blocks.val.length := by
              unfold function at hfuncPre
              cases hent : fPre.blocks.val.head? with
              | none => rw [hent] at hfuncPre; cases hfuncPre
              | some eb =>
                have hlenPos : 0 < fPre.blocks.val.length := by
                  cases hb : fPre.blocks.val <;> simp [hb] at hent ⊢
                have hgt : 0 < blockPc fPre 0 1 := by
                  cases hb : fPre.blocks.val with
                  | nil => simp [hb] at hlenPos
                  | cons b0 bs => simp [blockPc, hb]
                have hle : blockPc fPre 0 1 ≤ blockPc fPre 0 fPre.blocks.val.length := by
                  have := blockPc_mono_local fPre 0 1 fPre.blocks.val.length hlenPos (Nat.le_refl _)
                  exact this
                omega
            have hltBase : pcPre < base0 := by omega
            refine ⟨fun h => by simp [Option.or] at h, fun pcS h => ?_⟩
            simp only [Option.or, Option.some.injEq] at h
            subst pcS
            exact ⟨Or.inl hltBase, by simp [Option.or, hltBase]⟩
          | none =>
            simp only [Option.or]
            cases hfePost : findEntry (placeFunctions post 0) id with
            | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
            | some pcPost =>
              refine ⟨fun h => (by cases h), fun pcS h => ?_⟩
              simp only [Option.map_some, Option.some.injEq] at h
              subst pcS
              have hnotLt : ¬ (pcPost + (base0 + arrS.size) < base0) := by omega
              refine ⟨Or.inr (by omega), ?_⟩
              simp only [Option.map_some, hnotLt, ↓reduceIte]
              congr 1; omega
      -- Now assemble `ProgramReplaceInfo`!
      refine ⟨{
        baseBefore := base0
        arrS := arrS
        arrT := arrT
        funcS := hfuncS
        funcT := hfuncT
        placedS := fun off hoff => by
          dsimp only; rw [hlkS0, Option.getD_some, hcodeS0Eq]; exact hplacedS0 off hoff
        placedT := fun off hoff => by
          dsimp only; rw [hlkT0, Option.getD_some, hcodeT0Eq]; exact hplacedT0 off hoff
        calleeRel := fun id fS pcS hcS => by
          unfold programLink callee at hcS ⊢
          simp only [Bind.bind, Option.bind] at hcS ⊢
          cases hpf : p.functions.val[id.val]? with
          | none => simp [hpf] at hcS
          | some fn =>
            simp only [hpf] at hcS
            split at hcS
            · cases hcS
            · rename_i hfnId
              cases hfe : findEntry (moduleLayout p fn.mod_atom.val) id with
              | none => simp [hfe] at hcS
              | some pc0 =>
                simp only [hfe, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hcS
                obtain ⟨rfl, rfl⟩ := hcS
                by_cases hfi : id.val = fi.val
                · left
                  have hfnEq : fn = before := Option.some.inj ((hfi ▸ hpf).symm.trans hpAt)
                  subst fn
                  have ⟨hfS, hfT⟩ := (hfindM0 id).1 hfi
                  have hpcEq : pc0 = base0 := Option.some.inj (hfe.symm.trans hfS)
                  subst pc0
                  refine ⟨hfi, rfl, rfl, ?_⟩
                  have hqAt' : q.functions.val[id.val]? = some after := hfi.symm ▸ hqAt
                  rw [hqAt']; simp only [hid, hfnId, ↓reduceIte, hmod, hfT, Option.pure_def]
                · right
                  rw [hqAtNe id.val hfi, hpf]; simp only [hfnId, ↓reduceIte]
                  by_cases hm : fn.mod_atom.val = before.mod_atom.val
                  · rw [hm] at hfe ⊢
                    obtain ⟨hdisj, hfeT⟩ := ((hfindM0 id).2 hfi).2 pc0 hfe
                    exact ⟨hfi, fun _ => hdisj, by rw [hfeT]; simp⟩
                  · rw [hlayNe fn.mod_atom.val hm, hfe]
                    exact ⟨hfi, fun hc => absurd hc hm, by simp [hm]⟩
        calleeNone := fun id hcS => by
          unfold programLink callee at hcS ⊢
          simp only [Bind.bind, Option.bind] at hcS ⊢
          by_cases hfi : id.val = fi.val
          · exfalso
            have hpf := hfi.symm ▸ hpAt
            rw [hpf] at hcS
            have hidEq : ¬ (before.id.val ≠ id.val) := by omega
            simp only [hidEq, ↓reduceIte] at hcS
            rw [(hfindM0 id).1 hfi |>.1] at hcS
            cases hcS
          · rw [hqAtNe id.val hfi]
            cases hpf : p.functions.val[id.val]? with
            | none => rfl
            | some fn =>
              simp only [hpf] at hcS ⊢
              split at hcS
              · rename_i hne; simp [hne]
              · rename_i hne; simp only [hne, ↓reduceIte]
                cases hfe : findEntry (moduleLayout p fn.mod_atom.val) id with
                | some _ => simp [hfe] at hcS
                | none =>
                  by_cases hm : fn.mod_atom.val = m0
                  · rw [hm] at hfe ⊢; rw [((hfindM0 id).2 hfi).1 hfe]
                  · rw [hlayNe fn.mod_atom.val hm, hfe]
        exportIdEq := fun m n a => by
          simp only [programLink, exportId, hqEq]
        literalEq := fun id => by
          simp only [programLink, literalTable, hqEq]
        exportsEqExternal := fun m n a hnone => by
          have hnoneT : (programLink q).exportId m n a = none := by
            simpa [programLink, exportId, hqEq] using hnone
          simp only [hnone, hnoneT, and_self]
        exportsInternal := fun m n a id hsome => by
          have hsomeT : (programLink q).exportId m n a = some id := by
            simpa [programLink, exportId, hqEq] using hsome
          simp only [hsome, hsomeT]
          by_cases hm : m = before.mod_atom.val
          · subst hm
            by_cases hfi : id.val = fi.val
            · obtain ⟨hfS, hfT⟩ := (hfindM0 id).1 hfi
              simp only [hfS, hfT, Option.map_some, Option.getD_some]
              refine ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, by simp, fun sp hsp => ?_, fun tp htp => ?_⟩
              · cases hsp; exact ⟨base0, rfl, Or.inl ⟨trivial, rfl, rfl, hfi⟩⟩
              · cases htp; exact ⟨base0, rfl⟩
            · obtain ⟨hnoneF, hsomeF⟩ := (hfindM0 id).2 hfi
              cases hfeS : findEntry (moduleLayout p before.mod_atom.val) id with
              | none =>
                rw [hnoneF hfeS]
                simp only [Option.map_none, Option.getD_none]
                exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, trivial, (fun _ h => (by cases h)), (fun _ h => (by cases h))⟩
              | some sp =>
                obtain ⟨hdisj, hfeT⟩ := hsomeF sp hfeS
                rw [hfeT]
                simp only [Option.map_some, Option.getD_some]
                refine ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, by simp, fun sp' hsp => ?_, fun tp htp => ?_⟩
                · cases hsp
                  exact ⟨_, rfl, Or.inr ⟨fun _ => hdisj, by simp only [↓reduceIte]⟩⟩
                · exact ⟨sp, rfl⟩
          · rw [hlayNe m hm]
            cases hfe : findEntry (moduleLayout p m) id with
            | none =>
              simp only [Option.map_none, Option.getD_none]
              exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, trivial, (fun _ h => (by cases h)), (fun _ h => (by cases h))⟩
            | some sp =>
              simp only [Option.map_some, Option.getD_some]
              refine ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, by simp, fun sp' hsp => ?_, fun tp htp => ?_⟩
              · cases hsp; exact ⟨sp, rfl, Or.inr ⟨fun hc => absurd hc hm, by simp only [hm, ↓reduceIte]⟩⟩
              · exact ⟨sp, rfl⟩
        funsTables := ⟨rfl, rfl⟩
        funsRelS := fun m idx se hse => by
          dsimp only [programLink, closureEntries] at hse ⊢
          rw [hcapEq]
          simp only [Bind.bind, Option.bind] at hse ⊢
          by_cases hfi : idx = fi.val
          · subst hfi
            rw [hpAt] at hse; rw [hqAt]
            simp only [hid, hmod, hpt, hconv] at hse ⊢
            split at hse
            · cases hse
            · rename_i hne; simp only [hne, ↓reduceIte]
              cases hlk : (captureCounts p).lookup fi.val with
              | none => simp [hlk] at hse
              | some n =>
                simp only [hlk] at hse ⊢
                split at hse
                · cases hse
                · rename_i hle; simp only [hle, ↓reduceIte]
                  cases hc : before.conv with
                  | UnboxedWorker => simp [hc] at hse
                  | Boxed =>
                    simp only [hc] at hse ⊢
                    have hmEq : m = before.mod_atom.val := by
                      have : ¬ (before.id.val ≠ fi.val ∨ before.mod_atom.val ≠ m) := hne
                      omega
                    subst hmEq
                    obtain ⟨hfS, hfT⟩ := (hfindM0 before.id).1 hbeforeId
                    rw [hfS] at hse; rw [hfT]
                    simp only [Option.pure_def, Option.some.injEq] at hse
                    subst se
                    exact ⟨_, rfl, rfl, Or.inl ⟨by simp, rfl, rfl, by simp, by dsimp only; omega⟩⟩
          · rw [hqAtNe idx hfi]
            cases hpf : p.functions.val[idx]? with
            | none => simp [hpf] at hse
            | some fn =>
              simp only [hpf] at hse ⊢
              split at hse
              · cases hse
              · rename_i hne; simp only [hne, ↓reduceIte]
                cases hlk : (captureCounts p).lookup idx with
                | none => simp [hlk] at hse
                | some n =>
                  simp only [hlk] at hse ⊢
                  split at hse
                  · cases hse
                  · rename_i hle; simp only [hle, ↓reduceIte]
                    cases hc : fn.conv with
                    | UnboxedWorker => simp [hc] at hse
                    | Boxed =>
                      simp only [hc] at hse ⊢
                      cases hfeS : findEntry (moduleLayout p m) fn.id with
                      | none => simp [hfeS] at hse
                      | some pcS =>
                        simp only [hfeS, Option.pure_def, Option.some.injEq] at hse
                        subst se
                        by_cases hm : m = before.mod_atom.val
                        · subst hm
                          have hfnIdNe : fn.id.val ≠ fi.val := by rw [hids idx fn hpf]; exact hfi
                          obtain ⟨hdisj, hfeT⟩ := ((hfindM0 fn.id).2 hfnIdNe).2 pcS hfeS
                          rw [hfeT]
                          exact ⟨_, rfl, rfl, Or.inr ⟨fun _ => hdisj, by simp only [↓reduceIte]⟩⟩
                        · rw [hlayNe m hm, hfeS]
                          exact ⟨_, rfl, rfl, Or.inr ⟨fun hc => absurd hc hm, by simp only [hm, ↓reduceIte]⟩⟩
        funsRelT := fun m idx te hte => by
          dsimp only [programLink, closureEntries] at hte ⊢
          rw [hcapEq] at hte
          simp only [Bind.bind, Option.bind] at hte ⊢
          by_cases hfi : idx = fi.val
          · subst hfi
            rw [hqAt] at hte; rw [hpAt]
            simp only [hid, hmod, hpt, hconv] at hte ⊢
            split at hte
            · cases hte
            · rename_i hne; simp only [hne, ↓reduceIte]
              cases hlk : (captureCounts p).lookup fi.val with
              | none => simp [hlk] at hte
              | some n =>
                simp only [hlk] at hte ⊢
                split at hte
                · cases hte
                · rename_i hle; simp only [hle, ↓reduceIte]
                  cases hc : before.conv with
                  | UnboxedWorker => simp [hc] at hte
                  | Boxed =>
                    simp only [hc] at hte ⊢
                    have hmEq : m = before.mod_atom.val := by
                      have : ¬ (before.id.val ≠ fi.val ∨ before.mod_atom.val ≠ m) := hne
                      omega
                    subst hmEq
                    obtain ⟨hfS, hfT⟩ := (hfindM0 before.id).1 hbeforeId
                    rw [hfT] at hte; rw [hfS]
                    simp only [Option.pure_def, Option.some.injEq] at hte
                    subst te
                    exact ⟨_, rfl, rfl, Or.inl ⟨by simp, rfl, rfl, by simp, by dsimp only; omega⟩⟩
          · rw [hqAtNe idx hfi] at hte
            cases hpf : p.functions.val[idx]? with
            | none => simp [hpf] at hte
            | some fn =>
              simp only [hpf] at hte ⊢
              split at hte
              · cases hte
              · rename_i hne; simp only [hne, ↓reduceIte]
                cases hlk : (captureCounts p).lookup idx with
                | none => simp [hlk] at hte
                | some n =>
                  simp only [hlk] at hte ⊢
                  split at hte
                  · cases hte
                  · rename_i hle; simp only [hle, ↓reduceIte]
                    cases hc : fn.conv with
                    | UnboxedWorker => simp [hc] at hte
                    | Boxed =>
                      simp only [hc] at hte ⊢
                      by_cases hm : m = before.mod_atom.val
                      · subst hm
                        have hfnIdNe : fn.id.val ≠ fi.val := by rw [hids idx fn hpf]; exact hfi
                        cases hfeS : findEntry (moduleLayout p before.mod_atom.val) fn.id with
                        | none =>
                          rw [((hfindM0 fn.id).2 hfnIdNe).1 hfeS] at hte; cases hte
                        | some pcS =>
                          obtain ⟨hdisj, hfeT⟩ := ((hfindM0 fn.id).2 hfnIdNe).2 pcS hfeS
                          rw [hfeT] at hte
                          simp only [Option.pure_def, Option.some.injEq] at hte
                          subst te
                          exact ⟨_, rfl, rfl, Or.inr ⟨fun _ => hdisj, by simp only [↓reduceIte]⟩⟩
                      · rw [hlayNe m hm] at hte
                        cases hfeS : findEntry (moduleLayout p m) fn.id with
                        | none => simp [hfeS] at hte
                        | some pcS =>
                          simp only [hfeS, Option.pure_def, Option.some.injEq] at hte
                          subst te
                          exact ⟨_, rfl, rfl, Or.inr ⟨fun hc => absurd hc hm, by simp only [hm, ↓reduceIte]⟩⟩
        extBlockAt := fun m pcS pcT hout hpcT => by
          dsimp only
          by_cases hmIn : m ∈ mods
          · obtain ⟨codeS, hmcS, hlkS⟩ := (moduleCode_lookup hrunsS m).1 hmIn
            obtain ⟨codeT, hmcT, hlkT⟩ := (moduleCode_lookup hrunsT m).1 hmIn
            rw [hlkS, hlkT, Option.getD_some, Option.getD_some]
            by_cases hltT : pcT < codeT.size
            · right
              obtain ⟨arrsS, hmapS, hcodeSEq⟩ := hmcArrs p m codeS hmcS
              obtain ⟨arrsT, hmapT, hcodeTEq⟩ := hmcArrs q m codeT hmcT
              subst codeS; subst codeT
              have hpropsS := placeFunctions_moduleCode_props (acc := #[]) rfl hmapS
              have hpropsT := placeFunctions_moduleCode_props (acc := #[]) rfl hmapT
              obtain ⟨g, baseT, arrGT, hbTLe, hbTLt, hmemT, hfuncGT, hcodeTAt⟩ :=
                hpropsT.2.2 pcT (Nat.zero_le _) hltT
              have harrGTSize : arrGT.size = blockPc g 0 g.blocks.val.length := function_size_eq_blockPc0 hfuncGT
              by_cases hm0 : m = before.mod_atom.val
              · subst hm0
                change (g, baseT) ∈ moduleLayout q m0 at hmemT
                rw [hlayT0] at hmemT
                rcases List.mem_append.mp hmemT with hpreMem | hconsMem
                · -- `g` is in `pre`!
                  obtain ⟨_, hpreBnd⟩ := placeFunctions_mem_bounds hpreMem
                  have hltBase : baseT + arrGT.size ≤ base0 := by omega
                  have hpcSLt : pcS < base0 := by
                    simp only [↓reduceIte] at hpcT
                    split at hpcT <;> omega
                  have hpcEq : pcT = pcS := by simp [hpcSLt] at hpcT; exact hpcT
                  have hmemS : (g, baseT) ∈ moduleLayout p m0 := by
                    rw [hlayS0]; exact List.mem_append_left _ hpreMem
                  obtain ⟨arrGS, hfuncGS, hplGS⟩ := hpropsS.2.1 g baseT hmemS
                  have harrGSSize : arrGS.size = arrGT.size := by
                    rw [function_size_eq_blockPc0 hfuncGS, harrGTSize]
                  have hgMod : g.mod_atom.val = m0 :=
                    beq_iff_eq.mp (List.mem_filter.mp (placeFunctions_fst_mem hpreMem)).2
                  refine ⟨g, baseT, baseT, pcT - baseT, arrGS, arrGT, by omega, harrGSSize, hgMod,
                    by omega, by omega, fun _ _ => by omega,
                    fun _ hnot => absurd (by omega) hnot, by simp [show baseT < base0 by omega],
                    hfuncGS, hfuncGT, ?_, hcodeTAt⟩
                  have h1 := hplGS (pcT - baseT) (by omega)
                  simpa [show baseT + (pcT - baseT) = pcS by omega] using h1
                · rcases List.mem_cons.mp hconsMem with hEq | hpostMem
                  · cases hEq
                    -- Impossible: `pcT` is in `[base0, base0 + arrT.size)`, contradicting `hout` + `hpcT`!
                    exfalso
                    simp only [↓reduceIte] at hpcT
                    rcases hout rfl with hlt | hge
                    · simp only [hlt, ↓reduceIte] at hpcT; omega
                    · have hnlt : ¬ pcS < base0 := by omega
                      simp only [hnlt, ↓reduceIte] at hpcT; omega
                  · -- `g` is in `post`!
                    change (g, baseT) ∈ placeFunctions post (blockPc after base0 after.blocks.val.length) at hpostMem
                    rw [hpostStartT, ← Nat.zero_add (base0 + arrT.size), placeFunctions_shift post 0 (base0 + arrT.size)] at hpostMem
                    obtain ⟨⟨g0, b0⟩, hb0Mem, hpairEq⟩ := List.mem_map.mp hpostMem
                    cases hpairEq
                    have hmemS : (g, b0 + (base0 + arrS.size)) ∈ moduleLayout p m0 := by
                      rw [hlayS0]
                      change _ ∈ placeFunctions pre 0 ++ (before, base0) :: placeFunctions post (blockPc before base0 before.blocks.val.length)
                      rw [hpostStartS, ← Nat.zero_add (base0 + arrS.size), placeFunctions_shift post 0 (base0 + arrS.size)]
                      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(g, b0), hb0Mem, by simp⟩))
                    obtain ⟨arrGS, hfuncGS, hplGS⟩ := hpropsS.2.1 g (b0 + (base0 + arrS.size)) hmemS
                    have harrGSSize : arrGS.size = arrGT.size := by
                      rw [function_size_eq_blockPc0 hfuncGS, harrGTSize]
                    have hgMod : g.mod_atom.val = m0 :=
                      beq_iff_eq.mp (List.mem_filter.mp (placeFunctions_fst_mem hb0Mem)).2
                    have hnotLt : ¬ pcS < base0 := by
                      intro hlt; simp only [hlt, ↓reduceIte] at hpcT; omega
                    simp only [hnotLt, ↓reduceIte] at hpcT
                    have hbaseSNlt : ¬ (b0 + (base0 + arrS.size) < base0) := by omega
                    refine ⟨g, b0 + (base0 + arrS.size), b0 + (base0 + arrT.size),
                      pcT - (b0 + (base0 + arrT.size)), arrGS, arrGT, by omega, harrGSSize, hgMod,
                      by omega, by omega, fun _ hlt => absurd hlt hbaseSNlt,
                      fun _ _ => by omega, by simp [hbaseSNlt]; omega,
                      hfuncGS, hfuncGT, ?_, hcodeTAt⟩
                    have h1 := hplGS (pcT - (b0 + (base0 + arrT.size))) (by omega)
                    simpa [show b0 + (base0 + arrS.size) + (pcT - (b0 + (base0 + arrT.size))) = pcS by omega] using h1
              · -- `m ≠ before.mod_atom.val`: identical `moduleLayout`!
                have hpcEq : pcT = pcS := by simp only [hm0, ↓reduceIte] at hpcT; exact hpcT
                have hmemS : (g, baseT) ∈ moduleLayout p m := by rw [← hlayNe m hm0]; exact hmemT
                obtain ⟨arrGS, hfuncGS, hplGS⟩ := hpropsS.2.1 g baseT hmemS
                have harrGSSize : arrGS.size = arrGT.size := by
                  rw [function_size_eq_blockPc0 hfuncGS, harrGTSize]
                have hgMod : g.mod_atom.val = m :=
                  beq_iff_eq.mp (List.mem_filter.mp (placeFunctions_fst_mem hmemS)).2
                refine ⟨g, baseT, baseT, pcT - baseT, arrGS, arrGT, by omega, harrGSSize, hgMod,
                  by omega, by omega, fun hc => absurd hc hm0,
                  fun hc => absurd hc hm0, by simp only [hm0, ↓reduceIte],
                  hfuncGS, hfuncGT, ?_, hcodeTAt⟩
                have h1 := hplGS (pcT - baseT) (by omega)
                simpa [show baseT + (pcT - baseT) = pcS by omega] using h1
            · left
              refine ⟨?_, Array.getElem?_eq_none (Nat.not_lt.mp hltT)⟩
              apply Array.getElem?_eq_none
              obtain ⟨arrsS, hmapS, hcodeSEq⟩ := hmcArrs p m codeS hmcS
              obtain ⟨arrsT, hmapT, hcodeTEq⟩ := hmcArrs q m codeT hmcT
              subst codeS; subst codeT
              have hszS := (placeFunctions_moduleCode_props (acc := #[]) rfl hmapS).1
              have hszT := (placeFunctions_moduleCode_props (acc := #[]) rfl hmapT).1
              simp only [Array.size_empty] at hszS hszT
              by_cases hm0 : m = before.mod_atom.val
              · subst hm0
                change (arrsS.foldl (· ++ ·) #[]).size = funcsSpan (p.functions.val.filter (fun f => f.mod_atom.val == m0)) 0 at hszS
                rw [hfiltS] at hszS
                have hfiltTq : q.functions.val.filter (fun f => f.mod_atom.val == m0) = pre ++ after :: post := by
                  rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]; exact hfiltT
                change (arrsT.foldl (· ++ ·) #[]).size = funcsSpan (q.functions.val.filter (fun f => f.mod_atom.val == m0)) 0 at hszT
                rw [hfiltTq] at hszT
                have hspS : funcsSpan (pre ++ before :: post) 0 = funcsSpan post 0 + (base0 + arrS.size) := by
                  simp only [funcsSpan, List.foldl_append, List.foldl_cons]
                  change funcsSpan post (blockPc before base0 before.blocks.val.length) = _
                  rw [hpostStartS]
                  simpa [funcsSpan] using funcsSpan_add post 0 (base0 + arrS.size)
                have hspT : funcsSpan (pre ++ after :: post) 0 = funcsSpan post 0 + (base0 + arrT.size) := by
                  simp only [funcsSpan, List.foldl_append, List.foldl_cons]
                  change funcsSpan post (blockPc after base0 after.blocks.val.length) = _
                  rw [hpostStartT]
                  simpa [funcsSpan] using funcsSpan_add post 0 (base0 + arrT.size)
                rw [hspS] at hszS; rw [hspT] at hszT
                simp only [↓reduceIte] at hpcT
                rcases hout rfl with hlt | hge
                · simp only [hlt, ↓reduceIte] at hpcT; omega
                · have hnlt : ¬ pcS < base0 := by omega
                  simp only [hnlt, ↓reduceIte] at hpcT; omega
              · have hfiltEq : q.functions.val.filter (fun f => f.mod_atom.val == m) =
                    p.functions.val.filter (fun f => f.mod_atom.val == m) := by
                  rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]
                  exact list_filter_set_ne hpAt hmod (Ne.symm hm0)
                rw [hfiltEq] at hszT
                simp only [hm0, ↓reduceIte] at hpcT
                omega
          · left
            rw [(moduleCode_lookup hrunsS m).2 hmIn, (moduleCode_lookup hrunsT m).2 hmIn, Option.getD_none]
            simp
      }⟩
where
  blockPc_mono_local (f : ssa.SsaFunction) (base i j : Nat) (hij : i ≤ j) (hj : j ≤ f.blocks.val.length) :
      blockPc f base i ≤ blockPc f base j := by
    unfold blockPc
    have hsplit : f.blocks.val.take j = f.blocks.val.take i ++ (f.blocks.val.drop i).take (j - i) := by
      have := List.take_add (i := i) (j := j - i) (l := f.blocks.val)
      simpa [Nat.add_sub_of_le hij] using this
    rw [hsplit, List.foldl_append]
    generalize hacc : (f.blocks.val.take i).foldl (fun pc b => pc + b.instrs.val.length + 1) base = acc
    generalize hzs : (f.blocks.val.drop i).take (j - i) = zs
    clear hsplit hacc hzs hij hj
    induction zs generalizing acc with
    | nil => exact Nat.le_refl _
    | cons z rest ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (by omega) (ih _)

/-- Any function belonging to a program compiled by `CoreToFullSsa.program` has a successful
`CoreToFullSsa.function` translation at its module-local base PC. -/
theorem program_function_some {p : ssa.SsaProgram} {external : Exports} {source : Program}
    {f : ssa.SsaFunction}
    (hprog : program p external = some source)
    (hf : f ∈ p.functions.val) :
    ∃ base arr, function f base (fun _ => none) (programLink p) = some arr := by
  let mods := (p.functions.val.map (·.mod_atom.val)).eraseDups
  change (mods.mapM (moduleCode p (programLink p))).bind _ = some source at hprog
  cases hruns : mods.mapM (moduleCode p (programLink p)) with
  | none => rw [hruns] at hprog; cases hprog
  | some runs =>
    have hmIn : f.mod_atom.val ∈ mods :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩)
    obtain ⟨code, hmc, _⟩ := (moduleCode_lookup hruns f.mod_atom.val).1 hmIn
    unfold moduleCode at hmc
    dsimp only at hmc
    cases hmap : (moduleLayout p f.mod_atom.val).mapM
        (fun (g, b) => function g b (fun _ => none) (programLink p)) with
    | none => rw [hmap] at hmc; cases hmc
    | some arrs =>
      have hmemFilt : f ∈ p.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) :=
        List.mem_filter.mpr ⟨hf, beq_self_eq_true _⟩
      have hmemLay : ∃ base, (f, base) ∈ moduleLayout p f.mod_atom.val := by
        unfold moduleLayout
        generalize hfs : p.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) = fs at hmemFilt ⊢
        generalize hpc0 : (0 : Nat) = pc0
        clear hfs hpc0 hmap hmc hruns hprog
        induction fs generalizing pc0 with
        | nil => cases hmemFilt
        | cons g rest ih =>
          rcases List.mem_cons.mp hmemFilt with rfl | hrest
          · exact ⟨pc0, List.mem_cons_self ..⟩
          · obtain ⟨b, hb⟩ := ih hrest _
            exact ⟨b, List.mem_cons_of_mem _ hb⟩
      obtain ⟨base, hbase⟩ := hmemLay
      obtain ⟨arr, hfunc, _⟩ := (placeFunctions_moduleCode_props (acc := #[]) rfl hmap).2.1 f base hbase
      exact ⟨base, arr, hfunc⟩

private theorem directCall_callLocal_callee {caller : Nat} {entry : List ssa.ValId} {link : Link}
    {id : ssa.FuncId} {rawArgs : List ssa.ValId} {mode mode' : CallMode}
    {pc : Nat} {args : List Operand}
    (h : directCall caller entry link id rawArgs mode = some (.callDirect pc args mode') ∨
         ∃ params, directCall caller entry link id rawArgs mode = some (.callWorker pc params args mode')) :
    ∃ callee, link.callee id = some (callee, pc) ∧
      callee.mod_atom.val = caller ∧ args.length = callee.param_types.val.length ∧ mode' = mode := by
  have hgo : ∀ ct, directCall caller entry link id rawArgs mode = some ct →
      (ct = .callDirect pc args mode' ∨ ∃ params, ct = .callWorker pc params args mode') →
      ∃ callee, link.callee id = some (callee, pc) ∧
        callee.mod_atom.val = caller ∧ args.length = callee.param_types.val.length ∧ mode' = mode := by
    intro ct hdc hct
    unfold directCall at hdc
    cases hlc : link.callee id with
    | none => simp [hlc] at hdc
    | some p =>
      rcases p with ⟨callee, pc0⟩
      simp only [hlc, Bind.bind, Option.bind] at hdc
      split at hdc
      · cases hdc
      · rename_i hlen
        have hlenEq : callee.param_types.val.length = rawArgs.length := Classical.not_not.mp hlen
        generalize hrm : (match mode with | .keep _ => callee.ret_types.val.length == 1 | .keepMany dsts => callee.ret_types.val.length == dsts.length | .tail => true) = rm at hdc
        clear hrm
        cases rm with
        | false => simp at hdc
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdc
          cases hconv : callee.conv with
          | Boxed =>
            simp only [hconv] at hdc
            split at hdc
            · rename_i hmod
              simp only [Option.some.injEq] at hdc
              subst ct
              rcases hct with hEq | ⟨_, hEq⟩
              · cases hEq; exact ⟨callee, rfl, hmod, by simp [hlenEq], rfl⟩
              · cases hEq
            · split at hdc
              · simp only [Option.some.injEq] at hdc; subst ct
                rcases hct with hEq | ⟨_, hEq⟩ <;> cases hEq
              · cases hdc
          | UnboxedWorker =>
            simp only [hconv] at hdc
            split at hdc
            · cases hdc
            · rename_i hmod
              have hmodEq : callee.mod_atom.val = caller := Classical.not_not.mp hmod
              cases hreps : callee.param_types.val.mapM callRep with
              | none => simp [hreps] at hdc
              | some reps =>
                simp only [hreps, Option.pure_def, Option.some.injEq] at hdc
                subst ct
                rcases hct with hEq | ⟨_, hEq⟩
                · cases hEq
                · cases hEq; exact ⟨callee, rfl, hmodEq, by simp [hlenEq], rfl⟩
  rcases h with h1 | ⟨params, h2⟩
  · exact hgo _ h1 (Or.inl rfl)
  · exact hgo _ h2 (Or.inr ⟨params, rfl⟩)

/-- Any `callDirect` or `callWorker` emitted by `CoreToFullSsa.instr` resolves via `link.callee`
with matching module and parameter arity. -/
theorem instr_callLocal_callee {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {link : Link} {pc : Nat} {args : List Operand} {mode : CallMode}
    (h : instr f base entry ins link = some (.control (.callDirect pc args mode)) ∨
         ∃ params, instr f base entry ins link = some (.control (.callWorker pc params args mode))) :
    ∃ id callee, link.callee id = some (callee, pc) ∧
      callee.mod_atom.val = f.mod_atom.val ∧ args.length = callee.param_types.val.length := by
  have hgo : ∀ ct, instr f base entry ins link = some (.control ct) →
      (ct = .callDirect pc args mode ∨ ∃ params, ct = .callWorker pc params args mode) →
      ∃ id callee, link.callee id = some (callee, pc) ∧
        callee.mod_atom.val = f.mod_atom.val ∧ args.length = callee.param_types.val.length := by
    intro ct hins hct
    cases ins with
    | CallDirect dsts id rawArgs exc =>
      cases exc with
      | some _ => simp [instr] at hins
      | none =>
        simp only [instr, Option.map_eq_some_iff] at hins
        obtain ⟨t0, hdc, hEq⟩ := hins
        cases hEq
        obtain ⟨callee, hlc, hmod, hlen, _⟩ :=
          directCall_callLocal_callee (by rcases hct with rfl | ⟨params, rfl⟩; exact Or.inl hdc; exact Or.inr ⟨params, hdc⟩)
        exact ⟨id, callee, hlc, hmod, hlen⟩
    | Prim dsts op args fail =>
      simp only [instr] at hins
      split at hins
      · split at hins <;> [ (simp only [Option.some.injEq, Block.control.injEq] at hins; subst ct; rcases hct with hEq | ⟨_, hEq⟩ <;> cases hEq); cases hins ]
      · simp only [Bind.bind, Option.bind] at hins
        cases hp : prim op with
        | none => rw [hp] at hins; cases hins
        | some tr =>
          rw [hp] at hins
          cases hc : continuation f base fail with
          | none => rw [hc] at hins; cases hins
          | some ot => rw [hc] at hins; cases hins
    | CallBif _ _ _ _ exc | CallApply _ _ _ _ exc | CallFun _ _ _ exc =>
      cases exc with
      | some _ => simp [instr] at hins
      | none =>
        simp only [instr, Option.some.injEq, Block.control.injEq] at hins; subst ct
        rcases hct with hEq | ⟨_, hEq⟩ <;> cases hEq
    | RedsCheck _ =>
      simp only [instr, Option.some.injEq, Block.control.injEq] at hins; subst ct
      rcases hct with hEq | ⟨_, hEq⟩ <;> cases hEq
    | _ =>
      simp only [instr] at hins
      repeat (first
        | cases hins
        | split at hins
        | (simp only [Bind.bind, Option.bind] at hins; split at hins)
        | (unfold arith at hins; dsimp only [Bind.bind, Option.bind] at hins; split at hins)
        | (unfold divide at hins; dsimp only [Bind.bind, Option.bind] at hins; split at hins)
        | (unfold operation at hins; cases hins)
        | (simp only [Option.map_eq_some_iff] at hins; rcases hins with ⟨_, _, hins⟩; cases hins))
  rcases h with h1 | ⟨params, h2⟩
  · exact hgo _ h1 (Or.inl rfl)
  · exact hgo _ h2 (Or.inr ⟨params, rfl⟩)

/-- Any `callDirect` or `callWorker` emitted by `CoreToFullSsa.term` (with `localEntry = fun _ => none`)
resolves via `link.callee` with matching module, parameter arity, and `mode = .tail`. -/
theorem term_callLocal_callee {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {tm : ssa.SsaTerm} {link : Link} {pc : Nat} {args : List Operand} {mode : CallMode}
    (h : term f base entry (fun _ => none) tm link = some (.callDirect pc args mode) ∨
         ∃ params, term f base entry (fun _ => none) tm link = some (.callWorker pc params args mode)) :
    ∃ id callee, link.callee id = some (callee, pc) ∧
      callee.mod_atom.val = f.mod_atom.val ∧ args.length = callee.param_types.val.length ∧ mode = .tail := by
  have hgo : ∀ ct, term f base entry (fun _ => none) tm link = some ct →
      (ct = .callDirect pc args mode ∨ ∃ params, ct = .callWorker pc params args mode) →
      ∃ id callee, link.callee id = some (callee, pc) ∧
        callee.mod_atom.val = f.mod_atom.val ∧ args.length = callee.param_types.val.length ∧ mode = .tail := by
    intro ct htm hct
    cases tm with
    | TailCallDirect id rawArgs =>
      simp only [term] at htm
      cases hlc : link.callee id with
      | none => simp [hlc] at htm
      | some _ =>
        simp only [hlc] at htm
        obtain ⟨callee, hlc', hmod, hlen, hmode⟩ :=
          directCall_callLocal_callee (by rcases hct with rfl | ⟨params, rfl⟩; exact Or.inl htm; exact Or.inr ⟨params, htm⟩)
        exact ⟨id, callee, hlc', hmod, hlen, hmode⟩
    | _ =>
      simp only [term] at htm
      repeat (first
        | cases htm
        | (simp only [Bind.bind, Option.bind] at htm; split at htm)
        | (rcases hct with hEq | ⟨_, hEq⟩ <;> cases hEq))
  rcases h with h1 | ⟨params, h2⟩
  · exact hgo _ h1 (Or.inl rfl)
  · exact hgo _ h2 (Or.inr ⟨params, rfl⟩)

/-- Every `failBlock` emitted by `CoreToFullSsa.instr` points to an in-bounds block of `f`. -/
theorem instr_prim_failBlock_in_func {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} {link : Link} {pb : PrimBlock} {tgt : Nat}
    (h : instr f base entry ins link = some (.prim pb))
    (hfb : pb.failBlock = some tgt) :
    ∃ b blk, f.blocks.val[b]? = some blk ∧ tgt = blockPc f base b := by
  have hcont : ∀ (o : Option ssa.BlockId) (ot : Option Nat),
      continuation f base o = some ot → ot = some tgt →
      ∃ b blk, f.blocks.val[b]? = some blk ∧ tgt = blockPc f base b := by
    intro o ot hc hot
    cases o with
    | none => simp [continuation] at hc; subst hc; cases hot
    | some bid =>
      unfold continuation at hc
      cases hb : f.blocks.val[bid.val]? with
      | none => simp [hb] at hc
      | some blk =>
        simp only [hb, Bind.bind, Option.bind] at hc
        split at hc
        · simp only [Option.some.injEq] at hc
          exact ⟨bid.val, blk, hb, (Option.some.inj (hc.trans hot)).symm⟩
        · cases hc
  cases ins with
  | UnboxI64 dst src fail =>
    simp only [instr, Bind.bind, Option.bind] at h
    cases hc : continuation f base (some fail) with
    | none => rw [hc] at h; cases h
    | some ot =>
      rw [hc] at h
      simp only [Option.pure_def, operation, Option.some.injEq, Block.prim.injEq] at h
      subst pb; exact hcont _ _ hc hfb
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    simp only [instr, arith, Bind.bind, Option.bind] at h
    split at h
    · cases h
    · simp only [Option.pure_def, operation, Option.some.injEq, Block.prim.injEq] at h
      subst pb; exact hcont _ _ (by assumption) hfb
  | IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    simp only [instr, divide, Bind.bind, Option.bind] at h
    split at h
    · cases hc : continuation f base (some fail) with
      | none => rw [hc] at h; cases h
      | some ot => rw [hc] at h; simp only [Option.pure_def, operation, Option.some.injEq, Block.prim.injEq] at h; subst pb; exact hcont _ _ hc hfb
    · cases hc : continuation f base (some fail) with
      | none => rw [hc] at h; cases h
      | some ot => rw [hc] at h; simp only [Option.pure_def, operation, Option.some.injEq, Block.prim.injEq] at h; subst pb; exact hcont _ _ hc hfb
    · cases h
  | Prim dsts op args fail =>
    simp only [instr] at h
    split at h
    · split at h <;> cases h
    · simp only [Bind.bind, Option.bind] at h
      cases hp : prim op with
      | none => rw [hp] at h; cases h
      | some tr =>
        rw [hp] at h
        cases hc : continuation f base fail with
        | none => rw [hc] at h; cases h
        | some ot =>
          rw [hc] at h
          simp only [Option.pure_def, Option.some.injEq, Block.prim.injEq] at h
          subst pb; exact hcont _ _ hc hfb
  | MakeFun dst id free =>
    simp only [instr, Bind.bind, Option.bind] at h
    cases h1 : link.callee id with
    | none => rw [h1] at h; cases h
    | some p =>
      rcases p with ⟨callee, _⟩
      rw [h1] at h; dsimp only at h
      cases h2 : link.funs callee.mod_atom.val id.val with
      | none => rw [h2] at h; cases h
      | some fe =>
        rw [h2] at h; dsimp only at h
        split at h
        · simp only [operation, Option.some.injEq, Block.prim.injEq] at h; subst pb; cases hfb
        · cases h
  | ConstSmall _ _ =>
    simp only [instr, Bind.bind, Option.bind] at h
    split at h <;> [cases h; (simp only [Option.pure_def, operation, Option.some.injEq, Block.prim.injEq] at h; subst pb; cases hfb)]
  | ConstAtom _ _ | ConstNil _ | BoxI64 _ _ | MakeTuple _ _ _ | TupleGet _ _ _ | ConsHead _ _ | ConsTail _ _ | Send _ _ _ _ | RecvRemove | HeapCheck _ | Line _ =>
    simp only [instr, operation, Option.some.injEq, Block.prim.injEq] at h; subst pb; cases hfb
  | ConstLiteral dst id =>
    simp only [instr, Bind.bind, Option.bind] at h
    cases h1 : valueType f dst with
    | none => rw [h1] at h; cases h
    | some vt =>
      cases vt with
      | Term =>
        rw [h1] at h; dsimp only at h
        cases h2 : link.literal id.val with
        | none => rw [h2] at h; cases h
        | some v => rw [h2] at h; simp only [Option.pure_def, operation, Option.some.injEq, Block.prim.injEq] at h; subst pb; cases hfb
      | _ => rw [h1] at h; cases h
  | ConstFloatBits dst _ =>
    simp only [instr] at h
    cases h1 : valueType f dst with
    | none => rw [h1] at h; cases h
    | some vt =>
      cases vt with
      | Term | F64 => rw [h1] at h; simp only [operation, Option.some.injEq, Block.prim.injEq] at h; subst pb; cases hfb
      | _ => rw [h1] at h; cases h
  | CmpEq _ _ _ | CmpLt _ _ _ =>
    simp only [instr] at h
    split at h
    · simp only [Option.map_eq_some_iff, operation, Block.prim.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; cases hfb
    · cases h
  | CallDirect _ _ _ exc =>
    cases exc <;> simp only [instr, Option.map_eq_some_iff] at h
    · obtain ⟨_, _, hEq⟩ := h; cases hEq
    · cases h
  | CallBif _ _ _ _ exc | CallApply _ _ _ _ exc | CallFun _ _ _ exc =>
    cases exc <;> simp [instr] at h
  | RedsCheck _ | MakeCons _ _ _ | RecvPeek _ _ | RecvWait _ _ =>
    simp [instr] at h

/-- Shape of any `Term` emitted by `CoreToFullSsa.term` (with `localEntry = fun _ => none`):
never installs/pops handlers, all calls are `.tail`, and all `condBr` targets are in-bounds blocks of `f`. -/
theorem term_shape_of_some {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {tm : ssa.SsaTerm} {link : Link} {ft : Term}
    (h : term f base entry (fun _ => none) tm link = some ft) :
    (∃ vs, ft = .retMany vs) ∨
    (∃ v, ft = .ret v) ∨
    (∃ c y n, ft = .condBr c y n ∧
      (∃ b1 blk1, f.blocks.val[b1]? = some blk1 ∧ y.target = blockPc f base b1) ∧
      (∃ b2 blk2, f.blocks.val[b2]? = some blk2 ∧ n.target = blockPc f base b2)) ∨
    (∃ pc args, ft = .callDirect pc args .tail) ∨
    (∃ pc params args, ft = .callWorker pc params args .tail) ∨
    (∃ m n args, ft = .callImport m n args .tail) ∨
    (∃ fn args, ft = .callClosure fn args .tail) ∨
    (∃ m fn args, ft = .callApply m fn args .tail) := by
  have hedge : ∀ (dst : ssa.BlockId) (args : List ssa.ValId) (e : Edge),
      edge f base entry dst args = some e →
      ∃ b blk, f.blocks.val[b]? = some blk ∧ e.target = blockPc f base b := by
    intro dst args e he
    unfold edge at he
    cases hb : f.blocks.val[dst.val]? with
    | none => simp [hb] at he
    | some blk =>
      simp only [hb, Bind.bind, Option.bind] at he
      split at he
      · simp only [Option.pure_def, Option.some.injEq] at he; subst e; exact ⟨dst.val, blk, hb, rfl⟩
      · cases he
  cases tm with
  | Return vs => simp only [term, Option.some.injEq] at h; exact Or.inl ⟨_, h.symm⟩
  | Unreachable => simp only [term, Option.some.injEq] at h; exact Or.inr (Or.inl ⟨_, h.symm⟩)
  | Jump dst args =>
    simp only [term, Bind.bind, Option.bind] at h
    cases he : edge f base entry dst args.val with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.pure_def, Option.some.injEq] at h; subst ft
      exact Or.inr (Or.inr (Or.inl ⟨_, e, e, rfl, hedge _ _ _ he, hedge _ _ _ he⟩))
  | Branch cond yes ys no ns =>
    simp only [term, Bind.bind, Option.bind] at h
    cases hy : edge f base entry yes ys.val with
    | none => simp [hy] at h
    | some ey =>
      simp only [hy] at h
      cases hn : edge f base entry no ns.val with
      | none => simp [hn] at h
      | some en =>
        simp only [hn, Option.pure_def, Option.some.injEq] at h; subst ft
        exact Or.inr (Or.inr (Or.inl ⟨_, ey, en, rfl, hedge _ _ _ hy, hedge _ _ _ hn⟩))
  | TailCallDirect id args =>
    rcases CoreToFullSsa.term_tailCallDirect_info h with ⟨pc, rfl⟩ | ⟨m, n, rfl⟩ | ⟨pc, params, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, _, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n, _, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, params, _, rfl⟩))))
  | TailCallBif m n args =>
    simp only [term, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, _, h.symm⟩)))))
  | TailCallFun fn args =>
    simp only [term, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, h.symm⟩))))))
  | TailCallApply m fn args =>
    simp only [term, Option.some.injEq] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, h.symm⟩))))))
  | _ => simp [term] at h


/-- All operand `ValId`s read by an `SsaInstr` in `CoreToFullSsa.instr`. -/
def instrOperands : ssa.SsaInstr → List ssa.ValId
  | .BoxI64 _ s | .UnboxI64 _ s _ | .TupleGet _ s _ | .ConsHead _ s | .ConsTail _ s => [s]
  | .Add _ l r _ | .Sub _ l r _ | .Mul _ l r _ | .IntDiv _ l r _ | .IntRem _ l r _
  | .CmpEq _ l r | .CmpLt _ l r | .Send _ l r _ => [l, r]
  | .Prim _ _ args _ | .CallDirect _ _ args _ | .CallBif _ _ _ args _ | .MakeFun _ _ args
  | .MakeTuple _ args _ => args.val
  | .CallFun _ fn args _ => fn :: args.val
  | .CallApply _ m f args _ => m :: f :: args.val
  | _ => []

/-- Side-exit failure block of an `SsaInstr` in `CoreToFullSsa.instr`. -/
def instrFailBlock : ssa.SsaInstr → Option ssa.BlockId
  | .UnboxI64 _ _ fb | .IntDiv _ _ _ fb | .IntRem _ _ _ fb => some fb
  | .Add _ _ _ fb | .Sub _ _ _ fb | .Mul _ _ _ fb | .Prim _ _ _ fb => fb
  | _ => none

/-- Structural relocation lemma for `CoreToFullSsa.directCall` allowing different entry
parameter lists (`entryS` vs `entryT`) and call modes (`modeS` vs `modeT`). -/
protected theorem directCall_relocate_entry_info {caller : Nat}
    {entryS entryT : List ssa.ValId} {linkS linkT : Link} {id : ssa.FuncId}
    {args : List ssa.ValId} {modeS modeT : CallMode} {tS tT : Term}
    {Rel : Nat → Nat → Nat → Nat → Prop}
    (hS : directCall caller entryS linkS id args modeS = some tS)
    (hT : directCall caller entryT linkT id args modeT = some tT)
    (hcallee : ∀ cid fS pcS, linkS.callee cid = some (fS, pcS) →
      ∃ fT pcT, linkT.callee cid = some (fT, pcT) ∧
        fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
        fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
        (fS.mod_atom.val = caller → Rel caller pcS pcT fS.param_types.val.length))
    (hexp : ∀ m n a, linkT.exportId m n a = linkS.exportId m n a) :
    (∃ sp tp reps,
      tS = (match reps with | none => .callDirect sp (args.map (operand entryS)) modeS
                            | some r => .callWorker sp r (args.map (operand entryS)) modeS) ∧
      tT = (match reps with | none => .callDirect tp (args.map (operand entryT)) modeT
                            | some r => .callWorker tp r (args.map (operand entryT)) modeT) ∧
      Rel caller sp tp args.length) ∨
    (∃ m n, tS = .callImport m n (args.map (operand entryS)) modeS ∧
            tT = .callImport m n (args.map (operand entryT)) modeT) := by
  unfold directCall at hS hT
  simp only [Bind.bind, Option.bind] at hS hT
  cases hcS : linkS.callee id with
  | none => rw [hcS] at hS; cases hS
  | some pS =>
    cases pS with
    | mk fS pcS =>
      obtain ⟨fT, pcT, hcT, hmod, hfun, hconv, hpt, hrt, hrel⟩ := hcallee id fS pcS hcS
      rw [hcS] at hS; rw [hcT] at hT
      simp only [hmod, hfun, hconv, hpt, hrt, hexp] at hT
      dsimp only at hS hT
      split at hS
      · cases hS
      · rename_i hlenEq
        have hlenS : fS.param_types.val.length = args.length := by omega
        simp only [hlenEq, ↓reduceIte] at hT
        cases hrmS : (match modeS with
            | .keep _ => fS.ret_types.val.length == 1
            | .keepMany dsts => fS.ret_types.val.length == dsts.length
            | .tail => true) with
        | false => simp [hrmS] at hS
        | true =>
          cases hrmT : (match modeT with
              | .keep _ => fS.ret_types.val.length == 1
              | .keepMany dsts => fS.ret_types.val.length == dsts.length
              | .tail => true) with
          | false => simp [hrmT] at hT
          | true =>
            simp only [hrmS, hrmT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hS hT
            cases hc : fS.conv with
            | Boxed =>
              simp only [hc] at hS hT
              split at hS
              · rename_i hmEq
                simp only [hmEq, ↓reduceIte] at hT
                cases hS; cases hT
                exact Or.inl ⟨pcS, pcT, none, rfl, rfl, hlenS ▸ hrel hmEq⟩
              · rename_i hmNe
                simp only [hmNe, ↓reduceIte] at hT
                split at hS
                · rename_i heid
                  simp only [heid, ↓reduceIte] at hT
                  cases hS; cases hT
                  exact Or.inr ⟨fS.mod_atom.val, fS.fun_atom.val, rfl, rfl⟩
                · cases hS
            | UnboxedWorker =>
              simp only [hc] at hS hT
              split at hS
              · cases hS
              · rename_i hmNe
                have hmEq : fS.mod_atom.val = caller := by omega
                simp only [hmNe, ↓reduceIte] at hT
                cases hreps : fS.param_types.val.mapM callRep with
                | none => simp [hreps] at hS
                | some reps =>
                  simp only [hreps, Option.pure_def, Option.some.injEq] at hS hT
                  cases hS; cases hT
                  exact Or.inl ⟨pcS, pcT, some reps, rfl, rfl, hlenS ▸ hrel hmEq⟩

/-- Structural correspondence for `CoreToFullSsa.instr` across block-remapped functions
(`fS → fT` with matching `val_types` prefix, different entry parameters `entryS → entryT`,
and `opt.ir.instr_remap_blocks oi map = ok ri`). -/
protected theorem instr_remap_body_info
    {fS fT : ssa.SsaFunction} {base : Nat} {entryS entryT : List ssa.ValId}
    {oi ri : ssa.SsaInstr} {map : Slice U32} {linkS linkT : Link} {blkS blkT : Block}
    {Rel : Nat → Nat → Nat → Nat → Prop}
    (hrm : opt.ir.instr_remap_blocks oi map = ok ri)
    (hS : instr fS base entryS oi linkS = some blkS)
    (hT : instr fT base entryT ri linkT = some blkT)
    (hmodF : fT.mod_atom = fS.mod_atom)
    (hvt : ∀ v : ssa.ValId, v.val < fS.val_types.val.length →
      fT.val_types.val[v.val]? = fS.val_types.val[v.val]?)
    (hdefB : ∀ v ∈ instrDests oi, v.val < fS.val_types.val.length)
    (huseB : ∀ v ∈ instrOperands oi, v.val < fS.val_types.val.length)
    (hlit : ∀ id, linkT.literal id = linkS.literal id)
    (hcallee : ∀ id cS pcS, linkS.callee id = some (cS, pcS) →
      ∃ cT pcT, linkT.callee id = some (cT, pcT) ∧
        cT.mod_atom = cS.mod_atom ∧ cT.fun_atom = cS.fun_atom ∧
        cT.conv = cS.conv ∧ cT.param_types = cS.param_types ∧ cT.ret_types = cS.ret_types ∧
        (cS.mod_atom.val = fS.mod_atom.val → Rel fS.mod_atom.val pcS pcT cS.param_types.val.length))
    (hexp : ∀ m n a, linkT.exportId m n a = linkS.exportId m n a)
    (hfuns : ∀ m idx feS, linkS.funs m idx = some feS →
      ∃ feT, linkT.funs m idx = some feT ∧ feT.signature = feS.signature) :
    (∃ pbS pbT, blkS = .prim pbS ∧ blkT = .prim pbT ∧
      pbS.op = pbT.op ∧
      pbS.replacements = (instrDests oi).map (slot entryS) ∧
      pbT.replacements = (instrDests oi).map (slot entryT) ∧
      ((pbS.args = pbT.args ∧ ∀ op ∈ pbS.args, ∃ v, op = .constant v) ∨
       (∃ us : List ssa.ValId, (∀ u ∈ us, u ∈ instrOperands oi) ∧
         pbS.args = us.map (operand entryS) ∧ pbT.args = us.map (operand entryT))) ∧
      (match pbS.failBlock, pbT.failBlock with
        | none, none => True
        | some pS, some pT =>
          ∃ fb fb' : ssa.BlockId,
            instrFailBlock oi = some fb ∧
            map.val[fb.val]? = some fb' ∧
            fS.blocks.val[fb.val]?.isSome = true ∧
            pS = blockPc fS base fb.val ∧ pT = blockPc fT base fb'.val
        | _, _ => False)) ∨
    (∃ cost, blkS = .control (.checkReductions cost) ∧ blkT = .control (.checkReductions cost) ∧ instrDests oi = []) ∨
    (∃ (sp tp : Nat) (reps : Option (List CallRep)) (args : List ssa.ValId),
      (∀ u ∈ args, u ∈ instrOperands oi) ∧
      blkS = .control (match reps with
        | none => .callDirect sp (args.map (operand entryS)) (.keepMany ((instrDests oi).map (slot entryS)))
        | some r => .callWorker sp r (args.map (operand entryS)) (.keepMany ((instrDests oi).map (slot entryS)))) ∧
      blkT = .control (match reps with
        | none => .callDirect tp (args.map (operand entryT)) (.keepMany ((instrDests oi).map (slot entryT)))
        | some r => .callWorker tp r (args.map (operand entryT)) (.keepMany ((instrDests oi).map (slot entryT)))) ∧
      Rel fS.mod_atom.val sp tp args.length) ∨
    (∃ (m n : Nat) (args : List ssa.ValId),
      (∀ u ∈ args, u ∈ instrOperands oi) ∧
      ((blkS = .control (.callImport m n (args.map (operand entryS)) (.keepMany ((instrDests oi).map (slot entryS)))) ∧
        blkT = .control (.callImport m n (args.map (operand entryT)) (.keepMany ((instrDests oi).map (slot entryT))))) ∨
       (∃ d, instrDests oi = [d] ∧
        blkS = .control (.callImport m n (args.map (operand entryS)) (.keep (slot entryS d))) ∧
        blkT = .control (.callImport m n (args.map (operand entryT)) (.keep (slot entryT d)))))) ∨
    (∃ (fn : ssa.ValId) (args : List ssa.ValId) (d : ssa.ValId),
      instrDests oi = [d] ∧ fn ∈ instrOperands oi ∧ (∀ u ∈ args, u ∈ instrOperands oi) ∧
      blkS = .control (.callClosure (operand entryS fn) (args.map (operand entryS)) (.keep (slot entryS d))) ∧
      blkT = .control (.callClosure (operand entryT fn) (args.map (operand entryT)) (.keep (slot entryT d)))) ∨
    (∃ (mv fv : ssa.ValId) (args : List ssa.ValId) (d : ssa.ValId),
      instrDests oi = [d] ∧ mv ∈ instrOperands oi ∧ fv ∈ instrOperands oi ∧ (∀ u ∈ args, u ∈ instrOperands oi) ∧
      blkS = .control (.callApply (operand entryS mv) (operand entryS fv) (args.map (operand entryS)) (.keep (slot entryS d))) ∧
      blkT = .control (.callApply (operand entryT mv) (operand entryT fv) (args.map (operand entryT)) (.keep (slot entryT d)))) := by
  have hvtEq : ∀ v, v.val < fS.val_types.val.length → valueType fT v = valueType fS v :=
    fun v hv => hvt v hv
  have hisI64Eq : ∀ v, v.val < fS.val_types.val.length → isI64 fT v = isI64 fS v := by
    intro v hv; simp [isI64, hvtEq v hv]
  have hsmallEq : ∀ dst n, dst.val < fS.val_types.val.length → smallValue fT dst n = smallValue fS dst n := by
    intro dst n hd; simp [smallValue, hvtEq dst hd]
  have hcontNone : ∀ exS exT, continuation fS base none = some exS → continuation fT base none = some exT →
      exS = none ∧ exT = none := by
    intro exS exT h1 h2; cases h1; cases h2; exact ⟨rfl, rfl⟩
  have hcontSome : ∀ (fb fb' : ssa.BlockId) exS exT,
      continuation fS base (some fb) = some exS → continuation fT base (some fb') = some exT →
      fS.blocks.val[fb.val]?.isSome = true ∧
      exS = some (blockPc fS base fb.val) ∧ exT = some (blockPc fT base fb'.val) := by
    intro fb fb' exS exT h1 h2
    unfold continuation at h1 h2
    cases hbS : fS.blocks.val[fb.val]? with
    | none => simp [hbS] at h1
    | some bS =>
      simp only [hbS, Bind.bind, Option.bind] at h1
      split at h1
      · cases hbT : fT.blocks.val[fb'.val]? with
        | none => simp [hbT] at h2
        | some bT =>
          simp only [hbT, Bind.bind, Option.bind] at h2
          split at h2
          · cases h1; cases h2; exact ⟨by simp, rfl, rfl⟩
          · cases h2
      · cases h1
  have hrmNone : opt.ir.instr_side_exit oi = ok none → ri = oi := by
    intro hse
    unfold opt.ir.instr_remap_blocks at hrm
    rw [hse] at hrm; simp only [bind_ok, Result.ok.injEq] at hrm; exact hrm.symm
  have hrmSome : ∀ fb : ssa.BlockId, opt.ir.instr_side_exit oi = ok (some fb) →
      ∃ fb' : ssa.BlockId, map.val[fb.val]? = some fb' ∧ opt.ir.set_side_exit oi fb' = ok ri := by
    intro fb hse
    unfold opt.ir.instr_remap_blocks at hrm
    rw [hse] at hrm; simp only [bind_ok, lift] at hrm
    rw [BeamcProofs.Ssa.bind_eq_ok] at hrm
    obtain ⟨nb, hnb, hset⟩ := hrm
    unfold Slice.index_usize at hnb
    split at hnb
    · simp at hnb
    · rename_i v hget
      have hv : v = nb := Result.ok_injective hnb
      subst hv
      have hcast : (UScalar.cast .Usize fb).val = fb.val := by scalar_tac
      exact ⟨v, by simpa [hcast] using hget, hset⟩
  have hArithCases : ∀ (op : I64Op) (dst lhs rhs : ssa.ValId) (fail fail' : Option ssa.BlockId)
      (hd : dst.val < fS.val_types.val.length)
      (haS : arith fS base entryS op dst lhs rhs fail = some blkS)
      (haT : arith fT base entryT op dst lhs rhs fail' = some blkT),
      ∃ (pbS pbT : PrimBlock) (exS exT : Option Nat),
        blkS = .prim pbS ∧ blkT = .prim pbT ∧
        pbS.op = pbT.op ∧ pbS.replacements = [slot entryS dst] ∧ pbT.replacements = [slot entryT dst] ∧
        pbS.args = [operand entryS lhs, operand entryS rhs] ∧
        pbT.args = [operand entryT lhs, operand entryT rhs] ∧
        continuation fS base fail = some exS ∧ continuation fT base fail' = some exT ∧
        pbS.failBlock = exS ∧ pbT.failBlock = exT := by
    intro op dst lhs rhs fail fail' hd haS haT
    unfold arith at haS haT
    simp only [hisI64Eq _ hd, Bind.bind, Option.bind] at haS haT
    cases hcS : continuation fS base fail <;> simp only [hcS] at haS
    · cases haS
    · cases hcT : continuation fT base fail' <;> simp only [hcT] at haT
      · cases haT
      · simp only [Option.pure_def, Option.some.injEq] at haS haT
        cases haS; cases haT
        exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases oi with
  | ConstSmall dst n =>
    have hri := hrmNone (by rfl); subst ri
    have hd := hdefB dst (by simp [instrDests])
    simp only [instr, hsmallEq dst n.val hd, Bind.bind, Option.bind] at hS hT
    cases hs : smallValue fS dst n.val <;> simp only [hs] at hS hT
    · cases hS
    · cases hS; cases hT
      exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun op h => by simp at h; subst h; exact ⟨_, rfl⟩⟩, trivial⟩
  | ConstAtom dst atom | ConstNil dst =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun op h => by simp at h; subst h; exact ⟨_, rfl⟩⟩, trivial⟩
  | ConstLiteral dst id =>
    have hri := hrmNone (by rfl); subst ri
    have hd := hdefB dst (by simp [instrDests])
    simp only [instr, hvtEq dst hd, hlit, Bind.bind, Option.bind] at hS hT
    cases hvt0 : valueType fS dst <;> simp only [hvt0] at hS hT
    · cases hS
    · rename_i ty; cases ty <;> simp only at hS hT
      all_goals try cases hS
      cases hl : linkS.literal id.val <;> simp only [hl] at hS hT
      · cases hS
      · cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun op h => by simp at h; subst h; exact ⟨_, rfl⟩⟩, trivial⟩
  | ConstFloatBits dst bits =>
    have hri := hrmNone (by rfl); subst ri
    have hd := hdefB dst (by simp [instrDests])
    simp only [instr, hvtEq dst hd] at hS hT
    cases hvt0 : valueType fS dst <;> simp only [hvt0] at hS hT
    · cases hS
    · rename_i ty; cases ty <;> simp only at hS hT
      all_goals try cases hS
      all_goals (cases hT; exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
        Or.inl ⟨rfl, fun op h => by simp at h; subst h; exact ⟨_, rfl⟩⟩, trivial⟩)
  | BoxI64 dst src | TupleGet dst src _ | ConsHead dst src | ConsTail dst src =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨[src], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩, trivial⟩
  | UnboxI64 dst src fail =>
    obtain ⟨fb', hmapFb, hset⟩ := hrmSome fail (by rfl)
    simp only [opt.ir.set_side_exit, Result.ok.injEq] at hset; subst ri
    simp only [instr, Bind.bind, Option.bind] at hS hT
    cases hcS : continuation fS base (some fail) <;> simp only [hcS] at hS
    · cases hS
    · cases hcT : continuation fT base (some fb') <;> simp only [hcT] at hT
      · cases hT
      · obtain ⟨his, rfl, rfl⟩ := hcontSome fail fb' _ _ hcS hcT
        cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨[src], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩,
          ⟨fail, fb', rfl, hmapFb, his, rfl, rfl⟩⟩
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    have hd := hdefB dst (by simp [instrDests])
    cases fail with
    | none =>
      have hri := hrmNone (by rfl); subst ri
      obtain ⟨pbS, pbT, exS, exT, h1, h2, h3, h4, h5, h6, h7, hcS, hcT, hfbS, hfbT⟩ :=
        hArithCases _ dst lhs rhs none none hd hS hT
      obtain ⟨rfl, rfl⟩ := hcontNone exS exT hcS hcT
      exact Or.inl ⟨pbS, pbT, h1, h2, h3, h4, h5,
        Or.inr ⟨[lhs, rhs], fun u hu => by simpa [instrOperands] using hu, h6, h7⟩, by rw [hfbS, hfbT]; trivial⟩
    | some fb =>
      obtain ⟨fb', hmapFb, hset⟩ := hrmSome fb (by rfl)
      simp only [opt.ir.set_side_exit, core.option.Option.is_some, Option.isSome_some, ↓reduceIte,
        Result.ok.injEq] at hset
      have hri : ri = _ := hset.symm; rw [hri] at hT
      obtain ⟨pbS, pbT, exS, exT, h1, h2, h3, h4, h5, h6, h7, hcS, hcT, hfbS, hfbT⟩ :=
        hArithCases _ dst lhs rhs (some fb) (some fb') hd hS hT
      obtain ⟨his, rfl, rfl⟩ := hcontSome fb fb' exS exT hcS hcT
      exact Or.inl ⟨pbS, pbT, h1, h2, h3, h4, h5,
        Or.inr ⟨[lhs, rhs], fun u hu => by simpa [instrOperands] using hu, h6, h7⟩,
        by rw [hfbS, hfbT]; exact ⟨fb, fb', rfl, hmapFb, his, rfl, rfl⟩⟩
  | IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    have hd := hdefB dst (by simp [instrDests])
    have hl := huseB lhs (by simp [instrOperands])
    have hr := huseB rhs (by simp [instrOperands])
    obtain ⟨fb', hmapFb, hset⟩ := hrmSome fail (by rfl)
    simp only [opt.ir.set_side_exit, Result.ok.injEq] at hset; subst ri
    simp only [instr, divide, hvtEq _ hd, hvtEq _ hl, hvtEq _ hr, Bind.bind, Option.bind] at hS hT
    cases h1 : valueType fS dst <;> cases h2 : valueType fS lhs <;> cases h3 : valueType fS rhs <;>
      simp only [h1, h2, h3] at hS hT
    all_goals try cases hS
    all_goals
      rename_i t1 t2 t3
      cases t1 <;> cases t2 <;> cases t3 <;> simp only at hS hT
      all_goals try cases hS
      all_goals
        (cases hcS : continuation fS base (some fail) <;> simp only [hcS] at hS
         · cases hS
         · cases hcT : continuation fT base (some fb') <;> simp only [hcT] at hT
           · cases hT
           · obtain ⟨his, rfl, rfl⟩ := hcontSome fail fb' _ _ hcS hcT
             cases hS; cases hT
             exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
               Or.inr ⟨[lhs, rhs], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩,
               ⟨fail, fb', rfl, hmapFb, his, rfl, rfl⟩⟩)
  | CmpEq dst lhs rhs =>
    have hri := hrmNone (by rfl); subst ri
    have hd := hdefB dst (by simp [instrDests])
    have hl := huseB lhs (by simp [instrOperands])
    have hr := huseB rhs (by simp [instrOperands])
    simp only [instr, hisI64Eq _ hl, hisI64Eq _ hr, hvtEq _ hd] at hS hT
    split at hS
    · rename_i hcond; simp only [hcond, ↓reduceIte] at hT
      cases hi : intComparison true (valueType fS dst) <;> simp only [hi, Option.map_none, Option.map_some] at hS hT
      · cases hS
      · cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨[lhs, rhs], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩, trivial⟩
    · cases hS
  | CmpLt dst lhs rhs =>
    have hri := hrmNone (by rfl); subst ri
    have hd := hdefB dst (by simp [instrDests])
    have hl := huseB lhs (by simp [instrOperands])
    have hr := huseB rhs (by simp [instrOperands])
    simp only [instr, hisI64Eq _ hl, hisI64Eq _ hr, hvtEq _ hd] at hS hT
    split at hS
    · rename_i hcond; simp only [hcond, ↓reduceIte] at hT
      cases hi : intComparison false (valueType fS dst) <;> simp only [hi, Option.map_none, Option.map_some] at hS hT
      · cases hS
      · cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨[lhs, rhs], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩, trivial⟩
    · cases hS
  | Prim dsts op args fail =>
    cases fail with
    | none =>
      have hri := hrmNone (by rfl); subst ri
      simp only [instr] at hS hT
      cases hop : op with
      | Bif idx m n =>
        rw [hop] at hS hT; dsimp only at hS hT
        cases hds : dsts.val with
        | nil => simp [hds] at hS
        | cons d rest =>
          cases rest with
          | cons _ _ => simp [hds] at hS
          | nil =>
            simp only [hds, Option.some.injEq] at hS hT; subst hS; subst hT
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, args.val, fun u hu => hu,
              Or.inr ⟨d, by simp [instrDests, hds], rfl, rfl⟩⟩)))
      | _ =>
        rw [hop] at hS hT
        simp only [Bind.bind, Option.bind] at hS hT
        cases hp : prim _ with
        | none => rw [hp] at hS; cases hS
        | some trOp =>
          rw [hp] at hS hT; dsimp only at hS hT
          cases hcS : continuation fS base none <;> simp only [hcS] at hS
          · cases hS
          · cases hcT : continuation fT base none <;> simp only [hcT] at hT
            · cases hT
            · obtain ⟨rfl, rfl⟩ := hcontNone _ _ hcS hcT
              cases hS; cases hT
              exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
                Or.inr ⟨args.val, fun u hu => hu, rfl, rfl⟩, trivial⟩
    | some fb =>
      obtain ⟨fb', hmapFb, hset⟩ := hrmSome fb (by rfl)
      simp only [opt.ir.set_side_exit, core.option.Option.is_some, Option.isSome_some, ↓reduceIte,
        Result.ok.injEq] at hset
      have hri : ri = .Prim dsts op args (some fb') := hset.symm; rw [hri] at hT
      simp only [instr, Bind.bind, Option.bind] at hS hT
      cases hp : prim op <;> simp only [hp] at hS hT
      · cases hS
      · cases hcS : continuation fS base (some fb) <;> simp only [hcS] at hS
        · cases hS
        · cases hcT : continuation fT base (some fb') <;> simp only [hcT] at hT
          · cases hT
          · obtain ⟨his, rfl, rfl⟩ := hcontSome fb fb' _ _ hcS hcT
            cases hS; cases hT
            exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
              Or.inr ⟨args.val, fun u hu => hu, rfl, rfl⟩,
              ⟨fb, fb', rfl, hmapFb, his, rfl, rfl⟩⟩
  | CallDirect dsts id args fail =>
    cases fail with
    | some _ => simp [instr] at hS
    | none =>
      have hri := hrmNone (by rfl); subst ri
      simp only [instr, Option.map_eq_some_iff] at hS hT
      obtain ⟨tS, hdS, hblkS⟩ := hS
      obtain ⟨tT, hdT, hblkT⟩ := hT
      subst hblkS; subst hblkT
      rw [hmodF] at hdT
      rcases CoreToFullSsa.directCall_relocate_entry_info hdS hdT hcallee hexp with
        ⟨sp, tp, reps, htS, htT, hrel⟩ | ⟨m, n, htS, htT⟩
      · subst htS; subst htT
        exact Or.inr (Or.inr (Or.inl ⟨sp, tp, reps, args.val, fun u hu => hu,
          by cases reps <;> rfl, by cases reps <;> rfl, hrel⟩))
      · subst htS; subst htT
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n, args.val, fun u hu => hu, Or.inl ⟨rfl, rfl⟩⟩)))
  | CallBif dst m n args fail =>
    cases fail with
    | some _ => simp [instr] at hS
    | none =>
      have hri := hrmNone (by rfl); subst ri
      simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, args.val, fun u hu => hu, Or.inr ⟨dst, rfl, rfl, rfl⟩⟩)))
  | CallFun dst fv args fail =>
    cases fail with
    | some _ => simp [instr] at hS
    | none =>
      have hri := hrmNone (by rfl); subst ri
      simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fv, args.val, dst, rfl,
        by simp [instrOperands], fun u hu => by simp [instrOperands, hu], rfl, rfl⟩))))
  | CallApply dst mv fv args fail =>
    cases fail with
    | some _ => simp [instr] at hS
    | none =>
      have hri := hrmNone (by rfl); subst ri
      simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mv, fv, args.val, dst, rfl,
        by simp [instrOperands], by simp [instrOperands], fun u hu => by simp [instrOperands, hu], rfl, rfl⟩))))
  | MakeFun dst id free =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Bind.bind, Option.bind] at hS hT
    cases hcS : linkS.callee id with
    | none => rw [hcS] at hS; cases hS
    | some pS =>
      cases pS with
      | mk cS pcS =>
        obtain ⟨cT, pcT, hcT, hmod, _, _, _, _, _⟩ := hcallee id cS pcS hcS
        rw [hcS] at hS; rw [hcT] at hT; dsimp only at hS hT
        cases hfS : linkS.funs cS.mod_atom.val id.val with
        | none => rw [hfS] at hS; cases hS
        | some feS =>
          obtain ⟨feT, hfT, hsig⟩ := hfuns cS.mod_atom.val id.val feS hfS
          rw [hfS] at hS; rw [hmod, hfT] at hT; dsimp only at hS hT
          rw [hsig] at hT
          split at hS
          · rename_i hcap
            simp only [hcap, ↓reduceIte] at hT
            cases hS; cases hT
            exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
              Or.inr ⟨free.val, fun u hu => hu, rfl, rfl⟩, trivial⟩
          · cases hS
  | MakeTuple dst args _ =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨args.val, fun u hu => hu, rfl, rfl⟩, trivial⟩
  | Send dst pid msg _ =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
      Or.inr ⟨[pid, msg], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩, trivial⟩
  | RecvRemove | HeapCheck _ =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun op h => by simp at h⟩, trivial⟩
  | Line _ =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun op h => by simp at h; subst h; exact ⟨_, rfl⟩⟩, trivial⟩
  | RedsCheck cost =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inr (Or.inl ⟨cost.val, rfl, rfl, rfl⟩)
  | _ => simp [instr] at hS

end BeamcProofs.Opt.Extracted.CoreToFullSsa
