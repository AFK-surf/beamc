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
  let prim := if isI64 f dst then (if fail.isNone then .wrapI64 op else .checkedI64 op) else
    if fail.isNone then
      match op with
      | .add => .add
      | .sub => .sub
      | .mul => .mul
    else .fixnumChecked op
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
      return .map (FullVal.canonPairs (← (keys.val.zip values.val).mapM fun (key, value) => do
        return (← child key, ← child value)))
    | .ExternalFun m n arity => return .fn (.exported m.val n.val arity.val) []
    | .NativeRecord m n _ names values =>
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

/-- The FunT row of a lambda function, by module atom and `FuncId`: its FunT index and the FunT's
own `num_free` (the decoded `FunEntry`, `LiftFunIndex.funIndexOf`). -/
abbrev FunIndexTable := Nat → Nat → Option (Nat × Nat)

/-- The functions and closure identities available at a linked call site. -/
structure Link where
  callee : ssa.FuncId → Option (ssa.SsaFunction × Nat) := fun _ => none
  exportId : Nat → Nat → Nat → Option ssa.FuncId := fun _ _ _ => none
  funs : FunEntries := fun _ _ => none
  literal : Nat → Option FullVal := fun _ => none
  /-- The FunT index of a lambda function, by module atom and `FuncId`: a local closure's identity
  (`FunRef.local m index`) is its FunT index, as the source's `make_fun3` and the runtime's
  `fun_info` (`bif_apps.rs`) report, with the FunT's capture count. No default: `none` is
  fail-closed, the closure table is then empty (`FUNINDEX-TOP`). -/
  funIndex : Option FunIndexTable

/-- The key a closure of the function `id` of module `m` carries: its FunT index when the link has
a FunT index table, its `FuncId` otherwise. -/
def Link.closureKey (link : Link) (m id : Nat) : Nat :=
  match link.funIndex with
  | none => id
  | some table => ((table m id).map Prod.fst).getD id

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

/-- Whether a Boolean result is boxed: for a single destination, unless it is `Bool`-typed
(production's `finish_bool` keeps the raw 0/1 only for a `Bool`/`I64` destination, and
`wf.rs` admits only `Bool` or `Term` results for tests and comparisons). With no destination or
with several (not a Boolean producer's row), `false`. -/
def boxedFor (f : ssa.SsaFunction) : List ssa.ValId → Bool
  | [dst] =>
    match f.val_types.val[dst.val]? with
    | some .Bool => false
    | _ => true
  | _ => false

/-- A Boolean reference primitive (`isFloat`, `bsEnsureAtLeast`) takes the representation its
destination selects (`boxedFor`); every other primitive is unchanged. -/
@[simp] def resultRep (f : ssa.SsaFunction) (dsts : List ssa.ValId) : Prim → Prim
  | .isFloat _ => .isFloat (boxedFor f dsts)
  | .bsEnsureAtLeast width unit _ => .bsEnsureAtLeast width unit (boxedFor f dsts)
  | other => other

/-- The representation depends on the function only through `boxedFor`. -/
theorem resultRep_of_boxedFor {f g : ssa.SsaFunction} {dsts : List ssa.ValId}
    (same : boxedFor f dsts = boxedFor g dsts) (p : Prim) :
    resultRep f dsts p = resultRep g dsts p := by
  cases p <;> simp only [resultRep, same]

/-- Two functions that agree on the types of the destinations pick the same representation. -/
theorem resultRep_congr {f g : ssa.SsaFunction} {dsts : List ssa.ValId}
    (types : ∀ d ∈ dsts, g.val_types.val[d.val]? = f.val_types.val[d.val]?) (p : Prim) :
    resultRep g dsts p = resultRep f dsts p := by
  have same : boxedFor g dsts = boxedFor f dsts := by
    match dsts, types with
    | [], _ => rfl
    | [d], types => simp only [boxedFor, types d (by simp)]
    | _ :: _ :: _, _ => rfl
  exact resultRep_of_boxedFor same p

theorem resultRep_bsStartMatch {f : ssa.SsaFunction} {dsts : List ssa.ValId} {p : Prim}
    (h : resultRep f dsts p = .bsStartMatch) : p = .bsStartMatch := by
  cases p <;> simp_all

/-- CoreSSA primitives whose argument and result shapes are represented by
the reference machine. The compiler-only tuple reuse hint has no result effect. -/
def prim : ssa.PrimOp → Option Prim
  | .TypeTest .Float => some (.isFloat false)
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
  | .RecvTimeout => some .recvTimeout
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
    ssa.SsaInstr → (link : Link := { funIndex := none }) → Option Block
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
      let translated := resultRep f dsts.val translated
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
    let key := link.closureKey callee.mod_atom.val id.val
    let fnEntry ← link.funs callee.mod_atom.val key
    if fnEntry.signature.captures = free.val.length then
      some (operation entry (.makeFun (.local callee.mod_atom.val key fnEntry.signature.arity))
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

/-- The reference translation of an instruction never produces an extended row. -/
theorem instr_not_ext {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {op : ssa.SsaInstr} {body : ExtBlock} : instr f base entry op link ≠ some (.ext body) := by
  intro h
  cases op <;> simp only [instr, operation, arith, divide] at h <;> (repeat' split at h)
  all_goals first
    | (simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h; done)
    | (simp_all; done)
    | (obtain ⟨kind, _, h⟩ := Option.bind_eq_some_iff.mp h
       cases kind <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h)
    | (simp only [Option.bind_eq_some_iff] at h
       obtain ⟨kind, _, h⟩ := h
       cases kind <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h)

theorem instr_bsEnsureAtLeast_bool {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {dsts args : alloc.vec.Vec ssa.ValId}
    {dst context : ssa.ValId} {bits : U64} {unit : U32}
    (destinations : dsts.val = [dst]) (arguments : args.val = [context]) :
    instr f base entry (.Prim dsts (.BsEnsureAtLeast bits unit) args none) link =
      some (.prim ⟨.bsEnsureAtLeast bits.val unit.val (boxedFor f [dst]), [operand entry context],
        [slot entry dst], none⟩) := by
  simp [instr, prim, destinations, arguments, continuation]

/-- The integer read admitted by the bitstring unroll recognizer uses unit
one. Its flags use the BEAM field encoding, with native order little-endian
on the supported compiler targets. -/
def unrollIntegerRead (flags : U32) : Prim :=
  let endian := if flags.val.testBit 1 || flags.val.testBit 4 then Endian.little else Endian.big
  .bsGetInteger 1 endian (flags.val.testBit 2)

def unrollInstr (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (instruction : ssa.SsaInstr) (link : Link := { funIndex := none }) : Option Block :=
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
    (localEntry : ssa.FuncId → Option Nat) : ssa.SsaTerm → (link : Link := { funIndex := none }) → Option Term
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
  -- Value id 0 is reserved and reads as no value (`Operand.read`), so this row is stuck: the
  -- terminator has no successor, and the source semantics is undefined there.
  | .Unreachable, _ => some (.ret (.param 0))
  | _, _ => none

def block (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (b : ssa.SsaBlock) (link : Link := { funIndex := none }) :
    Option (List Block) := do
  let body ← b.instrs.val.mapM fun i => instr f base entry i link
  let last ← term f base entry localEntry b.term link
  return body ++ [.control last]

/-- Translate a function at a supplied module-local base PC. The resolver
contains only functions in that module. An unsupported instruction, missing
target, or wrong edge arity fails the translation. -/
def function (f : ssa.SsaFunction) (base : Nat)
    (localEntry : ssa.FuncId → Option Nat) (link : Link := { funIndex := none }) : Option (Array Block) := do
  let entry ← f.blocks.val.head?
  let blocks ← f.blocks.val.mapM fun b => block f base entry.params.val localEntry b link
  return blocks.flatten.toArray

private theorem mapM_some_mem {α β : Type} {g : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM g = some ys) : ∀ y ∈ ys, ∃ x ∈ xs, g x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | cons x xs ih =>
    simp only [List.mapM_cons] at h
    cases hx : g x with
    | none => simp [hx] at h
    | some y0 =>
      cases hxs : List.mapM g xs with
      | none => simp [hx, hxs] at h
      | some ys' =>
        simp only [hx, hxs, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨x', hx', hg⟩ := ih hxs y hy
          exact ⟨x', List.mem_cons_of_mem _ hx', hg⟩

/-- A translated block has no extended rows. -/
theorem block_not_ext {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {b : ssa.SsaBlock} {link : Link} {rows : List Block}
    (lowered : block f base entry localEntry b link = some rows) :
    ∀ row ∈ rows, ∀ body, row ≠ .ext body := by
  intro row member body same
  subst same
  unfold block at lowered
  cases hbody : List.mapM (fun i => instr f base entry i link) b.instrs.val with
  | none => simp [hbody] at lowered
  | some body' =>
    cases hlast : term f base entry localEntry b.term link with
    | none => simp [hbody, hlast] at lowered
    | some last =>
      simp only [hbody, hlast, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at lowered
      subst lowered
      rcases List.mem_append.mp member with inBody | inLast
      · obtain ⟨i, _, translated⟩ := mapM_some_mem hbody _ inBody
        exact instr_not_ext translated
      · simp at inLast

/-- A translated function has no extended rows. -/
theorem function_not_ext {f : ssa.SsaFunction} {base : Nat} {localEntry : ssa.FuncId → Option Nat}
    {link : Link} {compiled : Array Block} (lowered : function f base localEntry link = some compiled) :
    ∀ row ∈ compiled, ∀ body, row ≠ .ext body := by
  intro row member body same
  unfold function at lowered
  cases hentry : f.blocks.val.head? with
  | none => simp [hentry] at lowered
  | some entry =>
    cases hblocks : List.mapM (fun b => block f base entry.params.val localEntry b link) f.blocks.val with
    | none => simp [hentry, hblocks] at lowered
    | some blocks =>
      simp only [hentry, hblocks, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq] at lowered
      subst lowered
      simp only [List.mem_toArray, List.mem_flatten] at member
      obtain ⟨rows, rowsMember, rowMember⟩ := member
      obtain ⟨b, _, translated⟩ := mapM_some_mem hblocks _ rowsMember
      exact block_not_ext translated row rowMember body same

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

/-- The function a closure key names: with a FunT index table, the function whose FunT index it
is; without one, the function with that `FuncId`. -/
def closureFunction (p : ssa.SsaProgram) (funIndex : Option FunIndexTable) (m key : Nat) : Nat :=
  match funIndex with
  | none => key
  | some table =>
    ((p.functions.val.find? fun f => f.mod_atom.val = m ∧ (table m f.id.val).map Prod.fst = some key).map
      (·.id.val)).getD p.functions.val.length

/-- The closure table, keyed as `MakeFun` names closures: by FunT index, with the FunT's capture
count, when `funIndex` is given (the module's FunT, outside `SsaProgram`), so every lambda the FunT
lists has an entry; empty without the table (fail-closed, `FUNINDEX-TOP`). -/
private def closureEntries (p : ssa.SsaProgram) (funIndex : Option FunIndexTable) :
    FunEntries :=
  fun m key => do
    -- Fail-closed (`FUNINDEX-TOP`): without the FunT index table no closure has its runtime
    -- identity, so the table is empty and every `MakeFun` / closure call is refused.
    let some table := funIndex | none
    let index := closureFunction p funIndex m key
    let f ← p.functions.val[index]?
    if f.id.val ≠ index ∨ f.mod_atom.val ≠ m then none else
    let (_, n) ← table m index
    if n > f.param_types.val.length then none else
    match f.conv with
    | .UnboxedWorker => none
    | .Boxed => do
      let pc ← findEntry (moduleLayout p m) f.id
      return ⟨pc, ⟨f.param_types.val.length - n, n⟩⟩

def programLink (p : ssa.SsaProgram) (funIndex : Option FunIndexTable) : Link :=
  let literals := literalTable p
  ⟨callee p, exportId p, closureEntries p funIndex, fun id => literals[id]?.join, funIndex⟩

/-- Without a FunT index table the closure key is the `FuncId`; the closure table is then empty (fail-closed, `FUNINDEX-TOP`), so no `MakeFun` translates. -/
@[simp] theorem programLink_closureKey (p : ssa.SsaProgram) (m id : Nat) :
    (programLink (funIndex := none) p).closureKey m id = id := rfl

@[simp] theorem programLink_funIndex (p : ssa.SsaProgram) : (programLink (funIndex := none) p).funIndex = none := rfl

/-- The callee, export and literal lookups of the link do not read the FunT index table (only the
closure table and key do): with a table they are the table-less link's. -/
theorem programLink_callee_table (p : ssa.SsaProgram) (t : Option FunIndexTable) (id : ssa.FuncId) :
    (programLink p t).callee id = (programLink (funIndex := none) p).callee id := rfl

theorem programLink_exportId_table (p : ssa.SsaProgram) (t : Option FunIndexTable) (m n a : Nat) :
    (programLink p t).exportId m n a = (programLink (funIndex := none) p).exportId m n a := rfl

theorem programLink_literal_table (p : ssa.SsaProgram) (t : Option FunIndexTable) (id : Nat) :
    (programLink p t).literal id = (programLink (funIndex := none) p).literal id := rfl

/-- A value that is not a raw machine word (`.i64` / `.f64`): the shape of every literal. -/
abbrev NotRaw (v : FullVal) : Prop := v.NotRaw

private theorem literalNode_ne_i64 {records : List ssa.SsaRecordDef}
    {earlier : Array (Option FullVal)} {node : ssa.LitNode} {n : Int64} :
    literalNode records earlier node ≠ some (.i64 n) := by
  cases node <;> simp only [literalNode] <;> (try split) <;> simp [Option.bind_eq_some_iff]

private theorem literalNode_ne_f64 {records : List ssa.SsaRecordDef}
    {earlier : Array (Option FullVal)} {node : ssa.LitNode} {b : UInt64} :
    literalNode records earlier node ≠ some (.f64 b) := by
  cases node <;> simp only [literalNode] <;> (try split) <;> simp [Option.bind_eq_some_iff]

/-- Every decoded literal is `NotRaw`. -/
theorem literalTable_notRaw (p : ssa.SsaProgram) {i : Nat} {v : FullVal}
    (found : (literalTable p)[i]? = some (some v)) : NotRaw v := by
  have keep : ∀ (nodes : List ssa.LitNode) (values : Array (Option FullVal)),
      (∀ (i : Nat) (v : FullVal), values[i]? = some (some v) → NotRaw v) →
      ∀ (i : Nat) (v : FullVal), (nodes.foldl (fun es node => es.push (literalNode p.records.val es node)) values)[i]? =
        some (some v) → NotRaw v := by
    intro nodes
    induction nodes with
    | nil => intro values known; simpa using known
    | cons node rest ih =>
      intro values known
      apply ih
      intro i v hv
      rw [Array.getElem?_push] at hv
      split at hv
      · have single := Option.some.inj hv
        exact ⟨fun n hn => literalNode_ne_i64 (hn ▸ single),
          fun b hb => literalNode_ne_f64 (hb ▸ single)⟩
      · exact known i v hv
  exact keep _ _ (by simp) i v found

/-- The program link's literals are `NotRaw`. -/
theorem programLink_literal_notRaw (p : ssa.SsaProgram) {i : Nat} {v : FullVal}
    (found : (programLink (funIndex := none) p).literal i = some v) : NotRaw v := by
  simp only [programLink, Option.join_eq_some_iff] at found
  exact literalTable_notRaw p found

/-- `ConstLiteral` lowers, for a `Term` destination, to a `move` of the linked literal. -/
theorem instr_literal_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst : ssa.ValId} {id : U32} {link : Link} {actual : Block}
    (h : instr f base entry (.ConstLiteral dst id) link = some actual) :
    f.val_types.val[dst.val]? = some .Term ∧ ∃ v, link.literal id.val = some v ∧
      actual = .prim ⟨.move, [.constant v], [slot entry dst], none⟩ := by
  simp only [instr, Option.bind_eq_bind] at h
  cases hvt : valueType f dst <;> simp only [hvt] at h
  · cases h
  · rename_i ty
    cases ty with
    | Term =>
      cases hlit : link.literal id.val <;> simp only [hlit, Option.bind_none, Option.bind_some,
        Option.pure_def, Option.some.injEq] at h
      · cases h
      · exact ⟨hvt, _, rfl, h.symm⟩
    | _ => simp at h

theorem programLink_exportId (p : ssa.SsaProgram) (m n a : Nat) :
    (programLink (funIndex := none) p).exportId m n a =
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
    ∃ pc, (programLink (funIndex := none) p).callee id = some (f, pc) := by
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
    (translated : instr f base entry (.ConstLiteral dst id) (programLink (funIndex := none) p) = some code) :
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

/-- `ConstSmall` into an `I64` destination is a `move` of the raw integer. -/
theorem instr_i64_small {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst : ssa.ValId} {integer : I64} {link : Link}
    (typed : f.val_types.val[dst.val]? = some .I64) :
    instr f base entry (.ConstSmall dst integer) link =
      some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt integer.val))], [slot entry dst], none⟩) := by
  simp [instr, smallValue, valueType, typed, operation]

/-- `ConstFloatBits` lowers to a `move` of the boxed float for a `Term` destination and of the
raw float for an `F64` one. -/
theorem instr_floatBits_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst : ssa.ValId} {bits : U64} {link : Link} {actual : Block}
    (h : instr f base entry (.ConstFloatBits dst bits) link = some actual) :
    (f.val_types.val[dst.val]? = some .Term ∧ actual =
        .prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [slot entry dst], none⟩) ∨
      (f.val_types.val[dst.val]? = some .F64 ∧ actual =
        .prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [slot entry dst], none⟩) := by
  simp only [instr] at h
  unfold valueType at h
  split at h
  · rename_i hd
    exact .inl ⟨hd, (Option.some.inj h).symm⟩
  · rename_i hd
    exact .inr ⟨hd, (Option.some.inj h).symm⟩
  · cases h

/-- An integer comparison lowers to the primitive `intComparison` selects for the destination's
type. -/
theorem instr_cmp_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst lhs rhs : ssa.ValId} {equality : Bool} {link : Link} {actual : Block}
    (h : instr f base entry (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) link =
      some actual) :
    ∃ op, intComparison equality f.val_types.val[dst.val]? = some op ∧
      actual = .prim ⟨op, [operand entry lhs, operand entry rhs], [slot entry dst], none⟩ := by
  cases equality <;> simp only [instr, Bool.false_eq_true, ↓reduceIte] at h <;> split at h
  all_goals first
    | (solve | cases h)
    | (obtain ⟨op, hop, built⟩ := Option.map_eq_some_iff.mp h
       exact ⟨op, hop, built.symm⟩)

/-- `IntDiv` / `IntRem` lower to the boxed primitive for a `Term` destination and the raw one
for an `I64` destination. -/
theorem instr_divide_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst lhs rhs : ssa.ValId} {fail : ssa.BlockId} {rem : Bool} {link : Link} {actual : Block}
    (h : instr f base entry (if rem then .IntRem dst lhs rhs fail else .IntDiv dst lhs rhs fail)
      link = some actual) :
    ∃ raw exit, actual = .prim ⟨if rem then Prim.intRem raw else Prim.intDiv raw,
        [operand entry lhs, operand entry rhs], [slot entry dst], exit⟩ ∧
      f.val_types.val[dst.val]? = some (if raw then .I64 else .Term) := by
  have h' : divide f base entry rem dst lhs rhs fail = some actual := by
    cases rem <;> exact h
  simp only [divide] at h'
  split at h'
  all_goals first
    | (obtain ⟨raw, hraw, rest⟩ := Option.bind_eq_some_iff.mp h'
       cases Option.some.inj hraw
       obtain ⟨exit, _, built⟩ := Option.bind_eq_some_iff.mp rest
       exact ⟨_, exit, (Option.some.inj built).symm, by simpa [valueType] using ‹valueType f dst = _›⟩)
    | (obtain ⟨raw, hraw, _⟩ := Option.bind_eq_some_iff.mp h'
       cases hraw)

/-- A direct call to a function of the caller's own module never goes through the export
table: it is `callDirect` (boxed callee) or `callWorker` (unboxed worker). -/
theorem directCall_import_remote {caller : Nat} {entry : List ssa.ValId} {link : Link}
    {id : ssa.FuncId} {args : List ssa.ValId} {mode : CallMode} {m n : Nat}
    {operands : List Operand} {mode' : CallMode}
    (h : directCall caller entry link id args mode = some (.callImport m n operands mode')) :
    ∃ g pc, link.callee id = some (g, pc) ∧ g.mod_atom.val ≠ caller := by
  unfold directCall at h
  obtain ⟨⟨g, pc⟩, found, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨g, pc, found, fun same => ?_⟩
  dsimp only at h
  cases hconv : g.conv <;> rw [hconv] at h <;> dsimp only at h <;> (repeat' split at h) <;>
    simp_all [Option.bind_eq_some_iff]

/-- `directCall` produces a native call, a worker call or an import. -/
theorem directCall_shape {caller : Nat} {entry : List ssa.ValId} {link : Link}
    {id : ssa.FuncId} {args : List ssa.ValId} {mode : CallMode} {t : Term}
    (h : directCall caller entry link id args mode = some t) :
    (∃ pc ops, t = .callDirect pc ops mode) ∨ (∃ pc reps ops, t = .callWorker pc reps ops mode) ∨
      (∃ m n ops, t = .callImport m n ops mode) := by
  unfold directCall at h
  obtain ⟨⟨g, pc⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (solve | cases h)
    | (cases Option.some.inj h
       first
         | exact .inl ⟨_, _, rfl⟩
         | exact .inr (.inr ⟨_, _, _, rfl⟩))
    | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
       cases Option.some.inj h
       exact .inr (.inl ⟨_, _, _, rfl⟩))

/-- Only call rows lower to call terms: every other control row is a reduction check. -/
theorem instr_control_noncall {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {ins : ssa.SsaInstr} {t : Term}
    (h : instr f base entry ins link = some (.control t))
    (notDirect : ∀ ds c xs fl, ins ≠ .CallDirect ds c xs fl)
    (notBif : ∀ d m n xs fl, ins ≠ .CallBif d m n xs fl)
    (notApply : ∀ d m n xs fl, ins ≠ .CallApply d m n xs fl)
    (notFun : ∀ d g xs fl, ins ≠ .CallFun d g xs fl)
    (notPrimBif : ∀ ds b m n xs fl, ins ≠ .Prim ds (.Bif b m n) xs fl) :
    ∃ c, t = .checkReductions c := by
  cases ins
  case CallDirect => exact absurd rfl (notDirect _ _ _ _)
  case CallBif => exact absurd rfl (notBif _ _ _ _ _)
  case CallApply => exact absurd rfl (notApply _ _ _ _ _)
  case CallFun => exact absurd rfl (notFun _ _ _ _)
  case Prim ds op xs fl =>
    cases op
    case Bif b m n => exact absurd rfl (notPrimBif _ _ _ _ _ _)
    all_goals
      simp only [instr] at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
  case ConstLiteral =>
    obtain ⟨_, _, _, h'⟩ := instr_literal_shape h
    cases h'
  all_goals simp only [instr, operation, arith, divide] at h
  all_goals first
    | exact ⟨_, (Block.control.inj (Option.some.inj h)).symm⟩
    | (repeat' split at h) <;> simp_all [Option.bind_eq_some_iff, Option.map_eq_some_iff]

/-- A lowered terminator returning many values is a source `Return`. -/
theorem term_retMany {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {source : ssa.SsaTerm} {ops : List Operand}
    (h : term f base entry localEntry source link = some (.retMany ops)) :
    ∃ vs, source = .Return vs ∧ ops = vs.val.map (operand entry) := by
  cases source
  case Return vs => exact ⟨vs, rfl, (Term.retMany.inj (Option.some.inj h)).symm⟩
  case TailCallDirect c xs =>
    simp only [term] at h
    split at h
    · rcases directCall_shape h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
  all_goals simp only [term] at h
  all_goals first
    | (solve | cases h)
    | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
       first
         | (solve | cases h)
         | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; cases h))

/-- A lowered terminator returning one register is a source `Unreachable`. -/
theorem term_ret {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {source : ssa.SsaTerm} {op : Operand}
    (h : term f base entry localEntry source link = some (.ret op)) : source = .Unreachable := by
  cases source
  case Unreachable => rfl
  case TailCallDirect c xs =>
    simp only [term] at h
    split at h
    · rcases directCall_shape h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
  all_goals simp only [term] at h
  all_goals first
    | (solve | cases h)
    | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
       first
         | (solve | cases h)
         | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; cases h))

/-- `CallDirect` without an exception edge lowers to the control block of `directCall`. -/
theorem instr_callDirect {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {dsts args : alloc.vec.Vec ssa.ValId} {id : ssa.FuncId} {fail : Option ssa.BlockId} {actual : Block}
    (h : instr f base entry (.CallDirect dsts id args fail) link = some actual) :
    fail = none ∧ ∃ t, actual = .control t ∧
      directCall f.mod_atom.val entry link id args.val (.keepMany (dsts.val.map (slot entry))) = some t := by
  cases fail with
  | some _ => cases h
  | none =>
    obtain ⟨t, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, t, rfl, found⟩

/-- A lowered `CallDirect` is a native call, a worker call or an import. -/
theorem instr_callDirect_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {dsts args : alloc.vec.Vec ssa.ValId} {id : ssa.FuncId} {fail : Option ssa.BlockId}
    {t : Term} (h : instr f base entry (.CallDirect dsts id args fail) link = some (.control t)) :
    (∃ pc ops md, t = .callDirect pc ops md) ∨ (∃ pc reps ops md, t = .callWorker pc reps ops md) ∨
      ∃ m n ops md, t = .callImport m n ops md := by
  obtain ⟨_, t', ht, call⟩ := instr_callDirect h
  cases Block.control.inj ht
  rcases directCall_shape call with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
  · exact .inr (.inr ⟨_, _, _, _, rfl⟩)

/-- A `CallDirect` lowered to an import calls a function of another module. -/
theorem instr_callDirect_import {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {dsts args : alloc.vec.Vec ssa.ValId} {id : ssa.FuncId} {fail : Option ssa.BlockId}
    {m n : Nat} {ops : List Operand} {md : CallMode}
    (h : instr f base entry (.CallDirect dsts id args fail) link = some (.control (.callImport m n ops md))) :
    ∃ g pc, link.callee id = some (g, pc) ∧ g.mod_atom.val ≠ f.mod_atom.val := by
  obtain ⟨_, t', ht, call⟩ := instr_callDirect h
  cases Block.control.inj ht
  exact directCall_import_remote call

/-- A `TailCallDirect` terminator, for a linked callee, lowers to `directCall` in tail mode. -/
theorem term_tailCallDirect {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {id : ssa.FuncId}
    {args : alloc.vec.Vec ssa.ValId} {g : ssa.SsaFunction} {pc : Nat} {t : Term}
    (found : link.callee id = some (g, pc))
    (h : term f base entry localEntry (.TailCallDirect id args) link = some t) :
    directCall f.mod_atom.val entry link id args.val .tail = some t := by
  simpa only [term, found] using h

/-- A lowered `TailCallDirect` is a native call, a worker call or an import. -/
theorem term_tailCallDirect_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {id : ssa.FuncId}
    {args : alloc.vec.Vec ssa.ValId} {t : Term}
    (h : term f base entry localEntry (.TailCallDirect id args) link = some t) :
    (∃ pc ops md, t = .callDirect pc ops md) ∨ (∃ pc reps ops md, t = .callWorker pc reps ops md) ∨
      ∃ m n ops md, t = .callImport m n ops md := by
  simp only [term] at h
  split at h
  · rcases directCall_shape h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact .inl ⟨_, _, _, rfl⟩
    · exact .inr (.inl ⟨_, _, _, _, rfl⟩)
    · exact .inr (.inr ⟨_, _, _, _, rfl⟩)
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨_, _, _, rfl⟩

/-- A `TailCallDirect` lowered to an import calls a function of another module. -/
theorem term_tailCallDirect_import {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {id : ssa.FuncId}
    {args : alloc.vec.Vec ssa.ValId} {m n : Nat} {ops : List Operand} {md : CallMode}
    (h : term f base entry localEntry (.TailCallDirect id args) link = some (.callImport m n ops md)) :
    ∃ g pc, link.callee id = some (g, pc) ∧ g.mod_atom.val ≠ f.mod_atom.val := by
  simp only [term] at h
  split at h
  · exact directCall_import_remote h
  · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    cases h

private def moduleCode (p : ssa.SsaProgram) (link : Link) (modAtom : Nat) :
    Option (Nat × Array Block) := do
  let layout := moduleLayout p modAtom
  let members ← layout.mapM fun (f, base) => function f base (fun _ => none) link
  return (modAtom, members.foldl (· ++ ·) #[])

/-- Translate all functions in the supported fragment with module-local pc
spaces. The external resolver supplies BIFs and declarations outside this
closed-world program. -/
def program (p : ssa.SsaProgram) (external : Exports)
    (funIndex : Option FunIndexTable) : Option Program := do
  let modules := (p.functions.val.map (·.mod_atom.val)).eraseDups
  let link := programLink p funIndex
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
    (built : program (funIndex := none) p external = some code) :
    code.atomTable = p.atom_table.val ∧ code.funs = (programLink (funIndex := none) p).funs := by
  let rows := (p.functions.val.map (·.mod_atom.val)).eraseDups
  change (do
    let runs ← rows.mapM (moduleCode p (programLink (funIndex := none) p))
    some { blocks := fun m => (runs.lookup m).getD #[]
           atomTable := p.atom_table.val
           funs := (programLink (funIndex := none) p).funs
           exports := fun m n a =>
             match (programLink (funIndex := none) p).exportId m n a with
             | some id => ((findEntry (moduleLayout p m) id).map Export.function).getD .undefined
             | none => external m n a }) = some code at built
  cases encoded : rows.mapM (moduleCode p (programLink (funIndex := none) p)) with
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
    (translated : instr f base entry (.ConstLiteral dst id) (programLink (funIndex := none) p) = some body)
    (placed : (code.blocks state.currentModule)[state.frame.point.pc]? =
      instr f base entry (.ConstLiteral dst id) (programLink (funIndex := none) p)) :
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
    by_cases raw : isI64 f dst = true
    · simp only [raw, if_true, Option.isNone] at eval ⊢
      simp only [execPrim, read, eval, Prim.eval_wrapI64_of_checked eval]
    · simp only [raw, Bool.false_eq_true, if_false] at eval ⊢
      have boxed := Prim.eval_boxed_of_fixnumChecked eval
      cases op <;> simp only [I64Op.boxedPrim] at boxed <;> simp only [execPrim, read, eval, boxed]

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
        | ext body => exact execExt_congr runtime s body exports funEntries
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

/-- A raw I64 arithmetic row lowers to `wrapI64` without an exit and to `checkedI64` with one. -/
theorem arith_i64_op {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {op : I64Op}
    {dst lhs rhs : ssa.ValId} {fail : Option ssa.BlockId} {pb : PrimBlock}
    (i64 : f.val_types.val[dst.val]? = some .I64)
    (lowered : arith f base entry op dst lhs rhs fail = some (.prim pb)) :
    pb.op = if fail.isNone then .wrapI64 op else .checkedI64 op := by
  have isRaw : isI64 f dst = true := by simp [isI64, valueType, i64]
  unfold arith at lowered
  cases exit : continuation f base fail with
  | none => simp [exit] at lowered
  | some exitPc =>
    simp only [exit, isRaw, if_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq, operation] at lowered
    cases lowered
    rfl

/-- A boxed arithmetic row (non-`I64` destination) lowers to the boxed primitive, or to the
fixnum fast path when it has a failure edge. -/
theorem arith_boxed_op {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {op : I64Op}
    {dst lhs rhs : ssa.ValId} {fail : Option ssa.BlockId} {pb : PrimBlock}
    (notI64 : f.val_types.val[dst.val]? ≠ some .I64)
    (lowered : arith f base entry op dst lhs rhs fail = some (.prim pb)) :
    pb.op = .add ∨ pb.op = .sub ∨ pb.op = .mul ∨ ∃ o, pb.op = .fixnumChecked o := by
  have notRaw : isI64 f dst = false := by
    unfold isI64 valueType
    split <;> simp_all
  unfold arith at lowered
  cases exit : continuation f base fail with
  | none => simp [exit] at lowered
  | some exitPc =>
    simp only [exit, notRaw, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq, operation] at lowered
    cases lowered
    cases fail <;> cases op <;> simp

/-- `instr` on a raw I64 `Add` / `Sub` / `Mul` row: the counter-row form used by unroll. -/
theorem instr_i64_arith_op {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst lhs rhs : ssa.ValId} {fail : Option ssa.BlockId} {link : Link} {pb : PrimBlock}
    (i64 : f.val_types.val[dst.val]? = some .I64) :
    (instr f base entry (.Add dst lhs rhs fail) link = some (.prim pb) →
      pb.op = if fail.isNone then .wrapI64 .add else .checkedI64 .add) ∧
    (instr f base entry (.Sub dst lhs rhs fail) link = some (.prim pb) →
      pb.op = if fail.isNone then .wrapI64 .sub else .checkedI64 .sub) ∧
    (instr f base entry (.Mul dst lhs rhs fail) link = some (.prim pb) →
      pb.op = if fail.isNone then .wrapI64 .mul else .checkedI64 .mul) :=
  ⟨fun h => arith_i64_op i64 h, fun h => arith_i64_op i64 h, fun h => arith_i64_op i64 h⟩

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
      · dsimp only at hcc; (repeat' split at hcc) <;> cases hcc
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
        · dsimp only at hcc; (repeat' split at hcc) <;> cases hcc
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
          · dsimp only at hst
            have hst := resultRep_bsStartMatch hst
            subst hst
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
        cases hf : link.funs callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) <;> simp only [hf, Option.bind_none, Option.bind_some] at h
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

/-- Structural result of replacing a single function `p.functions[fi]` (`before → after`) with
unchanged signature/module/capture-counts in `CoreToFullSsa.program p external = some source`
vs `CoreToFullSsa.program q external = some target`. -/
structure ProgramReplaceInfo (p q : ssa.SsaProgram) (fi : Usize) (before after : ssa.SsaFunction)
    (external : Exports) (source target : Program) where
  baseBefore : Nat
  arrS : Array Block
  arrT : Array Block
  funcS : function before baseBefore (fun _ => none) (programLink (funIndex := none) p) = some arrS
  funcT : function after baseBefore (fun _ => none) (programLink (funIndex := none) q) = some arrT
  placedS : ∀ off (hoff : off < arrS.size),
    (source.blocks before.mod_atom.val)[baseBefore + off]? = some (arrS[off]'hoff)
  placedT : ∀ off (hoff : off < arrT.size),
    (target.blocks before.mod_atom.val)[baseBefore + off]? = some (arrT[off]'hoff)
  calleeRel : ∀ id fS pcS, (programLink (funIndex := none) p).callee id = some (fS, pcS) →
    (id.val = fi.val ∧ fS = before ∧ pcS = baseBefore ∧
      (programLink (funIndex := none) q).callee id = some (after, baseBefore)) ∨
    (id.val ≠ fi.val ∧
      (fS.mod_atom.val = before.mod_atom.val → pcS < baseBefore ∨ baseBefore + arrS.size ≤ pcS) ∧
      (programLink (funIndex := none) q).callee id = some (fS,
        if fS.mod_atom.val = before.mod_atom.val then
          if pcS < baseBefore then pcS else baseBefore + arrT.size + (pcS - (baseBefore + arrS.size))
        else pcS))
  calleeNone : ∀ id, (programLink (funIndex := none) p).callee id = none → (programLink (funIndex := none) q).callee id = none
  exportIdEq : ∀ m n a, (programLink (funIndex := none) q).exportId m n a = (programLink (funIndex := none) p).exportId m n a
  literalEq : ∀ id, (programLink (funIndex := none) q).literal id = (programLink (funIndex := none) p).literal id
  exportsEqExternal : ∀ m n a, (programLink (funIndex := none) p).exportId m n a = none →
    source.exports m n a = external m n a ∧ target.exports m n a = external m n a
  exportsInternal : ∀ m n a id, (programLink (funIndex := none) p).exportId m n a = some id →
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
  funsTables : source.funs = (programLink (funIndex := none) p).funs ∧ target.funs = (programLink (funIndex := none) q).funs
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
      function g baseS (fun _ => none) (programLink (funIndex := none) p) = some arrG_S ∧
      function g baseT (fun _ => none) (programLink (funIndex := none) q) = some arrG_T ∧
      (source.blocks m)[pcS]? = some (arrG_S[off]'(hsize.symm ▸ hoff)) ∧
      (target.blocks m)[pcT]? = some (arrG_T[off]'hoff)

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
      cases h2 : link.funs callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) with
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

namespace Internal
export CoreToFullSsa (continuation valueType isI64 smallValue arith divide
  placeFunctions moduleLayout findEntry exportId callee captureCounts closureEntries moduleCode)
end Internal

end BeamcProofs.Opt.Extracted.CoreToFullSsa
