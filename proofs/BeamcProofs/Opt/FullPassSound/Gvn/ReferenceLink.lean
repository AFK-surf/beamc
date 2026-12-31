import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePaths
import BeamcProofs.Opt.FullPassSound.Gvn.Scan
import BeamcProofs.ScalarEval
import BeamcProofs.Opt.Extracted.CoreToFullSsaLink

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted
open Extracted.CoreToFullSsa (blockPc)

-- The reference bridge keeps its lowering helpers private.
local elab "coreLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

private abbrev moduleCodeImpl := coreLowering% moduleCode
private abbrev moduleLayout := coreLowering% moduleLayout
private abbrev findEntry := coreLowering% findEntry
private abbrev placeFunctions := coreLowering% placeFunctions

private def referenceMemberCode (core : ssa.SsaProgram) :
    ssa.SsaFunction × Nat → Option (Array Block) :=
  fun (f, base) => CoreToFullSsa.function f base (fun _ => none) (CoreToFullSsa.programLink (funIndex := none) core)

private abbrev referenceModuleCode (core : ssa.SsaProgram) (m : Nat) :=
  moduleCodeImpl core (CoreToFullSsa.programLink (funIndex := none) core) m

private theorem reference_program_module {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {m : Nat}
    (run : CoreToFullSsa.program (funIndex := none) core externals = some program)
    (known : m ∈ core.functions.val.map (·.mod_atom.val)) :
    referenceModuleCode core m = some (m, program.blocks m) :=
  CoreToFullSsa.programWith_module (member := CoreToFullSsa.referenceMember) run known

private theorem reference_blocks_fold_pc (blocks : List ssa.SsaBlock) (start : Nat) :
    blocks.foldl (fun pc b => pc + b.instrs.val.length + 1) start =
      start + (instructionCount blocks + blocks.length) := by
  induction blocks generalizing start with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.foldl_cons, ih, List.length_cons, instructionCount, List.map_cons, List.sum_cons]
    omega

private theorem reference_member_width {f : ssa.SsaFunction} {base : Nat} {core : ssa.SsaProgram}
    {blocks : Array Block}
    (run : referenceMemberCode core (f, base) = some blocks) :
    blockPc f base f.blocks.val.length = base + blocks.size := by
  cases entry : f.blocks.val.head? with
  | none => simp [referenceMemberCode, CoreToFullSsa.function, entry] at run
  | some first =>
    have size := lowered_function_size entry
      (show CoreToFullSsa.function f base (fun _ => none) (CoreToFullSsa.programLink (funIndex := none) core) =
        some blocks from run)
    unfold blockPc
    rw [List.take_length, reference_blocks_fold_pc, size]

/-- Read the reference code for a specific function placement through
the actual array returned by the module linker. -/
theorem linked_reference_function_at {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (run : CoreToFullSsa.program (funIndex := none) core externals = some program)
    (member : f ∈ core.functions.val)
    (located : (f, base) ∈ moduleLayout core f.mod_atom.val) :
    ∃ code : ReferenceFunctionCode program f base,
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink (funIndex := none) core := by
  obtain ⟨body, lowered, codeRead⟩ := CoreToFullSsa.programWith_function_at
    CoreToFullSsa.referenceMember_sized (member := CoreToFullSsa.referenceMember) run member located
  cases found : f.blocks.val.head? with
  | none => simp [CoreToFullSsa.referenceMember, CoreToFullSsa.function, found] at lowered
  | some entry =>
    exact ⟨⟨body, entry, fun _ => none, CoreToFullSsa.programLink (funIndex := none) core, found, lowered, codeRead⟩, rfl, rfl⟩

/-- Successful whole-program reference lowering places every source function
at a concrete location in the same module code read by the runtime. -/
theorem linked_reference_function {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {f : ssa.SsaFunction}
    (run : CoreToFullSsa.program (funIndex := none) core externals = some program)
    (member : f ∈ core.functions.val) :
    ∃ (base : Nat) (code : ReferenceFunctionCode program f base),
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink (funIndex := none) core := by
  obtain ⟨base, placed⟩ := CoreToFullSsa.exists_module_function_at member
  obtain ⟨code, resolve, link⟩ := linked_reference_function_at run member placed
  exact ⟨base, code, resolve, link⟩

private abbrev operationImpl := coreLowering% operation
private abbrev continuationImpl := coreLowering% continuation
private abbrev smallValueImpl := coreLowering% smallValue
private abbrev valueTypeImpl := coreLowering% valueType
private abbrev isI64Impl := coreLowering% isI64

/-- Each register read by the reference primitive comes from a verifier operand. -/
def ReadsVerifierOperands (source : ssa.SsaInstr) (entry : List ssa.ValId) (args : List Operand) : Prop :=
  ∀ {values : alloc.vec.Vec ssa.ValId},
    ssa.verify.instr_uses source (alloc.vec.Vec.new ssa.ValId) = Result.ok values →
    ∀ slot ∈ args.flatMap operandSlots,
      ∃ id ∈ values.val, slot = CoreToFullSsa.slot entry id

private theorem constant_reads {source : ssa.SsaInstr} {entry : List ssa.ValId} {value : FullVal} :
    ReadsVerifierOperands source entry [.constant value] := by
  intro _ _ slot used
  simp [operandSlots] at used

private theorem unary_reads {source : ssa.SsaInstr} {entry : List ssa.ValId} {argument : ssa.ValId}
    (collected : ssa.verify.instr_uses source (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) argument) :
    ReadsVerifierOperands source entry [CoreToFullSsa.operand entry argument] := by
  intro _ actual slot seen
  rw [collected] at actual
  have values := BeamcProofs.Ssa.push_ok _ _ _ actual
  simp only [CoreToFullSsa.operand, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    operandSlots, List.mem_singleton] at seen
  exact ⟨argument, by simp [values], seen⟩

private theorem binary_reads {source : ssa.SsaInstr} {entry : List ssa.ValId} {left right : ssa.ValId}
    (collected : ssa.verify.instr_uses source (alloc.vec.Vec.new ssa.ValId) =
      (do
        let values ← alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) left
        alloc.vec.Vec.push values right)) :
    ReadsVerifierOperands source entry [CoreToFullSsa.operand entry left, CoreToFullSsa.operand entry right] := by
  intro _ actual slot seen
  rw [collected, BeamcProofs.Ssa.bind_eq_ok] at actual
  obtain ⟨_, initial, final⟩ := actual
  have values := BeamcProofs.Ssa.push_ok _ _ _ final
  rw [BeamcProofs.Ssa.push_ok _ _ _ initial] at values
  simp only [CoreToFullSsa.operand, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    operandSlots, List.singleton_append, List.mem_cons, List.mem_nil_iff, or_false] at seen
  rcases seen with first | second
  · exact ⟨left, by simp [values], first⟩
  · exact ⟨right, by simp [values], second⟩

private def KeyedReferenceResult (source : ssa.SsaInstr) (entry : List ssa.ValId)
    (actual : Block) : Prop :=
  ∃ (body : PrimBlock) (dst : ssa.ValId),
    actual = .prim body ∧ body.op.valueNumberable = true ∧
      body.replacements = [CoreToFullSsa.slot entry dst] ∧
      opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) =
        alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst ∧
      verifierDestinations source = [dst] ∧ ReadsVerifierOperands source entry body.args

private theorem primitive_body_from_continuation {source : ssa.SsaInstr}
    {entry : List ssa.ValId} {op : Prim} {dst : ssa.ValId} {operands : List Operand}
    {exit : Option (Option Nat)} {actual : Block}
    (numberable : op.valueNumberable = true)
    (defined : opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst)
    (destination : verifierDestinations source = [dst])
    (reads : ReadsVerifierOperands source entry operands)
    (lowered : Option.bind exit (fun stop => some (operationImpl entry op dst operands stop)) =
      some actual) : KeyedReferenceResult source entry actual := by
  cases found : exit with
  | none => rw [found] at lowered; cases lowered
  | some stop =>
    rw [found] at lowered
    change some (operationImpl entry op dst operands stop) = some actual at lowered
    cases Option.some.inj lowered
    exact ⟨_, dst, rfl, numberable, rfl, defined, destination, reads⟩

private theorem primitive_body_arithmetic {f : ssa.SsaFunction} {base : Nat}
    {source : ssa.SsaInstr} {entry : List ssa.ValId} {op : I64Op}
    {dst lhs rhs : ssa.ValId} {failure : Option ssa.BlockId} {actual : Block}
    (defined : opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst)
    (destination : verifierDestinations source = [dst])
    (reads : ReadsVerifierOperands source entry [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs])
    (lowered : (do
      let exit ← continuationImpl f base failure
      let translated := if isI64Impl f dst then (if failure.isNone then .wrapI64 op else .checkedI64 op) else
        if failure.isNone then
          match op with
          | .add => .add
          | .sub => .sub
          | .mul => .mul
        else .fixnumChecked op
      some (operationImpl entry translated dst [CoreToFullSsa.operand entry lhs,
        CoreToFullSsa.operand entry rhs] exit)) = some actual) :
    KeyedReferenceResult source entry actual := by
  apply primitive_body_from_continuation ?_ defined destination reads lowered
  split
  · split <;> rfl
  · split
    · cases op <;> rfl
    · rfl

private theorem primitive_body_division {f : ssa.SsaFunction} {base : Nat}
    {source : ssa.SsaInstr} {entry : List ssa.ValId} {remainder : Bool}
    {dst lhs rhs : ssa.ValId} {failure : ssa.BlockId} {actual : Block}
    (defined : opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst)
    (destination : verifierDestinations source = [dst])
    (reads : ReadsVerifierOperands source entry [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs])
    (lowered : (do
      let raw ← match valueTypeImpl f dst, valueTypeImpl f lhs, valueTypeImpl f rhs with
        | some .Term, some .Term, some .Term => some false
        | some .I64, some .I64, some .I64 => some true
        | _, _, _ => none
      let exit ← continuationImpl f base (some failure)
      let translated := if remainder then Prim.intRem raw else Prim.intDiv raw
      some (operationImpl entry translated dst [CoreToFullSsa.operand entry lhs,
        CoreToFullSsa.operand entry rhs] exit)) = some actual) :
    KeyedReferenceResult source entry actual := by
  dsimp only at lowered
  split at lowered
  · apply primitive_body_from_continuation ?_ defined destination reads lowered
    cases remainder <;> rfl
  · apply primitive_body_from_continuation ?_ defined destination reads lowered
    cases remainder <;> rfl
  · cases lowered

/-- A source GVN expression lowers to one deterministic primitive with the
single result assigned by the original CoreSSA instruction. -/
theorem lowered_keyed_result {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {source : ssa.SsaInstr} {actual : Block}
    {tag : Std.U8}
    (keyed : (keyOperands source).map Prod.fst = some tag)
    (lowered : CoreToFullSsa.instr f base entry source link = some actual) :
    ∃ (body : PrimBlock) (dst : ssa.ValId),
      actual = .prim body ∧ body.op.valueNumberable = true ∧
        body.replacements = [CoreToFullSsa.slot entry dst] ∧
        opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) =
          alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst ∧
        verifierDestinations source = [dst] ∧ ReadsVerifierOperands source entry body.args := by
  change KeyedReferenceResult source entry actual
  cases source <;> simp only [keyOperands, Option.map_some, Option.map_none] at keyed
  all_goals try (change none = some tag at keyed; cases keyed)
  all_goals simp only [CoreToFullSsa.instr] at lowered
  all_goals try
    cases Option.some.inj lowered
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
    first | exact constant_reads | exact unary_reads rfl
  case ConstSmall dst n =>
    change (do
      let value ← smallValueImpl f dst n.val
      some (operationImpl entry .move dst [.constant value] none)) = some actual at lowered
    cases found : smallValueImpl f dst n.val with
    | none => rw [found] at lowered; cases lowered
    | some value =>
      rw [found] at lowered
      change some (operationImpl entry .move dst [.constant value] none) = some actual at lowered
      cases Option.some.inj lowered
      exact ⟨_, dst, rfl, rfl, rfl, rfl, rfl, constant_reads⟩
  case ConstLiteral dst id =>
    change (do
      let ty ← valueTypeImpl f dst
      match ty with
      | .Term => do
        let value ← link.literal id.val
        some (operationImpl entry .move dst [.constant value] none)
      | _ => none) = some actual at lowered
    cases typed : valueTypeImpl f dst with
    | none => rw [typed] at lowered; cases lowered
    | some ty =>
      rw [typed] at lowered
      cases ty <;> try (change (none : Option Block) = some actual at lowered; cases lowered)
      change (do
        let value ← link.literal id.val
        some (operationImpl entry .move dst [.constant value] none)) = some actual at lowered
      cases found : link.literal id.val with
      | none => rw [found] at lowered; cases lowered
      | some value =>
        rw [found] at lowered
        change some (operationImpl entry .move dst [.constant value] none) = some actual at lowered
        cases Option.some.inj lowered
        exact ⟨_, dst, rfl, rfl, rfl, rfl, rfl, constant_reads⟩
  case ConstFloatBits dst bits =>
    split at lowered
    · cases Option.some.inj lowered; exact ⟨_, dst, rfl, rfl, rfl, rfl, rfl, constant_reads⟩
    · cases Option.some.inj lowered; exact ⟨_, dst, rfl, rfl, rfl, rfl, rfl, constant_reads⟩
    · cases lowered
  case UnboxI64 =>
    exact primitive_body_from_continuation rfl rfl rfl (unary_reads rfl) lowered
  case Add =>
    exact primitive_body_arithmetic (op := .add) rfl rfl (binary_reads rfl) lowered
  case Sub =>
    exact primitive_body_arithmetic (op := .sub) rfl rfl (binary_reads rfl) lowered
  case Mul =>
    exact primitive_body_arithmetic (op := .mul) rfl rfl (binary_reads rfl) lowered
  case IntDiv =>
    exact primitive_body_division (remainder := false) rfl rfl (binary_reads rfl) lowered
  case IntRem =>
    exact primitive_body_division (remainder := true) rfl rfl (binary_reads rfl) lowered
  case CmpEq =>
    split at lowered
    · obtain ⟨_, selected, rfl⟩ := Option.map_eq_some_iff.mp lowered
      exact ⟨_, _, rfl, CoreToFullSsa.intComparison_numberable selected, rfl, rfl, rfl, binary_reads rfl⟩
    · cases lowered
  case CmpLt =>
    split at lowered
    · obtain ⟨_, selected, rfl⟩ := Option.map_eq_some_iff.mp lowered
      exact ⟨_, _, rfl, CoreToFullSsa.intComparison_numberable selected, rfl, rfl, rfl, binary_reads rfl⟩
    · cases lowered
  case Prim dsts op args fail =>
    cases hdsts : dsts.val with
    | nil => cases op <;> cases fail <;> simp [hdsts] at keyed
    | cons dst drest =>
      cases drest with
      | cons _ _ => cases op <;> cases fail <;> simp [hdsts] at keyed
      | nil =>
        cases hargs : args.val with
        | nil => cases op <;> cases fail <;> simp [hdsts, hargs] at keyed
        | cons arg arest =>
          cases arest with
          | cons _ _ => cases op <;> cases fail <;> simp [hdsts, hargs] at keyed
          | nil =>
            have hdefs : opt.ir.instr_defs (.Prim dsts op args fail) (alloc.vec.Vec.new ssa.ValId) =
                alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst := by
              simpa only [opt.ir.instr_defs] using push_all_singleton hdsts
            have hvdest : verifierDestinations (.Prim dsts op args fail) = [dst] := hdsts
            have hreads : ReadsVerifierOperands (.Prim dsts op args fail) entry
                [CoreToFullSsa.operand entry arg] := by
              intro values actual s seen
              have hle : (alloc.vec.Vec.new ssa.ValId).length + args.deref.length ≤ Usize.max := by
                simp [alloc.vec.Vec.new, alloc.vec.Vec.deref]
              have hcl : ∀ (l : List ssa.ValId) (hl : l = [arg]),
                  List.clone ssa.ValId.Insts.CoreCloneClone.clone l =
                    Result.ok ⟨[arg], by simp [hl]⟩ := by
                rintro _ rfl
                unfold List.clone
                have hnil : List.mapM_with_length ssa.ValId.Insts.CoreCloneClone.clone
                    ([] : List ssa.ValId) = Result.ok ⟨[], rfl⟩ := rfl
                have ha : ssa.ValId.Insts.CoreCloneClone.clone arg = Result.ok arg := rfl
                simp only [List.mapM_with_length, pure, Pure.pure, bind_tc_eq, hnil, ha, bind_ok]
              have hclone := hcl args.deref.val ((BeamcProofs.Ssa.deref_val _).trans hargs)
              simp only [ssa.verify.instr_uses, ssa.verify.extend_vals, alloc.vec.Vec.extend_from_slice, hle, ↓reduceDIte,
                bind_tc_eq, hclone, bind_ok] at actual
              have hval : values.val = [arg] := by
                have := Result.ok_injective actual
                rw [← this]
                simp [alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.val]
              simp only [CoreToFullSsa.operand, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, operandSlots, List.mem_singleton] at seen
              exact ⟨arg, by simp [hval], seen⟩
            cases op with
            | TypeTest tt =>
              cases fail with
              | some _ => simp at keyed
              | none =>
                cases tt <;> simp only [CoreToFullSsa.prim] at lowered
                all_goals try (change none = some actual at lowered; cases lowered)
                change (do
                  let exit ← continuationImpl f base none
                  pure (Block.prim (PrimBlock.mk (CoreToFullSsa.resultRep f dsts.val (.isFloat true))
                    (args.val.map (CoreToFullSsa.operand entry))
                    (dsts.val.map (CoreToFullSsa.slot entry)) exit))) =
                  some actual at lowered
                simp only [hdsts, hargs, CoreToFullSsa.resultRep, continuationImpl,
                  Option.bind_some, List.map_cons, List.map_nil] at lowered
                cases Option.some.inj lowered
                exact ⟨_, dst, rfl, rfl, rfl, hdefs, hvdest, hreads⟩
            | TestArity _ =>
              cases fail with
              | some _ => simp at keyed
              | none =>
                simp only [CoreToFullSsa.prim] at lowered
                change none = some actual at lowered; cases lowered
            | FloatUnbox =>
              cases fail with
              | some _ => simp at keyed
              | none =>
                change (do
                  let exit ← continuationImpl f base none
                  pure (Block.prim (PrimBlock.mk (CoreToFullSsa.resultRep f dsts.val .floatUnbox)
                    (args.val.map (CoreToFullSsa.operand entry))
                    (dsts.val.map (CoreToFullSsa.slot entry)) exit))) =
                  some actual at lowered
                simp only [hdsts, hargs, CoreToFullSsa.resultRep, continuationImpl,
                  Option.bind_some, List.map_cons, List.map_nil] at lowered
                cases Option.some.inj lowered
                exact ⟨_, dst, rfl, rfl, rfl, hdefs, hvdest, hreads⟩
            | FloatFromTerm =>
              change (do
                let exit ← continuationImpl f base fail
                pure (Block.prim (PrimBlock.mk (CoreToFullSsa.resultRep f dsts.val .floatFromTerm)
                  (args.val.map (CoreToFullSsa.operand entry))
                  (dsts.val.map (CoreToFullSsa.slot entry)) exit))) =
                some actual at lowered
              simp only [hdsts, hargs, CoreToFullSsa.resultRep,
                List.map_cons, List.map_nil] at lowered
              cases hcont : continuationImpl f base fail with
              | none => rw [hcont] at lowered; cases lowered
              | some stop =>
                rw [hcont] at lowered
                cases Option.some.inj lowered
                exact ⟨_, dst, rfl, rfl, rfl, hdefs, hvdest, hreads⟩
            | _ => cases fail <;> simp at keyed

theorem single_destination_injective (first second : ssa.ValId)
    (same : alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) first =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) second) : first = second := by
  let empty := alloc.vec.Vec.new ssa.ValId
  have bound : empty.val.length < Usize.max := by
    have sufficient := usize_max_ge
    rw [UScalar.max_USize_eq] at sufficient
    change 0 < Usize.max
    omega
  obtain ⟨firstVec, firstAt, firstContents⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec empty first bound)
  obtain ⟨secondVec, secondAt, secondContents⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec empty second bound)
  have vectors := Result.ok_injective (firstAt.symm.trans (same.trans secondAt))
  have contents := congrArg alloc.vec.Vec.val vectors
  rw [firstContents, secondContents] at contents
  exact (List.cons.inj contents).1

private def typeFromKey (tag : Nat) : Option ssa.ValType :=
  match tag with
  | 0 => some .Term
  | 1 => some .I64
  | 2 => some .F64
  | 3 => some .Bool
  | 4 => some .RawHeapPtr
  | _ => none

private def isRawKeyType : Option ssa.ValType → Bool
  | some .I64 => true
  | _ => false

/-- Raw arithmetic without an overflow exit wraps; with an exit it is checked.
`Term` arithmetic without an exit is the full Erlang operation; with an exit it
is the fixnum fast path. The key's `c` field records the exit (`gvn.rs`
`exit_code`). -/
private def selectedArithmetic (ty : Option ssa.ValType) (exitFree : Bool) (op : I64Op) : Prim :=
  if isRawKeyType ty then (if exitFree then .wrapI64 op else .checkedI64 op) else
    if exitFree then
      match op with
      | .add => .add
      | .sub => .sub
      | .mul => .mul
    else .fixnumChecked op

private def keySmallValue (ty : Option ssa.ValType) (value : Int) : Option FullVal :=
  match ty with
  | some .Term => some (.int value)
  | some .I64 => some (.i64 (Int64.ofInt value))
  | some .Bool =>
    if value = 0 then some (.bool false) else if value = 1 then some (.bool true) else none
  | _ => none

/-- The original key determines the primitive and the canonical order of its
operands. The definition and failure addresses are carried by the source instruction. -/
def keyExpression (entry : List ssa.ValId) (link : CoreToFullSsa.Link) (key : opt.gvn.Key) :
    Option (Prim × List Operand) :=
  let ty := typeFromKey key.ty.val
  let left := CoreToFullSsa.operand entry (UScalar.cast .U32 key.a)
  let right := CoreToFullSsa.operand entry (UScalar.cast .U32 key.b)
  let binaryArgs := [left, right]
  let literal := fun value : FullVal => (Prim.move, [Operand.constant value])
  match key.op.val with
  | 1 => (keySmallValue ty (UScalar.hcast .I64 key.a).val).map literal
  | 2 => some (literal (.atom key.a.val))
  | 3 => some (literal .nil)
  | 4 =>
    match ty with
    | some .Term => some (literal (.floatBits (UInt64.ofNat key.a.val)))
    | some .F64 => some (literal (.f64 (UInt64.ofNat key.a.val)))
    | _ => none
  | 6 => some (.unboxI64, [left])
  | 7 => some (selectedArithmetic ty (key.c.val == 0) .add, binaryArgs)
  | 8 => some (selectedArithmetic ty (key.c.val == 0) .sub, binaryArgs)
  | 9 => some (selectedArithmetic ty (key.c.val == 0) .mul, binaryArgs)
  | 10 => some (.intDiv (isRawKeyType ty), binaryArgs)
  | 11 => some (.intRem (isRawKeyType ty), binaryArgs)
  | 12 => (CoreToFullSsa.intComparison true ty).map (·, binaryArgs)
  | 13 => (CoreToFullSsa.intComparison false ty).map (·, binaryArgs)
  | 14 => some (.tupleGet key.b.val, [left])
  | 15 => some (.consHead, [left])
  | 16 => some (.consTail, [left])
  | 17 => (link.literal key.a.val).map literal
  | 18 =>
    if key.b.val = 2 then
      some (.isFloat (match ty with | some .Bool => false | _ => true), [left])
    else none
  | 20 => some (.floatUnbox, [left])
  | 21 => some (.floatFromTerm, [left])
  | _ => none

/-- Only the operations whose production key orders its inputs may reverse the
reference operand order. -/
def keyArgumentsAgree (op : Prim) (actual canonical : List Operand) : Prop :=
  actual = canonical ∨
    ∃ left right, actual = [left, right] ∧ canonical = [right, left] ∧
      op ∈ [Prim.add, .mul, .checkedI64 .add, .checkedI64 .mul, .cmpI64Eq, .cmpI64EqTerm,
        .wrapI64 .add, .wrapI64 .mul, .fixnumChecked .add, .fixnumChecked .mul]

private theorem widen_back (id : Std.U32) : UScalar.cast .U32 (UScalar.cast .U64 id) = id := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  have widened : (UScalar.cast .U64 id).val = id.val := by simp
  rw [widened]
  exact Nat.mod_eq_of_lt (show id.val < 2 ^ 32 from id.bv.isLt)

private theorem key_signed_back (value : Std.I64) : UScalar.hcast .I64 (IScalar.hcast .U64 value) = value := by
  apply IScalar.eq_of_val_eq
  change (BitVec.zeroExtend 64 (BitVec.signExtend 64 value.bv)).toInt = value.bv.toInt
  rw [BitVec.signExtend_eq, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]

open Aeneas.Std.Result

private theorem type_from_checked_key {f : ssa.SsaFunction} {dst : ssa.ValId} {ty : Std.U8}
    (checked : opt.gvn.tc f.val_types.deref dst = ok ty) :
    typeFromKey ty.val = valueTypeImpl f dst := by
  unfold opt.gvn.tc at checked
  simp only [lift, bind_ok] at checked
  rw [BeamcProofs.Ssa.bind_eq_ok] at checked
  obtain ⟨readType, indexed, code⟩ := checked
  obtain ⟨inside, readAt⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ indexed
  have found : f.val_types.val[dst.val]? = some readType := by
    simpa only [BeamcProofs.Ssa.cast_usize, BeamcProofs.Ssa.deref_val] using
      (List.getElem?_eq_getElem inside).trans (congrArg some readAt.symm)
  change typeFromKey ty.val = f.val_types.val[dst.val]?
  rw [found]
  cases readType <;> cases Result.ok_injective code <;> rfl

def ExpressionMatches (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (key : opt.gvn.Key) (body : PrimBlock) : Prop :=
  ∃ canonical, keyExpression entry link key = some (body.op, canonical) ∧
    keyArgumentsAgree body.op body.args canonical

private theorem key_recipe_direct {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {key : opt.gvn.Key} {op : Prim} {args : List Operand} {body : PrimBlock}
    (chosen : keyExpression entry link key = some (op, args))
    (atOperator : body.op = op) (atOperands : body.args = args) :
    ExpressionMatches entry link key body :=
  ⟨args, atOperator.symm ▸ chosen, .inl atOperands⟩

private theorem key_recipe_primitive {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {key : opt.gvn.Key} {op : Prim} {args canonical : List Operand} {body : PrimBlock}
    {dst : ssa.ValId} {exit : Option (Option Nat)}
    (chosen : keyExpression entry link key = some (op, canonical))
    (agreement : keyArgumentsAgree op args canonical)
    (lowered : Option.bind exit (fun stop => some (operationImpl entry op dst args stop)) =
      some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  cases found : exit with
  | none => rw [found] at lowered; cases lowered
  | some stop =>
    rw [found] at lowered
    change some (Block.prim ⟨op, args, [CoreToFullSsa.slot entry dst], stop⟩) = some (Block.prim body) at lowered
    cases Block.prim.inj (Option.some.inj lowered)
    exact ⟨canonical, chosen, agreement⟩

private theorem keyPayload {f : ssa.SsaFunction} {source : ssa.SsaInstr}
    {key : opt.gvn.Key} {dst : ssa.ValId} {tag : Std.U8} {left right : Std.U64}
    (actual : opt.gvn.key_of f.val_types.deref source = ok (some (key, dst)))
    (shape : keyOperands source = some (tag, left, right)) :
    key.op = tag ∧ key.a = left ∧ key.b = right := by
  have payload := Option.some.inj ((production_key_components actual).1.symm.trans shape)
  exact ⟨congrArg Prod.fst payload, congrArg (fun triple => triple.2.1) payload,
    congrArg (fun triple => triple.2.2) payload⟩

private theorem keyType {f : ssa.SsaFunction} {source : ssa.SsaInstr}
    {key : opt.gvn.Key} {dst : ssa.ValId}
    (actual : opt.gvn.key_of f.val_types.deref source = ok (some (key, dst))) :
    typeFromKey key.ty.val = valueTypeImpl f dst :=
  type_from_checked_key (production_key_components actual).2

private theorem atom_key_matches {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst named : ssa.ValId} {symbol : Std.U32} {key : opt.gvn.Key}
    {link : CoreToFullSsa.Link} {body : PrimBlock}
    (actual : opt.gvn.key_of f.val_types.deref (.ConstAtom dst symbol) = ok (some (key, named)))
    (lowered : CoreToFullSsa.instr f base entry (.ConstAtom dst symbol) link = some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  obtain ⟨tag, low, _⟩ := keyPayload actual rfl
  change some (Block.prim ⟨.move, [.constant (.atom symbol.val)], [CoreToFullSsa.slot entry dst], none⟩) =
    some (Block.prim body) at lowered
  cases Block.prim.inj (Option.some.inj lowered)
  apply key_recipe_direct _ rfl rfl
  simp [keyExpression, tag, low]

private theorem nil_key_matches {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst named : ssa.ValId} {key : opt.gvn.Key} {link : CoreToFullSsa.Link} {body : PrimBlock}
    (actual : opt.gvn.key_of f.val_types.deref (.ConstNil dst) = ok (some (key, named)))
    (lowered : CoreToFullSsa.instr f base entry (.ConstNil dst) link = some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  obtain ⟨tag, _, _⟩ := keyPayload actual rfl
  change some (Block.prim ⟨.move, [.constant .nil], [CoreToFullSsa.slot entry dst], none⟩) = some (Block.prim body) at lowered
  cases Block.prim.inj (Option.some.inj lowered)
  exact key_recipe_direct (by simp [keyExpression, tag]) rfl rfl

private theorem literal_key_matches {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst named : ssa.ValId} {index : Std.U32} {key : opt.gvn.Key}
    {link : CoreToFullSsa.Link} {body : PrimBlock}
    (actual : opt.gvn.key_of f.val_types.deref (.ConstLiteral dst index) = ok (some (key, named)))
    (lowered : CoreToFullSsa.instr f base entry (.ConstLiteral dst index) link = some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  obtain ⟨tag, low, _⟩ := keyPayload actual rfl
  change (do
    let ty ← valueTypeImpl f dst
    match ty with
    | .Term => do
      let value ← link.literal index.val
      some (operationImpl entry .move dst [.constant value] none)
    | _ => none) = some (Block.prim body) at lowered
  cases typed : valueTypeImpl f dst with
  | none => rw [typed] at lowered; cases lowered
  | some ty =>
    rw [typed] at lowered
    cases ty <;> try (change (none : Option Block) = some (Block.prim body) at lowered; cases lowered)
    change (do
      let value ← link.literal index.val
      some (operationImpl entry .move dst [.constant value] none)) = some (Block.prim body) at lowered
    cases found : link.literal index.val with
    | none => rw [found] at lowered; cases lowered
    | some value =>
      rw [found] at lowered
      change some (Block.prim ⟨.move, [.constant value], [CoreToFullSsa.slot entry dst], none⟩) = some (Block.prim body) at lowered
      cases Block.prim.inj (Option.some.inj lowered)
      exact key_recipe_direct (by simp [keyExpression, tag, low, found]) rfl rfl

private theorem key_result_type_at {f : ssa.SsaFunction} {source : ssa.SsaInstr}
    {key : opt.gvn.Key} {named dst : ssa.ValId}
    (actual : opt.gvn.key_of f.val_types.deref source = ok (some (key, named)))
    (declared : opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst) :
    typeFromKey key.ty.val = valueTypeImpl f dst := by
  have equal : named = dst := single_destination_injective _ _
    ((production_key_destination actual).symm.trans declared)
  simpa only [equal] using keyType actual

private theorem small_key_matches {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst named : ssa.ValId} {value : Std.I64} {key : opt.gvn.Key}
    {link : CoreToFullSsa.Link} {body : PrimBlock}
    (actual : opt.gvn.key_of f.val_types.deref (.ConstSmall dst value) = ok (some (key, named)))
    (lowered : CoreToFullSsa.instr f base entry (.ConstSmall dst value) link = some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  obtain ⟨tag, low, _⟩ := keyPayload actual rfl
  have representation := key_result_type_at actual rfl
  change (do
    let value ← smallValueImpl f dst value.val
    some (operationImpl entry .move dst [.constant value] none)) = some (Block.prim body) at lowered
  cases found : smallValueImpl f dst value.val with
  | none => rw [found] at lowered; cases lowered
  | some constant =>
    rw [found] at lowered
    change some (Block.prim ⟨.move, [.constant constant], [CoreToFullSsa.slot entry dst], none⟩) =
      some (Block.prim body) at lowered
    cases Block.prim.inj (Option.some.inj lowered)
    apply key_recipe_direct _ rfl rfl
    simp only [keyExpression, tag, low, UScalar.ofNatCore_val_eq, key_signed_back, representation]
    change (smallValueImpl f dst value.val).map _ = _
    rw [found]
    rfl

private theorem float_key_matches {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst named : ssa.ValId} {bits : Std.U64} {key : opt.gvn.Key}
    {link : CoreToFullSsa.Link} {body : PrimBlock}
    (actual : opt.gvn.key_of f.val_types.deref (.ConstFloatBits dst bits) = ok (some (key, named)))
    (lowered : CoreToFullSsa.instr f base entry (.ConstFloatBits dst bits) link = some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  obtain ⟨tag, low, _⟩ := keyPayload actual rfl
  have representation := key_result_type_at actual rfl
  change (match valueTypeImpl f dst with
    | some .Term => some (operationImpl entry .move dst [.constant (.floatBits (UInt64.ofNat bits.val))] none)
    | some .F64 => some (operationImpl entry .move dst [.constant (.f64 (UInt64.ofNat bits.val))] none)
    | _ => none) = some (Block.prim body) at lowered
  split at lowered
  · rename_i typed
    cases Block.prim.inj (Option.some.inj lowered)
    exact key_recipe_direct (by simp [keyExpression, tag, low, representation, typed]) rfl rfl
  · rename_i typed
    cases Block.prim.inj (Option.some.inj lowered)
    exact key_recipe_direct (by simp [keyExpression, tag, low, representation, typed]) rfl rfl
  · cases lowered

private theorem unbox_key_matches {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst named src : ssa.ValId} {failure : ssa.BlockId} {key : opt.gvn.Key}
    {link : CoreToFullSsa.Link} {body : PrimBlock}
    (actual : opt.gvn.key_of f.val_types.deref (.UnboxI64 dst src failure) = ok (some (key, named)))
    (lowered : CoreToFullSsa.instr f base entry (.UnboxI64 dst src failure) link = some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  obtain ⟨tag, low, _⟩ := keyPayload actual rfl
  exact key_recipe_primitive (by simp [keyExpression, tag, low, widen_back])
    (.inl rfl) lowered

private theorem split_ordered_payload {key : opt.gvn.Key} {tag : Std.U8} {left right : ssa.ValId}
    (fields : some (tag, if left ≤ right then (UScalar.cast .U64 left, UScalar.cast .U64 right)
        else (UScalar.cast .U64 right, UScalar.cast .U64 left)) = some (key.op, key.a, key.b)) :
    key.op = tag ∧
      ((key.a = UScalar.cast .U64 left ∧ key.b = UScalar.cast .U64 right) ∨
       (key.a = UScalar.cast .U64 right ∧ key.b = UScalar.cast .U64 left)) := by
  have payload := Option.some.inj fields.symm
  refine ⟨congrArg Prod.fst payload, ?_⟩
  have values := congrArg Prod.snd payload
  by_cases ascending : left ≤ right
  · rw [ite_eq_left ascending] at values
    exact .inl (Prod.mk.inj values)
  · rw [ite_eq_right ascending] at values
    exact .inr (Prod.mk.inj values)

private theorem cmp_eq_key_matches {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst named left right : ssa.ValId} {key : opt.gvn.Key}
    {link : CoreToFullSsa.Link} {body : PrimBlock}
    (actual : opt.gvn.key_of f.val_types.deref (.CmpEq dst left right) = ok (some (key, named)))
    (lowered : CoreToFullSsa.instr f base entry (.CmpEq dst left right) link = some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  have fields := (production_key_components actual).1
  have typed := key_result_type_at actual (dst := dst) rfl
  obtain ⟨tag, order⟩ := split_ordered_payload (left := left) (right := right) (tag := 12#u8) fields
  simp only [CoreToFullSsa.instr] at lowered
  split at lowered
  · cases kind : valueTypeImpl f dst with
    | none => simp [kind, CoreToFullSsa.intComparison] at lowered
    | some ty =>
      cases ty <;> simp only [kind, CoreToFullSsa.intComparison, ite_true,
        Option.map_some, Option.map_none, reduceCtorEq] at lowered
      all_goals
        cases Block.prim.inj (Option.some.inj lowered)
        rcases order with ⟨low, high⟩ | ⟨low, high⟩
        · exact key_recipe_direct
            (by simp [keyExpression, tag, low, high, widen_back, typed, kind, CoreToFullSsa.intComparison]) rfl rfl
        · refine ⟨[CoreToFullSsa.operand entry right, CoreToFullSsa.operand entry left], ?_, ?_⟩
          · simp [keyExpression, tag, low, high, widen_back, typed, kind, CoreToFullSsa.intComparison]
          · exact .inr ⟨_, _, rfl, rfl, by simp⟩
  · cases lowered

/-- The key of raw arithmetic records its overflow exit (`gvn.rs` `exit_code`):
`c = 0` exactly when the instruction has no exit, so it lowers to `wrapI64`. -/
private theorem arithmetic_key_exit_code {tys : Slice ssa.ValType} {key : opt.gvn.Key}
    {named : ssa.ValId} {failure : Option ssa.BlockId} {source : ssa.SsaInstr}
    (actual : opt.gvn.key_of tys source = ok (some (key, named)))
    (exit : keyExit source = Extracted.Gvn.exitCode failure) :
    (key.c.val == 0) = failure.isNone := by
  have code := (production_key_exit actual).trans exit
  rw [code]
  cases failure <;> simp [Extracted.Gvn.exitCode]

private theorem arithmetic_key_matches {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {source : ssa.SsaInstr} {key : opt.gvn.Key} {named dst left right : ssa.ValId}
    {link : CoreToFullSsa.Link} {body : PrimBlock} {op : I64Op} {failure : Option ssa.BlockId}
    (actual : opt.gvn.key_of f.val_types.deref source = ok (some (key, named)))
    (declared : opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst)
    (tag : key.op = match op with | .add => 7#u8 | .sub => 8#u8 | .mul => 9#u8)
    (actualOrder :
      (key.a = UScalar.cast .U64 left ∧ key.b = UScalar.cast .U64 right) ∨
      (op ≠ .sub ∧ key.a = UScalar.cast .U64 right ∧ key.b = UScalar.cast .U64 left))
    (lowered : (do
      let exit ← continuationImpl f base failure
      some (operationImpl entry (selectedArithmetic (valueTypeImpl f dst) failure.isNone op) dst
        [CoreToFullSsa.operand entry left, CoreToFullSsa.operand entry right] exit)) =
      some (Block.prim body))
    (exitCode : (key.c.val == 0) = failure.isNone) :
    ExpressionMatches entry link key body := by
  have typed := key_result_type_at actual declared
  rcases actualOrder with ⟨low, high⟩ | ⟨canSwap, low, high⟩
  · apply key_recipe_primitive _ (.inl rfl) lowered
    cases op <;> simp [keyExpression, tag, low, high, widen_back, typed, exitCode]
  · refine key_recipe_primitive (canonical := [CoreToFullSsa.operand entry right,
      CoreToFullSsa.operand entry left]) ?_ (.inr ⟨_, _, rfl, rfl, ?_⟩) lowered
    · cases op <;> simp [keyExpression, tag, low, high, widen_back, typed, exitCode]
    · cases op
      · unfold selectedArithmetic
        cases isRawKeyType (valueTypeImpl f dst) <;> cases failure.isNone <;> simp
      · exact False.elim (canSwap rfl)
      · unfold selectedArithmetic
        cases isRawKeyType (valueTypeImpl f dst) <;> cases failure.isNone <;> simp

private theorem division_key_matches {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {source : ssa.SsaInstr} {key : opt.gvn.Key} {named dst left right : ssa.ValId}
    {link : CoreToFullSsa.Link} {body : PrimBlock} {remainder : Bool} {failure : ssa.BlockId}
    (actual : opt.gvn.key_of f.val_types.deref source = ok (some (key, named)))
    (declared : opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) =
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst)
    (tag : key.op = if remainder then 11#u8 else 10#u8)
    (low : key.a = UScalar.cast .U64 left) (high : key.b = UScalar.cast .U64 right)
    (lowered : (do
      let raw ← match valueTypeImpl f dst, valueTypeImpl f left, valueTypeImpl f right with
        | some .Term, some .Term, some .Term => some false
        | some .I64, some .I64, some .I64 => some true
        | _, _, _ => none
      let exit ← continuationImpl f base (some failure)
      let op := if remainder then Prim.intRem raw else Prim.intDiv raw
      some (operationImpl entry op dst [CoreToFullSsa.operand entry left,
        CoreToFullSsa.operand entry right] exit)) = some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  have typed := key_result_type_at actual declared
  dsimp only at lowered
  split at lowered
  · apply key_recipe_primitive _ (.inl rfl) lowered
    have resultType : valueTypeImpl f dst = some ssa.ValType.Term := by assumption
    cases remainder <;> simp [keyExpression, tag, low, high, widen_back, typed, resultType, isRawKeyType]
  · apply key_recipe_primitive _ (.inl rfl) lowered
    have resultType : valueTypeImpl f dst = some ssa.ValType.I64 := by assumption
    cases remainder <;> simp [keyExpression, tag, low, high, widen_back, typed, resultType, isRawKeyType]
  · cases lowered

/-- Successful reference lowering executes the recipe encoded by the production
key, up to the same operand ordering used by the Rust scan. -/
theorem lowered_key_expression {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {source : ssa.SsaInstr} {key : opt.gvn.Key} {named : ssa.ValId}
    {link : CoreToFullSsa.Link} {body : PrimBlock}
    (actual : opt.gvn.key_of f.val_types.deref source = ok (some (key, named)))
    (lowered : CoreToFullSsa.instr f base entry source link = some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  have fields := (production_key_components actual).1
  cases source
  all_goals try (change none = some (key.op, key.a, key.b) at fields; cases fields)
  case ConstSmall => exact small_key_matches actual lowered
  case ConstAtom => exact atom_key_matches actual lowered
  case ConstNil => exact nil_key_matches actual lowered
  case ConstLiteral => exact literal_key_matches actual lowered
  case ConstFloatBits => exact float_key_matches actual lowered
  case UnboxI64 => exact unbox_key_matches actual lowered
  case CmpEq => exact cmp_eq_key_matches actual lowered
  case Add dst left right failure =>
    obtain ⟨tag, order⟩ := split_ordered_payload (left := left) (right := right) (tag := 7#u8) fields
    exact arithmetic_key_matches (op := .add) actual rfl tag
      (order.imp id (fun swapped => ⟨fun different => I64Op.noConfusion different, swapped⟩)) lowered
      (arithmetic_key_exit_code actual rfl)
  case Sub dst left right failure =>
    obtain ⟨tag, low, high⟩ := keyPayload actual rfl
    exact arithmetic_key_matches (op := .sub) actual rfl tag (.inl ⟨low, high⟩) lowered
      (arithmetic_key_exit_code actual rfl)
  case Mul dst left right failure =>
    obtain ⟨tag, order⟩ := split_ordered_payload (left := left) (right := right) (tag := 9#u8) fields
    exact arithmetic_key_matches (op := .mul) actual rfl tag
      (order.imp id (fun swapped => ⟨fun different => I64Op.noConfusion different, swapped⟩)) lowered
      (arithmetic_key_exit_code actual rfl)
  case IntDiv dst left right failure =>
    obtain ⟨tag, low, high⟩ := keyPayload actual rfl
    exact division_key_matches (remainder := false) actual rfl tag low high lowered
  case IntRem dst left right failure =>
    obtain ⟨tag, low, high⟩ := keyPayload actual rfl
    exact division_key_matches (remainder := true) actual rfl tag low high lowered
  case CmpLt dst left right =>
    obtain ⟨tag, low, high⟩ := keyPayload actual rfl
    have typed := key_result_type_at actual (dst := dst) rfl
    simp only [CoreToFullSsa.instr] at lowered
    split at lowered
    · cases kind : CoreToFullSsa.intComparison false (valueTypeImpl f dst) with
      | none => rw [kind] at lowered; cases lowered
      | some op =>
        rw [kind, Option.map_some] at lowered
        cases Block.prim.inj (Option.some.inj lowered)
        exact key_recipe_direct (by simp [keyExpression, tag, low, high, widen_back, typed, kind]) rfl rfl
    · cases lowered
  case TupleGet dst source index =>
    obtain ⟨tag, low, high⟩ := keyPayload actual rfl
    cases Block.prim.inj (Option.some.inj lowered)
    exact key_recipe_direct (by simp [keyExpression, tag, low, high, widen_back]) rfl rfl
  case ConsHead dst source =>
    obtain ⟨tag, low, _⟩ := keyPayload actual rfl
    cases Block.prim.inj (Option.some.inj lowered)
    exact key_recipe_direct (by simp [keyExpression, tag, low, widen_back]) rfl rfl
  case ConsTail dst source =>
    obtain ⟨tag, low, _⟩ := keyPayload actual rfl
    cases Block.prim.inj (Option.some.inj lowered)
    exact key_recipe_direct (by simp [keyExpression, tag, low, widen_back]) rfl rfl
  case Prim dsts op args fail =>
    cases hdsts : dsts.val with
    | nil => cases op <;> cases fail <;> simp [keyOperands, hdsts] at fields
    | cons dst drest =>
      cases drest with
      | cons _ _ => cases op <;> cases fail <;> simp [keyOperands, hdsts] at fields
      | nil =>
        cases hargs : args.val with
        | nil => cases op <;> cases fail <;> simp [keyOperands, hdsts, hargs] at fields
        | cons arg arest =>
          cases arest with
          | cons _ _ => cases op <;> cases fail <;> simp [keyOperands, hdsts, hargs] at fields
          | nil =>
            cases op with
            | TypeTest tt =>
              cases fail with
              | some _ => simp [keyOperands] at fields
              | none =>
                simp only [keyOperands, hdsts, hargs, List.length_singleton, ite_true] at fields
                cases tt <;> simp only [CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
                all_goals try (change none = some (Block.prim body) at lowered; cases lowered)
                change (do
                  let exit ← continuationImpl f base none
                  pure (Block.prim (PrimBlock.mk (CoreToFullSsa.resultRep f dsts.val (.isFloat true))
                    (args.val.map (CoreToFullSsa.operand entry))
                    (dsts.val.map (CoreToFullSsa.slot entry)) exit))) =
                  some (Block.prim body) at lowered
                simp only [hdsts, hargs, CoreToFullSsa.resultRep, continuationImpl,
                  Option.bind_some, List.map_cons, List.map_nil] at lowered
                cases Block.prim.inj (Option.some.inj lowered)
                have payload := Option.some.inj fields
                have htag : key.op = 18#u8 := (congrArg Prod.fst payload).symm
                have hlow : key.a = UScalar.cast .U64 arg := (congrArg (fun p => p.2.1) payload).symm
                have hhigh : key.b = 2#u64 := (congrArg (fun p => p.2.2) payload).symm
                have hdstEq : named = dst := by
                  have hdest := production_key_destination (defs := alloc.vec.Vec.new ssa.ValId) actual
                  rw [opt.ir.instr_defs, push_all_singleton hdsts] at hdest
                  exact single_destination_injective named dst hdest.symm
                have htyped : typeFromKey key.ty.val = valueTypeImpl f dst :=
                  hdstEq ▸ type_from_checked_key (production_key_components actual).2
                exact key_recipe_direct
                  (by simp only [keyExpression, htag, hlow, hhigh, widen_back, htyped,
                        CoreToFullSsa.boxedFor, valueTypeImpl]
                      rfl) rfl rfl
            | TestArity _ =>
              cases fail with
              | some _ => simp [keyOperands] at fields
              | none =>
                simp only [CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
                change none = some (Block.prim body) at lowered; cases lowered
            | FloatUnbox =>
              cases fail with
              | some _ => simp [keyOperands] at fields
              | none =>
                simp only [keyOperands, hdsts, hargs, List.length_singleton, ite_true] at fields
                change (do
                  let exit ← continuationImpl f base none
                  pure (Block.prim (PrimBlock.mk (CoreToFullSsa.resultRep f dsts.val .floatUnbox)
                    (args.val.map (CoreToFullSsa.operand entry))
                    (dsts.val.map (CoreToFullSsa.slot entry)) exit))) =
                  some (Block.prim body) at lowered
                simp only [hdsts, hargs, CoreToFullSsa.resultRep, continuationImpl,
                  Option.bind_some, List.map_cons, List.map_nil] at lowered
                cases Block.prim.inj (Option.some.inj lowered)
                have payload := Option.some.inj fields
                have htag : key.op = 20#u8 := (congrArg Prod.fst payload).symm
                have hlow : key.a = UScalar.cast .U64 arg := (congrArg (fun p => p.2.1) payload).symm
                exact key_recipe_direct (by simp [keyExpression, htag, hlow, widen_back]) rfl rfl
            | FloatFromTerm =>
              simp only [keyOperands, hdsts, hargs, List.length_singleton, ite_true] at fields
              change (do
                let exit ← continuationImpl f base fail
                pure (Block.prim (PrimBlock.mk (CoreToFullSsa.resultRep f dsts.val .floatFromTerm)
                  (args.val.map (CoreToFullSsa.operand entry))
                  (dsts.val.map (CoreToFullSsa.slot entry)) exit))) =
                some (Block.prim body) at lowered
              simp only [hdsts, hargs, CoreToFullSsa.resultRep,
                List.map_cons, List.map_nil] at lowered
              cases hcont : continuationImpl f base fail with
              | none => rw [hcont] at lowered; cases lowered
              | some stop =>
                rw [hcont] at lowered
                cases Block.prim.inj (Option.some.inj lowered)
                have payload := Option.some.inj fields
                have htag : key.op = 21#u8 := (congrArg Prod.fst payload).symm
                have hlow : key.a = UScalar.cast .U64 arg := (congrArg (fun p => p.2.1) payload).symm
                exact key_recipe_direct (by simp [keyExpression, htag, hlow, widen_back]) rfl rfl
            | _ => cases fail <;> simp [keyOperands] at fields


private theorem boxed_swap (runtime : Runtime World) (modAtom : Nat) (process : Process World)
    (left right : FullVal) :
    Prim.eval runtime modAtom process .add [left, right] =
      Prim.eval runtime modAtom process .add [right, left] ∧
    Prim.eval runtime modAtom process .mul [left, right] =
      Prim.eval runtime modAtom process .mul [right, left] :=
  ⟨Prim.eval_add_swap runtime modAtom process left right,
    Prim.eval_mul_swap runtime modAtom process left right⟩

private theorem checked_swap (runtime : Runtime World) (modAtom : Nat) (process : Process World)
    (op : I64Op) (left right : FullVal) (commutative : op = .add ∨ op = .mul) :
    Prim.eval runtime modAtom process (.checkedI64 op) [left, right] =
      Prim.eval runtime modAtom process (.checkedI64 op) [right, left] := by
  cases left <;> cases right
  all_goals first
    | exact checked_add_mul_operand_order runtime modAtom process op _ _ commutative
    | rfl

private theorem wrap_swap (runtime : Runtime World) (modAtom : Nat) (process : Process World)
    (op : I64Op) (left right : FullVal) (commutative : op = .add ∨ op = .mul) :
    Prim.eval runtime modAtom process (.wrapI64 op) [left, right] =
      Prim.eval runtime modAtom process (.wrapI64 op) [right, left] := by
  cases left <;> cases right
  all_goals first
    | exact wrap_add_mul_operand_order runtime modAtom process op _ _ commutative
    | rfl

private theorem equality_swap (boxed : Bool) (runtime : Runtime World) (modAtom : Nat) (process : Process World)
    (left right : FullVal) :
    let op := if boxed then Prim.cmpI64EqTerm else Prim.cmpI64Eq
    Prim.eval runtime modAtom process op [left, right] =
      Prim.eval runtime modAtom process op [right, left] := by
  cases boxed <;> cases left <;> cases right
  all_goals first
    | exact raw_eq_operand_order runtime modAtom process _ _
    | rfl
    | simp [Prim.eval, BEq.comm]

/-- Evaluate a primitive only after every operand has been read. -/
def evaluateExpression (runtime : Runtime World) (modAtom : Nat) (process : Process World)
    (regs : RegFile) (expression : Prim × List Operand) : Option (PrimOutcome World) :=
  (expression.2.mapM (Operand.read regs)).map (expression.1.eval runtime modAtom process)

/-- Ordering a commutative production key preserves reference evaluation,
including absent registers, malformed operands, and checked overflow. -/
theorem evaluateExpression_keyArgumentsAgree {op : Prim} {actual canonical : List Operand}
    (agreement : keyArgumentsAgree op actual canonical)
    (runtime : Runtime World) (modAtom : Nat) (process : Process World) (regs : RegFile) :
    evaluateExpression runtime modAtom process regs (op, actual) =
      evaluateExpression runtime modAtom process regs (op, canonical) := by
  rcases agreement with rfl | ⟨left, right, rfl, rfl, sorted⟩
  · rfl
  unfold evaluateExpression
  cases l : left.read regs <;> cases r : right.read regs
  all_goals simp only [List.mapM_cons, List.mapM_nil, l, r]
  all_goals try rfl
  rename_i first second
  change some (op.eval runtime modAtom process [first, second]) =
    some (op.eval runtime modAtom process [second, first])
  apply congrArg some
  simp only [List.mem_cons, List.not_mem_nil, or_false] at sorted
  rcases sorted with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (boxed_swap runtime modAtom process _ _).1
  · exact (boxed_swap runtime modAtom process _ _).2
  · exact checked_swap runtime modAtom process .add _ _ (.inl rfl)
  · exact checked_swap runtime modAtom process .mul _ _ (.inr rfl)
  · exact equality_swap false runtime modAtom process _ _
  · exact equality_swap true runtime modAtom process _ _
  · exact wrap_swap runtime modAtom process .add _ _ (.inl rfl)
  · exact wrap_swap runtime modAtom process .mul _ _ (.inr rfl)
  · exact Prim.eval_fixnumChecked_swap runtime modAtom process (.inl rfl) _ _
  · exact Prim.eval_fixnumChecked_swap runtime modAtom process (.inr rfl) _ _

/-- Reference primitives with the same production key agree on every
register file. Their result slots and continuation addresses may differ. -/
theorem lowered_equal_keys_evaluate {f firstFn : ssa.SsaFunction} {base firstBase : Nat}
    {entry : List ssa.ValId} {first second : ssa.SsaInstr} {key : opt.gvn.Key}
    {firstId secondId : ssa.ValId} {link : CoreToFullSsa.Link} {firstBody secondBody : PrimBlock}
    (firstKey : opt.gvn.key_of firstFn.val_types.deref first = ok (some (key, firstId)))
    (secondKey : opt.gvn.key_of f.val_types.deref second = ok (some (key, secondId)))
    (firstLowered : CoreToFullSsa.instr firstFn firstBase entry first link = some (Block.prim firstBody))
    (secondLowered : CoreToFullSsa.instr f base entry second link = some (Block.prim secondBody))
    (runtime : Runtime World) (modAtom : Nat) (process : Process World) (regs : RegFile) :
    evaluateExpression runtime modAtom process regs (firstBody.op, firstBody.args) =
      evaluateExpression runtime modAtom process regs (secondBody.op, secondBody.args) := by
  obtain ⟨firstArgs, firstRecipe, firstOrder⟩ := lowered_key_expression firstKey firstLowered
  obtain ⟨secondArgs, secondRecipe, secondOrder⟩ := lowered_key_expression secondKey secondLowered
  have same : (firstBody.op, firstArgs) = (secondBody.op, secondArgs) :=
    Option.some.inj (firstRecipe.symm.trans secondRecipe)
  rw [evaluateExpression_keyArgumentsAgree firstOrder, evaluateExpression_keyArgumentsAgree secondOrder, same]


private def PrimitiveArgsRewritten (regs : RegFile) (original : PrimBlock) (lowered : Option Block) : Prop :=
  ∃ args, lowered = some (.prim { original with args }) ∧
    args.mapM (Operand.read regs) = original.args.mapM (Operand.read regs)

private theorem unary_reference_rewrite {entry : List ssa.ValId} {op : Prim} {dst old new : ssa.ValId}
    {exit : Option (Option Nat)} {original : PrimBlock} {regs : RegFile}
    (lowered : Option.bind exit (fun stop => some (operationImpl entry op dst
      [CoreToFullSsa.operand entry old] stop)) = some (.prim original))
    (agrees : CoreToFullSsa.operand entry old ∈ original.args →
      (CoreToFullSsa.operand entry old).read regs = (CoreToFullSsa.operand entry new).read regs) :
    PrimitiveArgsRewritten regs original (Option.bind exit (fun stop => some (operationImpl entry op dst
      [CoreToFullSsa.operand entry new] stop))) := by
  cases found : exit with
  | none => rw [found] at lowered; cases lowered
  | some stop =>
    rw [found] at lowered
    change some (Block.prim ⟨op, [_], [CoreToFullSsa.slot entry dst], stop⟩) =
      some (Block.prim original) at lowered
    cases Block.prim.inj (Option.some.inj lowered)
    refine ⟨[CoreToFullSsa.operand entry new], rfl, ?_⟩
    simp only [List.mapM_cons, agrees (List.mem_singleton_self _)]

private theorem binary_reference_rewrite {entry : List ssa.ValId} {op : Prim}
    {dst left right newLeft newRight : ssa.ValId} {exit : Option (Option Nat)}
    {original : PrimBlock} {regs : RegFile}
    (lowered : Option.bind exit (fun stop => some (operationImpl entry op dst
      [CoreToFullSsa.operand entry left, CoreToFullSsa.operand entry right] stop)) = some (.prim original))
    (leftRead : CoreToFullSsa.operand entry left ∈ original.args →
      (CoreToFullSsa.operand entry left).read regs = (CoreToFullSsa.operand entry newLeft).read regs)
    (rightRead : CoreToFullSsa.operand entry right ∈ original.args →
      (CoreToFullSsa.operand entry right).read regs = (CoreToFullSsa.operand entry newRight).read regs) :
    PrimitiveArgsRewritten regs original (Option.bind exit (fun stop => some (operationImpl entry op dst
      [CoreToFullSsa.operand entry newLeft, CoreToFullSsa.operand entry newRight] stop))) := by
  cases found : exit with
  | none => rw [found] at lowered; cases lowered
  | some stop =>
    rw [found] at lowered
    change some (Block.prim ⟨op, [CoreToFullSsa.operand entry left, CoreToFullSsa.operand entry right],
      [CoreToFullSsa.slot entry dst], stop⟩) = some (Block.prim original) at lowered
    cases Block.prim.inj (Option.some.inj lowered)
    refine ⟨[CoreToFullSsa.operand entry newLeft, CoreToFullSsa.operand entry newRight], rfl, ?_⟩
    simp only [List.mapM_cons, leftRead (by simp), rightRead (by simp)]

/-- Rewriting the used SSA registers leaves the reference primitive and its
success and failure continuations intact. Its operand values agree under the
scoped alias relation, which only has to hold for the registers this primitive reads. -/
theorem lowered_keyed_operand_substitution {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {source rewritten : ssa.SsaInstr} {link : CoreToFullSsa.Link} {original : PrimBlock}
    {aliases : Slice ssa.ValId} {regs : RegFile} {tag : Std.U8}
    (numbered : (keyOperands source).map Prod.fst = some tag)
    (rewrite : opt.ir.instr_subst_uses source aliases = ok rewritten)
    (lowered : CoreToFullSsa.instr f base entry source link = some (Block.prim original))
    (typed : ∀ {id replacement}, opt.ir.r id aliases = ok replacement →
      f.val_types.val[id.val]? = f.val_types.val[replacement.val]?)
    (reads : ∀ {id replacement}, opt.ir.r id aliases = ok replacement →
      CoreToFullSsa.operand entry id ∈ original.args →
        (CoreToFullSsa.operand entry id).read regs =
          (CoreToFullSsa.operand entry replacement).read regs) :
    PrimitiveArgsRewritten regs original (CoreToFullSsa.instr f base entry rewritten link) := by
  cases source <;> simp only [keyOperands, Option.map_some, Option.map_none, reduceCtorEq] at numbered
  all_goals simp only [opt.ir.instr_subst_uses, BeamcProofs.Ssa.bind_eq_ok] at rewrite
  all_goals try
    have unchanged := Result.ok_injective rewrite
    subst rewritten
    exact ⟨original.args, lowered, rfl⟩
  case UnboxI64 dst old failure =>
    obtain ⟨new, replaced, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    exact unary_reference_rewrite (op := .unboxI64)
      (exit := continuationImpl f base (some failure)) lowered (reads replaced)
  case TupleGet dst old index =>
    obtain ⟨new, replaced, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    exact unary_reference_rewrite (op := (.tupleGet index.val))
      (exit := some none) lowered (reads replaced)
  case ConsHead dst old =>
    obtain ⟨new, replaced, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    exact unary_reference_rewrite (op := .consHead)
      (exit := some none) lowered (reads replaced)
  case ConsTail dst old =>
    obtain ⟨new, replaced, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    exact unary_reference_rewrite (op := .consTail)
      (exit := some none) lowered (reads replaced)
  case Add dst lhs rhs failure =>
    obtain ⟨newLeft, replacedLeft, newRight, replacedRight, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    exact binary_reference_rewrite (op := selectedArithmetic (valueTypeImpl f dst) failure.isNone .add)
      (exit := continuationImpl f base failure) lowered (reads replacedLeft) (reads replacedRight)
  case Sub dst lhs rhs failure =>
    obtain ⟨newLeft, replacedLeft, newRight, replacedRight, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    exact binary_reference_rewrite (op := selectedArithmetic (valueTypeImpl f dst) failure.isNone .sub)
      (exit := continuationImpl f base failure) lowered (reads replacedLeft) (reads replacedRight)
  case Mul dst lhs rhs failure =>
    obtain ⟨newLeft, replacedLeft, newRight, replacedRight, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    exact binary_reference_rewrite (op := selectedArithmetic (valueTypeImpl f dst) failure.isNone .mul)
      (exit := continuationImpl f base failure) lowered (reads replacedLeft) (reads replacedRight)
  case CmpEq dst lhs rhs =>
    obtain ⟨newLeft, replacedLeft, newRight, replacedRight, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    have typeLeft : isI64Impl f newLeft = isI64Impl f lhs := by
      change isRawKeyType (f.val_types.val[newLeft.val]?) = isRawKeyType (f.val_types.val[lhs.val]?)
      rw [← typed replacedLeft]
    have typeRight : isI64Impl f newRight = isI64Impl f rhs := by
      change isRawKeyType (f.val_types.val[newRight.val]?) = isRawKeyType (f.val_types.val[rhs.val]?)
      rw [← typed replacedRight]
    change PrimitiveArgsRewritten regs original
      (if isI64Impl f newLeft && isI64Impl f newRight then
        (CoreToFullSsa.intComparison true (valueTypeImpl f dst)).map
          (fun op => operationImpl entry op dst
            [CoreToFullSsa.operand entry newLeft, CoreToFullSsa.operand entry newRight] none) else none)
    rw [typeLeft, typeRight]
    simp only [CoreToFullSsa.instr] at lowered
    split at lowered
    · rename_i accepts
      rw [ite_eq_left accepts]
      cases kind : CoreToFullSsa.intComparison true (valueTypeImpl f dst) with
      | none => rw [kind] at lowered; cases lowered
      | some op =>
        simp only [kind, Option.map_some] at lowered ⊢
        exact binary_reference_rewrite (op := op) (exit := some none)
          lowered (reads replacedLeft) (reads replacedRight)
    · cases lowered
  case CmpLt dst lhs rhs =>
    obtain ⟨newLeft, replacedLeft, newRight, replacedRight, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    have typeLeft : isI64Impl f newLeft = isI64Impl f lhs := by
      change isRawKeyType (f.val_types.val[newLeft.val]?) = isRawKeyType (f.val_types.val[lhs.val]?)
      rw [← typed replacedLeft]
    have typeRight : isI64Impl f newRight = isI64Impl f rhs := by
      change isRawKeyType (f.val_types.val[newRight.val]?) = isRawKeyType (f.val_types.val[rhs.val]?)
      rw [← typed replacedRight]
    change PrimitiveArgsRewritten regs original
      (if isI64Impl f newLeft && isI64Impl f newRight then
        (CoreToFullSsa.intComparison false (valueTypeImpl f dst)).map
          (fun op => operationImpl entry op dst
            [CoreToFullSsa.operand entry newLeft, CoreToFullSsa.operand entry newRight] none) else none)
    rw [typeLeft, typeRight]
    simp only [CoreToFullSsa.instr] at lowered
    split at lowered
    · rename_i accepts
      rw [ite_eq_left accepts]
      cases kind : CoreToFullSsa.intComparison false (valueTypeImpl f dst) with
      | none => rw [kind] at lowered; cases lowered
      | some op =>
        simp only [kind, Option.map_some] at lowered ⊢
        exact binary_reference_rewrite (op := op) (exit := some none)
          lowered (reads replacedLeft) (reads replacedRight)
    · cases lowered
  case IntDiv dst lhs rhs failure =>
    obtain ⟨newLeft, replacedLeft, newRight, replacedRight, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    change PrimitiveArgsRewritten regs original (do
      let raw ← match valueTypeImpl f dst, valueTypeImpl f newLeft, valueTypeImpl f newRight with
        | some .Term, some .Term, some .Term => some false
        | some .I64, some .I64, some .I64 => some true
        | _, _, _ => none
      let exit ← continuationImpl f base (some failure)
      some (operationImpl entry (Prim.intDiv raw) dst [CoreToFullSsa.operand entry newLeft,
        CoreToFullSsa.operand entry newRight] exit))
    have typeLeft : valueTypeImpl f lhs = valueTypeImpl f newLeft := typed replacedLeft
    have typeRight : valueTypeImpl f rhs = valueTypeImpl f newRight := typed replacedRight
    rw [← typeLeft, ← typeRight]
    change (do
      let raw ← match valueTypeImpl f dst, valueTypeImpl f lhs, valueTypeImpl f rhs with
        | some .Term, some .Term, some .Term => some false
        | some .I64, some .I64, some .I64 => some true
        | _, _, _ => none
      let exit ← continuationImpl f base (some failure)
      some (operationImpl entry (Prim.intDiv raw) dst [CoreToFullSsa.operand entry lhs,
        CoreToFullSsa.operand entry rhs] exit)) = some (Block.prim original) at lowered
    dsimp only at lowered ⊢
    split at lowered
    · exact binary_reference_rewrite (op := .intDiv false) (exit := continuationImpl f base (some failure))
        lowered (reads replacedLeft) (reads replacedRight)
    · exact binary_reference_rewrite (op := .intDiv true) (exit := continuationImpl f base (some failure))
        lowered (reads replacedLeft) (reads replacedRight)
    · cases lowered
  case IntRem dst lhs rhs failure =>
    obtain ⟨newLeft, replacedLeft, newRight, replacedRight, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    change PrimitiveArgsRewritten regs original (do
      let raw ← match valueTypeImpl f dst, valueTypeImpl f newLeft, valueTypeImpl f newRight with
        | some .Term, some .Term, some .Term => some false
        | some .I64, some .I64, some .I64 => some true
        | _, _, _ => none
      let exit ← continuationImpl f base (some failure)
      some (operationImpl entry (Prim.intRem raw) dst [CoreToFullSsa.operand entry newLeft,
        CoreToFullSsa.operand entry newRight] exit))
    have typeLeft : valueTypeImpl f lhs = valueTypeImpl f newLeft := typed replacedLeft
    have typeRight : valueTypeImpl f rhs = valueTypeImpl f newRight := typed replacedRight
    rw [← typeLeft, ← typeRight]
    change (do
      let raw ← match valueTypeImpl f dst, valueTypeImpl f lhs, valueTypeImpl f rhs with
        | some .Term, some .Term, some .Term => some false
        | some .I64, some .I64, some .I64 => some true
        | _, _, _ => none
      let exit ← continuationImpl f base (some failure)
      some (operationImpl entry (Prim.intRem raw) dst [CoreToFullSsa.operand entry lhs,
        CoreToFullSsa.operand entry rhs] exit)) = some (Block.prim original) at lowered
    dsimp only at lowered ⊢
    split at lowered
    · exact binary_reference_rewrite (op := .intRem false) (exit := continuationImpl f base (some failure))
        lowered (reads replacedLeft) (reads replacedRight)
    · exact binary_reference_rewrite (op := .intRem true) (exit := continuationImpl f base (some failure))
        lowered (reads replacedLeft) (reads replacedRight)
    · cases lowered
  case Prim dsts op args fail =>
    obtain ⟨⟨s, deref_mut_back⟩, hdm, hfinal⟩ := rewrite
    simp only [lift, alloc.vec.Vec.deref_mut] at hdm
    cases Result.ok_injective hdm
    change Std.bind (opt.ir.r_all args.slice aliases) _ = _ at hfinal
    rw [BeamcProofs.Ssa.bind_eq_ok] at hfinal
    obtain ⟨args1, hmap, hfinal⟩ := hfinal
    have same := Result.ok_injective hfinal
    subst rewritten
    cases hdsts : dsts.val with
    | nil => cases op <;> cases fail <;> simp [hdsts] at numbered
    | cons dst drest =>
      cases drest with
      | cons _ _ => cases op <;> cases fail <;> simp [hdsts] at numbered
      | nil =>
        cases hargs : args.val with
        | nil => cases op <;> cases fail <;> simp [hdsts, hargs] at numbered
        | cons arg arest =>
          cases arest with
          | cons _ _ => cases op <;> cases fail <;> simp [hdsts, hargs] at numbered
          | nil =>
            have hargs1 : args1.val = [replacementId aliases arg] := by
              have hr := production_operand_list_replacement hmap
              change args1.val = args.val.map (replacementId aliases) at hr
              rw [hargs] at hr
              exact hr
            have hrArg : opt.ir.r arg aliases = ok (replacementId aliases arg) := by
              simp only [opt.ir.r, lift, bind_ok]
              split
              · rename_i hlt
                have hlt' : arg.val < aliases.val.length := by
                  simpa only [UScalar.lt_equiv, BeamcProofs.Ssa.cast_usize, Slice.len_val] using hlt
                have hidx : Slice.index_usize aliases (UScalar.cast .Usize arg) =
                    ok (aliases.val[arg.val]'hlt') := by
                  simp [Slice.index_usize, BeamcProofs.Ssa.cast_usize, hlt']
                rw [hidx]
                simp [replacementId, List.getElem?_eq_getElem hlt']
              · rename_i hge
                have hge' : aliases.val.length ≤ arg.val := by
                  have : ¬ arg.val < aliases.val.length := by
                    simpa only [UScalar.lt_equiv, BeamcProofs.Ssa.cast_usize, Slice.len_val] using hge
                  omega
                simp [replacementId, List.getElem?_eq_none_iff.mpr hge']
            have notBif : ∀ b m n, op ≠ .Bif b m n := by
              intro b m n h; subst h; simp [hdsts, hargs] at numbered
            simp only [CoreToFullSsa.instr] at lowered ⊢
            cases op with
            | Bif b m n => exact absurd rfl (notBif b m n)
            | _ =>
              cases hprim : CoreToFullSsa.prim _ with
              | none => rw [hprim] at lowered; cases lowered
              | some p =>
                rw [hprim] at lowered
                change (do
                  let exit ← continuationImpl f base fail
                  pure (Block.prim (PrimBlock.mk (CoreToFullSsa.resultRep f dsts.val p)
                    (args.val.map (CoreToFullSsa.operand entry))
                    (dsts.val.map (CoreToFullSsa.slot entry)) exit))) =
                  some (Block.prim original) at lowered
                change PrimitiveArgsRewritten regs original (do
                  let exit ← continuationImpl f base fail
                  pure (Block.prim (PrimBlock.mk (CoreToFullSsa.resultRep f dsts.val p)
                    (args1.val.map (CoreToFullSsa.operand entry))
                    (dsts.val.map (CoreToFullSsa.slot entry)) exit)))
                simp only [hargs, hargs1, List.map_cons, List.map_nil] at lowered ⊢
                cases hcont : continuationImpl f base fail with
                | none => rw [hcont] at lowered; cases lowered
                | some stop =>
                  rw [hcont] at lowered
                  cases Block.prim.inj (Option.some.inj lowered)
                  refine ⟨[CoreToFullSsa.operand entry (replacementId aliases arg)], rfl, ?_⟩
                  simp only [List.mapM_cons, reads hrArg (List.mem_singleton_self _)]

private theorem reference_program_unlisted_module {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {m : Nat}
    (run : CoreToFullSsa.program (funIndex := none) core externals = some program)
    (missing : m ∉ core.functions.val.map (·.mod_atom.val)) :
    program.blocks m = #[] :=
  CoreToFullSsa.programWith_unlisted (member := CoreToFullSsa.referenceMember) run missing

/-- Every occupied program counter of the actual reference linker belongs
to a concrete CoreSSA function at its actual module placement. -/
theorem linked_reference_pc_origin {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {m pc : Nat} {actual : Block}
    (run : CoreToFullSsa.program (funIndex := none) core externals = some program)
    (read : (program.blocks m)[pc]? = some actual) :
    ∃ (f : ssa.SsaFunction) (base : Nat) (code : ReferenceFunctionCode program f base),
      f ∈ core.functions.val ∧ f.mod_atom.val = m ∧ (f, base) ∈ moduleLayout core m ∧
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink (funIndex := none) core ∧
      base ≤ pc ∧ code.compiled[pc - base]? = some actual := by
  obtain ⟨f, base, body, source, moduleAt, pairAt, lowered, within, atOffset⟩ :=
    CoreToFullSsa.programWith_pc_origin CoreToFullSsa.referenceMember_sized
      (member := CoreToFullSsa.referenceMember) run read
  have sameModule : (f, base) ∈ moduleLayout core f.mod_atom.val := moduleAt.symm ▸ pairAt
  obtain ⟨code, resolver, link⟩ := linked_reference_function_at run source sameModule
  have bodyLowered : CoreToFullSsa.function f base code.resolve code.link = some body := by
    rw [resolver, link]
    exact lowered
  have bodies := Option.some.inj (code.lowered.symm.trans bodyLowered)
  exact ⟨f, base, code, source, moduleAt, pairAt, resolver, link, within, bodies.symm ▸ atOffset⟩

theorem find_entry_location {layout : List (ssa.SsaFunction × Nat)}
    {id : ssa.FuncId} {pc : Nat} (found : findEntry layout id = some pc) :
    ∃ f, (f, pc) ∈ layout := by
  let search := fun (point : ssa.SsaFunction × Nat) =>
    if point.1.id.val = id.val then some point.2 else none
  change layout.findSome? search = some pc at found
  induction layout with
  | nil => cases found
  | cons point rest ih =>
    obtain ⟨f, base⟩ := point
    simp only [List.findSome?_cons, search] at found
    by_cases same : f.id.val = id.val
    · simp only [same, ite_true] at found
      cases Option.some.inj found
      exact ⟨f, List.mem_cons_self⟩
    · simp only [same, ite_false] at found
      obtain ⟨f, present⟩ := ih found
      exact ⟨f, List.mem_cons_of_mem _ present⟩

/-- Any local target read through the reference link was actually placed at
a function entry in the corresponding generated module. -/
theorem linked_reference_callee_location {core : ssa.SsaProgram} {id : ssa.FuncId}
    {f : ssa.SsaFunction} {pc : Nat}
    (found : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (f, pc)) :
    ∃ placed, (placed, pc) ∈ moduleLayout core f.mod_atom.val := by
  let resolve := coreLowering% callee
  change resolve core id = some (f, pc) at found
  change (do
    let candidate ← core.functions.val[id.val]?
    if candidate.id.val ≠ id.val then none else
      let address ← findEntry (moduleLayout core candidate.mod_atom.val) id
      some (candidate, address)) = some (f, pc) at found
  cases row : core.functions.val[id.val]? with
  | none => rw [row] at found; cases found
  | some candidate =>
    rw [row] at found
    by_cases same : candidate.id.val = id.val
    · cases located : findEntry (moduleLayout core candidate.mod_atom.val) id with
      | none => simp [same, located] at found
      | some loc =>
        have equal : (candidate, loc) = (f, pc) := by simpa [same, located] using found
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
        exact find_entry_location located
    · simp [same] at found

/-- A closure handle accepted by the actual reference link points to a
placed function entry, with its logical identity remaining module-local. -/
theorem linked_reference_closure_location {core : ssa.SsaProgram} {m id : Nat}
    {entry : LocalFunEntry} (found : (CoreToFullSsa.programLink (funIndex := none) core).funs m id = some entry) :
    ∃ f, (f, entry.pc) ∈ moduleLayout core m := by
  -- Without the FunT index table the reference closure table is empty (fail-closed, `FUNINDEX-TOP`).
  cases (show (none : Option LocalFunEntry) = some entry from found)

end BeamcProofs.Opt.FullPassSound.Gvn
