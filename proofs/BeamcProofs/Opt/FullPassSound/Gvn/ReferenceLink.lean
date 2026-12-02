import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePaths
import BeamcProofs.Opt.FullPassSound.Gvn.Scan
import BeamcProofs.ScalarEval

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
  fun (f, base) => CoreToFullSsa.function f base (fun _ => none) (CoreToFullSsa.programLink core)

private abbrev referenceModuleCode (core : ssa.SsaProgram) (m : Nat) :=
  moduleCodeImpl core (CoreToFullSsa.programLink core) m

private theorem reference_module_key {core : ssa.SsaProgram} {m key : Nat}
    {blocks : Array Block} (run : referenceModuleCode core m = some (key, blocks)) : key = m := by
  change (do
    let compiled ← (moduleLayout core m).mapM (referenceMemberCode core)
    some (m, compiled.foldl (· ++ ·) #[])) = some (key, blocks) at run
  cases rows : (moduleLayout core m).mapM (referenceMemberCode core) with
  | none => rw [rows] at run; cases run
  | some code =>
    rw [rows] at run
    change some (m, code.foldl (· ++ ·) #[]) = some (key, blocks) at run
    exact (congrArg Prod.fst (Option.some.inj run)).symm

private theorem reference_module_lookup {core : ssa.SsaProgram} {m : Nat}
    {modules : List Nat} {rows : List (Nat × Array Block)}
    (related : List.Forall₂ (fun moduleId row => referenceModuleCode core moduleId = some row) modules rows)
    (member : m ∈ modules) :
    ∃ blocks, rows.lookup m = some blocks ∧ referenceModuleCode core m = some (m, blocks) := by
  induction related with
  | nil => simp at member
  | @cons moduleId row remaining data lowered related ih =>
    obtain ⟨key, array⟩ := row
    have rowAt := reference_module_key lowered
    subst key
    by_cases same : m = moduleId
    · subst moduleId
      exact ⟨array, by simp, lowered⟩
    · have tail : m ∈ remaining := by
        simpa only [List.mem_cons, same, false_or] using member
      obtain ⟨blocks, lookup, recorded⟩ := ih tail
      have different : (m == moduleId) = false := beq_eq_false_iff_ne.mpr same
      exact ⟨blocks, by simpa [List.lookup, different] using lookup, recorded⟩

private theorem reference_program_module {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {m : Nat}
    (run : CoreToFullSsa.program core externals = some program)
    (known : m ∈ core.functions.val.map (·.mod_atom.val)) :
    referenceModuleCode core m = some (m, program.blocks m) := by
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  let resolve := fun (modAtom : Nat) (id : ssa.FuncId) =>
    findEntry (moduleLayout core modAtom) id
  unfold CoreToFullSsa.program at run
  change (do
    let rows ← modules.mapM (referenceModuleCode core)
    some {
      blocks := fun modAtom => (rows.lookup modAtom).getD #[]
      atomTable := core.atom_table.val
      funs := (CoreToFullSsa.programLink core).funs
      exports := fun modAtom fnAtom arity =>
        match (CoreToFullSsa.programLink core).exportId modAtom fnAtom arity with
        | some id => ((resolve modAtom id).map Export.function).getD .undefined
        | none => externals modAtom fnAtom arity
    }) = some program at run
  cases found : modules.mapM (referenceModuleCode core) with
  | none => rw [found] at run; cases run
  | some rows =>
    rw [found] at run
    have shape := congrArg Program.blocks (Option.some.inj run)
    have preserved : m ∈ modules := by simpa [modules] using known
    obtain ⟨blocks, read, compiled⟩ :=
      reference_module_lookup (List.mapM_eq_some_iff_forall₂.mp found) preserved
    have same : (rows.lookup m).getD #[] = program.blocks m := congrFun shape m
    rw [read] at same
    rw [← same]
    exact compiled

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
      (show CoreToFullSsa.function f base (fun _ => none) (CoreToFullSsa.programLink core) =
        some blocks from run)
    unfold blockPc
    rw [List.take_length, reference_blocks_fold_pc, size]

private theorem reference_append_keeps_prefix {α : Type} (rest : List (Array α))
    (initial : Array α) (index : Nat) (inside : index < initial.size) :
    (rest.foldl (· ++ ·) initial)[index]? = initial[index]? := by
  induction rest generalizing initial with
  | nil => rfl
  | cons next rest ih =>
    have included : index < (initial ++ next).size := by
      rw [Array.size_append]
      omega
    rw [List.foldl_cons, ih (initial ++ next) included]
    exact Array.getElem?_append_left inside

private theorem placed_reference_function {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {functions : List ssa.SsaFunction} {start : Nat} {members : List (Array Block)}
    (located : f ∈ functions)
    (compiled : List.Forall₂ (fun location code => referenceMemberCode core location = some code)
      (placeFunctions functions start) members)
    (initial : Array Block) (prefixAt : initial.size = start) :
    ∃ base blocks, referenceMemberCode core (f, base) = some blocks ∧
      ∀ index < blocks.size,
        (members.foldl (· ++ ·) initial)[base + index]? = blocks[index]? := by
  induction functions generalizing start members initial with
  | nil => simp at located
  | cons current remaining ih =>
    change List.Forall₂ (fun location code => referenceMemberCode core location = some code)
      ((current, start) :: placeFunctions remaining (blockPc current start current.blocks.val.length))
      members at compiled
    cases compiled with
    | cons one rest =>
      rename_i body bodies
      rcases List.mem_cons.mp located with rfl | tail
      · refine ⟨start, body, one, ?_⟩
        intro index inside
        rw [List.foldl_cons, reference_append_keeps_prefix _ _ _
          (by simp only [Array.size_append, prefixAt, Nat.add_lt_add_iff_left]; exact inside)]
        rw [Array.getElem?_append_right (by omega), prefixAt, Nat.add_sub_cancel_left]
      · have nextAt : (initial ++ body).size = blockPc current start current.blocks.val.length := by
          rw [Array.size_append, prefixAt, reference_member_width one]
        exact ih tail rest (initial ++ body) nextAt

/-- Successful whole-program reference lowering places every source function
at a concrete location in the same module code read by the runtime. -/
theorem linked_reference_function {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {f : ssa.SsaFunction}
    (run : CoreToFullSsa.program core externals = some program)
    (member : f ∈ core.functions.val) :
    ∃ (base : Nat) (code : ReferenceFunctionCode program f base),
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink core := by
  have known : f.mod_atom.val ∈ core.functions.val.map (·.mod_atom.val) :=
    List.mem_map.mpr ⟨f, member, rfl⟩
  have moduleCode := reference_program_module run known
  change (do
    let members ← (moduleLayout core f.mod_atom.val).mapM (referenceMemberCode core)
    some (f.mod_atom.val, members.foldl (· ++ ·) #[])) =
      some (f.mod_atom.val, program.blocks f.mod_atom.val) at moduleCode
  cases encoded : (moduleLayout core f.mod_atom.val).mapM (referenceMemberCode core) with
  | none => rw [encoded] at moduleCode; cases moduleCode
  | some rows =>
    rw [encoded] at moduleCode
    change some (f.mod_atom.val, rows.foldl (· ++ ·) #[]) =
      some (f.mod_atom.val, program.blocks f.mod_atom.val) at moduleCode
    have codeAt : rows.foldl (· ++ ·) #[] = program.blocks f.mod_atom.val :=
      congrArg Prod.snd (Option.some.inj moduleCode)
    have present : f ∈ core.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) := by
      simp [member]
    have compiled := List.mapM_eq_some_iff_forall₂.mp encoded
    obtain ⟨base, body, lowered, lookup⟩ :=
      placed_reference_function present compiled #[] rfl
    cases head : f.blocks.val.head? with
    | none => simp [referenceMemberCode, CoreToFullSsa.function, head] at lowered
    | some entry =>
      refine ⟨base, ⟨body, entry, fun _ => none, CoreToFullSsa.programLink core, head,
        lowered, ?_⟩, rfl, rfl⟩
      intro offset inside
      rw [← codeAt]
      exact lookup offset inside



private theorem placed_reference_function_at {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {functions : List ssa.SsaFunction} {start base : Nat} {members : List (Array Block)}
    (located : (f, base) ∈ placeFunctions functions start)
    (compiled : List.Forall₂ (fun location code => referenceMemberCode core location = some code)
      (placeFunctions functions start) members)
    (initial : Array Block) (prefixAt : initial.size = start) :
    ∃ blocks, referenceMemberCode core (f, base) = some blocks ∧
      ∀ index < blocks.size,
        (members.foldl (· ++ ·) initial)[base + index]? = blocks[index]? := by
  induction functions generalizing start members initial with
  | nil =>
    change (f, base) ∈ ([] : List (ssa.SsaFunction × Nat)) at located
    cases located
  | cons current remaining ih =>
    change (f, base) ∈ ((current, start) ::
      placeFunctions remaining (blockPc current start current.blocks.val.length)) at located
    change List.Forall₂ (fun location code => referenceMemberCode core location = some code)
      ((current, start) :: placeFunctions remaining (blockPc current start current.blocks.val.length))
      members at compiled
    cases compiled with
    | cons one rest =>
      rename_i body bodies
      rcases List.mem_cons.mp located with same | tail
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        refine ⟨body, one, ?_⟩
        intro index within
        rw [List.foldl_cons, reference_append_keeps_prefix _ _ _
          (by simpa only [Array.size_append, prefixAt, Nat.add_lt_add_iff_left] using within)]
        rw [Array.getElem?_append_right (by omega), prefixAt, Nat.add_sub_cancel_left]
      · have nextAt : (initial ++ body).size = blockPc current start current.blocks.val.length := by
          rw [Array.size_append, prefixAt, reference_member_width one]
        exact ih tail rest (initial ++ body) nextAt

/-- Read the reference code for a specific function placement through
the actual array returned by the module linker. -/
theorem linked_reference_function_at {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (run : CoreToFullSsa.program core externals = some program)
    (member : f ∈ core.functions.val)
    (located : (f, base) ∈ moduleLayout core f.mod_atom.val) :
    ∃ code : ReferenceFunctionCode program f base,
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink core := by
  have known : f.mod_atom.val ∈ core.functions.val.map (·.mod_atom.val) :=
    List.mem_map.mpr ⟨f, member, rfl⟩
  have compiled := reference_program_module run known
  change (do
    let rows ← (moduleLayout core f.mod_atom.val).mapM (referenceMemberCode core)
    some (f.mod_atom.val, rows.foldl (· ++ ·) #[])) =
    some (f.mod_atom.val, program.blocks f.mod_atom.val) at compiled
  cases encoded : (moduleLayout core f.mod_atom.val).mapM (referenceMemberCode core) with
  | none => rw [encoded] at compiled; cases compiled
  | some rows =>
    rw [encoded] at compiled
    change some (f.mod_atom.val, rows.foldl (· ++ ·) #[]) =
      some (f.mod_atom.val, program.blocks f.mod_atom.val) at compiled
    have codeAt : rows.foldl (· ++ ·) #[] = program.blocks f.mod_atom.val :=
      congrArg Prod.snd (Option.some.inj compiled)
    obtain ⟨body, lowered, lookup⟩ := placed_reference_function_at located
      (List.mapM_eq_some_iff_forall₂.mp encoded) #[] rfl
    cases found : f.blocks.val.head? with
    | none => simp [referenceMemberCode, CoreToFullSsa.function, found] at lowered
    | some entry =>
      refine ⟨⟨body, entry, fun _ => none, CoreToFullSsa.programLink core, found, lowered, ?_⟩, rfl, rfl⟩
      intro offset within
      rw [← codeAt]
      exact lookup offset within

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
      let translated := if isI64Impl f dst then .checkedI64 op else
        match op with
        | .add => .add
        | .sub => .sub
        | .mul => .mul
      some (operationImpl entry translated dst [CoreToFullSsa.operand entry lhs,
        CoreToFullSsa.operand entry rhs] exit)) = some actual) :
    KeyedReferenceResult source entry actual := by
  apply primitive_body_from_continuation ?_ defined destination reads lowered
  split
  · rfl
  · cases op <;> rfl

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
    · cases Option.some.inj lowered; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, binary_reads rfl⟩
    · cases lowered
  case CmpLt =>
    split at lowered
    · cases Option.some.inj lowered; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, binary_reads rfl⟩
    · cases lowered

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

private def selectedArithmetic (ty : Option ssa.ValType) (op : I64Op) : Prim :=
  if isRawKeyType ty then .checkedI64 op else
    match op with
    | .add => .add
    | .sub => .sub
    | .mul => .mul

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
  | 7 => some (selectedArithmetic ty .add, binaryArgs)
  | 8 => some (selectedArithmetic ty .sub, binaryArgs)
  | 9 => some (selectedArithmetic ty .mul, binaryArgs)
  | 10 => some (.intDiv (isRawKeyType ty), binaryArgs)
  | 11 => some (.intRem (isRawKeyType ty), binaryArgs)
  | 12 => some (.cmpI64Eq, binaryArgs)
  | 13 => some (.cmpI64Lt, binaryArgs)
  | 14 => some (.tupleGet key.b.val, [left])
  | 15 => some (.consHead, [left])
  | 16 => some (.consTail, [left])
  | 17 => (link.literal key.a.val).map literal
  | _ => none

/-- Only the operations whose production key orders its inputs may reverse the
reference operand order. -/
def keyArgumentsAgree (op : Prim) (actual canonical : List Operand) : Prop :=
  actual = canonical ∨
    ∃ left right, actual = [left, right] ∧ canonical = [right, left] ∧
      op ∈ [Prim.add, .mul, .checkedI64 .add, .checkedI64 .mul, .cmpI64Eq]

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
    (actual : opt.gvn.key_of f.val_types.deref source = ok (some (key, dst)))
    (typed : key.op ∉ [6#u8, 14#u8, 15#u8, 16#u8]) :
    typeFromKey key.ty.val = valueTypeImpl f dst :=
  type_from_checked_key ((production_key_components actual).2 typed)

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
      alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) dst)
    (typed : key.op ∉ [6#u8, 14#u8, 15#u8, 16#u8]) :
    typeFromKey key.ty.val = valueTypeImpl f dst := by
  have equal : named = dst := single_destination_injective _ _
    ((production_key_destination actual).symm.trans declared)
  simpa only [equal] using keyType actual typed

private theorem small_key_matches {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst named : ssa.ValId} {value : Std.I64} {key : opt.gvn.Key}
    {link : CoreToFullSsa.Link} {body : PrimBlock}
    (actual : opt.gvn.key_of f.val_types.deref (.ConstSmall dst value) = ok (some (key, named)))
    (lowered : CoreToFullSsa.instr f base entry (.ConstSmall dst value) link = some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  obtain ⟨tag, low, _⟩ := keyPayload actual rfl
  have representation := key_result_type_at actual rfl (by rw [tag]; decide)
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
  have representation := key_result_type_at actual rfl (by rw [tag]; decide)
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

  obtain ⟨tag, order⟩ := split_ordered_payload (left := left) (right := right) (tag := 12#u8) fields
  simp only [CoreToFullSsa.instr] at lowered
  split at lowered
  · cases Block.prim.inj (Option.some.inj lowered)
    rcases order with ⟨low, high⟩ | ⟨low, high⟩
    · exact key_recipe_direct (by simp [keyExpression, tag, low, high, widen_back]) rfl rfl
    · refine ⟨[CoreToFullSsa.operand entry right, CoreToFullSsa.operand entry left], ?_, ?_⟩
      · simp [keyExpression, tag, low, high, widen_back]
      · exact .inr ⟨_, _, rfl, rfl, by simp⟩
  · cases lowered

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
      some (operationImpl entry (selectedArithmetic (valueTypeImpl f dst) op) dst
        [CoreToFullSsa.operand entry left, CoreToFullSsa.operand entry right] exit)) =
      some (Block.prim body)) :
    ExpressionMatches entry link key body := by
  have typed := key_result_type_at actual declared (by cases op <;> (rw [tag]; decide))
  rcases actualOrder with ⟨low, high⟩ | ⟨canSwap, low, high⟩
  · apply key_recipe_primitive _ (.inl rfl) lowered
    cases op <;> simp [keyExpression, tag, low, high, widen_back, typed]
  · refine key_recipe_primitive (canonical := [CoreToFullSsa.operand entry right,
      CoreToFullSsa.operand entry left]) ?_ (.inr ⟨_, _, rfl, rfl, ?_⟩) lowered
    · cases op <;> simp [keyExpression, tag, low, high, widen_back, typed]
    · cases op
      · unfold selectedArithmetic
        split <;> simp
      · exact False.elim (canSwap rfl)
      · unfold selectedArithmetic
        split <;> simp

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
  have typed := key_result_type_at actual declared (by cases remainder <;> (rw [tag]; decide))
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
  case Sub dst left right failure =>
    obtain ⟨tag, low, high⟩ := keyPayload actual rfl
    exact arithmetic_key_matches (op := .sub) actual rfl tag (.inl ⟨low, high⟩) lowered
  case Mul dst left right failure =>
    obtain ⟨tag, order⟩ := split_ordered_payload (left := left) (right := right) (tag := 9#u8) fields
    exact arithmetic_key_matches (op := .mul) actual rfl tag
      (order.imp id (fun swapped => ⟨fun different => I64Op.noConfusion different, swapped⟩)) lowered
  case IntDiv dst left right failure =>
    obtain ⟨tag, low, high⟩ := keyPayload actual rfl
    exact division_key_matches (remainder := false) actual rfl tag low high lowered
  case IntRem dst left right failure =>
    obtain ⟨tag, low, high⟩ := keyPayload actual rfl
    exact division_key_matches (remainder := true) actual rfl tag low high lowered
  case CmpLt dst left right =>
    obtain ⟨tag, low, high⟩ := keyPayload actual rfl
    simp only [CoreToFullSsa.instr] at lowered
    split at lowered
    · cases Block.prim.inj (Option.some.inj lowered)
      exact key_recipe_direct (by simp [keyExpression, tag, low, high, widen_back]) rfl rfl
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


private theorem boxed_swap (runtime : Runtime World) (modAtom : Nat) (process : Process World)
    (left right : FullVal) :
    Prim.eval runtime modAtom process .add [left, right] =
      Prim.eval runtime modAtom process .add [right, left] ∧
    Prim.eval runtime modAtom process .mul [left, right] =
      Prim.eval runtime modAtom process .mul [right, left] := by
  cases left <;> cases right
  all_goals first
    | exact boxed_add_mul_operand_order runtime modAtom process _ _
    | exact ⟨rfl, rfl⟩

private theorem checked_swap (runtime : Runtime World) (modAtom : Nat) (process : Process World)
    (op : I64Op) (left right : FullVal) (commutative : op = .add ∨ op = .mul) :
    Prim.eval runtime modAtom process (.checkedI64 op) [left, right] =
      Prim.eval runtime modAtom process (.checkedI64 op) [right, left] := by
  cases left <;> cases right
  all_goals first
    | exact checked_add_mul_operand_order runtime modAtom process op _ _ commutative
    | rfl

private theorem equality_swap (runtime : Runtime World) (modAtom : Nat) (process : Process World)
    (left right : FullVal) :
    Prim.eval runtime modAtom process .cmpI64Eq [left, right] =
      Prim.eval runtime modAtom process .cmpI64Eq [right, left] := by
  cases left <;> cases right
  all_goals first
    | exact raw_eq_operand_order runtime modAtom process _ _
    | rfl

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
  rcases sorted with rfl | rfl | rfl | rfl | rfl
  · exact (boxed_swap runtime modAtom process _ _).1
  · exact (boxed_swap runtime modAtom process _ _).2
  · exact checked_swap runtime modAtom process .add _ _ (.inl rfl)
  · exact checked_swap runtime modAtom process .mul _ _ (.inr rfl)
  · exact equality_swap runtime modAtom process _ _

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


/-- These are the four output representations implicit in the production
GVN key. The input contract checks their actual SSA destination annotations. -/
def fixedKeyResult : ssa.SsaInstr → Option (ssa.ValId × Bool)
  | .UnboxI64 dst _ _ => some (dst, true)
  | .TupleGet dst _ _ | .ConsHead dst _ | .ConsTail dst _ => some (dst, false)
  | _ => none

private def fixedResultChecks (types : List ssa.ValType) (instruction : ssa.SsaInstr) : Bool :=
  match fixedKeyResult instruction with
  | some (dst, true) => match types[dst.val]? with | some .I64 => true | _ => false
  | some (dst, false) => match types[dst.val]? with | some .Term => true | _ => false
  | none => true

/-- Check the CoreSSA representation invariant for result types implicit in
the Rust GVN keys. The production verifier checks SSA definition and use
structure, and can accept a hand-constructed `UnboxI64` with a tagged-term
destination. Eliminating an equally keyed raw destination in such a function
can make a subsequent integer comparison fail reference lowering. -/
def checkGvnResultRepresentations (f : ssa.SsaFunction) : Bool :=
  f.blocks.val.all fun block => block.instrs.val.all (fixedResultChecks f.val_types.val)

theorem checked_fixed_key_result {f : ssa.SsaFunction} {block : ssa.SsaBlock}
    {source : ssa.SsaInstr} {dst : ssa.ValId} {raw : Bool}
    (checked : checkGvnResultRepresentations f = true)
    (hasBlock : block ∈ f.blocks.val) (hasInstruction : source ∈ block.instrs.val)
    (fixed : fixedKeyResult source = some (dst, raw)) :
    f.val_types.val[dst.val]? = some (if raw then .I64 else .Term) := by
  have inside := List.all_eq_true.mp (List.all_eq_true.mp checked block hasBlock) source hasInstruction
  cases raw <;> cases read : f.val_types.val[dst.val]?
  all_goals simp [fixedResultChecks, fixed, read] at inside
  all_goals rename_i ty; cases ty <;> first | contradiction | rfl

private theorem implicit_key_shape {source : ssa.SsaInstr} {tag : Std.U8}
    (typed : tag ∈ [6#u8, 14#u8, 15#u8, 16#u8])
    (keyed : (keyOperands source).map Prod.fst = some tag) :
    ∃ destination, fixedKeyResult source = some (destination, tag == 6#u8) ∧
      opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) =
        alloc.vec.Vec.push (alloc.vec.Vec.new ssa.ValId) destination := by
  cases source <;> simp only [keyOperands, Option.map_some, Option.map_none,
    Option.some.injEq, reduceCtorEq] at keyed
  all_goals try
    have invalid : ¬ (tag ∈ [6#u8, 14#u8, 15#u8, 16#u8]) := by
      rw [← keyed]
      decide
    exact (invalid typed).elim
  all_goals rw [← keyed]; exact ⟨_, rfl, rfl⟩

/-- The production scan keeps the operation tag and declaration of each
destination, including the result representation checked before the scan. -/
theorem checked_scan_key_result {f : ssa.SsaFunction} {blocks : alloc.vec.Vec ssa.SsaBlock}
    {row index : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {key : opt.gvn.Key} {dst : ssa.ValId}
    (checked : checkGvnResultRepresentations f = true)
    (shape : scanShape blocks = scanShape f.blocks)
    (blockAt : blocks.val[row]? = some block) (atIndex : block.instrs.val[index]? = some instruction)
    (keyed : opt.gvn.key_of f.val_types.deref instruction = ok (some (key, dst)))
    (implicitType : key.op ∈ [6#u8, 14#u8, 15#u8, 16#u8]) :
    f.val_types.val[dst.val]? = some (if key.op == 6#u8 then .I64 else .Term) := by
  obtain ⟨originalBlock, originalInstr, originalRow, originalAt, _, defines, tag⟩ :=
    scanShape_instruction shape blockAt atIndex
  have matched := congrArg (Option.map Prod.fst) (production_key_components keyed).1
  have originalTag : (keyOperands originalInstr).map Prod.fst = some key.op :=
    tag.trans matched
  obtain ⟨destination, expects, written⟩ := implicit_key_shape implicitType originalTag
  have same := single_destination_injective destination dst
    (written.symm.trans (defines.trans (production_key_destination keyed)))
  rw [← same]
  exact checked_fixed_key_result checked (List.mem_of_getElem? originalRow)
    (List.mem_of_getElem? originalAt) expects


/-- Equal keys preserve the destination annotation when the implicit key
representations have been checked. -/
theorem equal_key_result_representation {f : ssa.SsaFunction}
    {firstInstr secondInstr : ssa.SsaInstr} {key : opt.gvn.Key} {first second : ssa.ValId}
    (firstKey : opt.gvn.key_of f.val_types.deref firstInstr = ok (some (key, first)))
    (secondKey : opt.gvn.key_of f.val_types.deref secondInstr = ok (some (key, second)))
    (firstResult : key.op ∈ [6#u8, 14#u8, 15#u8, 16#u8] →
      f.val_types.val[first.val]? = some (if key.op == 6#u8 then .I64 else .Term))
    (secondResult : key.op ∈ [6#u8, 14#u8, 15#u8, 16#u8] →
      f.val_types.val[second.val]? = some (if key.op == 6#u8 then .I64 else .Term)) :
    f.val_types.val[first.val]? = f.val_types.val[second.val]? := by
  by_cases implicitType : key.op ∈ [6#u8, 14#u8, 15#u8, 16#u8]
  · exact (firstResult implicitType).trans (secondResult implicitType).symm
  · exact (keyType firstKey implicitType).symm.trans (keyType secondKey implicitType)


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
    exact binary_reference_rewrite (op := selectedArithmetic (valueTypeImpl f dst) .add)
      (exit := continuationImpl f base failure) lowered (reads replacedLeft) (reads replacedRight)
  case Sub dst lhs rhs failure =>
    obtain ⟨newLeft, replacedLeft, newRight, replacedRight, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    exact binary_reference_rewrite (op := selectedArithmetic (valueTypeImpl f dst) .sub)
      (exit := continuationImpl f base failure) lowered (reads replacedLeft) (reads replacedRight)
  case Mul dst lhs rhs failure =>
    obtain ⟨newLeft, replacedLeft, newRight, replacedRight, final⟩ := rewrite
    have same := Result.ok_injective final
    subst rewritten
    exact binary_reference_rewrite (op := selectedArithmetic (valueTypeImpl f dst) .mul)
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
        some (operationImpl entry .cmpI64Eq dst
          [CoreToFullSsa.operand entry newLeft, CoreToFullSsa.operand entry newRight] none) else none)
    rw [typeLeft, typeRight]
    simp only [CoreToFullSsa.instr] at lowered
    split at lowered
    · rename_i accepts
      rw [ite_eq_left accepts]
      exact binary_reference_rewrite (op := .cmpI64Eq) (exit := some none)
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
        some (operationImpl entry .cmpI64Lt dst
          [CoreToFullSsa.operand entry newLeft, CoreToFullSsa.operand entry newRight] none) else none)
    rw [typeLeft, typeRight]
    simp only [CoreToFullSsa.instr] at lowered
    split at lowered
    · rename_i accepts
      rw [ite_eq_left accepts]
      exact binary_reference_rewrite (op := .cmpI64Lt) (exit := some none)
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

private theorem reference_module_lookup_missing {core : ssa.SsaProgram}
    {m : Nat} {modules : List Nat} {rows : List (Nat × Array Block)}
    (compiled : List.Forall₂ (fun id row => referenceModuleCode core id = some row) modules rows)
    (missing : m ∉ modules) : rows.lookup m = none := by
  induction compiled with
  | nil => rfl
  | @cons id row _ _ lowered _ ih =>
    obtain ⟨key, body⟩ := row
    cases reference_module_key lowered
    have different : (m == id) = false := beq_eq_false_iff_ne.mpr
      (fun equal => missing (equal ▸ List.mem_cons_self))
    simp only [List.lookup, different]
    exact ih (fun tail => missing (List.mem_cons_of_mem _ tail))

private theorem reference_program_unlisted_module {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {m : Nat}
    (run : CoreToFullSsa.program core externals = some program)
    (missing : m ∉ core.functions.val.map (·.mod_atom.val)) :
    program.blocks m = #[] := by
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  let resolve := fun (modAtom : Nat) (id : ssa.FuncId) => findEntry (moduleLayout core modAtom) id
  change (do
    let rows ← modules.mapM (referenceModuleCode core)
    some {
      blocks := fun modAtom => (rows.lookup modAtom).getD #[]
      atomTable := core.atom_table.val
      funs := (CoreToFullSsa.programLink core).funs
      exports := fun modAtom fnAtom arity =>
        match (CoreToFullSsa.programLink core).exportId modAtom fnAtom arity with
        | some id => ((resolve modAtom id).map Export.function).getD .undefined
        | none => externals modAtom fnAtom arity
    }) = some program at run
  cases found : modules.mapM (referenceModuleCode core) with
  | none => rw [found] at run; cases run
  | some rows =>
    rw [found] at run
    have shape := congrArg Program.blocks (Option.some.inj run)
    have absent : m ∉ modules := by simpa [modules] using missing
    have noneAt := reference_module_lookup_missing (List.mapM_eq_some_iff_forall₂.mp found) absent
    have same := congrFun shape m
    change (rows.lookup m).getD #[] = program.blocks m at same
    rw [noneAt] at same
    exact same.symm

private theorem placed_reference_contains {core : ssa.SsaProgram} {start pc : Nat}
    {functions : List ssa.SsaFunction} {members : List (Array Block)} {actual : Block}
    (compiled : List.Forall₂ (fun location code => referenceMemberCode core location = some code)
      (placeFunctions functions start) members)
    (initial : Array Block) (prefixAt : initial.size = start) (notPrefix : start ≤ pc)
    (read : (members.foldl (· ++ ·) initial)[pc]? = some actual) :
    ∃ f base body, f ∈ functions ∧ (f, base) ∈ placeFunctions functions start ∧
      referenceMemberCode core (f, base) = some body ∧
      base ≤ pc ∧ body[pc - base]? = some actual := by
  induction functions generalizing start members initial with
  | nil =>
    change List.Forall₂ _ [] members at compiled
    cases compiled
    simp only [List.foldl_nil] at read
    have within := (Array.getElem?_eq_some_iff.mp read).1
    omega
  | cons f rest ih =>
    change List.Forall₂ _ ((f, start) :: placeFunctions rest (blockPc f start f.blocks.val.length))
      members at compiled
    cases compiled with
    | cons lowered tail =>
      rename_i body bodies
      rw [List.foldl_cons] at read
      have nextAt : (initial ++ body).size = blockPc f start f.blocks.val.length := by
        rw [Array.size_append, prefixAt, reference_member_width lowered]
      by_cases here : pc < (initial ++ body).size
      · rw [reference_append_keeps_prefix _ _ _ here, Array.getElem?_append_right (prefixAt.symm ▸ notPrefix),
          prefixAt] at read
        exact ⟨f, start, body, List.mem_cons_self, List.mem_cons_self, lowered, notPrefix, read⟩
      · have later : blockPc f start f.blocks.val.length ≤ pc := nextAt ▸ Nat.le_of_not_gt here
        obtain ⟨next, base, code, member, located, lowered, inside, found⟩ :=
          ih tail (initial ++ body) nextAt later read
        exact ⟨next, base, code, List.mem_cons_of_mem _ member, List.mem_cons_of_mem _ located,
          lowered, inside, found⟩

/-- Every occupied program counter of the actual reference linker belongs
to a concrete CoreSSA function at its actual module placement. -/
theorem linked_reference_pc_origin {core : ssa.SsaProgram} {externals : Exports}
    {program : Program} {m pc : Nat} {actual : Block}
    (run : CoreToFullSsa.program core externals = some program)
    (read : (program.blocks m)[pc]? = some actual) :
    ∃ (f : ssa.SsaFunction) (base : Nat) (code : ReferenceFunctionCode program f base),
      f ∈ core.functions.val ∧ f.mod_atom.val = m ∧ (f, base) ∈ moduleLayout core m ∧
      code.resolve = (fun _ => none) ∧ code.link = CoreToFullSsa.programLink core ∧
      base ≤ pc ∧ code.compiled[pc - base]? = some actual := by
  have known : m ∈ core.functions.val.map (·.mod_atom.val) := by
    by_contra missing
    rw [reference_program_unlisted_module run missing] at read
    simp at read
  have lowers := reference_program_module run known
  change (do
    let rows ← (moduleLayout core m).mapM (referenceMemberCode core)
    some (m, rows.foldl (· ++ ·) #[])) = some (m, program.blocks m) at lowers
  cases compiled : (moduleLayout core m).mapM (referenceMemberCode core) with
  | none => rw [compiled] at lowers; cases lowers
  | some rows =>
    rw [compiled] at lowers
    change some (m, rows.foldl (· ++ ·) #[]) = some (m, program.blocks m) at lowers
    have content : rows.foldl (· ++ ·) #[] = program.blocks m :=
      congrArg Prod.snd (Option.some.inj lowers)
    rw [← content] at read
    let functions := core.functions.val.filter (fun g => g.mod_atom.val == m)
    have located : List.Forall₂ (fun location code => referenceMemberCode core location = some code)
        (placeFunctions functions 0) rows := List.mapM_eq_some_iff_forall₂.mp compiled
    obtain ⟨f, base, body, member, placed, lowered, within, atOffset⟩ :=
      placed_reference_contains (pc := pc) located #[] rfl (Nat.zero_le _) read
    have ⟨source, moduleEq⟩ := List.mem_filter.mp member
    have moduleAt : f.mod_atom.val = m := beq_iff_eq.mp moduleEq
    have pairAt : (f, base) ∈ moduleLayout core m := placed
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
    (found : (CoreToFullSsa.programLink core).callee id = some (f, pc)) :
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
    {entry : LocalFunEntry} (found : (CoreToFullSsa.programLink core).funs m id = some entry) :
    ∃ f, (f, entry.pc) ∈ moduleLayout core m := by
  let captures := (coreLowering% captureCounts) core
  let resolve (f : ssa.SsaFunction) : Option LocalFunEntry := do
    if f.id.val ≠ id ∨ f.mod_atom.val ≠ m then none else
      let n ← captures.lookup id
      if n > f.param_types.val.length then none else
        match f.conv with
        | .UnboxedWorker => none
        | .Boxed => do
          let pc ← findEntry (moduleLayout core m) f.id
          some ⟨pc, ⟨f.param_types.val.length - n, n⟩⟩
  change (do let f ← core.functions.val[id]?; resolve f : Option LocalFunEntry) = some entry at found
  cases row : core.functions.val[id]? with
  | none => rw [row] at found; cases found
  | some f =>
    rw [row] at found
    change resolve f = some entry at found
    unfold resolve at found
    split at found
    · cases found
    · cases number : captures.lookup id with
      | none => rw [number] at found; cases found
      | some count =>
        rw [number] at found
        change (if count > f.param_types.val.length then none else _) = some entry at found
        split at found
        · cases found
        · cases conv : f.conv with
          | UnboxedWorker => rw [conv] at found; cases found
          | Boxed =>
            rw [conv] at found
            cases address : findEntry (moduleLayout core m) f.id with
            | none => rw [address] at found; cases found
            | some pc =>
              rw [address] at found
              have same : (⟨pc, ⟨f.param_types.val.length - count, count⟩⟩ : LocalFunEntry) = entry :=
                Option.some.inj found
              cases same
              exact find_entry_location address

end BeamcProofs.Opt.FullPassSound.Gvn
