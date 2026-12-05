import BeamcProofs.Opt.Extracted.LiftCompare
import BeamcProofs.Opt.Extracted.ProgramSimulation
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceCfg

namespace BeamcProofs.Sim.BeamToSsa.LiftSsaExt

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted

inductive Primitive where
  | reference (op : Spec.Prim)
  | comparison (names : List String) (op : ssa.CmpOp)
  | isAtom
  | isTuple
  | isCons
  | isNil
  | tupleArity (count : Nat)

def prim (names : List String) (op : ssa.PrimOp) : Option Primitive :=
  match CoreToFullSsa.prim op with
  | some old => some (.reference old)
  | none =>
    match op with
    | .Cmp kind => some (.comparison names kind)
    | .TypeTest .Atom => some .isAtom
    | .TypeTest .Tuple => some .isTuple
    | .TypeTest .NonEmptyList => some .isCons
    | .TypeTest .Nil => some .isNil
    | .TestArity n => some (.tupleArity n.val)
    | _ => none

theorem prim_reference {names : List String} {op : ssa.PrimOp} {old : Spec.Prim}
    (existing : CoreToFullSsa.prim op = some old) :
    prim names op = some (.reference old) := by
  simp [prim, existing]

def Primitive.eval (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Primitive → List FullVal → PrimOutcome World
  | .reference op, args => op.eval runtime caller process args
  | .comparison names kind, [left, right] =>
    match LiftCompare.comparisonResult names left right kind with
    | some answer => .values [.bool answer] process
    | none => .malformed
  | .isAtom, [value] => .values [.bool (match value with | .atom _ => true | _ => false)] process
  | .isTuple, [value] => .values [.bool (match value with | .tuple _ => true | _ => false)] process
  | .isCons, [value] => .values [.bool (match value with | .cons _ _ => true | _ => false)] process
  | .isNil, [value] => .values [.bool (match value with | .nil => true | _ => false)] process
  | .tupleArity n, [value] =>
    .values [.bool (match value with | .tuple fields => fields.length == n | _ => false)] process
  | _, _ => .malformed

inductive Block where
  | reference (block : FullSsa.Block)
  | primitive (op : Primitive) (args : List FullSsa.Operand)
    (writes : List Nat) (failure : Option Nat)
  | landing (kind : HandlerKind) (writes : List Nat)

local elab "coreLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

/-- Existing instruction translations take precedence. New primitives keep the
same operands, destinations, exceptional continuations and instruction width. -/
def instr (names : List String) (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (i : ssa.SsaInstr) (link : CoreToFullSsa.Link) : Option Block :=
  match CoreToFullSsa.instr f base entry i link with
  | some old => some (.reference old)
  | none => do
    let .Prim dsts op args fail := i | none
    let writes := dsts.val.map (CoreToFullSsa.slot entry)
    match op, args.val, fail with
    | .GetException, [], none => some (.landing .tryHandler writes)
    | .CatchValue, [], none => some (.landing .catchHandler writes)
    | _, _, _ => do
      let translated ← prim names op
      let failure ← (coreLowering% continuation) f base fail
      return .primitive translated (args.val.map (CoreToFullSsa.operand entry)) writes failure

theorem instr_reference {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {i : ssa.SsaInstr} {link : CoreToFullSsa.Link}
    {old : FullSsa.Block} (existing : CoreToFullSsa.instr f base entry i link = some old) :
    instr names f base entry i link = some (.reference old) := by
  simp [instr, existing]

private def block (names : List String) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : CoreToFullSsa.Link) (source : ssa.SsaBlock) :
    Option (List Block) := do
  let body ← source.instrs.val.mapM fun i => instr names f base entry i link
  let tail ← CoreToFullSsa.term f base entry (fun _ => none) source.term link
  return body ++ [.reference (.control tail)]

def function (names : List String) (f : ssa.SsaFunction) (base : Nat)
    (link : CoreToFullSsa.Link) : Option (Array Block) := do
  let entry ← f.blocks.val.head?
  let blocks ← f.blocks.val.mapM (block names f base entry.params.val link)
  return blocks.flatten.toArray

inductive Program where
  | reference (code : FullSsa.Program)
  | extended (tables : FullSsa.Program) (blocks : Nat → Array Block)

def Program.fetch (program : Program) (point : Point) : Option Block :=
  match program with
  | .reference code => (code.blocks point.modAtom)[point.pc]?.map .reference
  | .extended _ code => (code point.modAtom)[point.pc]?

def Program.tables : Program → FullSsa.Program
  | .reference code | .extended code _ => code

private def moduleCode (core : ssa.SsaProgram) (m : Nat) : Option (Nat × Array Block) := do
  let link := CoreToFullSsa.programLink core
  let code ← ((coreLowering% moduleLayout) core m).mapM fun (f, base) =>
    function core.atom_table.val f base link
  return (m, code.foldl (· ++ ·) #[])

private def extendedProgram (core : ssa.SsaProgram) (external : Exports) : Option Program := do
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  let link := CoreToFullSsa.programLink core
  let rows ← modules.mapM (moduleCode core)
  let tables : FullSsa.Program := {
    blocks := fun _ => #[]
    atomTable := core.atom_table.val
    funs := link.funs
    exports := fun m n a =>
      match link.exportId m n a with
      | some id =>
        (((coreLowering% findEntry) ((coreLowering% moduleLayout) core m) id).map
          Export.function).getD .undefined
      | none => external m n a
  }
  return .extended tables (fun m => (rows.lookup m).getD #[])

def program (core : ssa.SsaProgram) (external : Exports) : Option Program :=
  match CoreToFullSsa.program core external with
  | some old => some (.reference old)
  | none => extendedProgram core external

theorem program_reference {core : ssa.SsaProgram} {external : Exports} {old : FullSsa.Program}
    (existing : CoreToFullSsa.program core external = some old) :
    program core external = some (.reference old) := by
  simp [program, existing]

open BeamcProofs.Opt.FullPassSound.Gvn (instructionCount lowered_block_pc)

private theorem block_width {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {source : ssa.SsaBlock}
    {result : List Block} (lowered : block names f base entry link source = some result) :
    result.length = source.instrs.val.length + 1 := by
  unfold block at lowered
  obtain ⟨body, bodyRun, tailRun⟩ := Option.bind_eq_some_iff.mp lowered
  obtain ⟨tail, _, placed⟩ := Option.bind_eq_some_iff.mp tailRun
  rw [← Option.some.inj placed, List.length_append, List.length_singleton,
    ← (List.mapM_eq_some_iff_forall₂.mp bodyRun).length_eq]

private theorem blocks_width {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {source : List ssa.SsaBlock} {lowered : List (List Block)}
    (related : List.Forall₂ (fun source code => block names f base entry link source = some code)
      source lowered) :
    lowered.flatten.length = instructionCount source + source.length := by
  induction related with
  | nil => rfl
  | cons compiled _ ih =>
    simp only [List.flatten_cons, List.length_append, block_width compiled, List.length_cons,
      instructionCount, List.map_cons, List.sum_cons] at *
    omega

private theorem mapM_at {α β : Type} {lower : α → Option β}
    {input : List α} {output : List β} {index : Nat} {x : α}
    (run : input.mapM lower = some output) (seen : input[index]? = some x) :
    ∃ y, output[index]? = some y ∧ lower x = some y := by
  have relation := List.mapM_eq_some_iff_forall₂.mp run
  clear run
  induction relation generalizing index with
  | nil => simp at seen
  | @cons head result source rest first linked ih =>
    cases index with
    | zero =>
      change some head = some x at seen
      cases Option.some.inj seen
      exact ⟨result, rfl, first⟩
    | succ index =>
      exact ih seen

/-- The extended function compiler uses the reference block offsets. Both
the last instruction and the control instruction occupy their actual PCs. -/
theorem function_block {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {link : CoreToFullSsa.Link} {out : Array Block} {row : Nat} {source : ssa.SsaBlock}
    (lowered : function names f base link = some out)
    (atRow : f.blocks.val[row]? = some source) :
    ∃ (entry : ssa.SsaBlock) (body : List Block) (term : FullSsa.Term),
      f.blocks.val.head? = some entry ∧
      source.instrs.val.mapM (fun i => instr names f base entry.params.val i link) = some body ∧
      CoreToFullSsa.term f base entry.params.val (fun _ => none) source.term link = some term ∧
      ∀ i ≤ body.length, out[CoreToFullSsa.blockPc f base row - base + i]? =
        (body ++ [.reference (.control term)])[i]? := by
  let before := f.blocks.val.take row
  let after := f.blocks.val.drop (row + 1)
  have inside := (List.getElem?_eq_some_iff.mp atRow).1
  have length : before.length = row := by simp [before, Nat.min_eq_left (Nat.le_of_lt inside)]
  have splitRows : f.blocks.val = before ++ source :: after := by
    have splitAt := List.take_append_drop row f.blocks.val
    rw [List.drop_eq_getElem_cons inside, (List.getElem?_eq_some_iff.mp atRow).2] at splitAt
    exact splitAt.symm
  obtain ⟨entry, head, lowered⟩ := Option.bind_eq_some_iff.mp lowered
  let compileBlock := block names f base entry.params.val link
  change (do
    let rows ← f.blocks.val.mapM compileBlock
    some rows.flatten.toArray) = _ at lowered
  rw [splitRows, List.mapM_append] at lowered
  obtain ⟨rows, ready, outEq⟩ := Option.bind_eq_some_iff.mp lowered
  cases prep : before.mapM compileBlock with
  | none => simp [prep] at ready
  | some earlierCode =>
    cases rowRun : compileBlock source with
    | none => simp [prep, rowRun] at ready
    | some current =>
      cases tailRun : after.mapM compileBlock with
      | none => simp [prep, rowRun, tailRun] at ready
      | some suffix =>
        have rowsEq : earlierCode ++ current :: suffix = rows := by
          simpa [prep, rowRun, tailRun] using ready
        obtain ⟨body, bodyRun, rowCode⟩ := Option.bind_eq_some_iff.mp rowRun
        obtain ⟨term, termRun, placed⟩ := Option.bind_eq_some_iff.mp rowCode
        refine ⟨entry, body, term, head, bodyRun, termRun, ?_⟩
        intro i present
        have size := blocks_width (List.mapM_eq_some_iff_forall₂.mp prep)
        have offset : CoreToFullSsa.blockPc f base row - base + i = earlierCode.flatten.length + i := by
          rw [← length, lowered_block_pc splitRows, size]
          omega
        rw [← Option.some.inj outEq, ← rowsEq, ← Option.some.inj placed, List.flatten_append,
          List.flatten_cons, List.getElem?_toArray, offset, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using Nat.lt_succ_of_le present)]

private theorem function_width {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {link : CoreToFullSsa.Link} {out : Array Block}
    (lowered : function names f base link = some out) :
    base + out.size = CoreToFullSsa.blockPc f base f.blocks.val.length := by
  obtain ⟨entry, _, lowered⟩ := Option.bind_eq_some_iff.mp lowered
  obtain ⟨rows, built, output⟩ := Option.bind_eq_some_iff.mp lowered
  rw [← Option.some.inj output]
  have size := blocks_width (List.mapM_eq_some_iff_forall₂.mp built)
  have fold (bs : List ssa.SsaBlock) (start : Nat) :
      bs.foldl (fun pc b => pc + b.instrs.val.length + 1) start =
        start + (instructionCount bs + bs.length) := by
    induction bs generalizing start with
    | nil => rfl
    | cons block rest ih =>
      simp only [List.foldl_cons, ih, instructionCount, List.map_cons, List.sum_cons, List.length_cons]
      omega
  simp only [List.size_toArray, size, CoreToFullSsa.blockPc, List.take_length, fold]

private theorem append_keeps_prefix (more : List (Array Block)) (initial : Array Block)
    (i : Nat) (inside : i < initial.size) :
    (more.foldl (· ++ ·) initial)[i]? = initial[i]? := by
  induction more generalizing initial with
  | nil => rfl
  | cons next rest ih =>
    rw [List.foldl_cons, ih (initial ++ next) (by simp only [Array.size_append]; omega),
      Array.getElem?_append_left inside]

private def memberCode (core : ssa.SsaProgram) (location : ssa.SsaFunction × Nat) :=
  function core.atom_table.val location.1 location.2 (CoreToFullSsa.programLink core)

private theorem place_function {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {functions : List ssa.SsaFunction} {start : Nat} {members : List (Array Block)}
    (present : f ∈ functions)
    (compiled : List.Forall₂ (fun location code => memberCode core location = some code)
      ((coreLowering% placeFunctions) functions start) members)
    (initial : Array Block) (initialWidth : initial.size = start) :
    ∃ base code, memberCode core (f, base) = some code ∧
      ∀ i < code.size, (members.foldl (· ++ ·) initial)[base + i]? = code[i]? := by
  induction functions generalizing start members initial with
  | nil => simp at present
  | cons current remaining ih =>
    change List.Forall₂ _ ((current, start) :: (coreLowering% placeFunctions) remaining
      (CoreToFullSsa.blockPc current start current.blocks.val.length)) members at compiled
    cases compiled with
    | cons bodyRun restRun =>
      rename_i body rest
      rcases List.mem_cons.mp present with rfl | later
      · refine ⟨start, body, bodyRun, ?_⟩
        intro i inside
        rw [List.foldl_cons, append_keeps_prefix _ _ _
          (by simpa [Array.size_append, initialWidth] using inside),
          Array.getElem?_append_right (by omega), initialWidth, Nat.add_sub_cancel_left]
      · have width := function_width bodyRun
        have nextWidth : (initial ++ body).size =
            CoreToFullSsa.blockPc current start current.blocks.val.length := by
          rw [Array.size_append, initialWidth]
          exact width
        exact ih later restRun (initial ++ body) nextWidth

private theorem module_lookup {core : ssa.SsaProgram} {m : Nat}
    {modules : List Nat} {rows : List (Nat × Array Block)}
    (encoded : List.Forall₂ (fun moduleId row => moduleCode core moduleId = some row) modules rows)
    (known : m ∈ modules) :
    ∃ code, rows.lookup m = some code ∧ moduleCode core m = some (m, code) := by
  induction encoded with
  | nil => simp at known
  | @cons moduleId row rest data first _ ih =>
    obtain ⟨members, _, rowEq⟩ := Option.bind_eq_some_iff.mp first
    obtain rfl := (Option.some.inj rowEq).symm
    by_cases same : m = moduleId
    · subst moduleId
      exact ⟨_, by simp, first⟩
    · obtain ⟨code, found, placed⟩ := ih (by simpa [same] using known)
      exact ⟨code, by simp [List.lookup, beq_eq_false_iff_ne.mpr same, found], placed⟩

/-- The extended module linker selects a concrete position for each
installed function, using the same block-width layout as the reference. -/
theorem linked_function {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {blocks : Nat → Array Block} {f : ssa.SsaFunction}
    (run : program core external = some (.extended tables blocks))
    (member : f ∈ core.functions.val) :
    ∃ base body, function core.atom_table.val f base (CoreToFullSsa.programLink core) = some body ∧
      ∀ i < body.size, (blocks f.mod_atom.val)[base + i]? = body[i]? := by
  unfold program at run
  split at run
  · cases run
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  have known : f.mod_atom.val ∈ modules := by
    simpa only [modules, List.mem_eraseDups] using List.mem_map.mpr ⟨f, member, rfl⟩
  obtain ⟨rows, lowered, built⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_, rowsRead, encoded⟩ := module_lookup (List.mapM_eq_some_iff_forall₂.mp lowered) known
  obtain ⟨members, loweredMembers, moduleEq⟩ := Option.bind_eq_some_iff.mp encoded
  have rowsEq := congrArg Prod.snd (Option.some.inj moduleEq)
  have content : blocks f.mod_atom.val = members.foldl (· ++ ·) #[] := by
    have same := (Program.extended.inj (Option.some.inj built)).2
    rw [← same]
    simpa [rowsRead] using rowsEq.symm
  have present : f ∈ core.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) := by
    simp [member]
  obtain ⟨base, body, placed, read⟩ := place_function present
    (List.mapM_eq_some_iff_forall₂.mp loweredMembers) #[] rfl
  exact ⟨base, body, placed, fun i inside => content ▸ read i inside⟩

/-- Every instruction and the terminator in a retained row share the same
placement, including a row with an empty instruction list. -/
theorem linked_row {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {blocks : Nat → Array Block} {f : ssa.SsaFunction}
    {row : Nat} {source : ssa.SsaBlock}
    (run : program core external = some (.extended tables blocks))
    (member : f ∈ core.functions.val) (atRow : f.blocks.val[row]? = some source) :
    ∃ (base : Nat) (entry : ssa.SsaBlock) (term : FullSsa.Term),
      f.blocks.val.head? = some entry ∧
      CoreToFullSsa.term f base entry.params.val (fun _ => none) source.term (CoreToFullSsa.programLink core) =
        some term ∧
      (blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base row + source.instrs.val.length]? =
        some (.reference (.control term)) ∧
      ∀ (index : Nat) instruction, source.instrs.val[index]? = some instruction →
        ∃ actual, instr core.atom_table.val f base entry.params.val instruction (CoreToFullSsa.programLink core) =
          some actual ∧ (blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base row + index]? = some actual := by
  obtain ⟨base, compiled, one, lookup⟩ := linked_function run member
  obtain ⟨entry, body, term, entryAt, lowered, terminator, placements⟩ :=
    function_block one atRow
  have width := (List.mapM_eq_some_iff_forall₂.mp lowered).length_eq
  have baseLe : base ≤ CoreToFullSsa.blockPc f base row := by
    by_cases zero : row = 0
    · simp [zero, CoreToFullSsa.blockPc]
    · exact Nat.le_of_lt (CoreToFullSsa.blockPc_pos (Nat.pos_of_ne_zero zero)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atRow).1))
  have find (i : Nat) (inside : i ≤ body.length) (operation : Block)
      (found : (body ++ [.reference (.control term)])[i]? = some operation) :
      (blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base row + i]? = some operation := by
    have relative := (placements i inside).trans found
    have absolute := lookup _ (Array.getElem?_eq_some_iff.mp relative).1
    simpa only [relative, ← Nat.add_assoc, Nat.add_sub_cancel' baseLe] using absolute
  refine ⟨base, entry, term, entryAt, terminator, ?_, ?_⟩
  · rw [width]
    exact find body.length (Nat.le_refl _) _ (by simp)
  · intro index instruction atIndex
    obtain ⟨actual, atBody, translated⟩ := mapM_at lowered atIndex
    have inside := (List.getElem?_eq_some_iff.mp atBody).1
    exact ⟨actual, translated, find index (Nat.le_of_lt inside) _ ((List.getElem?_append_left inside).trans atBody)⟩

/-- A retained extended instruction and its block terminator are fetched
at positions computed by the actual whole-program linker. -/
theorem linked_block {core : ssa.SsaProgram} {external : Exports}
    {tables : FullSsa.Program} {blocks : Nat → Array Block} {f : ssa.SsaFunction}
    {row index : Nat} {source : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (run : program core external = some (.extended tables blocks))
    (member : f ∈ core.functions.val) (atRow : f.blocks.val[row]? = some source)
    (atIndex : source.instrs.val[index]? = some instruction) :
    ∃ (base : Nat) (entry : List ssa.ValId) (body : Block) (term : FullSsa.Term),
      instr core.atom_table.val f base entry instruction (CoreToFullSsa.programLink core) = some body ∧
      CoreToFullSsa.term f base entry (fun _ => none) source.term (CoreToFullSsa.programLink core) =
        some term ∧
      (blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base row + index]? = some body ∧
      (blocks f.mod_atom.val)[CoreToFullSsa.blockPc f base row + source.instrs.val.length]? =
        some (.reference (.control term)) := by
  obtain ⟨base, entry, term, _, terminator, termAt, bodyAt⟩ := linked_row run member atRow
  obtain ⟨actual, translated, placed⟩ := bodyAt index instruction atIndex
  exact ⟨base, entry.params.val, actual, term, translated, terminator, placed, termAt⟩

/-- Values returned by the two production exception readers. Both consume the
pending exception, including the slot of the handler that caught it. -/
def landingValues (runtime : Runtime World) (kind : HandlerKind) (exc : Exception) : List FullVal :=
  match kind with
  | .tryHandler => [.atom (Beam.classAtom exc.cls), exc.reason, .rawStacktrace exc.cls exc.stacktrace]
  | .catchHandler =>
    [match exc.cls with
    | .throw => exc.reason
    | .exit => .tuple [.atom runtime.exceptionExitAtom, exc.reason]
    | .error => .tuple [.atom runtime.exceptionExitAtom, .tuple [exc.reason, exc.stacktrace]]]

/-- At an edge emitted by `exc_edge`, the exception payload remains live
through the synthetic jump to the reader. Ordinary guard-failure edges
have no such payload. The handler carries the source slot and kind. -/
def exceptionEdge (runtime : Runtime World) (s : State World) (target : Nat)
    (handler : Handler) (exc : Exception) : TracedStep (State World) :=
  jump runtime { s with frame := { s.frame with caught := some (handler, exc) } } target

def exec (runtime : Runtime World) (tables : FullSsa.Program) (s : State World) :
    Block → TracedStep (State World)
  | .reference block => FullSsa.exec runtime tables s block
  | .primitive op args writes failure =>
    match args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => .stuck
    | some values =>
      match op.eval runtime s.currentModule s.process values with
      | .malformed => .stuck
      | .values defs process events =>
        match FullSsa.bindResults s.frame.regs writes defs with
        | none => .stuck
        | some regs => .next events { s.advance.withRegs regs with process }
      | .failed exception process events =>
        let next := { s with process }
        (match failure with
          | some target => jump runtime next target
          | none => next.raise exception).prepend events
  | .landing kind writes =>
    match s.frame.caught with
    | some (handler, exc) =>
      if handler.kind = kind then
        match FullSsa.bindResults s.frame.regs writes (landingValues runtime kind exc) with
        | some regs => .next [] { s.advance with frame := { s.advance.frame with regs, caught := none } }
        | none => .stuck
      else .stuck
    | none => .stuck

def step (runtime : Runtime World) (p : Program) (s : State World) : TracedStep (State World) :=
  match p with
  | .reference old => FullSsa.step runtime old s
  | .extended tables blocks =>
    match (blocks s.currentModule)[s.frame.point.pc]? with
    | none => .stuck
    | some block => exec runtime tables s block

theorem step_reference (runtime : Runtime World) (p : FullSsa.Program) (s : State World) :
    step runtime (.reference p) s = FullSsa.step runtime p s := rfl

theorem step_of_fetch (runtime : Runtime World) (p : Program) (s : State World) {block : Block}
    (fetched : p.fetch s.frame.point = some block) :
    step runtime p s = exec runtime p.tables s block := by
  cases p with
  | reference code =>
    obtain ⟨original, atCode, equal⟩ := Option.map_eq_some_iff.mp fetched
    subst block
    simp [step, FullSsa.step, State.currentModule, atCode, Program.tables, exec]
  | extended tables blocks =>
    simp [step, State.currentModule, show (blocks s.frame.point.modAtom)[s.frame.point.pc]? = _ from fetched,
      Program.tables]

theorem landing_step (runtime : Runtime World) (p : Program) (s : State World)
    {handler : Handler} {exc : Exception} {kind : HandlerKind} {writes : List Nat} {regs : RegFile}
    (atCode : p.fetch s.frame.point = some (.landing kind writes))
    (caught : s.frame.caught = some (handler, exc)) (kindEq : handler.kind = kind)
    (written : FullSsa.bindResults s.frame.regs writes (landingValues runtime kind exc) = some regs) :
    step runtime p s = .next [] { s.advance with frame := { s.advance.frame with regs, caught := none } } := by
  rw [step_of_fetch runtime p s atCode]
  simp [exec, caught, kindEq, written]

/-- Both program representations can fetch a primitive with its operands,
destination slots and failure continuation intact. -/
inductive PrimitiveBlock : Primitive → List FullSsa.Operand → List Nat → Option Nat → Block → Prop
  | reference (op : Spec.Prim) (args : List FullSsa.Operand) (writes : List Nat) (failure : Option Nat) :
      PrimitiveBlock (.reference op) args writes failure (.reference (.prim ⟨op, args, writes, failure⟩))
  | extended (op : Primitive) (args : List FullSsa.Operand) (writes : List Nat) (failure : Option Nat) :
      PrimitiveBlock op args writes failure (.primitive op args writes failure)

/-- The production compare instruction evaluates the boxed comparison into
the very SSA slot consumed by its conditional terminator. -/
theorem comparison_instruction {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {names : List String}
    {kind : ssa.CmpOp} {dst lhs rhs : ssa.ValId} {code : ssa.SsaInstr}
    (emitted : ssa.lift.comparison_instr dst kind lhs rhs = Result.ok code) :
    instr names f base entry code link =
      some (.primitive (.comparison names kind)
        [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs]
        [CoreToFullSsa.slot entry dst] none) := by
  obtain ⟨dsts, args, rfl, destinations, operands⟩ := LiftCompare.comparison_emission emitted
  change (match CoreToFullSsa.instr f base entry
      (.Prim dsts (.Cmp kind) args none) link with
    | some old => some (Block.reference old)
    | none => some (Block.primitive (.comparison names kind)
        (args.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) none)) = _
  simp [CoreToFullSsa.instr, CoreToFullSsa.prim, destinations, operands]

/-- A boolean-producing primitive followed by its branch executes the
edge selected by that exact boolean slot. -/
theorem boolean_branch_transfer (runtime : Runtime World) (program : Program) (target : State World)
    {op : Primitive} {operands : List FullSsa.Operand} {terms : List FullVal}
    {dst : Nat} {yes no : FullSsa.Edge} {passes : Bool} {values : List (Nat × FullVal)}
    {test : Block} (compareAt : program.fetch target.frame.point = some test)
    (testShape : PrimitiveBlock op operands [dst] none test)
    (branchAt : program.fetch target.advance.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readOperands : operands.mapM (FullSsa.Operand.read target.frame.regs) = some terms)
    (evaluates : op.eval runtime target.currentModule target.process terms =
      .values [.bool passes] target.process [])
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    let taken := (if passes then yes else no).target
    let afterWrites := (target.advance.withRegs (values.foldl (fun regs (slot, value) =>
      regs.write slot value) (target.frame.regs.write dst (.bool passes))))
    ∃ trace next, jump runtime afterWrites taken = .next trace next ∧
      ProgramSimulation.Steps (step runtime program) target trace next := by
  dsimp only
  let compared := target.advance.withRegs (target.frame.regs.write dst (.bool passes))
  have first : step runtime program target = .next [] compared := by
    rw [step_of_fetch runtime program target compareAt]
    cases testShape
    case reference =>
      change Spec.Prim.eval runtime target.currentModule target.process _ _ = _ at evaluates
      simp [exec, FullSsa.exec, FullSsa.execPrim, readOperands, evaluates,
        FullSsa.bindResults, compared, State.advance, State.withRegs, State.atPc]
    case extended =>
      simp [exec, readOperands, evaluates,
        FullSsa.bindResults, compared, State.advance, State.withRegs, State.atPc]
  have nextCode : program.fetch compared.frame.point =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))) := branchAt
  have readBool : (FullSsa.Operand.param (dst + 1)).read compared.frame.regs = some (.bool passes) := by
    simp [FullSsa.Operand.read, compared, State.withRegs, State.advance, State.atPc, RegFile.write]
  let written := target.advance.withRegs (values.foldl (fun regs (slot, value) =>
    regs.write slot value) (target.frame.regs.write dst (.bool passes)))
  let taken := (if passes then yes else no).target
  have second : step runtime program compared = jump runtime written taken := by
    rw [step_of_fetch runtime program compared nextCode]
    simp only [exec, FullSsa.exec, FullSsa.execTerm, readBool, FullSsa.execEdge]
    change (match (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
        (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) with
      | none => TracedStep.stuck
      | some args =>
        jump runtime (compared.withRegs (args.foldl (fun regs (slot, value) => regs.write slot value)
          (target.frame.regs.write dst (.bool passes)))) taken) = _
    rw [readEdge]
    rfl
  have continues : ∃ trace next, jump runtime written taken = .next trace next := by
    unfold jump
    split
    · rcases charged : written.charge runtime 1 with ⟨trace, state⟩
      exact ⟨trace, state.atPc taken, rfl⟩
    · exact ⟨[], written.atPc taken, rfl⟩
  obtain ⟨trace, next, jumpStep⟩ := continues
  refine ⟨trace, next, jumpStep, ?_⟩
  simpa only [List.append_nil, List.nil_append] using
    ProgramSimulation.Steps.next first (.next (second.trans jumpStep) (.refl next))

/-- A boolean-producing primitive followed by its branch executes the
edge selected by that exact boolean slot. -/
theorem boolean_branch_steps (runtime : Runtime World) (tables : FullSsa.Program)
    (blocks : Nat → Array Block) (target : State World)
    {op : Primitive} {operands : List FullSsa.Operand} {terms : List FullVal}
    {dst : Nat} {yes no : FullSsa.Edge} {passes : Bool} {values : List (Nat × FullVal)}
    (compareAt : (blocks target.currentModule)[target.frame.point.pc]? =
      some (.primitive op operands [dst] none))
    (branchAt : (blocks target.currentModule)[target.frame.point.pc + 1]? =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (readOperands : operands.mapM (FullSsa.Operand.read target.frame.regs) = some terms)
    (evaluates : op.eval runtime target.currentModule target.process terms =
      .values [.bool passes] target.process [])
    (targetForward : target.frame.point.pc + 1 < (if passes then yes else no).target)
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    ProgramSimulation.Steps (step runtime (.extended tables blocks)) target []
      ((target.withRegs (values.foldl (fun regs (slot, value) => regs.write slot value)
        (target.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target) := by
  obtain ⟨trace, next, took, steps⟩ := boolean_branch_transfer runtime (.extended tables blocks) target
    compareAt (.extended _ _ _ _) branchAt readOperands evaluates readEdge
  simp [jump, State.withRegs, State.advance, State.atPc, Nat.not_le.mpr targetForward] at took
  obtain ⟨rfl, rfl⟩ := took
  exact steps

/-- One BEAM comparison guard corresponds to the two linked operations
that compute the boolean and take the matching conditional edge. -/
theorem comparison_steps (runtime : Runtime World) (beam : FullBeam.Program)
    (tables : FullSsa.Program) (blocks : Nat → Array Block)
    (source target : State World) {kind : ssa.CmpOp} {names : List String}
    {left right : FullBeam.Src} {lhs rhs : FullSsa.Operand} {x y : FullVal}
    {failure dst : Nat} {yes no : FullSsa.Edge} {passes : Bool}
    {values : List (Nat × FullVal)}
    (decides : LiftCompare.comparisonResult names x y kind = some passes)
    (beamCode : (beam.code source.currentModule)[source.frame.point.pc]? =
      some (.exec (LiftCompare.comparisonPrim names kind) [left, right] [] (some failure)))
    (compareAt : (blocks target.currentModule)[target.frame.point.pc]? =
      some (.primitive (.comparison names kind) [lhs, rhs] [dst] none))
    (branchAt : (blocks target.currentModule)[target.frame.point.pc + 1]? =
      some (.reference (.control (.condBr (.param (dst + 1)) yes no))))
    (sourceLeft : left.read source.frame.regs = some x)
    (sourceRight : right.read source.frame.regs = some y)
    (targetLeft : lhs.read target.frame.regs = some x)
    (targetRight : rhs.read target.frame.regs = some y)
    (sourceForward : source.frame.point.pc < failure)
    (targetForward : target.frame.point.pc + 1 < (if passes then yes else no).target)
    (readEdge : (if passes then yes else no).arguments.mapM (fun (slot, operand) =>
      (operand.read (target.frame.regs.write dst (.bool passes))).map (slot, ·)) = some values) :
    FullBeam.step runtime beam source = .next [] (if passes then source.advance else source.atPc failure) ∧
    ProgramSimulation.Steps (step runtime (.extended tables blocks)) target []
      ((target.withRegs (values.foldl (fun regs (slot, value) => regs.write slot value)
        (target.frame.regs.write dst (.bool passes)))).atPc (if passes then yes else no).target) := by
  have operands : [lhs, rhs].mapM (FullSsa.Operand.read target.frame.regs) = some [x, y] := by
    simp [targetLeft, targetRight]
  have evaluates : (Primitive.comparison names kind).eval runtime target.currentModule
      target.process [x, y] = .values [.bool passes] target.process [] := by
    simp [Primitive.eval, decides]
  refine ⟨?_, boolean_branch_steps runtime tables blocks target compareAt branchAt
    operands evaluates targetForward readEdge⟩
  have observed := LiftCompare.comparison_eval runtime source.currentModule source.process names kind
    x y passes decides
  cases passes <;>
    simp [FullBeam.step, beamCode, FullBeam.exec, sourceLeft, sourceRight, observed,
      RegFile.writeMany, TracedStep.prepend, jump, Nat.not_le.mpr sourceForward,
      State.advance, State.withRegs, State.atPc]

end BeamcProofs.Sim.BeamToSsa.LiftSsaExt
