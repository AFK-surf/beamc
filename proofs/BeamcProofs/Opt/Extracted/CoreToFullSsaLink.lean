import BeamcProofs.Opt.Extracted.CoreToFullSsaExtCode
import BeamcProofs.Opt.FullPassSound.Shared.RowCompaction

/-!
# The module linker of both translations

`program` and `programExt` link modules the same way and differ only in how one
placed function turns into rows: `function f base (fun _ => none) link` for the
reference translation, `functionExt` for the full form. `programWith member`
is that shared linker, and both translations are it by `rfl`
(`program_eq_with`, `programExt_eq_with`). The layout facts are proved once
here, for any `member` whose rows fill exactly its function's PC range
(`Member.Sized`), and read off for each translation.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa.Internal (placeFunctions moduleLayout findEntry)
open BeamcProofs.Opt.FullPassSound.Gvn (instructionCount fold_blockPc)

/-- How one placed function turns into rows, given the program's link tables. -/
abbrev Member := ssa.SsaProgram → Link → ssa.SsaFunction → Nat → Option (Array Block)

def moduleCodeWith (member : Member) (p : ssa.SsaProgram) (link : Link) (modAtom : Nat) :
    Option (Nat × Array Block) := do
  let layout := moduleLayout p modAtom
  let members ← layout.mapM fun (f, base) => member p link f base
  return (modAtom, members.foldl (· ++ ·) #[])

/-- The linker shared by `program` and `programExt`. -/
def programWith (member : Member) (p : ssa.SsaProgram) (external : Exports)
    (funIndex : Option FunIndexTable := BeamcProofs.FunIndexCensus.funIndexDefault) : Option Program := do
  let modules := (p.functions.val.map (·.mod_atom.val)).eraseDups
  let link := programLink p funIndex
  let code ← modules.mapM (moduleCodeWith member p link)
  return {
    blocks := fun m => (code.lookup m).getD #[]
    atomTable := p.atom_table.val
    funs := link.funs
    exports := fun m n a =>
      match link.exportId m n a with
      | some id => ((findEntry (moduleLayout p m) id).map Export.function).getD .undefined
      | none => external m n a
  }

def referenceMember : Member := fun _ link f base => function f base (fun _ => none) link

def extMember : Member := fun p link f base => functionExt (.ofProgram p) f base link

theorem program_eq_with {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (p : ssa.SsaProgram) (external : Exports) :
    program p external funIndex = programWith referenceMember p external funIndex := rfl

theorem programExt_eq_with {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (p : ssa.SsaProgram) (external : Exports) :
    programExt p external funIndex = programWith extMember p external funIndex := rfl

/-- A member's rows fill exactly the PC range of its function's blocks. -/
def Member.Sized (member : Member) : Prop :=
  ∀ p link f base rows, member p link f base = some rows →
    blockPc f base f.blocks.val.length = base + rows.size

private theorem blocks_end (f : ssa.SsaFunction) (base : Nat) :
    blockPc f base f.blocks.val.length = base + (instructionCount f.blocks.val + f.blocks.val.length) := by
  unfold blockPc
  rw [List.take_length, fold_blockPc]
  omega

theorem referenceMember_sized : referenceMember.Sized := by
  intro p link f base rows run
  cases head : f.blocks.val.head? with
  | none => simp [referenceMember, function, head] at run
  | some entry =>
    rw [blocks_end, BeamcProofs.Opt.FullPassSound.Gvn.lowered_function_size head run]

theorem extMember_sized : extMember.Sized := by
  intro p link f base rows run
  cases head : f.blocks.val.head? with
  | none => simp [extMember, functionExt, head] at run
  | some entry =>
    rw [blocks_end, functionExt_size head run]

/-! ## Block starts -/

open BeamcProofs.Opt.FullPassSound.RowCompaction (rowOffset blockPc_rowOffset) in
/-- The block after `n` starts right after `n`'s terminator. -/
theorem blockPc_succ {f : ssa.SsaFunction} {base n : Nat} {b : ssa.SsaBlock}
    (read : f.blocks.val[n]? = some b) :
    blockPc f base (n + 1) = blockPc f base n + b.instrs.val.length + 1 := by
  rw [blockPc_rowOffset, blockPc_rowOffset]
  unfold rowOffset
  rw [List.take_succ, read]
  simp
  omega

open BeamcProofs.Opt.FullPassSound.RowCompaction (rowOffset blockPc_rowOffset) in
theorem blockPc_mono {f : ssa.SsaFunction} {base k m : Nat} (le : k ≤ m) :
    blockPc f base k ≤ blockPc f base m := by
  rw [blockPc_rowOffset, blockPc_rowOffset]
  unfold rowOffset
  have split : f.blocks.val.take m = f.blocks.val.take k ++ (f.blocks.val.take m).drop k := by
    conv_lhs => rw [← List.take_append_drop k (f.blocks.val.take m)]
    rw [List.take_take, Nat.min_eq_left le]
  rw [split, List.map_append, List.sum_append]
  omega

/-- The terminator of block `n` comes before the end of the function. -/
theorem terminator_before_end {f : ssa.SsaFunction} {base n : Nat} {b : ssa.SsaBlock}
    (read : f.blocks.val[n]? = some b) :
    blockPc f base n + b.instrs.val.length < blockPc f base f.blocks.val.length := by
  have inside := (List.getElem?_eq_some_iff.mp read).1
  have next := blockPc_succ (base := base) read
  have upto := blockPc_mono (f := f) (base := base) (show n + 1 ≤ f.blocks.val.length by omega)
  omega

/-- A block starts right after block `n`'s terminator exactly when it is block `n + 1`. -/
theorem blockPc_next_iff {f : ssa.SsaFunction} {base n row : Nat} {b : ssa.SsaBlock}
    (read : f.blocks.val[n]? = some b) (inside : row ≤ f.blocks.val.length) :
    blockPc f base row = blockPc f base n + b.instrs.val.length + 1 ↔ row = n + 1 := by
  have next := blockPc_succ (base := base) read
  constructor
  · intro same
    rcases Nat.lt_trichotomy row (n + 1) with lt | eq | gt
    · have := blockPc_mono (f := f) (base := base) (show row ≤ n by omega)
      omega
    · exact eq
    · have bound : n + 1 < f.blocks.val.length := by omega
      obtain ⟨c, readNext⟩ : ∃ c, f.blocks.val[n + 1]? = some c :=
        ⟨_, List.getElem?_eq_getElem bound⟩
      have after := blockPc_succ (base := base) readNext
      have := blockPc_mono (f := f) (base := base) (show n + 1 + 1 ≤ row by omega)
      omega
  · rintro rfl
    exact next

/-! ## Modules -/

theorem module_key {member : Member} {p : ssa.SsaProgram} {link : Link} {m key : Nat}
    {blocks : Array Block} (run : moduleCodeWith member p link m = some (key, blocks)) : key = m := by
  unfold moduleCodeWith at run
  cases rows : (moduleLayout p m).mapM (fun (f, base) => member p link f base) with
  | none => simp [rows] at run
  | some code =>
    simp only [rows, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at run
    exact run.1.symm

private theorem module_lookup {member : Member} {p : ssa.SsaProgram} {link : Link} {m : Nat}
    {modules : List Nat} {rows : List (Nat × Array Block)}
    (related : List.Forall₂ (fun moduleId row => moduleCodeWith member p link moduleId = some row)
      modules rows)
    (known : m ∈ modules) :
    ∃ blocks, rows.lookup m = some blocks ∧ moduleCodeWith member p link m = some (m, blocks) := by
  induction related with
  | nil => simp at known
  | @cons moduleId row remaining data lowered related ih =>
    obtain ⟨key, array⟩ := row
    have rowAt := module_key lowered
    subst key
    by_cases same : m = moduleId
    · subst moduleId
      exact ⟨array, by simp, lowered⟩
    · have tail : m ∈ remaining := by
        simpa only [List.mem_cons, same, false_or] using known
      obtain ⟨blocks, lookup, recorded⟩ := ih tail
      have different : (m == moduleId) = false := beq_eq_false_iff_ne.mpr same
      exact ⟨blocks, by simpa [List.lookup, different] using lookup, recorded⟩

/-- A linked module's code is what its module translation gives. -/
theorem programWith_module {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {member : Member} {p : ssa.SsaProgram} {external : Exports}
    {program : Program} {m : Nat} (run : programWith member p external funIndex = some program)
    (known : m ∈ p.functions.val.map (·.mod_atom.val)) :
    moduleCodeWith member p (programLink p funIndex) m = some (m, program.blocks m) := by
  unfold programWith at run
  cases found : (p.functions.val.map (·.mod_atom.val)).eraseDups.mapM
      (moduleCodeWith member p (programLink p funIndex)) with
  | none => simp [found] at run
  | some rows =>
    simp only [found, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at run
    have preserved : m ∈ (p.functions.val.map (·.mod_atom.val)).eraseDups := by
      simpa using known
    obtain ⟨blocks, read, compiled⟩ :=
      module_lookup (List.mapM_eq_some_iff_forall₂.mp found) preserved
    rw [← run]
    simpa [read] using compiled

theorem append_keeps_prefix {α : Type} (rest : List (Array α))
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

private theorem placed_member_at {member : Member} (sized : member.Sized) {p : ssa.SsaProgram}
    {link : Link} {f : ssa.SsaFunction} {functions : List ssa.SsaFunction} {start base : Nat}
    {members : List (Array Block)}
    (located : (f, base) ∈ placeFunctions functions start)
    (compiled : List.Forall₂ (fun (location : ssa.SsaFunction × Nat) code =>
      member p link location.1 location.2 = some code) (placeFunctions functions start) members)
    (initial : Array Block) (prefixAt : initial.size = start) :
    ∃ blocks, member p link f base = some blocks ∧
      ∀ index < blocks.size,
        (members.foldl (· ++ ·) initial)[base + index]? = blocks[index]? := by
  induction functions generalizing start members initial with
  | nil =>
    change (f, base) ∈ ([] : List (ssa.SsaFunction × Nat)) at located
    cases located
  | cons current remaining ih =>
    change (f, base) ∈ ((current, start) ::
      placeFunctions remaining (blockPc current start current.blocks.val.length)) at located
    change List.Forall₂ (fun (location : ssa.SsaFunction × Nat) code =>
        member p link location.1 location.2 = some code)
      ((current, start) :: placeFunctions remaining (blockPc current start current.blocks.val.length))
      members at compiled
    cases compiled with
    | cons one rest =>
      rename_i body bodies
      rcases List.mem_cons.mp located with same | tail
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        refine ⟨body, one, ?_⟩
        intro index within
        rw [List.foldl_cons, append_keeps_prefix _ _ _
          (by simpa only [Array.size_append, prefixAt, Nat.add_lt_add_iff_left] using within)]
        rw [Array.getElem?_append_right (by omega), prefixAt, Nat.add_sub_cancel_left]
      · have nextAt : (initial ++ body).size = blockPc current start current.blocks.val.length := by
          rw [Array.size_append, prefixAt, sized _ _ _ _ _ one]
        exact ih tail rest (initial ++ body) nextAt

/-- Read a placed function's rows through the linked program. -/
theorem programWith_function_at {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {member : Member} (sized : member.Sized) {p : ssa.SsaProgram}
    {external : Exports} {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (run : programWith member p external funIndex = some program)
    (inProgram : f ∈ p.functions.val) (placed : ModuleFunctionAt p f base) :
    ∃ rows, member p (programLink p funIndex) f base = some rows ∧
      ∀ offset < rows.size, (program.blocks f.mod_atom.val)[base + offset]? = rows[offset]? := by
  have known : f.mod_atom.val ∈ p.functions.val.map (·.mod_atom.val) :=
    List.mem_map.mpr ⟨f, inProgram, rfl⟩
  have compiled := programWith_module run known
  unfold moduleCodeWith at compiled
  cases encoded : (moduleLayout p f.mod_atom.val).mapM
      (fun (location : ssa.SsaFunction × Nat) => member p (programLink p funIndex) location.1 location.2) with
  | none => simp [encoded] at compiled
  | some rows =>
    simp only [encoded, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, true_and] at compiled
    obtain ⟨body, lowered, lookup⟩ := placed_member_at sized placed
      (List.mapM_eq_some_iff_forall₂.mp encoded) #[] rfl
    exact ⟨body, lowered, fun offset within => by rw [← compiled]; exact lookup offset within⟩

private theorem placed_member {f : ssa.SsaFunction} :
    ∀ {functions : List ssa.SsaFunction} {start : Nat}, f ∈ functions →
      ∃ base, (f, base) ∈ placeFunctions functions start
  | [], _, present => by cases present
  | current :: rest, start, present => by
    change ∃ base, (f, base) ∈ (current, start) ::
      placeFunctions rest (blockPc current start current.blocks.val.length)
    rcases List.mem_cons.mp present with same | later
    · exact ⟨start, by rw [same]; exact List.mem_cons_self⟩
    · obtain ⟨base, found⟩ := placed_member later
      exact ⟨base, List.mem_cons_of_mem _ found⟩

/-- Every function of the program has a place in its module. -/
theorem exists_module_function_at {p : ssa.SsaProgram} {f : ssa.SsaFunction}
    (inProgram : f ∈ p.functions.val) : ∃ base, ModuleFunctionAt p f base :=
  placed_member (List.mem_filter.mpr ⟨inProgram, by simp⟩)

/-! ## Tables and module sizes -/

/-- The tables of a linked program do not depend on the member translation. -/
theorem programWith_tables {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {member : Member} {p : ssa.SsaProgram} {external : Exports}
    {program : Program} (run : programWith member p external funIndex = some program) :
    program.atomTable = p.atom_table.val ∧ program.funs = (programLink p funIndex).funs ∧
    program.exports = fun m n a =>
      match (programLink p funIndex).exportId m n a with
      | some id => ((findEntry (moduleLayout p m) id).map Export.function).getD .undefined
      | none => external m n a := by
  unfold programWith at run
  cases found : (p.functions.val.map (·.mod_atom.val)).eraseDups.mapM
      (moduleCodeWith member p (programLink p funIndex)) with
  | none => simp [found] at run
  | some rows =>
    simp only [found, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at run
    subst run
    exact ⟨rfl, rfl, rfl⟩

private theorem lookup_missing {member : Member} {p : ssa.SsaProgram} {link : Link}
    {m : Nat} {modules : List Nat} {rows : List (Nat × Array Block)}
    (compiled : List.Forall₂ (fun id row => moduleCodeWith member p link id = some row) modules rows)
    (missing : m ∉ modules) : rows.lookup m = none := by
  induction compiled with
  | nil => rfl
  | @cons id row _ _ lowered _ ih =>
    obtain ⟨key, body⟩ := row
    cases module_key lowered
    have different : (m == id) = false := beq_eq_false_iff_ne.mpr
      (fun equal => missing (equal ▸ List.mem_cons_self))
    simp only [List.lookup, different]
    exact ih (fun tail => missing (List.mem_cons_of_mem _ tail))

/-- A module without functions links to no code. -/
theorem programWith_unlisted {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {member : Member} {p : ssa.SsaProgram} {external : Exports}
    {program : Program} {m : Nat} (run : programWith member p external funIndex = some program)
    (missing : m ∉ p.functions.val.map (·.mod_atom.val)) : program.blocks m = #[] := by
  unfold programWith at run
  cases found : (p.functions.val.map (·.mod_atom.val)).eraseDups.mapM
      (moduleCodeWith member p (programLink p funIndex)) with
  | none => simp [found] at run
  | some rows =>
    simp only [found, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at run
    subst run
    have absent : m ∉ (p.functions.val.map (·.mod_atom.val)).eraseDups := by simpa using missing
    simp [lookup_missing (List.mapM_eq_some_iff_forall₂.mp found) absent]

/-- Where a list of functions placed from `start` ends. -/
def placedEnd (functions : List ssa.SsaFunction) (start : Nat) : Nat :=
  functions.foldl (fun pc g => blockPc g pc g.blocks.val.length) start

/-- The functions of module `m`, in placement order. -/
def layoutFunctions (p : ssa.SsaProgram) (m : Nat) : List ssa.SsaFunction :=
  p.functions.val.filter (fun g => g.mod_atom.val == m)

/-- A linked module is exactly as long as its placed functions. -/
theorem programWith_module_size {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {member : Member} (sized : member.Sized) {p : ssa.SsaProgram}
    {external : Exports} {program : Program} (run : programWith member p external funIndex = some program)
    (m : Nat) : (program.blocks m).size = placedEnd (layoutFunctions p m) 0 := by
  by_cases known : m ∈ p.functions.val.map (·.mod_atom.val)
  · have lowered := programWith_module run known
    unfold moduleCodeWith at lowered
    cases encoded : (moduleLayout p m).mapM
        (fun (location : ssa.SsaFunction × Nat) => member p (programLink p funIndex) location.1 location.2) with
    | none => simp [encoded] at lowered
    | some rows =>
      simp only [encoded, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq, true_and] at lowered
      rw [← lowered]
      have sizes (items : List ssa.SsaFunction) (base : Nat) {members : List (Array Block)}
          (compiled : List.Forall₂ (fun (point : ssa.SsaFunction × Nat) code =>
            member p (programLink p funIndex) point.1 point.2 = some code) (placeFunctions items base) members)
          (prior : Array Block) (atBase : prior.size = base) :
          (members.foldl (· ++ ·) prior).size = placedEnd items base := by
        induction items generalizing base members prior with
        | nil =>
          change List.Forall₂ _ [] members at compiled
          cases compiled
          exact atBase
        | cons g rest ih =>
          change List.Forall₂ _ ((g, base) :: placeFunctions rest
            (blockPc g base g.blocks.val.length)) members at compiled
          cases compiled with
          | cons compiledFirst remaining =>
            rename_i code codes
            have width := sized _ _ _ _ _ compiledFirst
            change (codes.foldl (· ++ ·) (prior ++ code)).size =
              placedEnd rest (blockPc g base g.blocks.val.length)
            exact ih _ remaining _ (by rw [Array.size_append, atBase, width])
      exact sizes _ 0 (List.mapM_eq_some_iff_forall₂.mp encoded) #[] rfl
  · have empty : layoutFunctions p m = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro g present
      obtain ⟨inProgram, moduleEq⟩ := List.mem_filter.mp present
      exact known (List.mem_map.mpr ⟨g, inProgram, beq_iff_eq.mp moduleEq⟩)
    rw [programWith_unlisted run known, empty]
    rfl

/-! ## The origin of a linked row -/

private theorem placed_contains {member : Member} (sized : member.Sized) {p : ssa.SsaProgram}
    {link : Link} {start pc : Nat} {functions : List ssa.SsaFunction} {members : List (Array Block)}
    {actual : Block}
    (compiled : List.Forall₂ (fun (location : ssa.SsaFunction × Nat) code =>
      member p link location.1 location.2 = some code) (placeFunctions functions start) members)
    (initial : Array Block) (prefixAt : initial.size = start) (notPrefix : start ≤ pc)
    (read : (members.foldl (· ++ ·) initial)[pc]? = some actual) :
    ∃ f base body, f ∈ functions ∧ (f, base) ∈ placeFunctions functions start ∧
      member p link f base = some body ∧ base ≤ pc ∧ body[pc - base]? = some actual := by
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
        rw [Array.size_append, prefixAt, sized _ _ _ _ _ lowered]
      by_cases here : pc < (initial ++ body).size
      · rw [append_keeps_prefix _ _ _ here, Array.getElem?_append_right (prefixAt.symm ▸ notPrefix),
          prefixAt] at read
        exact ⟨f, start, body, List.mem_cons_self, List.mem_cons_self, lowered, notPrefix, read⟩
      · have later : blockPc f start f.blocks.val.length ≤ pc := nextAt ▸ Nat.le_of_not_gt here
        obtain ⟨next, base, code, member, located, lowered, inside, found⟩ :=
          ih tail (initial ++ body) nextAt later read
        exact ⟨next, base, code, List.mem_cons_of_mem _ member, List.mem_cons_of_mem _ located,
          lowered, inside, found⟩

/-- Every row of a linked program belongs to one placed function of its module. -/
theorem programWith_pc_origin {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {member : Member} (sized : member.Sized) {p : ssa.SsaProgram}
    {external : Exports} {program : Program} {m pc : Nat} {actual : Block}
    (run : programWith member p external funIndex = some program)
    (read : (program.blocks m)[pc]? = some actual) :
    ∃ f base rows, f ∈ p.functions.val ∧ f.mod_atom.val = m ∧ (f, base) ∈ moduleLayout p m ∧
      member p (programLink p funIndex) f base = some rows ∧ base ≤ pc ∧ rows[pc - base]? = some actual := by
  have known : m ∈ p.functions.val.map (·.mod_atom.val) := by
    by_contra missing
    rw [programWith_unlisted run missing] at read
    simp at read
  have lowers := programWith_module run known
  unfold moduleCodeWith at lowers
  cases compiled : (moduleLayout p m).mapM
      (fun (location : ssa.SsaFunction × Nat) => member p (programLink p funIndex) location.1 location.2) with
  | none => simp [compiled] at lowers
  | some rows =>
    simp only [compiled, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, true_and] at lowers
    rw [← lowers] at read
    obtain ⟨f, base, body, inModule, placed, lowered, within, atOffset⟩ :=
      placed_contains sized (List.mapM_eq_some_iff_forall₂.mp compiled) #[] rfl (Nat.zero_le _) read
    obtain ⟨inProgram, moduleEq⟩ := List.mem_filter.mp inModule
    exact ⟨f, base, body, inProgram, beq_iff_eq.mp moduleEq, placed, lowered, within, atOffset⟩

/-- A program links when every placed function of every module translates. -/
theorem programWith_of_members {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {member : Member} {p : ssa.SsaProgram} (external : Exports)
    (translates : ∀ m f base, (f, base) ∈ moduleLayout p m →
      ∃ rows, member p (programLink p funIndex) f base = some rows) :
    ∃ program, programWith member p external funIndex = some program := by
  have each {α β : Type} {items : List α} {translate : α → Option β}
      (success : ∀ item ∈ items, ∃ code, translate item = some code) :
      ∃ codes, items.mapM translate = some codes := by
    induction items with
    | nil => exact ⟨[], rfl⟩
    | cons item rest ih =>
      obtain ⟨code, translated⟩ := success item (List.mem_cons_self ..)
      obtain ⟨codes, tail⟩ := ih (fun member inside => success member (List.mem_cons_of_mem _ inside))
      exact ⟨code :: codes, by simp [List.mapM_cons, translated, tail]⟩
  obtain ⟨rows, compiled⟩ := each (items := (p.functions.val.map (·.mod_atom.val)).eraseDups)
    (translate := moduleCodeWith member p (programLink p funIndex)) (by
      intro m _
      obtain ⟨members, lowered⟩ := each (items := moduleLayout p m)
        (translate := fun (location : ssa.SsaFunction × Nat) =>
          member p (programLink p funIndex) location.1 location.2)
        (fun location found => translates m location.1 location.2 found)
      exact ⟨(m, members.foldl (· ++ ·) #[]), by
        simp only [moduleCodeWith, lowered, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩)
  unfold programWith
  dsimp only
  rw [compiled]
  exact ⟨_, rfl⟩

/-! ## The full-form translation -/

/-- A function placed in a linked `programExt` reads its translated rows there. -/
theorem programExt_function_code {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {p : ssa.SsaProgram} {external : Exports} {program : Program}
    {f : ssa.SsaFunction} {base : Nat} (built : programExt p external funIndex = some program)
    (inProgram : f ∈ p.functions.val) (placed : ModuleFunctionAt p f base) :
    ∃ code : ExtFunctionCode program f base,
      code.link = programLink p funIndex ∧ code.names = .ofProgram p := by
  obtain ⟨rows, lowered, codeRead⟩ := programWith_function_at extMember_sized built inProgram placed
  cases head : f.blocks.val.head? with
  | none => simp [extMember, functionExt, head] at lowered
  | some entry =>
    exact ⟨⟨rows, entry, .ofProgram p, programLink p funIndex, head, lowered, codeRead⟩, rfl, rfl⟩

/-- Every row of a linked `programExt` is a row of one placed function's code. -/
theorem programExt_pc_origin {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {p : ssa.SsaProgram} {external : Exports} {program : Program}
    {m pc : Nat} {actual : Block} (built : programExt p external funIndex = some program)
    (read : (program.blocks m)[pc]? = some actual) :
    ∃ f base, ∃ code : ExtFunctionCode program f base,
      f ∈ p.functions.val ∧ f.mod_atom.val = m ∧ ModuleFunctionAt p f base ∧
      code.link = programLink p funIndex ∧ code.names = .ofProgram p ∧
      base ≤ pc ∧ code.compiled[pc - base]? = some actual := by
  obtain ⟨f, base, rows, inProgram, moduleEq, placed, lowered, within, atOffset⟩ :=
    programWith_pc_origin extMember_sized (member := extMember) built read
  subst moduleEq
  obtain ⟨code, link, names⟩ := programExt_function_code built inProgram placed
  have same : code.compiled = rows := by
    have run := code.lowered
    rw [link, names] at run
    exact Option.some.inj (run.symm.trans lowered)
  exact ⟨f, base, code, inProgram, rfl, placed, link, names, within, same ▸ atOffset⟩

end BeamcProofs.Opt.Extracted.CoreToFullSsa
