import BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! # A `MakeFun` row translates to the closure of its FunT index (`MAKE-FUN-LINK`, reference half)

With a FunT index table (`CoreToFullSsa.Link.funIndex`), the reference translation names the closure
a `MakeFun` row builds by the FunT index of its function: `.local m index arity`, with the FunT's
capture count `n` and arity `params - n`. The table must name each function of a module by a
distinct index (`unique`, from the FunT's distinct indices), the function must be a boxed entry
(lambdas are), and the row must capture exactly `n` values. -/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa.Internal (moduleLayout findEntry callee closureEntries)

/-- The closure key a FunT index names is the function with that index, when the index is unique
among the module's functions. -/
theorem closureFunction_of_unique {p : ssa.SsaProgram} {table : FunIndexTable} {m index : Nat}
    {g : ssa.SsaFunction} (member : g ∈ p.functions.val) (module : g.mod_atom.val = m)
    (key : (table m g.id.val).map Prod.fst = some index)
    (unique : ∀ g' ∈ p.functions.val, g'.mod_atom.val = m →
      (table m g'.id.val).map Prod.fst = some index → g'.id.val = g.id.val) :
    closureFunction p (some table) m index = g.id.val := by
  unfold closureFunction
  obtain ⟨g', hit⟩ : ∃ g', p.functions.val.find?
      (fun f => decide (f.mod_atom.val = m ∧ (table m f.id.val).map Prod.fst = some index)) = some g' :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨g, member, by simp [module, key]⟩)
  have member' := List.mem_of_find?_eq_some hit
  have test := List.find?_some hit
  simp only [decide_eq_true_eq] at test
  simp only [hit, Option.map_some, Option.getD_some]
  exact unique g' member' test.1 test.2

/-- The callee row of a function table entry carries its entry PC. -/
theorem callee_findEntry {p : ssa.SsaProgram} {id : ssa.FuncId} {g : ssa.SsaFunction} {pc : Nat}
    (at' : callee p id = some (g, pc)) :
    p.functions.val[id.val]? = some g ∧ g.id.val = id.val ∧
      findEntry (moduleLayout p g.mod_atom.val) id = some pc := by
  unfold callee at at'
  cases row : p.functions.val[id.val]? with
  | none => simp [row] at at'
  | some f =>
    simp only [row, Option.bind_eq_bind, Option.bind_some] at at'
    by_cases same : f.id.val = id.val
    · simp only [same, ne_eq, not_true_eq_false, ↓reduceIte] at at'
      cases entry : findEntry (moduleLayout p f.mod_atom.val) id with
      | none => simp [entry] at at'
      | some pc' =>
        simp only [entry, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at at'
        obtain ⟨rfl, rfl⟩ := at'
        exact ⟨rfl, same, entry⟩
    · simp [same] at at'

/-- **The closure table entry of a FunT index** (`CALL-RESOLVES`, closure half): with the FunT index
table, the closure key `index` of function `id` has the entry of `id`, with signature
`(params - n, n)`, where `id` is placed (`callee`). -/
theorem funs_funIndex {p : ssa.SsaProgram} {table : FunIndexTable}
    {id : ssa.FuncId} {g : ssa.SsaFunction} {index n : Nat}
    (row : p.functions.val[id.val]? = some g) (same : g.id = id)
    (key : table g.mod_atom.val id.val = some (index, n))
    (unique : ∀ g' ∈ p.functions.val, g'.mod_atom.val = g.mod_atom.val →
      (table g.mod_atom.val g'.id.val).map Prod.fst = some index → g'.id.val = id.val)
    (boxed : g.conv = .Boxed) (fits : n ≤ g.param_types.val.length) :
    ∃ pc, (programLink p (some table)).callee id = some (g, pc) ∧
      (programLink p (some table)).funs g.mod_atom.val index =
        some ⟨pc, ⟨g.param_types.val.length - n, n⟩⟩ := by
  obtain ⟨pc, calleeAt⟩ := programLink_callee_of_function row same
  have calleeAt' : callee p id = some (g, pc) := calleeAt
  obtain ⟨-, -, entryAt⟩ := callee_findEntry calleeAt'
  have member : g ∈ p.functions.val := List.mem_of_getElem? row
  have chosen : closureFunction p (some table) g.mod_atom.val index = id.val := by
    have keyG : (table g.mod_atom.val g.id.val).map Prod.fst = some index := by
      rw [same, key]; rfl
    have h := closureFunction_of_unique member rfl keyG
      (fun g' inside sameMod hit => by rw [same]; exact unique g' inside sameMod hit)
    rw [h, same]
  have notBig : ¬ n > g.param_types.val.length := by omega
  refine ⟨pc, calleeAt, ?_⟩
  simp only [programLink, closureEntries, chosen, row, Option.bind_eq_bind, Option.bind_some,
    same, ne_eq, not_true_eq_false, false_or, ↓reduceIte, key, notBig, boxed]
  rw [entryAt]; rfl

/-- **`MAKE-FUN-LINK`, reference half**: with the FunT index table, a `MakeFun` row of function `id`
translates to the local closure of `id`'s FunT index, with the FunT's capture count. -/
theorem instr_makeFun_funIndex {p : ssa.SsaProgram} {table : FunIndexTable}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {d : ssa.ValId} {id : ssa.FuncId} {free : alloc.vec.Vec ssa.ValId}
    {g : ssa.SsaFunction} {index n : Nat}
    (row : p.functions.val[id.val]? = some g) (same : g.id = id)
    (key : table g.mod_atom.val id.val = some (index, n))
    (unique : ∀ g' ∈ p.functions.val, g'.mod_atom.val = g.mod_atom.val →
      (table g.mod_atom.val g'.id.val).map Prod.fst = some index → g'.id.val = id.val)
    (boxed : g.conv = .Boxed) (fits : n ≤ g.param_types.val.length)
    (captures : free.val.length = n) :
    instr f base entry (.MakeFun d id free) (programLink p (some table)) =
      some (.prim ⟨.makeFun (.local g.mod_atom.val index (g.param_types.val.length - n)),
        free.val.map (operand entry), [slot entry d], none⟩) := by
  obtain ⟨pc, calleeLink, funsAt⟩ := funs_funIndex row same key unique boxed fits
  have keyEq : (programLink p (some table)).closureKey g.mod_atom.val id.val = index := by
    simp [Link.closureKey, programLink, key]
  simp only [instr, calleeLink, keyEq, funsAt, Option.bind_eq_bind, Option.bind_some, captures,
    ↓reduceIte]
  rfl

/-- **What a closure table entry names** (`CALLEE-ENTRY-INDIRECT`, local branch): with the FunT index
table, an entry at `m`, `key` is a boxed function `g` of module `m` whose table row has index `key`
and `n ≤ params` captures, placed at the entry's PC, with signature `(params - n, n)`. The converse
of `funs_funIndex`. -/
theorem funs_some {p : ssa.SsaProgram} {table : FunIndexTable} {m key : Nat} {e : LocalFunEntry}
    (hit : (programLink p (some table)).funs m key = some e) :
    ∃ (g : ssa.SsaFunction) (n pc : Nat), p.functions.val[g.id.val]? = some g ∧ g.mod_atom.val = m ∧
      table m g.id.val = some (key, n) ∧ n ≤ g.param_types.val.length ∧ g.conv = .Boxed ∧
      (programLink p (some table)).callee g.id = some (g, pc) ∧
      e = ⟨pc, ⟨g.param_types.val.length - n, n⟩⟩ := by
  change closureEntries p (some table) m key = some e at hit
  unfold closureEntries at hit
  generalize hidx : closureFunction p (some table) m key = index at hit
  simp only [Option.bind_eq_bind] at hit
  cases row : p.functions.val[index]? with
  | none => simp [row] at hit
  | some f =>
    simp only [row, Option.bind_some] at hit
    by_cases bad : f.id.val ≠ index ∨ f.mod_atom.val ≠ m
    · simp only [bad, ↓reduceIte] at hit
      cases hit
    · simp only [bad, ↓reduceIte] at hit
      have idEq : f.id.val = index := by omega
      have modEq : f.mod_atom.val = m := by omega
      cases tab : table m index with
      | none => simp [tab] at hit
      | some pair =>
        obtain ⟨k', n⟩ := pair
        simp only [tab, Option.bind_some] at hit
        by_cases big : n > f.param_types.val.length
        · simp only [big, ↓reduceIte] at hit
          cases hit
        · simp only [big, ↓reduceIte] at hit
          cases conv : f.conv with
          | UnboxedWorker => simp [conv] at hit
          | Boxed =>
            simp only [conv] at hit
            cases entry : findEntry (moduleLayout p m) f.id with
            | none => simp [entry] at hit
            | some pc =>
              simp only [entry, Option.bind_some, Option.pure_def, Option.some.injEq] at hit
              -- the index is the function `closureFunction` found, so its key is `key`
              have keyed : k' = key := by
                unfold closureFunction at hidx
                dsimp only at hidx
                cases found : List.find? (fun f => decide (f.mod_atom.val = m ∧
                    (table m f.id.val).map Prod.fst = some key)) p.functions.val with
                | none =>
                  rw [found] at hidx
                  simp only [Option.map_none, Option.getD_none] at hidx
                  rw [← hidx] at row
                  simp at row
                | some f' =>
                  rw [found] at hidx
                  simp only [Option.map_some, Option.getD_some] at hidx
                  have test := List.find?_some found
                  simp only [decide_eq_true_eq] at test
                  rw [hidx, tab] at test
                  simpa using test.2
              subst keyed
              refine ⟨f, n, pc, by rw [idEq]; exact row, modEq, by rw [idEq]; exact tab, by omega, conv,
                ?_, hit.symm⟩
              change callee p f.id = some (f, pc)
              unfold callee
              simp only [idEq, row, Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false,
                ↓reduceIte, modEq, entry, Option.pure_def]

end BeamcProofs.Opt.Extracted.CoreToFullSsa
