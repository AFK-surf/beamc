import BeamcProofs.Opt.Extracted.LinkExtend
/-
  Reference lowering of a program with one function appended.

  The appended function goes to the end of its module, so every other
  function keeps its base. The link of the longer program extends the link
  of the shorter one (`append_link_extends`), so every module lowers to the
  old code followed by the new function's code (`append_moduleCode`), and the
  program lowers with the same tables (`program_append`).
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Internal

section Append

variable {p : ssa.SsaProgram} {fs : alloc.vec.Vec ssa.SsaFunction} {w : ssa.SsaFunction}

/-- The functions of one module, in arena order. -/
abbrev moduleFunctions (p : ssa.SsaProgram) (m : Nat) : List ssa.SsaFunction :=
  p.functions.val.filter (fun f => f.mod_atom.val == m)

/-- The base of a function appended to a module: the end of its code. -/
abbrev appendBase (p : ssa.SsaProgram) (m : Nat) : Nat := funcsSpan (moduleFunctions p m) 0

theorem layout_append (appended : fs.val = p.functions.val ++ [w]) (m : Nat) :
    moduleLayout { p with functions := fs } m =
      moduleLayout p m ++ (if w.mod_atom.val = m then [(w, appendBase p m)] else []) := by
  unfold moduleLayout
  simp only [appended, List.filter_append, placeFunctions_append]
  by_cases same : w.mod_atom.val = m
  · simp [same, placeFunctions]
  · simp [same, placeFunctions]

theorem findEntry_append_other (appended : fs.val = p.functions.val ++ [w]) (m : Nat) {id : ssa.FuncId}
    (other : w.id.val ≠ id.val) :
    findEntry (moduleLayout { p with functions := fs } m) id = findEntry (moduleLayout p m) id := by
  rw [layout_append appended, findEntry_append]
  have extra : findEntry (if w.mod_atom.val = m then [(w, appendBase p m)] else []) id = none := by
    apply findEntry_none_of_forall
    intro x member
    split at member
    · simp only [List.mem_singleton] at member
      subst member
      exact other
    · cases member
  rw [extra, Option.or_none]

variable (appended : fs.val = p.functions.val ++ [w]) (ident : w.id.val = p.functions.val.length)
include appended ident

theorem callee_append {id : ssa.FuncId} {x : ssa.SsaFunction × Nat}
    (found : (programLink p).callee id = some x) : (programLink { p with functions := fs }).callee id = some x := by
  simp only [programLink] at found ⊢
  unfold callee at found ⊢
  cases row : p.functions.val[id.val]? with
  | none => simp [row] at found
  | some f =>
    have inside := (List.getElem?_eq_some_iff.mp row).1
    have row' : fs.val[id.val]? = some f := by rw [appended, List.getElem?_append_left inside, row]
    have other : w.id.val ≠ id.val := by omega
    simp only [row, row', Option.bind_eq_bind, Option.bind_some] at found ⊢
    rw [findEntry_append_other appended _ other]
    exact found

/-- **Appending a function extends the link**, given that its closures add
no new capture count. -/
theorem append_link_extends (worker : w.conv = .UnboxedWorker)
    (captures : ∀ idx, (captureCounts { p with functions := fs }).lookup idx = (captureCounts p).lookup idx) :
    LinkExtends (programLink p) (programLink { p with functions := fs }) where
  callee := fun _ _ found => callee_append appended ident found
  exportId := rfl
  funs := by
    simp only [programLink]
    unfold closureEntries
    funext m index
    simp only [captures]
    cases row : p.functions.val[index]? with
    | none =>
      by_cases atEnd : index = p.functions.val.length
      · subst atEnd
        have row' : fs.val[p.functions.val.length]? = some w := by simp [appended]
        simp only [row', Option.bind_eq_bind, Option.bind_some, Option.bind_none, worker]
        split
        · rfl
        · cases (captureCounts p).lookup p.functions.val.length <;> simp
      · have beyond : fs.val[index]? = none := by
          have outside := List.getElem?_eq_none_iff.mp row
          rw [List.getElem?_eq_none_iff, appended, List.length_append, List.length_singleton]
          omega
        simp [beyond]
    | some f =>
      have inside := (List.getElem?_eq_some_iff.mp row).1
      have row' : fs.val[index]? = some f := by rw [appended, List.getElem?_append_left inside, row]
      have other : w.id.val ≠ index := by omega
      simp only [row', Option.bind_eq_bind, Option.bind_some]
      split
      · rfl
      · rename_i fits
        have sameId : ¬ (w.id.val = f.id.val) := by
          intro eq
          apply other
          simp only [not_or, not_not] at fits
          rw [eq, fits.1]
        rw [findEntry_append_other appended m (id := f.id) sameId]
  literal := rfl

end Append

section Code

variable {p : ssa.SsaProgram} {fs : alloc.vec.Vec ssa.SsaFunction} {w : ssa.SsaFunction}

/-- **Every module lowers to its old code followed by the appended code.** -/
theorem append_moduleCode (appended : fs.val = p.functions.val ++ [w])
    (ext : LinkExtends (programLink p) (programLink { p with functions := fs }))
    {m : Nat} {code : Array Block} (lowered : moduleCode p (programLink p) m = some (m, code))
    {body : Array Block}
    (workerLowered : w.mod_atom.val = m →
      function w (appendBase p m) (fun _ => none) (programLink { p with functions := fs }) = some body) :
    moduleCode { p with functions := fs } (programLink { p with functions := fs }) m =
      some (m, code ++ if w.mod_atom.val = m then body else #[]) := by
  unfold moduleCode at lowered ⊢
  simp only at lowered ⊢
  cases run : (moduleLayout p m).mapM (fun (f, b) => function f b (fun _ => none) (programLink p)) with
  | none => simp [run] at lowered
  | some members =>
    simp only [run, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, true_and] at lowered
    subst lowered
    rw [layout_append appended, List.mapM_append,
      mapM_extend (fun x _ y h => function_extend ext h) run]
    by_cases same : w.mod_atom.val = m
    · simp only [same, ↓reduceIte, List.mapM_cons, List.mapM_nil, workerLowered same,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
      simp
    · simp [same]


/-- **A program with one appended worker lowers**, with the same export,
closure and atom tables, and every module's old code as a prefix. -/
theorem program_append (appended : fs.val = p.functions.val ++ [w]) (ident : w.id.val = p.functions.val.length)
    (worker : w.conv = .UnboxedWorker)
    (captures : ∀ idx, (captureCounts { p with functions := fs }).lookup idx = (captureCounts p).lookup idx)
    (module : ∃ f ∈ p.functions.val, f.mod_atom = w.mod_atom)
    (exportsKnown : ∀ m n a id, (programLink p).exportId m n a = some id → id.val ≠ w.id.val)
    {body : Array Block}
    (workerLowered : function w (appendBase p w.mod_atom.val) (fun _ => none)
      (programLink { p with functions := fs }) = some body)
    {external : Exports} {source : Program} (lowered : program p external = some source) :
    ∃ target, program { p with functions := fs } external = some target ∧
      target.exports = source.exports ∧ target.funs = source.funs ∧ target.atomTable = source.atomTable ∧
      ∀ (m pc : Nat) (blk : Block), (source.blocks m)[pc]? = some blk → (target.blocks m)[pc]? = some blk := by
  have ext := append_link_extends appended ident worker captures
  have sameMods : ∀ m, m ∈ ((fs.val.map (·.mod_atom.val)).eraseDups) ↔
      m ∈ ((p.functions.val.map (·.mod_atom.val)).eraseDups) := by
    intro m
    simp only [List.mem_eraseDups, appended, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton]
    constructor
    · rintro (inside | rfl)
      · exact inside
      · obtain ⟨f, member, same⟩ := module
        exact List.mem_map.mpr ⟨f, member, by rw [same]⟩
    · exact .inl
  unfold program at lowered ⊢
  cases runs : ((p.functions.val.map (·.mod_atom.val)).eraseDups).mapM (moduleCode p (programLink p)) with
  | none => simp [runs] at lowered
  | some codes =>
    simp only [runs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at lowered
    subst lowered
    have perModule : ∀ m, m ∈ ((p.functions.val.map (·.mod_atom.val)).eraseDups) →
        ∃ code, moduleCode p (programLink p) m = some (m, code) ∧ codes.lookup m = some code ∧
          moduleCode { p with functions := fs } (programLink { p with functions := fs }) m =
            some (m, code ++ if w.mod_atom.val = m then body else #[]) := by
      intro m member
      obtain ⟨code, built, found⟩ := (moduleCode_lookup runs m).1 member
      exact ⟨code, built, found, append_moduleCode appended ext built (fun same => same ▸ workerLowered)⟩
    obtain ⟨codes', runs'⟩ := mapM_some_of_forall (f := moduleCode { p with functions := fs }
        (programLink { p with functions := fs })) (xs := (fs.val.map (·.mod_atom.val)).eraseDups) (by
      intro m member
      obtain ⟨code, _, _, built⟩ := perModule m ((sameMods m).mp member)
      exact ⟨_, built⟩)
    simp only [runs', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    refine ⟨_, rfl, ?_, ext.funs, rfl, ?_⟩
    · funext m n a
      simp only [ext.exportId]
      cases found : (programLink p).exportId m n a with
      | none => rfl
      | some id =>
        simp only
        rw [findEntry_append_other appended m (Ne.symm (exportsKnown m n a id found))]
    · intro m pc blk read
      by_cases member : m ∈ ((p.functions.val.map (·.mod_atom.val)).eraseDups)
      · obtain ⟨code, _, found, built⟩ := perModule m member
        obtain ⟨code', builtQ, foundQ⟩ := (moduleCode_lookup runs' m).1 ((sameMods m).mpr member)
        rw [built] at builtQ
        cases Option.some.inj builtQ
        simp only [found, Option.getD_some] at read
        simp only [foundQ, Option.getD_some]
        have inside := (Array.getElem?_eq_some_iff.mp read).1
        rw [Array.getElem?_append_left inside, read]
      · simp [(moduleCode_lookup runs m).2 member] at read

end Code

end BeamcProofs.Opt.Extracted.CoreToFullSsa
