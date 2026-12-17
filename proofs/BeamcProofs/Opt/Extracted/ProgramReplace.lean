import BeamcProofs.Opt.Extracted.ProgramAppend
import BeamcProofs.Opt.Extracted.FunctionShape
/-
  Reference lowering after replacing one function by any other with the
  same call header.

  Lowering a function succeeds at any base (`function_rebase`) and under any
  link that resolves the same callees to functions with the same headers
  (`function_covers`). So when one function is replaced by another with the
  same header, that lowers, and the closure signatures stay the same, the
  program still lowers (`program_replace`), whatever the new function's size.
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Internal

theorem SameShape.refl (f : ssa.SsaFunction) : SameShape f f := ⟨fun _ => .inl rfl, rfl, fun _ => rfl⟩

theorem RowsUpToReturns.refl (f : ssa.SsaFunction) : RowsUpToReturns f f :=
  ⟨fun _ row at_ => ⟨row, at_, rfl, rfl, .inl rfl⟩, fun row at_ => ⟨row, at_, rfl⟩⟩

/-- A lowered function lowers at every base. -/
theorem function_rebase {f : ssa.SsaFunction} {base base' : Nat} {link : Link} {code : Array Block}
    (lowered : function f base (fun _ => none) link = some code) :
    ∃ code', function f base' (fun _ => none) link = some code' :=
  (SameShape.refl f).function_some (RowsUpToReturns.refl f) lowered

theorem findEntry_some_of_mem {xs : List (ssa.SsaFunction × Nat)} {f : ssa.SsaFunction} {b : Nat}
    (member : (f, b) ∈ xs) {id : ssa.FuncId} (same : f.id.val = id.val) : ∃ pc, findEntry xs id = some pc := by
  cases found : findEntry xs id with
  | some pc => exact ⟨pc, rfl⟩
  | none =>
    unfold findEntry at found
    have := List.findSome?_eq_none_iff.mp found (f, b) member
    simp [same] at this

theorem layout_mem_of_mem {p : ssa.SsaProgram} {f : ssa.SsaFunction} (member : f ∈ p.functions.val) :
    ∃ b, (f, b) ∈ moduleLayout p f.mod_atom.val := by
  unfold moduleLayout
  have inFilter : f ∈ p.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) :=
    List.mem_filter.mpr ⟨member, by simp⟩
  generalize p.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) = fs at inFilter
  generalize (0 : Nat) = pc
  induction fs generalizing pc with
  | nil => cases inFilter
  | cons g rest ih =>
    rcases List.mem_cons.mp inFilter with rfl | later
    · exact ⟨pc, List.mem_cons_self ..⟩
    · obtain ⟨b, found⟩ := ih later _
      exact ⟨b, List.mem_cons_of_mem _ found⟩

theorem layout_mem {p : ssa.SsaProgram} {m : Nat} {f : ssa.SsaFunction} {b : Nat}
    (member : (f, b) ∈ moduleLayout p m) : f ∈ p.functions.val := by
  unfold moduleLayout at member
  exact (List.mem_filter.mp (placeFunctions_fst_mem member)).1


/-- The closure signature the reference linker gives a function row. -/
def closureSignature (h : ssa.SsaFunction) (count : Option Nat) (m index : Nat) : Option FunSignature :=
  if h.id.val ≠ index ∨ h.mod_atom.val ≠ m then none else
  match count with
  | none => none
  | some n =>
    if n > h.param_types.val.length then none else
    match h.conv with
    | .UnboxedWorker => none
    | .Boxed => some ⟨h.param_types.val.length - n, n⟩

/-- Without the FunT index table the closure table is empty (fail-closed, `FUNINDEX-TOP`). -/
theorem closureEntries_none (r : ssa.SsaProgram) (m index : Nat) : closureEntries r none m index = none := by
  simp [closureEntries]

section Replace

variable {p : ssa.SsaProgram} {fi : Usize} {f g : ssa.SsaFunction}

/-- The program with one function replaced. -/
abbrev replaced (p : ssa.SsaProgram) (fi : Usize) (g : ssa.SsaFunction) : ssa.SsaProgram :=
  { p with functions := p.functions.set fi g }

variable (pAt : p.functions.val[fi.val]? = some f) (header : SameCallee (f, 0) (g, 0)) (ident : g.id = f.id)
include pAt header ident

omit header ident in
theorem replaced_at : (replaced p fi g).functions.val[fi.val]? = some g := by
  simp only [alloc.vec.Vec.set_val_eq]
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp pAt).1]

omit pAt header ident in
theorem replaced_other {j : Nat} (other : j ≠ fi.val) :
    (replaced p fi g).functions.val[j]? = p.functions.val[j]? := by
  simp only [alloc.vec.Vec.set_val_eq]
  exact List.getElem?_set_ne (Ne.symm other)

/-- **Replacing a function by one with the same header covers the link.** -/
theorem replace_link_covers {funIndex : Option FunIndexTable}
    (funs : funSignatures (programLink (replaced p fi g) funIndex).funs =
      funSignatures (programLink p funIndex).funs) :
    LinkCovers (programLink p funIndex) (programLink (replaced p fi g) funIndex) where
  callee := by
    intro id x found
    simp only [programLink] at found ⊢
    unfold callee at found ⊢
    cases row : p.functions.val[id.val]? with
    | none => simp [row] at found
    | some h =>
      simp only [row, Option.bind_eq_bind, Option.bind_some] at found
      split at found
      · cases found
      · rename_i sameId
        simp only [Decidable.not_not] at sameId
        cases entry : findEntry (moduleLayout p h.mod_atom.val) id with
        | none => simp [entry] at found
        | some pc =>
          simp only [entry, Option.bind_some, Option.pure_def, Option.some.injEq] at found
          subst found
          by_cases atFi : id.val = fi.val
          · have row' : (replaced p fi g).functions.val[id.val]? = some g := by
              rw [atFi]; exact replaced_at pAt
            rw [atFi] at row
            cases Option.some.inj (row.symm.trans pAt)
            have gId : g.id.val = id.val := by rw [ident]; exact sameId
            obtain ⟨b, member⟩ := layout_mem_of_mem (List.mem_of_getElem? row')
            obtain ⟨pc', found'⟩ := findEntry_some_of_mem member gId
            refine ⟨(g, pc'), ?_, header⟩
            rw [row']
            simp only [Option.bind_eq_bind, Option.bind_some, gId, ↓reduceIte, found', ne_eq, not_true_eq_false]
            rfl
          · have row' : (replaced p fi g).functions.val[id.val]? = some h := by
              rw [replaced_other atFi]; exact row
            obtain ⟨b, member⟩ := layout_mem_of_mem (List.mem_of_getElem? row')
            obtain ⟨pc', found'⟩ := findEntry_some_of_mem member sameId
            refine ⟨(h, pc'), ?_, rfl, rfl, rfl, rfl, rfl⟩
            rw [row']
            simp only [Option.bind_eq_bind, Option.bind_some, sameId, ↓reduceIte, found', ne_eq, not_true_eq_false]
            rfl
  exportId := rfl
  funs := funs
  literal := rfl

/-- Replacing a function by one with the same header keeps the closure
signatures when the capture counts are the same. -/
theorem replace_closure_signatures
    (captures : ∀ idx, (captureCounts (replaced p fi g)).lookup idx = (captureCounts p).lookup idx) :
    funSignatures (programLink (funIndex := none) (replaced p fi g)).funs = funSignatures (programLink (funIndex := none) p).funs := by
  funext m index
  simp only [funSignatures, programLink, closureEntries_none]

/-- Under any FunT index table, replacing a function by one with the same header keeps the
closure signatures: the closure table reads each function's module atom, `FuncId`, parameter count
and calling convention, and only whether its entry is placed, not where
(`replace_closure_signatures` is the case without the table). -/
theorem replace_closure_signatures_with (funIndex : Option FunIndexTable) :
    funSignatures (programLink (replaced p fi g) funIndex).funs =
      funSignatures (programLink p funIndex).funs := by
  have hm : g.mod_atom = f.mod_atom := header.1
  have hconv : g.conv = f.conv := header.2.2.1
  have hparams : g.param_types = f.param_types := header.2.2.2.1
  funext m key
  cases funIndex with
  | none => simp only [funSignatures, programLink, closureEntries_none]
  | some table =>
    have length : (replaced p fi g).functions.val.length = p.functions.val.length := by
      simp only [alloc.vec.Vec.set_val_eq, List.length_set]
    -- the replacement keeps every function's module atom and `FuncId`
    have keys : (replaced p fi g).functions.val.map (fun h => (h.mod_atom.val, h.id.val)) =
        p.functions.val.map (fun h => (h.mod_atom.val, h.id.val)) := by
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_map, List.getElem?_map]
      by_cases atJ : j = fi.val
      · subst atJ
        rw [replaced_at pAt, pAt]
        simp [hm, ident]
      · rw [replaced_other atJ]
    have pick : ∀ q : ssa.SsaProgram, closureFunction q (some table) m key =
        (((q.functions.val.map (fun h => (h.mod_atom.val, h.id.val))).find?
          fun k => k.1 = m ∧ (table m k.2).map Prod.fst = some key).map Prod.snd).getD
          q.functions.val.length := by
      intro q
      simp only [closureFunction]
      rw [List.find?_map, Option.map_map]
      rfl
    have chosen : closureFunction (replaced p fi g) (some table) m key =
        closureFunction p (some table) m key := by
      rw [pick (replaced p fi g), pick p, keys, length]
    -- a function is placed in its module's layout iff its `FuncId` is listed there
    have placed : ∀ (h : ssa.SsaFunction) (q : ssa.SsaProgram), h ∈ q.functions.val →
        (findEntry (moduleLayout q h.mod_atom.val) h.id).isSome = true := by
      intro h q member
      obtain ⟨b, found⟩ := layout_mem_of_mem member
      obtain ⟨pc, entry⟩ := findEntry_some_of_mem found rfl
      rw [entry]; rfl
    simp only [funSignatures, programLink, closureEntries, chosen]
    generalize closureFunction p (some table) m key = index
    by_cases atFi : index = fi.val
    · subst atFi
      rw [replaced_at pAt, pAt]
      simp only [Option.bind_eq_bind, Option.bind_some, ident, hm, hparams, hconv]
      split
      · rfl
      · rename_i sameRow
        simp only [not_or, Decidable.not_not] at sameRow
        cases table m fi.val with
        | none => rfl
        | some row =>
          obtain ⟨_, n⟩ := row
          simp only [Option.bind_some]
          split
          · rfl
          · cases hc : f.conv with
            | UnboxedWorker => rfl
            | Boxed =>
              have gPlaced := placed g (replaced p fi g) (List.mem_of_getElem? (replaced_at pAt))
              have fPlaced := placed f p (List.mem_of_getElem? pAt)
              rw [hm, ident] at gPlaced
              obtain ⟨pcG, hG⟩ := Option.isSome_iff_exists.mp gPlaced
              obtain ⟨pcF, hF⟩ := Option.isSome_iff_exists.mp fPlaced
              rw [sameRow.2] at hG hF
              simp [hG, hF]
    · rw [replaced_other atFi]
      cases row : p.functions.val[index]? with
      | none => rfl
      | some h =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        split
        · rfl
        · rename_i sameRow
          simp only [not_or, Decidable.not_not] at sameRow
          cases table m index with
          | none => rfl
          | some entry =>
            obtain ⟨_, n⟩ := entry
            simp only [Option.bind_some]
            split
            · rfl
            · cases h.conv with
              | UnboxedWorker => rfl
              | Boxed =>
                have hNew := placed h (replaced p fi g)
                  (List.mem_of_getElem? (by rw [replaced_other atFi]; exact row))
                have hOld := placed h p (List.mem_of_getElem? row)
                obtain ⟨pcN, hN⟩ := Option.isSome_iff_exists.mp hNew
                obtain ⟨pcO, hO⟩ := Option.isSome_iff_exists.mp hOld
                rw [sameRow.2] at hN hO
                simp [hN, hO]

/-- **A program with one function replaced lowers**, whatever the new
function's size, when the new function has the same call header and lowers,
and the closure signatures stay the same. -/
theorem program_replace
    (funs : funSignatures (programLink (funIndex := none) (replaced p fi g)).funs = funSignatures (programLink (funIndex := none) p).funs)
    (newLowered : ∀ base, ∃ code, function g base (fun _ => none) (programLink (funIndex := none) (replaced p fi g)) = some code)
    {external : Exports} {source : Program} (lowered : program (funIndex := none) p external = some source) :
    ∃ target, program (funIndex := none) (replaced p fi g) external = some target := by
  have cover := replace_link_covers pAt header ident funs
  unfold program
  obtain ⟨codes', runs'⟩ := mapM_some_of_forall
    (f := moduleCode (replaced p fi g) (programLink (funIndex := none) (replaced p fi g)))
    (xs := ((replaced p fi g).functions.val.map (·.mod_atom.val)).eraseDups) (by
      intro m _
      unfold moduleCode
      obtain ⟨members, built⟩ := mapM_some_of_forall
        (f := fun (pair : ssa.SsaFunction × Nat) => function pair.1 pair.2 (fun _ => none)
          (programLink (funIndex := none) (replaced p fi g)))
        (xs := moduleLayout (replaced p fi g) m) (by
          rintro ⟨h, b⟩ member
          have inProgram := layout_mem member
          simp only [replaced, alloc.vec.Vec.set_val_eq] at inProgram
          rcases List.mem_or_eq_of_mem_set inProgram with old | rfl
          · obtain ⟨base, code, original⟩ := program_function_some lowered old
            obtain ⟨code', rebased⟩ := function_rebase (base' := b) original
            exact function_covers cover rebased
          · exact newLowered b)
      exact ⟨(m, members.foldl (· ++ ·) #[]), by simp [built]⟩)
  simp only [runs', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact ⟨_, rfl⟩

end Replace

end BeamcProofs.Opt.Extracted.CoreToFullSsa
