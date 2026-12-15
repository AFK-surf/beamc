import BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! # The FunT index table is irrelevant without `MakeFun` (`FUNINDEX-TOP`, C3)

`CoreToFullSsa.Link.funIndex` keys closures by FunT index. Its default (`none`) is a transition only;
on a program with no `MakeFun` (every F0 program, `LiftHopGeneric.noMakeFun_of_f0`) the translation
with a table equals the one without. -/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa.Internal (placeFunctions captureCounts closureEntries moduleCode)

/-! ### The FunT index table is irrelevant without `MakeFun` -/

/-- No function of the program builds a closure. F0 programs have this shape
(`LiftHopGeneric.noMakeFun_of_f0`). -/
def NoMakeFun (p : ssa.SsaProgram) : Prop :=
  ∀ f ∈ p.functions.val, ∀ b ∈ f.blocks.val, ∀ d id free, ssa.SsaInstr.MakeFun d id free ∉ b.instrs.val

private theorem mapM_congr_in {α β : Type} {g h : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, g x = h x) → xs.mapM g = xs.mapM h
  | [], _ => rfl
  | x :: xs, same => by
    simp only [List.mapM_cons, same x (List.mem_cons_self ..),
      mapM_congr_in (fun y inside => same y (List.mem_cons_of_mem _ inside))]

theorem instr_funIndex_irrel {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ins : ssa.SsaInstr} (notMake : ∀ d id free, ins ≠ .MakeFun d id free) (link : Link)
    (x : Option FunIndexTable) (y : FunEntries) :
    instr f base entry ins { link with funIndex := x, funs := y } = instr f base entry ins link := by
  cases ins
  all_goals first
    | rfl
    | exact absurd rfl (notMake _ _ _)
    | (rename_i exc; cases exc <;> rfl)
    | (rename_i exc; cases exc <;> simp only [instr] <;> (repeat' split) <;> rfl)

theorem term_funIndex_irrel {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} (t : ssa.SsaTerm) (link : Link)
    (x : Option FunIndexTable) (y : FunEntries) :
    term f base entry localEntry t { link with funIndex := x, funs := y } = term f base entry localEntry t link := by
  cases t <;> rfl

theorem function_funIndex_irrel {f : ssa.SsaFunction} {base : Nat}
    {localEntry : ssa.FuncId → Option Nat}
    (notMake : ∀ b ∈ f.blocks.val, ∀ d id free, ssa.SsaInstr.MakeFun d id free ∉ b.instrs.val)
    (link : Link) (x : Option FunIndexTable) (y : FunEntries) :
    function f base localEntry { link with funIndex := x, funs := y } = function f base localEntry link := by
  unfold function
  congr 1; funext entry
  rw [mapM_congr_in (h := fun b => block f base entry.params.val localEntry b link)]
  intro b member
  unfold block
  rw [term_funIndex_irrel, mapM_congr_in (h := fun i => instr f base entry.params.val i link)]
  intro i inside
  exact instr_funIndex_irrel (fun d id free same => notMake b member d id free (same ▸ inside)) link x y

theorem placeFunctions_mem_funIndex {functions : List ssa.SsaFunction} {pc : Nat}
    {f : ssa.SsaFunction} {entry : Nat} (member : (f, entry) ∈ placeFunctions functions pc) :
    f ∈ functions := by
  induction functions generalizing pc with
  | nil => simp [CoreToFullSsa.Internal.placeFunctions] at member
  | cons first rest ih =>
    simp only [CoreToFullSsa.Internal.placeFunctions, List.mem_cons, Prod.mk.injEq] at member
    rcases member with ⟨rfl, _⟩ | later
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih later)

/-- With or without the table, the link differs only in its closure tables. -/
theorem programLink_with_table (p : ssa.SsaProgram) (x : Option FunIndexTable) :
    programLink p x = { programLink p with funIndex := x, funs := (programLink p x).funs } := rfl

/-- **Without `MakeFun` the FunT index table changes no code** (`FUNINDEX-TOP`, C3, weakened by the
ruling on `CALL-RESOLVES` (B)): the reference translation with a table has the same blocks, atom
table and exports as the one without; only the closure table `funs` (FunT entries) differs, which an
F0 program never reads. -/
theorem program_funIndex_noMakeFun {p : ssa.SsaProgram} (none' : NoMakeFun p) (external : Exports)
    (x : Option FunIndexTable) :
    (program p external x).map ({ · with funs := fun _ _ => none }) = program p external := by
  unfold program
  rw [programLink_with_table p x]
  have code : moduleCode p { programLink p with funIndex := x, funs := (programLink p x).funs } =
      moduleCode p (programLink p) := by
    funext m
    simp only [CoreToFullSsa.Internal.moduleCode]
    rw [mapM_congr_in (h := fun fb => match fb with
      | (g, base) => function g base (fun _ => none) (programLink p))]
    rintro ⟨g, base⟩ member
    have inFilter := placeFunctions_mem_funIndex member
    exact function_funIndex_irrel (none' g (List.mem_filter.mp inFilter).1) _ x _
  simp only [code]
  cases (((p.functions.val.map (·.mod_atom.val)).eraseDups).mapM (moduleCode p (programLink p))) <;> rfl

/-- **A capture-count mismatch is refused** (C3 ruling (B), condition 2): when the closure table's
signature (the FunT's own `num_free`) differs from the `MakeFun`'s environment length, the reference
translation of the `MakeFun` fails. -/
theorem instr_makeFun_captures_mismatch {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {dst : ssa.ValId} {id : ssa.FuncId} {free : alloc.vec.Vec ssa.ValId}
    {callee : ssa.SsaFunction} {pc : Nat} {fnEntry : LocalFunEntry}
    (resolved : link.callee id = some (callee, pc))
    (entryAt : link.funs callee.mod_atom.val (link.closureKey callee.mod_atom.val id.val) = some fnEntry)
    (mismatch : fnEntry.signature.captures ≠ free.val.length) :
    instr f base entry (.MakeFun dst id free) link = none := by
  simp [instr, resolved, entryAt, mismatch]

end BeamcProofs.Opt.Extracted.CoreToFullSsa
