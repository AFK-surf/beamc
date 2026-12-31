import BeamcProofs.Opt.Extracted.CoreToFullSsaExt

/-! # An empty FunT index table changes no translation (`FUNINDEX-TOP`, top-level threading)

The top-level statements pass the FunT index table explicitly (`some (Stages.funIndex st)`,
`Top/FunIndexTop.lean`). When the table names no lambda (every module's FunT is empty, as in the
certified build before the switch that admits `make_fun3`, `DecodeProj.TablesNarrow.funsEmpty`), the closure table it builds is empty, as
without a table, and the table is never read: the translation with it is the translation without it.
Unlike `program_funIndex_noMakeFun`, this needs no `NoMakeFun`: a `MakeFun` row is refused either
way, since its closure-table lookup fails. -/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa.Internal (closureEntries moduleCode)

/-- A FunT index table that names no lambda. -/
def FunIndexTable.Empty (table : FunIndexTable) : Prop := ∀ m id, table m id = none

/-- With an empty table the closure table is empty, as without one. -/
theorem closureEntries_empty {p : ssa.SsaProgram} {table : FunIndexTable} (empty : table.Empty) :
    closureEntries p (some table) = closureEntries p none := by
  have none' : ∀ m id, table m id = none := empty
  funext m key
  simp only [CoreToFullSsa.Internal.closureEntries]
  cases p.functions.val[closureFunction p (some table) m key]? <;> simp [none']

/-- The link with an empty table differs from the one without only in its (unread) `funIndex`. -/
theorem programLink_empty {p : ssa.SsaProgram} {table : FunIndexTable} (empty : table.Empty) :
    programLink p (some table) = { programLink (funIndex := none) p with funIndex := some table } := by
  simp only [programLink, closureEntries_empty empty]

/-- The table is read only by `MakeFun`, after the closure-table lookup, which fails on an empty
closure table whatever the table. -/
theorem instr_funIndex_emptyFuns {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    (ins : ssa.SsaInstr) {link : Link} (noFuns : link.funs = fun _ _ => none)
    (x : Option FunIndexTable) :
    instr f base entry ins { link with funIndex := x } = instr f base entry ins link := by
  cases ins
  all_goals first
    | rfl
    | (simp only [instr, noFuns]; cases link.callee _ <;> rfl)
    | (rename_i exc; cases exc <;> rfl)
    | (rename_i exc; cases exc <;> simp only [instr] <;> (repeat' split) <;> rfl)

theorem term_funIndex_any {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} (t : ssa.SsaTerm) (link : Link)
    (x : Option FunIndexTable) :
    term f base entry localEntry t { link with funIndex := x } = term f base entry localEntry t link := by
  cases t <;> rfl

theorem function_funIndex_emptyFuns {f : ssa.SsaFunction} {base : Nat}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} (noFuns : link.funs = fun _ _ => none)
    (x : Option FunIndexTable) :
    function f base localEntry { link with funIndex := x } = function f base localEntry link := by
  simp only [function, block, instr_funIndex_emptyFuns _ noFuns, term_funIndex_any]

/-- **An empty FunT index table changes no reference translation.** -/
theorem program_funIndex_empty (p : ssa.SsaProgram) (external : Exports) {table : FunIndexTable}
    (empty : table.Empty) : program p external (some table) = program (funIndex := none) p external := by
  have noFuns : (programLink (funIndex := none) p).funs = fun _ _ => none := by
    funext m key; simp [programLink, CoreToFullSsa.Internal.closureEntries]
  have code : moduleCode p (programLink p (some table)) = moduleCode p (programLink (funIndex := none) p) := by
    rw [programLink_empty empty]
    funext m
    simp only [CoreToFullSsa.Internal.moduleCode, function_funIndex_emptyFuns noFuns]
  have funsEq : (programLink p (some table)).funs = (programLink (funIndex := none) p).funs := by
    simp only [programLink, closureEntries_empty empty]
  unfold program
  simp only [code, funsEq]
  try rfl

theorem instrExt_funIndex_emptyFuns {ctx : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} (ins : ssa.SsaInstr) {link : Link} (noFuns : link.funs = fun _ _ => none)
    (x : Option FunIndexTable) (resume : Option Edge) :
    instrExt ctx f base entry ins { link with funIndex := x } resume = instrExt ctx f base entry ins link resume := by
  simp only [instrExt, instr_funIndex_emptyFuns _ noFuns]

theorem bodyExt_funIndex_emptyFuns {ctx : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} (noFuns : link.funs = fun _ _ => none)
    (x : Option FunIndexTable) (resume : Option Edge) :
    ∀ body, bodyExt ctx f base entry { link with funIndex := x } resume body =
      bodyExt ctx f base entry link resume body
  | [] => rfl
  | i :: rest => by
    simp only [bodyExt, instrExt_funIndex_emptyFuns _ noFuns,
      bodyExt_funIndex_emptyFuns noFuns x resume rest]

theorem functionExt_funIndex_emptyFuns {ctx : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : Link} (noFuns : link.funs = fun _ _ => none) (x : Option FunIndexTable) :
    functionExt ctx f base { link with funIndex := x } = functionExt ctx f base link := by
  simp only [functionExt, blockExt, bodyExt_funIndex_emptyFuns noFuns, termBlockExt, termExt,
    term_funIndex_any]

/-- **An empty FunT index table changes no full-form translation.** -/
theorem programExt_funIndex_empty (p : ssa.SsaProgram) (external : Exports) {table : FunIndexTable}
    (empty : table.Empty) : programExt p external (some table) = programExt (funIndex := none) p external := by
  have noFuns : (programLink (funIndex := none) p).funs = fun _ _ => none := by
    funext m key; simp [programLink, CoreToFullSsa.Internal.closureEntries]
  have code : moduleCodeExt p (programLink p (some table)) = moduleCodeExt p (programLink (funIndex := none) p) := by
    rw [programLink_empty empty]
    funext m
    simp only [moduleCodeExt, functionExt_funIndex_emptyFuns noFuns]
  have funsEq : (programLink p (some table)).funs = (programLink (funIndex := none) p).funs := by
    simp only [programLink, closureEntries_empty empty]
  unfold programExt
  simp only [code, funsEq]
  try rfl

end BeamcProofs.Opt.Extracted.CoreToFullSsa
