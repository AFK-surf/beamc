import BeamcCore.Abi.Funs
import BeamcProofs.Opt.Extracted.CoreToFullSsaF0
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtAgree
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtRows
import BeamcProofs.Opt.Extracted.CoreToFullSsaTable
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtPrims

/-!
**The full-form translation on F0 rows with the `func_info` raise** (`REFERENCE-F0-RAISE`, E1).
`CoreToFullSsa.term` has no `Raise` row, so a function whose `func_info` block survives
compaction (a clause that does not match jumps to it) is outside `CoreToFullSsa.program`.
`programExt` translates that row (`termExt`: `throwException error reason []`). A program whose
functions are F0 rows the reference translation accepts, except that a block may end in a raise
of class `error` (`RefFunctionExt`), is in the domain of `programExt`; with no such raise
(`RefFunctionExt.ref`) it is `RefFunction`, and `programExt` is `program` there
(`programExt_of_program`).
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open CoreToFullSsa.Internal (placeFunctions moduleLayout)

/-- A terminator `programExt` accepts on F0 rows: one the reference translation accepts, or a
raise of class `error` (the `func_info` row). -/
def RefTermExt (link : Link) (f : ssa.SsaFunction) (t : ssa.SsaTerm) : Prop :=
  RefTerm link f t ∨ ∃ reason, t = .Raise beamc_core.abi.EXC_ERROR reason

/-- A function of F0 rows `programExt` accepts. -/
def RefFunctionExt (link : Link) (f : ssa.SsaFunction) : Prop :=
  f.blocks.val ≠ [] ∧ ∀ b ∈ f.blocks.val, (∀ ins ∈ b.instrs.val, RefInstr link f ins) ∧ RefTermExt link f b.term

/-- Without a raise row, `RefFunctionExt` is `RefFunction`. -/
theorem RefFunctionExt.ref {link : Link} {f : ssa.SsaFunction} (ok : RefFunctionExt link f)
    (noRaise : ∀ b ∈ f.blocks.val, ∀ cls reason, b.term ≠ .Raise cls reason) : RefFunction link f := by
  refine ⟨ok.1, fun b member => ⟨(ok.2 b member).1, ?_⟩⟩
  rcases (ok.2 b member).2 with ref | ⟨reason, raise⟩
  · exact ref
  · exact absurd raise (noRaise b member _ reason)

/-- A reference function is a `RefFunctionExt` one. -/
theorem RefFunction.ext {link : Link} {f : ssa.SsaFunction} (ok : RefFunction link f) :
    RefFunctionExt link f :=
  ⟨ok.1, fun b member => ⟨(ok.2 b member).1, .inl (ok.2 b member).2⟩⟩

/-! ### The NifStart link (`OPT_IN_LINK_OPEN` NifStart)

A `-nifs` stub's query `loaded = NifStart [M, F, A]` (`lift.rs` `lift_nif_start`) is no row of
the reference translation (`RefInstr` rejects it), but `instrExt` translates it to the `nifStart`
row (`instrExt_nifStart_query`), and so does the lifter's linker (`LiftSsaExt.instr_nifStart_query`).
`RefFunctionNif` is `RefFunctionExt` with those rows allowed; every `RefFunctionExt` function is one
(`RefFunctionExt.nif`). -/

/-- The stub's query row: three operands, no exception edge, a destination `boolRep` reads. -/
def NifStartQuery (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .Prim dsts .NifStart args none => (∃ m fn a, args.val = [m, fn, a]) ∧ (boolRep f dsts.val).isSome
  | _ => False

/-- A term comparison with no exception edge into an unboxed destination (`is_eq_exact` and its
family): `instrExt` translates it to its extended `comparison` primitive, which the lift's
`.primitive` lowers to (`LiftF0ExtLink.cmp_pair`). -/
def CmpRow (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .Prim dsts (.Cmp _) _ none => boxedFor f dsts.val = false
  | _ => False

/-- A list cell row (`put_list`): `instrExt` translates it to its extended `makeCons` primitive
(`instrExt_makeCons`), which the lift's `.primitive` lowers to (`LiftF0ExtLink.cons_pair`). -/
def ConsRow : ssa.SsaInstr → Prop
  | .MakeCons _ _ _ => True
  | _ => False

/-- The primitives the lifter emits for `is_integer` … `is_boolean`, `test_arity`,
`is_tagged_tuple` and `has_map_fields`. -/
def TestOp : ssa.PrimOp → Prop
  | .TypeTest _ | .IsFunctionArity | .TestArity _ | .IsTaggedTuple _ _ | .HasMapFields => True
  | _ => False

/-- A type, arity, tagged-tuple or map-key test with no exception edge into one unboxed `Bool`, as the lifter
emits it: `instrExt` and the lift's linker lower it to the same row (`LiftF0ExtLink.test_pair`). -/
def TestRow (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .Prim dsts op _ none => TestOp op ∧ boolRep f dsts.val = some false
  | _ => False

/-- A map or tuple-update row as the lifter emits it: `put_map_assoc`, `put_map_exact` and
`update_record` with no exception edge (they raise), and `get_map_elements`, whose edge names a
block without parameters. `CoreToFullSsa.instr` translates each (`LiftF0ExtLink.map_pair`). -/
def MapRow (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .Prim _ .MapPutAssoc _ none => True
  | .Prim _ .MapPutExact _ none => True
  | .Prim _ (.UpdateRecord _ _ _) _ none => True
  | .Prim _ .MapGetElements _ (some e) => ∃ b, f.blocks.val[e.val]? = some b ∧ b.params.val = []
  | _ => False

/-- The operation and exception edge of a map or tuple-update row the narrow build keeps
(`check_narrow`'s `refused_instr`); `MapRow` adds that the edge of `get_map_elements` names a block
without parameters (`MapRow.of_op`), which the verifier gives. -/
def MapOp : ssa.PrimOp → Option ssa.BlockId → Prop
  | .MapPutAssoc, none | .MapPutExact, none | .UpdateRecord _ _ _, none | .MapGetElements, some _ => True
  | _, _ => False

theorem MapRow.of_op {f : ssa.SsaFunction} {d args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {exc : Option ssa.BlockId} (map : MapOp op exc)
    (edge : ∀ e, exc = some e → ∃ b, f.blocks.val[e.val]? = some b ∧ b.params.val = []) :
    MapRow f (.Prim d op args exc) := by
  cases op <;> cases exc <;> first
    | exact map.elim
    | exact trivial
    | exact edge _ rfl

/-- A `CallBif` whose failure edge names a parameterless block (`bifFailure`). -/
def BifFailRow (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .CallBif _ _ _ _ (some e) => ∃ b, f.blocks.val[e.val]? = some b ∧ b.params.val = []
  | _ => False

/-- A row `programExt` accepts on F0 functions with NifStart stubs, comparison, list cell, test,
map and guard-BIF failure rows. -/
def RefInstrNif (link : Link) (f : ssa.SsaFunction) (i : ssa.SsaInstr) : Prop :=
  RefInstr link f i ∨ NifStartQuery f i ∨ CmpRow f i ∨ ConsRow i ∨ TestRow f i ∨ MapRow f i ∨
    BifFailRow f i

/-- A multi-way switch of at least two cases (`select_val`, `SELECT-ONE-PAIR`) whose case and
fallback edges name blocks of matching arity: `termBlockExt` lowers it to the extended `select`
whatever its pc (`lowerSelect_many`). -/
def SwitchTerm (f : ssa.SsaFunction) : ssa.SsaTerm → Prop
  | .Switch _ _ cases target args =>
    2 ≤ cases.val.length ∧
      (∀ c ∈ cases.val, ∃ b, f.blocks.val[c.target.val]? = some b ∧ b.params.val.length = c.args.val.length) ∧
      ∃ b, f.blocks.val[target.val]? = some b ∧ b.params.val.length = args.val.length
  | _ => False

/-- A terminator `programExt` accepts on F0 functions: the reference ones, the `func_info` raise, or a
switch of at least two cases. -/
def RefTermNif (link : Link) (f : ssa.SsaFunction) (t : ssa.SsaTerm) : Prop :=
  RefTermExt link f t ∨ SwitchTerm f t

/-- With two or more cases and a parameter operand, `lowerSelect` is the extended `select` at every pc. -/
theorem lowerSelect_many {kind : SelectKind} {slot : Nat} {cs : List (FullVal × Edge)} {fallback : Edge}
    (pc : Nat) (two : 2 ≤ cs.length) :
    lowerSelect kind (.param slot) cs fallback pc = .ext (.select kind (.param slot) cs fallback) := by
  match cs, two with
  | _ :: _ :: _, _ => cases kind <;> rfl

/-- A function of F0 rows, NifStart queries, comparison, list cell, test and map rows, and switches
`programExt` accepts. -/
def RefFunctionNif (link : Link) (f : ssa.SsaFunction) : Prop :=
  f.blocks.val ≠ [] ∧ ∀ b ∈ f.blocks.val, (∀ ins ∈ b.instrs.val, RefInstrNif link f ins) ∧ RefTermNif link f b.term

theorem RefFunctionExt.nif {link : Link} {f : ssa.SsaFunction} (ok : RefFunctionExt link f) :
    RefFunctionNif link f :=
  ⟨ok.1, fun b member => ⟨fun ins inside => .inl ((ok.2 b member).1 ins inside), .inl (ok.2 b member).2⟩⟩

/-- A `RefFunctionNif` function with no primitive row, no list cell row, no switch and no
`CallBif` failure edge is `RefFunctionExt`. -/
theorem RefFunctionNif.ext {link : Link} {f : ssa.SsaFunction} (ok : RefFunctionNif link f)
    (noPrim : ∀ b ∈ f.blocks.val, ∀ d op args exc, ssa.SsaInstr.Prim d op args exc ∉ b.instrs.val)
    (noCons : ∀ b ∈ f.blocks.val, ∀ d head tail, ssa.SsaInstr.MakeCons d head tail ∉ b.instrs.val)
    (noSwitch : ∀ b ∈ f.blocks.val, ∀ v k cases d args, b.term ≠ .Switch v k cases d args)
    (noBifExc : ∀ b ∈ f.blocks.val, ∀ d m n args e, ssa.SsaInstr.CallBif d m n args (some e) ∉ b.instrs.val) :
    RefFunctionExt link f := by
  refine ⟨ok.1, fun b member => ⟨fun ins inside => ?_, ?_⟩⟩
  rotate_left
  · rcases (ok.2 b member).2 with t | sw
    · exact t
    · have nsw := noSwitch b member
      generalize b.term = t at sw nsw
      cases t <;> simp only [SwitchTerm] at sw
      exact absurd rfl (nsw _ _ _ _ _)
  rcases (ok.2 b member).1 ins inside with ref | query | cmp | cons | test | map | bf
  · exact ref
  · cases ins with
    | Prim d op args exc => exact absurd inside (noPrim b member d op args exc)
    | _ => simp [NifStartQuery] at query
  · cases ins with
    | Prim d op args exc => exact absurd inside (noPrim b member d op args exc)
    | _ => simp [CmpRow] at cmp
  · cases ins with
    | MakeCons d head tail => exact absurd inside (noCons b member d head tail)
    | _ => simp [ConsRow] at cons
  · cases ins with
    | Prim d op args exc => exact absurd inside (noPrim b member d op args exc)
    | _ => simp [TestRow] at test
  · cases ins with
    | Prim d op args exc => exact absurd inside (noPrim b member d op args exc)
    | _ => simp [MapRow] at map
  · cases ins with
    | CallBif d m n args exc =>
      cases exc with
      | none => simp [BifFailRow] at bf
      | some e => exact absurd inside (noBifExc b member d m n args e)
    | _ => simp [BifFailRow] at bf

theorem exceptionClass_error : exceptionClass beamc_core.abi.EXC_ERROR = some .error := by
  simp [exceptionClass, beamc_core.abi.EXC_ERROR]

/-- F0 rows have no handler block: every handler block starts with `GetException` or
`CatchValue`, which `RefInstr` rejects. -/
theorem noHandler_of_rows {link : Link} {f : ssa.SsaFunction}
    (rows : ∀ b ∈ f.blocks.val, ∀ ins ∈ b.instrs.val, RefInstr link f ins) :
    ∀ e, handlerAt f e = none := by
  intro e
  cases hk : handlerAt f e with
  | none => rfl
  | some k =>
    exfalso
    obtain ⟨row, rowMem, d, a, landing⟩ := handlerAt_landing hk
    rcases landing with member | member
    · have := rows row rowMem _ member
      simp [RefInstr] at this
    · have := rows row rowMem _ member
      simp [RefInstr] at this

/-- The rows `RefInstrNif` accepts have no handler block (none is a landing). -/
theorem noHandler_of_nif_rows {link : Link} {f : ssa.SsaFunction}
    (rows : ∀ b ∈ f.blocks.val, ∀ ins ∈ b.instrs.val, RefInstrNif link f ins) :
    ∀ e, handlerAt f e = none := by
  intro e
  cases hk : handlerAt f e with
  | none => rfl
  | some k =>
    exfalso
    obtain ⟨row, rowMem, d, a, landing⟩ := handlerAt_landing hk
    rcases landing with member | member
    · rcases rows row rowMem _ member with ref | query | cmp | cons | test | map | bf
      · simp [RefInstr] at ref
      · simp [NifStartQuery] at query
      · simp [CmpRow] at cmp
      · simp [ConsRow] at cons
      · simp [TestRow, TestOp] at test
      · simp [MapRow] at map
      · simp [BifFailRow] at bf
    · rcases rows row rowMem _ member with ref | query | cmp | cons | test | map | bf
      · simp [RefInstr] at ref
      · simp [NifStartQuery] at query
      · simp [CmpRow] at cmp
      · simp [ConsRow] at cons
      · simp [TestRow, TestOp] at test
      · simp [MapRow] at map
      · simp [BifFailRow] at bf

theorem blockExt_isSome {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {b : ssa.SsaBlock} {index : Nat} (noHandler : ∀ e, handlerAt f e = none)
    (instrs : ∀ ins ∈ b.instrs.val, RefInstr link f ins) (last : RefTermExt link f b.term) :
    (blockExt names f base entry link b index).isSome := by
  obtain ⟨body, bodyRun⟩ := mapM_isSome (g := fun i => instr f base entry i link)
    (fun i member => instr_isSome (instrs i member))
  have bodyExtRun := bodyExt_of_mapM (names := names) (resume := resumeEdge f base entry b.term)
    noHandler bodyRun
  rcases last with ref | ⟨reason, raise⟩
  · obtain ⟨t, tRun⟩ := Option.isSome_iff_exists.mp
      (term_isSome (base := base) (entry := entry) (localEntry := fun _ => none) (link := link) ref)
    simp [blockExt, bodyExtRun, termBlockExt_of_term tRun]
  · rw [raise] at bodyExtRun
    simp [blockExt, raise, bodyExtRun, termBlockExt_raise exceptionClass_error]

theorem functionExt_isSome {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {link : Link}
    (ok : RefFunctionExt link f) : (functionExt names f base link).isSome := by
  obtain ⟨nonempty, rows⟩ := ok
  have noHandler := noHandler_of_rows (fun b member => (rows b member).1)
  cases hentry : f.blocks.val with
  | nil => exact absurd hentry nonempty
  | cons entry rest =>
    obtain ⟨blocks, run⟩ := mapM_isSome (xs := f.blocks.val.zipIdx)
      (g := fun (bi : ssa.SsaBlock × Nat) => blockExt names f base entry.params.val link bi.1 bi.2)
      (fun bi member => by
        obtain ⟨b, i⟩ := bi
        obtain ⟨_, lt, eq⟩ := List.mem_zipIdx member
        have bMem : b ∈ f.blocks.val := by rw [eq]; exact List.getElem_mem _
        exact blockExt_isSome noHandler (rows b bMem).1 (rows b bMem).2)
    rw [hentry] at run
    unfold functionExt
    rw [hentry]
    simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some]
    rw [run]
    rfl

/-- **`REFERENCE-F0-RAISE`, the translation part.** A program all of whose functions are F0 rows
`programExt` accepts under the program's own link is in the domain of `programExt`, whatever
`external`. -/
theorem programExt_isSome {p : ssa.SsaProgram} (external : Exports) {funIndex : Option FunIndexTable}
    (ok : ∀ f ∈ p.functions.val, RefFunctionExt (programLink p funIndex) f) :
    (programExt p external funIndex).isSome := by
  have modules : ∀ m ∈ (p.functions.val.map (·.mod_atom.val)).eraseDups,
      (moduleCodeExt p (programLink p funIndex) m).isSome := by
    intro m _
    obtain ⟨members, run⟩ := mapM_isSome (xs := moduleLayout p m)
      (g := fun fb => functionExt (.ofProgram p) fb.1 fb.2 (programLink p funIndex))
      (fun fb member => by
        obtain ⟨g, b⟩ := fb
        have inFiltered := placeFunctions_mem (fs := p.functions.val.filter
          (fun f => f.mod_atom.val == m)) (pc := 0) member
        exact functionExt_isSome (ok g (List.mem_filter.mp inFiltered).1))
    simp [moduleCodeExt, run]
  obtain ⟨code, run⟩ := mapM_isSome modules
  simp [programExt, run]

theorem programExt_some {p : ssa.SsaProgram} (external : Exports) {funIndex : Option FunIndexTable}
    (ok : ∀ f ∈ p.functions.val, RefFunctionExt (programLink p funIndex) f) :
    ∃ q, programExt p external funIndex = some q :=
  Option.isSome_iff_exists.mp (programExt_isSome external ok)

/-- With no raise row, `programExt` is `program` (`programExt_of_program`): the full-form
translation adds nothing where the reference one is defined. -/
theorem programExt_eq_program_of_noRaise {p : ssa.SsaProgram} (external : Exports)
    {funIndex : Option FunIndexTable}
    (ok : ∀ f ∈ p.functions.val, RefFunctionExt (programLink p funIndex) f)
    (noRaise : ∀ f ∈ p.functions.val, ∀ b ∈ f.blocks.val, ∀ cls reason, b.term ≠ .Raise cls reason) :
    ∃ std, program p external funIndex = some std ∧ programExt p external funIndex = some std := by
  obtain ⟨std, run⟩ := program_some_with external funIndex (fun f member => (ok f member).ref (noRaise f member))
  exact ⟨std, run, programExt_of_program_with run⟩

end BeamcProofs.Opt.Extracted.CoreToFullSsa
