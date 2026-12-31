import BeamcProofs.Opt.FullPassSound.Fold.FactUpdates
import BeamcProofs.Opt.FullPassSound.Fold.BuiltinReturns
import BeamcProofs.Opt.FullPassSound.Fold.CheckedUnknownCommit

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

def IsRawInteger : FullVal → Prop
  | .i64 _ => True
  | _ => False

def IntegerRepresentationMismatch (ty : Option ssa.ValType) (value : FullVal) : Prop :=
  (ty = some .I64 ∧ ¬ IsRawInteger value) ∨ (ty = some .Term ∧ IsRawInteger value)

/-- Facts used to materialize an integer do not constrain a value
incompatible with the slot's integer representation. -/
def NumericFactRepresentation (ty : Option ssa.ValType) (fact : witness.ValFact) (value : FullVal) : Prop :=
  IntegerRepresentationMismatch ty value → fact = .Any

theorem NumericFactRepresentation.unrestricted {ty : Option ssa.ValType} {value : FullVal} :
    NumericFactRepresentation ty .Any value := fun _ => rfl

theorem NumericFactRepresentation.of_checked {ty : Option ssa.ValType} {value : FullVal}
    {inferred claim : witness.ValFact}
    (representation : NumericFactRepresentation ty inferred value)
    (covered : FactsProofs.leqP inferred claim = true) : NumericFactRepresentation ty claim value := by
  intro mismatch
  cases representation mismatch
  cases claim <;> first | rfl | contradiction

theorem NumericFactRepresentation.meet {ty : Option ssa.ValType} {value : FullVal}
    {first second combined : witness.ValFact}
    (before : NumericFactRepresentation ty first value) (after : NumericFactRepresentation ty second value)
    (run : opt.fold.meet first second = ok combined) : NumericFactRepresentation ty combined value := by
  intro mismatch
  cases before mismatch
  cases after mismatch
  have anyMeet : opt.fold.meet .Any .Any = ok .Any := by simp [opt.fold.meet, opt.facts.meet, opt.facts.leq]
  exact Result.ok_injective (run.symm.trans anyMeet)

theorem NumericFactRepresentation.join {ty : Option ssa.ValType} {value : FullVal}
    {first second combined : witness.ValFact}
    (valid : NumericFactRepresentation ty first value ∨ NumericFactRepresentation ty second value)
    (run : opt.facts.join first second = ok combined) : NumericFactRepresentation ty combined value := by
  intro mismatch
  rcases valid with left | right
  · cases left mismatch
    rw [FactsProofs.join_eq] at run
    cases second <;> exact (Result.ok_injective run).symm
  · cases right mismatch
    rw [FactsProofs.join_eq] at run
    cases first <;> exact (Result.ok_injective run).symm

theorem NumericFactRepresentation.raw {ty : Option ssa.ValType} {value : FullVal} {fact : witness.ValFact}
    (representation : NumericFactRepresentation ty fact value) (typed : ty = some .I64)
    (known : fact ≠ .Any) : ∃ raw : Int64, value = .i64 raw := by
  cases value <;> first
    | exact ⟨_, rfl⟩
    | exact (known (representation (.inl ⟨typed, by simp [IsRawInteger]⟩))).elim

theorem NumericFactRepresentation.boxed {ty : Option ssa.ValType} {value : FullVal} {lo hi : I64}
    (representation : NumericFactRepresentation ty (.SmallInt lo hi) value) (typed : ty = some .Term)
    (known : FactsProofs.gamma (.SmallInt lo hi) (factValue value)) : ∃ boxed : Int, value = .int boxed := by
  cases value <;> try solve | exact False.elim known
  case int => exact ⟨_, rfl⟩
  case i64 => cases representation (.inr ⟨typed, True.intro⟩)
  case bool value => cases value <;> cases known

theorem NumericFactRepresentation.of_boxed_slot {ty : Option ssa.ValType} {fact : witness.ValFact}
    {value : FullVal} (typed : ty = some .Term) (boxed : ¬ IsRawInteger value) :
    NumericFactRepresentation ty fact value := by
  intro mismatch
  rcases mismatch with ⟨raw, _⟩ | ⟨_, raw⟩
  · rw [typed] at raw
    cases raw
  · exact (boxed raw).elim

theorem NumericFactRepresentation.of_raw_slot {ty : Option ssa.ValType} {fact : witness.ValFact}
    {value : Int64} (typed : ty = some .I64) :
    NumericFactRepresentation ty fact (.i64 value) := by
  intro mismatch
  rcases mismatch with ⟨_, notRaw⟩ | ⟨boxed, _⟩
  · exact (notRaw True.intro).elim
  · rw [typed] at boxed
    cases boxed

theorem NumericFactRepresentation.of_non_integer_slot {ty : Option ssa.ValType} {fact : witness.ValFact}
    {value : FullVal} (notRaw : ty ≠ some .I64) (notTerm : ty ≠ some .Term) :
    NumericFactRepresentation ty fact value := by
  intro mismatch
  rcases mismatch with ⟨raw, _⟩ | ⟨boxed, _⟩
  · exact (notRaw raw).elim
  · exact (notTerm boxed).elim

theorem builtin_result_representation {p : ssa.SsaProgram} {f : ssa.SsaFunction} {block : ssa.SsaBlock}
    {dsts args : alloc.vec.Vec ssa.ValId} {intrinsic : ssa.InlineBif} {m n : U32} {fail : Option ssa.BlockId}
    {dst : ssa.ValId} {argVals : List FullVal} {value : FullVal} {table : Slice witness.ValFact} {fact : witness.ValFact}
    (slots : BuiltinFactResultSlots p)
    (member : f ∈ p.functions.val) (row : block ∈ f.blocks.val)
    (instruction : .Prim dsts (.Bif intrinsic m n) args fail ∈ block.instrs.val)
    (single : dsts.val = [dst])
    (correct : BifCallResult intrinsic argVals value)
    (learned : opt.facts.prim_fact (.Bif intrinsic m n) args.deref table = ok fact) :
    NumericFactRepresentation f.val_types.val[dst.val]? fact value := by
  by_cases used : UsesBuiltinResultFact intrinsic
  swap
  · have unrestricted : fact = .Any := by
      cases intrinsic <;> first | exact (used True.intro).elim | exact (Result.ok_injective learned).symm
    rw [unrestricted]
    exact .unrestricted
  obtain ⟨result, resultAt, typed⟩ := slots member row instruction used
  have sameDst := (List.cons.inj (single.symm.trans resultAt)).1
  subst result
  apply NumericFactRepresentation.of_boxed_slot typed
  cases intrinsic with
  | MathSqrt =>
    obtain ⟨_, rfl⟩ := correct
    exact id
  | TupleSize | ByteSize | BitSize =>
    obtain ⟨_, rfl, _, _⟩ := correct
    exact id
  | Rem | Div =>
    obtain ⟨_, _, _, _, rfl⟩ := correct
    exact id
  | Band | Bor | Bxor | Bsl | Bsr =>
    obtain ⟨_, _, _, rfl⟩ := correct
    exact id
  | Bnot =>
    obtain ⟨_, _, rfl⟩ := correct
    exact id
  | _ => exact False.elim used

/-- The numeric meaning of a useful fact is read at an in-scope SSA value. -/
def ScopedNumericFacts {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (table : Slice witness.ValFact)
    (pc : Nat) (regs : RegFile) : Prop :=
  ScopedValues code (fun id value => NumericFactRepresentation f.val_types.val[id.val]?
    (FactsCheckProofs.getP table.val id) value) pc regs

theorem ScopedNumericFacts.commit_unknown
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {table : Slice witness.ValFact}
    {before after : State World} {runtime : Runtime World}
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (CoreToFullSsa.slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (CoreToFullSsa.slot code.entry.params.val)))
    (known : ScopedNumericFacts code table before.frame.point.pc before.frame.regs)
    (unrestricted : ∀ id ∈ verifierDestinations opcode, FactsCheckProofs.getP table.val id = .Any) :
    ScopedNumericFacts code table after.frame.point.pc after.frame.regs :=
  ScopedValues.commit_observed rows found adjacent edge transfer known
    (fun {_ _} defined _ _ => by rw [unrestricted _ defined]; exact .unrestricted)

/-- A checked BIF destination uses the exact inferred fact and boxed
result class from the registered intrinsic. -/
theorem ScopedNumericFacts.commit_builtin
    {core : ssa.SsaProgram} {fi : Usize} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {dsts args : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
    {intrinsic : ssa.InlineBif} {m n : U32} {table : alloc.vec.Vec witness.ValFact}
    {runtime : Runtime World} {before after : State World}
    {initial : Process World} {initialArgs : List FullVal} {callers : List Continuation}
    (member : f ∈ core.functions.val) (slots : BuiltinFactResultSlots core)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some (.Prim dsts (.Bif intrinsic m n) args fail))
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      (dsts.val.map (CoreToFullSsa.slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after (dsts.val.map (CoreToFullSsa.slot code.entry.params.val)))
    (reached : ProgramReachable runtime program after)
    (history : ReachableReferenceRun code.cfg runtime program initial initialArgs callers after)
    (known : ScopedNumericFacts code table.deref before.frame.point.pc before.frame.regs)
    (checked : LocalDefinitionFacts f core.literals.deref table.deref returns (.Prim dsts (.Bif intrinsic m n) args fail))
    (builtins : BifDestinationFacts code runtime fi) :
    ScopedNumericFacts code table.deref after.frame.point.pc after.frame.regs := by
  apply ScopedValues.commit_observed rows found adjacent edge transfer known
  intro dst value atDst scope read
  obtain ⟨outputs, definitions, transferred, defines, covers⟩ := checked
  have ids : definitions.val = dsts.val := Dce.production_destinations defines
  change dst ∈ dsts.val at atDst
  obtain ⟨index, destination⟩ := List.mem_iff_getElem?.mp (ids.symm ▸ atDst)
  have covered := covers destination
  rw [FactsCheckProofs.deref_val] at covered
  change NumericFactRepresentation f.val_types.val[dst.val]?
    (FactsCheckProofs.getP table.deref.val dst) value
  rw [FactsCheckProofs.deref_val]
  apply NumericFactRepresentation.of_checked _ covered
  rw [List.getD_eq_getElem?_getD]
  cases computed : outputs.val[index]? with
  | none => exact .unrestricted
  | some fact =>
    have rule := primitive_outputs transferred fact (List.mem_of_getElem? computed)
    split at rule
    swap
    · cases rule
      exact .unrestricted
    rename_i singleton
    obtain ⟨first, single⟩ := List.length_eq_one_iff.mp singleton
    have same : dst = first := List.mem_singleton.mp (single ▸ atDst)
    subst first
    have actual : ReferenceSlotValues code runtime fi fi.val dst.val value :=
      ⟨rfl, dst, initial, initialArgs, callers, after, rfl, reached, history, scope, read⟩
    obtain ⟨argVals, hcall, _⟩ := (builtins site.atRow found single).1 actual
    exact builtin_result_representation slots member (List.mem_of_getElem? site.atRow)
      (List.mem_of_getElem? found) single hcall rule

end BeamcProofs.Opt.FullPassSound.Fold
