import BeamcProofs.Opt.FullPassSound.Fold.MaterializationReads
import BeamcProofs.Opt.FullPassSound.Fold.InstructionPoints
import BeamcProofs.Opt.FullPassSound.Fold.Intrinsic
import BeamcProofs.Opt.FullPassSound.Fold.BuiltinReturns

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullSsa Extracted
open BeamcProofs.Ssa (bind_eq_ok cast_usize)

def IntegerSlot (f : ssa.SsaFunction) (id : ssa.ValId) : Prop :=
  f.val_types.val[id.val]? = some .Term ∨ f.val_types.val[id.val]? = some .I64

/-- The integer-slot typing rules checked in production opt::wf. -/
structure FoldIntegerWf (f : ssa.SsaFunction) : Prop where
  box : ∀ {block : ssa.SsaBlock} {dst src : ssa.ValId},
    block ∈ f.blocks.val → .BoxI64 dst src ∈ block.instrs.val →
    f.val_types.val[dst.val]? = some .Term ∧ f.val_types.val[src.val]? = some .I64
  unbox : ∀ {block : ssa.SsaBlock} {dst src : ssa.ValId} {fail : ssa.BlockId},
    block ∈ f.blocks.val → .UnboxI64 dst src fail ∈ block.instrs.val →
    f.val_types.val[dst.val]? = some .I64 ∧ f.val_types.val[src.val]? = some .Term
  arithmetic : ∀ {block : ssa.SsaBlock} {op : I64Op}
    {dst lhs rhs : ssa.ValId} {fail : Option ssa.BlockId},
    block ∈ f.blocks.val → arithmeticInstruction op dst lhs rhs fail ∈ block.instrs.val →
    IntegerSlot f dst ∧ f.val_types.val[lhs.val]? = f.val_types.val[dst.val]? ∧
      f.val_types.val[rhs.val]? = f.val_types.val[dst.val]?

/-- Static slot-type rules from production `opt::wf` together with the
approved narrow production `Prim` result-slot contract for ops that
supply non-`Any` facts in `prim_fact`. -/
structure FoldNumericWf (f : ssa.SsaFunction) : Prop extends FoldIntegerWf f where
  constAtom : ∀ {block : ssa.SsaBlock} {dst : ssa.ValId} {atom : U32},
    block ∈ f.blocks.val → .ConstAtom dst atom ∈ block.instrs.val →
    f.val_types.val[dst.val]? = some .Term
  constNil : ∀ {block : ssa.SsaBlock} {dst : ssa.ValId},
    block ∈ f.blocks.val → .ConstNil dst ∈ block.instrs.val →
    f.val_types.val[dst.val]? = some .Term
  makeTuple : ∀ {block : ssa.SsaBlock} {dst : ssa.ValId} {elems : alloc.vec.Vec ssa.ValId} {stack : Bool},
    block ∈ f.blocks.val → .MakeTuple dst elems stack ∈ block.instrs.val →
    f.val_types.val[dst.val]? = some .Term
  primFloatTest : ∀ {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {dst : ssa.ValId},
    block ∈ f.blocks.val → .Prim dsts (.TypeTest .Float) args fail ∈ block.instrs.val →
    dsts.val = [dst] →
    f.val_types.val[dst.val]? = some .Bool ∨ f.val_types.val[dst.val]? = some .Term
  primFloatBox : ∀ {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {dst : ssa.ValId},
    block ∈ f.blocks.val → .Prim dsts .FloatBox args fail ∈ block.instrs.val →
    dsts.val = [dst] →
    f.val_types.val[dst.val]? = some .Term
  jumpEdge : ∀ {block target : ssa.SsaBlock} {targetId : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {k : Nat} {arg param : ssa.ValId},
    block ∈ f.blocks.val → block.term = .Jump targetId args →
    f.blocks.val[targetId.val]? = some target →
    args.val[k]? = some arg → target.params.val[k]? = some param →
    f.val_types.val[arg.val]? = f.val_types.val[param.val]?
  branchEdge : ∀ {block target : ssa.SsaBlock} {cond : ssa.ValId} {yes no : ssa.BlockId}
    {ys ns : alloc.vec.Vec ssa.ValId} {targetId : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    {k : Nat} {arg param : ssa.ValId},
    block ∈ f.blocks.val → block.term = .Branch cond yes ys no ns →
    ((targetId = yes ∧ args = ys) ∨ (targetId = no ∧ args = ns)) →
    f.blocks.val[targetId.val]? = some target →
    args.val[k]? = some arg → target.params.val[k]? = some param →
    f.val_types.val[arg.val]? = f.val_types.val[param.val]?
  branchCond : ∀ {block : ssa.SsaBlock} {cond : ssa.ValId} {yes no : ssa.BlockId}
    {ys ns : alloc.vec.Vec ssa.ValId},
    block ∈ f.blocks.val → block.term = .Branch cond yes ys no ns →
    f.val_types.val[cond.val]? = some .Bool ∨ f.val_types.val[cond.val]? = some .Term

/-- Whole-program static slot typing for numeric representation tracking:
production `opt::wf` function/call/return typing plus the approved narrow
`Prim` result-slot contract (`BuiltinFactResultSlots`, `TypeTest`, `FloatBox`). -/
structure FoldProgramNumericWf (core : ssa.SsaProgram) : Prop where
  fn : ∀ {f : ssa.SsaFunction}, f ∈ core.functions.val → FoldNumericWf f
  builtinSlots : BuiltinFactResultSlots core
  entryParams : ∀ {f : ssa.SsaFunction} {entry : ssa.SsaBlock} {k : Nat} {id : ssa.ValId},
    f ∈ core.functions.val → f.blocks.val[0]? = some entry →
    entry.params.val[k]? = some id →
    f.val_types.val[id.val]? = f.param_types.val[k]?
  callDirect : ∀ {f g : ssa.SsaFunction} {block : ssa.SsaBlock}
    {dsts args : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId} {fail : Option ssa.BlockId},
    f ∈ core.functions.val → block ∈ f.blocks.val →
    .CallDirect dsts callee args fail ∈ block.instrs.val →
    core.functions.val[callee.val]? = some g →
    (∀ {k : Nat} {arg : ssa.ValId}, args.val[k]? = some arg →
      f.val_types.val[arg.val]? = g.param_types.val[k]?) ∧
    (∀ {k : Nat} {dst : ssa.ValId}, dsts.val[k]? = some dst →
      f.val_types.val[dst.val]? = g.ret_types.val[k]?)
  tailCallDirect : ∀ {f g : ssa.SsaFunction} {block : ssa.SsaBlock}
    {callee : ssa.FuncId} {args : alloc.vec.Vec ssa.ValId},
    f ∈ core.functions.val → block ∈ f.blocks.val →
    block.term = .TailCallDirect callee args →
    core.functions.val[callee.val]? = some g →
    (∀ {k : Nat} {arg : ssa.ValId}, args.val[k]? = some arg →
      f.val_types.val[arg.val]? = g.param_types.val[k]?) ∧
    (∀ k : Nat, f.ret_types.val[k]? = g.ret_types.val[k]?)
  ret : ∀ {f : ssa.SsaFunction} {block : ssa.SsaBlock}
    {vs : alloc.vec.Vec ssa.ValId} {k : Nat} {v : ssa.ValId},
    f ∈ core.functions.val → block ∈ f.blocks.val →
    block.term = .Return vs → vs.val[k]? = some v →
    f.val_types.val[v.val]? = f.ret_types.val[k]?

theorem materialization_destination_is_integer {f : ssa.SsaFunction} {fi : Usize}
    {facts : opt.facts.Facts} {old new : ssa.SsaInstr} {dst : ssa.ValId}
    (made : opt.fold.materialize_constant f fi facts old = ok (some new))
    (defined : foldDestination old = some dst) : IntegerSlot f dst := by
  unfold opt.fold.materialize_constant at made
  rw [bind_eq_ok] at made
  obtain ⟨⟨destination, enabled⟩, tests, made⟩ := made
  cases enabled
  · cases Result.ok_injective made
  cases destination with
  | none => cases Result.ok_injective made
  | some destination =>
    have expected : foldDestination old = some destination := by
      cases old <;> simp [foldDestination, bind_eq_ok] at tests ⊢
      all_goals try solve | aesop
      all_goals
        rename_i _ _ _ overflow
        cases overflow <;> simp [bind_eq_ok] at tests
        aesop
    cases Option.some.inj (defined.symm.trans expected)
    change Std.bind (opt.facts.Facts.val facts fi dst) _ = _ at made
    rw [bind_eq_ok] at made
    obtain ⟨fact, observed, made⟩ := made
    rw [bind_eq_ok] at made
    obtain ⟨ty, typeRead, made⟩ := made
    have slot : f.val_types.val[dst.val]? = some ty := by
      simp only [opt.fold.ty, lift, bind_ok] at typeRead
      simpa only [cast_usize] using vector_index.mp typeRead
    rw [bind_eq_ok] at made
    obtain ⟨value, singleton, made⟩ := made
    cases value with
    | none =>
      cases fact <;> simp at made
      case Atom id =>
        cases ty <;> simp at made
        exact .inl slot
    | some value =>
      cases fact <;> try (cases Result.ok_injective singleton)
      case SmallInt lo hi =>
        cases ty <;> simp at made
        · exact .inl slot
        · exact .inr slot

theorem folded_destination_is_integer {f : ssa.SsaFunction} {fi : Usize}
    {facts : opt.facts.Facts} {old new : ssa.SsaInstr} {dst : ssa.ValId} {fact : witness.ValFact}
    (made : opt.fold.fold_instr f fi facts old = ok (some new))
    (defined : foldDestination old = some dst) (constant : ConstantFromFact dst fact new) :
    IntegerSlot f dst := by
  unfold opt.fold.fold_instr at made
  rw [bind_eq_ok] at made
  obtain ⟨candidate, tested, made⟩ := made
  cases candidate with
  | none => exact materialization_destination_is_integer made defined
  | some safe =>
    have cleared := without_overflow_sound tested
    change Std.bind (opt.fold.materialize_constant f fi facts safe) _ = _ at made
    rw [bind_eq_ok] at made
    obtain ⟨result, emitted, made⟩ := made
    cases result with
    | none =>
      cases Option.some.inj (Result.ok_injective made)
      cases cleared <;> cases constant
    | some literal =>
      cases Option.some.inj (Result.ok_injective made)
      have same : foldDestination safe = foldDestination old := by cases cleared <;> rfl
      exact materialization_destination_is_integer emitted (same.trans defined)

private def rawIntegerSlot (f : ssa.SsaFunction) (id : ssa.ValId) : Bool :=
  match f.val_types.val[id.val]? with
  | some .I64 => true
  | _ => false

private theorem raw_slot_type {f : ssa.SsaFunction} {id : ssa.ValId}
    (tested : rawIntegerSlot f id = true) : f.val_types.val[id.val]? = some .I64 := by
  cases found : f.val_types.val[id.val]? with
  | none => simp [rawIntegerSlot, found] at tested
  | some ty =>
    cases ty <;> simp [rawIntegerSlot, found] at tested ⊢

/-- Successful lowering of an integer comparison fixes both operands
to raw I64. A materialized comparison must return a boxed atom. -/
theorem lowered_materialized_comparison_types {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {body : PrimBlock}
    {dst lhs rhs : ssa.ValId} (same : Bool)
    (compiled : CoreToFullSsa.instr f base entry
      (if same then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) link = some (.prim body))
    (materialized : IntegerSlot f dst) :
    f.val_types.val[dst.val]? = some .Term ∧ f.val_types.val[lhs.val]? = some .I64 ∧
      f.val_types.val[rhs.val]? = some .I64 ∧ body.args = [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs] := by
  have branch : (if rawIntegerSlot f lhs && rawIntegerSlot f rhs then
      (CoreToFullSsa.intComparison same f.val_types.val[dst.val]?).map
        (fun op => Block.prim ⟨op, [CoreToFullSsa.operand entry lhs, CoreToFullSsa.operand entry rhs],
          [CoreToFullSsa.slot entry dst], none⟩)
      else none) = some (.prim body) := by
    cases same <;> exact compiled
  split at branch
  swap
  · cases branch
  rename_i checked
  have raw : rawIntegerSlot f lhs = true ∧ rawIntegerSlot f rhs = true := by simpa using checked
  rcases materialized with boxed | integer
  · rw [boxed] at branch
    obtain ⟨op, _, lowered⟩ := Option.map_eq_some_iff.mp branch
    cases Block.prim.inj lowered
    exact ⟨boxed, raw_slot_type raw.1, raw_slot_type raw.2, rfl⟩
  · rw [integer] at branch
    cases branch

end BeamcProofs.Opt.FullPassSound.Fold
