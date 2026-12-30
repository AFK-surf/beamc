import BeamcProofs.Opt.FullPassSound.TypedRegs
import BeamcProofs.Opt.FullPassSound.Fold.BranchComparisonValues
/-!
# Register typing: numeric rows (F1)

Integer comparisons, arithmetic, boxing and unboxing keep `RegsTyped`. The lowering picks the
primitive by the destination's type (`CoreToFullSsa.intComparison`, `arith`, `divide`), and each
primitive's result has that type's representation.
-/

namespace BeamcProofs.SsaSym

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations ReferenceFunctionCode ReferenceTransfer
  instructionCount ReachableReferenceRun)
open BeamcProofs.Opt.FullPassSound.Fold (comparisonOp)
open CoreToFullSsa (operand slot)
open Licm (SourcePoint)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World}

/-- An integer comparison lowers to the boxed form exactly for a `Term` destination. -/
theorem cmp_lowering {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {actual : Block}
    {dst lhs rhs : ssa.ValId} {equality : Bool}
    (compiled : CoreToFullSsa.instr f base entry
      (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) link = some actual) :
    ∃ boxed, actual = .prim ⟨comparisonOp equality boxed, [operand entry lhs, operand entry rhs],
      [slot entry dst], none⟩ ∧ TyIs f dst (if boxed then .Term else .Bool) := by
  obtain ⟨op, hop, rfl⟩ := CoreToFullSsa.instr_cmp_shape compiled
  cases ty : f.val_types.val[dst.val]? with
  | none => simp [ty, CoreToFullSsa.intComparison] at hop
  | some result =>
    have tyIs : TyIs f dst result := ty
    rw [ty] at hop
    cases result <;> cases equality <;>
      simp only [CoreToFullSsa.intComparison, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, reduceCtorEq] at hop <;> subst hop
    all_goals first
      | exact ⟨true, rfl, tyIs⟩
      | exact ⟨false, rfl, tyIs⟩

/-- A successful integer comparison's result has the representation of its destination. -/
theorem cmp_result {equality boxed : Bool} {runtime : Runtime World} {caller : Nat}
    {process next : Process World} {trace : Trace} {args results : List FullVal}
    (evaluated : Prim.eval runtime caller process (comparisonOp equality boxed) args =
      .values results next trace) :
    ∃ v, results = [v] ∧ ReprOf (if boxed then .Term else .Bool) v := by
  cases boxed <;> cases equality <;>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> (try (cases evaluated))
  all_goals (cases a <;> try solve | cases evaluated)
  all_goals (cases b <;> try solve | cases evaluated)
  all_goals exact ⟨_, ((PrimOutcome.values.inj evaluated).1).symm, by simp [ReprOf]⟩

/-- **F1: integer comparisons** keep the typing. -/
theorem RegsTyped.commit_cmp {site : SourcePoint f} {equality : Bool} {dst lhs rhs : ssa.ValId}
    {body : PrimBlock} {before after : State World}
    (found : site.block.instrs.val[site.column]? =
      some (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val
      (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)).map
        (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs)).map
        (slot code.entry.params.val)))
    (known : RegsTyped f code.entry.params.val before.frame.regs) :
    RegsTyped f code.entry.params.val after.frame.regs := by
  obtain ⟨boxed, shape, ty⟩ := cmp_lowering lowered
  cases Block.prim.inj shape
  have dests : verifierDestinations (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) =
      [dst] := by cases equality <;> rfl
  refine RegsTyped.commit_primitive found lowered current adjacent inModule edge transfer known ?_
  intro args results process trace _ evaluated index id value hd hv
  obtain ⟨v, rfl, rep⟩ := cmp_result evaluated
  rw [dests] at hd
  cases index with
  | zero =>
    cases Option.some.inj hd
    cases Option.some.inj hv
    exact ⟨_, ty, rep⟩
  | succ i => simp at hd

private theorem boxed_result {o : I64Op} {runtime : Runtime World} {caller : Nat}
    {process next : Process World} {trace : Trace} {args results : List FullVal}
    (evaluated : Prim.eval runtime caller process o.boxedPrim args = .values results next trace) :
    ∃ v, results = [v] ∧ ReprOf .Term v := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · cases o <;> cases evaluated
  · cases o <;> cases evaluated
  · rw [Prim.eval_boxedPrim] at evaluated
    cases mixed : mixedArithmetic o.floatOp o.eval a b with
    | none =>
      rw [mixed] at evaluated
      cases evaluated
    | some v =>
      rw [mixed] at evaluated
      obtain ⟨_, same, rfl, -, -⟩ := arithOutcome_values evaluated
      cases same
      refine ⟨v, rfl, ?_⟩
      unfold mixedArithmetic at mixed
      split at mixed
      · cases mixed
        trivial
      · obtain ⟨⟨bits, rfl⟩, -, -⟩ := mixedFloat_some mixed
        trivial
  · cases o <;> cases evaluated

private theorem fixnum_result {o : I64Op} {runtime : Runtime World} {caller : Nat}
    {process next : Process World} {trace : Trace} {args results : List FullVal}
    (evaluated : Prim.eval runtime caller process (.fixnumChecked o) args =
      .values results next trace) :
    ∃ v, results = [v] ∧ ReprOf .Term v := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · cases evaluated
  · cases evaluated
  · rw [Prim.eval_fixnumChecked] at evaluated
    cases fast : fixnumArith o a b with
    | none =>
      rw [fast] at evaluated
      cases evaluated
    | some v =>
      rw [fast] at evaluated
      cases evaluated
      obtain ⟨x, y, -, -, rfl, -⟩ := fixnumArith_some fast
      exact ⟨_, rfl, trivial⟩
  · cases evaluated

/-- Results of the arithmetic primitives the lowering emits: `Term` arithmetic gives a term
(an integer, or a float from mixed arithmetic), `I64` arithmetic a raw integer. -/
theorem arith_result {op : Prim} {runtime : Runtime World} {caller : Nat}
    {process next : Process World} {trace : Trace} {args results : List FullVal}
    (evaluated : Prim.eval runtime caller process op args = .values results next trace) :
    (op = .add ∨ op = .sub ∨ op = .mul ∨ (∃ o, op = .fixnumChecked o) →
      ∃ v, results = [v] ∧ ReprOf .Term v) ∧
    (∀ o, op = .wrapI64 o ∨ op = .checkedI64 o → ∃ n, results = [.i64 n]) := by
  constructor
  · rintro (rfl | rfl | rfl | ⟨o, rfl⟩)
    · exact boxed_result (o := .add) evaluated
    · exact boxed_result (o := .sub) evaluated
    · exact boxed_result (o := .mul) evaluated
    · exact fixnum_result evaluated
  · rintro o (rfl | rfl) <;>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> (try (cases evaluated)) <;>
      (cases a <;> try solve | cases evaluated) <;>
      (cases b <;> try solve | cases evaluated)
    · exact ⟨_, ((PrimOutcome.values.inj evaluated).1).symm⟩
    · simp only [Prim.eval] at evaluated
      simp at evaluated
      split at evaluated
      · exact ⟨_, ((PrimOutcome.values.inj evaluated).1).symm⟩
      · cases evaluated

/-- `Add` / `Sub` / `Mul` lower to the boxed primitive for a non-`I64` destination and to a
raw one for an `I64` destination. -/
theorem arith_lowering {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {pb : PrimBlock}
    {dst lhs rhs : ssa.ValId} {fail : Option ssa.BlockId} {opcode : ssa.SsaInstr}
    (shape : opcode = .Add dst lhs rhs fail ∨ opcode = .Sub dst lhs rhs fail ∨
      opcode = .Mul dst lhs rhs fail)
    (compiled : CoreToFullSsa.instr f base entry opcode link = some (.prim pb)) :
    pb.replacements = [slot entry dst] ∧
      ((TyIs f dst .I64 ∧ ∃ o, pb.op = .wrapI64 o ∨ pb.op = .checkedI64 o) ∨
        (¬ TyIs f dst .I64 ∧
          (pb.op = .add ∨ pb.op = .sub ∨ pb.op = .mul ∨ ∃ o, pb.op = .fixnumChecked o))) := by
  have reps : pb.replacements = [slot entry dst] := by
    rw [(CoreToFullSsa.instr_prim_info compiled).1]
    rcases shape with rfl | rfl | rfl <;> rfl
  refine ⟨reps, ?_⟩
  rcases shape with rfl | rfl | rfl <;> simp only [CoreToFullSsa.instr] at compiled <;>
    by_cases i64 : TyIs f dst .I64
  all_goals first
    | (have op := CoreToFullSsa.arith_i64_op i64 compiled
       cases fail <;> simp only [Option.isNone_none, Option.isNone_some, ↓reduceIte,
         Bool.false_eq_true] at op <;>
         first | exact .inl ⟨i64, _, .inl op⟩ | exact .inl ⟨i64, _, .inr op⟩)
    | exact .inr ⟨i64, CoreToFullSsa.arith_boxed_op i64 compiled⟩

/-- **F1: `Add` / `Sub` / `Mul`** keep the typing. -/
theorem RegsTyped.commit_arith {sigs : Sigs} {site : SourcePoint f} {opcode : ssa.SsaInstr}
    {dst lhs rhs : ssa.ValId} {fail : Option ssa.BlockId} {body : PrimBlock}
    {before after : State World}
    (row : RowTyped sigs f opcode)
    (shape : opcode = .Add dst lhs rhs fail ∨ opcode = .Sub dst lhs rhs fail ∨
      opcode = .Mul dst lhs rhs fail)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : RegsTyped f code.entry.params.val before.frame.regs) :
    RegsTyped f code.entry.params.val after.frame.regs := by
  obtain ⟨t, intLike, tyDst⟩ : ∃ t, IntLike t ∧ TyIs f dst t := by
    rcases shape with rfl | rfl | rfl <;> exact (let ⟨t, l, d, _⟩ := row; ⟨t, l, d⟩)
  have dests : verifierDestinations opcode = [dst] := by
    rcases shape with rfl | rfl | rfl <;> rfl
  obtain ⟨_, kind⟩ := arith_lowering shape lowered
  refine RegsTyped.commit_primitive found lowered current adjacent inModule edge transfer known ?_
  intro args results process trace _ evaluated index id value hd hv
  rw [dests] at hd
  cases index with
  | succ i => simp at hd
  | zero =>
    cases Option.some.inj hd
    obtain ⟨boxedR, rawR⟩ := arith_result evaluated
    rcases kind with ⟨i64, o, op⟩ | ⟨notI64, op⟩
    · obtain ⟨n, rfl⟩ := rawR o op
      cases Option.some.inj hv
      exact ⟨_, i64, trivial⟩
    · obtain ⟨v, rfl, repr⟩ := boxedR op
      cases Option.some.inj hv
      rcases intLike with rfl | rfl
      · exact ⟨_, tyDst, repr⟩
      · exact absurd tyDst notI64

/-- **F1: `BoxI64` / `UnboxI64`** keep the typing. -/
theorem RegsTyped.commit_box {sigs : Sigs} {site : SourcePoint f} {opcode : ssa.SsaInstr}
    {dst src : ssa.ValId} {body : PrimBlock} {before after : State World}
    (row : RowTyped sigs f opcode)
    (shape : opcode = .BoxI64 dst src ∨ ∃ fb, opcode = .UnboxI64 dst src fb)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : RegsTyped f code.entry.params.val before.frame.regs) :
    RegsTyped f code.entry.params.val after.frame.regs := by
  have dests : verifierDestinations opcode = [dst] := by
    rcases shape with rfl | ⟨_, rfl⟩ <;> rfl
  refine RegsTyped.commit_primitive found lowered current adjacent inModule edge transfer known ?_
  intro args results process trace reads evaluated index id value hd hv
  rw [dests] at hd
  cases index with
  | succ i => simp at hd
  | zero =>
    cases Option.some.inj hd
    rcases shape with rfl | ⟨fb, rfl⟩
    · cases Option.some.inj lowered
      have argsLen := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
      rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at argsLen
      cases a <;> try solve | cases evaluated
      cases (PrimOutcome.values.inj evaluated).1
      cases Option.some.inj hv
      exact ⟨_, row.1, trivial⟩
    · obtain ⟨exit, _, built⟩ := Option.bind_eq_some_iff.mp lowered
      cases Block.prim.inj (Option.some.inj built)
      have argsLen := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
      rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at argsLen
      cases a <;> try solve | cases evaluated
      simp only [Prim.eval] at evaluated
      simp at evaluated
      split at evaluated
      · cases (PrimOutcome.values.inj evaluated).1
        cases Option.some.inj hv
        exact ⟨_, row.1, trivial⟩
      · cases evaluated

/-- A `Prim` row lowered to a primitive row: its reference primitive, operands and
destinations. -/
theorem prim_lowering {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {body : PrimBlock}
    {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId}
    (compiled : CoreToFullSsa.instr f base entry (.Prim dsts op args fail) link = some (.prim body)) :
    ∃ p, CoreToFullSsa.prim op = some p ∧ body.op = CoreToFullSsa.resultRep f dsts.val p := by
  simp only [CoreToFullSsa.instr] at compiled
  split at compiled
  · split at compiled <;> cases compiled
  · obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨exit, _, built⟩ := Option.bind_eq_some_iff.mp rest
    cases Block.prim.inj (Option.some.inj built)
    exact ⟨p, hp, rfl⟩

private theorem typed_of_terms {dsts : List ssa.ValId} {results : List FullVal}
    (all : AllTy f dsts .Term) (notRaw : ∀ v ∈ results, v.NotRaw)
    {index : Nat} {id : ssa.ValId} {value : FullVal}
    (atDst : dsts[index]? = some id) (atResult : results[index]? = some value) : TypedVal f id value := by
  refine ⟨.Term, all id (List.mem_of_getElem? atDst), ?_⟩
  obtain ⟨notI, notF⟩ := notRaw value (List.mem_of_getElem? atResult)
  cases value <;> first | trivial | exact notI _ rfl | exact notF _ rfl

private theorem typed_of_single {dsts : List ssa.ValId} {results : List FullVal} {d : ssa.ValId}
    {t : ssa.ValType} {v : FullVal} (single : dsts = [d]) (ty : TyIs f d t) (one : results = [v])
    (rep : ReprOf t v) {index : Nat} {id : ssa.ValId} {value : FullVal}
    (atDst : dsts[index]? = some id) (atResult : results[index]? = some value) : TypedVal f id value := by
  subst single one
  cases index with
  | zero =>
    cases Option.some.inj atDst
    cases Option.some.inj atResult
    exact ⟨t, ty, rep⟩
  | succ i => simp at atDst

/-- A Boolean result in the representation its destination selects (`boxedFor`) has the
representation of a `Bool` or `Term` destination. -/
private theorem truth_typed {dsts : List ssa.ValId} {results : List FullVal} {d : ssa.ValId}
    {t : ssa.ValType} {b : Bool} (single : dsts = [d]) (ty : TyIs f d t) (kind : t = .Bool ∨ t = .Term)
    (one : results = [FullVal.ofBool (CoreToFullSsa.boxedFor f dsts) b]) {index : Nat}
    {id : ssa.ValId} {value : FullVal}
    (atDst : dsts[index]? = some id) (atResult : results[index]? = some value) : TypedVal f id value := by
  refine typed_of_single single ty one ?_ atDst atResult
  rcases kind with rfl | rfl
  · have raw : CoreToFullSsa.boxedFor f dsts = false := by
      subst single
      simp only [CoreToFullSsa.boxedFor]
      rw [show f.val_types.val[d.val]? = some .Bool from ty]
    rw [raw]
    exact True.intro
  · unfold FullVal.ofBool
    split <;> exact True.intro

-- One closer list over every `PrimOp`; not every step applies to every operation.
set_option linter.unusedTactic false in
/-- **The lowered `Prim` rows' results are typed**, from the `wf` row rule (complete since M1b),
except the rows that read a value out of a term (`PrimPending`). -/
theorem prim_eval_typed {op : ssa.PrimOp} {dsts args : List ssa.ValId} {p : Prim}
    {runtime : Runtime World} {caller : Nat} {process process' : Process World}
    {vals results : List FullVal} {trace : Trace}
    (typed : PrimTyped f op dsts args) (lowers : CoreToFullSsa.prim op = some p)
    (settled : ¬ PrimPending op)
    (run : Prim.eval runtime caller process (CoreToFullSsa.resultRep f dsts p) vals =
      .values results process' trace)
    {index : Nat} {id : ssa.ValId} {value : FullVal}
    (atDst : dsts[index]? = some id) (atResult : results[index]? = some value) : TypedVal f id value := by
  obtain ⟨-, rule⟩ := typed
  cases op
  all_goals try (rename_i t; cases t)
  all_goals (try simp only [CoreToFullSsa.prim, reduceCtorEq] at lowers)
  all_goals first
    | (cases lowers; done)
    | skip
  all_goals (try cases Option.some.inj lowers)
  all_goals (try simp only [CoreToFullSsa.resultRep] at run)
  all_goals (try simp only [primResultTypes, primRule, ResultRule.Typed] at rule)
  all_goals first
    | exact (settled (.inl rfl)).elim
    | exact (settled (.inr (.inl ⟨_, rfl⟩))).elim
    | exact (settled (.inr (.inr rfl))).elim
    | exact typed_of_terms rule.2 (Prim.eval_termResults rfl run) atDst atResult
    | exact absurd atDst (by simp [List.eq_nil_of_length_eq_zero rule.1])
    | exact (Prim.eval_floatResult (by simp) run).elim fun _ one =>
        rule.elim fun _ h => typed_of_single h.1 h.2 one trivial atDst atResult
    | exact (Prim.eval_truthResult (.inl rfl) run).elim fun _ one =>
        rule.elim (fun empty => absurd atDst (by simp [empty]))
          (fun ⟨_, single, ty⟩ => ty.elim
            (fun t => truth_typed single t (.inl rfl) one atDst atResult)
            (fun t => truth_typed single t (.inr rfl) one atDst atResult))
    | exact (Prim.eval_truthResult (.inr ⟨_, _, rfl⟩) run).elim fun _ one =>
        rule.elim (fun empty => absurd atDst (by simp [empty]))
          (fun ⟨_, single, ty⟩ => ty.elim
            (fun t => truth_typed single t (.inl rfl) one atDst atResult)
            (fun t => truth_typed single t (.inr rfl) one atDst atResult))

/-- `PrimPendingSound` holds for every function without a pending row (`MapGetElements`,
`GetRecordElements`, `BuildStacktrace`): a syntactic check of the function. -/
theorem primPendingSound_of_none
    (none : ∀ blk ∈ f.blocks.val, ∀ dsts op args fail,
      ssa.SsaInstr.Prim dsts op args fail ∈ blk.instrs.val → ¬ PrimPending op) :
    PrimPendingSound f := by
  intro blk member dsts op args fail row pending
  exact (none blk member dsts op args fail row pending).elim

/-- **F1: `Prim` rows** keep the typing: `prim_eval_typed`, and `PrimPendingSound` for the rows
that read a value out of a term. -/
theorem RegsTyped.commit_prim_row {sigs : Sigs} {site : SourcePoint f}
    {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId}
    {body : PrimBlock} {before after : State World}
    (row : RowTyped sigs f (.Prim dsts op args fail))
    (pending : PrimPendingSound f)
    (found : site.block.instrs.val[site.column]? = some (.Prim dsts op args fail))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val (.Prim dsts op args fail) code.link =
      some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations (.Prim dsts op args fail)).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations (.Prim dsts op args fail)).map (slot code.entry.params.val)))
    (known : RegsTyped f code.entry.params.val before.frame.regs) :
    RegsTyped f code.entry.params.val after.frame.regs := by
  obtain ⟨p, hp, hop⟩ := prim_lowering lowered
  refine RegsTyped.commit_primitive found lowered current adjacent inModule edge transfer known ?_
  intro vals results process trace _ evaluated index id value hd hv
  change dsts.val[index]? = some id at hd
  rw [hop] at evaluated
  by_cases pend : PrimPending op
  · have same : CoreToFullSsa.resultRep f dsts.val p = p := by
      rcases pend with rfl | ⟨_, rfl⟩ | rfl <;> simp only [CoreToFullSsa.prim] at hp <;>
        cases Option.some.inj hp <;> rfl
    rw [same] at evaluated
    exact forall₂_getElem? (pending site.block (List.mem_of_getElem? site.atRow) dsts op args fail
      (List.mem_of_getElem? found) pend p runtime _ _ _ _ _ _ hp evaluated) hd hv
  · exact prim_eval_typed row hp pend evaluated hd hv


/-- A successful division's result: boxed for the boxed primitive, raw for the raw one. -/
theorem divide_result {rem raw : Bool} {runtime : Runtime World} {caller : Nat}
    {process next : Process World} {trace : Trace} {args results : List FullVal}
    (evaluated : Prim.eval runtime caller process
      (if rem then Prim.intRem raw else Prim.intDiv raw) args = .values results next trace) :
    ∃ v, results = [v] ∧ ReprOf (if raw then .I64 else .Term) v := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · cases rem <;> cases evaluated
  · cases rem <;> cases a <;> cases evaluated
  · cases rem <;> cases raw <;> cases a <;> (try solve | cases evaluated) <;>
      cases b <;> (try solve | cases evaluated)
    all_goals
      change ite _ _ _ = _ at evaluated
      simp only [Bool.false_eq_true, ↓reduceIte] at evaluated
      split at evaluated
      · cases evaluated
      · exact ⟨_, ((PrimOutcome.values.inj evaluated).1).symm, trivial⟩
  · cases rem <;> cases a <;> cases b <;> cases evaluated

/-- **F1: `IntDiv` / `IntRem`** keep the typing. -/
theorem RegsTyped.commit_divide {site : SourcePoint f} {rem : Bool} {dst lhs rhs : ssa.ValId}
    {fb : ssa.BlockId} {body : PrimBlock} {before after : State World}
    (found : site.block.instrs.val[site.column]? =
      some (if rem then .IntRem dst lhs rhs fb else .IntDiv dst lhs rhs fb))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val
      (if rem then .IntRem dst lhs rhs fb else .IntDiv dst lhs rhs fb) code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations (if rem then .IntRem dst lhs rhs fb else .IntDiv dst lhs rhs fb)).map
        (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations (if rem then .IntRem dst lhs rhs fb else .IntDiv dst lhs rhs fb)).map
        (slot code.entry.params.val)))
    (known : RegsTyped f code.entry.params.val before.frame.regs) :
    RegsTyped f code.entry.params.val after.frame.regs := by
  obtain ⟨raw, exit, shape, ty⟩ := CoreToFullSsa.instr_divide_shape lowered
  cases Block.prim.inj shape
  have dests : verifierDestinations (if rem then .IntRem dst lhs rhs fb else .IntDiv dst lhs rhs fb) =
      [dst] := by cases rem <;> rfl
  refine RegsTyped.commit_primitive found lowered current adjacent inModule edge transfer known ?_
  intro args results process trace _ evaluated index id value hd hv
  obtain ⟨v, rfl, rep⟩ := divide_result evaluated
  rw [dests] at hd
  cases index with
  | zero =>
    cases Option.some.inj hd
    cases Option.some.inj hv
    exact ⟨_, ty, rep⟩
  | succ i => simp at hd

/-- **F1: `ConstFloatBits`** keeps the typing: a boxed float for a `Term` destination, a raw
one for an `F64` destination. -/
theorem RegsTyped.commit_floatBits {site : SourcePoint f} {dst : ssa.ValId} {bits : Std.U64}
    {body : PrimBlock} {before after : State World}
    (found : site.block.instrs.val[site.column]? = some (.ConstFloatBits dst bits))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val (.ConstFloatBits dst bits)
      code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations (.ConstFloatBits dst bits)).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations (.ConstFloatBits dst bits)).map (slot code.entry.params.val)))
    (known : RegsTyped f code.entry.params.val before.frame.regs) :
    RegsTyped f code.entry.params.val after.frame.regs := by
  obtain ⟨v, shape, typed⟩ : ∃ v, Block.prim body =
      .prim ⟨.move, [.constant v], [slot code.entry.params.val dst], none⟩ ∧ TypedVal f dst v := by
    rcases CoreToFullSsa.instr_floatBits_shape lowered with ⟨ty, shape⟩ | ⟨ty, shape⟩
    · exact ⟨_, shape, .Term, ty, trivial⟩
    · exact ⟨_, shape, .F64, ty, trivial⟩
  cases Block.prim.inj shape
  refine RegsTyped.commit_primitive found lowered current adjacent inModule edge transfer known ?_
  intro args results process trace reads evaluated index id value hd hv
  have argsEq : args = [v] := by simpa [Operand.read] using reads.symm
  subst argsEq
  have resultsEq : results = [v] := (PrimOutcome.values.inj evaluated).1.symm
  subst resultsEq
  cases index with
  | zero =>
    cases Option.some.inj hd
    cases Option.some.inj hv
    exact typed
  | succ i => simp [verifierDestinations] at hd

/-- A literal value has the `Term` representation. -/
theorem reprOf_term_of_notRaw {v : FullVal} (h : CoreToFullSsa.NotRaw v) : ReprOf .Term v := by
  cases v <;> first | trivial | exact absurd rfl (h.1 _) | exact absurd rfl (h.2 _)

/-- **F1: `ConstLiteral`** keeps the typing, for a link whose literals are `NotRaw` (the
production link is, `CoreToFullSsa.programLink_literal_notRaw`). -/
theorem RegsTyped.commit_literal {site : SourcePoint f} {dst : ssa.ValId} {lit : Std.U32}
    {body : PrimBlock} {before after : State World}
    (literals : ∀ i v, code.link.literal i = some v → CoreToFullSsa.NotRaw v)
    (found : site.block.instrs.val[site.column]? = some (.ConstLiteral dst lit))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val (.ConstLiteral dst lit)
      code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations (.ConstLiteral dst lit)).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations (.ConstLiteral dst lit)).map (slot code.entry.params.val)))
    (known : RegsTyped f code.entry.params.val before.frame.regs) :
    RegsTyped f code.entry.params.val after.frame.regs := by
  obtain ⟨ty, v, linked, shape⟩ := CoreToFullSsa.instr_literal_shape lowered
  have typed : TypedVal f dst v := ⟨.Term, ty, reprOf_term_of_notRaw (literals _ _ linked)⟩
  cases Block.prim.inj shape
  refine RegsTyped.commit_primitive found lowered current adjacent inModule edge transfer known ?_
  intro args results process trace reads evaluated index id value hd hv
  have argsEq : args = [v] := by simpa [Operand.read] using reads.symm
  subst argsEq
  have resultsEq : results = [v] := (PrimOutcome.values.inj evaluated).1.symm
  subst resultsEq
  cases index with
  | zero =>
    cases Option.some.inj hd
    cases Option.some.inj hv
    exact typed
  | succ i => simp [verifierDestinations] at hd

/-! ## The F1 numeric fragment -/

/-- Rows whose register typing is proved so far: F0 rows, integer comparisons, `Add` / `Sub` /
`Mul`, `IntDiv` / `IntRem`, boxing and unboxing, `ConstFloatBits`, and `Prim` rows other than
inline BIFs. Tuple/cons, literal constants and calls follow. -/
def F1aRow (ins : ssa.SsaInstr) : Prop :=
  F0Row ins ∨ (∃ d l r, ins = .CmpEq d l r) ∨ (∃ d l r, ins = .CmpLt d l r) ∨
    (∃ d l r fl, ins = .Add d l r fl ∨ ins = .Sub d l r fl ∨ ins = .Mul d l r fl) ∨
    (∃ d s, ins = .BoxI64 d s) ∨ (∃ d s fb, ins = .UnboxI64 d s fb) ∨
    (∃ ds op xs fl, ins = .Prim ds op xs fl ∧ ∀ b m n, op ≠ .Bif b m n) ∨
    (∃ d l r fb, ins = .IntDiv d l r fb ∨ ins = .IntRem d l r fb) ∨
    (∃ d bits, ins = .ConstFloatBits d bits)

/-- **F1 (numeric part): register typing at every reachable state.** -/
theorem typed_reachable_f1a {sigs : Sigs}
    (verified : ssa.verify.verify_code f = ok 0#u8) (wf : WfTyped sigs f)
    (pending : PrimPendingSound f)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (rowsF1 : ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val, F1aRow ins)
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (count : args.length = code.entry.params.val.length)
    (argsTyped : List.Forall₂ ReprOf f.param_types.val args)
    (history : ReachableReferenceRun code.cfg runtime program process args callers state) :
    RegsTyped f code.entry.params.val state.frame.regs := by
  refine Nonempty.elim (typed_history (sigs := sigs) verified wf fits edgesFit
    (regsTyped_initial wf count argsTyped) ?_ history) (fun active => active.known)
  intro before after writes active prior _ transfer edge opcode found adjacent
  have current : before.frame.point.pc = active.point.pc base := active.pc.symm
  have rowOk : F1aRow opcode :=
    rowsF1 _ (List.mem_of_getElem? active.point.atRow) _ (List.mem_of_getElem? found)
  have typedRow : RowTyped sigs f opcode :=
    (wf.2 _ _ active.point.atRow).1 _ (List.mem_of_getElem? found)
  have cont := Fold.reference_sequential_writes code found current adjacent edge
  subst cont
  have inModule := prior.run.functionRun.inModule
  obtain ⟨actual, _, lowered⟩ := code.instruction_at active.point.atRow found
  rcases rowOk with f0 | ⟨d, l, r, rfl⟩ | ⟨d, l, r, rfl⟩ | ⟨d, l, r, fl, shape⟩ | ⟨d, s, rfl⟩ |
      ⟨d, s, fb, rfl⟩ | ⟨ds, op, xs, fl, rfl, notBif⟩ | ⟨d, l, r, fb, shape⟩ | ⟨d, bits, rfl⟩
  · -- F0 rows
    rcases f0 with ⟨dst, n, rfl⟩ | ⟨dst, a, rfl⟩ | ⟨dst, rfl⟩ | empty
    · obtain ⟨v, rfl, _⟩ := const_lowering typedRow (.inl ⟨n, rfl⟩) lowered
      exact RegsTyped.commit_const typedRow (.inl ⟨n, rfl⟩) found lowered current adjacent inModule
        edge transfer active.known
    · obtain ⟨v, rfl, _⟩ := const_lowering typedRow (.inr (.inl ⟨a, rfl⟩)) lowered
      exact RegsTyped.commit_const typedRow (.inr (.inl ⟨a, rfl⟩)) found lowered current adjacent
        inModule edge transfer active.known
    · obtain ⟨v, rfl, _⟩ := const_lowering typedRow (.inr (.inr rfl)) lowered
      exact RegsTyped.commit_const typedRow (.inr (.inr rfl)) found lowered current adjacent
        inModule edge transfer active.known
    · exact RegsTyped.commit_silent found empty current adjacent edge transfer active.known
  · obtain ⟨_, rfl, _⟩ := cmp_lowering (equality := true) lowered
    exact RegsTyped.commit_cmp (equality := true) found lowered current adjacent inModule edge
      transfer active.known
  · obtain ⟨_, rfl, _⟩ := cmp_lowering (equality := false) lowered
    exact RegsTyped.commit_cmp (equality := false) found lowered current adjacent inModule edge
      transfer active.known
  · have isPrim : ∃ body, actual = .prim body := by
      rcases shape with rfl | rfl | rfl <;> simp only [CoreToFullSsa.instr] at lowered <;>
        (obtain ⟨exit, _, built⟩ := Option.bind_eq_some_iff.mp lowered) <;>
        exact ⟨_, (Option.some.inj built).symm⟩
    obtain ⟨body, rfl⟩ := isPrim
    exact RegsTyped.commit_arith typedRow shape found lowered current adjacent inModule edge
      transfer active.known
  · cases Option.some.inj lowered
    exact RegsTyped.commit_box typedRow (.inl rfl) found lowered current adjacent inModule edge
      transfer active.known
  · obtain ⟨exit, _, built⟩ := Option.bind_eq_some_iff.mp lowered
    cases Option.some.inj built
    exact RegsTyped.commit_box typedRow (.inr ⟨fb, rfl⟩) found lowered current adjacent inModule
      edge transfer active.known
  · have isPrim : ∃ body, actual = .prim body := by
      simp only [CoreToFullSsa.instr] at lowered
      split at lowered
      · exfalso
        exact notBif _ _ _ rfl
      · obtain ⟨p, _, rest⟩ := Option.bind_eq_some_iff.mp lowered
        obtain ⟨exit, _, built⟩ := Option.bind_eq_some_iff.mp rest
        exact ⟨_, (Option.some.inj built).symm⟩
    obtain ⟨body, rfl⟩ := isPrim
    exact RegsTyped.commit_prim_row typedRow pending found lowered current adjacent inModule edge
      transfer active.known
  · rcases shape with rfl | rfl
    · obtain ⟨raw, exit, rfl, _⟩ := CoreToFullSsa.instr_divide_shape (rem := false) lowered
      exact RegsTyped.commit_divide (rem := false) found lowered current adjacent inModule edge
        transfer active.known
    · obtain ⟨raw, exit, rfl, _⟩ := CoreToFullSsa.instr_divide_shape (rem := true) lowered
      exact RegsTyped.commit_divide (rem := true) found lowered current adjacent inModule edge
        transfer active.known
  · rcases CoreToFullSsa.instr_floatBits_shape lowered with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact RegsTyped.commit_floatBits found lowered current adjacent inModule edge transfer
        active.known

end BeamcProofs.SsaSym
