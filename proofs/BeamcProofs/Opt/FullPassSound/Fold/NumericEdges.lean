import BeamcProofs.Opt.FullPassSound.Fold.NumericPrimitiveResults
import BeamcProofs.Opt.FullPassSound.Fold.CheckedDirectTransition

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)
open Licm (SourcePoint)
open BeamcProofs.Ssa (bind_eq_ok add1_ok)
open FactsCheckProofs (argFact armArgs EdgesOK get_eq getP)

/-- Every per-edge override preserves `NumericFactRepresentation` for the
values actually flowing from the predecessor. -/
def ValidNumericEdge (f : ssa.SsaFunction) (reads : ssa.ValId → FullVal → Prop)
    (edge : opt.facts.EdgeRefine) : Prop :=
  edge.n.val ≤ 3 ∧
    ∀ {index : Nat} {id : ssa.ValId} {fact : witness.ValFact} {value : FullVal},
      index < edge.n.val → edge.vals.val[index]? = some id →
      edge.facts.val[index]? = some fact → reads id value →
      NumericFactRepresentation f.val_types.val[id.val]? fact value

theorem edge_numeric_initial {f : ssa.SsaFunction} {reads : ssa.ValId → FullVal → Prop}
    {edge : opt.facts.EdgeRefine} (created : opt.facts.EdgeRefine.new = ok edge) :
    edge.feasible = true ∧ ValidNumericEdge f reads edge := by
  unfold opt.facts.EdgeRefine.new at created
  cases Result.ok_injective created
  exact ⟨rfl, by simp [ValidNumericEdge]⟩

theorem edge_numeric_add {f : ssa.SsaFunction} {reads : ssa.ValId → FullVal → Prop}
    {edge updated : opt.facts.EdgeRefine} {id : ssa.ValId} {fact : witness.ValFact}
    (valid : ValidNumericEdge f reads edge)
    (added : ∀ value, reads id value → NumericFactRepresentation f.val_types.val[id.val]? fact value)
    (run : opt.facts.EdgeRefine.add edge id fact = ok updated) :
    updated.feasible = edge.feasible ∧ ValidNumericEdge f reads updated := by
  unfold opt.facts.EdgeRefine.add at run
  split at run
  swap
  · cases Result.ok_injective run
    exact ⟨rfl, valid⟩
  rename_i active
  change edge.n.val < 3 at active
  rw [bind_eq_ok] at run
  obtain ⟨ids, wroteIds, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨facts, wroteFacts, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨index, advanced, run⟩ := run
  have idArray := Array.update_spec edge.vals edge.n id (by simpa using active)
  have factArray := Array.update_spec edge.facts edge.n fact (by simpa using active)
  rw [wroteIds, WP.spec_ok] at idArray
  rw [wroteFacts, WP.spec_ok] at factArray
  cases Result.ok_injective run
  refine ⟨rfl, ?_, ?_⟩
  · change index.val ≤ 3
    rw [add1_ok _ _ advanced]
    omega
  · intro k entry value result selected present recorded seen
    change k < index.val at selected
    rw [add1_ok _ _ advanced] at selected
    change ids.val[k]? = some entry at present
    change facts.val[k]? = some value at recorded
    rw [idArray, Array.set_val_eq] at present
    rw [factArray, Array.set_val_eq] at recorded
    by_cases current : k = edge.n.val
    · subst k
      rw [List.getElem?_set_self (by simpa using active)] at present recorded
      cases Option.some.inj present
      cases Option.some.inj recorded
      exact added _ seen
    · rw [List.getElem?_set_ne (Ne.symm current)] at present recorded
      exact valid.2 (by omega) present recorded seen

private theorem array_read_three {α : Type} {items : Array α 3#usize} {index : Usize} {value : α}
    (inside : index.val < 3) (read : Array.index_usize items index = ok value) :
    items.val[index.val]? = some value := by
  have bounded : index.val < items.val.length := by simpa using inside
  have spec := Array.index_usize_spec items index bounded
  rw [read, WP.spec_ok] at spec
  rw [List.getElem?_eq_getElem bounded, ← spec]

theorem edge_arg_numeric_rep {f : ssa.SsaFunction} {reads : ssa.ValId → FullVal → Prop}
    {edge : opt.facts.EdgeRefine} {values : Slice witness.ValFact} {arg : ssa.ValId}
    {learned : witness.ValFact} {value : FullVal}
    (overrides : ValidNumericEdge f reads edge) (actual : reads arg value)
    (initial : ∀ fact, opt.facts.get values arg = ok fact →
      NumericFactRepresentation f.val_types.val[arg.val]? fact value)
    (run : opt.facts.edge_arg_fact edge values arg = ok learned) :
    NumericFactRepresentation f.val_types.val[arg.val]? learned value := by
  unfold opt.facts.edge_arg_fact at run
  rw [bind_eq_ok] at run
  obtain ⟨first, read, run⟩ := run
  unfold opt.facts.edge_arg_fact_loop at run
  refine Extracted.loop_partial _
    (fun (state : Usize × witness.ValFact × Bool) =>
      NumericFactRepresentation f.val_types.val[arg.val]? state.2.1 value)
    (fun fact => NumericFactRepresentation f.val_types.val[arg.val]? fact value) ?_ _
    (initial first read) _ run
  rintro ⟨index, fact, stored⟩ valid
  constructor
  · intro result done
    change opt.facts.edge_arg_fact_loop.body edge arg index fact stored = ok (.done result) at done
    simp only [opt.facts.edge_arg_fact_loop.body] at done
    split at done
    · cases stored <;> simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact valid
  · rintro ⟨next, refined, found⟩ step
    change opt.facts.edge_arg_fact_loop.body edge arg index fact stored = ok (.cont (next, refined, found)) at step
    simp only [opt.facts.edge_arg_fact_loop.body] at step
    split at step
    swap
    · cases Result.ok_injective step
    rename_i active
    change index.val < edge.n.val at active
    have inside := active.trans_le overrides.1
    cases stored
    swap
    · simp only [ite_true, bind_ok] at step
      change Std.bind (index + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨_, _, step⟩ := step
      cases Result.ok_injective step
      exact valid
    simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at step
    obtain ⟨⟨current, matched⟩, ⟨id, idAt, equal, test, step⟩, finished⟩ := step
    have tests : decide (id = arg) = equal := Result.ok_injective test
    cases equal
    · cases Result.ok_injective step
      change Std.bind (index + 1#usize) _ = _ at finished
      rw [bind_eq_ok] at finished
      obtain ⟨_, _, finished⟩ := finished
      cases Result.ok_injective finished
      exact valid
    · have idIs : id = arg := of_decide_eq_true tests
      subst id
      simp only [ite_true, bind_eq_ok] at step
      obtain ⟨valueFact, readFact, step⟩ := step
      cases Result.ok_injective step
      change Std.bind (index + 1#usize) _ = _ at finished
      rw [bind_eq_ok] at finished
      obtain ⟨_, _, finished⟩ := finished
      cases Result.ok_injective finished
      exact overrides.2 active (array_read_three inside idAt) (array_read_three inside readFact) actual

private theorem non_any_numeric_rep_any {ty : Option ssa.ValType} {old new : witness.ValFact} {v : FullVal}
    (known : NumericFactRepresentation ty old v) (neAny : old ≠ .Any) :
    NumericFactRepresentation ty new v :=
  fun mismatch => (neAny (known mismatch)).elim

private theorem bool_cond_numeric_rep {f : ssa.SsaFunction} {cond : ssa.ValId} {taken : Bool}
    {fact : witness.ValFact}
    (typed : f.val_types.val[cond.val]? = some .Bool ∨ f.val_types.val[cond.val]? = some .Term) :
    NumericFactRepresentation f.val_types.val[cond.val]? fact (.bool taken) := by
  rcases typed with boolTy | termTy
  · exact .of_non_integer_slot (by rw [boolTy]; intro h; cases h) (by rw [boolTy]; intro h; cases h)
  · exact .of_boxed_slot termTy False.elim

private theorem infeasible_preserves_valid {f : ssa.SsaFunction} {reads : ssa.ValId → FullVal → Prop}
    {r : opt.facts.EdgeRefine} (valid : ValidNumericEdge f reads r) :
    ValidNumericEdge f reads { r with feasible := false } :=
  valid

private theorem ne_branch_numeric_aux {f : ssa.SsaFunction} {reads : ssa.ValId → FullVal → Prop}
    {edge result : opt.facts.EdgeRefine} {id : ssa.ValId} {a b c d : I64} (first : Bool)
    (valid : ValidNumericEdge f reads edge)
    (allow : ∀ v, reads id v → ∀ fact, NumericFactRepresentation f.val_types.val[id.val]? fact v)
    (ran : (if c = d then
      if a > b then ok edge
      else if c = a then
        if a < b then do let i ← a + 1#i64; edge.add id (.SmallInt i b)
        else if c = b then
          if a < b then do let i ← b - 1#i64; edge.add id (.SmallInt a i)
          else if first then do
            let b2 ← if c = a then if a = b then ok false else ok edge.feasible else ok edge.feasible
            ok { edge with feasible := b2 }
          else if c = a then if a = b then ok { edge with feasible := false } else ok edge else ok edge
        else if first then do
          let b2 ← if c = a then if a = b then ok false else ok edge.feasible else ok edge.feasible
          ok { edge with feasible := b2 }
        else if c = a then if a = b then ok { edge with feasible := false } else ok edge else ok edge
      else if c = b then
        if a < b then do let i ← b - 1#i64; edge.add id (.SmallInt a i)
        else if first then do
          let b2 ← if c = a then if a = b then ok false else ok edge.feasible else ok edge.feasible
          ok { edge with feasible := b2 }
        else if c = a then if a = b then ok { edge with feasible := false } else ok edge else ok edge
      else if first then do
        let b2 ← if c = a then if a = b then ok false else ok edge.feasible else ok edge.feasible
        ok { edge with feasible := b2 }
      else if c = a then if a = b then ok { edge with feasible := false } else ok edge else ok edge
    else ok edge) = ok result) :
    ValidNumericEdge f reads result := by
  cases first <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran
  all_goals
    repeat (first
      | (split at ran)
      | (cases Result.ok_injective ran; exact valid)
      | (rw [bind_eq_ok] at ran; obtain ⟨_, _, addRan⟩ := ran;
         first
         | (cases Result.ok_injective addRan; exact valid)
         | exact (edge_numeric_add valid (fun v hv => allow v hv _) addRan).2))

/-- Every override added by `opt.facts.refine_edge` preserves
`NumericFactRepresentation` on the actual taken branch. -/
theorem refine_edge_numeric_valid {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {values : Slice witness.ValFact} {reads : ssa.ValId → FullVal → Prop}
    {cond : ssa.ValId} {taken : Bool} {edge : opt.facts.EdgeRefine}
    (condTy : f.val_types.val[cond.val]? = some .Bool ∨ f.val_types.val[cond.val]? = some .Term)
    (condRead : ∀ v, reads cond v → v = .bool taken)
    (known : ∀ {id v}, reads id v →
      NumericFactRepresentation f.val_types.val[id.val]? (getP values.val id) v)
    (computed : opt.facts.refine_edge f defs values cond taken = ok edge) :
    ValidNumericEdge f reads edge := by
  unfold opt.facts.refine_edge at computed
  simp only [bind_eq_ok] at computed
  obtain ⟨cf, _, r0, r0Init, r1, r1Step, computed⟩ := computed
  have r0Valid : ValidNumericEdge f reads r0 := (edge_numeric_initial r0Init).2
  have r1Valid : ValidNumericEdge f reads r1 := by
    cases taken
    · simp only [Bool.false_eq_true, ↓reduceIte] at r1Step
      cases cf with
      | Atom id =>
        dsimp only at r1Step
        split at r1Step
        · rw [← Result.ok_injective r1Step]; exact infeasible_preserves_valid r0Valid
        · rw [← Result.ok_injective r1Step]; exact r0Valid
      | Boolean =>
        dsimp only at r1Step
        exact (edge_numeric_add r0Valid (fun v hv => by
          rw [condRead v hv]; exact bool_cond_numeric_rep condTy) r1Step).2
      | _ =>
        dsimp only at r1Step
        rw [← Result.ok_injective r1Step]; exact r0Valid
    · simp only [↓reduceIte] at r1Step
      cases cf with
      | Any =>
        dsimp only at r1Step
        exact (edge_numeric_add r0Valid (fun v hv => by
          rw [condRead v hv]; exact bool_cond_numeric_rep condTy) r1Step).2
      | Boolean =>
        dsimp only at r1Step
        exact (edge_numeric_add r0Valid (fun v hv => by
          rw [condRead v hv]; exact bool_cond_numeric_rep condTy) r1Step).2
      | Atom id =>
        dsimp only at r1Step
        split at r1Step
        · rw [← Result.ok_injective r1Step]; exact infeasible_preserves_valid r0Valid
        · rw [← Result.ok_injective r1Step]; exact r0Valid
      | _ =>
        dsimp only at r1Step
        rw [← Result.ok_injective r1Step]; exact infeasible_preserves_valid r0Valid
  split at computed
  swap
  · cases Result.ok_injective computed
    exact r1Valid
  simp only [bind_eq_ok] at computed
  obtain ⟨rel, _, computed⟩ := computed
  cases rel with
  | None =>
    cases Result.ok_injective computed
    exact r1Valid
  | Lt x y strict =>
    rw [bind_eq_ok] at computed
    obtain ⟨same, _, computed⟩ := computed
    cases same
    case' false => simp only [Bool.false_eq_true, ↓reduceIte] at computed
    case' true =>
      simp only [ite_true] at computed
      cases strict
      case' false => simp only [Bool.false_eq_true, ↓reduceIte] at computed
      case' true =>
        cases Result.ok_injective computed
        exact infeasible_preserves_valid r1Valid
    all_goals
      rw [bind_eq_ok] at computed
      obtain ⟨left, leftRead, computed⟩ := computed
      simp only [FactsProofs.int_range_eq, bind_ok] at computed
      rw [bind_eq_ok] at computed
      obtain ⟨right, rightRead, computed⟩ := computed
      cases left <;> cases right <;> try (cases Result.ok_injective computed; exact r1Valid)
      rename_i a b c d
      have xNe : getP values.val x ≠ .Any := by
        rw [get_eq] at leftRead; rw [Result.ok_injective leftRead]; intro h; cases h
      have yNe : getP values.val y ≠ .Any := by
        rw [get_eq] at rightRead; rw [Result.ok_injective rightRead]; intro h; cases h
      change Std.bind _ _ = ok edge at computed
      rw [bind_eq_ok] at computed
      obtain ⟨⟨nl, nh, ml, mh⟩, _, computed⟩ := computed
      change (if nl > nh then _ else _) = ok edge at computed
      split at computed
      · cases Result.ok_injective computed; exact infeasible_preserves_valid r1Valid
      split at computed
      · cases Result.ok_injective computed; exact infeasible_preserves_valid r1Valid
      rw [bind_eq_ok] at computed
      obtain ⟨distinct, _, computed⟩ := computed
      cases distinct
      · cases Result.ok_injective computed; exact r1Valid
      · simp only [ite_true, bind_eq_ok] at computed
        obtain ⟨r2, addX, addY⟩ := computed
        have r2Valid := (edge_numeric_add r1Valid
          (fun v hv => non_any_numeric_rep_any (known hv) xNe) addX).2
        exact (edge_numeric_add r2Valid
          (fun v hv => non_any_numeric_rep_any (known hv) yNe) addY).2
  | Eq x y =>
    rw [bind_eq_ok] at computed
    obtain ⟨left, leftRead, computed⟩ := computed
    simp only [FactsProofs.int_range_eq, bind_ok] at computed
    rw [bind_eq_ok] at computed
    obtain ⟨right, rightRead, computed⟩ := computed
    cases left <;> cases right <;> try (cases Result.ok_injective computed; exact r1Valid)
    rename_i a b c d
    have xNe : getP values.val x ≠ .Any := by
      rw [get_eq] at leftRead; rw [Result.ok_injective leftRead]; intro h; cases h
    have yNe : getP values.val y ≠ .Any := by
      rw [get_eq] at rightRead; rw [Result.ok_injective rightRead]; intro h; cases h
    change Std.bind (if a > c then ok a else ok c)
      (fun lo => Std.bind (if b < d then ok b else ok d) _) = ok edge at computed
    simp only [bind_eq_ok] at computed
    obtain ⟨lo, _, hi, _, computed⟩ := computed
    split at computed
    · cases Result.ok_injective computed; exact infeasible_preserves_valid r1Valid
    rw [bind_eq_ok] at computed
    obtain ⟨distinct, _, computed⟩ := computed
    cases distinct
    · cases Result.ok_injective computed; exact r1Valid
    · simp only [ite_true, bind_eq_ok] at computed
      obtain ⟨r2, addX, addY⟩ := computed
      have r2Valid := (edge_numeric_add r1Valid
        (fun v hv => non_any_numeric_rep_any (known hv) xNe) addX).2
      exact (edge_numeric_add r2Valid
        (fun v hv => non_any_numeric_rep_any (known hv) yNe) addY).2
  | Ne x y =>
    rw [bind_eq_ok] at computed
    obtain ⟨same, _, computed⟩ := computed
    cases same
    swap
    · cases Result.ok_injective computed; exact infeasible_preserves_valid r1Valid
    simp only [Bool.false_eq_true, ↓reduceIte] at computed
    rw [bind_eq_ok] at computed
    obtain ⟨left, leftRead, computed⟩ := computed
    simp only [FactsProofs.int_range_eq, bind_ok] at computed
    rw [bind_eq_ok] at computed
    obtain ⟨right, rightRead, computed⟩ := computed
    cases left <;> cases right <;> try (cases Result.ok_injective computed; exact r1Valid)
    rename_i a b c d
    have xNe : getP values.val x ≠ .Any := by
      rw [get_eq] at leftRead; rw [Result.ok_injective leftRead]; intro h; cases h
    have yNe : getP values.val y ≠ .Any := by
      rw [get_eq] at rightRead; rw [Result.ok_injective rightRead]; intro h; cases h
    change Std.bind _ _ = ok edge at computed
    rw [bind_eq_ok] at computed
    obtain ⟨r2, stepX, stepY⟩ := computed
    have r2Valid := ne_branch_numeric_aux true r1Valid
      (fun v hv _ => non_any_numeric_rep_any (known hv) xNe) stepX
    exact ne_branch_numeric_aux false r2Valid
      (fun v hv _ => non_any_numeric_rep_any (known hv) yNe) stepY

private theorem checker_arm_args_numeric {original : ssa.SsaTerm} {arm row : U32}
    {args : alloc.vec.Vec ssa.ValId} (listed : (arm, row, args) ∈ Dce.referenceArms original) :
    armArgs original arm = args.val := by
  cases original <;> simp [Dce.referenceArms] at listed
  · obtain ⟨rfl, _, rfl⟩ := listed
    simp [armArgs]
  · have distinct : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by simp [opt.ir.ARM_ELSE, opt.ir.ARM_THEN, ssa.TERM_ARM_ELSE, ssa.TERM_ARM_THEN]
    rcases listed with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · simp [armArgs]
    · simp [armArgs, distinct]

/-- A successful branch or jump preserves `NumericFactRepresentation` on every
written destination block parameter. -/
theorem checked_numeric_parameter_write {program : Program} {runtime : Runtime World}
    {f : ssa.SsaFunction} {base : Nat} {code : ReferenceFunctionCode program f base}
    {origin : SourcePoint f} {before after : State World} {writes : List Nat}
    {initial : Process World} {args : List FullVal} {callers : List Continuation}
    {row : U32} {block : ssa.SsaBlock} {values : Slice witness.ValFact}
    {defs : alloc.vec.Vec opt.cfg.DefSite}
    (types : FoldNumericWf f)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32) (rowsFit : f.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites f = ok defs)
    (history : ReferenceRun code.cfg runtime program initial args callers before)
    (pc : before.frame.point.pc = blockPc f base origin.row.val + origin.block.instrs.val.length)
    (atRow : f.blocks.val[row.val]? = some block)
    (arrives : after.frame.point.pc = blockPc f base row.val)
    (normal : row ∈ BeamcProofs.Ssa.termTargets origin.block.term)
    (moves : ReferenceTransfer runtime program before after writes)
    (checked : EdgesOK f defs.deref values origin.block.term)
    (knownFacts : ScopedFacts code values before.frame.point.pc before.frame.regs)
    (knownNum : ScopedNumericFacts code values before.frame.point.pc before.frame.regs)
    {k : Usize} {param : ssa.ValId} {value : FullVal}
    (atParam : block.params.val[k.val]? = some param)
    (stored : after.frame.regs (slot code.entry.params.val param) = some value) :
    NumericFactRepresentation f.val_types.val[param.val]? (getP values.val param) value := by
  obtain ⟨arm, arguments, input, listed, _, inputAt, read, scope, taken⟩ :=
    reference_parameter_input (code := code) (origin := origin) verified codeFit edgesFit
      history.functionRun.inModule pc atRow arrives normal moves atParam stored
  obtain ⟨arms, enumerated, validations⟩ := checked
  obtain ⟨_, _, lowered⟩ := code.terminator_at origin.atRow
  have declared := (Dce.listed_reference_arm lowered enumerated).mpr ⟨arguments, listed⟩
  obtain ⟨index, onArm⟩ := List.mem_iff_getElem?.mp declared
  obtain ⟨inside, exactArm⟩ := List.getElem?_eq_some_iff.mp onArm
  obtain ⟨refined, computed, admitEdge⟩ := validations index inside
  rw [exactArm] at computed admitEdge
  have inputKnown {id : ssa.ValId} {fact : witness.ValFact} {v : FullVal}
      (available : ReferenceValueInScope code id before.frame.point.pc)
      (readValue : (operand code.entry.params.val id).read before.frame.regs = some v)
      (gets : opt.facts.get values id = ok fact) : FactsProofs.gamma fact (factValue v) := by
    rw [get_eq] at gets
    cases Result.ok_injective gets
    exact knownFacts available readValue
  let scopedRead : ssa.ValId → FullVal → Prop := fun id v =>
    ReferenceValueInScope code id before.frame.point.pc ∧
    (operand code.entry.params.val id).read before.frame.regs = some v
  have sameType : f.val_types.val[input.val]? = f.val_types.val[param.val]? := by
    cases terminal : origin.block.term <;> simp [terminal, Dce.referenceArms] at listed
    case Jump dest jargs =>
      obtain ⟨_, rfl, rfl⟩ := listed
      exact types.jumpEdge (List.mem_of_getElem? origin.atRow) terminal atRow inputAt atParam
    case Branch cond yes ys no ns =>
      rcases listed with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact types.branchEdge (List.mem_of_getElem? origin.atRow) terminal (.inl ⟨rfl, rfl⟩) atRow inputAt atParam
      · exact types.branchEdge (List.mem_of_getElem? origin.atRow) terminal (.inr ⟨rfl, rfl⟩) atRow inputAt atParam
  have armValid : refined.feasible = true ∧ ValidNumericEdge f scopedRead refined := by
    cases terminal : origin.block.term <;> simp [terminal, Dce.referenceArms] at listed
    case Jump dest jargs =>
      obtain ⟨rfl, _, _⟩ := listed
      apply edge_numeric_initial
      simpa only [terminal, opt.facts.refine_arm] using computed
    case Branch cond yes ys no ns =>
      obtain ⟨test, rfl, observed⟩ := taken terminal
      rw [terminal, refine_branch_arm] at computed
      have origins : ComparisonOrigins f f := fun atBlock atInstruction _ => ⟨_, atBlock, atInstruction⟩
      have feas := (reference_taken_branch_facts code verified rowsFit codeFit edgesFit definitions origins
        origin.atRow pc history inputKnown terminal observed computed).1
      refine ⟨feas, refine_edge_numeric_valid (types.branchCond (List.mem_of_getElem? origin.atRow) terminal)
        (fun v hv => Option.some.inj (hv.2.symm.trans observed))
        (fun hv => knownNum hv.1 hv.2) computed⟩
  have edge := admitEdge armValid.1
  rw [checker_arm_args_numeric listed] at edge
  obtain ⟨actual, found, _, checks⟩ := edge
  cases Option.some.inj (found.symm.trans atRow)
  obtain ⟨inArgs, asArg⟩ := List.getElem?_eq_some_iff.mp inputAt
  obtain ⟨inParams, asParam⟩ := List.getElem?_eq_some_iff.mp atParam
  obtain ⟨fact, selected, comparison⟩ := checks k.val inArgs inParams
  rw [asArg] at selected
  rw [asParam] at comparison
  rw [← sameType]
  refine NumericFactRepresentation.of_checked ?_ comparison
  exact edge_arg_numeric_rep armValid.2 ⟨scope, read⟩
    (fun f0 hf0 => by rw [get_eq] at hf0; cases Result.ok_injective hf0; exact knownNum scope read) selected

theorem ScopedNumericFacts.initial {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {values : Slice witness.ValFact}
    {args : List FullVal} (count : args.length = code.entry.params.val.length)
    (parameters : ∀ {index : Nat} {param : ssa.ValId} {value : FullVal},
      code.entry.params.val[index]? = some param → args[index]? = some value →
      NumericFactRepresentation f.val_types.val[param.val]? (getP values.val param) value)
    (process : Process World) :
    ScopedNumericFacts code values base (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs := by
  intro id value _ read
  change args[slot code.entry.params.val id]? = some value at read
  unfold slot at read
  cases location : code.entry.params.val.idxOf? id with
  | none =>
    rw [location] at read
    have outside : args.length ≤ code.entry.params.val.length + id.val := by omega
    rw [List.getElem?_eq_none_iff.mpr outside] at read
    cases read
  | some index =>
    rw [location] at read
    obtain ⟨inside, found, _⟩ := List.idxOf?_eq_some_iff.mp location
    exact parameters (List.getElem?_eq_some_iff.mpr ⟨inside, found⟩) read

theorem ScopedNumericFacts.any {program : Program} {f : ssa.SsaFunction} {base pc : Nat}
    {code : ReferenceFunctionCode program f base} {table : alloc.vec.Vec witness.ValFact}
    {regs : RegFile} (allAny : ∀ fact ∈ table.val, fact = .Any) :
    ScopedNumericFacts code table.deref pc regs := by
  intro id value _ _
  rw [FactsCheckProofs.deref_val, getP, List.getD_eq_getElem?_getD]
  cases found : table.val[id.val]? with
  | none => exact .unrestricted
  | some fact =>
    rw [Option.getD_some, allAny fact (List.mem_of_getElem? found)]
    exact .unrestricted

end BeamcProofs.Opt.FullPassSound.Fold
