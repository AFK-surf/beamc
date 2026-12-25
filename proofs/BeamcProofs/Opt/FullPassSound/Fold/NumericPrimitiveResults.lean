import BeamcProofs.Opt.FullPassSound.Fold.NumericFactReps
import BeamcProofs.Opt.FullPassSound.Fold.NumericSlotTypes
import BeamcProofs.Opt.FullPassSound.Fold.CheckedStepSound

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (operand slot)
open BeamcProofs.Ssa (bind_eq_ok push_ok)

local elab "coreLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

local elab "unfoldCoreLowering " helper:ident " at " hyp:ident : tactic => do
  let namespaceName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let declaration := Lean.mkPrivateNameCore namespaceName (namespaceName.append helper.getId)
  Lean.Elab.Tactic.unfoldLocalDecl declaration (← Lean.Elab.Tactic.getFVarId hyp)

local elab "referencePrim%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullPrim
  let namespaceName := `BeamcProofs.Spec
  Lean.mkConstWithLevelParams
    (Lean.mkPrivateNameCore moduleName (namespaceName.append helper.getId))

private theorem single_evaluation_input {operands : List FullVal} {regs : RegFile} {arg : Operand}
    (read : [arg].mapM (Operand.read regs) = some operands) :
    ∃ input, operands = [input] := by
  cases found : arg.read regs with
  | none => simp [found] at read
  | some value => exact ⟨value, by simpa [found] using read.symm⟩

private theorem eval_move_result {reg : RegFile} {args results : List FullVal} {constant : FullVal}
    {runtime : Runtime World} {caller : Nat} {process next : Process World} {trace : Trace}
    (reads : [Operand.constant constant].mapM (Operand.read reg) = some args)
    (evaluated : Prim.eval runtime caller process .move args = .values results next trace) :
    results = [constant] := by
  have equality : args = [constant] := by simpa [Operand.read] using reads.symm
  subst args
  exact (PrimOutcome.values.inj evaluated).1.symm

private theorem literal_node_not_raw {records : List ssa.SsaRecordDef}
    {earlier : Array (Option FullVal)} {node : ssa.LitNode} {v : FullVal}
    (decoded : (coreLowering% literalNode) records earlier node = some v) : ¬ IsRawInteger v := by
  cases node with
  | Small n => cases decoded; exact id
  | BigInt neg bs => cases decoded; exact id
  | Atom a => cases decoded; exact id
  | Nil => cases decoded; exact id
  | FloatBits bits => cases decoded; exact id
  | ExternalFun m n a => cases decoded; exact id
  | Tuple ids =>
    obtain ⟨_, _, eqv⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eqv
    exact id
  | Cons h t =>
    obtain ⟨_, _, rest1⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨_, _, eqv⟩ := Option.bind_eq_some_iff.mp rest1
    cases Option.some.inj eqv
    exact id
  | Binary bs sz =>
    obtain ⟨_, _, eqv⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eqv
    exact id
  | Map ks vs =>
    change (if ks.val.length ≠ vs.val.length then none else _) = some v at decoded
    split at decoded
    · cases decoded
    · obtain ⟨_, _, eqv⟩ := Option.bind_eq_some_iff.mp decoded
      cases Option.some.inj eqv
      exact id
  | NativeRecord m n _ ns vs =>
    obtain ⟨_, _, rest1⟩ := Option.bind_eq_some_iff.mp decoded
    change (if ns.val.length ≠ vs.val.length then none else _) = some v at rest1
    split at rest1
    · cases rest1
    · obtain ⟨_, _, eqv⟩ := Option.bind_eq_some_iff.mp rest1
      cases Option.some.inj eqv
      exact id

private theorem literal_value_not_raw {core : ssa.SsaProgram} {id : Nat} {value : FullVal}
    (found : (CoreToFullSsa.programLink (funIndex := none) core).literal id = some value) : ¬ IsRawInteger value := by
  have step (records : List ssa.SsaRecordDef) (nodes : List ssa.LitNode)
      (acc : Array (Option FullVal))
      (prev : ∀ {k : Nat} {v : FullVal}, acc[k]?.join = some v → ¬ IsRawInteger v) :
      ∀ {k : Nat} {v : FullVal},
        (nodes.foldl (fun es node => es.push ((coreLowering% literalNode) records es node)) acc)[k]?.join =
        some v → ¬ IsRawInteger v := by
    induction nodes generalizing acc with
    | nil => exact prev
    | cons node rest ih =>
      apply ih
      intro k v atK
      by_cases lt : k < acc.size
      · rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt] at atK
        exact prev atK
      · by_cases eq : k = acc.size
        · subst eq
          simp only [Array.getElem?_push_size, Option.join_some] at atK
          exact literal_node_not_raw atK
        · rw [Array.getElem?_eq_none (by simp [Array.size_push]; omega)] at atK
          cases atK
  exact step core.records.val core.literals.val #[] (fun h => by cases h) found

private theorem box_result_representation {runtime : Runtime World} {caller : Nat}
    {before after : Process World} {trace : Trace} {input value : FullVal} {fact : witness.ValFact}
    (eval : Prim.eval runtime caller before .boxI64 [input] = .values [value] after trace) :
    NumericFactRepresentation (some .Term) fact value := by
  cases input <;> try solve | cases eval
  case i64 raw =>
    cases eval
    exact .of_boxed_slot rfl id

private theorem unbox_result_representation {runtime : Runtime World} {caller : Nat}
    {before after : Process World} {trace : Trace} {input value : FullVal} {fact : witness.ValFact}
    (eval : Prim.eval runtime caller before .unboxI64 [input] = .values [value] after trace) :
    NumericFactRepresentation (some .I64) fact value := by
  cases input <;> try solve | cases eval
  case int z =>
    change (if fixMin ≤ z ∧ z ≤ fixMax then PrimOutcome.values [.i64 (Int64.ofInt z)] before []
      else .failed ⟨.error, .atom atomBadarg, .nil⟩ before []) = _ at eval
    split at eval
    · cases eval
      exact .of_raw_slot rfl
    · cases eval

/-- Integer conversions always write the representation declared by their
production slot-typing rules on the actual success edge. -/
theorem ScopedNumericFacts.commit_conversion
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {body : PrimBlock} {table : Slice witness.ValFact}
    {dst src : ssa.ValId} {runtime : Runtime World} {before after : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rows : f.blocks.val.length ≤ 2 ^ 32)
    (types : FoldIntegerWf f)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (conversion : CheckedConversionOpcode dst src opcode)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : ScopedNumericFacts code table before.frame.point.pc before.frame.regs) :
    ScopedNumericFacts code table after.frame.point.pc after.frame.regs := by
  exact ScopedValues.commit_primitive verified fits rows found lowered current adjacent inModule edge transfer known
    (by
      intro args results process trace read evaluated arity index id value atDst atValue
      have destination : id = dst := by
        have shape : verifierDestinations opcode = [dst] := by cases conversion <;> rfl
        rw [shape] at atDst
        exact List.mem_singleton.mp (List.mem_of_getElem? atDst)
      subst id
      have evaluatedOne (width : body.replacements.length = 1) : results = [value] := by
        have length : results.length = 1 := arity.symm.trans width
        obtain ⟨actual, rfl⟩ := List.length_eq_one_iff.mp length
        exact congrArg List.singleton (List.mem_singleton.mp (List.mem_of_getElem? atValue)).symm
      have row := List.mem_of_getElem? site.atRow
      have instruction := List.mem_of_getElem? found
      cases conversion with
      | box =>
        cases Option.some.inj lowered
        obtain ⟨input, rfl⟩ := single_evaluation_input read
        have one := evaluatedOne rfl
        subst results
        rw [(types.box row instruction).1]
        exact box_result_representation evaluated
      | unbox fail =>
        obtain ⟨_, _, shape⟩ := Option.bind_eq_some_iff.mp lowered
        cases Option.some.inj shape
        obtain ⟨input, rfl⟩ := single_evaluation_input read
        have one := evaluatedOne rfl
        subst results
        rw [(types.unbox row instruction).1]
        exact unbox_result_representation evaluated)

/-- Constant instructions and tuple constructors always write values
matching their declared slot representation. -/
theorem ScopedNumericFacts.commit_constant
    {core : ssa.SsaProgram} {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {body : PrimBlock} {table : Slice witness.ValFact} {dst : ssa.ValId}
    {runtime : Runtime World} {before after : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rows : f.blocks.val.length ≤ 2 ^ 32)
    (types : FoldNumericWf f)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (constant : CheckedConstantOpcode f dst opcode)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) core)
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : ScopedNumericFacts code table before.frame.point.pc before.frame.regs) :
    ScopedNumericFacts code table after.frame.point.pc after.frame.regs := by
  exact ScopedValues.commit_primitive verified fits rows found lowered current adjacent inModule edge transfer known
    (by
      intro args results process trace read evaluated arity index id value atDst atValue
      have destination : id = dst := by
        have shape : verifierDestinations opcode = [dst] := by cases constant <;> rfl
        rw [shape] at atDst
        exact List.mem_singleton.mp (List.mem_of_getElem? atDst)
      subst id
      have row := List.mem_of_getElem? site.atRow
      have instruction := List.mem_of_getElem? found
      have compiled := lowered
      rw [link] at compiled
      cases constant with
      | @small n typed =>
        rcases typed with boxed | raw
        · have lower : CoreToFullSsa.instr f base code.entry.params.val (.ConstSmall dst n)
              (CoreToFullSsa.programLink (funIndex := none) core) =
              some (Block.prim ⟨.move, [.constant (.int n.val)], [slot code.entry.params.val dst], none⟩) := by
            change ((match f.val_types.val[dst.val]? with
              | some .Term => some (FullVal.int n.val)
              | some .I64 => some (FullVal.i64 (Int64.ofInt n.val))
              | some .Bool => if n.val = 0 then some (FullVal.bool false) else if n.val = 1 then some (FullVal.bool true) else none
              | _ => none).bind fun v =>
                some (Block.prim ⟨.move, [.constant v], [slot code.entry.params.val dst], none⟩)) = _
            rw [boxed]; rfl
          have bodyEq := Block.prim.inj (Option.some.inj (compiled.symm.trans lower))
          have exactResult := eval_move_result (bodyEq ▸ read) (bodyEq ▸ evaluated)
          rw [exactResult] at atValue
          cases List.mem_singleton.mp (List.mem_of_getElem? atValue)
          exact .of_boxed_slot boxed id
        · have lower : CoreToFullSsa.instr f base code.entry.params.val (.ConstSmall dst n)
              (CoreToFullSsa.programLink (funIndex := none) core) =
              some (Block.prim ⟨.move, [.constant (.i64 (Int64.ofInt n.val))], [slot code.entry.params.val dst], none⟩) := by
            change ((match f.val_types.val[dst.val]? with
              | some .Term => some (FullVal.int n.val)
              | some .I64 => some (FullVal.i64 (Int64.ofInt n.val))
              | some .Bool => if n.val = 0 then some (FullVal.bool false) else if n.val = 1 then some (FullVal.bool true) else none
              | _ => none).bind fun v =>
                some (Block.prim ⟨.move, [.constant v], [slot code.entry.params.val dst], none⟩)) = _
            rw [raw]; rfl
          have bodyEq := Block.prim.inj (Option.some.inj (compiled.symm.trans lower))
          have exactResult := eval_move_result (bodyEq ▸ read) (bodyEq ▸ evaluated)
          rw [exactResult] at atValue
          cases List.mem_singleton.mp (List.mem_of_getElem? atValue)
          exact .of_raw_slot raw
      | atom atom =>
        cases Option.some.inj compiled
        have exactResult := eval_move_result read evaluated
        rw [exactResult] at atValue
        cases List.mem_singleton.mp (List.mem_of_getElem? atValue)
        exact .of_boxed_slot (types.constAtom row instruction) id
      | nil =>
        cases Option.some.inj compiled
        have exactResult := eval_move_result read evaluated
        rw [exactResult] at atValue
        cases List.mem_singleton.mp (List.mem_of_getElem? atValue)
        exact .of_boxed_slot (types.constNil row instruction) id
      | literal lit =>
        obtain ⟨actual, atLit, shape⟩ := CoreToFullSsa.instr_literal_resolved compiled
        have shapeEq := Block.prim.inj shape
        have exactResult := eval_move_result (shapeEq ▸ read) (shapeEq ▸ evaluated)
        rw [exactResult] at atValue
        cases List.mem_singleton.mp (List.mem_of_getElem? atValue)
        have typed : f.val_types.val[dst.val]? = some .Term := by
          simp only [CoreToFullSsa.instr] at compiled
          obtain ⟨ty, hty, rest⟩ := Option.bind_eq_some_iff.mp compiled
          cases ty <;> try solve | cases rest
          exact hty
        exact .of_boxed_slot typed (literal_value_not_raw (core := core) (id := lit.val)
          (by change (CoreToFullSsa.literalTable core)[lit.val]?.join = some value; rw [atLit]; rfl))
      | float bits =>
        change (match f.val_types.val[dst.val]? with
          | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [slot code.entry.params.val dst], none⟩)
          | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [slot code.entry.params.val dst], none⟩)
          | _ => none) = _ at compiled
        cases hty : f.val_types.val[dst.val]? with
        | none => simp [hty] at compiled
        | some ty =>
          cases ty <;> simp only [hty] at compiled
          · cases Option.some.inj compiled
            have exactResult := eval_move_result read evaluated
            rw [exactResult] at atValue
            cases List.mem_singleton.mp (List.mem_of_getElem? atValue)
            exact .of_boxed_slot rfl False.elim
          · cases compiled
          · exact .of_non_integer_slot (by intro h; cases h) (by intro h; cases h)
          · cases compiled
          · cases compiled
      | @tuple operands stack _ =>
        cases Option.some.inj compiled
        have exactResult : results = [.tuple args] := (PrimOutcome.values.inj evaluated).1.symm
        rw [exactResult] at atValue
        cases List.mem_singleton.mp (List.mem_of_getElem? atValue)
        exact .of_boxed_slot (types.makeTuple row instruction) id)

private theorem arith_eval_boxed {runtime : Runtime World} {caller : Nat}
    {before after : Process World} {trace : Trace} {op : I64Op} {exitFree : Bool} {args results : List FullVal}
    {value : FullVal}
    (eval : Prim.eval runtime caller before (loweredArithmetic false exitFree op) args =
      .values results after trace)
    (member : value ∈ results) : ¬ IsRawInteger value := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · cases exitFree <;> cases op <;> cases eval
  · cases exitFree <;> cases op <;> cases eval
  · cases exitFree
    · change (Prim.fixnumChecked op).eval runtime caller before [a, b] = _ at eval
      rw [Prim.eval_fixnumChecked] at eval
      cases fast : fixnumArith op a b with
      | none =>
        rw [fast] at eval
        cases eval
      | some written =>
        rw [fast] at eval
        cases eval
        cases List.mem_singleton.mp member
        obtain ⟨x, y, rfl, rfl, rfl, -⟩ := fixnumArith_some fast
        exact id
    · change (boxedArithmetic op).eval runtime caller before [a, b] = _ at eval
      rw [boxedArithmetic_eq, Prim.eval_boxedPrim] at eval
      cases mixed : mixedArithmetic op.floatOp op.eval a b with
      | none =>
        rw [mixed] at eval
        cases eval
      | some written =>
        rw [mixed] at eval
        obtain ⟨v, hv, rfl, -, -⟩ := arithOutcome_values eval
        cases hv
        cases List.mem_singleton.mp member
        unfold mixedArithmetic at mixed
        split at mixed
        · cases mixed
          exact id
        · obtain ⟨⟨bits, rfl⟩, -, -⟩ := mixedFloat_some mixed
          exact id
  · cases exitFree <;> cases op <;> cases eval

private theorem arith_eval_wrap {runtime : Runtime World} {caller : Nat}
    {before after : Process World} {trace : Trace} {op : I64Op} {args results : List FullVal}
    {value : FullVal}
    (eval : Prim.eval runtime caller before (.wrapI64 op) args = .values results after trace)
    (member : value ∈ results) : ∃ z : Int64, value = .i64 z := by
  cases args with
  | nil => cases eval
  | cons a rest =>
    cases rest with
    | nil => cases a <;> cases eval
    | cons b rest =>
      cases rest with
      | cons _ _ => cases a <;> cases b <;> cases eval
      | nil =>
        cases a <;> try solve | cases eval
        case i64 x =>
          cases b <;> try solve | cases eval
          case i64 y =>
            cases eval
            exact ⟨_, List.mem_singleton.mp member⟩

private theorem arith_eval_raw {runtime : Runtime World} {caller : Nat}
    {before after : Process World} {trace : Trace} {op : I64Op} {args results : List FullVal}
    {value : FullVal}
    (eval : Prim.eval runtime caller before (.checkedI64 op) args = .values results after trace)
    (member : value ∈ results) : ∃ z : Int64, value = .i64 z := by
  cases args with
  | nil => cases eval
  | cons a rest =>
    cases rest with
    | nil => cases a <;> cases eval
    | cons b rest =>
      cases rest with
      | cons _ _ => cases a <;> cases b <;> cases eval
      | nil =>
        cases a <;> try solve | cases eval
        case i64 x =>
          cases b <;> try solve | cases eval
          case i64 y =>
            change (if Int64.minValue.toInt ≤ op.eval x.toInt y.toInt ∧
              op.eval x.toInt y.toInt ≤ Int64.maxValue.toInt then
              PrimOutcome.values [.i64 (Int64.ofInt (op.eval x.toInt y.toInt))] before []
              else .failed ⟨.error, .atom atomBadarith, .nil⟩ before []) = _ at eval
            split at eval
            · cases eval
              cases List.mem_singleton.mp member
              exact ⟨_, rfl⟩
            · cases eval

private theorem divide_eval_rep {runtime : Runtime World} {caller : Nat}
    {before after : Process World} {trace : Trace} {rem raw : Bool} {args results : List FullVal}
    {value : FullVal}
    (eval : Prim.eval runtime caller before (divisionOperation rem raw) args =
      .values results after trace)
    (member : value ∈ results) :
    if raw then ∃ z : Int64, value = .i64 z else ¬ IsRawInteger value := by
  have ran : (referencePrim% divRem) rem raw before args = .values results after trace := by
    cases rem <;> exact eval
  clear eval
  cases args with
  | nil => cases raw <;> cases ran
  | cons a rest =>
    cases rest with
    | nil => cases raw <;> cases a <;> cases ran
    | cons b rest =>
      cases rest with
      | cons _ _ => cases raw <;> cases a <;> cases b <;> cases ran
      | nil =>
        cases raw <;> cases a <;> cases b <;> try solve | cases ran
        case false.int.int x y =>
          change (if y = 0 then PrimOutcome.failed ⟨.error, .atom atomBadarith, .nil⟩ before []
            else .values [.int (if rem then x.tmod y else x.tdiv y)] before []) = _ at ran
          split at ran
          · cases ran
          · cases ran; cases List.mem_singleton.mp member; exact id
        case true.i64.i64 x y =>
          change (if y.toInt = 0 ∨ (rem = false ∧ x.toInt = Int64.minValue.toInt ∧ y.toInt = -1)
            then PrimOutcome.failed ⟨.error, .atom atomBadarith, .nil⟩ before []
            else .values [.i64 (Int64.ofInt (if rem then x.toInt.tmod y.toInt else x.toInt.tdiv y.toInt))] before []) = _ at ran
          split at ran
          · cases ran
          · cases ran; cases List.mem_singleton.mp member; exact ⟨_, rfl⟩

private theorem cmp_eval_atom {runtime : Runtime World} {caller : Nat}
    {before after : Process World} {trace : Trace} {eq : Bool} {args results : List FullVal}
    {value : FullVal}
    (eval : Prim.eval runtime caller before (if eq then .cmpI64EqTerm else .cmpI64LtTerm) args =
      .values results after trace)
    (member : value ∈ results) : ¬ IsRawInteger value := by
  cases eq <;> cases args with
  | nil => cases eval
  | cons a rest =>
    cases rest with
    | nil => cases a <;> cases eval
    | cons b rest =>
      cases rest with
      | cons _ _ => cases a <;> cases b <;> cases eval
      | nil =>
        cases a <;> try solve | cases eval
        cases b <;> try solve | cases eval
        cases eval; cases List.mem_singleton.mp member; exact id

/-- Arithmetic, division, and integer comparison instructions always write
values matching their declared slot representation. -/
theorem ScopedNumericFacts.commit_numeric
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {body : PrimBlock} {table : Slice witness.ValFact}
    {runtime : Runtime World} {before after : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rows : f.blocks.val.length ≤ 2 ^ 32)
    (types : FoldIntegerWf f)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (numeric : CheckedNumericOpcode opcode)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val opcode code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after
      ((verifierDestinations opcode).map (slot code.entry.params.val)))
    (known : ScopedNumericFacts code table before.frame.point.pc before.frame.regs) :
    ScopedNumericFacts code table after.frame.point.pc after.frame.regs := by
  exact ScopedValues.commit_primitive verified fits rows found lowered current adjacent inModule edge transfer known
    (by
      intro args results process trace read evaluated arity index id value atDst atValue
      have row := List.mem_of_getElem? site.atRow
      have instruction := List.mem_of_getElem? found
      have member := List.mem_of_getElem? atValue
      cases numeric with
      | arithmetic op dst lhs rhs fail =>
        have destination : id = dst := by
          have shape : verifierDestinations (arithmeticInstruction op dst lhs rhs fail) = [dst] := by
            cases op <;> rfl
          rw [shape] at atDst
          exact List.mem_singleton.mp (List.mem_of_getElem? atDst)
        subst id
        obtain ⟨exit, shape⟩ := reference_arithmetic_body lowered
        rcases (types.arithmetic row instruction).1 with boxed | raw
        · have isRaw : (coreLowering% isI64) f dst = false := by
            change (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = _
            rw [boxed]
          rw [isRaw] at shape
          cases Block.prim.inj shape
          exact .of_boxed_slot boxed (arith_eval_boxed (exitFree := fail.isNone) evaluated member)
        · have isRaw : (coreLowering% isI64) f dst = true := by
            change (match f.val_types.val[dst.val]? with | some .I64 => true | _ => false) = _
            rw [raw]
          rw [isRaw] at shape
          cases Block.prim.inj shape
          cases hf : fail.isNone <;>
            simp only [hf, loweredArithmetic, ite_true, ite_false, Bool.false_eq_true] at evaluated
          · obtain ⟨z, rfl⟩ := arith_eval_raw evaluated member
            exact .of_raw_slot raw
          · obtain ⟨z, rfl⟩ := arith_eval_wrap evaluated member
            exact .of_raw_slot raw
      | divide rem dst lhs rhs fail =>
        have destination : id = dst := by
          have shape : verifierDestinations (if rem then .IntRem dst lhs rhs fail else .IntDiv dst lhs rhs fail) = [dst] := by
            cases rem <;> rfl
          rw [shape] at atDst
          exact List.mem_singleton.mp (List.mem_of_getElem? atDst)
        subst id
        have loweredDiv : (coreLowering% divide) f base code.entry.params.val rem dst lhs rhs fail =
            some (.prim body) := by
          cases rem <;> exact lowered
        unfoldCoreLowering divide at loweredDiv
        dsimp only at loweredDiv
        split at loweredDiv
        · rename_i hdst _ _
          change ((coreLowering% continuation) f base (some fail)).bind _ = some (Block.prim body) at loweredDiv
          obtain ⟨exit, _, shape⟩ := Option.bind_eq_some_iff.mp loweredDiv
          cases Block.prim.inj (Option.some.inj shape)
          exact .of_boxed_slot hdst (divide_eval_rep (raw := false) evaluated member)
        · rename_i hdst _ _
          change ((coreLowering% continuation) f base (some fail)).bind _ = some (Block.prim body) at loweredDiv
          obtain ⟨exit, _, shape⟩ := Option.bind_eq_some_iff.mp loweredDiv
          cases Block.prim.inj (Option.some.inj shape)
          obtain ⟨z, rfl⟩ := divide_eval_rep (raw := true) evaluated member
          exact .of_raw_slot hdst
        · cases loweredDiv
      | compare equality dst lhs rhs =>
        have destination : id = dst := by
          have shape : verifierDestinations (if equality then .CmpEq dst lhs rhs else .CmpLt dst lhs rhs) = [dst] := by
            cases equality <;> rfl
          rw [shape] at atDst
          exact List.mem_singleton.mp (List.mem_of_getElem? atDst)
        subst id
        have branch : (if (coreLowering% isI64) f lhs && (coreLowering% isI64) f rhs then
            (CoreToFullSsa.intComparison equality f.val_types.val[dst.val]?).map
              (fun op => Block.prim ⟨op, [operand code.entry.params.val lhs, operand code.entry.params.val rhs],
                [slot code.entry.params.val dst], none⟩)
            else none) = some (.prim body) := by
          cases equality <;> exact lowered
        split at branch
        swap
        · cases branch
        cases hty : f.val_types.val[dst.val]? with
        | none => simp [hty, CoreToFullSsa.intComparison] at branch
        | some ty =>
          cases ty <;> simp only [hty, CoreToFullSsa.intComparison, Option.map_some, Option.map_none] at branch
          case Term =>
            cases Block.prim.inj (Option.some.inj branch)
            exact .of_boxed_slot rfl (cmp_eval_atom evaluated member)
          case Bool =>
            exact .of_non_integer_slot (by intro h; cases h) (by intro h; cases h)
          all_goals cases branch)

/-- Generic primitives lowered to `.prim` preserve `ScopedNumericFacts` under
the approved narrow static `Prim` result-slot contract (`TypeTest`, `FloatBox`). -/
theorem ScopedNumericFacts.commit_generic_primitive
    {core : ssa.SsaProgram} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId}
    {table : alloc.vec.Vec witness.ValFact} {body : PrimBlock}
    {runtime : Runtime World} {before after : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rows : f.blocks.val.length ≤ 2 ^ 32)
    (types : FoldNumericWf f)
    (found : site.block.instrs.val[site.column]? = some (.Prim dsts op args fail))
    (lowered : CoreToFullSsa.instr f base code.entry.params.val (.Prim dsts op args fail) code.link = some (.prim body))
    (current : before.frame.point.pc = site.pc base)
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (inModule : before.currentModule = f.mod_atom.val)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc (dsts.val.map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after (dsts.val.map (slot code.entry.params.val)))
    (known : ScopedNumericFacts code table.deref before.frame.point.pc before.frame.regs)
    (checked : LocalDefinitionFacts f core.literals.deref table.deref returns (.Prim dsts op args fail)) :
    ScopedNumericFacts code table.deref after.frame.point.pc after.frame.regs := by
  refine ScopedValues.commit_primitive verified fits rows found lowered current adjacent inModule edge transfer known ?_
  intro evalArgs results process trace read evaluated arity index id value atDst atValue
  obtain ⟨outputs, definitions, transferred, defines, covers⟩ := checked
  have ids : definitions.val = dsts.val := Dce.production_destinations defines
  have destination : definitions.val[index]? = some id := ids.symm ▸ atDst
  have covered := covers destination
  rw [FactsCheckProofs.deref_val] at covered
  change NumericFactRepresentation f.val_types.val[id.val]?
    (FactsCheckProofs.getP table.deref.val id) value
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
    have same : id = first := List.mem_singleton.mp (single ▸ List.mem_of_getElem? atDst)
    subst first
    have row := List.mem_of_getElem? site.atRow
    have instruction := List.mem_of_getElem? found
    have member := List.mem_of_getElem? atValue
    have loweredOp : ∃ translated exit, CoreToFullSsa.prim op = some translated ∧
        body = ⟨CoreToFullSsa.resultRep f dsts.val translated, args.val.map (operand code.entry.params.val),
          dsts.val.map (slot code.entry.params.val), exit⟩ := by
      simp only [CoreToFullSsa.instr] at lowered
      cases op with
      | Bif _ _ _ =>
        cases fail with
        | none =>
          rw [single] at lowered
          cases lowered
        | some _ =>
          simp [CoreToFullSsa.prim] at lowered
      | _ =>
        obtain ⟨translated, hprim, rest⟩ := Option.bind_eq_some_iff.mp lowered
        obtain ⟨exit, _, shape⟩ := Option.bind_eq_some_iff.mp rest
        exact ⟨translated, exit, hprim, (Block.prim.inj (Option.some.inj shape)).symm⟩
    obtain ⟨translated, exit, hprim, rfl⟩ := loweredOp
    cases op with
    | TypeTest test =>
      cases test <;> simp only [CoreToFullSsa.prim] at hprim
      case Float =>
        cases Option.some.inj hprim
        rcases types.primFloatTest row instruction single with boolTy | termTy
        · exact .of_non_integer_slot (by rw [boolTy]; intro h; cases h) (by rw [boolTy]; intro h; cases h)
        · apply NumericFactRepresentation.of_boxed_slot termTy
          dsimp only at evaluated
          cases evalArgs with
          | nil => cases evaluated
          | cons a rest =>
            cases rest with
            | nil =>
              cases a <;>
                (have hres := (PrimOutcome.values.inj evaluated).1; rw [← hres] at member;
                 cases List.mem_singleton.mp member
                 cases CoreToFullSsa.boxedFor f dsts.val <;> exact False.elim)
            | cons _ _ => cases a <;> simp [Prim.eval] at evaluated
      all_goals cases hprim
    | FloatBox =>
      cases Option.some.inj hprim
      apply NumericFactRepresentation.of_boxed_slot (types.primFloatBox row instruction single)
      cases evalArgs with
      | nil => cases evaluated
      | cons a rest =>
        cases a <;> try solve | cases evaluated
        cases rest with
        | nil =>
          cases evaluated
          cases List.mem_singleton.mp member
          exact False.elim
        | cons _ _ => cases evaluated
    | FloatUnbox | FloatFromTerm | MapGetElements | MapPutAssoc | MapPutExact
    | UpdateRecord _ _ _ | GetRecordElements _ | BuildStacktrace | RawRaise | ReRaise
    | BsStartMatch | BsGetPosition | BsSetPosition | BsGetTail | BsEnsureAtLeast _ _
    | RecvNext | RecvTimeout | RecvMarkerReserve | RecvMarkerBind | RecvMarkerUse | RecvMarkerClear =>
      have anyFact : fact = .Any := (Result.ok_injective rule).symm
      rw [anyFact]
      exact .unrestricted
    | _ => simp [CoreToFullSsa.prim] at hprim

theorem ScopedNumericFacts.commit_direct_observed
    {core : ssa.SsaProgram} {returns : Slice (alloc.vec.Vec witness.ValFact)}
    {f : ssa.SsaFunction} {program : Program} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {runtime : Runtime World} {before after : State World}
    {dsts operands : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId}
    {failure : Option ssa.BlockId} {table : alloc.vec.Vec witness.ValFact}
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some (.CallDirect dsts callee operands failure))
    (adjacent : after.frame.point.pc = site.pc base + 1)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc (dsts.val.map (slot code.entry.params.val)))
    (transfer : ReferenceTransfer runtime program before after (dsts.val.map (slot code.entry.params.val)))
    (known : ScopedNumericFacts code table.deref before.frame.point.pc before.frame.regs)
    (checked : LocalDefinitionFacts f core.literals.deref table.deref returns (.CallDirect dsts callee operands failure))
    (returned : ∀ {index id value}, dsts.val[index]? = some id →
      ReferenceValueInScope code id after.frame.point.pc →
      (operand code.entry.params.val id).read after.frame.regs = some value →
      NumericFactRepresentation f.val_types.val[id.val]? (directReturnFact returns callee.val index) value) :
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
    have runs : opt.facts.transfer_loop0 dsts returns (alloc.vec.Vec.new witness.ValFact)
        (UScalar.cast .Usize callee) 0#usize = ok outputs := by
      simpa only [opt.facts.transfer, lift, bind_ok] using transferred
    have eq := direct_return_facts runs computed
    rw [Option.getD_some, eq, BeamcProofs.Ssa.cast_usize]
    exact returned (ids ▸ destination) scope read

/-- Every successful sequential write at a checked source instruction
preserves `ScopedNumericFacts`. -/
theorem ScopedNumericFacts.commit_checked_instruction
    {core : ssa.SsaProgram} {fi : Usize} {returnRows : FactRows}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {site : Licm.SourcePoint f}
    {opcode : ssa.SsaInstr} {table : alloc.vec.Vec witness.ValFact}
    {runtime : Runtime World} {before after : State World}
    {initial : Process World} {args : List FullVal} {callers : List Continuation} {writes : List Nat}
    (member : f ∈ core.functions.val)
    (numericWf : FoldProgramNumericWf core)
    (verified : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (found : site.block.instrs.val[site.column]? = some opcode)
    (link : code.link = CoreToFullSsa.programLink (funIndex := none) core)
    (current : before.frame.point.pc = site.pc base) (adjacent : after.frame.point.pc = site.pc base + 1)
    (prior : ReachableReferenceRun code.cfg runtime program initial args callers before)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (transfer : ReferenceTransfer runtime program before after writes)
    (observed : ReferenceBuiltinTransition runtime program before after)
    (beforeReached : ProgramReachable runtime program before) (afterReached : ProgramReachable runtime program after)
    (known : ScopedNumericFacts code table.deref before.frame.point.pc before.frame.regs)
    (checked : LocalDefinitionFacts f core.literals.deref table.deref returnRows.deref opcode)
    (domain : ReferenceTransferInput code runtime fi core)
    (builtins : BifDestinationFacts code runtime fi)
    (returns : ∀ {dsts operands : alloc.vec.Vec ssa.ValId} {callee : ssa.FuncId}
      {failure : Option ssa.BlockId} {index : Nat} {dst : ssa.ValId} {value : FullVal},
      opcode = .CallDirect dsts callee operands failure → dsts.val[index]? = some dst →
      ReferenceValueInScope code dst after.frame.point.pc →
      (operand code.entry.params.val dst).read after.frame.regs = some value →
      NumericFactRepresentation f.val_types.val[dst.val]? (directReturnFact returnRows.deref callee.val index) value) :
    ScopedNumericFacts code table.deref after.frame.point.pc after.frame.regs := by
  have cont := reference_sequential_writes code found current adjacent edge
  subst writes
  have inModule := prior.run.functionRun.inModule
  have history := ReachableReferenceRun.take prior beforeReached transfer observed edge
  have types := numericWf.fn member
  obtain ⟨actual, _, lowered⟩ := code.instruction_at site.atRow found
  have useConstant (dst : ssa.ValId) (kind : CheckedConstantOpcode f dst opcode) :
      ScopedNumericFacts code table.deref after.frame.point.pc after.frame.regs := by
    obtain ⟨body, rfl⟩ : ∃ body : PrimBlock, actual = .prim body := by
      cases kind with
      | small _ =>
        cases actual with
        | ext _ => exact (CoreToFullSsa.instr_not_ext lowered).elim
        | prim body => exact ⟨body, rfl⟩
        | control _ => obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp lowered; cases h
      | atom | nil | tuple => cases Option.some.inj lowered; exact ⟨_, rfl⟩
      | literal =>
        cases actual with
        | ext _ => exact (CoreToFullSsa.instr_not_ext lowered).elim
        | prim body => exact ⟨body, rfl⟩
        | control _ =>
          simp only [CoreToFullSsa.instr] at lowered
          obtain ⟨ty, _, h⟩ := Option.bind_eq_some_iff.mp lowered
          cases ty <;> try solve | cases h
          obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h
          cases h2
      | float =>
        simp only [CoreToFullSsa.instr] at lowered
        split at lowered <;> first | solve | cases lowered | (cases Option.some.inj lowered; exact ⟨_, rfl⟩)
    exact fun {_ _} => known.commit_constant verified fits rows types found kind lowered link current adjacent
      inModule edge transfer
  have useNumeric (kind : CheckedNumericOpcode opcode) :
      ScopedNumericFacts code table.deref after.frame.point.pc after.frame.regs := by
    obtain ⟨body, rfl⟩ : ∃ body : PrimBlock, actual = .prim body := by
      cases kind with
      | compare eq _ _ _ =>
        cases eq <;> simp only [CoreToFullSsa.instr, Bool.false_eq_true, ite_true, ite_false] at lowered
        all_goals
          split at lowered
          · obtain ⟨_, _, shape⟩ := Option.map_eq_some_iff.mp lowered
            exact ⟨_, shape.symm⟩
          · cases lowered
      | divide rem _ _ _ _ =>
        obtain ⟨_, _, shape⟩ := reference_division_body (rem := rem) lowered
        exact ⟨_, shape⟩
      | arithmetic op _ _ _ _ =>
        obtain ⟨_, shape⟩ := reference_arithmetic_body (op := op) lowered
        exact ⟨_, shape⟩
    exact fun {_ _} => known.commit_numeric verified fits rows types.toFoldIntegerWf found kind lowered current
      adjacent inModule edge transfer
  have useConversion (dst src : ssa.ValId) (kind : CheckedConversionOpcode dst src opcode) :
      ScopedNumericFacts code table.deref after.frame.point.pc after.frame.regs := by
    obtain ⟨body, rfl⟩ : ∃ body : PrimBlock, actual = .prim body := by
      cases kind with
      | box => cases Option.some.inj lowered; exact ⟨_, rfl⟩
      | unbox _ => obtain ⟨_, _, shape⟩ := Option.bind_eq_some_iff.mp lowered; exact ⟨_, (Option.some.inj shape).symm⟩
    exact fun {_ _} => known.commit_conversion verified fits rows types.toFoldIntegerWf found kind lowered current
      adjacent inModule edge transfer
  have useUnknown (unrestricted : ∀ {outputs : alloc.vec.Vec witness.ValFact},
      opt.facts.transfer f core.literals.deref opcode table.deref returnRows.deref
        (alloc.vec.Vec.new witness.ValFact) = ok outputs → ∀ fact ∈ outputs.val, fact = .Any) :
      ScopedNumericFacts code table.deref after.frame.point.pc after.frame.regs :=
    fun {_ _} => known.commit_unknown rows found adjacent edge transfer (fun id dst => by
      rw [FactsCheckProofs.deref_val]
      exact checked_unknown_destination checked dst unrestricted)
  cases opcode with
  | ConstSmall dst number => exact fun {_ _} => useConstant dst (.small (domain.small site.atRow found))
  | ConstAtom dst atom => exact fun {_ _} => useConstant dst (.atom dst atom)
  | ConstNil dst => exact fun {_ _} => useConstant dst (.nil dst)
  | ConstLiteral dst id => exact fun {_ _} => useConstant dst (.literal dst id)
  | ConstFloatBits dst bits => exact fun {_ _} => useConstant dst (.float dst bits)
  | MakeTuple dst operands stack => exact fun {_ _} => useConstant dst (.tuple (domain.tupleFits site.atRow found))
  | BoxI64 dst src => exact fun {_ _} => useConversion dst src .box
  | UnboxI64 dst src fail => exact fun {_ _} => useConversion dst src (.unbox fail)
  | Add dst lhs rhs exit => exact fun {_ _} => useNumeric (.arithmetic .add dst lhs rhs exit)
  | Sub dst lhs rhs exit => exact fun {_ _} => useNumeric (.arithmetic .sub dst lhs rhs exit)
  | Mul dst lhs rhs exit => exact fun {_ _} => useNumeric (.arithmetic .mul dst lhs rhs exit)
  | IntDiv dst lhs rhs exit => exact fun {_ _} => useNumeric (.divide false dst lhs rhs exit)
  | IntRem dst lhs rhs exit => exact fun {_ _} => useNumeric (.divide true dst lhs rhs exit)
  | CmpEq dst lhs rhs => exact fun {_ _} => useNumeric (.compare true dst lhs rhs)
  | CmpLt dst lhs rhs => exact fun {_ _} => useNumeric (.compare false dst lhs rhs)
  | CallDirect destinations callee operands fail =>
    exact fun {_ _} => known.commit_direct_observed rows found adjacent edge transfer checked
      (fun destination scope read => returns rfl destination scope read)
  | Prim dsts op operands fail =>
    cases actual with
    | ext _ => exact (CoreToFullSsa.instr_not_ext lowered).elim
    | prim body =>
      exact fun {_ _} => known.commit_generic_primitive verified fits rows types found lowered current adjacent
        inModule edge transfer checked
    | control term =>
      cases op <;> try solve
        | simp only [CoreToFullSsa.instr] at lowered
          obtain ⟨_, _, continuation⟩ := Option.bind_eq_some_iff.mp lowered
          obtain ⟨_, _, impossible⟩ := Option.bind_eq_some_iff.mp continuation
          cases impossible
      case Bif intrinsic m n =>
        exact fun {_ _} => known.commit_builtin member numericWf.builtinSlots rows found adjacent edge transfer
          afterReached history checked builtins
  | _ =>
    refine fun {_ _} scope read => useUnknown ?_ scope read
    intro outputs inferred fact member
    simp only [opt.facts.transfer, bind_eq_ok] at inferred
    first
    | obtain ⟨one, step, appended⟩ := inferred
      rw [push_ok _ _ _ appended, push_ok _ _ _ step] at member
      simpa using member
    | rw [push_ok _ _ _ inferred] at member
      exact List.mem_singleton.mp member
    | cases Result.ok_injective inferred
      cases member

end BeamcProofs.Opt.FullPassSound.Fold
