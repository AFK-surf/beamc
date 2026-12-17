import BeamcProofs.Opt.FullPassSound.Shared.ReferenceTables
import BeamcProofs.Opt.FullPassSound.Gvn.OperandLayout

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (Link operand slot)
open BeamcProofs.Ssa (bind_eq_ok edgeOf termTargets)

local elab "coreHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

local elab "layoutHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.FullPassSound.Layout
  let namespaceName := `BeamcProofs.Opt.FullPassSound
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (namespaceName.append helper.getId))

open Lean Elab Tactic in
local elab "simpPrivate" mod:ident ns:ident helper:ident : tactic => do
  let decl := mkIdent (Lean.mkPrivateNameCore mod.getId (ns.getId.append helper.getId))
  evalTactic (← `(tactic| simp (config := {failIfUnchanged := false}) only [$decl:ident]))

open Lean Elab Tactic in
local elab "simpCoreAt" helper:ident hyp:ident : tactic => do
  let mod := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore mod (mod.append helper.getId))
  evalTactic (← `(tactic| simp (config := {failIfUnchanged := false}) only [$decl:ident] at $hyp:ident))

private abbrev operationImpl := coreHelper% operation
private abbrev isI64Impl := coreHelper% isI64
private abbrev valueTypeImpl := coreHelper% valueType
private abbrev directCallImpl := coreHelper% directCall
private abbrev rewriteControlImpl := layoutHelper% rewriteControl
private abbrev rewriteEdgeImpl := layoutHelper% rewriteEdge

private abbrev aliasesOperand (entry : List ssa.ValId) (aliases : Slice ssa.ValId) :=
  rewriteReferenceOperand entry aliases

private theorem rewrite_ordinary_operation (entry : List ssa.ValId)
    (read : Operand → Operand) (op : Prim) (dst : ssa.ValId) (args : List Operand)
    (fail : Option Nat) :
    rewriteBlock id read (operationImpl entry op dst args fail) =
      operationImpl entry op dst (args.map read) fail := by
  cases fail <;> rfl

private theorem map_option_bind (p : Option α) (k : α → Option β) (f : β → γ) :
    (do let value ← p; k value : Option β).map f =
      (do let value ← p; (k value).map f : Option γ) := by
  cases p <;> rfl

private theorem option_bind_none (k : α → Option β) : (do let a ← none; k a : Option β) = none := rfl

private theorem option_bind_some (a : α) (k : α → Option β) : (do let b ← some a; k b : Option β) = k a := rfl

private theorem option_pure (value : α) : (pure value : Option α) = some value := rfl

private theorem rewrite_primitive (body : PrimBlock) (read : Operand → Operand) :
    rewriteBlock id read (.prim body) = .prim { body with args := body.args.map read } := by
  cases body with
  | mk op args writes failure =>
    cases failure <;> rfl

private theorem rewrite_control (body : Term) (read : Operand → Operand) :
    rewriteBlock id read (.control body) = .control (rewriteControlImpl id read body) := rfl

private theorem direct_call_substitution (f : ssa.SsaFunction) (entry : List ssa.ValId)
    (link : Link) (idFn : ssa.FuncId) (mode : CallMode) {aliases : Slice ssa.ValId}
    {args changed : Slice ssa.ValId} (rewrote : opt.ir.r_all args aliases = ok changed) :
    directCallImpl f.mod_atom.val entry link idFn changed.val mode =
      (directCallImpl f.mod_atom.val entry link idFn args.val mode).map
        (rewriteControlImpl id (aliasesOperand entry aliases)) := by
  have reads := production_reference_operand_list (entry := entry) rewrote
  have count : changed.val.length = args.val.length := by
    rw [production_operand_list_replacement rewrote, List.length_map]
  unfold directCallImpl
  simpPrivate BeamcProofs.Opt.Extracted.CoreToFullSsa BeamcProofs.Opt.Extracted.CoreToFullSsa directCall
  rw [count]
  cases calleeAt : link.callee idFn with
  | none => rfl
  | some pair =>
    obtain ⟨callee, pc⟩ := pair
    let returnsMatch := match mode with
      | .keep _ => callee.ret_types.val.length == 1
      | .keepMany dsts => callee.ret_types.val.length == dsts.length
      | .tail => true
    let lower (operands : List Operand) : Option Term :=
      if callee.param_types.val.length ≠ args.val.length then none
      else if !returnsMatch then none
      else match callee.conv with
        | .Boxed =>
          if callee.mod_atom.val = f.mod_atom.val then some (.callDirect pc operands mode)
          else if link.exportId callee.mod_atom.val callee.fun_atom.val args.val.length = some idFn then
            some (.callImport callee.mod_atom.val callee.fun_atom.val operands mode)
          else none
        | .UnboxedWorker =>
          if callee.mod_atom.val ≠ f.mod_atom.val then none
          else do
            let params ← callee.param_types.val.mapM (coreHelper% callRep)
            return .callWorker pc params operands mode
    change lower (changed.val.map (operand entry)) =
      (lower (args.val.map (operand entry))).map (rewriteControlImpl id (aliasesOperand entry aliases))
    unfold lower
    cases callee.conv <;> dsimp only <;> split_ifs
    all_goals try rfl
    · change some (Term.callDirect pc (changed.val.map (operand entry)) mode) =
        some (Term.callDirect pc ((args.val.map (operand entry)).map (aliasesOperand entry aliases)) mode)
      rw [reads]
    · change some (Term.callImport _ _ (changed.val.map (operand entry)) mode) =
        some (Term.callImport _ _ ((args.val.map (operand entry)).map (aliasesOperand entry aliases)) mode)
      rw [reads]
    · cases checked : callee.param_types.val.mapM (coreHelper% callRep) with
      | none => simp only [option_bind_none, Option.map_none]
      | some reps =>
        simp only [option_bind_some, option_pure]
        change some (Term.callWorker pc reps (changed.val.map (operand entry)) mode) =
          some (Term.callWorker pc reps ((args.val.map (operand entry)).map (aliasesOperand entry aliases)) mode)
        rw [reads]

/-- CoreSSA result and operand types actually consulted by the reference bridge. -/
def referenceTypeReads : ssa.SsaInstr → List ssa.ValId
  | .ConstSmall dst _ | .ConstLiteral dst _ | .ConstFloatBits dst _ => [dst]
  | .Add dst _ _ _ | .Sub dst _ _ _ | .Mul dst _ _ _ => [dst]
  | .IntDiv dst lhs rhs _ | .IntRem dst lhs rhs _ => [dst, lhs, rhs]
  | .CmpEq dst lhs rhs | .CmpLt dst lhs rhs => [dst, lhs, rhs]
  -- A Boolean primitive's representation follows its destination type (`resultRep`).
  | .Prim dsts op _ _ => if (Extracted.CoreToFullSsa.prim op).isSome then dsts.val else []
  | _ => []

/-- Concrete operand retargeting commutes with reference instruction
lowering, including the checks on operand representations. -/
theorem lower_instruction_substitution_for_reads {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {aliases : Slice ssa.ValId}
    {source rewritten : ssa.SsaInstr}
    (rewrite : opt.ir.instr_subst_uses source aliases = ok rewritten)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old aliases = ok new → old ∈ referenceTypeReads source →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?) :
    Extracted.CoreToFullSsa.instr f base entry rewritten link =
      (Extracted.CoreToFullSsa.instr f base entry source link).map
        (rewriteBlock id (aliasesOperand entry aliases)) := by
  have one {old new : ssa.ValId} (changeOperand : opt.ir.r old aliases = ok new) :
      aliasesOperand entry aliases (operand entry old) = operand entry new :=
    production_reference_operand changeOperand
  have many {old new : Slice ssa.ValId} (changeOperands : opt.ir.r_all old aliases = ok new) :
      (old.val.map (operand entry)).map (aliasesOperand entry aliases) = new.val.map (operand entry) :=
    production_reference_operand_list changeOperands
  have valueType {old new : ssa.ValId} (changed : opt.ir.r old aliases = ok new)
      (used : old ∈ referenceTypeReads source) : valueTypeImpl f new = valueTypeImpl f old :=
    (typed changed used).symm
  have rawType {old new : ssa.ValId} (changed : opt.ir.r old aliases = ok new)
      (used : old ∈ referenceTypeReads source) :
      isI64Impl f new = isI64Impl f old := by
    change (match valueTypeImpl f new with | some .I64 => true | _ => false) =
      (match valueTypeImpl f old with | some .I64 => true | _ => false)
    rw [valueType changed used]
  cases source <;>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
  case' RecvWait timeout destination =>
    cases timeout <;> simp only [bind_eq_ok] at rewrite
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  case' Prim _ _ _ exit => cases exit
  all_goals
    repeat' first
      | obtain ⟨_, changed, rewrite⟩ := rewrite
        first
        | have retargeted := one changed
          have kind := rawType changed
          have value := valueType changed
        | have retargeted := many changed
          have width := congrArg List.length (production_operand_list_replacement changed)
          simp only [List.length_map] at width
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
    cases Result.ok_injective rewrite
  case' CallDirect dst callee args exit changedArgs =>
    cases exit with
    | none =>
      change (directCallImpl f.mod_atom.val entry link callee changedArgs.val
          (.keepMany (dst.val.map (slot entry)))).map Block.control = _
      rw [direct_call_substitution _ _ _ _ _ (by assumption)]
      change ((directCallImpl f.mod_atom.val entry link callee args.slice.val
        (.keepMany (dst.val.map (slot entry)))).map _).map _ =
        ((directCallImpl f.mod_atom.val entry link callee args.slice.val
          (.keepMany (dst.val.map (slot entry)))).map Block.control).map _
      cases directCallImpl f.mod_atom.val entry link callee args.slice.val
        (.keepMany (dst.val.map (slot entry))) <;> rfl
    | some _ => rfl
  all_goals try rfl
  all_goals simp only [Extracted.CoreToFullSsa.instr]
  all_goals simp_all (config := {failIfUnchanged := false}) only [referenceTypeReads, List.mem_cons,
    List.not_mem_nil, or_false, true_or, or_true, eq_self, true_implies]
  all_goals
    simpPrivate BeamcProofs.Opt.Extracted.CoreToFullSsa BeamcProofs.Opt.Extracted.CoreToFullSsa arith
    simpPrivate BeamcProofs.Opt.Extracted.CoreToFullSsa BeamcProofs.Opt.Extracted.CoreToFullSsa divide
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [
      map_option_bind, option_pure, Option.map_some, rewrite_ordinary_operation,
      rewrite_primitive, rewrite_control, List.map_cons, List.map_nil,
      alloc.vec.Vec.val]
  all_goals
    simpPrivate BeamcProofs.Opt.FullPassSound.Layout BeamcProofs.Opt.FullPassSound rewriteControl
  all_goals try rfl
  all_goals simp_all (config := {failIfUnchanged := false}) only []
  case' ConstLiteral.refl dst literal =>
    apply congrArg (fun (cont : ssa.ValType → Option Block) => (do let ty ← valueTypeImpl f dst; cont ty : Option Block))
    funext ty
    cases ty <;> try rfl
    rw [map_option_bind]
    rfl
  case' MakeFun.refl dst fn args replaced =>
    apply congrArg (fun (cont : (ssa.SsaFunction × Nat) → Option Block) => (do let named ← link.callee fn; cont named : Option Block))
    funext named
    apply congrArg (fun (cont : LocalFunEntry → Option Block) => (do let closure ← link.funs named.1.mod_atom.val (link.closureKey named.1.mod_atom.val fn.val); cont closure : Option Block))
    funext closure
    let op := Prim.makeFun (.local named.1.mod_atom.val (link.closureKey named.1.mod_atom.val fn.val) closure.signature.arity)
    change (if closure.signature.captures = args.slice.val.length then
        some (operationImpl entry op dst (replaced.val.map (operand entry)) none) else none) =
      (if closure.signature.captures = args.slice.val.length then
        some (operationImpl entry op dst (args.slice.val.map (operand entry)) none)
        else none).map (rewriteBlock id (aliasesOperand entry aliases))
    split_ifs
    · simp_all only [Option.map_some, rewrite_ordinary_operation]
    · rfl
  all_goals
    repeat' first
      | split <;> simp_all (config := {failIfUnchanged := false}) only [
          map_option_bind, Option.map_some, Option.map_none, rewrite_ordinary_operation,
          rewrite_primitive, rewrite_control, List.map_cons, List.map_nil, aliasesOperand, rewriteReferenceOperand]
  all_goals
    simpPrivate BeamcProofs.Opt.FullPassSound.Layout BeamcProofs.Opt.FullPassSound rewriteControl
  all_goals simp_all (config := {failIfUnchanged := false}) only []
  all_goals
    generalize Extracted.CoreToFullSsa.intComparison _ (valueTypeImpl _ _) = selected
    cases selected <;> simp_all (config := {failIfUnchanged := false}) only [Option.map_some,
      Option.map_none, rewrite_ordinary_operation, List.map_cons, List.map_nil, rewriteReferenceOperand]


theorem lower_instruction_substitution {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {aliases : Slice ssa.ValId}
    {source rewritten : ssa.SsaInstr}
    (rewrite : opt.ir.instr_subst_uses source aliases = ok rewritten)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old aliases = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?) :
    Extracted.CoreToFullSsa.instr f base entry rewritten link =
      (Extracted.CoreToFullSsa.instr f base entry source link).map
        (rewriteBlock id (aliasesOperand entry aliases)) :=
  lower_instruction_substitution_for_reads rewrite (fun changed _ => typed changed)

private theorem bind_option_map (value : Option α) (f : α → β) (cont : β → Option γ) :
    (do let a ← value.map f; cont a : Option γ) =
      (do let a ← value; cont (f a) : Option γ) := by
  cases value <;> rfl


private theorem zip_slots (entry : List ssa.ValId) (destinations arguments : List ssa.ValId) :
    (destinations.zip arguments).map (fun (dst, arg) => (slot entry dst, operand entry arg)) =
      (destinations.map (slot entry)).zip (arguments.map (operand entry)) := by
  induction destinations generalizing arguments with
  | nil => rfl
  | cons dst rest ih =>
    cases arguments with
    | nil => rfl
    | cons arg remaining => simp only [List.zip_cons_cons, List.map_cons, ih]

private theorem zip_read (destinations : List Nat) (arguments : List Operand) (read : Operand → Operand) :
    (destinations.zip arguments).map (fun (dst, arg) => (dst, read arg)) =
      destinations.zip (arguments.map read) := by
  induction destinations generalizing arguments with
  | nil => rfl
  | cons dst rest ih =>
    cases arguments with
    | nil => rfl
    | cons arg remaining => simp only [List.zip_cons_cons, List.map_cons, ih]

private theorem lower_edge_substitution {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {aliases : Slice ssa.ValId} {target : ssa.BlockId}
    {source edited : Slice ssa.ValId} (rewrite : opt.ir.r_all source aliases = ok edited) :
    Extracted.CoreToFullSsa.edge f base entry target edited.val =
      (Extracted.CoreToFullSsa.edge f base entry target source.val).map
        (rewriteEdgeImpl id (aliasesOperand entry aliases)) := by
  have reads := production_reference_operand_list (entry := entry) rewrite
  have width : edited.val.length = source.val.length := by
    rw [production_operand_list_replacement rewrite, List.length_map]
  unfold Extracted.CoreToFullSsa.edge
  cases f.blocks.val[target.val]? with
  | none => rfl
  | some block =>
    simp only [option_bind_some, width, option_pure]
    split <;> try rfl
    change some (Edge.mk _
      ((block.params.val.zip edited.val).map (fun (dst, arg) => (slot entry dst, operand entry arg)))) =
      some (Edge.mk _
        (((block.params.val.zip source.val).map (fun (dst, arg) => (slot entry dst, operand entry arg))).map
          (fun (dst, arg) => (dst, aliasesOperand entry aliases arg))))
    simp only [zip_slots, zip_read, reads, id_eq]

private theorem lower_terminator_substitution_term {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {localEntry : ssa.FuncId → Option Nat} {link : Link}
    {aliases : Slice ssa.ValId} {source rewritten : ssa.SsaTerm}
    (rewrite : opt.ir.term_subst_uses source aliases = ok rewritten) :
    Extracted.CoreToFullSsa.term f base entry localEntry rewritten link =
      (Extracted.CoreToFullSsa.term f base entry localEntry source link).map
        (rewriteControlImpl id (aliasesOperand entry aliases)) := by
  cases source <;>
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at rewrite
  all_goals
    repeat' first
      | obtain ⟨_, changed, rewrite⟩ := rewrite
        try first
        | have retargeted := production_reference_operand (entry := entry) changed
        | have retargeted := production_reference_operand_list (entry := entry) changed
          have edge := @lower_edge_substitution f base entry aliases
          have rewroteEdge (target : ssa.BlockId) := edge (target := target) changed
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at rewrite
        rw [bind_eq_ok] at rewrite
    cases Result.ok_injective rewrite
  all_goals try rfl
  case' TailCallDirect.refl callee args replacement =>
    change (match link.callee callee with
      | some _ => directCallImpl f.mod_atom.val entry link callee replacement.val .tail
      | none => (localEntry callee).map (fun pc => .callDirect pc (replacement.val.map (operand entry)) .tail)) =
      (match link.callee callee with
      | some _ => directCallImpl f.mod_atom.val entry link callee args.slice.val .tail
      | none => (localEntry callee).map (fun pc => .callDirect pc (args.slice.val.map (operand entry)) .tail)).map
        (rewriteControlImpl id (aliasesOperand entry aliases))
    cases link.callee callee
    · cases localEntry callee
      · rfl
      · change some (Term.callDirect _ (replacement.val.map (operand entry)) .tail) =
          some (Term.callDirect _ ((args.slice.val.map (operand entry)).map (aliasesOperand entry aliases)) .tail)
        simp_all only [id_eq]
    · exact direct_call_substitution _ _ _ _ _ (by assumption)
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [Extracted.CoreToFullSsa.term,
      alloc.vec.Vec.val, map_option_bind, option_pure, Option.map_some]
  all_goals
    simpPrivate BeamcProofs.Opt.FullPassSound.Layout BeamcProofs.Opt.FullPassSound rewriteControl
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [aliasesOperand, rewriteReferenceOperand,
      bind_option_map, rewriteEdgeImpl]

/-- Reference terminators commute with the extracted rewrite, preserving the
destination slots at each branch and writing only the original ABI results. -/
theorem lower_terminator_substitution {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {aliases : Slice ssa.ValId}
    {source rewritten : ssa.SsaTerm} (rewrite : opt.ir.term_subst_uses source aliases = ok rewritten) :
    (Extracted.CoreToFullSsa.term f base entry localEntry rewritten link).map Block.control =
      ((Extracted.CoreToFullSsa.term f base entry localEntry source link).map Block.control).map
        (rewriteBlock id (rewriteReferenceOperand entry aliases)) := by
  rw [lower_terminator_substitution_term rewrite]
  cases Extracted.CoreToFullSsa.term f base entry localEntry source link <;> rfl

abbrev referenceContinuation := coreHelper% continuation
private abbrev blockPc := Extracted.CoreToFullSsa.blockPc

/-- The reference metadata used by retained instructions and by tail calls.
Normal-edge parameter bindings are handled by the pass that changes them. -/
structure ReferenceLinkRelocation (layout : PcLayout) (source target : ssa.SsaFunction)
    (link targetLink : Link) : Prop where
  moduleAtom : target.mod_atom = source.mod_atom
  callees : ∀ id : ssa.FuncId, LinkedCallee layout (link.callee id) (targetLink.callee id)
  exports : targetLink.exportId = link.exportId
  closures : funSignatures targetLink.funs = funSignatures link.funs
  literals : targetLink.literal = link.literal
  /-- Both links key closures alike (`Link.funIndex`). -/
  funIndex : targetLink.funIndex = link.funIndex := by rfl

/-- The concrete data read by reference lowering at one relocated function.
This is a relation on linker tables and CoreSSA headers. -/
structure ReferenceRelocation (layout : PcLayout) (source target : ssa.SsaFunction)
    (base relocated : Nat) (link targetLink : Link) : Prop where
  moduleAtom : target.mod_atom = source.mod_atom
  valueTypes : target.val_types = source.val_types
  blockParams : ∀ row : Nat,
    (target.blocks.val[row]?).map ssa.SsaBlock.params =
      (source.blocks.val[row]?).map ssa.SsaBlock.params
  blockLocation : ∀ row : Nat, row < source.blocks.val.length →
    blockPc target relocated row = layout source.mod_atom.val (blockPc source base row)
  callees : ∀ id : ssa.FuncId, LinkedCallee layout (link.callee id) (targetLink.callee id)
  exports : targetLink.exportId = link.exportId
  closures : funSignatures targetLink.funs = funSignatures link.funs
  literals : targetLink.literal = link.literal
  /-- Both links key closures alike (`Link.funIndex`). -/
  funIndex : targetLink.funIndex = link.funIndex := by rfl

theorem ReferenceRelocation.linkRelocation {layout : PcLayout} {source target : ssa.SsaFunction}
    {base relocated : Nat} {link targetLink : Link}
    (moved : ReferenceRelocation layout source target base relocated link targetLink) :
    ReferenceLinkRelocation layout source target link targetLink :=
  ⟨moved.moduleAtom, moved.callees, moved.exports, moved.closures, moved.literals, moved.funIndex⟩

private theorem referenceRelocatedEdge (layout : PcLayout) {source target : ssa.SsaFunction}
    {base relocated : Nat}
    (blockParams : ∀ row : Nat,
      (target.blocks.val[row]?).map ssa.SsaBlock.params =
        (source.blocks.val[row]?).map ssa.SsaBlock.params)
    (blockLocation : ∀ row : Nat, row < source.blocks.val.length →
      blockPc target relocated row = layout source.mod_atom.val (blockPc source base row))
    (entry : List ssa.ValId) (destination : ssa.BlockId) (args : List ssa.ValId) :
    Extracted.CoreToFullSsa.edge target relocated entry destination args =
      (Extracted.CoreToFullSsa.edge source base entry destination args).map
        (rewriteEdgeImpl (layout source.mod_atom.val) id) := by
  have params := blockParams destination.val
  unfold Extracted.CoreToFullSsa.edge
  cases found : source.blocks.val[destination.val]? with
  | none =>
    cases other : target.blocks.val[destination.val]? with
    | none => rfl
    | some _ => simp [other, found] at params
  | some original =>
    cases other : target.blocks.val[destination.val]? with
    | none => simp [other, found] at params
    | some updated =>
      have same : updated.params = original.params := by simpa [other, found] using params
      have pc := blockLocation destination.val (List.getElem?_eq_some_iff.mp found).1
      simp only [option_bind_some, same, pc, option_pure]
      split <;> try rfl
      change _ = some (Edge.mk _ (((original.params.val.zip args).map fun (dst, arg) =>
        (slot entry dst, operand entry arg)).map fun (dst, arg) => (dst, id arg)))
      have unchanged (pairs : List (Nat × Operand)) : pairs.map (fun pair => pair) = pairs :=
        List.map_id pairs
      simp only [id_eq, Prod.eta, unchanged]

/-- Relocate failure continuations using their exact block parameter lists. -/
theorem referenceRelocatedContinuation (layout : PcLayout) {source target : ssa.SsaFunction}
    {base relocated : Nat}
    (blockParams : ∀ row : Nat,
      (target.blocks.val[row]?).map ssa.SsaBlock.params =
        (source.blocks.val[row]?).map ssa.SsaBlock.params)
    (blockLocation : ∀ row : Nat, row < source.blocks.val.length →
      blockPc target relocated row = layout source.mod_atom.val (blockPc source base row))
    (destination : Option ssa.BlockId) :
    referenceContinuation target relocated destination =
      (referenceContinuation source base destination).map (Option.map (layout source.mod_atom.val)) := by
  cases destination with
  | none => rfl
  | some row =>
    unfold referenceContinuation
    simpPrivate BeamcProofs.Opt.Extracted.CoreToFullSsa BeamcProofs.Opt.Extracted.CoreToFullSsa continuation
    have params := blockParams row.val
    cases found : source.blocks.val[row.val]? with
    | none =>
      cases other : target.blocks.val[row.val]? with
      | none => rfl
      | some _ => simp [other, found] at params
    | some original =>
      cases other : target.blocks.val[row.val]? with
      | none => simp [other, found] at params
      | some updated =>
        have same : updated.params = original.params := by simpa [other, found] using params
        have pc := blockLocation row.val (List.getElem?_eq_some_iff.mp found).1
        simp only [option_bind_some, same, pc]
        split <;> rfl

private theorem ReferenceLinkRelocation.direct_call {layout : PcLayout} {source target : ssa.SsaFunction}
    {link newLink : Link}
    (moved : ReferenceLinkRelocation layout source target link newLink)
    (entry : List ssa.ValId) (idFn : ssa.FuncId) (args : List ssa.ValId) (mode : CallMode) :
    directCallImpl target.mod_atom.val entry newLink idFn args mode =
      (directCallImpl source.mod_atom.val entry link idFn args mode).map
        (rewriteControlImpl (layout source.mod_atom.val) id) := by
  have callee := moved.callees idFn
  unfold directCallImpl
  simpPrivate BeamcProofs.Opt.Extracted.CoreToFullSsa BeamcProofs.Opt.Extracted.CoreToFullSsa directCall
  generalize link.callee idFn = beforeLookup at callee ⊢
  generalize newLink.callee idFn = afterLookup at callee ⊢
  cases callee with
  | absent => rfl
  | @present original optimized before after modAtom funAtom conv params results entryPc =>
    simp only [option_bind_some, moved.moduleAtom, modAtom, funAtom, conv, params, results,
      moved.exports, entryPc]
    cases original.conv <;> dsimp only <;> split_ifs
    all_goals try rfl
    · rename_i sameModule
      change some (Term.callDirect (layout original.mod_atom.val before) _ mode) =
        some (Term.callDirect (layout source.mod_atom.val before) ((args.map (operand entry)).map id) mode)
      simp [sameModule]
    · change some (Term.callImport _ _ (args.map (operand entry)) mode) =
        some (Term.callImport _ _ ((args.map (operand entry)).map id) mode)
      simp
    · rename_i sameModule
      cases original.param_types.val.mapM (coreHelper% callRep) with
      | none => rfl
      | some reps =>
        have same : original.mod_atom.val = source.mod_atom.val := not_not.mp sameModule
        change some (Term.callWorker (layout original.mod_atom.val before) reps _ mode) =
          some (Term.callWorker (layout source.mod_atom.val before) reps ((args.map (operand entry)).map id) mode)
        simp [same]


private theorem relocate_operation (pc : Nat → Nat) (entry : List ssa.ValId)
    (op : Prim) (dst : ssa.ValId) (args : List Operand) (fail : Option Nat) :
    rewriteBlock pc id (operationImpl entry op dst args fail) =
      operationImpl entry op dst args (fail.map pc) := by
  change (Block.prim ⟨op, args.map id, [slot entry dst], fail.map pc⟩) =
    .prim ⟨op, args, [slot entry dst], fail.map pc⟩
  rw [List.map_id]

private theorem relocate_prim (pc : Nat → Nat) (body : PrimBlock) :
    rewriteBlock pc id (.prim body) = .prim { body with failBlock := body.failBlock.map pc } := by
  cases body
  simp [rewriteBlock]

private theorem ReferenceLinkRelocation.make_fun {layout : PcLayout} {source target : ssa.SsaFunction}
    {base relocated : Nat} {link newLink : Link}
    (moved : ReferenceLinkRelocation layout source target link newLink)
    (entry : List ssa.ValId) (dst : ssa.ValId) (idFn : ssa.FuncId) (free : alloc.vec.Vec ssa.ValId) :
    Extracted.CoreToFullSsa.instr target relocated entry (.MakeFun dst idFn free) newLink =
      (Extracted.CoreToFullSsa.instr source base entry (.MakeFun dst idFn free) link).map
        (rewriteBlock (layout source.mod_atom.val) id) := by
  have callee := moved.callees idFn
  simp only [Extracted.CoreToFullSsa.instr]
  have hck : newLink.closureKey = link.closureKey := by
    funext m i; simp only [Extracted.CoreToFullSsa.Link.closureKey, moved.funIndex]
  rw [hck]
  generalize link.callee idFn = beforeLookup at callee ⊢
  generalize newLink.callee idFn = afterLookup at callee ⊢
  cases callee with
  | absent => rfl
  | @present original optimized before after modAtom _ _ _ _ _ =>
    have signature := congrFun (congrFun moved.closures original.mod_atom.val) (link.closureKey original.mod_atom.val idFn.val)
    unfold funSignatures at signature
    simp only [option_bind_some, modAtom]
    cases earlier : link.funs original.mod_atom.val (link.closureKey original.mod_atom.val idFn.val) with
    | none =>
      cases later : newLink.funs original.mod_atom.val (link.closureKey original.mod_atom.val idFn.val) with
      | none => rfl
      | some _ => simp [earlier, later] at signature
    | some first =>
      cases later : newLink.funs original.mod_atom.val (link.closureKey original.mod_atom.val idFn.val) with
      | none => simp [earlier, later] at signature
      | some second =>
        have same : second.signature = first.signature := by simpa [earlier, later] using signature
        simp only [option_bind_some, same]
        split
        · simp only [Option.map_some, relocate_operation, Option.map_none]
        · rfl

/-- Change the selected side destination, preserving the opcode and operands. -/
def mapInstructionExits (move : ssa.BlockId → ssa.BlockId) : ssa.SsaInstr → ssa.SsaInstr
  | .UnboxI64 d s exit => .UnboxI64 d s (move exit)
  | .Add d a b exit => .Add d a b (exit.map move)
  | .Sub d a b exit => .Sub d a b (exit.map move)
  | .Mul d a b exit => .Mul d a b (exit.map move)
  | .IntDiv d a b exit => .IntDiv d a b (move exit)
  | .IntRem d a b exit => .IntRem d a b (move exit)
  | .CallDirect ds id args exit => .CallDirect ds id args (exit.map move)
  | .CallBif d m n args exit => .CallBif d m n args (exit.map move)
  | .CallApply d m n args exit => .CallApply d m n args (exit.map move)
  | .CallFun d id args exit => .CallFun d id args (exit.map move)
  | .RecvWait t exit => .RecvWait t (exit.map move)
  | .Prim ds op args exit => .Prim ds op args (exit.map move)
  | i => i

private theorem mapInstructionExits_id (instruction : ssa.SsaInstr) :
    mapInstructionExits id instruction = instruction := by
  cases instruction <;> simp [mapInstructionExits]

/-- Relocate ordinary instructions with distinct maps for call entries and failure continuations. -/
def rewriteInstructionExits (callPc sidePc : Nat → Nat) : Block → Block
  | .prim body => rewriteBlock sidePc id (.prim body)
  | .control term => rewriteBlock callPc id (.control term)
  | .ext body => rewriteBlock callPc id (.ext body)

theorem rewriteInstructionExits_same (pc : Nat → Nat) :
    rewriteInstructionExits pc pc = rewriteBlock pc id := by
  funext block
  cases block <;> rfl

private theorem rewriteInstructionExits_operation (callPc sidePc : Nat → Nat)
    (entry : List ssa.ValId) (op : Prim) (dst : ssa.ValId) (args : List Operand) (exit : Option Nat) :
    rewriteInstructionExits callPc sidePc (operationImpl entry op dst args exit) =
      operationImpl entry op dst args (exit.map sidePc) :=
  relocate_operation sidePc entry op dst args exit

private theorem rewriteInstructionExits_prim (callPc sidePc : Nat → Nat) (prim : PrimBlock) :
    rewriteInstructionExits callPc sidePc (.prim prim) =
      .prim { prim with failBlock := prim.failBlock.map sidePc } :=
  relocate_prim sidePc prim

private theorem rewriteInstructionExits_control (callPc sidePc : Nat → Nat) (control : Term) :
    rewriteInstructionExits callPc sidePc (.control control) =
      .control (rewriteControlImpl callPc id control) := rfl

private theorem rewriteInstructionExits_make_fun (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (dst : ssa.ValId) (idFn : ssa.FuncId) (free : alloc.vec.Vec ssa.ValId)
    (link : Link) (callPc sidePc : Nat → Nat) :
    (Extracted.CoreToFullSsa.instr f base entry (.MakeFun dst idFn free) link).map
        (rewriteInstructionExits callPc sidePc) =
      (Extracted.CoreToFullSsa.instr f base entry (.MakeFun dst idFn free) link).map
        (rewriteBlock callPc id) := by
  simp only [Extracted.CoreToFullSsa.instr]
  cases callee : link.callee idFn with
  | none => simp
  | some pair =>
    obtain ⟨original, pc⟩ := pair
    simp only [option_bind_some]
    cases ready : link.funs original.mod_atom.val (link.closureKey original.mod_atom.val idFn.val) with
    | none => simp
    | some found =>
      simp only [option_bind_some]
      split
      · simp only [Option.map_some, rewriteInstructionExits_operation, relocate_operation, Option.map_none]
      · rfl

/-- Reference instruction lowering preserves the linked operation while
relocating its failure continuation and any direct local callee. -/
theorem ReferenceLinkRelocation.instructionWithExits {layout : PcLayout} {source target : ssa.SsaFunction}
    {base relocated : Nat} {link newLink : Link}
    (moved : ReferenceLinkRelocation layout source target link newLink)
    (entry : List ssa.ValId) (instruction : ssa.SsaInstr)
    (moveExit : ssa.BlockId → ssa.BlockId) (sidePc : Nat → Nat)
    (types : ∀ id ∈ referenceTypeReads instruction,
      target.val_types.val[id.val]? = source.val_types.val[id.val]?)
    (sameExit : referenceContinuation target relocated ((edgeOf instruction).map moveExit) =
      (referenceContinuation source base (edgeOf instruction)).map (Option.map sidePc)) :
    Extracted.CoreToFullSsa.instr target relocated entry (mapInstructionExits moveExit instruction) newLink =
      (Extracted.CoreToFullSsa.instr source base entry instruction link).map
        (rewriteInstructionExits (layout source.mod_atom.val) sidePc) := by
  have typed (id : ssa.ValId) (read : id ∈ referenceTypeReads instruction) :
      valueTypeImpl target id = valueTypeImpl source id := types id read
  cases instruction
  case MakeFun dst fn free =>
    exact (moved.make_fun entry dst fn free).trans
      (rewriteInstructionExits_make_fun source base entry dst fn free link _ sidePc).symm
  case CallDirect dst fn arguments exit =>
    cases exit with
    | none =>
      change (directCallImpl target.mod_atom.val entry newLink fn arguments.val
        (.keepMany (dst.val.map (slot entry)))).map Block.control =
        ((directCallImpl source.mod_atom.val entry link fn arguments.val
          (.keepMany (dst.val.map (slot entry)))).map Block.control).map _
      rw [moved.direct_call]
      cases directCallImpl source.mod_atom.val entry link fn arguments.val
        (.keepMany (dst.val.map (slot entry))) <;> rfl
    | some _ => rfl
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  case' Prim dsts op _ exit =>
    rcases (show Extracted.CoreToFullSsa.prim op = none ∨
        ∀ p, Extracted.CoreToFullSsa.resultRep target dsts.val p =
          Extracted.CoreToFullSsa.resultRep source dsts.val p from by
      cases hp : Extracted.CoreToFullSsa.prim op
      · exact .inl rfl
      · exact .inr fun p => Extracted.CoreToFullSsa.resultRep_congr
          (fun d hd => types d (by simp [referenceTypeReads, hp, hd])) p) with hnone | hrep
    all_goals cases exit
  all_goals try rfl
  all_goals simp (config := {failIfUnchanged := false}) only [mapInstructionExits, Option.map_none]
  all_goals simp only [Extracted.CoreToFullSsa.instr]
  case' ConstSmall dst _ => have atDst := typed dst (by simp [referenceTypeReads])
  case' ConstLiteral dst _ => have atDst := typed dst (by simp [referenceTypeReads])
  case' ConstFloatBits dst _ => have atDst := typed dst (by simp [referenceTypeReads])
  case' Add dst _ _ _ => have atDst := typed dst (by simp [referenceTypeReads])
  case' Sub dst _ _ _ => have atDst := typed dst (by simp [referenceTypeReads])
  case' Mul dst _ _ _ => have atDst := typed dst (by simp [referenceTypeReads])
  case' IntDiv dst lhs rhs _ =>
    have atDst := typed dst (by simp [referenceTypeReads])
    have atLhs := typed lhs (by simp [referenceTypeReads])
    have atRhs := typed rhs (by simp [referenceTypeReads])
  case' IntRem dst lhs rhs _ =>
    have atDst := typed dst (by simp [referenceTypeReads])
    have atLhs := typed lhs (by simp [referenceTypeReads])
    have atRhs := typed rhs (by simp [referenceTypeReads])
  case' CmpEq dst lhs rhs =>
    have atDst := typed dst (by simp [referenceTypeReads])
    have atLhs := typed lhs (by simp [referenceTypeReads])
    have atRhs := typed rhs (by simp [referenceTypeReads])
  case' CmpLt dst lhs rhs =>
    have atDst := typed dst (by simp [referenceTypeReads])
    have atLhs := typed lhs (by simp [referenceTypeReads])
    have atRhs := typed rhs (by simp [referenceTypeReads])
  all_goals
    simpPrivate BeamcProofs.Opt.Extracted.CoreToFullSsa BeamcProofs.Opt.Extracted.CoreToFullSsa arith
    simpPrivate BeamcProofs.Opt.Extracted.CoreToFullSsa BeamcProofs.Opt.Extracted.CoreToFullSsa divide
    simpPrivate BeamcProofs.Opt.Extracted.CoreToFullSsa BeamcProofs.Opt.Extracted.CoreToFullSsa smallValue
    simpPrivate BeamcProofs.Opt.Extracted.CoreToFullSsa BeamcProofs.Opt.Extracted.CoreToFullSsa isI64
  all_goals simp (config := {failIfUnchanged := false}) only [edgeOf, Option.map_some, Option.map_none] at sameExit
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [moved.literals,
      map_option_bind, bind_option_map, option_pure, Option.map_some, rewriteInstructionExits_operation,
      rewriteInstructionExits_prim, rewriteInstructionExits_control]
  all_goals
    simpPrivate BeamcProofs.Opt.FullPassSound.Layout BeamcProofs.Opt.FullPassSound rewriteControl
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [List.map_id, id_eq]
  case' ConstLiteral =>
    apply congrArg (fun (cont : ssa.ValType → Option Block) =>
      (do let ty ← valueTypeImpl source _; cont ty : Option Block))
    funext ty
    cases ty <;> try rfl
    rw [map_option_bind]
    simp only [Option.map_some, rewriteInstructionExits_operation, Option.map_none]
  all_goals repeat' (split <;> simp_all (config := {failIfUnchanged := false}) only [
    map_option_bind, Option.map_some, Option.map_none, rewriteInstructionExits_operation,
    rewriteInstructionExits_prim, rewriteInstructionExits_control, Option.isNone_map])
  all_goals
    simpPrivate BeamcProofs.Opt.FullPassSound.Layout BeamcProofs.Opt.FullPassSound rewriteControl
  all_goals simp_all (config := {failIfUnchanged := false}) only [List.map_id]
  all_goals try rfl
  all_goals
    generalize Extracted.CoreToFullSsa.intComparison _ (valueTypeImpl _ _) = selected
    cases selected <;> simp (config := {failIfUnchanged := false}) only [Option.map_some,
      Option.map_none, rewriteInstructionExits_operation]

/-- Reference instruction lowering preserves the linked operation while
relocating its failure continuation and any direct local callee. -/
theorem ReferenceLinkRelocation.instructionWithTypes {layout : PcLayout} {source target : ssa.SsaFunction}
    {base relocated : Nat} {link newLink : Link}
    (moved : ReferenceLinkRelocation layout source target link newLink)
    (entry : List ssa.ValId) (instruction : ssa.SsaInstr)
    (moveExit : ssa.BlockId → ssa.BlockId)
    (types : ∀ id ∈ referenceTypeReads instruction,
      target.val_types.val[id.val]? = source.val_types.val[id.val]?)
    (sameExit : referenceContinuation target relocated ((edgeOf instruction).map moveExit) =
      (referenceContinuation source base (edgeOf instruction)).map (Option.map (layout source.mod_atom.val))) :
    Extracted.CoreToFullSsa.instr target relocated entry (mapInstructionExits moveExit instruction) newLink =
      (Extracted.CoreToFullSsa.instr source base entry instruction link).map
        (rewriteBlock (layout source.mod_atom.val) id) := by
  simpa only [rewriteInstructionExits_same] using
    moved.instructionWithExits entry instruction moveExit (layout source.mod_atom.val) types sameExit

theorem ReferenceLinkRelocation.instruction {layout : PcLayout} {source target : ssa.SsaFunction}
    {base relocated : Nat} {link newLink : Link}
    (moved : ReferenceLinkRelocation layout source target link newLink)
    (entry : List ssa.ValId) (instruction : ssa.SsaInstr)
    (types : target.val_types = source.val_types)
    (sameExit : referenceContinuation target relocated (edgeOf instruction) =
      (referenceContinuation source base (edgeOf instruction)).map (Option.map (layout source.mod_atom.val))) :
    Extracted.CoreToFullSsa.instr target relocated entry instruction newLink =
      (Extracted.CoreToFullSsa.instr source base entry instruction link).map
        (rewriteBlock (layout source.mod_atom.val) id) := by
  simpa only [mapInstructionExits_id] using moved.instructionWithTypes entry instruction id
    (fun _ _ => by rw [types]) (by simpa only [Option.map_id, id_eq] using sameExit)

theorem ReferenceRelocation.instruction {layout : PcLayout} {source target : ssa.SsaFunction}
    {base relocated : Nat} {link newLink : Link}
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (entry : List ssa.ValId) (instruction : ssa.SsaInstr) :
    Extracted.CoreToFullSsa.instr target relocated entry instruction newLink =
      (Extracted.CoreToFullSsa.instr source base entry instruction link).map
        (rewriteBlock (layout source.mod_atom.val) id) :=
  moved.linkRelocation.instruction entry instruction moved.valueTypes
    (referenceRelocatedContinuation layout moved.blockParams moved.blockLocation (edgeOf instruction))

/-- Only the ordinary branches read the destination's parameter row. -/
theorem ReferenceLinkRelocation.exit {layout : PcLayout} {source target : ssa.SsaFunction}
    {base relocated : Nat} {link newLink : Link}
    (moved : ReferenceLinkRelocation layout source target link newLink)
    (entry : List ssa.ValId) (term : ssa.SsaTerm) (noEdges : termTargets term = []) :
    (Extracted.CoreToFullSsa.term target relocated entry (fun _ => none) term newLink).map Block.control =
      ((Extracted.CoreToFullSsa.term source base entry (fun _ => none) term link).map Block.control).map
        (rewriteBlock (layout source.mod_atom.val) id) := by
  cases term <;> simp [termTargets] at noEdges
  case TailCallDirect idFn args =>
    have callee := moved.callees idFn
    simp only [Extracted.CoreToFullSsa.term]
    generalize link.callee idFn = beforeLookup at callee ⊢
    generalize newLink.callee idFn = afterLookup at callee ⊢
    cases callee with
    | absent => rfl
    | present _ _ _ _ _ _ =>
      change (directCallImpl target.mod_atom.val entry newLink idFn args.val .tail).map Block.control =
        ((directCallImpl source.mod_atom.val entry link idFn args.val .tail).map Block.control).map _
      rw [moved.direct_call]
      cases directCallImpl source.mod_atom.val entry link idFn args.val .tail <;> rfl
  all_goals try rfl
  all_goals
    simp only [Extracted.CoreToFullSsa.term, Option.map_some, rewriteBlock]
    simpPrivate BeamcProofs.Opt.FullPassSound.Layout BeamcProofs.Opt.FullPassSound rewriteControl
    simp

/-- A successfully lowered instruction has an existing continuation. -/
theorem successful_instruction_continuation {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {instruction : ssa.SsaInstr} {link : Link} {block : Block}
    (lowered : Extracted.CoreToFullSsa.instr f base entry instruction link = some block) :
    ∃ exit, referenceContinuation f base (edgeOf instruction) = some exit := by
  have bindPresent {α β : Type} {value : Option α} {next : α → Option β} {result : β}
      (ok : (do let a ← value; next a : Option β) = some result) :
      ∃ a, value = some a ∧ next a = some result := by
    cases value with
    | none => cases ok
    | some a => exact ⟨a, rfl, ok⟩
  cases instruction
  case' CallDirect _ _ _ edge => cases edge
  case' CallBif _ _ _ _ edge => cases edge
  case' CallApply _ _ _ _ edge => cases edge
  case' CallFun _ _ _ edge => cases edge
  case' Prim _ _ _ edge => cases edge
  all_goals try exact ⟨none, rfl⟩
  all_goals
    simp only [Extracted.CoreToFullSsa.instr, edgeOf] at lowered ⊢
    simpCoreAt arith lowered
    simpCoreAt divide lowered
  case' IntDiv => split at lowered
  case' IntRem => split at lowered
  all_goals
    first
    | contradiction
    | obtain ⟨exit, present, _⟩ := bindPresent lowered
      exact ⟨exit, present⟩
    | obtain ⟨_, _, next⟩ := bindPresent lowered
      obtain ⟨exit, present, _⟩ := bindPresent next
      exact ⟨exit, present⟩

/-- An ordinary reference block exit relocates its target while preserving
the original control operation and ABI. -/
theorem ReferenceLinkRelocation.terminator {layout : PcLayout} {source target : ssa.SsaFunction}
    {base relocated : Nat} {link newLink : Link}
    (moved : ReferenceLinkRelocation layout source target link newLink)
    (blockParams : ∀ row : Nat,
      (target.blocks.val[row]?).map ssa.SsaBlock.params =
        (source.blocks.val[row]?).map ssa.SsaBlock.params)
    (blockLocation : ∀ row : Nat, row < source.blocks.val.length →
      blockPc target relocated row = layout source.mod_atom.val (blockPc source base row))
    (entry : List ssa.ValId) (term : ssa.SsaTerm) :
    (Extracted.CoreToFullSsa.term target relocated entry (fun _ => none) term newLink).map Block.control =
      ((Extracted.CoreToFullSsa.term source base entry (fun _ => none) term link).map Block.control).map
        (rewriteBlock (layout source.mod_atom.val) id) := by
  suffices translated :
      Extracted.CoreToFullSsa.term target relocated entry (fun _ => none) term newLink =
        (Extracted.CoreToFullSsa.term source base entry (fun _ => none) term link).map
          (rewriteControlImpl (layout source.mod_atom.val) id) by
    rw [translated]
    cases Extracted.CoreToFullSsa.term source base entry (fun _ => none) term link <;> rfl
  have relocateEdge (destination : ssa.BlockId) (args : List ssa.ValId) :=
    referenceRelocatedEdge (base := base) (relocated := relocated) layout blockParams blockLocation
      entry destination args
  cases term
  case TailCallDirect idFn args =>
    simp only [Extracted.CoreToFullSsa.term]
    have callee := moved.callees idFn
    generalize link.callee idFn = beforeLookup at callee ⊢
    generalize newLink.callee idFn = afterLookup at callee ⊢
    cases callee
    · rfl
    · exact moved.direct_call entry idFn args.val .tail
  all_goals try rfl
  all_goals
    simp only [Extracted.CoreToFullSsa.term, relocateEdge, option_pure, map_option_bind,
      bind_option_map, Option.map_some]
  all_goals
    simpPrivate BeamcProofs.Opt.FullPassSound.Layout BeamcProofs.Opt.FullPassSound rewriteControl
  all_goals simp (config := {failIfUnchanged := false})


/-- Reference control relocation for passes that retain the value table. -/
theorem ReferenceRelocation.terminator {layout : PcLayout} {source target : ssa.SsaFunction}
    {base relocated : Nat} {link newLink : Link}
    (moved : ReferenceRelocation layout source target base relocated link newLink)
    (entry : List ssa.ValId) (term : ssa.SsaTerm) :
    (Extracted.CoreToFullSsa.term target relocated entry (fun _ => none) term newLink).map Block.control =
      ((Extracted.CoreToFullSsa.term source base entry (fun _ => none) term link).map Block.control).map
        (rewriteBlock (layout source.mod_atom.val) id) :=
  moved.linkRelocation.terminator moved.blockParams moved.blockLocation entry term

private theorem rewrite_edge_comp (firstPc secondPc : Nat → Nat) (first second : Operand → Operand) (edge : Edge) :
    rewriteEdgeImpl secondPc second (rewriteEdgeImpl firstPc first edge) =
      rewriteEdgeImpl (secondPc ∘ firstPc) (second ∘ first) edge := by
  cases edge
  unfold rewriteEdgeImpl
  simpPrivate BeamcProofs.Opt.FullPassSound.Layout BeamcProofs.Opt.FullPassSound rewriteEdge
  simp only [List.map_map, Function.comp_def]

theorem rewriteBlock_comp (firstPc secondPc : Nat → Nat) (first second : Operand → Operand) (block : Block) :
    rewriteBlock secondPc second (rewriteBlock firstPc first block) =
      rewriteBlock (secondPc ∘ firstPc) (second ∘ first) block := by
  cases block with
  | prim body =>
    cases body
    simp only [rewriteBlock, List.map_map, Option.map_map]
  | control control =>
    cases control <;> simp only [rewriteBlock]
    all_goals
      simpPrivate BeamcProofs.Opt.FullPassSound.Layout BeamcProofs.Opt.FullPassSound rewriteControl
    all_goals simp (config := {failIfUnchanged := false}) only [rewriteEdgeImpl, rewrite_edge_comp,
      List.map_map, Function.comp_def]
  | ext body =>
    cases body with
    | caughtCall call handler =>
      simp only [rewriteBlock, ExtBlock.relocate, ExceptionTarget.relocate, Function.comp_def]
      cases call
      all_goals
        simpPrivate BeamcProofs.Opt.FullPassSound.Layout BeamcProofs.Opt.FullPassSound rewriteControl
      all_goals simp (config := {failIfUnchanged := false}) only [rewriteEdgeImpl, rewrite_edge_comp,
        List.map_map, Function.comp_def]
    | _ =>
      simp [rewriteBlock, ExtBlock.relocate, Edge.relocate, ExceptionTarget.relocate, List.map_map,
        Option.map_map, Function.comp_def]

end BeamcProofs.Opt.FullPassSound.Gvn
