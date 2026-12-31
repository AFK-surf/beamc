import BeamcProofs.Opt.FullPassSound.Licm.Candidates
import BeamcProofs.Opt.FullPassSound.Licm.Silent
import BeamcProofs.Opt.FullPassSound.Gvn.LoweringSubstitution

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (Link instr slot operand)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok cast_usize)

local elab "coreHelper%" helper:ident : term => do
  let parent := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore parent (parent.append helper.getId))

private abbrev smallValue := coreHelper% smallValue
private abbrev valueType := coreHelper% valueType
private abbrev isI64 := coreHelper% isI64
private abbrev arith := coreHelper% arith
private abbrev operation := coreHelper% operation
private abbrev continuation := coreHelper% continuation

private def InstructionClass (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .ConstSmall .. | .ConstAtom .. | .ConstNil .. | .ConstFloatBits .. | .ConstLiteral .. |
    .BoxI64 .. | .CmpEq .. | .CmpLt .. | .TupleGet .. => True
  | .Add dst _ _ exit | .Sub dst _ _ exit | .Mul dst _ _ exit =>
    exit = none ∧ valueType f dst = some .I64
  | .Prim dsts op _ exit =>
    exit = none ∧ (op = .FloatFromTerm ∨ op = .FloatUnbox) ∧ dsts.val.length = 1
  | _ => False

private theorem speculatable_class {p : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {f : ssa.SsaFunction} {i : ssa.SsaInstr}
    (found : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi = ok f)
    (selected : opt.licm.speculatable p fi fx i = ok true) : InstructionClass f i := by
  cases i with
  | Prim dsts op args exit =>
    simp only [opt.licm.speculatable, found, bind_ok] at selected
    cases op <;> try (simp at selected)
    · cases exit with
      | some _ => simp at selected
      | none =>
        dsimp only at selected
        split at selected
        · rename_i hlen
          have h := congrArg UScalar.val hlen
          simp at h
          exact ⟨rfl, .inl rfl, h⟩
        · simp at selected
    · cases exit with
      | some _ => simp at selected
      | none =>
        dsimp only at selected
        split at selected
        · rename_i hlen
          have h := congrArg UScalar.val hlen
          simp at h
          exact ⟨rfl, .inr rfl, h⟩
        · simp at selected
  | Add dst lhs rhs exit | Sub dst lhs rhs exit | Mul dst lhs rhs exit =>
    simp only [opt.licm.speculatable, found, bind_ok] at selected
    cases exit with
    | some fail => simp at selected
    | none =>
      simp only [bind_eq_ok, lift, bind_ok] at selected
      obtain ⟨ty, checked, ran⟩ := selected
      have isRaw : ty = .I64 := by cases ty <;> simp_all
      subst ty
      obtain ⟨fit, foundType⟩ := vidx_ok _ _ _ checked
      exact ⟨rfl, List.getElem?_eq_some_iff.mpr ⟨by simpa only [cast_usize] using fit,
        by simpa only [cast_usize] using foundType.symm⟩⟩
  | _ => first | exact True.intro | simp [opt.licm.speculatable, found, bind_ok] at selected

/-- Every production LICM candidate that the reference bridge lowers is a
single-result replayable primitive with no explicit failure continuation. -/
inductive ReplayableInstruction (block : Block) : Prop where
  | intro (body : PrimBlock) (lowered : block = .prim body)
      (noExit : body.failBlock = none) (singleWrite : ∃ dst, body.replacements = [dst])
      (replay : body.op.valueNumberable = true ∨ body.op = .boxI64)

private theorem replayable (op : Prim) (args : List Operand) (dst : Nat)
    (eligible : op.valueNumberable = true ∨ op = .boxI64) :
    ReplayableInstruction (.prim ⟨op, args, [dst], none⟩) :=
  ⟨⟨op, args, [dst], none⟩, rfl, rfl, ⟨dst, rfl⟩, eligible⟩

private theorem replayable_arith (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (op : I64Op) (dst lhs rhs : ssa.ValId) {block : Block}
    (ty : valueType f dst = some .I64)
    (lowered : arith f base entry op dst lhs rhs none = some block) :
    ReplayableInstruction block := by
  have isRaw : isI64 f dst = true := by
    unfold isI64
    show (match valueType f dst with | some .I64 => true | _ => false) = true
    rw [ty]
  have output : block = .prim ⟨.wrapI64 op, [operand entry lhs, operand entry rhs],
      [slot entry dst], none⟩ := by
    apply Option.some.inj
    refine lowered.symm.trans ?_
    change ((continuation f base none).map fun exit => operation entry
      (if isI64 f dst then (if (none : Option ssa.BlockId).isNone then .wrapI64 op else .checkedI64 op) else
        match op with | .add => .add | .sub => .sub | .mul => .mul)
      dst [operand entry lhs, operand entry rhs] exit) = _
    rw [isRaw]
    rfl
  rw [output]
  exact replayable _ _ _ (.inl rfl)

private theorem replayable_comparison {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {dst lhs rhs : ssa.ValId} {equality : Bool} {block : Block}
    (lowered : (if isI64 f lhs && isI64 f rhs then
      (Extracted.CoreToFullSsa.intComparison equality (valueType f dst)).map
        (fun op => operation entry op dst [operand entry lhs, operand entry rhs]) else none) = some block) :
    ReplayableInstruction block := by
  split at lowered
  · obtain ⟨_, selected, rfl⟩ := Option.map_eq_some_iff.mp lowered
    exact replayable _ _ _ (.inl (Extracted.CoreToFullSsa.intComparison_numberable selected))
  · cases lowered

private theorem replayable_of_class {f : ssa.SsaFunction} {entry : List ssa.ValId} {base : Nat}
    {i : ssa.SsaInstr} {link : Link} {block : Block}
    (selected : InstructionClass f i) (lowered : instr f base entry i link = some block) :
    ReplayableInstruction block := by
  cases i <;> try contradiction
  case ConstSmall dst n =>
    change (do
      let value ← smallValue f dst n.val
      some (operation entry .move dst [.constant value])) = some block at lowered
    cases value : smallValue f dst n.val with
    | none => rw [value] at lowered; cases lowered
    | some constant =>
      rw [value] at lowered
      cases Option.some.inj lowered
      exact replayable _ _ _ (.inl rfl)
  case ConstAtom => cases Option.some.inj lowered; exact replayable _ _ _ (.inl rfl)
  case ConstNil => cases Option.some.inj lowered; exact replayable _ _ _ (.inl rfl)
  case ConstFloatBits dst bits =>
    change (match valueType f dst with
      | some .Term => some (.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [slot entry dst], none⟩)
      | some .F64 => some (.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [slot entry dst], none⟩)
      | _ => none) = some block at lowered
    split at lowered <;> cases lowered
    all_goals exact replayable _ _ _ (.inl rfl)
  case BoxI64 => cases Option.some.inj lowered; exact replayable _ _ _ (.inr rfl)
  case Add dst lhs rhs exit =>
    obtain ⟨rfl, raw⟩ := selected
    exact replayable_arith f base entry .add dst lhs rhs raw lowered
  case Sub dst lhs rhs exit =>
    obtain ⟨rfl, raw⟩ := selected
    exact replayable_arith f base entry .sub dst lhs rhs raw lowered
  case Mul dst lhs rhs exit =>
    obtain ⟨rfl, raw⟩ := selected
    exact replayable_arith f base entry .mul dst lhs rhs raw lowered
  case CmpEq dst lhs rhs =>
    exact replayable_comparison (f := f) (entry := entry) (dst := dst) (lhs := lhs)
      (rhs := rhs) (equality := true) lowered
  case CmpLt dst lhs rhs =>
    exact replayable_comparison (f := f) (entry := entry) (dst := dst) (lhs := lhs)
      (rhs := rhs) (equality := false) lowered
  case TupleGet => cases Option.some.inj lowered; exact replayable _ _ _ (.inl rfl)
  case ConstLiteral dst id =>
    change (do
      let .Term ← valueType f dst | none
      let value ← link.literal id.val
      some (operation entry .move dst [.constant value])) = some block at lowered
    cases ty : valueType f dst with
    | none => rw [ty] at lowered; cases lowered
    | some ty' =>
      rw [ty] at lowered
      cases ty' <;> try contradiction
      cases value : link.literal id.val with
      | none => rw [value] at lowered; cases lowered
      | some constant =>
        rw [value] at lowered
        cases Option.some.inj lowered
        exact replayable _ _ _ (.inl rfl)
  case Prim dsts op args exit =>
    obtain ⟨rfl, hop, hlen⟩ := selected
    cases hdsts : dsts.val with
    | nil => simp [hdsts] at hlen
    | cons dst rest =>
      cases rest with
      | cons _ _ => simp [hdsts] at hlen
      | nil =>
        rcases hop with rfl | rfl
        · change some (.prim ⟨.floatFromTerm, args.val.map (operand entry),
            dsts.val.map (slot entry), none⟩) = some block at lowered
          rw [hdsts] at lowered
          cases Option.some.inj lowered
          exact replayable _ _ _ (.inl rfl)
        · change some (.prim ⟨.floatUnbox, args.val.map (operand entry),
            dsts.val.map (slot entry), none⟩) = some block at lowered
          rw [hdsts] at lowered
          cases Option.some.inj lowered
          exact replayable _ _ _ (.inl rfl)

/-- Closure constructors are never moved by the production selector. -/
theorem production_makeFun_not_hoisted (p : ssa.SsaProgram) (fi : Usize)
    (facts : opt.facts.Facts) (f : ssa.SsaFunction) (dst : ssa.ValId)
    (callee : ssa.FuncId) (captures : alloc.vec.Vec ssa.ValId)
    (found : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi = ok f) :
    opt.licm.speculatable p fi facts (.MakeFun dst callee captures) ≠ ok true := by
  simp [opt.licm.speculatable, found, bind_ok]

theorem production_hoist_replayable {p : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {f : ssa.SsaFunction} {entry : List ssa.ValId} {base : Nat} {link : Link}
    {i : ssa.SsaInstr} {block : Block}
    (found : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) p.functions fi = ok f)
    (selected : opt.licm.speculatable p fi fx i = ok true)
    (lowered : instr f base entry i link = some block) : ReplayableInstruction block :=
  replayable_of_class (speculatable_class found selected) lowered

end BeamcProofs.Opt.FullPassSound.Licm
