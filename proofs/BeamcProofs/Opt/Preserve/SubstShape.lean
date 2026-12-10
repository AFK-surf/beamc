import BeamcProofs.Opt.Preserve.DceFacts
import BeamcProofs.Opt.Preserve.ScheduleStep
import BeamcProofs.Opt.FullPassSound.Gvn.SubstitutionLayout
/-
  The shape of substitution in place.

  `opt.ir.instr_subst_uses` / `opt.ir.term_subst_uses` replace every operand `v` by
  `replacementId aliases v` and change nothing else (`instr_subst_eq`, `term_subst_eq`), so a
  successful `opt.rewrite.apply_subst` maps every block through `substBlock`
  (`rewritten_blocks_eq`). The pure maps keep every exception edge, destination, charge and
  terminator target, and the verifier's use lists of the output are the images of the input's.
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.FullPassSound.Gvn (replacementId production_operand_replacement
  production_operand_list_replacement verifierDestinations verifierBlockDefinitions
  verifierInstructionUses verifierInstructionUses_eq verifierTerminatorUses RewrittenBlocks)

/-! ### The pure substitution -/

def vmap (ρ : ssa.ValId → ssa.ValId) (v : alloc.vec.Vec ssa.ValId) : alloc.vec.Vec ssa.ValId :=
  alloc.vec.Vec.from (v.val.map ρ) (by rw [List.length_map]; exact v.property)

@[simp] theorem vmap_val (ρ : ssa.ValId → ssa.ValId) (v : alloc.vec.Vec ssa.ValId) :
    (vmap ρ v).val = v.val.map ρ := by
  simp [vmap]

def substInstr (ρ : ssa.ValId → ssa.ValId) : ssa.SsaInstr → ssa.SsaInstr
  | .ConstSmall d c => .ConstSmall d c
  | .ConstAtom d c => .ConstAtom d c
  | .ConstNil d => .ConstNil d
  | .ConstFloatBits d c => .ConstFloatBits d c
  | .BoxI64 d s => .BoxI64 d (ρ s)
  | .UnboxI64 d s e => .UnboxI64 d (ρ s) e
  | .Add d a b o => .Add d (ρ a) (ρ b) o
  | .Sub d a b o => .Sub d (ρ a) (ρ b) o
  | .Mul d a b o => .Mul d (ρ a) (ρ b) o
  | .IntDiv d a b e => .IntDiv d (ρ a) (ρ b) e
  | .IntRem d a b e => .IntRem d (ρ a) (ρ b) e
  | .CmpEq d a b => .CmpEq d (ρ a) (ρ b)
  | .CmpLt d a b => .CmpLt d (ρ a) (ρ b)
  | .MakeTuple d xs k => .MakeTuple d (vmap ρ xs) k
  | .TupleGet d t i => .TupleGet d (ρ t) i
  | .MakeCons d h t => .MakeCons d (ρ h) (ρ t)
  | .ConsHead d l => .ConsHead d (ρ l)
  | .ConsTail d l => .ConsTail d (ρ l)
  | .CallDirect ds fi xs o => .CallDirect ds fi (vmap ρ xs) o
  | .CallBif d a b xs o => .CallBif d a b (vmap ρ xs) o
  | .CallApply d m fn xs o => .CallApply d (ρ m) (ρ fn) (vmap ρ xs) o
  | .Send d p m b => .Send d (ρ p) (ρ m) b
  | .RecvPeek d r => .RecvPeek d r
  | .RecvWait none o => .RecvWait none o
  | .RecvWait (some t) o => .RecvWait (some (ρ t)) o
  | .RecvRemove => .RecvRemove
  | .RedsCheck c => .RedsCheck c
  | .HeapCheck c => .HeapCheck c
  | .Line c => .Line c
  | .ConstLiteral d c => .ConstLiteral d c
  | .MakeFun d fi xs => .MakeFun d fi (vmap ρ xs)
  | .CallFun d fn xs o => .CallFun d (ρ fn) (vmap ρ xs) o
  | .Prim ds po xs o => .Prim ds po (vmap ρ xs) o

def substArm (ρ : ssa.ValId → ssa.ValId) (c : ssa.SwitchCase) : ssa.SwitchCase :=
  { c with args := vmap ρ c.args }

def armsMap (ρ : ssa.ValId → ssa.ValId) (cs : alloc.vec.Vec ssa.SwitchCase) :
    alloc.vec.Vec ssa.SwitchCase :=
  alloc.vec.Vec.from (cs.val.map (substArm ρ)) (by rw [List.length_map]; exact cs.property)

@[simp] theorem armsMap_val (ρ : ssa.ValId → ssa.ValId) (cs : alloc.vec.Vec ssa.SwitchCase) :
    (armsMap ρ cs).val = cs.val.map (substArm ρ) := by
  simp [armsMap]

def substTerm (ρ : ssa.ValId → ssa.ValId) : ssa.SsaTerm → ssa.SsaTerm
  | .Return xs => .Return (vmap ρ xs)
  | .Jump t xs => .Jump t (vmap ρ xs)
  | .Branch c a xs b ys => .Branch (ρ c) a (vmap ρ xs) b (vmap ρ ys)
  | .TailCallDirect fi xs => .TailCallDirect fi (vmap ρ xs)
  | .Raise i r => .Raise i (ρ r)
  | .Unreachable => .Unreachable
  | .Switch v k cs d ds => .Switch (ρ v) k (armsMap ρ cs) d (vmap ρ ds)
  | .TailCallApply m fn xs => .TailCallApply (ρ m) (ρ fn) (vmap ρ xs)
  | .TailCallFun fn xs => .TailCallFun (ρ fn) (vmap ρ xs)
  | .TailCallBif a b xs => .TailCallBif a b (vmap ρ xs)

def substInstrs (ρ : ssa.ValId → ssa.ValId) (v : alloc.vec.Vec ssa.SsaInstr) :
    alloc.vec.Vec ssa.SsaInstr :=
  alloc.vec.Vec.from (v.val.map (substInstr ρ)) (by rw [List.length_map]; exact v.property)

@[simp] theorem substInstrs_val (ρ : ssa.ValId → ssa.ValId) (v : alloc.vec.Vec ssa.SsaInstr) :
    (substInstrs ρ v).val = v.val.map (substInstr ρ) := by
  simp [substInstrs]

def substBlock (ρ : ssa.ValId → ssa.ValId) (blk : ssa.SsaBlock) : ssa.SsaBlock :=
  { blk with instrs := substInstrs ρ blk.instrs, term := substTerm ρ blk.term }

def substBlocks (ρ : ssa.ValId → ssa.ValId) (v : alloc.vec.Vec ssa.SsaBlock) :
    alloc.vec.Vec ssa.SsaBlock :=
  alloc.vec.Vec.from (v.val.map (substBlock ρ)) (by rw [List.length_map]; exact v.property)

@[simp] theorem substBlocks_val (ρ : ssa.ValId → ssa.ValId) (v : alloc.vec.Vec ssa.SsaBlock) :
    (substBlocks ρ v).val = v.val.map (substBlock ρ) := by
  simp [substBlocks]

/-! ### The production rewrite is the pure substitution -/

theorem instr_subst_eq {aliases : Slice ssa.ValId} {ins ins' : ssa.SsaInstr}
    (run : opt.ir.instr_subst_uses ins aliases = ok ins') :
    ins' = substInstr (replacementId aliases) ins := by
  cases ins <;>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at run
  case' RecvWait timeout destination =>
    cases timeout <;> simp only [bind_eq_ok] at run
  all_goals
    repeat' first
      | obtain ⟨_, changed, run⟩ := run
        first
        | replace changed := production_operand_replacement changed
        | replace changed := production_operand_list_replacement changed
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at run
        rw [bind_eq_ok] at run
    cases Result.ok_injective run
  all_goals
    subst_vars
    simp only [substInstr]
  all_goals
    congr 1
    all_goals (apply alloc.vec.Vec.ext; rwa [vmap_val])

theorem arms_subst_eq {aliases : Slice ssa.ValId} {cases output : alloc.vec.Vec ssa.SwitchCase}
    (run : opt.ir.term_subst_uses_loop aliases cases 0#usize = ok output) :
    output = armsMap (replacementId aliases) cases := by
  apply alloc.vec.Vec.ext
  rw [armsMap_val]
  let ρ := replacementId aliases
  unfold opt.ir.term_subst_uses_loop at run
  refine Extracted.loop_partial _
    (fun (cur, index) => cur.val.length = cases.val.length ∧
      ∀ row, cur.val[row]? = (cases.val[row]?).map (if row < index.val then substArm ρ else id))
    (fun out => out.val = cases.val.map (substArm ρ)) ?_ _ ?_ _ run
  · rintro ⟨cur, index⟩ ⟨length, known⟩
    constructor
    · intro result done
      simp only [opt.ir.term_subst_uses_loop.body] at done
      split at done
      · rw [bind_eq_ok] at done
        obtain ⟨⟨arm, restore⟩, _, done⟩ := done
        simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at done
        change Std.bind (opt.ir.r_all arm.args.slice aliases) _ = _ at done
        simp [bind_eq_ok] at done
      · rename_i finished
        cases Result.ok_injective done
        have passed : cases.val.length ≤ index.val := by
          have : ¬ index.val < cur.val.length := by simpa using finished
          omega
        apply List.ext_getElem?
        intro row
        rw [known, List.getElem?_map]
        by_cases processed : row < index.val
        · rw [ite_eq_left processed]
        · rw [List.getElem?_eq_none_iff.mpr (by omega)]; rfl
    · rintro ⟨next, later⟩ more
      simp only [opt.ir.term_subst_uses_loop.body] at more
      split at more
      · rw [bind_eq_ok] at more
        obtain ⟨⟨arm, restore⟩, read, more⟩ := more
        obtain ⟨inside, atCursor, rfl⟩ := vidx_mut_ok _ _ _ _ read
        simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at more
        change Std.bind (opt.ir.r_all arm.args.slice aliases) _ = _ at more
        rw [bind_eq_ok] at more
        obtain ⟨replaced, rewrite, more⟩ := more
        change Std.bind (index + 1#usize) _ = _ at more
        rw [bind_eq_ok] at more
        obtain ⟨_, advanced, more⟩ := more
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
        have hl := production_operand_list_replacement rewrite
        have armEq : ({ arm with args := ({ slice := replaced } : alloc.vec.Vec ssa.ValId) } :
            ssa.SwitchCase) = substArm ρ arm := by
          simp only [substArm]
          congr 1
          apply alloc.vec.Vec.ext
          rw [vmap_val]
          exact hl
        have current : cur.val[index.val]? = some arm := by
          rw [atCursor]; exact List.getElem?_eq_getElem inside
        have original : cases.val[index.val]? = some arm := by
          have := (known index.val).symm.trans current
          simpa only [Nat.lt_irrefl, ite_false, Option.map_id, id_eq] using this
        have later' := add1_ok _ _ advanced
        refine ⟨by simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using length, ?_⟩
        intro row
        rw [alloc.vec.Vec.set_val_eq, later', armEq]
        by_cases same : index.val = row
        · subst row
          rw [List.getElem?_set_self inside, original, ite_eq_left (Nat.lt_succ_self _), Option.map_some]
        · rw [List.getElem?_set_ne same, known]
          have changed : row < index.val + 1 ↔ row < index.val := by omega
          simp only [changed]
      · simp at more
  · refine ⟨rfl, ?_⟩
    intro row
    simp

theorem term_subst_eq {aliases : Slice ssa.ValId} {t t' : ssa.SsaTerm}
    (run : opt.ir.term_subst_uses t aliases = ok t') :
    t' = substTerm (replacementId aliases) t := by
  cases t <;>
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at run
  all_goals
    repeat' first
      | obtain ⟨_, changed, run⟩ := run
        first
        | replace changed := production_operand_replacement changed
        | replace changed := production_operand_list_replacement changed
        | replace changed := arms_subst_eq changed
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at run
        rw [bind_eq_ok] at run
    cases Result.ok_injective run
  all_goals
    subst_vars
    simp only [substTerm]
  all_goals
    congr 1
    all_goals (apply alloc.vec.Vec.ext; rwa [vmap_val])

/-- A successful substitution maps every block through `substBlock`. -/
theorem rewritten_blocks_eq {aliases : Slice ssa.ValId} {blocks blocks' : alloc.vec.Vec ssa.SsaBlock}
    (rewritten : RewrittenBlocks aliases blocks blocks') :
    blocks' = substBlocks (replacementId aliases) blocks := by
  obtain ⟨hlen, hrow⟩ := rewritten
  apply alloc.vec.Vec.ext
  rw [substBlocks_val]
  apply List.ext_getElem?
  intro b
  rw [List.getElem?_map]
  cases hb : blocks.val[b]? with
  | none =>
    have : blocks.val.length ≤ b := List.getElem?_eq_none_iff.mp hb
    exact List.getElem?_eq_none_iff.mpr (by omega)
  | some blk =>
    obtain ⟨out, hout, ⟨hid, hparams, ⟨hilen, hins⟩, hterm⟩⟩ := hrow b blk hb
    rw [hout, Option.map_some]
    congr 1
    obtain ⟨id, params, instrs, term⟩ := out
    simp only at hid hparams hterm hilen hins
    subst hid hparams
    simp only [substBlock, term_subst_eq hterm]
    congr 1
    apply alloc.vec.Vec.ext
    rw [substInstrs_val]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    cases hi : blk.instrs.val[i]? with
    | none =>
      have : blk.instrs.val.length ≤ i := List.getElem?_eq_none_iff.mp hi
      exact List.getElem?_eq_none_iff.mpr (by omega)
    | some ins =>
      obtain ⟨ins', hins', hrun⟩ := hins i ins hi
      rw [hins', instr_subst_eq hrun]; rfl

/-! ### What the pure substitution keeps -/

section
variable (ρ : ssa.ValId → ssa.ValId)

@[simp] theorem edgeOf_subst (ins : ssa.SsaInstr) : edgeOf (substInstr ρ ins) = edgeOf ins := by
  cases ins with
  | RecvWait t o => cases t <;> rfl
  | _ => rfl

@[simp] theorem dests_subst (ins : ssa.SsaInstr) :
    verifierDestinations (substInstr ρ ins) = verifierDestinations ins := by
  cases ins with
  | RecvWait t o => cases t <;> rfl
  | _ => rfl

theorem isCharge_subst (ins : ssa.SsaInstr) : IsCharge (substInstr ρ ins) ↔ IsCharge ins := by
  cases ins with
  | RecvWait t o => cases t <;> simp [IsCharge, substInstr]
  | _ => simp [IsCharge, substInstr]

theorem uses_subst (ins : ssa.SsaInstr) :
    verifierInstructionUses (substInstr ρ ins) = (verifierInstructionUses ins).map ρ := by
  cases ins with
  | RecvWait t o => cases t <;> simp [verifierInstructionUses, substInstr]
  | _ => simp [verifierInstructionUses, substInstr]

@[simp] theorem termTargets_subst (t : ssa.SsaTerm) :
    termTargets (substTerm ρ t) = termTargets t := by
  cases t <;> simp [termTargets, substTerm, substArm]

theorem termUses_subst (t : ssa.SsaTerm) :
    verifierTerminatorUses (substTerm ρ t) = (verifierTerminatorUses t).map ρ := by
  cases t <;> simp [verifierTerminatorUses, substTerm, substArm, List.map_flatMap, List.flatMap_map]

@[simp] theorem blockDefs_subst (blk : ssa.SsaBlock) :
    verifierBlockDefinitions (substBlock ρ blk) = verifierBlockDefinitions blk := by
  simp [verifierBlockDefinitions, substBlock, List.flatMap_map]

@[simp] theorem skeleton_subst (blk : ssa.SsaBlock) :
    blockSkeleton (substBlock ρ blk) = blockSkeleton blk := by
  simp [blockSkeleton, substBlock, List.filterMap_map]

theorem segOffset_subst (l : List ssa.SsaInstr) (k : Nat) :
    segOffset (l.map (substInstr ρ)) k = segOffset l k := by
  have e : segEdgeCount ∘ substInstr ρ = segEdgeCount := by
    funext x; simp [segEdgeCount]
  unfold segOffset
  rw [List.map_take, List.map_take, List.map_map, e]

end

/-! ### The verifier's use lists of the output -/

theorem instr_uses_ok (ins : ssa.SsaInstr)
    (hl : (verifierInstructionUses ins).length ≤ Usize.max) :
    ∃ values, ssa.verify.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok values := by
  have one : (1 : Nat) ≤ Usize.max := by scalar_tac
  cases ins with
  | BoxI64 _ s | UnboxI64 _ s _ | TupleGet _ s _ | ConsHead _ s | ConsTail _ s =>
    obtain ⟨w, hw, -⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) s (by simp; omega)
    exact ⟨w, by simp only [ssa.verify.instr_uses]; exact hw⟩
  | Add _ a b _ | Sub _ a b _ | Mul _ a b _ | IntDiv _ a b _ | IntRem _ a b _ | CmpEq _ a b
  | CmpLt _ a b | MakeCons _ a b | Send _ a b _ =>
    simp only [verifierInstructionUses, List.length_cons, List.length_nil] at hl
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) a (by simp; omega)
    obtain ⟨w2, hw2, -⟩ := tu_push_ok w1 b (by simp [hw1v]; omega)
    refine ⟨w2, ?_⟩
    simp only [ssa.verify.instr_uses]
    exact (bind_eq_ok _ _ _).mpr ⟨w1, hw1, hw2⟩
  | MakeTuple _ xs _ | CallDirect _ _ xs _ | CallBif _ _ _ xs _ | MakeFun _ _ xs | Prim _ _ xs _ =>
    obtain ⟨w, hw, -⟩ := tu_extend_ok (alloc.vec.Vec.new ssa.ValId) xs.deref (by simp)
    exact ⟨w, by simp only [ssa.verify.instr_uses]; exact hw⟩
  | CallApply _ m fn xs _ =>
    simp only [verifierInstructionUses, List.length_cons] at hl
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) m (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_push_ok w1 fn (by simp [hw1v]; omega)
    obtain ⟨w3, hw3, -⟩ := tu_extend_ok w2 xs.deref (by simp [hw2v, hw1v]; omega)
    refine ⟨w3, ?_⟩
    simp only [ssa.verify.instr_uses]
    exact (bind_eq_ok _ _ _).mpr ⟨w1, hw1, (bind_eq_ok _ _ _).mpr ⟨w2, hw2, hw3⟩⟩
  | CallFun _ fn xs _ =>
    simp only [verifierInstructionUses, List.length_cons] at hl
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) fn (by simp; omega)
    obtain ⟨w2, hw2, -⟩ := tu_extend_ok w1 xs.deref (by simp [hw1v]; omega)
    refine ⟨w2, ?_⟩
    simp only [ssa.verify.instr_uses]
    exact (bind_eq_ok _ _ _).mpr ⟨w1, hw1, hw2⟩
  | RecvWait t _ =>
    cases t with
    | none => exact ⟨_, rfl⟩
    | some s =>
      obtain ⟨w, hw, -⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) s (by simp; omega)
      exact ⟨w, by simp only [ssa.verify.instr_uses]; exact hw⟩
  | _ => exact ⟨_, rfl⟩

/-- The output instruction's verifier uses are the images of the input's. -/
theorem instr_uses_subst (ρ : ssa.ValId → ssa.ValId) {ins : ssa.SsaInstr}
    {uses : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∃ uses', ssa.verify.instr_uses (substInstr ρ ins) (alloc.vec.Vec.new ssa.ValId) = ok uses' ∧
      uses'.val = uses.val.map ρ := by
  have e := verifierInstructionUses_eq h
  obtain ⟨w, hw⟩ := instr_uses_ok (substInstr ρ ins)
    (by rw [uses_subst, List.length_map, ← e]; exact uses.property)
  exact ⟨w, hw, by rw [verifierInstructionUses_eq hw, uses_subst, e]⟩

/-- The output terminator's verifier uses are the images of the input's. -/
theorem term_uses_subst (ρ : ssa.ValId → ssa.ValId) {t : ssa.SsaTerm}
    {uses : alloc.vec.Vec ssa.ValId}
    (h : ssa.verify.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok uses) :
    ∃ uses', ssa.verify.term_uses (substTerm ρ t) (alloc.vec.Vec.new ssa.ValId) = ok uses' ∧
      uses'.val = uses.val.map ρ := by
  have e := verify_term_uses_eq h
  obtain ⟨w, hw, hwv⟩ := verify_term_uses_ok (substTerm ρ t)
    (by rw [termUses_subst, List.length_map, ← e]; exact uses.property)
  exact ⟨w, hw, by rw [hwv, termUses_subst, e]⟩

end BeamcProofs.Opt.Preserve
