import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Internal

/-- Structural relocation lemma for every instruction emitted by `CoreToFullSsa.instr` in an
unchanged external function `g` placed at `(baseS, baseT)` under link-table correspondence. -/
protected theorem instr_relocate_info {g : ssa.SsaFunction} {baseS baseT : Nat}
    {entry : List ssa.ValId} {ins : ssa.SsaInstr} {linkS linkT : Link}
    {blkS blkT : Block} {Rel : Nat → Nat → Nat → Nat → Prop}
    (hS : instr g baseS entry ins linkS = some blkS)
    (hT : instr g baseT entry ins linkT = some blkT)
    (hlit : ∀ id, linkT.literal id = linkS.literal id)
    (hcallee : ∀ id fS pcS, linkS.callee id = some (fS, pcS) →
      ∃ fT pcT, linkT.callee id = some (fT, pcT) ∧
        fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
        fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
        (fS.mod_atom.val = g.mod_atom.val → Rel g.mod_atom.val pcS pcT fS.param_types.val.length))
    (hexp : ∀ m n a, linkT.exportId m n a = linkS.exportId m n a)
    (hfuns : ∀ m idx feS, linkS.funs m idx = some feS →
      ∃ feT, linkT.funs m idx = some feT ∧ feT.signature = feS.signature)
    (hkey : linkT.funIndex = linkS.funIndex := by rfl) :
    (∃ pbS pbT, blkS = .prim pbS ∧ blkT = .prim pbT ∧
      pbS.op = pbT.op ∧ pbS.args = pbT.args ∧ pbS.replacements = pbT.replacements ∧
      (∀ op ∈ pbS.args, (∃ v, op = .constant v) ∨ (∃ n, op = .param (n + 1))) ∧
      (match pbS.failBlock, pbT.failBlock with
        | none, none => True
        | some fS, some fT => ∃ fb : ssa.BlockId, g.blocks.val[fb.val]?.isSome = true ∧
            fS = blockPc g baseS fb.val ∧ fT = blockPc g baseT fb.val
        | _, _ => False)) ∨
    (∃ cost, blkS = .control (.checkReductions cost) ∧ blkT = .control (.checkReductions cost)) ∨
    (∃ sp tp reps args mode,
      blkS = .control (match reps with | none => .callDirect sp args mode | some r => .callWorker sp r args mode) ∧
      blkT = .control (match reps with | none => .callDirect tp args mode | some r => .callWorker tp r args mode) ∧
      mode ≠ .tail ∧ (∀ op ∈ args, ∃ n, op = .param (n + 1)) ∧ Rel g.mod_atom.val sp tp args.length) ∨
    (∃ m n args mode,
      blkS = .control (.callImport m n args mode) ∧ blkT = .control (.callImport m n args mode) ∧
      mode ≠ .tail ∧ (∀ op ∈ args, ∃ n, op = .param (n + 1))) ∨
    (∃ fv args mode,
      blkS = .control (.callClosure fv args mode) ∧ blkT = .control (.callClosure fv args mode) ∧
      mode ≠ .tail ∧ (∃ n, fv = .param (n + 1)) ∧ (∀ op ∈ args, ∃ n, op = .param (n + 1))) ∨
    (∃ mv fv args mode,
      blkS = .control (.callApply mv fv args mode) ∧ blkT = .control (.callApply mv fv args mode) ∧
      mode ≠ .tail ∧ (∃ n, mv = .param (n + 1)) ∧ (∃ n, fv = .param (n + 1)) ∧
      (∀ op ∈ args, ∃ n, op = .param (n + 1))) := by
  have hcontRel : ∀ (fail : Option ssa.BlockId) (exS exT : Option Nat),
      continuation g baseS fail = some exS →
      continuation g baseT fail = some exT →
      match exS, exT with
      | none, none => True
      | some fS, some fT => ∃ fb : ssa.BlockId, g.blocks.val[fb.val]?.isSome = true ∧
          fS = blockPc g baseS fb.val ∧ fT = blockPc g baseT fb.val
      | _, _ => False := by
    intro fail exS exT hcS hcT
    cases fail with
    | none => cases hcS; cases hcT; trivial
    | some fb =>
      unfold continuation at hcS hcT
      cases hblk : g.blocks.val[fb.val]? with
      | none => simp [hblk] at hcS
      | some blk =>
        simp only [hblk, Bind.bind, Option.bind] at hcS hcT
        split at hcS
        · rename_i hemp
          simp only [hemp, ↓reduceIte, Option.some.injEq] at hcS hcT
          subst hcS; subst hcT
          exact ⟨fb, by simp [hblk], rfl, rfl⟩
        · cases hcS
  have hmapOp : ∀ (vs : List ssa.ValId), ∀ op ∈ vs.map (operand entry), ∃ n, op = .param (n + 1) := by
    intro vs op hop; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hop; exact ⟨slot entry v, rfl⟩
  have hmapOp' : ∀ (vs : List ssa.ValId), ∀ op ∈ vs.map (operand entry),
      (∃ v, op = .constant v) ∨ (∃ n, op = .param (n + 1)) := by
    intro vs op hop; exact Or.inr (hmapOp vs op hop)
  cases ins with
  | ConstSmall dst n =>
    simp only [instr, Bind.bind, Option.bind] at hS hT
    cases hs : smallValue g dst n.val <;> simp only [hs] at hS hT
    · cases hS
    · cases hS; cases hT
      exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inl ⟨_, rfl⟩, trivial⟩
  | ConstAtom dst atom | ConstNil dst =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inl ⟨_, rfl⟩, trivial⟩
  | ConstLiteral dst id =>
    simp only [instr, Bind.bind, Option.bind, hlit] at hS hT
    rw [hS] at hT; cases Option.some.inj hT
    cases hvt : valueType g dst <;> simp only [hvt] at hS
    · cases hS
    · rename_i ty; cases ty <;> simp only at hS
      all_goals try cases hS
      cases hl : linkS.literal id.val <;> simp only [hl] at hS
      · cases hS
      · cases hS
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inl ⟨_, rfl⟩, trivial⟩
  | ConstFloatBits dst bits =>
    simp only [instr] at hS hT
    rw [hS] at hT; cases Option.some.inj hT
    cases hvt : valueType g dst <;> simp only [hvt] at hS
    · cases hS
    · rename_i ty; cases ty <;> simp only at hS
      all_goals cases hS
      all_goals exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inl ⟨_, rfl⟩, trivial⟩
  | BoxI64 dst src | TupleGet dst src _ | ConsHead dst src | ConsTail dst src =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inr ⟨_, rfl⟩, trivial⟩
  | UnboxI64 dst src fail =>
    simp only [instr, Bind.bind, Option.bind] at hS hT
    cases hcS : continuation g baseS (some fail) <;> simp only [hcS] at hS
    · cases hS
    · cases hcT : continuation g baseT (some fail) <;> simp only [hcT] at hT
      · cases hT
      · cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          fun op hop => by simp at hop; subst hop; exact Or.inr ⟨_, rfl⟩, hcontRel _ _ _ hcS hcT⟩
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    simp only [instr, arith, Bind.bind, Option.bind] at hS hT
    cases hcS : continuation g baseS fail <;> simp only [hcS] at hS
    · cases hS
    · cases hcT : continuation g baseT fail <;> simp only [hcT] at hT
      · cases hT
      · cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          fun op hop => by simp at hop; rcases hop with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩,
          hcontRel _ _ _ hcS hcT⟩
  | IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    simp only [instr, divide, Bind.bind, Option.bind] at hS hT
    cases hvtD : valueType g dst with
    | none => simp [hvtD] at hS
    | some td =>
      cases hvtL : valueType g lhs with
      | none => simp [hvtD, hvtL] at hS
      | some tl =>
        cases hvtR : valueType g rhs with
        | none => simp [hvtD, hvtL, hvtR] at hS
        | some tr =>
          cases td <;> cases tl <;> cases tr <;> simp only [hvtD, hvtL, hvtR] at hS hT
          all_goals try cases hS
          all_goals
            cases hcS : continuation g baseS (some fail)
            · rw [hcS] at hS; cases hS
            · rw [hcS] at hS; dsimp only at hS
              cases hcT : continuation g baseT (some fail)
              · rw [hcT] at hT; cases hT
              · rw [hcT] at hT; dsimp only at hT
                cases hS; cases hT
                exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
                  fun op hop => by simp at hop; rcases hop with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩,
                  hcontRel _ _ _ hcS hcT⟩
  | CmpEq dst lhs rhs =>
    simp only [instr] at hS hT
    rw [hS] at hT; cases Option.some.inj hT
    split at hS
    · cases hi : intComparison true (valueType g dst) <;> simp only [hi, Option.map_none, Option.map_some] at hS
      · cases hS
      · cases hS
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          fun op hop => by simp at hop; rcases hop with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩, trivial⟩
    · cases hS
  | CmpLt dst lhs rhs =>
    simp only [instr] at hS hT
    rw [hS] at hT; cases Option.some.inj hT
    split at hS
    · cases hi : intComparison false (valueType g dst) <;> simp only [hi, Option.map_none, Option.map_some] at hS
      · cases hS
      · cases hS
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          fun op hop => by simp at hop; rcases hop with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩, trivial⟩
    · cases hS
  | Prim dsts op args fail =>
    simp only [instr] at hS hT
    split at hS
    · rename_i idx m n
      simp only at hT
      cases hds : dsts.val with
      | nil => simp [hds] at hS
      | cons d rest =>
        cases rest with
        | cons _ _ => simp [hds] at hS
        | nil =>
          simp only [hds, Option.some.injEq] at hS hT; subst hS; subst hT
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, _, _, rfl, rfl, fun hc => (by cases hc), hmapOp args.val⟩)))
    · rename_i hnotBif
      simp only [Bind.bind, Option.bind] at hS hT
      cases hp : prim op <;> simp only [hp] at hS hT
      · cases hS
      · cases hcS : continuation g baseS fail <;> simp only [hcS] at hS
        · cases hS
        · cases hcT : continuation g baseT fail <;> simp only [hcT] at hT
          · cases hT
          · cases hS; cases hT
            exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, hmapOp' args.val, hcontRel _ _ _ hcS hcT⟩
  | CallDirect dsts id args fail =>
    cases fail with
    | some _ => simp [instr] at hS
    | none =>
      simp only [instr, Option.map_eq_some_iff] at hS hT
      obtain ⟨tS, hdS, hblkS⟩ := hS
      obtain ⟨tT, hdT, hblkT⟩ := hT
      subst hblkS; subst hblkT
      rcases CoreToFullSsa.directCall_relocate_info hdS hdT hcallee hexp with
        ⟨sp, tp, reps, htS, htT, hrel⟩ | ⟨m, n, htS, htT⟩
      · subst htS; subst htT
        exact Or.inr (Or.inr (Or.inl ⟨sp, tp, reps, args.val.map (operand entry),
          .keepMany (dsts.val.map (slot entry)), (by cases reps <;> rfl), (by cases reps <;> rfl),
          fun hc => (by cases hc), hmapOp args.val, by simpa only [List.length_map] using hrel⟩))
      · subst htS; subst htT
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n, _, _, rfl, rfl, fun hc => (by cases hc), hmapOp args.val⟩)))
  | CallBif dst m n args fail =>
    cases fail <;> simp only [instr, Option.some.injEq] at hS hT
    · subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, _, _, rfl, rfl, fun hc => (by cases hc), hmapOp args.val⟩)))
    · cases hS
  | CallFun dst fv args fail =>
    cases fail <;> simp only [instr, Option.some.injEq] at hS hT
    · subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, fun hc => (by cases hc), ⟨_, rfl⟩, hmapOp args.val⟩))))
    · cases hS
  | CallApply dst mv fv args fail =>
    cases fail <;> simp only [instr, Option.some.injEq] at hS hT
    · subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, fun hc => (by cases hc), ⟨_, rfl⟩, ⟨_, rfl⟩, hmapOp args.val⟩))))
    · cases hS
  | MakeFun dst id free =>
    simp only [instr, Bind.bind, Option.bind] at hS hT
    cases hcS : linkS.callee id with
    | none => rw [hcS] at hS; cases hS
    | some pS =>
      cases pS with
      | mk fS pcS =>
        obtain ⟨fT, pcT, hcT, hmod, _, _, _, _, _⟩ := hcallee id fS pcS hcS
        rw [hcS] at hS; rw [hcT] at hT; dsimp only at hS hT
        cases hfS : linkS.funs fS.mod_atom.val (linkS.closureKey fS.mod_atom.val id.val) with
        | none => rw [hfS] at hS; cases hS
        | some feS =>
          obtain ⟨feT, hfT, hsig⟩ := hfuns fS.mod_atom.val _ feS hfS
          have hck : linkT.closureKey = linkS.closureKey := by
            funext m i; simp only [CoreToFullSsa.Link.closureKey, hkey]
          rw [hfS] at hS; rw [hmod, hck, hfT] at hT; dsimp only at hS hT
          rw [hsig] at hT
          split at hS
          · rename_i hcap
            simp only [hcap, ↓reduceIte] at hT
            cases hS; cases hT
            exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, hmapOp' free.val, trivial⟩
          · cases hS
  | MakeTuple dst args _ =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, hmapOp' args.val, trivial⟩
  | Send dst pid msg _ =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
      fun op hop => by simp at hop; rcases hop with rfl | rfl <;> exact Or.inr ⟨_, rfl⟩, trivial⟩
  | RecvRemove | HeapCheck _ =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop, trivial⟩
  | Line _ =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun op hop => by simp at hop; subst hop; exact Or.inl ⟨_, rfl⟩, trivial⟩
  | RedsCheck cost =>
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inr (Or.inl ⟨cost.val, rfl, rfl⟩)
  | _ => simp [instr] at hS

end BeamcProofs.Opt.Extracted.CoreToFullSsa
