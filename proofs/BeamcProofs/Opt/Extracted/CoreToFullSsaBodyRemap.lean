import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Internal

private theorem arith_pair
    {fS fT : ssa.SsaFunction} {base : Nat} {entryS entryT : List ssa.ValId}
    {op : I64Op} {dst lhs rhs : ssa.ValId} {fail fail' : Option ssa.BlockId}
    {blkS blkT : Block}
    (sameType : isI64 fT dst = isI64 fS dst) (sameExit : fail'.isNone = fail.isNone)
    (haS : arith fS base entryS op dst lhs rhs fail = some blkS)
    (haT : arith fT base entryT op dst lhs rhs fail' = some blkT) :
  ∃ (pbS pbT : PrimBlock) (exS exT : Option Nat),
    blkS = .prim pbS ∧ blkT = .prim pbT ∧
    pbS.op = pbT.op ∧ pbS.replacements = [slot entryS dst] ∧ pbT.replacements = [slot entryT dst] ∧
    pbS.args = [operand entryS lhs, operand entryS rhs] ∧
    pbT.args = [operand entryT lhs, operand entryT rhs] ∧
    continuation fS base fail = some exS ∧ continuation fT base fail' = some exT ∧
    pbS.failBlock = exS ∧ pbT.failBlock = exT := by
  unfold arith at haS haT
  simp only [sameType, sameExit, Bind.bind, Option.bind] at haS haT
  cases hcS : continuation fS base fail <;> simp only [hcS] at haS
  · cases haS
  · cases hcT : continuation fT base fail' <;> simp only [hcT] at haT
    · cases haT
    · simp only [Option.pure_def, Option.some.injEq] at haS haT
      cases haS; cases haT
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Structural correspondence for `CoreToFullSsa.instr` across block-remapped functions
(`fS → fT` with matching `val_types` prefix, different entry parameters `entryS → entryT`,
and `opt.ir.instr_remap_blocks oi map = ok ri`). -/
protected theorem instr_remap_body_info
    {fS fT : ssa.SsaFunction} {base : Nat} {entryS entryT : List ssa.ValId}
    {oi ri : ssa.SsaInstr} {map : Slice U32} {linkS linkT : Link} {blkS blkT : Block}
    {Rel : Nat → Nat → Nat → Nat → Prop}
    (hrm : opt.ir.instr_remap_blocks oi map = ok ri)
    (hS : instr fS base entryS oi linkS = some blkS)
    (hT : instr fT base entryT ri linkT = some blkT)
    (hmodF : fT.mod_atom = fS.mod_atom)
    (hvt : ∀ v : ssa.ValId, v.val < fS.val_types.val.length →
      fT.val_types.val[v.val]? = fS.val_types.val[v.val]?)
    (hdefB : ∀ v ∈ instrDests oi, v.val < fS.val_types.val.length)
    (huseB : ∀ v ∈ instrOperands oi, v.val < fS.val_types.val.length)
    (hlit : ∀ id, linkT.literal id = linkS.literal id)
    (hcallee : ∀ id cS pcS, linkS.callee id = some (cS, pcS) →
      ∃ cT pcT, linkT.callee id = some (cT, pcT) ∧
        cT.mod_atom = cS.mod_atom ∧ cT.fun_atom = cS.fun_atom ∧
        cT.conv = cS.conv ∧ cT.param_types = cS.param_types ∧ cT.ret_types = cS.ret_types ∧
        (cS.mod_atom.val = fS.mod_atom.val → Rel fS.mod_atom.val pcS pcT cS.param_types.val.length))
    (hexp : ∀ m n a, linkT.exportId m n a = linkS.exportId m n a)
    (hfuns : ∀ m idx feS, linkS.funs m idx = some feS →
      ∃ feT, linkT.funs m idx = some feT ∧ feT.signature = feS.signature)
    (hkey : linkT.funIndex = linkS.funIndex := by rfl) :
    (∃ pbS pbT, blkS = .prim pbS ∧ blkT = .prim pbT ∧
      pbS.op = pbT.op ∧
      pbS.replacements = (instrDests oi).map (slot entryS) ∧
      pbT.replacements = (instrDests oi).map (slot entryT) ∧
      ((pbS.args = pbT.args ∧ ∀ op ∈ pbS.args, ∃ v, op = .constant v) ∨
       (∃ us : List ssa.ValId, (∀ u ∈ us, u ∈ instrOperands oi) ∧
         pbS.args = us.map (operand entryS) ∧ pbT.args = us.map (operand entryT))) ∧
      (match pbS.failBlock, pbT.failBlock with
        | none, none => True
        | some pS, some pT =>
          ∃ fb fb' : ssa.BlockId,
            instrFailBlock oi = some fb ∧
            map.val[fb.val]? = some fb' ∧
            fS.blocks.val[fb.val]?.isSome = true ∧
            pS = blockPc fS base fb.val ∧ pT = blockPc fT base fb'.val
        | _, _ => False)) ∨
    (∃ cost, blkS = .control (.checkReductions cost) ∧ blkT = .control (.checkReductions cost) ∧ instrDests oi = []) ∨
    (∃ (sp tp : Nat) (reps : Option (List CallRep)) (args : List ssa.ValId),
      (∀ u ∈ args, u ∈ instrOperands oi) ∧
      blkS = .control (match reps with
        | none => .callDirect sp (args.map (operand entryS)) (.keepMany ((instrDests oi).map (slot entryS)))
        | some r => .callWorker sp r (args.map (operand entryS)) (.keepMany ((instrDests oi).map (slot entryS)))) ∧
      blkT = .control (match reps with
        | none => .callDirect tp (args.map (operand entryT)) (.keepMany ((instrDests oi).map (slot entryT)))
        | some r => .callWorker tp r (args.map (operand entryT)) (.keepMany ((instrDests oi).map (slot entryT)))) ∧
      Rel fS.mod_atom.val sp tp args.length) ∨
    (∃ (m n : Nat) (args : List ssa.ValId),
      (∀ u ∈ args, u ∈ instrOperands oi) ∧
      ((blkS = .control (.callImport m n (args.map (operand entryS)) (.keepMany ((instrDests oi).map (slot entryS)))) ∧
        blkT = .control (.callImport m n (args.map (operand entryT)) (.keepMany ((instrDests oi).map (slot entryT))))) ∨
       (∃ d, instrDests oi = [d] ∧
        blkS = .control (.callImport m n (args.map (operand entryS)) (.keep (slot entryS d))) ∧
        blkT = .control (.callImport m n (args.map (operand entryT)) (.keep (slot entryT d)))))) ∨
    (∃ (fn : ssa.ValId) (args : List ssa.ValId) (d : ssa.ValId),
      instrDests oi = [d] ∧ fn ∈ instrOperands oi ∧ (∀ u ∈ args, u ∈ instrOperands oi) ∧
      blkS = .control (.callClosure (operand entryS fn) (args.map (operand entryS)) (.keep (slot entryS d))) ∧
      blkT = .control (.callClosure (operand entryT fn) (args.map (operand entryT)) (.keep (slot entryT d)))) ∨
    (∃ (mv fv : ssa.ValId) (args : List ssa.ValId) (d : ssa.ValId),
      instrDests oi = [d] ∧ mv ∈ instrOperands oi ∧ fv ∈ instrOperands oi ∧ (∀ u ∈ args, u ∈ instrOperands oi) ∧
      blkS = .control (.callApply (operand entryS mv) (operand entryS fv) (args.map (operand entryS)) (.keep (slot entryS d))) ∧
      blkT = .control (.callApply (operand entryT mv) (operand entryT fv) (args.map (operand entryT)) (.keep (slot entryT d)))) := by
  have hvtEq : ∀ v, v.val < fS.val_types.val.length → valueType fT v = valueType fS v :=
    fun v hv => hvt v hv
  have hisI64Eq : ∀ v, v.val < fS.val_types.val.length → isI64 fT v = isI64 fS v := by
    intro v hv; simp [isI64, hvtEq v hv]
  have hsmallEq : ∀ dst n, dst.val < fS.val_types.val.length → smallValue fT dst n = smallValue fS dst n := by
    intro dst n hd; simp [smallValue, hvtEq dst hd]
  have hcontNone : ∀ exS exT, continuation fS base none = some exS → continuation fT base none = some exT →
      exS = none ∧ exT = none := by
    intro exS exT h1 h2; cases h1; cases h2; exact ⟨rfl, rfl⟩
  have hcontSome : ∀ (fb fb' : ssa.BlockId) exS exT,
      continuation fS base (some fb) = some exS → continuation fT base (some fb') = some exT →
      fS.blocks.val[fb.val]?.isSome = true ∧
      exS = some (blockPc fS base fb.val) ∧ exT = some (blockPc fT base fb'.val) := by
    intro fb fb' exS exT h1 h2
    unfold continuation at h1 h2
    cases hbS : fS.blocks.val[fb.val]? with
    | none => simp [hbS] at h1
    | some bS =>
      simp only [hbS, Bind.bind, Option.bind] at h1
      split at h1
      · cases hbT : fT.blocks.val[fb'.val]? with
        | none => simp [hbT] at h2
        | some bT =>
          simp only [hbT, Bind.bind, Option.bind] at h2
          split at h2
          · cases h1; cases h2; exact ⟨by simp, rfl, rfl⟩
          · cases h2
      · cases h1
  have hrmNone : opt.ir.instr_side_exit oi = ok none → ri = oi := by
    intro hse
    unfold opt.ir.instr_remap_blocks at hrm
    rw [hse] at hrm; simp only [bind_ok, Result.ok.injEq] at hrm; exact hrm.symm
  have hrmSome : ∀ fb : ssa.BlockId, opt.ir.instr_side_exit oi = ok (some fb) →
      ∃ fb' : ssa.BlockId, map.val[fb.val]? = some fb' ∧ opt.ir.set_side_exit oi fb' = ok ri := by
    intro fb hse
    unfold opt.ir.instr_remap_blocks at hrm
    rw [hse] at hrm; simp only [bind_ok, lift] at hrm
    rw [BeamcProofs.Ssa.bind_eq_ok] at hrm
    obtain ⟨nb, hnb, hset⟩ := hrm
    unfold Slice.index_usize at hnb
    split at hnb
    · simp at hnb
    · rename_i v hget
      have hv : v = nb := Result.ok_injective hnb
      subst hv
      have hcast : (UScalar.cast .Usize fb).val = fb.val := by scalar_tac
      exact ⟨v, by simpa [hcast] using hget, hset⟩
  cases oi with
  | ConstSmall dst n =>
    have hri := hrmNone (by rfl); subst ri
    have hd := hdefB dst (by simp [instrDests])
    simp only [instr, hsmallEq dst n.val hd, Bind.bind, Option.bind] at hS hT
    cases hs : smallValue fS dst n.val <;> simp only [hs] at hS hT
    · cases hS
    · cases hS; cases hT
      exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun op h => by simp at h; subst h; exact ⟨_, rfl⟩⟩, trivial⟩
  | ConstAtom dst atom | ConstNil dst =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun op h => by simp at h; subst h; exact ⟨_, rfl⟩⟩, trivial⟩
  | ConstLiteral dst id =>
    have hri := hrmNone (by rfl); subst ri
    have hd := hdefB dst (by simp [instrDests])
    simp only [instr, hvtEq dst hd, hlit, Bind.bind, Option.bind] at hS hT
    cases hvt0 : valueType fS dst <;> simp only [hvt0] at hS hT
    · cases hS
    · rename_i ty; cases ty <;> simp only at hS hT
      all_goals try cases hS
      cases hl : linkS.literal id.val <;> simp only [hl] at hS hT
      · cases hS
      · cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun op h => by simp at h; subst h; exact ⟨_, rfl⟩⟩, trivial⟩
  | ConstFloatBits dst bits =>
    have hri := hrmNone (by rfl); subst ri
    have hd := hdefB dst (by simp [instrDests])
    simp only [instr, hvtEq dst hd] at hS hT
    cases hvt0 : valueType fS dst <;> simp only [hvt0] at hS hT
    · cases hS
    · rename_i ty; cases ty <;> simp only at hS hT
      all_goals try cases hS
      all_goals (cases hT; exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
        Or.inl ⟨rfl, fun op h => by simp at h; subst h; exact ⟨_, rfl⟩⟩, trivial⟩)
  | BoxI64 dst src | TupleGet dst src _ | ConsHead dst src | ConsTail dst src =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨[src], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩, trivial⟩
  | UnboxI64 dst src fail =>
    obtain ⟨fb', hmapFb, hset⟩ := hrmSome fail (by rfl)
    simp only [opt.ir.set_side_exit, Result.ok.injEq] at hset; subst ri
    simp only [instr, Bind.bind, Option.bind] at hS hT
    cases hcS : continuation fS base (some fail) <;> simp only [hcS] at hS
    · cases hS
    · cases hcT : continuation fT base (some fb') <;> simp only [hcT] at hT
      · cases hT
      · obtain ⟨his, rfl, rfl⟩ := hcontSome fail fb' _ _ hcS hcT
        cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨[src], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩,
          ⟨fail, fb', rfl, hmapFb, his, rfl, rfl⟩⟩
  | Add dst lhs rhs fail | Sub dst lhs rhs fail | Mul dst lhs rhs fail =>
    have hd := hdefB dst (by simp [instrDests])
    cases fail with
    | none =>
      have hri := hrmNone (by rfl); subst ri
      obtain ⟨pbS, pbT, exS, exT, h1, h2, h3, h4, h5, h6, h7, hcS, hcT, hfbS, hfbT⟩ :=
        arith_pair (hisI64Eq _ hd) (by rfl) hS hT
      obtain ⟨rfl, rfl⟩ := hcontNone exS exT hcS hcT
      exact Or.inl ⟨pbS, pbT, h1, h2, h3, h4, h5,
        Or.inr ⟨[lhs, rhs], fun u hu => by simpa [instrOperands] using hu, h6, h7⟩, by rw [hfbS, hfbT]; trivial⟩
    | some fb =>
      obtain ⟨fb', hmapFb, hset⟩ := hrmSome fb (by rfl)
      simp only [opt.ir.set_side_exit, core.option.Option.is_some, Option.isSome_some, ↓reduceIte,
        Result.ok.injEq] at hset
      have hri : ri = _ := hset.symm; rw [hri] at hT
      obtain ⟨pbS, pbT, exS, exT, h1, h2, h3, h4, h5, h6, h7, hcS, hcT, hfbS, hfbT⟩ :=
        arith_pair (hisI64Eq _ hd) (by rfl) hS hT
      obtain ⟨his, rfl, rfl⟩ := hcontSome fb fb' exS exT hcS hcT
      exact Or.inl ⟨pbS, pbT, h1, h2, h3, h4, h5,
        Or.inr ⟨[lhs, rhs], fun u hu => by simpa [instrOperands] using hu, h6, h7⟩,
        by rw [hfbS, hfbT]; exact ⟨fb, fb', rfl, hmapFb, his, rfl, rfl⟩⟩
  | IntDiv dst lhs rhs fail | IntRem dst lhs rhs fail =>
    have hd := hdefB dst (by simp [instrDests])
    have hl := huseB lhs (by simp [instrOperands])
    have hr := huseB rhs (by simp [instrOperands])
    obtain ⟨fb', hmapFb, hset⟩ := hrmSome fail (by rfl)
    simp only [opt.ir.set_side_exit, Result.ok.injEq] at hset; subst ri
    simp only [instr, divide, hvtEq _ hd, hvtEq _ hl, hvtEq _ hr, Bind.bind, Option.bind] at hS hT
    cases h1 : valueType fS dst <;> cases h2 : valueType fS lhs <;> cases h3 : valueType fS rhs <;>
      simp only [h1, h2, h3] at hS hT
    all_goals try cases hS
    all_goals
      rename_i t1 t2 t3
      cases t1 <;> cases t2 <;> cases t3 <;> simp only at hS hT
      all_goals try cases hS
      all_goals
        (cases hcS : continuation fS base (some fail) <;> simp only [hcS] at hS
         · cases hS
         · cases hcT : continuation fT base (some fb') <;> simp only [hcT] at hT
           · cases hT
           · obtain ⟨his, rfl, rfl⟩ := hcontSome fail fb' _ _ hcS hcT
             cases hS; cases hT
             exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
               Or.inr ⟨[lhs, rhs], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩,
               ⟨fail, fb', rfl, hmapFb, his, rfl, rfl⟩⟩)
  | CmpEq dst lhs rhs =>
    have hri := hrmNone (by rfl); subst ri
    have hd := hdefB dst (by simp [instrDests])
    have hl := huseB lhs (by simp [instrOperands])
    have hr := huseB rhs (by simp [instrOperands])
    simp only [instr, hisI64Eq _ hl, hisI64Eq _ hr, hvtEq _ hd] at hS hT
    split at hS
    · rename_i hcond; simp only [hcond, ↓reduceIte] at hT
      cases hi : intComparison true (valueType fS dst) <;> simp only [hi, Option.map_none, Option.map_some] at hS hT
      · cases hS
      · cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨[lhs, rhs], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩, trivial⟩
    · cases hS
  | CmpLt dst lhs rhs =>
    have hri := hrmNone (by rfl); subst ri
    have hd := hdefB dst (by simp [instrDests])
    have hl := huseB lhs (by simp [instrOperands])
    have hr := huseB rhs (by simp [instrOperands])
    simp only [instr, hisI64Eq _ hl, hisI64Eq _ hr, hvtEq _ hd] at hS hT
    split at hS
    · rename_i hcond; simp only [hcond, ↓reduceIte] at hT
      cases hi : intComparison false (valueType fS dst) <;> simp only [hi, Option.map_none, Option.map_some] at hS hT
      · cases hS
      · cases hS; cases hT
        exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨[lhs, rhs], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩, trivial⟩
    · cases hS
  | Prim dsts op args fail =>
    cases fail with
    | none =>
      have hri := hrmNone (by rfl); subst ri
      simp only [instr] at hS hT
      cases hop : op with
      | Bif idx m n =>
        rw [hop] at hS hT; dsimp only at hS hT
        cases hds : dsts.val with
        | nil => simp [hds] at hS
        | cons d rest =>
          cases rest with
          | cons _ _ => simp [hds] at hS
          | nil =>
            simp only [hds, Option.some.injEq] at hS hT; subst hS; subst hT
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, args.val, fun u hu => hu,
              Or.inr ⟨d, by simp [instrDests, hds], rfl, rfl⟩⟩)))
      | _ =>
        rw [hop] at hS hT
        simp only [Bind.bind, Option.bind] at hS hT
        cases hp : prim _ with
        | none => rw [hp] at hS; cases hS
        | some trOp =>
          rw [hp] at hS hT; dsimp only at hS hT
          cases hcS : continuation fS base none <;> simp only [hcS] at hS
          · cases hS
          · cases hcT : continuation fT base none <;> simp only [hcT] at hT
            · cases hT
            · obtain ⟨rfl, rfl⟩ := hcontNone _ _ hcS hcT
              have hrep := fun p => resultRep_congr (f := fS) (g := fT) (dsts := dsts.val)
                (fun d hd => hvtEq d (hdefB d (by simpa [instrDests] using hd))) p
              simp only [hrep] at hT
              cases hS; cases hT
              exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
                Or.inr ⟨args.val, fun u hu => hu, rfl, rfl⟩, trivial⟩
    | some fb =>
      obtain ⟨fb', hmapFb, hset⟩ := hrmSome fb (by rfl)
      simp only [opt.ir.set_side_exit, core.option.Option.is_some, Option.isSome_some, ↓reduceIte,
        Result.ok.injEq] at hset
      have hri : ri = .Prim dsts op args (some fb') := hset.symm; rw [hri] at hT
      simp only [instr, Bind.bind, Option.bind] at hS hT
      cases hp : prim op <;> simp only [hp] at hS hT
      · cases hS
      · cases hcS : continuation fS base (some fb) <;> simp only [hcS] at hS
        · cases hS
        · cases hcT : continuation fT base (some fb') <;> simp only [hcT] at hT
          · cases hT
          · obtain ⟨his, rfl, rfl⟩ := hcontSome fb fb' _ _ hcS hcT
            have hrep := fun p => resultRep_congr (f := fS) (g := fT) (dsts := dsts.val)
              (fun d hd => hvtEq d (hdefB d (by simpa [instrDests] using hd))) p
            simp only [hrep] at hT
            cases hS; cases hT
            exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
              Or.inr ⟨args.val, fun u hu => hu, rfl, rfl⟩,
              ⟨fb, fb', rfl, hmapFb, his, rfl, rfl⟩⟩
  | CallDirect dsts id args fail =>
    cases fail with
    | some _ => simp [instr] at hS
    | none =>
      have hri := hrmNone (by rfl); subst ri
      simp only [instr, Option.map_eq_some_iff] at hS hT
      obtain ⟨tS, hdS, hblkS⟩ := hS
      obtain ⟨tT, hdT, hblkT⟩ := hT
      subst hblkS; subst hblkT
      rw [hmodF] at hdT
      rcases CoreToFullSsa.directCall_relocate_entry_info hdS hdT hcallee hexp with
        ⟨sp, tp, reps, htS, htT, hrel⟩ | ⟨m, n, htS, htT⟩
      · subst htS; subst htT
        exact Or.inr (Or.inr (Or.inl ⟨sp, tp, reps, args.val, fun u hu => hu,
          by cases reps <;> rfl, by cases reps <;> rfl, hrel⟩))
      · subst htS; subst htT
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n, args.val, fun u hu => hu, Or.inl ⟨rfl, rfl⟩⟩)))
  | CallBif dst m n args fail =>
    cases fail with
    | some _ => simp [instr] at hS
    | none =>
      have hri := hrmNone (by rfl); subst ri
      simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m.val, n.val, args.val, fun u hu => hu, Or.inr ⟨dst, rfl, rfl, rfl⟩⟩)))
  | CallFun dst fv args fail =>
    cases fail with
    | some _ => simp [instr] at hS
    | none =>
      have hri := hrmNone (by rfl); subst ri
      simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fv, args.val, dst, rfl,
        by simp [instrOperands], fun u hu => by simp [instrOperands, hu], rfl, rfl⟩))))
  | CallApply dst mv fv args fail =>
    cases fail with
    | some _ => simp [instr] at hS
    | none =>
      have hri := hrmNone (by rfl); subst ri
      simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mv, fv, args.val, dst, rfl,
        by simp [instrOperands], by simp [instrOperands], fun u hu => by simp [instrOperands, hu], rfl, rfl⟩))))
  | MakeFun dst id free =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Bind.bind, Option.bind] at hS hT
    cases hcS : linkS.callee id with
    | none => rw [hcS] at hS; cases hS
    | some pS =>
      cases pS with
      | mk cS pcS =>
        obtain ⟨cT, pcT, hcT, hmod, _, _, _, _, _⟩ := hcallee id cS pcS hcS
        rw [hcS] at hS; rw [hcT] at hT; dsimp only at hS hT
        cases hfS : linkS.funs cS.mod_atom.val (linkS.closureKey cS.mod_atom.val id.val) with
        | none => rw [hfS] at hS; cases hS
        | some feS =>
          obtain ⟨feT, hfT, hsig⟩ := hfuns cS.mod_atom.val _ feS hfS
          have hck : linkT.closureKey = linkS.closureKey := by
            funext m i; simp only [CoreToFullSsa.Link.closureKey, hkey]
          rw [hfS] at hS; rw [hmod, hck, hfT] at hT; dsimp only at hS hT
          rw [hsig] at hT
          split at hS
          · rename_i hcap
            simp only [hcap, ↓reduceIte] at hT
            cases hS; cases hT
            exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
              Or.inr ⟨free.val, fun u hu => hu, rfl, rfl⟩, trivial⟩
          · cases hS
  | MakeTuple dst args _ =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨args.val, fun u hu => hu, rfl, rfl⟩, trivial⟩
  | Send dst pid msg _ =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl,
      Or.inr ⟨[pid, msg], fun u hu => by simpa [instrOperands] using hu, rfl, rfl⟩, trivial⟩
  | RecvRemove | HeapCheck _ =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun op h => by simp at h⟩, trivial⟩
  | Line _ =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, fun op h => by simp at h; subst h; exact ⟨_, rfl⟩⟩, trivial⟩
  | RedsCheck cost =>
    have hri := hrmNone (by rfl); subst ri
    simp only [instr, Option.some.injEq] at hS hT; subst hS; subst hT
    exact Or.inr (Or.inl ⟨cost.val, rfl, rfl, rfl⟩)
  | _ => simp [instr] at hS

end BeamcProofs.Opt.Extracted.CoreToFullSsa
