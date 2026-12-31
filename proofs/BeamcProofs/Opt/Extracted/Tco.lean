import BeamcProofs.Ssa.VerifyReds
import BeamcProofs.Opt.PassSound.Tco

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Opt.Extracted

open BeamcCore.Opt
open BeamcProofs.Ssa (IsCharge edgeOf instr_edge_eq bind_eq_ok loop_ind sidx_ok add1_ok
  spec_iff_ok push_ok)

/-- A check that charges before any possible departure from the old entry
block. A zero-cost check and a check after a side exit cannot justify
eliminating the charge at the tail site. -/
def EntryCharges (instrs : List ssa.SsaInstr) : Prop :=
  ∃ k, ∃ hk : k < instrs.length, IsCharge instrs[k] ∧
    ∀ j (hj : j < instrs.length), j < k → edgeOf instrs[j] = none

private def chargeTest : ssa.SsaInstr → Bool
  | .RedsCheck cost => decide (0 < cost.val)
  | _ => false

private theorem chargeTest_iff (instr : ssa.SsaInstr) :
    chargeTest instr = true ↔ IsCharge instr := by
  cases instr <;> simp [chargeTest, IsCharge]

private def entryDecision (instr : ssa.SsaInstr) : Option Bool :=
  if chargeTest instr then some true
  else if (edgeOf instr).isSome then some false
  else none

private theorem entry_charge_decision_eq (instr : ssa.SsaInstr) :
    opt.tco.entry_charge_decision instr = ok (entryDecision instr) := by
  have ok_if (test : Prop) [Decidable test] (yes no : Option Bool) :
      (if test then ok yes else ok no) = ok (if test then yes else no) := by
    by_cases h : test <;> simp [h]
  cases instr <;> simp [opt.tco.entry_charge_decision, entryDecision, chargeTest,
    instr_edge_eq, edgeOf, bind_ok, core.option.Option.is_some] <;> apply ok_if

private theorem entryDecision_yes {instr : ssa.SsaInstr}
    (h : entryDecision instr = some true) : IsCharge instr := by
  apply (chargeTest_iff instr).mp
  unfold entryDecision at h
  split at h
  · assumption
  · split at h <;> simp at h

private theorem entryDecision_continue {instr : ssa.SsaInstr}
    (h : entryDecision instr = none) : edgeOf instr = none := by
  cases hEdge : edgeOf instr with
  | none => rfl
  | some _ =>
    simp only [entryDecision, hEdge, Option.isSome_some, ↓reduceIte] at h
    split at h <;> simp at h

/-- The actual Rust entry scan only accepts when a positive reduction check
precedes all mid-block exits. -/
theorem entry_charges_all_edges_sound (instrs : Slice ssa.SsaInstr)
    (h : opt.tco.entry_charges_all_edges instrs = ok true) :
    EntryCharges instrs.val := by
  unfold opt.tco.entry_charges_all_edges opt.tco.entry_charges_all_edges_loop at h
  refine loop_ind _ (fun k : Std.Usize => instrs.val.length - k.val)
    (fun k => ∀ j (hj : j < instrs.val.length), j < k.val → edgeOf instrs.val[j] = none)
    (fun result => result = true → EntryCharges instrs.val) ?_ _ _
    (fun _ _ hj => by simp at hj) h rfl
  intro k hk
  constructor
  · intro y hy
    simp only [opt.tco.entry_charges_all_edges_loop.body] at hy
    split at hy
    · rw [bind_eq_ok] at hy
      obtain ⟨instr, hr, hy⟩ := hy
      obtain ⟨hi, rfl⟩ := sidx_ok _ _ _ hr
      rw [entry_charge_decision_eq, bind_ok] at hy
      cases hed : entryDecision instrs.val[k.val] with
      | none => simp [hed, bind_eq_ok] at hy
      | some decision =>
        simp [hed] at hy
        rintro rfl
        exact ⟨k.val, hi, entryDecision_yes (hed.trans (congrArg some hy)), hk⟩
    · simp at hy
      simp [← hy]
  · intro k' hnext
    simp only [opt.tco.entry_charges_all_edges_loop.body] at hnext
    split at hnext
    · rw [bind_eq_ok] at hnext
      obtain ⟨instr, hr, hnext⟩ := hnext
      obtain ⟨hi, rfl⟩ := sidx_ok _ _ _ hr
      rw [entry_charge_decision_eq, bind_ok] at hnext
      cases hed : entryDecision instrs.val[k.val] with
      | some decision => simp [hed] at hnext
      | none =>
        simp only [hed] at hnext
        rw [bind_eq_ok] at hnext
        obtain ⟨k₁, hsucc, hnext⟩ := hnext
        simp at hnext
        subst k₁
        have hval := add1_ok _ _ hsucc
        refine ⟨?_, by omega⟩
        intro j hj hjk
        by_cases he : j = k.val
        · subst j
          exact entryDecision_continue hed
        · exact hk j hj (by omega)
    · simp at hnext

theorem val_ids_clone (v : alloc.vec.Vec ssa.ValId) :
    alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone v = ok v := by
  have hclone := Slice.clone_spec (s := v.slice)
    (clone := ssa.ValId.Insts.CoreCloneClone.clone) (fun _ _ => rfl)
  obtain ⟨s, hs, he⟩ := (spec_iff_ok _ _).mp hclone
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone ssa.ValId.Insts.CoreCloneClone.clone v.slice) _ = _
  rw [hs, bind_ok]

/-- Whether a self tail call passing `args` fits parameters `params` under `vt`: the guard of
`rewrite_tail` (`is_fitting_self_tail`), the verifier's own `check_args_types`. -/
noncomputable def TailFits (vt : alloc.vec.Vec ssa.ValType) (params : alloc.vec.Vec ssa.ValId)
    (args : alloc.vec.Vec ssa.ValId) : Bool :=
  open Classical in
  decide (ssa.verify.check_args_types vt.deref params.deref args.deref = ok 0#u8)

theorem is_fitting_self_tail_spec {term : ssa.SsaTerm} {me : ssa.FuncId}
    {vt : alloc.vec.Vec ssa.ValType} {params : alloc.vec.Vec ssa.ValId} {b : Bool}
    (h : opt.tco.is_fitting_self_tail term me vt.deref params.deref = ok b) :
    ∀ args, term = .TailCallDirect me args → b = TailFits vt params args := by
  intro args ht
  subst ht
  unfold opt.tco.is_fitting_self_tail at h
  simp only [ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq, bind_ok, decide_true, ↓reduceIte] at h
  rw [bind_eq_ok] at h
  obtain ⟨i, hi, h⟩ := h
  have hb := (Result.ok_injective h).symm
  subst hb
  unfold TailFits
  have hok : ssa.verify.VERIFY_OK = (0#u8 : Std.U8) := by
    unfold ssa.verify.VERIFY_OK; rfl
  rw [hok]
  by_cases he : i = 0#u8
  · subst he; simp [hi]
  · have : ¬ (ssa.verify.check_args_types vt.deref params.deref args.deref = ok 0#u8) := by
      rw [hi]; intro h'; exact he (Result.ok_injective h')
    simp [he, this]

theorem TailFits.check {vt : alloc.vec.Vec ssa.ValType} {params args : alloc.vec.Vec ssa.ValId}
    (h : TailFits vt params args = true) :
    ssa.verify.check_args_types vt.deref params.deref args.deref = ok 0#u8 := by
  unfold TailFits at h
  open Classical in exact of_decide_eq_true h

/-- Exact block-level effect of the Rust rewrite. A self tail call whose arguments fit
(`fits`) becomes a jump: the instruction prefix and parameters remain intact, and the new
jump passes the tail call's argument vector to the supplied header. Any other block,
including a self tail call that does not fit, is unchanged. -/
def TailRewrite (block : ssa.SsaBlock) (me : ssa.FuncId) (header : ssa.BlockId)
    (entryHasReds : Bool) (fits : alloc.vec.Vec ssa.ValId → Bool) (count : Std.U32)
    (out : ssa.SsaBlock) : Prop :=
  match block.term with
  | .TailCallDirect callee args =>
    if callee = me ∧ fits args = true then
      count = 1#u32 ∧ out.id = block.id ∧ out.params = block.params ∧
      out.term = .Jump header args ∧
      out.instrs.val = block.instrs.val ++
        (if entryHasReds then [] else [.RedsCheck 1#u32])
    else count = 0#u32 ∧ out = block
  | _ => count = 0#u32 ∧ out = block

theorem rewrite_tail_sound (block : ssa.SsaBlock) (me : ssa.FuncId) (header : ssa.BlockId)
    (entryHasReds : Bool) (fitsB : Bool) (fits : alloc.vec.Vec ssa.ValId → Bool)
    (hfit : ∀ args, block.term = .TailCallDirect me args → fitsB = fits args)
    {count : Std.U32} {out : ssa.SsaBlock}
    (h : opt.tco.rewrite_tail block me header entryHasReds fitsB = ok (count, out)) :
    TailRewrite block me header entryHasReds fits count out := by
  unfold opt.tco.rewrite_tail at h
  unfold TailRewrite
  cases ht : block.term <;> simp only [ht] at h ⊢ <;>
    try (simpa using h.symm)
  case TailCallDirect callee args =>
    simp only [ssa.FuncId.Insts.CoreCmpPartialEqFuncId.eq, bind_ok] at h
    by_cases he : callee = me
    · subst he
      have hf := hfit args ht
      cases hfb : fitsB
      · rw [hfb] at hf
        simp only [decide_true, ↓reduceIte, Bool.false_eq_true] at h
        simp only [← hf, Bool.false_eq_true, and_false, ↓reduceIte]
        simpa [hfb] using h.symm
      · rw [hfb] at hf
        simp only [decide_true, ↓reduceIte, hfb, val_ids_clone, bind_ok] at h
        simp only [← hf, and_self, ↓reduceIte]
        cases entryHasReds
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          rw [bind_eq_ok] at h
          obtain ⟨v, hv, h⟩ := h
          simp only [Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl, rfl, rfl, push_ok _ _ _ hv⟩
        · simp at h
          obtain ⟨rfl, rfl⟩ := h
          simp
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, false_and] at h ⊢
      simpa using h.symm

/-- Each rewritten self tail call either charges at its own site or enters
an old entry that charges before it can transfer control. -/
theorem rewritten_tail_charges {block out : ssa.SsaBlock} {me : ssa.FuncId}
    {header : ssa.BlockId} {entryHasReds : Bool} {entry : Slice ssa.SsaInstr}
    {args : alloc.vec.Vec ssa.ValId} {count : Std.U32}
    (ht : block.term = .TailCallDirect me args)
    (hguard : opt.tco.entry_charges_all_edges entry = ok entryHasReds)
    (h : opt.tco.rewrite_tail block me header entryHasReds true = ok (count, out)) :
    EntryCharges entry.val ∨
      out.instrs.val = block.instrs.val ++ [.RedsCheck 1#u32] := by
  have hr := rewrite_tail_sound _ _ _ _ true (fun _ => true) (fun _ _ => rfl) h
  simp only [TailRewrite, ht, and_self, ↓reduceIte] at hr
  cases entryHasReds
  · exact .inr hr.2.2.2.2
  · exact .inl (entry_charges_all_edges_sound _ hguard)

section Simulation

open BeamcProofs.Spec
open BeamcProofs.Opt.PassSound

/-- Forget the old entry's placement in a successful jump. The source tail
call enters block zero, while the target jump enters the relocated body. -/
private def alignEntry : Ssa.StepRes → Ssa.StepRes
  | .next ev state => .next ev { state with block := 0 }
  | other => other

/-- At the terminator of a block rewritten by Rust, the jump and the source
self tail call bind the same arguments in the corresponding entry
parameters. This applies after any inserted scheduling instruction. -/
theorem rewritten_tail_step {block out : ssa.SsaBlock} {me : ssa.FuncId}
    {header : ssa.BlockId} {entryHasReds : Bool} {args : alloc.vec.Vec ssa.ValId}
    {count : Std.U32} {p q : Ssa.Program} {s t : Ssa.State} {exact : Bool}
    (ht : block.term = .TailCallDirect me args)
    (h : opt.tco.rewrite_tail block me header entryHasReds true = ok (count, out))
    (hself : s.func = me.val)
    (hstate : StateRefines AllValues exact s t)
    (hparams : (Ssa.blockOf p s.func 0).map Ssa.Block.params =
      (Ssa.blockOf q t.func header.val).map Ssa.Block.params) :
    out.term = .Jump header args ∧
      ResultRefines AllValues exact
        (Ssa.stepTerm p s (.tailCallDirect me.val (args.val.map (·.val))))
        (alignEntry (Ssa.stepTerm q t (.jump header.val (args.val.map (·.val))))) := by
  have hr := rewrite_tail_sound _ _ _ _ true (fun _ => true) (fun _ _ => rfl) h
  simp only [TailRewrite, ht, and_self, ↓reduceIte] at hr
  refine ⟨hr.2.2.2.1, ?_⟩
  rw [← hself]
  simp only [Ssa.stepTerm, Ssa.gotoEdge]
  cases hvalues : Ssa.getVs s.env (args.val.map (·.val)) with
  | none => exact .stuck _
  | some values =>
    rw [hstate.env.getVs (fun _ _ => trivial) hvalues]
    simp only [Ssa.enterBlock]
    cases hsrc : Ssa.blockOf p s.func 0 with
    | none => exact .stuck _
    | some src =>
      cases hdst : Ssa.blockOf q t.func header.val with
      | none => simp [hsrc, hdst] at hparams
      | some dst =>
        have hp : src.params = dst.params := by simpa [hsrc, hdst] using hparams
        dsimp only
        rw [← hp]
        cases henv : Ssa.setVs (fun _ => none) src.params values with
        | none => exact .stuck _
        | some env =>
          have he : EnvRefines (AllValues s.func) (fun _ => none) t.env := by
            intro _ _ _ hh
            cases hh
          obtain ⟨env', hw, henv'⟩ := he.setVs henv
          rw [hw]
          exact .next rfl ⟨by simp [hstate.func_eq], henv',
            hstate.stack, hstate.reds⟩

end Simulation

end BeamcProofs.Opt.Extracted
