import BeamcProofs.Opt.Preserve.DceStruct
import BeamcProofs.Opt.FullPassSound.Dce.OperandFacts
/-
  The verifier's terminator uses after DCE.

  Every value the verifier reads at a DCE'd terminator is read at the original terminator,
  and is live: a non-edge operand is a terminator root, and a kept edge argument sits at a
  live parameter (a parameter selected by the live mask, an entry parameter, or any
  parameter of a block without dead parameters).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Dce
open BeamcProofs.Opt.FullPassSound.Gvn (verifierTerminatorUses verifier_append_operands)
open BeamcProofs.Opt.Extracted.InstDce (selectArguments)
open BeamcProofs.Opt.Extracted.InstDceLive (TerminatorRoot)

/-! ### The two extracted use enumerators -/

theorem tu_extend_ok (v : alloc.vec.Vec ssa.ValId) (s : Slice ssa.ValId)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone v s = ok w ∧
      w.val = v.val ++ s.val := by
  obtain ⟨c, hc, hcv, _⟩ := (spec_iff_ok _ _).1 (List.clone_spec
    (clone := ssa.ValId.Insts.CoreCloneClone.clone) (l := s.val) (fun _ _ => rfl))
  unfold alloc.vec.Vec.extend_from_slice
  have h' : v.length + s.length ≤ Usize.max := by simpa using h
  rw [dite_eq_left h']
  refine ⟨_, by rw [hc, bind_tc_ok], ?_⟩
  simp [alloc.vec.Vec.from, alloc.vec.Vec.val, hcv]

theorem tu_push_all_ok (s : Slice ssa.ValId) (out : alloc.vec.Vec ssa.ValId)
    (h : out.val.length + s.val.length ≤ Usize.max) :
    ∃ r, opt.ir.push_all s out = ok r ∧ r.val = out.val ++ s.val := by
  obtain ⟨r, hr, hv⟩ := push_all_suffix s out 0#usize (by simpa using h)
  exact ⟨r, hr, by simpa using hv⟩

theorem tu_push_ok (v : alloc.vec.Vec ssa.ValId) (x : ssa.ValId) (h : v.val.length < Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  push_some v x h

/-- The verifier enumerates the operands of a switch-free terminator in `verifierTerminatorUses` order. -/
theorem verify_term_uses_eq {t : ssa.SsaTerm} {values : alloc.vec.Vec ssa.ValId}
    (hs : noSwitch t)
    (computed : ssa.verify.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok values) :
    values.val = verifierTerminatorUses t := by
  cases t
  case Switch => exact hs.elim
  all_goals simp only [verifierTerminatorUses, ssa.verify.term_uses] at computed ⊢
  all_goals
    repeat' first
      | change Std.bind _ _ = _ at computed
        rw [bind_eq_ok] at computed
        obtain ⟨_, more, computed⟩ := computed
        first
        | replace more := push_ok _ _ _ more
        | replace more := verifier_append_operands more
  all_goals
    first
    | replace computed := push_ok _ _ _ computed
    | replace computed := verifier_append_operands computed
    | cases Result.ok_injective computed
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val,
      alloc.vec.Vec.from, Slice.from_val, List.nil_append, List.cons_append]

/-- The verifier's enumeration succeeds when the operand list fits. -/
theorem verify_term_uses_ok (t : ssa.SsaTerm) (hs : noSwitch t)
    (hl : (verifierTerminatorUses t).length ≤ Usize.max) :
    ∃ values, ssa.verify.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok values ∧
      values.val = verifierTerminatorUses t := by
  have one : (1 : Nat) ≤ Usize.max := by scalar_tac
  cases t with
  | Switch => exact hs.elim
  | Unreachable => exact ⟨_, rfl, rfl⟩
  | Return a | Jump _ a | TailCallDirect _ a | TailCallBif _ _ a =>
    simp only [verifierTerminatorUses] at hl ⊢
    obtain ⟨w, hw, hwv⟩ := tu_extend_ok (alloc.vec.Vec.new ssa.ValId) a.deref (by simp)
    exact ⟨w, by simp only [ssa.verify.term_uses]; exact hw, by rw [hwv]; simp⟩
  | Raise _ r =>
    obtain ⟨w, hw, hwv⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) r (by simp; omega)
    exact ⟨w, by simp only [ssa.verify.term_uses]; exact hw, by simpa [verifierTerminatorUses] using hwv⟩
  | Branch c _ ys _ ns =>
    simp only [verifierTerminatorUses, List.length_cons, List.length_append] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) c (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_extend_ok w1 ys.deref (by simp [hw1v]; omega)
    obtain ⟨w3, hw3, hw3v⟩ := tu_extend_ok w2 ns.deref (by simp [hw2v, hw1v]; omega)
    refine ⟨w3, ?_, by simp [hw3v, hw2v, hw1v]⟩
    simp only [ssa.verify.term_uses]
    simp [hw1, hw2, hw3]
  | TailCallApply m fn a =>
    simp only [verifierTerminatorUses, List.length_cons] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) m (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_push_ok w1 fn (by simp [hw1v]; omega)
    obtain ⟨w3, hw3, hw3v⟩ := tu_extend_ok w2 a.deref (by simp [hw2v, hw1v]; omega)
    refine ⟨w3, ?_, by simp [hw3v, hw2v, hw1v]⟩
    simp only [ssa.verify.term_uses]
    simp [hw1, hw2, hw3]
  | TailCallFun fn a =>
    simp only [verifierTerminatorUses, List.length_cons] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) fn (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_extend_ok w1 a.deref (by simp [hw1v]; omega)
    refine ⟨w2, ?_, by simp [hw2v, hw1v]⟩
    simp only [ssa.verify.term_uses]
    simp [hw1, hw2]

/-- The optimizer's enumeration succeeds with the same list when it fits. -/
theorem opt_term_uses_ok (t : ssa.SsaTerm) (hs : noSwitch t)
    (hl : (verifierTerminatorUses t).length ≤ Usize.max) :
    ∃ values, opt.ir.term_uses t (alloc.vec.Vec.new ssa.ValId) = ok values ∧
      values.val = verifierTerminatorUses t := by
  have one : (1 : Nat) ≤ Usize.max := by scalar_tac
  cases t with
  | Switch => exact hs.elim
  | Unreachable => exact ⟨_, rfl, rfl⟩
  | Return a | Jump _ a | TailCallDirect _ a | TailCallBif _ _ a =>
    simp only [verifierTerminatorUses] at hl ⊢
    obtain ⟨w, hw, hwv⟩ := tu_push_all_ok a.deref (alloc.vec.Vec.new ssa.ValId) (by simp)
    exact ⟨w, by simp only [opt.ir.term_uses]; exact hw, by rw [hwv]; simp⟩
  | Raise _ r =>
    obtain ⟨w, hw, hwv⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) r (by simp; omega)
    exact ⟨w, by simp only [opt.ir.term_uses]; exact hw, by simpa [verifierTerminatorUses] using hwv⟩
  | Branch c _ ys _ ns =>
    simp only [verifierTerminatorUses, List.length_cons, List.length_append] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) c (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_push_all_ok ys.deref w1 (by simp [hw1v]; omega)
    obtain ⟨w3, hw3, hw3v⟩ := tu_push_all_ok ns.deref w2 (by simp [hw2v, hw1v]; omega)
    refine ⟨w3, ?_, by simp [hw3v, hw2v, hw1v]⟩
    simp only [opt.ir.term_uses]
    simp [hw1, hw2, hw3]
  | TailCallApply m fn a =>
    simp only [verifierTerminatorUses, List.length_cons] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) m (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_push_ok w1 fn (by simp [hw1v]; omega)
    obtain ⟨w3, hw3, hw3v⟩ := tu_push_all_ok a.deref w2 (by simp [hw2v, hw1v]; omega)
    refine ⟨w3, ?_, by simp [hw3v, hw2v, hw1v]⟩
    simp only [opt.ir.term_uses]
    simp [hw1, hw2, hw3]
  | TailCallFun fn a =>
    simp only [verifierTerminatorUses, List.length_cons] at hl ⊢
    obtain ⟨w1, hw1, hw1v⟩ := tu_push_ok (alloc.vec.Vec.new ssa.ValId) fn (by simp; omega)
    obtain ⟨w2, hw2, hw2v⟩ := tu_push_all_ok a.deref w1 (by simp [hw1v]; omega)
    refine ⟨w2, ?_, by simp [hw2v, hw1v]⟩
    simp only [opt.ir.term_uses]
    simp [hw1, hw2]

/-- A verifier operand of a terminator other than `Jump`/`Branch`/`Switch` is a terminator root. -/
theorem root_of_plain {t : ssa.SsaTerm} (hs : noSwitch t)
    (hj : ∀ d a, t ≠ .Jump d a) (hbr : ∀ c y ys n ns, t ≠ .Branch c y ys n ns)
    (hl : (verifierTerminatorUses t).length ≤ Usize.max)
    {v : ssa.ValId} (hv : v ∈ verifierTerminatorUses t) : TerminatorRoot t v.val := by
  obtain ⟨r, hr, hrv⟩ := opt_term_uses_ok t hs hl
  rw [← hrv] at hv
  cases t with
  | Jump d a => exact (hj d a rfl).elim
  | Branch c y ys n ns => exact (hbr c y ys n ns rfl).elim
  | Switch => exact hs.elim
  | _ =>
    simp only [TerminatorRoot]
    exact ⟨r, hr, (⟨v, hv, rfl⟩ : ∃ x ∈ r.val, x.val = v.val)⟩

theorem noSwitch_of_shape {tf tg : ssa.SsaTerm} (h : termShape tg = termShape tf)
    (hs : noSwitch tf) : noSwitch tg := by
  cases tg <;> cases tf <;> simp_all [termShape, noSwitch]

/-! ### A normal arm after DCE -/

/-- The arguments DCE keeps on a normal arm are original arguments, and live. -/
theorem dce_arm_kept {f g : ssa.SsaFunction} (sel : Selection f g)
    (locations : ProductionDefinitions f sel.defs)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, noSwitch block.term)
    (width : ∀ block ∈ f.blocks.val, block.params.val.length ≤ 2 ^ 32)
    {b : Nat} (hb : b < f.blocks.val.length) {arm : U32} {t : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {args' : List ssa.ValId}
    (listed : (arm, t, args) ∈ referenceArms f.blocks.val[b].term)
    (edge : EdgeOK f t args.val)
    (after : argumentsAt g.blocks b arm = some args') :
    args'.length ≤ args.val.length ∧ ∀ v ∈ args', v ∈ args.val ∧ bmem sel.live v.val = true := by
  obtain ⟨ht, hl, _⟩ := edge
  have harm := dce_arm sel fit supported hb listed ht
  rw [after] at harm
  -- an argument at a live parameter is live
  have argLive : ∀ k (hk : k < args.val.length) (hk' : k < f.blocks.val[t.val].params.val.length),
      bmem sel.live (f.blocks.val[t.val].params.val[k]).val = true →
      bmem sel.live (args.val[k]).val = true := by
    intro k hk hk' needed
    have hb32 : b < 2 ^ UScalarTy.U32.numBits := by change b < 2 ^ 32; omega
    have hk32 : k < 2 ^ UScalarTy.U32.numBits := by
      change k < 2 ^ 32
      have := width _ (List.getElem_mem ht)
      omega
    have hP : (UScalar.ofNatCore b hb32 : U32).val = b := UScalar.ofNatCore_val_eq hb32
    have hK : (UScalar.ofNatCore k hk32 : U32).val = k := UScalar.ofNatCore_val_eq hk32
    exact sel.edge_input_live locations fit supported
      (pred := UScalar.ofNatCore b hb32) (index := UScalar.ofNatCore k hk32)
      (by rw [hP]; exact List.getElem?_eq_getElem hb)
      (List.getElem?_eq_getElem ht) listed
      (by rw [hK]; exact List.getElem?_eq_getElem hk')
      (by rw [hK]; exact List.getElem?_eq_getElem hk) needed
  split at harm
  · -- filtered by the live mask
    simp only [filteredAt, Option.map_some, Option.some.injEq] at harm
    subst harm
    have hlen := select_length sel.live _ args.val hl
    refine ⟨by rw [hlen, ← hl]; exact List.length_filter_le _ _, fun v hv => ?_⟩
    have z := select_zip sel.live _ args.val hl
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hj' : j < (f.blocks.val[t.val].params.val.filter (fun id => bmem sel.live id.val)).length := by
      omega
    have hmem : ((f.blocks.val[t.val].params.val.filter (fun id => bmem sel.live id.val))[j], v) ∈
        (f.blocks.val[t.val].params.val.filter (fun id => bmem sel.live id.val)).zip
          (selectArguments args.val
            (f.blocks.val[t.val].params.val.map (fun id => bmem sel.live id.val)) args.val.length) := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp [hjv]⟩
    rw [z, List.mem_filter] at hmem
    obtain ⟨hz, hlive⟩ := hmem
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hz
    have hk1 : k < args.val.length := by simp at hk; omega
    have hk2 : k < f.blocks.val[t.val].params.val.length := by simp at hk; omega
    simp only [List.getElem_zip, Prod.mk.injEq] at hkv
    obtain ⟨hp, ha⟩ := hkv
    refine ⟨ha ▸ List.getElem_mem hk1, ?_⟩
    rw [← ha]
    apply argLive k hk1 hk2
    rw [hp]
    simpa using hlive
  · -- unchanged
    rename_i c
    cases Option.some.inj harm
    refine ⟨le_refl _, fun v hv => ⟨hv, ?_⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hk2 : k < f.blocks.val[t.val].params.val.length := by omega
    apply argLive k hk hk2
    by_cases t0 : t.val = 0
    · -- the entry block keeps its parameters, all of which are live
      have hentry : f.blocks.val[t.val] = sel.entry := by
        have e := sel.entryAt
        rw [← t0, List.getElem?_eq_getElem ht] at e
        exact Option.some.inj e
      apply sel.abi_param_live
      rw [← hentry]
      exact List.getElem_mem hk2
    · -- no dead parameter
      by_contra hdead
      apply c
      refine ⟨t0, List.any_eq_true.mpr ⟨_, List.getElem_mem hk2, ?_⟩⟩
      simpa using hdead

/-! ### Terminator uses -/

theorem dce_term_uses_key {f g : ssa.SsaFunction} (sel : Selection f g)
    (locations : ProductionDefinitions f sel.defs)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, noSwitch block.term)
    (width : ∀ block ∈ f.blocks.val, block.params.val.length ≤ 2 ^ 32)
    {b : Nat} (hb : b < f.blocks.val.length) {tf tg : ssa.SsaTerm}
    (htf : f.blocks.val[b].term = tf)
    (hshape : termShape tg = termShape tf)
    (argsG : ∀ arm, argumentsAt g.blocks b arm = armArguments tg arm)
    (edge : TermOK f tf)
    (hlenF : (verifierTerminatorUses tf).length ≤ Usize.max) :
    (verifierTerminatorUses tg).length ≤ (verifierTerminatorUses tf).length ∧
      ∀ v ∈ verifierTerminatorUses tg,
        v ∈ verifierTerminatorUses tf ∧ bmem sel.live v.val = true := by
  have noSw : noSwitch tf := htf ▸ supported _ (List.getElem_mem hb)
  have rootLive : ∀ id, TerminatorRoot tf id → bmem sel.live id = true := fun id r =>
    sel.terminator_root_live (List.getElem_mem hb) (htf ▸ r)
  have armK : ∀ {arm : U32} {t : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
      {args' : List ssa.ValId}, (arm, t, args) ∈ referenceArms tf → EdgeOK f t args.val →
      armArguments tg arm = some args' →
      args'.length ≤ args.val.length ∧ ∀ v ∈ args', v ∈ args.val ∧ bmem sel.live v.val = true :=
    fun listed e after => dce_arm_kept sel locations fit supported width hb (htf ▸ listed) e
      (by rw [argsG]; exact after)
  have ne : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by
    unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN; decide
  cases tf <;> cases tg <;> simp only [termShape, reduceCtorEq] at hshape
  all_goals cases hshape
  case Jump.Jump t args args' =>
    obtain ⟨hl, hm⟩ := armK (arm := opt.ir.ARM_JUMP) (args' := args'.val) (by simp [referenceArms]) edge
      (by simp [armArguments])
    exact ⟨hl, hm⟩
  case Branch.Branch c y ys n ns ys' ns' =>
    obtain ⟨-, e1, e2⟩ := edge
    obtain ⟨hl1, hm1⟩ := armK (arm := opt.ir.ARM_THEN) (args' := ys'.val) (by simp [referenceArms]) e1
      (by simp [armArguments])
    obtain ⟨hl2, hm2⟩ := armK (arm := opt.ir.ARM_ELSE) (args' := ns'.val) (by simp [referenceArms]) e2
      (by simp [armArguments, ne])
    simp only [verifierTerminatorUses, List.length_cons, List.length_append, List.mem_cons,
      List.mem_append]
    refine ⟨by omega, fun v hv => ?_⟩
    rcases hv with rfl | hv | hv
    · exact ⟨.inl rfl, rootLive _ rfl⟩
    · exact ⟨.inr (.inl (hm1 v hv).1), (hm1 v hv).2⟩
    · exact ⟨.inr (.inr (hm2 v hv).1), (hm2 v hv).2⟩
  case Switch.Switch => exact noSw.elim
  all_goals
    refine ⟨le_refl _, fun v hv => ⟨hv, rootLive _ (root_of_plain noSw ?_ ?_ hlenF hv)⟩⟩
    · intro _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

/-- Every value the verifier reads at a terminator after DCE is read at the original
terminator and is live. -/
theorem dce_term_uses {f g : ssa.SsaFunction} (sel : FullPassSound.Dce.Selection f g)
    (locations : FullPassSound.Dce.ProductionDefinitions f sel.defs)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ f.blocks.val, FullPassSound.Dce.noSwitch block.term)
    (edges : ∀ b (hb : b < f.blocks.val.length), BeamcProofs.Ssa.TermOK f f.blocks.val[b].term)
    (width : ∀ block ∈ f.blocks.val, block.params.val.length ≤ 2 ^ 32)
    {b : Nat} (hb : b < f.blocks.val.length) (hbg : b < g.blocks.val.length)
    (checked : ∃ uses, ssa.verify.term_uses f.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses) :
    ∃ uses', ssa.verify.term_uses g.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses' ∧
      ∀ v ∈ uses'.val, (∃ uses, ssa.verify.term_uses f.blocks.val[b].term (alloc.vec.Vec.new _) = ok uses ∧
          v ∈ uses.val) ∧
        BeamcCore.Opt.InterfProofs.bmem sel.live v.val = true := by
  have shapes := (parameter_sweep sel fit supported).1
  have hshape := congrArg (fun l => l[b]?) shapes
  simp only [FullPassSound.Dce.shapes, List.getElem?_map, List.getElem?_eq_getElem hb,
    List.getElem?_eq_getElem hbg, Option.map_some, Option.some.injEq, Function.comp] at hshape
  have argsG : ∀ arm, argumentsAt g.blocks b arm = armArguments g.blocks.val[b].term arm := by
    intro arm; simp [argumentsAt, List.getElem?_eq_getElem hbg]
  obtain ⟨uses, huses⟩ := checked
  have noSw := supported _ (List.getElem_mem hb)
  have husesv := verify_term_uses_eq noSw huses
  have hlenF : (verifierTerminatorUses f.blocks.val[b].term).length ≤ Usize.max := by
    rw [← husesv]; exact uses.property
  obtain ⟨hlen, key⟩ := dce_term_uses_key sel locations fit supported width hb rfl hshape argsG
    (edges b hb) hlenF
  obtain ⟨u', hu', hu'v⟩ := verify_term_uses_ok g.blocks.val[b].term
    (noSwitch_of_shape hshape noSw) (by omega)
  refine ⟨u', hu', fun v hv => ?_⟩
  rw [hu'v] at hv
  obtain ⟨m, l⟩ := key v hv
  exact ⟨⟨uses, huses, by rw [husesv]; exact m⟩, l⟩

end BeamcProofs.Opt.Preserve
