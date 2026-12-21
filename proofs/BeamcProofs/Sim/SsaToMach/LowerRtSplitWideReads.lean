/-
L1 part 2: the read-slot facts for `programExt` code.

Every register a row of a translated function reads is the slot of a value the SSA verifier lists
as a use of that function (`functionExt_slots`). In a function the verifier accepts, every such
value is below `val_types.length` (`verify_code_use_lists`), so the slot is below
`entry.length + val_types.length`: no row of the function reads a slot at or above that bound
(`region_reads`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideRows
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierReads
import BeamcProofs.Opt.Preserve.DceTermUses
import BeamcProofs.Opt.Extracted.VerifyValueBounds

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Reads

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound (controlOperands extOperands operandSlots)
open BeamcProofs.Opt.FullPassSound.Compaction (blockOperands)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierInstructionUses verifierTerminatorUses
  lowered_instruction_read_slots lowered_terminator_read_slots)
open BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics (edge_spec)
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows

/-- Every register slot the operands `ops` read is the slot of one of `vs`. -/
def SlotsIn (entry vs : List ssa.ValId) (ops : List Operand) : Prop :=
  ∀ k ∈ ops.flatMap operandSlots, ∃ v ∈ vs, k = slot entry v

theorem slotsIn_of {entry vs : List ssa.ValId} {ops : List Operand}
    (each : ∀ o ∈ ops, (∃ a ∈ vs, o = operand entry a) ∨ operandSlots o = []) :
    SlotsIn entry vs ops := by
  intro k hk
  obtain ⟨o, ho, hk⟩ := List.mem_flatMap.mp hk
  rcases each o ho with ⟨a, ha, rfl⟩ | empty
  · simp only [operand, operandSlots, List.mem_singleton] at hk
    exact ⟨a, ha, hk⟩
  · rw [empty] at hk; cases hk

theorem slotsIn_mono {entry vs ws : List ssa.ValId} {ops : List Operand}
    (sub : ∀ v ∈ vs, v ∈ ws) (h : SlotsIn entry vs ops) : SlotsIn entry ws ops := by
  intro k hk
  obtain ⟨v, hv, rfl⟩ := h k hk
  exact ⟨v, sub v hv, rfl⟩

theorem slotsIn_sub {entry vs : List ssa.ValId} {ops ops' : List Operand}
    (sub : ∀ o ∈ ops, o ∈ ops' ∨ operandSlots o = []) (h : SlotsIn entry vs ops') :
    SlotsIn entry vs ops := by
  intro k hk
  obtain ⟨o, ho, hk⟩ := List.mem_flatMap.mp hk
  rcases sub o ho with ho' | empty
  · exact h k (List.mem_flatMap.mpr ⟨o, ho', hk⟩)
  · rw [empty] at hk; cases hk

theorem slotsIn_of_reads {entry vs : List ssa.ValId} {ops : List Operand}
    (reads : ops.flatMap operandSlots = vs.map (slot entry)) : SlotsIn entry vs ops := by
  intro k hk
  rw [reads] at hk
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
  exact ⟨v, hv, rfl⟩

theorem slotsIn_map (entry vs : List ssa.ValId) : SlotsIn entry vs (vs.map (operand entry)) :=
  slotsIn_of fun o ho => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
    exact .inl ⟨a, ha, rfl⟩

/-! ### Rows -/

theorem createBinWithUtf_sub {α : Type} :
    ∀ (descriptors : List ssa.BsSegment) (args : List α) {segments : List BinSegment}
      {ops : List α}, createBinWithUtf descriptors args = some (segments, ops) → ∀ o ∈ ops, o ∈ args
  | [], [], _, _, h => by
    simp only [createBinWithUtf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro o ho; cases ho
  | [], _ :: _, _, _, h => by simp [createBinWithUtf] at h
  | segment :: tail, args, segments, ops, h => by
    -- Each head keeps some of `args` (`kept`) and passes on a suffix (`remaining`).
    have step : ∀ (head : Option (BinSegment × List α × List α)),
        (∀ op kept remaining, head = some (op, kept, remaining) →
          (∀ o ∈ kept, o ∈ args) ∧ ∀ o ∈ remaining, o ∈ args) →
        (head.bind fun x => (createBinWithUtf tail x.2.2).bind fun y =>
          pure (x.1 :: y.1, x.2.1 ++ y.2)) = some (segments, ops) → ∀ o ∈ ops, o ∈ args := by
      intro head facts hb
      obtain ⟨⟨op, kept, remaining⟩, hhead, hb⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨⟨suffix, operands⟩, htail, hb⟩ := Option.bind_eq_some_iff.mp hb
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, rfl⟩ := hb
      obtain ⟨keptIn, remIn⟩ := facts op kept remaining hhead
      intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · exact keptIn o ho
      · exact remIn o (createBinWithUtf_sub tail remaining htail o ho)
    unfold createBinWithUtf at h
    split at h
    · refine step _ (fun op kept remaining hm => ?_) h
      obtain ⟨_, _, hm⟩ := Option.map_eq_some_iff.mp hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨-, rfl, rfl⟩ := hm
      exact ⟨by simp, fun o ho => ho⟩
    · split at h
      · refine step _ (fun op kept remaining hm => ?_) h
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨-, rfl, rfl⟩ := hm
        exact ⟨by simp, fun o ho => by simp [ho]⟩
      · refine step _ (fun op kept remaining hm => ?_) h
        obtain ⟨_, _, hm⟩ := Option.map_eq_some_iff.mp hm
        simp only [Prod.mk.injEq] at hm
        obtain ⟨-, rfl, rfl⟩ := hm
        exact ⟨by simp, fun o ho => by simp [ho]⟩
    · exact step none (fun _ _ _ hm => by cases hm) h

theorem primitiveWithOperands_sub {names : ExtCtx} {op : ssa.PrimOp} {args : List Operand}
    {translated : ExtPrim} {ops : List Operand}
    (h : primitiveWithOperands names op args = some (translated, ops)) : ∀ o ∈ ops, o ∈ args := by
  unfold primitiveWithOperands at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact fun o ho => ho
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro o ho; cases ho
    · simp only [Option.bind_eq_bind] at h
      obtain ⟨⟨segments, operands⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact createBinWithUtf_sub _ _ hc
    · cases h

/-- A primitive row reads its operands and, for a raise, the constant stacktrace. -/
theorem primitiveBlock_operands {f : ssa.SsaFunction} {base : Nat} {op : ExtPrim}
    {args : List Operand} {writes : List Nat} {raw : Option ssa.BlockId} {lowered : Option Nat} :
    ∀ o ∈ blockOperands (primitiveBlock f base op args writes raw lowered),
      o ∈ args ∨ operandSlots o = [] := by
  intro o ho
  unfold primitiveBlock at ho
  split at ho
  · exact .inl (by simpa [blockOperands, extOperands, ExtBlock.operands] using ho)
  · unfold lowerPrimitive at ho
    split at ho
    · exact .inl (by simpa [blockOperands] using ho)
    · exact .inl (by simpa [blockOperands] using ho)
    · simp only [blockOperands, controlOperands, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inl (by simp)
      · exact .inr rfl
    · exact .inl (by simpa [blockOperands, extOperands, ExtBlock.operands] using ho)

theorem callEdge_uses {i ordinary : ssa.SsaInstr} {e : ssa.BlockId}
    (h : callEdge i = some (ordinary, e)) :
    verifierInstructionUses ordinary = verifierInstructionUses i := by
  unfold callEdge at h
  split at h <;> first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl)
    | cases h

/-- A fail-label BIF row (`bifFailure`) reads exactly its instruction's arguments. -/
theorem bifFailure_slots {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ordinary : ssa.SsaInstr} {e : ssa.BlockId} {blk : Block}
    (h : bifFailure f base entry ordinary e = some blk) :
    SlotsIn entry (verifierInstructionUses ordinary) (blockOperands blk) := by
  unfold bifFailure at h
  split at h
  · simp only [Option.bind_eq_bind] at h
    obtain ⟨failure, -, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [blockOperands, verifierInstructionUses]
    exact slotsIn_map entry _
  · split at h
    · simp only [Option.bind_eq_bind] at h
      obtain ⟨failure, -, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      simp only [blockOperands, verifierInstructionUses]
      exact slotsIn_map entry _
    · cases h
  · cases h

/-- **Every slot an `instrExt` row reads is the slot of a use of its instruction**, or of an
argument of the resume edge it carries. -/
theorem instrExt_slots {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {i : ssa.SsaInstr} {blk : Block}
    {rs ns : List ssa.ValId}
    (resumeArgs : ∀ r, resume = some r → ∀ o ∈ r.arguments.map Prod.snd, ∃ a ∈ rs, o = operand entry a)
    (nifIn : ∀ d, ∀ a ∈ (nifArgs f d).getD entry, a ∈ ns)
    (h : instrExt names f base entry i link resume = some blk) :
    SlotsIn entry (verifierInstructionUses i ++ rs ++ ns) (blockOperands blk) := by
  have left : ∀ v ∈ verifierInstructionUses i, v ∈ verifierInstructionUses i ++ rs ++ ns :=
    fun v hv => List.mem_append_left _ (List.mem_append_left _ hv)
  have nifsIn : ∀ d, ∀ v ∈ (nifArgs f d).getD entry, v ∈ verifierInstructionUses i ++ rs ++ ns :=
    fun d v hv => List.mem_append_right _ (nifIn d v hv)
  unfold instrExt at h
  cases hce : callEdge i with
  | some pair =>
    obtain ⟨ordinary, e⟩ := pair
    simp only [hce] at h
    split at h
    · simp only [Option.bind_eq_bind] at h
      obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
      cases row with
      | control call =>
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        apply slotsIn_mono left
        rw [← callEdge_uses hce]
        show SlotsIn entry _ (blockOperands (Block.control call))
        exact slotsIn_of_reads (lowered_instruction_read_slots hrow)
      | prim _ => cases h
      | ext _ => cases h
    · apply slotsIn_mono left
      rw [← callEdge_uses hce]
      exact bifFailure_slots h
  | none =>
    simp only [hce] at h
    cases hin : instr f base entry i link with
    | some row =>
      simp only [hin] at h
      cases row with
      | prim body =>
        simp only [Option.some.injEq] at h
        subst h
        apply slotsIn_mono left
        exact slotsIn_sub (fun o ho => primitiveBlock_operands o ho)
          (slotsIn_of_reads (lowered_instruction_read_slots hin))
      | control t =>
        simp only [Option.some.injEq] at h
        subst h
        exact slotsIn_mono left (slotsIn_of_reads (lowered_instruction_read_slots hin))
      | ext b =>
        simp only [Option.some.injEq] at h
        subst h
        exact slotsIn_mono left (slotsIn_of_reads (lowered_instruction_read_slots hin))
    | none =>
      simp only [hin] at h
      cases i
      case Prim dsts op args fail =>
        simp only [Option.bind_eq_bind] at h
        have argsIn : SlotsIn entry (verifierInstructionUses (.Prim dsts op args fail))
            (args.val.map (operand entry)) := slotsIn_map entry args.val
        split at h
        · simp only [Option.some.injEq] at h; subst h
          exact slotsIn_of (by simp [blockOperands, extOperands, ExtBlock.operands])
        · simp only [Option.some.injEq] at h; subst h
          exact slotsIn_of (by simp [blockOperands, extOperands, ExtBlock.operands])
        · split at h
          · simp only [Option.some.injEq] at h; subst h
            exact slotsIn_of (by simp [blockOperands, operandSlots])
          · cases h
        · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
          simp only [Option.pure_def, Option.some.injEq] at h
          subst h
          refine slotsIn_of fun o ho => ?_
          simp only [blockOperands, extOperands, ExtBlock.operands, List.mem_cons, List.mem_map] at ho
          rcases ho with rfl | rfl | rfl | ⟨a, ha, rfl⟩
          · exact .inl ⟨_, by simp_all [verifierInstructionUses], rfl⟩
          · exact .inl ⟨_, by simp_all [verifierInstructionUses], rfl⟩
          · exact .inl ⟨_, by simp_all [verifierInstructionUses], rfl⟩
          · exact .inl ⟨a, nifsIn _ a ha, rfl⟩
        all_goals apply slotsIn_mono left
        all_goals first
          | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
             simp only [Option.pure_def, Option.some.injEq] at h
             subst h
             exact slotsIn_sub (fun o ho => primitiveBlock_operands o ho) argsIn)
          | (obtain ⟨⟨_, _⟩, hops, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
             simp only [Option.pure_def, Option.some.injEq] at h
             subst h
             refine slotsIn_sub (fun o ho => ?_) argsIn
             rcases primitiveBlock_operands o ho with ho | ho
             · exact .inl (primitiveWithOperands_sub hops o ho)
             · exact .inr ho)
      case MakeCons dst headV tailV =>
        simp only [Option.some.injEq] at h
        subst h
        apply slotsIn_mono left
        refine slotsIn_of fun o ho => ?_
        simp only [blockOperands, extOperands, ExtBlock.operands, List.mem_cons, List.not_mem_nil,
          or_false] at ho
        rcases ho with rfl | rfl
        · exact .inl ⟨headV, by simp [verifierInstructionUses], rfl⟩
        · exact .inl ⟨tailV, by simp [verifierInstructionUses], rfl⟩
      case RecvPeek msg flag =>
        dsimp only at h
        split at h
        · simp only [Option.some.injEq] at h; subst h
          exact slotsIn_of (by simp [blockOperands, extOperands, ExtBlock.operands])
        · cases h
      case RecvWait timeout timedOut =>
        cases timeout with
        | some duration =>
          cases timedOut with
          | some expiredAt =>
            simp only [Option.bind_eq_bind] at h
            obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
            simp only [Option.pure_def, Option.some.injEq] at h
            subst h
            refine slotsIn_of fun o ho => ?_
            simp only [blockOperands, extOperands, ExtBlock.operands, List.mem_cons] at ho
            rcases ho with rfl | ho
            · exact .inl ⟨duration, by simp [verifierInstructionUses], rfl⟩
            · obtain ⟨a, ha, rfl⟩ := resumeArgs r hr o ho
              exact .inl ⟨a, List.mem_append_left _ (List.mem_append_right _ ha), rfl⟩
          | none => simp at h
        | none =>
          cases timedOut with
          | none =>
            obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.mp h
            subst h
            refine slotsIn_of fun o ho => ?_
            simp only [blockOperands, extOperands, ExtBlock.operands] at ho
            obtain ⟨a, ha, rfl⟩ := resumeArgs r hr o ho
            exact .inl ⟨a, List.mem_append_left _ (List.mem_append_right _ ha), rfl⟩
          | some _ => simp at h
      all_goals simp at h

/-- The operands of a select row: the selector and the arguments of its edges. -/
theorem lowerSelect_operands {kind : SelectKind} {value : Operand} {cases : List (FullVal × Edge)}
    {fallback : Edge} {pc : Nat} :
    ∀ o ∈ blockOperands (lowerSelect kind value cases fallback pc),
      o = value ∨ operandSlots o = [] ∨
        ∃ e, (e = fallback ∨ ∃ k, (k, e) ∈ cases) ∧ o ∈ e.arguments.map Prod.snd := by
  intro o ho
  unfold lowerSelect at ho
  split at ho
  · simp only [blockOperands, controlOperands, List.mem_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at ho
    rcases ho with rfl | ho | ho
    · exact .inr (.inl rfl)
    all_goals
      exact .inr (.inr ⟨_, selectDestination_mem _ _ _ _, ho⟩)
  · split at ho
    · split at ho
      · simp only [blockOperands, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
      · split at ho
        · simp only [blockOperands, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · exact .inl rfl
          · exact .inr (.inl rfl)
        · simp only [blockOperands, extOperands, ExtBlock.operands, List.mem_cons, List.map_cons,
            List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at ho
          rcases ho with rfl | ho | ho
          · exact .inl rfl
          · exact .inr (.inr ⟨_, .inl rfl, ho⟩)
          · exact .inr (.inr ⟨_, .inr ⟨_, List.mem_singleton_self _⟩, ho⟩)
    · simp only [blockOperands, extOperands, ExtBlock.operands, List.mem_cons, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at ho
      rcases ho with rfl | ho | ho
      · exact .inl rfl
      · exact .inr (.inr ⟨_, .inl rfl, ho⟩)
      · exact .inr (.inr ⟨_, .inr ⟨_, List.mem_singleton_self _⟩, ho⟩)
  · simp only [blockOperands, extOperands, ExtBlock.operands, List.mem_cons, List.flatMap_cons,
      List.mem_append, List.mem_flatMap, List.mem_map] at ho
    rcases ho with rfl | ho | ⟨e, ⟨⟨k, e'⟩, hm, rfl⟩, ho⟩
    · exact .inl rfl
    · exact .inr (.inr ⟨_, .inl rfl, List.mem_map.mpr ho⟩)
    · exact .inr (.inr ⟨_, .inr ⟨k, hm⟩, List.mem_map.mpr ho⟩)

/-- **Every slot a terminator row reads is the slot of a use of its terminator.** -/
theorem termBlockExt_slots {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {control : ssa.SsaTerm} {pc : Nat} {blk : Block}
    (h : termBlockExt f base entry control link pc = some blk) :
    SlotsIn entry (verifierTerminatorUses control) (blockOperands blk) := by
  cases control with
  | Switch value kind cases target args =>
    simp only [termBlockExt, Option.bind_eq_bind] at h
    obtain ⟨lowered, arms, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fallback, otherwise, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    refine slotsIn_of fun o ho => ?_
    rcases lowerSelect_operands o ho with rfl | empty | ⟨e, he, hoe⟩
    · exact .inl ⟨value, by simp [verifierTerminatorUses], rfl⟩
    · exact .inr empty
    · rcases he with rfl | ⟨k, member⟩
      · obtain ⟨-, -, own⟩ := edge_spec otherwise
        obtain ⟨a, ha, rfl⟩ := own o hoe
        exact .inl ⟨a, by simp [verifierTerminatorUses, ha], rfl⟩
      · obtain ⟨c, hc, hce⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.mem_of_mapM_some arms _ member
        obtain ⟨e', he', heq⟩ := Option.map_eq_some_iff.mp hce
        cases heq
        obtain ⟨-, -, own⟩ := edge_spec he'
        obtain ⟨a, ha, rfl⟩ := own o hoe
        exact .inl ⟨a, by
          simp only [verifierTerminatorUses, List.mem_cons, List.mem_append, List.mem_flatMap]
          exact .inr (.inl ⟨c, hc, ha⟩), rfl⟩
  | Raise tag reason =>
    simp only [termBlockExt, termExt, Option.bind_eq_bind, Option.map_eq_some_iff] at h
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    refine slotsIn_of fun o ho => ?_
    simp only [blockOperands, controlOperands, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact .inl ⟨reason, by simp [verifierTerminatorUses], rfl⟩
    · exact .inr rfl
  | _ =>
    simp only [termBlockExt, termExt, Option.map_eq_some_iff] at h
    obtain ⟨tt, h, rfl⟩ := h
    intro k hk
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (lowered_terminator_read_slots h hk)
    exact ⟨v, hv, rfl⟩

/-! ### A whole function -/

/-- The values a function's rows may read: the verifier's uses of its instructions and
terminators. -/
def functionUses (f : ssa.SsaFunction) : List ssa.ValId :=
  f.blocks.val.flatMap fun b =>
    b.instrs.val.flatMap verifierInstructionUses ++ verifierTerminatorUses b.term

/-- A `-nifs` query's stub arguments are uses of the function's `nif` row, or (none found) its entry
parameters. -/
theorem nifArgs_uses {f : ssa.SsaFunction} {entry : ssa.SsaBlock} (head : f.blocks.val.head? = some entry) :
    ∀ d, ∀ a ∈ (nifArgs f d).getD entry.params.val, a ∈ functionUses f ++ entry.params.val := by
  intro d a ha
  cases found : nifArgs f d with
  | none => rw [found] at ha; exact List.mem_append_right _ ha
  | some args =>
    rw [found] at ha
    simp only [Option.getD_some] at ha
    unfold nifArgs at found
    obtain ⟨b, _, found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    · rename_i nif _ _ _ _ _
      obtain ⟨row, rowAt, found⟩ := Option.bind_eq_some_iff.mp found
      split at found
      · rename_i m g tailArgs termEq
        obtain rfl := Option.some.inj found
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨row, List.mem_of_getElem? rowAt, ?_⟩)
        refine List.mem_append_right _ ?_
        rw [termEq]
        simp [verifierTerminatorUses, ha]
      · cases found
    · cases found

theorem functionExt_slots {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : Link} {compiled : Array Block} {entry : ssa.SsaBlock} {offset : Nat} {blk : Block}
    (head : f.blocks.val.head? = some entry)
    (run : functionExt names f base link = some compiled)
    (atOffset : compiled[offset]? = some blk) :
    SlotsIn entry.params.val (functionUses f ++ entry.params.val) (blockOperands blk) := by
  obtain ⟨row, block, index, hrow, -, rowCase⟩ := functionExt_position head run atOffset
  have blockIn : block ∈ f.blocks.val := List.mem_of_getElem? hrow
  have useIn : ∀ v, (v ∈ block.instrs.val.flatMap verifierInstructionUses ∨
      v ∈ verifierTerminatorUses block.term) → v ∈ functionUses f ++ entry.params.val := by
    intro v hv
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨block, blockIn, List.mem_append.mpr hv⟩)
  rcases rowCase with ⟨i, hi, hrun⟩ | ⟨-, hrun⟩
  · have resumeArgs : ∀ r, resumeAt f base entry.params.val block index = some r →
        ∀ o ∈ r.arguments.map Prod.snd, ∃ a ∈ verifierTerminatorUses block.term,
          o = operand entry.params.val a := by
      intro r hr o ho
      unfold resumeAt at hr
      split at hr
      · cases hterm : block.term <;> rw [hterm] at hr <;> simp only [resumeEdge, reduceCtorEq] at hr
        obtain ⟨-, -, own⟩ := edge_spec hr
        obtain ⟨a, ha, rfl⟩ := own o ho
        exact ⟨a, by simpa [verifierTerminatorUses] using ha, rfl⟩
      · cases hr
    refine slotsIn_mono (fun v hv => ?_) (instrExt_slots resumeArgs (nifArgs_uses head) hrun)
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact useIn v (.inl (List.mem_flatMap.mpr ⟨i, List.mem_of_getElem? hi, hv⟩))
      · exact useIn v (.inr hv)
    · exact hv
  · exact slotsIn_mono (fun v hv => useIn v (.inr hv)) (termBlockExt_slots hrun)

/-- In a function the verifier accepts, every use is a slot of `val_types`. -/
theorem functionUses_lt {f : ssa.SsaFunction} (hverify : ssa.verify.verify_code f = ok 0#u8) :
    ∀ v ∈ functionUses f, v.val < f.val_types.val.length := by
  intro v hv
  obtain ⟨b, hb, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨instrs, term⟩ :=
    BeamcProofs.Opt.Extracted.VerifyBounds.verify_code_use_lists hverify b hb
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨ins, hins, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨uses, computed, bounded⟩ := instrs ins hins
    exact bounded v (by rw [BeamcProofs.Opt.FullPassSound.Gvn.verifierInstructionUses_eq computed]; exact hv)
  · obtain ⟨uses, computed, bounded⟩ := term
    exact bounded v (by rw [BeamcProofs.Opt.Preserve.verify_term_uses_eq computed]; exact hv)

theorem slot_lt (entry : List ssa.ValId) {v : ssa.ValId} {n : Nat} (lt : v.val < n) :
    slot entry v < entry.length + n := by
  unfold slot
  split
  · rename_i i hi
    obtain ⟨inside, -, -⟩ := List.idxOf?_eq_some_iff.mp hi
    omega
  · omega

/-! ### The region of one placed function -/

/-- **`Confined.reads`**: no row of a placed function whose uses are slots of `val_types` (for
example a verified one, `functionUses_lt`) reads a slot at or above
`entry.length + val_types.length`. -/
theorem region_reads {program : FullSsa.Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ExtFunctionCode program f base)
    (bounded : ∀ v ∈ functionUses f ++ code.entry.params.val, v.val < f.val_types.val.length)
    (fresh : Nat → Prop)
    (freshAbove : ∀ k, fresh k → code.entry.params.val.length + f.val_types.val.length ≤ k) :
    let R := funcRegion f base code.compiled.size fresh
    ∀ pc blk, R.InT pc → (program.blocks R.m)[pc]? = some blk →
      ∀ o ∈ blockOperands blk, ∀ k, o = .param (k + 1) → ¬ R.fresh k := by
  intro R pc blk inside read o ho k hk hfresh
  obtain ⟨lo, hi⟩ := inside
  have offset : pc = base + (pc - base) := by simp only [R, funcRegion] at lo; omega
  have within : pc - base < code.compiled.size := by simp only [R, funcRegion] at lo hi; omega
  have atOffset : code.compiled[pc - base]? = some blk := by
    rw [← code.codeRead _ within, ← offset]; exact read
  have slots := functionExt_slots code.entryRead code.lowered atOffset
  obtain ⟨v, hv, rfl⟩ := slots k (List.mem_flatMap.mpr ⟨o, ho, by subst hk; simp [operandSlots]⟩)
  have := slot_lt code.entry.params.val (bounded v hv)
  have := freshAbove _ hfresh
  omega

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Reads
