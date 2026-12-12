import BeamcProofs.Opt.Extracted.CoreToFullSsaExtRows
import BeamcProofs.Refine.FrameTargets

/-!
# `CERT-OPT`: the targets of the rows `programExt` lowers (LV, 12-12)

Every static target of a lowered row (`FrameTargets.localTargets`) is the next row or the first
row of a block of the same function (`InFunc`), and every local call target
(`FrameTargets.callTargets`) is the entry the link gives some function of the same module
(`CalleeEntry`). With `FrameTargets.frameStep_lands` this is what keeps an unchanged function's
steps inside it (`RelocParts.closed`).
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Refine.FrameTargets (localTargets callTargets termTargets termCalls modeNext
  selectDestination_mem)

/-- A PC the link gives as the entry of a function of module `modAtom`. -/
def CalleeEntry (link : Link) (modAtom pc : Nat) : Prop :=
  ∃ cid g, link.callee cid = some (g, pc) ∧ g.mod_atom.val = modAtom

/-- The first row of a block of `f`. -/
def BlockStart (f : ssa.SsaFunction) (base t : Nat) : Prop :=
  ∃ b blk, f.blocks.val[b]? = some blk ∧ t = blockPc f base b

/-- The calls `instr` lowers name link entries of the caller's module. -/
theorem instr_calls {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {ins : ssa.SsaInstr} {t : Term} (h : instr f base entry ins link = some (.control t)) :
    ∀ x ∈ termCalls t, CalleeEntry link f.mod_atom.val x := by
  intro x hx
  have noncall {t : Term} (h : ∃ c, t = .checkReductions c) (hx : x ∈ termCalls t) : False := by
    obtain ⟨c, rfl⟩ := h
    simp [termCalls] at hx
  cases ins
  case CallDirect dsts id args fail =>
    obtain ⟨-, t', ht, call⟩ := instr_callDirect h
    cases Block.control.inj ht
    rcases CoreToFullSsa.directCall_relocate_entry_info call call
        (Rel := fun c sp _ _ => CalleeEntry link c sp)
        (fun cid fS pcS found => ⟨fS, pcS, found, rfl, rfl, rfl, rfl, rfl,
          fun hm => ⟨cid, fS, found, hm⟩⟩)
        (fun _ _ _ => rfl) with ⟨sp, _, reps, shape, -, rel⟩ | ⟨mi, ni, shape, -⟩
    · cases reps with
      | none =>
        simp only at shape
        rw [shape] at hx
        simp only [termCalls, List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [hx]
        exact rel
      | some r =>
        simp only at shape
        rw [shape] at hx
        simp only [termCalls, List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [hx]
        exact rel
    · rw [shape] at hx
      simp [termCalls] at hx
  case CallBif d m n xs fl =>
    cases fl <;> simp only [instr, Option.some.injEq, Block.control.injEq, reduceCtorEq] at h
    subst h
    simp [termCalls] at hx
  case CallApply d m n xs fl =>
    cases fl <;> simp only [instr, Option.some.injEq, Block.control.injEq, reduceCtorEq] at h
    subst h
    simp [termCalls] at hx
  case CallFun d g xs fl =>
    cases fl <;> simp only [instr, Option.some.injEq, Block.control.injEq, reduceCtorEq] at h
    subst h
    simp [termCalls] at hx
  case Prim ds op xs fl =>
    cases op
    case Bif k m n =>
      exfalso
      cases fl with
      | none =>
        simp only [instr] at h
        split at h
        · simp only [Option.some.injEq, Block.control.injEq] at h
          subst h
          simp [termCalls] at hx
        · cases h
      | some e =>
        simp only [instr, Bind.bind, Option.bind] at h
        cases hp : prim (.Bif k m n) <;> simp only [hp] at h
        · cases h
        · cases hc : Internal.continuation f base (some e) <;> simp_all
    all_goals exact (noncall (instr_control_noncall h (by intro _ _ _ _ e; cases e)
      (by intro _ _ _ _ _ e; cases e) (by intro _ _ _ _ _ e; cases e)
      (by intro _ _ _ _ e; cases e) (by intro _ _ _ _ _ _ e; cases e)) hx).elim
  all_goals exact (noncall (instr_control_noncall h (by intro _ _ _ _ e; cases e)
    (by intro _ _ _ _ _ e; cases e) (by intro _ _ _ _ _ e; cases e)
    (by intro _ _ _ _ e; cases e) (by intro _ _ _ _ _ _ e; cases e)) hx).elim

/-- **The targets of a lowered terminator** (other than a select): block starts, and link
entries for direct tail calls. -/
theorem termExt_row {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {control : ssa.SsaTerm} {t : Term} (h : termExt f base entry control link = some t) (pc : Nat) :
    (∀ x ∈ termTargets pc t, BlockStart f base x) ∧
      ∀ x ∈ termCalls t, CalleeEntry link f.mod_atom.val x := by
  have nothing : (∀ x ∈ ([] : List Nat), BlockStart f base x) := fun _ h => by cases h
  cases control
  case Return vs =>
    simp only [termExt, term, Option.some.injEq] at h
    subst h
    exact ⟨fun _ h => by simp [termTargets] at h, fun _ h => by simp [termCalls] at h⟩
  case Jump dst args =>
    simp only [termExt, term, Option.bind_eq_bind] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨blk, hb, hpc⟩ := edge_in_func hd
    refine ⟨fun x hx => ?_, fun _ h => by simp [termCalls] at h⟩
    simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    exact ⟨_, blk, hb, hx.trans hpc⟩
  case Branch c yes ys no ns =>
    simp only [termExt, term, Option.bind_eq_bind] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨by_, hby, hpy⟩ := edge_in_func hy
    obtain ⟨bn, hbn, hpn⟩ := edge_in_func hn
    refine ⟨fun x hx => ?_, fun _ h => by simp [termCalls] at h⟩
    simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · exact ⟨_, by_, hby, hx.trans hpy⟩
    · exact ⟨_, bn, hbn, hx.trans hpn⟩
  case TailCallDirect callee args =>
    simp only [termExt, term] at h
    split at h
    · rcases CoreToFullSsa.directCall_relocate_entry_info h h
          (Rel := fun c sp _ _ => CalleeEntry link c sp)
          (fun cid fS pcS found => ⟨fS, pcS, found, rfl, rfl, rfl, rfl, rfl,
            fun hm => ⟨cid, fS, found, hm⟩⟩)
          (fun _ _ _ => rfl) with ⟨sp, _, reps, shape, -, rel⟩ | ⟨mi, ni, shape, -⟩
      · cases reps with
        | none =>
          simp only at shape
          rw [shape]
          refine ⟨fun x hx => by simp [termTargets, modeNext] at hx, fun x hx => ?_⟩
          simp only [termCalls, List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hx]
          exact rel
        | some r =>
          simp only at shape
          rw [shape]
          refine ⟨fun x hx => by simp [termTargets, modeNext] at hx, fun x hx => ?_⟩
          simp only [termCalls, List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hx]
          exact rel
      · rw [shape]
        exact ⟨fun x hx => by simp [termTargets, modeNext] at hx,
          fun x hx => by simp [termCalls] at hx⟩
    · simp at h
  case Raise tag reason =>
    simp only [termExt, Option.bind_eq_bind] at h
    obtain ⟨cls, -, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨fun _ h => by simp [termTargets] at h, fun _ h => by simp [termCalls] at h⟩
  case Unreachable =>
    simp only [termExt, term, Option.some.injEq] at h
    subst h
    exact ⟨fun _ h => by simp [termTargets] at h, fun _ h => by simp [termCalls] at h⟩
  all_goals first
    | (simp [termExt, term] at h; done)
    | (simp only [termExt, term, Option.some.injEq] at h
       subst h
       exact ⟨fun _ h => by simp [termTargets, modeNext] at h,
         fun _ h => by simp [termCalls] at h⟩)

theorem mapM_some_mem {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {out : List β}, l.mapM g = some out → ∀ y ∈ out, ∃ x ∈ l, g x = some y
  | [], out, h, y, hy => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases hy
  | a :: l, out, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | later
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, mem, hx⟩ := mapM_some_mem hbs y later
      exact ⟨x, List.mem_cons_of_mem _ mem, hx⟩

/-- **The targets of a lowered terminator row**: block starts (a guard's next row is the edge it
falls into), and link entries for direct tail calls. -/
theorem termBlockExt_row {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {control : ssa.SsaTerm} {pc : Nat} {row : Block}
    (h : termBlockExt f base entry control link pc = some row) :
    (∀ x ∈ localTargets pc row, BlockStart f base x) ∧
      ∀ x ∈ callTargets row, CalleeEntry link f.mod_atom.val x := by
  unfold termBlockExt at h
  split at h
  · rename_i value kind cases target args
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨lowered, hl, fallback, hf, rfl⟩ := h
    have edges : ∀ e, (e = fallback ∨ e ∈ lowered.map Prod.snd) → BlockStart f base e.target := by
      rintro e (rfl | he)
      · obtain ⟨blk, hb, hpc⟩ := edge_in_func hf
        exact ⟨_, blk, hb, hpc⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        obtain ⟨c, -, hc⟩ := mapM_some_mem hl p hp
        obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp hc
        obtain ⟨blk, hb, hpc⟩ := edge_in_func he'
        exact ⟨_, blk, hb, hpc⟩
    unfold lowerSelect
    split
    · refine ⟨fun x hx => ?_, fun _ h => by simp [callTargets, termCalls] at h⟩
      simp only [localTargets, termTargets, List.mem_cons, List.not_mem_nil, or_false,
        or_self] at hx
      rw [hx]
      exact edges _ selectDestination_mem
    · rename_i key yes _ _
      have hyes : BlockStart f base yes.target := edges yes (.inr (by simp))
      have hfb : BlockStart f base fallback.target := edges fallback (.inl rfl)
      split
      · split
        · rename_i _ next
          refine ⟨fun x hx => ?_, fun _ h => by simp [callTargets] at h⟩
          simp only [localTargets, Option.toList_some, List.mem_cons, List.not_mem_nil,
            or_false] at hx
          rcases hx with rfl | rfl
          · rw [← next]; exact hyes
          · exact hfb
        · split
          · rename_i _ _ next
            refine ⟨fun x hx => ?_, fun _ h => by simp [callTargets] at h⟩
            simp only [localTargets, Option.toList_some, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            rcases hx with rfl | rfl
            · rw [← next]; exact hfb
            · exact hyes
          · refine ⟨fun x hx => ?_, fun _ h => by simp [callTargets] at h⟩
            simp only [localTargets, ExtBlock.targets, List.map_cons, List.map_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hfb
            · exact hyes
      · refine ⟨fun x hx => ?_, fun _ h => by simp [callTargets] at h⟩
        simp only [localTargets, ExtBlock.targets, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hfb
        · exact hyes
    · refine ⟨fun x hx => ?_, fun _ h => by simp [callTargets] at h⟩
      simp only [localTargets, ExtBlock.targets, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨⟨k, e⟩, he, rfl⟩
      · exact edges fallback (.inl rfl)
      · exact edges e (.inr (List.mem_map.mpr ⟨(k, e), he, rfl⟩))
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨targets, calls⟩ := termExt_row ht pc
    exact ⟨targets, calls⟩

/-- **The targets of a lowered primitive row**: the next row, its failure continuation (a block
start) or its handler landing; no calls. -/
theorem primitiveBlock_row {f : ssa.SsaFunction} {base pc : Nat} {op : ExtPrim}
    {args : List Operand} {writes : List Nat} {raw : Option ssa.BlockId} {lowered : Option Nat}
    (failureIn : ∀ t, lowered = some t → BlockStart f base t) :
    (∀ x ∈ localTargets pc (primitiveBlock f base op args writes raw lowered), InFunc f base pc x) ∧
      callTargets (primitiveBlock f base op args writes raw lowered) = [] := by
  unfold primitiveBlock
  split
  · rename_i handler caught
    obtain ⟨e, -, he⟩ := Option.bind_eq_some_iff.mp caught
    obtain ⟨blk, hb, hpc⟩ := exceptionTarget_in_func he
    refine ⟨fun x hx => ?_, rfl⟩
    simp only [localTargets, ExtBlock.targets, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨_, blk, hb, hpc⟩
  · unfold lowerPrimitive
    split
    all_goals
      refine ⟨fun x hx => ?_, rfl⟩
      simp only [localTargets, termTargets, ExtBlock.targets, List.mem_cons, Option.mem_toList,
        Option.mem_def, List.not_mem_nil] at hx
      try exact hx.elim (fun e => .inl e) (fun e => .inr (failureIn _ e))

/-- **The targets of a lowered instruction row**: the next row or a block start, and link
entries of the caller's module for its local calls. -/
theorem instrExt_row {names : ExtCtx} {f : ssa.SsaFunction} {base pc : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {i : ssa.SsaInstr} {row : Block}
    (resumeIn : ∀ r, resume = some r → BlockStart f base r.target)
    (h : instrExt names f base entry i link resume = some row) :
    (∀ x ∈ localTargets pc row, InFunc f base pc x) ∧
      ∀ x ∈ callTargets row, CalleeEntry link f.mod_atom.val x := by
  have h0 := h
  have extCase : ∀ body, row = .ext body → ∀ x ∈ localTargets pc row, InFunc f base pc x := by
    rintro body rfl x hx
    exact instrExt_ext_targets resumeIn h0 x hx
  unfold instrExt at h
  split at h
  · rename_i ordinary e _
    split at h
    · simp only [Option.bind_eq_bind] at h
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        exact ⟨extCase _ rfl, fun x hx => instr_calls hr x hx⟩
      · cases h
    · -- a BIF call whose failure edge is no handler: a primitive row with that continuation
      unfold bifFailure at h
      have viaBif : ∀ {failure : Option Nat} {pb : PrimBlock},
          Internal.continuation f base (some e) = some failure → pb.failBlock = failure →
          row = .prim pb →
          (∀ x ∈ localTargets pc row, InFunc f base pc x) ∧
            ∀ x ∈ callTargets row, CalleeEntry link f.mod_atom.val x := by
        intro failure pb hfail hfb hrow
        subst hrow
        refine ⟨fun x hx => ?_, fun x hx => by simp [callTargets] at hx⟩
        simp only [localTargets, List.mem_cons, Option.mem_toList, Option.mem_def, hfb] at hx
        rcases hx with rfl | hx
        · exact .inl rfl
        · exact .inr (continuation_in_func hfail hx)
      split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨failure, hfail, rfl⟩ := h
        exact viaBif hfail rfl rfl
      · split at h
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨failure, hfail, rfl⟩ := h
          exact viaBif hfail rfl rfl
        · cases h
      · cases h
  · split at h
    · rename_i body found
      cases Option.some.inj h
      exact primitiveBlock_row (fun t ht => instr_prim_failBlock_in_func found ht) |>.imp id
        (fun calls x hx => by rw [calls] at hx; cases hx)
    · rename_i notPrim found
      cases Option.some.inj h
      cases row with
      | prim body => exact (notPrim body rfl).elim
      | ext body => exact (instr_not_ext found).elim
      | control t =>
        refine ⟨fun x hx => ?_, instr_calls found⟩
        obtain ⟨-, info⟩ := CoreToFullSsa.instr_control_info found
        simp only [localTargets] at hx
        rcases info with ⟨c, rfl, -⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
            ⟨_, _, _, _, -, rfl⟩ | ⟨_, _, _, -, rfl⟩ | ⟨_, _, _, _, -, rfl⟩ <;>
          simp only [termTargets, modeNext, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
          exact .inl hx
    · split at h
      all_goals (try dsimp only at h)
      all_goals (repeat' split at h)
      all_goals first
        | (cases h; done)
        | (simp only [Option.some.injEq] at h
           subst h
           exact ⟨extCase _ rfl, fun x hx => by simp [callTargets] at hx⟩)
        | (simp only [Option.some.injEq] at h
           subst h
           refine ⟨fun x hx => ?_, fun x hx => by simp [callTargets] at hx⟩
           simp only [localTargets, Option.toList_none, List.mem_cons, List.not_mem_nil,
             or_false] at hx
           exact .inl hx)
        | (simp only [Option.map_eq_some_iff] at h
           obtain ⟨next, -, rfl⟩ := h
           exact ⟨extCase _ rfl, fun x hx => by simp [callTargets] at hx⟩)
        | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
             Option.some.injEq] at h
           first
             | (obtain ⟨_, _, _, _, rfl⟩ := h
                exact ⟨extCase _ rfl, fun x hx => by simp [callTargets] at hx⟩)
             | (obtain ⟨_, _, _, _, failure, hfail, rfl⟩ := h
                exact (primitiveBlock_row (fun t ht => continuation_in_func hfail ht)).imp id
                  (fun c x hx => by rw [c] at hx; cases hx))
             | (obtain ⟨_, _, failure, hfail, rfl⟩ := h
                exact (primitiveBlock_row (fun t ht => continuation_in_func hfail ht)).imp id
                  (fun c x hx => by rw [c] at hx; cases hx))
             | (obtain ⟨_, _, _, failure, hfail, rfl⟩ := h
                exact (primitiveBlock_row (fun t ht => continuation_in_func hfail ht)).imp id
                  (fun c x hx => by rw [c] at hx; cases hx)))

end BeamcProofs.Opt.Extracted.CoreToFullSsa
