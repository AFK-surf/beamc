/-
L1 part 2: the row facts `Targets.Region` needs of `programExt` code.

Every local successor of a row of a translated function (`localTargets`) is the next row or the
first row of one of the function's blocks (`row_targets`), so it stays inside the function's code.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideTargets
import BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtCode
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtRows
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtSelect
import BeamcProofs.Opt.Extracted.CoreToFullSsaLink
import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows

open Aeneas Aeneas.Std BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (Internal.continuation Internal.arith Internal.divide)
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Targets (termTargets localTargets)
open BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics (continuation_spec edge_spec
  instr_side_exit_faithful)
open BeamcProofs.Sim.SsaToMach.StackMapCheck.Semantics.FullSsaShape (failTarget)
open BeamcProofs.Opt.FullPassSound.Gvn (instructionCount fold_blockPc)

/-- `t` is the first row of a block of `f` placed at `base`. -/
def IsBlockPc (f : ssa.SsaFunction) (base t : Nat) : Prop :=
  ∃ n b, f.blocks.val[n]? = some b ∧ t = blockPc f base n

theorem edge_block {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {dst : ssa.BlockId}
    {args : List ssa.ValId} {e : Edge} (h : edge f base entry dst args = some e) :
    IsBlockPc f base e.target := by
  obtain ⟨tgt, ⟨blk, hb, -⟩, -⟩ := edge_spec h
  exact ⟨dst.val, blk, hb, tgt⟩

/-! ### Rows of the reference translation (`instr`, `term`) -/

theorem side_exit_ok (ins : ssa.SsaInstr) : ∃ t, lower_rt.instr_side_exit ins = .ok t := by
  cases ins <;> simp [lower_rt.instr_side_exit]

/-- The failure exit of an instruction row is the first row of a block. -/
theorem instr_fail {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {ins : ssa.SsaInstr} {blk : Block} (h : instr f base entry ins link = some blk) :
    ∀ x, failTarget blk = some x → IsBlockPc f base x := by
  obtain ⟨t, ht⟩ := side_exit_ok ins
  obtain ⟨fe, blocks⟩ := instr_side_exit_faithful f base entry link ins blk t h ht
  intro x hx
  rw [hx] at fe
  cases t with
  | none => cases fe
  | some tb =>
    simp only [Option.map_some, Option.some.injEq] at fe
    obtain ⟨tblk, hb, -⟩ := blocks tb rfl
    exact ⟨tb.val, tblk, hb, fe⟩

/-- A control row of an instruction is a call that keeps its frame or a reduction check: it
continues at the next row. -/
theorem instr_control {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {ins : ssa.SsaInstr} {term : Term} (h : instr f base entry ins link = some (.control term))
    (pc : Nat) : ∀ t ∈ termTargets pc term, t = pc + 1 := by
  rcases (BeamcProofs.Opt.Extracted.CoreToFullSsa.instr_control_info h).2 with
    ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
  simp [termTargets]

/-- The local successors of an instruction row. -/
theorem instr_targets {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {ins : ssa.SsaInstr} {blk : Block} (h : instr f base entry ins link = some blk) (pc : Nat) :
    ∀ t ∈ localTargets pc blk, t = pc + 1 ∨ IsBlockPc f base t := by
  intro t ht
  cases blk with
  | prim body =>
    simp only [localTargets, List.mem_cons, Option.mem_toList] at ht
    rcases ht with rfl | hf
    · exact .inl rfl
    · exact .inr (instr_fail h t hf)
  | control term => exact .inl (instr_control h pc t ht)
  | ext body => exact absurd h instr_not_ext

/-! ### Rows of `programExt` (`instrExt`) -/

open BeamcProofs.Opt.Extracted.CoreToFullSsa (InFunc primitiveBlock lowerPrimitive instrExt callEdge
  exceptionTarget_in_func continuation_in_func edge_in_func instrExt_ext_targets
  instr_prim_failBlock_in_func)

/-- Every local successor of a primitive row (`primitiveBlock`) is the next row or the first row of
a block, when its lowered failure is. -/
theorem primitiveBlock_targets {f : ssa.SsaFunction} {base pc : Nat} {op : ExtPrim}
    {args : List Operand} {writes : List Nat} {raw : Option ssa.BlockId} {lowered : Option Nat}
    (failureIn : ∀ t, lowered = some t → ∃ b blk, f.blocks.val[b]? = some blk ∧ t = blockPc f base b) :
    ∀ t ∈ localTargets pc (primitiveBlock f base op args writes raw lowered), InFunc f base pc t := by
  intro t ht
  unfold primitiveBlock at ht
  split at ht
  · rename_i handler caught
    obtain ⟨e, _, he⟩ := Option.bind_eq_some_iff.mp caught
    obtain ⟨blk, hblk, hpc⟩ := exceptionTarget_in_func he
    simp only [localTargets, ExtBlock.targets, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨e.val, blk, hblk, hpc⟩
  · unfold lowerPrimitive at ht
    split at ht
    all_goals
      simp only [localTargets, termTargets, ExtBlock.targets, List.mem_append, List.mem_cons,
        List.not_mem_nil, Option.mem_toList, or_false, List.append_nil] at ht
    all_goals first
      | (rcases ht with rfl | ht
         · exact Or.inl rfl
         · exact Or.inr (failureIn t ht))
      | (rcases ht with (rfl | ht) | ht
         · exact Or.inl rfl
         · exact Or.inr (failureIn t ht)
         · simp at ht)
      | (simp at ht; done)
      | skip

/-- Every local successor of a fail-label BIF row (`bifFailure`) is the next row or the first row
of a block. -/
theorem bifFailure_targets {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {ordinary : ssa.SsaInstr} {edge : ssa.BlockId} {blk : Block}
    (h : bifFailure f base entry ordinary edge = some blk) (pc : Nat) :
    ∀ t ∈ localTargets pc blk, InFunc f base pc t := by
  have fin : ∀ (failure : Option Nat) (op : Prim) (args : List Operand) (writes : List Nat),
      Internal.continuation f base (some edge) = some failure →
      ∀ t ∈ localTargets pc (.prim ⟨op, args, writes, failure⟩), InFunc f base pc t := by
    intro failure op args writes hc t ht
    simp only [localTargets, List.mem_cons, Option.mem_toList] at ht
    rcases ht with rfl | ht
    · exact .inl rfl
    · exact .inr (continuation_in_func hc ht)
  unfold bifFailure at h
  split at h
  · simp only [Option.bind_eq_bind] at h
    obtain ⟨failure, hc, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    exact fin _ _ _ _ hc
  · split at h
    · simp only [Option.bind_eq_bind] at h
      obtain ⟨failure, hc, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      exact fin _ _ _ _ hc
    · cases h
  · cases h

/-- Every local successor of a row `instrExt` produces is the next row or the first row of a block
of the function. -/
theorem instrExt_targets {names : ExtCtx} {f : ssa.SsaFunction} {base pc : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {i : ssa.SsaInstr} {blk : Block}
    (resumeIn : ∀ r, resume = some r → ∃ b blk, f.blocks.val[b]? = some blk ∧ r.target = blockPc f base b)
    (h : instrExt names f base entry i link resume = some blk) :
    ∀ t ∈ localTargets pc blk, InFunc f base pc t := by
  -- An extended row other than a caught call has no local successor beyond its own targets.
  have extCase : ∀ body, blk = .ext body → (∀ c hd, body ≠ .caughtCall c hd) →
      ∀ t ∈ localTargets pc blk, InFunc f base pc t := by
    rintro body rfl hnc t ht
    have own := instrExt_ext_targets (pc := pc) resumeIn h
    cases body
    case caughtCall c hd => exact (hnc c hd rfl).elim
    all_goals
      simp only [localTargets, List.mem_append, List.not_mem_nil, or_false] at ht
      exact own t ht
  have h0 := h
  unfold instrExt at h
  split at h
  · split at h
    · simp only [Option.bind_eq_bind] at h
      obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        have own := instrExt_ext_targets (pc := pc) resumeIn h0
        intro t ht
        simp only [localTargets, List.mem_append] at ht
        rcases ht with ht | ht
        · exact own t ht
        · exact Or.inl (instr_control hrow pc t ht)
      · cases h
    · exact bifFailure_targets h pc
  · split at h
    · rename_i pb translated
      rw [← Option.some.inj h]
      exact primitiveBlock_targets (fun t ht => instr_prim_failBlock_in_func translated ht)
    · rename_i other translated _
      cases Option.some.inj h
      intro t ht
      exact instr_targets (by assumption) pc t ht
    · split at h
      · simp only [Option.bind_eq_bind] at h
        split at h
        · cases h; exact extCase _ rfl (by intro _ _ e; cases e)
        · cases h; exact extCase _ rfl (by intro _ _ e; cases e)
        · split at h
          · cases h
            intro t ht
            simp only [localTargets, List.mem_cons, List.not_mem_nil, Option.mem_toList,
              or_false] at ht
            first
              | exact Or.inl ht
              | (rcases ht with ht | ht
                 · exact Or.inl ht
                 · cases ht)
          · cases h
        all_goals first
          | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
             cases h; exact extCase _ rfl (by intro _ _ e; cases e))
          | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, hfail, h⟩ := Option.bind_eq_some_iff.mp h
             rw [← Option.some.inj h]
             exact primitiveBlock_targets (fun t ht => continuation_in_func hfail ht))
          | (obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
             try dsimp only at h
             obtain ⟨_, hfail, h⟩ := Option.bind_eq_some_iff.mp h
             rw [← Option.some.inj h]
             exact primitiveBlock_targets (fun t ht => continuation_in_func hfail ht))
      · cases h; exact extCase _ rfl (by intro _ _ e; cases e)
      · split at h
        · cases h; exact extCase _ rfl (by intro _ _ e; cases e)
        · cases h
      · simp only [Option.bind_eq_bind] at h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        exact extCase _ rfl (by intro _ _ e; cases e)
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        subst h
        exact extCase _ rfl (by intro _ _ e; cases e)
      · cases h

/-! ### Terminator rows -/

/-- `IsBlockPc` targets of the terminators `term` produces (tail calls have none). -/
theorem term_targets {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {link : Link} {t : ssa.SsaTerm} {tt : Term}
    (h : term f base entry localEntry t link = some tt) (pc : Nat) :
    ∀ x ∈ termTargets pc tt, IsBlockPc f base x := by
  intro x hx
  cases t with
  | Jump dst args =>
    simp only [term, Bind.bind, Option.bind] at h
    cases he : edge f base entry dst args.val with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
      subst hx
      exact edge_block he
  | Branch cond yes ys no ns =>
    simp only [term, Bind.bind, Option.bind] at h
    cases hy : edge f base entry yes ys.val with
    | none => rw [hy] at h; cases h
    | some ey =>
      rw [hy] at h
      cases hn : edge f base entry no ns.val with
      | none => rw [hn] at h; cases h
      | some en =>
        rw [hn] at h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact edge_block hy
        · exact edge_block hn
  | TailCallDirect callee args =>
    simp only [term] at h
    split at h
    · rcases BeamcProofs.Opt.Extracted.CoreToFullSsa.directCall_relocate_entry_info
        (Rel := fun _ _ _ _ => True) h h
        (fun _ fS pcS h => ⟨fS, pcS, h, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩)
        (fun _ _ _ => rfl) with ⟨_, _, reps, e, _, _⟩ | ⟨_, _, e, _⟩
      · subst e; cases reps <;> simp [termTargets] at hx
      · subst e; simp [termTargets] at hx
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      simp [termTargets] at hx
  | Return _ | TailCallBif _ _ _ | TailCallFun _ _ | TailCallApply _ _ _ | Unreachable =>
    simp only [term, Option.some.injEq] at h
    subst h
    simp [termTargets] at hx
  | Raise _ _ | Switch _ _ _ _ _ => simp [term] at h

/-- The destination of a constant select is one of its edges. -/
theorem selectDestination_mem {α : Type} (kind : SelectKind) (v : FullVal) (cases : List (FullVal × α))
    (fallback : α) :
    selectDestination kind v cases fallback = fallback ∨
      ∃ k, (k, selectDestination kind v cases fallback) ∈ cases := by
  unfold selectDestination
  cases hf : cases.find? (fun (key, _) => kind.matches v key) with
  | none => exact Or.inl rfl
  | some p =>
    refine Or.inr ⟨p.1, ?_⟩
    simpa using List.mem_of_find?_eq_some hf

/-- Every local successor of a select row is the next row or the target of one of its edges. -/
theorem lowerSelect_targets {kind : SelectKind} {value : Operand} {cases : List (FullVal × Edge)}
    {fallback : Edge} {pc : Nat} {P : Nat → Prop}
    (edges : ∀ e, (e = fallback ∨ ∃ k, (k, e) ∈ cases) → P e.target) :
    ∀ t ∈ localTargets pc (lowerSelect kind value cases fallback pc), P t := by
  intro t ht
  unfold lowerSelect at ht
  split at ht
  · simp only [localTargets, termTargets, List.mem_cons, List.not_mem_nil, or_false, or_self] at ht
    subst ht
    exact edges _ (selectDestination_mem _ _ _ _)
  · split at ht
    · split at ht
      · rename_i hyes
        simp only [localTargets, List.mem_cons, Option.mem_toList, Option.some.injEq,
          List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · rw [← hyes]; exact edges _ (Or.inr ⟨_, List.mem_singleton_self _⟩)
        · exact edges _ (Or.inl rfl)
      · split at ht
        · rename_i hfb
          simp only [localTargets, List.mem_cons, Option.mem_toList, Option.some.injEq,
            List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · rw [← hfb]; exact edges _ (Or.inl rfl)
          · exact edges _ (Or.inr ⟨_, List.mem_singleton_self _⟩)
        · simp only [localTargets, ExtBlock.targets, List.mem_append, List.mem_cons, List.map_cons,
            List.map_nil, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact (edges _ (Or.inl rfl))
          · exact (edges _ (Or.inr ⟨_, List.mem_singleton_self _⟩))
    · simp only [localTargets, ExtBlock.targets, List.mem_append, List.mem_cons, List.map_cons,
        List.map_nil, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact (edges _ (Or.inl rfl))
      · exact (edges _ (Or.inr ⟨_, List.mem_singleton_self _⟩))
  · simp only [localTargets, ExtBlock.targets, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl | ⟨⟨k, e⟩, hm, rfl⟩
    · exact (edges _ (Or.inl rfl))
    · exact (edges _ (Or.inr ⟨k, hm⟩))

/-- Every local successor of a terminator row `termBlockExt` produces is the first row of a block
of the function (a guard falls through only into the next block). -/
theorem termBlockExt_targets {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {control : ssa.SsaTerm} {pc : Nat} {blk : Block}
    (h : termBlockExt f base entry control link pc = some blk) :
    ∀ t ∈ localTargets pc blk, IsBlockPc f base t := by
  cases control with
  | Switch value kind cases target args =>
    simp only [termBlockExt, Option.bind_eq_bind] at h
    obtain ⟨lowered, arms, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fallback, otherwise, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    apply lowerSelect_targets
    rintro e (rfl | ⟨k, member⟩)
    · obtain ⟨blk, hblk, hpc⟩ := edge_in_func otherwise
      exact ⟨_, blk, hblk, hpc⟩
    · obtain ⟨c, _, hc⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.mem_of_mapM_some arms _ member
      obtain ⟨e', he', heq⟩ := Option.map_eq_some_iff.mp hc
      cases heq
      obtain ⟨blk, hblk, hpc⟩ := edge_in_func he'
      exact ⟨_, blk, hblk, hpc⟩
  | Raise tag reason =>
    simp only [termBlockExt, termExt, Option.bind_eq_bind, Option.map_eq_some_iff] at h
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    intro t ht
    simp [localTargets, termTargets] at ht
  | _ =>
    simp only [termBlockExt, termExt, Option.map_eq_some_iff] at h
    obtain ⟨tt, h, rfl⟩ := h
    intro t ht
    exact term_targets h pc t ht

/-! ### Lifting the row facts to a whole translated function -/

private def rowStep (pc : Nat) (b : ssa.SsaBlock) : Nat := pc + b.instrs.val.length + 1

private theorem fold_ge (blocks : List ssa.SsaBlock) (base : Nat) : base ≤ blocks.foldl rowStep base := by
  induction blocks generalizing base with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by simp [rowStep]; omega) (ih _)

/-- A row `index ≤ |b.instrs|` of block `n` lies before the end of the function's code. -/
private theorem fold_take_lt (blocks : List ssa.SsaBlock) (base n index : Nat) (b : ssa.SsaBlock)
    (hb : blocks[n]? = some b) (hi : index ≤ b.instrs.val.length) :
    (blocks.take n).foldl rowStep base + index < blocks.foldl rowStep base := by
  induction blocks generalizing base n with
  | nil => simp at hb
  | cons c rest ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simp only [List.take_zero, List.foldl_nil, List.foldl_cons]
      have := fold_ge rest (rowStep base c)
      simp only [rowStep] at this ⊢
      omega
    | succ n =>
      simp only [List.getElem?_cons_succ] at hb
      simp only [List.take_succ_cons, List.foldl_cons]
      exact ih _ _ hb

private theorem blockPc_fold (f : ssa.SsaFunction) (base n : Nat) :
    blockPc f base n = (f.blocks.val.take n).foldl rowStep base := rfl

/-- The rows of `f` placed at `base` end at `base + instructionCount + |blocks|`. -/
private theorem fold_end (f : ssa.SsaFunction) (base : Nat) :
    f.blocks.val.foldl rowStep base = base + instructionCount f.blocks.val + f.blocks.val.length :=
  fold_blockPc f.blocks.val base

theorem blockPc_row_lt {f : ssa.SsaFunction} {base n index : Nat} {b : ssa.SsaBlock}
    (hb : f.blocks.val[n]? = some b) (hi : index ≤ b.instrs.val.length) :
    blockPc f base n + index < base + instructionCount f.blocks.val + f.blocks.val.length := by
  rw [blockPc_fold, ← fold_end]
  exact fold_take_lt _ _ _ _ _ hb hi

theorem base_le_blockPc (f : ssa.SsaFunction) (base n : Nat) : base ≤ blockPc f base n := by
  rw [blockPc_fold]; exact fold_ge _ _

theorem isBlockPc_inside {f : ssa.SsaFunction} {base t : Nat} (h : IsBlockPc f base t) :
    base ≤ t ∧ t < base + instructionCount f.blocks.val + f.blocks.val.length := by
  obtain ⟨n, b, hb, rfl⟩ := h
  exact ⟨base_le_blockPc _ _ _, by simpa using blockPc_row_lt (index := 0) hb (Nat.zero_le _)⟩

/-- **Every local successor of a row of a translated function stays inside the function**: row
`offset` of `functionExt` sits at `base + offset`, and each of its local successors is a row of the
same function. -/
theorem functionExt_targets {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : Link} {compiled : Array Block} {entry : ssa.SsaBlock} {offset : Nat} {blk : Block}
    (head : f.blocks.val.head? = some entry)
    (run : functionExt names f base link = some compiled)
    (atOffset : compiled[offset]? = some blk) :
    ∀ t ∈ localTargets (base + offset) blk, base ≤ t ∧ t < base + compiled.size := by
  rw [functionExt_size head run]
  obtain ⟨row, block, index, hrow, hpc, rowCase⟩ := functionExt_position head run atOffset
  intro t ht
  rcases rowCase with ⟨i, hi, hrun⟩ | ⟨hidx, hrun⟩
  · have hlt : index < block.instrs.val.length := (List.getElem?_eq_some_iff.mp hi).1
    have resumeIn : ∀ r, resumeAt f base entry.params.val block index = some r →
        ∃ b blk, f.blocks.val[b]? = some blk ∧ r.target = blockPc f base b := by
      intro r hr
      unfold resumeAt at hr
      split at hr
      · exact resumeEdge_in_func hr
      · cases hr
    rcases instrExt_targets resumeIn hrun t ht with rfl | ⟨n, b, hb, rfl⟩
    · rw [hpc]
      have := blockPc_row_lt (base := base) hrow (Nat.succ_le_of_lt hlt)
      exact ⟨by have := base_le_blockPc f base row; omega, by omega⟩
    · have := isBlockPc_inside (f := f) (base := base) (t := blockPc f base n) ⟨n, b, hb, rfl⟩
      omega
  · have := isBlockPc_inside (termBlockExt_targets hrun t ht)
    omega

/-! ### The region of one placed function of a linked `programExt` -/

open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (placeFunctions moduleLayout) in
/-- Two placed functions of a module whose row ranges meet are the same placement. -/
theorem placeFunctions_overlap {fs : List ssa.SsaFunction} {start : Nat} {f g : ssa.SsaFunction}
    {b c x : Nat} (hf : (f, b) ∈ placeFunctions fs start) (hg : (g, c) ∈ placeFunctions fs start)
    (xf : b ≤ x ∧ x < blockPc f b f.blocks.val.length)
    (xg : c ≤ x ∧ x < blockPc g c g.blocks.val.length) : f = g ∧ b = c := by
  induction fs generalizing start with
  | nil => simp [placeFunctions] at hf
  | cons h rest ih =>
    simp only [placeFunctions, List.mem_cons] at hf hg
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · cases hf; cases hg; exact ⟨rfl, rfl⟩
    · cases hf
      have := (placeFunctions_mem_bounds hg).1
      omega
    · cases hg
      have := (placeFunctions_mem_bounds hf).1
      omega
    · exact ih hf hg

/-- The rows of `f` placed at `base` (its `size` rows), whose frames may differ on `fresh`. -/
def funcRegion (f : ssa.SsaFunction) (base size : Nat) (fresh : Nat → Prop) : Targets.Region :=
  ⟨f.mod_atom.val, base, base + size, fresh⟩

theorem size_end {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {link : Link}
    {compiled : Array Block} {entry : ssa.SsaBlock} (head : f.blocks.val.head? = some entry)
    (run : functionExt names f base link = some compiled) :
    blockPc f base f.blocks.val.length = base + compiled.size := by
  rw [functionExt_size head run, blockPc_fold, List.take_length, fold_end]
  omega

/-- **`Confined.targets`**: a row of the region continues inside it. -/
theorem region_targets {p : ssa.SsaProgram} {external : Exports} {program : FullSsa.Program}
    {f : ssa.SsaFunction} {base : Nat} (code : ExtFunctionCode program f base) (fresh : Nat → Prop) :
    let R := funcRegion f base code.compiled.size fresh
    ∀ pc blk, R.InT pc → (program.blocks R.m)[pc]? = some blk →
      ∀ t ∈ localTargets pc blk, R.InT t := by
  intro R pc blk inside read t ht
  obtain ⟨lo, hi⟩ := inside
  have offset : pc = base + (pc - base) := by simp only [R, funcRegion] at lo; omega
  have within : pc - base < code.compiled.size := by simp only [R, funcRegion] at lo hi; omega
  have atOffset : code.compiled[pc - base]? = some blk := by
    rw [← code.codeRead _ within, ← offset]; exact read
  rw [offset] at ht
  exact functionExt_targets code.entryRead code.lowered atOffset t ht

open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout) in
/-- **`Confined.outside`**: a row of the module outside the region never continues into it. -/
theorem region_outside {p : ssa.SsaProgram} {external : Exports} {program : FullSsa.Program}
    (built : programExt (funIndex := none) p external = some program)
    {f : ssa.SsaFunction} {base : Nat} (placed : ModuleFunctionAt p f base)
    (code : ExtFunctionCode program f base) (fresh : Nat → Prop) :
    let R := funcRegion f base code.compiled.size fresh
    ∀ pc blk, ¬ R.InT pc → (program.blocks R.m)[pc]? = some blk →
      ∀ t ∈ localTargets pc blk, ¬ R.InT t := by
  intro R pc blk outside read t ht inT
  obtain ⟨g, c, code', _, moduleEq, placed', _, _, lo', atOffset⟩ :=
    programExt_pc_origin built read
  have within' : pc - c < code'.compiled.size := (Array.getElem?_eq_some_iff.mp atOffset).1
  have offset : c + (pc - c) = pc := by omega
  have ht' : t ∈ localTargets (c + (pc - c)) blk := by rw [offset]; exact ht
  have tIn := functionExt_targets code'.entryRead code'.lowered atOffset t ht'
  have endF := size_end code.entryRead code.lowered
  have endG := size_end code'.entryRead code'.lowered
  obtain ⟨lo, hi⟩ := inT
  change base ≤ t at lo
  change t < base + code.compiled.size at hi
  have hm : g.mod_atom.val = f.mod_atom.val := moduleEq
  unfold ModuleFunctionAt at placed placed'
  rw [hm] at placed'
  simp only [moduleLayout] at placed placed'
  obtain ⟨rfl, rfl⟩ := placeFunctions_overlap placed placed' ⟨lo, by omega⟩ ⟨tIn.1, by omega⟩
  apply outside
  refine ⟨lo', ?_⟩
  change pc < base + code.compiled.size
  omega

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Rows
