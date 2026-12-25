import BeamcProofs.Sim.BeamToSsa.LiftVertical
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtCode
import BeamcProofs.Opt.Extracted.CoreToFullSsaTable

/-!
# `LIFT-PROJECT` for every program

The lifter's linked program, projected to `FullSsa` (`LiftVertical.project`), is the full-form
translation `CoreToFullSsa.programExt` of the same SSA program, for every program both accept
(`liftProject_ext`). Inside the reference translation's domain the linked program is
`.reference` of it (`LiftVertical.linked_reference_project`); outside it, row for row:

* an instruction row (`rowOf_instr`): `LiftSsaExt.instr` and `CoreToFullSsa.instrExt` take the
  same branches; a row `lowerBlock` keeps standard is the standard row of `instrExt`, any other
  row its `FullSsa.ExtBlock` (`LiftVertical.extRow`, primitives through `toExt`);
* a wait takes its resume edge from the next row, the block's closing `Jump`
  (`resumeOf_termBlock`), which `instrExt` receives as `resumeEdge`;
* a terminator row (`rowOf_termBlock`): a `Switch` is `lowerSelect` at the row's program point
  (`rowOf_select`), any other terminator the same `termExt` row (`liftTerm_eq`).

Functions occupy the same rows on both sides (`function_rows`), and modules place them at the
same bases (`fold_agrees`), so the projected rows are `programExt`'s rows.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftProjectExt

set_option maxHeartbeats 2000000

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound.Gvn (instructionCount fold_blockPc)
open private primitiveBlock moduleCode extendedProgram function_width from
  BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private directCall from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! ## Rows -/

/-- **What the step of a row asks of the linked program** beyond the row itself (`next` is the row
after it): a protected call returns to its caller, and a wait is followed by the jump it resumes
along. Only a lifted `caughtCall` row is a protected call. -/
def RowRuns (block : LiftSsaExt.Block) (next : Option LiftSsaExt.Block) : Prop :=
  match block with
  | .reference (.ext (.caughtCall _ _)) => False
  | .caughtCall call _ => call.protectable = true
  | .recvWait _ _ | .recvWaitForever => ∃ resume, LiftVertical.resumeOf next = some resume
  | _ => True

theorem runs_primitiveBlock (f : ssa.SsaFunction) (base : Nat) (op : LiftSsaExt.Primitive)
    (args : List FullSsa.Operand) (writes : List Nat) (raw : Option ssa.BlockId)
    (lowered : Option Nat) (next : Option LiftSsaExt.Block) :
    RowRuns (primitiveBlock f base op args writes raw lowered) next := by
  unfold primitiveBlock
  cases raw.bind (CoreToFullSsa.exceptionTarget f base) with
  | some handler => trivial
  | none => cases op <;> trivial

/-- The call under an exception edge returns to its caller. -/
theorem protectable_of_callEdge {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {i ordinary : ssa.SsaInstr} {edge : ssa.BlockId} {link : CoreToFullSsa.Link} {call : FullSsa.Term}
    (split_ : CoreToFullSsa.callEdge i = some (ordinary, edge))
    (row : CoreToFullSsa.instr f base entry ordinary link = some (.control call)) :
    call.protectable = true := by
  cases i <;> simp only [CoreToFullSsa.callEdge, reduceCtorEq] at split_
  case CallDirect dst id args exc =>
    cases exc <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at split_
    obtain ⟨rfl, rfl⟩ := split_
    simp only [CoreToFullSsa.instr, Option.map_eq_some_iff] at row
    obtain ⟨term, direct, same⟩ := row
    cases same
    unfold directCall at direct
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at direct
    obtain ⟨⟨callee, pc⟩, _, direct⟩ := direct
    dsimp only at direct
    repeat' split at direct
    all_goals first
      | (cases direct; done)
      | (cases direct; rfl)
      | (simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at direct
         obtain ⟨_, _, rfl⟩ := direct
         rfl)
  case CallBif dst m n args exc =>
    cases exc <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at split_
    obtain ⟨rfl, rfl⟩ := split_
    cases row
    rfl
  case CallApply dst m n args exc =>
    cases exc <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at split_
    obtain ⟨rfl, rfl⟩ := split_
    cases row
    rfl
  case CallFun dst fn args exc =>
    cases exc <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at split_
    obtain ⟨rfl, rfl⟩ := split_
    cases row
    rfl
  case Prim dst op args exc =>
    cases op <;> try (simp only [reduceCtorEq] at split_; done)
    cases exc <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at split_
    obtain ⟨rfl, rfl⟩ := split_
    simp only [CoreToFullSsa.instr] at row
    split at row
    · cases row
      rfl
    · cases row

/-- A lift primitive row projects to `programExt`'s primitive row. -/
theorem rowOf_primitiveBlock (f : ssa.SsaFunction) (base : Nat) (op : LiftSsaExt.Primitive)
    (args : List FullSsa.Operand) (writes : List Nat) (raw : Option ssa.BlockId)
    (lowered : Option Nat) (pc : Nat) (next : Option LiftSsaExt.Block) :
    LiftVertical.rowOf (primitiveBlock f base op args writes raw lowered) pc next =
      CoreToFullSsa.primitiveBlock f base (CoreToFullSsa.toExt op) args writes raw lowered := by
  unfold primitiveBlock CoreToFullSsa.primitiveBlock
  cases raw.bind (CoreToFullSsa.exceptionTarget f base) with
  | some handler => rfl
  | none => cases op <;> rfl

/-- A select row projects to `lowerSelect` at its program point. -/
theorem rowOf_select (kind : ssa.SwitchKind) (value : FullSsa.Operand)
    (cases : List (FullVal × FullSsa.Edge)) (fallback : FullSsa.Edge) (pc : Nat)
    (next : Option LiftSsaExt.Block) :
    LiftVertical.rowOf (.select kind value cases fallback) pc next =
      CoreToFullSsa.lowerSelect (CoreToFullSsa.selectKind kind) value cases fallback pc := rfl

/-- The block's closing `Jump`, in the row after a wait, gives the wait's resume edge. -/
theorem resumeOf_termBlock {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {term : ssa.SsaTerm} {link : CoreToFullSsa.Link} {tail : LiftSsaExt.Block} {r : FullSsa.Edge}
    (run : LiftSsaExt.termBlock f base entry term link = some tail)
    (resume : CoreToFullSsa.resumeEdge f base entry term = some r) :
    LiftVertical.resumeOf (some tail) = some r := by
  cases term
  case Jump dst args =>
    change CoreToFullSsa.edge f base entry dst args.val = some r at resume
    change (CoreToFullSsa.term f base entry (fun _ => none) (.Jump dst args) link).map
      (fun t => LiftSsaExt.Block.reference (.control t)) = some tail at run
    simp only [CoreToFullSsa.term, resume, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.map_some, Option.some.injEq] at run
    subst run
    rfl
  all_goals simp [CoreToFullSsa.resumeEdge] at resume

/-- **An instruction row projects to `instrExt`'s row**, given the resume edge of a wait in the
next row. -/
theorem rowOf_instr {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {i : ssa.SsaInstr} {link : CoreToFullSsa.Link}
    {resume : Option FullSsa.Edge} {lifted : LiftSsaExt.Block} {full : FullSsa.Block}
    {pc : Nat} {next : Option LiftSsaExt.Block}
    (liftRun : LiftSsaExt.instr names f base entry i link = some lifted)
    (fullRun : CoreToFullSsa.instrExt names f base entry i link resume = some full)
    (resumes : ∀ r, resume = some r → LiftVertical.resumeOf next = some r) :
    LiftVertical.rowOf lifted pc next = full := by
  unfold LiftSsaExt.instr at liftRun
  unfold CoreToFullSsa.instrExt at fullRun
  cases call : CoreToFullSsa.callEdge i with
  | some pair =>
    obtain ⟨ordinary, edge⟩ := pair
    rw [call] at liftRun fullRun
    try dsimp only at liftRun fullRun
    cases target : CoreToFullSsa.exceptionTarget f base edge with
    | some handler =>
      rw [target] at liftRun fullRun
      try dsimp only at liftRun fullRun
      cases row : CoreToFullSsa.instr f base entry ordinary link with
      | none => simp [row] at liftRun
      | some x =>
        cases x <;> simp [row] at liftRun fullRun
        subst_vars
        rfl
    | none =>
      rw [target] at liftRun fullRun
      try dsimp only at liftRun fullRun
      obtain ⟨b, run, rfl⟩ := Option.map_eq_some_iff.mp liftRun
      obtain rfl : b = full := Option.some.inj (run.symm.trans fullRun)
      rfl
  | none =>
    rw [call] at liftRun fullRun
    try dsimp only at liftRun fullRun
    cases row : CoreToFullSsa.instr f base entry i link with
    | some x =>
      rw [row] at liftRun fullRun
      try dsimp only at liftRun fullRun
      cases x with
      | prim body =>
        cases liftRun
        cases fullRun
        exact rowOf_primitiveBlock _ _ _ _ _ _ _ _ _
      | control c =>
        cases liftRun
        cases fullRun
        rfl
      | ext b =>
        cases liftRun
        cases fullRun
        rfl
    | none =>
      rw [row] at liftRun fullRun
      try dsimp only at liftRun fullRun
      cases i
      all_goals try (simp at liftRun; done)
      case MakeCons dst head tail =>
        cases liftRun
        cases fullRun
        rfl
      case RecvPeek msg flag =>
        cases hm : f.val_types.val[msg.val]? with
        | none => simp [hm] at liftRun
        | some tm =>
          cases hf : f.val_types.val[flag.val]? with
          | none => simp [hm, hf] at liftRun
          | some tf =>
            cases tm <;> cases tf <;> simp [hm, hf] at liftRun fullRun <;> (subst_vars; rfl)
      case RecvWait d t =>
        cases d <;> cases t <;> try (simp at liftRun; done)
        · cases liftRun
          obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp fullRun
          simp [LiftVertical.rowOf, LiftVertical.lowerBlock, LiftVertical.extRow, resumes r hr]
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at liftRun fullRun
          obtain ⟨e1, h1, rfl⟩ := liftRun
          obtain ⟨e2, h2, r, hr, rfl⟩ := fullRun
          obtain rfl : e1 = e2 := Option.some.inj (h1.symm.trans h2)
          simp [LiftVertical.rowOf, LiftVertical.lowerBlock, LiftVertical.extRow, resumes r hr]
      case Prim dsts op args fail =>
        dsimp only at liftRun fullRun
        revert liftRun fullRun
        generalize args.val = xs
        intro liftRun fullRun
        split at liftRun
        all_goals first
          | (simp at liftRun; done)
          | (cases liftRun
             try dsimp only at fullRun
             cases fullRun
             rfl)
          | (try dsimp only at fullRun
             by_cases empty : dsts.val.isEmpty = true <;>
               simp [empty] at liftRun fullRun <;> subst_vars <;> rfl)
          | (try dsimp only at fullRun
             simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
               Option.some.injEq] at liftRun fullRun
             obtain ⟨b1, h1, rfl⟩ := liftRun
             obtain ⟨b2, h2, rfl⟩ := fullRun
             obtain rfl : b1 = b2 := Option.some.inj (h1.symm.trans h2)
             rfl)
          | (try dsimp only at fullRun
             simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
               Option.some.injEq] at liftRun fullRun
             obtain ⟨t1, h1, b1, h2, c1, h3, rfl⟩ := liftRun
             obtain ⟨t2, h4, b2, h5, c2, h6, rfl⟩ := fullRun
             obtain rfl : t1 = t2 := Option.some.inj (h1.symm.trans h4)
             obtain rfl : b1 = b2 := Option.some.inj (h2.symm.trans h5)
             obtain rfl : c1 = c2 := Option.some.inj (h3.symm.trans h6)
             exact rowOf_primitiveBlock _ _ _ _ _ _ _ _ _)
          | (split at fullRun
             all_goals first
               | (exfalso; solve_by_elim; done)
               | (exfalso; simp_all; done)
               | (rw [CoreToFullSsa.liftPrimitiveWithOperands_eq] at liftRun
                  cases hp : CoreToFullSsa.primitiveWithOperands names op
                      (xs.map (CoreToFullSsa.operand entry)) with
                  | none => simp [hp] at liftRun
                  | some pair =>
                    obtain ⟨tr, ops⟩ := pair
                    simp only [hp, Option.map_some, Option.bind_eq_bind, Option.bind_some,
                      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at liftRun fullRun
                    obtain ⟨c1, h1, rfl⟩ := liftRun
                    obtain ⟨c2, h2, rfl⟩ := fullRun
                    obtain rfl : c1 = c2 := Option.some.inj (h1.symm.trans h2)
                    rw [rowOf_primitiveBlock, CoreToFullSsa.toExt_boxResult,
                      CoreToFullSsa.toExt_ofExt]))

/-- **An instruction row runs**, given the resume edge of a wait in the next row. -/
theorem runs_instr {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {i : ssa.SsaInstr} {link : CoreToFullSsa.Link}
    {resume : Option FullSsa.Edge} {lifted : LiftSsaExt.Block} {full : FullSsa.Block}
    {next : Option LiftSsaExt.Block}
    (liftRun : LiftSsaExt.instr names f base entry i link = some lifted)
    (fullRun : CoreToFullSsa.instrExt names f base entry i link resume = some full)
    (resumes : ∀ r, resume = some r → LiftVertical.resumeOf next = some r) :
    RowRuns lifted next := by
  unfold LiftSsaExt.instr at liftRun
  unfold CoreToFullSsa.instrExt at fullRun
  cases call : CoreToFullSsa.callEdge i with
  | some pair =>
    obtain ⟨ordinary, edge⟩ := pair
    rw [call] at liftRun
    dsimp only at liftRun
    cases target : CoreToFullSsa.exceptionTarget f base edge with
    | some handler =>
      rw [target] at liftRun
      dsimp only at liftRun
      cases row : CoreToFullSsa.instr f base entry ordinary link with
      | none => simp [row] at liftRun
      | some x =>
        cases x <;> simp [row] at liftRun
        subst_vars
        exact protectable_of_callEdge call row
    | none =>
      rw [target] at liftRun
      dsimp only at liftRun
      obtain ⟨b, run, rfl⟩ := Option.map_eq_some_iff.mp liftRun
      unfold CoreToFullSsa.bifFailure at run
      repeat' split at run
      all_goals first
        | (cases run; done)
        | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at run
           obtain ⟨_, _, rfl⟩ := run
           trivial)
  | none =>
    rw [call] at liftRun fullRun
    dsimp only at liftRun fullRun
    cases row : CoreToFullSsa.instr f base entry i link with
    | some x =>
      rw [row] at liftRun
      cases x with
      | prim body =>
        cases liftRun
        exact runs_primitiveBlock _ _ _ _ _ _ _ _
      | control c =>
        cases liftRun
        trivial
      | ext b => exact absurd row CoreToFullSsa.instr_not_ext
    | none =>
      rw [row] at liftRun fullRun
      dsimp only at liftRun fullRun
      cases i
      all_goals try (simp at liftRun; done)
      case MakeCons dst head tail =>
        cases liftRun
        trivial
      case RecvPeek msg flag =>
        dsimp only at liftRun
        split at liftRun
        · cases liftRun
          trivial
        · cases liftRun
      case RecvWait d t =>
        cases d <;> cases t <;> try (simp at liftRun; done)
        · cases liftRun
          obtain ⟨r, hr, _⟩ := Option.map_eq_some_iff.mp fullRun
          exact ⟨r, resumes r hr⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at liftRun fullRun
          obtain ⟨_, _, rfl⟩ := liftRun
          obtain ⟨_, _, r, hr, _⟩ := fullRun
          exact ⟨r, resumes r hr⟩
      case Prim dsts op args fail =>
        clear fullRun
        dsimp only at liftRun
        revert liftRun
        generalize args.val = xs
        intro liftRun
        split at liftRun
        all_goals first
          | (simp at liftRun; done)
          | (cases liftRun
             trivial)
          | (by_cases empty : dsts.val.isEmpty = true <;>
               simp [empty] at liftRun <;> subst_vars <;> trivial)
          | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
               Option.some.injEq] at liftRun
             first
               | (obtain ⟨_, _, rfl⟩ := liftRun
                  trivial)
               | (obtain ⟨_, _, _, _, _, _, rfl⟩ := liftRun
                  exact runs_primitiveBlock _ _ _ _ _ _ _ _))

/-- **A terminator row runs.** -/
theorem runs_termBlock {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : CoreToFullSsa.Link} {next : Option LiftSsaExt.Block}
    {lifted : LiftSsaExt.Block}
    (liftRun : LiftSsaExt.termBlock f base entry control link = some lifted) :
    RowRuns lifted next := by
  unfold LiftSsaExt.termBlock at liftRun
  cases control
  case Switch value kind cases target args =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at liftRun
    obtain ⟨_, _, _, _, rfl⟩ := liftRun
    trivial
  all_goals
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp liftRun
    trivial

/-- **A terminator row projects to `termBlockExt`'s row** at its program point. -/
theorem rowOf_termBlock {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : CoreToFullSsa.Link} {pc : Nat} {next : Option LiftSsaExt.Block}
    {lifted : LiftSsaExt.Block} {full : FullSsa.Block}
    (liftRun : LiftSsaExt.termBlock f base entry control link = some lifted)
    (fullRun : CoreToFullSsa.termBlockExt f base entry control link pc = some full) :
    LiftVertical.rowOf lifted pc next = full := by
  unfold LiftSsaExt.termBlock at liftRun
  unfold CoreToFullSsa.termBlockExt at fullRun
  cases control
  case Switch value kind cases target args =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at liftRun fullRun
    obtain ⟨l1, h1, f1, h2, rfl⟩ := liftRun
    obtain ⟨l2, h3, f2, h4, rfl⟩ := fullRun
    obtain rfl : l1 = l2 := Option.some.inj (h1.symm.trans h3)
    obtain rfl : f1 = f2 := Option.some.inj (h2.symm.trans h4)
    exact rowOf_select _ _ _ _ _ _
  all_goals
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp liftRun
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp fullRun
    obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
    rfl

/-! ## Functions and modules -/

/-- `L` projects to `E` when its rows start at program point `start` (`LiftVertical.rowOf`
at each row, given the row after it), and each of its rows runs (`RowRuns`). -/
def Agrees (L : Array LiftSsaExt.Block) (E : Array FullSsa.Block) (start : Nat) : Prop :=
  L.size = E.size ∧ ∀ offset block, L[offset]? = some block → ∀ next,
    (offset + 1 < L.size → next = L[offset + 1]?) →
    some (LiftVertical.rowOf block (start + offset) next) = E[offset]? ∧ RowRuns block next

theorem Agrees.empty (start : Nat) : Agrees #[] #[] start :=
  ⟨rfl, fun offset block read => by simp at read⟩

theorem Agrees.append {A B : Array LiftSsaExt.Block} {A' B' : Array FullSsa.Block} {s : Nat}
    (ha : Agrees A A' s) (hb : Agrees B B' (s + A.size)) : Agrees (A ++ B) (A' ++ B') s := by
  refine ⟨by simp only [Array.size_append, ha.1, hb.1], fun offset block read next nexts => ?_⟩
  by_cases inside : offset < A.size
  · rw [Array.getElem?_append_left inside] at read
    rw [Array.getElem?_append_left (ha.1 ▸ inside)]
    refine ha.2 offset block read next fun more => ?_
    rw [nexts (by simp only [Array.size_append]; omega), Array.getElem?_append_left more]
  · have le : A.size ≤ offset := Nat.le_of_not_gt inside
    rw [Array.getElem?_append_right le] at read
    rw [Array.getElem?_append_right (ha.1 ▸ le), ← ha.1]
    have shifted := hb.2 (offset - A.size) block read next fun more => by
      rw [nexts (by simp only [Array.size_append]; omega), Array.getElem?_append_right (by omega),
        show offset + 1 - A.size = offset - A.size + 1 by omega]
    rwa [show s + A.size + (offset - A.size) = s + offset by omega] at shifted

private theorem mapM_at {α β : Type} {lower : α → Option β}
    {input : List α} {output : List β} {index : Nat} {x : α}
    (run : input.mapM lower = some output) (seen : input[index]? = some x) :
    ∃ y, output[index]? = some y ∧ lower x = some y := by
  have relation := List.mapM_eq_some_iff_forall₂.mp run
  clear run
  induction relation generalizing index with
  | nil => simp at seen
  | @cons head result source rest first linked ih =>
    cases index with
    | zero =>
      change some head = some x at seen
      cases Option.some.inj seen
      exact ⟨result, rfl, first⟩
    | succ index =>
      exact ih seen

private theorem blockPc_ge (f : ssa.SsaFunction) (base row : Nat) :
    base ≤ CoreToFullSsa.blockPc f base row := by
  unfold CoreToFullSsa.blockPc
  rw [fold_blockPc]
  omega

/-- **A function's rows project to `functionExt`'s rows.** -/
theorem function_rows {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : CoreToFullSsa.Link} {L : Array LiftSsaExt.Block} {E : Array FullSsa.Block}
    (liftRun : LiftSsaExt.function names f base link = some L)
    (fullRun : CoreToFullSsa.functionExt names f base link = some E) :
    Agrees L E base := by
  cases head : f.blocks.val.head? with
  | none => simp [CoreToFullSsa.functionExt, head] at fullRun
  | some entry =>
    have sizeL := function_width liftRun
    have sizeE := CoreToFullSsa.functionExt_size head fullRun
    have pcEnd : CoreToFullSsa.blockPc f base f.blocks.val.length =
        base + instructionCount f.blocks.val + f.blocks.val.length := by
      unfold CoreToFullSsa.blockPc
      rw [List.take_length, fold_blockPc]
    have sizes : L.size = E.size := by omega
    refine ⟨sizes, fun offset block read next nexts => ?_⟩
    have insideL := (Array.getElem?_eq_some_iff.mp read).1
    obtain ⟨actual, actualAt⟩ : ∃ actual, E[offset]? = some actual :=
      ⟨E[offset]'(sizes ▸ insideL), Array.getElem?_eq_getElem _⟩
    rw [actualAt]
    obtain ⟨row, b, index, rowAt, position, shape⟩ :=
      CoreToFullSsa.functionExt_position head fullRun actualAt
    obtain ⟨entry', body, tail, head', bodyRun, termRun, layout⟩ :=
      LiftSsaExt.function_block liftRun rowAt
    obtain rfl : entry' = entry := Option.some.inj (head'.symm.trans head)
    have bodyLength : body.length = b.instrs.val.length :=
      (List.mapM_eq_some_iff_forall₂.mp bodyRun).length_eq.symm
    have ge := blockPc_ge f base row
    have at_ : ∀ k ≤ body.length, CoreToFullSsa.blockPc f base row - base + k = offset + (k - index) →
        index ≤ k → L[offset + (k - index)]? = (body ++ [tail])[k]? := by
      intro k bound same _
      rw [← same]
      exact layout k bound
    rcases shape with ⟨i, iAt, translated⟩ | ⟨atEnd, translated⟩
    · have inside := (List.getElem?_eq_some_iff.mp iAt).1
      obtain ⟨lb, lbAt, liftRow⟩ := mapM_at bodyRun iAt
      have here := at_ index (by omega) (by omega) (Nat.le_refl _)
      rw [Nat.sub_self, Nat.add_zero, List.getElem?_append_left (by omega), lbAt, read] at here
      obtain rfl := Option.some.inj here
      have resumes : ∀ r, CoreToFullSsa.resumeAt f base entry'.params.val b index = some r →
          LiftVertical.resumeOf next = some r := by
        intro r resumed
        unfold CoreToFullSsa.resumeAt at resumed
        split at resumed
        · rename_i last
          have after := at_ (index + 1) (by omega) (by omega) (by omega)
          rw [show index + 1 - index = 1 by omega, List.getElem?_append_right (by omega),
            show index + 1 - body.length = 0 by omega, List.getElem?_cons_zero] at after
          have more : offset + 1 < L.size := (Array.getElem?_eq_some_iff.mp after).1
          rw [nexts more, after]
          exact resumeOf_termBlock termRun resumed
        · cases resumed
      exact ⟨congrArg some (rowOf_instr liftRow translated resumes),
        runs_instr liftRow translated resumes⟩
    · have here := at_ index (by omega) (by omega) (Nat.le_refl _)
      rw [Nat.sub_self, Nat.add_zero, List.getElem?_append_right (by omega),
        show index - body.length = 0 by omega, List.getElem?_cons_zero, read] at here
      obtain rfl := Option.some.inj here
      exact ⟨congrArg some (rowOf_termBlock termRun translated), runs_termBlock termRun⟩

/-- The functions of a module, placed one after another from `start`, project row for row. -/
theorem fold_agrees {names : CoreToFullSsa.ExtCtx} {link : CoreToFullSsa.Link} :
    ∀ (fs : List ssa.SsaFunction) (start : Nat) (Ls : List (Array LiftSsaExt.Block))
      (Es : List (Array FullSsa.Block)) (accL : Array LiftSsaExt.Block) (accE : Array FullSsa.Block),
      List.Forall₂ (fun (pair : ssa.SsaFunction × Nat) code =>
        LiftSsaExt.function names pair.1 pair.2 link = some code)
        (CoreToFullSsa.Internal.placeFunctions fs start) Ls →
      List.Forall₂ (fun (pair : ssa.SsaFunction × Nat) code =>
        CoreToFullSsa.functionExt names pair.1 pair.2 link = some code)
        (CoreToFullSsa.Internal.placeFunctions fs start) Es →
      Agrees accL accE 0 → accL.size = start →
      Agrees (Ls.foldl (· ++ ·) accL) (Es.foldl (· ++ ·) accE) 0
  | [], start, Ls, Es, accL, accE, hL, hE, acc, _ => by
    change List.Forall₂ _ [] Ls at hL
    change List.Forall₂ _ [] Es at hE
    cases hL
    cases hE
    exact acc
  | f :: rest, start, Ls, Es, accL, accE, hL, hE, acc, size => by
    change List.Forall₂ _ ((f, start) :: CoreToFullSsa.Internal.placeFunctions rest
      (CoreToFullSsa.blockPc f start f.blocks.val.length)) Ls at hL
    change List.Forall₂ _ ((f, start) :: CoreToFullSsa.Internal.placeFunctions rest
      (CoreToFullSsa.blockPc f start f.blocks.val.length)) Es at hE
    cases Ls with
    | nil => cases hL
    | cons L0 Lrest =>
      cases Es with
      | nil => cases hE
      | cons E0 Erest =>
        obtain ⟨l0, lrest⟩ := List.forall₂_cons.mp hL
        obtain ⟨e0, erest⟩ := List.forall₂_cons.mp hE
        have width := function_width l0
        simp only [List.foldl_cons]
        refine fold_agrees rest _ Lrest Erest _ _ lrest erest ?_ ?_
        · exact Agrees.append acc (by rw [Nat.zero_add, size]; exact function_rows l0 e0)
        · rw [Array.size_append, size, width]

/-- **A module's rows project to `moduleCodeExt`'s rows.** -/
theorem module_agrees {core : ssa.SsaProgram} {m : Nat}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    {lifted : Nat × Array LiftSsaExt.Block} {full : Nat × Array FullSsa.Block}
    (liftRun : moduleCode core m funIndex = some lifted)
    (fullRun : CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex) m =
      some full) :
    lifted.1 = m ∧ full.1 = m ∧ Agrees lifted.2 full.2 0 := by
  unfold moduleCode at liftRun
  unfold CoreToFullSsa.moduleCodeExt at fullRun
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at liftRun fullRun
  obtain ⟨Ls, lsRun, rfl⟩ := liftRun
  obtain ⟨Es, esRun, rfl⟩ := fullRun
  refine ⟨rfl, rfl, ?_⟩
  have hL : List.Forall₂ (fun (pair : ssa.SsaFunction × Nat) code =>
      LiftSsaExt.function (.ofProgram core) pair.1 pair.2 (CoreToFullSsa.programLink core funIndex) = some code)
      (CoreToFullSsa.Internal.placeFunctions
        (core.functions.val.filter (fun f => f.mod_atom.val == m)) 0) Ls :=
    List.mapM_eq_some_iff_forall₂.mp lsRun
  have hE : List.Forall₂ (fun (pair : ssa.SsaFunction × Nat) code =>
      CoreToFullSsa.functionExt (.ofProgram core) pair.1 pair.2
        (CoreToFullSsa.programLink core funIndex) = some code)
      (CoreToFullSsa.Internal.placeFunctions
        (core.functions.val.filter (fun f => f.mod_atom.val == m)) 0) Es :=
    List.mapM_eq_some_iff_forall₂.mp esRun
  exact fold_agrees (names := .ofProgram core) (link := CoreToFullSsa.programLink core funIndex)
    _ 0 Ls Es #[] #[] hL hE (Agrees.empty 0) rfl

/-- Rows that project row for row from program point 0 are the projection. -/
theorem project_of_agrees {L : Array LiftSsaExt.Block} {E : Array FullSsa.Block}
    (agrees : Agrees L E 0) : L.mapIdx (LiftVertical.projectRow L) = E := by
  apply Array.ext_getElem?
  intro pc
  rw [Array.getElem?_mapIdx]
  cases read : L[pc]? with
  | none =>
    have outside : L.size ≤ pc := by
      rcases Nat.lt_or_ge pc L.size with inside | outside
      · rw [Array.getElem?_eq_getElem inside] at read
        cases read
      · exact outside
    rw [Option.map_none, Array.getElem?_eq_none (agrees.1 ▸ outside)]
  | some block =>
    have row := (agrees.2 pc block read L[pc + 1]? fun _ => rfl).1
    rw [Nat.zero_add] at row
    rw [Option.map_some, ← row]
    rfl

private theorem lookup_agrees {core : ssa.SsaProgram}
    {funIndex : Option CoreToFullSsa.FunIndexTable} (m : Nat) :
    ∀ {mods : List Nat} {rows : List (Nat × Array LiftSsaExt.Block)}
      {code : List (Nat × Array FullSsa.Block)},
      List.Forall₂ (fun m r => moduleCode core m funIndex = some r) mods rows →
      List.Forall₂ (fun m c =>
        CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex) m = some c)
        mods code →
      ((rows.lookup m).getD #[]).mapIdx (LiftVertical.projectRow ((rows.lookup m).getD #[])) =
        (code.lookup m).getD #[]
  | [], rows, code, hr, hc => by
    cases hr
    cases hc
    rfl
  | m0 :: rest, rows, code, hr, hc => by
    cases rows with
    | nil => cases hr
    | cons r0 rrest =>
      cases code with
      | nil => cases hc
      | cons c0 crest =>
        obtain ⟨hr0, hrest⟩ := List.forall₂_cons.mp hr
        obtain ⟨hc0, hcrest⟩ := List.forall₂_cons.mp hc
        obtain ⟨k1, k2, agrees⟩ := module_agrees hr0 hc0
        obtain ⟨a, L⟩ := r0
        obtain ⟨b, E⟩ := c0
        dsimp only at k1 k2 agrees
        simp only [List.lookup]
        rw [show b = a from k2.trans k1.symm]
        cases m == a with
        | true => exact project_of_agrees agrees
        | false => exact lookup_agrees m hrest hcrest

/-- **`LIFT-PROJECT` for every program** (L1): the projection of the lifter's linked program is
the full-form translation `programExt` of the same program, for any program both accept. -/
theorem liftProject_ext {core : ssa.SsaProgram} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    {lifted : LiftSsaExt.Program} {input : FullSsa.Program}
    (linked : LiftSsaExt.program core external funIndex = some lifted)
    (full : CoreToFullSsa.programExt core external funIndex = some input) :
    LiftVertical.project lifted = input := by
  unfold LiftSsaExt.program at linked
  cases standard : CoreToFullSsa.program core external funIndex with
  | some std =>
    rw [standard] at linked
    cases linked
    exact Option.some.inj ((CoreToFullSsa.programExt_of_program_with standard).symm.trans full)
  | none =>
    rw [standard] at linked
    unfold extendedProgram at linked
    unfold CoreToFullSsa.programExt at full
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at linked full
    obtain ⟨rows, rowsRun, rfl⟩ := linked
    obtain ⟨code, codeRun, rfl⟩ := full
    have hr := List.mapM_eq_some_iff_forall₂.mp rowsRun
    have hc := List.mapM_eq_some_iff_forall₂.mp codeRun
    simp only [LiftVertical.project]
    congr 1
    funext m
    exact lookup_agrees m hr hc

/-! ## The rows of a linked program run -/

/-- Every row of the program runs (`RowRuns`). -/
def Runs (program : LiftSsaExt.Program) : Prop :=
  ∀ m pc block, program.fetch ⟨m, pc⟩ = some block → RowRuns block (program.fetch ⟨m, pc + 1⟩)

private theorem lookup_runs {core : ssa.SsaProgram}
    {funIndex : Option CoreToFullSsa.FunIndexTable} (m : Nat) :
    ∀ {mods : List Nat} {rows : List (Nat × Array LiftSsaExt.Block)}
      {code : List (Nat × Array FullSsa.Block)},
      List.Forall₂ (fun m r => moduleCode core m funIndex = some r) mods rows →
      List.Forall₂ (fun m c =>
        CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex) m = some c)
        mods code →
      ∀ pc block, ((rows.lookup m).getD #[])[pc]? = some block →
        RowRuns block ((rows.lookup m).getD #[])[pc + 1]?
  | [], rows, code, hr, hc => by
    cases hr
    intro pc block read
    simp at read
  | m0 :: rest, rows, code, hr, hc => by
    cases rows with
    | nil => cases hr
    | cons r0 rrest =>
      cases code with
      | nil => cases hc
      | cons c0 crest =>
        obtain ⟨hr0, hrest⟩ := List.forall₂_cons.mp hr
        obtain ⟨hc0, hcrest⟩ := List.forall₂_cons.mp hc
        obtain ⟨-, -, agrees⟩ := module_agrees hr0 hc0
        obtain ⟨a, L⟩ := r0
        dsimp only at agrees
        simp only [List.lookup]
        cases m == a with
        | true => exact fun pc block read => (agrees.2 pc block read _ fun _ => rfl).2
        | false => exact lookup_runs m hrest hcrest

/-- **The rows of an extended linked program run**, for any program both translations accept. -/
theorem runs_of_link {core : ssa.SsaProgram} {external : Exports}
    {funIndex : Option CoreToFullSsa.FunIndexTable}
    {tables : FullSsa.Program} {blocks : Nat → Array LiftSsaExt.Block} {input : FullSsa.Program}
    (linked : LiftSsaExt.program core external funIndex = some (.extended tables blocks))
    (full : CoreToFullSsa.programExt core external funIndex = some input) :
    Runs (.extended tables blocks) := by
  unfold LiftSsaExt.program at linked
  cases standard : CoreToFullSsa.program core external funIndex with
  | some std =>
    rw [standard] at linked
    cases linked
  | none =>
    rw [standard] at linked
    unfold extendedProgram at linked
    unfold CoreToFullSsa.programExt at full
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at linked full
    obtain ⟨rows, rowsRun, same⟩ := linked
    obtain ⟨code, codeRun, -⟩ := full
    cases same
    exact fun m => lookup_runs m (List.mapM_eq_some_iff_forall₂.mp rowsRun)
      (List.mapM_eq_some_iff_forall₂.mp codeRun)

end BeamcProofs.Sim.BeamToSsa.LiftProjectExt
