import BeamcProofs.SsaSym.SrcWalk
import BeamcProofs.CertCheck.CaughtLink
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtShape
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtRows
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtCode

/-!
# Where a frame holds an exception (P2; with LV, E, Fable)

A frame gets an exception in `caught` where it lands in a handler's block, and the block's landing row takes it. Between
the two only runtime checks run, or the jump of a trampoline block to the block with `GetException`: `LandPos` says so of
the program point alone, and `CaughtPos` of the current frame. It is a fact of the source and the code, with no path and
no walk in it, so the checker needs no bit for it: at any other row the frame holds nothing (`none_at_row`), hence at every
call, return and raise, and no suspended frame ever holds an exception (`none_of_push`).

A landing the source enters with nothing in `caught` has no step: `Top.SafeFrom` excludes it, the checker does not.

* `LandPos.next`: a step at such a point keeps the exception and stays at one, or is the landing's.
* `landPos_of_handler`: the block of a handler (`handlerAt`) starts at one.
* `CaughtPos.quiet`: a silent run (`Quiet`) keeps `CaughtPos`: it passes no landing.
* `Held`: `CaughtLink` and `CaughtPos`, the component of `StackRun.StackR`.
-/

namespace BeamcProofs.CertCheck.CaughtPos

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.SsaSym.Ext (RowsAt Quiet QuietRow LandRow ResVia ProcKeep step_at)
open BeamcProofs.CertCheck.CaughtLink (StackClear CaughtLink)

variable {World : Type}

/-! ## The points -/

/-- The row of a runtime check (`instrExt_check_row`). -/
inductive IsCheck : Block → Prop
  | reds (c : Nat) : IsCheck (.control (.checkReductions c))
  | heap (w : Nat) : IsCheck (.prim ⟨.gcSafepoint w, [], [], none⟩)

/-- From `pc` on: runtime checks, then the landing of `kind`. -/
inductive Near (code : Program) (m : Nat) (kind : HandlerKind) : Nat → Prop
  | land {pc : Nat} {w : List Nat} : (code.blocks m)[pc]? = some (.ext (.landing kind w)) → Near code m kind pc
  | check {pc : Nat} {row : Block} : (code.blocks m)[pc]? = some row → IsCheck row → Near code m kind (pc + 1) →
      Near code m kind pc

/-- From `pc` on: runtime checks, then the landing of `kind`, or a trampoline's jump to `GetException`'s block. -/
inductive Before (code : Program) (m : Nat) : HandlerKind → Nat → Prop
  | near {kind : HandlerKind} {pc : Nat} : Near code m kind pc → Before code m kind pc
  | check {kind : HandlerKind} {pc : Nat} {row : Block} : (code.blocks m)[pc]? = some row → IsCheck row →
      Before code m kind (pc + 1) → Before code m kind pc
  | jump {pc : Nat} {e : Edge} : (code.blocks m)[pc]? = some (.control (.condBr (.constant (.bool true)) e e)) →
      Near code m .tryHandler e.target → Before code m .tryHandler pc

/-- The point has the landing of `kind` ahead of it. -/
def LandPos (code : Program) (kind : HandlerKind) (pt : Point) : Prop :=
  Before code pt.modAtom kind pt.pc

/-- **The current frame holds an exception only ahead of the landing that takes it.** -/
def CaughtPos (code : Program) (σs : State World) : Prop :=
  ∀ h e, σs.frame.caught = some (h, e) → LandPos code h.kind σs.frame.point

theorem CaughtPos.of_none {code : Program} {σs : State World} (h : σs.frame.caught = none) : CaughtPos code σs :=
  fun _ _ e => by rw [h] at e; cases e

/-- What the row at a landing point is. -/
theorem Before.or {code : Program} {m : Nat} {kind : HandlerKind} {pc : Nat} (h : Before code m kind pc) :
    (∃ w, (code.blocks m)[pc]? = some (.ext (.landing kind w))) ∨
      (∃ row, (code.blocks m)[pc]? = some row ∧ IsCheck row ∧ Before code m kind (pc + 1)) ∨
      ∃ e : Edge, (code.blocks m)[pc]? = some (.control (.condBr (.constant (.bool true)) e e)) ∧ kind = .tryHandler ∧
        Near code m .tryHandler e.target := by
  cases h with
  | near h =>
    cases h with
    | land h => exact .inl ⟨_, h⟩
    | check h c n => exact .inr (.inl ⟨_, h, c, .near n⟩)
  | check h c n => exact .inr (.inl ⟨_, h, c, n⟩)
  | jump h n => exact .inr (.inr ⟨_, h, rfl, n⟩)

/-! ## A step there -/

/-- A resumed step is the row's. -/
theorem resume_row {runtime : Runtime World} {code : Program} {s s' : State World} {tr : Trace} {row : Block}
    (at_ : (code.blocks s.currentModule)[s.frame.point.pc]? = some row)
    (st : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s') :
    exec runtime code s row = .next tr s' ∨ exec runtime code s row = .blocked tr s' := by
  unfold BeamcProofs.Top.resumeStep at st
  rw [step_at at_] at st
  cases e : exec runtime code s row with
  | next t n => rw [e] at st; exact .inl st
  | blocked t n =>
    rw [e] at st
    right
    cases st
    rfl
  | done t v => rw [e] at st; cases st
  | stuck => rw [e] at st; cases st

/-- A runtime check moves to the next row and keeps the exception and the callers. -/
theorem exec_check {runtime : Runtime World} {code : Program} {row : Block} (c : IsCheck row) (s : State World) :
    ∃ tr s', exec runtime code s row = .next tr s' ∧ s'.frame.caught = s.frame.caught ∧ s'.stack = s.stack ∧
      s'.frame.point = ⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩ := by
  cases c with
  | reds c => exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | heap w => exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- An unconditional edge keeps the exception and the callers. -/
theorem exec_jump {runtime : Runtime World} {code : Program} {e : Edge} (s : State World) {r : TracedStep (State World)}
    (h : exec runtime code s (.control (.condBr (.constant (.bool true)) e e)) = r) :
    r = .stuck ∨ ∃ tr s', r = .next tr s' ∧ s'.frame.caught = s.frame.caught ∧ s'.stack = s.stack ∧
      s'.frame.point = ⟨s.frame.point.modAtom, e.target⟩ := by
  have h : execEdge runtime s e = r := h
  unfold execEdge at h
  split at h
  · exact .inl h.symm
  · unfold jump at h
    dsimp only at h
    split at h
    · exact .inr ⟨_, _, h.symm, rfl, rfl, rfl⟩
    · exact .inr ⟨_, _, h.symm, rfl, rfl, rfl⟩

/-- A landing leaves nothing held, and keeps the callers. -/
theorem exec_land {runtime : Runtime World} {code : Program} {kind : HandlerKind} {w : List Nat} (s : State World)
    {r : TracedStep (State World)} (h : exec runtime code s (.ext (.landing kind w)) = r) :
    r = .stuck ∨ ∃ s', r = .next [] s' ∧ s'.frame.caught = none ∧ s'.stack = s.stack := by
  have h : execExt runtime code s (.landing kind w) = r := h
  unfold execExt at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · exact .inr ⟨_, h.symm, rfl, rfl⟩
      · exact .inl h.symm
    · exact .inl h.symm
  · exact .inl h.symm

/-- **A step at a landing point** keeps the callers, and the exception with a landing point, or is the landing's. -/
theorem LandPos.next {runtime : Runtime World} {code : Program} {s s' : State World} {tr : Trace} {kind : HandlerKind}
    (lp : LandPos code kind s.frame.point)
    (st : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s') :
    s'.stack = s.stack ∧
      ((s'.frame.caught = s.frame.caught ∧ LandPos code kind s'.frame.point) ∨
        (s'.frame.caught = none ∧
          ∃ w, (code.blocks s.currentModule)[s.frame.point.pc]? = some (.ext (.landing kind w)))) := by
  rcases Before.or lp with ⟨w, at_⟩ | ⟨row, at_, c, n⟩ | ⟨e, at_, hk, n⟩
  · have at' : (code.blocks s.currentModule)[s.frame.point.pc]? = some (.ext (.landing kind w)) := at_
    rcases exec_land (runtime := runtime) (code := code) (kind := kind) (w := w) s rfl with h | ⟨s1, h, hc, hs⟩
    · rcases resume_row at' st with r | r <;> rw [h] at r <;> cases r
    · rcases resume_row at' st with r | r
      · rw [h] at r
        cases r
        exact ⟨hs, .inr ⟨hc, w, at'⟩⟩
      · rw [h] at r
        cases r
  · have at' : (code.blocks s.currentModule)[s.frame.point.pc]? = some row := at_
    obtain ⟨t1, s1, h, hc, hs, hp⟩ := exec_check (runtime := runtime) (code := code) c s
    rcases resume_row at' st with r | r
    · rw [h] at r
      cases r
      refine ⟨hs, .inl ⟨hc, ?_⟩⟩
      rw [hp]
      exact n
    · rw [h] at r
      cases r
  · have at' : (code.blocks s.currentModule)[s.frame.point.pc]? =
        some (.control (.condBr (.constant (.bool true)) e e)) := at_
    rcases exec_jump (runtime := runtime) (code := code) (e := e) s rfl with h | ⟨t1, s1, h, hc, hs, hp⟩
    · rcases resume_row at' st with r | r <;> rw [h] at r <;> cases r
    · rcases resume_row at' st with r | r
      · rw [h] at r
        cases r
        refine ⟨hs, .inl ⟨hc, ?_⟩⟩
        rw [hp, hk]
        exact .near n
      · rw [h] at r
        cases r

/-- **`CaughtPos` over a step that is no landing's and gains no exception.** -/
theorem CaughtPos.next {runtime : Runtime World} {code : Program} {s s' : State World} {tr : Trace}
    (h : CaughtPos code s) (gain : ∀ x, s'.frame.caught = some x → s.frame.caught = some x)
    (st : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s') : CaughtPos code s' := by
  intro a e he
  rcases (LandPos.next (h a e (gain _ he)) st).2 with ⟨-, lp⟩ | ⟨hn, -⟩
  · exact lp
  · rw [hn] at he
    cases he

/-- **A frame at a row that is neither a check, a landing nor an unconditional edge holds nothing.** -/
theorem CaughtPos.none_at_row {code : Program} {s : State World} {row : Block} (h : CaughtPos code s)
    (at_ : (code.blocks s.currentModule)[s.frame.point.pc]? = some row) (nc : ¬ IsCheck row)
    (nl : ∀ k w, row ≠ .ext (.landing k w))
    (nj : ∀ e : Edge, row ≠ .control (.condBr (.constant (.bool true)) e e)) : s.frame.caught = none := by
  cases e : s.frame.caught with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨a, x⟩ := x
    have at' : (code.blocks s.frame.point.modAtom)[s.frame.point.pc]? = some row := at_
    rcases Before.or (h a x e) with ⟨w, r⟩ | ⟨r1, r, c, -⟩ | ⟨e1, r, -, -⟩ <;> rw [at'] at r <;> cases r
    · exact nl _ _ rfl
    · exact nc c
    · exact nj _ rfl

/-- **A frame that suspends itself, or returns, holds nothing**: a step at a landing point keeps the callers. -/
theorem CaughtPos.none_of_stack {runtime : Runtime World} {code : Program} {s s' : State World} {tr : Trace}
    (h : CaughtPos code s) (st : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s')
    (hs : s'.stack ≠ s.stack) : s.frame.caught = none := by
  cases e : s.frame.caught with
  | none => rfl
  | some x => exact absurd (LandPos.next (h x.1 x.2 e) st).1 hs

theorem CaughtPos.none_of_push {runtime : Runtime World} {code : Program} {s s' : State World} {tr : Trace}
    {c : Continuation} (h : CaughtPos code s) (st : FullSsa.step runtime code s = .next tr s')
    (hs : s'.stack = c :: s.stack) : s.frame.caught = none :=
  h.none_of_stack (BeamcProofs.Top.resumeStep_next st) (by rw [hs]; exact List.cons_ne_self _ _)

/-- A frame at a point with no landing ahead holds nothing after a step that ends the run or fails too. -/
theorem CaughtPos.none_of_not_next {runtime : Runtime World} {code : Program} {s : State World}
    (h : CaughtPos code s) (safe : FullSsa.step runtime code s ≠ .stuck)
    (st : ∀ tr s', FullSsa.step runtime code s ≠ .next tr s') : s.frame.caught = none := by
  cases e : s.frame.caught with
  | none => rfl
  | some x =>
    exfalso
    rcases Before.or (h x.1 x.2 e) with ⟨w, at_⟩ | ⟨row, at_, c, -⟩ | ⟨e1, at_, -, -⟩
    · have hs := step_at (runtime := runtime) (code := code) (s := s) at_
      rcases exec_land (runtime := runtime) (code := code) (kind := x.1.kind) (w := w) s rfl with h1 | ⟨s1, h1, -⟩
      · exact safe (hs.trans h1)
      · exact st _ _ (hs.trans h1)
    · have hs := step_at (runtime := runtime) (code := code) (s := s) at_
      obtain ⟨t1, s1, h1, -⟩ := exec_check (runtime := runtime) (code := code) c s
      exact st _ _ (hs.trans h1)
    · have hs := step_at (runtime := runtime) (code := code) (s := s) at_
      rcases exec_jump (runtime := runtime) (code := code) (e := e1) s rfl with h1 | ⟨t1, s1, h1, -⟩
      · exact safe (hs.trans h1)
      · exact st _ _ (hs.trans h1)

/-! ## A silent run passes no landing -/

/-- **Only the two landing rows translate to a landing.** -/
theorem instrExt_land {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {i : ssa.SsaInstr}
    {link : Link} {r : Option Edge} {k : HandlerKind} {w : List Nat}
    (run : instrExt names f base entry i link r = some (.ext (.landing k w))) : LandRow i := by
  have low : ∀ {op : ExtPrim} {args : List Operand} {writes : List Nat} {failure : Option Nat},
      lowerPrimitive op args writes failure ≠ .ext (.landing k w) := by
    intro op args writes failure h
    cases lowerPrimitive_ext h
  have prm : ∀ {op : ExtPrim} {args : List Operand} {writes : List Nat} {raw : Option ssa.BlockId}
      {lowered : Option Nat}, primitiveBlock f base op args writes raw lowered ≠ .ext (.landing k w) := by
    intro op args writes raw lowered h
    unfold primitiveBlock at h
    split at h
    · cases h
    · exact low h
  unfold instrExt at run
  split at run
  · split at run
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
      obtain ⟨b, -, run⟩ := run
      split at run
      · simp at run
      · cases run
    · unfold bifFailure at run
      repeat' split at run
      all_goals simp [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at run
  · split at run
    · exact absurd (Option.some.inj run) prm
    · cases run
      exact (instr_not_ext (by assumption)).elim
    · split at run
      · simp only [Option.bind_eq_bind] at run
        split at run
        · exact ⟨_, _, _, _, rfl, .inl rfl⟩
        · exact ⟨_, _, _, _, rfl, .inr rfl⟩
        all_goals exfalso
        all_goals first
          | (split at run <;> simp at run; done)
          | (obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
             obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
             obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
             exact prm (Option.some.inj run))
          | (obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
             obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
             exact prm (Option.some.inj run))
          | (obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
             simp at run
             done)
          | (simp at run; done)
      · simp at run
      · split at run <;> simp at run
      · simp [Option.bind_eq_some_iff] at run
      · simp [Option.map_eq_some_iff] at run
      · cases run

/-- No terminator translates to a landing. -/
theorem termBlockExt_not_land {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {t : ssa.SsaTerm}
    {link : Link} {pc : Nat} {k : HandlerKind} {w : List Nat} :
    termBlockExt f base entry t link pc ≠ some (.ext (.landing k w)) := by
  intro run
  unfold termBlockExt at run
  split at run
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨_, _, _, _, run⟩ := run
    unfold lowerSelect at run
    repeat' split at run
    all_goals first
      | (cases run; done)
      | (simp at run; done)
  · simp [Option.map_eq_some_iff] at run

/-- The row at a position of a translated block. -/
theorem row_at {names : ExtCtx} {code : Program} {m : Nat} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {b k : Nat} {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} (rows : RowsAt names code m f base entry link b)
    (hb : f.blocks.val[b]? = some blk) (hk : blk.instrs.val[k]? = some ins) :
    ∃ row r, (code.blocks m)[blockPc f base b + k]? = some row ∧ instrExt names f base entry ins link r = some row := by
  obtain ⟨blk', rs, hb', low, at_⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨row, h1, h2⟩ := (blockExt_rows low).2.1 k ins hk
  exact ⟨row, _, at_ k row h1, h2⟩

/-- The row at the end of a translated block. -/
theorem term_at {names : ExtCtx} {code : Program} {m : Nat} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {b : Nat} {blk : ssa.SsaBlock} (rows : RowsAt names code m f base entry link b)
    (hb : f.blocks.val[b]? = some blk) :
    ∃ row pc, (code.blocks m)[blockPc f base b + blk.instrs.val.length]? = some row ∧
      termBlockExt f base entry blk.term link pc = some row := by
  obtain ⟨blk', rs, hb', low, at_⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨len, -, back⟩ := blockExt_rows low
  have lt : blk.instrs.val.length < rs.length := by omega
  have h1 : rs[blk.instrs.val.length]? = some rs[blk.instrs.val.length] := List.getElem?_eq_getElem lt
  rcases back _ _ h1 with ⟨i, hi, -⟩ | ⟨-, h2⟩
  · have := (List.getElem?_eq_some_iff.mp hi).1
    omega
  · exact ⟨_, _, at_ _ _ h1, h2⟩

/-- **A quiet state is at no landing.** -/
theorem quiet_no_land {names : ExtCtx} {code : Program} {m : Nat} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link}
    (rows : ∀ b, b < f.blocks.val.length → RowsAt names code m f base entry link b) {s : State World}
    (q : Quiet f base m s) (k : HandlerKind) (w : List Nat) :
    (code.blocks s.currentModule)[s.frame.point.pc]? ≠ some (.ext (.landing k w)) := by
  intro at_
  obtain ⟨hm, b, blk, hb, q⟩ := q
  have R := rows b (List.getElem?_eq_some_iff.mp hb).1
  rw [hm] at at_
  rcases q with ⟨j, ins, hj, hpc, -, nl⟩ | ⟨hpc, -⟩ <;> rw [hpc] at at_
  · obtain ⟨row, r, h1, h2⟩ := row_at R hb hj
    rw [h1] at at_
    cases at_
    exact nl (instrExt_land h2)
  · obtain ⟨row, pc, h1, h2⟩ := term_at R hb
    rw [h1] at at_
    cases at_
    exact termBlockExt_not_land h2

/-- **What a run that passes no landing does to a held exception**: nothing, and the landing is still ahead. -/
theorem via_some {Q : State World → Prop} {runtime : Runtime World} {code : Program} {s s' : State World} {tr : Trace}
    (nl : ∀ s, Q s → ∀ k w, (code.blocks s.currentModule)[s.frame.point.pc]? ≠ some (.ext (.landing k w)))
    (run : ResVia Q runtime code s tr s') {h : Handler} {e : Exception} (hc : s.frame.caught = some (h, e))
    (lp : LandPos code h.kind s.frame.point) :
    s'.frame.caught = some (h, e) ∧ LandPos code h.kind s'.frame.point := by
  induction run with
  | refl s => exact ⟨hc, lp⟩
  | step q st _ ih =>
    rcases (LandPos.next lp st).2 with ⟨h1, h2⟩ | ⟨-, w, at_⟩
    · exact ih (h1.trans hc) h2
    · exact absurd at_ (nl _ q _ w)

/-- **`CaughtPos` along a run that passes no landing**, which gains no exception (`ProcKeep.caught`). -/
theorem CaughtPos.run {Q : State World → Prop} {runtime : Runtime World} {code : Program} {s s' : State World}
    {tr : Trace} (nl : ∀ s, Q s → ∀ k w, (code.blocks s.currentModule)[s.frame.point.pc]? ≠ some (.ext (.landing k w)))
    (h : CaughtPos code s) (run : ResVia Q runtime code s tr s') (pk : ProcKeep s s') : CaughtPos code s' :=
  fun a e he => (via_some nl run (pk.caught _ he) (h a e (pk.caught _ he))).2

/-- **`CaughtPos` along a silent run.** -/
theorem CaughtPos.quiet {names : ExtCtx} {runtime : Runtime World} {code : Program} {m : Nat} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Link}
    (rows : ∀ b, b < f.blocks.val.length → RowsAt names code m f base entry link b) {s s' : State World} {tr : Trace}
    (h : CaughtPos code s) (run : ResVia (Quiet f base m) runtime code s tr s') (pk : ProcKeep s s') :
    CaughtPos code s' :=
  h.run (fun _ q => quiet_no_land rows q) run pk

/-! ## The block of a handler -/

/-- What a block starts with: its runtime checks, then the head of `afterReductionHeader`. -/
theorem header (l : List ssa.SsaInstr) :
    ∃ n, n ≤ l.length ∧ (∀ j i, j < n → l[j]? = some i → isRuntimeCheck i = true) ∧
      afterReductionHeader l = l.drop n := by
  unfold afterReductionHeader
  induction l with
  | nil => exact ⟨0, Nat.le_refl _, fun j _ h => absurd h (Nat.not_lt_zero j), rfl⟩
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    split
    · rename_i hx
      obtain ⟨n, hn, h1, h2⟩ := ih
      refine ⟨n + 1, Nat.succ_le_succ hn, fun j i hj hi => ?_, h2⟩
      cases j with
      | zero => cases hi; exact hx
      | succ j => exact h1 j i (Nat.lt_of_succ_lt_succ hj) hi
    · exact ⟨0, Nat.zero_le _, fun j _ h => absurd h (Nat.not_lt_zero j), rfl⟩

section Rows
variable {names : ExtCtx} {code : Program} {m : Nat} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
  {link : Link} {b : Nat} {blk : ssa.SsaBlock}

/-- A runtime check's row. -/
theorem check_at (rows : RowsAt names code m f base entry link b) (hb : f.blocks.val[b]? = some blk) {j : Nat}
    {i : ssa.SsaInstr} (hj : blk.instrs.val[j]? = some i) (c : isRuntimeCheck i = true) :
    ∃ row, (code.blocks m)[blockPc f base b + j]? = some row ∧ IsCheck row := by
  obtain ⟨row, r, h1, h2⟩ := row_at rows hb hj
  refine ⟨row, h1, ?_⟩
  rcases instrExt_check_row c h2 with ⟨c, rfl⟩ | ⟨w, rfl⟩
  · exact .reds c
  · exact .heap w

/-- A property that a check carries back holds at the block's start if it holds after its checks. -/
theorem back_checks (rows : RowsAt names code m f base entry link b) (hb : f.blocks.val[b]? = some blk)
    {P : Nat → Prop} (back : ∀ pc row, (code.blocks m)[pc]? = some row → IsCheck row → P (pc + 1) → P pc) :
    ∀ n, n ≤ blk.instrs.val.length →
      (∀ j i, j < n → blk.instrs.val[j]? = some i → isRuntimeCheck i = true) → P (blockPc f base b + n) →
      P (blockPc f base b)
  | 0, _, _, h => h
  | n + 1, hn, hc, h => by
    refine back_checks rows hb back n (by omega) (fun j i hj => hc j i (by omega)) ?_
    have hi : blk.instrs.val[n]? = some blk.instrs.val[n] := List.getElem?_eq_getElem (by omega)
    obtain ⟨row, h1, h2⟩ := check_at rows hb hi (hc n _ (by omega) hi)
    exact back _ row h1 h2 h

/-- A landing row's translation. -/
theorem land_at (rows : RowsAt names code m f base entry link b) (hb : f.blocks.val[b]? = some blk) {j : Nat}
    {d a : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {kind : HandlerKind}
    (hop : op = .GetException ∧ kind = .tryHandler ∨ op = .CatchValue ∧ kind = .catchHandler)
    (hj : blk.instrs.val[j]? = some (.Prim d op a none)) :
    ∃ w, (code.blocks m)[blockPc f base b + j]? = some (.ext (.landing kind w)) := by
  obtain ⟨row, r, h1, h2⟩ := row_at rows hb hj
  cases ha : a.val with
  | nil =>
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [instrExt_landing .tryHandler d a ha] at h2
      cases h2
      exact ⟨_, h1⟩
    · rw [instrExt_landing .catchHandler d a ha] at h2
      cases h2
      exact ⟨_, h1⟩
  | cons x xs =>
    exfalso
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [instrExt, callEdge, instr, prim, ha, primitiveWithOperands, primExt] at h2

/-- The head of what follows the checks, at its index. -/
theorem head_at {l : List ssa.SsaInstr} {n : Nat} {x : ssa.SsaInstr} {rest : List ssa.SsaInstr}
    (e : afterReductionHeader l = l.drop n) (h : afterReductionHeader l = x :: rest) : l[n]? = some x := by
  rw [e] at h
  have := congrArg (fun l => l[0]?) h
  simpa [List.getElem?_drop] using this

/-- A block whose header leads to a landing is ahead of it. -/
theorem near_block (rows : RowsAt names code m f base entry link b) (hb : f.blocks.val[b]? = some blk)
    {d a : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {kind : HandlerKind} {rest : List ssa.SsaInstr}
    (hop : op = .GetException ∧ kind = .tryHandler ∨ op = .CatchValue ∧ kind = .catchHandler)
    (h : afterReductionHeader blk.instrs.val = .Prim d op a none :: rest) :
    Near code m kind (blockPc f base b) := by
  obtain ⟨n, hn, hc, e⟩ := header blk.instrs.val
  obtain ⟨w, at_⟩ := land_at rows hb hop (head_at e h)
  exact back_checks rows hb (P := Near code m kind) (fun _ _ => .check) n hn hc (.land at_)

end Rows

/-- **A handler's block starts at a landing point of the handler's kind.** -/
theorem landPos_of_handler {names : ExtCtx} {code : Program} {m : Nat} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link}
    (rows : ∀ b, b < f.blocks.val.length → RowsAt names code m f base entry link b) {t : ssa.BlockId}
    {kind : HandlerKind} (h : handlerAt f t = some kind) : LandPos code kind ⟨m, blockPc f base t.val⟩ := by
  show Before code m kind (blockPc f base t.val)
  unfold handlerAt at h
  cases hb : f.blocks.val[t.val]? with
  | none => simp [hb] at h
  | some blk =>
    have R := rows _ (List.getElem?_eq_some_iff.mp hb).1
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i d a rest hd
      cases h
      exact .near (near_block R hb (.inr ⟨rfl, rfl⟩) hd)
    · rename_i d a rest hd
      cases h
      exact .near (near_block R hb (.inl ⟨rfl, rfl⟩) hd)
    · rename_i hd
      split at h
      · rename_i dst args ht
        cases hp : f.blocks.val[dst.val]? with
        | none => simp [hp] at h
        | some pad =>
          have Rp := rows _ (List.getElem?_eq_some_iff.mp hp).1
          simp only [hp, Option.bind_some] at h
          split at h
          · rename_i d a rest hd'
            cases h
            obtain ⟨n, hn, hc, e⟩ := header blk.instrs.val
            have hlen : n = blk.instrs.val.length := by
              have h0 : (blk.instrs.val.drop n).length = 0 := by rw [← e, hd]; rfl
              rw [List.length_drop] at h0
              omega
            subst hlen
            obtain ⟨row, pc, h1, h2⟩ := term_at R hb
            rw [ht] at h2
            simp only [termBlockExt, termExt, term, Option.bind_eq_bind, Option.map_eq_some_iff,
              Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
            obtain ⟨tm, ⟨e1, he, rfl⟩, rfl⟩ := h2
            obtain ⟨-, -, htgt⟩ := edge_in_func he
            refine back_checks R hb (P := Before code m .tryHandler) (fun _ _ => .check) _ hn hc (.jump h1 ?_)
            rw [htgt]
            exact near_block Rp hp (.inl ⟨rfl, rfl⟩) hd'
          · cases h
      · cases h
    · cases h

/-- The target of an exception edge is a landing point of the handler it records. -/
theorem landPos_of_target {names : ExtCtx} {code : Program} {m : Nat} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link}
    (rows : ∀ b, b < f.blocks.val.length → RowsAt names code m f base entry link b) {t : ssa.BlockId}
    {x : ExceptionTarget} (h : exceptionTarget f base t = some x) : LandPos code x.handler.kind ⟨m, x.pc⟩ := by
  unfold exceptionTarget at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨kind, hk, rfl⟩ := h
  exact landPos_of_handler rows hk

/-! ## Both facts -/

/-- **What the frames hold**: what the current one holds is what the machine has pending, and it is ahead of its landing;
no suspended frame holds anything. -/
structure Held (arch : MachEv.Arch) (mabi : MachEv.Abi) (prog : MachEv.Prog) (code : Program) (σs : State World)
    (σt : MachEv.State World) : Prop where
  link : CaughtLink arch mabi prog σs σt
  pos : CaughtPos code σs

section Held
variable {arch : MachEv.Arch} {mabi : MachEv.Abi} {prog : MachEv.Prog} {code : Program} {σs σs' : State World}
  {σt σt' : MachEv.State World}

theorem Held.of_none (h : σs.frame.caught = none) (hs : StackClear σs) : Held arch mabi prog code σs σt :=
  ⟨.of_none h hs, .of_none h⟩

theorem Held.clear (h : Held arch mabi prog code σs σt) : StackClear σs := h.link.2

/-- The source moves over silent rows, the machine keeps its pending exception. -/
theorem Held.keep (h : Held arch mabi prog code σs σt) (pk : ProcKeep σs σs') (pos : CaughtPos code σs')
    (hx : ∀ e, MachEv.ExcOf arch mabi prog σt e → MachEv.ExcOf arch mabi prog σt' e) :
    Held arch mabi prog code σs' σt' :=
  ⟨h.link.keep pk.caught pk.stack hx, pos⟩

/-- The machine alone moves. -/
theorem Held.mach (h : Held arch mabi prog code σs σt)
    (hx : ∀ e, MachEv.ExcOf arch mabi prog σt e → MachEv.ExcOf arch mabi prog σt' e) :
    Held arch mabi prog code σs σt' :=
  h.keep (.refl _) h.pos hx

end Held

/-! ## A builtin's call -/

/-- **What a call's step adds to the frame**: nothing, or the exception `o` the call ended with, at a landing's point. -/
def Gains (code : Program) (o : Option Exception) (σ σ' : State World) : Prop :=
  ∀ h e, σ'.frame.caught = some (h, e) →
    σ.frame.caught = some (h, e) ∨ (o = some e ∧ LandPos code h.kind σ'.frame.point)

theorem Gains.of_eq {code : Program} {o : Option Exception} {σ σ' : State World}
    (h : σ'.frame.caught = σ.frame.caught) : Gains code o σ σ' :=
  fun _ _ e => .inl (h.symm.trans e)

/-- **`Held` after a builtin's call** from a frame that held nothing. -/
theorem Held.gains {arch : MachEv.Arch} {mabi : MachEv.Abi} {prog : MachEv.Prog} {code : Program} {σ σ' : State World}
    {σt : MachEv.State World} {o : Option Exception} (none : σ.frame.caught = none) (hs : StackClear σ')
    (g : Gains code o σ σ') (hx : ∀ e, o = some e → MachEv.ExcOf arch mabi prog σt e ∧ e.stacktrace = .nil) :
    Held arch mabi prog code σ' σt := by
  have key : ∀ h e, σ'.frame.caught = some (h, e) → o = some e ∧ LandPos code h.kind σ'.frame.point := by
    intro h e he
    rcases g h e he with h1 | h1
    · rw [none] at h1
      cases h1
    · exact h1
  exact ⟨⟨fun h e he => hx e (key h e he).1, hs⟩, fun h e he => (key h e he).2⟩

end BeamcProofs.CertCheck.CaughtPos
