import BeamcProofs.SsaSym.Extracted
import BeamcProofs.Refine.Resumable
import BeamcProofs.Opt.Extracted.SroaPosScope

/-!
# CUT-SWITCH rule 8: the src walk (`path_check::src_block` / `src_row` / `src_term`)

Interface agreed with LV (12-14 21:07, consumed by `RouteB/Checker/CutWalk.lean` for
`Obligations.step`, `Sim.lean:96-104`). The src state is the resumed `FullSsa` state; a sync point
is a row `k` of a walked block `b` at program point `blockPc f base b + k`.

* `EnvDenote`: the walk's value environment (`P.env`) denotes the registers. LV's `Inv` carries it
  (and `EnvTyped`) from segment to segment.
* `src_rows_sound`: the rows from a sync point up to (not including) the next barrier / terminator
  / taken failure row (`RowOut.Next` each) are `ResSteps` whose trace erases to `[]` (markers emit
  only `evYield` / `evGcSafepoint`).
* `src_edge_sound`: the terminator's edge (`src_term = Edge t a`, `bind_params`): one step, erased
  trace `[]`, to row 0 of block `t` with the parameters bound.
* `src_exit_rows`: the terminator row of an `Exit` / `Raise` is `TermSound` (rule 10 finishes).

Statements first (12-15 02:00); proofs with the Draft (12-16 18:00).
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

variable {World : Type}

/-- Zero or more resumed `FullSsa` steps (`Sem.SrcSteps` of `machSem`, events concatenated). -/
inductive ResSteps (runtime : Runtime World) (code : Program) :
    State World → Trace → State World → Prop
  | refl (s : State World) : ResSteps runtime code s [] s
  | step {s s' s'' : State World} {e es : Trace} :
      BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next e s' →
      ResSteps runtime code s' es s'' → ResSteps runtime code s (e ++ es) s''

/-- The walk environment of `ps`, as numbers. -/
def envOf (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) : List Nat := ps.env.val.map (·.val)

/-- **`DefDominates`**: a definition of `v` dominates position `pos` (row, index; the row length
is its terminator), Sroa's `PDefBefore` (`SroaPosScope.lean`). A verified function reads only such
values (`Sroa.verified_pos_scoped`: `PScoped`). -/
abbrev DefDominates (f : ssa.SsaFunction) (v : ssa.ValId) (pos : Nat × Nat) : Prop :=
  BeamcProofs.Opt.Extracted.Sroa.PDefBefore f v pos

/-- **`ConstRegs`** at position `pos`: a value defined by a constant row (`const_node`'s rows: the
recipe is a leaf) whose definition dominates `pos` holds that constant in its register (LV, 12-14
21:13: relative to the position; SSA writes each slot once). -/
def ConstRegs (f : ssa.SsaFunction) (E : Env) (entry : List ssa.ValId) (regs : RegFile)
    (pos : Nat × Nat) : Prop :=
  ∀ blk ins (v : ssa.ValId) (n : Node), blk ∈ f.blocks.val → ins ∈ blk.instrs.val →
    baseRecipe f ins [] = .pure v (.leaf n) → DefDominates f v pos →
    regs (slot entry v) = denote [n] E 0

/-- **`EnvDenote`**: `src_val`'s three sources denote the registers: a value the walk has bound
(`P.env[v] ≠ NONE`) by its symbol, a value readable from the start contract by `Val(v)`, any
other value by its constant row (`ConstRegs`). -/
def EnvDenote (ar : Arena) (E : Env) (f : ssa.SsaFunction) (entry : List ssa.ValId)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (regs : RegFile) (pos : Nat × Nat) :
    Prop :=
  (∀ (v : ssa.ValId) (i : Nat), (envOf ps)[v.val]? = some i → i ≠ NONE →
    i < ar.length ∧ denote ar E i = regs (slot entry v)) ∧
  (∀ (v : ssa.ValId), (envOf ps)[v.val]? = some NONE → ps.readable.val[v.val]? = some true →
    E.val v.val = regs (slot entry v)) ∧
  ConstRegs f E entry regs pos

/-- Block `b` of `f` is lowered (`blockExt`) at `blockPc f base b` in module `m` of `code`. -/
def RowsAt (names : ExtCtx) (code : Program) (m : Nat) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : Link) (b : Nat) : Prop :=
  ∃ blk rows, f.blocks.val[b]? = some blk ∧ blockExt names f base entry link blk b = some rows ∧
    ∀ j row, rows[j]? = some row → (code.blocks m)[blockPc f base b + j]? = some row

/-- Rows `k … m-1` of block `b` each give `RowOut.Next` (not taken) from the extracted `src_row`
without consuming a barrier pair (no barrier row: those are rule 6's step); between rows the walk
only advances its step counter (the environment is kept). -/
inductive RowsNext (f : ssa.SsaFunction) (px : BeamcCore.CertCheck.certfmt.PathExt) (b : Usize) :
    Nat → ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 → Nat →
      ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 → Prop
  | refl (k : Nat) (st) : RowsNext f px b k st k st
  | step {k m : Nat} {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
      {w w' : U64} {st} (kk : Usize) (hk : kk.val = k)
      (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b kk false w =
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
      (keep : ps''.env = ps'.env ∧ ps''.readable = ps'.readable)
      (noPair : ps'.next_pair = ps.next_pair)
      (rest : RowsNext f px b (k + 1) (ar', ps'', w') m st) :
      RowsNext f px b k (ar, ps, w) m st

/-- **The decision rule's conclusion** (`justifies`, not rule 8): an accepted decision on a
`Fails` node says whether it holds. Named here; the decision rule supplies it. -/
def JustifiesFails (E : Env) : Prop :=
  ∀ (ar : ssa_sym.sym.Arena) ps px d (node : U32) (holds : Bool) w ar' w',
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
    absArena ar <+: absArena ar' ∧ denoteFails (absArena ar') E node.val = some holds


/-! ## `src_val` / `syms` -/

local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

theorem cast_usize_val {u : U32} {i : Usize} (h : lift (UScalar.cast .Usize u) = ok i) :
    i.val = u.val := by
  have e := Result.ok_injective h
  rw [← e, UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := u.hBounds; scalar_tac)

/-- `const_node`: the constant row defining `u`, interned. -/
theorem const_node_sound {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {u i : U32} {E : Env}
    {entry : List ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.const_node ar f u = ok (i, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (consts : ConstRegs f E entry regs pos) (dom : DefDominates f u pos) (ne : i.val ≠ NONE) :
    absArena ar <+: absArena ar' ∧ i.val < (absArena ar').length ∧
      denote (absArena ar') E i.val = regs (slot entry u) := by
  sorry

/-- `src_val`: a non-`NONE` result denotes the value's register. -/
theorem src_val_sound {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {ps : BeamcCore.CertCheck.certcheck_mach.path_check.P} {u i : U32} {E : Env}
    {entry : List ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar f ps u = ok (i, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (env : EnvDenote (absArena ar) E f entry ps regs pos) (dom : DefDominates f u pos)
    (ne : i.val ≠ NONE) :
    absArena ar <+: absArena ar' ∧ i.val < (absArena ar').length ∧
      denote (absArena ar') E i.val = regs (slot entry u) := by
  obtain ⟨hbound, hread, consts⟩ := env
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_val at h
  bindv h as iu with hiu
  have iuv := cast_usize_val hiu
  dsimp only at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).1
    exact absurd none_val ne
  · rename_i inside
    bindv h as i2 with hi2
    have i2v := cast_usize_val hi2
    bindv h as i3 with hi3
    obtain ⟨lt3, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
    have get : (envOf ps)[u.val]? = some (ps.env.val[i2.val]'lt3).val := by
      simp [envOf, ← i2v, List.getElem?_eq_getElem lt3]
    split at h
    · rename_i hne
      bindv h as i4 with hi4
      bindv h as i5 with hi5
      obtain ⟨lt5, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi5
      have i4v := cast_usize_val hi4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have same : (ps.env.val[i4.val]'lt5) = (ps.env.val[i2.val]'lt3) := by
        simp only [i4v, i2v]
      rw [same] at ne ⊢
      obtain ⟨lt, d⟩ := hbound u _ get ne
      exact ⟨List.prefix_refl _, lt, d⟩
    · rename_i heq
      have isNone : (ps.env.val[i2.val]'lt3).val = NONE := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
        rw [heq]; exact none_val
      bindv h as i4 with hi4
      have i4v := cast_usize_val hi4
      bindv h as rb with hrb
      obtain ⟨ltb, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrb
      split at h
      · rename_i readable
        have r := intern_spec (show BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar
          (BeamcCore.Opt.ssa_sym.sym.Node.Val u) = ok (i, ar') from h) nov bound
        refine ⟨r.pre, ?_, ?_⟩
        · exact (List.getElem?_eq_some_iff.mp r.get).1
        · rw [denote.eq_def, r.get]
          simp only [absNode]
          apply hread u (by rw [get, isNone]) 
          rw [← i4v] at *
          simp [List.getElem?_eq_getElem ltb, readable]
      · exact const_node_sound h nov bound consts dom ne

/-- **Rule 8, pure segments.** -/
theorem src_rows_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {k k' : Nat}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (run : RowsNext f px b k (ar, ps, w) k' (ar', ps', w'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (just : JustifiesFails E) :
    ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base b.val + k' ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (b.val, k') := by
  sorry

/-- **Rule 8, the edge out of a block** (`src_term = Edge t a`, then `bind_params`): one step to
row 0 of block `t`, the parameters bound to the edge's argument symbols. -/
theorem src_edge_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w'))
    (bind : BeamcCore.CertCheck.certcheck_mach.path_check.bind_params f ps' t a.deref = ok (true, ps''))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (just : JustifiesFails E) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) := by
  sorry

/-- **Rule 8, a taken failure row** (`src_row … takes = Left t []`): one step to row 0 of the
parameterless failure block `t`. -/
theorem src_taken_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b k : Usize}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k true w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Left t a, ar', ps', w'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k.val)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k.val))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (just : JustifiesFails E) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps' s'.frame.regs (t.val, 0) := by
  sorry

/-- **Rule 8, the exit row**: an `Exit` / `Raise` terminator (`src_term`) is `TermSound` against
its lowered row; rule 10 (`ends`) turns it into the final step. -/
theorem src_exit_rows (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {E : Env} {s : State World} {blk : ssa.SsaBlock} {t : Term}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk)
    (lowered : termExt f base entry blk.term link = some t)
    (term : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w =
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Exit ts, ar', ps', w'))
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length)) :
    TermSound runtime code s f base entry (absArena ar') E (absTermSym ts) t := by
  sorry

end BeamcProofs.SsaSym.Ext
