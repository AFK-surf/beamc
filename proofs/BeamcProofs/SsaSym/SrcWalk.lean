import BeamcProofs.SsaSym.Extracted
import BeamcProofs.Refine.Resumable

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

/-- **`EnvDenote`**: every value the walk has bound (`P.env[v] ≠ NONE`) denotes its register. -/
def EnvDenote (ar : Arena) (E : Env) (entry : List ssa.ValId) (env : List Nat) (regs : RegFile) :
    Prop :=
  ∀ (v : ssa.ValId) (i : Nat), env[v.val]? = some i → i ≠ NONE → denote ar E i = regs (slot entry v)

/-- The walk environment of `ps`, as numbers. -/
def envOf (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) : List Nat := ps.env.val.map (·.val)

/-- Block `b` of `f` is lowered (`blockExt`) at `blockPc f base b` in module `m` of `code`. -/
def RowsAt (names : ExtCtx) (code : Program) (m : Nat) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : Link) (b : Nat) : Prop :=
  ∃ blk rows, f.blocks.val[b]? = some blk ∧ blockExt names f base entry link blk b = some rows ∧
    ∀ j row, rows[j]? = some row → (code.blocks m)[blockPc f base b + j]? = some row

/-- Rows `k … m-1` of block `b` each give `RowOut.Next` (not taken) from the extracted `src_row`;
between rows the walk only advances its step counter (the environment is kept). -/
inductive RowsNext (f : ssa.SsaFunction) (px : BeamcCore.CertCheck.certfmt.PathExt) (b : Usize) :
    Nat → ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 → Nat →
      ssa_sym.sym.Arena × BeamcCore.CertCheck.certcheck_mach.path_check.P × U64 → Prop
  | refl (k : Nat) (st) : RowsNext f px b k st k st
  | step {k m : Nat} {ar ar' : ssa_sym.sym.Arena} {ps ps' ps'' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
      {w w' : U64} {st} (kk : Usize) (hk : kk.val = k)
      (row : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b kk false w =
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar', ps', w'))
      (keep : ps''.env = ps'.env)
      (rest : RowsNext f px b (k + 1) (ar', ps'', w') m st) :
      RowsNext f px b k (ar, ps, w) m st

/-- **The decision rule's conclusion** (`justifies`, not rule 8): an accepted decision on a
`Fails` node says whether it holds. Named here; the decision rule supplies it. -/
def JustifiesFails (E : Env) : Prop :=
  ∀ (ar : ssa_sym.sym.Arena) ps px d (node : U32) (holds : Bool) w ar' w',
    BeamcCore.CertCheck.certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
    denoteFails (absArena ar') E node.val = some holds

/-- **Rule 8, pure segments.** -/
theorem src_rows_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Usize} {k k' : Nat}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (run : RowsNext f px b k (ar, ps, w) k' (ar', ps', w'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k)
    (env : EnvDenote (absArena ar) E entry (envOf ps) s.frame.regs)
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (just : JustifiesFails E) :
    ∃ s' tr, ResSteps runtime code s tr s' ∧ eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base b.val + k' ∧
      EnvDenote (absArena ar') E entry (envOf ps') s'.frame.regs := by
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
    (env : EnvDenote (absArena ar) E entry (envOf ps) s.frame.regs)
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (just : JustifiesFails E) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E entry (envOf ps'') s'.frame.regs := by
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
    (env : EnvDenote (absArena ar) E entry (envOf ps) s.frame.regs)
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal)
    (noCaught : ∀ blk ins, f.blocks.val[b.val]? = some blk → ins ∈ blk.instrs.val →
      NoCaughtEdge f base ins)
    (just : JustifiesFails E) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseRuntimeEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E entry (envOf ps') s'.frame.regs := by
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
    (env : EnvDenote (absArena ar) E entry (envOf ps) s.frame.regs) :
    TermSound runtime code s f base entry (absArena ar') E (absTermSym ts) t := by
  sorry

end BeamcProofs.SsaSym.Ext
