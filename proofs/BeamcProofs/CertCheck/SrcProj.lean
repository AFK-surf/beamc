import BeamcProofs.CertCheck.BranchFactsOf

/-!
# Source-side projection facts (B1)

If the source is safe (`Top.SafeFrom`) and a quiet straight-line `RowsNext` segment reaches a
`TupleGet dst tuple idx`, `ConsHead dst list`, or `ConsTail dst list`, the operand is already a
tuple of length `> idx` (with `ptag = 2` and `idx + 2 ≤ es.length + 1`) or a cons cell (`ptag = 1`)
at the start boundary of the segment, with zero new trusted premises.
-/

namespace BeamcProofs.CertCheck.SrcProj

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.SsaSym.Ext
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.CertCheck.HeapZoneOf (ptag)
open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs)

/-- Unfold a private definition of `Opt/Extracted/CoreToFullSsa.lean` in a hypothesis. -/
local elab "unfold_c2f " helper:ident " at " h:ident : tactic => do
  let declaration := Lean.mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (Lean.Name.append `BeamcProofs.Opt.Extracted.CoreToFullSsa helper.getId.eraseMacroScopes)
  Lean.Elab.Tactic.unfoldLocalDecl declaration (← Lean.Elab.Tactic.getFVarId h)

variable {World : Type}

private theorem safeFrom_resVia {runtime : Runtime World} {code : Program}
    {P : State World → Prop} {a c : State World} {t : Trace}
    (h : ResVia P runtime code a t c)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) a) :
    BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) c := by
  induction h with
  | refl _ => exact safe
  | step _ h1 _ ih => exact ih (safeFrom_next safe h1)

theorem tupleGet_safe_of_row (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {b k : Nat} {blk : ssa.SsaBlock} {dst tuple : ssa.ValId} {idx : U32}
    {s : State World}
    (rows : RowsAt names code m f base entry link b)
    (hb : f.blocks.val[b]? = some blk)
    (hk : blk.instrs.val[k]? = some (.TupleGet dst tuple idx))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) :
    ∃ es, s.frame.regs (slot entry tuple) = some (.tuple es) ∧ idx.val < es.length ∧
      ptag (.tuple es) = 2 ∧ idx.val + 2 ≤ es.length + 1 := by
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'; cases hb'
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k (.TupleGet dst tuple idx) hk
  have hat := hcode k rw' hrw
  have hstep : FullSsa.step runtime code s = exec runtime code s rw' :=
    step_at (by rw [at_.1, at_.2]; exact hat)
  have nostuck := safeFrom_now safe
  rw [hstep] at nostuck
  simp [instrExt, callEdge, instr, rawFailure, primitiveBlock, lowerPrimitive] at lowered
  unfold_c2f operation at lowered
  dsimp only at lowered
  cases lowered
  simp only [exec, execPrim, operand, List.mapM_cons, List.mapM_nil, Operand.read] at nostuck
  cases hr : s.frame.regs (slot entry tuple) with
  | none => simp [hr] at nostuck
  | some v =>
    cases v with
    | tuple es =>
      cases hget : es[idx.val]? with
      | none => simp [hr, Prim.eval, hget] at nostuck
      | some _ =>
        have hlt : idx.val < es.length := (List.getElem?_eq_some_iff.mp hget).1
        exact ⟨es, rfl, hlt, by simp [ptag], by omega⟩
    | _ => simp [hr, Prim.eval] at nostuck

theorem consHead_safe_of_row (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {b k : Nat} {blk : ssa.SsaBlock} {dst list : ssa.ValId}
    {s : State World}
    (rows : RowsAt names code m f base entry link b)
    (hb : f.blocks.val[b]? = some blk)
    (hk : blk.instrs.val[k]? = some (.ConsHead dst list))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) :
    ∃ hd tl, s.frame.regs (slot entry list) = some (.cons hd tl) ∧ ptag (.cons hd tl) = 1 := by
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'; cases hb'
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k (.ConsHead dst list) hk
  have hat := hcode k rw' hrw
  have hstep : FullSsa.step runtime code s = exec runtime code s rw' :=
    step_at (by rw [at_.1, at_.2]; exact hat)
  have nostuck := safeFrom_now safe
  rw [hstep] at nostuck
  simp [instrExt, callEdge, instr, rawFailure, primitiveBlock, lowerPrimitive] at lowered
  unfold_c2f operation at lowered
  dsimp only at lowered
  cases lowered
  simp only [exec, execPrim, operand, List.mapM_cons, List.mapM_nil, Operand.read] at nostuck
  cases hr : s.frame.regs (slot entry list) with
  | none => simp [hr] at nostuck
  | some v =>
    cases v with
    | cons hd tl => exact ⟨hd, tl, rfl, by simp [ptag]⟩
    | _ => simp [hr, Prim.eval] at nostuck

theorem consTail_safe_of_row (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {b k : Nat} {blk : ssa.SsaBlock} {dst list : ssa.ValId}
    {s : State World}
    (rows : RowsAt names code m f base entry link b)
    (hb : f.blocks.val[b]? = some blk)
    (hk : blk.instrs.val[k]? = some (.ConsTail dst list))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b + k)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) :
    ∃ hd tl, s.frame.regs (slot entry list) = some (.cons hd tl) ∧ ptag (.cons hd tl) = 1 := by
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'; cases hb'
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k (.ConsTail dst list) hk
  have hat := hcode k rw' hrw
  have hstep : FullSsa.step runtime code s = exec runtime code s rw' :=
    step_at (by rw [at_.1, at_.2]; exact hat)
  have nostuck := safeFrom_now safe
  rw [hstep] at nostuck
  simp [instrExt, callEdge, instr, rawFailure, primitiveBlock, lowerPrimitive] at lowered
  unfold_c2f operation at lowered
  dsimp only at lowered
  cases lowered
  simp only [exec, execPrim, operand, List.mapM_cons, List.mapM_nil, Operand.read] at nostuck
  cases hr : s.frame.regs (slot entry list) with
  | none => simp [hr] at nostuck
  | some v =>
    cases v with
    | cons hd tl => exact ⟨hd, tl, rfl, by simp [ptag]⟩
    | _ => simp [hr, Prim.eval] at nostuck

theorem tupleGet_denote_of_rowsNext (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Usize} {k k' : Nat} {blk : ssa.SsaBlock}
    {dst tuple : ssa.ValId} {idx : U32} {i : Nat}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (run : RowsNext f px b k (ar, ps, w) k' (ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk)
    (hk : blk.instrs.val[k']? = some (.TupleGet dst tuple idx))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k))
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (just : JustifiesFails E Ok)
    {Fin : ssa_sym.sym.Arena → Prop} (finPre : ∀ a : ssa_sym.sym.Arena, a.nodes.val <+: ar'.nodes.val → Fin a)
    (okLits : OkLits Ok) (okStep : OkStep E Ok Fin f px b) (ok0 : Ok ar ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f) (rf : RawFlow f)
    (hi : (envOf ps')[tuple.val]? = some i) (hne : i ≠ NONE) (hIn0 : i < (absArena ar).length) :
    ∃ es, denote (absArena ar) E i = some (.tuple es) ∧ idx.val < es.length ∧
      ptag (.tuple es) = 2 ∧ idx.val + 2 ≤ es.length + 1 := by
  obtain ⟨-, s', tr, hsteps, -, md', pc', env', -, -, -⟩ :=
    src_rows_sound runtime code names rows run at_ env wf nov bound literals hnames uniq pscope
      reach just finPre okLits okStep ok0 safe dsafe rf
  obtain ⟨es, hreg, hlt, htag, hsize⟩ :=
    tupleGet_safe_of_row runtime code names rows hb hk ⟨md', pc'⟩ (safeFrom_resVia hsteps safe)
  have hden' : denote (absArena ar') E i = some (.tuple es) := by
    by_cases hraw : RawId f tuple
    · obtain ⟨_, _, _, hb, _⟩ := (env'.1 tuple i hi hne).2.2 hraw
      rw [hreg] at hb; cases hb
    · rw [(env'.1 tuple i hi hne).2.1 hraw, hreg]
  have pre : absArena ar <+: absArena ar' := (rowsNext_prefix just run nov (by dsimp only; omega)).1
  exact ⟨es, by rwa [← denote_prefix E pre i hIn0], hlt, htag, hsize⟩

theorem consHead_denote_of_rowsNext (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Usize} {k k' : Nat} {blk : ssa.SsaBlock}
    {dst list : ssa.ValId} {i : Nat}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (run : RowsNext f px b k (ar, ps, w) k' (ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk)
    (hk : blk.instrs.val[k']? = some (.ConsHead dst list))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k))
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (just : JustifiesFails E Ok)
    {Fin : ssa_sym.sym.Arena → Prop} (finPre : ∀ a : ssa_sym.sym.Arena, a.nodes.val <+: ar'.nodes.val → Fin a)
    (okLits : OkLits Ok) (okStep : OkStep E Ok Fin f px b) (ok0 : Ok ar ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f) (rf : RawFlow f)
    (hi : (envOf ps')[list.val]? = some i) (hne : i ≠ NONE) (hIn0 : i < (absArena ar).length) :
    ∃ hd tl, denote (absArena ar) E i = some (.cons hd tl) ∧ ptag (.cons hd tl) = 1 := by
  obtain ⟨-, s', tr, hsteps, -, md', pc', env', -, -, -⟩ :=
    src_rows_sound runtime code names rows run at_ env wf nov bound literals hnames uniq pscope
      reach just finPre okLits okStep ok0 safe dsafe rf
  obtain ⟨hd, tl, hreg, htag⟩ :=
    consHead_safe_of_row runtime code names rows hb hk ⟨md', pc'⟩ (safeFrom_resVia hsteps safe)
  have hden' : denote (absArena ar') E i = some (.cons hd tl) := by
    by_cases hraw : RawId f list
    · obtain ⟨_, _, _, hb, _⟩ := (env'.1 list i hi hne).2.2 hraw
      rw [hreg] at hb; cases hb
    · rw [(env'.1 list i hi hne).2.1 hraw, hreg]
  have pre : absArena ar <+: absArena ar' := (rowsNext_prefix just run nov (by dsimp only; omega)).1
  exact ⟨hd, tl, by rwa [← denote_prefix E pre i hIn0], htag⟩

theorem consTail_denote_of_rowsNext (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Usize} {k k' : Nat} {blk : ssa.SsaBlock}
    {dst list : ssa.ValId} {i : Nat}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {E : Env} {s : State World}
    (rows : RowsAt names code m f base entry link b.val)
    (run : RowsNext f px b k (ar, ps, w) k' (ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk)
    (hk : blk.instrs.val[k']? = some (.ConsTail dst list))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + k)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, k))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (literals : E.literal = link.literal) (hnames : E.names = names.names)
    (uniq : UniqueDefs f) (pscope : BeamcProofs.Opt.Extracted.Sroa.PScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, k))
    {Ok : ssa_sym.sym.Arena → BeamcCore.CertCheck.certcheck_mach.path_check.P → Prop}
    (just : JustifiesFails E Ok)
    {Fin : ssa_sym.sym.Arena → Prop} (finPre : ∀ a : ssa_sym.sym.Arena, a.nodes.val <+: ar'.nodes.val → Fin a)
    (okLits : OkLits Ok) (okStep : OkStep E Ok Fin f px b) (ok0 : Ok ar ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f) (rf : RawFlow f)
    (hi : (envOf ps')[list.val]? = some i) (hne : i ≠ NONE) (hIn0 : i < (absArena ar).length) :
    ∃ hd tl, denote (absArena ar) E i = some (.cons hd tl) ∧ ptag (.cons hd tl) = 1 := by
  obtain ⟨-, s', tr, hsteps, -, md', pc', env', -, -, -⟩ :=
    src_rows_sound runtime code names rows run at_ env wf nov bound literals hnames uniq pscope
      reach just finPre okLits okStep ok0 safe dsafe rf
  obtain ⟨hd, tl, hreg, htag⟩ :=
    consTail_safe_of_row runtime code names rows hb hk ⟨md', pc'⟩ (safeFrom_resVia hsteps safe)
  have hden' : denote (absArena ar') E i = some (.cons hd tl) := by
    by_cases hraw : RawId f list
    · obtain ⟨_, _, _, hb, _⟩ := (env'.1 list i hi hne).2.2 hraw
      rw [hreg] at hb; cases hb
    · rw [(env'.1 list i hi hne).2.1 hraw, hreg]
  have pre : absArena ar <+: absArena ar' := (rowsNext_prefix just run nov (by dsimp only; omega)).1
  exact ⟨hd, tl, by rwa [← denote_prefix E pre i hIn0], htag⟩

end BeamcProofs.CertCheck.SrcProj
