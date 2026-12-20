import BeamcProofs.CertCheck.CutInv0
import BeamcProofs.CertCheck.PairedVal
import BeamcProofs.CertCheck.ResVal

/-! # `PendFree` at the path start (`pendFree_start`, `inv0`'s `pf0`; LV, PEND-FREE)

At index 0 the walk state is the preamble's `(ar4, st)` and `psT.bar_res` is `paired_results`'
answer. Every paired result is a `Val k` leaf with `k` a value the start contract does not name
(`PairedVal.paired_results_fresh`, from CUT-PAIR-STALE's `start_named` seed). The start state and
literals reach only old nodes whose `Val` leaves are values the start contract names
(`StartReads`, the piece of START-NODES used here). So nothing they reach is a pending result.
When `paired_results` overflowed the arena, `PendFree` holds vacuously (`RL` asks only about
non-overflowed growths). -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.PendFreeStart

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.AddSound (Grows)

variable {World : Type}

/-- Node `i` is an old node of `ar` (below its length) and, as a `Val k` leaf, names a value the
start contract names (`rd[k]`). -/
def StartRead (rd : Slice Bool) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (i : Nat) : Prop :=
  i < ar.nodes.val.length ∧
    ∀ k, ar.nodes.val[i]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k) → rd.val[k.val]? = some true

/-- **START-NODES' read piece** (owner LV, under OPEN `START-NODES`): the preamble's state and
literals reach only old nodes whose `Val` leaves are values the start contract names
(`mark_readable` keeps every value `val_expr` builds on readable; `start_facts` reads them). -/
def StartReads (X : CutCtx World) (c : Nat) : Prop :=
  ∀ ar0 w0 w1 ar3 st env rd lits,
    StartRun X.f X.cert X.abi X.bifs c ar0 w0 w1 ar3 st env rd lits →
    BeamcProofs.CertCheck.LiveWalk.Cov (StartRead (alloc.vec.Vec.deref rd) ar3) ar3 st ∧
      BeamcProofs.CertCheck.LiveWalk.LitsRL (StartRead (alloc.vec.Vec.deref rd) ar3) ar3 lits

/-- An old node a start contract value names is no paired result. -/
theorem startRead_notPend {ar3 ar4 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    {ps : certcheck_mach.path_check.P} (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) :
    ∀ i, StartRead rd ar3 i → ¬ BeamcProofs.CertCheck.PendPin.Pend ps i := by
  obtain ⟨g, fr⟩ := PairedVal.paired_results_fresh hpr
  rintro i ⟨hlt, hrd⟩ ⟨e, he, -, v, hv, rfl⟩
  rw [hbr] at he
  rcases fr e he v hv with ho | ⟨k, hk, hn⟩
  · rw [nov] at ho; cases ho
  · have h3 : ar3.nodes.val[v.val]? = some ar3.nodes.val[v.val] := List.getElem?_eq_getElem hlt
    have h4 := BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 h3
    rw [hk] at h4
    exact hn (hrd k (by rw [h3, ← h4]))

/-- **`ResVal` at the path start**: every paired result is a `Val` leaf of the start arena
(`ResVal.resVal_run`'s `h0`). -/
theorem resVal_start {ar3 ar4 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {br : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    {ps : certcheck_mach.path_check.P} (hbr : ps.bar_res = br)
    (hpr : certcheck_mach.path_check.paired_results ar3 f pc px rd = ok (some br, ar4))
    (nov : ar4.overflow = false) : BeamcProofs.CertCheck.ResVal.ResVal ps ar4 := by
  intro e he v hv
  rw [hbr] at he
  rcases (PairedVal.paired_results_fresh hpr).2 e he v hv with ho | ⟨k, hk, -⟩
  · rw [nov] at ho; cases ho
  · exact ⟨k, hk⟩

/-- **`pendFree_start`** (`inv0`'s `pf0`): no node of the walk's start state nor literal reaches a
pending paired result. -/
theorem pendFree_start {X : CutCtx World} {c : Nat} (hs : StartReads X c) :
    ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits →
      BeamcProofs.CertCheck.PendPin.PendFree psT lits (y.1, y.2.1) := by
  intro pi ci ar0 w0 y psT lits hci _ ht
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, env, rd, ar4, br, bf, tr, al, hsr, -, hpr, htr, hbf, hw⟩ := ht
  obtain ⟨rfl, rfl⟩ := WalkRun.zero hw rfl
  subst hci
  have g := paired_results_grow hpr
  unfold BeamcProofs.CertCheck.PendPin.PendFree
  dsimp only
  cases hov : ar4.overflow
  · obtain ⟨cov, lrl⟩ := hs ar0 w0 w1 ar3 st env rd lits hsr
    have hL := startRead_notPend (ps := startP env rd lits bf br tr al) rfl hpr hov
    exact ⟨(cov.mono g).monoL hL, fun p hp => ((lrl p hp).mono g).monoL hL⟩
  · refine ⟨fun x _ T gT no _ _ => ?_, fun p _ T gT no _ _ => ?_⟩ <;>
      (have := gT.2 hov; simp_all)

/-- **BAR-TERMS-FRESH** (`EventBarrier.CPrem`'s `valsVal`) at a walk state of the run: a barrier's
paired values (its `bar_res` entry, or none) are `Val` leaves of the walk's arena (`ResVal` from the
start, `resVal_start`, kept along the walk, `resVal_run`). -/
theorem valsVal_at (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {X : CutCtx World}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID) (no : y.1.overflow = false)
    {step : Std.U32} {vals : alloc.vec.Vec Std.U32}
    (hv : vals.val = [] ∨ ∃ e ∈ psT.bar_res.val, e.1 = step ∧ e.2 = vals) :
    ∀ t ∈ vals.val, ∃ k, y.1.nodes.val[t.val]? = some (.Val k) := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, env, rd, ar4, br, bf, tr, al, hsr, -, hpr, htr, hbf, hw⟩ := ht
  have g := walkRun_grow R gcG (barGrows gcG) hw (.inr hy)
  have nov : ar4.overflow = false := by
    cases h4 : ar4.overflow
    · rfl
    · have := g.2 h4
      rw [no] at this
      cases this
  have h0 := resVal_start (ps := startP env rd lits bf br tr al) rfl hpr nov
  exact BeamcProofs.CertCheck.ResVal.valsVal_of hv
    (BeamcProofs.CertCheck.ResVal.resVal_run R gcG hw (.inr hy) h0)

end BeamcProofs.CertCheck.PendFreeStart
