import BeamcProofs.CertCheck.PairedStep
import BeamcProofs.CertCheck.SameArgs
import BeamcProofs.CertCheck.SrcOff

/-!
# The value map after a call that raised (U1; P2)

A path that expects a value of a call binds the call's result to the leaf of the row's destination. If the call
raised, the register holds `THE_NON_VALUE`, which represents no term: the prophecy has no value for the leaf
(`PendVal`), and the walk's value map none. The walk goes on to the target's own check of the word, so from the barrier
on the leaf means the raw word (`excVn`). The source is not on such a path (`CutInv.SrcOff`), so nothing asks the leaf
for a term.

* `excVn_eq`: the map is the old one where every result has a value or a word other than `THE_NON_VALUE`: at every call
  that returned.
* `cohAtP_excVn`: the walk's valuation at the barrier takes the new map, no node reaching a pending result there
  (`pendFree_stop`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutShape (barrierAt)
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W (Reads)

/-- **At the barrier's stop** the state moved by the resolution of the barrier's operands only. -/
theorem stop_sstep (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {y : WState}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {step op imm args} (hi : Iter s choices y (ar, st, cur, .Barrier step op imm args, false)) :
    BeamcProofs.CertCheck.SubstState.SStep (y.1, y.2.1) (ar, st) := by
  have hb := (BeamcProofs.CertCheck.CutWalk.iter_barrier_iff hi (fun _ k h => by cases h)).mpr ⟨rfl, _, _, _, _, rfl⟩
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar0, st0, cur0, ev0, run0⟩ := y
  simp only at hr hb ⊢
  subst hr
  unfold barrierAt at hb
  split at hb
  · rename_i stp hs
    split at hb
    · rename_i op0 imm0 xs ro hk
      have hres := (BeamcProofs.CertCheck.SameArgs.stop_args hi hs hk).2.1
      exact BeamcProofs.CertCheck.CovIter.sstep_resolveAll R hres
    · cases hb
  · cases hb

/-- **`PendFree` at the barrier's stop**: the step only resolves the barrier's operands. -/
theorem pendFree_stop (R : Reads) {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {y : WState}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {step op imm args} (hi : Iter s choices y (ar, st, cur, .Barrier step op imm args, false))
    {ps : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ba : BeamcProofs.CertCheck.SubstState.Below (y.1, y.2.1)) (pf : PendFree ps lits (y.1, y.2.1)) :
    PendFree ps lits (ar, st) := by
  have ss := stop_sstep R hi
  exact ⟨BeamcProofs.CertCheck.LiveWalk.cov_sstep (fun _ => ba) ss pf.1,
    fun p hp => (pf.2.1 p hp).mono ⟨ss.1.1.1, ss.1.1.2⟩,
    fun q hq => (pf.2.2 q hq).mono ⟨ss.1.1.1, ss.1.1.2⟩⟩

end BeamcProofs.CertCheck.CallMove

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (CohAtP)
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.CertCheck.VnLane (VnLane)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- Node `x` is a result of the barrier that takes the record from `psT` to `ps'`. -/
def BarRes (psT ps' : certcheck_mach.path_check.P) (x : Nat) : Prop :=
  ∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧ ∃ r ∈ bar.results.val, r.val = x

open Classical in
/-- **The value map after a barrier**: a paired result that has no value and is pinned to `THE_NON_VALUE` (its
call raised) — or any pinned result of a `MapGetElements` barrier whose source value is absent (its miss branch
leaves `ctx.x_regs` unconstrained) — means the raw word; every other node keeps its meaning. -/
noncomputable def excVn (psT ps' : certcheck_mach.path_check.P) (npin : Nat → Option (BitVec 64))
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) (x : Nat) :
    Option (BeamcCore.Opt.ssa.ValType × FullVal) :=
  if Pend psT x ∧ BarRes psT ps' x ∧ vn x = none ∧
      ((npin x = some BeamcProofs.Sim.MachEv.theNonValue ∧
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
            ¬ (bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64)) ∨
       (∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧
           bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64 ∧
           (npin x).isSome)) then
    (npin x).map fun w => (.I64, .i64 (Int64.ofInt w.toInt))
  else vn x

/-- Nodes that were not pending keep their meaning. -/
theorem excVn_keep {psT ps' : certcheck_mach.path_check.P} {npin : Nat → Option (BitVec 64)}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {x : Nat} (h : ¬ Pend psT x) :
    excVn psT ps' npin vn x = vn x := by
  unfold excVn
  rw [if_neg fun c => h c.1]

/-- A node with a meaning keeps it. -/
theorem excVn_some {psT ps' : certcheck_mach.path_check.P} {npin : Nat → Option (BitVec 64)}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {x : Nat} {p : BeamcCore.Opt.ssa.ValType × FullVal}
    (h : vn x = some p) : excVn psT ps' npin vn x = some p := by
  unfold excVn
  rw [if_neg fun c => by have := c.2.2.1; rw [h] at this; cases this]
  exact h

/-- A term's meaning is the old map's: the raw word's lane is `I64`. -/
theorem excVn_term {psT ps' : certcheck_mach.path_check.P} {npin : Nat → Option (BitVec 64)}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {x : Nat} {v : FullVal}
    (h : excVn psT ps' npin vn x = some (.Term, v)) : vn x = some (.Term, v) := by
  unfold excVn at h
  split at h
  · obtain ⟨w, -, hw⟩ := Option.map_eq_some_iff.mp h
    cases hw
  · exact h

/-- **At a call that returned a value the map does not change.** -/
theorem excVn_eq {psT ps' : certcheck_mach.path_check.P} {npin : Nat → Option (BitVec 64)}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    (h : ∀ x, Pend psT x → BarRes psT ps' x → vn x = none → False) : excVn psT ps' npin vn = vn := by
  funext x
  unfold excVn
  rw [if_neg fun c => h x c.1 c.2.1 c.2.2.1]

/-- The raw word's lane is its value's. -/
theorem vnLane_excVn {psT ps' : certcheck_mach.path_check.P} {npin : Nat → Option (BitVec 64)}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} (h : VnLane vn) : VnLane (excVn psT ps' npin vn) := by
  intro x t v hx
  unfold excVn at hx
  split at hx
  · obtain ⟨w, -, hw⟩ := Option.map_eq_some_iff.mp hx
    cases hw
    rfl
  · exact h x t v hx

/-- **The walk's valuation at the barrier under the new map**: no state node and no literal reaches a pending result,
and the environment names none (`AliveVal`). -/
theorem cohAtP_excVn {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {ma : BeamcProofs.SsaSym.W.Openings} {Vw : BeamcProofs.Sim.HeapView → Prop}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState}
    (c : CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn R hv cm ma vn npin psT.lits a)
    (pf : PendFree psT psT.lits a) :
    CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn R hv cm ma (excVn psT ps' npin vn) npin psT.lits a :=
  c.revalue (D := Pend psT)
    (fun _ ⟨hw, he⟩ => ⟨⟨hw.1, hw.2.1, hw.2.2⟩,
      ⟨he.epoch, he.mem, he.view, he.sees, fun u hu => ⟨he.live u hu, hu.2.2⟩, he.known⟩⟩)
    pf.1 pf.2.1 fun _ hi => excVn_keep hi

end BeamcProofs.CertCheck.CutWalk
