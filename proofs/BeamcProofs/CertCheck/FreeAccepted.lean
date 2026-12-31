import BeamcProofs.CertCheck.RolesFree
import BeamcProofs.CertCheck.SyncRecord
import BeamcProofs.RouteB.Checker.WalkStateAt

/-! # The walk of an accepted path holds no node in SP or `ctx` (FRAME-STEP-PIN's `free`, P4)

* `tgtAt_prefix`: the arena of a running state of an accepted path's target walk is a prefix of the one the path ends
  in, so what `CutWalk.Accepted` says of the end arena's leaves holds of it.
* `free_of_accepted`: `RolesFree.free_tgtAt` with `leaves` from `CutWalk.Accepted`, as V2's `SegStat.free` asks.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.FreeAccepted

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RegsIn
open BeamcProofs.CertCheck.BarNcKeepRun (InRoles)
open BeamcProofs.CertCheck.RolesFree
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.RouteB.Checker

variable {World : Type} {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits}

/-- The arena only grows along the walk's steps to a state that is no rejection. -/
theorem steps_prefix {s : opt_verify.seg.Segment} {choices : Slice U32}
    {f : BeamcCore.Opt.ssa.SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)} {smf_allow : Slice Bool}
    {a b : RState}
    (h : Relation.ReflTransGen (MStep s choices f bar_cont smf_allow) a b) :
    WalkStateAt.Good b.1 → a.1.1.nodes.val <+: b.1.1.nodes.val := by
  induction h with
  | refl => exact fun _ => List.prefix_refl _
  | tail _ hs ih =>
    intro good
    cases hs with
    | iter hi =>
      refine (ih fun hf => ?_).trans (WalkStateAt.iter_grow hi good).1
      rw [BeamcProofs.RouteB.Checker.Walk.iter_running hi] at hf
      cases hf
    | event ht _ => exact (ih (WalkStateAt.good_of_event ht)).trans (tgt_event_grow (barGrows CutStepGlue.gcGrows) ht).1

/-- **A running state's arena is a prefix of the accepted path's end arena.** -/
theorem tgtAt_prefix {a : BeamcCore.Opt.ssa_sym.sym.Arena} {w : U64}
    (h : certcheck_mach.path_check.path ar0 X.f X.segs X.cert pi ci X.bifs X.abi w0 = ok (opt_verify.VALID, a, w))
    (hE : BeamcProofs.CertCheck.CutWalk.EndFacts X.f X.linked a)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true) : y.1.nodes.val <+: a.nodes.val := by
  obtain ⟨_, _, arS0, psS0, wS0, fo, arE, psE, wE, hs, hw, -, -, g⟩ := src_walk_of_path h
  obtain ⟨_, _, arT, stT, curT, stp, e, psT', ⟨bar_cont, smf_allow, run⟩, -, preT, -, -⟩ :=
    tgt_rest ⟨fun _ => 0, fun _ => 0, none, none, none⟩ ht hy hs
  have p1 : y.1.nodes.val <+: arT.nodes.val := steps_prefix run (fun _ k hk => by cases hk)
  have g2 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr arS0 a := (PathGrows.gt_src_walk _ hw).trans g
  obtain ⟨fa, bd, -⟩ := hE
  refine (p1.trans preT).trans (BeamcProofs.SsaSym.Ext.ext_prefix (g2.2 fa.2.2.1 ?_))
  simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]
  omega

/-- **`free`** (V2's `SegStat.free`): a running state of an accepted path's target walk holds no node in SP or `ctx`. -/
theorem free_of_accepted {arA arA' : BeamcCore.Opt.ssa_sym.sym.Arena} {vals : Slice BeamcCore.Opt.witness.ValFact}
    (hcm : certcheck_mach.path_check.check_mach arA X.f vals X.segs X.cert X.abi = ok (opt_verify.VALID, arA'))
    {target : BeamcCore.Opt.Target} {names : Slice String} {fs : U32} {np : Usize} {mask : U8}
    (habi : certcheck_mach.path_check.cut_abi target names fs np mask = ok X.abi)
    {spR ctxR : Nat} (hf : Free X.abi spR ctxR) (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true) :
    RegsIn (fun r => r ≠ spR ∧ r ≠ ctxR) y.2.1 := by
  obtain ⟨a, w, h, hE, -, -, leaves⟩ := hA
  exact free_tgtAt hcm habi hf ht hy leaves (tgtAt_prefix h hE ht hy)

end BeamcProofs.CertCheck.FreeAccepted
