import BeamcProofs.RouteB.Checker.OkStepSrc

/-!
# Rule 6, the src half of a barrier pair (P1; statement Draft 12-15, proof 12-16 06:00)

`path_check.pair_barrier` consumes the next certificate pair when the src barrier row `key`
(`(op, imm, args)`) is the next target barrier: same step pair, op, `imm`, arity, and every src
operand expands (`arg_word` = `src_val` then `vword`, i.e. `wexpand` in the walk's epoch
`ps.epoch`, else `alloc_word`) to the barrier's argument word node.

`pair_barrier_ok` is what the src walk needs from it:
* **`Ok` carries over** (B3's run invariant, `RunOk.lean`): `pair_barrier` only appends word nodes
  (`wexpand` / `alloc_word` frame, `WexpandFrameThm`) and moves the two cursors; `lits` and
  `lit_at` are untouched (`Ok.lits`);
* **the bookkeeping** (the consumed barrier, its result nodes, the cursors);
* **`ArgsDenote`**: in every coherent valuation of the walk's epoch, each argument word of the
  barrier represents the value of the src operand (from `src_val_sound` and `WexpandSound`), which
  is what `barrier_result_agree` (the machine call and the src `CallBif` agree) consumes.

The barrier-time epoch of the arguments (the call reads its arguments before it may collect) is
the target side's fact (RC #1680 BARRIER-ARGS-AT-EPOCH: every argument word is a node of the
barrier's epoch or GC-stable), used in rule 6's machine half, not here.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.SsaSym BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena EnvDenote DefDominates)
open BeamcProofs.Spec.FullMachine (RegFile)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.Sim (LaneRepr)

/-- **The argument words represent the src operands** in every coherent valuation of epoch `ep`
(the src register file `regs` at the barrier row, `EnvDenote`). -/
def ArgsDenote (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (lits : certcheck_word.Lits) (ep : Std.U32) (entry : List BeamcCore.Opt.ssa.ValId) (regs : RegFile)
    (vs : List BeamcCore.Opt.ssa.ValId) (args : List Std.U32) : Prop :=
  vs.length = args.length ∧
  ∀ (Ew : WEnv) (ρ : Nat → BitVec 64), PathVal (wArena ar) Ew ρ → Ew.epoch = ep.val →
    ValSem f V ar Ew → LitsTrue ρ lits →
    ∀ i (hv : i < vs.length) (ha : i < args.length), ∃ v,
      regs (slot entry vs[i]) = some v ∧ LaneRepr Ew.view (valLane v) (ρ args[i].val) v

/-- **Rule 6, src half.** A pair the walk accepts keeps `Ok`, consumes exactly the next barrier,
and its argument words represent the src operands. -/
theorem pair_barrier_ok {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {px : certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (wsound : WexpandSoundThm) (envT : BeamcProofs.SsaSym.EnvTyped f V)
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work'))
    (nov : ar'.overflow = false) (bd : ar'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE)
    (hok : Ok f V ar ps)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos)
    (dom : ∀ u ∈ key.2.2.val, DefDominates f u pos) :
    Ok f V ar' ps' ∧ absArena ar <+: absArena ar' ∧
      ps'.lits = ps.lits ∧ ps'.lit_at = ps.lit_at ∧ ps'.bars = ps.bars ∧ ps'.epoch = ps.epoch ∧
      ps'.env = ps.env ∧ ps'.step = ps.step ∧
      ps'.next_bar.val = ps.next_bar.val + 1 ∧ ps'.next_pair.val = ps.next_pair.val + 1 ∧
      ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ res = bar.results ∧
        bar.op = key.1 ∧ bar.imm = key.2.1 ∧
        ArgsDenote f V ar' ps.lits ps.epoch entry regs key.2.2.val bar.args.val := by
  sorry

end BeamcProofs.RouteB.Cut.Word
