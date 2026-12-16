import BeamcProofs.RouteB.Checker.OkStepSrc

/-!
# Rule 6, the src half of a barrier pair: bookkeeping and argument words (P1, `pair_barrier_args`)

`path_check.pair_barrier` consumes the next certificate pair when the src barrier row `key`
(`(op, imm, args)`) matches the next target barrier: the same step pair, `op`, `imm` and arity, and
every src operand expands (`arg_word`: `src_val`, then `vword_at` in the **barrier's** epoch
`bar.epoch`, which is `wexpand`, else `alloc_word` when that epoch is the walk's own) to the
barrier's argument word node.

`pair_barrier_args` states what the composition layer (LV) reads off an accepted pair:
* **the bookkeeping**: the consumed barrier, its result nodes, the two cursors, every other field
  of the walk state unchanged, the arena only grown;
* **`BarArgsDenote`**: in every coherent valuation of the barrier's epoch, each argument word of the
  barrier represents the value of its src operand.

`Ok` carrying over is not stated here: rule 6's `Ok` part is `ok_pair_exc` (lead 12-16 06:08).

Two soundness facts of the word layer are premises, each stated once as a `Prop`:
`WexpandSoundThm` (B3, `WordRule.lean`) and `AllocWordSoundThm` (below; the `W_ALLOC` rule).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.Rule6Args

open BeamcCore.CertCheck
open BeamcProofs.SsaSym BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena EnvDenote DefDominates)
open BeamcProofs.Spec.FullMachine (RegFile)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.Sim (LaneRepr)

/-- What `alloc_word`'s soundness states for one run of it (the `W_ALLOC` rule): the word it
returns represents the value the node denotes. The same shape as `WexpandSound`. -/
def AllocWordSound (V : BeamcProofs.SsaSym.Env) (E : WEnv) (ρ : Nat → BitVec 64)
    (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (n : Std.U32) (work : Std.U64) (wn : Std.U32)
    (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (work1 : Std.U64),
    certcheck_mach.path_check.alloc_word ar0 ps n 0#u32 work = ok (wn, ar1, work1) →
    wn ≠ ssa_sym.sym.NONE →
    ar1.nodes.val <+: ar'.nodes.val → ar1.overflow = false → LiveSub E ar' wn →
    ∀ v, denote (absArena ar') V n.val = some v →
      LaneRepr E.view (valLane v) (ρ wn.val) v

/-- The statement of `alloc_word`'s soundness, in the walk's own epoch (`vword_at` calls
`alloc_word` only when the requested epoch is `ps.epoch`). Its premises may grow by the memory
agreement of the epoch's writes (`ps.mem`), as `WexpandSoundThm`'s may. -/
def AllocWordSoundThm : Prop :=
  ∀ (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) (E : WEnv)
    (ρ : Nat → BitVec 64) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P),
    ar'.overflow = false → PathVal (wArena ar') E ρ → E.epoch = ps.epoch.val → ValSem f V ar' E →
    LitsTrue ρ ps.lits → AllocWordSound V E ρ ar' ps

/-- **The argument words represent the src operands** in every coherent valuation of epoch `ep`
whose argument subgraphs are live (`LiveSub`, supplied by the composition layer from the barrier's
argument liveness). `regs` is the src register file at the barrier row (`EnvDenote`). -/
def BarArgsDenote (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (lits : certcheck_word.Lits) (ep : Std.U32)
    (entry : List BeamcCore.Opt.ssa.ValId) (regs : RegFile)
    (vs : List BeamcCore.Opt.ssa.ValId) (args : List Std.U32) : Prop :=
  vs.length = args.length ∧
  ∀ (Ew : WEnv) (ρ : Nat → BitVec 64), PathVal (wArena ar) Ew ρ → Ew.epoch = ep.val →
    ValSem f V ar Ew → LitsTrue ρ lits →
    ∀ i (hv : i < vs.length) (ha : i < args.length), LiveSub Ew ar args[i] → ∃ v,
      regs (slot entry vs[i]) = some v ∧ LaneRepr Ew.view (valLane v) (ρ args[i].val) v

/-- **Rule 6, src half, `pair_barrier_args`.** A pair the walk accepts consumes exactly the next
barrier (cursors `+1`, every other field of the walk state unchanged, the arena only grown), and the
barrier's argument words represent the src operands in the barrier's epoch. -/
theorem pair_barrier_args {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {px : certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (wsound : WexpandSoundThm) (asound : AllocWordSoundThm)
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work'))
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos)
    (dom : ∀ u ∈ key.2.2.val, DefDominates f u pos) :
    absArena ar <+: absArena ar' ∧
      ps' = { ps with next_bar := ps'.next_bar, next_pair := ps'.next_pair } ∧
      ps'.next_bar.val = ps.next_bar.val + 1 ∧ ps'.next_pair.val = ps.next_pair.val + 1 ∧
      ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ res = bar.results ∧
        bar.op = key.1 ∧ bar.imm = key.2.1 ∧
        BarArgsDenote f V ar' ps.lits bar.epoch entry regs key.2.2.val bar.args.val := by
  sorry

end BeamcProofs.RouteB.Checker.Rule6Args
