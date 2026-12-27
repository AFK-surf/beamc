import BeamcProofs.RouteB.Checker.MovedFrame
import BeamcProofs.RouteB.Checker.WexpandAlive
import BeamcProofs.SsaSym.SrcGrow
import BeamcProofs.SsaSym.SrcWalk

/-!
# Rule 6, the src half of a barrier pair: bookkeeping and argument words (P1, `pair_barrier_args`)

`path_check.pair_barrier` consumes the next certificate pair when the src barrier row `key`
(`(op, imm, args)`) matches the next target barrier: the same step pair, `op`, `imm` and arity, and
every src operand's word is the barrier's argument word node (`arg_ok`: `arg_word`, that is `src_val`, then
`wexpand`, gives it, or it is a name a collection gave the word, `moved_is`).
The expansion is made in the **barrier's** epoch `bar.epoch`: with the nodes alive there (`alive_at`)
and the literals of that epoch (`lits_at`: the set recorded when the epoch closed, else the walk's
own), not the whole path's, some of which are learnt only after the barrier.

`pair_barrier_args` states what the composition layer (LV) reads off an accepted pair:
* **the bookkeeping**: the consumed barrier, its result nodes, the two cursors, every other field
  of the walk state unchanged, the arena only grown;
* **`BarArgsDenote`**: each operand has its src node, denoting the operand's register, and wherever
  `wexpand` is sound at the end arena with the barrier's literals and alive nodes (`WexpandSound`,
  from `Wexpand.wexpandSoundThm`: a coherent valuation of the barrier's epoch at which those literals
  are true, `LitsTrue ρ ls`) and the epoch's alive nodes are live, the barrier's argument word
  represents the operand's value. The expanded node's own liveness (`LiveVals`) is proved here, from
  its accepted run (`WexpandAlive.lean`). A moved word's soundness (`MovedIsSound`) is a premise, as `ls`' is.

`Ok` carrying over is not stated here: rule 6's `Ok` part is `ok_pair_exc` (lead 12-16 06:08).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.Rule6Args

open BeamcCore.CertCheck
open BeamcProofs.SsaSym BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (RawId RegIs src_val_regis absArena EnvDenote DefDominates ext_prefix src_val_sound src_val_ov
  src_val_prefix envDenote_prefix clone_u32)
open BeamcProofs.Spec.FullMachine (RegFile)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.Sim (LaneRepr HeapView)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr GT gt_wexpand)

/-- **What an accepted `moved_is` of epoch `ep` means** at the end arena `ar'` (MOVED-OK, `MovedWords.moved_is_sound`):
the word `got` represents the value of the node looked for in the view `hv`. -/
def MovedIsSound (V : BeamcProofs.SsaSym.Env) (ρ : Nat → BitVec 64) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) (ep : Std.U32) (hv : HeapView) : Prop :=
  ∀ (ar a1 : BeamcCore.Opt.ssa_sym.sym.Arena) (v got : Std.U32) (work work1 : Std.U64),
    certcheck_mach.path_check.moved_is ar ps v ep got work = ok (true, a1, work1) → Fr a1 ar' →
    ∀ x, denote (absArena ar') V v.val = some x → LaneRepr hv (valLane x) (ρ got.val) x

/-- **The argument words represent the src operands** at the end arena `ar`: operand `i` has a src
node `n` denoting its register's value, and at every environment and valuation where `wexpand` is
sound with the literals `ls` and alive nodes `alive` of epoch `ep` (`WexpandSound`), the alive
nodes are live (`AliveLive` at that epoch, ALIVE-LIVE) and the moved words are right (`MovedIsSound`), argument word `i`
represents that value in any view `hv` above the environment's. A barrier
may have more arguments than operands (`sp_args`: the stack pointer after them). -/
def BarArgsDenote (V : BeamcProofs.SsaSym.Env) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P)
    (ls : certcheck_word.Lits) (alive : Slice Std.U32) (ep : Std.U32)
    (entry : List BeamcCore.Opt.ssa.ValId) (regs : RegFile)
    (vs : List BeamcCore.Opt.ssa.ValId) (args : List Std.U32) : Prop :=
  vs.length ≤ args.length ∧
  ∀ i (hv : i < vs.length) (ha : i < args.length), ∃ n : Std.U32,
    denote (absArena ar) V n.val = regs (slot entry vs[i]) ∧
    ∀ (Ew : WEnv) (ρ : Nat → BitVec 64) (hv : HeapView), WexpandSound V Ew ρ ar ls alive ep →
      (∀ u ∈ alive.val, Ew.live u.val) → Ew.view.Le hv → MovedIsSound V ρ ar ps ep hv →
      ∀ v, regs (slot entry vs[i]) = some v → LaneRepr hv (valLane v) (ρ args[i].val) v

/-! ## Proof -/

theorem fr_down {a b : BeamcCore.Opt.ssa_sym.sym.Arena} (h : Fr a b) (nov : b.overflow = false)
    (bd : (absArena b).length < NONE) : a.overflow = false ∧ absArena a <+: absArena b := by
  refine ⟨?_, h.2 nov bd⟩
  cases ha : a.overflow
  · rfl
  · rw [h.1 ha] at nov; cases nov

theorem gt_src_val {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {u : Std.U32} :
    GT ar (certcheck_mach.path_check.src_val ar f ps u) (fun x => x.2) := by
  rintro ⟨i, ar'⟩ h
  exact ⟨src_val_ov h, fun nov bd => src_val_prefix h nov bd⟩

theorem gt_arg_word {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {u epoch : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.arg_word ar f ps u epoch work) (fun x => x.2.1) := by
  intro r h
  unfold certcheck_mach.path_check.arg_word at h
  obtain ⟨⟨v, ar1⟩, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : Fr ar ar1 := gt_src_val _ hv
  simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact f1
  · obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨now, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact f1.trans (gt_wexpand _ h)

/-- One argument word: its operand's src node, and the word represents what the node denotes. -/
theorem arg_word_regis {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {u ep w : Std.U32} {work work1 : Std.U64} {alive : alloc.vec.Vec Std.U32}
    {ls : certcheck_word.Lits} (hal : certcheck_mach.path_check.alive_at ps ep = ok alive)
    (hls : certcheck_mach.path_check.lits_at ps ep = ok ls)
    (h : certcheck_mach.path_check.arg_word ar f ps u ep work = ok (w, ar1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr ar1 ar') (nov : ar'.overflow = false)
    (bd : (absArena ar').length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos) (dom : DefDominates f u pos)
    (rf : BeamcProofs.SsaSym.Ext.RawFlow f) :
    ∃ n : Std.U32, RegIs V (RawId f u) (denote (absArena ar') V n.val) (regs (slot entry u)) ∧
      ∀ {Ew : WEnv} {ρ : Nat → BitVec 64},
        WexpandSound V Ew ρ ar' ls (alloc.vec.Vec.deref alive) ep →
        (∀ u ∈ (alloc.vec.Vec.deref alive).val, Ew.live u.val) →
        ∀ x, denote (absArena ar') V n.val = some x → LaneRepr Ew.view (valLane x) (ρ w.val) x := by
  unfold certcheck_mach.path_check.arg_word at h
  obtain ⟨⟨vn, arA⟩, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact absurd rfl ne
  · rename_i vne
    obtain ⟨al, hal', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨now, hls', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [hal] at hal'; cases Result.ok_injective hal'
    rw [hls] at hls'; cases Result.ok_injective hls'
    have fA : Fr arA ar' := (gt_wexpand _ h).trans fin
    obtain ⟨novA, preA⟩ := fr_down fA nov bd
    obtain ⟨nov1, pre1⟩ := fr_down fin nov bd
    have bdA : (absArena arA).length < NONE := Nat.lt_of_le_of_lt preA.length_le bd
    have vne' : vn.val ≠ NONE := fun e => vne (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
    obtain ⟨-, inA, den⟩ := src_val_regis hv novA bdA env dom vne' rf
    have hd : RegIs V (RawId f u) (denote (absArena ar') V vn.val) (regs (slot entry u)) := by
      rw [denote_prefix V preA vn.val inA]
      exact den
    have small : ar'.nodes.val.length ≤ 4294967295 := by
      have := bd; simp only [absArena, List.length_map] at this; exact Nat.le_of_lt this
    exact ⟨vn, hd, fun ws live x hx =>
      ws _ _ _ _ _ _ h ne (ext_prefix pre1) nov1
        (BeamcProofs.RouteB.Cut.Wexpand.liveVals_of_alive small h ne
          ⟨ext_prefix pre1, fun e => by rw [nov1] at e; cases e⟩ live) x hx⟩

theorem gt_arg_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {u epoch got : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.arg_ok ar f ps u epoch got work) (fun x => x.2.1) := by
  intro r h
  unfold certcheck_mach.path_check.arg_ok at h
  obtain ⟨⟨w, ar1, w1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : Fr ar ar1 := gt_arg_word _ hw
  simp only [uncurry_apply_pair] at h
  have mv : ∀ {r}, (do
      let (v, ar2) ← certcheck_mach.path_check.src_val ar1 f ps u
      certcheck_mach.path_check.moved_is ar2 ps v epoch got w1) = ok r → Fr ar r.2.1 := by
    intro r h
    obtain ⟨⟨v, ar2⟩, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have f2 : Fr ar1 ar2 := gt_src_val _ hv
    exact f1.trans (f2.trans (BeamcProofs.RouteB.Checker.MovedFrame.gt_moved_is _ h))
  split at h
  · split at h
    · cases Result.ok_injective h; exact f1
    · exact mv h
  · exact mv h

/-- **`arg_ok` answering `true`**: `arg_word` gave the word, or, where it did not, the word is a moved one of the operand's
src node. -/
theorem arg_ok_run {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {u ep got : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.arg_ok ar f ps u ep got work = ok (true, ar1, work1)) :
    (certcheck_mach.path_check.arg_word ar f ps u ep work = ok (got, ar1, work1) ∧ got ≠ ssa_sym.sym.NONE) ∨
    ∃ (aW aV : BeamcCore.Opt.ssa_sym.sym.Arena) (v : Std.U32) (wW : Std.U64), Fr ar aW ∧
      certcheck_mach.path_check.src_val aW f ps u = ok (v, aV) ∧ v ≠ ssa_sym.sym.NONE ∧ Fr aV ar1 ∧
      certcheck_mach.path_check.moved_is aV ps v ep got wW = ok (true, ar1, work1) := by
  unfold certcheck_mach.path_check.arg_ok at h
  obtain ⟨⟨w, aW, wW⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : Fr ar aW := gt_arg_word _ hw
  simp only [uncurry_apply_pair] at h
  have mv : (do
      let (v, ar2) ← certcheck_mach.path_check.src_val aW f ps u
      certcheck_mach.path_check.moved_is ar2 ps v ep got wW) = ok (true, ar1, work1) →
      ∃ (aW aV : BeamcCore.Opt.ssa_sym.sym.Arena) (v : Std.U32) (wW : Std.U64), Fr ar aW ∧
        certcheck_mach.path_check.src_val aW f ps u = ok (v, aV) ∧ v ≠ ssa_sym.sym.NONE ∧ Fr aV ar1 ∧
        certcheck_mach.path_check.moved_is aV ps v ep got wW = ok (true, ar1, work1) := by
    intro h
    obtain ⟨⟨v, aV⟩, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    refine ⟨aW, aV, v, wW, f1, hv, fun e => ?_, BeamcProofs.RouteB.Checker.MovedFrame.gt_moved_is _ h, h⟩
    subst e
    simp [certcheck_mach.path_check.moved_is] at h
  split at h
  · rename_i wne
    split at h
    · rename_i wg
      cases Result.ok_injective h
      subst wg
      exact .inl ⟨hw, by simpa using wne⟩
    · exact .inr (mv h)
  · exact .inr (mv h)

/-- A word's meaning in a view holds in every larger one. -/
theorem laneRepr_le {h h' : HeapView} (le : h.Le h') {t : BeamcCore.Opt.ssa.ValType} {w : BitVec 64}
    {v : BeamcProofs.Spec.FullVal} (r : LaneRepr h t w v) : LaneRepr h' t w v := by
  cases t <;> first | exact BeamcProofs.Sim.FullRepr.mono le r | exact r

/-- **One accepted argument**: its operand's src node, and the word represents what the node denotes; for a raw stack
trace that is its tuple in memory (`RegIs`). -/
theorem arg_ok_regis {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {u ep got : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.arg_ok ar f ps u ep got work = ok (true, ar1, work1))
    (fin : Fr ar1 ar') (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos) (dom : DefDominates f u pos)
    (rf : BeamcProofs.SsaSym.Ext.RawFlow f) :
    ∃ n : Std.U32, RegIs V (RawId f u) (denote (absArena ar') V n.val) (regs (slot entry u)) ∧
      ∀ {Ew : WEnv} {ρ : Nat → BitVec 64} {hv : HeapView},
        (∀ alv ls, certcheck_mach.path_check.alive_at ps ep = ok alv →
          certcheck_mach.path_check.lits_at ps ep = ok ls →
          WexpandSound V Ew ρ ar' ls (alloc.vec.Vec.deref alv) ep ∧
            ∀ u ∈ (alloc.vec.Vec.deref alv).val, Ew.live u.val) →
        Ew.view.Le hv → MovedIsSound V ρ ar' ps ep hv →
        ∀ x, denote (absArena ar') V n.val = some x → LaneRepr hv (valLane x) (ρ got.val) x := by
  rcases arg_ok_run h with ⟨run, ne⟩ | ⟨aW, aV, v, wW, f0, hv, vne, f1, run⟩
  · obtain ⟨alv, ls, hal, hls⟩ : ∃ alv ls, certcheck_mach.path_check.alive_at ps ep = ok alv ∧
        certcheck_mach.path_check.lits_at ps ep = ok ls := by
      have h := run
      unfold certcheck_mach.path_check.arg_word at h
      obtain ⟨⟨vn, arA⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      simp only [uncurry_apply_pair] at h
      split at h
      · exact absurd (Prod.mk.inj (Result.ok_injective h)).1.symm ne
      · obtain ⟨al, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨now, h2, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        exact ⟨al, now, h1, h2⟩
    obtain ⟨n, hd, hw⟩ := arg_word_regis hal hls run ne fin nov bd env dom rf
    exact ⟨n, hd, fun snd le _ x hx => laneRepr_le le (hw (snd _ _ hal hls).1 (snd _ _ hal hls).2 x hx)⟩
  · obtain ⟨novA, preA⟩ := fr_down (f1.trans fin) nov bd
    have bdA : (absArena aV).length < NONE := Nat.lt_of_le_of_lt preA.length_le bd
    obtain ⟨novW, preW⟩ := fr_down (gt_src_val _ hv) novA bdA
    have bdW : (absArena aW).length < NONE := Nat.lt_of_le_of_lt preW.length_le bdA
    have vne' : v.val ≠ NONE := fun e =>
      vne (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
    obtain ⟨-, inA, den⟩ := src_val_regis hv novA bdA (envDenote_prefix env (fr_down f0 novW bdW).2) dom vne' rf
    exact ⟨v, by rw [denote_prefix V preA v.val inA]; exact den, fun _ _ ms x hx => ms _ _ _ _ _ _ run fin x hx⟩

/-- `arg_ok_regis` at an operand that is no raw stack trace: the word represents its register's value. -/
theorem arg_ok_sound {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {u ep got : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.arg_ok ar f ps u ep got work = ok (true, ar1, work1))
    (fin : Fr ar1 ar') (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos) (dom : DefDominates f u pos)
    (rf : BeamcProofs.SsaSym.Ext.RawFlow f) (nr : ¬ BeamcProofs.SsaSym.Ext.RawId f u) :
    ∃ n : Std.U32, denote (absArena ar') V n.val = regs (slot entry u) ∧
      ∀ {Ew : WEnv} {ρ : Nat → BitVec 64} {hv : HeapView},
        (∀ alv ls, certcheck_mach.path_check.alive_at ps ep = ok alv →
          certcheck_mach.path_check.lits_at ps ep = ok ls →
          WexpandSound V Ew ρ ar' ls (alloc.vec.Vec.deref alv) ep ∧
            ∀ u ∈ (alloc.vec.Vec.deref alv).val, Ew.live u.val) →
        Ew.view.Le hv → MovedIsSound V ρ ar' ps ep hv →
        ∀ x, regs (slot entry u) = some x → LaneRepr hv (valLane x) (ρ got.val) x := by
  obtain ⟨n, ri, hw⟩ := arg_ok_regis h fin nov bd env dom rf
  exact ⟨n, ri.1 nr, fun snd le ms x hx => hw snd le ms x ((ri.1 nr).trans hx)⟩

/-- What one accepted argument of `bar_args_ok`'s loop leaves: the `arg_ok` run that accepted argument `j`'s word, framed
between the start arena and the current one. -/
def ArgRun (f : BeamcCore.Opt.ssa.SsaFunction) (ps : certcheck_mach.path_check.P)
    (vs : List BeamcCore.Opt.ssa.ValId) (args : List Std.U32) (ep : Std.U32)
    (ar a : BeamcCore.Opt.ssa_sym.sym.Arena) (j : Nat) : Prop :=
  ∃ (hj : j < vs.length) (ha : j < args.length) (a0 a1 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 w1 : Std.U64), Fr ar a0 ∧
    certcheck_mach.path_check.arg_ok a0 f ps vs[j] ep args[j] w0 = ok (true, a1, w1) ∧ Fr a1 a

theorem ArgRun.mono {f ps vs args ep ar a b j} (h : ArgRun f ps vs args ep ar a j) (fr : Fr a b) :
    ArgRun f ps vs args ep ar b j := by
  obtain ⟨hj, ha, a0, a1, w0, w1, f0, run, f1⟩ := h
  exact ⟨hj, ha, a0, a1, w0, w1, f0, run, f1.trans fr⟩

/-- The operand's src node, as `src_val` built it on the run. -/
theorem ArgRun.src {f ps vs args ep ar a j} (h : ArgRun f ps vs args ep ar a j) (hj : j < vs.length) :
    ∃ (a0 aV : BeamcCore.Opt.ssa_sym.sym.Arena) (v : Std.U32), Fr ar a0 ∧
      certcheck_mach.path_check.src_val a0 f ps vs[j] = ok (v, aV) ∧ v ≠ ssa_sym.sym.NONE ∧ Fr aV a := by
  obtain ⟨_, _, a0, a1, w0, w1, f0, run, f1⟩ := h
  rcases arg_ok_run run with ⟨run, ne⟩ | ⟨aW, aV, v, wW, g0, hv, vne, g1, -⟩
  · unfold certcheck_mach.path_check.arg_word at run
    obtain ⟨⟨vn, arA⟩, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    simp only [uncurry_apply_pair] at h
    split at h
    · exact absurd (Prod.mk.inj (Result.ok_injective h)).1.symm ne
    · rename_i vne
      obtain ⟨al, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨now, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      exact ⟨a0, arA, vn, f0, hv, vne, (gt_wexpand _ h).trans f1⟩
  · exact ⟨aW, aV, v, f0.trans g0, hv, vne, g1.trans f1⟩

/-- `bar_args_ok` answering `true`: every argument has its `arg_ok` run in the barrier's
epoch, framed in the end arena. -/
theorem bar_args_ok_runs {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {vs : Slice BeamcCore.Opt.ssa.ValId} {work work' : Std.U64}
    {bar : certcheck_mach.path_check.Bar}
    (hbar : ps.bars.val[ps.next_bar.val]? = some bar)
    (h : certcheck_mach.path_check.bar_args_ok ar f ps vs work = ok (true, ar', work')) :
    Fr ar ar' ∧ ∀ j < vs.val.length, ArgRun f ps vs.val bar.args.val bar.epoch ar ar' j := by
  unfold certcheck_mach.path_check.bar_args_ok at h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
  have eb : ps.bars.val[ps.next_bar.val] = bar := by
    rw [List.getElem?_eq_getElem lt] at hbar; exact Option.some.inj hbar
  subst eb
  unfold certcheck_mach.path_check.bar_args_ok_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × Bool × Std.Usize) =>
      Fr ar x.1 ∧ x.2.2.2.val ≤ vs.val.length ∧
      (x.2.2.1 = true → ∀ j < x.2.2.2.val,
        ArgRun f ps vs.val (ps.bars.val[ps.next_bar.val]).args.val (ps.bars.val[ps.next_bar.val]).epoch ar x.1 j))
    (fun (y : Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64) => y.1 = true →
      Fr ar y.2.1 ∧ ∀ j < vs.val.length,
        ArgRun f ps vs.val (ps.bars.val[ps.next_bar.val]).args.val (ps.bars.val[ps.next_bar.val]).epoch ar y.2.1 j)
    ?_ ?_ _ _ ⟨Fr.refl _, Nat.zero_le _, fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩ h rfl
  · rintro ⟨a, wk, ok1, i7⟩ x' ⟨fa, ile, runs⟩ step
    dsimp only at fa ile runs
    unfold certcheck_mach.path_check.bar_args_ok_loop.body at step
    dsimp only at step
    split at step
    · rename_i ilt
      split at step
      · rename_i hok
        obtain ⟨vi, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i10, hi10, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ok2, a1, wk1⟩, harg, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp only [uncurry_apply_pair] at step
        have fa1 : Fr a a1 := gt_arg_ok _ harg
        obtain ⟨i9, hi9, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have i9v : i9.val = i7.val + 1 := by
          have := UScalar.add_equiv i7 1#usize; rw [hi9] at this; simp at this; omega
        have ilt' : i7.val < vs.val.length := by
          have : i7 < Slice.len vs := ilt; simpa [Slice.len] using this
        obtain ⟨_, viE⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hvi
        obtain ⟨blt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
        obtain ⟨alt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi10
        refine ⟨fa.trans fa1, by dsimp only; omega, fun hok2t j hj => ?_⟩
        dsimp only at hok2t hj
        have hj' : j < i7.val + 1 := by omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with jl | rfl
        · exact (runs hok j jl).mono fa1
        · refine ⟨ilt', alt, a, a1, wk, wk1, fa, ?_, Fr.refl _⟩
          rw [← viE, ← hok2t]; exact harg
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨a, wk, ok1, i7⟩ y ⟨fa, ile, runs⟩ step
    dsimp only at fa ile runs
    unfold certcheck_mach.path_check.bar_args_ok_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨vi, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i10, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ok2, a1, wk1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp only [uncurry_apply_pair] at step
        obtain ⟨i9, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · cases Result.ok_injective step
        intro t; simp_all
    · rename_i ige
      cases Result.ok_injective step
      intro t
      have : vs.val.length ≤ i7.val := by
        have : ¬ (i7 < Slice.len vs) := ige; simp [Slice.len] at this; omega
      exact ⟨fa, fun j hj => runs t j (by omega)⟩

theorem alloc_vec_clone_eq {v r : alloc.vec.Vec Std.U32}
    (h : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok r) : r = v := by
  rw [clone_u32] at h; exact (Result.ok_injective h).symm

private theorem anyM_false' {α : Type} {p : α → Result Bool} {items : List α}
    (run : List.anyM p items = ok false) : ∀ x ∈ items, p x = ok false := by
  induction items with
  | nil => intro _ member; cases member
  | cons head rest ih =>
    simp only [List.anyM] at run
    obtain ⟨first, firstRun, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases first
    · intro x member
      rcases List.mem_cons.mp member with rfl | inside
      · exact firstRun
      · exact ih run x inside
    · cases Result.ok_injective run

theorem imm_eq_of_ne_false {a b : alloc.vec.Vec Std.U64} {r : Bool}
    (h : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU64 a b = ok r) (hr : ¬ r = true) :
    a.val = b.val := by
  simp only [alloc.vec.partial_eq.PartialEqVec.ne] at h
  split at h
  · rename_i lengths
    have hf : r = false := by cases r <;> simp_all
    subst hf
    have pairs := anyM_false' h
    change a.val.length = b.val.length at lengths
    apply List.ext_getElem lengths
    intro i left right
    have member : (a.val[i], b.val[i]) ∈ a.val.zip b.val := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
    have entry := pairs _ member
    generalize a.val[i] = x at entry
    generalize b.val[i] = y at entry
    simp_all [liftFun2]
    exact UScalar.eq_of_val_eq entry
  · cases Result.ok_injective h; exact absurd rfl hr

/-- **Rule 6, src half, `pair_barrier_args`.** A pair the walk accepts consumes exactly the next
barrier (cursors `+1`, every other field of the walk state unchanged, the arena only grown), and the
barrier's argument words represent the src operands with the literals and alive nodes of the barrier's
epoch. -/
theorem pair_barrier_args {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work'))
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos)
    (dom : ∀ u ∈ key.2.2.val, DefDominates f u pos) (rf : BeamcProofs.SsaSym.Ext.RawFlow f)
    (nr : ∀ u ∈ key.2.2.val, ¬ BeamcProofs.SsaSym.Ext.RawId f u) :
    absArena ar <+: absArena ar' ∧
      ps' = { ps with next_bar := ps'.next_bar, next_pair := ps'.next_pair } ∧
      ps'.next_bar.val = ps.next_bar.val + 1 ∧ ps'.next_pair.val = ps.next_pair.val + 1 ∧
      ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ res = bar.results ∧
        bar.op = key.1 ∧ bar.imm.val = key.2.1.val ∧
        ∀ (alive : alloc.vec.Vec Std.U32) (ls : certcheck_word.Lits),
          certcheck_mach.path_check.alive_at ps bar.epoch = ok alive →
          certcheck_mach.path_check.lits_at ps bar.epoch = ok ls →
          BarArgsDenote V ar' ps ls (alloc.vec.Vec.deref alive) bar.epoch entry regs key.2.2.val
            bar.args.val := by
  obtain ⟨kop, kimm, kvs⟩ := key
  unfold certcheck_mach.path_check.pair_barrier at h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  rename_i nbLt
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, hbarIdx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨blt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbarIdx
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  rename_i opEq
  obtain ⟨bimm, himm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i immNe
  obtain ⟨sa, hsa, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨al, hal, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i lenNe
  obtain ⟨⟨b1, ar1, work1⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i b1t
    obtain ⟨res', hres, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i5, hi5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i6, hi6, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    have i5v : i5.val = ps.next_bar.val + 1 := by
      have := UScalar.add_equiv ps.next_bar 1#usize; rw [hi5] at this; simp at this; omega
    have i6v : i6.val = ps.next_pair.val + 1 := by
      have := UScalar.add_equiv ps.next_pair 1#usize; rw [hi6] at this; simp at this; omega
    have hbar : ps.bars.val[ps.next_bar.val]? = some ps.bars.val[ps.next_bar.val] :=
      List.getElem?_eq_getElem blt
    have lenLe : kvs.val.length ≤ (ps.bars.val[ps.next_bar.val]).args.val.length := by
      have e : ¬ ((alloc.vec.Vec.len (ps.bars.val[ps.next_bar.val]).args != al) = true) := lenNe
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at e
      have e := congrArg (·.val) e
      have s := UScalar.add_equiv (alloc.vec.Vec.len kvs) sa
      rw [hal] at s
      simp [alloc.vec.Vec.len] at e s
      omega
    obtain ⟨fr, runs⟩ := bar_args_ok_runs hbar (b1t ▸ hb)
    obtain ⟨-, preEnd⟩ := fr_down fr nov bd
    refine ⟨preEnd, rfl, i5v, i6v, _, hbar, ?_, ?_, ?_, fun alive ls hal hls => ?_⟩
    · exact alloc_vec_clone_eq hres
    · exact UScalar.eq_of_val_eq (by simpa using opEq)
    · exact imm_eq_of_ne_false himm immNe
    · refine ⟨lenLe, ?_⟩
      intro i hv ha
      obtain ⟨hj, hja, a0, a1, w0, w1, f0, run, f1⟩ := runs i (by simpa [alloc.vec.Vec.deref] using hv)
      have f0end := (gt_arg_ok _ run).trans f1
      obtain ⟨nov0, pre0⟩ := fr_down f0end nov bd
      have bd0 : (absArena a0).length < NONE := Nat.lt_of_le_of_lt pre0.length_le bd
      obtain ⟨-, preA0⟩ := fr_down f0 nov0 bd0
      obtain ⟨n, hd, hw⟩ := arg_ok_sound run f1 nov bd (envDenote_prefix env preA0)
        (dom _ (by simp [alloc.vec.Vec.deref])) rf (nr _ (by simp [alloc.vec.Vec.deref]))
      exact ⟨n, by simpa [alloc.vec.Vec.deref] using hd, fun Ew ρ hv ws live le ms v hr => hw
        (fun alv' ls' ha hl => by
          obtain rfl := Result.ok_injective (hal.symm.trans ha)
          obtain rfl := Result.ok_injective (hls.symm.trans hl)
          exact ⟨ws, live⟩) le ms v (by simpa [alloc.vec.Vec.deref] using hr)⟩
  · cases Result.ok_injective h

end BeamcProofs.RouteB.Checker.Rule6Args
