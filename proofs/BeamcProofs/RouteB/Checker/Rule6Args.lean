import BeamcProofs.RouteB.Checker.OkStepSrc
import BeamcProofs.RouteB.Checker.U1Frame

/-!
# Rule 6, the src half of a barrier pair: bookkeeping and argument words (P1, `pair_barrier_args`)

`path_check.pair_barrier` consumes the next certificate pair when the src barrier row `key`
(`(op, imm, args)`) matches the next target barrier: the same step pair, `op`, `imm` and arity, and
every src operand expands (`arg_word`: `src_val`, then `vword_at` in the **barrier's** epoch
`bar.epoch`) to the barrier's argument word node. `vword_at` falls back to `alloc_word` only when
the requested epoch is the walk's own (`ps.epoch`); a recorded barrier's epoch never is (the target
walk records `Bar.epoch` before `finish_barrier`, whose success starts a new epoch, and the src
walk's `ps.epoch` is the target walk's final epoch), so here every argument word is `wexpand`'s.

`pair_barrier_args` states what the composition layer (LV) reads off an accepted pair:
* **the bookkeeping**: the consumed barrier, its result nodes, the two cursors, every other field
  of the walk state unchanged, the arena only grown;
* **`BarArgsDenote`**: in every coherent valuation of the barrier's epoch, each argument word of the
  barrier represents the value of its src operand.

`Ok` carrying over is not stated here: rule 6's `Ok` part is `ok_pair_exc` (lead 12-16 06:08).

Premises: `WexpandSoundThm` (B3, `WordRule.lean`), the one word-layer soundness fact used, and
the structural fact `BarsBeforeEnd` (every recorded barrier's epoch differs from the walk's), which
the composition layer (LV) supplies from the target walk.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.Rule6Args

open BeamcCore.CertCheck
open BeamcProofs.SsaSym BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena EnvDenote DefDominates ext_prefix src_val_sound envDenote_prefix clone_u32)
open BeamcProofs.Spec.FullMachine (RegFile)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.Sim (LaneRepr)
open BeamcProofs.RouteB.Checker.U1Frame (Fr GT gt_vword_at gt_src_val gt_arg_word)

/-- Every barrier the target walk recorded ran in an epoch other than the src walk's (`ps.epoch`, the
target walk's final epoch): `Bar.epoch` is read before `finish_barrier`, whose success starts a new
epoch, and epochs only grow. Supplied by the composition layer (LV) from the target walk. -/
def BarsBeforeEnd (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ b ∈ ps.bars.val, b.epoch ≠ ps.epoch

/-- **`W-ALLOC-SOUND`** (named premise; proved for a state by `ExitWords.alloc_word_sound` from
that state's exit memory): an accepted `alloc_word` of the state `ps`'s epoch, framed in the end
arena `ar'`, gives a word representing the node's value in `hv`. -/
def AllocWordSound (V : BeamcProofs.SsaSym.Env) (ps : certcheck_mach.path_check.P)
    (ρ : Nat → BitVec 64) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (hv : BeamcProofs.Sim.HeapView) : Prop :=
  ∀ (ar a1 : BeamcCore.Opt.ssa_sym.sym.Arena) (v w : Std.U32) (work work1 : Std.U64),
    certcheck_mach.path_check.alloc_word ar ps v 0#u32 work = ok (w, a1, work1) →
    w ≠ ssa_sym.sym.NONE → Fr a1 ar' →
    ∀ x, denote (absArena ar') V v.val = some x → LaneRepr hv (valLane x) (ρ w.val) x

/-- R1 (BARRIER-ALLOC): the walk's state as `bar_args_ok` reads a barrier's arguments, the
barrier's own epoch, allocation memory, heap top, `heap0` and room in place of the walk's. -/
abbrev barP (ps : certcheck_mach.path_check.P) (bar : certcheck_mach.path_check.Bar) :
    certcheck_mach.path_check.P :=
  { ps with epoch := bar.epoch, mem := bar.mem, heap := bar.heap, heap0 := bar.heap0, room := bar.room }

/-- **The argument words represent the src operands** in every coherent valuation of epoch `ep`
whose argument subgraphs are live (`LiveSub`, supplied by the composition layer from the barrier's
argument liveness). `lits` is the src walk's literal set at the pair (`ps.lits`, after the
`filter_lits` of earlier collecting barriers): the composition layer shows it true under the
barrier-epoch valuation `ρ`. `regs` is the src register file at the barrier row (`EnvDenote`); the
statement is about the operand's value when its register holds one, as `WexpandSound` is about
the node's value when it denotes one. -/
def BarArgsDenote (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (lits : certcheck_word.Lits) (ep : Std.U32)
    (entry : List BeamcCore.Opt.ssa.ValId) (regs : RegFile)
    (vs : List BeamcCore.Opt.ssa.ValId) (args : List Std.U32)
    (psB : certcheck_mach.path_check.P) : Prop :=
  vs.length = args.length ∧
  ∀ (Ew : WEnv) (ρ : Nat → BitVec 64), PathVal (wArena ar) Ew ρ → Ew.epoch = ep.val →
    ValSem f V ar Ew → LitsTrue ρ lits → AllocWordSound V psB ρ ar Ew.view →
    ∀ i (hv : i < vs.length) (ha : i < args.length), LiveSub Ew ar args[i] →
      ∀ v, regs (slot entry vs[i]) = some v → LaneRepr Ew.view (valLane v) (ρ args[i].val) v


/-! ## Proof -/

theorem fr_down {a b : BeamcCore.Opt.ssa_sym.sym.Arena} (h : Fr a b) (nov : b.overflow = false)
    (bd : (absArena b).length < NONE) : a.overflow = false ∧ absArena a <+: absArena b := by
  refine ⟨?_, h.2 nov bd⟩
  cases ha : a.overflow
  · rfl
  · rw [h.1 ha] at nov; cases nov

/-- One `vword_at` word, outside the walk's own epoch, represents the node's value (`wexpand`). -/
theorem vword_at_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {v ep w : Std.U32} {work work1 : Std.U64} (epNe : ep ≠ ps.epoch)
    (h : certcheck_mach.path_check.vword_at ar ps v ep work = ok (w, ar1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr ar1 ar') (nov : ar'.overflow = false)
    (bd : (absArena ar').length < NONE)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ep.val)
    (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits) (live : LiveSub Ew ar' w) :
    ∀ x, denote (absArena ar') V v.val = some x → LaneRepr Ew.view (valLane x) (ρ w.val) x := by
  unfold certcheck_mach.path_check.vword_at at h
  obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w0, arW, workW⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
    obtain ⟨novW, preW⟩ := fr_down fin nov bd
    exact wsound f V Ew ρ ar' ps.lits ep nov pv hep vsem lt _ ar v work _ _ _ hw ne
      (ext_prefix preW) novW live
  · first
    | (cases Result.ok_injective h; exact absurd rfl ne)
    | (split at h
       · rename_i heq; exact absurd heq epNe
       · cases Result.ok_injective h; exact absurd rfl ne)

/-- One argument word represents the operand's register value. -/
theorem arg_word_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {u ep w : Std.U32} {work work1 : Std.U64} (epNe : ep ≠ ps.epoch)
    (h : certcheck_mach.path_check.arg_word ar f ps u ep work = ok (w, ar1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr ar1 ar') (nov : ar'.overflow = false)
    (bd : (absArena ar').length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos) (dom : DefDominates f u pos)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ep.val)
    (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits) (live : LiveSub Ew ar' w) :
    ∀ x, regs (slot entry u) = some x → LaneRepr Ew.view (valLane x) (ρ w.val) x := by
  unfold certcheck_mach.path_check.arg_word at h
  obtain ⟨⟨vn, arA⟩, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact absurd rfl ne
  · rename_i vne
    have fA : Fr arA ar' := (gt_vword_at _ h).trans fin
    obtain ⟨novA, preA⟩ := fr_down fA nov bd
    have bdA : (absArena arA).length < NONE := Nat.lt_of_le_of_lt preA.length_le bd
    have vne' : vn.val ≠ NONE := fun e => vne (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
    obtain ⟨-, inA, den⟩ := src_val_sound hv novA bdA env dom vne'
    intro x hx
    apply vword_at_sound wsound epNe h ne fin nov bd pv hep vsem lt live x
    rw [denote_prefix V preA vn.val inA, den, hx]

/-- R1: one `vword_at` word in the state's own epoch represents the node's value: by
`wexpand`, or by `alloc_word` over the state (`AllocWordSound`). -/
theorem vword_at_own_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {v w : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.vword_at ar ps v ps.epoch work = ok (w, ar1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr ar1 ar') (nov : ar'.overflow = false)
    (bd : (absArena ar').length < NONE)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ps.epoch.val)
    (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits) (live : LiveSub Ew ar' w)
    (asound : AllocWordSound V ps ρ ar' Ew.view) :
    ∀ x, denote (absArena ar') V v.val = some x → LaneRepr Ew.view (valLane x) (ρ w.val) x := by
  unfold certcheck_mach.path_check.vword_at at h
  obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w0, arW, workW⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
    obtain ⟨novW, preW⟩ := fr_down fin nov bd
    exact wsound f V Ew ρ ar' ps.lits ps.epoch nov pv hep vsem lt _ ar v work _ _ _ hw ne
      (ext_prefix preW) novW live
  · split at h
    · exact asound _ _ _ _ _ _ h ne fin
    · rename_i hne; first | exact absurd rfl hne | exact absurd trivial hne | simp at hne

/-- R1: one argument word, read in the state's own epoch, represents the operand's register value. -/
theorem arg_word_own_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {u w : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.arg_word ar f ps u ps.epoch work = ok (w, ar1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr ar1 ar') (nov : ar'.overflow = false)
    (bd : (absArena ar').length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos) (dom : DefDominates f u pos)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ps.epoch.val)
    (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits) (live : LiveSub Ew ar' w)
    (asound : AllocWordSound V ps ρ ar' Ew.view) :
    ∀ x, regs (slot entry u) = some x → LaneRepr Ew.view (valLane x) (ρ w.val) x := by
  unfold certcheck_mach.path_check.arg_word at h
  obtain ⟨⟨vn, arA⟩, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact absurd rfl ne
  · rename_i vne
    have fA : Fr arA ar' := (gt_vword_at _ h).trans fin
    obtain ⟨novA, preA⟩ := fr_down fA nov bd
    have bdA : (absArena arA).length < NONE := Nat.lt_of_le_of_lt preA.length_le bd
    have vne' : vn.val ≠ NONE := fun e => vne (UScalar.eq_of_val_eq (by rw [e, BeamcProofs.SsaSym.Ext.none_val]))
    obtain ⟨-, inA, den⟩ := src_val_sound hv novA bdA env dom vne'
    intro x hx
    apply vword_at_own_sound wsound h ne fin nov bd pv hep vsem lt live asound x
    rw [denote_prefix V preA vn.val inA, den, hx]

/-- What one accepted argument of `bar_args_ok`'s loop leaves: the `arg_word` run that produced
argument `j`'s word, framed between the start arena and the current one. -/
def ArgRun (f : BeamcCore.Opt.ssa.SsaFunction) (ps : certcheck_mach.path_check.P)
    (vs : List BeamcCore.Opt.ssa.ValId) (args : List Std.U32) (ep : Std.U32)
    (ar a : BeamcCore.Opt.ssa_sym.sym.Arena) (j : Nat) : Prop :=
  ∃ (hj : j < vs.length) (ha : j < args.length) (a0 a1 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 w1 : Std.U64), Fr ar a0 ∧
    certcheck_mach.path_check.arg_word a0 f ps vs[j] ep w0 = ok (args[j], a1, w1) ∧
    args[j] ≠ ssa_sym.sym.NONE ∧ Fr a1 a

theorem ArgRun.mono {f ps vs args ep ar a b j} (h : ArgRun f ps vs args ep ar a j) (fr : Fr a b) :
    ArgRun f ps vs args ep ar b j := by
  obtain ⟨hj, ha, a0, a1, w0, w1, f0, run, ne, f1⟩ := h
  exact ⟨hj, ha, a0, a1, w0, w1, f0, run, ne, f1.trans fr⟩

/-- `bar_args_ok` answering `true`: every argument has its `arg_word` run in the barrier's
epoch, framed in the end arena. -/
theorem bar_args_ok_runs {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {vs : Slice BeamcCore.Opt.ssa.ValId} {work work' : Std.U64}
    {bar : certcheck_mach.path_check.Bar}
    (hbar : ps.bars.val[ps.next_bar.val]? = some bar)
    (lenEq : vs.val.length = bar.args.val.length)
    {ps' : certcheck_mach.path_check.P}
    (h : certcheck_mach.path_check.bar_args_ok ar f ps vs work = ok (true, ar', ps', work')) :
    Fr ar ar' ∧ ∀ j < vs.val.length, ArgRun f (barP ps bar) vs.val bar.args.val bar.epoch ar ar' j := by
  unfold certcheck_mach.path_check.bar_args_ok at h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
  have eb : ps.bars.val[ps.next_bar.val] = bar := by
    rw [List.getElem?_eq_getElem lt] at hbar; exact Option.some.inj hbar
  subst eb
  obtain ⟨sm, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨vm, hvm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have vmE : vm = (ps.bars.val[ps.next_bar.val]).mem := by
    have hc := BeamcProofs.SsaSym.Ext.clone_builtin_mem (ps.bars.val[ps.next_bar.val]).mem
    rw [hc] at hvm; exact (Result.ok_injective hvm).symm
  subst vmE
  obtain ⟨⟨ar1, w1, ok1⟩, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -, rfl⟩ := e
  unfold certcheck_mach.path_check.bar_args_ok_loop at hl
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × Bool × Std.Usize) =>
      Fr ar x.1 ∧ x.2.2.2.val ≤ vs.val.length ∧
      (x.2.2.1 = true → ∀ j < x.2.2.2.val,
        ArgRun f (barP ps (ps.bars.val[ps.next_bar.val])) vs.val (ps.bars.val[ps.next_bar.val]).args.val (ps.bars.val[ps.next_bar.val]).epoch ar x.1 j))
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × Bool) => y.2.2 = true →
      Fr ar y.1 ∧ ∀ j < vs.val.length,
        ArgRun f (barP ps (ps.bars.val[ps.next_bar.val])) vs.val (ps.bars.val[ps.next_bar.val]).args.val (ps.bars.val[ps.next_bar.val]).epoch ar y.1 j)
    ?_ ?_ _ _ ⟨Fr.refl _, Nat.zero_le _, fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩ hl rfl
  · rintro ⟨a, wk, ok1, i7⟩ x' ⟨fa, ile, runs⟩ step
    dsimp only at fa ile runs
    unfold certcheck_mach.path_check.bar_args_ok_loop.body at step
    dsimp only at step
    split at step
    · rename_i ilt
      split at step
      · rename_i hok
        obtain ⟨vi, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨w, a1, wk1⟩, harg, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        try simp only [uncurry_apply_pair] at step
        have fa1 : Fr a a1 := gt_arg_word _ harg
        obtain ⟨ok2, hok2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i9, hi9, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have i9v : i9.val = i7.val + 1 := by
          have := UScalar.add_equiv i7 1#usize; rw [hi9] at this; simp at this; omega
        have ilt' : i7.val < vs.val.length := by
          have : i7 < Slice.len vs := ilt; simpa [Slice.len] using this
        obtain ⟨_, viE⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hvi
        refine ⟨fa.trans fa1, by dsimp only; omega, fun hok2t j hj => ?_⟩
        dsimp only at hok2t hj
        split at hok2
        · rename_i wne
          obtain ⟨b, hb, hok2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok2
          obtain ⟨i10, hi10, hok2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok2
          obtain ⟨blt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
          obtain ⟨alt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi10
          have weq : w = (ps.bars.val[ps.next_bar.val]).args.val[i7.val] := by
            have := Result.ok_injective hok2; rw [hok2t] at this; simpa using this
          have hj' : j < i7.val + 1 := by omega
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with jl | rfl
          · exact (runs hok j jl).mono fa1
          · refine ⟨ilt', alt, a, a1, wk, wk1, fa, ?_, ?_, Fr.refl _⟩
            · rw [← weq, ← viE]; exact harg
            · rw [← weq]; intro e; rw [e] at wne; simp at wne
        · cases Result.ok_injective hok2; cases hok2t
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨a, wk, ok1, i7⟩ y ⟨fa, ile, runs⟩ step
    dsimp only at fa ile runs
    unfold certcheck_mach.path_check.bar_args_ok_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨vi, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨w, a1, wk1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        try simp only [uncurry_apply_pair] at step
        obtain ⟨ok2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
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
barrier's argument words represent the src operands in the barrier's epoch. -/
theorem pair_barrier_args {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {px : certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (wsound : WexpandSoundThm) (bars : BarsBeforeEnd ps)
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work'))
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : EnvDenote (absArena ar) V f entry ps regs pos)
    (dom : ∀ u ∈ key.2.2.val, DefDominates f u pos) :
    absArena ar <+: absArena ar' ∧
      ps' = { ps with next_bar := ps'.next_bar, next_pair := ps'.next_pair } ∧
      ps'.next_bar.val = ps.next_bar.val + 1 ∧ ps'.next_pair.val = ps.next_pair.val + 1 ∧
      ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ res = bar.results ∧
        bar.op = key.1 ∧ bar.imm.val = key.2.1.val ∧
        BarArgsDenote f V ar' ps.lits bar.epoch entry regs key.2.2.val bar.args.val (barP ps bar) := by
  obtain ⟨kop, kimm, kvs⟩ := key
  unfold certcheck_mach.path_check.pair_barrier at h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  rename_i nbLt
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, hbarIdx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨blt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbarIdx
  try simp only [uncurry_apply_pair] at h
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
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
  rename_i lenNe
  obtain ⟨⟨b1, ar1, psB, work1⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  have hpsB := BeamcProofs.SsaSym.Ext.bar_args_ok_ps hb
  rw [hpsB] at h
  split at h
  · rename_i b1t
    obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨hlt2, hb2E⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb2
    obtain ⟨res', hres, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [hb2E] at hres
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
    have lenEq : (alloc.vec.Vec.deref kvs).val.length = (ps.bars.val[ps.next_bar.val]).args.val.length := by
      have : ¬ ((alloc.vec.Vec.len (ps.bars.val[ps.next_bar.val]).args != alloc.vec.Vec.len kvs) = true) := lenNe
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
      have := congrArg (·.val) this
      simp [alloc.vec.Vec.len] at this
      simpa [alloc.vec.Vec.deref] using this.symm
    obtain ⟨fr, runs⟩ := bar_args_ok_runs hbar lenEq (b1t ▸ hb)
    obtain ⟨-, preEnd⟩ := fr_down fr nov bd
    refine ⟨preEnd, rfl, i5v, i6v, _, hbar, ?_, ?_, ?_, ?_⟩
    · first | exact alloc_vec_clone_eq hres | exact (alloc_vec_clone_eq hres).symm
    · exact UScalar.eq_of_val_eq (by simpa using opEq)
    · exact imm_eq_of_ne_false himm immNe
    · refine ⟨by simpa [alloc.vec.Vec.deref] using lenEq, ?_⟩
      intro Ew ρ pv hep vsem lt asound i hv ha live v hreg
      obtain ⟨hj, hja, a0, a1, w0, w1, f0, run, ne, f1⟩ := runs i (by simpa [alloc.vec.Vec.deref] using hv)
      have f0end := (gt_arg_word _ run).trans f1
      obtain ⟨nov0, pre0⟩ := fr_down f0end nov bd
      have bd0 : (absArena a0).length < NONE := Nat.lt_of_le_of_lt pre0.length_le bd
      obtain ⟨-, preA0⟩ := fr_down f0 nov0 bd0
      exact arg_word_own_sound wsound run ne f1 nov bd (envDenote_prefix env preA0)
        (dom _ (by first | exact List.getElem_mem hj | simpa [alloc.vec.Vec.deref] using List.getElem_mem hj)) pv hep vsem lt live asound v (by simpa [alloc.vec.Vec.deref] using hreg)
  · cases Result.ok_injective h

end BeamcProofs.RouteB.Checker.Rule6Args
