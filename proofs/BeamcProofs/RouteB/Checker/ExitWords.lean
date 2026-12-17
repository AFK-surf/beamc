import BeamcProofs.RouteB.Checker.Rule6Args

/-!
# Rule 10, the word layer of an exit (LV): `words_equal`, `exit_ok`, `raise_ok`

At a path's exit the src walk's terminator (`TermSym.Return vs` / `TailCall c vs`, or the src
`Raise class reason`) is compared with the target segment's end (`SegEnd.Return vals` /
`TailCall (Direct c) _ args` / `Raise c r`) by `words_equal`: for each operand, `vword` (the word
of the src node in the walk's **last** epoch, `ps.epoch`) must be the target's word node. This file
reads off an accepted comparison that every target word represents the src operand's value, in
any heap view `hv` above the epoch's view (`Ew.view.Le hv`: at the exit, the machine's
`heapView`, which also holds the epoch's own allocations).

`vword` in the last epoch is `wexpand`, else `alloc_word` (`W_ALLOC`). The two soundness facts
used are named premises:
* `WexpandSoundThm` (B3, `WordRule.lean`), as in rule 6;
* **`AllocWordSound`** (row `W-ALLOC-SOUND`, OPEN): an accepted `alloc_word` word represents the
  fresh tuple / cons in a view holding the epoch's writes. It needs the ALLOC region facts
  (`RULES.md` §ALLOC: `[heap0, heap0 + room)` apart from the old view) and the target's writes
  (`ps.mem`) as they are in memory at the exit; stated here against `hv`.

The conclusions are what `MachEv.Ends` / `ob.exit_final` consume: `exit_return_words` (every
returned word represents the src returned value), `exit_tail_words` (same callee, every argument
word represents its operand), `raise_words` (the class node is the immediate `class`, the reason
word represents the reason).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.ExitWords

open BeamcCore.CertCheck
open BeamcProofs.SsaSym BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena ext_prefix)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.Sim (LaneRepr HeapView FullRepr)
open BeamcProofs.RouteB.Checker.U1Frame (Fr GT gt_vword_at)
open BeamcProofs.RouteB.Checker.Rule6Args (fr_down)

/-- A representation survives any growth of the view, in every lane. -/
theorem laneRepr_mono {h h' : HeapView} (le : h.Le h') {t : BeamcCore.Opt.ssa.ValType}
    {w : BitVec 64} {v : BeamcProofs.Spec.FullVal} (r : LaneRepr h t w v) : LaneRepr h' t w v := by
  cases t <;> first | exact FullRepr.mono le r | exact r

/-- **`W-ALLOC-SOUND`** (named premise, OPEN): an accepted `alloc_word` of the last epoch, framed
in the end arena `ar'`, gives a word representing the node's value in `hv`. -/
def AllocWordSound (V : BeamcProofs.SsaSym.Env) (ps : certcheck_mach.path_check.P)
    (ρ : Nat → BitVec 64) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (hv : HeapView) : Prop :=
  ∀ (ar a1 : BeamcCore.Opt.ssa_sym.sym.Arena) (v w : Std.U32) (work work1 : Std.U64),
    certcheck_mach.path_check.alloc_word ar ps v 0#u32 work = ok (w, a1, work1) →
    w ≠ ssa_sym.sym.NONE → Fr a1 ar' →
    ∀ x, denote (absArena ar') V v.val = some x → LaneRepr hv (valLane x) (ρ w.val) x

/-- **One `vword` word of the last epoch represents the node's value** in `hv`. -/
theorem vword_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {v w : Std.U32} {work work1 : Std.U64}
    (h : certcheck_mach.path_check.vword ar ps v work = ok (w, ar1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) (fin : Fr ar1 ar') (nov : ar'.overflow = false)
    (bd : (absArena ar').length < NONE)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ)
    (hep : Ew.epoch = ps.epoch.val) (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits)
    (live : LiveSub Ew ar' w) {hv : HeapView} (vle : Ew.view.Le hv)
    (asound : AllocWordSound V ps ρ ar' hv) :
    ∀ x, denote (absArena ar') V v.val = some x → LaneRepr hv (valLane x) (ρ w.val) x := by
  unfold certcheck_mach.path_check.vword certcheck_mach.path_check.vword_at at h
  obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w0, arW, workW⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
    obtain ⟨novW, preW⟩ := fr_down fin nov bd
    intro x hx
    exact laneRepr_mono vle (wsound f V Ew ρ ar' ps.lits ps.epoch nov pv hep vsem lt _ ar v work _ _ _ hw ne
      (ext_prefix preW) novW live x hx)
  · split at h
    · exact asound _ _ _ _ _ _ h ne fin
    · rename_i hne; first | exact absurd rfl hne | exact absurd trivial hne | simp at hne

/-- What one accepted operand of `words_equal`'s loop leaves: the `vword` run that produced word
`j`, framed between the start arena and the current one. -/
def WordRun (ps : certcheck_mach.path_check.P) (vals words : List Std.U32)
    (ar a : BeamcCore.Opt.ssa_sym.sym.Arena) (j : Nat) : Prop :=
  ∃ (hj : j < vals.length) (hw : j < words.length) (a0 a1 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 w1 : Std.U64), Fr ar a0 ∧
    certcheck_mach.path_check.vword a0 ps vals[j] w0 = ok (words[j], a1, w1) ∧
    words[j] ≠ ssa_sym.sym.NONE ∧ Fr a1 a

theorem WordRun.mono {ps vals words ar a b j} (h : WordRun ps vals words ar a j) (fr : Fr a b) :
    WordRun ps vals words ar b j := by
  obtain ⟨hj, hw, a0, a1, w0, w1, f0, run, ne, f1⟩ := h
  exact ⟨hj, hw, a0, a1, w0, w1, f0, run, ne, f1.trans fr⟩

/-- `words_equal` answering `true`: the same length, and every word has its `vword` run, framed in
the end arena. -/
theorem words_equal_runs {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {vals words : Slice Std.U32} {work work' : Std.U64}
    (h : certcheck_mach.path_check.words_equal ar ps vals words work = ok (true, ar', work')) :
    Fr ar ar' ∧ vals.val.length = words.val.length ∧
      ∀ j < vals.val.length, WordRun ps vals.val words.val ar ar' j := by
  unfold certcheck_mach.path_check.words_equal certcheck_mach.path_check.words_equal_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × Bool × Std.Usize) =>
      Fr ar x.1 ∧ (x.2.2.1 = true → vals.val.length = words.val.length ∧
        x.2.2.2.val ≤ vals.val.length ∧ ∀ j < x.2.2.2.val, WordRun ps vals.val words.val ar x.1 j))
    (fun (y : Bool × BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64) => y.1 = true →
      Fr ar y.2.1 ∧ vals.val.length = words.val.length ∧
        ∀ j < vals.val.length, WordRun ps vals.val words.val ar y.2.1 j)
    ?_ ?_ _ _ ?init h rfl
  · rintro ⟨a, wk, ok1, i7⟩ x' ⟨fa, runs⟩ step
    dsimp only at fa runs
    unfold certcheck_mach.path_check.words_equal_loop.body at step
    dsimp only at step
    split at step
    · rename_i hok
      split at step
      · rename_i ilt
        obtain ⟨vi, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨w, a1, wk1⟩, hvw, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        try simp only [uncurry_apply_pair] at step
        have fa1 : Fr a a1 := gt_vword_at _ hvw
        obtain ⟨ok2, hok2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i9, hi9, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have i9v : i9.val = i7.val + 1 := by
          have := UScalar.add_equiv i7 1#usize; rw [hi9] at this; simp at this; omega
        have ilt' : i7.val < vals.val.length := by
          have : i7 < Slice.len vals := ilt; simpa [Slice.len] using this
        obtain ⟨_, viE⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hvi
        obtain ⟨lenEq, -, runs⟩ := runs hok
        refine ⟨fa.trans fa1, fun hok2t => ⟨lenEq, by dsimp only; omega, fun j hj => ?_⟩⟩
        dsimp only at hok2t hj
        split at hok2
        · rename_i wne
          obtain ⟨i10, hi10, hok2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok2
          obtain ⟨wlt, wE⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi10
          have weq : w = words.val[i7.val] := by
            have := Result.ok_injective hok2; rw [hok2t] at this
            have := of_decide_eq_true this; rw [this, wE]
          have hj' : j < i7.val + 1 := by omega
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with jl | rfl
          · exact (runs j jl).mono fa1
          · refine ⟨ilt', wlt, a, a1, wk, wk1, fa, ?_, ?_, Fr.refl _⟩
            · rw [← weq, ← viE]; exact hvw
            · rw [← weq]; intro e; rw [e] at wne; simp at wne
        · cases Result.ok_injective hok2; cases hok2t
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨a, wk, ok1, i7⟩ y ⟨fa, runs⟩ step
    dsimp only at fa runs
    unfold certcheck_mach.path_check.words_equal_loop.body at step
    dsimp only at step
    split at step
    · rename_i hok
      split at step
      · obtain ⟨vi, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨w, a1, wk1⟩, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        try simp only [uncurry_apply_pair] at step
        obtain ⟨ok2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i9, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i ige
        cases Result.ok_injective step
        intro t
        obtain ⟨lenEq, -, runs⟩ := runs hok
        have : vals.val.length ≤ i7.val := by
          have : ¬ (i7 < Slice.len vals) := ige; simp [Slice.len] at this; omega
        exact ⟨fa, lenEq, fun j hj => runs j (by omega)⟩
    · cases Result.ok_injective step
      intro t; simp_all
  case init =>
    refine ⟨Fr.refl _, fun t => ⟨?_, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
    have h1 := of_decide_eq_true t
    have h2 := congrArg (fun x : Std.Usize => x.val) h1
    simpa [Slice.len] using h2

/-- **Every compared word represents its src node's value** (in `hv`), given each word's subgraph
live in the epoch's valuation. -/
def WordsRepr (V : BeamcProofs.SsaSym.Env) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ρ : Nat → BitVec 64) (hv : HeapView) (vals words : List Std.U32) : Prop :=
  vals.length = words.length ∧
  ∀ j (hj : j < vals.length) (hw : j < words.length), ∀ x,
    denote (absArena ar') V vals[j].val = some x → LaneRepr hv (valLane x) (ρ words[j].val) x

theorem words_equal_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {vals words : Slice Std.U32} {work work' : Std.U64}
    (h : certcheck_mach.path_check.words_equal ar ps vals words work = ok (true, ar', work'))
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ)
    (hep : Ew.epoch = ps.epoch.val) (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits)
    (live : ∀ w ∈ words.val, LiveSub Ew ar' w) {hv : HeapView} (vle : Ew.view.Le hv)
    (asound : AllocWordSound V ps ρ ar' hv) :
    WordsRepr V ar' ρ hv vals.val words.val := by
  obtain ⟨-, lenEq, runs⟩ := words_equal_runs h
  refine ⟨lenEq, fun j hj hw x hx => ?_⟩
  obtain ⟨hj', hw', a0, a1, w0, w1, f0, run, ne, f1⟩ := runs j hj
  exact vword_sound wsound run ne f1 nov bd pv hep vsem lt (live _ (List.getElem_mem hw)) vle
    asound x hx

/-- The comparisons `exit_ok` / `raise_ok` make, with the words they compare. -/
inductive ExitMatch (V : BeamcProofs.SsaSym.Env) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ρ : Nat → BitVec 64) (hv : HeapView) :
    ssa_sym.ssa.TermSym → opt_verify.seg.SegEnd → Prop
  | ret {vs vals} : WordsRepr V ar' ρ hv vs.val vals.val →
      ExitMatch V ar' ρ hv (.Return vs) (.Return vals)
  | tail {c vs k args} : WordsRepr V ar' ρ hv vs.val args.val →
      ExitMatch V ar' ρ hv (.TailCall c vs) (.TailCall (.Direct c) k args)
  | unreachable : ExitMatch V ar' ρ hv .Unreachable .Unreachable

theorem valid_ne_end' : opt_verify.VALID ≠ certcheck.CC_END := by
  unfold opt_verify.VALID certcheck.CC_END; decide

/-- The words `exit_ok` compared, read off an accepted run: `Return` against `Return`, a direct
`TailCall` against a `TailCall` to the same callee, or `Unreachable` against `Unreachable`. -/
inductive ExitRun (ps : certcheck_mach.path_check.P) (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena) :
    ssa_sym.ssa.TermSym → opt_verify.seg.SegEnd → Prop
  | ret {vs vals work work'} :
      certcheck_mach.path_check.words_equal ar ps (alloc.vec.Vec.deref vs) (alloc.vec.Vec.deref vals) work
        = ok (true, ar', work') → ExitRun ps ar ar' (.Return vs) (.Return vals)
  | tail {c vs k args work work'} :
      certcheck_mach.path_check.words_equal ar ps (alloc.vec.Vec.deref vs) (alloc.vec.Vec.deref args) work
        = ok (true, ar', work') → ExitRun ps ar ar' (.TailCall c vs) (.TailCall (.Direct c) k args)
  | unreachable : ar' = ar → ExitRun ps ar ar' .Unreachable .Unreachable

/-- **`exit_ok` answering `VALID`** is one of the three matches. -/
theorem exit_ok_run {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {src : ssa_sym.ssa.TermSym} {tgt : opt_verify.seg.SegEnd} {work work' : Std.U64}
    (h : certcheck_mach.path_check.exit_ok ar ps src tgt work = ok (opt_verify.VALID, ar', work')) :
    ExitRun ps ar ar' src tgt := by
  unfold certcheck_mach.path_check.exit_ok at h
  obtain ⟨⟨ar1, w1, ok1⟩, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  have hok : ok1 = true ∧ ar1 = ar' := by
    split at h
    · cases Result.ok_injective h; exact ⟨by assumption, rfl⟩
    · have := congrArg Prod.fst (Result.ok_injective h); exact absurd this.symm valid_ne_end'
  obtain ⟨rfl, rfl⟩ := hok
  cases src
  case Return vs =>
    cases tgt <;> simp only at hm
    case Return vals =>
      obtain ⟨⟨ok2, ar2, wk2⟩, hw, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
      cases Result.ok_injective hm
      exact .ret hw
    all_goals (cases Result.ok_injective hm)
  case TailCall callee vs =>
    cases tgt <;> simp only at hm
    case TailCall c k args =>
      cases c <;> simp only at hm
      case Direct c1 =>
        split at hm
        · rename_i hc
          subst hc
          obtain ⟨⟨ok2, ar2, wk2⟩, hw, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
          cases Result.ok_injective hm
          exact .tail hw
        · cases Result.ok_injective hm
      all_goals (cases Result.ok_injective hm)
    all_goals (cases Result.ok_injective hm)
  case Unreachable =>
    obtain ⟨b, hb, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
    cases Result.ok_injective hm
    cases tgt <;> simp only at hb <;> first | exact .unreachable rfl | cases Result.ok_injective hb | simp at hb
  all_goals (cases Result.ok_injective hm)

/-- **Rule 10's word layer**: an accepted exit's target words represent the src operands' values
in `hv`. -/
theorem exit_ok_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {src : ssa_sym.ssa.TermSym} {tgt : opt_verify.seg.SegEnd} {work work' : Std.U64}
    (h : certcheck_mach.path_check.exit_ok ar ps src tgt work = ok (opt_verify.VALID, ar', work'))
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ)
    (hep : Ew.epoch = ps.epoch.val) (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits)
    (live : ∀ w, LiveSub Ew ar' w) {hv : HeapView} (vle : Ew.view.Le hv)
    (asound : AllocWordSound V ps ρ ar' hv) :
    ExitMatch V ar' ρ hv src tgt := by
  cases exit_ok_run h with
  | ret hw => exact .ret (by simpa [alloc.vec.Vec.deref] using words_equal_sound wsound hw nov bd pv hep vsem lt (fun w _ => live w) vle asound)
  | tail hw => exact .tail (by simpa [alloc.vec.Vec.deref] using words_equal_sound wsound hw nov bd pv hep vsem lt (fun w _ => live w) vle asound)
  | unreachable _ => exact .unreachable

/-- What an accepted `raise_ok` compared: the target ends in `Raise c r`, `c` is the immediate node
of the src class, and the reason's word is `r`. -/
def RaiseRun (ps : certcheck_mach.path_check.P) (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    («class» : Std.U64) (reason : Std.U32) (tgt : opt_verify.seg.SegEnd) : Prop :=
  ∃ (c r : Std.U32) (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (s s1 : Slice Std.U32) (w w' : Std.U64),
    tgt = .Raise c r ∧ ssa_sym.sym.Arena.imm ar «class» = ok (c, ar2) ∧
    s.val = [reason] ∧ s1.val = [r] ∧
    certcheck_mach.path_check.words_equal ar2 ps s s1 w = ok (true, ar', w')

theorem raise_ok_run {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {«class» : Std.U64} {reason : Std.U32} {tgt : opt_verify.seg.SegEnd} {work work' : Std.U64}
    (h : certcheck_mach.path_check.raise_ok ar ps «class» reason tgt work =
      ok (opt_verify.VALID, ar', work')) :
    RaiseRun ps ar ar' «class» reason tgt := by
  unfold certcheck_mach.path_check.raise_ok at h
  obtain ⟨⟨ar1, w1, ok1⟩, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  have hok : ok1 = true ∧ ar1 = ar' := by
    split at h
    · cases Result.ok_injective h; exact ⟨by assumption, rfl⟩
    · have := congrArg Prod.fst (Result.ok_injective h); exact absurd this.symm valid_ne_end'
  obtain ⟨rfl, rfl⟩ := hok
  cases tgt
  case Raise c r =>
    obtain ⟨⟨k, ar2⟩, hk, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
    try simp only [uncurry_apply_pair] at hm
    split at hm
    · rename_i hc
      subst hc
      obtain ⟨s, hs, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
      obtain ⟨s1, hs1, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
      obtain ⟨⟨ok2, ar3, wk2⟩, hw, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
      cases Result.ok_injective hm
      refine ⟨c, r, ar2, s, s1, work, w1, rfl, hk, ?_, ?_, hw⟩
      · simp only [lift, Array.to_slice, Array.make] at hs
        cases Result.ok_injective hs; rfl
      · simp only [lift, Array.to_slice, Array.make] at hs1
        cases Result.ok_injective hs1; rfl
    · cases Result.ok_injective hm
  all_goals (cases Result.ok_injective hm)

/-- **Rule 10's raise half**: an accepted `Raise` has the src class as its immediate class node and
a reason word representing the src reason's value in `hv`. -/
theorem raise_ok_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {«class» : Std.U64} {reason : Std.U32} {tgt : opt_verify.seg.SegEnd} {work work' : Std.U64}
    (h : certcheck_mach.path_check.raise_ok ar ps «class» reason tgt work =
      ok (opt_verify.VALID, ar', work'))
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') Ew ρ)
    (hep : Ew.epoch = ps.epoch.val) (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits)
    (live : ∀ w, LiveSub Ew ar' w) {hv : HeapView} (vle : Ew.view.Le hv)
    (asound : AllocWordSound V ps ρ ar' hv) :
    ∃ c r ar2, tgt = .Raise c r ∧ ssa_sym.sym.Arena.imm ar «class» = ok (c, ar2) ∧
      ∀ x, denote (absArena ar') V reason.val = some x → LaneRepr hv (valLane x) (ρ r.val) x := by
  obtain ⟨c, r, ar2, s, s1, w, w', rfl, hk, hs, hs1, hw⟩ := raise_ok_run h
  have wr := words_equal_sound wsound hw nov bd pv hep vsem lt (fun w _ => live w) vle asound
  refine ⟨c, r, ar2, rfl, hk, fun x hx => ?_⟩
  obtain ⟨-, rep⟩ := wr
  have := rep 0 (by simp [hs]) (by simp [hs1]) x (by simpa [hs] using hx)
  simpa [hs1] using this

/-! ## `W-ALLOC-SOUND` (R3): `AllocWordSound` from the exit state

`alloc_word` (R3, W_ALLOC-ROOM) accepts a fresh tuple / cons only when its object `[a, a+size)`
lies in this epoch's `[heap0, heap0 + room)` (`P.heap0` / `P.room`, the epoch's `Gc` step) and
below the final heap top `P.heap`, on one base; `alloc_at` checks that every word of the object is
written exactly once in `ps.mem` with the wanted value and that every later write elsewhere is on
the same base and disjoint (offset arithmetic, `disjoint`). `alloc_word_sound` turns that into
`AllocWordSound` given the exit memory over the region (`AllocExitMem`, LV from `HoldsM.mem` /
`HoldsM.regs` and P3's `heapPrem_gcAlloc`) and the liveness of the written values (`MemLive`). -/

/-- **(b)** On the epoch's `ALLOC` region below the final heap top, `hv` reads the exit memory: the
epoch's entry memory `M0` with the epoch's writes `ps.mem` in order (`MachInv.applyWrites`). With
room, `heap0` is 8-aligned and the region does not wrap. -/
def AllocExitMem (ps : certcheck_mach.path_check.P) (ρ : Nat → BitVec 64) (hv : HeapView) :
    Prop :=
  ps.heap0 ≠ ssa_sym.sym.NONE → 0 < ps.room.val →
    (ρ ps.heap0.val).toNat % 8 = 0 ∧
    (ρ ps.heap0.val).toNat + ps.room.val.toNat ≤ 2 ^ 64 ∧
    ∃ M0 : BeamcProofs.Sim.Memory, ∀ a : Nat, a % 8 = 0 →
      (ρ ps.heap0.val).toNat ≤ a → a + 8 ≤ (ρ ps.heap0.val).toNat + ps.room.val.toNat →
      a + 8 ≤ (ρ ps.heap.val).toNat →
      hv.stable a =
        BeamcProofs.Sim.Memory.words
          (BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ M0 ps.mem.val) a

/-- **(a')** Every value the epoch wrote has a live subgraph (`PathVal.value` speaks about the
fields `alloc_at` compares with the object's words). -/
def MemLive (Ew : WEnv) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ e ∈ ps.mem.val, LiveSub Ew ar' e.2.2

/-- **`W-ALLOC-SOUND`** (R3; statement 12-17, proof due 15:00). -/
theorem alloc_word_sound (wsound : WexpandSoundThm)
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {Ew : WEnv} {ρ : Nat → BitVec 64} {hv : HeapView}
    (nov : ar'.overflow = false) (bd : (absArena ar').length < NONE)
    (pv : PathVal (wArena ar') Ew ρ) (hep : Ew.epoch = ps.epoch.val)
    (vsem : ValSem f V ar' Ew) (lt : LitsTrue ρ ps.lits)
    (llive : LitsLive Ew ar' ps.lits) (mlive : MemLive Ew ar' ps)
    (vle : Ew.view.Le hv) (mem : AllocExitMem ps ρ hv) :
    AllocWordSound V ps ρ ar' hv := by
  sorry

end BeamcProofs.RouteB.Checker.ExitWords
