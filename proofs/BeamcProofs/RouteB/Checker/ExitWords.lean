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
      a + 8 ≤ (ρ ps.heap0.val).toNat + (ρ ps.heap.val - ρ ps.heap0.val).toNat →
      hv.stable a =
        BeamcProofs.Sim.Memory.words
          (BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ M0 ps.mem.val) a

/-- **(a')** Every value the epoch wrote has a live subgraph (`PathVal.value` speaks about the
fields `alloc_at` compares with the object's words). -/
def MemLive (Ew : WEnv) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ e ∈ ps.mem.val, LiveSub Ew ar' e.2.2

/-! ### Proof structure (R3, 12-17): L1 memory, L2 region, L3 representation -/

/-- **L1a** (what `alloc_at`'s accepted loops give, on a valuation `ρ`): word `k` of the object at
`A k = ρ h + o + 8k` has a write in `ps.mem` of the node `want[k]` at an address valued `A k`, and
every later write is byte-apart from it. -/
def AllocAtOk (ρ : Nat → BitVec 64) (ps : certcheck_mach.path_check.P) (h : Std.U32) (o : Std.I64)
    (want : List Std.U32) : Prop :=
  ∀ k (hk : k < want.length), ∃ pre x post,
    ps.mem.val = pre ++ x :: post ∧ x.2.2 = want[k] ∧
    ρ x.1.val = ρ h.val + (o.bv + BitVec.ofNat 64 (8 * k)) ∧
    ∀ y ∈ post, 8 ≤ (ρ h.val + (o.bv + BitVec.ofNat 64 (8 * k)) - ρ y.1.val).toNat ∧
      8 ≤ (ρ y.1.val - (ρ h.val + (o.bv + BitVec.ofNat 64 (8 * k)))).toNat

/-- `alloc_at`'s last loop: `true` only if every `seen[j]`, `k ≤ j < n`, is `true`. -/
theorem aa_loop2 {n : Std.Usize} {seen : alloc.vec.Vec Bool} {ok1 : Bool} {k : Std.Usize}
    (h : certcheck_mach.path_check.alloc_at_loop2 n seen ok1 k = ok true) (hok : ok1 = true) :
    ∀ j, k.val ≤ j → j < n.val → seen.val[j]? = some true := by
  unfold certcheck_mach.path_check.alloc_at_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Bool × Std.Usize) => k.val ≤ x.2.val ∧
      (x.1 = true → ∀ j, k.val ≤ j → j < x.2.val → j < n.val → seen.val[j]? = some true))
    (fun (y : Bool) => y = true → ∀ j, k.val ≤ j → j < n.val → seen.val[j]? = some true)
    ?_ ?_ _ _ ⟨le_refl _, fun _ j h1 h2 _ => by dsimp only at h2; omega⟩ h rfl
  · rintro ⟨okc, kc⟩ x' ⟨hk, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop2.body at step
    dsimp only at step hk inv
    split at step
    · rename_i hlt
      split at step
      · rename_i hokc
        obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨k1, hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have k1v : k1.val = kc.val + 1 := by
          have := UScalar.add_equiv kc 1#usize; rw [hk1] at this; simp at this; omega
        obtain ⟨blt, bE⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
        refine ⟨by dsimp only; omega, fun hb1 j h1 h2 h3 => ?_⟩
        dsimp only at hb1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp (k1v ▸ h2) with jl | rfl
        · exact inv hokc j h1 jl h3
        · rw [List.getElem?_eq_getElem blt, ← bE, hb1]
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨okc, kc⟩ y ⟨hk, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop2.body at step
    dsimp only at step hk inv
    split at step
    · split at step
      · obtain ⟨b, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨k1, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have := Result.ok_injective step; cases this
      · cases Result.ok_injective step; intro hy; simp_all
    · rename_i hge
      cases Result.ok_injective step
      intro hy j h1 h2
      have hn : n.val ≤ kc.val := by
        have : ¬ (kc < n) := hge
        scalar_tac
      exact inv hy j h1 (by omega) h2

theorem arena_get_mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (pre : ar.nodes.val <+: ar'.nodes.val) {x : Std.U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ssa_sym.sym.Arena.get ar x = ok n) : ssa_sym.sym.Arena.get ar' x = ok n := by
  have h1 := BeamcProofs.CertCheck.ArenaFacts.get_ok h
  have h2 := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre h1
  unfold ssa_sym.sym.Arena.get at h ⊢
  obtain ⟨i, hi, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hiv : i.val = x.val := by
    have e := Result.ok_injective hi
    rw [← e]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  refine (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨i, hi, ?_⟩
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  simp [hiv, h2]

theorem base_off_mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (pre : ar.nodes.val <+: ar'.nodes.val) {a : Std.U32} {r : Std.U32 × Std.I64}
    (h : certcheck_mach.base_off ar a = ok r) : certcheck_mach.base_off ar' a = ok r := by
  unfold certcheck_mach.base_off at h ⊢
  obtain ⟨n, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  refine (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨n, arena_get_mono pre hn, ?_⟩
  cases n <;> first
    | exact h
    | (obtain ⟨n1, hn1, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
       exact (BeamcProofs.Ssa.bind_eq_ok _ _ _).mpr ⟨n1, arena_get_mono pre hn1, h'⟩)

/-- A write `x` lands in the object `[h + o, h + o + size)` as `alloc_at` tests it (base `h`,
`0 < off + w` saturating, `off < size`, `off = off0 - o` wrapping). -/
def InR (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (h : Std.U32) (o size : Std.I64)
    (x : Std.U32 × Std.U8 × Std.U32) : Prop :=
  ∃ off0 : Std.I64, certcheck_mach.base_off ar x.1 = ok (h, off0) ∧
    0#i64 < core.num.I64.saturating_add (core.num.I64.wrapping_sub off0 o) (UScalar.hcast .I64 x.2.1) ∧
    core.num.I64.wrapping_sub off0 o < size

/-- `alloc_at`'s first loop: the result is at most `first` and at most every in-object write's
index from `i` on. -/
theorem aa_loop0 {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {v : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)}
    {h : Std.U32} {o size : Std.I64} {first i res : Std.Usize}
    (hr : certcheck_mach.path_check.alloc_at_loop0 ar v h o size first i = ok res) :
    res.val ≤ first.val ∧ ∀ j (hj : j < v.val.length), i.val ≤ j → InR ar h o size v.val[j] →
      res.val ≤ j := by
  unfold certcheck_mach.path_check.alloc_at_loop0 at hr
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Std.Usize × Std.Usize) => x.1.val ≤ first.val ∧ i.val ≤ x.2.val ∧
      ∀ j (hj : j < v.val.length), i.val ≤ j → j < x.2.val → InR ar h o size v.val[j] → x.1.val ≤ j)
    (fun (y : Std.Usize) => y.val ≤ first.val ∧ ∀ j (hj : j < v.val.length), i.val ≤ j →
      InR ar h o size v.val[j] → y.val ≤ j)
    ?_ ?_ _ _ ⟨le_refl _, le_refl _, fun j _ h1 h2 _ => by dsimp only at h2; omega⟩ hr
  · rintro ⟨f1, i1⟩ x' ⟨hf, hi, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop0.body at step
    dsimp only at step hf hi inv
    split at step
    · rename_i hlt
      obtain ⟨⟨a, w, val⟩, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨b, off0⟩, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨off, hoff, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨f2, hf2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨xlt, xE⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      have i2v : i2.val = i1.val + 1 := by
        have := UScalar.add_equiv i1 1#usize; rw [hi2] at this; simp at this; omega
      have offE : off = core.num.I64.wrapping_sub off0 o := (Result.ok_injective hoff).symm
      -- f2 = min(f1, i1) when the write is in the object, else f1
      have hf2' : f2.val ≤ f1.val ∧ (InR ar h o size (a, w, val) → f2.val ≤ i1.val) := by
        by_cases hbh : b = h
        · subst hbh
          rw [if_pos rfl] at hf2
          obtain ⟨i3, hi3, hf2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf2
          obtain ⟨i4, hi4, hf2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf2
          have i3E : i3 = UScalar.hcast .I64 w := (Result.ok_injective hi3).symm
          have i4E : i4 = core.num.I64.saturating_add off i3 := (Result.ok_injective hi4).symm
          split_ifs at hf2 with hp hs hl
          · cases Result.ok_injective hf2; exact ⟨by scalar_tac, fun _ => le_refl _⟩
          · cases Result.ok_injective hf2; exact ⟨le_refl _, fun _ => by scalar_tac⟩
          · cases Result.ok_injective hf2
            refine ⟨le_refl _, fun ⟨o0, hb0, _, hlt0⟩ => ?_⟩
            rw [hb] at hb0
            have e := Result.ok_injective hb0
            simp only [Prod.mk.injEq] at e
            obtain ⟨-, rfl⟩ := e
            exact absurd (offE ▸ hlt0) hs
          · cases Result.ok_injective hf2
            refine ⟨le_refl _, fun ⟨o0, hb0, hp0, _⟩ => ?_⟩
            rw [hb] at hb0
            have e := Result.ok_injective hb0
            simp only [Prod.mk.injEq] at e
            obtain ⟨-, rfl⟩ := e
            exact absurd (i4E ▸ i3E ▸ offE ▸ hp0) hp
        · rw [if_neg hbh] at hf2
          cases Result.ok_injective hf2
          refine ⟨le_refl _, fun ⟨o0, hb0, _, _⟩ => ?_⟩
          rw [hb] at hb0
          have e := Result.ok_injective hb0
          simp only [Prod.mk.injEq] at e
          exact absurd e.1 hbh
      refine ⟨by dsimp only; omega, by dsimp only; omega, fun j hj h1 h2 hin => ?_⟩
      dsimp only at h2 ⊢
      rw [i2v] at h2
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with jl | rfl
      · exact le_trans hf2'.1 (inv j hj h1 jl hin)
      · have hxj : v.val[i1.val] = (a, w, val) := by
          rw [← xE]
        exact hf2'.2 (hxj ▸ hin)
    · cases Result.ok_injective step
  · rintro ⟨f1, i1⟩ y ⟨hf, hi, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop0.body at step
    dsimp only at step hf hi inv
    split at step
    · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have := Result.ok_injective step; cases this
    · rename_i hge
      cases Result.ok_injective step
      refine ⟨hf, fun j hj h1 hin => inv j hj h1 ?_ hin⟩
      have : ¬ (i1 < alloc.vec.Vec.len v) := hge
      have : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
      scalar_tac

/-- Two words `d` apart, `8 ≤ |d| ≤ 2^64 - 8`, are byte-apart both ways. -/
theorem apart_of_int {x y : BitVec 64} {d : Int} (hd : x - y = BitVec.ofInt 64 d)
    (h1 : 8 ≤ d ∨ d ≤ -8) (h2 : -(2^64 - 8 : Int) ≤ d) (h3 : d ≤ 2^64 - 8) :
    8 ≤ (x - y).toNat ∧ 8 ≤ (y - x).toNat := by
  have hyx : y - x = -(x - y) := by
    first
      | exact (BitVec.neg_sub x y).symm
      | bv_omega
  rw [hyx, hd]
  constructor
  · rw [BitVec.toNat_ofInt]; omega
  · rw [BitVec.toNat_neg, BitVec.toNat_ofInt]; omega

/-- The offset form of two addresses on one base. -/
theorem word_diff (r q : BitVec 64) (off : Std.I64) (k : Nat) :
    (r + (q + off.bv)) - (r + (q + BitVec.ofNat 64 (8 * k))) = BitVec.ofInt 64 (off.val - 8 * k) := by
  have e1 : (r + (q + off.bv)) - (r + (q + BitVec.ofNat 64 (8 * k))) = off.bv - BitVec.ofNat 64 (8 * k) := by
    first
      | bv_omega
      | (simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]; ac_rfl)
  rw [e1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hv : off.val = off.bv.toInt := rfl
  rw [hv, BitVec.toInt_eq_toNat_cond]
  have := off.bv.isLt
  split <;> omega

/-- `AddrVal` on a prefix of an arena the sum valuation covers. -/
theorem addrVal_of_sum {ρ : Nat → BitVec 64} {T ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (hv : BeamcProofs.CertCheck.AddSound.SumVal ρ T) (pre : ar.nodes.val <+: T.nodes.val) :
    BeamcProofs.CertCheck.MemReadSem.AddrVal (fun x => ρ x.val) ar where
  add i b k c hi hk := by
    have h1 := hv.add i.val b k (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi)
    have h2 := hv.imm k.val c (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk)
    show ρ i.val = ρ b.val + c.bv
    rw [h1, h2]
  sub i b k c hi hk := by
    have h1 := hv.sub i.val b k (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi)
    have h2 := hv.imm k.val c (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk)
    show ρ i.val = ρ b.val - c.bv
    rw [h1, h2]

theorem ovf_false_of {a b : Bool} (m : a = true → b = true) (hb : b = false) : a = false := by
  cases a <;> simp_all

/-- `saturating_add` at most `0` means the exact sum is at most `0`. -/
theorem sat_add_nonpos {x y : Std.I64} (h : (core.num.I64.saturating_add x y).val ≤ 0) :
    x.val + y.val ≤ 0 := by
  have hx := x.hmin; have hx' := x.hmax; have hy := y.hmin; have hy' := y.hmax
  revert h
  simp only [core.num.I64.saturating_add, IScalar.saturating_add, IScalar.val, BitVec.toInt_ofInt]
  simp only [IScalar.min, IScalar.max, IScalarTy.numBits] at *
  intro h
  by_contra hc
  rw [Int.bmod_def] at h
  split at h <;> omega

/-- The word address `h + o + 8k` of the object's word `k`. -/
abbrev wk (ρ : Nat → BitVec 64) (h : Std.U32) (o : Std.I64) (k : Nat) : BitVec 64 :=
  ρ h.val + (o.bv + BitVec.ofNat 64 (8 * k))

/-- `alloc_at`'s inner loop: a `true` gives every object word `k ≥ k0` byte-apart from the write. -/
theorem aa_inner {ρ : Nat → BitVec 64} {h a : Std.U32} {o : Std.I64} {n : Std.Usize} {w : Std.U8}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ok0 : Bool} {k0 : Std.Usize}
    {okr : Bool}
    (hr : certcheck_mach.path_check.alloc_at_loop1_loop0 ar h o n ok0 a w k0 = ok (ar', okr)) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) ∧
    (okr = true → ∀ T, BeamcProofs.CertCheck.AddSound.SumVal ρ T → ar'.nodes.val <+: T.nodes.val →
      ar'.overflow = false → ∀ k, k0.val ≤ k → k < n.val →
        BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wk ρ h o k) 8) := by
  unfold certcheck_mach.path_check.alloc_at_loop1_loop0 at hr
  have Q := BeamcProofs.Opt.Escape.loop_success _
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × Bool × Std.Usize) =>
      ar.nodes.val <+: x.1.nodes.val ∧ (ar.overflow = true → x.1.overflow = true) ∧
      k0.val ≤ x.2.2.val ∧
      (x.2.1 = true → ∀ T, BeamcProofs.CertCheck.AddSound.SumVal ρ T → x.1.nodes.val <+: T.nodes.val →
        x.1.overflow = false → ∀ k, k0.val ≤ k → k < x.2.2.val → k < n.val →
          BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wk ρ h o k) 8))
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × Bool) =>
      ar.nodes.val <+: y.1.nodes.val ∧ (ar.overflow = true → y.1.overflow = true) ∧
      (y.2 = true → ∀ T, BeamcProofs.CertCheck.AddSound.SumVal ρ T → y.1.nodes.val <+: T.nodes.val →
        y.1.overflow = false → ∀ k, k0.val ≤ k → k < n.val →
          BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ a.val) w.val (wk ρ h o k) 8))
    ?_ ?_ _ _ ⟨List.prefix_refl _, id, le_refl _, fun _ T _ _ _ k h1 h2 _ => by dsimp only at h2; omega⟩ hr
  · exact Q
  · rintro ⟨arc, okc, kc⟩ x' ⟨hp, hov, hk, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop1_loop0.body at step
    dsimp only at step hp hov hk inv
    split at step
    · rename_i hlt
      split at step
      · rename_i hokc
        obtain ⟨i, hi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨kk, ar1⟩, himm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨wa, ar2⟩, hadd, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨ok2, hdis, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨k1, hk1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        have k1v : k1.val = kc.val + 1 := by
          have := UScalar.add_equiv kc 1#usize; rw [hk1] at this; simp at this; omega
        obtain ⟨g1, ov1⟩ := BeamcProofs.CertCheck.AddSound.imm_grow himm
        have ad := BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) hadd
        refine ⟨hp.trans (g1.trans ad.1), fun e => ad.2.1 (ov1 (hov e)), by dsimp only; omega,
          fun hok2 T hv pT oT k h1 h2 h3 => ?_⟩
        dsimp only at hok2 pT oT h2
        have o1 : ar1.overflow = false := ovf_false_of ad.2.1 oT
        have oc : arc.overflow = false := ovf_false_of ov1 o1
        rcases Nat.lt_succ_iff_lt_or_eq.mp (k1v ▸ h2) with kl | rfl
        · exact inv hokc T hv (g1.trans (ad.1.trans pT)) oc k h1 kl h3
        · obtain ⟨hkk, -, -, -⟩ := BeamcProofs.CertCheck.AddSound.imm_node himm (ad.1.trans pT) o1 hv
          have hwa := ad.2.2 T hv pT oT
          have av := addrVal_of_sum hv pT
          rw [hok2] at hdis
          have hd := BeamcProofs.CertCheck.MemReadSem.disjoint_sound av hdis
          have iE : i = IScalar.hcast .U64 o := (Result.ok_injective hi).symm
          have i1E : i1 = UScalar.cast .U64 kc := (Result.ok_injective hi1).symm
          have i3E : i3 = core.num.U64.wrapping_add i i2 := (Result.ok_injective hi3).symm
          have m := UScalar.mul_equiv 8#u64 i1
          have hi2' : UScalar.mul 8#u64 i1 = ok i2 := hi2
          rw [hi2'] at m
          try simp only at m
          have i1v : i1.val = kc.val := by
            rw [i1E, UScalar.cast_val_eq]
            apply Nat.mod_eq_of_lt
            have hb := kc.hBounds
            have : (2:Nat) ^ UScalarTy.Usize.numBits ≤ 2 ^ UScalarTy.U64.numBits := by
              apply Nat.pow_le_pow_right (by decide)
              rw [UScalarTy.Usize_numBits_eq]
              rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
            omega
          have e3 : i3.bv = o.bv + BitVec.ofNat 64 (8 * kc.val) := by
            have h1 : (IScalar.hcast .U64 o).bv = o.bv := by
              have := IScalar.hcast_bv_eq .U64 o
              rw [this]; exact BitVec.signExtend_eq _
            have h2 : i2.bv = BitVec.ofNat 64 (8 * kc.val) := by
              apply BitVec.eq_of_toNat_eq
              have mb : 8 * kc.val < 2^64 := by
                have := m.1; rw [i1v] at this; scalar_tac
              have e2 : i2.bv.toNat = i2.val := rfl
              rw [e2, m.2.1, i1v]
              show (8#u64 : Std.U64).val * kc.val = (8 * kc.val) % 2^64
              rw [Nat.mod_eq_of_lt mb]
              rfl
            rw [i3E]
            calc _ = i.bv + i2.bv := core.num.U64.wrapping_add_bv_eq i i2
              _ = _ := by rw [iE, h1, h2]
          have hw : ρ wa.val = wk ρ h o kc.val := by
            rw [hwa, hkk]
            simp [BeamcProofs.CertCheck.AddSound.sgn, wk, e3]
          rw [← hw]
          simpa using hd
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨arc, okc, kc⟩ y ⟨hp, hov, hk, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop1_loop0.body at step
    dsimp only at step hp hov hk inv
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have := Result.ok_injective step; cases this
      · rename_i hokc
        cases Result.ok_injective step
        exact ⟨hp, hov, fun hy => absurd hy hokc⟩
    · rename_i hge
      cases Result.ok_injective step
      refine ⟨hp, hov, fun hy T hv pT oT k h1 h3 => inv hy T hv pT oT k h1 ?_ h3⟩
      have : ¬ (kc < n) := hge
      scalar_tac

/-- `alloc_at`'s first loop succeeds only if `base_off` does on every write from `i` on. -/
theorem aa_loop0_bo {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {v : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)}
    {h : Std.U32} {o size : Std.I64} {first i res : Std.Usize}
    (hr : certcheck_mach.path_check.alloc_at_loop0 ar v h o size first i = ok res) :
    ∀ j (hj : j < v.val.length), i.val ≤ j → ∃ r, certcheck_mach.base_off ar v.val[j].1 = ok r := by
  unfold certcheck_mach.path_check.alloc_at_loop0 at hr
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Std.Usize × Std.Usize) => i.val ≤ x.2.val ∧
      ∀ j (hj : j < v.val.length), i.val ≤ j → j < x.2.val →
        ∃ r, certcheck_mach.base_off ar v.val[j].1 = ok r)
    (fun (_ : Std.Usize) => ∀ j (hj : j < v.val.length), i.val ≤ j →
        ∃ r, certcheck_mach.base_off ar v.val[j].1 = ok r)
    ?_ ?_ _ _ ⟨le_refl _, fun j _ h1 h2 => by dsimp only at h2; omega⟩ hr
  · rintro ⟨f1, i1⟩ x' ⟨hi, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop0.body at step
    dsimp only at step hi inv
    split at step
    · obtain ⟨⟨a, w, val⟩, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨b, off0⟩, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨off, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨f2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨xlt, xE⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      have i2v : i2.val = i1.val + 1 := by
        have := UScalar.add_equiv i1 1#usize; rw [hi2] at this; simp at this; omega
      refine ⟨by dsimp only; omega, fun j hj h1 h2 => ?_⟩
      dsimp only at h2
      rcases Nat.lt_succ_iff_lt_or_eq.mp (i2v ▸ h2) with jl | rfl
      · exact inv j hj h1 jl
      · refine ⟨(b, off0), ?_⟩
        have hxj : v.val[i1.val] = (a, w, val) := by rw [← xE]
        rw [hxj]; exact hb
    · cases Result.ok_injective step
  · rintro ⟨f1, i1⟩ y ⟨hi, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop0.body at step
    dsimp only at step hi inv
    split at step
    · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have := Result.ok_injective step; cases this
    · rename_i hge
      cases Result.ok_injective step
      refine fun j hj h1 => inv j hj h1 ?_
      have : ¬ (i1 < alloc.vec.Vec.len v) := hge
      have : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
      scalar_tac

/-- What `alloc_at`'s middle loop has established after the writes `[0, i)`: every word `k`
marked seen was written by one write `j < i` (`first ≤ j`) with `want[k]` at its address, and
every later write before `i` is byte-apart from it. -/
def Good (ρ : Nat → BitVec 64) (L : List (Std.U32 × Std.U8 × Std.U32)) (h : Std.U32) (o size : Std.I64)
    (want : List Std.U32) (first i : Nat) (seen : List Bool) : Prop :=
  ∀ k (hk : k < want.length), seen[k]? = some true →
    8 * k < size.val ∧ ∃ j, ∃ hj : j < L.length, j < i ∧ first ≤ j ∧ L[j].2.2 = want[k] ∧
      ρ L[j].1.val = wk ρ h o k ∧
      ∀ j' (hj' : j' < L.length), j < j' → j' < i →
        8 ≤ (wk ρ h o k - ρ L[j'].1.val).toNat ∧ 8 ≤ (ρ L[j'].1.val - wk ρ h o k).toNat

theorem good_step {ρ : Nat → BitVec 64} {L : List (Std.U32 × Std.U8 × Std.U32)} {h : Std.U32}
    {o size : Std.I64} {want : List Std.U32} {first i : Nat} {seen : List Bool}
    (G : Good ρ L h o size want first i seen) (hi : i < L.length)
    (A : ∀ k, k < want.length → seen[k]? = some true → 8 * k < size.val →
      8 ≤ (wk ρ h o k - ρ L[i].1.val).toNat ∧ 8 ≤ (ρ L[i].1.val - wk ρ h o k).toNat) :
    Good ρ L h o size want first (i + 1) seen := by
  intro k hk hs
  obtain ⟨hb, j, hj, ji, fj, ev, ea, ap⟩ := G k hk hs
  refine ⟨hb, j, hj, by omega, fj, ev, ea, fun j' hj' h1 h2 => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with l | rfl
  · exact ap j' hj' h1 l
  · exact A k hk hs hb

/-- The address of a write `base_off` reads as `h + off0`, in the offset form. -/
theorem addr_form {ρ : Nat → BitVec 64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    (av : BeamcProofs.CertCheck.MemReadSem.AddrVal (fun x => ρ x.val) ar) {a h : Std.U32}
    {off0 o : Std.I64} (hb : certcheck_mach.base_off ar a = ok (h, off0)) :
    ρ a.val = ρ h.val + (o.bv + (core.num.I64.wrapping_sub off0 o).bv) := by
  have e := BeamcProofs.CertCheck.MemReadSem.base_off_sound av hb
  try simp only at e
  rw [e, core.num.I64.wrapping_sub_bv_eq]
  bv_omega

theorem vec_set_ok {α} {v : alloc.vec.Vec α} {i : Std.Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    i.val < v.val.length ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, _⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx'
  refine ⟨hi, fun y => ?_⟩
  rw [← Result.ok_injective h]
  simp

/-- `alloc_at`'s middle loop. -/
theorem aa_loop1 {ρ : Nat → BitVec 64} {ar0 ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)} {h : Std.U32} {o : Std.I64}
    {want : Slice Std.U32} {n : Std.Usize} {size : Std.I64} {first : Std.Usize}
    {seen0 seen1 : alloc.vec.Vec Bool} {ok0 ok1 : Bool}
    (hr : certcheck_mach.path_check.alloc_at_loop1 ar0 v h o want n size first seen0 ok0 0#usize =
      ok (ar1, seen1, ok1))
    (hn : n.val = want.val.length) (hsz8 : size.val % 8 = 0) (hszn : size.val ≤ 8 * n.val)
    (hseen : seen0.val.length = n.val) (hfalse : ∀ k : Nat, seen0.val[k]? ≠ some true)
    (hfirst : ∀ j (hj : j < v.val.length), InR ar0 h o size v.val[j] → first.val ≤ j)
    (hbo : ∀ j (hj : j < v.val.length), ∃ r, certcheck_mach.base_off ar0 v.val[j].1 = ok r)
    (w8 : ∀ e ∈ v.val, e.2.1 = 8#u8) :
    ar0.nodes.val <+: ar1.nodes.val ∧ (ar0.overflow = true → ar1.overflow = true) ∧
    seen1.val.length = n.val ∧
    (ok1 = true → ∀ T, BeamcProofs.CertCheck.AddSound.SumVal ρ T → ar1.nodes.val <+: T.nodes.val →
      ar1.overflow = false → Good ρ v.val h o size want.val first.val v.val.length seen1.val) := by
  unfold certcheck_mach.path_check.alloc_at_loop1 at hr
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Bool × Bool × Std.Usize) =>
      ar0.nodes.val <+: x.1.nodes.val ∧ (ar0.overflow = true → x.1.overflow = true) ∧
      x.2.1.val.length = n.val ∧
      (x.2.2.1 = true → ∀ T, BeamcProofs.CertCheck.AddSound.SumVal ρ T → x.1.nodes.val <+: T.nodes.val →
        x.1.overflow = false → Good ρ v.val h o size want.val first.val x.2.2.2.val x.2.1.val))
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Bool × Bool) =>
      ar0.nodes.val <+: y.1.nodes.val ∧ (ar0.overflow = true → y.1.overflow = true) ∧
      y.2.1.val.length = n.val ∧
      (y.2.2 = true → ∀ T, BeamcProofs.CertCheck.AddSound.SumVal ρ T → y.1.nodes.val <+: T.nodes.val →
        y.1.overflow = false → Good ρ v.val h o size want.val first.val v.val.length y.2.1.val))
    ?_ ?_ _ _ ⟨List.prefix_refl _, id, hseen, fun _ T _ _ _ k _ hs => absurd hs (hfalse k)⟩ hr
  · rintro ⟨arc, sc, okc, ic⟩ x' ⟨hp, hov, hsl, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop1.body at step
    dsimp only at step hp hov hsl inv
    split at step
    · rename_i hlt
      split at step
      · rename_i hokc
        have hlen : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
        obtain ⟨⟨a, w, val⟩, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨b, off0⟩, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨off, hoff, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨xlt, xE⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        have hxj : v.val[ic.val] = (a, w, val) := by rw [← xE]
        have offE : off = core.num.I64.wrapping_sub off0 o := (Result.ok_injective hoff).symm
        have hw8 : w = 8#u8 := by
          have := w8 _ (List.getElem_mem xlt); rw [hxj] at this; exact this
        have hbE : certcheck_mach.base_off ar0 a = ok (b, off0) := by
          obtain ⟨r0, hr0⟩ := hbo ic.val xlt
          rw [hxj] at hr0
          have := base_off_mono hp hr0
          rw [hb] at this
          cases Result.ok_injective this
          exact hr0
        have hokc' : okc = true := hokc
        by_cases hbh : b = h
        · subst hbh
          try dsimp only at step
          simp only [↓reduceIte] at step
          obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨⟨seen2, ok2⟩, hsel, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨i4, hi4, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          have i4v : i4.val = ic.val + 1 := by
            have := UScalar.add_equiv ic 1#usize; rw [hi4] at this; simp at this; omega
          have i2E : i2 = UScalar.hcast .I64 w := (Result.ok_injective hi2).symm
          have i3E : i3 = core.num.I64.saturating_add off i2 := (Result.ok_injective hi3).symm
          have i2v : i2.val = 8 := by rw [i2E, hw8]; decide
          -- apartness of this write from a seen word `k`, given its offset
          have apart2 : ∀ T, BeamcProofs.CertCheck.AddSound.SumVal ρ T → arc.nodes.val <+: T.nodes.val →
              ∀ k : Nat, 8 * (k : Int) < size.val →
              (off.val ≤ -8 ∨ 8 * (k : Int) + 8 ≤ off.val ∨ off.val + 8 ≤ 8 * (k : Int)) →
              8 ≤ (wk ρ b o k - ρ a.val).toNat ∧ 8 ≤ (ρ a.val - wk ρ b o k).toNat := by
            intro T hv pT k hk8 hd
            have av := addrVal_of_sum hv pT
            have ea := addr_form (o := o) av hb
            rw [← offE] at ea
            have dd := word_diff (ρ b.val) o.bv off k
            rw [← ea] at dd
            have hm := off.hmin; have hM := off.hmax
            have sM := size.hmax
            simp only [IScalarTy.numBits] at hm hM sM
            have := apart_of_int (d := off.val - 8 * k) dd (by omega) (by omega) (by omega)
            exact ⟨this.2, this.1⟩
          split at hsel
          · rename_i hpos
            split at hsel
            · rename_i hls
              split at hsel
              · cases Result.ok_injective hsel
                exact ⟨hp, hov, hsl, fun h' => absurd h' (by simp)⟩
              · rename_i hw
                obtain ⟨i5, hi5, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                split at hsel
                · cases Result.ok_injective hsel
                  exact ⟨hp, hov, hsl, fun h' => absurd h' (by simp)⟩
                · rename_i hm0
                  split at hsel
                  · cases Result.ok_injective hsel
                    exact ⟨hp, hov, hsl, fun h' => absurd h' (by simp)⟩
                  · rename_i hneg
                    obtain ⟨i6, hi6, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                    obtain ⟨k, hk, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                    obtain ⟨b1, hb1, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                    obtain ⟨i7, hi7, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                    obtain ⟨ok3, hok3, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                    obtain ⟨⟨_, back⟩, hbk, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                    cases Result.ok_injective hsel
                    obtain ⟨klt, bset⟩ := vec_set_ok hbk
                    obtain ⟨klt', b1E⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb1
                    -- offsets
                    have sp := IScalar.rem_spec off (y := 8#i64) (by decide)
                    rw [hi5, WP.spec_ok] at sp
                    obtain ⟨z, hz, zv⟩ := IScalar.div_spec (x := off) (y := 8#i64) (by decide)
                      (fun hc => by have h8 : (8#i64 : Std.I64).val = 8 := by decide
                                    rw [h8] at hc; exact absurd hc.2 (by decide))
                    rw [hi6] at hz
                    cases Result.ok_injective hz
                    have h8 : (8#i64 : Std.I64).val = 8 := by decide
                    rw [h8] at sp zv
                    have hnn : 0 ≤ off.val := by
                      have h0 : ¬ off.val < (0#i64 : Std.I64).val := hneg
                      have : (0#i64 : Std.I64).val = 0 := by decide
                      omega
                    have hm0' : i5.val = 0 := by
                      have : i5 = 0#i64 := by
                        by_contra hc; exact hm0 (bne_iff_ne.mpr hc)
                      rw [this]; decide
                    have hoffs : off.val < size.val := hls
                    have kE : k.val = (off.val / 8).toNat := by
                      have kk : k = IScalar.hcast .Usize i6 := (Result.ok_injective hk).symm
                      rw [kk, IScalar.hcast_val_eq, zv]
                      have nb : (n.val : Int) < (2 : Int) ^ UScalarTy.Usize.numBits := by
                        exact_mod_cast n.hBounds
                      rw [Int.tdiv_eq_ediv_of_nonneg hnn]
                      congr 1
                      apply Int.emod_eq_of_lt (by omega)
                      have : (off.val / 8) < n.val := by omega
                      omega
                    have o8 : off.val = 8 * k.val := by
                      rw [kE, Int.tmod_eq_emod_of_nonneg hnn] at *
                      omega
                    have hw7 : want.val[k.val]? = some i7 := by
                      unfold Slice.index_usize at hi7
                      split at hi7
                      · first | cases hi7 | simp at hi7
                      · rename_i x hx; cases Result.ok_injective hi7; exact hx
                    have len : (back true).val.length = n.val := by rw [bset, List.length_set, hsl]
                    refine ⟨hp, hov, len, fun hok2 T hv pT oT => ?_⟩
                    dsimp only at hok2 pT oT ⊢
                    rw [i4v, bset]
                    have u : b1 = false ∧ val = i7 := by
                      unfold certcheck_mach.path_check.unseen_word at hok3
                      split at hok3
                      · have e := Result.ok_injective hok3; subst e
                        exact absurd hok2 (by simp)
                      · rename_i hb1f
                        have e := Result.ok_injective hok3; subst e
                        exact ⟨by simpa using hb1f, by simpa using hok2⟩
                    have av := addrVal_of_sum hv pT
                    have ea := addr_form (o := o) av hb
                    rw [← offE] at ea
                    have G := inv hokc' T hv pT oT
                    intro k' hk' hs
                    by_cases hkk : k' = k.val
                    · subst hkk
                      refine ⟨by omega, ic.val, xlt, by omega, ?_, ?_, ?_, fun j' hj' h1 h2 => by omega⟩
                      · apply hfirst ic.val xlt
                        rw [hxj]
                        refine ⟨off0, hbE, ?_, ?_⟩
                        · try dsimp only
                          rw [← offE, ← i2E, ← i3E]; exact hpos
                        · try dsimp only
                          rw [← offE]; exact hls
                      · rw [hxj]; rw [u.2]
                        exact Option.some.inj (hw7.symm.trans (List.getElem?_eq_getElem hk'))
                      · rw [hxj]; try dsimp only
                        rw [ea]
                        have dd := word_diff (ρ b.val) o.bv off k.val
                        rw [show off.val - 8 * (k.val : Int) = 0 by omega] at dd
                        have z : BitVec.ofInt 64 0 = 0 := by decide
                        rw [z] at dd
                        first
                          | exact BitVec.sub_eq_zero_iff_eq.mp dd
                          | exact sub_eq_zero.mp dd
                          | bv_omega
                    · rw [List.getElem?_set_ne (Ne.symm hkk)] at hs
                      refine good_step G xlt ?_ k' hk' hs
                      intro k2 hk2 hs2 hk8
                      have hne : k2 ≠ k.val := by
                        intro e; subst e
                        rw [List.getElem?_eq_getElem klt', ← b1E, u.1] at hs2
                        simp at hs2
                      rw [hxj]
                      rcases Nat.lt_or_gt_of_ne hne with hl | hl
                      · exact apart2 T hv pT k2 hk8 (Or.inr (Or.inl (by omega)))
                      · exact apart2 T hv pT k2 hk8 (Or.inr (Or.inr (by omega)))
            · rename_i hge
              cases Result.ok_injective hsel
              refine ⟨hp, hov, hsl, fun hok2 T hv pT oT => ?_⟩
              dsimp only at hok2 pT oT ⊢
              rw [i4v]
              refine good_step (inv hokc' T hv pT oT) xlt ?_
              intro k hk hs hk8
              rw [hxj]
              have : size.val ≤ off.val := by
                have : ¬ off.val < size.val := hge
                omega
              exact apart2 T hv pT k hk8 (Or.inr (Or.inl (by omega)))
          · rename_i hnp
            cases Result.ok_injective hsel
            refine ⟨hp, hov, hsl, fun hok2 T hv pT oT => ?_⟩
            dsimp only at hok2 pT oT ⊢
            rw [i4v]
            refine good_step (inv hokc' T hv pT oT) xlt ?_
            intro k hk hs hk8
            rw [hxj]
            have : i3.val ≤ 0 := by
              have h0 : ¬ (0#i64 : Std.I64).val < i3.val := hnp
              have : (0#i64 : Std.I64).val = 0 := by decide
              omega
            rw [i3E] at this
            have := sat_add_nonpos this
            exact apart2 T hv pT k hk8 (Or.inl (by omega))
        · try dsimp only at step
          simp only [hbh, ↓reduceIte] at step
          split at step
          · rename_i hgt
            obtain ⟨⟨ar', ok2⟩, hin, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
            have i2v : i2.val = ic.val + 1 := by
              have := UScalar.add_equiv ic 1#usize; rw [hi2] at this; simp at this; omega
            obtain ⟨gp, gov, gap⟩ := aa_inner (ρ := ρ) hin
            refine ⟨hp.trans gp, fun e => gov (hov e), hsl, fun hok2 T hv pT oT => ?_⟩
            dsimp only at hok2 pT oT ⊢
            rw [i2v]
            have oc : arc.overflow = false := ovf_false_of gov oT
            refine good_step (inv hokc' T hv (gp.trans pT) oc) xlt ?_
            intro k hk hs _
            rw [hxj]
            have := gap hok2 T hv pT oT k (Nat.zero_le _) (by rw [hn]; exact hk)
            rw [hw8] at this
            exact this
          · rename_i hle
            obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
            have i2v : i2.val = ic.val + 1 := by
              have := UScalar.add_equiv ic 1#usize; rw [hi2] at this; simp at this; omega
            refine ⟨hp, hov, hsl, fun hok2 T hv pT oT => ?_⟩
            dsimp only at hok2 pT oT ⊢
            rw [i2v]
            intro k hk hs
            obtain ⟨_, j, hj, ji, fj, -⟩ := inv hokc' T hv pT oT k hk hs
            have : ic.val ≤ first.val := Nat.le_of_not_lt (fun hc => hle hc)
            omega
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨arc, sc, okc, ic⟩ y ⟨hp, hov, hsl, inv⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop1.body at step
    dsimp only at step hp hov hsl inv
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          have := Result.ok_injective step; cases this
        · split at step
          · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            have := Result.ok_injective step; cases this
          · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            have := Result.ok_injective step; cases this
      · rename_i hokc
        cases Result.ok_injective step
        exact ⟨hp, hov, hsl, fun hy => absurd hy hokc⟩
    · rename_i hge
      cases Result.ok_injective step
      refine ⟨hp, hov, hsl, fun hy T hv pT oT k hk hs => ?_⟩
      obtain ⟨hb, j, hj, ji, fj, ev, ea, ap⟩ := inv hy T hv pT oT k hk hs
      refine ⟨hb, j, hj, hj, fj, ev, ea, fun j' hj' h1 _ => ap j' hj' h1 ?_⟩
      have : ¬ (ic < alloc.vec.Vec.len v) := hge
      have : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
      scalar_tac

/-- `alloc_at`'s middle loop only grows the arena. -/
theorem aa_loop1_grow {ar0 ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {v : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)} {h : Std.U32} {o : Std.I64}
    {want : Slice Std.U32} {n : Std.Usize} {size : Std.I64} {first : Std.Usize}
    {seen0 seen1 : alloc.vec.Vec Bool} {ok0 ok1 : Bool} {i0 : Std.Usize}
    (hr : certcheck_mach.path_check.alloc_at_loop1 ar0 v h o want n size first seen0 ok0 i0 =
      ok (ar1, seen1, ok1)) :
    ar0.nodes.val <+: ar1.nodes.val ∧ (ar0.overflow = true → ar1.overflow = true) := by
  unfold certcheck_mach.path_check.alloc_at_loop1 at hr
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Bool × Bool × Std.Usize) =>
      ar0.nodes.val <+: x.1.nodes.val ∧ (ar0.overflow = true → x.1.overflow = true))
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Bool × Bool) =>
      ar0.nodes.val <+: y.1.nodes.val ∧ (ar0.overflow = true → y.1.overflow = true))
    ?_ ?_ _ _ ⟨List.prefix_refl _, id⟩ hr
  · rintro ⟨arc, sc, okc, ic⟩ x' ⟨hp, hov⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop1.body at step
    dsimp only at step hp hov
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          exact ⟨hp, hov⟩
        · split at step
          · obtain ⟨⟨ar', ok2⟩, hin, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
            obtain ⟨gp, gov, -⟩ := aa_inner (ρ := fun _ => 0) hin
            exact ⟨hp.trans gp, fun e => gov (hov e)⟩
          · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            cases Result.ok_injective step
            exact ⟨hp, hov⟩
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨arc, sc, okc, ic⟩ y ⟨hp, hov⟩ step
    unfold certcheck_mach.path_check.alloc_at_loop1.body at step
    dsimp only at step hp hov
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          have := Result.ok_injective step; cases this
        · split at step
          · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            have := Result.ok_injective step; cases this
          · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
            have := Result.ok_injective step; cases this
      · cases Result.ok_injective step; exact ⟨hp, hov⟩
    · cases Result.ok_injective step; exact ⟨hp, hov⟩

/-- `alloc_at` only grows the arena, whatever it answers. -/
theorem alloc_at_grow {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {h : Std.U32} {o : Std.I64} {want : Slice Std.U32} {b : Bool}
    (hacc : certcheck_mach.path_check.alloc_at ar ps h o want = ok (b, ar1)) :
    ar.nodes.val <+: ar1.nodes.val ∧ (ar.overflow = true → ar1.overflow = true) := by
  unfold certcheck_mach.path_check.alloc_at at hacc
  obtain ⟨_, -, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  obtain ⟨_, -, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  obtain ⟨_, -, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  obtain ⟨_, -, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  obtain ⟨⟨ar1', seen1, ok1⟩, hl1, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  obtain ⟨_, -, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  have e := Result.ok_injective hacc
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact aa_loop1_grow hl1

/-- `alloc_at`'s last loop answers `false` when it starts from `false`. -/
theorem aa_loop2_ok {n : Std.Usize} {seen : alloc.vec.Vec Bool} {ok1 : Bool} {k : Std.Usize}
    (h : certcheck_mach.path_check.alloc_at_loop2 n seen ok1 k = ok true) : ok1 = true := by
  unfold certcheck_mach.path_check.alloc_at_loop2 at h
  by_contra hne
  have hf : ok1 = false := by simpa using hne
  have Q := BeamcProofs.Opt.Escape.loop_success _
    (fun (x : Bool × Std.Usize) => x.1 = false)
    (fun (y : Bool) => y = false)
    ?_ ?_ _ _ hf h
  · exact absurd Q (by simp)
  · rintro ⟨okc, kc⟩ x' hx step
    unfold certcheck_mach.path_check.alloc_at_loop2.body at step
    dsimp only at step hx
    subst hx
    split at step
    · split at step
      · rename_i hc; exact absurd hc (by simp)
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨okc, kc⟩ y hx step
    unfold certcheck_mach.path_check.alloc_at_loop2.body at step
    dsimp only at step hx
    subst hx
    split at step
    · split at step
      · rename_i hc; exact absurd hc (by simp)
      · cases Result.ok_injective step; rfl
    · cases Result.ok_injective step; rfl

/-- `alloc_at` accepted gives `AllocAtOk` in every later arena without overflow (the loop
invariant; all writes 8 bytes wide, `MemW8`). -/
theorem alloc_at_ok {ar ar1 T : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {h : Std.U32} {o : Std.I64} {want : Slice Std.U32}
    (hacc : certcheck_mach.path_check.alloc_at ar ps h o want = ok (true, ar1))
    {ρ : Nat → BitVec 64} (hv : BeamcProofs.CertCheck.AddSound.SumVal ρ T)
    (pre : ar1.nodes.val <+: T.nodes.val) (no : ar1.overflow = false)
    (w8 : ∀ e ∈ ps.mem.val, e.2.1 = 8#u8) :
    AllocAtOk ρ ps h o want.val := by
  unfold certcheck_mach.path_check.alloc_at at hacc
  obtain ⟨i, hi, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  obtain ⟨size, hsz, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  obtain ⟨first1, hf1, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  obtain ⟨seen, hseen, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  obtain ⟨⟨ar1', seen1, ok1⟩, hl1, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  obtain ⟨ok2, hl2, hacc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hacc
  have e := Result.ok_injective hacc
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hok1 : ok1 = true := aa_loop2_ok hl2
  have all := aa_loop2 hl2 hok1
  -- the sizes
  have iE : i = UScalar.hcast .I64 (Slice.len want) := (Result.ok_injective hi).symm
  have nv : (Slice.len want).val = want.val.length := Slice.len_val want
  have m := IScalar.mul_equiv 8#i64 i
  have hsz' : IScalar.mul 8#i64 i = ok size := hsz
  rw [hsz'] at m
  try simp only at m
  have h8 : (8#i64 : Std.I64).val = 8 := by decide
  have sv : size.val = 8 * i.val := by rw [m.2.2.1, h8]
  have ile : i.val ≤ (Slice.len want).val := by
    rw [iE, UScalar.hcast_val_eq, Int.bmod_def]
    simp only [IScalarTy.numBits, show (2:Int) ^ 64 = 18446744073709551616 by norm_num]
    split <;> omega
  -- the first loop
  have L0 := aa_loop0 hf1
  have B0 := aa_loop0_bo hf1
  -- the seen vector
  have sp := alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool) (Slice.len want) false rfl
  rw [hseen, WP.spec_ok] at sp
  have sv0 : seen.val = List.replicate (Slice.len want).val false := by
    rw [sp]; simp [List.resize, alloc.vec.Vec.new]
  obtain ⟨-, -, -, G⟩ := aa_loop1 (ρ := ρ) hl1 nv (by rw [sv]; omega) (by rw [sv]; omega)
    (by rw [sv0]; simp) (fun k hk => by rw [sv0] at hk; simp [List.getElem?_replicate] at hk; try (split at hk <;> simp_all))
    (fun j hj hin => L0.2 j hj (Nat.zero_le _) hin) (fun j hj => B0 j hj (Nat.zero_le _)) w8
  have G' := G hok1 T hv pre no
  intro k hk
  obtain ⟨-, j, hj, -, -, ev, ea, ap⟩ := G' k hk (all k (Nat.zero_le _) (by rw [nv]; exact hk))
  refine ⟨ps.mem.val.take j, ps.mem.val[j], ps.mem.val.drop (j + 1), ?_, ev, ea, ?_⟩
  · rw [List.getElem_cons_drop, List.take_append_drop]
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_drop]
    rw [List.length_drop] at ht
    exact ap (j + 1 + t) (by omega) (by omega) (by omega)

/-- Writes byte-apart from a word leave its read. -/
theorem read64_foldl_apart (ρ : Nat → BitVec 64) (A : BitVec 64) :
    ∀ (post : List (Std.U32 × Std.U8 × Std.U32)) (m : BeamcProofs.Sim.Memory),
      (∀ x ∈ post, 8 ≤ (A - ρ x.1.val).toNat ∧ 8 ≤ (ρ x.1.val - A).toNat) →
      (post.foldl (fun m w => m.write64 (ρ w.1.val) (ρ w.2.2.val)) m).read64 A = m.read64 A
  | [], _, _ => rfl
  | x :: xs, m, ap => by
    rw [List.foldl_cons, read64_foldl_apart ρ A xs _ (fun y hy => ap y (List.mem_cons_of_mem _ hy))]
    obtain ⟨h1, h2⟩ := ap x List.mem_cons_self
    have := BeamcProofs.CertCheck.MemRead.write64_readSized_of_disjoint m (v := ρ x.2.2.val)
      (wb := 8) (by simp) h1 h2
    simpa [BeamcProofs.Sim.Memory.readSized] using this

/-- **L1b**: the last write to a word, all later writes byte-apart from it, is what it reads. -/
theorem read64_applyWrites_last (ρ : Nat → BitVec 64) (M : BeamcProofs.Sim.Memory)
    (pre post : List (Std.U32 × Std.U8 × Std.U32)) (a : Std.U32) (w : Std.U8) (v : Std.U32)
    (A : BitVec 64) (hA : ρ a.val = A)
    (ap : ∀ x ∈ post, 8 ≤ (A - ρ x.1.val).toNat ∧ 8 ≤ (ρ x.1.val - A).toNat) :
    (BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ M (pre ++ (a, w, v) :: post)).read64 A =
      ρ v.val := by
  unfold BeamcProofs.RouteB.Checker.MachInv.applyWrites
  rw [List.foldl_append, List.foldl_cons, read64_foldl_apart ρ A post _ ap, hA]
  exact BeamcProofs.Sim.Memory.read64_write64_same _ _ _

/-- **L1** (`alloc_at` accepted ⇒ the exit memory holds the object's words): in `ps.mem` applied
in order over any entry memory, `ρ h + o + 8k` reads `ρ want[k]`. -/
theorem alloc_at_reads {ps : certcheck_mach.path_check.P} {h : Std.U32} {o : Std.I64}
    {want : List Std.U32} {ρ : Nat → BitVec 64} (ok1 : AllocAtOk ρ ps h o want)
    (M0 : BeamcProofs.Sim.Memory) :
    ∀ k (hk : k < want.length),
      (BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ M0 ps.mem.val).read64
          (ρ h.val + (o.bv + BitVec.ofNat 64 (8 * k))) = ρ (want[k]).val := by
  intro k hk
  obtain ⟨pre, x, post, hm, hv, hx, hpost⟩ := ok1 k hk
  rw [hm, ← hv]
  obtain ⟨a, w, v⟩ := x
  exact read64_applyWrites_last ρ M0 pre post a w v _ hx hpost

/-- **L2** (`alloc_word`'s guard ⇒ the object is in `ALLOC` below the heap top): with the
object's start `a = h + off` on `heap0`'s base, `0 ≤ off - t0`, `off - t0 + size ≤ room` and
`≤ top - t0`, every word of `[ρ a, ρ a + size)` lies in `[ρ heap0, ρ heap0 + room)` and below
`ρ heap`, so `AllocExitMem` makes `hv.stable` the exit memory there. -/
theorem alloc_region_stable {ps : certcheck_mach.path_check.P} {ρ : Nat → BitVec 64}
    {hv : HeapView} (mem : AllocExitMem ps ρ hv) (hne : ps.heap0 ≠ ssa_sym.sym.NONE)
    (hroom : 0 < ps.room.val) {rel size top : Int} (hrel : 0 ≤ rel) (hsz : rel + size ≤ ps.room.val)
    (htop : (ρ ps.heap.val - ρ ps.heap0.val).toNat = top.toNat) (hle : rel + size ≤ top)
    (hrel8 : rel % 8 = 0) :
    ∃ M0 : BeamcProofs.Sim.Memory, (ρ ps.heap0.val).toNat % 8 = 0 ∧
      ∀ k : Nat, 8 * k + 8 ≤ size.toNat →
        hv.stable ((ρ ps.heap0.val).toNat + rel.toNat + 8 * k) =
          BeamcProofs.Sim.Memory.words
            (BeamcProofs.RouteB.Checker.MachInv.applyWrites ρ M0 ps.mem.val)
            ((ρ ps.heap0.val).toNat + rel.toNat + 8 * k) := by
  obtain ⟨al, nw, M0, hM⟩ := mem hne hroom
  refine ⟨M0, al, fun k hk => hM _ ?_ ?_ ?_ ?_⟩ <;> omega

/-- What `alloc_word`'s candidate loop establishes for the write it settles on (`found`): the
write `(found, 8, want[0])` of the epoch, `found` / `heap0` / `heap` on one base `h`, the object's
start `rel = off - t0` a non-negative multiple of 8 with `rel + size` within the room and below
the final top, and `alloc_at` accepted it (in the arena `arc`, giving `ar2`). -/
def AwCand (ar0 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P)
    (want : alloc.vec.Vec Std.U32) (size : Std.I64) (found : Std.U32) : Prop :=
  ∃ (arc ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (c : Nat) (hc : c < ps.mem.val.length)
    (h : Std.U32) (off t0 tf : Std.I64) (w0 : Std.U32),
    ar0.nodes.val <+: arc.nodes.val ∧ arc.nodes.val <+: ar2.nodes.val ∧ ar2.nodes.val <+: ar3.nodes.val ∧
    (arc.overflow = true → ar2.overflow = true) ∧ (ar2.overflow = true → ar3.overflow = true) ∧
    want.val[0]? = some w0 ∧ ps.mem.val[c] = (found, 8#u8, w0) ∧
    certcheck_mach.base_off arc found = ok (h, off) ∧
    certcheck_mach.base_off arc ps.heap0 = ok (h, t0) ∧
    certcheck_mach.base_off arc ps.heap = ok (h, tf) ∧
    0 ≤ (core.num.I64.wrapping_sub off t0).val ∧ (core.num.I64.wrapping_sub off t0).val % 8 = 0 ∧
    (core.num.I64.saturating_add (core.num.I64.wrapping_sub off t0) size).val ≤ ps.room.val ∧
    (core.num.I64.saturating_add (core.num.I64.wrapping_sub off t0) size).val ≤
      (core.num.I64.wrapping_sub tf t0).val ∧
    certcheck_mach.path_check.alloc_at arc ps h off (alloc.vec.Vec.deref want) = ok (true, ar2)

theorem AwCand.grow {ar0 ar3 ar4 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32}
    (c : AwCand ar0 ar3 ps want size found) (p : ar3.nodes.val <+: ar4.nodes.val)
    (o : ar3.overflow = true → ar4.overflow = true) : AwCand ar0 ar4 ps want size found := by
  obtain ⟨arc, ar2, c, hc, h, off, t0, tf, w0, p1, p2, p3, o1, o2, rest⟩ := c
  exact ⟨arc, ar2, c, hc, h, off, t0, tf, w0, p1, p2, p3.trans p, o1, fun e => o (o2 e), rest⟩

/-- `alloc_word`'s candidate loop (tuple case; the cons loop `alloc_word_loop1` is the same body):
a found write comes with `AwCand`. -/
theorem aw_loop0 {ar0 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {want : alloc.vec.Vec Std.U32} {size : Std.I64} {work work2 : Std.U64} {found : Std.U32} {c0 : Std.Usize}
    (hr : certcheck_mach.path_check.alloc_word_loop0 ar0 ps.env ps.readable ps.lits ps.lit_at ps.bars
      ps.next_bar ps.next_pair ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room
      ps.bar_res ps.decided ps.alive work want size ssa_sym.sym.NONE c0 = ok (ar3, work2, found))
    (hf : found ≠ ssa_sym.sym.NONE) : AwCand ar0 ar3 ps want size found := by
  unfold certcheck_mach.path_check.alloc_word_loop0 at hr
  have Q := BeamcProofs.Opt.Escape.loop_success _
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × Std.U32 × Std.Usize) =>
      ar0.nodes.val <+: x.1.nodes.val ∧ (ar0.overflow = true → x.1.overflow = true) ∧
      (x.2.2.1 ≠ ssa_sym.sym.NONE → AwCand ar0 x.1 ps want size x.2.2.1))
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × Std.U32) =>
      (y.2.2 ≠ ssa_sym.sym.NONE → AwCand ar0 y.1 ps want size y.2.2))
    ?_ ?_ _ _ ⟨List.prefix_refl _, id, fun h => absurd rfl h⟩ hr
  · exact Q hf
  · rintro ⟨arc, wk, fc, cc⟩ x' ⟨hp, hov, inv⟩ step
    unfold certcheck_mach.path_check.alloc_word_loop0.body at step
    dsimp only at step hp hov inv
    by_cases hlt : cc < alloc.vec.Vec.len ps.mem
    · rw [_root_.if_pos hlt] at step
      by_cases hfc : fc = ssa_sym.sym.NONE
      · rw [_root_.if_pos hfc] at step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a, w, val⟩, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨h, off⟩, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar1, f1⟩, hsel, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        obtain ⟨xlt, xE⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        have hxj : ps.mem.val[cc.val] = (a, w, val) := by rw [← xE]
        -- the unchanged branches
        have keep : ∀ {ar1 f1}, ok (arc, fc) = ok (ar1, f1) →
            ar0.nodes.val <+: ar1.nodes.val ∧ (ar0.overflow = true → ar1.overflow = true) ∧
            (f1 ≠ ssa_sym.sym.NONE → AwCand ar0 ar1 ps want size f1) := by
          intro ar1 f1 e
          cases Result.ok_injective e
          exact ⟨hp, hov, fun h => absurd hfc h⟩
        split at hsel
        · rename_i hw8
          obtain ⟨i9, hi9, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
          split at hsel
          · rename_i hv9
            obtain ⟨⟨tb, t0⟩, htb, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
            obtain ⟨⟨fb, tf⟩, hfb, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
            obtain ⟨rel, hrel, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
            obtain ⟨en, hen, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
            have relE : rel = core.num.I64.wrapping_sub off t0 := (Result.ok_injective hrel).symm
            have enE : en = core.num.I64.saturating_add rel size := (Result.ok_injective hen).symm
            split at hsel
            · rename_i htb'
              split at hsel
              · rename_i hfb'
                split at hsel
                · rename_i hrel0
                  obtain ⟨i10, hi10, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                  split at hsel
                  · rename_i hi10z
                    split at hsel
                    · rename_i hroom
                      obtain ⟨i11, hi11, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                      split at hsel
                      · rename_i htop
                        obtain ⟨⟨b, ar2⟩, hat, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                        obtain ⟨i12, hi12, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                        have e := Result.ok_injective hsel; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
                        obtain ⟨g2, o2⟩ := alloc_at_grow hat
                        refine ⟨hp.trans g2, fun e => o2 (hov e), fun hne => ?_⟩
                        dsimp only at hne ⊢
                        by_cases hbt : b = true
                        · subst hbt
                          have i12E : i12 = a := by
                            simp at hi12; exact hi12.symm
                          subst i12E
                          obtain ⟨i9lt, i9E⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi9
                          have sp := IScalar.rem_spec rel (y := 8#i64) (by decide)
                          rw [hi10, WP.spec_ok] at sp
                          have h8 : (8#i64 : Std.I64).val = 8 := by decide
                          rw [h8] at sp
                          have hz : i10.val = 0 := by rw [hi10z]; rfl
                          have r0 : 0 ≤ rel.val := by
                            have : (0#i64 : Std.I64).val ≤ rel.val := hrel0
                            have z : (0#i64 : Std.I64).val = 0 := by decide
                            omega
                          have r8 : rel.val % 8 = 0 := by
                            rw [← Int.tmod_eq_emod_of_nonneg r0] ; omega
                          have i11E : i11 = core.num.I64.wrapping_sub tf t0 := (Result.ok_injective hi11).symm
                          refine ⟨arc, ar2, cc.val, xlt, h, off, t0, tf, i9, hp, g2,
                            List.prefix_refl _, o2, id, ?_, ?_, hb, ?_, ?_, ?_, ?_, ?_, ?_, hat⟩
                          · rw [i9E]; exact List.getElem?_eq_getElem i9lt
                          · rw [hxj, hw8, ← hv9]
                          · rw [htb']; exact htb
                          · rw [htb', ← hfb']; exact hfb
                          · rw [← relE]; exact r0
                          · rw [← relE]; exact r8
                          · rw [← relE, ← enE]; exact hroom
                          · rw [← relE, ← enE, ← i11E]; exact htop
                        · have hbf : b = false := by simpa using hbt
                          subst hbf
                          simp at hi12
                          subst hi12
                          exact absurd hfc hne
                      · exact keep hsel
                    · exact keep hsel
                  · exact keep hsel
                · exact keep hsel
              · exact keep hsel
            · exact keep hsel
          · exact keep hsel
        · exact keep hsel
      · rw [_root_.if_neg hfc] at step
        cases Result.ok_injective step
    · rw [_root_.if_neg hlt] at step
      cases Result.ok_injective step
  · rintro ⟨arc, wk, fc, cc⟩ y ⟨hp, hov, inv⟩ step
    unfold certcheck_mach.path_check.alloc_word_loop0.body at step
    dsimp only at step hp hov inv
    by_cases hlt : cc < alloc.vec.Vec.len ps.mem
    · rw [_root_.if_pos hlt] at step
      by_cases hfc : fc = ssa_sym.sym.NONE
      · rw [_root_.if_pos hfc] at step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have := Result.ok_injective step; cases this
      · rw [_root_.if_neg hfc] at step
        cases Result.ok_injective step; exact inv
    · rw [_root_.if_neg hlt] at step
      cases Result.ok_injective step; exact inv

/-- `alloc_word`'s candidate loop (cons case; the same body as `aw_loop0`):
a found write comes with `AwCand`. -/
theorem aw_loop1 {ar0 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {want : alloc.vec.Vec Std.U32} {size : Std.I64} {work work2 : Std.U64} {found : Std.U32} {c0 : Std.Usize}
    (hr : certcheck_mach.path_check.alloc_word_loop1 ar0 ps.env ps.readable ps.lits ps.lit_at ps.bars
      ps.next_bar ps.next_pair ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room
      ps.bar_res ps.decided ps.alive work want size ssa_sym.sym.NONE c0 = ok (ar3, work2, found))
    (hf : found ≠ ssa_sym.sym.NONE) : AwCand ar0 ar3 ps want size found := by
  unfold certcheck_mach.path_check.alloc_word_loop1 at hr
  have Q := BeamcProofs.Opt.Escape.loop_success _
    (fun (x : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × Std.U32 × Std.Usize) =>
      ar0.nodes.val <+: x.1.nodes.val ∧ (ar0.overflow = true → x.1.overflow = true) ∧
      (x.2.2.1 ≠ ssa_sym.sym.NONE → AwCand ar0 x.1 ps want size x.2.2.1))
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × Std.U64 × Std.U32) =>
      (y.2.2 ≠ ssa_sym.sym.NONE → AwCand ar0 y.1 ps want size y.2.2))
    ?_ ?_ _ _ ⟨List.prefix_refl _, id, fun h => absurd rfl h⟩ hr
  · exact Q hf
  · rintro ⟨arc, wk, fc, cc⟩ x' ⟨hp, hov, inv⟩ step
    unfold certcheck_mach.path_check.alloc_word_loop1.body at step
    dsimp only at step hp hov inv
    by_cases hlt : cc < alloc.vec.Vec.len ps.mem
    · rw [_root_.if_pos hlt] at step
      by_cases hfc : fc = ssa_sym.sym.NONE
      · rw [_root_.if_pos hfc] at step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a, w, val⟩, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨h, off⟩, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar1, f1⟩, hsel, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        obtain ⟨xlt, xE⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
        have hxj : ps.mem.val[cc.val] = (a, w, val) := by rw [← xE]
        -- the unchanged branches
        have keep : ∀ {ar1 f1}, ok (arc, fc) = ok (ar1, f1) →
            ar0.nodes.val <+: ar1.nodes.val ∧ (ar0.overflow = true → ar1.overflow = true) ∧
            (f1 ≠ ssa_sym.sym.NONE → AwCand ar0 ar1 ps want size f1) := by
          intro ar1 f1 e
          cases Result.ok_injective e
          exact ⟨hp, hov, fun h => absurd hfc h⟩
        split at hsel
        · rename_i hw8
          obtain ⟨i9, hi9, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
          split at hsel
          · rename_i hv9
            obtain ⟨⟨tb, t0⟩, htb, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
            obtain ⟨⟨fb, tf⟩, hfb, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
            obtain ⟨rel, hrel, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
            obtain ⟨en, hen, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
            have relE : rel = core.num.I64.wrapping_sub off t0 := (Result.ok_injective hrel).symm
            have enE : en = core.num.I64.saturating_add rel size := (Result.ok_injective hen).symm
            split at hsel
            · rename_i htb'
              split at hsel
              · rename_i hfb'
                split at hsel
                · rename_i hrel0
                  obtain ⟨i10, hi10, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                  split at hsel
                  · rename_i hi10z
                    split at hsel
                    · rename_i hroom
                      obtain ⟨i11, hi11, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                      split at hsel
                      · rename_i htop
                        obtain ⟨⟨b, ar2⟩, hat, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                        obtain ⟨i12, hi12, hsel⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsel
                        have e := Result.ok_injective hsel; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
                        obtain ⟨g2, o2⟩ := alloc_at_grow hat
                        refine ⟨hp.trans g2, fun e => o2 (hov e), fun hne => ?_⟩
                        dsimp only at hne ⊢
                        by_cases hbt : b = true
                        · subst hbt
                          have i12E : i12 = a := by
                            simp at hi12; exact hi12.symm
                          subst i12E
                          obtain ⟨i9lt, i9E⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi9
                          have sp := IScalar.rem_spec rel (y := 8#i64) (by decide)
                          rw [hi10, WP.spec_ok] at sp
                          have h8 : (8#i64 : Std.I64).val = 8 := by decide
                          rw [h8] at sp
                          have hz : i10.val = 0 := by rw [hi10z]; rfl
                          have r0 : 0 ≤ rel.val := by
                            have : (0#i64 : Std.I64).val ≤ rel.val := hrel0
                            have z : (0#i64 : Std.I64).val = 0 := by decide
                            omega
                          have r8 : rel.val % 8 = 0 := by
                            rw [← Int.tmod_eq_emod_of_nonneg r0] ; omega
                          have i11E : i11 = core.num.I64.wrapping_sub tf t0 := (Result.ok_injective hi11).symm
                          refine ⟨arc, ar2, cc.val, xlt, h, off, t0, tf, i9, hp, g2,
                            List.prefix_refl _, o2, id, ?_, ?_, hb, ?_, ?_, ?_, ?_, ?_, ?_, hat⟩
                          · rw [i9E]; exact List.getElem?_eq_getElem i9lt
                          · rw [hxj, hw8, ← hv9]
                          · rw [htb']; exact htb
                          · rw [htb', ← hfb']; exact hfb
                          · rw [← relE]; exact r0
                          · rw [← relE]; exact r8
                          · rw [← relE, ← enE]; exact hroom
                          · rw [← relE, ← enE, ← i11E]; exact htop
                        · have hbf : b = false := by simpa using hbt
                          subst hbf
                          simp at hi12
                          subst hi12
                          exact absurd hfc hne
                      · exact keep hsel
                    · exact keep hsel
                  · exact keep hsel
                · exact keep hsel
              · exact keep hsel
            · exact keep hsel
          · exact keep hsel
        · exact keep hsel
      · rw [_root_.if_neg hfc] at step
        cases Result.ok_injective step
    · rw [_root_.if_neg hlt] at step
      cases Result.ok_injective step
  · rintro ⟨arc, wk, fc, cc⟩ y ⟨hp, hov, inv⟩ step
    unfold certcheck_mach.path_check.alloc_word_loop1.body at step
    dsimp only at step hp hov inv
    by_cases hlt : cc < alloc.vec.Vec.len ps.mem
    · rw [_root_.if_pos hlt] at step
      by_cases hfc : fc = ssa_sym.sym.NONE
      · rw [_root_.if_pos hfc] at step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have := Result.ok_injective step; cases this
      · rw [_root_.if_neg hfc] at step
        cases Result.ok_injective step; exact inv
    · rw [_root_.if_neg hlt] at step
      cases Result.ok_injective step; exact inv

theorem bv_add_split (a b c : BitVec 64) : a + b = (a + c) + (b - c) := by bv_omega

theorem bv_sub_cancel_left (a b c : BitVec 64) : (a + b) - (a + c) = b - c := by bv_omega

/-- `saturating_add` of a non-negative sum below `2^62` is the sum. -/
theorem sat_add_exact {x y : Std.I64} (h0 : 0 ≤ x.val + y.val)
    (h1 : (core.num.I64.saturating_add x y).val < 2 ^ 62) :
    (core.num.I64.saturating_add x y).val = x.val + y.val := by
  have hx := x.hmin; have hx' := x.hmax; have hy := y.hmin; have hy' := y.hmax
  revert h0 h1 hx hx' hy hy'
  simp only [core.num.I64.saturating_add, IScalar.saturating_add, IScalar.val, BitVec.toInt_ofInt]
  simp only [IScalar.min, IScalar.max, IScalarTy.numBits]
  intro h0 h1 hx hx' hy hy'
  rw [Int.bmod_def] at h1 ⊢
  split at h1 <;> split <;> omega

/-- **The object's words in `hv`** (`alloc_word`'s found object): with the candidate facts, the
object starts 8-aligned at `ρ found` and its word `k` in `hv.stable` is `want[k]`'s word. -/
theorem aw_mem {ar0 ar3 T : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32} {ρ : Nat → BitVec 64}
    {hv : HeapView} (c : AwCand ar0 ar3 ps want size found) (hsz : size.val = 8 * want.val.length)
    (hvT : BeamcProofs.CertCheck.AddSound.SumVal ρ T) (pre : ar3.nodes.val <+: T.nodes.val)
    (no : ar3.overflow = false) (w8 : ∀ e ∈ ps.mem.val, e.2.1 = 8#u8)
    (mem : AllocExitMem ps ρ hv) (hne : ps.heap0 ≠ ssa_sym.sym.NONE) (hroom : 0 < ps.room.val)
    (hroomb : ps.room.val < 2 ^ 32) :
    (ρ found.val).toNat % 8 = 0 ∧
      ∀ k (hk : k < want.val.length),
        hv.stable ((ρ found.val).toNat + 8 * k) =
          some (UInt64.ofNat (ρ (want.val[k]).val).toNat) := by
  obtain ⟨arc, ar2, c, hc, h, off, t0, tf, w0, p1, p2, p3, o1, o2, hw0, hmc, hbf, hb0, hbh, r0, r8,
    rroom, rtop, hat⟩ := c
  have pT2 : ar2.nodes.val <+: T.nodes.val := p3.trans pre
  have no2 : ar2.overflow = false := ovf_false_of o2 no
  have pTc : arc.nodes.val <+: T.nodes.val := p2.trans pT2
  have av := addrVal_of_sum hvT pTc
  have ef : ρ found.val = ρ h.val + off.bv := BeamcProofs.CertCheck.MemReadSem.base_off_sound av hbf
  have e0 : ρ ps.heap0.val = ρ h.val + t0.bv := BeamcProofs.CertCheck.MemReadSem.base_off_sound av hb0
  have et : ρ ps.heap.val = ρ h.val + tf.bv := BeamcProofs.CertCheck.MemReadSem.base_off_sound av hbh
  set rel := core.num.I64.wrapping_sub off t0 with hrel
  set top := core.num.I64.wrapping_sub tf t0 with htopd
  have relbv : rel.bv = off.bv - t0.bv := by rw [hrel, core.num.I64.wrapping_sub_bv_eq]
  have topbv : top.bv = tf.bv - t0.bv := by rw [htopd, core.num.I64.wrapping_sub_bv_eq]
  have len1 : 1 ≤ want.val.length := by
    rcases (List.getElem?_eq_some_iff.mp hw0) with ⟨h0, -⟩; omega
  -- the sum `rel + size` does not saturate (it is at most the room, below 2^32)
  have hs := sat_add_exact (x := rel) (y := size) (by omega) (by omega)
  have hsz8 : 8 ≤ size.val := by omega
  have fsum : ρ found.val = ρ ps.heap0.val + rel.bv := by
    rw [ef, e0, relbv]; exact bv_add_split _ _ _
  have tsum : ρ ps.heap.val - ρ ps.heap0.val = top.bv := by
    rw [et, e0, topbv]; exact bv_sub_cancel_left _ _ _
  obtain ⟨al, bnd, M0, hM⟩ := mem hne hroom
  have reln : rel.bv.toNat = rel.val.toNat := by
    have hv0 : rel.val = rel.bv.toInt := rfl
    have := rel.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at hv0
    split at hv0 <;> omega
  have topn : top.bv.toNat = top.val.toNat := by
    have hv0 : top.val = top.bv.toInt := rfl
    have := top.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at hv0
    split at hv0 <;> omega
  have fn : (ρ found.val).toNat = (ρ ps.heap0.val).toNat + rel.val.toNat := by
    rw [fsum, BitVec.toNat_add, reln]; apply Nat.mod_eq_of_lt; omega
  refine ⟨by rw [fn]; omega, fun k hk => ?_⟩
  have ok1 := alloc_at_ok hat hvT pT2 no2 w8
  have rd := alloc_at_reads ok1 M0 k (by simpa [alloc.vec.Vec.deref] using hk)
  have ha : (ρ found.val).toNat + 8 * k < 2 ^ 64 := by rw [fn]; omega
  have hreg := hM ((ρ found.val).toNat + 8 * k) (by rw [fn]; omega) (by rw [fn]; omega)
    (by rw [fn]; omega) (by rw [fn, tsum, topn]; omega)
  rw [hreg]
  unfold BeamcProofs.Sim.Memory.words
  rw [_root_.if_pos ⟨by rw [fn]; omega, ha⟩]
  congr 2
  have addr : BitVec.ofNat 64 ((ρ found.val).toNat + 8 * k) = ρ h.val + (off.bv + BitVec.ofNat 64 (8 * k)) := by
    rw [← BitVec.add_assoc, ← ef]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 * k < 2 ^ 64 by omega), Nat.mod_eq_of_lt ha]
  rw [addr]
  simpa [alloc.vec.Vec.deref] using congrArg BitVec.toNat rd


end BeamcProofs.RouteB.Checker.ExitWords
