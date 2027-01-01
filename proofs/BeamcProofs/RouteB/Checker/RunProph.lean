import BeamcProofs.RouteB.Checker.WholeRun

/-!
# The run's prophecies (CMPMEM-PROPHECY, MEMAT-PROPHECY, PW-WORDS, RETS-TYPED; LV)

The walk's valuation reads three things of the run that is still to come: the memory at every slot (`cm`), the memory at
the opening of every epoch with the view it opens in (`ma`) and the word and value each paired call returns (`pw`). They are fixed before the
walk, per function, per traversal's start `k0`, per path and per accepted run's start `(ar0, w0)`; this file defines
them from the run and proves of them what the start and the steps ask.

* `atrav_det`: a traversal from `k0` is at one position after `i` steps, so `stateAt R k0 i` is the machine there;
* `CutOfPath.unique`: a path has one cut, so its target walk from `(ar0, w0)` has one running state at each index;
* `cmRun`, `maRun`: the machine's memory at the first index of the walk at the slot, in the epoch. Slots never go back
  (SLOT-MONO), so where a step opens a slot or an epoch the prophecy is the memory after the step (`slotOpens_run`,
  `epochOpens_run`), and at the start it is the start's (`startFacts_run`);
* `viewAt`: the heap view after the last step so far whose epoch joined the record's collections, the start's before
  one. An epoch's view is the one at its first index, so a comparison's epoch keeps the view before it;
* `pwRun`: `RetWord.pwOf` at the walk's own reads (`pw_run`).

`withRun R` is the run with its own prophecies. They read the trajectory, the boundaries, the cut points and the empty
steps, none of the prophecies the run `R` had.
-/

namespace BeamcProofs.RouteB.Checker.RunProph

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck
open BeamcProofs.CertCheck.CmpProphecyRun
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RetWord (pwOf pwOf_some retsTyped_pwOf)
open BeamcProofs.CertCheck.SlotRun (Next run_succ run_unique)
open BeamcProofs.CertCheck.SlotStep (slotLe_of_slotStep)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph runWithProph)
open BeamcProofs.RouteB.Checker.Walk (WState)
open BeamcProofs.RouteB.Checker.WholeRun
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-! ## One position per index of a traversal -/

/-- One step of a traversal: a hop in the frame, or a call that returned. -/
def Lands (R : WRun P mabi) (x x' : Nat × Nat) : Prop :=
  (∃ evs, R.T.hop R.B R.E x evs x' ∧ (R.T.st x'.1).frames.length = (R.T.st x.1).frames.length) ∨
    (R.Returns x x'.1 ∧ x'.2 = 0)

/-- **A step of a traversal has one landing**: a hop is the next boundary, and a call that returned passed boundaries
of deeper frames only. -/
theorem Lands.det {R : WRun P mabi} {x a b : Nat × Nat} (h : Lands R x a) (h' : Lands R x b) : a = b := by
  have key : ∀ {a b : Nat × Nat}, Lands R x a → Lands R x b → x.2 = R.E x.1 → a.1 ≤ b.1 := by
    intro a b h h' he
    rcases h with ⟨_, ⟨lt, -⟩ | ⟨-, -, -, -, none, -⟩, -⟩ | ⟨⟨-, -, -, -, ⟨kc, -, -, none, deep⟩, -⟩, -⟩
    · omega
    · by_contra hl
      rcases h' with ⟨_, ⟨lt, -⟩ | ⟨-, -, hlt, hB, -⟩, -⟩ | ⟨⟨-, hlt, hB, -⟩, -⟩
      · omega
      · exact none _ hlt (by omega) hB
      · exact none _ (by omega) (by omega) hB
    · by_contra hl
      have hb : x.1 < b.1 ∧ R.B b.1 ∧ (R.T.st b.1).frames.length = (R.T.st x.1).frames.length := by
        rcases h' with ⟨_, ⟨lt, -⟩ | ⟨-, -, hlt, hB, -⟩, hd⟩ | ⟨⟨-, hlt, hB, hd, -⟩, -⟩
        · omega
        · exact ⟨hlt, hB, hd⟩
        · exact ⟨by omega, hB, hd⟩
      rcases Nat.lt_or_ge kc b.1 with hk | hk
      · have := deep b.1 hk (by omega)
        omega
      · exact (none b.1 hb.1 hk).1 hb.2.1
  have two : ∀ {a : Nat × Nat}, Lands R x a → x.2 = R.E x.1 → a.2 = 0 := by
    intro a h he
    rcases h with ⟨_, ⟨lt, -⟩ | ⟨-, h0, -⟩, -⟩ | ⟨-, h0⟩
    · omega
    · exact h0
    · exact h0
  have low : ∀ {a : Nat × Nat}, Lands R x a → x.2 ≠ R.E x.1 → a = (x.1, x.2 + 1) := by
    intro a h he
    rcases h with ⟨_, ⟨-, e, -⟩ | ⟨e, -⟩, -⟩ | ⟨⟨e, -⟩, -⟩
    · exact e
    · exact absurd e he
    · exact absurd e he
  by_cases he : x.2 = R.E x.1
  · exact Prod.ext (Nat.le_antisymm (key h h' he) (key h' h he)) ((two h he).trans (two h' he).symm)
  · exact (low h he).trans (low h' he).symm

/-- A traversal's last step. -/
theorem atrav_succ {R : WRun P mabi} {k0 i : Nat} {x' : Nat × Nat} (h : R.ATrav k0 (i + 1) x') :
    ∃ x, R.ATrav k0 i x ∧ Lands R x x' := by
  cases h with
  | hop h hs _ hd => exact ⟨_, h, .inl ⟨_, hs, hd⟩⟩
  | call h hr _ => exact ⟨_, h, .inr ⟨hr, rfl⟩⟩

theorem atrav_zero {R : WRun P mabi} {k0 : Nat} {x : Nat × Nat} (h : R.ATrav k0 0 x) : x.1 = k0 ∧ R.Cut x := by
  cases h with
  | start h1 h2 _ => exact ⟨h1, h2⟩

/-- **A boundary has one cut point.** -/
def OneCut (R : WRun P mabi) : Prop := ∀ x y, R.Cut x → R.Cut y → x.1 = y.1 → x = y

/-- **A traversal from `k0` is at one position after `i` steps.** -/
theorem atrav_det {R : WRun P mabi} (one : OneCut R) {k0 : Nat} : ∀ {i : Nat} {x y : Nat × Nat},
    R.ATrav k0 i x → R.ATrav k0 i y → x = y
  | 0, x, y, h, h' => one x y (atrav_zero h).2 (atrav_zero h').2 ((atrav_zero h).1.trans (atrav_zero h').1.symm)
  | i + 1, x, y, h, h' => by
    obtain ⟨a, ha, la⟩ := atrav_succ h
    obtain ⟨b, hb, lb⟩ := atrav_succ h'
    obtain rfl := atrav_det one ha hb
    exact la.det lb

open Classical in
/-- **The machine after `i` steps of the traversal from `k0`.** -/
noncomputable def stateAt (R : WRun P mabi) (k0 i : Nat) : MachEv.State World :=
  if h : ∃ x, R.ATrav k0 i x then R.T.st h.choose.1 else R.T.st k0

theorem stateAt_eq {R : WRun P mabi} (one : OneCut R) {k0 i : Nat} {x : Nat × Nat} (h : R.ATrav k0 i x) :
    stateAt R k0 i = R.T.st x.1 := by
  have hex : ∃ x, R.ATrav k0 i x := ⟨x, h⟩
  unfold stateAt
  rw [dif_pos hex, atrav_det one hex.choose_spec h]

theorem stateAt_zero (R : WRun P mabi) (k0 : Nat) : stateAt R k0 0 = R.T.st k0 := by
  unfold stateAt
  split
  · next h => rw [(atrav_zero h.choose_spec).1]
  · rfl

/-! ## One running state per index of a walk -/

/-- **A path has one cut.** -/
theorem _root_.BeamcProofs.CertCheck.CutWalk.CutOfPath.unique {X : CutCtx World} {pi ci ci' : Usize}
    (h : CutOfPath X pi ci) (h' : CutOfPath X pi ci') : ci = ci' := by
  obtain ⟨h, l⟩ := h
  obtain ⟨h', l'⟩ := h'
  unfold certcheck_mach.path_check.path_of_cut at h h'
  obtain ⟨pc, hpc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨pc', hpc', h'⟩ := (bind_eq_ok _ _ _).mp h'
  rw [hpc] at hpc'
  obtain rfl := Result.ok_injective hpc'
  dsimp only at h h'
  by_cases h1 : alloc.vec.Vec.len pc.g_blocks = 1#usize
  · rw [if_pos h1] at h h'
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b', hb', h'⟩ := (bind_eq_ok _ _ _).mp h'
    rw [hb] at hb'
    obtain rfl := Result.ok_injective hb'
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨r', hr', h'⟩ := (bind_eq_ok _ _ _).mp h'
    rw [hr] at hr'
    obtain rfl := Result.ok_injective hr'
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', hc', h'⟩ := (bind_eq_ok _ _ _).mp h'
    simp only [lift] at hc hc'
    obtain rfl := Result.ok_injective hc
    obtain rfl := Result.ok_injective hc'
    have e : r = UScalar.cast .U32 ci := of_decide_eq_true (Result.ok_injective h)
    have e' : r = UScalar.cast .U32 ci' := of_decide_eq_true (Result.ok_injective h')
    have v := congrArg UScalar.val (e.symm.trans e')
    rw [UScalar.cast_val_eq, UScalar.cast_val_eq] at v
    simp only [UScalarTy.numBits] at v
    rw [Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt l'] at v
    exact UScalar.eq_of_val_eq v
  · rw [if_neg h1] at h
    cases Result.ok_injective h

/-- **One running state for each index of a path's target walk.** -/
theorem tgtAt_det {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat}
    {y y' : WState} {ps ps' : certcheck_mach.path_check.P} {l l' : certcheck_word.Lits}
    (h : TgtAt X pi ci ar0 w0 i y ps l) (hy : y.2.2.2.2 = true) (h' : TgtAt X pi ci ar0 w0 i y' ps' l')
    (hy' : y'.2.2.2.2 = true) : y = y' := by
  have hpc : pi.val < X.cert.cut.paths.val.length := by
    obtain ⟨a, -⟩ := id h
    exact a
  have hpx : pi.val < X.cert.paths.val.length := by
    obtain ⟨-, a, -⟩ := id h
    exact a
  have hs : ci.val < X.segs.val.length := by
    obtain ⟨-, -, a, -⟩ := id h
    exact a
  obtain ⟨x0, ps0, q0, qy, qy', h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hs h h'
  exact (run_unique h0 w hy w' hy').1

/-- The running state before a running state of the walk, one walk step back. -/
theorem tgtAt_back {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat}
    {z : WState} {ps' : certcheck_mach.path_check.P} {l : certcheck_word.Lits}
    (h : TgtAt X pi ci ar0 w0 (i + 1) z ps' l) (hz : z.2.2.2.2 = true) :
    ∃ y ps, TgtAt X pi ci ar0 w0 i y ps l ∧ y.2.2.2.2 = true ∧
      ∃ s choices cfg q q', Next s choices cfg y ps q z ps' q' := by
  obtain ⟨hpc, hpx, hs, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0,
    hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, hw⟩ := h
  obtain ⟨y, ps, q, hw', hy, n⟩ := run_succ hw hz
  exact ⟨y, ps, ⟨hpc, hpx, hs, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q,
    hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, hw'⟩, hy, _, _, _, _, _, n⟩

/-- **SLOT-MONO between two indices of one walk.** -/
theorem tgtAt_slotLe (R0 : Reads) {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {j : Nat} {z : WState} {pz : certcheck_mach.path_check.P} {lz : certcheck_word.Lits}
    (hz : TgtAt X pi ci ar0 w0 j z pz lz) (rz : z.2.2.2.2 = true) :
    ∀ {i : Nat}, j ≤ i → ∀ {y : WState} {ps : certcheck_mach.path_check.P} {l : certcheck_word.Lits},
      TgtAt X pi ci ar0 w0 i y ps l → y.2.2.2.2 = true → SlotLe (slotOf z.2.1) (slotOf y.2.1) := by
  intro i hi
  induction hi with
  | refl =>
    intro y ps l hy ry
    rw [tgtAt_det hz rz hy ry]
    exact slotLe_refl _
  | step _ ih =>
    intro y ps l hy ry
    obtain ⟨x, _, hx, rx, _, _, _, _, _, n⟩ := tgtAt_back hy ry
    exact slotLe_trans (ih hx rx) (slotLe_of_slotStep (n.slot R0))

/-- **The running states of path `pi`'s target walk from `(ar0, w0)`**, at the path's own cut. -/
def WalkAt (X : CutCtx World) (pi : Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64) (i : Nat) (y : WState) :
    Prop :=
  y.2.2.2.2 = true ∧ ∃ ci ps l, CutOfPath X pi ci ∧ TgtAt X pi ci ar0 w0 i y ps l

/-! ## The first index at which something holds of the walk -/

open Classical in
/-- The memory at the first index `i` with a walk state `y` of which `p` holds. -/
noncomputable def firstMem (T : Nat → WState → Prop) (mem : Nat → BeamcProofs.Sim.Memory) (p : WState → Prop) :
    Option BeamcProofs.Sim.Memory :=
  if h : ∃ i y, T i y ∧ p y then some (mem (Nat.find h)) else none

theorem firstMem_eq {T : Nat → WState → Prop} {mem : Nat → BeamcProofs.Sim.Memory} {p : WState → Prop}
    {i : Nat} {y : WState}
    (hT : T i y) (hp : p y) (no : ∀ j < i, ∀ z, T j z → ¬ p z) : firstMem T mem p = some (mem i) := by
  classical
  have h : ∃ i y, T i y ∧ p y := ⟨i, y, hT, hp⟩
  have e : Nat.find h = i := by
    refine Nat.le_antisymm (Nat.find_min' h ⟨y, hT, hp⟩) (Nat.le_of_not_lt fun lt => ?_)
    obtain ⟨z, a, b⟩ := Nat.find_spec h
    exact no _ lt z a b
  unfold firstMem
  rw [dif_pos h, e]

open Classical in
/-- The first index `i` with a walk state `y` of which `p` holds. -/
noncomputable def firstIdx (T : Nat → WState → Prop) (p : WState → Prop) : Nat :=
  if h : ∃ i y, T i y ∧ p y then Nat.find h else 0

theorem firstIdx_eq {T : Nat → WState → Prop} {p : WState → Prop} {i : Nat} {y : WState}
    (hT : T i y) (hp : p y) (no : ∀ j < i, ∀ z, T j z → ¬ p z) : firstIdx T p = i := by
  classical
  have h : ∃ i y, T i y ∧ p y := ⟨i, y, hT, hp⟩
  unfold firstIdx
  rw [dif_pos h]
  refine Nat.le_antisymm (Nat.find_min' h ⟨y, hT, hp⟩) (Nat.le_of_not_lt fun lt => ?_)
  obtain ⟨z, a, b⟩ := Nat.find_spec h
  exact no _ lt z a b

theorem firstIdx_spec {T : Nat → WState → Prop} {p : WState → Prop} {i : Nat} {y : WState} (hT : T i y) (hp : p y) :
    firstIdx T p ≤ i ∧ ∃ z, T (firstIdx T p) z ∧ p z := by
  classical
  have h : ∃ i y, T i y ∧ p y := ⟨i, y, hT, hp⟩
  unfold firstIdx
  rw [dif_pos h]
  exact ⟨Nat.find_min' h ⟨y, hT, hp⟩, Nat.find_spec h⟩

/-! ## The view an epoch opens in -/

/-- The walk's step from index `i` opens an epoch that joins the record's collections. -/
def OpensAt (X : CutCtx World) (pi : Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64) (i : Nat) : Prop :=
  ∃ ci y ps l y' ps' l', CutOfPath X pi ci ∧ TgtAt X pi ci ar0 w0 i y ps l ∧ TgtAt X pi ci ar0 w0 (i + 1) y' ps' l' ∧
    y.2.2.2.2 = true ∧ y'.2.2.2.2 = true ∧ y.2.1.epoch.val < y'.2.1.epoch.val ∧
    ps'.gc_epochs.val ≠ ps.gc_epochs.val

open Classical in
/-- The heap view after the last such step up to index `i`, the start's before one. -/
noncomputable def viewAt (R : WRun P mabi) (g k0 : Nat) (pi : Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64) :
    Nat → HeapView
  | 0 => MachEv.heapView (P.X g).arch (P.X g).prog (stateAt R k0 0)
  | i + 1 => if OpensAt (P.X g) pi ar0 w0 i then MachEv.heapView (P.X g).arch (P.X g).prog (stateAt R k0 (i + 1))
    else viewAt R g k0 pi ar0 w0 i

/-- **One record for each index of a path's target walk** (`tgtAt_det`). -/
theorem tgtAt_rec {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat}
    {y y' : WState} {ps ps' : certcheck_mach.path_check.P} {l l' : certcheck_word.Lits}
    (h : TgtAt X pi ci ar0 w0 i y ps l) (hy : y.2.2.2.2 = true) (h' : TgtAt X pi ci ar0 w0 i y' ps' l')
    (hy' : y'.2.2.2.2 = true) : ps = ps' := by
  have hpc : pi.val < X.cert.cut.paths.val.length := by
    obtain ⟨a, -⟩ := id h
    exact a
  have hpx : pi.val < X.cert.paths.val.length := by
    obtain ⟨-, a, -⟩ := id h
    exact a
  have hs : ci.val < X.segs.val.length := by
    obtain ⟨-, -, a, -⟩ := id h
    exact a
  obtain ⟨x0, ps0, q0, qy, qy', h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hs h h'
  exact (run_unique h0 w hy w' hy').2.1

theorem opensAt_iff {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat}
    {y y' : WState} {ps ps' : certcheck_mach.path_check.P} {l l' : certcheck_word.Lits} (hc : CutOfPath X pi ci)
    (h : TgtAt X pi ci ar0 w0 i y ps l) (h' : TgtAt X pi ci ar0 w0 (i + 1) y' ps' l') (r : y.2.2.2.2 = true)
    (r' : y'.2.2.2.2 = true) :
    OpensAt X pi ar0 w0 i ↔ y.2.1.epoch.val < y'.2.1.epoch.val ∧ ps'.gc_epochs.val ≠ ps.gc_epochs.val := by
  constructor
  · rintro ⟨c, z, pz, lz, z', pz', lz', cz, t, t', rz, rz', a, b⟩
    obtain rfl := cz.unique hc
    rw [tgtAt_det h r t rz, tgtAt_det h' r' t' rz', tgtAt_rec h r t rz, tgtAt_rec h' r' t' rz']
    exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    exact ⟨ci, y, ps, l, y', ps', l', hc, h, h', r, r', a, b⟩

/-- Within an epoch the view is one. -/
theorem viewAt_same (R0 : Reads) {R : WRun P mabi} {g k0 : Nat} {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} (hc : CutOfPath (P.X g) pi ci) {j : Nat} {z : WState}
    {pz : certcheck_mach.path_check.P} {lz : certcheck_word.Lits} (hz : TgtAt (P.X g) pi ci ar0 w0 j z pz lz)
    (rz : z.2.2.2.2 = true) :
    ∀ {i : Nat}, j ≤ i → ∀ {y : WState} {ps : certcheck_mach.path_check.P} {l : certcheck_word.Lits},
      TgtAt (P.X g) pi ci ar0 w0 i y ps l → y.2.2.2.2 = true → z.2.1.epoch.val = y.2.1.epoch.val →
      viewAt R g k0 pi ar0 w0 i = viewAt R g k0 pi ar0 w0 j := by
  intro i hi
  induction hi with
  | refl => intro y ps l _ _ _; rfl
  | step hle ih =>
    intro y ps l hy ry e
    obtain ⟨x, px, hx, rx, _, _, _, _, _, n⟩ := tgtAt_back hy ry
    have a := tgtAt_slotLe R0 hz rz hle hx rx
    have b := slotLe_of_slotStep (n.slot R0)
    unfold SlotLe slotOf at a b
    dsimp only at a b
    have ex : z.2.1.epoch.val = x.2.1.epoch.val := by omega
    refine Eq.trans (if_neg fun h => ?_) (ih hx rx ex)
    have := ((opensAt_iff hc hx hy rx ry).mp h).1
    omega

/-! ## The prophecies -/

/-- The run's memory at the first index of the walk at a slot. -/
noncomputable def cmRun (R : WRun P mabi) (g k0 : Nat) (pi : Usize) : BeamcProofs.CertCheck.PendPin.PathCm :=
  fun ar0 w0 e n => firstMem (WalkAt (P.X g) pi ar0 w0) (fun i => (stateAt R k0 i).m.mem)
    fun y => slotOf y.2.1 = (e, n)

/-- The run's memory at the first index of the walk in an epoch, and the view there. -/
noncomputable def maRun (R : WRun P mabi) (g k0 : Nat) (pi : Usize) : BeamcProofs.CertCheck.PendPin.PathMa :=
  fun ar0 w0 =>
    ⟨fun e => firstMem (WalkAt (P.X g) pi ar0 w0) (fun i => (stateAt R k0 i).m.mem) fun y => y.2.1.epoch.val = e,
      fun e => viewAt R g k0 pi ar0 w0 (firstIdx (WalkAt (P.X g) pi ar0 w0) fun y => y.2.1.epoch.val = e)⟩

open Classical in
/-- The machine after `i` steps as path `pi`'s walk from `(ar0, w0)` reads it. -/
noncomputable def readAt (R : WRun P mabi) (g k0 : Nat) (pi ci : Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 : U64) (i : Nat) : Reads :=
  if h : ∃ y, WalkAt (P.X g) pi ar0 w0 i y then
    Reads.ofState (seen (P.X g) (P.W g) ci (stateAt R k0 i) h.choose).m
  else Reads.ofState (stateAt R k0 i).m

open Classical in
/-- The cut a path starts at. -/
noncomputable def cutOf (X : CutCtx World) (pi : Usize) : Usize :=
  if h : ∃ ci, CutOfPath X pi ci then h.choose else 0#usize

theorem cutOf_eq {X : CutCtx World} {pi ci : Usize} (h : CutOfPath X pi ci) : cutOf X pi = ci := by
  have hex : ∃ ci, CutOfPath X pi ci := ⟨ci, h⟩
  unfold cutOf
  rw [dif_pos hex]
  exact hex.choose_spec.unique h

/-- What the calls of the walk return, read at the walk's own reads. -/
noncomputable def pwRun (R : WRun P mabi) (g k0 : Nat) (pi : Usize) : BeamcProofs.CertCheck.PendPin.PathRets :=
  pwOf (P.X g) (readAt R g k0 pi (cutOf (P.X g) pi))
    (fun i => MachEv.heapView (P.X g).arch (P.X g).prog (stateAt R k0 i)) (cutOf (P.X g) pi) pi

/-- **The run with its own prophecies.** -/
noncomputable def withRun (R : WRun P mabi) : WRun (withProph P (cmRun R) (maRun R) (pwRun R)) mabi :=
  runWithProph R (cmRun R) (maRun R) (pwRun R)

/-- The events of a step read none of the prophecies. -/
theorem atrav_withProph {R : WRun P mabi} {cm ma pw} {k0 i : Nat} {x : Nat × Nat}
    (h : (runWithProph R cm ma pw).ATrav k0 i x) : R.ATrav k0 i x := by
  induction h with
  | start h1 h2 h3 => exact .start h1 h2 h3
  | hop _ hs nc hd ih =>
    rcases hs with ⟨a, b, -, d⟩ | ⟨a, b, c1, c2, c3, c4, -⟩
    · exact .hop ih (.inl ⟨a, b, rfl, d⟩) nc hd
    · exact .hop ih (.inr ⟨a, b, c1, c2, c3, c4, rfl⟩) nc hd
  | call _ hr nc ih => exact .call ih hr nc

/-! ## What the steps ask -/

section Steps
variable {R : WRun P mabi} {g k0 i : Nat} {k' : Nat × Nat}

/-- Two running states of one walk, the first at another slot: no earlier state is at the second's slot. -/
theorem slot_new (R0 : Reads) {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
    {y y' : WState} {ps ps' : certcheck_mach.path_check.P} {l l' : certcheck_word.Lits} (hc : CutOfPath X pi ci)
    (h : TgtAt X pi ci ar0 w0 i y ps l) (h' : TgtAt X pi ci ar0 w0 (i + 1) y' ps' l') (r : y.2.2.2.2 = true)
    (r' : y'.2.2.2.2 = true) {j : Nat} (hj : j < i + 1) {z : WState} (hz : WalkAt X pi ar0 w0 j z) :
    SlotLe (slotOf z.2.1) (slotOf y.2.1) ∧ SlotLe (slotOf y.2.1) (slotOf y'.2.1) := by
  obtain ⟨rz, c, pz, lz, cz, tz⟩ := hz
  obtain rfl := cz.unique hc
  exact ⟨tgtAt_slotLe R0 tz rz (Nat.le_of_lt_succ hj) h r, tgtAt_slotLe R0 h r (Nat.le_succ i) h' r'⟩

/-- **Where a step opens a slot the prophecy `cm` is the memory after it** (CMPMEM-PROPHECY). -/
theorem slotOpens_run (R0 : Reads) (one : OneCut R) (h' : R.ATrav k0 (i + 1) k') (c : Nat) (π' : Nat → Nat) :
    SlotOpens (P.X g) c (cmRun R g k0) π' i (R.T.st k'.1) := by
  intro pi ci ar0 w0 tr hp y ps l y' ps' l' h h1 r r' ne
  have hc : CutOfPath (P.X g) pi ci := by
    obtain ⟨-, ⟨_, _, _, _, _, hc, -⟩, -⟩ := hp
    exact hc
  unfold SlotMem cmRun
  refine Eq.trans (firstMem_eq (i := i + 1) (y := y') ⟨r', ci, ps', l', hc, h1⟩ rfl fun j hj z hz e => ?_)
    (by rw [stateAt_eq one h'])
  obtain ⟨a, b⟩ := slot_new R0 hc h h1 r r' hj hz
  have e' : slotOf z.2.1 = slotOf y'.2.1 := e
  rw [e'] at a
  exact ne (slotLe_antisymm a b)

/-- **Where a step opens an epoch the prophecy `ma` is the memory after it** (MEMAT-PROPHECY), in the view after it
if the epoch joins the record's collections, else in the view of the epoch before: `memOpen` at a barrier, at a
collection and at a comparison. -/
theorem epochOpens_run (R0 : Reads) (one : OneCut R) (h' : R.ATrav k0 (i + 1) k') {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} (hA : Accepted (P.X g) pi ci ar0 w0) {y y' : WState}
    {ps ps' : certcheck_mach.path_check.P} {l l' : certcheck_word.Lits} (h : TgtAt (P.X g) pi ci ar0 w0 i y ps l)
    (h1 : TgtAt (P.X g) pi ci ar0 w0 (i + 1) y' ps' l') (r : y.2.2.2.2 = true) (r' : y'.2.2.2.2 = true)
    (lt : y.2.1.epoch.val < y'.2.1.epoch.val) :
    maRun R g k0 pi ar0 w0 y'.2.1.epoch.val = some (R.T.st k'.1).m.mem ∧
      (ps'.gc_epochs.val ≠ ps.gc_epochs.val → (maRun R g k0 pi ar0 w0).view y'.2.1.epoch.val =
        MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1)) ∧
      (ps'.gc_epochs.val = ps.gc_epochs.val → (maRun R g k0 pi ar0 w0).view y'.2.1.epoch.val =
        (maRun R g k0 pi ar0 w0).view y.2.1.epoch.val) := by
  have hc : CutOfPath (P.X g) pi ci := by
    obtain ⟨_, _, _, _, _, hc, -⟩ := hA
    exact hc
  have w1 : WalkAt (P.X g) pi ar0 w0 (i + 1) y' := ⟨r', ci, ps', l', hc, h1⟩
  have no : ∀ j < i + 1, ∀ z, WalkAt (P.X g) pi ar0 w0 j z → ¬ z.2.1.epoch.val = y'.2.1.epoch.val := by
    intro j hj z hz e
    obtain ⟨a, -⟩ := slot_new R0 hc h h1 r r' hj hz
    unfold SlotLe slotOf at a
    dsimp only at a
    omega
  have new : (maRun R g k0 pi ar0 w0).view y'.2.1.epoch.val = viewAt R g k0 pi ar0 w0 (i + 1) :=
    congrArg (viewAt R g k0 pi ar0 w0) (firstIdx_eq (p := fun z => z.2.1.epoch.val = y'.2.1.epoch.val) w1 rfl no)
  refine ⟨?_, fun ne => ?_, fun eq => ?_⟩
  · unfold maRun
    exact Eq.trans (firstMem_eq (mem := fun i => (stateAt R k0 i).m.mem)
      (p := fun z => z.2.1.epoch.val = y'.2.1.epoch.val) (i := i + 1) (y := y') w1 rfl no)
      (by rw [stateAt_eq one h'])
  · rw [new]
    refine Eq.trans (if_pos ((opensAt_iff hc h h1 r r').mpr ⟨lt, ne⟩)) ?_
    rw [stateAt_eq one h']
  · rw [new]
    refine Eq.trans (if_neg fun o => ((opensAt_iff hc h h1 r r').mp o).2 eq) ?_
    obtain ⟨le, z, ⟨rz, c, pz, lz, cz, tz⟩, ez⟩ :=
      firstIdx_spec (T := WalkAt (P.X g) pi ar0 w0) (p := fun z => z.2.1.epoch.val = y.2.1.epoch.val)
        ⟨r, ci, ps, l, hc, h⟩ rfl
    obtain rfl := cz.unique hc
    exact viewAt_same R0 hc tz rz le h r ez

/-- **The call prophecy at a call's return** (`CallRuns.tgt`, `TgtRuns`): it is `pwOf` at the walk's reads, which after
step `i` are the machine's at the return. -/
theorem pw_run (one : OneCut R) (h' : R.ATrav k0 (i + 1) k') {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : U64} (hA : Accepted (P.X g) pi ci ar0 w0) {y' : WState} {ps' : certcheck_mach.path_check.P}
    {l' : certcheck_word.Lits} (h1 : TgtAt (P.X g) pi ci ar0 w0 (i + 1) y' ps' l') (r' : y'.2.2.2.2 = true) :
    ∃ RR H, pwRun R g k0 pi = pwOf (P.X g) RR H ci pi ∧
      H (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) y').m := by
  have hc : CutOfPath (P.X g) pi ci := by
    obtain ⟨_, _, _, _, _, hc, -⟩ := hA
    exact hc
  refine ⟨readAt R g k0 pi ci, fun i => MachEv.heapView (P.X g).arch (P.X g).prog (stateAt R k0 i), ?_, ?_, ?_⟩
  · unfold pwRun
    rw [cutOf_eq hc]
  · dsimp only
    rw [stateAt_eq one h']
  · have hex : ∃ y, WalkAt (P.X g) pi ar0 w0 (i + 1) y := ⟨y', r', ci, ps', l', hc, h1⟩
    obtain ⟨rz, c, pz, lz, cz, tz⟩ := hex.choose_spec
    obtain rfl := cz.unique hc
    unfold readAt
    rw [dif_pos hex, stateAt_eq one h', ← tgtAt_det h1 r' tz rz]

end Steps

/-! ## What the start asks -/

theorem running_zero {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {y : WState}
    {ps : certcheck_mach.path_check.P} {l : certcheck_word.Lits} (h : TgtAt X pi ci ar0 w0 0 y ps l) :
    y.2.2.2.2 = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := h
  obtain ⟨rfl, -⟩ := WalkRun.zero hw rfl
  rfl

/-- **`StartFacts` of a run with its own prophecies.** What the entry view reads (`sees`), the off-heap words
(`off`) and that the view is the machine's (`hview`) are the cut's (`CutFrame.CutHeap`), the contract's locations (`sorted`) the acceptance's. Left: the preamble's
reads (`reads`, START-NODES). -/
theorem startFacts_run (R : WRun P mabi) {g c k : Nat} {pin : EntryPin}
    (sees : pin.view.Sees (P.X g).prog.literals)
    (off : MachEv.OffInMem (P.X g).prog (R.T.st k))
    (hview : pin.view = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k))
    (fin : ∀ a, (((R.T.st k).proc.off a).orElse fun _ => (P.X g).prog.literals a).isSome → a + 8 ≤ 2 ^ 64)
    (sorted : ∀ ct, (P.X g).cert.contracts.val[c]? = some ct → certcheck_mach.path_check.locs_sorted ct = ok true)
    (reads : BeamcProofs.CertCheck.PendFreeStart.StartReads (P.X g) c)
    (smSound : BeamcProofs.CertCheck.CutWalk.SmSound (P.X g) c) :
    StartFacts (withRun R) g c pin k where
  smSound := smSound
  side := {
    sees := sees
    off := off
    fin := fun a x h => by
      have hlt := ((R.T.st k).m.regs (P.X g).arch.heapReg).isLt
      simp only [MachEv.heapView] at h
      split at h
      · cases h
      · split at h
        · rename_i hr; omega
        · exact fin a (by simpa [withRun, withProph, runWithProph] using congrArg Option.isSome h)
    sorted := sorted
    mem := fun pi ci ar0 w0 y ps l _ hA h => by
      obtain ⟨_, _, _, _, _, hc, -⟩ := hA
      have w0' : WalkAt (P.X g) pi ar0 w0 0 y := ⟨running_zero h, ci, ps, l, hc, h⟩
      refine ⟨?_, ?_⟩
      · show (maRun R g k pi ar0 w0).mem y.2.1.epoch.val = some (R.T.st k).m.mem
        unfold maRun
        exact Eq.trans (firstMem_eq (mem := fun i => (stateAt R k i).m.mem)
          (p := fun z => z.2.1.epoch.val = y.2.1.epoch.val) (i := 0) (y := y) w0' rfl
          fun j hj => absurd hj (Nat.not_lt_zero j)) (by rw [stateAt_zero])
      · show viewAt R g k pi ar0 w0 (firstIdx _ _) = _
        rw [firstIdx_eq (p := fun z => z.2.1.epoch.val = y.2.1.epoch.val) (i := 0) (y := y) w0' rfl
          fun j hj => absurd hj (Nat.not_lt_zero j), hview]
        show MachEv.heapView _ _ (stateAt R k 0) = _
        rw [stateAt_zero]
    slot := fun pi ci ar0 w0 y ps l _ hA h => by
      obtain ⟨_, _, _, _, _, hc, -⟩ := hA
      show cmRun R g k pi ar0 w0 y.2.1.epoch.val y.2.1.mem.val.length = some (R.T.st k).m.mem
      unfold cmRun
      exact Eq.trans (firstMem_eq (i := 0) (y := y) ⟨running_zero h, ci, ps, l, hc, h⟩ rfl
        fun j hj => absurd hj (Nat.not_lt_zero j)) (by rw [stateAt_zero]) }
  words := fun pi _ ar0 w0 _ _ _ _ _ _ _ n _ _ => by
    show ∃ w, (pwRun R g k pi ar0 w0).word n.val = some w
    unfold pwRun
    exact pwOf_some _ _ _ _ pi ar0 w0 n.val
  typed := fun pi ar0 w0 => by
    show BeamcProofs.CertCheck.PendFreeStart.RetsTyped (P.X g).f (pwRun R g k pi ar0 w0)
    unfold pwRun
    exact retsTyped_pwOf _ _ _ _ pi ar0 w0
  reads := reads

/-- The cut points of a run are one per boundary (`EmptySteps.CutAt`). -/
theorem oneCut_of {R : WRun P mabi} (hC : R.Cut = EmptySteps.CutAt P R.T.st) : OneCut R := by
  rw [OneCut, hC]
  rintro ⟨x, a⟩ ⟨y, b⟩ ⟨-, h⟩ ⟨-, h'⟩ e
  dsimp only at h h' e
  subst e
  rw [h, h']

end BeamcProofs.RouteB.Checker.RunProph
