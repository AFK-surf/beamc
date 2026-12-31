import BeamcCore.CertCheck.Types
import BeamcProofs.CertCheck.LiveWalk
import BeamcProofs.CertCheck.AddSound
import BeamcProofs.SsaSym.Denote

/-! # Pending paired results and their pins (LV, BAR-RES-REPR)

A paired barrier result is the source value's `Val` node the pairing interned at the path start
(`bar_res`, `pair_results`). Until the tgt walk passes that barrier it is **pending**: no state
node holds it yet. P1's re-pin scheme (#1988) pins every pending result from the path start to the
word its call returns, a prophecy of the trajectory `pw` (like `cm` / `ma`), and keeps the pin
through collections (`GcMachAt.toK`, `*_keepPend`). At the barrier, the pin is the returned word the
barrier lemmas read (`pairRepr`, `regsOld`).

* `Pend ps y`: `y` is a paired result of a `bar_res` entry whose step the walk record `ps` has not
  yet passed (no `Bar` of that step in `ps.bars`).
* `PendPinned pw ar ps npin`: every pending result is a `Val k` leaf of the arena `ar`, pinned to the
  prophecy word of the SSA value `k`. The prophecy is keyed by the value, not by the node: the walk's
  invariant ranges over every accepted start arena, and one node number is different values in two
  of them (reviewer B, 12-22), while a path defines each value once (`paired_results` refuses a
  repeated one).
* `PendFree ps lits a`: no node the walk state `a` names, nor any literal, reaches a pending result
  (LV; P1's `PendOK` at a collection follows from it, a `Val` leaf not being a state node).
-/

namespace BeamcProofs.CertCheck.PendPin

open Aeneas Aeneas.Std
open BeamcCore.CertCheck

/-- `y` is a paired result of a barrier the walk record `ps` has not passed yet. -/
def Pend (ps : certcheck_mach.path_check.P) (y : Nat) : Prop :=
  ∃ e ∈ ps.bar_res.val, (∀ b ∈ ps.bars.val, b.step ≠ e.1) ∧ ∃ v ∈ e.2.val, v.val = y

/-- Node `y` of the arena is the leaf of the SSA value `k`. -/
def ValAt (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (y k : Nat) : Prop :=
  ∃ v : Std.U32, ar.nodes.val[y]? = some (.Val v) ∧ v.val = k

theorem ValAt.mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (pre : ar.nodes.val <+: ar'.nodes.val) {y k : Nat} (h : ValAt ar y k) : ValAt ar' y k := by
  obtain ⟨v, hv, hk⟩ := h
  exact ⟨v, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hv, hk⟩

/-- **What a path's calls return**, by the SSA value the source binds the result to (a prophecy of the
run): the word, and the value it represents (`none` for a call the run does not come back from). -/
abbrev Rets : Type := Nat → Option (BitVec 64 × Option BeamcProofs.Spec.FullVal)

/-- The returns of one path, for each of its runs' start arena and work (`TgtAt`'s `ar0`, `w0`): the run says
which register the call of a paired value left its word in. -/
abbrev PathRets : Type := BeamcCore.Opt.ssa_sym.sym.Arena → Std.U64 → Rets

/-- A path's memory at each slot (epoch, number of writes) of the walk, for each start arena and work of its runs: the
walk's states, and with them the slots, are read off the run from there. -/
abbrev PathCm : Type := BeamcCore.Opt.ssa_sym.sym.Arena → Std.U64 → Nat → Nat → Option BeamcProofs.Sim.Memory

/-- A path's memory at the opening of each epoch, for each start arena and work of its runs. -/
abbrev PathMa : Type := BeamcCore.Opt.ssa_sym.sym.Arena → Std.U64 → BeamcProofs.SsaSym.W.Openings

/-- The returned words. -/
def Rets.word (pw : Rets) (k : Nat) : Option (BitVec 64) := (pw k).map (·.1)

/-- The returned values. -/
def Rets.val (pw : Rets) (k : Nat) : Option BeamcProofs.Spec.FullVal := (pw k).bind (·.2)

/-- Every pending result is a value's leaf, pinned to the word the value's call returns (`pw`, a
prophecy of the run, by SSA value). -/
def PendPinned (pw : Nat → Option (BitVec 64)) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) (npin : Nat → Option (BitVec 64)) : Prop :=
  ∀ y, Pend ps y → (∃ j, ar.nodes.val[y]? = some (.Fresh j)) ∨
    ∃ k w, ValAt ar y k ∧ pw k = some w ∧ npin y = some w

/-- The prophecy read at the nodes of the arena `ar`: the word of `k` at a leaf `Val k`. -/
def pwAt (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (pw : Nat → Option (BitVec 64)) (y : Nat) :
    Option (BitVec 64) :=
  match ar.nodes.val[y]? with
  | some (.Val v) => pw v.val
  | _ => none

/-- `PendPinned` by nodes. -/
theorem pendPinned_iff {pw : Nat → Option (BitVec 64)} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {npin : Nat → Option (BitVec 64)} :
    PendPinned pw ar ps npin ↔ ∀ y, Pend ps y →
      (∃ j, ar.nodes.val[y]? = some (.Fresh j)) ∨ ∃ w, pwAt ar pw y = some w ∧ npin y = some w := by
  constructor
  · intro h y hy
    rcases h y hy with ⟨j, hj⟩ | ⟨k, w, ⟨v, hv, rfl⟩, h1, h2⟩
    · exact .inl ⟨j, hj⟩
    · exact .inr ⟨w, by simp [pwAt, hv, h1], h2⟩
  · intro h y hy
    rcases h y hy with ⟨j, hj⟩ | ⟨w, h1, h2⟩
    · exact .inl ⟨j, hj⟩
    · unfold pwAt at h1
      split at h1
      · rename_i v hv
        exact .inr ⟨v.val, w, ⟨v, hv, rfl⟩, h1, h2⟩
      · cases h1

/-- `PendPinned` survives a step that grows the arena and keeps the pending results' pins. -/
theorem PendPinned.keep {pw : Nat → Option (BitVec 64)} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {npin npin' : Nat → Option (BitVec 64)}
    (h : PendPinned pw ar ps npin) (pre : ar.nodes.val <+: ar'.nodes.val)
    (keep : ∀ y, Pend ps y → (∀ j, ar.nodes.val[y]? ≠ some (.Fresh j)) → npin' y = npin y) :
    PendPinned pw ar' ps npin' := fun y hy => by
  rcases h y hy with ⟨j, hj⟩ | ⟨k, w, hv, h1, h2⟩
  · exact .inl ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj⟩
  · have nF : ∀ j, ar.nodes.val[y]? ≠ some (.Fresh j) := fun j hj => by
      obtain ⟨v, hvv, -⟩ := hv; rw [hvv] at hj; cases hj
    exact .inr ⟨k, w, hv.mono pre, h1, (keep y hy nF).trans h2⟩

/-- Passing a barrier (a `Bar` pushed onto `bars`, `bar_res` unchanged) only shrinks `Pend`. -/
theorem Pend.of_push {ps ps' : certcheck_mach.path_check.P} (hr : ps'.bar_res = ps.bar_res)
    (hb : ∀ b ∈ ps.bars.val, b ∈ ps'.bars.val) {y : Nat} (h : Pend ps' y) : Pend ps y := by
  obtain ⟨e, he, hn, v, hv, rfl⟩ := h
  exact ⟨e, by rw [← hr]; exact he, fun b hb' => hn b (hb b hb'), v, hv, rfl⟩

/-- **No state node or literal reaches a pending result** (LV, for P1's `PendOK`): `LiveWalk`'s
cover and literal reach for the value-node predicate `¬ Pend ps`. -/
def PendFree (ps : certcheck_mach.path_check.P) (lits : certcheck_word.Lits)
    (a : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState) : Prop :=
  LiveWalk.Cov (fun i => ¬ Pend ps i) a.1 a.2 ∧
  LiveWalk.LitsRL (fun i => ¬ Pend ps i) a.1 lits ∧
  ∀ q ∈ ps.src_proj_words.val, LiveWalk.RL (fun i => ¬ Pend ps i) a.1 q.2.val

/-- **A pending result already means the value its call will return**, on both sides: in the source
valuation `Es` and in the walk's map `vn`. So neither changes when the call returns, and what earlier
epochs say of them stands (`Cut.Word.EpochOk`). -/
def PendVal (pw : Rets) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (Es : BeamcProofs.SsaSym.Env) : Prop :=
  ∀ y, Pend ps y → (∃ j, ar.nodes.val[y]? = some (.Fresh j)) ∨
    ∃ k, ValAt ar y k ∧ Es.val k = pw.val k ∧
      vn y = (pw.val k).map fun v => (BeamcProofs.SsaSym.valLane v, v)

theorem PendVal.of_push {pw : Rets} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {Es : BeamcProofs.SsaSym.Env} (h : PendVal pw ar ps vn Es) (pre : ar.nodes.val <+: ar'.nodes.val)
    (hr : ps'.bar_res = ps.bar_res) (hb : ∀ b ∈ ps.bars.val, b ∈ ps'.bars.val) :
    PendVal pw ar' ps' vn Es := fun y hy => by
  rcases h y (Pend.of_push hr hb hy) with ⟨j, hj⟩ | ⟨k, hv, h1, h2⟩
  · exact .inl ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj⟩
  · exact .inr ⟨k, hv.mono pre, h1, h2⟩

/-- `PendPinned` survives passing a barrier, for a pin that agrees on the still-pending results. -/
theorem PendPinned.of_push {pw : Nat → Option (BitVec 64)}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {npin npin' : Nat → Option (BitVec 64)} (h : PendPinned pw ar ps npin)
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (hr : ps'.bar_res = ps.bar_res) (hb : ∀ b ∈ ps.bars.val, b ∈ ps'.bars.val)
    (keep : ∀ y, Pend ps' y → (∀ j, ar.nodes.val[y]? ≠ some (.Fresh j)) → npin' y = npin y) :
    PendPinned pw ar' ps' npin' := fun y hy => by
  rcases h y (Pend.of_push hr hb hy) with ⟨j, hj⟩ | ⟨k, w, hv, h1, h2⟩
  · exact .inl ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj⟩
  · have nF : ∀ j, ar.nodes.val[y]? ≠ some (.Fresh j) := fun j hj => by
      obtain ⟨v, hvv, -⟩ := hv; rw [hvv] at hj; cases hj
    exact .inr ⟨k, w, hv.mono pre, h1, by rw [keep y hy nF]; exact h2⟩

end BeamcProofs.CertCheck.PendPin
