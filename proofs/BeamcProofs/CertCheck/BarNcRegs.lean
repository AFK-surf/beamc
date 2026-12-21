import BeamcProofs.CertCheck.FinishBarrierRun
import BeamcProofs.CertCheck.ApplyGcSpec
import BeamcProofs.CertCheck.TgtBarrier

/-! # BAR-NC-REGS, `freshOne` (LV): a non-collecting barrier's new node is held by one register

`EventBarrier.NcPrem`'s `freshOne`: after an accepted non-collecting barrier, a node the event made
(at or above `ar1`'s length, `ar1` the arena after the results' growth) is held by at most one
register. A non-collecting barrier's `barrier_gc_step` leaves the state (`barrierGc_nc`); before
the write loop every register holds a node below `ar1`'s length, and the writes' values are results
(below it); so P1's `freshOne_of_loop2` applies with `n = |ar1|`.
-/

namespace BeamcProofs.CertCheck.BarNcRegs

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.RegFile

/-- **A non-collecting barrier's `barrier_gc_step` leaves the arena and the state.** -/
theorem barrierGc_nc {ar ar2 : Arena} {st st2 : MState} {kind : opt_verify.seg.StepKind}
    {ws : Slice opt_verify.seg.Write} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (hc : ∀ op imm args roots, kind = .Barrier op imm args roots →
      certcheck_mach.barrier_collects op = ok false)
    (h : certcheck_mach.barrier_gc_step ar st kind ws = ok (some c, ar2, st2)) :
    ar2 = ar ∧ st2 = st := by
  unfold certcheck_mach.barrier_gc_step at h
  cases kind with
  | Barrier op imm args roots =>
    try dsimp only at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [hc op imm args roots rfl] at hb
    cases Result.ok_injective hb
    split at h
    · rename_i hbt; cases hbt
    · obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h <;>
      (have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨-, rfl, rfl⟩ := e
       exact ⟨rfl, rfl⟩)
  | _ =>
    try dsimp only at h
    have e := Result.ok_injective h
    simp at e

/-- **`freshOne`** for an accepted non-collecting barrier: `finish_barrier` from `(ar1, st)` whose
registers hold nodes below `|ar1|` (`below`), sorted (`srt`), with results below `|ar1|` (`resIn`),
ending without overflow (`no`). -/
theorem freshOne_nc {s : opt_verify.seg.Segment} {ar1 ar2 : Arena} {st st2 : MState}
    {step : U32} {results terms : Slice U32} {cur cur2 : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar1 s st step results terms cur = ok (true, ar2, st2, cur2))
    (hc : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false)
    (srt : Sorted st.regs.val)
    (below : ∀ r y, RegHolds st r y → y < ar1.nodes.val.length)
    (resIn : ∀ t ∈ results.val, t.val < ar1.nodes.val.length)
    (no : ar2.overflow = false) :
    ∀ r r' y, RegHolds st2 r y → RegHolds st2 r' y → ar1.nodes.val.length ≤ y → r = r' := by
  obtain ⟨stp, ws, c, arA, stA, st2', v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 h
      (fun stp c a1 s1 ws hs hg => by
        obtain ⟨-, hS⟩ := barrierGc_nc (hc stp hs) hg
        rw [hS]; exact srt)
  obtain ⟨hstp, hg, hst2, -, -, ⟨v1, -, est'⟩, wlen, wall, hl2, srtA, -⟩ := run
  obtain ⟨hA, hS⟩ := barrierGc_nc (hc stp hstp) hg
  subst arA
  subst stA
  obtain ⟨ie, ve, -, -, est2⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
  have one := BeamcProofs.CertCheck.FinishBarrierRun.freshOne_of_loop2
    (n := ar1.nodes.val.length) (by rw [est2]; exact srtA) (le_refl _)
    (fun r y hr => by
      obtain ⟨e, he, h1, h2⟩ := hr
      exact below r y ⟨e, by rw [est2] at he; exact he, h1, h2⟩)
    (fun r1 r2 y hr1 _ hy => by
      obtain ⟨e, he, h1, h2⟩ := hr1
      have := below r1 y ⟨e, by rw [est2] at he; exact he, h1, h2⟩
      omega)
    (fun j hj hne => by
      have hj' : j < stp.writes.val.length := by omega
      exact resIn _ ((wall j hj hj').2.2 hne))
    hl2 no
  intro r r' y h1 h2 hy
  rw [est'] at h1 h2
  exact one r r' y h1 h2 hy

/-- **`regsOld`** (BAR-NC-REGS, `EventBarrier.NcPrem`) for an accepted non-collecting barrier: a
register holding an old node after it either kept its node, and its word by the call (`keepW`), or
holds a result, `Fresh` or `Val` (`resKind`), whose pin or composer word is the register's word
after the call (`retW`). Named premises: `keepW` (the call keeps the registers that hold a node
before it and that the step does not write: the barrier row's clobber set, machine side) and `retW` (the composer's words `fz` / the
re-pinned paired results are the words the call returns, BAR-RES-REPR / COMPOSE-CUT-TRACE). -/
theorem regsOld_nc {s : opt_verify.seg.Segment} {ar1 ar2 : Arena} {st st2 : MState}
    {step : U32} {results terms : Slice U32} {cur cur2 : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar1 s st step results terms cur = ok (true, ar2, st2, cur2))
    (hc : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false)
    (srt : Sorted st.regs.val) (no : ar2.overflow = false)
    (resKind : ∀ t ∈ results.val, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) ∨
      ∃ k, ar1.nodes.val[t.val]? = some (.Val k))
    {R R' : BeamcProofs.SsaSym.W.Reads} {pin fz : Nat → Option (BitVec 64)}
    (keepW : ∀ r y, RegHolds st r y →
      (∀ stp, s.steps.val[step.val]? = some stp → ∀ j (hj : j < stp.writes.val.length),
        ∀ r' : U32, stp.writes.val[j].loc = .Reg r' → r'.val ≠ r) → R'.reg r = R.reg r)
    (retW : ∀ r (y : U32), y ∈ results.val → RegHolds st2 r y.val →
      ((pin y.val).or (fz y.val)) = some (R'.reg r)) :
    ∀ r y, RegHolds st2 r y → y < ar1.nodes.val.length →
      (RegHolds st r y ∧ R'.reg r = R.reg r) ∨
      (((pin y).or (fz y)) = some (R'.reg r) ∧ ((∃ k, ar1.nodes.val[y]? = some (.Fresh k)) ∨
        ∃ k, ar1.nodes.val[y]? = some (.Val k))) := by
  intro r y hr hy
  obtain ⟨stp, ws, c, arA, stA, st2', v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 h
      (fun stp c a1 s1 ws hs hg => by
        obtain ⟨-, hS⟩ := barrierGc_nc (hc stp hs) hg
        rw [hS]; exact srt)
  obtain ⟨hstp, hg, hst2, -, wi, ⟨v1, -, est'⟩, wlen, wall, -, -, -⟩ := run
  obtain ⟨hA, hS⟩ := barrierGc_nc (hc stp hstp) hg
  subst arA
  subst stA
  obtain ⟨ie, ve, -, -, est2⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
  obtain ⟨-, -, -, -, -, hregs⟩ := wi
  have hr3 : RegHolds st3 r y := by
    obtain ⟨e, he, h1, h2⟩ := hr
    exact ⟨e, by rw [est'] at he; exact he, h1, h2⟩
  rcases hregs r y hr3 with ⟨hold, hnw⟩ | ⟨j, -, hjl, hw, ⟨hne, hyv⟩ | ⟨-, hyv⟩⟩
  · left
    have hst : RegHolds st r y := by
      obtain ⟨e, he, h1, h2⟩ := hold
      exact ⟨e, by rw [est2] at he; exact he, h1, h2⟩
    refine ⟨hst, keepW r y hst fun stp' hs' j hj r' hl hrr => ?_⟩
    · rw [hstp] at hs'
      cases hs'
      exact hnw j (by omega) ⟨by omega, r', by rw [(wall j (by omega) hj).1]; exact hl, hrr⟩
  · right
    have hin : ws.val[j].val ∈ results.val := (wall j hjl (by omega)).2.2 hne
    have hry : RegHolds st2 r ws.val[j].val.val := by rw [← hyv]; exact hr
    refine ⟨by rw [hyv]; exact retW r _ hin hry, ?_⟩
    rw [hyv]
    exact resKind _ hin
  · exfalso
    rcases hyv with hyv | hyv
    · omega
    · rw [no] at hyv
      cases hyv

/-- **The composer's words `fz`** at a non-collecting barrier (BAR-NC-REGS): on a node the event's
results made (`[|ar|, |ar1|)`), the word a register holding it has after the call; nothing
elsewhere. -/
noncomputable def fzOf (ar ar1 : Arena) (st2 : MState) (R' : BeamcProofs.SsaSym.W.Reads) :
    Nat → Option (BitVec 64) :=
  open Classical in fun x =>
    if ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length then
      (if h : ∃ r, RegHolds st2 r x then some (R'.reg (Classical.choose h)) else none)
    else none

/-- **`fzNew`** (`EventBarrier.NcPrem`): `fzOf` is only on the event's new result nodes. -/
theorem fzNew_of (ar ar1 : Arena) (st2 : MState) (R' : BeamcProofs.SsaSym.W.Reads) :
    ∀ x w, fzOf ar ar1 st2 R' x = some w →
      ar.nodes.val.length ≤ x ∧ x < ar1.nodes.val.length := by
  intro x w h
  unfold fzOf at h
  split at h
  · rename_i hx; exact hx
  · cases h

/-- `fzOf` at a new result node a register holds is the word of a register holding it: when every
register holding it holds one word after the call (`oneW`), it is that register's word. -/
theorem fzOf_reg {ar ar1 : Arena} {st2 : MState} {R' : BeamcProofs.SsaSym.W.Reads} {r y : Nat}
    (hy : ar.nodes.val.length ≤ y ∧ y < ar1.nodes.val.length) (hr : RegHolds st2 r y)
    (oneW : ∀ r', RegHolds st2 r' y → R'.reg r' = R'.reg r) :
    fzOf ar ar1 st2 R' y = some (R'.reg r) := by
  unfold fzOf
  rw [if_pos hy, dif_pos ⟨r, hr⟩]
  exact congrArg some (oneW _ (Classical.choose_spec (⟨r, hr⟩ : ∃ r, RegHolds st2 r y)))

/-- **One register per new result** after an accepted non-collecting barrier (`retW`'s `Fresh`
half, with `fzOf_reg`): a result at or above `n0` (the event's arena: no register held it before,
`belowA`) is held only by the register written with it; the results at or above `n0` are distinct
(`nd`) and loop 0 binds them to the writes in order (`Mono`). -/
theorem regOne_nc {s : opt_verify.seg.Segment} {ar1 ar2 : Arena} {st st2 : MState}
    {step : U32} {results terms : Slice U32} {cur cur2 : certcheck_mach.Cursor}
    (h : certcheck_mach.finish_barrier ar1 s st step results terms cur = ok (true, ar2, st2, cur2))
    (hc : ∀ stp, s.steps.val[step.val]? = some stp → ∀ op imm args roots,
      stp.kind = .Barrier op imm args roots → certcheck_mach.barrier_collects op = ok false)
    (srt : Sorted st.regs.val) (no : ar2.overflow = false) {n0 : Nat}
    (belowA : ∀ r y, RegHolds st r y → y < n0)
    (resIn : ∀ t ∈ results.val, t.val < ar1.nodes.val.length)
    (sm : ar1.nodes.val.length ≤ 4294967295)
    (nd : ∀ m1 m2 (h1 : m1 < results.val.length) (h2 : m2 < results.val.length),
      results.val[m1] = results.val[m2] → n0 ≤ results.val[m1].val → m1 = m2) :
    ∀ r r' (y : U32), y ∈ results.val → n0 ≤ y.val → RegHolds st2 r y.val →
      RegHolds st2 r' y.val → r = r' := by
  intro r r' y hyr hy hr hr'
  obtain ⟨stp, ws, c, arA, stA, st2', v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 h
      (fun stp c a1 s1 ws hs hg => by
        obtain ⟨-, hS⟩ := barrierGc_nc (hc stp hs) hg
        rw [hS]; exact srt)
  obtain ⟨hstp, hg, hst2, -, wi, ⟨v1, -, est'⟩, wlen, wall, -, -, ⟨k, mono⟩⟩ := run
  obtain ⟨hA, hS⟩ := barrierGc_nc (hc stp hstp) hg
  subst arA
  subst stA
  obtain ⟨ie, ve, -, -, est2⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst2
  obtain ⟨-, -, -, -, -, hregs⟩ := wi
  have hylt : y.val < ar1.nodes.val.length := resIn y hyr
  have written : ∀ q, RegHolds st2 q y.val → ∃ j, ∃ (hj : j < ws.val.length),
      BeamcProofs.CertCheck.FinishBarrier.WritesReg ws.val j q ∧ ws.val[j].val = y := by
    intro q hq
    have hq3 : RegHolds st3 q y.val := by
      obtain ⟨e, he, h1, h2⟩ := hq
      exact ⟨e, by rw [est'] at he; exact he, h1, h2⟩
    rcases hregs q y.val hq3 with ⟨hold, -⟩ | ⟨j, -, hjl, hw, ⟨-, hyv⟩ | ⟨-, hyv⟩⟩
    · exfalso
      obtain ⟨e, he, h1, h2⟩ := hold
      have := belowA q y.val ⟨e, by rw [est2] at he; exact he, h1, h2⟩
      omega
    · exact ⟨j, hjl, hw, UScalar.eq_of_val_eq hyv.symm⟩
    · exfalso
      rcases hyv with hyv | hyv
      · omega
      · rw [no] at hyv; cases hyv
  obtain ⟨j1, hj1, hw1, hv1⟩ := written r hr
  obtain ⟨j2, hj2, hw2, hv2⟩ := written r' hr'
  have hnn : ws.val[j1].val ≠ ssa_sym.sym.NONE := by
    intro hn
    rw [hv1] at hn
    have : y.val = 4294967295 := by rw [hn]; exact BeamcProofs.CertCheck.Coh.none_val
    omega
  have hj := mono.inj (P := fun t => n0 ≤ t.val) nd hj1 hj2 hnn
    (by show n0 ≤ ws.val[j1].val.val; rw [hv1]; exact hy) (by rw [hv1, hv2])
  subst hj
  obtain ⟨_, r1, hl1, hr1⟩ := hw1
  obtain ⟨_, r2, hl2, hr2⟩ := hw2
  rw [hl1] at hl2
  cases hl2
  rw [← hr1, ← hr2]

end BeamcProofs.CertCheck.BarNcRegs
